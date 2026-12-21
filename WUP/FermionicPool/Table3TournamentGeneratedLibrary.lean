import WUP.FermionicPool.Table3TournamentGeneratedPrefix
import WUP.FermionicPool.Table3TournamentGeneratedLinks
import WUP.FermionicPool.Table3TournamentMask
import WUP.FermionicPool.Table3TournamentDecomp

/-! # Creating the measurement group tables from a survivor mask -/
namespace WUP.FermionicPool.Tournament
open WUP.Foundations LinkTable Table3Schedule DecisionRound
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {n : ℕ} {isOcc : Fin n → Bool}

/-- Interfaces of the three finite circuits used beside the SRAM link colorer. -/
structure PlanLibrary where
  freq : ℕ → ℕ
  single : ℕ → ℕ
  group : ℕ → ℕ
  split {n : ℕ} (hn : 1 ≤ n) (S : Finset (Edge n)) (h3 : ∀ e ∈ S, e.card = 3)
      (h : n ≤ S.card) : ∃ P : BitComp (SplitData n), P.steps ≤ freq n ∧ P.val = splitData hn S
  small {n : ℕ} (hn : 1 ≤ n) (i : Fin (2*n)) (S : Finset (Edge n))
      (hs : S ⊆ triplesAt n i) (h : S.card < n) :
      ∃ P : BitComp (GroupData n), P.steps ≤ single n ∧ P.val = singletonData hn S
  decode {n : ℕ} (i : Fin (2*n)) (S : Finset (Edge n)) (d : Fin (2*n) → ℕ)
      (m : ColorWords n) (hs : S ⊆ triplesAt n i) (hd : ∀ v, d v ≤ (2*n+2)^4)
      (hm : ∀ v (p : Edge n), p.card = 2 → m v p ≤ 2*(2*n+2)^4) :
      ∃ P : BitComp (GroupData n), P.steps ≤ group n ∧ P.val = readGroups S d m

def HasPlan (n : ℕ) {A : Type} (b : ℕ) (x : A) :=
  ∃ P : Table3Controller n 1 A, Plan P b x

namespace HasPlan
variable {A B : Type} {c d : ℕ} {x : A} {y : B}

lemma bits (h : ∃ P : BitComp A, P.steps ≤ c ∧ P.val = x) : HasPlan n c x := by
  obtain ⟨P,hp,rfl⟩ := h
  exact ⟨_,(Plan.compute P).mono hp⟩

lemma wire (h : HasPlan n c x) (f : A → B) : HasPlan n c (f x) := by
  obtain ⟨P,hp⟩ := h
  exact ⟨_,hp.wire _⟩

lemma pair (h : HasPlan n c x) (k : HasPlan n d y) : HasPlan n (c+d) (x,y) := by
  obtain ⟨P,hp⟩ := h
  obtain ⟨Q,hq⟩ := k
  exact ⟨_,hp.bind (K := fun a => .bind Q (fun b => .bits (.pure (a,b))))
    (hq.wire (fun b => (x,b)))⟩

lemma mono (h : HasPlan n c x) (hc : c ≤ d) : HasPlan n d x := by
  obtain ⟨P,hp⟩ := h
  exact ⟨P,hp.mono hc⟩

/-- Only the proved domain of a deterministic output requires a continuation. -/
lemma next (h : HasPlan n c x) {D : A → Prop} (hx : D x)
    (f : ∀ a, D a → B) (k : ∀ a ha, HasPlan n d (f a ha)) :
    HasPlan n (c+d) (f x hx) := by
  obtain ⟨P,hp⟩ := h
  unfold HasPlan at k
  choose K hk using k
  let L := fun a => if ha : D a then K a ha else K x hx
  exact ⟨_,hp.bind (K := L) (by rw [show L x = K x hx from dite_eq_left hx]; exact hk x hx)⟩

end HasPlan

private lemma bounded_color (d : ℕ) (l : List (Edge n)) (p : Edge n) :
    ∀ m : ℕ, d ≤ m → 0 < m → lookup (greedy d l) p + 1 ≤ 2*m := by
  intro m hle hpos
  induction l with
  | nil => simp [greedy,lookup]; omega
  | cons a l ih =>
    simp only [greedy,lookup]
    split
    · simp only [leastFree]
      split
      next h =>
        have hu := Finset.mem_range.mp (Finset.mem_sdiff.mp (Finset.min'_mem _ h)).1
        omega
      · omega
    · exact ih

namespace PlanLibrary
variable (L : PlanLibrary)

lemma groups (i : Fin (2*n)) (S : Finset (Edge n)) (a : Edge n → Fin (2*n))
    (d : Fin (2*n) → ℕ) (hs : S ⊆ triplesAt n i) (ha : ∀ e ∈ S, a e ∈ e)
    (hd : ∀ v, d v ≤ (2*n+2)^4) :
    HasPlan n (linkWork n + L.group n) (readGroups S d (encoded S a d)) := by
  have hm : ∀ v (p : Edge n), p.card = 2 → encoded S a d v p ≤ 2*(2*n+2)^4 := by
    intro v p _
    simp only [encoded]
    split
    · have hb : d v ≤ (2*n+2)^4 := hd v
      have hpos : 0 < (2*n+2)^4 := by positivity
      unfold color
      exact bounded_color _ _ _ _ hb hpos
    · exact Nat.zero_le _
  have h : HasPlan n (linkWork n) (encoded S a d) := linkPlan i S a d hs ha hd
  exact h.next (D := fun m : ColorWords n => ∀ v (p : Edge n), p.card = 2 → m v p ≤ 2*(2*n+2)^4)
    hm (fun m _ => readGroups S d m) (fun m h => .bits (L.decode i S d m hs hd h))

def splitWork (n : ℕ) := L.freq n + ((linkWork n + L.group n) + (linkWork n + L.group n))

def splitValid (i : Fin (2*n)) (x : SplitData n) :=
  x.left ⊆ triplesAt n i ∧ x.right ⊆ triplesAt n i ∧
  (∀ e ∈ x.left, x.a₁ e ∈ e) ∧ (∀ e ∈ x.right, x.a₂ e ∈ e) ∧
  (∀ v, x.d₁ v ≤ (2*n+2)^4) ∧ (∀ v, x.d₂ v ≤ (2*n+2)^4)

def joinGroups (x : SplitData n) :=
  appendData (readGroups x.left x.d₁ (encoded x.left x.a₁ x.d₁))
    (readGroups x.right x.d₂ (encoded x.right x.a₂ x.d₂))

lemma largePlan (hn : 1 ≤ n) (i : Fin (2*n)) (S : Finset (Edge n))
    (hs : S ⊆ triplesAt n i) (h3 : ∀ e ∈ S, e.card = 3) (h : n ≤ S.card) :
    HasPlan n (L.splitWork n) (data (finiteSqrtPartition hn S h3).1) := by
  obtain ⟨h₁,h₂,ha,hb,hd,he,happend⟩ := splitData_spec hn S h3 h
  have hx : splitValid i (splitData hn S) := ⟨h₁.trans hs,h₂.trans hs,ha,hb,hd,he⟩
  rw [← happend]
  refine (HasPlan.bits (n := n) (L.split hn S h3 h)).next hx (fun x _ => joinGroups x) ?_
  rintro x ⟨hl,hr,ha,hb,hd,he⟩
  exact ((L.groups i _ _ _ hl ha hd).pair (L.groups i _ _ _ hr hb he)).wire
    (fun g => appendData g.1 g.2)

def tableWork (n : ℕ) := smallWork n + (L.single n + L.splitWork n)

lemma tables (hn : 1 ≤ n) (i : Fin (2*n)) (S : Finset (Edge n))
    (hs : S ⊆ triplesAt n i) (h3 : ∀ e ∈ S, e.card = 3) :
    HasPlan n (L.tableWork n) (data (finiteSqrtPartition hn S h3).1) := by
  have h := HasPlan.bits (n := n) (smallPlan i S hs)
  refine h.next (D := fun b => b = decide (S.card < n)) rfl
    (fun _ _ => data (finiteSqrtPartition hn S h3).1) ?_
  intro b hb
  cases b
  · exact (L.largePlan hn i S hs h3 (by simpa using hb.symm)).mono (Nat.le_add_left ..)
  · have hlt : S.card < n := by simpa using hb.symm
    rw [← data_small hn S h3 hlt]
    exact (HasPlan.bits (L.small hn i S hs hlt)).mono (Nat.le_add_right ..)

def indexWork (n : ℕ) := maskWork n + L.tableWork n

lemma generate (hn : 1 ≤ n) (i : Fin (2*n)) (C : Finset (ExcitationCandidate n isOcc))
    (ht : triples i C ⊆ triplesAt n i) :
    HasPlan n (L.indexWork n) (IndexData.mk (singles i C) (triples i C)
      (data (finiteSqrtPartition hn (triples i C)
        (fun _ he => (triplesAt_mem_iff.mp (ht he)).1)).1)) := by
  refine (HasPlan.bits (n := n) (maskPlan i C)).next
    (D := fun p => p.2 ⊆ triplesAt n i) ht
    (fun p h => IndexData.mk p.1 p.2 (data (finiteSqrtPartition hn p.2
      (fun _ he => (triplesAt_mem_iff.mp (h he)).1)).1)) ?_
  intro p h
  exact (L.tables hn i p.2 h (fun _ he => (triplesAt_mem_iff.mp (h he)).1)).wire
    (IndexData.mk p.1 p.2)

end PlanLibrary
end
end WUP.FermionicPool.Tournament

