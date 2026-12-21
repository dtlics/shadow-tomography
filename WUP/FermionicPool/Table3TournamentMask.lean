import WUP.FermionicPool.UpperSelection
import WUP.FermionicPool.Table3LinkTable
import WUP.FermionicPool.Table3GreedyScan
import WUP.FermionicPool.Table3GreedyScore

/-! The incidence matrix is fixed by the excitation pool and index. Only
the survivor bits vary between transcripts. The two outputs are dense
membership vectors on the respective images of the whole pool. -/
noncomputable section
namespace WUP.FermionicPool.Tournament
open WUP.Foundations LinkTable
open GreedyScan (tabulate tabulate_steps tabulate_val)
open scoped Classical
variable {n : ℕ} {isOcc : Fin n → Bool}

def singles (i : Fin (2*n)) (C : Finset (ExcitationCandidate n isOcc)) :=
  (C.biUnion ExcitationCandidate.wordSet).filter (fun T => T.card = 2 ∧ i ∈ T)

def triples (i : Fin (2*n)) (C : Finset (ExcitationCandidate n isOcc)) :=
  ((C.biUnion ExcitationCandidate.wordSet).filter (fun T => T.card = 4 ∧ i ∈ T)).image (·.erase i)

def maskWork (n : ℕ) :=
  8*(n*n+(n*n)*(n*n))*(2*(n*n+(n*n)*(n*n))) +
  8*(n*n+(n*n)*(n*n))*(2*(n*n+(n*n)*(n*n)))

def smallWork (n : ℕ) := (2*n)^3*(9*((2*n)^3+n+1)) + 8*((2*n)^3+n+1)

namespace Incidence
variable {α : Type}

def gate (keep col : α → Bool) : List α → BitComp Bool
  | [] => .pure false
  | a :: l => (gate keep col l).bind fun r =>
    (bAnd (keep a) (col a)).bind (bOr r)

lemma gate_spec (keep col : α → Bool) (l : List α) :
    (gate keep col l).steps = 2*l.length ∧
    ((gate keep col l).val = true ↔ ∃ a ∈ l, keep a = true ∧ col a = true) := by
  induction l with
  | nil => simp [gate]
  | cons a l ih =>
    simp only [gate, BitComp.bind_steps, BitComp.bind_val, ih.1, bAnd, bOr,
      Bool.or_eq_true, Bool.and_eq_true, ih.2, List.length_cons, List.mem_cons]
    constructor
    · omega
    · grind

variable [Fintype α] [DecidableEq α]

/-- Each output edge has a fixed column of the incidence matrix.
The final filter interprets the result as a set by membership. -/
def project (R : α → Finset (Edge n)) (keep : α → Bool) : BitComp (Finset (Edge n)) :=
  let F := Finset.univ.biUnion R
  (tabulate false (fun e => gate keep (fun a => decide (e ∈ R a)) Finset.univ.toList)
    F.toList).map fun bits => F.filter (fun e => bits e = true)

lemma project_spec (R : α → Finset (Edge n)) (h : ∀ a, (R a).card ≤ 8)
    (C : Finset α) :
    let p := project R (fun a => decide (a ∈ C))
    p.steps ≤ 8*Fintype.card α*(2*Fintype.card α) ∧ p.val = C.biUnion R := by
  let F := Finset.univ.biUnion R
  have hf : F.card ≤ 8*Fintype.card α := by
    calc
      _ ≤ ∑ a : α, (R a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a : α, 8 := Finset.sum_le_sum fun a _ => h a
      _ = _ := by simp [mul_comm]
  dsimp only [project, BitComp.map_steps, BitComp.map_val]
  constructor
  · refine (tabulate_steps _ _ _ (2*Fintype.card α) ?_).trans ?_
    · intro i
      rw [(gate_spec _ _ _).1, Finset.length_toList, Finset.card_univ]
    · rw [Finset.length_toList]
      exact Nat.mul_le_mul_right _ hf
  · ext e
    rw [Finset.mem_filter]
    by_cases he : e ∈ F
    · rw [tabulate_val _ _ _ _ (Finset.mem_toList.mpr he), (gate_spec _ _ _).2]
      simp [show e ∈ Finset.univ.biUnion R from he]
    · exact iff_of_false (fun q => he q.1) (fun q => he (by
        obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp q
        exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,ha⟩))

end Incidence

def maskBits (i : Fin (2*n)) (keep : ExcitationCandidate n isOcc → Bool) :=
  (Incidence.project (fun c => singles i {c}) keep).bind fun s =>
    (Incidence.project (fun c => triples i {c}) keep).map fun t => (s,t)

theorem maskPlan (i : Fin (2*n)) (C : Finset (ExcitationCandidate n isOcc)) :
    ∃ P : BitComp (Finset (Edge n) × Finset (Edge n)),
      P.steps ≤ maskWork n ∧ P.val = (singles i C, triples i C) := by
  have hD : Fintype.card (ExcitationCandidate n isOcc) ≤ n*n+(n*n)*(n*n) := by
    rw [Fintype.card_congr ExcitationCandidate.equivSubtype, Fintype.card_sum]
    have h (α : Type) [Fintype α] (p : α → Prop) [Fintype (Subtype p)] :
        Fintype.card (Subtype p) ≤ Fintype.card α :=
      Fintype.card_le_of_injective _ Subtype.val_injective
    refine Nat.add_le_add ((h _ _).trans ?_) ((h _ _).trans ?_) <;>
      simp only [Fintype.card_prod, Fintype.card_fin, le_refl]
  obtain ⟨hs,es⟩ := Incidence.project_spec (fun c => singles i {c}) (by
    intro c
    simp only [singles, Finset.singleton_biUnion]
    exact (Finset.card_filter_le _ _).trans c.card_wordSet_le) C
  obtain ⟨ht,et⟩ := Incidence.project_spec (fun c => triples i {c}) (by
    intro c
    simp only [triples, Finset.singleton_biUnion]
    exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans c.card_wordSet_le)) C
  refine ⟨maskBits i (fun c => decide (c ∈ C)), ?_, ?_⟩
  · have h := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hD) (Nat.mul_le_mul_left 2 hD)
    exact Nat.add_le_add (hs.trans h) (ht.trans h)
  · rw [maskBits, BitComp.bind_val, BitComp.map_val, es, et]
    apply Prod.ext <;> ext e <;>
      simp only [singles, triples, Finset.mem_biUnion, Finset.mem_filter,
        Finset.singleton_biUnion, Finset.mem_image] <;> grind

theorem smallPlan (i : Fin (2*n)) (S : Finset (Edge n)) (hs : S ⊆ triplesAt n i) :
    ∃ P : BitComp Bool, P.steps ≤ smallWork n ∧ P.val = decide (S.card < n) := by
  let W := (2*n)^3+n+1
  let F := triplesAt n i
  have hf : F.card ≤ (2*n)^3 := card_triplesAt_le n i
  have hw : W < 2^W := Nat.lt_two_pow_self
  have hn : n < 2^W := by unfold W at *; omega
  have h1 : 1 < 2^W := by unfold W at *; omega
  let count := greedyScoreBits F (fun _ => natToWord W 1) (fun e => decide (e ∈ S))
  have he : wordToNat count.val = S.card := by
    have hf' : F.filter (fun e => e ∈ S) = S := by
      ext e
      exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨hs h,h⟩⟩
    unfold count
    rw [greedyScoreBits_val]
    · simp only [wordToNat_natToWord_of_lt h1, decide_eq_true_eq, ← Finset.card_filter, hf']
    · simp only [wordToNat_natToWord_of_lt h1, Finset.sum_const, smul_eq_mul, mul_one]
      unfold W at *
      omega
  refine ⟨count.bind (fun x => bitLt W x (natToWord W n)), ?_, ?_⟩
  · rw [BitComp.bind_steps]
    exact Nat.add_le_add ((greedyScoreBits_steps _ _ _).trans (Nat.mul_le_mul_right _ hf))
      (bitLt_steps_le _ _ _)
  · rw [BitComp.bind_val, bitLt_val, he, wordToNat_natToWord_of_lt hn]

end WUP.FermionicPool.Tournament
