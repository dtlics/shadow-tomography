import WUP.FermionicPool.Table3GroupRouting

/-! # Routing a perfect matching shot

The relative sign of two pair observables is positive precisely for interleaved
endpoints, as the quartic word has phase one while the pair phases multiply to
minus one. All comparisons below are on fixed wire indices. Runtime inputs
are the permutation matrix, target support, observable sign and shot bits.
-/
namespace WUP.FermionicPool.MatchingRouting
open WUP.Foundations GroupRouting
variable {n : ℕ}


def crosses (a b c d : (Fin (2*n))) : Bool :=
  decide ((min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
    (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b))

def sign (b : Bool) : ℝ := if b then 1 else -1

private lemma pair {a b : (Fin (2*n))} (hab : a < b) :
    majoranaWord n {a,b} = Complex.I • (majoranaMat n a * majoranaMat n b) := by
  unfold majoranaWord
  rw [Finset.sort_insert (r := (· ≤ ·)) (a:=a) (s:={b}) (fun x hx => by simp only [Finset.mem_singleton] at hx; subst x; exact hab.le)
    (by simp [hab.ne]), Finset.sort_singleton, Finset.card_pair hab.ne]
  simp [majoranaPhase, majoranaListProd]

private lemma four {a b c d : (Fin (2*n))} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    majoranaWord n {a,b,c,d} = majoranaMat n a * (majoranaMat n b *
      (majoranaMat n c * majoranaMat n d)) := by
  have ha : a ∉ ({b,c,d} : Finset (Fin (2*n))) := by simp; omega
  have hb : b ∉ ({c,d} : Finset (Fin (2*n))) := by simp; omega
  have hc : c ∉ ({d} : Finset (Fin (2*n))) := by simp; omega
  unfold majoranaWord
  rw [Finset.sort_insert (r := (· ≤ ·)) (fun x hx => by simp at hx; omega) ha,
    Finset.sort_insert (r := (· ≤ ·)) (fun x hx => by simp at hx; omega) hb,
    Finset.sort_insert (r := (· ≤ ·)) (fun x hx => by simp at hx; omega) hc,
    Finset.sort_singleton, Finset.card_insert_of_notMem ha,
    Finset.card_insert_of_notMem hb, Finset.card_pair hcd.ne]
  simp [majoranaPhase, majoranaListProd]

private lemma ordered {a b c d : (Fin (2*n))} (hab : a < b) (hcd : c < d)
    (hac : a < c) (hbc : b ≠ c) (hbd : b ≠ d) :
    majoranaWord n {a,b} * majoranaWord n {c,d} =
      (sign (crosses a b c d) : ℂ) • majoranaWord n ({a,b} ∪ {c,d}) := by
  rw [pair hab,pair hcd,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,
    Matrix.mul_assoc]
  rcases lt_or_gt_of_ne hbc with h | h
  · have he : ({a,b} ∪ {c,d} : Finset (Fin (2*n))) = {a,b,c,d} := by ext; simp; tauto
    have hf : crosses a b c d = false := by simp [crosses]; omega
    rw [he,four hab h hcd,hf]
    simp [sign]
  rw [← Matrix.mul_assoc (majoranaMat n b),majoranaMat_mul_anticomm hbc,Matrix.neg_mul,
    Matrix.mul_neg,Matrix.mul_assoc (majoranaMat n c)]
  rcases lt_or_gt_of_ne hbd with h' | h'
  · have he : ({a,b} ∪ {c,d} : Finset (Fin (2*n))) = {a,c,b,d} := by ext; simp; tauto
    have hf : crosses a b c d = true := by simp [crosses]; omega
    rw [he,four hac h h',hf]
    simp [sign]
  · have he : ({a,b} ∪ {c,d} : Finset (Fin (2*n))) = {a,c,d,b} := by ext; simp; tauto
    have hf : crosses a b c d = false := by simp [crosses]; omega
    rw [he,four hac hcd h',hf,majoranaMat_mul_anticomm hbd]
    simp [sign]

private lemma sortedPairs {a b c d : (Fin (2*n))} (hab : a < b) (hcd : c < d)
    (hd : Disjoint ({a,b} : Finset (Fin (2*n))) {c,d}) :
    majoranaWord n {a,b} * majoranaWord n {c,d} =
      (sign (crosses a b c d) : ℂ) • majoranaWord n ({a,b} ∪ {c,d}) := by
  have h1 : a ∉ ({c,d} : Finset (Fin (2*n))) := Finset.disjoint_left.mp hd (by simp)
  have h2 : b ∉ ({c,d} : Finset (Fin (2*n))) := Finset.disjoint_left.mp hd (by simp)
  simp at h1 h2
  rcases lt_or_gt_of_ne h1.1 with h | h
  · exact ordered hab hcd h h2.1 h2.2
  · have he : crosses a b c d = crosses c d a b := by simp only [crosses,or_comm]
    rw [majoranaWord_even_comm (Or.inl (by rw [Finset.card_pair hab.ne]; exact ⟨1,rfl⟩))
      (by rw [Finset.disjoint_iff_inter_eq_empty.mp hd]; simp), he,Finset.union_comm]
    exact ordered hcd hab h (Ne.symm h1.2) (Ne.symm h2.2)

private lemma signFormula {a b c d : (Fin (2*n))} (hab : a ≠ b) (hcd : c ≠ d)
    (hd : Disjoint ({a,b} : Finset (Fin (2*n))) {c,d}) :
    majoranaWord n {a,b} * majoranaWord n {c,d} =
      (sign (crosses a b c d) : ℂ) • majoranaWord n ({a,b} ∪ {c,d}) := by
  rcases lt_or_gt_of_ne hab with h | h <;> rcases lt_or_gt_of_ne hcd with h' | h'
  · exact sortedPairs h h' hd
  · rw [Finset.pair_comm c d] at hd ⊢
    simpa only [crosses,min_comm d c,max_comm d c] using sortedPairs h h' hd
  · rw [Finset.pair_comm a b] at hd ⊢
    simpa only [crosses,min_comm b a,max_comm b a] using sortedPairs h h' hd
  · rw [Finset.pair_comm a b, Finset.pair_comm c d] at hd ⊢
    simpa only [crosses,min_comm b a,max_comm b a,min_comm d c,max_comm d c] using sortedPairs h h' hd


def fst (k : Fin n) : (Fin (2*n)) := ⟨2*k.val,by omega⟩
def snd (k : Fin n) : (Fin (2*n)) := ⟨2*k.val+1,by omega⟩

variable (π : Equiv.Perm (Fin (2*n)))

lemma chosenSign {i j : Fin n} (h : i ≠ j) :
    Classical.choose (permPair_mul_sign π h) =
      sign (crosses (π (fst i)) (π (snd i)) (π (fst j)) (π (snd j))) := by
  have ne (k : Fin n) : π (fst k) ≠ π (snd k) :=
    π.injective.ne (by simp [fst,snd])
  have hs := signFormula (ne i) (ne j) (permPair_disjoint π h)
  have he := (Classical.choose_spec (permPair_mul_sign π h)).2.symm.trans hs
  change _ = _ • majoranaWord n (permPair π i ∪ permPair π j) at he
  have hh := congrArg (fun M => M * majoranaWord n (permPair π i ∪ permPair π j)) he

  rw [Matrix.smul_mul, Matrix.smul_mul, majoranaWord_sq_one] at hh
  have h00 := congrFun₂ hh (fun _ => 0) (fun _ => 0)
  simpa using h00

lemma pairMember (i j : Fin n) : π (fst i) ∈ permPair π j ↔ i = j := by
  simp [permPair,fst,Fin.ext_iff]
  omega

lemma singleRead (i : Fin n) (y : BitWord n) :
    matchingReadout π (permPair π i) y = sign (y i) := by
  have h : ∃ j, permPair π i = permPair π j := ⟨i,rfl⟩
  rw [matchingReadout,dite_eq_left h]
  have he := (pairMember π i h.choose).mp (by rw [← h.choose_spec]; exact (pairMember π i i).mpr rfl)
  dsimp only
  exact congrArg (fun k => sign (y k)) he.symm


lemma doubleRead (i j : Fin n) (h : i < j) (y : BitWord n) :
    matchingReadout π (permPair π i ∪ permPair π j) y =
      sign (crosses (π (fst i)) (π (snd i)) (π (fst j)) (π (snd j))) *
      sign (y i) * sign (y j) := by
  have hn : ¬ ∃ k, permPair π i ∪ permPair π j = permPair π k := by
    rintro ⟨k,hk⟩
    have hc := congrArg Finset.card hk
    rw [Finset.card_union_of_disjoint (permPair_disjoint π h.ne),permPair_card,
      permPair_card,permPair_card] at hc
    contradiction
  have hh : ∃ a b, a < b ∧ permPair π i ∪ permPair π j = permPair π a ∪ permPair π b :=
    ⟨i,j,h,rfl⟩
  rw [matchingReadout,dite_eq_right hn,dite_eq_left hh]
  dsimp only
  rw [chosenSign π (ne_of_lt (Classical.choose_spec (Classical.choose_spec hh)).1)]
  have hs := hh.choose_spec.choose_spec
  have he (k : Fin n) : k = i ∨ k = j ↔ k = hh.choose ∨ k = hh.choose_spec.choose := by
    simpa only [Finset.mem_union,pairMember] using
      (show π (fst k) ∈ permPair π i ∪ permPair π j ↔
        π (fst k) ∈ permPair π hh.choose ∪ permPair π hh.choose_spec.choose from Iff.of_eq (congrArg (fun s => π (fst k) ∈ s) hs.2))
  have hi := (he i).mp (Or.inl rfl)
  have hj := (he j).mp (Or.inr rfl)
  have := hs.1
  exact congrArg₂ (fun u v => sign (crosses (π (fst u)) (π (snd u)) (π (fst v)) (π (snd v))) *
    sign (y u) * sign (y v)) (show hh.choose = i by omega) (show hh.choose_spec.choose = j by omega)


def encode : (Fin (2*n)) → BitWord (2*n) := fun i a => decide (π i = a)

def lookup (x : BitWord (2*n)) (f : (Fin (2*n)) → BitComp Bool) : BitComp Bool :=
  anyGate _ fun i => (f i).bind (bAnd (x i))

lemma lookup_eq (i : (Fin (2*n))) (f : (Fin (2*n)) → BitComp Bool) :
    (lookup (encode π i) f).val = (f (π i)).val := by
  apply Bool.eq_iff_iff.mpr
  simp [lookup,anyGate_spec,bAnd,encode]

lemma lookup_steps (x : BitWord (2*n)) (f : (Fin (2*n)) → BitComp Bool)
    (C : ℕ) (h : ∀ i, (f i).steps ≤ C) :
    (lookup x f).steps ≤ 2*n*(C+2) :=
  anyGate_steps _ (C+1) fun i => Nat.add_le_add_right (h i) 1

variable (p : (Fin (2*n)) → BitWord (2*n))

def positive (i j : Fin n) : BitComp Bool :=
  lookup (p (fst i)) fun a => lookup (p (snd i)) fun b =>
  lookup (p (fst j)) fun c => lookup (p (snd j)) fun d =>
    BitComp.pure (crosses a b c d)

lemma positive_eq (i j : Fin n) :
    (positive (encode π) i j).val =
      crosses (π (fst i)) (π (snd i)) (π (fst j)) (π (snd j)) := by
  simp only [positive,lookup_eq]; rfl

lemma positive_steps (i j : Fin n) :
    (positive p i j).steps ≤ 2*n*(2*n*(2*n*(2*n*2+2)+2)+2) :=
  lookup_steps _ _ _ fun _ => lookup_steps _ _ _ fun _ =>
    lookup_steps _ _ _ fun _ => lookup_steps _ _ 0 fun _ => le_rfl


def joinMask (x z : BitWord (2*n)) : BitComp (BitWord (2*n)) :=
  BitComp.mapFin _ fun k => bOr (x k) (z k)

lemma joinMask_steps (x z : BitWord (2*n)) : (joinMask x z).steps ≤ 2*n := by
  simp [joinMask,BitComp.mapFin_steps_eq,bOr]

def pairMask (i : Fin n) := joinMask (p (fst i)) (p (snd i))

lemma pairMask_eq (i : Fin n) :
    (pairMask (encode π) i).val = mask (permPair π i) := by
  funext x
  simp [pairMask,joinMask,BitComp.mapFin_val,bOr,encode,mask,permPair,fst,snd,eq_comm]

lemma joinMask_eq (S T : Finset (Fin (2*n))) :
    (joinMask (mask S) (mask T)).val = mask (S ∪ T) := by
  funext x
  simp [joinMask,BitComp.mapFin_val,bOr,mask]

lemma mask_inj (S T : Finset (Fin (2*n))) : mask S = mask T ↔ S = T := by
  refine ⟨fun h => ?_, congrArg mask⟩
  ext x
  simpa [mask] using (Bool.eq_iff_iff.mp (congrFun h x))

def test (check hit value : Bool) : BitComp Bool := (bAnd hit value).bind fun ok => bMux check ok hit

variable (target : BitWord (2*n)) (sgn : Bool) (y : BitWord n) (check : Bool)

def single (i : Fin n) : BitComp Bool :=
  (pairMask p i).bind fun x =>
  (wordEq _ target x).bind fun hit =>
  (bEq sgn (y i)).bind fun v => test check hit v

def double (i j : Fin n) : BitComp Bool :=
  (pairMask p i).bind fun x =>
  (pairMask p j).bind fun z =>
  (joinMask x z).bind fun w =>
  (wordEq _ target w).bind fun hit =>
  (bAnd (decide (i < j)) hit).bind fun ok =>
  (positive p i j).bind fun s =>
  (bEq sgn s).bind fun t =>
  (bEq (y i) (y j)).bind fun u =>
  (bEq t u).bind fun v => test check ok v

def probe : BitComp Bool :=
  (anyGate n (single p target sgn y check)).bind fun h =>
  (anyGate n fun i => anyGate n (double p target sgn y check i)).bind (bOr h)

def route : BitComp (Bool × Bool) :=
  (probe p target sgn y false).bind fun h =>
  (probe p target sgn y true).map fun v => (h,v)


lemma test_spec (a b : Bool) :
    (test check a b).val = true ↔ a = true ∧ (check = false ∨ b = true) := by
  cases check <;> simp [test,bAnd,bMux]

lemma sign_eq (a b : Bool) : decide (a = b) = true ↔ sign a * sign b = 1 := by
  cases a <;> cases b <;> norm_num [sign]

lemma sign_eq_four (a b c d : Bool) :
    decide (a = b) = decide (c = d) ↔
      sign a * (sign b * sign c * sign d) = 1 := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [sign]

lemma single_spec (T : Finset (Fin (2*n))) (i : Fin n) :
    (single (encode π) (mask T) sgn y check i).val = true ↔
      T = permPair π i ∧ (check = false ∨ sign sgn * matchingReadout π T y = 1) := by
  simp only [single,BitComp.bind_val,pairMask_eq,wordEq_val,mask_inj,bEq_val,test_spec]
  rw [decide_eq_true_iff, sign_eq]
  by_cases h : T = permPair π i
  · rw [h,singleRead]
  · simp [h]

lemma double_spec (T : Finset (Fin (2*n))) (i j : Fin n) :
    (double (encode π) (mask T) sgn y check i j).val = true ↔
      (i < j ∧ T = permPair π i ∪ permPair π j) ∧
        (check = false ∨ sign sgn * matchingReadout π T y = 1) := by
  simp only [double,BitComp.bind_val,pairMask_eq,joinMask_eq,wordEq_val,mask_inj,
    bAnd,positive_eq,bEq_val,test_spec,sign_eq_four,Bool.and_eq_true,decide_eq_true_iff]
  by_cases h : i < j ∧ T = permPair π i ∪ permPair π j
  · rw [h.2,doubleRead π i j h.1]
  · simp [h]

lemma probe_spec (T : Finset (Fin (2*n))) :
    (probe (encode π) (mask T) sgn y check).val = true ↔
      permCovers π T ∧ (check = false ∨ sign sgn * matchingReadout π T y = 1) := by
  simp only [probe,BitComp.bind_val,bOr,Bool.or_eq_true,anyGate_spec,single_spec,
    double_spec,permCovers,exists_and_right,or_and_right]

lemma route_spec (T : Finset (Fin (2*n))) (sgn : Bool) (y : BitWord n) :
    (route (encode π) (mask T) sgn y).val =
      (decide (permCovers π T), decide ((if sgn then (1:ℝ) else -1) * matchingReadout π T y = 1)) := by
  apply Prod.ext <;> apply Bool.eq_iff_iff.mpr
  · simp [route,probe_spec]
  · simp only [route,BitComp.bind_val,BitComp.map_val,probe_spec,decide_eq_true_iff]
    by_cases h : permCovers π T
    · simp [h,sign]
    · unfold permCovers at h
      push Not at h
      have hz : matchingReadout π T y = 0 := by
        unfold matchingReadout
        split_ifs with hs hd
        · exact (hs.elim fun i hi => h.1 i hi).elim
        · obtain ⟨i,j,hij,he⟩ := hd
          exact (h.2 i j hij he).elim
        · rfl
      simp [hz]


lemma single_steps (i : Fin n) :
    (single p target sgn y check i).steps ≤ 2*n + (3*(2*n) + (2+2)) := by
  unfold single
  simp only [BitComp.bind_steps]
  exact Nat.add_le_add (joinMask_steps _ _)
    (Nat.add_le_add (wordEq_steps_le _ _ _) le_rfl)

def doubleCost (n : ℕ) :=
  2*n + (2*n + (2*n + (3*(2*n) + (1 + (2*n*(2*n*(2*n*(2*n*2+2)+2)+2) + 8)))))

lemma double_steps (i j : Fin n) :
    (double p target sgn y check i j).steps ≤ doubleCost n := by
  simp only [double,BitComp.bind_steps,doubleCost]
  exact Nat.add_le_add (joinMask_steps _ _) (Nat.add_le_add (joinMask_steps _ _)
    (Nat.add_le_add (joinMask_steps _ _) (Nat.add_le_add (wordEq_steps_le _ _ _)
      (Nat.add_le_add le_rfl (Nat.add_le_add (positive_steps _ _ _) le_rfl)))))

def probeCost (n : ℕ) :=
  n*(2*n + (3*(2*n) + (2+2))+1) + (n*(n*(doubleCost n+1)+1)+1)

lemma probe_steps : (probe p target sgn y check).steps ≤ probeCost n := by
  simp only [probe,BitComp.bind_steps,probeCost]
  exact Nat.add_le_add (anyGate_steps _ _ (single_steps p target sgn y check))
    (Nat.add_le_add (anyGate_steps _ _ (fun i => anyGate_steps _ _
      (double_steps p target sgn y check i))) le_rfl)

lemma route_steps : (route p target sgn y).steps ≤ 480*(2*n+1)^8 := by
  simp only [route,BitComp.bind_steps,BitComp.map_steps]
  refine (Nat.add_le_add (probe_steps _ _ _ _ _) (probe_steps _ _ _ _ _)).trans ?_
  unfold probeCost doubleCost
  ring_nf
  nlinarith [Nat.zero_le (n^2), Nat.zero_le (n^3), Nat.zero_le (n^4), Nat.zero_le (n^5), Nat.zero_le (n^6), Nat.zero_le (n^7), Nat.zero_le (n^8)]

end WUP.FermionicPool.MatchingRouting






