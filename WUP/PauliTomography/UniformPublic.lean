import WUP.PauliTomography.UniformRank
import WUP.PauliTomography.UniformDedup
import WUP.PauliTomography.UniformScheduleProgram

/-!
# Joint public input preprocessing

Input rows are packed in the first M*n cells. The program emits the count,
reverse map, canonical label array, binary rank, and schedule arguments.
No address, instruction or word size depends on the letters in those rows.
-/

namespace WUP.PauliTomography.UniformPublic
open WUP.Foundations NatProgram
variable {n M N H E F Λ : ℕ} {P : Fin M → PauliString n} {m : ℕ → ℕ}

def labelSet (P : Fin M → PauliString n) :=
  (Finset.univ.image P).erase (pauliId n)

def labels (P : Fin M → PauliString n) (a : Fin (labelSet P).card) : PauliString n :=
  ((labelSet P).pauliLabelOrder.symm a).val

noncomputable def params (P : Fin M → PauliString n) (E F Λ : ℕ) : Schedule.Public :=
  ⟨n,max 2 (labelSet P).card,(pauliCommMatrix P).rank / 2,E,F,Λ⟩

def rankBase (n M : ℕ) := M*n + UniformDedup.width n M
def rankAt (n M : ℕ) := rankBase n M + (M+1)*(M*M+1)
def argsAt (n M : ℕ) := rankAt n M + 2
def schedAt (n M : ℕ) := argsAt n M + 6

def bound (n M E F Λ : ℕ) := 65536 + n + M + 1 + E + F + Λ + UniformDedup.budget n M


def packed (P : Fin M → PauliString n) (k : ℕ) : ℕ :=
  if h : k < M*n then
    let ij : Fin M × Fin n := finProdFinEquiv.symm ⟨k,h⟩
    pauliDigit (P ij.1 ij.2)
  else 0

theorem packed_spec (P : Fin M → PauliString n) : pauliMemSpec P 0 (packed P) := by
  intro i j
  have he : (finProdFinEquiv (i,j)).val = i.val*n+j.val := by
    simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
  rw [Nat.zero_add,← he,packed,dite_eq_left (finProdFinEquiv (i,j)).isLt]
  exact congrArg (fun ij : Fin M × Fin n => pauliDigit (P ij.1 ij.2))
    (finProdFinEquiv.symm_apply_apply (i,j))

lemma packed_lt (P : Fin M → PauliString n) (k : ℕ) : packed P k < 4 := by
  rw [packed]
  split
  · exact pauliDigit_lt _
  · decide

lemma extend {p : NatProgram} {N' H' : ℕ} (h : Fits N H p m)
    (hn : N ≤ N') (hh : H ≤ H') : Fits N' H' p m := by
  induction p generalizing m with
  | nil => trivial
  | cons a p ih =>
    obtain ⟨j,e⟩ := a
    rw [Fits] at h ⊢
    exact ⟨h.1.trans_le hn,h.2.1.trans hn,h.2.2.1.trans hh,ih h.2.2.2⟩

lemma bounded {p : NatProgram} (h : Fits N H p m)
    (hm : ∀ i, m i ≤ H) : ∀ i, run p m i ≤ H := by
  induction p generalizing m with
  | nil => exact hm
  | cons a p ih =>
    obtain ⟨j,e⟩ := a
    rw [Fits] at h
    rw [run]
    apply ih h.2.2.2
    intro k
    by_cases hk : k = j
    · rw [hk, Function.update_self]
      exact (e.eval_le_peak m).trans h.2.2.1
    · rw [Function.update_of_ne hk]
      exact hm k


structure Unique (P : Fin M → PauliString n) (m : ℕ → ℕ) : Prop where
  input : pauliMemSpec P 0 m
  count : m (M*n) = (labelSet P).card
  code : ∀ i : Fin M, m (M*n+(1+i.val)) = UniformDedup.code P i
  label : pauliMemSpec (labels P) (M*n+1+M) m

lemma Unique.restrict {t : ℕ → ℕ} (h : Unique P m)
    (he : ∀ j < rankBase n M, t j = m j) : Unique P t := by
  have hh : (labelSet P).card ≤ M := by
    rw [show (labelSet P).card = (UniformDedup.reps P).card from (UniformDedup.cardinal P).symm]
    exact UniformDedup.count_le P
  unfold rankBase UniformDedup.width at he
  refine ⟨?_,(he _ (by omega)).trans h.count,fun i =>
    (he _ (by omega)).trans (h.code i),?_⟩
  · intro i j
    have hi := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at hi
    exact (he _ (by omega)).trans (h.input i j)
  · intro a j
    have ha := Nat.mul_le_mul_right n (a.isLt.trans_le hh)
    rw [Nat.succ_mul] at ha
    exact (he _ (by omega)).trans (h.label a j)

lemma dedup_unique (hp : pauliMemSpec P 0 m) :
    Unique P (run (UniformDedup.program 0 (M*n) n M) m) := by
  obtain ⟨_,hu,hv⟩ := UniformDedup.program_spec hp (by simp : 0+M*n ≤ M*n)
  refine ⟨?_,?_,fun i => ?_,?_⟩
  · intro i j
    have hi := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at hi
    exact (hu _ (by omega)).trans (hp i j)
  · exact (hv (.inl 0)).trans ((UniformDedup.eval_size hp).trans (UniformDedup.cardinal P))
  · exact (hv (.inr (.inl i))).trans (UniformDedup.eval_code hp i)

  · intro a k
    let l := Fin.cast (UniformDedup.cardinal P).symm a
    let i : Fin M := ⟨l.val,l.isLt.trans_le (UniformDedup.count_le P)⟩
    have ha : M*n + (UniformDedup.layout n M (.inr (.inr (i,k)))).val =
        M*n+1+M+(a.val*n+k.val) := by
      change M*n+(1+(M+(k.val+n*a.val))) = _
      rw [Nat.mul_comm n a.val]
      omega
    rw [← ha]
    have hlabel : UniformDedup.labels P l = labels P a := by
      rw [UniformDedup.labels_pauliLabelOrder]
      rfl
    rw [← hlabel]
    exact (hv (.inr (.inr (i,k)))).trans (UniformDedup.eval_label hp l k)

lemma Unique.routeId (h : Unique P m) (i : Fin M) (hi : P i = pauliId n) :
    m (M*n+(1+i.val)) = 0 := (h.code i).trans (UniformDedup.code_id P hi)

lemma Unique.routeLabel (h : Unique P m) (i : Fin M) (a : Fin (labelSet P).card)
    (hi : labels P a = P i) : m (M*n+(1+i.val)) = a.val+1 := by
  let l := Fin.cast (UniformDedup.cardinal P).symm a
  have he : UniformDedup.labels P l = P i := by
    rw [UniformDedup.labels_pauliLabelOrder]
    exact hi
  exact (h.code i).trans (UniformDedup.code_label P he)


def layout (n M : ℕ) : Schedule.Layout := fun i => argsAt n M + i.val

def argExpr (n M E F Λ : ℕ) : Fin 6 → NatExpr :=
  let l := NatExpr.load (M*n)
  ![.const n, .mux (.le (.const 2) l) l (.const 2), .load (rankAt n M+1),
    .const E, .const F, .const Λ]

def arguments (n M E F Λ : ℕ) : NatProgram :=
  writes (List.finRange 6) (layout n M) (argExpr n M E F Λ)

lemma arguments_cost (n M E F Λ : ℕ) :
    cost (arguments n M E F Λ) ≤ 6 * 7 := by
  unfold arguments
  have h (i : Fin 6) : (argExpr n M E F Λ i).size + 1 ≤ 7 := by
    fin_cases i <;> simp [argExpr,NatExpr.size]
  simpa only [List.length_finRange] using writes_cost (List.finRange 6) (layout n M) _ h

lemma valid (P : Fin M → PauliString n) (E F Λ : ℕ) :
    Schedule.Valid (params P E F Λ) (bound n M E F Λ) := by
  have hl : (labelSet P).card ≤ M := (UniformDedup.cardinal P).symm.trans_le
    (UniformDedup.count_le P)
  have hr := pauliCommMatrix_rank_le P
  constructor
  · unfold bound; omega
  · intro i
    fin_cases i <;> simp [Schedule.Public.read,params,bound] <;> omega


structure Ranked (P : Fin M → PauliString n) (m : ℕ → ℕ) : Prop extends Unique P m where
  rank : m (rankAt n M) = (pauliCommMatrix P).rank
  half : m (rankAt n M+1) = (pauliCommMatrix P).rank / 2

lemma rankBase_ge : M*n ≤ rankBase n M := Nat.le_add_right _ _
lemma args_ge : rankBase n M ≤ argsAt n M := by unfold argsAt rankAt; omega

lemma Ranked.restrict {t : ℕ → ℕ} (h : Ranked P m)
    (he : ∀ j < argsAt n M, t j = m j) : Ranked P t :=
  ⟨h.toUnique.restrict (fun j hj => he j (hj.trans_le args_ge)),
   (he _ (by unfold argsAt; omega)).trans h.rank,
   (he _ (by unfold argsAt; omega)).trans h.half⟩

lemma arguments_spec (h : Ranked P m) (E F Λ : ℕ) (hn : schedAt n M ≤ N) :
    let p := arguments n M E F Λ
    Fits N (bound n M E F Λ) p m ∧ Ranked P (run p m) ∧
    ∀ i, run p m (layout n M i) = (params P E F Λ).read i := by
  let u := params P E F Λ
  have hl : (labelSet P).card ≤ M := (UniformDedup.cardinal P).symm.trans_le
    (UniformDedup.count_le P)
  have hr := pauliCommMatrix_rank_le P
  have hinput : M*n < argsAt n M := by
    have := rankBase_ge (M := M) (n := n)
    unfold argsAt rankAt
    omega

  have he (i : Fin 6) (s : ℕ → ℕ) (hs : ∀ j < argsAt n M, s j = m j) :
      (argExpr n M E F Λ i).eval s = u.read i ∧
      (argExpr n M E F Λ i).peak s ≤ bound n M E F Λ ∧
      (argExpr n M E F Λ i).span ≤ N := by
    have hc := (hs _ hinput).trans h.count
    have hd := (hs _ (by unfold argsAt; omega)).trans h.half
    have hdest : rankAt n M + 1 < N := by unfold schedAt argsAt at hn; omega
    unfold schedAt at hn
    fin_cases i <;>
      simp [argExpr,u,params,Schedule.Public.read,NatExpr.eval,NatExpr.peak,NatExpr.span,
        hc,hd,bound] <;> (try split_ifs) <;> omega
  obtain ⟨hf,hkeep,hval⟩ := writes_spec (List.finRange 6) (layout n M) (argExpr n M E F Λ)
    u.read (List.nodup_finRange _)
    (fun i j hij => Fin.ext (Nat.add_left_cancel hij))
    (fun i => by unfold layout; unfold schedAt at hn; omega) he
  refine ⟨hf,h.restrict (fun j hj => hkeep j ?_),fun i => hval i (by simp)⟩
  intro i _
  unfold layout
  omega


def prepare (n M E F Λ : ℕ) : NatProgram :=
  UniformDedup.program 0 (M*n) n M ++ uniformPauliRank n M 0 (rankBase n M) ++
    arguments n M E F Λ

def preparationCost (n M : ℕ) := UniformDedup.work n M + rankBudget n M + 6*7

lemma prepare_cost (n M E F Λ : ℕ) :
    cost (prepare n M E F Λ) ≤ preparationCost n M := by
  rw [prepare,cost_append,cost_append]
  exact Nat.add_le_add (Nat.add_le_add
    (UniformDedup.program_cost (packed_spec (fun _ : Fin M => pauliId n)) (M*n))
    (uniformPauliRank_cost _ _ _ _)) (arguments_cost _ _ _ _ _)

theorem prepare_spec (hp : pauliMemSpec P 0 m) (E F Λ : ℕ) (hn : schedAt n M ≤ N) :
    let p := prepare n M E F Λ
    Fits N (bound n M E F Λ) p m ∧ Ranked P (run p m) ∧
    ∀ i, run p m (layout n M i) = (params P E F Λ).read i := by
  let t := run (UniformDedup.program 0 (M*n) n M) m
  have hb : argsAt n M ≤ N := (Nat.le_add_right _ _).trans hn
  have hf := (UniformDedup.program_spec hp (by simp : 0+M*n ≤ M*n)).1
  have hu : Unique P t := dedup_unique hp
  obtain ⟨hg,hkeep,hr,hd⟩ := uniformPauliRank_spec hu.input
    (show 0+M*n ≤ rankBase n M by rw [Nat.zero_add]; exact rankBase_ge) hb
    (show max 4 (M+1) ≤ bound n M E F Λ by unfold bound; omega)

  have hres : Ranked P (run (uniformPauliRank n M 0 (rankBase n M)) t) :=
    ⟨hu.restrict hkeep,hr,hd⟩
  obtain ⟨ha,hfinal,hread⟩ := arguments_spec hres E F Λ hn
  simp only [prepare,fits_append,run_append]
  exact ⟨⟨⟨extend hf (args_ge.trans hb) (by unfold bound; omega), hg⟩, ha⟩,hfinal,hread⟩

def program (n M E F Λ : ℕ) : NatProgram :=
  prepare n M E F Λ ++
    Schedule.program (layout n M) (schedAt n M) (bound n M E F Λ)

def cells (n M : ℕ) := schedAt n M + 24
def power (n M E F Λ : ℕ) := (bound n M E F Λ)^Schedule.degree
def work (n M E F Λ : ℕ) := preparationCost n M + power n M E F Λ

theorem program_cost (n M E F Λ : ℕ) : cost (program n M E F Λ) ≤ work n M E F Λ := by
  rw [program,cost_append]
  exact Nat.add_le_add (prepare_cost _ _ _ _ _)
    (Schedule.program_cost _ _ _ (by unfold bound; omega))

lemma bound_le_power : bound n M E F Λ ≤ power n M E F Λ := by
  have h : 1 ≤ bound n M E F Λ := by unfold bound; omega
  exact le_self_pow₀ h (by unfold Schedule.degree; omega)


structure Ready (P : Fin M → PauliString n) (E F Λ : ℕ) (m : ℕ → ℕ) : Prop extends Ranked P m where
  args : ∀ i, m (layout n M i) = (params P E F Λ).read i
  values : ∀ i : Fin 24, m (schedAt n M + i.val) = Schedule.output (params P E F Λ) i

theorem program_spec (P : Fin M → PauliString n) (E F Λ : ℕ) :
    let p := program n M E F Λ
    Fits (cells n M) (2^(power n M E F Λ)) p (packed P) ∧
    Ready P E F Λ (run p (packed P)) := by
  let N := cells n M
  let B := bound n M E F Λ
  let t := run (prepare n M E F Λ) (packed P)
  have hn : schedAt n M ≤ N := Nat.le_add_right _ _
  obtain ⟨hf,hr,ha⟩ := prepare_spec (packed_spec P) E F Λ hn
  have hv := valid P E F Λ
  have hl : ∀ i, layout n M i < schedAt n M := fun i => Nat.add_lt_add_left i.isLt _
  have ht : ∀ i, t i ≤ B := bounded hf (fun i =>
    (packed_lt P i).le.trans ((by decide : 4 ≤ 65536).trans hv.big))
  obtain ⟨hg,hkeep,hout⟩ := Schedule.program_spec (layout n M) t hv hl ha
    (fun i _ => ht i) (le_refl (cells n M))
  simp only [program,fits_append,run_append]
  exact ⟨⟨extend hf le_rfl (bound_le_power.trans Nat.lt_two_pow_self.le),hg⟩,
    ⟨hr.restrict (fun j hj => hkeep j (hj.trans_le (Nat.le_add_right _ _))),
      fun i => (hkeep _ (hl i)).trans (ha i),hout⟩⟩


lemma Ready.congr {t : ℕ → ℕ} (h : Ready P E F Λ m)
    (he : ∀ j < cells n M, t j = m j) : Ready P E F Λ t := by
  have ha : argsAt n M ≤ cells n M := by unfold cells schedAt; omega
  refine ⟨h.toRanked.restrict (fun j hj => he j (hj.trans_le ha)),fun i => ?_,fun i => ?_⟩
  · exact (he _ (by unfold layout cells schedAt; omega)).trans (h.args i)
  · exact (he _ (Nat.add_lt_add_left i.isLt _)).trans (h.values i)

def bits (n M E F Λ : ℕ) := cells n M + power n M E F Λ + 1

def compiled (n M E F Λ : ℕ) :=
  NatProgram.compile (work n M E F Λ) (cells n M) (bits n M E F Λ) (program n M E F Λ)

def initial (P : Fin M → PauliString n) (E F Λ : ℕ) :=
  sramInitState (work n M E F Λ + 1) (cells n M) (bits n M E F Λ)
    (fun i => sramWrap _ (packed P i.val))

def final (P : Fin M → PauliString n) (E F Λ : ℕ) (cs : ℕ → Bool) (j : ℕ) :=
  ((sramFinalState (compiled n M E F Λ) cs (initial P E F Λ)).readMemNat j).val


/-- End-to-end structural execution on the public inputs. No memory words
other than the original packed Pauli list are supplied to the program. -/
theorem compiled_spec (P : Fin M → PauliString n) (E F Λ : ℕ) (cs : ℕ → Bool) :
    let p := compiled n M E F Λ
    Ready P E F Λ (final P E F Λ cs) ∧
    sramMaxCoins p = 0 ∧ NatExpr.syntaxNodes p ≤ 7*work n M E F Λ + 1 ∧
    sramWorstBitOps p ≤ work n M E F Λ *
      (40 * (sramAddrWidth (cells n M) + bits n M E F Λ + 1)^2) := by
  let N := cells n M
  let W := bits n M E F Λ
  let R := work n M E F Λ
  let q := program n M E F Λ
  obtain ⟨hf,h⟩ := program_spec P E F Λ
  have hc := program_cost n M E F Λ
  have hw : N < 2^W := Nat.lt_of_le_of_lt (by unfold N W bits; omega) Nat.lt_two_pow_self
  have hh : 2^power n M E F Λ < 2^W :=
    Nat.pow_lt_pow_right (by decide) (by unfold W bits; omega)
  have hx (j : ℕ) (hj : j < N) : ((initial P E F Λ).readMemNat j).val = packed P j := by
    have hn : 0 < N := Nat.zero_lt_of_lt hj
    have hp := (packed_lt P j).trans_le (show 4 ≤ 2^W by unfold N cells at hw; omega)
    change ((sramInitState (R+1) N W (fun i => sramWrap W (packed P i.val))).readMemNat j).val = _
    simp only [sramInitState,SRamState.readMemNat,dite_eq_left hn,
      Nat.mod_eq_of_lt hj,sramWrap,Nat.mod_eq_of_lt hp]

  have he := compile_spec q _ cs (initial P E F Λ) hx hf hc hw hh
  obtain ⟨hz,hcost⟩ := compile_cost q R N W
  exact ⟨h.congr he,hz,(compile_nodes q R N W).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hc) 1),
    hcost.trans (Nat.mul_le_mul hc (NatExpr.unitCost_le N W))⟩

end WUP.PauliTomography.UniformPublic
