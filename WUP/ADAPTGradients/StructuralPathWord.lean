import WUP.ADAPTGradients.StructuralPathArithmetic
import WUP.Foundations.BitCost

/-! Bit-level path readout. Each branch digit is encoded by its two binary
digits. Pauli letters use symplectic coordinates and phases use two bits
for the negative sign and the imaginary unit, respectively. -/

namespace WUP.ADAPTGradients
noncomputable section
open WUP.Foundations

set_option maxHeartbeats 900000

namespace PathWord

def letter (x z : Bool) : Pauli1 :=
  if x then (if z then .Y else .X) else (if z then .Z else .I)

def mulBit (p q : Pauli1) : BitComp Pauli1 :=
  (bXor (pauli1XBool p) (pauli1XBool q)).bind fun x =>
    (bXor (pauli1ZBool p) (pauli1ZBool q)).map (letter x)

lemma mulBit_val (p q : Pauli1) : (mulBit p q).val = pauli1Mul p q := by
  cases p <;> cases q <;> rfl

def pairBit (p q u v : Pauli1) : BitComp Bool :=
  (pauli1EqBit p u).bind fun a =>
    (pauli1EqBit q v).bind fun b => bAnd a b

def phaseBit (p q : Pauli1) : BitComp (Bool × Bool) :=
  (pairBit p q .Y .X).bind fun a =>
  (pairBit p q .Z .Y).bind fun b =>
  (pairBit p q .X .Z).bind fun c =>
  (bOr a b).bind fun ab =>
  (bOr ab c).bind fun neg =>
  (pauli1SympBit p q).map fun im => (neg, im)

def decode (a : Bool × Bool) : ℂ :=
  (if a.1 then -1 else 1) * (if a.2 then Complex.I else 1)

lemma phaseBit_val (p q : Pauli1) :
    decode (phaseBit p q).val = pauli1MulPhase p q := by
  cases p <;> cases q <;>
    simp [phaseBit, pairBit, pauli1EqBit_val, pauli1SympBit, bOr, bAnd, bXor,
      pauli1XBool, pauli1ZBool, decode, pauli1MulPhase]

def combine (a b : Bool × Bool) : BitComp (Bool × Bool) :=
  (bAnd a.2 b.2).bind fun carry =>
  (bXor a.1 b.1).bind fun s =>
  (bXor s carry).bind fun neg =>
  (bXor a.2 b.2).map fun im => (neg, im)

lemma combine_val (a b : Bool × Bool) :
    decode (combine a b).val = decode a * decode b := by
  rcases a with ⟨a,c⟩
  rcases b with ⟨b,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [decode, combine, bAnd, bXor, Complex.I_mul_I]

def phase {n : ℕ} (P Q : PauliString n) : BitComp (Bool × Bool) :=
  BitComp.iter n (false,false) fun i a =>
    (phaseBit (P i) (Q i)).bind (combine a)

lemma phase_val : ∀ {n : ℕ} (P Q : PauliString n),
    decode (phase P Q).val = pauliMulPhase P Q
  | 0, _, _ => by simp [phase, BitComp.iter, decode, pauliMulPhase]
  | n+1, P, Q => by
    simp only [phase, BitComp.iter, BitComp.bind_val, combine_val, phaseBit_val]
    have ih := phase_val (n := n) (fun i => P i.castSucc) (fun i => Q i.castSucc)
    unfold phase pauliMulPhase at ih
    rw [ih, pauliMulPhase, Fin.prod_univ_castSucc]

lemma phase_steps {n : ℕ} (P Q : PauliString n) : (phase P Q).steps ≤ n*42 :=
  BitComp.iter_steps_le _ _ _ _ fun _ _ => le_rfl

lemma phase_sign {n : ℕ} (P Q : PauliString n) (h : pauliSymplectic P Q = 1) :
    (if (phase P Q).val.1 then (-1:ℝ) else 1) = pauliAntiSign P Q := by
  have ha := (pauliAntiSign_spec h).1
  unfold pauliAntiSign at *
  rw [← phase_val] at ha ⊢
  generalize (phase P Q).val = a at *
  rcases a with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [decode, Complex.mul_re] at *

def times {n : ℕ} (P Q : PauliString n) : BitComp (PauliString n) :=
  BitComp.mapFin n fun i => mulBit (P i) (Q i)

lemma times_val {n : ℕ} (P Q : PauliString n) : (times P Q).val = pauliMul P Q := by
  funext i
  rw [times, BitComp.mapFin_val, mulBit_val]
  rfl

lemma times_steps {n : ℕ} (P Q : PauliString n) : (times P Q).steps ≤ n*2 :=
  BitComp.mapFin_steps_le _ _ _ fun _ => le_rfl

/-- The high digit selects sine versus cosine, the low digit flips the sign. -/
def step {n : ℕ} (P : PauliString n) (d : Fin 4) (s : PauliString n × Bool) :
    BitComp (PauliString n × Bool) :=
  (pauliStrSympBit n P s.1).bind fun anti =>
  (bAnd anti (decide (2 ≤ d.val))).bind fun sine =>
  (bAnd anti (decide (d.val % 2 = 1))).bind fun flip =>
  (bXor s.2 flip).bind fun sign =>
  if sine then
    (times P s.1).bind fun out =>
    (phase P s.1).bind fun ph =>
    (bXor sign ph.1).map fun t => (out,t)
  else BitComp.pure (s.1, sign)

lemma step_steps {n : ℕ} (P : PauliString n) (d : Fin 4) (s : PauliString n × Bool) :
    (step P d s).steps ≤ 100*n+20 := by
  have h₁ := pauliStrSympBit_steps_le n P s.1
  have h₂ := times_steps P s.1
  have h₃ := phase_steps P s.1
  simp only [step, BitComp.bind_steps, bAnd, bXor]
  split <;> simp only [BitComp.bind_steps, BitComp.map_steps, BitComp.pure_steps] <;> omega

end PathWord
open PathWord

variable {n M : ℕ} {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ}
    {r : Fin M → ℝ} {δ_a : ℝ} (ap : FinitePathApprox Q θ h r δ_a)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)

lemma pathStepBits_spec (b : ℕ) (i : Fin M) (d : Fin 4)
    (s : PauliString n × Bool) (st : PauliPathState n M)
    (hp : s.1 = st.pauli) (hs : (if s.2 then (1:ℝ) else -1) = st.sign) :
    (step (Q i) d s).val.1 = (finitePathStep4 ap hr_lo hr_hi b i d st).pauli ∧
    (if (step (Q i) d s).val.2 then (1:ℝ) else -1) =
      (finitePathStep4 ap hr_lo hr_hi b i d st).sign := by
  have ha := pauliStrSympBit_val n (Q i) st.pauli
  simp only [step, BitComp.bind_val, hp, finitePathStep4]
  cases hh : (pauliStrSympBit n (Q i) st.pauli).val
  · rw [hh] at ha
    have hz : pauliSymplectic (Q i) st.pauli = 0 := ha.symm
    simp [hz, bAnd, bXor, hs]
  · rw [hh] at ha
    have ho : pauliSymplectic (Q i) st.pauli = 1 := ha.symm
    have hn : pauliSymplectic (Q i) st.pauli ≠ 0 := by rw [ho]; decide
    have ht := phase_sign (Q i) st.pauli ho
    simp only [if_neg hn]
    fin_cases d <;>
      norm_num [bAnd, bXor, BitComp.bind_val, BitComp.map_val, BitComp.pure_val,
        times_val, ← hs, ← ht] <;>
      cases s.2 <;> cases (phase (Q i) st.pauli).val.1 <;> norm_num

def pathPrefixBits (Q : Fin M → PauliString n) (j : Fin M) :
    (k : ℕ) → (j.val + 1 + k ≤ M) → (Fin k → Fin 4) → BitComp (PauliString n × Bool)
  | 0, _, _ => BitComp.pure (Q j, true)
  | k+1, hk, a =>
    (pathPrefixBits Q j k (by omega) (fun i => a i.castSucc)).bind
      (step (Q ⟨j.val+1+k, by omega⟩) (a (Fin.last k)))

theorem pathPrefixBits_spec (b : ℕ) (j : Fin M) (k : ℕ) (hk : j.val + 1 + k ≤ M)
    (a : Fin k → Fin 4) :
    (pathPrefixBits Q j k hk a).val.1 = (finitePathEval4 ap hr_lo hr_hi b j k hk a).pauli ∧
    (if (pathPrefixBits Q j k hk a).val.2 then (1:ℝ) else -1) =
      (finitePathEval4 ap hr_lo hr_hi b j k hk a).sign ∧
    (pathPrefixBits Q j k hk a).steps ≤ k*(100*n+20) := by
  induction k with
  | zero => simp [pathPrefixBits, finitePathEval4]
  | succ k ih =>
    obtain ⟨hp,hs,hc⟩ := ih (by omega) (fun i => a i.castSucc)
    have ht := pathStepBits_spec ap hr_lo hr_hi b ⟨j.val+1+k, by omega⟩
      (a (Fin.last k)) _ _ hp hs
    rw [pathPrefixBits, finitePathEval4, BitComp.bind_val, BitComp.bind_steps, Nat.succ_mul]
    exact ⟨ht.1,ht.2,Nat.add_le_add hc (step_steps _ _ _)⟩

def pathOutputBits (Q : Fin M → PauliString n) (j : Fin M)
    (bc : (Fin (M - 1 - j.val) → Fin 4) × Bool) : BitComp (PauliString n × Bool) :=
  (pathPrefixBits Q j (M - 1 - j.val) (by omega) bc.1).bind fun s =>
    (bEq s.2 bc.2).map fun pos => (s.1,pos)

theorem pathOutputBits_spec (b : ℕ) (j : Fin M)
    (bc : (Fin (M - 1 - j.val) → Fin 4) × Bool) :
    (pathOutputBits Q j bc).val.1 = finitePathPauli4 ap hr_lo hr_hi b j bc ∧
    (if (pathOutputBits Q j bc).val.2 then (1:ℝ) else -1) =
      finitePathSign4 ap hr_lo hr_hi b j bc ∧
    (pathOutputBits Q j bc).steps ≤ M*(100*n+20)+2 := by
  obtain ⟨hp,hs,hc⟩ := pathPrefixBits_spec ap hr_lo hr_hi b j (M - 1 - j.val) (by omega) bc.1
  refine ⟨hp,?_,Nat.add_le_add (hc.trans (Nat.mul_le_mul_right _ (by omega))) le_rfl⟩
  simp only [pathOutputBits, BitComp.bind_val, BitComp.map_val, bEq_val, finitePathSign4, ← hs]
  cases bc.2 <;> cases (pathPrefixBits Q j (M - 1 - j.val) (by omega) bc.1).val.2 <;> norm_num

end
end WUP.ADAPTGradients

