import WUP.PauliTomography.UniformPilotFrames

/-! The pilot/answer SRAM programs applied to typed measurement records. -/
namespace WUP.PauliTomography.UniformPilot
open WUP.Foundations NatExpr
set_option maxHeartbeats 1000000

variable {n M V T : ℕ} (P : Fin M → PauliString n)
    (outs : Fin V → Fin n → Qubit × Qubit) (e : ℕ)
    (votes : Fin T → Fin M → Option Bool)

def answers (i : Fin M) :=
  let N := frameSize n M V T
  let st := init P outs votes (postRegs n M V T + 1) N (postWidth N e V T)
  let pr := postMachine n M e V T 0 (M*n) (vBase n M V) (pBase n M V T) (aBase n M V T) N
  ((sramFinalState pr (fun _ => false) st).readMemNat (aBase n M V T+i.val)).val

theorem answers_spec (hV : 0 < V) (i : Fin M) :
    answers P outs e votes i ≤ 2*2^e ∧
    UniformPublic.decodeWords (2^e) (answers P outs e votes) i =
      if detPilotActive e (bellTallyRat hV (P i) outs) = false then 0 else
        (if (Finset.univ.filter fun t => votes t i = some false).card ≤
           (Finset.univ.filter fun t => votes t i = some true).card then (1:ℝ) else -1) *
          ((2:ℝ)^(-(e:ℤ)) * (((pilotMagNat e V (bellTallyInt (P i) outs):ℕ):ℤ):ℝ)) := by
  let N := frameSize n M V T
  let st := init P outs votes (postRegs n M V T + 1) N (postWidth N e V T)
  have hw : 4 ≤ 2^postWidth N e V T := by
    change 2^2 ≤ _
    exact Nat.pow_le_pow_right (by decide) (by unfold postWidth; omega)
  obtain ⟨hl,hb,hv⟩ := init_spec P outs votes (N := N)
    (by unfold N frameSize aBase; omega) hw (postRegs n M V T + 1)
  obtain ⟨hle,he⟩ := postMachine_spec (e := e) st (fun _ => false) hV hl hb hv
    (by dsimp only [pBase,vBase]; omega) (by dsimp only [pBase,vBase]; omega) le_rfl
    (answers := aBase n M V T) le_rfl le_rfl i
  have ha : answers P outs e votes i ≤ 2*2^e := hle
  refine ⟨ha,?_⟩
  rw [UniformPublic.decodeWords,min_eq_left ha,Nat.cast_pow,Nat.cast_ofNat]
  exact he

def blank : Fin 0 → Fin M → Option Bool := fun j => Fin.elim0 j

def mask (i : Fin M) : Bool :=
  let N := frameSize n M V 0
  let st := init P outs blank (regs n M V+1) N (width N e V)
  let pr := machine n M e V 0 (M*n) (pBase n M V 0) N
  decide (((sramFinalState pr (fun _ => false) st).readMemNat
    (pBase n M V 0+i.val)).val = 1)

theorem mask_spec (hV : 0 < V) :
    mask P outs e = fun i => detPilotActive e (bellTallyRat hV (P i) outs) := by
  let N := frameSize n M V 0
  let st := init P outs blank (regs n M V+1) N (width N e V)
  have hw : 4 ≤ 2^width N e V := by
    change 2^2 ≤ _
    exact Nat.pow_le_pow_right (by decide) (by unfold width; omega)
  obtain ⟨hl,hb,_⟩ := init_spec P outs blank (N := N)
    (by unfold N frameSize aBase; omega) hw (regs n M V+1)
  funext i
  have he := (machine_spec (e := e) (out := pBase n M V 0) st (fun _ => false) hV hl hb
    (by dsimp only [pBase,vBase]; omega) (by dsimp only [pBase,vBase]; omega)
    (by unfold N frameSize aBase; omega)).2 i 0
  simp only [target,Fin.val_zero,zero_mul,zero_add,↓reduceIte] at he
  exact (congrArg (fun j : ℕ => decide (j = 1)) he).trans (by
    cases detPilotActive e (bellTallyRat hV (P i) outs) <;> rfl)

def signedRegs (n V : ℕ) := 5+V*(3+25*n)
def signedWidth (N V : ℕ) := N+4*(V+1)

def signedMachine (n M V i : ℕ) :=
  let N := frameSize n M V 0
  (UniformRatio.tally n (0+i*n) V (M*n)).compile (signedRegs n V) N (signedWidth N V)

theorem signed_cost (n M V i : ℕ) :
    let N := frameSize n M V 0
    let A := signedMachine n M V i
    sramMaxCoins A = 0 ∧
    sramWorstBitOps A ≤ signedRegs n V * (40 * (N+signedWidth N V+2)^2) ∧
    NatExpr.syntaxNodes A ≤ 7*signedRegs n V+2 :=
  RatExpr.cost_poly _ _ _ _ (UniformRatio.tally_bounds ..).1

def params (hV : 0 < V) (i : Fin M) : RatPair :=
  let N := frameSize n M V 0
  let R := signedRegs n V
  let st := init P outs blank (R+1) N (signedWidth N V)
  let s := sramFinalState (signedMachine n M V i.val) (fun _ => false) st
  ⟨((s.regs (slot R 0)).val : ℤ) - ((s.regs (slot R 1)).val : ℤ),
    4*V, Nat.mul_pos (by decide) hV⟩

theorem params_spec (hV : 0 < V) :
    params P outs hV = fun i => bellTallyRat hV (P i) outs := by
  let N := frameSize n M V 0
  let R := signedRegs n V
  let W := signedWidth N V
  let st := init P outs blank (R+1) N W
  have ht : W < 2^W := Nat.lt_two_pow_self
  have hw : 4 ≤ 2^W := by dsimp only [W, signedWidth] at ht ⊢; omega
  obtain ⟨hl,hb,_⟩ := init_spec P outs blank (N := N)
    (by unfold N frameSize aBase; omega) hw (R+1)
  funext i
  obtain ⟨hr,hp⟩ := UniformRatio.tally_spec hV (pauliRow_of_memSpec hl i) hb
  obtain ⟨hs,ha⟩ := UniformRatio.tally_bounds n (0+i.val*n) V (M*n)
  have hN : max (0+i.val*n+n) (M*n+V*(2*n)) ≤ N := by
    have h := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at h
    unfold N frameSize aBase pBase vBase
    omega
  have hW : N < 2^W ∧ 4*(V+1) < 2^W ∧ 1 ≤ W := by dsimp only [W, signedWidth] at ht ⊢; omega
  have hh := RatExpr.compile_bounded (R := R) _ _ (fun _ => false) st (fun _ _ => rfl) hs
    hW.2.2 (ha.trans_lt (hN.trans_lt hW.1)) (hp.trans_lt hW.2.1) hr
  exact congrArg (fun s => RatPair.mk s (4*V) (Nat.mul_pos (by decide) hV)) hh.2.2.1

end WUP.PauliTomography.UniformPilot
