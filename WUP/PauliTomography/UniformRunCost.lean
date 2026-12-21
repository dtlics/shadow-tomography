import WUP.PauliTomography.UniformRestore
import WUP.PauliTomography.UniformPilotTyped
import WUP.PauliTomography.UniformDirectShot
import WUP.PauliTomography.UniformPublicCost

/-! Costs of the programs surrounding one invocation of the voting loop.
Charge all initial register and memory bits, even when a frame is reused,
and one copy of each program's syntax. -/
namespace WUP.PauliTomography.UniformPublic
open WUP.Foundations UniformPilot
set_option maxHeartbeats 1500000

def ramCharge {R N W : ℕ} (p : SRamProg R N W) :=
  sramWorstBitOps p + NatExpr.syntaxNodes p + (R+N)*W

def pilotCost (n L e V : ℕ) :=
  let N := frameSize n L V 0
  ramCharge (UniformPilot.machine n L e V 0 (L*n) (pBase n L V 0) N) +
    ∑ i : Fin L, ramCharge (signedMachine n L V i.val)

def finishCost (n L e V T : ℕ) :=
  ramCharge (postMachine n L e V T 0 (L*n) (vBase n L V) (pBase n L V T)
    (aBase n L V T) (frameSize n L V T))

def restoreCost (M L D : ℕ) :=
  ∑ i : Fin M, ramCharge (gather (L+1+M) (restoreBus M L D) (L+1+i.val))

def directCost (n L K : ℕ) :=
  L*(K*(ramCharge (UniformDirect.shotProgram n (UniformDirect.parity n)) +
      ∑ i : Fin n, ramCharge (UniformDirect.shotProgram n (UniformDirect.dispatch i))) +
    ramCharge (UniformDirect.machine K))

def ownCost (n M L e V T K : ℕ) :=
  pilotCost n L e V + finishCost n L e V T + restoreCost M L (2^e) +
  directCost n L K + restoreCost M L K

def ramBudget (r N w : ℕ) :=
  r*(40*(N+w+2)^2) + (7*r+2) + (r+1+N)*w

private theorem sum_le {m x : ℕ} {f : Fin m → ℕ} (h : ∀ i, f i ≤ x) :
    ∑ i, f i ≤ m*x := by
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i)

theorem pilotCost_le (n L e V : ℕ) :
    let N := frameSize n L V 0
    pilotCost n L e V ≤ ramBudget (regs n L V) N (width N e V) +
      L * ramBudget (signedRegs n V) N (signedWidth N V) := by
  intro N
  apply Nat.add_le_add
  · obtain ⟨_,ha,hb⟩ := machine_cost n L e V 0 (L*n) (pBase n L V 0) N
    exact Nat.add_le_add_right (Nat.add_le_add hb (ha.trans (by omega))) _
  · refine sum_le fun i => ?_
    obtain ⟨_,ha,hb⟩ := signed_cost n L V i.val
    exact Nat.add_le_add_right (Nat.add_le_add ha hb) _

theorem finishCost_le (n L e V T : ℕ) :
    let N := frameSize n L V T
    finishCost n L e V T ≤ ramBudget (postRegs n L V T) N (postWidth N e V T) := by
  intro N
  obtain ⟨_,ha,hb⟩ := postMachine_cost n L e V T 0 (L*n) (vBase n L V)
    (pBase n L V T) (aBase n L V T) N
  exact Nat.add_le_add_right (Nat.add_le_add hb (ha.trans (by omega))) _

theorem restoreCost_le (M L D : ℕ) :
    let N := L+1+M
    let W := restoreBus M L D
    restoreCost M L D ≤ M*(6*sramMemOpCost N W + 5 + (1+N)*W) := by
  intro N W
  refine sum_le fun i => ?_
  exact Nat.add_le_add_right (Nat.add_le_add
    (gather_cost N W (L+1+i.val)).2 (le_refl 5)) _

private theorem ram_le (e : NatExpr) (r N W : ℕ) (he : e.size ≤ r) :
    ramCharge (e.compile r N W 0) ≤ ramBudget r N W := by
  obtain ⟨_,ho,hs⟩ := e.compile_resources r N W 0
  have ha : sramAddrWidth N ≤ N+1 := by
    have : Nat.clog 2 N ≤ N := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    unfold sramAddrWidth; omega
  refine Nat.add_le_add_right (Nat.add_le_add (ho.trans (Nat.mul_le_mul he ?_))
    (hs.trans (by omega))) _
  exact (NatExpr.unitCost_le _ _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

theorem directCost_le (n L K : ℕ) :
    let S := ramBudget (UniformDirect.shotRegs n) (2*n) (UniformDirect.shotWidth n)
    directCost n L K ≤ L*(K*(S+n*S) + ramBudget (UniformDirect.regs K) K (UniformDirect.width K)) := by
  intro S
  refine Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add ?_
    (sum_le fun i => ?_))) ?_)
  · exact ram_le _ _ _ _ (UniformDirect.parity_size n)
  · exact ram_le _ _ _ _ (UniformDirect.dispatch_size i)
  · exact ram_le _ _ _ _ (UniformDirect.tally_size K)

private structure Scale where
  U : ℕ
  n : ℕ
  M : ℕ
  L : ℕ
  e : ℕ
  V : ℕ
  T : ℕ
  K : ℕ
  hn : n ≤ U
  hM : M ≤ U
  hL : L ≤ U
  he : 2^e ≤ U
  hV : V ≤ U
  hT : T ≤ U
  hK : K ≤ U

private abbrev small := FitsPoly Scale.U
private theorem C (a : ℕ) : small fun _ => a := FitsPoly.const _ a
private theorem B {r N W : Scale → ℕ} (hr : small r) (hn : small N) (hw : small W) :
    small fun i => ramBudget (r i) (N i) (W i) :=
  ((hr.mul ((C 40).mul (((hn.add hw).add (C 2)).pow 2))).add
    (((C 7).mul hr).add (C 2))).add ((((hr.add (C 1)).add hn)).mul hw)

private theorem expPoly : small fun i => 2^i.e :=
  (FitsPoly.self _).mono Scale.he
private theorem ePoly : small Scale.e :=
  expPoly.mono fun _ => Nat.lt_two_pow_self.le
private theorem nPoly : small Scale.n := (FitsPoly.self _).mono Scale.hn
private theorem MPoly : small Scale.M := (FitsPoly.self _).mono Scale.hM
private theorem LPoly : small Scale.L := (FitsPoly.self _).mono Scale.hL
private theorem VPoly : small Scale.V := (FitsPoly.self _).mono Scale.hV
private theorem TPoly : small Scale.T := (FitsPoly.self _).mono Scale.hT
private theorem KPoly : small Scale.K := (FitsPoly.self _).mono Scale.hK

private theorem framePoly {t : Scale → ℕ} (ht : small t) :
    small fun i => frameSize i.n i.L i.V (t i) :=
  ((((LPoly.mul nPoly).add (VPoly.mul ((C 2).mul nPoly))).add
    (ht.mul ((C 2).mul LPoly))).add ((C 3).mul LPoly)).add LPoly

private theorem regsPoly : small fun i => regs i.n i.L i.V :=
  ((C 3).mul LPoly).mul ((C 12).add (VPoly.mul ((C 3).add ((C 25).mul nPoly))))

private theorem widthPoly {N : Scale → ℕ} (hn : small N) :
    small fun i => width (N i) i.e i.V :=
  ((hn.add ((C 2).mul ePoly)).add VPoly).add (C 5)

private theorem pilotPoly : small fun i => pilotCost i.n i.L i.e i.V := by
  have N := framePoly (C 0)
  have r := (C 5).add (VPoly.mul ((C 3).add ((C 25).mul nPoly)))
  have w := N.add ((C 4).mul (VPoly.add (C 1)))
  exact ((B regsPoly N (widthPoly N)).add (LPoly.mul (B r N w))).mono
    fun i => pilotCost_le i.n i.L i.e i.V

private theorem finishPoly : small fun i => finishCost i.n i.L i.e i.V i.T := by
  have N := framePoly TPoly
  have r := regsPoly.add (LPoly.mul ((C 14).add ((C 12).mul TPoly)))
  have w := ((widthPoly N).add TPoly).add (C 2)
  exact (B r N w).mono fun i => finishCost_le i.n i.L i.e i.V i.T

private theorem restorePoly {d : Scale → ℕ} (hd : small d) :
    small fun i => restoreCost i.M i.L (d i) := by
  have N := (LPoly.add (C 1)).add MPoly
  have W := N.add ((C 2).mul hd)
  exact (MPoly.mul ((((C 6).mul (N.mem W)).add (C 5)).add (((C 1).add N).mul W))).mono
    fun i => restoreCost_le i.M i.L (d i)

private theorem directPoly : small fun i => directCost i.n i.L i.K := by
  have S := B (((C 16).mul nPoly).add (C 16)) ((C 2).mul nPoly)
    (((C 3).mul nPoly).add (C 8))
  have D := B ((C 3).add ((C 4).mul KPoly)) KPoly (((C 2).mul KPoly).add (C 2))
  exact (LPoly.mul ((KPoly.mul (S.add (nPoly.mul S))).add D)).mono
    fun i => directCost_le i.n i.L i.K

theorem ownCost_poly : ∃ A d : ℕ, ∀ U n M L e V T K : ℕ,
    n ≤ U → M ≤ U → L ≤ U → 2^e ≤ U → V ≤ U → T ≤ U → K ≤ U →
    ownCost n M L e V T K ≤ A*(U+1)^d := by
  obtain ⟨A,d,h⟩ := (((pilotPoly.add finishPoly).add (restorePoly expPoly)).add directPoly).add
    (restorePoly KPoly)
  exact ⟨A,d,fun U n M L e V T K hn hM hL he hV hT hK =>
    h ⟨U,n,M,L,e,V,T,K,hn,hM,hL,he,hV,hT,hK⟩⟩

end WUP.PauliTomography.UniformPublic
