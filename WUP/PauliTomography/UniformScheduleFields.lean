import WUP.PauliTomography.UniformScheduleCode

/-! Power exponents for the public selector. -/
namespace WUP.PauliTomography.Schedule
set_option maxHeartbeats 1800000
namespace Valid
variable {p : Public} {W : ℕ}
lemma n_le (v : Valid p W) : p.n ≤ W := v.small 0
lemma M_le (v : Valid p W) : p.M ≤ W := v.small 1
lemma d_le (v : Valid p W) : p.d ≤ W := v.small 2
lemma ε_le (v : Valid p W) : p.εExp ≤ W := v.small 3
lemma sq (v : Valid p W) : 65536 * W ≤ W^2 := by
  rw [pow_two]; exact Nat.mul_le_mul_right _ v.big

private lemma clog_le (b m : ℕ) (hb : 2 ≤ b) : Nat.clog b m ≤ m :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb _))

private lemma overshoot {b : ℕ} (hb : 1 < b) (m : ℕ) :
    b ^ Nat.clog b m ≤ b*m + 1 := by
  by_cases h : Nat.clog b m = 0
  · rw [h,pow_zero]; omega
  have hprev : ¬ m ≤ b^(Nat.clog b m - 1) := by
    rw [← Nat.clog_le_iff_le_pow hb]
    omega
  have he : b ^ Nat.clog b m = b * b ^ (Nat.clog b m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [he]
  exact (Nat.mul_le_mul_left b (show b^(Nat.clog b m-1) ≤ m by omega)).trans (by omega)

lemma h_le (v : Valid p W) : p.h ≤ W^2 := by
  unfold Public.h hExp
  have := clog_le 4 (max 16 (Nat.clog 2 (1+p.d))) (by decide)
  have := clog_le 2 (1+p.d) (by decide)
  have := v.n_le; have := v.M_le; have := v.d_le; have := v.ε_le
  have := v.sq; have := v.big
  omega

lemma j_le (v : Valid p W) : jExp p.M ≤ W^2 := by
  unfold jExp
  have := clog_le 4 (Nat.clog 2 (2*max 2 p.M + 2)) (by decide)
  have := clog_le 2 (2*max 2 p.M+2) (by decide)
  have := v.n_le; have := v.M_le; have := v.d_le; have := v.ε_le
  have := v.sq; have := v.big
  omega

lemma J_le (v : Valid p W) : 8*p.J ≤ W^2 := by
  unfold Public.J jExp
  have := overshoot (by decide : 1 < 4) (Nat.clog 2 (2*max 2 p.M+2))
  have := clog_le 2 (2*max 2 p.M+2) (by decide)
  have := v.n_le; have := v.M_le; have := v.d_le; have := v.ε_le
  have := v.sq; have := v.big
  omega

lemma a_le (v : Valid p W) : p.a ≤ W^2 := by
  unfold Public.a

  have := v.n_le; have := v.M_le; have := v.d_le; have := v.ε_le
  have := v.sq; have := v.big
  omega

lemma k_le (v : Valid p W) : Nat.clog 2 (p.n+1) - 3 ≤ W^2 := by
  have := clog_le 2 (p.n+1) (by decide)
  have := v.n_le; have := v.M_le; have := v.d_le; have := v.ε_le
  have := v.sq; have := v.big
  omega

lemma t_le (v : Valid p W) : p.t ≤ W^2 := by
  unfold Public.t strength Public.a Public.m Public.h hExp
  rw [← pow_mul, mul_comm _ 2, pow_mul, show (2:ℕ)^2 = 4 by decide]
  have := overshoot (by decide : 1 < 4) (max 16 (Nat.clog 2 (1+p.d)))
  have := clog_le 2 (1+p.d) (by decide)
  have := clog_le 2 (2*p.M) (by decide)
  have := v.n_le; have := v.M_le; have := v.d_le; have := v.ε_le
  have := v.sq; have := v.big
  omega


lemma l_le (v : Valid p W) : p.ℓ ≤ W^2 := by
  have hk : p.k ≤ 2^(W+1) := by
    unfold Public.k bins
    have := clog_le 2 (p.n+1) (by decide)
    have := v.n_le
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hm : p.m ≤ 2^(W+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (v.M_le.trans Nat.lt_two_pow_self.le)
  have hu : p.m * 2^6195 ≤ 2^(W+1+6195) := by
    rw [pow_add]; exact Nat.mul_le_mul_right _ hm
  have hk' := hk.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right (W+1) 6195))
  have hc : Nat.clog 2 ((p.m * 2^6195 + p.k - 1) / p.k) ≤ W+1+6195+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    exact (Nat.div_le_self _ _).trans (by omega)
  unfold Public.ℓ slotExp
  have := v.sq; have := v.big
  split <;> omega

end Valid
namespace Fields
open Code

def fixedPower (e : ℕ) (h : e < 65536 := by decide) : Code (fun _ => 2^e) where
  expr _ _ := .const (2^e)
  deg := 1
  pos := le_rfl
  limit := by
    intro N W a hw ha
    rw [pow_one]
    exact ⟨show 1 ≤ W by omega, Nat.zero_le _, Nat.pow_lt_pow_right (by decide) (h.trans_le hw)⟩
  ok := fun _ _ _ _ _ _ => rfl

def n : Code Public.n := arg 0
def M : Code Public.M := arg 1
def d : Code Public.d := arg 2
def ep : Code Public.εExp := arg 3
def dp : Code Public.δExp := arg 4
def lam : Code Public.Λ := arg 5
def a : Code Public.a := ep.add (lit 2)
def j : Code (fun p => jExp p.M) :=
  ((((lit 2).mul ((lit 2).mx M)).add (lit 2)).clog 2).clog 4
def h : Code Public.h := ((lit 16).mx (((lit 1).add d).clog 2)).clog 4
def J : Code Public.J := j.pow 4 (fun _ _ v => v.j_le)
def k : Code Public.k := ((((n.add (lit 1)).clog 2).sub (lit 3))).pow 2 (fun _ _ v => v.k_le)
def m : Code Public.m := (lit 2).mul M
def ν : Code (fun p => 2^p.h) := h.pow 2 (fun _ _ v => v.h_le)
def invA : Code (fun p => 2^p.a) := a.pow 2 (fun _ _ v => v.a_le)
def sq {f : Public → ℕ} (x : Code f) : Code (fun p => (f p)^2) :=
  (x.mul x).congr (fun _ => (pow_two _).symm)
def cube {f : Public → ℕ} (x : Code f) : Code (fun p => (f p)^3) :=
  ((sq x).mul x).congr (fun _ => (pow_succ _ 2).symm)
def t : Code Public.t :=
  (((lit 16).add a).add (sq ν)).mx
    ((lit 16).add ((((m.clog 2).add (lit 1)).div (lit 2))))
def l : Code Public.ℓ :=
  let z := (((m.mul (fixedPower 6195)).add k).sub (lit 1)).div k
  (((((z.clog 2).add (lit 1)).div (lit 2)).sub ((lit 16).add a))).congr (by
    intro p
    have hp : p.k ≠ 0 := by unfold Public.k bins; positivity
    unfold Public.ℓ slotExp
    rw [ite_eq_right hp])
def L : Code Public.L := l.pow 4 (fun _ _ v => v.l_le)
def sqrtL : Code (fun p => 2^p.ℓ) := l.pow 2 (fun _ _ v => v.l_le)
def invT : Code (fun p => 2^p.t) := t.pow 2 (fun _ _ v => v.t_le)
def err : Code (fun p => 2^(8*p.J)) := ((lit 8).mul J).pow 2 (fun _ _ v => v.J_le)
def r : Code (fun p => radius p.a) := (lit 1).mx ((fixedPower 18).mul (sq invA))
def s : Code Public.s := (lit 256).mul r
def B : Code (fun p => batch p.Λ p.a) := (lit 1).mx (lam.mul s)
def N : Code (fun p => p.s * batch p.Λ p.a) := s.mul B
def T : Code (fun p => 16*p.J / 2^p.h) := ((lit 16).mul J).div ν
def cap : Code Public.cap := T.mul (((lit 11).mul N).mul (cube ν))
def C : Code Public.C := (lit 1).mx cap
def A : Code Public.A := (((lit 2).mul C).mul L).mul err
def D : Code Public.D := (((((lit 64).mul m).mul s).mul sqrtL).mul invT).add ((lit 2).mul m)
def R : Code Public.R := (lit 1).mx ((sq D).mul A)
def sk : Code Public.sk := (lit 1).mx (((((lit 2).mul R).mul ((lit 2).mul m)).mul A).clog 2)
def bits : Code Public.bits :=
  let c := ((s.add D).add (((lit 2).mul L).mul m)).add (lit 1)
  (lit 1).mx (((((lit 2).mul C).mul c).mul err).clog 2)
def small : Code (fun p => if p.M ≤ (2^p.a)^2 then 1 else 0) := M.test (sq invA)
def reps : Code Public.repeats :=
  ((lit 2).mul (((((lit 1).add dp).div J).div (lit 2)).add (lit 1))).add (lit 1)
def K : Code (fun p => direct p.a p.J) := (lit 1).mx (((lit 40).mul J).mul (sq invA))
def V (E : Public → ℕ) (x : Code E) : Code (fun p => shots p.a (E p)) :=
  (lit 1).mx (((lit 4096).mul x).mul (sq ((lit 65536).mul (sq invA))))

end Fields
end WUP.PauliTomography.Schedule
