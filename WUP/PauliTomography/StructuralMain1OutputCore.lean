import WUP.PauliTomography.UniformPublicCost

/-! Numerical values of the public outputs, including the two shot counts.
The input measure charges the inverse accuracy, but only the failure exponent. -/
namespace WUP.PauliTomography.Schedule

set_option maxHeartbeats 1800000

namespace OutputPoly

def weight (p : Public) := p.n + p.M + p.d + 2^p.εExp + p.δExp + p.Λ

private abbrev B (f : Public → ℕ) := FitsPoly weight f
private theorem c (a : ℕ) : B (fun _ => a) := FitsPoly.const _ a
private theorem mx {f g} (u : B f) (v : B g) : B (fun p => max (f p) (g p)) :=
  (u.add v).mono (fun _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

private theorem cl {f} (u : B f) (b : ℕ) (hb : 2 ≤ b) :
    B (fun p => Nat.clog b (f p)) :=
  u.mono fun _ => Nat.clog_le_of_le_pow
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb _))

private theorem overs (b : ℕ) (hb : 1 < b) (x : ℕ) : b ^ Nat.clog b x ≤ b*x+1 := by
  by_cases h : Nat.clog b x = 0
  · rw [h,pow_zero]; omega
  have ht : ¬ x ≤ b^(Nat.clog b x - 1) := by
    rw [← Nat.clog_le_iff_le_pow hb]
    omega
  conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ Nat.clog b x by omega),pow_succ']
  exact (Nat.mul_le_mul_left b (le_of_not_ge ht)).trans (Nat.le_succ _)

private theorem pc {f} (u : B f) (b : ℕ) (hb : 1 < b) :
    B (fun p => b ^ Nat.clog b (f p)) :=
  (((c b).mul u).add (c 1)).mono fun p => overs b hb (f p)

private theorem n : B Public.n := (FitsPoly.self weight).mono fun p => by unfold weight; generalize (2:ℕ)^p.εExp = x; omega
private theorem m : B Public.M := (FitsPoly.self weight).mono fun p => by unfold weight; generalize (2:ℕ)^p.εExp = x; omega
private theorem d : B Public.d := (FitsPoly.self weight).mono fun p => by unfold weight; generalize (2:ℕ)^p.εExp = x; omega
private theorem e : B (fun p => 2^p.εExp) :=
  (FitsPoly.self weight).mono fun p => by unfold weight; generalize (2:ℕ)^p.εExp = x; omega
private theorem a : B Public.a :=
  (e.add (c 2)).mono fun _ => Nat.add_le_add_right Nat.lt_two_pow_self.le _
private theorem ea : B (fun p => 2^p.a) :=
  (e.mul (c (2^2))).mono fun _ => (pow_add _ _ _).le
private theorem mm : B Public.m := (c 2).mul m
private theorem k : B Public.k :=
  (pc (n.add (c 1)) 2 (by decide)).mono fun _ =>
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

private theorem z : B (fun p => (p.m * 2^6195 + p.k - 1) / p.k) :=
  ((mm.mul (c (2^6195))).add k).mono fun _ =>
    (Nat.div_le_self _ _).trans (Nat.sub_le _ _)

private theorem el : B (fun p => 2^p.ℓ) := by
  refine ((pc z 2 (by decide)).mul (c 2)).mono fun p => ?_
  rw [← pow_succ]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  unfold Public.ℓ slotExp
  split
  · exact Nat.zero_le _
  · exact (Nat.sub_le _ _).trans (Nat.div_le_self _ _)

private theorem L : B Public.L := (el.pow 2).mono fun p => by
  rw [← pow_mul, mul_comm, pow_mul]
  exact le_rfl

private theorem j0 : B (fun p => 2 * max 2 p.M + 2) :=
  ((c 2).mul (mx (c 2) m)).add (c 2)
private theorem J : B Public.J := pc (cl j0 2 (by decide)) 4 (by decide)
private theorem h0 : B (fun p => max 16 (Nat.clog 2 (1+p.d))) :=
  mx (c 16) (cl ((c 1).add d) 2 (by decide))
private theorem eh : B (fun p => 2^p.h) :=
  (pc h0 4 (by decide)).mono fun _ => Nat.pow_le_pow_left (by decide) _

private theorem err : B (fun p => 2^(8*p.J)) := by
  refine (((pc j0 2 (by decide)).pow 32).mul (c (2^8))).mono fun p => ?_
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  unfold Public.J jExp
  have h := overs 4 (by decide) (Nat.clog 2 (2 * max 2 p.M + 2))
  omega

private theorem et : B (fun p => 2^p.t) := by
  have u := pc ((c 1).add d) 2 (by decide)
  have v := pc mm 2 (by decide)
  refine (((((c (2^16)).mul ea).mul
    ((((c (2^16)).mul u).pow 4).mul (c 2)))).add
      ((c (2^17)).mul v)).mono fun p => ?_
  unfold Public.t strength
  rw [← pow_mul (2:ℕ) p.h, mul_comm p.h, pow_mul, show (2:ℕ)^2 = 4 by decide]
  rw [← pow_add, ← pow_add, ← pow_mul, ← pow_succ, ← pow_add, ← pow_add]
  rcases le_total (16 + p.a + 4^p.h) (16 + (Nat.clog 2 p.m + 1) / 2) with h|h
  · rw [max_eq_right h]
    exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      (Nat.le_add_left _ _)
  · rw [max_eq_left h]
    have hh : 4^p.h ≤ 4 * max 16 (Nat.clog 2 (1+p.d)) + 1 :=
      overs 4 (by decide) _
    exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      (Nat.le_add_right _ _)

private theorem r : B (fun p => radius p.a) := mx (c 1) ((c (2^18)).mul (ea.pow 2))
private theorem s : B Public.s := (c 256).mul r
private theorem batchB : B (fun p => batch p.Λ p.a) :=
  mx (c 1) (((FitsPoly.self weight).mono (g := Public.Λ)
    fun p => by unfold weight; generalize (2:ℕ)^p.εExp = x; omega).mul s)
private theorem T : B (fun p => 16*p.J / 2^p.h) :=
  ((c 16).mul J).mono fun _ => Nat.div_le_self _ _
private theorem cap : B Public.cap :=
  T.mul (((c 11).mul (s.mul batchB)).mul (eh.pow 3))
private theorem C : B Public.C := mx (c 1) cap
private theorem A : B Public.A := (((c 2).mul C).mul L).mul err
private theorem D : B Public.D :=
  (((((c 64).mul mm).mul s).mul el).mul et).add ((c 2).mul mm)
private theorem R : B Public.R := mx (c 1) ((D.pow 2).mul A)
private theorem sk : B Public.sk :=
  mx (c 1) (cl ((((c 2).mul R).mul ((c 2).mul mm)).mul A) 2 (by decide))
private theorem bits : B Public.bits :=
  mx (c 1) (cl ((((c 2).mul C).mul
    (((s.add D).add (((c 2).mul L).mul mm)).add (c 1))).mul err) 2 (by decide))
private theorem δ : B Public.δExp :=
  (FitsPoly.self weight).mono fun p => by unfold weight; generalize (2:ℕ)^p.εExp = x; omega
private theorem reps : B Public.repeats := by
  have h := ((c 2).mul (((c 1).add δ).add (c 1))).add (c 1)
  refine h.mono fun p => ?_
  unfold Public.repeats repetitions
  have := Nat.div_le_self (1+p.δExp) p.J
  omega
private theorem V {f} (u : B f) : B (fun p => shots p.a (f p)) :=
  mx (c 1) (((c 4096).mul u).mul (((c 65536).mul (ea.pow 2)).pow 2))

private theorem small :
    B (fun p => if p.M ≤ (2^p.a)^2 then 1 else 0) :=
  (c 1).mono fun p => by split <;> omega
private theorem K : B (fun p => direct p.a p.J) :=
  mx (c 1) (((c 40).mul J).mul (ea.pow 2))

theorem each (i : Fin 24) : FitsPoly weight (fun p => output p i) := by
  fin_cases i
  · exact a
  · exact cl (cl j0 2 (by decide)) 4 (by decide)
  · exact J
  · exact cl h0 4 (by decide)
  · exact eh
  · exact k
  · exact mm
  · exact el.mono fun _ => Nat.lt_two_pow_self.le
  · exact L
  · exact et.mono fun _ => Nat.lt_two_pow_self.le
  · exact r
  · exact s
  · exact batchB
  · exact s.mul batchB
  · exact T
  · exact cap
  · exact R
  · exact sk
  · exact bits
  · exact small
  · exact reps
  · exact K
  · exact V J
  · exact V eh
end OutputPoly

end WUP.PauliTomography.Schedule
