import WUP.PauliTomography.UniformRatBound

/-! Uniform generation of circular-schedule coefficients. The same syntax tree handles
    all radii and both time indices. Its branches use integer comparisons and muxes,
    preserving the exact, unreduced numerator and denominator in the controller. -/

namespace WUP.PauliTomography
set_option maxHeartbeats 1800000

namespace PathCircuit

def chooseRat (c : NatExpr) (x y : RatExpr) := RatExpr.mux c x y

theorem chooseRat_rep (mem : ℕ → ℕ) {c : NatExpr} {x y : RatExpr}
    {a b : RatPair} {P : Prop} [Decidable P]
    (h : c.eval mem ≠ 0 ↔ P) (hx : x.Rep mem a) (hy : y.Rep mem b) :
    (chooseRat c x y).Rep mem (if P then a else b) := by
  by_cases hp : P
  · simp [chooseRat, RatExpr.mux, RatExpr.Rep, NatExpr.eval, h, hp, hx.1, hx.2]
  · simp [chooseRat, RatExpr.mux, RatExpr.Rep, NatExpr.eval, h, hp, hy.1, hy.2]

def arc1 (R : IntExpr) (t : RatExpr) : RatExpr :=
  let d := IntExpr.ofNat t.den
  let a := (d.mul d).sub (t.num.mul t.num)
  let b := ((IntExpr.const 2).mul t.num).mul d
  ⟨(a.mul (R.sub (.const 1))).sub b,
    .add (.mul t.den t.den) (.mul t.num.natAbs t.num.natAbs)⟩

def arc2 (R : IntExpr) (t : RatExpr) : RatExpr :=
  let d := IntExpr.ofNat t.den
  let a := (d.mul d).sub (t.num.mul t.num)
  let b := ((IntExpr.const 2).mul t.num).mul d
  ⟨(b.mul (R.sub (.const 1))).add a,
    .add (.mul t.den t.den) (.mul t.num.natAbs t.num.natAbs)⟩

theorem arc1_rep (mem : ℕ → ℕ) (R : IntExpr) {t : RatExpr} {a : RatPair} (ht : t.Rep mem a) :
    (arc1 R t).Rep mem (arcV1Rat (R.eval mem) a) := by
  simp [arc1, RatExpr.Rep, arcV1Rat, NatExpr.eval, ht.1, ht.2, sq]

theorem arc2_rep (mem : ℕ → ℕ) (R : IntExpr) {t : RatExpr} {a : RatPair} (ht : t.Rep mem a) :
    (arc2 R t).Rep mem (arcV2Rat (R.eval mem) a) := by
  simp [arc2, RatExpr.Rep, arcV2Rat, NatExpr.eval, ht.1, ht.2, sq]

def fraction (R : IntExpr) (s step : NatExpr) : RatExpr :=
  let den := R.scale s
  let num := (R.sub (.const 2)).scale step
  chooseRat ((IntExpr.const 0).lt den) ⟨num, .sub den.pos den.neg⟩ (.ofNat (.const 0))

def fractionRat (R : ℤ) (s step : ℕ) : RatPair :=
  if h : 0 < R * (s : ℤ) then
    ⟨(R - 2) * (step : ℤ), (R * (s : ℤ)).toNat, by omega⟩
  else RatPair.ofNat 0

theorem fraction_rep (mem : ℕ → ℕ) (R : IntExpr) (s step : NatExpr) :
    (fraction R s step).Rep mem (fractionRat (R.eval mem) (s.eval mem) (step.eval mem)) := by
  have he : (R.scale s).pos.eval mem - (R.scale s).neg.eval mem =
      (R.eval mem * (s.eval mem : ℤ)).toNat := by
    rw [← IntExpr.eval_scale]
    unfold IntExpr.eval
    omega
  unfold fractionRat
  split_ifs with h
  · simp [fraction, chooseRat, RatExpr.mux, RatExpr.Rep, NatExpr.eval, he, h]
  · simp [fraction, chooseRat, RatExpr.mux, RatExpr.Rep, NatExpr.eval, h, RatExpr.ofNat,
      RatExpr.ofInt, RatPair.ofNat]

def block (r j : NatExpr) := (j.sub (.const 1)).div ((NatExpr.const 256).mul r)

def residue (r j : NatExpr) :=
  ((j.sub (.const 1)).sub (((NatExpr.const 256).mul r).mul (block r j))).add (.const 1)

def radius (r j : NatExpr) :=
  ((IntExpr.const 4).scale r).sub ((IntExpr.const 2).scale (block r j))

def rot (r j i : NatExpr) : RatExpr :=
  let R := radius r j
  let q := block r j
  let t := fraction R ((NatExpr.const 256).mul r) (residue r j)
  let z := RatExpr.ofNat (.const 0)
  chooseRat (j.eq (.const 0))
    (chooseRat (i.eq (.const 0)) (.ofNat (.mul (.const 4) r)) z)
    (chooseRat ((i.add (.const 1)).le q) (.ofNat (.const 2))
      (chooseRat (i.eq q) ((RatExpr.ofNat (.const 1)).add (arc1 R t))
        (chooseRat (i.eq (q.add (.const 1))) ((RatExpr.ofInt (.const (-1))).add (arc2 R t)) z)))

theorem rot_rep (mem : ℕ → ℕ) (r j i : NatExpr) {a g : ℕ}
    (b : Fin (g * (256 * a) + 1)) (c : Fin (g + 1))
    (hr : r.eval mem = a) (hj : j.eval mem = b.val) (hi : i.eval mem = c.val) :
    (rot r j i).Rep mem (rotPRat a g b c) := by
  let q := (b.val - 1) / (256 * a)
  let R : ℤ := 4 * (a : ℤ) - 2 * (q : ℤ)
  have hq : (block r j).eval mem = q := by simp [block, q, NatExpr.eval, hr, hj]
  have hR : (radius r j).eval mem = R := by simp [radius, R, hr, hq]
  have hs : (residue r j).eval mem = (b.val - 1) % (256 * a) + 1 := by
    simp only [residue, NatExpr.eval, hq, hr, hj, Nat.mod_eq_sub_mul_div, q]
  have ht := fraction_rep mem (radius r j) ((NatExpr.const 256).mul r) (residue r j)
  rw [hR, hs] at ht
  simp only [NatExpr.eval, hr] at ht
  have ha := arc1_rep mem (radius r j) ht
  have hb := arc2_rep mem (radius r j) ht
  rw [hR] at ha hb
  have hz : (RatExpr.ofNat (.const 0)).Rep mem (RatPair.ofNat 0) :=
    RatExpr.rep_ofNat mem _
  unfold rot rotPRat
  refine chooseRat_rep mem (by simp [NatExpr.eval, hj]) ?_ ?_
  · refine chooseRat_rep mem (by simp [NatExpr.eval, hi]) ?_ hz
    have h := RatExpr.rep_ofNat mem (.mul (.const 4) r)
    simpa only [NatExpr.eval, hr] using h
  refine chooseRat_rep mem (by simp [NatExpr.eval, hi, hq, q])
    (RatExpr.rep_ofNat mem _) ?_
  refine chooseRat_rep mem (by simp [NatExpr.eval, hi, hq, q])
    ((RatExpr.rep_ofNat mem _).add ha) ?_
  refine chooseRat_rep mem (by simp [NatExpr.eval, hi, hq, q]) ?_ hz
  have h := RatExpr.rep_ofInt mem (.const (-1))
  rw [IntExpr.eval_const] at h
  exact h.add hb

def step (r j i : NatExpr) : RatExpr :=
  chooseRat (j.eq (.const 0)) (rot r j i) ((rot r j i).sub (rot r (j.sub (.const 1)) i))

theorem step_rep (mem : ℕ → ℕ) (r j i : NatExpr) {a g : ℕ}
    (b : Fin (g * (256 * a) + 1)) (c : Fin (g + 1))
    (hr : r.eval mem = a) (hj : j.eval mem = b.val) (hi : i.eval mem = c.val) :
    (step r j i).Rep mem (rotpRat a g b c) := by
  have h := rot_rep mem r j i b c hr hj hi
  have h' := rot_rep mem r (j.sub (.const 1)) i (a := a) ⟨b.val - 1, by omega⟩ c hr
    (by simp [NatExpr.eval, hj]) hi
  have H := chooseRat_rep mem (c := j.eq (.const 0)) (P := b.val = 0)
    (by simp [NatExpr.eval, hj]) h (h.sub h')
  simpa only [step, rotpRat, dite_eq_ite] using H

def sum : {n : ℕ} → (Fin n → RatExpr) → RatExpr
  | 0, _ => .ofNat (.const 0)
  | n+1, f => (sum (fun i : Fin n => f i.castSucc)).add (f (Fin.last n))

theorem sum_rep (mem : ℕ → ℕ) {n : ℕ} (f : Fin n → RatExpr) (v : Fin n → RatPair)
    (h : ∀ i, (f i).Rep mem (v i)) : (sum f).Rep mem (RatPair.sumFin v) := by
  induction n with
  | zero => exact RatExpr.rep_ofNat mem (.const 0)
  | succ n ih => exact (ih _ _ (fun i => h i.castSucc)).add (h (Fin.last n))

def gram (g : ℕ) (r j k : NatExpr) : RatExpr :=
  sum fun i : Fin (g+1) => (step r j (.const i.val)).mul (step r k (.const i.val))

def weight (g : ℕ) (r j : NatExpr) : RatExpr :=
  chooseRat (j.eq (.const 0)) (.ofNat (.const 0))
    (sum fun i : Fin (g+1) =>
      (step r j (.const i.val)).mul (rot r (j.sub (.const 1)) (.const i.val))).neg

def coeff (g : ℕ) (r j k : NatExpr) :=
  (gram g r j k).neg.divSafe (weight g r j)

theorem coeff_rep (mem : ℕ → ℕ) (r j k : NatExpr) {a g : ℕ}
    (b c : Fin (g * (256 * a) + 1))
    (hr : r.eval mem = a) (hj : j.eval mem = b.val) (hk : k.eval mem = c.val) :
    (coeff g r j k).Rep mem (pathCoeffRat a g b c) := by
  refine RatExpr.Rep.divSafe (RatExpr.Rep.neg ?_) ?_
  · refine sum_rep mem _ _ (fun i => ?_)
    exact (step_rep mem r j (.const i.val) b i hr hj rfl).mul
      (step_rep mem r k (.const i.val) c i hr hk rfl)
  · unfold weight pathWeightRat
    rw [dite_eq_ite]
    refine chooseRat_rep mem (by simp [NatExpr.eval, hj]) (RatExpr.rep_ofNat mem (.const 0))
      (RatExpr.Rep.neg (sum_rep mem _ _ (fun i => ?_)))
    exact (step_rep mem r j (.const i.val) b i hr hj rfl).mul
      (rot_rep mem r (j.sub (.const 1)) (.const i.val) ⟨b.val - 1, by omega⟩ i hr
        (by simp [NatExpr.eval, hj]) rfl)

/-! Specializing input leaves to literals preserves the syntax size. -/
def inst (args : ℕ → ℕ) : NatExpr → NatExpr
  | .const n => .const n
  | .load i => .const (args i)
  | .add x y => .add (inst args x) (inst args y)
  | .mul x y => .mul (inst args x) (inst args y)
  | .sub x y => .sub (inst args x) (inst args y)
  | .le x y => .le (inst args x) (inst args y)
  | .eq x y => .eq (inst args x) (inst args y)
  | .div x y => .div (inst args x) (inst args y)
  | .sqrt x => .sqrt (inst args x)
  | .mux c x y => .mux (inst args c) (inst args x) (inst args y)

theorem inst_eval (mem args : ℕ → ℕ) (x : NatExpr) :
    (inst args x).eval mem = x.eval args := by
  induction x <;> simp_all [inst, NatExpr.eval]

theorem inst_size (args : ℕ → ℕ) (x : NatExpr) :
    (inst args x).size = x.size := by
  induction x <;> simp_all [inst, NatExpr.size]

theorem inst_span (args : ℕ → ℕ) (x : NatExpr) :
    (inst args x).span = 0 := by
  induction x <;> simp_all [inst, NatExpr.span]

theorem inst_lit (args : ℕ → ℕ) (x : NatExpr) {B : ℕ}
    (ha : ∀ i, args i ≤ B) (hx : x.literal ≤ B) :
    (inst args x).literal ≤ B := by
  induction x <;> simp_all [inst, NatExpr.literal]

def close (args : ℕ → ℕ) (x : RatExpr) : RatExpr :=
  ⟨⟨inst args x.num.pos, inst args x.num.neg⟩, inst args x.den⟩

theorem close_rep (mem args : ℕ → ℕ) {x : RatExpr} {a : RatPair} (hx : x.Rep args a) :
    (close args x).Rep mem a := by
  simpa only [RatExpr.Rep, IntExpr.eval, close, inst_eval] using hx

theorem close_size (args : ℕ → ℕ) (x : RatExpr) :
    (close args x).size = x.size := by
  simp only [RatExpr.size, IntExpr.size, close, inst_size]

theorem close_span (args : ℕ → ℕ) (x : RatExpr) :
    (close args x).span = 0 := by
  simp [RatExpr.span, IntExpr.span, close, inst_span]

theorem close_lit (args : ℕ → ℕ) (x : RatExpr) {B : ℕ}
    (ha : ∀ i, args i ≤ B) (hx : x.literal ≤ B) :
    (close args x).literal ≤ B := by
  simp only [RatExpr.literal, IntExpr.literal, close, max_le_iff] at hx ⊢
  exact ⟨⟨inst_lit args _ ha hx.1.1, inst_lit args _ ha hx.1.2⟩, inst_lit args _ ha hx.2⟩

def template (g : ℕ) := coeff g (.load 0) (.load 1) (.load 2)

def inputs (r j k i : ℕ) := if i = 0 then r else if i = 1 then j else k

theorem choose_lit {c : NatExpr} {x y : RatExpr} (hc : c.literal ≤ 256)
    (hx : x.literal ≤ 256) (hy : y.literal ≤ 256) :
    (chooseRat c x y).literal ≤ 256 := by
  simp only [chooseRat, RatExpr.mux, IntExpr.mux, NatExpr.literal, RatExpr.literal,
    IntExpr.literal, max_le_iff] at *
  exact ⟨⟨⟨⟨hc,hx.1.1⟩, hy.1.1⟩, ⟨⟨hc,hx.1.2⟩,hy.1.2⟩⟩,⟨⟨hc,hx.2⟩,hy.2⟩⟩

theorem add_lit {x y : RatExpr} (hx : x.literal ≤ 256) (hy : y.literal ≤ 256) :
    (x.add y).literal ≤ 256 := (RatExpr.literal_add_le x y).trans (max_le hx hy)

theorem mul_lit {x y : RatExpr} (hx : x.literal ≤ 256) (hy : y.literal ≤ 256) :
    (x.mul y).literal ≤ 256 := (RatExpr.literal_mul_le x y).trans (max_le hx hy)

private theorem arc_lit {R : IntExpr} {t : RatExpr}
    (hR : R.literal ≤ 256) (ht : t.literal ≤ 256) :
    (arc1 R t).literal ≤ 256 ∧ (arc2 R t).literal ≤ 256 := by
  simp only [RatExpr.literal, IntExpr.literal, max_le_iff] at hR ht
  simp [arc1, arc2, RatExpr.literal, IntExpr.literal, IntExpr.const, IntExpr.ofNat, IntExpr.mul,
    IntExpr.sub, IntExpr.add, IntExpr.negate, IntExpr.natAbs, NatExpr.literal,
    hR.1, hR.2, ht.1.1, ht.1.2, ht.2]

private theorem fraction_lit {R : IntExpr} {s step : NatExpr}
    (hR : R.literal ≤ 256) (hs : s.literal ≤ 256) (ht : step.literal ≤ 256) :
    (fraction R s step).literal ≤ 256 := by
  simp only [IntExpr.literal, max_le_iff] at hR
  unfold fraction
  apply choose_lit <;>
    simp [RatExpr.literal, RatExpr.ofNat, RatExpr.ofInt, IntExpr.literal,
      IntExpr.const, IntExpr.ofNat, IntExpr.scale, IntExpr.lt, IntExpr.sub,
      IntExpr.add, IntExpr.negate, NatExpr.literal, hR.1,hR.2,hs,ht]

theorem rot_lit {r j i : NatExpr} (hr : r.literal ≤ 256)
    (hj : j.literal ≤ 256) (hi : i.literal ≤ 256) :
    (rot r j i).literal ≤ 256 := by
  have hq : (block r j).literal ≤ 256 := by simp [block, NatExpr.literal, hr, hj]
  have hR : (radius r j).literal ≤ 256 := by
    simp [radius, IntExpr.sub, IntExpr.negate, IntExpr.add, IntExpr.scale, IntExpr.const,
      IntExpr.literal, NatExpr.literal, hq, hr]
  have hs : (residue r j).literal ≤ 256 := by
    simp [residue, NatExpr.literal, hq, hr, hj]
  have ha := arc_lit hR (fraction_lit (s := .mul (.const 256) r) hR
    (by simp [NatExpr.literal, hr]) hs)
  unfold rot
  refine choose_lit ?_ (choose_lit ?_ ?_ ?_) (choose_lit ?_ ?_
    (choose_lit ?_ (add_lit ?_ ha.1) (choose_lit ?_ (add_lit ?_ ha.2) ?_))) <;>
    simp [RatExpr.literal, RatExpr.ofNat, RatExpr.ofInt, IntExpr.literal, IntExpr.ofNat,
      IntExpr.const, NatExpr.literal, hq, hr, hj, hi]

theorem step_lit {r j i : NatExpr} (hr : r.literal ≤ 256)
    (hj : j.literal ≤ 256) (hi : i.literal ≤ 256) :
    (step r j i).literal ≤ 256 :=
  choose_lit (by simp [NatExpr.literal, hj]) (rot_lit hr hj hi)
    (add_lit (rot_lit hr hj hi) ((RatExpr.literal_neg_le _).trans
      (rot_lit hr (by simp [NatExpr.literal, hj]) hi)))

theorem sum_lit {n : ℕ} (f : Fin n → RatExpr) (hf : ∀ i, (f i).literal ≤ 256) :
    (sum f).literal ≤ 256 := by
  induction n with
  | zero => exact (by decide : (RatExpr.ofNat (.const 0)).literal ≤ 256)
  | succ n ih => exact add_lit (ih _ (fun i => hf i.castSucc)) (hf (Fin.last n))

theorem template_lit (g : ℕ) (hg : g ≤ 2) : (template g).literal ≤ 256 := by
  have hl (i : ℕ) : (NatExpr.load i).literal ≤ 256 := by simp [NatExpr.literal]
  have hl' (i : ℕ) : ((NatExpr.load i).sub (.const 1)).literal ≤ 256 := by simp [NatExpr.literal]
  have hc (i : Fin (g+1)) : (NatExpr.const i.val).literal ≤ 256 := by rw [NatExpr.literal]; omega
  unfold template coeff
  refine (RatExpr.literal_divSafe_le _ _).trans (max_le (by decide) (max_le
    ((RatExpr.literal_neg_le _).trans ?_) ?_))
  · exact sum_lit _ (fun i => mul_lit (step_lit (hl 0) (hl 1) (hc i))
      (step_lit (hl 0) (hl 2) (hc i)))
  · unfold weight
    refine choose_lit (by decide) (by decide) ((RatExpr.literal_neg_le _).trans ?_)
    exact sum_lit _ (fun i => mul_lit (step_lit (hl 0) (hl 1) (hc i))
      (rot_lit (hl 0) (hl' 1) (hc i)))

end PathCircuit
open PathCircuit

/-- The only schedule inputs are the public radius and time indices. -/
def pathCoeffExpr (r g : ℕ) (j k : Fin (g*(256*r)+1)) : RatExpr :=
  close (inputs r j.val k.val) (template g)

def pathCoeffSize : ℕ :=
  max (template 0).size (max (template 1).size (template 2).size)

theorem pathCoeffExpr_rep (mem : ℕ → ℕ) (r g : ℕ) (j k : Fin (g*(256*r)+1)) :
    (pathCoeffExpr r g j k).Rep mem (pathCoeffRat r g j k) :=
  close_rep mem _ (coeff_rep _ (.load 0) (.load 1) (.load 2) j k rfl rfl rfl)

theorem pathCoeffExpr_size (r g : ℕ) (j k : Fin (g*(256*r)+1)) (hg : g ≤ 2) :
    (pathCoeffExpr r g j k).size ≤ pathCoeffSize := by
  rw [pathCoeffExpr, close_size]
  unfold pathCoeffSize
  rcases (show g = 0 ∨ g = 1 ∨ g = 2 by omega) with rfl | rfl | rfl
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem pathCoeffExpr_span (r g : ℕ) (j k : Fin (g*(256*r)+1)) :
    (pathCoeffExpr r g j k).span = 0 := close_span _ _

theorem pathCoeffExpr_literal (r g : ℕ) (j k : Fin (g*(256*r)+1)) (hg : g ≤ 2) :
    (pathCoeffExpr r g j k).literal ≤ 512*r+256 := by
  refine close_lit _ _ ?_ ((template_lit g hg).trans (by omega))
  intro i
  have he : g*(256*r) ≤ 2*(256*r) := Nat.mul_le_mul_right _ hg
  unfold inputs
  split_ifs <;> omega

end WUP.PauliTomography

