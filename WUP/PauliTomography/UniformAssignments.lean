import WUP.PauliTomography.UniformNatExpr

namespace WUP.PauliTomography

/-- A straight-line sequence of assignments to statically addressed words. -/
abbrev NatProgram := List (ℕ × NatExpr)

namespace NatProgram

def run : NatProgram → (ℕ → ℕ) → (ℕ → ℕ)
  | [], m => m
  | (j,e) :: p, m => run p (Function.update m j (e.eval m))

def cost : NatProgram → ℕ
  | [] => 0
  | (_,e) :: p => (e.size + 1) + cost p

def Fits (N H : ℕ) : NatProgram → (ℕ → ℕ) → Prop
  | [], _ => True
  | (j,e) :: p, m => j < N ∧ e.span ≤ N ∧ e.peak m ≤ H ∧
      Fits N H p (Function.update m j (e.eval m))

@[simp] lemma run_append (p q : NatProgram) (m : ℕ → ℕ) :
    run (p ++ q) m = run q (run p m) := by
  induction p generalizing m with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨j,e⟩ := a
    exact ih _

@[simp] lemma cost_append (p q : NatProgram) :
    cost (p ++ q) = cost p + cost q := by
  induction p with
  | nil => simp [cost]
  | cons a p ih =>
    obtain ⟨j,e⟩ := a
    simp [cost,ih,Nat.add_assoc]

@[simp] lemma fits_append (N H : ℕ) (p q : NatProgram) (m : ℕ → ℕ) :
    Fits N H (p ++ q) m ↔ Fits N H p m ∧ Fits N H q (run p m) := by
  induction p generalizing m with
  | nil => simp [Fits,run]
  | cons a p ih =>
    obtain ⟨j,e⟩ := a
    simp [Fits,run,ih,and_assoc]


def writes {α : Type} (l : List α) (addr : α → ℕ) (e : α → NatExpr) : NatProgram :=
  l.map fun i => (addr i,e i)

lemma writes_cost {α : Type} (l : List α) (addr : α → ℕ) (e : α → NatExpr) {K : ℕ}
    (h : ∀ i, (e i).size + 1 ≤ K) :
    cost (writes l addr e) ≤ l.length * K := by
  induction l with
  | nil => simp [writes,cost]
  | cons i l ih =>
    change (e i).size + 1 + cost (writes l addr e) ≤ (l.length + 1) * K
    rw [Nat.succ_mul]
    have := h i
    omega

lemma writes_spec {α : Type} (l : List α) (addr : α → ℕ) (e : α → NatExpr)
    (v : α → ℕ) {N H out : ℕ} {m : ℕ → ℕ} (hl : l.Nodup)
    (hinj : Function.Injective addr) (ha : ∀ i, out ≤ addr i ∧ addr i < N)
    (he : ∀ i, ∀ s : ℕ → ℕ, (∀ j < out, s j = m j) →
      (e i).eval s = v i ∧ (e i).peak s ≤ H ∧ (e i).span ≤ N) :
    let p := writes l addr e
    Fits N H p m ∧ (∀ j, (∀ i ∈ l, addr i ≠ j) → run p m j = m j) ∧
      ∀ i ∈ l, run p m (addr i) = v i := by
  induction l generalizing m with
  | nil => simp [writes,Fits,run]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨hev,hpk,hsp⟩ := he i m (fun _ _ => rfl)
    let t := Function.update m (addr i) ((e i).eval m)
    have hm (j : ℕ) (hj : j < out) : t j = m j :=
      Function.update_of_ne (ne_of_lt (hj.trans_le (ha i).1)) _ _
    obtain ⟨hf, hu, hv⟩ := ih (m := t) hl (fun a s hs =>
      he a s (fun j hj => (hs j hj).trans (hm j hj)))
    refine ⟨⟨(ha i).2,hsp,hpk,hf⟩,?_,?_⟩
    · intro j hj
      exact (hu j (fun a ha' => hj a (List.mem_cons_of_mem _ ha'))).trans
        (Function.update_of_ne (Ne.symm (hj i (by simp))) _ _)
    · intro a ha'
      rcases List.mem_cons.mp ha' with rfl|ha'
      · have hh : ∀ b ∈ l, addr b ≠ addr a := by
          intro b hb h
          exact hi ((hinj h) ▸ hb)
        exact (hu _ hh).trans ((Function.update_self _ _ _).trans hev)
      · exact hv a ha'

end NatProgram
end WUP.PauliTomography
