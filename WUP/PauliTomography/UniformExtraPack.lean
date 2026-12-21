import WUP.PauliTomography.UniformNatProgramCompiler

/-! Pack two planes of sign flags and independently sampled cell indices into
consecutive words. All addressing depends only on dimensions. -/

namespace WUP.PauliTomography.ExtraCoin
open WUP.Foundations
open NatProgram

variable {N M W R H B : ℕ}

def planeIndex (N : ℕ) (i : Fin (2*N)) := i.val/2 + (i.val%2)*N

lemma planeIndex_lt (i : Fin (2*N)) : planeIndex N i < 2*N := by
  unfold planeIndex
  have h : i.val%2 = 0 ∨ i.val%2 = 1 := by omega
  rcases h with h|h <;> rw [h] <;> omega

def pack (src dst N : ℕ) : NatProgram :=
  writes (List.finRange (2*N)) (fun i => dst+i.val)
    (fun i => .load (src + planeIndex N i))

lemma pack_cost (src dst N : ℕ) : cost (pack src dst N) ≤ 4*N := by
  unfold pack
  refine (writes_cost _ _ _ (K := 2) (fun _ => le_rfl)).trans ?_
  simp
  omega

lemma pack_spec (src dst : ℕ) (mem : ℕ → ℕ)
    (hsrc : src + 2*N ≤ dst) (hdst : dst + 2*N ≤ M)
    (hval : ∀ i < 2*N, mem (src+i) ≤ H) :
    Fits M H (pack src dst N) mem ∧
    (∀ j < dst, run (pack src dst N) mem j = mem j) ∧
    ∀ i < N, run (pack src dst N) mem (dst+2*i) = mem (src+i) ∧
      run (pack src dst N) mem (dst+2*i+1) = mem (src+(N+i)) := by
  obtain ⟨hf,hu,hv⟩ := writes_spec (List.finRange (2*N))
    (fun i => dst+i.val) (fun i => .load (src+planeIndex N i))
    (fun i => mem (src+planeIndex N i)) (N := M) (H := H) (out := dst) (m := mem)
    (List.nodup_finRange _) (fun i j he => Fin.ext (Nat.add_left_cancel he))
    (fun i => by omega) (by
      intro i s hs
      have hi := planeIndex_lt i
      simp only [NatExpr.eval,NatExpr.peak,NatExpr.span,hs _ (show src+planeIndex N i < dst by omega)]
      exact ⟨trivial,hval _ hi,by omega⟩)
  refine ⟨hf, fun j hj => hu j (fun i _ => by omega), ?_⟩
  intro i hi
  have he := hv ⟨2*i,by omega⟩ (by simp)
  have ho := hv ⟨2*i+1,by omega⟩ (by simp)
  change run (pack src dst N) mem (dst+2*i) = mem (src + (2*i/2+(2*i%2)*N)) at he
  change run (pack src dst N) mem (dst+(2*i+1)) = mem (src + ((2*i+1)/2+((2*i+1)%2)*N)) at ho
  rw [show 2*i%2 = 0 by omega,zero_mul,add_zero,show 2*i/2 = i by omega] at he
  rw [show (2*i+1)%2 = 1 by omega,one_mul,show (2*i+1)/2 = i by omega,add_comm i N,
    ← add_assoc dst] at ho
  exact ⟨he,ho⟩

def packCode (src dst N M W : ℕ) : SRamProg (4*N+1) M W :=
  compile (4*N) M W (pack src dst N)

theorem packCode_spec (src dst : ℕ) (st : SRamState (4*N+1) M W) (cs : ℕ → Bool)
    (hsrc : src+2*N ≤ dst) (hdst : dst+2*N ≤ M) (hw : M < 2^W) :
    let t := sramFinalState (packCode src dst N M W) cs st
    (∀ j < dst, t.readMemNat j = st.readMemNat j) ∧
    ∀ i < N, t.readMemNat (dst+2*i) = st.readMemNat (src+i) ∧
      t.readMemNat (dst+2*i+1) = st.readMemNat (src+(N+i)) := by
  obtain ⟨hf,hu,hv⟩ := pack_spec src dst (fun j => (st.readMemNat j).val) hsrc hdst
    (H := 2^W-1) (fun i _ => Nat.le_sub_one_of_lt (st.readMemNat _).isLt)
  have hc := compile_spec _ _ cs st (fun _ _ => rfl) hf (pack_cost _ _ _) hw (by omega)
  exact ⟨fun j hj => Fin.ext ((hc j (by omega)).trans (hu j hj)),
    fun i hi => ⟨Fin.ext ((hc _ (by omega : dst+2*i < M)).trans (hv i hi).1),
      Fin.ext ((hc _ (by omega : dst+2*i+1 < M)).trans (hv i hi).2)⟩⟩

theorem packCode_resources (src dst N M W : ℕ) :
    let a := packCode src dst N M W
    sramMaxCoins a = 0 ∧ NatExpr.syntaxNodes a ≤ 28*N+1 ∧
      sramWorstBitOps a ≤ (4*N) * (40*(sramAddrWidth M + W + 1)^2) := by
  have hc := pack_cost src dst N
  obtain ⟨h1,h2⟩ := compile_cost (pack src dst N) (4*N) M W
  have h3 := compile_nodes (pack src dst N) (4*N) M W
  exact ⟨h1,h3.trans (by omega),h2.trans (Nat.mul_le_mul hc (NatExpr.unitCost_le M W))⟩

end WUP.PauliTomography.ExtraCoin

