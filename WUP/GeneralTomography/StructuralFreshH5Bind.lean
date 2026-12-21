import WUP.GeneralTomography.StructuralFreshH5Controller
import WUP.GeneralTomography.CompiledProtoCore

noncomputable section
open WUP.Foundations
namespace WUP.GeneralTomography.FreshTree

variable {n B : ℕ} {α β : Type}

def bind : FreshTree n B α → (α → FreshTree n B β) → FreshTree n B β
  | .halt a, f => f a
  | .measure s next, f => .measure s (fun y => bind (next y) f)
  | .coin q next, f => .coin q (fun y => bind (next y) f)

def map (f : α → β) (T : FreshTree n B α) : FreshTree n B β :=
  T.bind fun x => .halt (f x)

private theorem dist_ext [Fintype α] [DecidableEq α] {μ ν : ProbDistribution α}
    (h : ∀ g : α → ℝ, probExpect μ g = probExpect ν g) : μ = ν := by
  ext a
  simpa [probExpect] using h (fun x => if x = a then 1 else 0)

private lemma bind_assoc {γ : Type} [Fintype γ] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (p : ProbDistribution γ)
    (q : γ → ProbDistribution α) (r : α → ProbDistribution β) (g : β → ℝ) :
    probExpect (probMap Prod.snd (probBind p fun y => probMap Prod.snd (probBind (q y) r))) g =
      probExpect (probMap Prod.snd (probBind (probMap Prod.snd (probBind p q)) r)) g := by
  simp only [probExpect_map, probExpect_bind]

lemma law_bind [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (T : FreshTree n B α) (f : α → FreshTree n B β) (ρ : MState (QubitVec n)) :
    (T.bind f).law ρ = probMap Prod.snd (probBind (T.law ρ) (fun a => (f a).law ρ)) := by
  induction T with
  | halt a =>
    apply dist_ext
    intro g
    rw [bind, law, probExpect_map, probExpect_bind]
    unfold probExpect
    symm
    trans ((ProbDistribution.constant a a : ℝ) * ∑ x, ((f a).law ρ x : ℝ) * g x)
    · apply Finset.sum_eq_single a
      · intro x _ hx
        simp [ProbDistribution.constant, Ne.symm hx]
      · simp
    · simp [ProbDistribution.constant]
  | measure s next ih | coin s next ih =>
    apply dist_ext
    intro g
    simp only [bind, law]
    have hi : (fun y => ((next y).bind f).law ρ) =
        (fun y => probMap Prod.snd (probBind ((next y).law ρ) (fun a => (f a).law ρ))) := funext ih
    erw [hi]
    exact bind_assoc (γ := _ ) _ (fun y => (next y).law ρ) (fun a => (f a).law ρ) g

lemma law_map [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f : α → β) (T : FreshTree n B α) (ρ : MState (QubitVec n)) :
    (T.map f).law ρ = probMap f (T.law ρ) := by
  apply dist_ext
  intro g
  rw [map, law_bind, probExpect_map, probExpect_bind, probExpect_map]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [law]
  apply congrArg (fun x : ℝ => ((T.law ρ y : ℝ) * x))
  unfold probExpect
  rw [Finset.sum_eq_single (f y)]
  · simp [ProbDistribution.constant]
  · intro x _ hx
    simp [ProbDistribution.constant, Ne.symm hx]
  · simp

lemma law_bind_pair [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (T : FreshTree n B α) (f : α → FreshTree n B β) (ρ : MState (QubitVec n)) :
    (T.bind fun a => (f a).map (Prod.mk a)).law ρ =
      probBind (T.law ρ) (fun a => (f a).law ρ) := by
  apply dist_ext
  intro g
  rw [law_bind, probExpect_map, probExpect_bind, probExpect_bind]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [law_map, probExpect_map]

lemma bounds_mono {T : FreshTree n B α} {C G Q D C' G' Q' D' : ℕ}
    (h : T.Bounds C G Q D) (hc : C ≤ C') (hg : G ≤ G') (hq : Q ≤ Q') (hd : D ≤ D') :
    T.Bounds C' G' Q' D' := by
  induction T generalizing C G D C' G' D' with
  | halt => trivial
  | measure s next ih =>
    rw [Bounds] at h ⊢
    obtain ⟨a,b,c,d,e⟩ := h
    exact ⟨a.trans hc,b.trans hg,c.trans hq,d.trans hd,fun y =>
      ih y (e y) (by omega) (by omega) (by omega)⟩
  | coin s next ih =>
    rw [Bounds] at h ⊢
    exact ⟨h.1.trans hd, fun y => ih y (h.2 y) hc hg (by omega)⟩

lemma Bounds.bind {T : FreshTree n B α} {f : α → FreshTree n B β}
    {C G Q D C' G' D' : ℕ} (h : T.Bounds C G Q D) (hf : ∀ a, (f a).Bounds C' G' Q D') :
    (T.bind f).Bounds (C+C') (G+G') Q (D+D') := by
  induction T generalizing C G D with
  | halt a => exact bounds_mono (hf a) (by omega) (by omega) le_rfl (by omega)
  | measure s next ih =>
    rw [Bounds] at h
    rw [FreshTree.bind, Bounds]
    obtain ⟨a,b,c,d,e⟩ := h
    exact ⟨by omega,by omega,c,by omega,fun y =>
      bounds_mono (ih y (e y)) (by omega) (by omega) le_rfl (by omega)⟩
  | coin s next ih =>
    rw [Bounds] at h
    rw [FreshTree.bind, Bounds]
    exact ⟨by omega,fun y => bounds_mono (ih y (h.2 y)) le_rfl le_rfl le_rfl (by omega)⟩

structure BoundsR (T : FreshTree n B α) (C G Q D : ℝ) : Prop where
  bounds : T.Bounds ⌊C⌋₊ ⌊G⌋₊ ⌊Q⌋₊ ⌊D⌋₊
  copies : 0 ≤ C
  gates : 0 ≤ G
  width : 0 ≤ Q
  depth : 0 ≤ D

variable {T : FreshTree n B α} {C G Q D C' G' Q' D' : ℝ}

lemma BoundsR.mono (h : T.BoundsR C G Q D) (hc : C ≤ C') (hg : G ≤ G')
    (hq : Q ≤ Q') (hd : D ≤ D') : T.BoundsR C' G' Q' D' :=
  ⟨bounds_mono h.bounds (Nat.floor_mono hc) (Nat.floor_mono hg) (Nat.floor_mono hq)
    (Nat.floor_mono hd), h.copies.trans hc, h.gates.trans hg, h.width.trans hq, h.depth.trans hd⟩

lemma BoundsR.bind [Nonempty α] {f : α → FreshTree n B β}
    (h : T.BoundsR C G Q D) (hf : ∀ a, (f a).BoundsR C' G' Q D') :
    (T.bind f).BoundsR (C+C') (G+G') Q (D+D') := by
  have h' := hf (Classical.arbitrary α)
  have add : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → ⌊x⌋₊ + ⌊y⌋₊ ≤ ⌊x+y⌋₊ :=
    fun hx hy => Nat.le_floor (by rw [Nat.cast_add]; exact add_le_add (Nat.floor_le hx) (Nat.floor_le hy))
  exact ⟨bounds_mono (h.bounds.bind fun a => (hf a).bounds)
    (add h.copies h'.copies) (add h.gates h'.gates) le_rfl (add h.depth h'.depth),
    add_nonneg h.copies h'.copies, add_nonneg h.gates h'.gates, h.width, add_nonneg h.depth h'.depth⟩

lemma BoundsR.map (h : T.BoundsR C G Q D) (f : α → β) : (T.map f).BoundsR C G Q D := by
  refine ⟨?_,h.copies,h.gates,h.width,h.depth⟩
  exact Bounds.bind (f := fun a => .halt (f a)) (C' := 0) (G' := 0) (D' := 0) h.bounds (fun _ => trivial)

def iterStage (init : α) : (L : ℕ) → (Fin L → α → FreshTree n B α) → FreshTree n B α
  | 0, _ => .halt init
  | L+1, stage => (iterStage init L fun k => stage k.castSucc).bind (stage (Fin.last L))

def iterLevels : (J : ℕ) → ((j : Fin J) → (Fin j.val → α) → FreshTree n B α) →
    FreshTree n B (Fin J → α)
  | 0, _ => .halt Fin.elim0
  | J+1, lvl => (iterLevels J fun j => lvl j.castSucc).bind fun hist =>
      (lvl (Fin.last J) hist).map (Fin.snoc (α := fun _ => α) hist)

lemma BoundsR.iterStage (init : α) (L : ℕ) (stage : Fin L → α → FreshTree n B α)
    (C G D : Fin L → ℝ) (hq : 0 ≤ Q)
    (h : ∀ k s, (stage k s).BoundsR (C k) (G k) Q (D k)) :
    (FreshTree.iterStage init L stage).BoundsR (∑ k, C k) (∑ k, G k) Q (∑ k, D k) := by
  let : Nonempty α := ⟨init⟩
  induction L with
  | zero =>
    simp only [FreshTree.iterStage, Finset.univ_eq_empty, Finset.sum_empty]
    exact ⟨trivial,le_rfl,le_rfl,hq,le_rfl⟩
  | succ L ih =>
    rw [FreshTree.iterStage, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := G),
      Fin.sum_univ_castSucc (f := D)]
    exact (ih (fun k => stage k.castSucc) (fun k => C k.castSucc) (fun k => G k.castSucc)
      (fun k => D k.castSucc) (fun k => h k.castSucc)).bind (h (Fin.last L))

lemma BoundsR.iterLevels [Nonempty α] (J : ℕ)
    (lvl : (j : Fin J) → (Fin j.val → α) → FreshTree n B α)
    (C G D : Fin J → ℝ) (hq : 0 ≤ Q)
    (h : ∀ j hist, (lvl j hist).BoundsR (C j) (G j) Q (D j)) :
    (FreshTree.iterLevels J lvl).BoundsR (∑ j, C j) (∑ j, G j) Q (∑ j, D j) := by
  induction J with
  | zero =>
    simp only [FreshTree.iterLevels, Finset.univ_eq_empty, Finset.sum_empty]
    exact ⟨trivial,le_rfl,le_rfl,hq,le_rfl⟩
  | succ J ih =>
    rw [FreshTree.iterLevels, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := G),
      Fin.sum_univ_castSucc (f := D)]
    exact (ih (fun j => lvl j.castSucc) (fun j => C j.castSucc) (fun j => G j.castSucc)
      (fun j => D j.castSucc) (fun j => h j.castSucc)).bind fun hist =>
        (h (Fin.last J) hist).map _

variable [Fintype α] [DecidableEq α]

lemma law_iterStage (init : α) (L : ℕ) (stage : Fin L → α → FreshTree n B α)
    (ρ : MState (QubitVec n)) :
    (iterStage init L stage).law ρ =
      markovChainLaw init L (fun k s => (stage k s).law ρ) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [iterStage, law_bind, ih, markovChainLaw]

lemma law_iterLevels (J : ℕ) (lvl : (j : Fin J) → (Fin j.val → α) → FreshTree n B α)
    (ρ : MState (QubitVec n)) :
    (iterLevels J lvl).law ρ = pathLaw J (fun j hist => (lvl j hist).law ρ) := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [iterLevels, law_bind, ih]
    apply dist_ext
    intro g
    rw [probExpect_pathLaw_succ, probExpect_map, probExpect_bind]
    refine Finset.sum_congr rfl fun hist _ => ?_
    simp [law_map, probExpect_map]

lemma tvLe_iterStage (init : α) (L : ℕ) (stage : Fin L → α → FreshTree n B α)
    (K : Fin L → α → MState (QubitVec n) → ProbDistribution α)
    (ξ : Fin L → ℝ)
    (htv : ∀ k s ρ, tvDist ((stage k s).law ρ) (K k s ρ) ≤ ξ k)
    (ρ : MState (QubitVec n)) :
    tvDist ((iterStage init L stage).law ρ)
      (markovChainLaw init L (fun k s => K k s ρ)) ≤ ∑ k, ξ k := by
  induction L with
  | zero => simp [iterStage,law,markovChainLaw,tvDist]
  | succ L ih =>
    rw [iterStage, law_bind, markovChainLaw, Fin.sum_univ_castSucc]
    exact (tvDist_probBind_snd_le (fun s => htv (Fin.last L) s ρ)).trans
      (add_le_add (ih (fun k => stage k.castSucc) (fun k => K k.castSucc)
        (fun k => ξ k.castSucc) (fun k => htv k.castSucc)) le_rfl)

lemma tvLe_iterLevels (J : ℕ) (lvl : (j : Fin J) → (Fin j.val → α) → FreshTree n B α)
    (K : (j : Fin J) → (Fin j.val → α) → MState (QubitVec n) → ProbDistribution α)
    (ξ : Fin J → ℝ)
    (htv : ∀ j hist ρ, tvDist ((lvl j hist).law ρ) (K j hist ρ) ≤ ξ j)
    (ρ : MState (QubitVec n)) :
    tvDist ((iterLevels J lvl).law ρ)
      (pathLaw J (fun j hist => K j hist ρ)) ≤ ∑ j, ξ j := by
  rw [law_iterLevels]
  exact tvDist_pathLaw_le J _ _ ξ (fun j hist => htv j hist ρ)

end WUP.GeneralTomography.FreshTree
