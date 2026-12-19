import Deletion
import Moments

open scoped BigOperators Matrix InnerProductSpace ComplexOrder

namespace MixedSinglet

abbrev ChainSpace (d N : ℕ) := EuclideanSpace ℂ (Word d N)

/-- The simultaneous kernel of all bond projections. -/
noncomputable def ground (d n : ℕ) : Submodule ℂ (ChainSpace d (n + 2)) :=
  ⨅ i : Fin (n + 1), LinearMap.ker (bond d n i).toEuclideanLin

theorem mem_ground_iff {d n : ℕ} {x : ChainSpace d (n + 2)} :
    x ∈ ground d n ↔ ∀ i : Fin (n + 1), (bond d n i).toEuclideanLin x = 0 := by
  simp [ground, Submodule.mem_iInf]

/-- The matrix of the orthogonal projection onto a finite-dimensional coordinate subspace. -/
noncomputable def subspaceProjection {α : Type*} [Fintype α] [DecidableEq α]
    (U : Submodule ℂ (EuclideanSpace ℂ α)) : Matrix α α ℂ :=
  Matrix.toEuclideanLin.symm U.starProjection.toLinearMap

private theorem subspaceProjection_map {α : Type*} [Fintype α] [DecidableEq α]
    (U : Submodule ℂ (EuclideanSpace ℂ α)) :
    (subspaceProjection U).toEuclideanLin = U.starProjection.toLinearMap :=
  LinearEquiv.apply_symm_apply _ _

private theorem subspaceProjection_adjoint {α : Type*} [Fintype α] [DecidableEq α]
    (U : Submodule ℂ (EuclideanSpace ℂ α)) :
    (subspaceProjection U)ᴴ = subspaceProjection U := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, subspaceProjection_map]
  exact U.starProjection_isSymmetric.adjoint_eq

private theorem subspaceProjection_idempotent {α : Type*} [Fintype α] [DecidableEq α]
    (U : Submodule ℂ (EuclideanSpace ℂ α)) :
    subspaceProjection U * subspaceProjection U = subspaceProjection U := by
  apply Matrix.toEuclideanLin.injective
  simp only [Matrix.toLpLin_mul_same, subspaceProjection_map]
  exact congrArg ContinuousLinearMap.toLinearMap U.isIdempotentElem_starProjection

private theorem subspaceProjection_trace_eq {α : Type*} [Fintype α] [DecidableEq α]
    (U : Submodule ℂ (EuclideanSpace ℂ α)) :
    (subspaceProjection U).trace = (Module.finrank ℂ U : ℂ) := by
  have hproj : LinearMap.IsProj U (subspaceProjection U).toEuclideanLin := by
    rw [subspaceProjection_map]
    exact ⟨fun x => U.starProjection_apply_mem x, fun _ hx =>
      Submodule.starProjection_eq_self_iff.mpr hx⟩
  rw [← hproj.trace, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun _ ℂ).toBasis]
  simp

/-- The matrix of the orthogonal ground-space projection. -/
noncomputable def groundProjection (d n : ℕ) :
    Matrix (Word d (n + 2)) (Word d (n + 2)) ℂ :=
  subspaceProjection (ground d n)

@[simp] theorem groundProjection_toEuclideanLin (d n : ℕ) :
    (groundProjection d n).toEuclideanLin = (ground d n).starProjection.toLinearMap :=
  subspaceProjection_map (ground d n)

theorem groundProjection_adjoint (d n : ℕ) :
    (groundProjection d n)ᴴ = groundProjection d n :=
  subspaceProjection_adjoint (ground d n)

theorem groundProjection_mul_self (d n : ℕ) :
    groundProjection d n * groundProjection d n = groundProjection d n :=
  subspaceProjection_idempotent (ground d n)

theorem groundProjection_trace (d n : ℕ) :
    Matrix.trace (groundProjection d n) = (Module.finrank ℂ (ground d n) : ℂ) :=
  subspaceProjection_trace_eq (ground d n)

/-- A one-sided dimension recurrence for an open chain gives uniform growth by
at least a factor of five halves when the site dimension is at least three. -/
theorem dimension_growth
    (d : ℕ) (hd : 3 ≤ d) (D : ℕ → ℕ) (hzero : D 0 = 1) (hone : D 1 = d)
    (hstep : ∀ n, d * D (n + 1) ≤ D (n + 2) + D n) :
    ∀ n, 5 * D n ≤ 2 * D (n + 1) := by
  intro n
  induction n with
  | zero =>
    rw [hzero, hone]
    omega
  | succ n ih =>
    change 5 * D (n + 1) ≤ 2 * D (n + 2)
    have hd' : 3 * D (n + 1) ≤ d * D (n + 1) := Nat.mul_le_mul_right _ hd
    specialize hstep n
    omega

/-- The common kernel of the two boundary evaluations and the joining cup
contains at least a twenty-fifth of the product ground dimension. -/
theorem dimension_good_lower
    {a b a' b' L : ℕ} (ha : 5 * a' ≤ 2 * a) (hb : 5 * b' ≤ 2 * b)
    (hL : a * b ≤ L + a' * b + a * b' + a' * b') :
    a * b ≤ 25 * L := by
  have hab₁ := Nat.mul_le_mul_right b ha
  have hab₂ := Nat.mul_le_mul_left a hb
  have hab₃ := Nat.mul_le_mul ha hb
  have hm₁ : 5 * a' * b = 5 * (a' * b) := by ring
  have hm₂ : a * (5 * b') = 5 * (a * b') := by ring
  have hm₃ : 5 * a' * (5 * b') = 25 * (a' * b') := by ring
  have hm₄ : 2 * a * b = 2 * (a * b) := by ring
  have hm₅ : a * (2 * b) = 2 * (a * b) := by ring
  have hm₆ : 2 * a * (2 * b) = 4 * (a * b) := by ring
  rw [hm₁, hm₄] at hab₁
  rw [hm₂, hm₅] at hab₂
  rw [hm₃, hm₆] at hab₃
  omega

/-- A map that is isometric on the range of an orthogonal projection has
Hilbert–Schmidt square at least the trace of that projection. -/
theorem trace_adjoint_mul_ge_of_isometry_on_projection
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (A : Matrix β α ℂ) (R : Matrix α α ℂ)
    (hR : Rᴴ = R) (hRR : R * R = R) (hA : (A * R)ᴴ * (A * R) = R) :
    R.trace.re ≤ (Aᴴ * A).trace.re := by
  have hterm : 0 ≤ ((A * (1 - R))ᴴ * (A * (1 - R))).trace.re := by
    have hpos := (Matrix.posSemidef_conjTranspose_mul_self (A * (1 - R))).trace_nonneg
    exact Complex.nonneg_iff.mp hpos |>.1
  have htraceR : ((A * R)ᴴ * (A * R)).trace = (Aᴴ * A * R).trace := by
    rw [Matrix.conjTranspose_mul, hR, Matrix.mul_assoc R, ← Matrix.mul_assoc Aᴴ,
      Matrix.trace_mul_comm R, Matrix.mul_assoc (Aᴴ * A), hRR]
  have htraceC : ((A * (1 - R))ᴴ * (A * (1 - R))).trace =
      (Aᴴ * A * (1 - R)).trace := by
    have hcc : (1 - R) * (1 - R) = 1 - R := by
      simp [Matrix.sub_mul, Matrix.mul_sub, hRR]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hR,
      Matrix.mul_assoc (1 - R), ← Matrix.mul_assoc Aᴴ, Matrix.trace_mul_comm (1 - R),
      Matrix.mul_assoc (Aᴴ * A), hcc]
  rw [htraceC, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re] at hterm
  rw [hA] at htraceR
  rw [← htraceR] at hterm
  linarith

section BlockGround

variable {α β : Type*}

/-- Amplitudes satisfying the ground-space conditions separately on each block. -/
def blockGround (U : Submodule ℂ (α → ℂ)) (V : Submodule ℂ (β → ℂ)) :
    Submodule ℂ (β → α → ℂ) where
  carrier := {f | (∀ b, f b ∈ U) ∧ ∀ a, (fun b => f b a) ∈ V}
  zero_mem' := ⟨fun _ => U.zero_mem, fun _ => V.zero_mem⟩
  add_mem' hf hg := ⟨fun b => U.add_mem (hf.1 b) (hg.1 b),
    fun a => V.add_mem (hf.2 a) (hg.2 a)⟩
  smul_mem' c _ hf := ⟨fun b => U.smul_mem c (hf.1 b),
    fun a => V.smul_mem c (hf.2 a)⟩

theorem mem_blockGround {U : Submodule ℂ (α → ℂ)} {V : Submodule ℂ (β → ℂ)}
    {f : β → α → ℂ} :
    f ∈ blockGround U V ↔ (∀ b, f b ∈ U) ∧ ∀ a, (fun b => f b a) ∈ V := Iff.rfl

variable [Fintype α] [Fintype β]

theorem blockGround_finrank (U : Submodule ℂ (α → ℂ)) (V : Submodule ℂ (β → ℂ)) :
    Module.finrank ℂ (blockGround U V) = Module.finrank ℂ U * Module.finrank ℂ V := by
  classical
  let k := Module.finrank ℂ U
  let b := Module.finBasis ℂ U
  let left (i : Fin k) : (α → ℂ) →ₗ[ℂ] ℂ :=
    (b.coord i).comp U.subtype.leftInverse
  have hleft (i : Fin k) (u : U) : left i u.val = b.coord i u := by
    simp only [left, LinearMap.comp_apply]
    rw [show u.val = U.subtype u by rfl, LinearMap.leftInverse_apply_of_inj U.ker_subtype]
  have hrow (f : blockGround U V) (i : Fin k) :
      (fun j => left i (f.val j)) ∈ V := by
    have hx (j : β) : f.val j = ∑ a : α, f.val j a • Pi.single a 1 := by
      funext a
      simp [Pi.single_apply]
    have hf : (fun j => left i (f.val j)) =
        ∑ a : α, left i (Pi.single a 1) • (fun j => f.val j a) := by
      funext j
      conv_lhs => rw [hx j, map_sum]
      simp [mul_comm]
    rw [hf]
    exact V.sum_mem fun a _ => V.smul_mem _ (f.prop.2 a)
  let F : blockGround U V →ₗ[ℂ] (Fin k → V) :=
    { toFun := fun f i => ⟨fun j => left i (f.val j), hrow f i⟩
      map_add' := by
        intro f g
        funext i
        apply Subtype.ext
        funext j
        exact map_add (left i) (f.val j) (g.val j)
      map_smul' := by
        intro c f
        funext i
        apply Subtype.ext
        funext j
        exact map_smul (left i) c (f.val j) }
  let unpack (g : Fin k → V) (j : β) : U := ∑ i, (g i).val j • b i
  have hunpack (g : Fin k → V) : (fun j => (unpack g j).val) ∈ blockGround U V := by
    refine mem_blockGround.mpr ⟨fun j => (unpack g j).prop, fun a => ?_⟩
    change (fun j => ((unpack g j).val) a) ∈ V
    have heq : (fun j => ((unpack g j).val) a) =
        ∑ i : Fin k, (b i).val a • (g i).val := by
      funext j
      simp only [unpack, Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul,
        Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [heq]
    exact V.sum_mem fun i _ => V.smul_mem _ (g i).prop
  have hcoeff (g : Fin k → V) (i : Fin k) (j : β) :
      b.coord i (unpack g j) = (g i).val j := by
    have hc (x : Fin k) : b.coord i (b x) = if x = i then 1 else 0 := by
      change b.repr (b x) i = _
      rw [b.repr_self]
      simp [Finsupp.single_apply, eq_comm]
    simp [unpack, hc]
  have hinj : Function.Injective F := by
    intro f g hfg
    apply Subtype.ext
    funext j
    let fj : U := ⟨f.val j, f.prop.1 j⟩
    let gj : U := ⟨g.val j, g.prop.1 j⟩
    have heq : fj = gj := by
      apply b.repr.injective
      ext i
      change b.coord i fj = b.coord i gj
      rw [← hleft, ← hleft]
      exact congrArg (fun h : Fin k → V => (h i).val j) hfg
    exact congrArg Subtype.val heq
  have hsurj : Function.Surjective F := by
    intro g
    refine ⟨⟨fun j => (unpack g j).val, hunpack g⟩, ?_⟩
    funext i
    apply Subtype.ext
    funext j
    change left i (unpack g j).val = (g i).val j
    rw [hleft, hcoeff]
  rw [(LinearEquiv.ofBijective F ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_pi_fintype]
  simp [k]

end BlockGround

section Amplitudes

abbrev Amplitudes (d N : ℕ) := Word d N → ℂ

/-- Replace the two specified sites by the same basis label. -/
def setCupPair {d N : ℕ} (i j : Fin N) (a : Fin d) (w : Word d N) : Word d N :=
  Function.update (Function.update w i a) j a

def cupTest {d N : ℕ} (i j : Fin N) : Amplitudes d N →ₗ[ℂ] Amplitudes d N where
  toFun f w := ∑ a : Fin d, f (setCupPair i j a w)
  map_add' f g := by
    funext w
    exact Finset.sum_add_distrib
  map_smul' c f := by
    funext w
    exact (Finset.mul_sum _ _ _).symm

/-- Ground space in the coordinate basis for arbitrary lengths, including zero and one. -/
def coordinateGround (d N : ℕ) : Submodule ℂ (Amplitudes d N) :=
  ⨅ (i : ℕ) (h : i + 1 < N),
    LinearMap.ker (cupTest (⟨i, by omega⟩ : Fin N) ⟨i + 1, h⟩)

theorem mem_coordinateGround {d N : ℕ} (f : Amplitudes d N) :
    f ∈ coordinateGround d N ↔ ∀ (i : ℕ) (h : i + 1 < N) (w : Word d N),
      ∑ a : Fin d, f (setCupPair (⟨i, by omega⟩ : Fin N) ⟨i + 1, h⟩ a w) = 0 := by
  simp only [coordinateGround, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro hf i h w
    exact congrFun (hf i h) w
  · intro hf i h
    funext w
    exact hf i h w

private theorem setCupPair_insert {d n : ℕ} (i : Fin (n + 1)) (a : Fin d)
    (w : Word d (n + 2)) :
    setCupPair i.castSucc i.succ a w = insertPair i a a (erasePair i w) := by
  have heq := insertPair_erasePair i w
  funext j
  by_cases hr : j = i.succ
  · subst j
    simp [setCupPair]
  by_cases hl : j = i.castSucc
  · subst j
    simp [setCupPair, hr]
  simp only [setCupPair, Function.update_of_ne hr, Function.update_of_ne hl]
  have hij : i.castSucc.val ≠ j.val := fun h => hl ((Fin.ext h).symm)
  have hrj : i.succ.val ≠ j.val := fun h => hr ((Fin.ext h).symm)
  by_cases hj : j.val < i.val
  · have hv := congrFun heq j
    rw [insertPair_apply_before i (w i.castSucc) (w i.succ) (erasePair i w) j hj] at hv
    rw [insertPair_apply_before i a a (erasePair i w) j hj]
    exact hv.symm
  · have hj' : i.val + 1 < j.val := by
      simp only [Fin.val_castSucc, Fin.val_succ] at hij hrj
      omega
    have hv := congrFun heq j
    rw [insertPair_apply_after i (w i.castSucc) (w i.succ) (erasePair i w) j hj'] at hv
    rw [insertPair_apply_after i a a (erasePair i w) j hj']
    exact hv.symm

theorem bond_mulVec_eq_zero_iff {d n : ℕ} (hd : d ≠ 0) (i : Fin (n + 1))
    (f : Amplitudes d (n + 2)) :
    (bond d n i) *ᵥ f = 0 ↔ (cupInsert d n i)ᴴ *ᵥ f = 0 := by
  let g := (cupInsert d n i)ᴴ *ᵥ f
  let a : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
  have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [bond, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  change ((d : ℂ)⁻¹ • ((cupInsert d n i) *ᵥ g)) = 0 ↔ g = 0
  constructor
  · intro h
    funext w
    have hv := congrFun h (insertPair i a a w)
    simp [Pi.smul_apply, cupInsert_mulVec, hdc] at hv
    exact hv
  · intro h
    simp [h]

theorem ofLp_mem_coordinateGround_iff {d n : ℕ} (hd : d ≠ 0)
    (v : ChainSpace d (n + 2)) :
    WithLp.ofLp v ∈ coordinateGround d (n + 2) ↔ v ∈ ground d n := by
  let f := WithLp.ofLp v
  let a : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
  have hb (i : Fin (n + 1)) :
      (bond d n i).toEuclideanLin v = 0 ↔ (cupInsert d n i)ᴴ *ᵥ f = 0 := by
    rw [← bond_mulVec_eq_zero_iff hd]
    simp [Matrix.toLpLin_apply, f]
  rw [mem_coordinateGround, mem_ground_iff]
  constructor
  · intro h i
    apply (hb i).mpr
    funext w
    rw [cupInsert_adjoint_mulVec]
    change ∑ a', f (insertPair i a' a' w) = 0
    have htest := h i.val (by omega) (insertPair i a a w)
    change ∑ a', f (setCupPair i.castSucc i.succ a' (insertPair i a a w)) = 0 at htest
    rw [← htest]
    apply Finset.sum_congr rfl
    intro a' _
    rw [setCupPair_insert (i := i), erasePair_insertPair]
  · intro h j hj w
    let i : Fin (n + 1) := ⟨j, by omega⟩
    change ∑ a', f (setCupPair i.castSucc i.succ a' w) = 0
    calc
      _ = ∑ a', f (insertPair i a' a' (erasePair i w)) :=
        Finset.sum_congr rfl (fun a' _ => congrArg f (setCupPair_insert i a' w))
      _ = _ := by rw [← cupInsert_adjoint_mulVec, (hb i).mp (h i)]; rfl

private theorem update_append_left {d a b : ℕ} (x : Word d a) (y : Word d b)
    (i : Fin a) (t : Fin d) :
    Function.update (Fin.append x y) (i.castAdd b) t =
      Fin.append (Function.update x i t) y := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · by_cases h : j = i
    · subst j
      simp
    · have hji : j.castAdd b ≠ i.castAdd b :=
        fun heq => h (Fin.ext (congrArg (fun z : Fin (a + b) => z.val) heq))
      rw [Function.update_of_ne hji, Fin.append_left, Fin.append_left, Function.update_of_ne h]
  · rw [Function.update_of_ne, Fin.append_right, Fin.append_right]
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega

private theorem update_append_right {d a b : ℕ} (x : Word d a) (y : Word d b)
    (i : Fin b) (t : Fin d) :
    Function.update (Fin.append x y) (i.natAdd a) t =
      Fin.append x (Function.update y i t) := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · rw [Function.update_of_ne, Fin.append_left, Fin.append_left]
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  · by_cases h : j = i
    · subst j
      simp
    · rw [Function.update_of_ne (fun hji => h (Fin.ext (by
            have hv := congrArg Fin.val hji
            simp only [Fin.val_natAdd] at hv
            omega))),
        Fin.append_right, Fin.append_right, Function.update_of_ne h]

private theorem setCupPair_append_left {d a b : ℕ} (x : Word d a) (y : Word d b)
    (i j : Fin a) (t : Fin d) :
    setCupPair (i.castAdd b) (j.castAdd b) t (Fin.append x y) =
      Fin.append (setCupPair i j t x) y := by
  unfold setCupPair
  rw [update_append_left, update_append_left]

private theorem setCupPair_append_right {d a b : ℕ} (x : Word d a) (y : Word d b)
    (i j : Fin b) (t : Fin d) :
    setCupPair (i.natAdd a) (j.natAdd a) t (Fin.append x y) =
      Fin.append x (setCupPair i j t y) := by
  unfold setCupPair
  rw [update_append_right, update_append_right]

/-- Reindex full-chain amplitudes by the ordered left and right words. -/
def splitAmplitudes (d a b : ℕ) :
    Amplitudes d (a + b) ≃ₗ[ℂ] (Word d b → Word d a → ℂ) where
  toFun f y x := f (Fin.append x y)
  invFun f w := f (w ∘ Fin.natAdd a) (w ∘ Fin.castAdd b)
  left_inv f := by
    funext w
    change f (Fin.append (fun i => w (i.castAdd b)) (fun i => w (i.natAdd a))) = f w
    rw [Fin.append_castAdd_natAdd]
  right_inv f := by
    funext y x
    have hx : Fin.append x y ∘ Fin.castAdd b = x := by
      funext j
      exact Fin.append_left x y j
    have hy : Fin.append x y ∘ Fin.natAdd a = y := by
      funext j
      exact Fin.append_right x y j
    change f (Fin.append x y ∘ Fin.natAdd a) (Fin.append x y ∘ Fin.castAdd b) = f y x
    rw [hx, hy]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Cutting a ground amplitude at any bond preserves all within-block conditions. -/
theorem splitAmplitudes_mem_blockGround {d a b : ℕ} {f : Amplitudes d (a + b)}
    (hf : f ∈ coordinateGround d (a + b)) :
    splitAmplitudes d a b f ∈ blockGround (coordinateGround d a) (coordinateGround d b) := by
  rw [mem_blockGround]
  have h := (mem_coordinateGround f).mp hf
  constructor
  · intro y
    apply (mem_coordinateGround _).mpr
    intro i hi x
    have hs := h i (by omega) (Fin.append x y)
    let l : Fin a := ⟨i, by omega⟩
    let r : Fin a := ⟨i + 1, hi⟩
    change (∑ t, f (Fin.append (setCupPair l r t x) y)) = 0
    change (∑ t, f (setCupPair (l.castAdd b) (r.castAdd b) t (Fin.append x y))) = 0 at hs
    convert hs using 1
    apply Finset.sum_congr rfl
    exact fun t _ => congrArg f (setCupPair_append_left x y l r t).symm
  · intro x
    apply (mem_coordinateGround _).mpr
    intro i hi y
    have hs := h (a + i) (by omega) (Fin.append x y)
    let l : Fin b := ⟨i, by omega⟩
    let r : Fin b := ⟨i + 1, hi⟩
    change (∑ t, f (Fin.append x (setCupPair l r t y))) = 0
    have hright : (⟨a + i + 1, by omega⟩ : Fin (a + b)) = r.natAdd a := by
      apply Fin.ext
      simp [r, Nat.add_assoc]
    rw [hright] at hs
    change (∑ t, f (setCupPair (l.natAdd a) (r.natAdd a) t (Fin.append x y))) = 0 at hs
    convert hs using 1
    apply Finset.sum_congr rfl
    exact fun t _ => congrArg f (setCupPair_append_right x y l r t).symm

theorem snoc_restrict_mem_coordinateGround {d n : ℕ} {f : Amplitudes d (n + 1)}
    (hf : f ∈ coordinateGround d (n + 1)) (c : Fin d) :
    (fun w => f (Fin.snoc w c)) ∈ coordinateGround d n := by
  rw [mem_coordinateGround]
  intro i hi w
  let l : Fin n := ⟨i, by omega⟩
  let r : Fin n := ⟨i + 1, hi⟩
  have hz := (mem_coordinateGround f).mp hf i (by omega) (Fin.snoc w c)
  change (∑ t, f (setCupPair l.castSucc r.castSucc t (Fin.snoc w c))) = 0 at hz
  change (∑ t, f (Fin.snoc (setCupPair l r t w) c)) = 0
  convert hz using 1
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  simp only [setCupPair, Fin.snoc_update]

theorem cons_restrict_mem_coordinateGround {d n : ℕ} {f : Amplitudes d (n + 1)}
    (hf : f ∈ coordinateGround d (n + 1)) (c : Fin d) :
    (fun w => f (Fin.cons c w)) ∈ coordinateGround d n := by
  rw [mem_coordinateGround]
  intro i hi w
  let l : Fin n := ⟨i, by omega⟩
  let r : Fin n := ⟨i + 1, hi⟩
  have hz := (mem_coordinateGround f).mp hf (i + 1) (by omega) (Fin.cons c w)
  change (∑ t, f (setCupPair l.succ r.succ t (Fin.cons c w))) = 0 at hz
  change (∑ t, f (Fin.cons c (setCupPair l r t w))) = 0
  convert hz using 1
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  simp only [setCupPair, Fin.cons_update]

/-- Contract the neighboring end sites of two ground blocks with the cup. -/
def seamContraction {d a b : ℕ} :
    blockGround (coordinateGround d (a + 1)) (coordinateGround d (b + 1)) →ₗ[ℂ]
      blockGround (coordinateGround d a) (coordinateGround d b) where
  toFun f :=
    ⟨fun y x => ∑ t : Fin d, f.val (Fin.cons t y) (Fin.snoc x t), by
      apply mem_blockGround.mpr
      constructor
      · intro y
        rw [show (fun x => ∑ t : Fin d, f.val (Fin.cons t y) (Fin.snoc x t)) =
          (∑ t : Fin d, fun x => f.val (Fin.cons t y) (Fin.snoc x t)) by
            funext x
            simp only [Finset.sum_apply]]
        exact (coordinateGround d a).sum_mem
          (fun t _ => snoc_restrict_mem_coordinateGround (f.prop.1 (Fin.cons t y)) t)
      · intro x
        rw [show (fun y => ∑ t : Fin d, f.val (Fin.cons t y) (Fin.snoc x t)) =
          (∑ t : Fin d, fun y => f.val (Fin.cons t y) (Fin.snoc x t)) by
            funext y
            simp only [Finset.sum_apply]]
        exact (coordinateGround d b).sum_mem
          (fun t _ => cons_restrict_mem_coordinateGround (f.prop.2 (Fin.snoc x t)) t)⟩
  map_add' f g := by
    apply Subtype.ext
    funext y x
    change (∑ t : Fin d, (f.val (Fin.cons t y) (Fin.snoc x t) +
        g.val (Fin.cons t y) (Fin.snoc x t))) =
      (∑ t : Fin d, f.val (Fin.cons t y) (Fin.snoc x t)) +
        (∑ t : Fin d, g.val (Fin.cons t y) (Fin.snoc x t))
    exact Finset.sum_add_distrib
  map_smul' c f := by
    apply Subtype.ext
    funext y x
    change (∑ t : Fin d, c * f.val (Fin.cons t y) (Fin.snoc x t)) =
      c * (∑ t : Fin d, f.val (Fin.cons t y) (Fin.snoc x t))
    exact (Finset.mul_sum _ _ _).symm

theorem joinAmplitudes_mem_coordinateGround_iff {d a b : ℕ}
    (f : blockGround (coordinateGround d (a + 1)) (coordinateGround d (b + 1))) :
    (splitAmplitudes d (a + 1) (b + 1)).symm f.val ∈
        coordinateGround d ((a + 1) + (b + 1)) ↔ seamContraction f = 0 := by
  let A := splitAmplitudes d (a + 1) (b + 1)
  let F := A.symm f.val
  have hF (x : Word d (a + 1)) (y : Word d (b + 1)) : F (Fin.append x y) = f.val y x :=
    congrFun (congrFun (A.apply_symm_apply f.val) y) x
  let l : Fin ((a + 1) + (b + 1)) := (Fin.last a).castAdd (b + 1)
  let r : Fin ((a + 1) + (b + 1)) := (0 : Fin (b + 1)).natAdd (a + 1)
  have hm (x : Word d a) (y : Word d b) (u v t : Fin d) :
      setCupPair l r t (Fin.append (Fin.snoc x u) (Fin.cons v y)) =
        Fin.append (Fin.snoc x t) (Fin.cons t y) := by
    unfold setCupPair l r
    rw [update_append_left, update_append_right, Fin.update_snoc_last, Fin.update_cons_zero]
  change F ∈ coordinateGround d ((a + 1) + (b + 1)) ↔ _
  rw [mem_coordinateGround]
  constructor
  · intro h
    apply Subtype.ext
    funext y x
    change ∑ t : Fin d, f.val (Fin.cons t y) (Fin.snoc x t) = 0
    by_cases hd : d = 0
    · subst d
      simp
    let t₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
    have hs := h a (by omega) (Fin.append (Fin.snoc x t₀) (Fin.cons t₀ y))
    change (∑ t : Fin d, F (setCupPair l r t (Fin.append (Fin.snoc x t₀) (Fin.cons t₀ y)))) = 0 at hs
    rw [← hs]
    exact Finset.sum_congr rfl (fun t _ => by rw [hm, hF])
  · intro h i hi w
    let x : Word d (a + 1) := fun j => w (j.castAdd (b + 1))
    let y : Word d (b + 1) := fun j => w (j.natAdd (a + 1))
    have hw : Fin.append x y = w := Fin.append_castAdd_natAdd
    rw [← hw]
    obtain hlt | heq | hgt := lt_trichotomy i a
    · let l' : Fin (a + 1) := ⟨i, by omega⟩
      let r' : Fin (a + 1) := ⟨i + 1, by omega⟩
      have hz := (mem_coordinateGround (f.val y)).mp (f.prop.1 y) i (by omega) x
      change (∑ t, F (setCupPair (l'.castAdd (b + 1)) (r'.castAdd (b + 1)) t (Fin.append x y))) = 0
      rw [← hz]
      exact Finset.sum_congr rfl (fun t _ => by rw [setCupPair_append_left, hF])
    · subst i
      have hx : Fin.snoc (fun j : Fin a => x j.castSucc) (x (Fin.last a)) = x :=
        Fin.snoc_init_self _
      have hy : Fin.cons (y 0) (Fin.tail y) = y := Fin.cons_self_tail _
      have hz := congrFun (congrFun (congrArg Subtype.val h) (Fin.tail y))
        (fun j : Fin a => x j.castSucc)
      change (∑ t, f.val (Fin.cons t (Fin.tail y)) (Fin.snoc (fun j : Fin a => x j.castSucc) t)) = 0 at hz
      change (∑ t, F (setCupPair l r t (Fin.append x y))) = 0
      rw [← hz]
      apply Finset.sum_congr rfl
      intro t _
      conv_lhs => rw [← hx, ← hy]
      rw [hm, hF]
    · let i' := i - (a + 1)
      have hsum : a + 1 + i' = i := by dsimp [i']; omega
      have hsmall : i' + 1 < b + 1 := by omega
      let l' : Fin (b + 1) := ⟨i', by omega⟩
      let r' : Fin (b + 1) := ⟨i' + 1, hsmall⟩
      have heql : (⟨i, by omega⟩ : Fin ((a + 1) + (b + 1))) = l'.natAdd (a + 1) := by
        apply Fin.ext
        exact hsum.symm
      have heqr : (⟨i + 1, hi⟩ : Fin ((a + 1) + (b + 1))) = r'.natAdd (a + 1) := by
        apply Fin.ext
        change i + 1 = a + 1 + (i' + 1)
        omega
      have hz := (mem_coordinateGround (fun y => f.val y x)).mp (f.prop.2 x) i' hsmall y
      rw [heql, heqr, ← hz]
      exact Finset.sum_congr rfl (fun t _ => by rw [setCupPair_append_right, hF])

noncomputable abbrev groundDimension (d N : ℕ) : ℕ := Module.finrank ℂ (coordinateGround d N)

theorem groundDimension_zero (d : ℕ) : groundDimension d 0 = 1 := by
  have h : coordinateGround d 0 = ⊤ := by
    ext f
    simp only [mem_coordinateGround, Submodule.mem_top, iff_true]
    intro i hi
    omega
  rw [groundDimension, h, finrank_top, Module.finrank_pi]
  simp [Word]

theorem groundDimension_one (d : ℕ) : groundDimension d 1 = d := by
  have h : coordinateGround d 1 = ⊤ := by
    ext f
    simp only [mem_coordinateGround, Submodule.mem_top, iff_true]
    intro i hi
    omega
  rw [groundDimension, h, finrank_top, Module.finrank_pi]
  simp [Word]

theorem groundDimension_join_lower (d a b : ℕ) :
    groundDimension d (a + 1) * groundDimension d (b + 1) ≤
      groundDimension d ((a + 1) + (b + 1)) + groundDimension d a * groundDimension d b := by
  let f := @seamContraction d a b
  let A := splitAmplitudes d (a + 1) (b + 1)
  let e : LinearMap.ker f ≃ₗ[ℂ] coordinateGround d ((a + 1) + (b + 1)) :=
    { toFun x := ⟨A.symm x.val.val, (joinAmplitudes_mem_coordinateGround_iff x.val).mpr x.prop⟩
      invFun y := ⟨⟨A y.val, splitAmplitudes_mem_blockGround y.prop⟩, by
        have hz := (joinAmplitudes_mem_coordinateGround_iff
          ⟨A y.val, splitAmplitudes_mem_blockGround y.prop⟩).mp
        apply hz
        simpa only [A, LinearEquiv.symm_apply_apply] using y.prop⟩
      left_inv x := by
        apply Subtype.ext
        apply Subtype.ext
        exact A.apply_symm_apply x.val.val
      right_inv y := by
        apply Subtype.ext
        exact A.symm_apply_apply y.val
      map_add' x y := by
        apply Subtype.ext
        exact map_add A.symm x.val.val y.val.val
      map_smul' c x := by
        apply Subtype.ext
        exact map_smul A.symm c x.val.val }
  have h := Nat.add_le_add_left (f.range.finrank_le) (Module.finrank ℂ (LinearMap.ker f))
  rw [add_comm (Module.finrank ℂ (LinearMap.ker f)) _, f.finrank_range_add_finrank_ker,
    e.finrank_eq, blockGround_finrank, blockGround_finrank] at h
  exact h

theorem groundDimension_join_upper (d a b : ℕ) :
    groundDimension d (a + b) ≤ groundDimension d a * groundDimension d b := by
  let g : coordinateGround d (a+b) →ₗ[ℂ]
      blockGround (coordinateGround d a) (coordinateGround d b) :=
    { toFun f := ⟨splitAmplitudes d a b f.val, splitAmplitudes_mem_blockGround f.prop⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hinj : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    exact (splitAmplitudes d a b).injective (congrArg Subtype.val h)
  rw [← blockGround_finrank]
  exact LinearMap.finrank_le_finrank_of_injective hinj

theorem groundDimension_growth (d : ℕ) (hd : 3 ≤ d) (n : ℕ) :
    5 * groundDimension d n ≤ 2 * groundDimension d (n + 1) := by
  apply dimension_growth d hd (groundDimension d) (groundDimension_zero d) (groundDimension_one d)
  intro i
  have h := groundDimension_join_lower d i 0
  rw [groundDimension_zero, groundDimension_one, mul_one, mul_comm _ d] at h
  exact h

theorem groundDimension_pos (d : ℕ) (hd : 3 ≤ d) (n : ℕ) :
    0 < groundDimension d n := by
  induction n with
  | zero => simp [groundDimension_zero]
  | succ n ih =>
    have := groundDimension_growth d hd n
    omega

def boundaryRestriction {d n : ℕ} (word : Word d n → Word d (n+1))
    (hword : ∀ f ∈ coordinateGround d (n+1), (fun w => f (word w)) ∈ coordinateGround d n) :
    coordinateGround d (n+1) →ₗ[ℂ] coordinateGround d n where
  toFun f := ⟨fun w => f.val (word w), hword f.val f.prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The ground states whose amplitude vanishes at a fixed boundary color. -/
def vanishingBoundary {d n : ℕ} (word : Word d n → Word d (n+1)) :
    Submodule ℂ (Amplitudes d (n+1)) :=
  coordinateGround d (n+1) ⊓ LinearMap.ker
    ({ toFun := fun (f : Amplitudes d (n+1)) w => f (word w)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Amplitudes d (n+1) →ₗ[ℂ] Amplitudes d n)

theorem vanishingBoundary_finrank {d n : ℕ} (word : Word d n → Word d (n+1))
    (hword : ∀ f ∈ coordinateGround d (n+1), (fun w => f (word w)) ∈ coordinateGround d n) :
    groundDimension d (n+1) ≤ Module.finrank ℂ (vanishingBoundary word) + groundDimension d n := by
  let f := boundaryRestriction word hword
  let e : LinearMap.ker f ≃ₗ[ℂ] vanishingBoundary word :=
    { toFun x := ⟨x.val.val, x.val.prop, by
        exact congrArg Subtype.val (LinearMap.mem_ker.mp x.prop)⟩
      invFun x := ⟨⟨x.val, x.prop.1⟩, by
        apply LinearMap.mem_ker.mpr
        apply Subtype.ext
        exact LinearMap.mem_ker.mp x.prop.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  change Module.finrank ℂ (coordinateGround d (n+1)) ≤
    Module.finrank ℂ (vanishingBoundary word) + groundDimension d n
  rw [← f.finrank_range_add_finrank_ker, e.finrank_eq]
  exact (Nat.add_comm _ _).le.trans (Nat.add_le_add_left f.range.finrank_le _)

def boundaryZeroBlocks {d a b : ℕ} (c e : Fin d) :
    Submodule ℂ (Word d (b+1) → Word d (a+1) → ℂ) :=
  blockGround (vanishingBoundary fun w : Word d a => Fin.snoc w c)
    (vanishingBoundary fun w : Word d b => Fin.cons e w)

def seamOnBoundaryZero {d a b : ℕ} (c e : Fin d) :
    (@boundaryZeroBlocks d a b c e) →ₗ[ℂ]
      blockGround (coordinateGround d a) (coordinateGround d b) :=
  seamContraction.comp (Submodule.inclusion (fun _ hf =>
    mem_blockGround.mpr ⟨fun y => hf.1 y |>.1, fun x => hf.2 x |>.1⟩))

theorem boundaryZeroBlocks_finrank {d a b : ℕ} (c e : Fin d) :
    groundDimension d (a+1) * groundDimension d (b+1) ≤
      Module.finrank ℂ (@boundaryZeroBlocks d a b c e) +
        groundDimension d a * groundDimension d (b+1) +
        groundDimension d (a+1) * groundDimension d b := by
  let L := vanishingBoundary (fun w : Word d a => Fin.snoc w c)
  let R := vanishingBoundary (fun w : Word d b => Fin.cons e w)
  have hL := vanishingBoundary_finrank (fun w : Word d a => Fin.snoc w c)
    (fun _ hf => snoc_restrict_mem_coordinateGround hf c)
  have hR := vanishingBoundary_finrank (fun w : Word d b => Fin.cons e w)
    (fun _ hf => cons_restrict_mem_coordinateGround hf e)
  have hLupper : Module.finrank ℂ L ≤ groundDimension d (a+1) :=
    Submodule.finrank_mono inf_le_left
  change _ ≤ Module.finrank ℂ (blockGround L R) + _ + _
  rw [blockGround_finrank]
  calc
    _ ≤ (Module.finrank ℂ L + groundDimension d a) * groundDimension d (b+1) :=
      Nat.mul_le_mul_right _ hL
    _ = _ + _ := by rw [Nat.add_mul]
    _ ≤ _ := by
      have hr := Nat.mul_le_mul_left (Module.finrank ℂ L) hR
      change _ ≤ Module.finrank ℂ L * (Module.finrank ℂ R + groundDimension d b) at hr
      rw [Nat.mul_add] at hr
      have hl := Nat.mul_le_mul_right (groundDimension d b) hLupper
      have hc : Module.finrank ℂ L * groundDimension d (b+1) ≤
          Module.finrank ℂ L * Module.finrank ℂ R +
            groundDimension d (a+1) * groundDimension d b := le_trans hr (Nat.add_le_add_left hl _)
      exact (Nat.add_le_add_right hc (groundDimension d a * groundDimension d (b+1))).trans_eq
        (by ac_rfl)

theorem goodBlocks_finrank_lower {d a b : ℕ} (hd : 3 ≤ d) (c e : Fin d) :
    groundDimension d (a+1) * groundDimension d (b+1) ≤
      25 * Module.finrank ℂ (LinearMap.ker (@seamOnBoundaryZero d a b c e)) := by
  let f := @seamOnBoundaryZero d a b c e
  have h := boundaryZeroBlocks_finrank (a := a) (b := b) c e
  have hk := f.finrank_range_add_finrank_ker
  have hr := f.range.finrank_le
  rw [blockGround_finrank] at hr
  change _ ≤ groundDimension d a * groundDimension d b at hr
  apply dimension_good_lower (groundDimension_growth d hd a) (groundDimension_growth d hd b)
  change _ ≤ Module.finrank ℂ (LinearMap.ker f) + _ + _ + _
  change _ + _ = Module.finrank ℂ (@boundaryZeroBlocks d a b c e) at hk
  omega

theorem deletePair_adjoint_mem_coordinateGround {d n : ℕ} (hd : d ≠ 0)
    (i : Fin (n+3)) (hi : 0 < i.val) (hi' : i.val < n+2) (c e : Fin d) (hce : c ≠ e)
    {f : Amplitudes d (n+2)} (hf : f ∈ coordinateGround d (n+2))
    (hL : ∀ w : Word d (n+2), w ⟨i.val - 1, by omega⟩ = c → f w = 0)
    (hR : ∀ w : Word d (n+2), w ⟨i.val, hi'⟩ = e → f w = 0) :
    (deletePair d (n+2) i c e)ᴴ *ᵥ f ∈ coordinateGround d (n+4) := by
  let D := deletePair d (n+2) i c e
  apply (ofLp_mem_coordinateGround_iff hd
    (WithLp.toLp 2 (Dᴴ *ᵥ f) : ChainSpace d (n+4))).mpr
  rw [mem_ground_iff]
  intro j
  suffices (bond d (n+2) j) *ᵥ (Dᴴ *ᵥ f) = 0 by
    simp [Matrix.toLpLin_apply, this]
  by_cases hleft : j.val + 1 < i.val
  · let p : Fin (n+1) := ⟨j.val, by omega⟩
    let q : Fin (n+1) := ⟨i.val - 2, by omega⟩
    have hcomm := bond_mul_delete_right j i p q rfl (by dsimp [q]; omega)
      (by dsimp [p, q]; omega) c e
    have hadj := congrArg Matrix.conjTranspose hcomm
    simp only [Matrix.conjTranspose_mul, bond_adjoint] at hadj
    have hz : bond d n p *ᵥ f = 0 := by
      have hmem := (ofLp_mem_coordinateGround_iff hd
        (WithLp.toLp 2 f : ChainSpace d (n+2))).mp hf
      simpa [Matrix.toLpLin_apply] using (mem_ground_iff.mp hmem) p
    rw [Matrix.mulVec_mulVec, show D = deletePair d (n+2) i c e from rfl,
      ← hadj, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
  by_cases hright : i.val + 1 < j.val
  · let p : Fin (n+1) := ⟨i.val, by omega⟩
    let q : Fin (n+1) := ⟨j.val - 2, by omega⟩
    have hcomm := bond_mul_delete_left i j p q rfl (by dsimp [q]; omega)
      (by dsimp [p, q]; omega) c e
    have hadj := congrArg Matrix.conjTranspose hcomm
    simp only [Matrix.conjTranspose_mul, bond_adjoint] at hadj
    have hz : bond d n q *ᵥ f = 0 := by
      have hmem := (ofLp_mem_coordinateGround_iff hd
        (WithLp.toLp 2 f : ChainSpace d (n+2))).mp hf
      simpa [Matrix.toLpLin_apply] using (mem_ground_iff.mp hmem) q
    rw [Matrix.mulVec_mulVec, show D = deletePair d (n+2) i c e from rfl,
      ← hadj, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
  apply (bond_mulVec_eq_zero_iff hd j _).mpr
  funext w
  rw [cupInsert_adjoint_mulVec]
  change (∑ t : Fin d, (Dᴴ *ᵥ f) (insertPair j t t w)) = 0
  apply Finset.sum_eq_zero
  intro t _
  rw [show D = deletePair d (n+2) i c e from rfl, deletePair_adjoint_mulVec]
  split_ifs with h
  · obtain h₁ | h₂ | h₃ : j.val + 1 = i.val ∨ j.val = i.val ∨ j.val = i.val + 1 := by omega
    · apply hL
      rw [erasePair_apply]
      have hx : skipPair i (⟨i.val - 1, by omega⟩ : Fin (n+2)) = j.castSucc := by
        apply Fin.ext
        rw [skipPair_val, ite_eq_left (show i.val - 1 < i.val by omega)]
        change i.val - 1 = j.val
        omega
      have hy : i.castSucc = j.succ := by
        apply Fin.ext
        exact h₁.symm
      rw [hx, insertPair_left]
      exact (insertPair_right j t t w).symm.trans (hy ▸ h.1)
    · have heq : j = i := Fin.ext h₂
      subst j
      simp only [insertPair_left, insertPair_right] at h
      exact (hce (h.1.symm.trans h.2)).elim
    · apply hR
      rw [erasePair_apply]
      have hx : skipPair i (⟨i.val, hi'⟩ : Fin (n+2)) = j.succ := by
        apply Fin.ext
        rw [skipPair_val, ite_eq_right (by simp)]
        change i.val + 2 = j.val + 1
        omega
      have hy : i.succ = j.castSucc := by
        apply Fin.ext
        exact h₃.symm
      rw [hx, insertPair_right]
      exact (insertPair_left j t t w).symm.trans (hy ▸ h.2)
  · rfl

def castAmplitudes {d N M : ℕ} (h : N = M) :
    Amplitudes d N ≃ₗ[ℂ] Amplitudes d M where
  toFun f w := f (w ∘ Fin.cast h)
  invFun f w := f (w ∘ Fin.cast h.symm)
  left_inv f := by subst M; rfl
  right_inv f := by subst M; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem castAmplitudes_mem_coordinateGround {d N M : ℕ} (h : N = M)
    {f : Amplitudes d N} (hf : f ∈ coordinateGround d N) :
    castAmplitudes h f ∈ coordinateGround d M := by
  subst M
  exact hf

theorem ground_finrank_eq_dimension {d n : ℕ} (hd : d ≠ 0) :
    Module.finrank ℂ (ground d n) = groundDimension d (n+2) := by
  let e : ground d n ≃ₗ[ℂ] coordinateGround d (n+2) :=
    { toFun x := ⟨WithLp.ofLp x.val, (ofLp_mem_coordinateGround_iff hd x.val).mpr x.prop⟩
      invFun x := ⟨WithLp.toLp 2 x.val,
        (ofLp_mem_coordinateGround_iff hd (WithLp.toLp 2 x.val)).mp x.prop⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact e.finrank_eq

theorem groundProjection_trace_pos (d n : ℕ) (hd : 3 ≤ d) :
    0 < (groundProjection d n).trace.re := by
  rw [groundProjection_trace, ground_finrank_eq_dimension (by omega : d ≠ 0)]
  simpa using (show (0 : ℝ) < groundDimension d (n+2) by
    exact_mod_cast groundDimension_pos d hd (n+2))

theorem goodBlockWitness {d n : ℕ} (hd : 3 ≤ d) (i : Fin (n+3))
    (hi : 0 < i.val) (hi' : i.val < n+2) (c e : Fin d) (hce : c ≠ e) :
    ∃ U : Submodule ℂ (ChainSpace d (n+4)),
      groundDimension d (n+4) ≤ 25 * d^2 * Module.finrank ℂ U ∧
      ∀ x ∈ U, x ∈ ground d (n+2) ∧
        (deletePair d (n+2) i c e).toEuclideanLin x ∈ ground d n ∧
        ((deletePair d (n+2) i c e)ᴴ).toEuclideanLin
          ((deletePair d (n+2) i c e).toEuclideanLin x) = x := by
  let a := i.val - 1
  let b := n+2 - (i.val + 1)
  have ha : a+1 = i.val := by dsimp [a]; omega
  have hsize : (a+1)+(b+1) = n+2 := by dsimp [a, b]; omega
  let K := LinearMap.ker (@seamOnBoundaryZero d a b c e)
  let D := deletePair d (n+2) i c e
  let C := castAmplitudes (d := d) hsize
  let J := splitAmplitudes d (a+1) (b+1)
  let G : K →ₗ[ℂ] ChainSpace d (n+2) :=
    { toFun x := WithLp.toLp 2 (C (J.symm x.val.val))
      map_add' x y := by simp [WithLp.toLp_add]
      map_smul' z x := by simp [WithLp.toLp_smul] }
  let F := D.conjTranspose.toEuclideanLin.comp G
  have hDG (x : K) : D.toEuclideanLin (F x) = G x := by
    change (D.toEuclideanLin.comp D.conjTranspose.toEuclideanLin) (G x) = G x
    rw [← Matrix.toLpLin_mul_same, show D * Dᴴ = 1 from deletePair_mul_adjoint i c e,
      Matrix.toLpLin_one]
    rfl
  have hinj : Function.Injective F := by
    intro x y heq
    have hxy : G x = G y := (hDG x).symm.trans ((congrArg (D.toEuclideanLin) heq).trans (hDG y))
    apply Subtype.ext
    apply Subtype.ext
    exact J.symm.injective (C.injective (WithLp.toLp_injective 2 hxy))
  refine ⟨F.range, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj]
    have h := groundDimension_join_upper d (a+1) ((b+1)+2)
    have h' := groundDimension_join_upper d (b+1) 2
    have hf := groundDimension_join_upper d 1 1
    rw [groundDimension_one] at hf
    have ht : (a+1) + (b+1+2) = n+4 := by omega
    rw [ht] at h
    have hK := goodBlocks_finrank_lower (a := a) (b := b) hd c e
    calc
      _ ≤ groundDimension d (a+1) * groundDimension d (b+1+2) := h
      _ ≤ groundDimension d (a+1) * (groundDimension d (b+1) * groundDimension d 2) :=
        Nat.mul_le_mul_left _ h'
      _ ≤ _ := by
        rw [← Nat.mul_assoc, pow_two]
        exact (Nat.mul_le_mul hK hf).trans_eq (by ac_rfl)
  · rintro x ⟨u, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · have hu := u.val.prop
      let f : blockGround (coordinateGround d (a+1)) (coordinateGround d (b+1)) :=
        ⟨u.val.val, mem_blockGround.mpr ⟨fun y => (hu.1 y).1, fun x => (hu.2 x).1⟩⟩
      have hz : seamContraction f = 0 := u.prop
      have hf : WithLp.ofLp (G u) ∈ coordinateGround d (n+2) :=
        castAmplitudes_mem_coordinateGround hsize ((joinAmplitudes_mem_coordinateGround_iff f).mpr hz)
      have hJ (w : Word d (n+2)) :
          WithLp.ofLp (G u) w =
            u.val.val ((w ∘ Fin.cast hsize) ∘ Fin.natAdd (a+1))
              ((w ∘ Fin.cast hsize) ∘ Fin.castAdd (b+1)) := rfl
      apply (ofLp_mem_coordinateGround_iff (by omega : d ≠ 0) (F u)).mp
      change (Dᴴ *ᵥ WithLp.ofLp (G u)) ∈ coordinateGround d (n+4)
      apply deletePair_adjoint_mem_coordinateGround (by omega) i hi hi' c e hce hf
      · intro w hw
        rw [hJ]
        let v : Word d (a+1) := (w ∘ Fin.cast hsize) ∘ Fin.castAdd (b+1)
        have hv : v (Fin.last a) = c := by
          convert hw using 1
          apply congrArg w
          apply Fin.ext
          dsimp [v, a]
        change u.val.val _ v = 0
        rw [← Fin.snoc_init_self v, hv]
        exact congrFun (LinearMap.mem_ker.mp (hu.1 _).2) (fun j : Fin a => v j.castSucc)
      · intro w hw
        rw [hJ]
        let v : Word d (b+1) := (w ∘ Fin.cast hsize) ∘ Fin.natAdd (a+1)
        have hv : v 0 = e := by
          convert hw using 1
          apply congrArg w
          exact Fin.ext (by simpa [v] using ha)
        change u.val.val v _ = 0
        conv_lhs => rw [← Fin.cons_self_tail v, hv]
        exact congrFun (LinearMap.mem_ker.mp (hu.2 _).2) (Fin.tail v)
    · rw [hDG]
      apply (ofLp_mem_coordinateGround_iff (by omega : d ≠ 0) (G u)).mp
      have hu := u.val.prop
      let f : blockGround (coordinateGround d (a+1)) (coordinateGround d (b+1)) :=
        ⟨u.val.val, mem_blockGround.mpr ⟨fun y => (hu.1 y).1, fun x => (hu.2 x).1⟩⟩
      exact castAmplitudes_mem_coordinateGround hsize
        ((joinAmplitudes_mem_coordinateGround_iff f).mpr u.prop)
    · rw [hDG]
      rfl


end Amplitudes

/-- The ground-projected deletion of two distinct site labels has a uniform
Hilbert–Schmidt squared fraction of the original ground projection. -/
theorem projectedDeletion_trace_lower (d n : ℕ) (hd : 3 ≤ d)
    (i : Fin (n+3)) (hi : 0 < i.val) (hi' : i.val < n+2) (c e : Fin d) (hce : c ≠ e) :
    let A := groundProjection d n *
      (deletePair d (n+2) i c e * groundProjection d (n+2))
    (groundProjection d (n+2)).trace.re ≤ (25 * (d : ℝ)^2) * (Aᴴ * A).trace.re := by
  dsimp only
  obtain ⟨U, hdim, hU⟩ := goodBlockWitness hd i hi hi' c e hce
  let R := subspaceProjection U
  let D := deletePair d (n+2) i c e
  let A := groundProjection d n * (D * groundProjection d (n+2))
  have hR (x : ChainSpace d (n+4)) : R.toEuclideanLin x ∈ U := by
    rw [show R = subspaceProjection U from rfl, subspaceProjection_map]
    exact U.starProjection_apply_mem x
  have hAR : A * R = D * R := by
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    have hx := hU (R.toEuclideanLin x) (hR x)
    have h₁ := Submodule.starProjection_eq_self_iff.mpr hx.1
    have h₂ := Submodule.starProjection_eq_self_iff.mpr hx.2.1
    simp only [A, Matrix.toLpLin_mul_same, LinearMap.comp_apply, groundProjection_toEuclideanLin,
      ContinuousLinearMap.coe_coe, h₁]
    exact h₂
  have hDDR : Dᴴ * (D * R) = R := by
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    exact (hU (R.toEuclideanLin x) (hR x)).2.2
  have hRR : R * R = R := subspaceProjection_idempotent U
  have hRadj : Rᴴ = R := subspaceProjection_adjoint U
  have hA : (A * R)ᴴ * (A * R) = R := by
    rw [hAR, Matrix.conjTranspose_mul, hRadj, Matrix.mul_assoc, hDDR, hRR]
  have hle := trace_adjoint_mul_ge_of_isometry_on_projection A R hRadj hRR hA
  have hRtr : R.trace.re = (Module.finrank ℂ U : ℝ) := by
    simp [R, subspaceProjection_trace_eq]
  rw [hRtr] at hle
  change (groundProjection d (n+2)).trace.re ≤ _ * (Aᴴ * A).trace.re
  rw [groundProjection_trace, ground_finrank_eq_dimension (by omega : d ≠ 0), Complex.natCast_re]
  exact (show (groundDimension d (n+4) : ℝ) ≤ (25 * (d : ℝ)^2) * (Module.finrank ℂ U : ℝ)
      by exact_mod_cast hdim).trans (mul_le_mul_of_nonneg_left hle (by positivity))

/-- Norm form of the uniform lower bound for the ground-projected deletion. -/
theorem projectedDeletion_hs_lower (d n : ℕ) (hd : 3 ≤ d)
    (i : Fin (n+3)) (hi : 0 < i.val) (hi' : i.val < n+2) (c e : Fin d) (hce : c ≠ e) :
    let A := groundProjection d n *
      (deletePair d (n+2) i c e * groundProjection d (n+2))
    ‖flatten (groundProjection d (n+2))‖ ≤ 5 * (d : ℝ) * ‖flatten A‖ := by
  let P := groundProjection d (n+2)
  let A := groundProjection d n * (deletePair d (n+2) i c e * P)
  change ‖flatten P‖ ≤ 5 * (d : ℝ) * ‖flatten A‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, mul_pow, flatten_norm_sq, flatten_norm_sq,
    show Pᴴ = P from groundProjection_adjoint d (n+2),
    show P * P = P from groundProjection_mul_self d (n+2)]
  norm_num
  exact projectedDeletion_trace_lower d n hd i hi hi' c e hce

end MixedSinglet
