/-
Copyright (c) 2026 Tjeerd Jan Heeringa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tjeerd Jan Heeringa
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.Extend

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Douglas' lemma: majorization, factorization and range inclusion

For continuous linear maps `S : G →L[𝕜] E` and `T : G →L[𝕜] F`, with `F` a Hilbert space and `E`
complete, Douglas' lemma states that the following are equivalent:
1. `S` factors through `T`, i.e. `S = U ∘L T` for some `U : F →L[𝕜] E`;
2. `‖S x‖ ≤ c * ‖T x‖` for some `c` and all `x`.

When also `E` and `G` are Hilbert spaces, these are moreover equivalent to
3. `S†.range ≤ T†.range`;
4. `S† ∘L S ≤ c ^ 2 • (T† ∘L T)` for some `c`.

See `ContinuousLinearMap.factors_tfae`.

## Main definitions

* `ContinuousLinearMap.factorsThru S T`: the explicit factor `U`. It is defined on the closure of
  `T.range` by `U (T x) = S x`, extended by continuity, and by `0` on `T.rangeᗮ`. It is the unique
  factor vanishing on `T.rangeᗮ`.

## Implementation notes

Douglas' lemma uses `‖A† x‖ ≤ c * ‖B† x‖`, but `‖S x‖ ≤ c * ‖T x‖` is the checkable condition and
using that means we can state more without using adjoints.

If `S` does not factor through `T`, `factorsThru S T` is the junk value `0`.

## References

* {cite "douglas1966"}[R. G. Douglas, _On majorization, factorization, and range inclusion of
  operators on Hilbert space_]
-/

public section

namespace ContinuousLinearMap

/-! ### Closure of the range -/

section topologicalClosure

variable {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] {σ₁₂ : R₁ →+* R₂} [RingHomSurjective σ₁₂]
  {M₁ M₂ : Type*} [TopologicalSpace M₁] [AddCommMonoid M₁] [Module R₁ M₁]
  [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R₂ M₂]
  [ContinuousAdd M₂] [ContinuousConstSMul R₂ M₂]

theorem apply_mem_topologicalClosure_range (f : M₁ →SL[σ₁₂] M₂) (x : M₁) :
    f x ∈ f.range.topologicalClosure :=
  f.range.le_topologicalClosure (LinearMap.mem_range_self _ x)

/-- Co-restricting `f` to the closure of its range gives a map with dense range. -/
theorem denseRange_codRestrict_topologicalClosure_range (f : M₁ →SL[σ₁₂] M₂) :
    DenseRange (f.toLinearMap.codRestrict _ f.apply_mem_topologicalClosure_range) := by
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
  exact (Submodule.topologicalClosure_coe _).le

end topologicalClosure

/-! ### Projection onto the closure of the range -/

section starProjection

variable {𝕜 E G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] (T : G →L[𝕜] E)
  [T.range.topologicalClosure.HasOrthogonalProjection]

/-- Projecting onto the closure of the range of `T` does not change `T`. -/
theorem starProjection_topologicalClosure_range_comp_self :
    T.range.topologicalClosure.starProjection ∘L T = T := by
  ext x
  exact Submodule.starProjection_eq_self_iff.mpr (T.apply_mem_topologicalClosure_range x)

theorem orthogonal_range_le_ker_starProjection :
    T.rangeᗮ ≤ T.range.topologicalClosure.starProjection.ker := fun _ hy ↦
  (Submodule.starProjection_apply_eq_zero_iff _).mpr (by rwa [Submodule.orthogonal_closure])

end starProjection

/-! ### Domination and the Loewner order -/

section Loewner

open scoped InnerProduct

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  {S : G →L[𝕜] E} {T : G →L[𝕜] F}

/-- Domination with constant `C` is majorization with constant `C ^ 2`. -/
theorem norm_map_le_mul_norm_map_iff_le {C : ℝ} (hC : 0 ≤ C) :
    (∀ x, ‖S x‖ ≤ C * ‖T x‖) ↔ S† ∘L S ≤ ((C ^ 2 : ℝ) : 𝕜) • (T† ∘L T) := by
  convert norm_map_le_norm_map_iff_le S ((C : 𝕜) • T) using 2
  · simp [norm_smul, abs_of_nonneg hC]
  · rw [map_smulₛₗ, RCLike.conj_ofReal, smul_comp, comp_smul, smul_smul, ← RCLike.ofReal_mul, sq]

end Loewner

/-! ### The explicit factor -/

section Construction

open scoped InnerProduct

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {S : G →L[𝕜] E} {T : G →L[𝕜] F} [hT : T.range.topologicalClosure.HasOrthogonalProjection]

/-- The factor `U` with `S = U ∘L T`, constructed explicitly: on the closure of `T.range` it is
given by `U (T x) = S x` extended by continuity, and on `T.rangeᗮ` it is `0`.

If `S` does not factor through `T`, this is a junk value (`0`). -/
-- `S.toLinearMap.extendOfNorm (T.toLinearMap.codRestrict ...) ...` computes effectively the same
-- map as `(S.toLinearMap.compLeftInverse T).fromCompletion` but makes sure that you end up in
-- `T.range.topologicalClosure` instead of in `UniformSpace.completion T.range`.
noncomputable def factorsThru (S : G →L[𝕜] E) (T : G →L[𝕜] F)
    [T.range.topologicalClosure.HasOrthogonalProjection] : F →L[𝕜] E :=
  (S : G →ₗ[𝕜] E).extendOfNorm
    ((T : G →ₗ[𝕜] F).codRestrict _ T.apply_mem_topologicalClosure_range) ∘L
    T.range.topologicalClosure.orthogonalProjectionOnto

/-! #### Characterizing properties -/

theorem factorsThru_def (S : G →L[𝕜] E) (T : G →L[𝕜] F)
    [T.range.topologicalClosure.HasOrthogonalProjection] :
    factorsThru S T =
      (S : G →ₗ[𝕜] E).extendOfNorm
        ((T : G →ₗ[𝕜] F).codRestrict _ T.apply_mem_topologicalClosure_range) ∘L
       T.range.topologicalClosure.orthogonalProjectionOnto := by
  rfl

theorem factorsThru_apply (y : F) :
    factorsThru S T y = (S : G →ₗ[𝕜] E).extendOfNorm
      ((T : G →ₗ[𝕜] F).codRestrict _ T.apply_mem_topologicalClosure_range)
      (T.range.topologicalClosure.orthogonalProjectionOnto y) := by
  rw [factorsThru, comp_apply]

theorem factorsThru_comp (h_norm : ∃ C, ∀ x, ‖S x‖ ≤ C * ‖T x‖) : factorsThru S T ∘L T = S := by
  ext x
  rw [comp_apply, factorsThru_apply,
    T.range.topologicalClosure.orthogonalProjectionOnto_mem_subspace_eq_self ⟨T x, _⟩]
  exact LinearMap.extendOfNorm_eq T.denseRange_codRestrict_topologicalClosure_range h_norm x

theorem factorsThru_self_apply (h_norm : ∃ C, ∀ x, ‖S x‖ ≤ C * ‖T x‖) (x : G) :
    factorsThru S T (T x) = S x :=
  DFunLike.congr_fun (factorsThru_comp h_norm) x

theorem factorsThru_eq_zero_of_mem_orthogonal {y : F} (hy : y ∈ T.rangeᗮ) :
    factorsThru S T y = 0 := by
  rw [factorsThru_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
    (by rwa [Submodule.orthogonal_closure]), map_zero]

theorem orthogonal_range_le_ker_factorsThru : T.rangeᗮ ≤ (factorsThru S T).ker :=
  fun _ ↦ factorsThru_eq_zero_of_mem_orthogonal

theorem factorsThru_apply_starProjection (y : F) :
    factorsThru S T (T.range.topologicalClosure.starProjection y) = factorsThru S T y := by
  rw [factorsThru_apply, factorsThru_apply, Submodule.starProjection_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- Factoring `U ∘L T` through `T` recovers `U` on the closure of `T.range`, and `0` on its
orthogonal complement. -/
theorem factorsThru_comp_self (U : F →L[𝕜] E) :
    factorsThru (U ∘L T) T = U ∘L T.range.topologicalClosure.starProjection := by
  rw [factorsThru_def, LinearMap.extendOfNorm_unique
    T.denseRange_codRestrict_topologicalClosure_range ‖U‖ (fun x ↦ U.le_opNorm (T x))
    (U ∘L T.range.topologicalClosure.subtypeL) (by ext x; simp), comp_assoc]
  rfl

/-- `factorsThru S T` is the unique factor of `S` through `T` that vanishes on `T.rangeᗮ`. -/
theorem factorsThru_unique {U : F →L[𝕜] E} (hU : U ∘L T = S) (hker : T.rangeᗮ ≤ U.ker) :
    factorsThru S T = U := by
  subst hU
  ext y
  have h := hker (T.range.orthogonal_closure ▸
    T.range.topologicalClosure.sub_starProjection_mem_orthogonal y)
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h
  rw [factorsThru_comp_self, comp_apply]
  exact h.symm

theorem factorsThru_comp_self_of_le_ker {U : F →L[𝕜] E} (hU : T.rangeᗮ ≤ U.ker) :
    factorsThru (U ∘L T) T = U :=
  factorsThru_unique rfl hU

/-- Without the norm estimate, `factorsThru` attains its junk value. -/
theorem factorsThru_of_not_dominated (h_norm : ¬ ∃ C, ∀ x, ‖S x‖ ≤ C * ‖T x‖) :
    factorsThru S T = 0 := by
  simp [factorsThru_def,
    LinearMap.extendOfNorm_of_not_bdd T.denseRange_codRestrict_topologicalClosure_range h_norm]

/-! #### Linearity in `S` -/

@[simp]
theorem factorsThru_zero : factorsThru (0 : G →L[𝕜] E) T = 0 := by
  simp [factorsThru_def,
    LinearMap.extendOfNorm_zero T.denseRange_codRestrict_topologicalClosure_range]

theorem factorsThru_smul (h_norm : ∃ C, ∀ x, ‖S x‖ ≤ C * ‖T x‖) (a : 𝕜) :
    factorsThru (a • S) T = a • factorsThru S T := by
  simp [factorsThru_def,
    LinearMap.extendOfNorm_smul T.denseRange_codRestrict_topologicalClosure_range h_norm]

theorem factorsThru_neg (h_norm : ∃ C, ∀ x, ‖S x‖ ≤ C * ‖T x‖) :
    factorsThru (-S) T = -factorsThru S T := by
  simp [factorsThru_def,
    LinearMap.extendOfNorm_neg T.denseRange_codRestrict_topologicalClosure_range h_norm]

theorem factorsThru_add {S₁ S₂ : G →L[𝕜] E} (h₁ : ∃ C, ∀ x, ‖S₁ x‖ ≤ C * ‖T x‖)
    (h₂ : ∃ C, ∀ x, ‖S₂ x‖ ≤ C * ‖T x‖) :
    factorsThru (S₁ + S₂) T = factorsThru S₁ T + factorsThru S₂ T := by
  simp [factorsThru_def,
    LinearMap.extendOfNorm_add T.denseRange_codRestrict_topologicalClosure_range h₁ h₂]

theorem factorsThru_sub {S₁ S₂ : G →L[𝕜] E} (h₁ : ∃ C, ∀ x, ‖S₁ x‖ ≤ C * ‖T x‖)
    (h₂ : ∃ C, ∀ x, ‖S₂ x‖ ≤ C * ‖T x‖) :
    factorsThru (S₁ - S₂) T = factorsThru S₁ T - factorsThru S₂ T := by
  simp [factorsThru_def,
    LinearMap.extendOfNorm_sub T.denseRange_codRestrict_topologicalClosure_range h₁ h₂]

/-! #### Range and norm -/

theorem range_factorsThru_le : (factorsThru S T).range ≤ S.range.topologicalClosure := by
  by_cases h_norm : ∃ C, ∀ x, ‖S x‖ ≤ C * ‖T x‖
  · rintro _ ⟨y, rfl⟩
    exact LinearMap.range_extendOfNorm_le
      T.denseRange_codRestrict_topologicalClosure_range h_norm
      ⟨T.range.topologicalClosure.orthogonalProjectionOnto y, rfl⟩
  · simp [factorsThru_of_not_dominated h_norm]

theorem topologicalClosure_range_factorsThru (h_norm : ∃ C, ∀ x, ‖S x‖ ≤ C * ‖T x‖) :
    (factorsThru S T).range.topologicalClosure = S.range.topologicalClosure :=
  le_antisymm
    (Submodule.topologicalClosure_minimal _ range_factorsThru_le
      S.range.isClosed_topologicalClosure)
    (Submodule.topologicalClosure_mono (by
      rintro _ ⟨x, rfl⟩
      exact ⟨T x, factorsThru_self_apply h_norm x⟩))

theorem norm_factorsThru_le {C : ℝ} (hC : 0 ≤ C) (h_norm : ∀ x, ‖S x‖ ≤ C * ‖T x‖) :
    ‖factorsThru S T‖ ≤ C := by
  rw [factorsThru_def]
  exact (opNorm_comp_le _ _).trans <| (mul_le_of_le_one_right (norm_nonneg _)
    T.range.topologicalClosure.orthogonalProjectionOnto_norm_le).trans
    (LinearMap.opNorm_extendOfNorm_le T.denseRange_codRestrict_topologicalClosure_range hC h_norm)

/-! #### Composition -/

section Comp

variable {E' H : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

theorem comp_factorsThru (h_norm : ∃ C, ∀ x, ‖S x‖ ≤ C * ‖T x‖) (V : E →L[𝕜] E') :
    V ∘L factorsThru S T = factorsThru (V ∘L S) T := by
  simp [factorsThru_def,
    LinearMap.extendOfNorm_comp T.denseRange_codRestrict_topologicalClosure_range h_norm V,
    comp_assoc]

theorem factorsThru_comp_factorsThru [CompleteSpace F] {R : G →L[𝕜] H}
    (h_norm : ∃ C, ∀ x, ‖S x‖ ≤ C * ‖T x‖) (h_norm' : ∃ C, ∀ x, ‖T x‖ ≤ C * ‖R x‖) :
    factorsThru S T ∘L factorsThru T R = factorsThru S R := by
  refine (factorsThru_unique
    (by rw [comp_assoc, factorsThru_comp h_norm', factorsThru_comp h_norm])
    fun y hy ↦ by simp [factorsThru_eq_zero_of_mem_orthogonal hy]).symm

omit [CompleteSpace H] hT in
theorem factorsThru_comp_comp [CompleteSpace F] {S : G →L[𝕜] E} {T : G →L[𝕜] F} {V : H →L[𝕜] G}
    (hV : DenseRange V) : factorsThru (S ∘L V) (T ∘L V) = factorsThru S T := by
  by_cases h_norm : ∃ C, ∀ x, ‖S x‖ ≤ C * ‖T x‖
  · refine factorsThru_unique (by rw [← comp_assoc, factorsThru_comp h_norm])
      fun y hy ↦ orthogonal_range_le_ker_factorsThru ?_
    rw [Submodule.mem_orthogonal] at hy ⊢
    rintro _ ⟨z, rfl⟩
    refine hV.induction_on (p := fun z ↦ inner 𝕜 (T z) y = 0) z
      (isClosed_eq (by fun_prop) continuous_const) fun x ↦ ?_
    exact hy _ ⟨x, rfl⟩
  · rw [factorsThru_of_not_dominated h_norm, factorsThru_of_not_dominated]
    rintro ⟨c, hc⟩
    exact h_norm ⟨c, fun z ↦ hV.induction_on (p := fun z ↦ ‖S z‖ ≤ c * ‖T z‖) z
      (isClosed_le (by fun_prop) (by fun_prop)) fun x ↦ hc x⟩

end Comp

/-! #### Special values -/

@[simp]
theorem factorsThru_self [CompleteSpace F] (T : G →L[𝕜] F) :
    factorsThru T T = T.range.topologicalClosure.starProjection :=
  factorsThru_unique T.starProjection_topologicalClosure_range_comp_self
    T.orthogonal_range_le_ker_starProjection

@[simp]
theorem factorsThru_id [CompleteSpace F] (S : F →L[𝕜] E) : factorsThru S (.id 𝕜 F) = S :=
  factorsThru_unique (comp_id S) fun y hy ↦ by simp [show y = 0 by simpa using hy]

@[simp]
theorem factorsThru_continuousLinearEquiv [CompleteSpace F] (T : G ≃L[𝕜] F) :
    factorsThru S (T : G →L[𝕜] F) = S ∘L (T.symm : F →L[𝕜] G) :=
  factorsThru_unique (by ext; simp) fun y hy ↦ by
    obtain ⟨x, rfl⟩ := T.surjective y
    have : inner 𝕜 (T x) (T x) = 0 := (Submodule.mem_orthogonal _ _).1 hy _ ⟨x, rfl⟩
    rw [inner_self_eq_zero.1 this]
    exact zero_mem _

end Construction

/-! ### The reduced solution and adjoints -/

section Adjoint

open scoped InnerProduct

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  {S : G →L[𝕜] E} {T : G →L[𝕜] F}

theorem adjoint_comp_adjoint_factorsThru (h_norm : ∃ C, ∀ x, ‖S x‖ ≤ C * ‖T x‖) :
    T† ∘L (factorsThru S T)† = S† := by
  rw [← adjoint_comp, factorsThru_comp h_norm]

omit [CompleteSpace G] in
/-- The adjoint of `factorsThru S T` is the reduced solution of Douglas' equation
`S† = T† ∘L X`: its range lies in the closure of `T.range`. -/
theorem range_adjoint_factorsThru_le : (factorsThru S T)†.range ≤ T.range.topologicalClosure := by
  rintro _ ⟨y, rfl⟩
  refine (Submodule.orthogonal_orthogonal_eq_closure T.range).le ?_
  rw [Submodule.mem_orthogonal]
  intro u hu
  change inner 𝕜 u (((factorsThru S T)†) y) = 0
  rw [adjoint_inner_right, factorsThru_eq_zero_of_mem_orthogonal hu, inner_zero_left]

theorem ker_adjoint_factorsThru (h_norm : ∃ C, ∀ x, ‖S x‖ ≤ C * ‖T x‖) :
    (factorsThru S T)†.ker = S†.ker := by
  rw [← orthogonal_range, ← orthogonal_range, ← Submodule.orthogonal_closure,
    topologicalClosure_range_factorsThru h_norm, Submodule.orthogonal_closure]

theorem adjoint_comp_self_le_of_dominated (h_norm : ∃ C, ∀ x, ‖S x‖ ≤ C * ‖T x‖) :
    S† ∘L S ≤ ((‖factorsThru S T‖ ^ 2 : ℝ) : 𝕜) • (T† ∘L T) :=
  (norm_map_le_mul_norm_map_iff_le (norm_nonneg _)).1 fun x ↦ by
    rw [← factorsThru_self_apply h_norm x]
    exact le_opNorm _ _

theorem self_comp_adjoint_eq_of_dominated (h_norm : ∃ C, ∀ x, ‖S x‖ ≤ C * ‖T x‖) :
    S ∘L S† = factorsThru S T ∘L (T ∘L T†) ∘L (factorsThru S T)† :=
  calc S ∘L S† = (factorsThru S T ∘L T) ∘L (factorsThru S T ∘L T)† := by
        rw [factorsThru_comp h_norm]
    _ = _ := by rw [adjoint_comp]; simp only [comp_assoc]

/-- If `S` and `T` have the same norms pointwise, then `(factorsThru S T)†` maps `S` back to
`T`. -/
theorem adjoint_factorsThru_comp_self (h : ∀ x, ‖S x‖ = ‖T x‖) :
    (factorsThru S T)† ∘L S = T := by
  have h_norm : ∃ C, ∀ x, ‖S x‖ ≤ C * ‖T x‖ := ⟨1, fun x ↦ by rw [h, one_mul]⟩
  have hST : S† ∘L S = T† ∘L T := le_antisymm
    ((norm_map_le_norm_map_iff_le S T).1 fun x ↦ (h x).le)
    ((norm_map_le_norm_map_iff_le T S).1 fun x ↦ (h x).ge)
  ext x
  rw [comp_apply, ← sub_eq_zero]
  refine (Submodule.mem_bot 𝕜).1 ((Submodule.orthogonal_disjoint T.range.topologicalClosure).le_bot
    ⟨sub_mem (range_adjoint_factorsThru_le (LinearMap.mem_range_self _ (S x)))
      (T.range.le_topologicalClosure (LinearMap.mem_range_self _ x)), ?_⟩)
  rw [Submodule.orthogonal_closure, orthogonal_range, SetLike.mem_coe, LinearMap.mem_ker, coe_coe,
    map_sub, ← comp_apply (T†) ((factorsThru S T)†), adjoint_comp_adjoint_factorsThru h_norm,
    ← comp_apply (S†) S, ← comp_apply (T†) T, hST, sub_self]

end Adjoint

/-! ### Douglas' lemma -/

section Normed

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {S : G →L[𝕜] E} {T : G →L[𝕜] F} [hT : T.range.topologicalClosure.HasOrthogonalProjection]

/-- Douglas' lemma, majorization form. -/
theorem factors_iff_dominated : (∃ U : F →L[𝕜] E, S = U ∘L T) ↔ ∃ C, ∀ x, ‖S x‖ ≤ C * ‖T x‖ :=
  ⟨fun ⟨U, hU⟩ ↦ ⟨‖U‖, fun x ↦ by rw [hU]; exact U.le_opNorm (T x)⟩,
    fun h ↦ ⟨factorsThru S T, (factorsThru_comp h).symm⟩⟩

omit hT in
/-- If `T` has closed range, every map with smaller kernel factors through `T`. This uses the
open mapping theorem, hence the completeness of `F` and `G`. -/
theorem factors_iff_ker_le_of_isClosed_range [CompleteSpace F] [CompleteSpace G]
    (hT_closed : IsClosed (T.range : Set F)) :
    (∃ U : F →L[𝕜] E, S = U ∘L T) ↔ T.ker ≤ S.ker := by
  refine ⟨fun ⟨U, hU⟩ x (hx : T x = 0) ↦ show S x = 0 by
    rw [hU, comp_apply, hx, map_zero], fun h ↦ factors_iff_dominated.2 ?_⟩
  have : CompleteSpace T.range := hT_closed.completeSpace_coe
  obtain ⟨C, -, hC⟩ := (T.codRestrict T.range fun x ↦ ⟨x, rfl⟩).exists_preimage_norm_le
    fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  refine ⟨‖S‖ * C, fun x ↦ ?_⟩
  obtain ⟨x', hx', hn⟩ := hC ⟨T x, x, rfl⟩
  have hTx : T x' = T x := congrArg Subtype.val hx'
  have hSx : S x' = S x := by
    simpa [sub_eq_zero] using h (show x' - x ∈ T.ker by simp [hTx])
  calc ‖S x‖ = ‖S x'‖ := by rw [hSx]
    _ ≤ ‖S‖ * ‖x'‖ := S.le_opNorm x'
    _ ≤ ‖S‖ * (C * ‖T x‖) := by gcongr; exact hn
    _ = ‖S‖ * C * ‖T x‖ := by ring

omit [CompleteSpace E] hT in
/-- In finite dimensions every map with smaller kernel factors. Unlike
`factors_iff_ker_le_of_isClosed_range`, this does not need `G` to be complete. -/
theorem factors_iff_ker_le [FiniteDimensional 𝕜 F] :
    (∃ U : F →L[𝕜] E, S = U ∘L T) ↔ T.ker ≤ S.ker := by
  refine ⟨fun ⟨U, hU⟩ x (hx : T x = 0) ↦ show S x = 0 by
    rw [hU, comp_apply, hx, map_zero], fun h ↦ ?_⟩
  set r := (T : G →ₗ[𝕜] F).range
  -- the algebraic factor on `T.range`, continuous since `T.range` is finite-dimensional
  let U₀ : r →ₗ[𝕜] E :=
    (T : G →ₗ[𝕜] F).ker.liftQ S h ∘ₗ (T : G →ₗ[𝕜] F).quotKerEquivRange.symm.toLinearMap
  have hU₀ (x : G) : U₀ ⟨T x, x, rfl⟩ = S x := by
    change (T : G →ₗ[𝕜] F).ker.liftQ (S : G →ₗ[𝕜] E) h
      ((T : G →ₗ[𝕜] F).quotKerEquivRange.symm
        ⟨(T : G →ₗ[𝕜] F) x, LinearMap.mem_range_self _ x⟩) = S x
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  refine ⟨⟨U₀, LinearMap.continuous_of_finiteDimensional U₀⟩ ∘L r.orthogonalProjectionOnto, ?_⟩
  ext x
  rw [comp_apply, comp_apply,
    show r.orthogonalProjectionOnto (T x) = ⟨T x, x, rfl⟩ from
      r.orthogonalProjectionOnto_mem_subspace_eq_self ⟨T x, x, rfl⟩]
  exact (hU₀ x).symm

end Normed

section Hilbert

open scoped InnerProduct

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  {S : G →L[𝕜] E} {T : G →L[𝕜] F}

/-- `S` factors through `T` iff `S†` factors through `T†` on the left, which is the form
`A = B ∘L X` used by Douglas. -/
theorem factors_iff_exists_adjoint_eq_comp :
    (∃ U : F →L[𝕜] E, S = U ∘L T) ↔ ∃ X : E →L[𝕜] F, S† = T† ∘L X := by
  refine ⟨fun ⟨U, h⟩ ↦ ⟨U†, by rw [h, adjoint_comp]⟩, fun ⟨X, h⟩ ↦ ⟨X†, ?_⟩⟩
  rw [← adjoint_adjoint S, h, adjoint_comp, adjoint_adjoint]

/-- Domination is majorization in the Loewner order. -/
theorem dominated_iff_exists_adjoint_comp_self_le :
    (∃ C, ∀ x, ‖S x‖ ≤ C * ‖T x‖) ↔ ∃ c : ℝ, S† ∘L S ≤ ((c ^ 2 : ℝ) : 𝕜) • (T† ∘L T) :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨max C 0, (norm_map_le_mul_norm_map_iff_le (le_max_right _ _)).1 fun x ↦
      (hC x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩,
    fun ⟨c, hc⟩ ↦ ⟨|c|, (norm_map_le_mul_norm_map_iff_le (abs_nonneg c)).2 (by rwa [sq_abs])⟩⟩

theorem range_adjoint_le_of_factors (h : ∃ U : F →L[𝕜] E, S = U ∘L T) :
    (S†).range ≤ (T†).range := by
  obtain ⟨U, rfl⟩ := h
  rintro _ ⟨x, rfl⟩
  exact ⟨(U†) x, by simp⟩

/-- Range inclusion implies domination. By the open mapping theorem, the preimages under `T†`
can be chosen with a uniform bound. -/
theorem dominated_of_range_adjoint_le (h : (S†).range ≤ (T†).range) :
    ∃ C, ∀ x, ‖S x‖ ≤ C * ‖T x‖ := by
  -- the closed subspace of solutions of `S† e = T† g`
  let W := LinearMap.ker ((S† ∘L fst 𝕜 E F - T† ∘L snd 𝕜 E F : E × F →L[𝕜] G) : E × F →ₗ[𝕜] G)
  have : CompleteSpace W := (isClosed_ker _).completeSpace_coe
  obtain ⟨c, hc0, hc⟩ := ((fst 𝕜 E F).comp W.subtypeL).exists_preimage_norm_le fun e ↦ by
    obtain ⟨g, hg⟩ := h ⟨e, rfl⟩
    exact ⟨⟨(e, g), show (S†) e - (T†) g = 0 from sub_eq_zero.2 hg.symm⟩, rfl⟩
  refine ⟨c, fun x ↦ ?_⟩
  obtain ⟨⟨⟨e, g⟩, hw⟩, he, hn⟩ := hc (S x)
  have he' : e = S x := he
  have hw' : (S†) e = (T†) g := sub_eq_zero.1 hw
  have hg : ‖g‖ ≤ c * ‖S x‖ := (norm_snd_le (e, g)).trans hn
  have hinner : inner 𝕜 (S x) (S x) = inner 𝕜 (T x) g := by
    rw [← adjoint_inner_right, ← adjoint_inner_right, ← hw', he']
  have key : ‖S x‖ ^ 2 ≤ ‖T x‖ * ‖g‖ :=
    calc ‖S x‖ ^ 2 = RCLike.re (inner 𝕜 (S x) (S x)) := (inner_self_eq_norm_sq _).symm
      _ = RCLike.re (inner 𝕜 (T x) g) := by rw [hinner]
      _ ≤ ‖inner 𝕜 (T x) g‖ := RCLike.re_le_norm _
      _ ≤ ‖T x‖ * ‖g‖ := norm_inner_le_norm _ _
  rcases (norm_nonneg (S x)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hc0.le (norm_nonneg _)
  · exact le_of_mul_le_mul_right (by nlinarith [norm_nonneg (T x)]) h0

/-- **Douglas' lemma**. For `S : G →L[𝕜] E` and `T : G →L[𝕜] F` between Hilbert spaces, the
following are equivalent:
1. `S` factors through `T`: `S = U ∘L T` for some `U : F →L[𝕜] E`;
2. `S` is dominated by `T`: `‖S x‖ ≤ c * ‖T x‖` for some `c` and all `x`;
3. range inclusion: `S†.range ≤ T†.range`;
4. majorization: `S† ∘L S ≤ c ^ 2 • (T† ∘L T)` for some `c`. -/
theorem factors_tfae :
    List.TFAE [
      (∃ U : F →L[𝕜] E, S = U ∘L T),
      (∃ C, ∀ x, ‖S x‖ ≤ C * ‖T x‖),
      (S†).range ≤ (T†).range,
      ∃ c : ℝ, S† ∘L S ≤ ((c ^ 2 : ℝ) : 𝕜) • (T† ∘L T)] := by
  tfae_have 1 ↔ 2 := factors_iff_dominated
  tfae_have 1 → 3 := range_adjoint_le_of_factors
  tfae_have 3 → 2 := dominated_of_range_adjoint_le
  tfae_have 2 ↔ 4 := dominated_iff_exists_adjoint_comp_self_le
  tfae_finish

end Hilbert

end ContinuousLinearMap
