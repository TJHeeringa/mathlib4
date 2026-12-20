/-
Copyright (c) 2026 Tjeerd Jan Heeringa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tjeerd Jan Heeringa
-/
module

public import Mathlib.Analysis.InnerProductSpace.Abs
public import Mathlib.Analysis.InnerProductSpace.PartialIsometry
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Polar decomposition

This file defines the polar decomposition for a continuous linear map `T : E →L[ℂ] F`
between (potentially distinct) Hilbert spaces `E` and `F`.

## Main definitions
 - `ContinuousLinearMap.polarₗᵢ` the linear isometry `U : T.abs.range.topologicalClosure →ₗᵢ[ℂ] F`
    such that `T = U ∘ T.abs`.
 - `ContinuousLinearMap.polar` the partial linear isometry `U : E →L[ℂ] F` for a continuous
   linear map `T : E →L[ℂ] F` gotten by extending the map `ContinuousLinearMap.polarₗᵢ` by zero.

-/

public noncomputable section

namespace ContinuousLinearMap


open scoped ENNReal InnerProductSpace

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

section Polar

omit [CompleteSpace E] [CompleteSpace F] in
private theorem apply_mem_topologicalClosure_range (T : E →L[ℂ] F) (x : E) :
    T x ∈ T.range.topologicalClosure :=
  T.range.le_topologicalClosure (LinearMap.mem_range_self _ x)

omit [CompleteSpace E] [CompleteSpace F] in
private theorem denseRange_codRestrict_topologicalClosure_range (T : E →L[ℂ] F) :
    DenseRange ((T : E →ₗ[ℂ] F).codRestrict _ T.apply_mem_topologicalClosure_range) := by
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
  exact (Submodule.topologicalClosure_coe _).le

/-- The polar `U` is a linear isometry from the range `T.abs.range` of `T.abs` to the orthogonal of
the kernel `T.kerᗮ` of the continuous linear map `T : E →L[ℂ] F` such that `T = U ∘ T.abs`. -/
def polarₗᵢ (T : E →L[ℂ] F) : T.abs.range.topologicalClosure →ₗᵢ[ℂ] F :=
  (T : E →ₗ[ℂ] F).extendOfIsometry T.abs.denseRange_codRestrict_topologicalClosure_range
    fun x ↦ (norm_abs_apply T x).symm

theorem polarₗᵢ_apply (T : E →L[ℂ] F) (x : E) :
    T.polarₗᵢ ⟨T.abs x, T.abs.range.le_topologicalClosure ⟨x, rfl⟩⟩ = T x :=
  LinearMap.extendOfIsometry_eq _ _ _ x

theorem range_polarₗᵢ (T : E →L[ℂ] F) :
    T.polarₗᵢ.range = T.range.topologicalClosure := by
  apply le_antisymm
  · rintro _ ⟨m, rfl⟩
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine T.abs.denseRange_codRestrict_topologicalClosure_range.induction_on m
      (isClosed_closure.preimage T.polarₗᵢ.toContinuousLinearMap.continuous) fun x ↦ ?_
    exact subset_closure ⟨x, T.polarₗᵢ_apply x ▸ rfl⟩
  · refine Submodule.topologicalClosure_minimal _ ?_
      T.polarₗᵢ.isometry.isClosedEmbedding.isClosed_range
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨T.abs x, T.abs.range.le_topologicalClosure ⟨x, rfl⟩⟩, T.polarₗᵢ_apply x⟩

theorem polarₗᵢ_adjoint_comp (T : E →L[ℂ] F) :
    T.polarₗᵢ.toContinuousLinearMap.adjoint ∘L T.polarₗᵢ.toContinuousLinearMap = .id ℂ _ := by
  ext
  refine ext_inner_right ℂ fun y ↦ ?_
  simp

theorem polarₗᵢ_comp_adjoint (T : E →L[ℂ] F) :
    T.polarₗᵢ.toContinuousLinearMap ∘L T.polarₗᵢ.toContinuousLinearMap.adjoint
     = T.range.topologicalClosure.starProjection := by
  ext
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun _ hy ↦ ?_).symm
  · simp_rw [← range_polarₗᵢ]
    simp
  · simp_rw [← range_polarₗᵢ] at hy
    obtain ⟨_, rfl⟩ := hy
    simp [inner_sub_left, adjoint_inner_left]

/-- The polar `U : E →L[ℂ] F` is a partial linear isometry of the continuous linear map
`T : E →L[ℂ] F` such  that `T = U ∘ T.abs`, linearly isometric from the range `T.abs.range` of
`T.abs` to the orthogonal of the kernel `T.kerᗮ` of `T` and extended by zero from `T.abs.range`
to `E`. -/
@[expose]
def polar (T : E →L[ℂ] F) : E →L[ℂ] F := T.polarₗᵢ.extendByZero

theorem polar_def (T : E →L[ℂ] F) : T.polar = T.polarₗᵢ.extendByZero := rfl

theorem isPartialIsometry_polar (T : E →L[ℂ] F) : T.polar.IsPartialIsometry :=
  T.polarₗᵢ.isPartialIsometry_extendByZero

theorem ker_polar (T : E →L[ℂ] F) : T.polar.ker = T.ker := by
  rw [polar_def, LinearIsometry.ker_extendByZero, Submodule.orthogonal_closure, orthogonal_range,
    T.isSelfAdjoint_abs.adjoint_eq, ker_abs]

theorem polar_eq_zero_iff (T : E →L[ℂ] F) (x : E) : T.polar x = 0 ↔ T x = 0 := by
  simpa using SetLike.ext_iff.mp T.ker_polar x

theorem abs_eq_zero_iff (T : E →L[ℂ] F) (x : E) : T.abs x = 0 ↔ T x = 0 := by
  rw [← norm_eq_zero, norm_abs_apply, norm_eq_zero]

theorem polar_eq_zero_iff_abs_eq_zero (T : E →L[ℂ] F) (x : E) :
    T.polar x = 0 ↔ T.abs x = 0 :=
  (T.polar_eq_zero_iff x).trans (T.abs_eq_zero_iff x).symm

theorem apply_eq_zero_tfae (T : E →L[ℂ] F) (x : E) :
    List.TFAE [T x = 0, T.polar x = 0, T.abs x = 0] := by
  tfae_have 1 ↔ 2 := (T.polar_eq_zero_iff x).symm
  tfae_have 1 ↔ 3 := (T.abs_eq_zero_iff x).symm
  tfae_finish

theorem orthogonal_ker_eq_topologicalClosure_range_abs (T : E →L[ℂ] F) :
    T.kerᗮ = T.abs.range.topologicalClosure := by
  rw [← T.ker_abs, orthogonal_ker, T.isSelfAdjoint_abs.adjoint_eq]

theorem range_polar (T : E →L[ℂ] F) : T.polar.range = T.range.topologicalClosure := by
  rw [polar_def, LinearIsometry.range_extendByZero]
  exact T.range_polarₗᵢ

theorem polar_comp_polar_adjoint_eq_starProjection (T : E →L[ℂ] F) :
    T.polar ∘L T.polar.adjoint = T.range.topologicalClosure.starProjection := by
  rw [polar_def, LinearIsometry.self_comp_adjoint_extendByZero, polarₗᵢ_comp_adjoint]

theorem polar_adjoint_comp_polar_eq_starProjection (T : E →L[ℂ] F) :
    T.polar.adjoint ∘L T.polar = T.abs.range.topologicalClosure.starProjection :=
  T.polarₗᵢ.adjoint_comp_self_extendByZero

theorem polar_comp_abs (T : E →L[ℂ] F) : T.polar ∘L T.abs = T := by
  ext x
  exact (T.polarₗᵢ.extendByZero_apply_coe ⟨T.abs x, _⟩).trans (T.polarₗᵢ_apply x)

theorem polar_adjoint_comp_self_eq_abs (T : E →L[ℂ] F) : T.polar.adjoint ∘L T = T.abs := by
  nth_rw 2 [← T.polar_comp_abs]
  rw [← comp_assoc, polar_adjoint_comp_polar_eq_starProjection]
  ext x
  exact Submodule.starProjection_eq_self_iff.mpr (T.abs.range.le_topologicalClosure ⟨x, rfl⟩)

theorem polar_unique {T : E →L[ℂ] F} {W : E →L[ℂ] F} (h : W ∘L T.abs = T)
    (hker : W.ker = T.ker) : W = T.polar := by
  have h_ker : Set.EqOn W T.polar T.ker := by
    intro z hz
    have hWz : z ∈ W.ker := hker ▸ hz
    have hTz : z ∈ T.polar.ker := T.ker_polar ▸ hz
    erw [LinearMap.mem_ker.mp hTz, LinearMap.mem_ker.mp hWz]
  have h_orth : Set.EqOn W T.polar T.kerᗮ := by
    rw [orthogonal_ker_eq_topologicalClosure_range_abs, Submodule.topologicalClosure_coe]
    refine Set.EqOn.closure ?_ W.continuous T.polar.continuous
    rintro _ ⟨y, rfl⟩
    simp [← comp_apply, h, polar_comp_abs]
  ext x
  rw [← T.ker.starProjection_add_starProjection_orthogonal x, map_add, map_add,
    h_ker (T.ker.starProjection_apply_mem x), h_orth (T.kerᗮ.starProjection_apply_mem x)]

theorem abs_adjoint (T : E →L[ℂ] F) :
    T.adjoint.abs = T.polar ∘L T.abs ∘L T.polar.adjoint := by
  have h : (T.polar ∘L T.abs ∘L T.polar.adjoint) ∘L
      (T.polar ∘L T.abs ∘L T.polar.adjoint) = T ∘L T.adjoint := by
    calc
      (T.polar ∘L T.abs ∘L T.polar.adjoint) ∘L (T.polar ∘L T.abs ∘L T.polar.adjoint)
        = T.polar ∘L T.abs ∘L
            ((T.polar.adjoint ∘L T.polar ∘L T.abs) ∘L T.polar.adjoint) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = T.polar ∘L T.abs ∘L (T.abs ∘L T.polar.adjoint) := by
          erw [T.polar_comp_abs, T.polar_adjoint_comp_self_eq_abs]
      _ = (T.polar ∘L T.abs) ∘L (T.polar ∘L T.abs).adjoint := by
          simp only [ContinuousLinearMap.adjoint_comp, T.isSelfAdjoint_abs.adjoint_eq,
            ContinuousLinearMap.comp_assoc]
      _ = T ∘L T.adjoint := by rw [T.polar_comp_abs]
  rw [T.adjoint.abs_def, ContinuousLinearMap.adjoint_adjoint, ← h]
  exact CFC.sqrt_mul_self _ (T.isPositive_abs.conj_adjoint T.polar).nonneg

theorem abs_comp_polar_adjoint (T : E →L[ℂ] F) : T.abs ∘L T.polar.adjoint = T.adjoint := by
  rw [← T.isSelfAdjoint_abs.adjoint_eq, ← adjoint_comp, polar_comp_abs]

theorem adjoint_polar (T : E →L[ℂ] F) : T.polar.adjoint = T.adjoint.polar := by
  refine polar_unique ?_ ?_
  · rw [abs_adjoint, ← comp_assoc T.polar, polar_comp_abs, ← comp_assoc,
      polar_adjoint_comp_self_eq_abs, abs_comp_polar_adjoint]
  · rw [← orthogonal_range, ← orthogonal_range, range_polar, Submodule.orthogonal_closure]

theorem norm_polar_le_one (T : E →L[ℂ] F) : ‖T.polar‖ ≤ 1 :=
  T.isPartialIsometry_polar.norm_le

end Polar

end ContinuousLinearMap
