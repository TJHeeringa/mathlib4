/-
Copyright (c) 2026 Tjeerd Jan Heeringa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tjeerd Jan Heeringa
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Normed.Operator.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Domination and factorization of continuous linear maps

For continuous linear maps `S : G →L[𝕜] E` and `T : G →L[𝕜] F` between normed spaces, we define
when `S` is dominated by `T` and when `S` factors through `T`, and prove their basic properties.

## Main definitions

* `ContinuousLinearMap.DominatedWith c S T`: `‖S x‖ ≤ c * ‖T x‖` for all `x`.
* `ContinuousLinearMap.Dominated S T`: `DominatedWith c S T` for some `c`.
* `ContinuousLinearMap.Factors S T`: `S = U ∘L T` for some continuous linear map `U`.

## Main results

* `ContinuousLinearMap.Factors.dominated`: a map that factors through `T` is dominated by `T`.

The converse holds when `F` is a Hilbert space and `E` is complete (Douglas' lemma); see
`Mathlib.Analysis.InnerProductSpace.Factorization`.
-/

@[expose] public section

namespace ContinuousLinearMap

variable {𝕜 E F G H : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-! ### Domination -/

/-- `S` is dominated by `T` with constant `c` if `‖S x‖ ≤ c * ‖T x‖` for all `x`. -/
def DominatedWith (c : ℝ) (S : G →L[𝕜] E) (T : G →L[𝕜] F) : Prop :=
  ∀ x, ‖S x‖ ≤ c * ‖T x‖

variable {c c' : ℝ} {S : G →L[𝕜] E} {T : G →L[𝕜] F}

theorem dominatedWith_iff_isBigOWith :
    DominatedWith c S T ↔ Asymptotics.IsBigOWith c ⊤ S T :=
  Asymptotics.isBigOWith_top.symm

theorem DominatedWith.mono (h : DominatedWith c S T) (hc : c ≤ c') : DominatedWith c' S T :=
  fun x ↦ (h x).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

theorem dominatedWith_comp (U : F →L[𝕜] E) (T : G →L[𝕜] F) : DominatedWith ‖U‖ (U ∘L T) T :=
  fun x ↦ U.le_opNorm (T x)

theorem DominatedWith.ker_le (h : DominatedWith c S T) : T.ker ≤ S.ker := by
  intro x hx
  have := h x
  simp_all

/-- `S` is dominated by `T` if `‖S x‖ ≤ c * ‖T x‖` for some `c` and all `x`. -/
def Dominated (S : G →L[𝕜] E) (T : G →L[𝕜] F) : Prop :=
  ∃ c, DominatedWith c S T

theorem DominatedWith.dominated (h : DominatedWith c S T) : Dominated S T :=
  ⟨c, h⟩

theorem dominated_iff_isBigO : Dominated S T ↔ S =O[⊤] T := by
  simp only [Dominated, dominatedWith_iff_isBigOWith, Asymptotics.isBigO_iff_isBigOWith]

theorem Dominated.ker_le (h : Dominated S T) : T.ker ≤ S.ker :=
  h.choose_spec.ker_le

/-! ### Factorization -/

/-- `S` factors through `T` if `S = U ∘L T` for some continuous linear map `U`. -/
def Factors (S : G →L[𝕜] E) (T : G →L[𝕜] F) : Prop :=
  ∃ U : F →L[𝕜] E, S = U ∘L T

variable {R : G →L[𝕜] H}

theorem factors_comp (U : F →L[𝕜] E) (T : G →L[𝕜] F) : Factors (U ∘L T) T :=
  ⟨U, rfl⟩

theorem Factors.refl (T : G →L[𝕜] F) : Factors T T :=
  ⟨.id 𝕜 F, (id_comp T).symm⟩

theorem Factors.trans (hST : Factors S T) (hTR : Factors T R) : Factors S R := by
  obtain ⟨U, rfl⟩ := hST
  obtain ⟨V, rfl⟩ := hTR
  exact ⟨U ∘L V, (comp_assoc _ _ _).symm⟩

theorem Factors.comp_left (h : Factors S T) (V : E →L[𝕜] H) : Factors (V ∘L S) T :=
  (factors_comp V S).trans h

theorem Factors.dominated (h : Factors S T) : ∃ C, ∀ x, ‖S x‖ ≤ C * ‖T x‖ := by
  obtain ⟨U, rfl⟩ := h
  exact ⟨‖U‖, dominatedWith_comp U T⟩

theorem Factors.ker_le (h : Factors S T) : T.ker ≤ S.ker := by
  obtain ⟨U, rfl⟩ := h
  exact (dominatedWith_comp U T).ker_le

/-! #### Algebraic structure -/

theorem factors_zero_left (T : G →L[𝕜] F) : Factors (0 : G →L[𝕜] E) T :=
  ⟨0, (zero_comp T).symm⟩

theorem Factors.add {S₁ S₂ : G →L[𝕜] E} (h₁ : Factors S₁ T) (h₂ : Factors S₂ T) :
    Factors (S₁ + S₂) T := by
  obtain ⟨U₁, rfl⟩ := h₁
  obtain ⟨U₂, rfl⟩ := h₂
  exact ⟨U₁ + U₂, (add_comp _ _ _).symm⟩

theorem Factors.smul (h : Factors S T) (a : 𝕜) : Factors (a • S) T := by
  obtain ⟨U, rfl⟩ := h
  exact ⟨a • U, by simp⟩

@[simp]
theorem factors_smul_left_iff {a : 𝕜} (ha : a ≠ 0) : Factors (a • S) T ↔ Factors S T :=
  ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ ha] using h.smul a⁻¹, fun h ↦ h.smul a⟩

@[simp]
theorem factors_zero_right_iff : Factors S (0 : G →L[𝕜] F) ↔ S = 0 := by
  refine ⟨fun ⟨U, h⟩ ↦ by simpa using h, ?_⟩
  rintro rfl
  exact factors_zero_left 0

@[simp]
theorem factors_smul_right_iff {a : 𝕜} (ha : a ≠ 0) : Factors S (a • T) ↔ Factors S T := by
  refine ⟨fun ⟨U, h⟩ ↦ ⟨a • U, by rw [h, comp_smul, smul_comp]⟩, fun ⟨U, h⟩ ↦ ⟨a⁻¹ • U, ?_⟩⟩
  rw [h, smul_comp, comp_smul, smul_smul, inv_mul_cancel₀ ha, one_smul]

end ContinuousLinearMap
