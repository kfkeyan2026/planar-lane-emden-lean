import PaperPhysicalSchur
import Mathlib

namespace PlanarArxiv.PhysicalSchur

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open PDELib.FunctionSpaces.Sobolev

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

private def weakSystemMap
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ta Tb : V →L[ℝ] V) : V × V →L[ℝ] V × V :=
  (ContinuousLinearMap.fst ℝ V V - Ta.comp (ContinuousLinearMap.snd ℝ V V)).prod
    (ContinuousLinearMap.snd ℝ V V - Tb.comp (ContinuousLinearMap.fst ℝ V V))

private theorem mem_weakSystemMap_ker
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ta Tb : V →L[ℝ] V) (f g : V) :
    (f, g) ∈ LinearMap.ker (weakSystemMap Ta Tb).toLinearMap ↔
      f = Ta g ∧ g = Tb f := by
  change (f - Ta g, g - Tb f) = ((0 : V), (0 : V)) ↔ _
  constructor
  · intro h
    exact ⟨sub_eq_zero.mp (congrArg Prod.fst h),
      sub_eq_zero.mp (congrArg Prod.snd h)⟩
  · rintro ⟨hf, hg⟩
    exact Prod.ext (sub_eq_zero.mpr hf) (sub_eq_zero.mpr hg)

private def kernelEquivOfRotation
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ta Tb C D : V →L[ℝ] V) (e : V ≃L[ℝ] V)
    (he : ∀ t, e t = t + C t)
    (hrot : ∀ f g, (f = Ta g ∧ g = Tb f) ↔
      (f + g - C (f + g) - D (f - g) = 0 ∧
        f - g + C (f - g) + D (f + g) = 0)) :
    LinearMap.ker (weakSystemMap Ta Tb).toLinearMap ≃ₗ[ℝ]
      LinearMap.ker
        (ContinuousLinearMap.id ℝ V - C +
          D.comp (e.symm.toContinuousLinearMap.comp D)).toLinearMap := by
  let R : V →L[ℝ] V :=
    ContinuousLinearMap.id ℝ V - C + D.comp (e.symm.toContinuousLinearMap.comp D)
  change LinearMap.ker (weakSystemMap Ta Tb).toLinearMap ≃ₗ[ℝ]
    LinearMap.ker R.toLinearMap
  have hschur (s t : V) :
      (s - C s - D t = 0 ∧ t + C t + D s = 0) ↔
        (s ∈ LinearMap.ker R.toLinearMap ∧ t = -e.symm (D s)) := by
    constructor
    · rintro ⟨hs, ht⟩
      have hte : e t = -D s := by
        rw [he]
        exact eq_neg_of_add_eq_zero_left ht
      have ht' : t = -e.symm (D s) := by
        apply e.injective
        simpa only [map_neg, e.apply_symm_apply] using hte
      refine ⟨?_, ht'⟩
      change s - C s + D (e.symm (D s)) = 0
      simpa only [ht', map_neg, sub_neg_eq_add] using hs
    · rintro ⟨hs, rfl⟩
      change s - C s + D (e.symm (D s)) = 0 at hs
      refine ⟨?_, ?_⟩
      · simpa only [map_neg, sub_neg_eq_add] using hs
      · rw [← he, map_neg, e.apply_symm_apply, neg_add_cancel]

  have hkernel (f g : V) :
      (f, g) ∈ LinearMap.ker (weakSystemMap Ta Tb).toLinearMap ↔
        (f + g ∈ LinearMap.ker R.toLinearMap ∧ f - g = -e.symm (D (f + g))) :=
    (mem_weakSystemMap_ker Ta Tb f g).trans
      ((hrot f g).trans (hschur (f + g) (f - g)))

  let S : V × V →ₗ[ℝ] V :=
    (ContinuousLinearMap.fst ℝ V V + ContinuousLinearMap.snd ℝ V V).toLinearMap
  have hsum (s t : V) :
      (1 / 2 : ℝ) • (s + t) + (1 / 2 : ℝ) • (s - t) = s := by
    module
  have hdiff (s t : V) :
      (1 / 2 : ℝ) • (s + t) - (1 / 2 : ℝ) • (s - t) = t := by
    module
  exact
    { toFun := fun x => ⟨S x.val, ((hkernel x.val.1 x.val.2).mp x.property).1⟩
      invFun := fun y =>
        let s := y.val
        let t := -e.symm (D s)
        ⟨((1 / 2 : ℝ) • (s + t), (1 / 2 : ℝ) • (s - t)),
          (hkernel _ _).mpr (by rw [hsum, hdiff]; exact ⟨y.property, rfl⟩)⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact S.map_add x.val y.val
      map_smul' := by
        intro r x
        apply Subtype.ext
        exact S.map_smul r x.val
      left_inv := by
        intro x
        apply Subtype.ext
        rcases x with ⟨⟨f, g⟩, hx⟩
        have ht := ((hkernel f g).mp hx).2
        change
          ((1 / 2 : ℝ) • ((f + g) + -e.symm (D (f + g))),
            (1 / 2 : ℝ) • ((f + g) - -e.symm (D (f + g)))) = (f, g)
        rw [← ht]
        exact Prod.ext (by module) (by module)
      right_inv := by
        intro y
        apply Subtype.ext
        exact hsum y.val (-e.symm (D y.val)) }

section Physical

variable {Ω : Set Plane}
variable (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
variable (a b : Plane → ℝ) (ha : Continuous a) (hb_cont : Continuous b)
variable {M N : ℝ} (hA : ∀ x, |a x| ≤ M) (hB : ∀ x, |b x| ≤ N)

local notation "Ta" => weightedPoisson ho hb a ha hA
local notation "Tb" => weightedPoisson ho hb b hb_cont hB
local notation "Cavg" => (1 / 2 : ℝ) • (Ta + Tb)
local notation "Ddiff" => (1 / 2 : ℝ) • (Tb - Ta)

/-- The continuous linear operator for the two weak equations. -/
def physicalWeakSystem : E ho × E ho →L[ℝ] E ho × E ho :=
  weakSystemMap Ta Tb

/-- Kernel membership is equivalent to the two weak integral identities. -/
theorem mem_physicalWeakSystem_ker_iff (f g : E ho) :
    (f, g) ∈ LinearMap.ker
        (physicalWeakSystem ho hb a b ha hb_cont hA hB).toLinearMap ↔
      ((∀ h : E ho, inner ℝ f h =
          ∫ x in Ω, a x * j ho hb g x * j ho hb h x) ∧
        (∀ h : E ho, inner ℝ g h =
          ∫ x in Ω, b x * j ho hb f x * j ho hb h x)) :=
  (mem_weakSystemMap_ker Ta Tb f g).trans
    (physicalSchur_weak_pair_iff_operator ho hb a b ha hb_cont hA hB f g).symm

private theorem physicalPositiveBlock_coercive
    (haΩ : ∀ x ∈ Ω, 0 ≤ a x) (hbΩ : ∀ x ∈ Ω, 0 ≤ b x) :
    IsCoercive ((innerSL ℝ).comp (ContinuousLinearMap.id ℝ (E ho) + Cavg)) := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro f
  change _ ≤ inner ℝ (f + (1 / 2 : ℝ) • (Ta f + Tb f)) f
  have hhalf (u : E ho) :
      inner ℝ ((1 / 2 : ℝ) • u) f = (1 / 2 : ℝ) * inner ℝ u f := by
    simp [inner_smul_left]
  rw [inner_add_left, real_inner_self_eq_norm_sq, hhalf, inner_add_left]
  have hTa := weightedPoisson_nonneg ho hb a ha hA haΩ f
  have hTb := weightedPoisson_nonneg ho hb b hb_cont hB hbΩ f
  linarith only [hTa, hTb]

/-- The identity plus the average Poisson operator, realized by coercivity. -/
def physicalPositiveBlock
    (haΩ : ∀ x ∈ Ω, 0 ≤ a x) (hbΩ : ∀ x ∈ Ω, 0 ≤ b x) :
    E ho ≃L[ℝ] E ho := by
  letI : CompleteSpace (E ho) := DirichletGradient.planarComplete ho hb
  have hcoercive := physicalPositiveBlock_coercive ho hb a b ha hb_cont hA hB haΩ hbΩ
  exact hcoercive.continuousLinearEquivOfBilin

theorem physicalPositiveBlock_apply
    (haΩ : ∀ x ∈ Ω, 0 ≤ a x) (hbΩ : ∀ x ∈ Ω, 0 ≤ b x) (t : E ho) :
    physicalPositiveBlock ho hb a b ha hb_cont hA hB haΩ hbΩ t = t + Cavg t := by
  let _ : CompleteSpace (E ho) := DirichletGradient.planarComplete ho hb
  let e := physicalPositiveBlock ho hb a b ha hb_cont hA hB haΩ hbΩ
  have hcoercive := physicalPositiveBlock_coercive ho hb a b ha hb_cont hA hB haΩ hbΩ
  have hpair (g : E ho) : inner ℝ (e t) g = inner ℝ (t + Cavg t) g := by
    change inner ℝ (hcoercive.continuousLinearEquivOfBilin t) g =
      ((innerSL ℝ).comp (ContinuousLinearMap.id ℝ (E ho) + Cavg)) t g
    exact hcoercive.continuousLinearEquivOfBilin_apply t g
  have hz : inner ℝ (e t - (t + Cavg t)) (e t - (t + Cavg t)) = 0 := by
    rw [inner_sub_left, hpair (e t - (t + Cavg t)), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

local notation "PositiveEquiv" =>
  physicalPositiveBlock ho hb a b ha hb_cont hA hB

/-- The scalar Schur operator with the inverse supplied by the positive block. -/
def physicalReducedOperator
    (haΩ : ∀ x ∈ Ω, 0 ≤ a x) (hbΩ : ∀ x ∈ Ω, 0 ≤ b x) :
    E ho →L[ℝ] E ho :=
  ContinuousLinearMap.id ℝ (E ho) - Cavg +
    (Ddiff).comp ((PositiveEquiv haΩ hbΩ).symm.toContinuousLinearMap.comp Ddiff)

/-- The weak-system kernel maps to the scalar kernel by `(f, g) ↦ f + g`.
The inverse uses `t = -inv (D s)` and returns `((s + t)/2, (s - t)/2)`.
The weak integral interpretation is `mem_physicalWeakSystem_ker_iff`. -/
def physicalKernelEquiv
    (haΩ : ∀ x ∈ Ω, 0 ≤ a x) (hbΩ : ∀ x ∈ Ω, 0 ≤ b x) :
    LinearMap.ker (physicalWeakSystem ho hb a b ha hb_cont hA hB).toLinearMap ≃ₗ[ℝ]
      LinearMap.ker
        (physicalReducedOperator ho hb a b ha hb_cont hA hB haΩ hbΩ).toLinearMap := by
  unfold physicalWeakSystem physicalReducedOperator
  exact kernelEquivOfRotation Ta Tb Cavg Ddiff (PositiveEquiv haΩ hbΩ)
    (physicalPositiveBlock_apply ho hb a b ha hb_cont hA hB haΩ hbΩ)
    (fun f g =>
      (physicalSchur_weak_pair_iff_operator ho hb a b ha hb_cont hA hB f g).symm.trans
        (physicalSchur_weak_pair_iff_rotated ho hb a b ha hb_cont hA hB f g))

end Physical

end

end PlanarArxiv.PhysicalSchur
