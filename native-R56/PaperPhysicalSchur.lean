import Mathlib
import PDELib.FunctionSpaces.Sobolev.PlanarEnergy
import PDELib.FunctionSpaces.Sobolev.CompactOperator
import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.Coefficient

namespace PlanarArxiv.PhysicalSchur

noncomputable section

open Set MeasureTheory
open PDELib.FunctionSpaces.Sobolev
open PDELib.External.OpenAI.Analysis.PDE.Weak

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {Ω : Set Plane}

abbrev E (ho : IsOpen Ω) := DirichletGradient.Energy ho

/-- The inclusion into domain L² in Dirichlet energy coordinates. -/
def j (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    E ho →L[ℝ] DomainL2 Ω :=
  (H10.toL2 ho).comp
    (DirichletGradient.planarEquiv ho hb).symm.toContinuousLinearMap

theorem isCompactOperator_j (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    IsCompactOperator (j ho hb) := by
  unfold j
  exact (H10.isCompactOperator_toL2 ho hb).comp_clm
    (DirichletGradient.planarEquiv ho hb).symm.toContinuousLinearMap

variable (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
variable (a : Plane → ℝ) (ha : Continuous a) {M : ℝ}
variable (hM : ∀ x, |a x| ≤ M)

/-- The weighted Poisson operator on the planar Dirichlet energy space. -/
def weightedPoisson : E ho →L[ℝ] E ho := by
  letI : CompleteSpace (E ho) := DirichletGradient.planarComplete ho hb
  exact (j ho hb).adjoint.comp ((cutoffL2 a ha hM).comp (j ho hb))

theorem isCompactOperator_weightedPoisson :
    IsCompactOperator (weightedPoisson ho hb a ha hM) := by
  let _ : CompleteSpace (E ho) := DirichletGradient.planarComplete ho hb
  have hj := isCompactOperator_j ho hb
  have hmul : IsCompactOperator ((cutoffL2 a ha hM).comp (j ho hb)) :=
    hj.continuous_comp (cutoffL2 a ha hM).continuous
  change IsCompactOperator
    ((j ho hb).adjoint.comp ((cutoffL2 a ha hM).comp (j ho hb)))
  exact hmul.continuous_comp (j ho hb).adjoint.continuous

theorem inner_weightedPoisson_left (f g : E ho) :
    inner ℝ (weightedPoisson ho hb a ha hM f) g =
      inner ℝ (cutoffL2 a ha hM (j ho hb f)) (j ho hb g) := by
  let _ : CompleteSpace (E ho) := DirichletGradient.planarComplete ho hb
  change inner ℝ ((j ho hb).adjoint (cutoffL2 a ha hM (j ho hb f))) g = _
  exact ContinuousLinearMap.adjoint_inner_left (j ho hb) g (cutoffL2 a ha hM (j ho hb f))

theorem weightedPoisson_symmetric (f g : E ho) :
    inner ℝ (weightedPoisson ho hb a ha hM f) g =
      inner ℝ f (weightedPoisson ho hb a ha hM g) := by
  calc
    inner ℝ (weightedPoisson ho hb a ha hM f) g =
        inner ℝ (cutoffL2 a ha hM (j ho hb f)) (j ho hb g) :=
      inner_weightedPoisson_left ho hb a ha hM f g
    _ = inner ℝ (j ho hb f) (cutoffL2 a ha hM (j ho hb g)) :=
      (inner_cutoffL2 a ha hM (j ho hb f) (j ho hb g)).symm
    _ = inner ℝ (cutoffL2 a ha hM (j ho hb g)) (j ho hb f) :=
      real_inner_comm (cutoffL2 a ha hM (j ho hb g)) (j ho hb f)
    _ = inner ℝ (weightedPoisson ho hb a ha hM g) f :=
      (inner_weightedPoisson_left ho hb a ha hM g f).symm
    _ = inner ℝ f (weightedPoisson ho hb a ha hM g) :=
      real_inner_comm f (weightedPoisson ho hb a ha hM g)

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The weighted Poisson operator tested against a Dirichlet energy vector. -/
theorem weightedPoisson_weak_test (f g : E ho) :
    inner ℝ (weightedPoisson ho hb a ha hM f) g =
      ∫ x in Ω, a x * (j ho hb f x) * (j ho hb g x) := by
  rw [inner_weightedPoisson_left ho hb a ha hM f g, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cutoffL2_ae a ha hM (j ho hb f)] with x hx
  change (cutoffL2 a ha hM (j ho hb f)) x = a x • (j ho hb f x) at hx
  change inner ℝ ((cutoffL2 a ha hM (j ho hb f)) x) (j ho hb g x) =
    a x * (j ho hb f x) * (j ho hb g x)
  rw [hx, Real.inner_apply, smul_eq_mul]

theorem weightedPoisson_nonneg (haΩ : ∀ x ∈ Ω, 0 ≤ a x) (f : E ho) :
    0 ≤ inner ℝ (weightedPoisson ho hb a ha hM f) f := by
  rw [weightedPoisson_weak_test ho hb a ha hM f f]
  apply integral_nonneg_of_ae
  have hΩ : ∀ᵐ x ∂volume.restrict Ω, x ∈ Ω :=
    ae_restrict_mem ho.measurableSet
  filter_upwards [hΩ] with x hx
  rw [mul_assoc]
  exact mul_nonneg (haΩ x hx) (mul_self_nonneg (j ho hb f x))

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A nonnegative weight gives a bijective identity-plus-Poisson operator. -/
theorem bijective_id_add_weightedPoisson (haΩ : ∀ x ∈ Ω, 0 ≤ a x) :
    Function.Bijective
      (ContinuousLinearMap.id ℝ (E ho) + weightedPoisson ho hb a ha hM) := by
  let _ : CompleteSpace (E ho) := DirichletGradient.planarComplete ho hb
  let A : E ho →L[ℝ] E ho :=
    ContinuousLinearMap.id ℝ (E ho) + weightedPoisson ho hb a ha hM
  let B : E ho →L[ℝ] E ho →L[ℝ] ℝ := (innerSL ℝ).comp A
  have hB : IsCoercive B := by
    refine ⟨1, zero_lt_one, ?_⟩
    intro f
    change _ ≤ inner ℝ (f + weightedPoisson ho hb a ha hM f) f
    rw [inner_add_left, real_inner_self_eq_norm_sq]
    have hf := weightedPoisson_nonneg ho hb a ha hM haΩ f
    nlinarith only [hf]
  let e := hB.continuousLinearEquivOfBilin
  have hpair (f g : E ho) : inner ℝ (e f) g = inner ℝ (A f) g := by
    change inner ℝ (hB.continuousLinearEquivOfBilin f) g = B f g
    exact hB.continuousLinearEquivOfBilin_apply f g
  have he (f : E ho) : e f = A f := by
    have hz : inner ℝ (e f - A f) (e f - A f) = 0 := by
      rw [inner_sub_left, hpair f (e f - A f), sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  change Function.Bijective A
  have heA : (e : E ho → E ho) = A := funext he
  rw [← heA]
  exact e.bijective

end

end PlanarArxiv.PhysicalSchur

namespace PlanarArxiv.PhysicalSchur

noncomputable section

open Set MeasureTheory PDELib.FunctionSpaces.Sobolev
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

theorem weak_dirichlet_reconstruction_iff {Ω : Set Plane}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (c d : Plane → ℝ) (hc : Continuous c) (hd : Continuous d)
    {C D : ℝ} (hC : ∀ x, |c x| ≤ C) (hD : ∀ x, |d x| ≤ D)
    (s z : E ho) :
    (∀ g : E ho, inner ℝ z g +
        (∫ x in Ω, c x * j ho hb z x * j ho hb g x) =
        ∫ x in Ω, d x * j ho hb s x * j ho hb g x) ↔
      z + weightedPoisson ho hb c hc hC z =
        weightedPoisson ho hb d hd hD s := by
  constructor
  · intro h
    let u : E ho := z + weightedPoisson ho hb c hc hC z
    let v : E ho := weightedPoisson ho hb d hd hD s
    have hinner (g : E ho) : inner ℝ u g = inner ℝ v g := by
      dsimp only [u, v]
      rw [inner_add_left, weightedPoisson_weak_test ho hb c hc hC z g,
        weightedPoisson_weak_test ho hb d hd hD s g]
      exact h g
    have hsq : ‖u - v‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, hinner (u - v), sub_self]
    have hnorm : ‖u - v‖ = 0 := by
      by_contra hn
      exact (pow_ne_zero 2 hn) hsq
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · intro h g
    rw [← weightedPoisson_weak_test ho hb c hc hC z g,
      ← weightedPoisson_weak_test ho hb d hd hD s g,
      ← inner_add_left, h]

theorem weak_dirichlet_reconstruction {Ω : Set Plane}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (c d : Plane → ℝ) (hc : Continuous c) (hd : Continuous d)
    {C D : ℝ} (hC : ∀ x, |c x| ≤ C) (hD : ∀ x, |d x| ≤ D)
    (hcΩ : ∀ x ∈ Ω, 0 ≤ c x) (s : E ho) :
    ∃! z : E ho, ∀ g : E ho, inner ℝ z g +
        (∫ x in Ω, c x * j ho hb z x * j ho hb g x) =
        ∫ x in Ω, d x * j ho hb s x * j ho hb g x := by
  have hbij := bijective_id_add_weightedPoisson ho hb c hc hC hcΩ
  obtain ⟨z, hz⟩ := hbij.2 (weightedPoisson ho hb d hd hD s)
  refine ⟨z, (weak_dirichlet_reconstruction_iff ho hb c d hc hd hC hD s z).2 ?_, ?_⟩
  · exact hz
  · intro y hy
    apply hbij.1
    exact ((weak_dirichlet_reconstruction_iff ho hb c d hc hd hC hD s y).1 hy).trans
      hz.symm

theorem weak_dirichlet_reconstruction_norm_le {Ω : Set Plane}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (c d : Plane → ℝ) (hc : Continuous c) (hd : Continuous d)
    {C D : ℝ} (hC : ∀ x, |c x| ≤ C) (hD : ∀ x, |d x| ≤ D)
    (hcΩ : ∀ x ∈ Ω, 0 ≤ c x) (s z : E ho)
    (hz : ∀ g : E ho, inner ℝ z g +
        (∫ x in Ω, c x * j ho hb z x * j ho hb g x) =
        ∫ x in Ω, d x * j ho hb s x * j ho hb g x) :
    ‖z‖ ≤ ‖weightedPoisson ho hb d hd hD s‖ := by
  have heq := (weak_dirichlet_reconstruction_iff ho hb c d hc hd hC hD s z).1 hz
  have hc_nonneg : 0 ≤ inner ℝ (weightedPoisson ho hb c hc hC z) z := by
    exact weightedPoisson_nonneg ho hb c hc hC hcΩ z
  have hmul : ‖z‖ * ‖z‖ ≤ ‖weightedPoisson ho hb d hd hD s‖ * ‖z‖ := by
    calc
      ‖z‖ * ‖z‖ = inner ℝ z z := by rw [real_inner_self_eq_norm_sq, pow_two]
      _ ≤ inner ℝ (z + weightedPoisson ho hb c hc hC z) z := by
        rw [inner_add_left]
        exact le_add_of_nonneg_right hc_nonneg
      _ = inner ℝ (weightedPoisson ho hb d hd hD s) z := by rw [heq]
      _ ≤ ‖weightedPoisson ho hb d hd hD s‖ * ‖z‖ := real_inner_le_norm _ _
  rcases eq_or_lt_of_le (norm_nonneg z) with hzero | hpos
  · rw [← hzero]
    exact norm_nonneg _
  · exact le_of_not_gt fun hlt => (not_lt_of_ge hmul) (mul_lt_mul_of_pos_right hlt hpos)

end

end PlanarArxiv.PhysicalSchur

namespace PlanarArxiv.PhysicalSchur

open Set MeasureTheory PDELib.FunctionSpaces.Sobolev

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

private theorem physicalSchur_weak_single_iff
    {Ω : Set Plane} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (a : Plane → ℝ) (ha : Continuous a) {A : ℝ}
    (hA : ∀ x, |a x| ≤ A) (f g : E ho) :
    (∀ h : E ho, inner ℝ f h =
      ∫ x in Ω, a x * j ho hb g x * j ho hb h x) ↔
      f = weightedPoisson ho hb a ha hA g := by
  constructor
  · intro hw
    let d := f - weightedPoisson ho hb a ha hA g
    have he : inner ℝ f d = inner ℝ (weightedPoisson ho hb a ha hA g) d :=
      (hw d).trans (weightedPoisson_weak_test ho hb a ha hA g d).symm
    have hz : inner ℝ d d = 0 := by
      rw [show d = f - weightedPoisson ho hb a ha hA g from rfl, inner_sub_left]
      exact sub_eq_zero.mpr he
    have hd : d = 0 := inner_self_eq_zero.mp hz
    exact sub_eq_zero.mp hd
  · rintro rfl
    exact weightedPoisson_weak_test ho hb a ha hA g

theorem physicalSchur_weak_pair_iff_operator
    {Ω : Set Plane} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (a b : Plane → ℝ) (ha : Continuous a) (hb_cont : Continuous b)
    {A B : ℝ} (hA : ∀ x, |a x| ≤ A) (hB : ∀ x, |b x| ≤ B)
    (f g : E ho) :
    ((∀ h : E ho, inner ℝ f h =
        ∫ x in Ω, a x * j ho hb g x * j ho hb h x) ∧
      (∀ h : E ho, inner ℝ g h =
        ∫ x in Ω, b x * j ho hb f x * j ho hb h x)) ↔
      f = weightedPoisson ho hb a ha hA g ∧
      g = weightedPoisson ho hb b hb_cont hB f :=
  and_congr
    (physicalSchur_weak_single_iff ho hb a ha hA f g)
    (physicalSchur_weak_single_iff ho hb b hb_cont hB g f)

private theorem physicalSchur_operator_iff_rotated
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ta Tb : V →L[ℝ] V) (f g : V) :
    (f = Ta g ∧ g = Tb f) ↔
      let C := (1 / 2 : ℝ) • (Ta + Tb)
      let D := (1 / 2 : ℝ) • (Tb - Ta)
      let s := f + g
      let t := f - g
      s - C s - D t = 0 ∧ t + C t + D s = 0 := by
  let C := (1 / 2 : ℝ) • (Ta + Tb)
  let D := (1 / 2 : ℝ) • (Tb - Ta)
  let s := f + g
  let t := f - g
  let x := f - Ta g
  let y := g - Tb f
  change (f = Ta g ∧ g = Tb f) ↔
    (s - C s - D t = 0 ∧ t + C t + D s = 0)
  have hsum : s - C s - D t = x + y := by
    simp only [s, t, C, D, x, y, smul_apply,
      add_apply, sub_apply, map_add, map_sub]
    module
  have hdiff : t + C t + D s = x - y := by
    simp only [s, t, C, D, x, y, smul_apply,
      add_apply, sub_apply, map_add, map_sub]
    module
  rw [hsum, hdiff]
  constructor
  · rintro ⟨hf, hg⟩
    have hx : x = 0 := sub_eq_zero.mpr hf
    have hy : y = 0 := sub_eq_zero.mpr hg
    simp [hx, hy]
  · rintro ⟨hp, hm⟩
    have hx : x = 0 := calc
      x = (1 / 2 : ℝ) • ((x + y) + (x - y)) := by module
      _ = 0 := by simp [hp, hm]
    have hy : y = 0 := calc
      y = (1 / 2 : ℝ) • ((x + y) - (x - y)) := by module
      _ = 0 := by simp [hp, hm]
    exact ⟨sub_eq_zero.mp hx, sub_eq_zero.mp hy⟩

theorem physicalSchur_weak_pair_iff_rotated
    {Ω : Set Plane} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (a b : Plane → ℝ) (ha : Continuous a) (hb_cont : Continuous b)
    {A B : ℝ} (hA : ∀ x, |a x| ≤ A) (hB : ∀ x, |b x| ≤ B)
    (f g : E ho) :
    ((∀ h : E ho, inner ℝ f h =
        ∫ x in Ω, a x * j ho hb g x * j ho hb h x) ∧
      (∀ h : E ho, inner ℝ g h =
        ∫ x in Ω, b x * j ho hb f x * j ho hb h x)) ↔
      let Ta := weightedPoisson ho hb a ha hA
      let Tb := weightedPoisson ho hb b hb_cont hB
      let C := (1 / 2 : ℝ) • (Ta + Tb)
      let D := (1 / 2 : ℝ) • (Tb - Ta)
      let s := f + g
      let t := f - g
      s - C s - D t = 0 ∧ t + C t + D s = 0 :=
  (physicalSchur_weak_pair_iff_operator ho hb a b ha hb_cont hA hB f g).trans
    (physicalSchur_operator_iff_rotated
      (weightedPoisson ho hb a ha hA) (weightedPoisson ho hb b hb_cont hB) f g)

end PlanarArxiv.PhysicalSchur
