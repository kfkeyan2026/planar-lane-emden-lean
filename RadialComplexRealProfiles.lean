import RadialComplexImplicitBranch
import RadialLogParameterContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

def weightedRealProfile (d : ComplexPotentialData) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ r ≥ 0, |f r| ≤ C*radialLogWeight r) : LogProfileSpace := by
  refine BoundedContinuousFunction.ofNormedAddCommGroup
    (fun r : Ici (0:ℝ) => (f r:ℂ)/(globalLogWeight d.B r:ℂ)) ?_ C ?_
  · apply Continuous.div
    · exact Complex.continuous_ofReal.comp
        (hf.comp_continuous continuous_subtype_val (fun r => r.property))
    · exact Complex.continuous_ofReal.comp
        ((globalLogWeight_continuousOn d.B_continuous).comp_continuous continuous_subtype_val
          (fun r => r.property))
    · intro r
      exact Complex.ofReal_ne_zero.mpr (globalLogWeight_pos d.B r.property).ne'
  · intro r
    rw [norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos (globalLogWeight_pos d.B r.property)]
    apply (div_le_iff₀ (globalLogWeight_pos d.B r.property)).mpr
    exact (hb r r.property).trans (mul_le_mul_of_nonneg_left
      (globalLogWeight_comparable d.B_nonneg d.B_integrable r.property).1 hC)

theorem weightedRealProfile_apply (d : ComplexPotentialData) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ r ≥ 0, |f r| ≤ C*radialLogWeight r) (r : Ici (0:ℝ)) :
    weightedRealProfile d f hf C hC hb r = (f r:ℂ)/(globalLogWeight d.B r:ℂ) := rfl

theorem weightedRealProfile_norm (d : ComplexPotentialData) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ r ≥ 0, |f r| ≤ C*radialLogWeight r) :
    ‖weightedRealProfile d f hf C hC hb‖ ≤ C := by
  apply (BoundedContinuousFunction.norm_le hC).mpr
  intro r
  rw [weightedRealProfile_apply,norm_div,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (globalLogWeight_pos d.B r.property)]
  apply (div_le_iff₀ (globalLogWeight_pos d.B r.property)).mpr
  exact (hb r r.property).trans (mul_le_mul_of_nonneg_left
    (globalLogWeight_comparable d.B_nonneg d.B_integrable r.property).1 hC)

theorem complexEvenPotential_ofReal (f : ℝ → ℝ) (r : ℝ) :
    complexEvenPotential (fun t => (f t:ℂ)) r = (evenPotential f r:ℂ) := by
  simp [complexEvenPotential,evenPotential,radialPotential]

theorem complexEvenPotential_congr {f g : ℝ → ℂ} (he : ∀ r ≥ 0, f r=g r)
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    {r : ℝ} (hr : 0 ≤ r) : complexEvenPotential f r=complexEvenPotential g r := by
  rw [complexEvenPotential_volterra hf hr,complexEvenPotential_volterra hg hr]
  apply intervalIntegral.integral_congr_Ioo_of_le hr
  intro t ht
  dsimp only
  rw [he t ht.1.le]

theorem Solution.potential_identity {s : ℝ} (sol : Solution s) {r : ℝ} (hr : 0 ≤ r) :
    sol.u r+evenPotential (fun t => Real.exp (sol.v t)) r = s ∧
    sol.v r+evenPotential (fun t => Real.exp (sol.u t)) r = 0 := by
  by_cases hz : r=0
  · simp [hz,evenPotential,radialPotential,sol.initial_u,sol.initial_v]
  have hp : 0<r := lt_of_le_of_ne hr (Ne.symm hz)
  have hu := sol.negative_equation_u.volterra hp
  have hv := sol.negative_equation_v.volterra hp
  rw [←potential_volterra sol.negative_equation_u.continuous_source hp,sol.initial_u] at hu
  rw [←potential_volterra sol.negative_equation_v.continuous_source hp,sol.initial_v] at hv
  dsimp [evenPotential]
  rw [abs_of_nonneg hr]
  constructor <;> linarith

theorem ComplexPotentialData.source_of_weighted_difference (d : ComplexPotentialData)
    (f : ℝ → ℝ) (y : LogProfileSpace)
    (hy : ∀ r : Ici (0:ℝ), y r=((f r-d.base r:ℝ):ℂ)/(globalLogWeight d.B r:ℂ))
    {r : ℝ} (hr : 0 ≤ r) : d.source y r=(Real.exp (f r):ℂ) := by
  rw [ComplexPotentialData.source,profileExtend_apply y hr,hy ⟨r,hr⟩]
  have hw : (globalLogWeight d.B r:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (globalLogWeight_pos d.B hr).ne'
  rw [mul_div_cancel₀ _ hw]
  push_cast
  rw [add_sub_cancel]

theorem ComplexPotentialData.potential_of_weighted_difference (d : ComplexPotentialData)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0)) (y : LogProfileSpace)
    (hsmall : ‖y‖<d.radius)
    (hy : ∀ r : Ici (0:ℝ), y r=((f r-d.base r:ℝ):ℂ)/(globalLogWeight d.B r:ℂ))
    (r : Ici (0:ℝ)) :
    d.potential y r=(evenPotential (fun t => Real.exp (f t)) r:ℂ)/(globalLogWeight d.B r:ℂ) := by
  rw [d.potential_apply hsmall]
  rw [complexEvenPotential_congr (fun t ht => d.source_of_weighted_difference f y hy ht)
    (d.source_continuous y)
    (Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hf)) r.property,
    complexEvenPotential_ofReal]

theorem ComplexPotentialData.potential_zero_apply (d : ComplexPotentialData) (r : Ici (0:ℝ)) :
    d.potential 0 r=(evenPotential (fun t => Real.exp (d.base t)) r:ℂ)/(globalLogWeight d.B r:ℂ) := by
  apply d.potential_of_weighted_difference d.base d.base_continuous 0
    (by simpa only [norm_zero] using d.radius_pos)
  intro t
  simp

theorem Solution.implicitEquation_of_real_profiles {s t : ℝ} (sol : Solution s) (other : Solution t)
    (hs : FiniteMass sol) (y : ComplexProfilePair)
    (hu : ‖y.1‖<(sol.complexPotentialDataU hs).radius)
    (hv : ‖y.2‖<(sol.complexPotentialDataV hs).radius)
    (heU : ∀ r : Ici (0:ℝ), y.1 r=((other.u r-sol.u r:ℝ):ℂ)/
      (globalLogWeight sol.sourceMajorant r:ℂ))
    (heV : ∀ r : Ici (0:ℝ), y.2 r=((other.v r-sol.v r:ℝ):ℂ)/
      (globalLogWeight sol.sourceMajorant r:ℂ)) :
    complexImplicitEquation (sol.complexPotentialDataU hs) (sol.complexPotentialDataV hs)
      (((t-s:ℝ):ℂ),y)=0 := by
  have hpotU := (sol.complexPotentialDataU hs).potential_of_weighted_difference other.u
    other.equation_u.continuous y.1 hu heU
  have hpotV := (sol.complexPotentialDataV hs).potential_of_weighted_difference other.v
    other.equation_v.continuous y.2 hv heV
  apply Prod.ext
  · apply BoundedContinuousFunction.ext
    intro r
    change y.1 r+(sol.complexPotentialDataV hs).potential y.2 r-
      (sol.complexPotentialDataV hs).potential 0 r-
      ((t-s:ℝ):ℂ)*(sol.complexPotentialDataU hs).reciprocalWeight r=0
    rw [heU r,hpotV r,ComplexPotentialData.potential_zero_apply,
      ComplexPotentialData.reciprocalWeight_apply]
    change ((other.u r-sol.u r:ℝ):ℂ)/(globalLogWeight sol.sourceMajorant r:ℂ)+
      (evenPotential (fun x => Real.exp (other.v x)) r:ℂ)/(globalLogWeight sol.sourceMajorant r:ℂ)-
      (evenPotential (fun x => Real.exp (sol.v x)) r:ℂ)/(globalLogWeight sol.sourceMajorant r:ℂ)-
      ((t-s:ℝ):ℂ)*((1:ℂ)/(globalLogWeight sol.sourceMajorant r:ℂ))=0
    have ho := (other.potential_identity r.property).1
    have hb := (sol.potential_identity r.property).1
    rw [←mul_div_assoc,mul_one,←add_div,←sub_div,←sub_div]
    have hn : ((other.u r-sol.u r:ℝ):ℂ)+
      (evenPotential (fun x => Real.exp (other.v x)) r:ℂ)-
      (evenPotential (fun x => Real.exp (sol.v x)) r:ℂ)-((t-s:ℝ):ℂ)=0 := by
      push_cast
      have hoc := congrArg (fun a:ℝ => (a:ℂ)) ho
      have hbc := congrArg (fun a:ℝ => (a:ℂ)) hb
      push_cast at hoc hbc
      linear_combination hoc-hbc
    rw [hn,zero_div]
  · apply BoundedContinuousFunction.ext
    intro r
    change y.2 r+(sol.complexPotentialDataU hs).potential y.1 r-
      (sol.complexPotentialDataU hs).potential 0 r=0
    rw [heV r,hpotU r,ComplexPotentialData.potential_zero_apply]
    change ((other.v r-sol.v r:ℝ):ℂ)/(globalLogWeight sol.sourceMajorant r:ℂ)+
      (evenPotential (fun x => Real.exp (other.u x)) r:ℂ)/(globalLogWeight sol.sourceMajorant r:ℂ)-
      (evenPotential (fun x => Real.exp (sol.u x)) r:ℂ)/(globalLogWeight sol.sourceMajorant r:ℂ)=0
    rw [←add_div,←sub_div]
    have hn : ((other.v r-sol.v r:ℝ):ℂ)+
      (evenPotential (fun x => Real.exp (other.u x)) r:ℂ)-
      (evenPotential (fun x => Real.exp (sol.u x)) r:ℂ)=0 := by
      push_cast
      have hoc := congrArg (fun a:ℝ => (a:ℂ)) (other.potential_identity r.property).2
      have hbc := congrArg (fun a:ℝ => (a:ℂ)) (sol.potential_identity r.property).2
      push_cast at hoc hbc
      linear_combination hoc-hbc
    rw [hn,zero_div]

end RadialShooting

#print axioms RadialShooting.Solution.potential_identity
#print axioms RadialShooting.weightedRealProfile_norm
#print axioms RadialShooting.Solution.implicitEquation_of_real_profiles
