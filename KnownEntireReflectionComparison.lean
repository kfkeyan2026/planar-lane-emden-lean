import KnownEntireReflectionTail
import KnownEntireExteriorBarrier
import KnownEntireExteriorComparison

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
namespace PlanarPDE.KnownEntire
open NormalizedBoundary RadialPower.ReversePohozaev RadialPower.LinearBarrier

theorem exponential_tangent_difference_lower (a b : ℝ) :
    Real.exp a*(b-a)≤Real.exp b-Real.exp a := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
  rw [←Real.exp_add,add_sub_cancel] at h
  nlinarith

theorem reflection_cooperative_inequalities {u v : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hpu : ∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hpv : ∀x,-Laplacian.laplacian v x=Real.exp (u x))
    (e : Plane) (s : ℝ) (x : Plane) :
    Real.exp (v x)*(v (planeReflection e s x)-v x) ≤
      -Laplacian.laplacian (fun z=>u (planeReflection e s z)-u z) x ∧
    Real.exp (u x)*(u (planeReflection e s x)-u x) ≤
      -Laplacian.laplacian (fun z=>v (planeReflection e s z)-v z) x := by
  have hr : ContDiff ℝ 2 (planeReflection e s) :=
    (planeReflection_contDiff e s).of_le (by norm_cast)
  have hlu := ((hu.comp hr).contDiffAt).laplacian_sub hu.contDiffAt (x:=x)
  have hlv := ((hv.comp hr).contDiffAt).laplacian_sub hv.contDiffAt (x:=x)
  change Laplacian.laplacian (fun z=>u (planeReflection e s z)-u z) x = _ at hlu
  change Laplacian.laplacian (fun z=>v (planeReflection e s z)-v z) x = _ at hlv
  rw [hlu,hlv]
  simp only [Function.comp_def,planeReflection_laplacian]
  have hU := exponential_tangent_difference_lower (u x) (u (planeReflection e s x))
  have hV := exponential_tangent_difference_lower (v x) (v (planeReflection e s x))
  constructor <;> linarith [hpu x,hpv x,hpu (planeReflection e s x),hpv (planeReflection e s x)]

theorem radialBracket_tendsto_one {σ : ℝ} (hσ : 0<σ) :
    Tendsto (radialBracket σ 1 0) (cocompact Plane) (𝓝 1) := by
  have hp := (tendsto_rpow_neg_atTop hσ).comp (tendsto_norm_cocompact_atTop (E:=Plane))
  have hh := (tendsto_const_nhds : Tendsto (fun _ : Plane=>(1:ℝ))
    (cocompact Plane) (𝓝 1)).sub hp
  simp only [sub_zero] at hh
  convert hh using 1
  funext x
  simp only [radialBracket,sub_zero,Function.comp_def]
  rw [Real.div_rpow zero_le_one (norm_nonneg x),Real.one_rpow,
    Real.rpow_neg (norm_nonneg x)]
  simp only [one_div]

/-- Actual exterior comparison for every fixed reflecting plane. All decay,
barrier and far-field hypotheses are supplied by the finite-mass equations. -/
theorem actual_entire_exterior_reflection_comparison {u v : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hpu : ∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hpv : ∀x,-Laplacian.laplacian v x=Real.exp (u x))
    (hiu : Integrable (fun x=>Real.exp (u x)))
    (hiv : Integrable (fun x=>Real.exp (v x))) :
    ∃R : ℝ, 2≤R ∧ ∀(D : Set Plane), IsOpen D →
      (∀x∈closure D,R≤‖x‖) → ∀(e : Plane)(s : ℝ),
      (∀x∈frontier D,u x≤u (planeReflection e s x) ∧ v x≤v (planeReflection e s x)) →
      ∀x∈closure D,u x≤u (planeReflection e s x) ∧ v x≤v (planeReflection e s x) := by
  obtain ⟨A,b,hA,hb,hd⟩ := actual_finite_mass_entire_pair_decay hu hv hpu hpv hiu hiv
  obtain ⟨σ,R,hσ,hR,hbar⟩ := polynomial_exterior_supersolution hA.le hb
  refine ⟨R,hR,?_⟩
  intro D hD houtside e s hfront
  let B := radialBracket σ 1 0
  let U : Plane→ℝ := fun x=>u (planeReflection e s x)-u x
  let V : Plane→ℝ := fun x=>v (planeReflection e s x)-v x
  have hr : ContDiff ℝ 2 (planeReflection e s) :=
    (planeReflection_contDiff e s).of_le (by norm_cast)
  have hU : ContDiff ℝ 2 U := (hu.comp hr).sub hu
  have hV : ContDiff ℝ 2 V := (hv.comp hr).sub hv
  have hB2 : ∀x∈closure D,ContDiffAt ℝ 2 B x := fun x hx=>(hbar x (houtside x hx)).1
  have hBp : ∀x∈closure D,0<B x := fun x hx=>(hbar x (houtside x hx)).2.1
  have hBupper : ∀x∈closure D,B x≤1 := fun x hx=>(hbar x (houtside x hx)).2.2.1
  have hsup (f : Plane→ℝ) (hf : ∀x,0≤f x) (hfd : ∀x,f x≤A/(1+‖x‖)^b)
      (x : Plane) (hx : x∈D) : 0 < -Laplacian.laplacian B x-f x*B x := by
    have hm := mul_le_of_le_one_right (hf x) (hBupper x (subset_closure hx))
    have hl := (hbar x (houtside x (subset_closure hx))).2.2.2
    change A/(1+‖x‖)^b < -Laplacian.laplacian B x at hl
    linarith [hfd x]
  obtain ⟨htu,htv⟩ := actual_entire_pair_reflection_difference_tendsto hu hv hpu hpv hiu hiv e s
  have hBt : Tendsto B (cocompact Plane) (𝓝 1) := radialBracket_tendsto_one hσ
  have htU := htu.neg.div hBt (by norm_num : (1:ℝ)≠0)
  have htV := htv.neg.div hBt (by norm_num : (1:ℝ)≠0)
  have ht := htU.max htV
  simp only [neg_zero,zero_div,max_self] at ht
  have ho := coupled_nonnegative_of_exterior_supersolution hD
    hU.continuous.continuousOn hV.continuous.continuousOn
    (fun x hx=>(hB2 x hx).continuousAt.continuousWithinAt)
    (fun x _=>hU.contDiffAt) (fun x _=>hV.contDiffAt)
    (fun x hx=>hB2 x (subset_closure hx)) hBp
    (fun x _=>(Real.exp_pos (v x)).le) (fun x _=>(Real.exp_pos (u x)).le)
    (hsup (fun x=>Real.exp (v x)) (fun x=>(Real.exp_pos _).le) (fun x=>(hd x).2))
    (hsup (fun x=>Real.exp (u x)) (fun x=>(Real.exp_pos _).le) (fun x=>(hd x).1))
    (fun x _=>(reflection_cooperative_inequalities hu hv hpu hpv e s x).1)
    (fun x _=>(reflection_cooperative_inequalities hu hv hpu hpv e s x).2)
    (fun x hx=>⟨sub_nonneg.mpr (hfront x hx).1,sub_nonneg.mpr (hfront x hx).2⟩) ht
  intro x hx
  exact ⟨sub_nonneg.mp (ho x hx).1,sub_nonneg.mp (ho x hx).2⟩

end PlanarPDE.KnownEntire
