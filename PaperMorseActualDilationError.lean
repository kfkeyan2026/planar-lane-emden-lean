import PaperMorseScalarCellError
import PaperMorseMatchedContinuous
import LinearMatchedDilationBounds
import LinearWeightedFluxError
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology NNReal BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ProjectedLinear RadialPower.ProjectionCell
open RadialPower.LinearInverse GroundStateEnergy RadialPower.Geometric
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_matched_dilation_error_vanish {N:ℕ} {Ω:Set E}
    (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα:0<α) (hα1:α<1)
    {k₀ k₁ ρ H Cg Cr m l u σ η MZ:ℝ} {K:Set (Fin N→E)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hσ:0<σ) (hm:2+σ ≤ m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    (hη:0<η) (hMZ:0<MZ) (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (d:ℕ→ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K)
    (hp:Tendsto (fun n=>(d n).p) atTop atTop)
    (z:ℕ→(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (hz:∀n,‖z n‖≤MZ*(Real.exp (-((d n).p*concentrationRate (d n).κ)))^η)

    (hsame:∀n,EqOn ((d n).sharpPotentialU (z n)) ((d n).sharpPotentialV (z n)) Ω)
    (i:Fin N) (w:ℕ→E→ℝ) {M:ℝ} (_hM:0≤M)
    (hwc:∀n,ContinuousOn (w n) (closure Ω)) (hwb:∀n,∀x∈closure Ω,|w n x|≤M) :
    let Su:=fun n=>matchedDilationU (d n).p (d n).κ (d n).hp (d n).hq
      ((d n).z i).2 ((d n).z i).1 ((d n).ξ i)
    let Sv:=fun n=>matchedDilationV (d n).p (d n).κ (d n).hp (d n).hq
      ((d n).z i).2 ((d n).z i).1 ((d n).ξ i)
    let A0:=fun n x=>(d n).p*(max (matchedCellV (d n).p (d n).κ (d n).hp (d n).hq
      (d n).ξ (d n).z i x) 0)^((d n).p-1)
    let B0:=fun n x=>((d n).κ*(d n).p)*(max (matchedCellU (d n).p (d n).κ (d n).hp (d n).hq
      (d n).ξ (d n).z i x) 0)^((d n).κ*(d n).p-1)
    Tendsto (fun n=>(d n).p*(∫x in ball ((d n).ξ i) (3*ρ),
      ((d n).sharpPotentialV (z n) x-A0 n x)*Sv n x*w n x+
      ((d n).sharpPotentialV (z n) x-B0 n x)*Su n x*w n x)) atTop (𝓝 0) := by
  intro Su Sv A0 B0
  let F:=fun n x=>((d n).sharpPotentialV (z n) x-A0 n x)*Sv n x*w n x+
    ((d n).sharpPotentialV (z n) x-B0 n x)*Su n x*w n x
  let Df:=fun n x=>|(d n).sharpPotentialV (z n) x-A0 n x|+
    |(d n).sharpPotentialV (z n) x-B0 n x|
  have hcore(n:ℕ):ball ((d n).ξ i) (3*ρ)⊆Ω:=
    (ball_subset_ball (by linarith)).trans (hinside (d n).ξ (d n).hξ i)
  have hcell(n:ℕ):Continuous (A0 n) ∧ Continuous (B0 n):=by
    obtain ⟨hu,hv⟩:=RadialPower.Residual.matched_cells_contDiff_two
      (d n).p (d n).κ (d n).hp (d n).hq (d n).ξ (d n).z i
    exact ⟨((hv.continuous.max continuous_const).rpow_const
      (fun _=>Or.inr (by linarith [(d n).hp]))).const_mul _,
      ((hu.continuous.max continuous_const).rpow_const
      (fun _=>Or.inr (by linarith [(d n).hq]))).const_mul _⟩
  have hFc(n:ℕ):ContinuousOn (F n) (closure Ω):=by
    have hh:=matched_dilations_continuous (d n).p (d n).κ (d n).hp (d n).hq (d n).ξ (d n).z i
    exact (((((d n).sharpPotentialV_continuous (z n)).sub (hcell n).1.continuousOn).mul
      hh.2.continuousOn).mul (hwc n)).add
      (((((d n).sharpPotentialV_continuous (z n)).sub (hcell n).2.continuousOn).mul
      hh.1.continuousOn).mul (hwc n))
  have hdiff:=actual_scalar_cell_potential_error_vanish ho hb hg hholder hα hα1
    hJ hk₀ hk hσ hm hρ hH hCg hCr hη hMZ hK hinside d hp z hz hsame i
  obtain ⟨P,C,Db,_hP,hC,_hDb,hbound⟩:=uniform_matched_dilation_bounds hJ hk₀ hk
    (by linarith) hH (by positivity : 0<3*ρ)
  have hbnd:∀ᶠn in atTop,‖(d n).p*(∫x in ball ((d n).ξ i) (3*ρ),F n x)‖≤
      (C*(2*M))*((d n).p*(∫x in ball ((d n).ξ i) (3*ρ),Df n x)):=by
    filter_upwards [hp.eventually_ge_atTop P] with n hn
    have hS:=((hbound (d n).p (d n).κ hn (d n).hκ).2.2 (d n).hp (d n).hq
      ((d n).z i).2 ((d n).z i).1 ((d n).hz i).2 ((d n).hz i).1 ((d n).ξ i)).1
    have hh:=weighted_flux_error_integrable_bound (μ:=volume.restrict (ball ((d n).ξ i) (3*ρ)))
      (Su:=Su n) (Sv:=Sv n) (u:=w n) (v:=w n)
      (h1:=fun _=>0) (h2:=fun _=>0)
      (D1:=fun x=>(d n).sharpPotentialV (z n) x-A0 n x)
      (D2:=fun x=>(d n).sharpPotentialV (z n) x-B0 n x) (M:=2*M) hC.le
      (by filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          exact hS x (ball_subset_closedBall hx))
      (by filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          have hx':=hwb n x (subset_closure (hcore n hx))
          linarith)
      (by simpa only [abs_zero,add_zero,zero_mul] using (hdiff.1 n).const_mul (0:ℝ))
      (hdiff.1 n) (by
        simpa only [mul_zero,add_zero,zero_add] using
          ((hFc n).mono ((hcore n).trans subset_closure)).aestronglyMeasurable measurableSet_ball)
    simp only [mul_zero,add_zero,zero_add,abs_zero,integral_zero] at hh
    rw [norm_mul,Real.norm_eq_abs (d n).p,abs_of_pos (zero_lt_one.trans (d n).hp),Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hh.2 (zero_lt_one.trans (d n).hp).le).trans_eq (by ring)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) hbnd
  simpa only [mul_zero] using hdiff.2.const_mul (C*(2*M))

end PlanarArxiv.Construction
