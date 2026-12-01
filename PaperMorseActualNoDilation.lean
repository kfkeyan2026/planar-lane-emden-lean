import PaperMorseOneDilationMass
import PaperMorseDilationSide
import PaperMorseMatchedSpectralIdentity
import PaperMorseMatchedBoundaryDecay
import PaperMorseActualDilationError
import PaperMorseActualDilationPairing
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology BigOperators NNReal BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ProjectedLinear RadialPower.LinearInverse
open RadialPower.ProjectionCell RadialPower.ReducedEquations
open GroundStateEnergy
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_threshold_no_dilation {N:ℕ} {Ω:Set E}
    (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα:0<α) (hα1:α<1)
    {k₀ k₁ ρ H Cg Cr m l u σ η MZ:ℝ} {K:Set (Fin N→E)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hσ:0<σ) (hm:2+σ ≤ m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr) (hη:0<η) (hMZ:0<MZ) (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (d:ℕ→ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K)
    (hp:Tendsto (fun n=>(d n).p) atTop atTop)
    (hκ:Tendsto (fun n=>(d n).κ) atTop (𝓝 (1:ℝ)))
    (z:ℕ→(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (hz:∀n,‖z n‖≤MZ*(Real.exp (-((d n).p*concentrationRate (d n).κ)))^η)
    (a:Fin N→E) (haK:a∈K)
    (hξ:∀i,Tendsto (fun n=>(d n).ξ i) atTop (𝓝 (a i)))
    (w:ℕ→E→ℝ) (W:Fin N→E→ℝ) {M:ℝ} (hM:0≤M)
    (hwc:∀n,ContinuousOn (w n) (closure Ω))
    (hwb:∀n,∀x∈closure Ω,|w n x|≤M)
    (hW:∀i,ContDiff ℝ 2 (W i)) (hWb:∀i x,|W i x|≤M)
    (hWe:∀i x,-Laplacian.laplacian (W i) x=Real.exp (equalProfile ‖x‖)*W i x)
    (hw:∀i R,TendstoUniformlyOn
      (fun n y=>w n ((d n).ξ i+(d n).cellScale i • y)) (W i) atTop (closedBall 0 R))
    (lam:ℕ→ℝ) (hlam:Tendsto lam atTop (𝓝 (1:ℝ)))
    (hlamb:∀n,|lam n|≤1)
    (hweak:∀n,RadialPower.ProjectionWeak.IsH01Poisson Ω
      (fun x=>lam n*((d n).sharpPotentialV (z n) x*w n x)) (w n))
    (hκone:∀n,(d n).κ=1)
    (hreg:∀n,ContDiffOn ℝ 2 (w n) Ω)
    (hPDE:∀n,∀x∈Ω,-Laplacian.laplacian (w n) x=
      lam n*((d n).sharpPotentialV (z n) x*w n x))
    (hsame:∀n,EqOn ((d n).sharpPotentialU (z n)) ((d n).sharpPotentialV (z n)) Ω) :
    ∃v:Fin N→E,
      (∀i y,W i y=fderiv ℝ (fun x:E=>equalProfile ‖x‖) y (v i)) ∧
      ∀i,Tendsto (fun n=>(d n).p*(∫x in ball ((d n).ξ i) (3*ρ),
        (d n).sharpPotentialV (z n) x*w n x)) atTop (𝓝 0) := by
  obtain ⟨b,v,hkernel,hmass⟩:=actual_threshold_dilation_masses ho hb hg hholder hα hα1
    hJ hk₀ hk hσ hm hρ hH hCg hCr hη hMZ hK hinside hsep d hp hκ z hz a haK hξ w W
    hM hwc hwb hW hWb hWe hw lam hlam hlamb hweak hκone hreg hPDE
  obtain ⟨trace,htn,htt,htr⟩:=(actual_threshold_outer_zero ho hb hg hholder hα hα1
    hJ hk₀ hk hσ hm hρ hH hCg hCr hη hMZ hK hinside hsep d hp hκ z hz a haK hξ w W
    hM hwc hwb hW hWb hWe hw lam hlam hlamb hweak).2
  have hbzero(i:Fin N):b i=0:=by
    let Su:=fun n=>matchedDilationU (d n).p (d n).κ (d n).hp (d n).hq
      ((d n).z i).2 ((d n).z i).1 ((d n).ξ i)
    let Sv:=fun n=>matchedDilationV (d n).p (d n).κ (d n).hp (d n).hq
      ((d n).z i).2 ((d n).z i).1 ((d n).ξ i)
    let A0:=fun n x=>(d n).p*(max (RadialPower.Geometric.matchedCellV
      (d n).p (d n).κ (d n).hp (d n).hq (d n).ξ (d n).z i x) 0)^((d n).p-1)
    let B0:=fun n x=>((d n).κ*(d n).p)*(max (RadialPower.Geometric.matchedCellU
      (d n).p (d n).κ (d n).hp (d n).hq (d n).ξ (d n).z i x) 0)^((d n).κ*(d n).p-1)
    have hwk(R:ℝ):TendstoUniformlyOn
        (fun n y=>w n ((d n).ξ i+(d n).cellScale i • y))
        (fun y=>b i*(2+fderiv ℝ (fun x:E=>equalProfile ‖x‖) y y)+
          fderiv ℝ (fun x:E=>equalProfile ‖x‖) y (v i)) atTop (closedBall 0 R):=by
      have he:W i=(fun y=>b i*(2+fderiv ℝ (fun x:E=>equalProfile ‖x‖) y y)+
          fderiv ℝ (fun x:E=>equalProfile ‖x‖) y (v i)):=funext (hkernel i)
      rw [←he]
      exact hw i R
    have hpair:=actual_matched_dilation_pairing_limit ho hb hg hholder hα hα1
      hJ hk₀ hk hσ hm hρ hH hCg hCr hη hMZ hK hinside d hp hκ z hz i w hM hwc hwb
      (b i) (v i) hwk hκone
    have herr:=actual_matched_dilation_error_vanish ho hb hg hholder hα hα1
      hJ hk₀ hk hσ hm hρ hH hCg hCr hη hMZ hK hinside d hp z hz hsame i w hM hwc hwb
    have hs:=scalar_matched_circle_values_limit hJ hk₀ hk (by linarith) hH
      (by positivity : 0<3*ρ) hp hκ (fun n=>(d n).hκ)
      (fun n=>((d n).hz i).2) (fun n=>((d n).hz i).1)
      (fun n=>(d n).hp) (fun n=>(d n).hq) (fun n=>(d n).ξ i)
    have hbd:=matched_dilation_boundary_pair_vanish hJ hk₀ hk (by linarith) hH
      (by positivity : 0<3*ρ) hp (fun n=>(d n).hκ)
      (fun n=>((d n).hz i).2) (fun n=>((d n).hz i).1)
      (fun n=>(d n).hp) (fun n=>(d n).hq) (fun n=>(d n).ξ i) w htt htn (fun n θ=>htr n i θ)
    apply dilation_coefficient_zero_of_negative_side (Real.exp_pos _) scalarDilationMass_pos
      (Eventually.of_forall (fun n=>(zero_lt_one.trans (d n).hp).le)) hlam
      (Eventually.of_forall (fun n=>(le_abs_self _).trans (hlamb n)))
      hs (hmass i) hpair hbd herr
    filter_upwards [hp.eventually_gt_atTop 2] with n hn
    have hqn:2<(d n).κ*(d n).p:=by simpa only [hκone n,one_mul] using hn
    have hball:closedBall ((d n).ξ i) (3*ρ)⊆Ω:=
      (closedBall_subset_ball (by linarith)).trans (hinside (d n).ξ (d n).hξ i)
    exact matched_spectral_dilation_identity ho (d n).p (d n).κ (d n).hp (d n).hq hn hqn
      (d n).ξ (d n).z i (by positivity) hball (lam n) (hreg n)
      (((d n).sharpPotentialV_continuous (z n)).mono (hball.trans subset_closure))
      (fun x hx=>hPDE n x (hball hx))
  refine ⟨v,?_,?_⟩
  · intro i y
    simpa only [hbzero i,zero_mul,zero_add] using hkernel i y
  · intro i
    simpa only [hbzero i,mul_zero] using hmass i

end PlanarArxiv.Construction
