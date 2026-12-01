import PaperMorseSharpLogMass
import PaperResidualActualPotentialIntegral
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
open RadialPower.LinearInverse RadialPower.Geometric
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_scalar_cell_potential_error_vanish {N:ℕ} {Ω:Set E}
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
    (i:Fin N) :
    let A0:=fun n x=>(d n).p*(max (matchedCellV (d n).p (d n).κ (d n).hp (d n).hq
      (d n).ξ (d n).z i x) 0)^((d n).p-1)
    let B0:=fun n x=>((d n).κ*(d n).p)*(max (matchedCellU (d n).p (d n).κ (d n).hp (d n).hq
      (d n).ξ (d n).z i x) 0)^((d n).κ*(d n).p-1)
    (∀n,IntegrableOn (fun x=>|(d n).sharpPotentialV (z n) x-A0 n x|+
      |(d n).sharpPotentialV (z n) x-B0 n x|) (ball ((d n).ξ i) (3*ρ))) ∧
    Tendsto (fun n=>(d n).p*(∫x in ball ((d n).ξ i) (3*ρ),
      |(d n).sharpPotentialV (z n) x-A0 n x|+|(d n).sharpPotentialV (z n) x-B0 n x|))
      atTop (𝓝 0) := by
  intro A0 B0
  let F:=fun n x=>|(d n).sharpPotentialV (z n) x-A0 n x|+
    |(d n).sharpPotentialV (z n) x-B0 n x|
  let S:=fun n x=>|(d n).sharpPotentialU (z n) x-(d n).potentialU x|+
    |(d n).sharpPotentialV (z n) x-(d n).potentialV x|
  let G:=fun n=>localPotentialDiscrepancy ho hb hg (d n).p (d n).κ (d n).hp (d n).hq
    (d n).ξ (d n).z (d n).RU (d n).RV i
  have hi(n:ℕ):ball ((d n).ξ i) (3*ρ)⊆Ω:=
    (ball_subset_ball (by linarith)).trans (hinside (d n).ξ (d n).hξ i)
  have hcell(n:ℕ):Continuous (A0 n) ∧ Continuous (B0 n):=by
    obtain ⟨hu,hv⟩:=RadialPower.Residual.matched_cells_contDiff_two
      (d n).p (d n).κ (d n).hp (d n).hq (d n).ξ (d n).z i
    exact ⟨((hv.continuous.max continuous_const).rpow_const
      (fun _=>Or.inr (by linarith [(d n).hp]))).const_mul _,
      ((hu.continuous.max continuous_const).rpow_const
      (fun _=>Or.inr (by linarith [(d n).hq]))).const_mul _⟩
  have hFi(n:ℕ):IntegrableOn (F n) (ball ((d n).ξ i) (3*ρ)):=by
    exact (((((d n).sharpPotentialV_continuous (z n)).sub (hcell n).1.continuousOn).abs.add
      (((d n).sharpPotentialV_continuous (z n)).sub (hcell n).2.continuousOn).abs
      ).integrableOn_compact hb.isCompact_closure).mono_set ((hi n).trans subset_closure)
  refine ⟨hFi,?_⟩
  let γ:=min 1 (m-2)/2
  have hγ:0<γ:=by dsimp [γ]; exact half_pos (lt_min zero_lt_one (by linarith))
  have hγ1:γ<1:=by dsimp [γ]; linarith [min_le_left (1:ℝ) (m-2)]
  have hγm:γ< m-2:=by dsimp [γ]; linarith [min_le_right (1:ℝ) (m-2)]
  obtain ⟨P,C,_hP,hC,hproj⟩:=uniform_actual_potential_integral (n:=N) ho hb hg
    hJ hk₀ hk (by linarith) hγ hγ1 hγm (by positivity : 0≤3*ρ) hH hCg hCr
  obtain ⟨P',C',_hP',hC',hsharp⟩:=uniform_actual_sharp_potential_L1 ho hb hg hholder hα hα1
    hJ hk₀ hk hσ hm hρ hH hCg hCr hη hMZ hK hinside
  have hbound:∀ᶠn in atTop,(d n).p*(∫x in ball ((d n).ξ i) (3*ρ),F n x)≤
      C'*((d n).p^2*(Real.exp (-((d n).p*concentrationRate (d n).κ)))^η)+
      C*((d n).p*(Real.exp (-((d n).p*concentrationRate (d n).κ)))^γ):=by
    filter_upwards [hp.eventually_ge_atTop P,hp.eventually_ge_atTop P'] with n hn hn'
    have hS:=hsharp (d n) hn' (z n) (hz n)
    have hG:=(hproj (d n).p (d n).κ hn (d n).hκ).2.2 (d n).hp (d n).hq
      (d n).ξ (d n).z (d n).hz (d n).RU (d n).RV (d n).hspec (d n).hmatch i (hi n)
      ((d n).herr i) ((d n).hrem i)
    have hSB:(∫x in ball ((d n).ξ i) (3*ρ),S n x)≤
        C'*(d n).p*(Real.exp (-((d n).p*concentrationRate (d n).κ)))^η:=
      (setIntegral_mono_set hS.1 (ae_of_all _ (fun x=>add_nonneg (abs_nonneg _) (abs_nonneg _)))
        (ae_of_all _ (fun _ hx=>hi n hx))).trans hS.2
    have hFG:(∫x in ball ((d n).ξ i) (3*ρ),F n x)≤
        (∫x in ball ((d n).ξ i) (3*ρ),S n x)+(∫x in ball ((d n).ξ i) (3*ρ),G n x):=by
      rw [←integral_add (hS.1.mono_set (hi n)) hG.1]
      apply integral_mono_ae (hFi n) ((hS.1.mono_set (hi n)).add hG.1)
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have h1:=abs_sub_le ((d n).sharpPotentialV (z n) x) ((d n).potentialU x) (A0 n x)
      have h2:=abs_sub_le ((d n).sharpPotentialV (z n) x) ((d n).potentialV x) (B0 n x)
      have he:=hsame n (hi n hx)
      change |(d n).sharpPotentialV (z n) x-A0 n x|+|(d n).sharpPotentialV (z n) x-B0 n x|≤
        (|(d n).sharpPotentialU (z n) x-(d n).potentialU x|+
          |(d n).sharpPotentialV (z n) x-(d n).potentialV x|)+
          (|(d n).potentialU x-A0 n x|+|(d n).potentialV x-B0 n x|)
      rw [he]
      linarith
    exact (mul_le_mul_of_nonneg_left (hFG.trans (add_le_add hSB hG.2))
      (zero_lt_one.trans (d n).hp).le).trans_eq (by ring)
  apply squeeze_zero' (Eventually.of_forall (fun n=>mul_nonneg (zero_lt_one.trans (d n).hp).le
    (integral_nonneg (fun x=>add_nonneg (abs_nonneg _) (abs_nonneg _))))) hbound
  simpa only [mul_zero,add_zero] using
    ((concentration_error_times_p_sq_tendsto hk₀ hk hη (fun n=>(d n).p) (fun n=>(d n).κ)
      hp (fun n=>(d n).hκ)).const_mul C').add
    ((concentration_error_times_p_tendsto hk₀ hk hγ (fun n=>(d n).p) (fun n=>(d n).κ)
      hp (fun n=>(d n).hκ)).const_mul C)

end PlanarArxiv.Construction
