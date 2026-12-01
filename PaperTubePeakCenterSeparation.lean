import PaperTubeFamilyFields
import PaperIndividualPeaksActualPhysicalPeaks
import PaperTubeModulationInnerGradient

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction NNReal
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
namespace PlanarArxiv.Construction
open RadialPower Matching MatchingGreen Geometric ProjectedLinear LinearInverse
  NonlinearFixedPoint ProjectionCell IndividualPeaks
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Equal actual corrected fields have exponentially close labeled centers.
The coarse label neighborhood is fixed first; unique physical peaks, not
an assumed inverse for the nonlinear parametrization, give the estimate. -/
theorem actual_equal_fields_centers_scaled_close {N : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    {k₀ k₁ m l u ρ H Cg Cr σ η Ccorr : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N → Plane)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ : ℝ → ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠs in 𝓝 (0 : ℝ),χ s=1)
    (hone : ∀s,0 ≤ s → s ≤ ρ → χ s=1) (hcut : ∀s,3*ρ ≤ s → χ s=0)
    (hCcorr : 0 < Ccorr) :
    ∃s P D : ℝ,0 < s ∧ 0 < P ∧ 0 < D ∧
      ∀d e : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,
      P ≤ d.p → e.p=d.p → e.κ=d.κ →
      ∀a : ActualNonlinearCorrection d χ η Ccorr,
      ∀b : ActualNonlinearCorrection e χ η Ccorr,
      (∀i,‖e.ξ i-d.ξ i‖ ≤ s) → a.correctedClosedPair=b.correctedClosedPair →
      ‖fun ν : Fin N × Fin 2 =>
        (d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z ν.1).1)))⁻¹*
          (e.ξ ν.1-d.ξ ν.1) ν.2‖ ≤ D*(Real.exp (-(d.p*concentrationRate d.κ)))^η := by
  obtain ⟨ρs,PP,C,Ch,hρs,hρsρ,hPP,hC,_hCh,hPeaks⟩ := actual_physical_individual_peaks
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hCcorr
  let lam0 := k₀/(2*(1+k₁))
  have hlam : 0 < lam0 := (concentrationRate_compact_bounds hk₀
    (show k₀∈Icc k₀ k₁ from ⟨le_rfl,hk⟩)).1
  obtain ⟨PS,hPS,hSmall⟩ := uniform_physical_scale_small (E:=H) hlam (half_pos hρs)
  refine ⟨ρs/2,max PP PS,C*(1+Real.exp (2*H)),half_pos hρs,
    hPP.trans_le (le_max_left _ _),by positivity,?_⟩
  intro d e hp hdp hdk a b hcoarse heq
  have hp0 : 0 < d.p := zero_lt_one.trans d.hp
  have hpp : PP ≤ d.p := (le_max_left _ _).trans hp
  have hps : PS ≤ d.p := (le_max_right _ _).trans hp
  let δd := fun i=>Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
  let δe := fun i=>Real.exp (-(e.p*concentrationRate e.κ+(e.z i).1))
  let eps := (Real.exp (-(d.p*concentrationRate d.κ)))^η
  have heps : 0 ≤ eps := Real.rpow_nonneg (Real.exp_pos _).le _
  have hdis (i : Fin N) : ‖e.ξ i-d.ξ i‖ ≤ C*d.p*(δd i+δe i)*eps := by
    obtain ⟨xd,_vd,hxd,_hvd,_hxdδ,_hvdδ,hdist,_hess⟩ := hPeaks d hpp a i
    obtain ⟨xe,_ve,hxe,_hve,hxeδ,_hveδ,hedist,_hehess⟩ :=
      hPeaks e (by simpa only [hdp] using hpp) b i
    have hδesmall : δe i ≤ ρs/2 := (hSmall e.p (concentrationRate e.κ) (e.z i).1
      (by simpa only [hdp] using hps) (concentrationRate_compact_bounds hk₀ e.hκ).2.1 (e.hz i).1).2
    have hxball : xe∈closedBall (d.ξ i) ρs := by
      rw [mem_closedBall,dist_eq_norm]
      calc
        ‖xe-d.ξ i‖ ≤ ‖xe-e.ξ i‖+‖e.ξ i-d.ξ i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ρs := by linarith [hcoarse i]
    have hxeΩ : xe∈Ω := hinside e.ξ e.hξ i
      ((ball_subset_ball (by linarith : ρs ≤ 4*ρ)) hxe.mem_ball)
    have hfe : (fun x=>d.sumU x+a.φ x) =ᶠ[𝓝 xe] (fun x=>e.sumU x+b.φ x) :=
      Filter.eventually_of_mem (hΩ.mem_nhds hxeΩ)
        (fun x hx=>(correctedClosedPair_eq_fields a b heq).1 (subset_closure hx))
    have hcrit : fderiv ℝ (fun x=>d.sumU x+a.φ x) xe=0 :=
      hfe.fderiv_eq.trans hxe.critical
    have hx : xe=xd := hxd.unique xe hxball hcrit
    change ‖xe-e.ξ i‖+_ ≤ C*e.p*δe i*(Real.exp (-(e.p*concentrationRate e.κ)))^η at hedist
    rw [hx,hdp,hdk] at hedist
    change ‖xd-d.ξ i‖+_ ≤ C*d.p*δd i*eps at hdist
    have hnorm := norm_sub_le_norm_sub_add_norm_sub (e.ξ i) xd (d.ξ i)
    rw [norm_sub_rev (e.ξ i) xd] at hnorm
    nlinarith [norm_nonneg (_vd-d.ξ i),norm_nonneg (_ve-e.ξ i)]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro ν
  have hδd : 0 < δd ν.1 := Real.exp_pos _
  have hratio : δe ν.1/δd ν.1 ≤ Real.exp (2*H) := by
    dsimp only [δe,δd]
    rw [hdp,hdk,←Real.exp_sub]
    apply Real.exp_le_exp.mpr
    linarith [(abs_le.mp (e.hz ν.1).1).1,(abs_le.mp (d.hz ν.1).1).2]
  change ‖(d.p*δd ν.1)⁻¹*(e.ξ ν.1-d.ξ ν.1) ν.2‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs,abs_inv,abs_of_pos (mul_pos hp0 hδd)]
  calc
    _ ≤ (d.p*δd ν.1)⁻¹*‖e.ξ ν.1-d.ξ ν.1‖ :=
      mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) (by positivity)
    _ ≤ (d.p*δd ν.1)⁻¹*(C*d.p*(δd ν.1+δe ν.1)*eps) :=
      mul_le_mul_of_nonneg_left (hdis ν.1) (by positivity)
    _ = C*(1+δe ν.1/δd ν.1)*eps := by field_simp [hp0.ne',hδd.ne']
    _ ≤ C*(1+Real.exp (2*H))*eps := by gcongr

end PlanarArxiv.Construction
