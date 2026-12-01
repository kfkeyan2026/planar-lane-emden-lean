import PaperIdentificationMassScaleRows
import PaperIdentificationParameterBootstrap
import PaperIdentificationShootingLipschitz
import MatchingResidualIdentity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower RadialShooting
open RadialPower.Matching RadialPower.ProjectionCell
local notation "Plane" => PlanarPDE.Plane

theorem QuantizedFiniteCores.actual_matching_window_bounded {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    (hconn:IsPreconnected D.region) {p q:ℕ→ℝ}
    {hp₀:∀n,0<p n} {hq₀:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    {ρ k₀ k₁ κ m m₀ l u γ:ℝ}
    (Q:QuantizedFiniteCores D hg p q hp₀ hq₀ Z k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hγ:0<γ) (hγ1:γ≤1) (hm:2 < m-γ) (hmm:m < m₀)
    (hmass:∀t∈Icc k₀ k₁,m₀<2*(1+t) ∧ m₀<2*(1+t⁻¹))
    (hρ:0<ρ) (hball:∀a∈Q.atoms.points,closedBall (a:Plane) (8*ρ)⊆D.region)
    (hsep:∀a∈Q.atoms.points,∀b∈Q.atoms.points,b≠a→
      Disjoint (closedBall (a:Plane) (8*ρ)) (closedBall (b:Plane) (8*ρ)))
    (ξ:closure D.region→ℕ→Plane)
    (hmax:∀a∈Q.atoms.points,∀n,ξ a n∈closedBall (a:Plane) (4*ρ) ∧
      IsMaxOn (Z n).v (closedBall (a:Plane) (4*ρ)) (ξ a n))
    {a:closure D.region} (ha:a∈Q.atoms.points) {r:ℝ} (hr:0<r) (hrρ:4*r≤ρ) :
    ∃C>0,∀ᶠn in atTop,
      |p n*(peakNormalizedU Z (ξ a) n 0-massRatioParameter globalSolution (q n/p n))|≤C ∧
      |Real.log (1/peakScale Z (ξ a) n)-p n*concentrationRate (q n/p n)|≤C := by
  have H:=Q.entry ρ hρ hball hsep ξ (Eventually.of_forall (fun n a ha=>hmax a ha n))
  have hkI:κ∈Icc k₀ k₁:=isClosed_Icc.mem_of_tendsto hκ (Eventually.of_forall hratio)
  have hk:0<κ:=hk₀.trans_le hkI.1
  have hk₁:0<k₁:=hk₀.trans_le ((hratio 0).1.trans (hratio 0).2)
  obtain ⟨E,hE,hrows⟩:=Q.actual_mass_scale_rows_bounded hconn hp hq hpt hqt hk₀ hratio hκ hJ
    hγ hγ1 hm hmm hmass hρ hball hsep ξ hmax ha hr hrρ
  obtain ⟨D₁,hD₁,hfirst⟩:=H.radial_coefficients_first_order hp hq hpt hk₀ hratio hκ hJ
  obtain ⟨K,hK,hinv⟩:=original_mass_coordinate_lipschitz hJ hk₀
  obtain ⟨B,hB,hBdiff⟩:=original_massB_lipschitz hJ
  obtain ⟨CL,hCL,hlog⟩:=H.all_log_scales_linear hpt hk hκ
  let lam:=κ/(4*(1+κ))
  have hlam:0<lam:=by dsimp [lam]; positivity
  let S:=K*(E*(1+k₁)/lam+D₁*(1+k₁))
  let T:=E+(D₁+B*S)*CL
  have hS:0<S:=by dsimp [S]; positivity
  have hT:0<T:=by dsimp [T]; positivity
  have hLL:∀ᶠn in atTop,lam*p n≤Real.log (1/peakScale Z (ξ a) n):=by
    have ht:=(H.fixed_ratio_scalar_limits hk hκ ha).2.2
    have he:κ/(2*(1+κ))=2*lam:=by
      dsimp only [lam]
      field_simp
      norm_num
    have hlt:lam<κ/(2*(1+κ)):=by rw [he]; linarith
    filter_upwards [ht.eventually (lt_mem_nhds hlt)] with n hn
    exact (le_div_iff₀ (hp₀ n)).mp hn.le
  refine ⟨S+T+1,by positivity,?_⟩
  filter_upwards [hrows,hfirst,hlog,hLL,H.shooting_parameter_in_interval hκ hk hkI hJ ha]
    with n hrows hfirst hlog hLL hs
  let s:=peakNormalizedU Z (ξ a) n 0
  let t:=massRatioParameter globalSolution (q n/p n)
  let sol:=sameCenterRadial Z (ξ a) hp hq n
  have hs':s∈Icc l u:=hs
  have ht':t∈Icc l u:=⟨(hJ.contains _ (hratio n)).1.le,(hJ.contains _ (hratio n)).2.le⟩
  have he (c:((ℝ×ℝ)×(ℝ×ℝ))):‖c.1‖≤‖c‖:=norm_fst_le c
  have hpair:‖(massA sol,massB sol)-(shootingMassA globalSolution s,shootingMassB globalSolution s)‖≤D₁/p n:=by
    simpa only [Prod.fst_sub,entire_coefficient_mass_pair] using
      (he (((massA sol,massB sol),(tailC sol,tailD sol))-entireCoefficientMap globalSolution s)).trans (hfirst a ha)
  have hA:|massA sol-shootingMassA globalSolution s|≤D₁/p n:=by
    simpa only [Prod.fst_sub,Prod.fst,Real.norm_eq_abs] using
      (norm_fst_le ((massA sol,massB sol)-(shootingMassA globalSolution s,shootingMassB globalSolution s))).trans hpair
  have hB':|massB sol-shootingMassB globalSolution s|≤D₁/p n:=by
    simpa only [Prod.snd_sub,Prod.snd,Real.norm_eq_abs] using
      (norm_snd_le ((massA sol,massB sol)-(shootingMassA globalSolution s,shootingMassB globalSolution s))).trans hpair
  have hdef:=mass_defect_of_two_rows (hp₀ n) hlam (hk₀.trans_le (hratio n).1).le
    (hratio n).2 hE.le hLL
    (by simpa only [div_mul_cancel₀ _ (hp₀ n).ne'] using hrows.1) hrows.2
  have hBpos:1 ≤ shootingMassB globalSolution s:=by
    have hh:=(shooting_masses_identity globalSolution (hJ.finite hs')).2.1
    linarith
  have hratioErr:=entire_mass_ratio_error (hp₀ n) (hk₀.trans_le (hratio n).1).le
    (hratio n).2 hBpos hdef hA hB'
  have hsbound:|s-t|≤S/p n:=by
    exact shooting_window_of_ratio_error hK.le (hinv s hs' _ (hratio n)) hratioErr
  have hbclose:|massB sol-radialB (q n/p n)|≤(D₁+B*S)/p n:=by
    have hb:=hBdiff s hs' t ht'
    calc
      _ ≤ |massB sol-shootingMassB globalSolution s|+
        |shootingMassB globalSolution s-shootingMassB globalSolution t| := abs_sub_le _ _ _
      _ ≤ D₁/p n+B*|s-t| := add_le_add hB' hb
      _ ≤ D₁/p n+B*(S/p n) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsbound hB.le)
      _ = _ := by ring
  have hb₀:1≤radialB (q n/p n):=by
    have hh:=(shooting_masses_identity globalSolution
      (massRatioParameter_spec globalSolution (hk₀.trans_le (hratio n).1)).1).2.1
    change 2<radialB (q n/p n) at hh
    linarith
  have hscale:=logarithmic_window_of_mass_error (hp₀ n) (by linarith : 0<radialB (q n/p n))
    hCL.le (hlog a ha) hrows.2 hbclose
  have hscale':|Real.log (1/peakScale Z (ξ a) n)-p n*concentrationRate (q n/p n)|≤T:=by
    rw [concentrationRate_eq_inverse_radialB (hk₀.trans_le (hratio n).1),mul_one_div]
    exact hscale.trans (div_le_self hT.le hb₀)
  constructor
  · have hh:|p n*(s-t)|≤S:=by
      rw [abs_mul,abs_of_pos (hp₀ n)]
      nlinarith only [(le_div_iff₀ (hp₀ n)).mp hsbound]
    exact hh.trans (by linarith)
  · exact hscale'.trans (by linarith)

end PlanarArxiv.Multicore
