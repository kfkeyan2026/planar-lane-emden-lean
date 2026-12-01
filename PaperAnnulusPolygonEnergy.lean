import PaperAnnulusPolygonScaledEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
open PlanarPDE.LeastEnergy.Actual PlanarArxiv.Concentration RadialPower.ReducedEquations
local notation "E" => PlanarPDE.Plane

variable {k:ℕ} [NeZero k] {r b k₀ k₁:ℝ} {hr:0<r} {hrb:r<b}
    {hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x}

theorem PolygonBranch.energy_ratio_path (S:PolygonBranch k hr hrb hg k₀ k₁) (W:S.family.ProfileFamily S.threshold)
    (hk₀:0<k₀) (hk:k₀ ≤ k₁) {p:ℕ→ℝ} (hp:∀n,W.start ≤ p n) (hpt:Tendsto p atTop atTop)
    (κ:ℕ→Icc k₀ k₁):
    let D:=annulusDomain r b hr hrb
    let Z:=fun n=>S.solution (p n) ((le_max_right _ _).trans (W.large.trans (hp n))) (κ n)
    Tendsto (fun n=>solutionEnergy (Z n)/minimumEnergy D (p n) ((κ n:ℝ)*p n)) atTop (𝓝 (k:ℝ)):=by
  intro D Z
  have hp0 n:0<p n:=(S.family.constants.2.2.2.1).trans_le ((le_max_left _ _).trans (W.large.trans (hp n)))
  have hqt:Tendsto (fun n=>(κ n:ℝ)*p n) atTop atTop:=tendsto_atTop_mono
    (fun n=>mul_le_mul_of_nonneg_right (κ n).property.1 (hp0 n).le) (hpt.const_mul_atTop hk₀)
  have he:=S.scaled_energy_path W hk₀ hk hp hpt κ
  have hmin:=minimumEnergy_scaled_tendsto D hg (annulus_preconnected hr) p _ hpt hqt
  have H:=he.div hmin atomMass_pos.ne'
  rw [mul_div_cancel_left₀ _ atomMass_pos.ne'] at H
  apply H.congr'
  apply Eventually.of_forall
  intro n
  have hq:0<(κ n:ℝ)*p n:=mul_pos (hk₀.trans_le (κ n).property.1) (hp0 n)
  have hP:0<P (p n) ((κ n:ℝ)*p n):=by unfold P;positivity [hp0 n]
  exact mul_div_mul_left _ _ hP.ne'

/-- Leading energy for the actual polygon solutions, with both error
tolerances and exponent thresholds uniform over the whole ratio interval. -/
theorem PolygonBranch.uniform_energy (S:PolygonBranch k hr hrb hg k₀ k₁)
    (hk₀:0<k₀) (hk:k₀ ≤ k₁):
    let D:=annulusDomain r b hr hrb
    ∀ε:ℝ,0<ε→∃T:ℝ,S.threshold ≤ T ∧ ∀p (hp:S.threshold ≤ p),T ≤ p→∀κ:Icc k₀ k₁,
      |P p ((κ:ℝ)*p)*solutionEnergy (S.solution p hp κ)-atomMass*(k:ℝ)|<ε ∧
      |solutionEnergy (S.solution p hp κ)/minimumEnergy D p ((κ:ℝ)*p)-(k:ℝ)|<ε:=by
  intro D ε hε
  have hh:=annulus_holder_geometry hr hrb (α:=(1/2:ℝ≥0)) (by norm_num)
  obtain ⟨W⟩:=S.family.profiles S.threshold hh (by norm_num) (by norm_num) hk₀ hk
  have hW:S.threshold ≤ W.start:=(le_max_right _ _).trans W.large
  by_contra! h
  have fail (n:ℕ):=h (max W.start (n:ℝ)) (hW.trans (le_max_left _ _))
  choose p hp hlarge κ he using fail
  have hpt:Tendsto p atTop atTop:=tendsto_atTop_mono
    (fun n=>(le_max_right _ _).trans (hlarge n)) tendsto_natCast_atTop_atTop
  have hstart n:W.start ≤ p n:=(le_max_left _ _).trans (hlarge n)
  have h₁:=Metric.tendsto_nhds.mp (S.scaled_energy_path W hk₀ hk hstart hpt κ) ε hε
  have h₂:=Metric.tendsto_nhds.mp (S.energy_ratio_path W hk₀ hk hstart hpt κ) ε hε
  obtain ⟨n,hn⟩:=(h₁.and h₂).exists
  have ha:=hn.1
  have hb:=hn.2
  rw [Real.dist_eq] at ha hb
  exact (he n ha).not_gt hb

theorem PolygonBranch.local_peaks (S:PolygonBranch k hr hrb hg k₀ k₁)
    (hk₀:0<k₀) (hk:k₀ ≤ k₁):
    ∃T C:ℝ,S.threshold ≤ T ∧ 0<C ∧ ∀p (hp:S.threshold ≤ p),T ≤ p→∀κ:Icc k₀ k₁,∀i:Fin k,
      let Z:=S.solution p hp κ
      ∃xU xV:E,CoreLocalPeak Z.u (polygon (S.radius p hp κ).val i) S.family.ρ xU ∧
        CoreLocalPeak Z.v (polygon (S.radius p hp κ).val i) S.family.ρ xV ∧
        |Z.u xU-Real.exp (1/(1+(κ:ℝ)))|+|Z.v xV-Real.exp ((κ:ℝ)/(1+(κ:ℝ)))| ≤ C*(1+Real.log p)/p:=by
  have hh:=annulus_holder_geometry hr hrb (α:=(1/2:ℝ≥0)) (by norm_num)
  obtain ⟨W⟩:=S.family.profiles S.threshold hh (by norm_num) (by norm_num) hk₀ hk
  obtain ⟨T,C,hT,hC,hpeaks⟩:=(W.peaks (S.profileCenter W)).height_rate
  refine ⟨T,C,(le_max_right _ _).trans (W.large.trans hT),hC,?_⟩
  intro p hp hpT κ i Z
  have H:=hpeaks p (hT.trans hpT) hpT κ i
  obtain ⟨_,hu,hv⟩:=S.profile_fields W (hT.trans hpT) κ
  simp only [hu,hv] at H
  simpa only [Z,PolygonBranch.profileCenter,PolygonBranch.center] using H

end PlanarArxiv.AnnularGreen
