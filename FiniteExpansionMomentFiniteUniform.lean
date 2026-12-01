import FiniteExpansionMomentJointDerivatives

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- Literal moments of the uniquely constructed finite power solution.
The zero totalization is used only outside the large-exponent domain. -/
def finiteMomentMap (ρ κ σ : ℝ) : (ℝ×ℝ)×(ℝ×ℝ) := by
  classical
  exact if hp : 1 < 1/ρ then if hq : 1 < κ/ρ then
    (globalPowerSolution (1/ρ) (κ/ρ) σ hp hq).momentTuple else 0 else 0

theorem finiteMomentMap_eq (ρ κ σ : ℝ) (hp : 1 < 1/ρ) (hq : 1 < κ/ρ) :
    finiteMomentMap ρ κ σ=(globalPowerSolution (1/ρ) (κ/ρ) σ hp hq).momentTuple := by
  simp only [finiteMomentMap,dif_pos hp,dif_pos hq]

theorem finiteMomentMap_matches_ratio_uniform
    (family : ∀ s, RadialShooting.Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧
      ∀ κ : ℝ, |κ-κ₀| ≤ b → ∀ ρ τ : ℝ, 0 < ρ → ρ ≤ δ → |τ| ≤ δ →
        1 < 1/ρ ∧ 1 < κ/ρ ∧
        (family s).ratioBranchMoments hs κ (Real.sqrt ρ,τ)=finiteMomentMap ρ κ (s+τ) := by
  obtain ⟨δ,b,hδ,hb,_hbκ,hmatch⟩ := ratioMoments_match_power_family_uniform family hs hκ₀
  let ε := min δ (min (1/2) (κ₀/4))
  refine ⟨ε,min b (κ₀/2),lt_min hδ (lt_min (by norm_num) (by positivity)),
    lt_min hb (half_pos hκ₀),?_⟩
  intro κ hk ρ τ hρ hρε hτ
  have hκlower : κ₀/2 ≤ κ := by
    have hh := (abs_le.mp (hk.trans (min_le_right _ _))).1
    linarith
  have hρδ : ρ ≤ δ := hρε.trans (min_le_left _ _)
  have hρ1 : ρ ≤ 1/2 := (hρε.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρκ : ρ ≤ κ₀/4 := (hρε.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hp : 1 < 1/ρ := (lt_div_iff₀ hρ).mpr (by linarith)
  have hq : 1 < κ/ρ := (lt_div_iff₀ hρ).mpr (by linarith)
  refine ⟨hp,hq,?_⟩
  rw [finiteMomentMap_eq ρ κ (s+τ) hp hq]
  exact hmatch κ (hk.trans (min_le_left _ _)) ρ τ hρ hρδ
    (hτ.trans (min_le_left _ _)) _

/-- Both the literal values and their actual central derivatives share
one positive rho range throughout a joint ratio/shift neighborhood. -/
theorem finiteMomentMap_joint_value_derivative
    (family : ∀ s, RadialShooting.Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : ℝ×ℝ in 𝓝 0, ∀ ρ ∈ Ioc 0 δ,
      (family s).centeredRatioMoments hs κ₀ ((Real.sqrt ρ,p.1),p.2)=
        finiteMomentMap ρ (κ₀+p.1) (s+p.2) ∧
      HasDerivAt (finiteMomentMap ρ (κ₀+p.1))
        (lastParameterPartial ((family s).centeredRatioMoments hs κ₀)
          ((Real.sqrt ρ,p.1),p.2)) (s+p.2) := by
  obtain ⟨δ,b,hδ,hb,hmatch⟩ := finiteMomentMap_matches_ratio_uniform family hs hκ₀
  obtain ⟨a,C,ha,_hC,hreg⟩ := local_finite_jet_uniform_bound
    ((family s).centeredRatioMoments_contDiffAt hs hκ₀ 1)
  refine ⟨min δ (a^2),lt_min hδ (sq_pos_of_pos ha),?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ×ℝ) (lt_min hb (lt_min ha hδ))] with p hp
  rw [Metric.mem_ball,dist_zero_right] at hp
  have hp1 : |p.1| ≤ b := by
    simpa only [Real.norm_eq_abs] using ((norm_fst_le p).trans hp.le).trans (min_le_left _ _)
  have hpa : ‖p‖ ≤ a := (hp.le.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hp2 : |p.2| < δ := by
    exact (show |p.2| ≤ ‖p‖ from norm_snd_le p).trans_lt
      ((hp.trans_le (min_le_right _ _)).trans_le (min_le_right _ _))
  intro ρ hρ
  have hρδ : ρ ≤ δ := hρ.2.trans (min_le_left _ _)
  have hk : |κ₀+p.1-κ₀| ≤ b := by simpa only [add_sub_cancel_left] using hp1
  have hvalue := (hmatch (κ₀+p.1) hk ρ p.2 hρ.1 hρδ hp2.le).2.2
  have hpoint : ‖((Real.sqrt ρ,p.1),p.2)‖ ≤ a := by
    rw [Prod.norm_def,Prod.norm_def]
    refine max_le (max_le ?_ ((norm_fst_le p).trans hpa)) ((norm_snd_le p).trans hpa)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_iff).mpr ⟨ha.le,hρ.2.trans (min_le_right _ _)⟩
  have hc : ContDiffAt ℝ 1 (fun τ => (family s).centeredRatioMoments hs κ₀ ((Real.sqrt ρ,p.1),τ)) p.2 :=
    (hreg _ hpoint).1.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hd := (hc.differentiableAt (by norm_num)).hasDerivAt
  have he : (fun τ => (family s).centeredRatioMoments hs κ₀ ((Real.sqrt ρ,p.1),τ))
      =ᶠ[𝓝 p.2] (fun τ => finiteMomentMap ρ (κ₀+p.1) (s+τ)) := by
    filter_upwards [((continuousAt_id.abs : ContinuousAt (fun τ : ℝ => |τ|) p.2).eventually
      (Iio_mem_nhds hp2))] with τ hτ
    exact (hmatch (κ₀+p.1) hk ρ τ hρ.1 hρδ hτ.le).2.2
  have hshift := hd.congr_of_eventuallyEq he.symm
  have hshift' : HasDerivAt (fun τ => finiteMomentMap ρ (κ₀+p.1) (s+τ))
      (lastParameterPartial ((family s).centeredRatioMoments hs κ₀)
        ((Real.sqrt ρ,p.1),p.2)) ((s+p.2)-s) := by
    convert! hshift using 1
    simp
  refine ⟨hvalue,?_⟩
  convert! hshift'.comp_sub_const (s+p.2) s using 1
  simp

end RadialPower

#print axioms RadialPower.finiteMomentMap_matches_ratio_uniform
#print axioms RadialPower.finiteMomentMap_joint_value_derivative
