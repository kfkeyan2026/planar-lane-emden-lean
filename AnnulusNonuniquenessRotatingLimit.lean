import AnnulusNonuniquenessProbability
import CommonConcentrationDiracTails

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PlanarPDE.AnnulusNonuniqueness
open NormalizedBoundary CommonConcentration

/-- Moving isometries preserve the Dirac concentration point when their
images of that point converge back to it. No compactness of X is needed. -/
theorem moving_isometry_probability_tendsto {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ℕ→ProbabilityMeasure X)
    (a : X) (hμ : Tendsto μ atTop (𝓝 (diracProba a)))
    (T : ℕ→X→X) (hT : ∀n,Isometry (T n))
    (ha : Tendsto (fun n=>T n a) atTop (𝓝 a)) :
    Tendsto (fun n=>(μ n).map (hT n).continuous.measurable.aemeasurable)
      atTop (𝓝 (diracProba a)) := by
  apply probability_tendsto_dirac_of_real_compl_ball
  intro r hr
  have hhalf : 0<r/2 := by positivity
  have hcenter : ∀ᶠn in atTop,dist (T n a) a<r/2 :=
    ha.eventually (Metric.ball_mem_nhds a hhalf)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (probability_real_compl_ball_tendsto_zero hμ hhalf)
    (Eventually.of_forall fun _=>measureReal_nonneg) _
  filter_upwards [hcenter] with n hn
  have hsub : T n ⁻¹' (ball a r)ᶜ ⊆ (ball a (r/2))ᶜ := by
    intro x hx hxb
    have hdist := (dist_triangle (T n x) (T n a) a).trans_lt
      (add_lt_add (by simpa only [mem_ball,(hT n).dist_eq] using hxb) hn)
    exact hx (show T n x∈ball a r from by
      change dist (T n x) a<r
      linarith)
  change ((μ n : Measure X).map (T n)).real (ball a r)ᶜ≤(μ n : Measure X).real (ball a (r/2))ᶜ
  rw [measureReal_def,Measure.map_apply (hT n).continuous.measurable measurableSet_ball.compl]
  exact measureReal_mono hsub

theorem planeRotation_symm_value (θ : ℝ) (x : Plane) :
    (planeRotation θ).symm x=planeRotation (-θ) x := by
  apply (planeRotation θ).injective
  rw [LinearIsometryEquiv.apply_symm_apply,←planeRotation_add,add_neg_cancel,planeRotation_zero]

theorem rotating_probability_tendsto (D : Domain)
    (hrot : ∀θ x,x∈D.region ↔ planeRotation θ x∈D.region)
    (θ : ℕ→ℝ) (hθ : Tendsto θ atTop (𝓝 0))
    (μ : ℕ→ProbabilityMeasure (closure D.region)) (a : closure D.region)
    (hμ : Tendsto μ atTop (𝓝 (diracProba a))) :
    Tendsto (fun n=>(μ n).map (closureSymmetry (planeRotation (θ n)) (hrot (θ n))).symm.continuous.measurable.aemeasurable)
      atTop (𝓝 (diracProba a)) := by
  let T := fun n=>(closureSymmetry (planeRotation (θ n)) (hrot (θ n))).symm
  have hT (n : ℕ) : Isometry (T n) := by
    apply Isometry.of_dist_eq
    intro x y
    change dist ((planeRotation (θ n)).symm (x:Plane)) ((planeRotation (θ n)).symm (y:Plane))=
      dist (x:Plane) (y:Plane)
    exact (planeRotation (θ n)).symm.isometry.dist_eq _ _
  have ha : Tendsto (fun n=>T n a) atTop (𝓝 a) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun n=>(planeRotation (θ n)).symm (a:Plane)) atTop (𝓝 (a:Plane))
    simp_rw [planeRotation_symm_value]
    have hneg : Tendsto (fun n=>-θ n) atTop (𝓝 0) := by simpa only [neg_zero] using hθ.neg
    have ht := (planeRotation_joint_continuous.tendsto (0,(a:Plane))).comp
      (hneg.prodMk_nhds (tendsto_const_nhds (x:=(a:Plane))))
    simpa only [neg_zero,Function.comp_def,planeRotation_zero] using ht
  exact moving_isometry_probability_tendsto μ a hμ (fun n x=>T n x) hT ha

theorem rotating_power_probability_tendsto (D : Domain)
    (hrot : ∀θ x,x∈D.region ↔ planeRotation θ x∈D.region)
    (θ : ℕ→ℝ) (hθ : Tendsto θ atTop (𝓝 0))
    (w : ℕ→Plane→ℝ) (hw : ∀n,ContinuousOn (w n) (closure D.region))
    (hpos : ∀n,∀x∈D.region,0<w n x) (b : ℕ→ℝ) (hb : ∀n,0<b n)
    (a : closure D.region)
    (hμ : Tendsto (fun n=>domainPowerClosureProbability D (w n) (hw n) (hpos n) (b n) (hb n))
      atTop (𝓝 (diracProba a))) :
    Tendsto (fun n=>domainPowerClosureProbability D (fun x=>w n (planeRotation (θ n) x))
      ((hw n).comp (planeRotation (θ n)).continuous.continuousOn
        (symmetry_closure_maps (planeRotation (θ n)) (hrot (θ n))))
      (fun x hx=>hpos n _ ((hrot (θ n) x).mp hx)) (b n) (hb n))
      atTop (𝓝 (diracProba a)) := by
  have ht := rotating_probability_tendsto D hrot θ hθ _ a hμ
  apply ht.congr'
  apply Eventually.of_forall
  intro n
  exact (domain_power_probability_pullback (planeRotation (θ n)) (hrot (θ n))
    (hw n) (hpos n) (hb n)).symm

end PlanarPDE.AnnulusNonuniqueness
