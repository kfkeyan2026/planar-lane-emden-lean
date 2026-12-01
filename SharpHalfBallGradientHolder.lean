import SharpActualHalfPlaneMorrey
import LinearClosedC1HigherWitness
import LinearHigherWitnessNative
import ProjectionPoissonAETransfer
import ProjectionCoordinateOperatorBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology ContDiff BigOperators

namespace RadialPower.SharpSchauder
open ProjectedLinear ProjectionWeak ProjectionBoundaryRegularity
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => UpperHalfPlane

/-- The actual boundary derivative agrees almost everywhere with any
specified Sobolev gradient of the same local representative. -/
theorem halfBall_classical_gradient_ae {c : E} (hc : 0 ≤ c 1)
    {r : ℝ} (hr : 0 < r) {f u : E → ℝ}
    (hu : ContDiffOn ℝ 1 u (closedBall c r ∩ {x : E | 0 ≤ x 1}))
    (w : DeGiorgi.MemW1pWitness 2 f HP)
    (he : f =ᵐ[volume.restrict (ball c r ∩ HP)] u) (i : Fin 2) :
    (fun x => fderivWithin ℝ u (closedBall c r ∩ {x : E | 0 ≤ x 1}) x
      (EuclideanSpace.single i 1)) =ᵐ[volume.restrict (ball c r ∩ HP)]
      fun x => w.weakGrad x i := by
  obtain ⟨ho, _, hcl, hud⟩ := halfBall_geometry hc hr
  have hsub : ball c r ∩ HP ⊆ closedBall c r ∩ {x : E | 0 ≤ x 1} :=
    fun x hx => ⟨ball_subset_closedBall hx.1, (show 0 < x 1 from hx.2).le⟩
  let wr := w.restrict ho inter_subset_right
  let wu := witnessOfAE wr he
  have hu' : ContDiffOn ℝ 1 u (closure (ball c r ∩ HP)) := by
    simpa only [hcl] using hu
  have hud' : UniqueDiffOn ℝ (closure (ball c r ∩ HP)) := by
    simpa only [hcl] using hud
  let wc := SignedGreen.closedClassicalWitness ho
    (isBounded_ball.subset inter_subset_left) hud' hu'
  have hg := DeGiorgi.MemW1pWitness.ae_eq ho wu wc
  filter_upwards [hg, ae_restrict_mem ho.measurableSet] with x hx hxm
  rw [fderivWithin_of_mem_nhds (mem_of_superset (ho.mem_nhds hxm) hsub)]
  change w.weakGrad x = DeGiorgi.smoothGradField u x at hx
  rw [hx]
  rfl

/-- Genuine higher weak derivatives and Morrey give Holder bounds for the
actual first derivative on the closed half-ball. C1 regularity is used only
to identify the continuous representative, never as a Holder hypothesis. -/
theorem halfBall_classical_gradient_holder {p : ℝ} (hp : 2 < p)
    {c : E} (hc : 0 ≤ c 1) {r : ℝ} (hr : 0 < r) {f u : E → ℝ}
    (hu : ContDiffOn ℝ 1 u (closedBall c r ∩ {x : E | 0 ≤ x 1}))
    (w : DeGiorgi.MemW1pWitness 2 f HP)
    (hd : ∀ i : Fin 2, DeGiorgi.MemW1p (ENNReal.ofReal p) (fun x => w.weakGrad x i) HP)
    (he : f =ᵐ[volume.restrict (ball c r ∩ HP)] u) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
        ‖fderivWithin ℝ u (closedBall c r ∩ {x : E | 0 ≤ x 1}) x‖ ≤ C) ∧
      ∀ x ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
      ∀ y ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
        ‖fderivWithin ℝ u (closedBall c r ∩ {x : E | 0 ≤ x 1}) x -
          fderivWithin ℝ u (closedBall c r ∩ {x : E | 0 ≤ x 1}) y‖ ≤
          C * dist x y ^ (1 - 2 / p) := by
  obtain ⟨CH, CS, hCH, hCS, hb⟩ := halfPlane_actual_morrey_uniform hp hc hr
  have hud := (halfBall_geometry hc hr).2.2.2
  let wd (i : Fin 2) := (hd i).someWitness
  let T (i : Fin 2) : ℝ :=
    (eLpNorm (fun x => w.weakGrad x i) (ENNReal.ofReal p) (volume.restrict HP)).toReal +
    (eLpNorm (wd i).weakGrad (ENNReal.ofReal p) (volume.restrict HP)).toReal
  let N : ℝ := ∑ i : Fin 2, T i
  have hT (i : Fin 2) : 0 ≤ T i := by dsimp [T]; positivity
  have hN : 0 ≤ N := Finset.sum_nonneg (fun i _ => hT i)
  have hiN (i : Fin 2) : T i ≤ N := Finset.single_le_sum (fun j _ => hT j) (Finset.mem_univ i)
  have hg (i : Fin 2) := hb (wd i)
    ((hu.continuousOn_fderivWithin hud (by norm_num)).clm_apply continuousOn_const)
    (halfBall_classical_gradient_ae hc hr hu w he i)
  have hval (i : Fin 2) (x : E) (hx : x ∈ closedBall c r ∩ {x : E | 0 ≤ x 1}) :
      ‖fderivWithin ℝ u (closedBall c r ∩ {x : E | 0 ≤ x 1}) x
        (EuclideanSpace.single i 1)‖ ≤ CS * N :=
    ((hg i).2 x hx).trans (mul_le_mul_of_nonneg_left (hiN i) hCS)
  have hpair (i : Fin 2) (x : E) (hx : x ∈ closedBall c r ∩ {x : E | 0 ≤ x 1})
      (y : E) (hy : y ∈ closedBall c r ∩ {x : E | 0 ≤ x 1}) :
      ‖fderivWithin ℝ u (closedBall c r ∩ {x : E | 0 ≤ x 1}) x
          (EuclideanSpace.single i 1) -
        fderivWithin ℝ u (closedBall c r ∩ {x : E | 0 ≤ x 1}) y
          (EuclideanSpace.single i 1)‖ ≤ (CH * N) * dist x y ^ (1 - 2 / p) := by
    have hgn : (eLpNorm (wd i).weakGrad (ENNReal.ofReal p)
        (volume.restrict HP)).toReal ≤ N :=
      (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans (hiN i)
    calc
      _ ≤ CH * dist x y ^ (1 - 2 / p) *
          (eLpNorm (wd i).weakGrad (ENNReal.ofReal p) (volume.restrict HP)).toReal :=
        (hg i).1 x hx y hy
      _ ≤ CH * dist x y ^ (1 - 2 / p) * N :=
        mul_le_mul_of_nonneg_left hgn (by positivity)
      _ = _ := by ring
  let C := max (2 * (CH * N)) (2 * (CS * N))
  have hC : 0 ≤ C := le_trans (by positivity : 0 ≤ 2 * (CH * N)) (le_max_left _ _)
  refine ⟨C, hC, ?_, ?_⟩
  · intro x hx
    exact (plane_linear_norm_le_coordinate_bound _ (mul_nonneg hCS hN)
      (fun i => hval i x hx)).trans (le_max_right _ _)
  · intro x hx y hy
    have hn := plane_linear_norm_le_coordinate_bound
      (fderivWithin ℝ u (closedBall c r ∩ {x : E | 0 ≤ x 1}) x -
        fderivWithin ℝ u (closedBall c r ∩ {x : E | 0 ≤ x 1}) y)
      (show 0 ≤ (CH * N) * dist x y ^ (1 - 2 / p) by positivity)
      (fun i => hpair i x hx y hy)
    calc
      _ ≤ 2 * ((CH * N) * dist x y ^ (1 - 2 / p)) := hn
      _ = (2 * (CH * N)) * dist x y ^ (1 - 2 / p) := by ring
      _ ≤ C * dist x y ^ (1 - 2 / p) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- Native second-order Sobolev membership supplies the actual higher
gradient witnesses of the specified original first witness. -/
theorem halfBall_classical_gradient_holder_of_native {p : ℝ} (hp : 2 < p)
    {c : E} (hc : 0 ≤ c 1) {r : ℝ} (hr : 0 < r) {f u : E → ℝ}
    (hu : ContDiffOn ℝ 1 u (closedBall c r ∩ {x : E | 0 ≤ x 1}))
    (w : DeGiorgi.MemW1pWitness 2 f HP)
    (hW : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp 2 (ENNReal.ofReal p) f HP)
    (he : f =ᵐ[volume.restrict (ball c r ∩ HP)] u) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
        ‖fderivWithin ℝ u (closedBall c r ∩ {x : E | 0 ≤ x 1}) x‖ ≤ C) ∧
      ∀ x ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
      ∀ y ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
        ‖fderivWithin ℝ u (closedBall c r ∩ {x : E | 0 ≤ x 1}) x -
          fderivWithin ℝ u (closedBall c r ∩ {x : E | 0 ≤ x 1}) y‖ ≤
          C * dist x y ^ (1 - 2 / p) := by
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  exact halfBall_classical_gradient_holder hp hc hr hu w
    (fun i => memWkp_two_gradient_memW1p hp1 (by norm_num)
      (isOpen_lt continuous_const (by fun_prop)) hW w i) he

/-- The same estimate holds for the literal derivative within the closed
half-plane, rather than only the derivative within a bounded chart patch. -/
theorem halfPlane_classical_gradient_holder_of_native {p : ℝ} (hp : 2 < p)
    {c : E} (hc : 0 ≤ c 1) {r : ℝ} (hr : 0 < r) {f u : E → ℝ}
    (hu : ContDiffOn ℝ 1 u {x : E | 0 ≤ x 1})
    (w : DeGiorgi.MemW1pWitness 2 f HP)
    (hW : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp 2 (ENNReal.ofReal p) f HP)
    (he : f =ᵐ[volume.restrict (ball c r ∩ HP)] u) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
        ‖fderivWithin ℝ u {x : E | 0 ≤ x 1} x‖ ≤ C) ∧
      ∀ x ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
      ∀ y ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
        ‖fderivWithin ℝ u {x : E | 0 ≤ x 1} x -
          fderivWithin ℝ u {x : E | 0 ≤ x 1} y‖ ≤
          C * dist x y ^ (1 - 2 / p) := by
  obtain ⟨C, hC, hval, hpair⟩ := halfBall_classical_gradient_holder_of_native hp hc hr
    (hu.mono inter_subset_right) w hW he
  have heq (x : E) (hx : x ∈ closedBall c r ∩ {x : E | 0 ≤ x 1}) :
      fderivWithin ℝ u (closedBall c r ∩ {x : E | 0 ≤ x 1}) x =
        fderivWithin ℝ u {x : E | 0 ≤ x 1} x :=
    fderivWithin_subset inter_subset_right ((halfBall_geometry hc hr).2.2.2 x hx)
      ((hu x hx.2).differentiableWithinAt (by norm_num))
  refine ⟨C, hC, ?_, ?_⟩
  · intro x hx
    simpa only [heq x hx] using hval x hx
  · intro x hx y hy
    simpa only [heq x hx, heq y hy] using hpair x hx y hy

/-- Direct endpoint for the genuine higher-witness output of the localized
graph Poisson theorem. The specified first gradient is retained. -/
theorem halfPlane_classical_gradient_holder_of_second {p : ℝ} (hp : 2 < p)
    {c : E} (hc : 0 ≤ c 1) {r : ℝ} (hr : 0 < r) {f u : E → ℝ}
    (hu : ContDiffOn ℝ 1 u {x : E | 0 ≤ x 1})
    (w : DeGiorgi.MemW1pWitness 2 f HP)
    (hW : SecondWitnessAtExponent (ENNReal.ofReal p) w)
    (he : f =ᵐ[volume.restrict (ball c r ∩ HP)] u) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
        ‖fderivWithin ℝ u {x : E | 0 ≤ x 1} x‖ ≤ C) ∧
      ∀ x ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
      ∀ y ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
        ‖fderivWithin ℝ u {x : E | 0 ≤ x 1} x -
          fderivWithin ℝ u {x : E | 0 ≤ x 1} y‖ ≤
          C * dist x y ^ (1 - 2 / p) := by
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  exact halfPlane_classical_gradient_holder_of_native hp hc hr hu w
    (secondWitnessAtExponent_memWkp hp1
      (isOpen_lt continuous_const (by fun_prop)) w hW) he

end RadialPower.SharpSchauder
