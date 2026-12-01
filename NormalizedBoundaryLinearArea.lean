import NormalizedBoundaryRigidTube
import NormalizedBoundaryLayerMeasure

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
namespace PlanarPDE.NormalizedBoundary
open RadialPower.ProjectionBoundaryGeometry

/-- The actual C2 graph geometry and compact frontier prove the linear
boundary-strip area bound. The constant precedes every strip width. -/
theorem domain_boundary_layer_linear_area (D : Domain)
    (hg : ∀x∈frontier D.region, C2GraphBoundaryAt D.region x) :
    ∃ C : ℝ, 0 < C ∧ ∀{t : ℝ}, 0 < t → t ≤ 1 →
      volume (interiorBoundaryLayer D.region t) ≤ ENNReal.ofReal (C*t) ∧
      volume.real (interiorBoundaryLayer D.region t) ≤ C*t := by
  classical
  choose e a χ L c r U hr hχ hU hxU hlocal using
    (fun x : frontier D.region => (hg x x.2).local_lipschitz_arc D.isOpen)
  have hK : IsCompact (frontier D.region) :=
    D.compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨F,hcover⟩ := hK.elim_finite_subcover U hU (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩)
  let k : frontier D.region → ℝ := fun j => 2*((L j:ℝ)+1)*((c j+r j)-(c j-r j)+2)
  have hk : ∀j,0 ≤ k j := by
    intro j
    dsimp [k]
    have : 0 ≤ (c j+r j)-(c j-r j)+2 := by linarith [hr j]
    positivity
  let C : ℝ := 1+∑j∈F,k j
  have hC : 0 < C := by
    dsimp [C]
    have hs : 0 ≤ ∑j∈F,k j := Finset.sum_nonneg (fun j _ => hk j)
    linarith
  refine ⟨C,hC,?_⟩
  intro t ht ht1
  let S : frontier D.region → Set Plane := fun j =>
    rigidArcTube (e j) (a j) (χ j) (c j-r j) (c j+r j) t
  have hsub : interiorBoundaryLayer D.region t ⊆ ⋃j∈F,S j := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := (infDist_lt_iff (domain_frontier_nonempty D)).mp hx.2
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover hy)
    obtain ⟨hjF,hyU⟩ := mem_iUnion.mp hj
    obtain ⟨s,hs,heq⟩ := hlocal j y ⟨hy,hyU⟩
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hjF,⟨s,hs,by rwa [←heq]⟩⟩⟩
  have hb : ∀j∈F,volume (S j) ≤ ENNReal.ofReal (k j*t) := by
    intro j _
    exact rigid_arc_tube_volume (e j) (a j) (hχ j) (by linarith [hr j]) ht ht1
  have hmain : volume (interiorBoundaryLayer D.region t) ≤ ENNReal.ofReal (C*t) := by
    calc
      volume (interiorBoundaryLayer D.region t) ≤ volume (⋃j∈F,S j) := measure_mono hsub
      _ ≤ ∑j∈F,volume (S j) := measure_biUnion_finset_le F S
      _ ≤ ∑j∈F,ENNReal.ofReal (k j*t) := Finset.sum_le_sum hb
      _ = ENNReal.ofReal ((∑j∈F,k j)*t) := by
        rw [←ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hk j) ht.le),Finset.sum_mul]
      _ ≤ ENNReal.ofReal (C*t) := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) ht.le)
  refine ⟨hmain,?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmain).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hC.le ht.le))

end PlanarPDE.NormalizedBoundary
