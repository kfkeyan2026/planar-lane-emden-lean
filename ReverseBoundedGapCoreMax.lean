import ComponentComparison

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set Filter Metric
open scoped Topology

namespace PlanarPDE

theorem Solution.local_maximum_gap_le_uniform_difference {D : Domain} {p q : ℝ}
    (Z : Solution D p q) (A : Set Plane) (hA : A.Nonempty)
    (hsub : A ⊆ closure D.region) :
    |sSup (Z.u '' A)-sSup (Z.v '' A)| ≤
      uniformNorm D (fun x => Z.u x-Z.v x) := by
  have hu : BddAbove (Z.u '' A) :=
    (D.compact.image_of_continuousOn Z.continuous_u).bddAbove.mono
      (Set.image_mono hsub)
  have hv : BddAbove (Z.v '' A) :=
    (D.compact.image_of_continuousOn Z.continuous_v).bddAbove.mono
      (Set.image_mono hsub)
  have hpoint (x : Plane) (hx : x ∈ A) :
      |Z.u x - Z.v x| ≤ uniformNorm D (fun x => Z.u x - Z.v x) := by
    exact le_peak D (Z.continuous_u.sub Z.continuous_v).abs (hsub hx)
  have huv :
      sSup (Z.u '' A) ≤
        sSup (Z.v '' A) + uniformNorm D (fun x => Z.u x - Z.v x) := by
    apply csSup_le (hA.image Z.u)
    rintro y ⟨x, hx, rfl⟩
    have hvx : Z.v x ≤ sSup (Z.v '' A) :=
      le_csSup hv ⟨x, hx, rfl⟩
    have hdiff := (abs_le.mp (hpoint x hx)).2
    linarith
  have hvu :
      sSup (Z.v '' A) ≤
        sSup (Z.u '' A) + uniformNorm D (fun x => Z.u x - Z.v x) := by
    apply csSup_le (hA.image Z.v)
    rintro y ⟨x, hx, rfl⟩
    have hux : Z.u x ≤ sSup (Z.u '' A) :=
      le_csSup hu ⟨x, hx, rfl⟩
    have hdiff := (abs_le.mp (hpoint x hx)).1
    linarith
  apply abs_le.mpr
  constructor <;> linarith

theorem Solution.local_maximum_scaled_gap_bound {D : Domain} {p q lo hi M K : ℝ}
    (Z : Solution D p q) (hp : 0 < p) (hq : 0 < q)
    (hl : 0 < lo) (hhi : 0 < hi) (hr : q/p ∈ Icc lo hi)
    (hM : uniformNorm D Z.u + uniformNorm D Z.v ≤ M)
    (hgap : |q-p| ≤ K) (A : Set Plane) (hA : A.Nonempty)
    (hsub : A ⊆ closure D.region) :
    p * |sSup (Z.u '' A)-sSup (Z.v '' A)| ≤
      powerComparisonConstant (ratioFloor lo hi) M * K := by
  have hlocal :=
    Z.local_maximum_gap_le_uniform_difference A hA hsub
  have hcomparison :=
    Z.component_comparison_bounded_gap hp hq hl hhi hr hM hgap
  calc
    p * |sSup (Z.u '' A) - sSup (Z.v '' A)| ≤
        p * ((powerComparisonConstant (ratioFloor lo hi) M * K) * (1 / p)) :=
      mul_le_mul_of_nonneg_left (hlocal.trans hcomparison) (le_of_lt hp)
    _ = powerComparisonConstant (ratioFloor lo hi) M * K := by
      field_simp [ne_of_gt hp]

end PlanarPDE
