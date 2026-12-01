import FiniteExpansionProfileJets
import Mathlib.Analysis.Calculus.ContDiff.Comp

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace RadialShooting.ComplexPotentialData

theorem squaredSource_composed_directionalJet_continuousOn
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (d : ComplexPotentialData) (N : ℕ)
    {γ : H → SquaredProfileParameter} {x : H}
    (hγ : ContDiffAt ℝ N γ x) (hp : (N : ℝ) * (γ x).1 ^ 2 < 1)
    (v : Fin N → H) :
    ContinuousOn (fun r => iteratedFDeriv ℝ N
      (fun y => d.squaredSource (γ y) r) x v) (Ici 0) := by
  have horder (k : ℕ) (hk : k ≤ N) :
      (k : ℝ) * (γ x).1 ^ 2 < 1 :=
    lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hk) (sq_nonneg (γ x).1)) hp
  have hexpand (r : ℝ) :
      iteratedFDeriv ℝ N (fun y => d.squaredSource (γ y) r) x v =
        ∑ c : OrderedFinpartition N,
          iteratedFDeriv ℝ c.length (fun q => d.squaredSource q r) (γ x)
            (fun j => iteratedFDeriv ℝ (c.partSize j) γ x
              (fun k => v (c.emb j k))) := by
    have hh := iteratedFDeriv_comp
      (d.squaredSource_parameter_contDiffAt N r hp) hγ
      (i := N) le_rfl
    have he := congrArg
      (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin N => H) ℝ => A v) hh
    simpa [FormalMultilinearSeries.taylorComp, ftaylorSeries,
      OrderedFinpartition.applyOrderedFinpartition_apply, Function.comp_def] using he
  have hsum :
      ContinuousOn
        (fun r => ∑ c : OrderedFinpartition N,
          iteratedFDeriv ℝ c.length (fun q => d.squaredSource q r) (γ x)
            (fun j => iteratedFDeriv ℝ (c.partSize j) γ x
              (fun k => v (c.emb j k)))) (Ici 0) := by
    apply continuousOn_finsetSum
    intro c _
    exact d.squaredSource_directionalJet_continuousOn c.length
      (horder c.length c.length_le)
      (fun j => iteratedFDeriv ℝ (c.partSize j) γ x
        (fun k => v (c.emb j k)))
  apply hsum.congr
  intro r _
  exact hexpand r

end RadialShooting.ComplexPotentialData

#print axioms RadialShooting.ComplexPotentialData.squaredSource_composed_directionalJet_continuousOn
