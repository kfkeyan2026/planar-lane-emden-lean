import PlaneLogBarrier
import Mathlib.Analysis.Calculus.Deriv.Slope
import PaperC2ClosedRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology
namespace PlanarArxiv.BoundaryFlux
local notation "E" => PlanarPDE.Plane

/-- Quantitative logarithmic comparison on a genuine interior annulus.
Only interior C2 and continuity on its closure are required. -/
theorem local_log_annulus_comparison {Ω : Set E} {w : E→ℝ}
    (hc : ContinuousOn w (closure Ω))
    (hw : ∀x∈Ω,ContDiffAt ℝ 2 w x)
    (hn : ∀x∈closure Ω,0 ≤ w x)
    (hlap : ∀x∈Ω,Laplacian.laplacian w x ≤ 0)
    {a : E} {r m : ℝ} (hr : 0<r) (hball : ball a r⊆Ω)
    (hinner : ∀x∈closedBall a (r/2),m ≤ w x) :
    ∀x,r/2<‖x-a‖ → ‖x-a‖<r →
      (m/Real.log 2)*(Real.log r-Real.log ‖x-a‖) ≤ w x := by
  let A : Set E := {x | r/2<‖x-a‖ ∧ ‖x-a‖<r}
  have hnorm : Continuous (fun x:E=>‖x-a‖) := (continuous_id.sub continuous_const).norm
  have hA : IsOpen A := (isOpen_lt continuous_const hnorm).inter (isOpen_lt hnorm continuous_const)
  have hAD : A⊆Ω := fun x hx=>hball (by simpa only [mem_ball,dist_eq_norm] using hx.2)
  have hclD : closure A⊆closure Ω := closure_mono hAD
  have hcl : closure A⊆{x:E | r/2 ≤ ‖x-a‖ ∧ ‖x-a‖ ≤ r} :=
    closure_minimal (fun _ hx=>⟨hx.1.le,hx.2.le⟩)
      ((isClosed_le continuous_const hnorm).inter (isClosed_le hnorm continuous_const))
  have hcompact : IsCompact (closure A) :=
    (isCompact_closedBall a r).of_isClosed_subset isClosed_closure (by
      intro x hx
      simpa only [mem_closedBall,dist_eq_norm] using (hcl hx).2)
  have hne (x:E) (hx:x∈closure A) : x≠a := by
    intro he
    have hh := (hcl hx).1
    simp only [he,sub_self,norm_zero] at hh
    linarith
  let B := PlaneLiouville.logBarrier a 0 (-(m/Real.log 2)) r
  have hB (x:E) : B x=(m/Real.log 2)*(Real.log r-Real.log ‖x-a‖) := by
    dsimp [B,PlaneLiouville.logBarrier]
    ring
  have hbc : ContinuousOn B (closure A) := fun x hx=>
    (PlaneLiouville.logBarrier_C2 (hne x hx) 0 (-(m/Real.log 2)) r).continuousAt.continuousWithinAt
  have hcompare := DifferentialGeometry.Analysis.le_of_laplacian_nonneg_of_le_frontier
    (f:=fun x=>B x-w x) (s:=A) (C:=0) hcompact
    (hbc.sub (hc.mono hclD)).upperSemicontinuousOn
    (fun x hx=>(PlaneLiouville.logBarrier_C2 (hne x (interior_subset.trans subset_closure hx))
      0 (-(m/Real.log 2)) r).sub (hw x (hAD (interior_subset hx))))
    (by
      intro x hx
      have hxa : x∈A := interior_subset hx
      have hb := PlaneLiouville.logBarrier_C2 (hne x (subset_closure hxa)) 0 (-(m/Real.log 2)) r
      change 0 ≤ Laplacian.laplacian (B-w) x
      rw [hb.laplacian_sub (hw x (hAD hxa))]
      have hz : Laplacian.laplacian B x=0 :=
        PlaneLiouville.laplacian_logBarrier (hne x (subset_closure hxa)) 0 (-(m/Real.log 2)) r
      rw [hz]
      linarith [hlap x (hAD hxa)])
    (by
      intro x hx
      have hb := hcl hx.1
      have hnot : x∉A := by simpa only [hA.interior_eq] using hx.2
      have hedges : ‖x-a‖=r/2 ∨ ‖x-a‖=r := by
        by_cases hh : r/2<‖x-a‖
        · exact Or.inr (le_antisymm hb.2 (le_of_not_gt (fun h=>hnot ⟨hh,h⟩)))
        · exact Or.inl (le_antisymm (le_of_not_gt hh) hb.1)
      rw [hB]
      rcases hedges with hi | ho
      · have hxmin : m ≤ w x := hinner x (by simp only [mem_closedBall,dist_eq_norm,hi,le_refl])
        have heq : Real.log (r/2)=Real.log r-Real.log 2 := Real.log_div hr.ne' (by norm_num)
        rw [hi,heq]
        have hh : (m/Real.log 2)*(Real.log r-(Real.log r-Real.log 2))=m := by
          field_simp
          ring
        rw [hh]
        linarith
      · rw [ho,sub_self,mul_zero]
        linarith [hn x (hclD hx.1)])
  intro x hi ho
  have hh := hcompare x (subset_closure ⟨hi,ho⟩)
  rw [hB] at hh
  linarith

end PlanarArxiv.BoundaryFlux
