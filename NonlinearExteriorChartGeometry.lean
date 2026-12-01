import LinearC4SmallSlopeChart
import LinearInteriorHigherExponent

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.NonlinearFixedPoint
open ProjectedLinear ProjectionBoundaryGeometry ProjectionBoundaryRegularity ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- A true oriented chart, localized in a prescribed physical neighborhood.
The chart data contain only domain geometry, not a solution or regularity
estimate. Interior points use a flat chart strictly above the half-plane edge. -/
structure ExteriorLocalChart (Ω:Set E) (x:E) (S:ℝ) where
  e:E ≃ₗᵢ[ℝ] E
  a:E
  τ:ℝ→ℝ
  hτ:ContDiff ℝ 4 τ
  hcτ:HasCompactSupport τ
  c:E
  hc:0 ≤ c 1
  R:ℝ
  hR:0 < R
  center_eq:orientedGraphChart e a (hτ.of_le (by norm_num)) c=x
  domain:∀y∈ball c R,orientedGraphChart e a (hτ.of_le (by norm_num)) y∈Ω ↔ y∈HP
  physical:∀y∈ball c R,orientedGraphChart e a (hτ.of_le (by norm_num)) y∈ball x (S/2)

namespace ExteriorLocalChart
variable {Ω:Set E} {x:E} {S:ℝ}

def chart (d:ExteriorLocalChart Ω x S):E ≃ₜ E:=
  orientedGraphChart d.e d.a (d.hτ.of_le (by norm_num))

def patch (d:ExteriorLocalChart Ω x S):Set E:=d.chart '' ball d.c (d.R/64)

theorem patch_open (d:ExteriorLocalChart Ω x S):IsOpen d.patch:=
  d.chart.isOpenMap _ isOpen_ball

theorem center_mem_patch (d:ExteriorLocalChart Ω x S):x∈d.patch:=
  ⟨d.c,mem_ball_self (by have :=d.hR; positivity),d.center_eq⟩

theorem patch_subset_physical (d:ExteriorLocalChart Ω x S):d.patch⊆ball x (S/2):=by
  rintro y ⟨z,hz,rfl⟩
  exact d.physical z (ball_subset_ball (by have :=d.hR; linarith : d.R/64 ≤ d.R) hz)

theorem chart_contDiff (d:ExteriorLocalChart Ω x S):
    ContDiff ℝ 2 d.chart ∧ ContDiff ℝ 2 d.chart.symm:=
  orientedGraphChart_contDiff d.e d.a (d.hτ.of_le (by norm_num))

theorem patch_closed_halfBall (d:ExteriorLocalChart Ω x S):
    closure Ω∩d.patch⊆d.chart '' (closedBall d.c (d.R/32)∩{z:E|0 ≤ z 1}):=by
  rintro y ⟨hy,z,hz,rfl⟩
  have hzR:z∈ball d.c d.R:=
    ball_subset_ball (by have :=d.hR; linarith : d.R/64 ≤ d.R) hz
  refine ⟨z,⟨ball_subset_closedBall (ball_subset_ball (by have :=d.hR; linarith : d.R/64 ≤ d.R/32) hz),?_⟩,rfl⟩
  exact (chart_closed_domain_iff d.chart d.hc d.hR d.domain hzR).mp hy

theorem physical_far_from_centers (d:ExteriorLocalChart Ω x S) (hS:0 < S)
    {N:ℕ} {ξ:Fin N→E} {r:ℝ} {y:E} (hy:y∈d.patch)
    (hfar:∀i,r ≤ ‖y-ξ i‖) :
    ∀z∈ball x S,∀i,r-2*S ≤ ‖z-ξ i‖:=by
  intro z hz i
  have hyx:dist y x<S/2:=d.patch_subset_physical hy
  have hzx:dist z x<S:=hz
  have hyz:dist y z<2*S:=by
    have hh:=dist_triangle y x z
    rw [dist_comm x z] at hh
    linarith
  have hh:=norm_add_le (y-z) (z-ξ i)
  have he:(y-z)+(z-ξ i)=y-ξ i:=by abel
  rw [he] at hh
  rw [dist_eq_norm] at hyz
  linarith [hfar i]

end ExteriorLocalChart

/-- Every actual closure point admits an oriented finite-C4 chart with
arbitrarily small physical support. This also constructs the interior charts. -/
theorem exterior_local_chart_exists {Ω:Set E} (hΩ:IsOpen Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {S:ℝ} (hS:0 < S) {x:E} (hx:x∈closure Ω):
    Nonempty (ExteriorLocalChart Ω x S):=by
  have hbase:∃(e:E ≃ₗᵢ[ℝ] E)(a:E)(τ:ℝ→ℝ)(hτ:ContDiff ℝ 4 τ),
      HasCompactSupport τ ∧ ∃c:E,0 ≤ c 1 ∧
      orientedGraphChart e a (hτ.of_le (by norm_num)) c=x ∧
      ∃R:ℝ,0 < R ∧ ∀y∈ball c R,orientedGraphChart e a (hτ.of_le (by norm_num)) y∈Ω ↔ y∈HP:=by
    by_cases hxΩ:x∈Ω
    · let c:E:=coordinatesToPlane (0,1)
      let e:=LinearIsometryEquiv.refl ℝ E
      let a:=x-c
      let T:=Rigid.chart e a
      have hTc:T c=x:=by change c+(x-c)=x; abel
      have hzero:ContDiff ℝ 4 (fun _:ℝ=>(0:ℝ)):=contDiff_const
      have hzc:HasCompactSupport (fun _:ℝ=>(0:ℝ)):=by simp [HasCompactSupport]
      have hTzero:orientedGraphChart e a (hzero.of_le (by norm_num))=T:=by
        apply Homeomorph.ext
        intro y
        change Rigid.chart e a (euclideanGraphLift (fun _=>0) y)=T y
        rw [euclideanGraphLift_zero]
        rfl
      have hHP:IsOpen HP:=isOpen_lt continuous_const (by fun_prop)
      have hcS:c∈T ⁻¹'Ω∩HP:=
        ⟨by change T c∈Ω; rwa [hTc],by norm_num [c,coordinatesToPlane]⟩
      obtain ⟨R,hR,hball⟩:=Metric.isOpen_iff.mp ((hΩ.preimage T.continuous).inter hHP) c hcS
      refine ⟨e,a,fun _=>0,hzero,hzc,c,by norm_num [c,coordinatesToPlane],?_,R,hR,?_⟩
      · rwa [hTzero]
      · rw [hTzero]
        intro y hy
        exact iff_of_true (hball hy).1 (hball hy).2
    · have hxF:x∈frontier Ω:=by simpa only [frontier,hΩ.interior_eq,Set.mem_sdiff] using And.intro hx hxΩ
      obtain ⟨e,τ,hτ,hcτ,_hs,_h0,_hd0,hcenter,R,hR,hdom⟩:=
        C4GraphBoundaryAt_small_slope_chart (hgraph x hxF) (show (0:ℝ)<1 by norm_num)
      exact ⟨e,x,τ,hτ,hcτ,0,by simp,hcenter,R,hR,hdom⟩
  obtain ⟨e,a,τ,hτ,hcτ,c,hc,hcenter,R,hR,hdom⟩:=hbase
  let T:=orientedGraphChart e a (hτ.of_le (by norm_num))
  have hn:∀ᶠy in 𝓝 c,T y∈ball x (S/2):=by
    have hTc:T c=x:=hcenter
    have hh: Tendsto T (𝓝 c) (𝓝 x):=by
      rw [←hTc]
      exact T.continuous.continuousAt.tendsto
    exact hh.eventually (ball_mem_nhds x (half_pos hS))
  obtain ⟨R₁,hR₁,hsmall⟩:=Metric.mem_nhds_iff.mp hn
  refine ⟨⟨e,a,τ,hτ,hcτ,c,hc,min R R₁,lt_min hR hR₁,hcenter,?_,?_⟩⟩
  · intro y hy
    exact hdom y (ball_subset_ball (min_le_left _ _) hy)
  · intro y hy
    exact hsmall (ball_subset_ball (min_le_right _ _) hy)

/-- A finite family of genuine oriented patches covers the original compact
closure, with a common prescribed physical support scale. -/
theorem exterior_finite_chart_atlas {Ω:Set E} (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {S:ℝ} (hS:0 < S):
    ∃J:Finset (closure Ω),∃A:(x:closure Ω)→ExteriorLocalChart Ω x S,
      closure Ω⊆⋃x∈J,(A x).patch:=by
  classical
  let A: (x:closure Ω)→ExteriorLocalChart Ω x S:=
    fun x=>Classical.choice (exterior_local_chart_exists hΩ hgraph hS x.property)
  have hcover:closure Ω⊆⋃x:closure Ω,(A x).patch:=by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,(A ⟨x,hx⟩).center_mem_patch⟩
  obtain ⟨J,hJ⟩:=hb.isCompact_closure.elim_finite_subcover (fun x=>(A x).patch)
    (fun x=>(A x).patch_open) hcover
  exact ⟨J,A,hJ⟩

end RadialPower.NonlinearFixedPoint
