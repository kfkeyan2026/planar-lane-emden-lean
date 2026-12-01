import NonlinearExteriorChartGeometry
import NonlinearNestedBallCutoffs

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

/-- All nested cutoffs for the actual energy, H2, and three-step H4 estimates.
The outer source cutoff is smooth in rigid physical coordinates, so no C4
chart is incorrectly treated as infinitely differentiable. -/
structure ExteriorChartCutoffs {Ω:Set E} {x:E} {S:ℝ} (d:ExteriorLocalChart Ω x S) where
  seq:ℕ→E→ℝ
  smooth:∀n,ContDiff ℝ (⊤:ℕ∞) (seq n)
  compact:∀n,HasCompactSupport (seq n)
  range:∀n y,seq n y∈Icc (0:ℝ) 1
  support:∀n,tsupport (seq n)⊆ball d.c (d.R/(2:ℝ)^n)
  one:∀n,EqOn (seq n) (fun _=>1) (closedBall d.c (d.R/(2:ℝ)^(n+1)))
  nested:∀n,EqOn (seq n) (fun _=>1) (tsupport (seq (n+1)))
  ζ:E→ℝ
  ζsmooth:ContDiff ℝ (⊤:ℕ∞) ζ
  ζcompact:HasCompactSupport ζ
  ζone:∀y∈tsupport (seq 0),ζ (euclideanGraphLift d.τ y)=1
  ζphysical:∀y∈tsupport ζ,Rigid.chart d.e d.a y∈ball x S

theorem exterior_chart_cutoffs_exists {Ω:Set E} {x:E} {S:ℝ}
    (d:ExteriorLocalChart Ω x S) (hS:0 < S):Nonempty (ExteriorChartCutoffs d):=by
  obtain ⟨η,hη,hcη,hηr,hηs,hηone,hηnest⟩:=exists_nested_smooth_ball_cutoffs d.c d.hR
  let β:ContDiffBump x:=⟨S/2,3*S/4,by positivity,by linarith⟩
  let ζ:E→ℝ:=β∘Rigid.chart d.e d.a
  have hζ:ContDiff ℝ (⊤:ℕ∞) ζ:=β.contDiff.comp (Rigid.chart_contDiff d.e d.a)
  have hcζ:HasCompactSupport ζ:=β.hasCompactSupport.comp_homeomorph (Rigid.chart d.e d.a)
  refine ⟨⟨η,hη,hcη,hηr,hηs,hηone,hηnest,ζ,hζ,hcζ,?_,?_⟩⟩
  · intro y hy
    have hyR:y∈ball d.c d.R:=by simpa only [pow_zero,div_one] using hηs 0 hy
    have hp:=d.physical y hyR
    change β (d.chart y)=1
    exact β.one_of_mem_closedBall (ball_subset_closedBall hp)
  · intro y hy
    have hp:=tsupport_comp_subset_preimage (β:E→ℝ) (Rigid.chart d.e d.a).continuous hy
    change Rigid.chart d.e d.a y∈tsupport (β:E→ℝ) at hp
    rw [β.tsupport_eq] at hp
    exact closedBall_subset_ball (by change 3*S/4 < S; linarith) hp

namespace ExteriorChartCutoffs
variable {Ω:Set E} {x:E} {S:ℝ} {d:ExteriorLocalChart Ω x S}

def domainAt (_F:ExteriorChartCutoffs d) (n:ℕ):Set E:=ball d.c (d.R/(2:ℝ)^n)∩HP

def ηb (F:ExteriorChartCutoffs d):E→ℝ:=F.seq 0
def ηg (F:ExteriorChartCutoffs d):E→ℝ:=F.seq 1
def η (F:ExteriorChartCutoffs d) (i:Fin 3):E→ℝ:=F.seq (i.val+2)
def Dg (F:ExteriorChartCutoffs d):Set E:=F.domainAt 1
def D (F:ExteriorChartCutoffs d) (i:Fin 3):Set E:=F.domainAt (i.val+2)

theorem domainAt_open (F:ExteriorChartCutoffs d) (n:ℕ):IsOpen (F.domainAt n):=
  isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))

theorem radius_le (n:ℕ):d.R/(2:ℝ)^n ≤ d.R:=
  div_le_self d.hR.le (one_le_pow₀ (by norm_num))

theorem domainAt_chart (F:ExteriorChartCutoffs d) (n:ℕ):F.domainAt n⊆d.chart ⁻¹'Ω:=by
  intro y hy
  exact (d.domain y (ball_subset_ball (radius_le n) hy.1)).mpr hy.2

theorem domainAt_halfPlane (F:ExteriorChartCutoffs d) (n:ℕ):F.domainAt n⊆HP:=inter_subset_right

theorem support_subset_domainAt (F:ExteriorChartCutoffs d) (n:ℕ):
    tsupport (F.seq n)∩HP⊆F.domainAt n:=fun _ h=>⟨F.support n h.1,h.2⟩

theorem one_on_next_domainAt (F:ExteriorChartCutoffs d) (n:ℕ):
    EqOn (F.seq n) (fun _=>1) (F.domainAt (n+1)):=
  fun _ h=>F.one n (ball_subset_closedBall h.1)

theorem support_chart_domain (F:ExteriorChartCutoffs d) (n:ℕ):
    ∀y∈tsupport (F.seq n),d.chart y∈Ω ↔ y∈HP:=by
  intro y hy
  exact d.domain y (ball_subset_ball (radius_le n) (F.support n hy))

theorem three_cutoff_geometry (F:ExteriorChartCutoffs d):
    (∀i,IsOpen (F.D i)) ∧ (∀i,F.D i⊆d.chart ⁻¹'Ω) ∧ (∀i,F.D i⊆HP) ∧
    (∀i,tsupport (F.η i)∩HP⊆F.D i) ∧
    EqOn (F.η 0) (fun _=>1) (F.D 1) ∧ EqOn (F.η 1) (fun _=>1) (F.D 2) ∧
    EqOn F.ηg (fun _=>1) (F.D 0) ∧
    EqOn (F.η 2) (fun _=>1) (ball d.c (d.R/32)∩HP) ∧
    (∀i,∀y∈tsupport (F.η i),d.chart y∈Ω ↔ y∈HP):=by
  refine ⟨fun i=>F.domainAt_open _,fun i=>F.domainAt_chart _,fun i=>F.domainAt_halfPlane _,
    fun i=>F.support_subset_domainAt _,F.one_on_next_domainAt 2,F.one_on_next_domainAt 3,
    F.one_on_next_domainAt 1,?_,fun i=>F.support_chart_domain _⟩
  intro y hy
  apply F.one 4
  norm_num
  exact ball_subset_closedBall hy.1

theorem energy_cutoff_geometry (F:ExteriorChartCutoffs d):
    IsOpen F.Dg ∧ F.Dg⊆d.chart ⁻¹'Ω ∧ F.Dg⊆HP ∧
    tsupport F.ηg∩HP⊆F.Dg ∧ EqOn F.ηb (fun _=>1) F.Dg ∧
    (∀y∈tsupport F.ηb,F.ζ (euclideanGraphLift d.τ y)=1) ∧
    (∀y∈tsupport F.ηg,d.chart y∈Ω ↔ y∈HP):=
  ⟨F.domainAt_open 1,F.domainAt_chart 1,F.domainAt_halfPlane 1,F.support_subset_domainAt 1,
    F.one_on_next_domainAt 0,F.ζone,F.support_chart_domain 1⟩

/-- A center-distance bound at one target point supplies the actual source
separation throughout the outer rigid-coordinate cutoff. -/
theorem outer_support_far (F:ExteriorChartCutoffs d) (hS:0 < S)
    {N:ℕ} {ξ:Fin N→E} {r:ℝ} {y:E} (hy:y∈d.patch) (hfar:∀i,r ≤ ‖y-ξ i‖):
    ∀z∈tsupport F.ζ,∀i,r-2*S ≤ ‖Rigid.chart d.e d.a z-ξ i‖:=by
  intro z hz
  exact d.physical_far_from_centers hS hy hfar _ (F.ζphysical z hz)

end ExteriorChartCutoffs

/-- The same actual finite chart atlas carries compatible nested cutoffs
for the energy, H2, source, and H4 stages, all chosen before PDE data. -/
theorem exterior_finite_nested_atlas {Ω:Set E} (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {S:ℝ} (hS:0 < S):
    ∃J:Finset (closure Ω),∃A:(x:closure Ω)→ExteriorLocalChart Ω x S,
      (closure Ω⊆⋃x∈J,(A x).patch) ∧ Nonempty ((x:closure Ω)→ExteriorChartCutoffs (A x)):=by
  classical
  obtain ⟨J,A,hA⟩:=exterior_finite_chart_atlas hΩ hb hgraph hS
  exact ⟨J,A,hA,⟨fun x=>Classical.choice (exterior_chart_cutoffs_exists (A x) hS)⟩⟩

end RadialPower.NonlinearFixedPoint
