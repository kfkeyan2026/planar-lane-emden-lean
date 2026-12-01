import PaperIdentificationExteriorSources
import PaperIdentificationRestrictedGreen

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

/-- Actual Green integrals of the sources outside all moving cores are
uniformly superexponentially small, including observations at the cores.
This uses the proved uniform L1 Green rows, not a pointwise kernel bound. -/
theorem EnergyAtoms.moving_exterior_green_decay {D:Domain}
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) {p q:ℕ→ℝ}
    {hp:∀n,0<p n} {hq:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    (A:EnergyAtoms D p q hp hq Z) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    {k₀ k₁:ℝ} (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (ξ:closure D.region→ℕ→Plane) (hξ:∀a∈A.points,Tendsto (ξ a) atTop (𝓝 (a:Plane)))
    {r:ℝ} (hr:0<r) :
    ∃C>0,∀M:ℝ,0≤M→∀ᶠn in atTop,∀x∈D.region,
      |∫z in D.region\⋃a∈A.points,ball (ξ a n) r,Perron.green D hg x z*((Z n).v z)^(p n)|+
      |∫z in D.region\⋃a∈A.points,ball (ξ a n) r,Perron.green D hg x z*((Z n).u z)^(q n)|≤
        C*Real.exp (-M*p n) := by
  obtain ⟨C,hC,hgreen⟩:=restricted_green_sup_estimate D hg
  refine ⟨2*C,by positivity,?_⟩
  intro M hM
  filter_upwards [A.moving_exterior_source_decay hpt hqt hk₀ hratio ξ hξ hr hM] with n hn x hx
  let S:=D.region\⋃a∈A.points,ball (ξ a n) r
  have hSm:MeasurableSet S:=D.isOpen.measurableSet.diff
    (isOpen_iUnion (fun a=>isOpen_iUnion (fun _=>isOpen_ball))).measurableSet
  have hSD:S⊆D.region:=sdiff_subset
  have hsource (z:Plane) (hz:z∈S):((Z n).v z)^(p n)+((Z n).u z)^(q n)≤Real.exp (-M*p n):=by
    apply hn z (subset_closure hz.1)
    intro a ha
    apply le_of_not_gt
    intro hlt
    exact hz.2 (mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,mem_ball.mpr hlt⟩⟩)
  have hmV:AEStronglyMeasurable (fun z=>((Z n).v z)^(p n)) (volume.restrict D.region):=
    (((Z n).continuous_v.rpow_const (fun _ _=>Or.inr (hp n).le)).mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet
  have hmU:AEStronglyMeasurable (fun z=>((Z n).u z)^(q n)) (volume.restrict D.region):=
    (((Z n).continuous_u.rpow_const (fun _ _=>Or.inr (hq n).le)).mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet
  have hV:=hgreen S hSm hSD _ hmV (Real.exp (-M*p n)) (Real.exp_pos _).le (fun z hz=>by
    have h0:0≤((Z n).v z)^(p n):=Real.rpow_nonneg ((Z n).positive_v z hz.1).le _
    rw [abs_of_nonneg h0]
    exact (le_add_of_nonneg_right (Real.rpow_nonneg ((Z n).positive_u z hz.1).le _)).trans (hsource z hz)) x hx
  have hU:=hgreen S hSm hSD _ hmU (Real.exp (-M*p n)) (Real.exp_pos _).le (fun z hz=>by
    have h0:0≤((Z n).u z)^(q n):=Real.rpow_nonneg ((Z n).positive_u z hz.1).le _
    rw [abs_of_nonneg h0]
    exact (le_add_of_nonneg_left (Real.rpow_nonneg ((Z n).positive_v z hz.1).le _)).trans (hsource z hz)) x hx
  nlinarith only [hV,hU]

end PlanarArxiv.Multicore
