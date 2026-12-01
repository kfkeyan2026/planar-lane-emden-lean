import PaperKSUniformSources
import NormalizedBoundaryActualComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace EuclideanGeometry PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.EnergyGrowth
open scoped Topology
namespace PlanarArxiv.KS
local notation "Plane" => PlanarPDE.Plane

/- The next two proofs retain the open target ball from the R56 comparison
construction. The original wrappers only exposed its positive measure. -/
private theorem open_target_comparison
    {ι : Type*} (u v : ι → Plane → ℝ)
    (c : Plane) {R : ℝ} (hR : R ≠ 0) {Ω A E : Set Plane}
    (hA : IsOpen A) (hE : IsOpen E) (hzero : (0 : Plane) ∉ A)
    (hmap : MapsTo (centeredKelvinBackward c R) A Ω)
    (hback : MapsTo (centeredKelvinForward c R) Ω A)
    {e x₀ : Plane} {s₀ a b : ℝ} (hx₀zero : x₀ ≠ 0)
    (he : ‖e‖ = 1) (heE : e ∈ E) (hx₀ : ⟪e,x₀⟫_ℝ < s₀)
    (hs₀ : s₀ ∈ Ioo a b) (hy₀ : planeReflection e s₀ x₀ ∈ A)
    (hcompare : ∀ t : ι, ∀ d ∈ E, ‖d‖ = 1 → ∀ s ∈ Icc a b,
      ∀ x ∈ reflectionCap A d s,
        u t (centeredKelvinBackward c R x) ≤ u t (centeredKelvinBackward c R (planeReflection d s x)) ∧
        v t (centeredKelvinBackward c R x) ≤ v t (centeredKelvinBackward c R (planeReflection d s x))) :
    ∃ U I : Set Plane, IsOpen U ∧ centeredKelvinBackward c R x₀ ∈ U ∧
      MeasurableSet I ∧ IsOpen I ∧ I.Nonempty ∧ I ⊆ Ω ∧ 0 < volume.real I ∧
      ∀ t : ι, ∀ z ∈ Ω ∩ U, ∀ y ∈ I, u t z ≤ u t y ∧ v t z ≤ v t y := by
  obtain ⟨r,η,hr,hη,hball,hcmp⟩ := reflection_cone_family_target_ball
    (fun t x => u t (centeredKelvinBackward c R x))
    (fun t x => v t (centeredKelvinBackward c R x))
    hA hE he heE hx₀ hs₀ hy₀ hcompare
  have hyne : planeReflection e s₀ x₀ ≠ 0 := fun hh => hzero (hh ▸ hy₀)
  obtain ⟨r',η',hr',hη',hsub,hphysical⟩ := kelvin_comparison_ball_transfer u v c hR
    hmap hback hx₀zero hyne hr hη hball hcmp
  refine ⟨ball (centeredKelvinBackward c R x₀) r',
    ball (centeredKelvinBackward c R (planeReflection e s₀ x₀)) η',
    isOpen_ball,mem_ball_self hr',isOpen_ball.measurableSet,isOpen_ball,nonempty_ball.mpr hη',hsub,?_,hphysical⟩
  exact ENNReal.toReal_pos
    ((isOpen_ball.measure_pos volume (nonempty_ball.mpr hη')).ne')
    isBounded_ball.measure_lt_top.ne

private theorem local_open_pair_comparison (D : Domain) {x : Plane}
    (hx : x ∈ frontier D.region) (hg : C2GraphBoundaryAt D.region x) :
    ∃ U I : Set Plane, IsOpen U ∧ x ∈ U ∧ MeasurableSet I ∧ IsOpen I ∧ I.Nonempty ∧ I ⊆ D.region ∧
      0 < volume.real I ∧ ∀ p q : ℝ, 2 ≤ p → 2 ≤ q → ∀ S : Solution D p q,
        ∀ z ∈ D.region ∩ U, ∀ y ∈ I, S.u z ≤ S.u y ∧ S.v z ≤ S.v y := by
  obtain ⟨B,δ,ε,hδ,_,hε,hinterval,htravel,hpoint⟩ :=
    actual_centered_reflection_travel D.isOpen D.compact hx.1 hg
  let A := centeredKelvinDomain D.region B.center B.radius
  let e := (-B.radius⁻¹) • (x-B.center)
  let E := ball e ε
  let ι := Σ p : ℝ, Σ q : ℝ, {S : Solution D p q // 2 ≤ p ∧ 2 ≤ q}
  let u : ι → Plane → ℝ := fun t => t.2.2.val.u
  let v : ι → Plane → ℝ := fun t => t.2.2.val.v
  obtain ⟨hmap,hclosure,hfrontier⟩ := B.backward_maps
  have hback : MapsTo (centeredKelvinForward B.center B.radius) D.region A :=
    fun _ hy => mem_image_of_mem _ hy
  have hzero : (0 : Plane) ∉ A := fun hy => B.zero_outside (subset_closure hy)
  have hxzero : x-B.center ≠ 0 := by
    apply norm_pos_iff.mp
    rw [B.contact_radius]
    exact B.radius_pos
  have hxlevel : ⟪e,x-B.center⟫_ℝ < -B.radius+δ/2 := by
    rw [B.direction_contact]
    linarith
  have hslevel : -B.radius+δ/2 ∈ Ioo (-B.radius) (-B.radius+δ) := by
    constructor <;> linarith
  have hcmp : ∀ t : ι, ∀ d ∈ E, ‖d‖ = 1 → ∀ s ∈ Icc (-B.radius) (-B.radius+δ),
      ∀ y ∈ reflectionCap A d s,
        u t (centeredKelvinBackward B.center B.radius y) ≤
          u t (centeredKelvinBackward B.center B.radius (planeReflection d s y)) ∧
        v t (centeredKelvinBackward B.center B.radius y) ≤
          v t (centeredKelvinBackward B.center B.radius (planeReflection d s y)) := by
    intro t d hd hdn s hs y hy
    have hgeom := htravel d hdn hd
    exact Solution.centered_kelvin_full_travel t.2.2.val
      (lt_of_lt_of_le (by norm_num) t.2.2.property.1)
      (lt_of_lt_of_le (by norm_num) t.2.2.property.2)
      B.center B.radius_pos B.open_domain
      (B.compact_closure.isBounded.subset subset_closure) B.zero_outside
      hmap hclosure hfrontier hdn hinterval.1.le hinterval.2 hgeom.1 hgeom.2
      s hs y (subset_closure hy)
  have hphysicalbase : centeredKelvinBackward B.center B.radius (x-B.center) = x := by
    have hi : inversion 0 B.radius (x-B.center) = x-B.center := by
      simpa only [dist_zero_right,B.contact_radius] using
        inversion_dist_center (0 : Plane) (x-B.center)
    change B.center + inversion 0 B.radius (x-B.center) = x
    rw [hi]
    abel
  obtain ⟨U,I,hU,hxU,hI,hIo,hIne,hID,hIpos,hcompare⟩ :=
    open_target_comparison u v B.center B.radius_pos.ne'
      B.open_domain isOpen_ball hzero hmap hback hxzero B.direction_unit
      (mem_ball_self hε) hxlevel hslevel hpoint hcmp
  refine ⟨U,I,hU,hphysicalbase ▸ hxU,hI,hIo,hIne,hID,hIpos,?_⟩
  intro p q hp hq S z hz y hy
  exact hcompare ⟨p,q,S,⟨hp,hq⟩⟩ z hz y hy


private theorem no_peak_on_open_comparison (D : Domain) {p q : ℝ}
    (Z : Solution D p q) {z : Plane} (_hz : z∈D.region)
    {I : Set Plane} (hI : IsOpen I) (hne : I.Nonempty) (hID : I⊆D.region)
    (hcomp : ∀ y∈I,Z.u z≤Z.u y) : Z.u z≠peak D Z.u := by
  intro he
  obtain ⟨x,hx⟩ := hne
  have heq : Z.u =ᶠ[𝓝 x] (fun _ => peak D Z.u) := by
    filter_upwards [hI.mem_nhds hx] with y hy
    exact le_antisymm (le_peak D Z.continuous_u (subset_closure (hID hy)))
      (he ▸ hcomp y hy)
  have hΔ : Laplacian.laplacian Z.u x=0 := by
    simpa only [laplacian_const, Pi.zero_apply] using (laplacian_congr_nhds heq).eq_of_nhds
  have hE := Z.equation_u x (hID hx)
  rw [hΔ,neg_zero] at hE
  exact (ne_of_gt (Real.rpow_pos_of_pos (Z.positive_v x (hID hx)) p)) hE.symm

/-- Every maximum point of either component lies in one compact subset
of the interior chosen before the exponents and the solution. -/
theorem actual_peaks_in_fixed_compact (D : Domain)
    (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x) :
    ∃ K : Set Plane, IsCompact K ∧ K⊆D.region ∧
      ∀ p q : ℝ,2≤p →2≤q →∀Z : Solution D p q,∀x∈closure D.region,
        (Z.u x=peak D Z.u ∨ Z.v x=peak D Z.v) →x∈K := by
  classical
  choose U I hU hxU hIm hIo hIne hID hIpos hcomp using
    (fun x : frontier D.region => local_open_pair_comparison D x.property (hg x x.property))
  let V : Set Plane := ⋃ x : frontier D.region,U x
  have hVo : IsOpen V := isOpen_iUnion hU
  have hfront : frontier D.region⊆V := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩
  let K := closure D.region \ V
  have hK : IsCompact K := D.compact.diff hVo
  have hKD : K⊆D.region := by
    intro x hx
    by_contra hn
    have hf : x∈frontier D.region := ⟨hx.1,by simpa only [D.isOpen.interior_eq] using hn⟩
    exact hx.2 (hfront hf)
  refine ⟨K,hK,hKD,?_⟩
  intro p q hp hq Z x hx hmax
  refine ⟨hx,?_⟩
  intro hv
  obtain ⟨b,hb⟩ := mem_iUnion.mp hv
  have hxD : x∈D.region := by
    by_contra hn
    have hf : x∈frontier D.region := ⟨hx,by simpa only [D.isOpen.interior_eq] using hn⟩
    rcases hmax with h | h
    · rw [Z.boundary_u x hf] at h
      exact (ne_of_gt (peak_pos D Z.continuous_u Z.positive_u)) h.symm
    · rw [Z.boundary_v x hf] at h
      exact (ne_of_gt (peak_pos D Z.continuous_v Z.positive_v)) h.symm
  have hc := hcomp b p q hp hq Z x ⟨hxD,hb⟩
  rcases hmax with h | h
  · exact no_peak_on_open_comparison D Z hxD (hIo b) (hIne b) (hID b)
      (fun y hy => (hc y hy).1) h
  · exact no_peak_on_open_comparison D Z.exchange hxD (hIo b) (hIne b) (hID b)
      (fun y hy => (hc y hy).2) h

end PlanarArxiv.KS
