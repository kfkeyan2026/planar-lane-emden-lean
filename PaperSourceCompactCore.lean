import NormalizedBoundaryOriginalStatement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.NormalizedBoundary
open scoped Topology
namespace PlanarArxiv.BoundaryFlux
local notation "Plane" => PlanarPDE.Plane

/-- A single compact interior core carries at least half of every positive
power of either component, uniformly over the original solution family. -/
theorem actual_positive_power_half_mass_core (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) :
    ∃K : Set Plane, IsCompact K ∧ K⊆D.region ∧
      ∀p q : ℝ,2 ≤ p →2 ≤ q →∀Z : Solution D p q,
      ∀w : Plane→ℝ,(w=Z.u ∨ w=Z.v) →∀b : ℝ,0<b →
        (∫x in D.region,(w x)^b)/2  ≤  ∫x in K,(w x)^b := by
  obtain ⟨δ,γ,C,hδ,_hγ,hC,_hδ1,hbounds,_hweak⟩ :=
    original_normalized_powers_boundary_tightness D hg
  let t := min δ (1/(2*C))
  have ht : 0<t := lt_min hδ (by positivity)
  have htδ : t<2*δ := (min_le_left _ _).trans_lt (by linarith)
  have hCt : C*t ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_left (min_le_right δ (1/(2*C))) hC.le
    dsimp only [t]
    calc
      _  ≤  C*(1/(2*C)) := hh
      _ = _ := by field_simp
  let K := closure D.region ∩ {x : Plane | t ≤ infDist x (frontier D.region)}
  have hK : IsCompact K := D.compact.inter_right
    (isClosed_le continuous_const (continuous_infDist_pt (frontier D.region)))
  have hKD : K⊆D.region := by
    intro x hx
    by_contra hxD
    have hxf : x∈frontier D.region := ⟨hx.1,by simpa only [D.isOpen.interior_eq] using hxD⟩
    have hz : infDist x (frontier D.region)=0 := infDist_zero_of_mem hxf
    have hh : t ≤ infDist x (frontier D.region) := hx.2
    rw [hz] at hh
    exact (not_le_of_gt ht) hh
  have he : D.region\K=interiorBoundaryLayer D.region t := by
    ext x
    change (x ∈ D.region ∧ ¬(x ∈ closure D.region ∧ t ≤ infDist x (frontier D.region))) ↔ (x ∈ D.region ∧ infDist x (frontier D.region) < t)
    constructor
    · rintro ⟨hx,hn⟩
      exact ⟨hx,lt_of_not_ge (fun hd=>hn ⟨subset_closure hx,hd⟩)⟩
    · rintro ⟨hx,hd⟩
      exact ⟨hx,fun hk=>(not_le_of_gt hd) hk.2⟩
  refine ⟨K,hK,hKD,?_⟩
  intro p q hp hq Z w hw b hb
  obtain ⟨hi,hpos,_hpoint,hlayer⟩ := hbounds p q hp hq Z w hw b hb
  have hh := (hlayer t ht htδ).trans hCt
  have hsmall : (∫x in interiorBoundaryLayer D.region t,(w x)^b)  ≤ 
      (∫x in D.region,(w x)^b)/2 := by
    have hh' := (div_le_iff₀ hpos).mp hh
    linarith
  have hsplit := setIntegral_sdiff hK.measurableSet hi hKD
  rw [he] at hsplit
  linarith

end PlanarArxiv.BoundaryFlux
