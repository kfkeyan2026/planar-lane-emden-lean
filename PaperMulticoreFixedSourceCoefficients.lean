import PaperMulticoreSourceCoefficients
import PaperMulticoreAllAtomQuantization

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- Any given common weak source limits have the same canonical
coefficient at every original energy atom. Further peak extraction
does not change these measures or the prescribed limiting ratio. -/
theorem actual_source_atom_coefficients (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ κ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁) (A : EnergyAtoms D p q hp hq Z)
    (hκ : Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    (α β : FiniteMeasure (closure D.region))
    (hα : Tendsto (fun n=>Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n) (hp n)) atTop (𝓝 α))
    (hβ : Tendsto (fun n=>Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).u (Z n).continuous_u (q n) (hq n)) atTop (𝓝 β)) :
    ∀a∈A.points,(α : Measure (closure D.region)).real {a}=8*Real.pi*Real.exp (1/(1+κ)) ∧
      (β : Measure (closure D.region)).real {a}=8*Real.pi*Real.exp (κ/(1+κ)) := by
  classical
  intro a ha
  let F : Finset Plane := A.points.image Subtype.val
  obtain ⟨r,hr,hball,hsep⟩ := finite_interior_isolating_radius D.isOpen F (A.inside a ha)
  let R := r/2
  have hR : 0<R := half_pos hr
  have hball₀ : closedBall (a:Plane) R⊆D.region :=
    (closedBall_subset_closedBall (by dsimp [R]; linarith)).trans hball
  have hball₂ : closedBall (a:Plane) (2*R)⊆D.region := by
    dsimp [R]
    rw [show 2*(r/2)=r by ring]
    exact hball
  have hsepR : ∀b∈A.points,b≠a→R<dist b a := by
    intro b hb hba
    have hval : (b:Plane)≠(a:Plane) := fun he=>hba (Subtype.ext he)
    have hh := hsep (b:Plane) (Finset.mem_image.mpr ⟨b,hb,rfl⟩) hval
    change r/2<dist (b:Plane) (a:Plane)
    linarith
  obtain ⟨ξ,hξ⟩ := actual_v_peak_points_exist Z hR hball₀
  obtain ⟨T⟩ := actual_v_peak_tight_limit D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha
    hR hball₂ hsepR ξ (fun n=>(hξ n).1) (fun n=>(hξ n).2)
  have hloc := (actual_v_peak_locations D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha
    hR hball₀ hsepR ξ (fun n=>(hξ n).1) (fun n=>(hξ n).2)).1
  have hc := T.source_atom_coefficients ha hloc hball₀ hsepR
  have heα : T.sourceV=α := tendsto_nhds_unique T.source.weakV (hα.comp T.strictMono.tendsto_atTop)
  have heβ : T.sourceU=β := tendsto_nhds_unique T.source.weakU (hβ.comp T.strictMono.tendsto_atTop)
  have heκ : T.κ=κ := tendsto_nhds_unique T.ratio_tendsto (hκ.comp T.strictMono.tendsto_atTop)
  simpa only [heα,heβ,heκ] using hc

end PlanarArxiv.Multicore
