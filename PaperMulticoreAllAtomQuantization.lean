import PaperMulticoreAtomQuantization

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- Every original positive energy atom has the physical mass 8πe in
both components; the needed isolated balls are constructed from the
finite interior support. -/
theorem EnergyAtoms.all_weights_quantized (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁) (A : EnergyAtoms D p q hp hq Z) :
    ∀a∈A.points,A.weightV a=8*Real.pi*Real.exp 1 ∧ A.weightU a=8*Real.pi*Real.exp 1 := by
  classical
  intro a ha
  let F : Finset Plane := A.points.image Subtype.val
  obtain ⟨r,hr,hball,hsep⟩ := finite_interior_isolating_radius D.isOpen F (A.inside a ha)
  apply actual_energy_atom_quantization D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha
    (half_pos hr)
  · rw [show 2*(r/2)=r by ring]
    exact hball
  · intro b hb hba
    have hval : (b:Plane)≠(a:Plane) := by
      intro he
      exact hba (Subtype.ext he)
    have hh := hsep (b:Plane) (Finset.mem_image.mpr ⟨b,hb,rfl⟩) hval
    change r/2<dist (b:Plane) (a:Plane)
    linarith

end PlanarArxiv.Multicore
