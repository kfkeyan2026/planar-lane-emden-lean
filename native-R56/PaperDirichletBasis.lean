import PaperEnergyDimension
import PublicOrthogonalAssembly
import PublicCountableHilbertBasis
import PDELib.Operators.CompactEnergySpectrum

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set
open PDELib.FunctionSpaces.Sobolev PDELib.Operators.CompactEnergySpectrum
namespace PlanarArxiv.PhysicalSchur

theorem value_injective {Ω : Set Plane} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    Function.Injective (j ho hb) := by
  intro x y h
  apply (DirichletGradient.planarEquiv ho hb).symm.injective
  apply Subtype.ext
  exact H1.toL2_injective ho h

/-- Actual positive weak Dirichlet eigenmodes form a countable complete
energy-orthonormal basis, with full eigenspace multiplicities included.
No eigenvalue sorting is claimed. -/
theorem exists_dirichlet_eigenbasis {Ω : Set Plane} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ∃ basis : HilbertBasis ℕ ℝ (E ho), ∃ eig : ℕ → ℝ,
      ∀ n, 0 < eig n ∧ Mode (j ho hb) (eig n) (basis n) := by
  let : CompleteSpace (E ho) := DirichletGradient.planarComplete ho hb
  let : TopologicalSpace.SeparableSpace (E ho) := energy_separable ho
  let J := j ho hb
  let V : ℝ → Submodule ℝ (E ho) := fun t => Module.End.eigenspace (gram J).toLinearMap t
  obtain ⟨hd,hfd,heigen⟩ := spectral_resolution J (isCompactOperator_j ho hb) (value_injective ho hb)
  let : ∀ t, FiniteDimensional ℝ (V t) := hfd
  have hs : (gram J).toLinearMap.IsSymmetric := gram_symmetric J
  have horth : ∀ t s : ℝ, t ≠ s → ∀ x ∈ V t, ∀ y ∈ V s, inner ℝ x y=0 := by
    intro t s hts x hx y hy
    exact hs.orthogonalFamily_eigenspaces hts ⟨x,hx⟩ ⟨y,hy⟩
  have hbot : (⨆ t, V t).orthogonal=⊥ := by
    rw [←Submodule.orthogonal_closure,hd]
    exact Submodule.top_orthogonal_eq_bot
  let basis := PublicOrthogonalAssembly.hilbertBasis V horth hbot
  obtain ⟨e,c,hc⟩ := PublicCountableHilbertBasis.exists_nat_basis basis
    (energy_infiniteDimensional ho hb hne)
  let μ : ℕ → ℝ := fun n => (e.symm n).1
  refine ⟨c,fun n => (μ n)⁻¹,?_⟩
  intro n
  have hm : c n ∈ V (μ n) := by
    rw [hc n]
    change PublicOrthogonalAssembly.hilbertBasis V horth hbot (e.symm n) ∈ V (μ n)
    rw [PublicOrthogonalAssembly.hilbertBasis_apply]
    exact (stdOrthonormalBasis ℝ (V (μ n)) (e.symm n).2).property
  have hn : c n ≠ 0 := c.orthonormal.ne_zero n
  obtain ⟨hμ,hmode⟩ := heigen (μ n) (c n) hm hn
  exact ⟨inv_pos.mpr hμ,hmode⟩

end PlanarArxiv.PhysicalSchur
