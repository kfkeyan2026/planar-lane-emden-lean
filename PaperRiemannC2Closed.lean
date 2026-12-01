import PaperRiemannClosedBiLipschitz

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Metric Complex Function
open scoped Topology NNReal
namespace PlanarArxiv.Conformal
private abbrev J := RadialPower.ProjectedLinear.complexPlaneIsometry

theorem original_complex_uniform_rolling_balls (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region, PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt D.region x) :
    ∃ r > 0, ∀ p ∈ frontier (Perron.domain D hg).region,
      ∃ n : ℂ, ‖n‖=1 ∧ ball (p-r•n) r ⊆ (Perron.domain D hg).region ∧
        ball (p+r•n) r ⊆ (Perron.domain D hg).regionᶜ := by
  obtain ⟨r,hr,hroll⟩ := original_C2_uniform_rolling_balls hg D.isOpen
    (D.compact.isBounded.subset subset_closure)
  refine ⟨r,hr,?_⟩
  intro p hp
  have hp' : J p ∈ frontier D.region := by
    change p ∈ J.toHomeomorph ⁻¹' frontier D.region
    rw [J.toHomeomorph.preimage_frontier]
    exact hp
  obtain ⟨n,hn,hin,hout⟩ := hroll _ hp'
  refine ⟨J.symm n,by simpa using hn,?_,?_⟩
  · intro x hx
    apply hin
    simpa only [mem_ball,← J.dist_map x (p-r•J.symm n),map_sub,map_smul,
      LinearIsometryEquiv.apply_symm_apply] using hx
  · intro x hx
    apply hout
    simpa only [mem_ball,← J.dist_map x (p+r•J.symm n),map_add,map_smul,
      LinearIsometryEquiv.apply_symm_apply] using hx

/-- Closed representatives of the actual biholomorphism. Derivative bounds
are interior conclusions; no closed derivative extension is assumed. -/
structure ClosedRiemannMap (Ω : Set ℂ) where
  e : OpenPartialHomeomorph ℂ ℂ
  source_eq : e.source=ball 0 1
  target_eq : e.target=Ω
  holomorphic : DifferentiableOn ℂ e (ball 0 1)
  inverse_holomorphic : DifferentiableOn ℂ e.symm Ω
  derivative_nonzero : ∀ z ∈ ball (0 : ℂ) 1, deriv e z ≠ 0
  inverse_derivative_nonzero : ∀ x ∈ Ω, deriv e.symm x ≠ 0
  bound : ℝ
  inverse_bound : ℝ
  bound_pos : 0 < bound
  inverse_bound_pos : 0 < inverse_bound
  derivative_bound : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv e z‖ ≤ bound
  inverse_derivative_bound : ∀ x ∈ Ω, ‖deriv e.symm x‖ ≤ inverse_bound
  forward : ℂ → ℂ
  inverse : ℂ → ℂ
  Lip : ℝ≥0
  InvLip : ℝ≥0
  lipschitz : LipschitzWith Lip forward
  inverse_lipschitz : LipschitzWith InvLip inverse
  forward_eq : EqOn e forward (ball 0 1)
  inverse_eq : EqOn e.symm inverse Ω
  forward_image : forward '' closedBall 0 1=closure Ω
  inverse_image : inverse '' closure Ω=closedBall 0 1
  left_inverse : ∀ z ∈ closedBall 0 1, inverse (forward z)=z
  right_inverse : ∀ x ∈ closure Ω, forward (inverse x)=x

theorem original_closed_riemann_map (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region, PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt D.region x)
    (hs : IsSimplyConnected D.region) :
    Nonempty (ClosedRiemannMap (Perron.domain D hg).region) := by
  obtain ⟨e,hes,het,hd,hdi,hdn,hdin⟩ := original_disk_biholomorphism D hg hs
  obtain ⟨r,hr,hroll⟩ := original_complex_uniform_rolling_balls D hg
  have hb : Bornology.IsBounded e.target := by
    rw [het]
    exact (Perron.domain D hg).compact.isBounded.subset subset_closure
  have hc : e.targetᶜ.Nonempty := nonempty_compl.mpr (fun hh =>
    NormedSpace.unbounded_univ ℝ ℂ (hh ▸ hb))
  have hroll' : ∀ p ∈ frontier e.target, ∃ n : ℂ, ‖n‖=1 ∧
      ball (p-r•n) r ⊆ e.target ∧ ball (p+r•n) r ⊆ e.targetᶜ := by
    simpa only [het] using hroll
  obtain ⟨B,hB,hBd⟩ := bounded_deriv_of_rolling_balls e hes hd (het.symm ▸ hdi) hb hc hr hroll'
  obtain ⟨C,hC,hCd⟩ := bounded_inverse_deriv_of_rolling_balls e hes hd (het.symm ▸ hdi) hc hr hroll'
  obtain ⟨F,G,L,M,hF,hG,he,hi,hFI,hGI,hleft,hright⟩ :=
    closed_bilipschitz_extension e hes hd (het.symm ▸ hdi) hb hc hr hroll'
  refine ⟨⟨e,hes,het,hd,hdi,hdn,hdin,B,C,hB,hC,hBd,?_,F,G,L,M,hF,hG,he,?_,?_,?_,hleft,?_⟩⟩
  · simpa only [het] using hCd
  · simpa only [het] using hi
  · simpa only [het] using hFI
  · simpa only [het] using hGI
  · simpa only [het] using hright

namespace ClosedRiemannMap
variable {Ω : Set ℂ} (R : ClosedRiemannMap Ω)

theorem inverse_norm_boundary {x : ℂ} (hx : x ∈ frontier Ω) : ‖R.inverse x‖=1 := by
  have hcl : R.inverse x ∈ closedBall (0 : ℂ) 1 := by
    rw [←R.inverse_image]
    exact mem_image_of_mem _ hx.1
  apply le_antisymm (mem_closedBall_zero_iff.mp hcl)
  by_contra hn
  have hball : R.inverse x ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (lt_of_not_ge hn)
  have hmap : R.forward (R.inverse x) ∈ Ω := by
    rw [←R.forward_eq hball]
    have hsrc : R.inverse x ∈ R.e.source := by simpa only [R.source_eq] using hball
    simpa only [R.target_eq] using R.e.map_source hsrc
  rw [R.right_inverse x hx.1] at hmap
  exact hx.2 ((R.target_eq ▸ R.e.open_target).interior_eq.symm ▸ hmap)

theorem center_mem : R.forward 0 ∈ Ω := by
  have hz : (0 : ℂ) ∈ ball 0 1 := mem_ball_self (by norm_num)
  rw [←R.forward_eq hz]
  have hsrc : (0 : ℂ) ∈ R.e.source := by simpa only [R.source_eq] using hz
  simpa only [R.target_eq] using R.e.map_source hsrc

theorem inverse_ne_zero {x : ℂ} (hx : x ∈ closure Ω) (hne : x ≠ R.forward 0) :
    R.inverse x ≠ 0 := by
  intro he
  apply hne
  rw [←R.right_inverse x hx,he]

end ClosedRiemannMap
end PlanarArxiv.Conformal
