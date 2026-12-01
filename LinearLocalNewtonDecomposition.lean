import SignedGreenDomainNewton
import LinearWeakHarmonicPointwise
import LinearWeakPoissonDistribution

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
open SignedGreen ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual bounded measurable forcing is split into the genuine Newton C1,alpha
potential and a harmonic function. Neither derivative bounds of u nor a
harmonic remainder are hypotheses. Constants depend only on the fixed ball. -/
theorem bounded_poisson_harmonic_decomposition {R a : ℝ}
    (hR : 0<R) (ha : 0<a) (ha1 : a<1) :
    ∃ C : ℝ,0<C ∧ ∀(u f : E → ℝ), Continuous u →
      AEStronglyMeasurable f (volume.restrict (ball 0 R)) →
      ∀ M : ℝ,0≤M → (∀ᵐx ∂volume.restrict (ball 0 R),|f x|≤M) →
      (∀x∈ball (0:E) R,|u x|≤M) →
      (∀φ,DeGiorgi.IsSmoothTestOn (ball (0:E) R) φ →
        (∫x in ball (0:E) R,u x*Laplacian.laplacian φ x) =
          -(∫x in ball (0:E) R,f x*φ x)) →
      ∃N:E→ℝ, ContDiff ℝ 1 N ∧
        EqOn N (newtonPotential ((ball (0:E) R).indicator f)) (closedBall 0 R) ∧
        (∀x,|N x|+‖fderiv ℝ N x‖≤C*M) ∧
        (∀x y,‖x‖≤R→‖y‖≤R→
          ‖fderiv ℝ N x-fderiv ℝ N y‖≤C*M*‖x-y‖^a) ∧
        HarmonicOnNhd (fun x=>u x-N x) (ball 0 R) ∧
        ∀x∈ball (0:E) R,|u x-N x|≤(C+1)*M := by
  obtain ⟨C,hC,hn⟩ := domain_bounded_newton_C1_holder isOpen_ball hR
    ball_subset_closedBall ha ha1
  refine ⟨C,hC,?_⟩
  intro u f huc hf M hM hfb hub hdist
  obtain ⟨N,hN,he,hNb,hNh,hNe⟩ := hn f hf M hM hfb
  have hw : ∀φ:E→ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ⊆ball (0:E) R →
      (∫x in ball (0:E) R,(u x-N x)*Laplacian.laplacian φ x)=0 := by
    intro φ hφ hc hs
    have ht : DeGiorgi.IsSmoothTestOn (ball (0:E) R) φ := ⟨hφ,hc,hs⟩
    let wN : DeGiorgi.MemW1pWitness 2 N (ball (0:E) R) := contDiffWitness isOpen_ball isBounded_ball hN
    have htest := (hNe wN φ (DeGiorgi.smoothTest_memH01 isOpen_ball ht)
      (DeGiorgi.smoothTestWitness isOpen_ball ht)).2
    have hNt := weak_witness_laplacian_distribution isOpen_ball isBounded_ball wN ht
    change (∫x in ball (0:E) R,⟪wN.weakGrad x,DeGiorgi.smoothGradField φ x⟫_ℝ) =
      ∫x in ball (0:E) R,f x*φ x at htest
    have hNd : (∫x in ball (0:E) R,N x*Laplacian.laplacian φ x) =
        -(∫x in ball (0:E) R,f x*φ x) := by linarith
    have hLc : Continuous (Laplacian.laplacian φ) :=
      continuous_iff_continuousAt.mpr (fun _ =>
        (hφ.of_le (by norm_cast : (2:ℕ∞ω)≤∞)).contDiffAt.continuousAt_laplacian)
    have hiL := continuous_memLp_two_bounded isOpen_ball (isBounded_ball (x:=(0:E)) (r:=R)) hLc
    have hiu := (continuous_memLp_two_bounded isOpen_ball isBounded_ball huc).integrable_mul hiL
    have hiN := (continuous_memLp_two_bounded isOpen_ball isBounded_ball hN.continuous).integrable_mul hiL
    change IntegrableOn (fun x=>u x*Laplacian.laplacian φ x) (ball (0:E) R) at hiu
    change IntegrableOn (fun x=>N x*Laplacian.laplacian φ x) (ball (0:E) R) at hiN
    simp_rw [sub_mul]
    rw [integral_sub hiu hiN,hdist φ ht,hNd,sub_self]
  refine ⟨N,hN,he,hNb,hNh,?_,?_⟩
  · intro x hx
    exact continuous_weak_harmonicAt isOpen_ball (huc.sub hN.continuous) hw hx
  · intro x hx
    have hn0 : |N x|≤C*M := (le_add_of_nonneg_right (norm_nonneg _)).trans (hNb x)
    calc
      |u x-N x|≤|u x|+|N x| := abs_sub _ _
      _ ≤ M+C*M := add_le_add (hub x hx) hn0
      _ = (C+1)*M := by ring

end RadialPower.ProjectedLinear

