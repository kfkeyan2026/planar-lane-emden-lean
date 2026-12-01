import ProjectionCompactPullbackJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set MeasureTheory
open scoped Topology ENNReal
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem classical_partials_le_two_jet_bound {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {x : E} {M : ℝ} (hb : ∀ n : ℕ,n ≤ 2 → ‖iteratedFDeriv ℝ n f x‖ ≤ M) :
    |f x| ≤ M ∧
    (∀ i : Fin 2,|fderiv ℝ f x (EuclideanSpace.single i 1)| ≤ M) ∧
    (∀ i j : Fin 2,|fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single j 1)| ≤ M) := by
  refine ⟨by simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hb 0 (by norm_num),?_,?_⟩
  · intro i
    have h := (fderiv ℝ f x).le_opNorm (EuclideanSpace.single i 1)
    have hj : ‖fderiv ℝ f x‖ ≤ M := by simpa only [norm_iteratedFDeriv_one] using hb 1 (by norm_num)
    simpa using h.trans (by simpa using hj)
  · intro i j
    have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
    rw [fderiv_clm_apply (hfd.differentiable (by norm_num) x)
      (differentiableAt_const (c := EuclideanSpace.single i 1))]
    simp only [fderiv_fun_const,Pi.zero_apply,ContinuousLinearMap.comp_zero,zero_add,
      ContinuousLinearMap.flip_apply]
    have he : iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single j 1,EuclideanSpace.single i 1] =
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
      simpa using iteratedFDeriv_two_apply f x ![EuclideanSpace.single j 1,EuclideanSpace.single i 1]
    rw [← he]
    have hop := (iteratedFDeriv ℝ 2 f x).le_opNorm ![EuclideanSpace.single j 1,EuclideanSpace.single i 1]
    have hnorm : ‖iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single j 1,EuclideanSpace.single i 1]‖ ≤
        ‖iteratedFDeriv ℝ 2 f x‖ := by simpa [Fin.prod_univ_two] using hop
    exact (by simpa only [Real.norm_eq_abs] using hnorm.trans (hb 2 le_rfl))

theorem compact_classical_C2_uniform_w22Size_of_jets {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ,0 < C ∧ ∀ (Ω : Set E) (_hΩ : IsOpen Ω) (f : E → ℝ),
      ContDiff ℝ 2 f → tsupport f ⊆ K → ∀ M : ℝ,0 ≤ M →
      (∀ x ∈ K,∀ n : ℕ,n ≤ 2 → ‖iteratedFDeriv ℝ n f x‖ ≤ M) →
      ∀ (w : DeGiorgi.MemW1pWitness 2 f Ω)
        (wd : ∀ i : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω),
        w22Size w wd ≤ C*M := by
  obtain ⟨C,hC,hCb⟩ := compact_classical_C2_uniform_w22Size_le hK
  refine ⟨C,hC,?_⟩
  intro Ω hΩ f hf hs M hM hb w wd
  exact hCb Ω hΩ f hf hs M hM
    (fun x hx => (classical_partials_le_two_jet_bound hf (hb x hx)).1)
    (fun i x hx => (classical_partials_le_two_jet_bound hf (hb x hx)).2.1 i)
    (fun i j x hx => (classical_partials_le_two_jet_bound hf (hb x hx)).2.2 i j) w wd

/-- The original forcing two-jet on a fixed compact image controls every
genuine W22 witness of the cutoff pullback source, uniformly in the forcing. -/
theorem compact_cutoff_pullback_uniform_w22Size_le
    {η : E → ℝ} (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    {Φ : E → E} (hΦ : ContDiff ℝ 2 Φ) :
    ∃ C : ℝ,0 < C ∧ ∀ (f : E → ℝ),ContDiff ℝ 2 f → ∀ M : ℝ,0 ≤ M →
      (∀ y ∈ Φ '' tsupport η,∀ n : ℕ,n ≤ 2 → ‖iteratedFDeriv ℝ n f y‖ ≤ M) →
      ∀ (Ω : Set E) (_hΩ : IsOpen Ω)
        (w : DeGiorgi.MemW1pWitness 2 (fun x => η x*f (Φ x)) Ω)
        (wd : ∀ i : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω),
        w22Size w wd ≤ C*M := by
  obtain ⟨A,hA,hAb⟩ := compact_cutoff_pullback_two_jet_bound hηc hη hΦ
  obtain ⟨B,hB,hBb⟩ := compact_classical_C2_uniform_w22Size_of_jets hηc
  refine ⟨B*A,by positivity,?_⟩
  intro f hf M hM hb Ω hΩ w wd
  have hj := hAb f hf M hM hb
  have hsource : ContDiff ℝ 2 (fun x => η x*f (Φ x)) := hη.mul (hf.comp hΦ)
  have hs : tsupport (fun x => η x*f (Φ x)) ⊆ tsupport η := tsupport_mul_subset_left
  exact (hBb Ω hΩ _ hsource hs (A*M) (mul_nonneg hA.le hM) hj w wd).trans_eq (by ring)

end RadialPower.ProjectionBoundaryRegularity
