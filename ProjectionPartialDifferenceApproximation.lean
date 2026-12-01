import ProjectionPartialDifferenceBound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace RadialPower.ProjectionBoundaryRegularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem l2_triangle_via {μ : Measure E} {f g q : E → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hq : MemLp q 2 μ) :
    eLpNorm (fun x => f x-q x) 2 μ ≤
      eLpNorm (fun x => f x-g x) 2 μ + eLpNorm (fun x => g x-q x) 2 μ := by
  have he : (fun x => f x-q x) = (fun x => f x-g x)+(fun x => g x-q x) := by
    funext x
    simp only [Pi.add_apply]
    ring
  rw [he]
  exact eLpNorm_add_le (hf.sub hg).aestronglyMeasurable (hg.sub hq).aestronglyMeasurable
    (by norm_num)

/-- The approximation error is uniform in every nonzero step. Its sharp
first term is derived from the actual weak partial of f minus the smooth
approximant, rather than from a 1/abs(h) estimate. -/
theorem weakPartial_difference_error_bound {f g φ : E → ℝ} {i : Fin d}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hd : DeGiorgi.HasWeakPartialDeriv i g f univ)
    (hφ : ContDiff ℝ 1 φ) (hφLp : MemLp φ 2 volume)
    (hDφLp : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) 2 volume)
    {h : ℝ} (hh : h ≠ 0) :
    eLpNorm (fun x => differenceQuotient i h f x-g x) 2 volume ≤
      eLpNorm (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)-g x) 2 volume +
      eLpNorm (fun x => differenceQuotient i h φ x-fderiv ℝ φ x (EuclideanSpace.single i 1)) 2 volume +
      eLpNorm (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)-g x) 2 volume := by
  have hdiff : DeGiorgi.HasWeakPartialDeriv i
      (fun x => g x-fderiv ℝ φ x (EuclideanSpace.single i 1)) (fun x => f x-φ x) univ := by
    have hp : DeGiorgi.HasWeakPartialDeriv i
        (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) φ univ :=
      DeGiorgi.HasWeakPartialDeriv.of_contDiff isOpen_univ hφ
    simpa only [sub_eq_add_neg] using weakPartial_add_L2 hd (weakPartial_neg hp)
      (by simpa using hf)
      (by simp only [Measure.restrict_univ]; convert! hφLp.neg using 1)
      (by simpa using hg)
      (by simp only [Measure.restrict_univ]; convert! hDφLp.neg using 1)
  have hb := weakPartial_difference_bound (f := fun x => f x-φ x)
    (g := fun x => g x-fderiv ℝ φ x (EuclideanSpace.single i 1))
    (by convert! hf.sub hφLp using 1) (by convert! hg.sub hDφLp using 1) hdiff hh
  have he : differenceQuotient i h (fun x => f x-φ x) =
      (fun x => differenceQuotient i h f x-differenceQuotient i h φ x) := by
    funext x
    simp only [differenceQuotient]
    ring
  rw [he] at hb
  have hqf : MemLp (differenceQuotient i h f) 2 volume := by
    simpa using memLp_differenceQuotient (Ω := univ) i h (fun _ => Iff.rfl) (by simpa using hf)
  have hqφ : MemLp (differenceQuotient i h φ) 2 volume := by
    simpa using memLp_differenceQuotient (Ω := univ) i h (fun _ => Iff.rfl) (by simpa using hφLp)
  have hb' : eLpNorm (fun x => differenceQuotient i h f x-differenceQuotient i h φ x) 2 volume ≤
      eLpNorm (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)-g x) 2 volume := by
    refine hb.trans_eq ?_
    change eLpNorm (g-(fun x => fderiv ℝ φ x (EuclideanSpace.single i 1))) 2 volume =
      eLpNorm ((fun x => fderiv ℝ φ x (EuclideanSpace.single i 1))-g) 2 volume
    exact eLpNorm_sub_comm _ _ _ _
  calc
    _ ≤ eLpNorm (fun x => differenceQuotient i h f x-differenceQuotient i h φ x) 2 volume +
        eLpNorm (fun x => differenceQuotient i h φ x-g x) 2 volume := l2_triangle_via hqf hqφ hg
    _ ≤ eLpNorm (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)-g x) 2 volume +
        (eLpNorm (fun x => differenceQuotient i h φ x-fderiv ℝ φ x (EuclideanSpace.single i 1)) 2 volume +
        eLpNorm (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)-g x) 2 volume) :=
      add_le_add hb' (l2_triangle_via hqφ hDφLp hg)
    _ = _ := (add_assoc _ _ _).symm

end RadialPower.ProjectionBoundaryRegularity
