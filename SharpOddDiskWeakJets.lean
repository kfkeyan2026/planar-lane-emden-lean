import SharpOddDiskReflectionJets
import SharpPlaneHessianTransport
import SharpSmallPrincipalDiskInverse
import NonlinearClassicalHessianLp

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option warningAsError true

noncomputable section

open MeasureTheory Set Filter Metric
open scoped NNReal Topology ContDiff

namespace RadialPower.SharpSchauder

open SignedGreen DifferentialGeometry.Analysis

local notation "E" => EuclideanSpace ℝ (Fin 2)

def evenZeroReflection (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  if 0 < z.im then f z
  else if z.im < 0 then f (Complex.conjLIE z)
  else 0

private theorem planeComplex_im_coordinate (x : E) :
    (planeComplex x).im = x 1 := by
  change (Complex.orthonormalBasisOneI.repr.symm x).im = x 1
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  simp

private theorem oddDisk_source_full_hessian
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (f a b g : FlatHolderData α 1)
    {z : ℂ} (hz : ‖z‖ < 3) (hi : z.im ≠ 0) :
    oddReflection
        (actualPrincipalDiskSource a b g
          (oddDiskComplexPotential hα hα1 (by norm_num : (0 : ℝ) < 3) f)) z =
      oddReflection (fun z => g.1 z) z +
        oddReflection (fun z => a.1 z) z *
          iteratedFDeriv ℝ 2
            (oddDiskComplexPotential hα hα1 (by norm_num : (0 : ℝ) < 3) f)
            z ![Complex.I, 1] +
        evenZeroReflection (fun z => b.1 z) z *
          iteratedFDeriv ℝ 2
            (oddDiskComplexPotential hα hα1 (by norm_num : (0 : ℝ) < 3) f)
            z ![Complex.I, Complex.I] := by
  let u := oddDiskComplexPotential hα hα1 (by norm_num : (0 : ℝ) < 3) f
  have hupper {q : ℂ} (hq : ‖q‖ < 3) (hqi : 0 < q.im) :
      actualPrincipalDiskSource a b g u q =
        g.1 q + a.1 q * iteratedFDeriv ℝ 2 u q ![Complex.I, 1] +
          b.1 q * iteratedFDeriv ℝ 2 u q ![Complex.I, Complex.I] := by
    have hc : ContDiffAt ℝ 2 u q :=
      oddDiskComplexPotential_C2At_upper hα hα1
        (by norm_num : (0 : ℝ) < 3) f hq hqi
    have hm : q ∈ {z : ℂ | 0 ≤ z.im} := hqi.le
    unfold actualPrincipalDiskSource
    rw [iteratedFDerivWithin_eq_iteratedFDeriv complex_upper_uniqueDiff hc hm]
    ring
  rcases lt_or_gt_of_ne hi with hn | hp
  · have hcn : ‖Complex.conjLIE z‖ < 3 := by
      simpa only [Complex.conjLIE.norm_map] using hz
    have hci : 0 < (Complex.conjLIE z).im := by
      simpa using hn
    have hm :
        iteratedFDeriv ℝ 2 u (Complex.conjLIE z) ![Complex.I, 1] =
          iteratedFDeriv ℝ 2 u z ![Complex.I, 1] :=
      oddDisk_mixed_hessian_even hα hα1
        (by norm_num : (0 : ℝ) < 3) f hz
    have hnn :
        iteratedFDeriv ℝ 2 u (Complex.conjLIE z) ![Complex.I, Complex.I] =
          -iteratedFDeriv ℝ 2 u z ![Complex.I, Complex.I] :=
      oddDisk_normal_hessian_odd hα hα1
        (by norm_num : (0 : ℝ) < 3) f hz
    change oddReflection (actualPrincipalDiskSource a b g u) z = _
    rw [oddReflection_of_im_neg _ hn,
      oddReflection_of_im_neg _ hn, oddReflection_of_im_neg _ hn]
    simp only [evenZeroReflection, not_lt_of_ge hn.le, hn,
      ↓reduceIte]
    rw [hupper hcn hci, hm, hnn]
    ring
  · change oddReflection (actualPrincipalDiskSource a b g u) z = _
    rw [oddReflection_of_im_pos _ hp,
      oddReflection_of_im_pos _ hp, oddReflection_of_im_pos _ hp]
    simp only [evenZeroReflection, hp, ↓reduceIte]
    exact hupper hz hp

theorem oddDisk_principal_source_weak_ae
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (f a b g : FlatHolderData α 1)
    (w : DeGiorgi.MemW1pWitness 2
      (oddDiskDirichletPotential hα hα1 (by norm_num : (0 : ℝ) < 3) f)
      (ball (0 : E) 3))
    (wd : ∀ i : Fin 2,
      DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i)
        (ball (0 : E) 3)) :
    (oddReflection
        (actualPrincipalDiskSource a b g
          (oddDiskComplexPotential hα hα1 (by norm_num : (0 : ℝ) < 3) f)) ∘
      planeComplex) =ᵐ[volume.restrict (ball (0 : E) 3)]
      (fun x =>
        oddReflection (fun z => g.1 z) (planeComplex x) +
        oddReflection (fun z => a.1 z) (planeComplex x) *
          (wd 1).weakGrad x 0 +
        evenZeroReflection (fun z => b.1 z) (planeComplex x) *
          (wd 1).weakGrad x 1) := by
  let P : E → ℝ :=
    oddDiskDirichletPotential hα hα1 (by norm_num : (0 : ℝ) < 3) f
  let D : Set E := ball (0 : E) 3 ∩ {x : E | x 1 ≠ 0}
  have hopen : IsOpen D := by
    exact isOpen_ball.inter
      ((isClosed_eq (by fun_prop : Continuous (fun x : E => x 1))
        continuous_const).isOpen_compl)
  have hsub : D ⊆ ball (0 : E) 3 := fun _ hx => hx.1
  have hc (x : E) (hx : x ∈ D) : ContDiffAt ℝ 2 P x := by
    have hz : ‖planeComplex x‖ < 3 := by
      simpa only [mem_ball, dist_zero_right, planeComplex.norm_map]
        using hx.1
    have hi : (planeComplex x).im ≠ 0 := by
      rw [planeComplex_im_coordinate]
      exact hx.2
    have hu :
        ContDiffAt ℝ 2
          (oddDiskComplexPotential hα hα1 (by norm_num : (0 : ℝ) < 3) f)
          (planeComplex x) := by
      rcases lt_or_gt_of_ne hi with hn | hp
      · exact oddDiskComplexPotential_C2At_lower hα hα1
          (by norm_num : (0 : ℝ) < 3) f hz hn
      · exact oddDiskComplexPotential_C2At_upper hα hα1
          (by norm_num : (0 : ℝ) < 3) f hz hp
    have hcomp := hu.comp x
      planeComplex.toContinuousLinearEquiv.contDiff.contDiffAt
    simpa only [oddDiskComplexPotential, Function.comp_def,
      planeComplex.symm_apply_apply] using hcomp
  have hsmooth : ContDiffOn ℝ 2 P D :=
    fun x hx => (hc x hx).contDiffWithinAt
  let ws : DeGiorgi.MemW1pWitness 2 P D := w.restrict hopen hsub
  let wds : ∀ i : Fin 2,
      DeGiorgi.MemW1pWitness 2 (fun x => ws.weakGrad x i) D :=
    fun i => (wd i).restrict hopen hsub
  have hm :=
    RadialPower.Residual.Spatial.classical_hessian_coordinate_ae_eq
      hopen hsmooth ws wds (1 : Fin 2) (0 : Fin 2)
  have hn :=
    RadialPower.Residual.Spatial.classical_hessian_coordinate_ae_eq
      hopen hsmooth ws wds (1 : Fin 2) (1 : Fin 2)
  have hm' :
      ∀ᵐ x ∂volume, x ∈ D →
        iteratedFDeriv ℝ 2 P x
          ![EuclideanSpace.single 1 1, EuclideanSpace.single 0 1] =
            (wd 1).weakGrad x 0 := by
    have hh := (ae_restrict_iff' hopen.measurableSet).mp hm
    filter_upwards [hh] with x hx hxD
    have hs :
        iteratedFDeriv ℝ 2 P x
            ![EuclideanSpace.single 1 1, EuclideanSpace.single 0 1] =
          iteratedFDeriv ℝ 2 P x
            ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] :=
      ((hc x hxD).isSymmSndFDerivAt
        (by norm_num : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω))).iteratedFDeriv_cons
    exact hs.trans (hx hxD)
  have hn' :
      ∀ᵐ x ∂volume, x ∈ D →
        iteratedFDeriv ℝ 2 P x
          ![EuclideanSpace.single 1 1, EuclideanSpace.single 1 1] =
            (wd 1).weakGrad x 1 :=
    (ae_restrict_iff' hopen.measurableSet).mp hn
  have hmr :
      ∀ᵐ x ∂volume.restrict (ball (0 : E) 3), x ∈ D →
        iteratedFDeriv ℝ 2 P x
          ![EuclideanSpace.single 1 1, EuclideanSpace.single 0 1] =
            (wd 1).weakGrad x 0 :=
    ae_restrict_of_ae hm'
  have hnr :
      ∀ᵐ x ∂volume.restrict (ball (0 : E) 3), x ∈ D →
        iteratedFDeriv ℝ 2 P x
          ![EuclideanSpace.single 1 1, EuclideanSpace.single 1 1] =
            (wd 1).weakGrad x 1 :=
    ae_restrict_of_ae hn'
  filter_upwards
    [ae_restrict_mem (s := ball (0 : E) 3) isOpen_ball.measurableSet,
      hmr, hnr] with x hx hmx hnx
  change oddReflection
      (actualPrincipalDiskSource a b g
        (oddDiskComplexPotential hα hα1 (by norm_num : (0 : ℝ) < 3) f))
      (planeComplex x) = _
  by_cases hi : x 1 = 0
  · have hz : (planeComplex x).im = 0 := by
      simpa only [planeComplex_im_coordinate] using hi
    rw [oddReflection_of_im_zero _ hz,
      oddReflection_of_im_zero _ hz, oddReflection_of_im_zero _ hz]
    simp [evenZeroReflection, hz]
  · have hxD : x ∈ D := ⟨hx, hi⟩
    have hz : ‖planeComplex x‖ < 3 := by
      simpa only [mem_ball, dist_zero_right, planeComplex.norm_map] using hx
    have hzi : (planeComplex x).im ≠ 0 := by
      simpa only [planeComplex_im_coordinate] using hi
    rw [oddDisk_source_full_hessian hα hα1 f a b g hz hzi]
    change
      oddReflection (fun z => g.1 z) (planeComplex x) +
          oddReflection (fun z => a.1 z) (planeComplex x) *
            iteratedFDeriv ℝ 2 (P ∘ planeComplex.symm)
              (planeComplex x) ![Complex.I, 1] +
          evenZeroReflection (fun z => b.1 z) (planeComplex x) *
            iteratedFDeriv ℝ 2 (P ∘ planeComplex.symm)
              (planeComplex x) ![Complex.I, Complex.I] = _
    rw [planeComplex_hessian_transport P x Complex.I 1,
      planeComplex_hessian_transport P x Complex.I Complex.I,
      planeComplex_symm_I, planeComplex_symm_one, hmx hxD, hnx hxD]

end RadialPower.SharpSchauder
