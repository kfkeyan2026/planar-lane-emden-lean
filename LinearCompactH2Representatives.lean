import ProjectionHalfPlaneH2Embedding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem weakPartial_congr_ae_univ {i : Fin 2} {u v g h : E → ℝ}
    (hw : DeGiorgi.HasWeakPartialDeriv i g u univ)
    (hu : u =ᵐ[volume] v) (hg : g =ᵐ[volume] h) :
    DeGiorgi.HasWeakPartialDeriv i h v univ := by
  intro φ hφ hc hs
  have he := hw φ hφ hc hs
  simp only [Measure.restrict_univ] at he ⊢
  calc
    _ = ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) :=
      integral_congr_ae (hu.symm.mono (fun _ hx => by rw [hx]))
    _ = -(∫ x, g x * φ x) := he
    _ = _ := congrArg Neg.neg (integral_congr_ae (hg.mono (fun _ hx => by dsimp only; rw [hx])))

/-- A genuine compactly supported L2 representative is L1 on the whole
plane. Finite measure is used only for its actual support. -/
theorem supported_memLp_two_integrable {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : MemLp f 2 volume) (hs : ∀ x, x ∉ K → f x = 0) :
    Integrable f volume := by
  have h1 : MemLp f 1 volume :=
    hf.mono_exponent_of_measure_support_ne_top hs hK.measure_lt_top.ne (by norm_num)
  exact memLp_one_iff_integrable.mp h1

variable {u : E → ℝ} (K : Set E)
  (w : DeGiorgi.MemW1pWitness 2 u univ)
  (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) univ)

def compactH2First (i : Fin 2) : E → ℝ := K.indicator (fun x => w.weakGrad x i)

def compactH2Second (i j : Fin 2) : E → ℝ := K.indicator (fun x => (wd i).weakGrad x j)

theorem compactH2First_ae (hK : IsCompact K) (hu : ∀ x, x ∉ K → u x = 0) (i : Fin 2) :
    (fun x => w.weakGrad x i) =ᵐ[volume] compactH2First K w i := by
  simpa only [Measure.restrict_univ, compactH2First] using
    compactSupport_weakGrad_ae_indicator isOpen_univ hK hu w i

theorem compactH2Second_ae (hK : IsCompact K) (hu : ∀ x, x ∉ K → u x = 0)
    (i j : Fin 2) :
    (fun x => (wd i).weakGrad x j) =ᵐ[volume] compactH2Second K w wd i j := by
  have hgi : (fun x => w.weakGrad x i) =ᵐ[volume.restrict univ] compactH2First K w i := by
    simpa only [Measure.restrict_univ] using compactH2First_ae K w hK hu i
  let wi := sobolevRepresentativeWitness (wd i) hgi
  have hs : ∀ x, x ∉ K → compactH2First K w i x = 0 :=
    fun x hx => indicator_of_notMem hx _
  simpa only [Measure.restrict_univ, compactH2Second, wi, sobolevRepresentativeWitness] using
    compactSupport_weakGrad_ae_indicator isOpen_univ hK hs wi j

theorem compactH2First_hasCompactSupport (hK : IsCompact K) (i : Fin 2) :
    HasCompactSupport (compactH2First K w i) := compact_indicator_hasCompactSupport hK _

theorem compactH2Second_hasCompactSupport (hK : IsCompact K) (i j : Fin 2) :
    HasCompactSupport (compactH2Second K w wd i j) := compact_indicator_hasCompactSupport hK _

theorem compactH2First_memLp (hK : IsCompact K) (i : Fin 2) :
    MemLp (compactH2First K w i) 2 volume := by
  have hi : MemLp (fun x => w.weakGrad x i) 2 volume := by
    simpa only [Measure.restrict_univ] using w.weakGrad_component_memLp i
  exact hi.indicator hK.measurableSet

theorem compactH2Second_memLp (hK : IsCompact K) (i j : Fin 2) :
    MemLp (compactH2Second K w wd i j) 2 volume := by
  have hi : MemLp (fun x => (wd i).weakGrad x j) 2 volume := by
    simpa only [Measure.restrict_univ] using (wd i).weakGrad_component_memLp j
  exact hi.indicator hK.measurableSet

theorem compactH2First_integrable (hK : IsCompact K) (i : Fin 2) :
    Integrable (compactH2First K w i) volume :=
  supported_memLp_two_integrable hK (compactH2First_memLp K w hK i)
    (fun _ hx => indicator_of_notMem hx _)

theorem compactH2Second_integrable (hK : IsCompact K) (i j : Fin 2) :
    Integrable (compactH2Second K w wd i j) volume :=
  supported_memLp_two_integrable hK (compactH2Second_memLp K w wd hK i j)
    (fun _ hx => indicator_of_notMem hx _)

theorem compactH2First_weak (hK : IsCompact K) (hu : ∀ x, x ∉ K → u x = 0) (i : Fin 2) :
    DeGiorgi.HasWeakPartialDeriv i (compactH2First K w i) u univ :=
  weakPartial_congr_ae_univ (w.isWeakGrad i) EventuallyEq.rfl (compactH2First_ae K w hK hu i)

theorem compactH2Second_weak (hK : IsCompact K) (hu : ∀ x, x ∉ K → u x = 0) (i j : Fin 2) :
    DeGiorgi.HasWeakPartialDeriv j (compactH2Second K w wd i j) (compactH2First K w i) univ :=
  weakPartial_congr_ae_univ ((wd i).isWeakGrad j) (compactH2First_ae K w hK hu i)
    (compactH2Second_ae K w wd hK hu i j)

end RadialPower.ProjectedLinear
