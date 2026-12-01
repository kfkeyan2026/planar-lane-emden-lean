import DiskDirichletExistence
import RadialVolterraReconstruction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section
namespace DiskRadialFamily

/-- A genuine radial ODE only on a finite interval; no equation outside it is assumed. -/
structure LocalEquation (R : ℝ) (w dw f : ℝ → ℝ) : Prop where
  continuous : ContinuousOn w (Icc 0 R)
  continuous_slope : ContinuousOn dw (Icc 0 R)
  continuous_source : ContinuousOn f (Icc 0 R)
  derivative : ∀ r ∈ Icc 0 R, HasDerivAt w (dw r) r
  equation : ∀ r ∈ Ioo 0 R, HasDerivAt dw (f r-dw r/r) r

theorem regular_local {w dw f : ℝ → ℝ} (h : RegularEquation w dw f) (R : ℝ) :
    LocalEquation R w dw f :=
  ⟨h.continuous.mono (fun _ ht => ht.1),h.continuous_slope.mono (fun _ ht => ht.1),
    h.continuous_source.mono (fun _ ht => ht.1),fun r hr => h.derivative r hr.1,
    fun r hr => h.equation r hr.1⟩

theorem LocalEquation.flux {R : ℝ} {w dw f : ℝ → ℝ} (h : LocalEquation R w dw f)
    {r : ℝ} (hr : r ∈ Icc 0 R) : r*dw r=radialMass f r := by
  have hc : ContinuousOn (fun t => t*dw t) (Icc 0 r) :=
    continuousOn_id.mul (h.continuous_slope.mono (fun _ ht => ⟨ht.1,ht.2.trans hr.2⟩))
  have hd : ∀ t ∈ Ioo 0 r, HasDerivAt (fun t => t*dw t) (t*f t) t := by
    intro t ht
    convert! (hasDerivAt_id t).mul (h.equation t ⟨ht.1,ht.2.trans_le hr.2⟩) using 1
    simp only [id_eq,one_mul]
    field_simp [ht.1.ne']
    ring
  have hi : IntervalIntegrable (fun t => t*f t) volume 0 r := (continuousOn_id.mul
    (h.continuous_source.mono (fun _ ht => ⟨ht.1,ht.2.trans hr.2⟩))).intervalIntegrable_of_Icc hr.1
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 hc hd hi
  simpa only [zero_mul,sub_zero,radialMass] using hh.symm

def clippedLocalSource (f : ℝ → ℝ) (R r : ℝ) : ℝ := f (min r R)
def localExtension (w f : ℝ → ℝ) (R r : ℝ) : ℝ := w 0+evenPotential (clippedLocalSource f R) r

theorem LocalEquation.extension_regular {R : ℝ} {w dw f : ℝ → ℝ}
    (h : LocalEquation R w dw f) (hR : 0 ≤ R) :
    RegularEquation (localExtension w f R) (evenPotentialSlope (clippedLocalSource f R))
      (clippedLocalSource f R) := by
  apply (regularEquation_evenPotential ?_).const_add (w 0)
  exact h.continuous_source.comp (continuous_id.min continuous_const).continuousOn
    (fun r hr => ⟨le_min hr hR,min_le_right _ _⟩)

theorem LocalEquation.extension_agrees {R : ℝ} {w dw f : ℝ → ℝ}
    (h : LocalEquation R w dw f) (hR : 0 ≤ R) :
    ∀ r ∈ Icc 0 R, localExtension w f R r=w r := by
  have he := h.extension_regular hR
  have he0 : localExtension w f R 0=w 0 := by simp [localExtension,evenPotential,radialPotential]
  intro r hr
  have hflux (t : ℝ) (ht : t ∈ Icc 0 R) :
      radialMass (clippedLocalSource f R) t=radialMass f t := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le ht.1] at hz
    simp only [clippedLocalSource,min_eq_left (hz.2.trans ht.2)]
  have hdeq (t : ℝ) (ht : t ∈ Ioo 0 r) :
      evenPotentialSlope (clippedLocalSource f R) t=dw t := by
    apply mul_left_cancel₀ ht.1.ne'
    rw [he.flux ht.1.le,hflux t ⟨ht.1.le,ht.2.le.trans hr.2⟩,
      h.flux ⟨ht.1.le,ht.2.le.trans hr.2⟩]
  have hc : ContinuousOn (fun t => localExtension w f R t-w t) (Icc 0 r) :=
    (he.continuous.mono (fun _ ht => ht.1)).sub
      (h.continuous.mono (fun _ ht => ⟨ht.1,ht.2.trans hr.2⟩))
  have hd : ∀ t ∈ Ioo 0 r, HasDerivAt (fun t => localExtension w f R t-w t) 0 t := by
    intro t ht
    have hh := (he.derivative t ht.1.le).sub (h.derivative t ⟨ht.1.le,ht.2.le.trans hr.2⟩)
    convert! hh using 1
    rw [hdeq t ht,sub_self]
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 hc hd
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume 0 r)
  simp only [intervalIntegral.integral_zero,he0,sub_self,sub_zero] at hh
  exact sub_eq_zero.mp hh.symm

theorem LocalEquation.sub {R : ℝ} {w dw f v dv g : ℝ → ℝ}
    (h : LocalEquation R w dw f) (k : LocalEquation R v dv g) :
    LocalEquation R (fun r => w r-v r) (fun r => dw r-dv r) (fun r => f r-g r) where
  continuous := h.continuous.sub k.continuous
  continuous_slope := h.continuous_slope.sub k.continuous_slope
  continuous_source := h.continuous_source.sub k.continuous_source
  derivative := fun r hr => (h.derivative r hr).sub (k.derivative r hr)
  equation := by
    intro r hr
    convert! (h.equation r hr).sub (k.equation r hr) using 1
    ring

theorem local_pair_bound {R C H : ℝ} {D E dD dE f g : ℝ → ℝ}
    (hD : LocalEquation R D dD f) (hE : LocalEquation R E dE g)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hb : ∀ r ∈ Icc 0 R, |f r|+|g r| ≤ C*(|D r|+|E r|)+H) :
    |D R|+|E R| ≤ (|D 0|+|E 0|+R^2*H)*Real.exp (C*R^2) := by
  have hh := pair_forcing_bound (hD.extension_regular hR) (hE.extension_regular hR) hC hH hR (by
    intro r hr
    simp only [clippedLocalSource,min_eq_left hr.2,hD.extension_agrees hR r hr,hE.extension_agrees hR r hr]
    exact hb r hr)
  simpa only [hD.extension_agrees hR R ⟨hR,le_rfl⟩,hE.extension_agrees hR R ⟨hR,le_rfl⟩,
    hD.extension_agrees hR 0 ⟨le_rfl,hR⟩,hE.extension_agrees hR 0 ⟨le_rfl,hR⟩] using hh

end DiskRadialFamily
#print axioms DiskRadialFamily.LocalEquation.flux
#print axioms DiskRadialFamily.LocalEquation.extension_regular
#print axioms DiskRadialFamily.LocalEquation.extension_agrees
#print axioms DiskRadialFamily.local_pair_bound

