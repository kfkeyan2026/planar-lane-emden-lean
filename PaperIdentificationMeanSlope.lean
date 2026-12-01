import CoreGlobalMeanValueCalculus
import PaperMulticoreSourceFirstJets

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open RadialPower RadialPower.Residual

/-- The actual normalized mean-value coefficient, including crossings of
the positive-part threshold. The first argument is the radial value. -/
def normalizedMeanSlope (p b a:ℝ) : ℝ :=
  ∫t in (0:ℝ)..1,(max (1+(b+t*(a-b))/p) 0)^(p-1)

theorem normalizedMeanSlope_eq_physical {p:ℝ} (hp:1<p) (b a:ℝ) :
    normalizedMeanSlope p b a=CoreGlobal.meanValuePotential p (1+b/p) ((a-b)/p)/p := by
  unfold normalizedMeanSlope CoreGlobal.meanValuePotential
  rw [intervalIntegral.integral_const_mul]
  have he : (fun t:ℝ=>max (1+b/p+t*((a-b)/p)) 0 ^ (p-1)) =
      (fun t:ℝ=>max (1+(b+t*(a-b))/p) 0 ^ (p-1)) := by
    funext t
    congr 2
    ring
  rw [he]
  rw [mul_div_cancel_left₀ _ (show p≠0 by linarith)]

theorem normalizedMeanSlope_mul {p:ℝ} (hp:1<p) (b a:ℝ) :
    normalizedMeanSlope p b a*(a-b)=powerSource p a-powerSource p b := by
  have hh := CoreGlobal.meanValuePotential_mul hp (1+b/p) ((a-b)/p)
  have he : 1+b/p+(a-b)/p=1+a/p := by ring
  rw [he] at hh
  rw [normalizedMeanSlope_eq_physical hp]
  change _=(max (1+a/p) 0)^p-(max (1+b/p) 0)^p
  convert hh using 1
  ring

theorem normalizedMeanSlope_continuous {p:ℝ} (hp:1<p) :
    Continuous (fun z:ℝ×ℝ=>normalizedMeanSlope p z.1 z.2) := by
  have he : (fun z:ℝ×ℝ=>normalizedMeanSlope p z.1 z.2) =
      (fun z:ℝ×ℝ=>CoreGlobal.meanValuePotential p (1+z.1/p) ((z.2-z.1)/p)/p) :=
    funext (fun z=>normalizedMeanSlope_eq_physical hp z.1 z.2)
  rw [he]
  have hc : Continuous (fun z:ℝ×ℝ=>(1+z.1/p,(z.2-z.1)/p)) := by fun_prop
  exact ((CoreGlobal.meanValuePotential_continuous hp).comp hc).div_const p

theorem normalizedMeanSlope_nonnegative {p:ℝ} (hp:1<p) (b a:ℝ) :
    0≤normalizedMeanSlope p b a := by
  rw [normalizedMeanSlope_eq_physical hp]
  exact div_nonneg (CoreGlobal.meanValuePotential_nonneg hp _ _) (by linarith)

theorem powerSource_slope_monotone {p:ℝ} (hp:1<p) :
    Monotone (fun z:ℝ=>(max (1+z/p) 0)^(p-1)) := by
  intro a b hab
  apply Real.rpow_le_rpow (le_max_right _ _)
  · apply max_le_max _ le_rfl
    have hh := div_le_div_of_nonneg_right hab (show 0≤p by linarith)
    linarith
  · linarith

/-- The mean coefficient lies between the endpoint slopes. This avoids
any differentiability assumption on the functions of the spatial point. -/
theorem normalizedMeanSlope_sandwich {p:ℝ} (hp:1<p) (b a:ℝ) :
    min ((max (1+b/p) 0)^(p-1)) ((max (1+a/p) 0)^(p-1))≤normalizedMeanSlope p b a ∧
    normalizedMeanSlope p b a ≤ max ((max (1+b/p) 0)^(p-1)) ((max (1+a/p) 0)^(p-1)) := by
  let f := fun z:ℝ=>(max (1+z/p) 0)^(p-1)
  have hfm : Monotone f := powerSource_slope_monotone hp
  have hfc : Continuous f :=
    ((continuous_const.add (continuous_id.div_const p)).max continuous_const).rpow_const
      (fun _=>Or.inr (by linarith : 0≤p-1))
  have hc : Continuous (fun t:ℝ=>f (b+t*(a-b))) := hfc.comp (by fun_prop)
  have hi := hc.intervalIntegrable (μ:=volume) 0 1
  have hb : ∀t∈Icc (0:ℝ) 1,min (f b) (f a)≤f (b+t*(a-b)) ∧
      f (b+t*(a-b)) ≤ max (f b) (f a) := by
    intro t ht
    rcases le_total b a with hba|hab
    · have hx : b≤b+t*(a-b) ∧ b+t*(a-b)≤a := by constructor <;> nlinarith [ht.1,ht.2]
      exact ⟨(min_le_left _ _).trans (hfm hx.1),(hfm hx.2).trans (le_max_right _ _)⟩
    · have hx : a≤b+t*(a-b) ∧ b+t*(a-b)≤b := by constructor <;> nlinarith [ht.1,ht.2]
      exact ⟨(min_le_right _ _).trans (hfm hx.1),(hfm hx.2).trans (le_max_left _ _)⟩
  have hlo := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    (show IntervalIntegrable (fun _:ℝ=>min (f b) (f a)) volume 0 1 from intervalIntegrable_const)
    hi (fun t ht=>(hb t ht).1)
  have hup := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    hi (show IntervalIntegrable (fun _:ℝ=>max (f b) (f a)) volume 0 1 from intervalIntegrable_const)
    (fun t ht=>(hb t ht).2)
  simpa only [normalizedMeanSlope,intervalIntegral.integral_const,sub_zero,one_smul] using And.intro hlo hup

theorem normalizedMeanSlope_error {p:ℝ} (hp:1<p) (b a L:ℝ) :
    |normalizedMeanSlope p b a-L|≤
      max (|(max (1+b/p) 0)^(p-1)-L|) (|(max (1+a/p) 0)^(p-1)-L|) := by
  obtain ⟨hlo,hup⟩ := normalizedMeanSlope_sandwich hp b a
  apply abs_le.mpr
  constructor
  · have h1 := (abs_le.mp ((le_max_left _ _):
      |(max (1+b/p) 0)^(p-1)-L| ≤ max |(max (1+b/p) 0)^(p-1)-L| |(max (1+a/p) 0)^(p-1)-L|)).1
    have h2 := (abs_le.mp ((le_max_right _ _):
      |(max (1+a/p) 0)^(p-1)-L| ≤ max |(max (1+b/p) 0)^(p-1)-L| |(max (1+a/p) 0)^(p-1)-L|)).1
    have hh := le_min (show L-max |(max (1+b/p) 0)^(p-1)-L| |(max (1+a/p) 0)^(p-1)-L|≤
      (max (1+b/p) 0)^(p-1) by linarith) (show L-max |(max (1+b/p) 0)^(p-1)-L| |(max (1+a/p) 0)^(p-1)-L|≤
      (max (1+a/p) 0)^(p-1) by linarith)
    linarith
  · have h1 := (abs_le.mp ((le_max_left _ _):
      |(max (1+b/p) 0)^(p-1)-L| ≤ max |(max (1+b/p) 0)^(p-1)-L| |(max (1+a/p) 0)^(p-1)-L|)).2
    have h2 := (abs_le.mp ((le_max_right _ _):
      |(max (1+a/p) 0)^(p-1)-L| ≤ max |(max (1+b/p) 0)^(p-1)-L| |(max (1+a/p) 0)^(p-1)-L|)).2
    have hh := max_le (show (max (1+b/p) 0)^(p-1)≤L+max |(max (1+b/p) 0)^(p-1)-L| |(max (1+a/p) 0)^(p-1)-L| by linarith)
      (show (max (1+a/p) 0)^(p-1)≤L+max |(max (1+b/p) 0)^(p-1)-L| |(max (1+a/p) 0)^(p-1)-L| by linarith)
    linarith

end PlanarArxiv.Multicore
