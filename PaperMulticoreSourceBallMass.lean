import PaperMulticoreActualScale
import PaperMulticoreSmallPower
import ReversePohozaevPhysicalMass
import FinitePowerSource

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open RadialPower.ReversePohozaev
local notation "Plane" => PlanarPDE.Plane

/-- Exact physical change of variables bounds a normalized source on a
fixed rescaled disk by the actual original total source mass. -/
theorem normalized_source_ball_bound {D : Domain} {w : Plane→ℝ}
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀x∈D.region,0<w x)
    {p q δ A B T S : ℝ} (hp : 0<p) (hq : 0<q) (hδ : 0<δ)
    (hA : 0<A) (hB : 0<B) (_hT : 0<T)
    (hbal : δ^2*q*B^p/A=1) {ξ : Plane}
    (hball : closedBall ξ (δ*T)⊆D.region)
    (hsource : (∫x in D.region,(w x)^p)≤S) :
    (∫y in closedBall (0:Plane) T,
      RadialPower.powerSource p (p*(w (ξ+δ • y)/B-1)))≤(q/A)*S := by
  have hi := domain_positive_power_integrable D hw hp
  have hdom : ball ξ (δ*T)⊆D.region := ball_subset_closedBall.trans hball
  have hI : (∫x in ball ξ (δ*T),(w x)^p)≤∫x in D.region,(w x)^p := by
    apply setIntegral_mono_set hi
    · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      exact Real.rpow_nonneg (hpos x hx).le _
    · exact Eventually.of_forall hdom
  have he := normalized_power_integral hp hδ hA hB hbal w ξ
    (fun x hx=>(hpos x (hdom hx)).le)
  have hratio : δ*T/δ=T := mul_div_cancel_left₀ _ hδ.ne'
  rw [hratio] at he
  rw [plane_closedBall_integral_eq_ball]
  have hid : (∫y in ball (0:Plane) T,RadialPower.powerSource p (p*(w (ξ+δ • y)/B-1)))=
      ∫y in ball (0:Plane) T,(1+p*(w (ξ+δ • y)/B-1)/p)^p := by
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    have hx : ξ+δ • y∈ball ξ (δ*T) := by
      have hyN : ‖y‖<T := by simpa only [mem_ball,dist_zero_right] using hy
      simp only [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
      exact mul_lt_mul_of_pos_left hyN hδ
    have hb : 0≤1+p*(w (ξ+δ • y)/B-1)/p := by
      have heq : 1+p*(w (ξ+δ • y)/B-1)/p=w (ξ+δ • y)/B := by field_simp; ring
      rw [heq]
      exact (div_pos (hpos _ (hdom hx)) hB).le
    exact congrArg (fun x:ℝ=>x^p) (max_eq_left hb)
  rw [hid,he]
  exact mul_le_mul_of_nonneg_left (hI.trans hsource) (div_pos hq hA).le

end PlanarArxiv.Multicore
