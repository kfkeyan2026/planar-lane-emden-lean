import PaperMulticorePlanarLogUpper

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PlanarArxiv.Multicore
open RadialPower.ReversePohozaev
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A bounded source with enough mass inside one fixed ball has the
stated logarithmic upper decay. The constant precedes the source and
its support radius; no uniform logarithmic moment is required. -/
theorem centered_log_decay_from_core_mass {M B R : ℝ}
    (hM : 0≤M) (hB : 0≤B) (hR : 0≤R) :
    ∃C≥0,∀{f:Plane→ℝ},Integrable f→(∀z,0≤f z)→(∀z,f z≤M)→
      (∫z,f z)≤B→∀{D m:ℝ},0≤D→(∀z,D<‖z‖→f z=0)→
      2*Real.pi*m≤2*(∫z in closedBall (0:Plane) R,f z)-(∫z,f z)→
      ∀x:Plane,2*(R+1)≤‖x‖→
        (1/(2*Real.pi))*(∫z,(Real.log ‖z‖-Real.log ‖x-z‖)*f z)≤C-m*Real.log (1+‖x‖) := by
  let K := ∫z:ℂ,negativeLogKernel z
  let C := (B*Real.log (4*(1+R))+B*Real.log 2+M*K)/(2*Real.pi)
  have hlogR : 0≤Real.log (4*(1+R)) := Real.log_nonneg (by linarith)
  have hlog2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hK : 0≤K := integral_nonneg negativeLogKernel_nonneg
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro f hi hn hb hmass D m hD hs hcore x hx
  have hupper := planar_renormalized_potential_upper hi hM hn hb hR x hx
  have hcenter := (centered_log_integral_le_renormalized hi hM hD hn hb hs x).2
  let A := ∫z,f z
  let I := ∫z in closedBall (0:Plane) R,f z
  have hI0 : 0≤I := integral_nonneg hn
  have hIA : I≤A := setIntegral_le_integral hi (Eventually.of_forall hn)
  have hIB : I≤B := hIA.trans hmass
  have hAB : A-I≤B := by linarith
  have hconstant : (I*Real.log (4*(1+R))+(A-I)*Real.log 2+M*K)/(2*Real.pi)≤C := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [mul_le_mul_of_nonneg_right hIB hlogR,mul_le_mul_of_nonneg_right hAB hlog2]
  have hcoef : m≤(2*I-A)/(2*Real.pi) := by
    apply (le_div_iff₀ (by positivity : 0<2*Real.pi)).mpr
    simpa only [mul_comm] using hcore
  have hleading := mul_le_mul_of_nonneg_right hcoef (Real.log_nonneg (by simp : 1≤1+‖x‖))
  apply hcenter.trans (hupper.trans ?_)
  change -(2*I-A)/(2*Real.pi)*Real.log (1+‖x‖)+
    (I*Real.log (4*(1+R))+(A-I)*Real.log 2+M*K)/(2*Real.pi)≤C-m*Real.log (1+‖x‖)
  rw [neg_div,neg_mul]
  linarith

end PlanarArxiv.Multicore
