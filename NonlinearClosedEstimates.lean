import NonlinearClosedData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace RadialPower.NonlinearFixedPoint
open Residual ProjectedLinear LinearInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)

def pairWeightedSize {Ω:Set E} (w:E→ℝ)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) : ℝ :=
  closedWeightedSize w z.1+closedWeightedSize w z.2

/-- Source order follows the coupled equation: the first source acts on psi,
and the second on phi. The correction pair itself is (phi,psi). -/
def closedNonlinearPair {Ω:Set E} (hb:Bornology.IsBounded Ω)
    (p q:ℝ) (hp:1 < p) (hq:1 < q) (b c:closure Ω →ᵇ ℝ)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) :
    (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ) :=
  (closedNonlinearRemainder hb p hp b z.2,closedNonlinearRemainder hb q hq c z.1)

theorem closed_pair_component_norms_le {Ω:Set E}
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) :
    ‖z.1‖+‖z.2‖ ≤ 2*‖z‖ := by
  have h1:=norm_fst_le z
  have h2:=norm_snd_le z
  linarith

/-- No new nonlinear estimate is postulated: the genuine original weighted
bounds transfer to the complete pair of continuous closed-domain functions.
The factor four accounts for the product max norm used by Lean. -/
theorem closed_nonlinear_pair_quadratic {Ω:Set E} (hb:Bornology.IsBounded Ω)
    {w:E→ℝ} {p q C C₀ r:ℝ} (hp:1 < p) (hq:1 < q) (hC:0 ≤ C)
    (b c:closure Ω →ᵇ ℝ)
    (hN:NonlinearRemainderEstimates Ω w (closedDatumExtension b) (closedDatumExtension c) p q C C₀)
    (hr:0 < r) (hrad:2*r ≤ C₀/p)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (hz:‖z‖ ≤ r) :
    pairWeightedSize w (closedNonlinearPair hb p q hp hq b c z) ≤ 4*C*p*‖z‖^2 := by
  have hsum:‖z.2‖+‖z.1‖ ≤ 2*r := by
    have hh:=closed_pair_component_norms_le z
    linarith
  have hh:=hN.quadratic (2*r) (by positivity) hrad
    (closedDatumExtension z.2) (closedDatumExtension z.1)
    (closedDatumExtension z.2).continuous.continuousOn
    (closedDatumExtension z.1).continuous.continuousOn
    (by simpa only [closedDatum_starGauge_one hb] using hsum)
  simp only [closedDatum_starGauge_one hb] at hh
  change closedWeightedSize w (closedNonlinearRemainder hb p hp b z.2)+
    closedWeightedSize w (closedNonlinearRemainder hb q hq c z.1) ≤ _
  rw [closedWeightedSize_remainder,closedWeightedSize_remainder]
  apply hh.trans
  have hs:‖z.2‖+‖z.1‖ ≤ 2*‖z‖ := by
    simpa only [add_comm] using closed_pair_component_norms_le z
  have hs2:=sq_le_sq₀ (by positivity : 0 ≤ ‖z.2‖+‖z.1‖)
    (by positivity : 0 ≤ 2*‖z‖) |>.mpr hs
  have ht:=mul_le_mul_of_nonneg_left hs2 (mul_nonneg hC (by linarith : 0 ≤ p))
  nlinarith [ht]

theorem closed_nonlinear_pair_lipschitz {Ω:Set E} (hb:Bornology.IsBounded Ω)
    {w:E→ℝ} {p q C C₀ r:ℝ} (hp:1 < p) (hq:1 < q) (hC:0 ≤ C)
    (b c:closure Ω →ᵇ ℝ)
    (hN:NonlinearRemainderEstimates Ω w (closedDatumExtension b) (closedDatumExtension c) p q C C₀)
    (hr:0 < r) (hrad:2*r ≤ C₀/p)
    (z z':(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (hz:‖z‖ ≤ r) (hz':‖z'‖ ≤ r) :
    pairWeightedSize w (closedNonlinearPair hb p q hp hq b c z-
      closedNonlinearPair hb p q hp hq b c z') ≤ 4*C*p*r*‖z-z'‖ := by
  have hsum (u:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (hu:‖u‖ ≤ r) :
      starGauge Ω (fun _=>1) (closedDatumExtension u.2)+
        starGauge Ω (fun _=>1) (closedDatumExtension u.1) ≤ 2*r := by
    rw [closedDatum_starGauge_one hb,closedDatum_starGauge_one hb]
    have hh:=closed_pair_component_norms_le u
    linarith
  have hh:=hN.lipschitz (2*r) (by positivity) hrad
    (closedDatumExtension z.2) (closedDatumExtension z.1)
    (closedDatumExtension z'.2) (closedDatumExtension z'.1)
    (closedDatumExtension z.2).continuous.continuousOn
    (closedDatumExtension z.1).continuous.continuousOn
    (closedDatumExtension z'.2).continuous.continuousOn
    (closedDatumExtension z'.1).continuous.continuousOn (hsum z hz) (hsum z' hz')
  simp only [closedDatum_starGauge_sub hb] at hh
  change closedWeightedSize w (closedNonlinearRemainder hb p hp b z.2-closedNonlinearRemainder hb p hp b z'.2)+
    closedWeightedSize w (closedNonlinearRemainder hb q hq c z.1-closedNonlinearRemainder hb q hq c z'.1) ≤ _
  rw [closedWeightedSize_remainder_sub,closedWeightedSize_remainder_sub]
  apply hh.trans
  have hs:‖z.2-z'.2‖+‖z.1-z'.1‖ ≤ 2*‖z-z'‖ := by
    simpa only [Prod.fst_sub,Prod.snd_sub,add_comm] using closed_pair_component_norms_le (z-z')
  have ht:=mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ C*p*(2*r))
  nlinarith [ht]

end RadialPower.NonlinearFixedPoint
