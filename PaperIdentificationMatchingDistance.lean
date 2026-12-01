import PaperIdentificationMatchingInverse
import PaperIdentificationExponentialAlgebra

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarArxiv.Multicore
open RadialPower RadialPower.Matching
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Quantitative comparison with any already chosen exact matching
branch, without reselecting a zero or requiring a nondegenerate configuration. -/
theorem matching_zero_exponential_distance {N:ℕ} {k₀ k₁ m l u:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    {R:Plane→ℝ} {G:Plane→Plane→ℝ} {K:Set (Fin N→Plane)}
    (hK:IsCompact K) (hR:∀ξ∈K,∀i,ContDiffAt ℝ 1 R (ξ i))
    (hG:∀ξ∈K,∀i j,i≠j → ContDiffAt ℝ 1 (fun y:Plane×Plane=>G y.1 y.2) (ξ i,ξ j))
    {p κ:ℕ→ℝ} (hp:Tendsto p atTop atTop) (hκ:∀ᶠn in atTop,κ n∈Icc k₀ k₁)
    (ξ:ℕ→Fin N→Plane) (hξ:∀ᶠn in atTop,ξ n∈K)
    (z w:ℕ→Fin N→ℝ×ℝ)
    (hz:∃C>0,∀ᶠn in atTop,‖z n‖≤C)
    (hw:∃C>0,∀ᶠn in atTop,‖w n‖≤C)
    (hzero:∀ᶠn in atTop,matchingSystem (p n) (κ n) R G (ξ n) (w n)=0)
    (hsmall:ExpSmall p (fun n=>‖matchingSystem (p n) (κ n) R G (ξ n) (z n)‖)) :
    ExpSmall p (fun n=>‖z n-w n‖) := by
  obtain ⟨Cz,hCz,hz⟩:=hz
  obtain ⟨Cw,hCw,hw⟩:=hw
  obtain ⟨P,hP,C,hC,hinv⟩:=original_matching_system_inverse hJ hk₀ hk
    (show 1≤1+Cz+Cw by linarith) hK hR hG
  apply (hsmall.mul_bounded hC (Eventually.of_forall (fun _=>by rw [abs_of_pos hC]))).mono
  filter_upwards [hp.eventually_ge_atTop P,hκ,hξ,hz,hw,hzero] with n hp hκ hξ hz hw hzero
  have hh:=hinv (p n) (κ n) hp hκ (ξ n) hξ (z n) (w n)
    (by linarith) (by linarith)
  simpa only [hzero,sub_zero,abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg hC.le (norm_nonneg _))] using hh

end PlanarArxiv.Multicore
