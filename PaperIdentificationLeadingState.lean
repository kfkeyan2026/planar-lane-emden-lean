import PaperIdentificationMatchingInverse
import PaperIdentificationExponentialAlgebra

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace PlanarArxiv.Multicore
open RadialPower RadialPower.Matching
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A bounded actual approximate matching state has the full first-order
state expansion. The true radial block and actual uniform remainder
provide it without choosing another matching branch. -/
theorem matching_state_first_order {N:ℕ} {k₀ k₁ m l u:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    {R:Plane→ℝ} {G:Plane→Plane→ℝ} {K:Set (Fin N→Plane)}
    (hK:IsCompact K) (hR:∀ξ∈K,∀i,ContDiffAt ℝ 1 R (ξ i))
    (hG:∀ξ∈K,∀i j,i≠j → ContDiffAt ℝ 1 (fun y:Plane×Plane=>G y.1 y.2) (ξ i,ξ j))
    {p κ:ℕ→ℝ} (hp:Tendsto p atTop atTop) (hκ:∀ᶠn in atTop,κ n∈Icc k₀ k₁)
    (ξ:ℕ→Fin N→Plane) (hξ:∀ᶠn in atTop,ξ n∈K)
    (z:ℕ→Fin N→ℝ×ℝ) (hz:∃C>0,∀ᶠn in atTop,‖z n‖≤C)
    (hsmall:ExpSmall p (fun n=>‖matchingSystem (p n) (κ n) R G (ξ n) (z n)‖)) :
    ∃C>0,∀ᶠn in atTop,‖z n-leadingConfiguration (κ n) R G (ξ n)‖≤C/p n := by
  obtain ⟨S,hS,hz⟩:=hz
  obtain ⟨L,hL,hblock⟩:=actual_radial_block_inverse_norm_uniform hk₀ hk
  obtain ⟨P,A,hP,hA,hres⟩:=ExpansionParameterInterval.uniform_matching_residual_C1 hJ hk₀ hk
    (show 1≤1+S by linarith) hK hR hG
  have ht:=(hsmall.mul_p hp).tendsto_zero hp
  refine ⟨L*(A+1),by positivity,?_⟩
  filter_upwards [hp.eventually_ge_atTop P,hκ,hξ,hz,
    ht.eventually (gt_mem_nhds zero_lt_one)] with n hn hkn hxn hzn hsn
  have hpn:0<p n:=hP.trans_le hn
  have hsys:‖matchingSystem (p n) (κ n) R G (ξ n) (z n)‖≤1/p n:=by
    apply (le_div_iff₀ hpn).mpr
    nlinarith only [hsn.le]
  let B:=radialBlockFamily N (hk₀.trans_le hkn.1)
  let v:=z n-leadingConfiguration (κ n) R G (ξ n)
  have he:B v=matchingResidual (p n) (κ n) R G (ξ n) (z n)-
      matchingSystem (p n) (κ n) R G (ξ n) (z n):=by
    rw [matchingResidual,leadingMatchingSystem_eq_block (hk₀.trans_le hkn.1)]
    abel
  have hb:‖v‖≤L*‖B v‖:=by
    calc
      _ = ‖B.symm (B v)‖ := by rw [B.symm_apply_apply]
      _ ≤ ‖(B.symm:(Fin N→ℝ×ℝ)→L[ℝ](Fin N→ℝ×ℝ))‖*‖B v‖ :=
        (B.symm:(Fin N→ℝ×ℝ)→L[ℝ](Fin N→ℝ×ℝ)).le_opNorm _
      _ ≤ L*‖B v‖ := mul_le_mul_of_nonneg_right ((hblock _ hkn).2 N) (norm_nonneg _)
  have hr:‖matchingResidual (p n) (κ n) R G (ξ n) (z n)‖≤A/p n:=
    (hres _ _ hn hkn _ hxn _ (by linarith)).2.1
  apply hb.trans
  rw [he]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hr hsys)) hL.le).trans_eq (by ring)

end PlanarArxiv.Multicore
