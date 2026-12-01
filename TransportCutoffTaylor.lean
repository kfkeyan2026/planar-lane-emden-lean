import TransportAnnularCutoff
import TransportCompactTwoJetTaylor

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.Transport
open ProjectionSpatial

/-- Restricting only the initial parameter preserves all local data at zero. -/
def cutoffInitialFamily (F:ℝ → Plane → ℝ) (ξ:Plane) (d:ℝ) (hd:0<d) (η:ℝ)
    (h:ℝ) (x:Plane) : ℝ :=
  exteriorCutoff ξ d hd x * (if |h|≤η then F h x else F 0 x)

/-- A genuine annular quadratic two-jet error yields a global cutoff
family and its compact-uniform C2 Taylor error. The inner ball is handled
by the literal zero cutoff, so no regularity at the pole is assumed. -/
theorem cutoff_initial_two_jet_taylor
    (F:ℝ → Plane → ℝ) (D:Plane → ℝ) (ξ:Plane) (d η:ℝ) (hd:0<d) (hη:0<η)
    (hF:∀h:ℝ,|h|≤η → ∀x:Plane,d/4≤‖x-ξ‖ → ContDiffAt ℝ 2 (F h) x)
    (hF0:∀x:Plane,d/4≤‖x-ξ‖ → ContDiffAt ℝ 3 (F 0) x)
    (hD:∀x:Plane,d/4≤‖x-ξ‖ → ContDiffAt ℝ 2 D x)
    (hT:∀R:ℝ,∃B:ℝ,0<B ∧ ∀h:ℝ,|h|≤η → ∀x:Plane,d/4≤‖x-ξ‖ → ‖x-ξ‖≤R → 
      ∀n:ℕ,n≤2 → ‖iteratedFDeriv ℝ n (fun y=>F h y-F 0 y-h*D y) x‖≤B*h^2) :
    let G:=cutoffInitialFamily F ξ d hd η
    let V:=fun x=>exteriorCutoff ξ d hd x*D x
    (∀h,ContDiff ℝ 2 (G h)) ∧ ContDiff ℝ 3 (G 0) ∧ ContDiff ℝ 2 V ∧
    ∀K:Set Plane,IsCompact K → ∀ε:ℝ,0<ε → ∀ᶠ h in 𝓝 (0:ℝ),∀x∈K,∀n:ℕ,n≤2 → 
      ‖iteratedFDeriv ℝ n (fun y=>G h y-G 0 y-h*V y) x‖≤ε*|h| := by
  dsimp only
  have h0 : |(0:ℝ)|≤η := by simpa using hη.le
  have hG0 : cutoffInitialFamily F ξ d hd η 0 =
      (fun x=>exteriorCutoff ξ d hd x*F 0 x) := by
    funext x
    simp only [cutoffInitialFamily,if_pos h0]
  have hg (h:ℝ) : ContDiff ℝ 2 (cutoffInitialFamily F ξ d hd η h) := by
    by_cases hh:|h|≤η
    · have heq : cutoffInitialFamily F ξ d hd η h =
          (fun x=>exteriorCutoff ξ d hd x*F h x) := by
        funext x
        simp only [cutoffInitialFamily,if_pos hh]
      rw [heq]
      exact exterior_product_annular_contDiff hd (hF h hh)
    · have heq : cutoffInitialFamily F ξ d hd η h =
          (fun x=>exteriorCutoff ξ d hd x*F 0 x) := by
        funext x
        simp only [cutoffInitialFamily,if_neg hh]
      rw [heq]
      exact exterior_product_annular_contDiff hd (hF 0 h0)
  refine ⟨hg,?_,exterior_product_annular_contDiff hd hD,?_⟩
  · rw [hG0]
    exact exterior_product_annular_contDiff hd hF0
  intro K hK ε hε
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn : ContinuousOn (id:Plane → Plane) K)
  let S:=R+‖ξ‖
  have hxS (x:Plane) (hx:x∈K) : ‖x-ξ‖≤S :=
    (norm_sub_le x ξ).trans (add_le_add (hR x hx) le_rfl)
  obtain ⟨B,hB,hraw⟩ := hT S
  obtain ⟨C,hC,hcut⟩ := exterior_product_annular_jets 2 d hd S
  have hnearη : ∀ᶠ h:ℝ in 𝓝 0,|h|≤η := by
    filter_upwards [Ioo_mem_nhds (show -η<(0:ℝ) by linarith) hη] with h hh
    exact (abs_lt.mpr hh).le
  have hnearε : ∀ᶠ h:ℝ in 𝓝 0,|h|≤ε/(C*B) := by
    have he : 0<ε/(C*B) := by positivity
    filter_upwards [Ioo_mem_nhds (show -(ε/(C*B))<(0:ℝ) by linarith) he] with h hh
    exact (abs_lt.mpr hh).le
  filter_upwards [hnearη,hnearε] with h hh hsmall
  have heq : (fun y=>cutoffInitialFamily F ξ d hd η h y-
      cutoffInitialFamily F ξ d hd η 0 y-h*(exteriorCutoff ξ d hd y*D y)) =
      (fun y=>exteriorCutoff ξ d hd y*(F h y-F 0 y-h*D y)) := by
    funext y
    simp only [cutoffInitialFamily,if_pos hh,if_pos h0]
    ring
  have hreg (x:Plane) (hx:d/4≤‖x-ξ‖) :
      ContDiffAt ℝ 2 (fun y=>F h y-F 0 y-h*D y) x :=
    ((hF h hh x hx).sub (hF 0 h0 x hx)).sub (contDiffAt_const.mul (hD x hx))
  have hb := (hcut ξ _ (B*h^2) (by positivity) hreg (hraw h hh)).2
  intro x hx n hn
  rw [heq]
  have hsq : h^2=|h| *|h| := by rw [←sq_abs]; ring
  calc
    _ ≤ C*(B*h^2) := hb x (hxS x hx) n hn
    _ = (C*B*|h|)*|h| := by rw [hsq]; ring
    _ ≤ ε*|h| := mul_le_mul_of_nonneg_right
      (by nlinarith [(le_div_iff₀ (mul_pos hC hB)).mp hsmall]) (abs_nonneg h)

end RadialPower.Transport


