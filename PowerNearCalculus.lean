import LogQuotientAnalytic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

theorem logQuotient_compact_jet_bound (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n ≤ N, ∀ t ∈ Icc (-1/2:ℝ) (1/2),
      ‖iteratedFDeriv ℝ n logQuotient t‖ ≤ C := by
  have hb : ∀ n : ℕ, ∃ C : ℝ, ∀ t ∈ Icc (-1/2:ℝ) (1/2),
      ‖iteratedFDeriv ℝ n logQuotient t‖ ≤ C := by
    intro n
    have hc : ContinuousOn (fun t => ‖iteratedFDeriv ℝ n logQuotient t‖)
        (Icc (-1/2:ℝ) (1/2)) := by
      intro t ht
      exact ((logQuotient_analytic (by linarith [ht.1])).contDiffAt (n := (n:ℕ∞ω))
        |>.continuousAt_iteratedFDeriv le_rfl).norm.continuousWithinAt
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hc
    exact ⟨C, fun t ht => hC ⟨t, ht, rfl⟩⟩
  choose B hB using hb
  refine ⟨1 + ∑ n ∈ Finset.range (N+1), |B n|, ?_, ?_⟩
  · have hs : 0 ≤ ∑ n ∈ Finset.range (N+1), |B n| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  · intro n hn t ht
    have hm : n ∈ Finset.range (N+1) := Finset.mem_range.mpr (by omega)
    have hs := Finset.single_le_sum (fun i (_ : i ∈ Finset.range (N+1)) => abs_nonneg (B i)) hm
    exact (hB n t ht).trans ((le_abs_self _).trans (by linarith))

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem norm_iteratedFDeriv_comp_at_le {n : ℕ} {f : E → F} {g : F → G}
    {x : E} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x))
    {C D : ℝ} (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D^i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * D^n := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨v, hv, hgv⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨v', hv'v, hv'open, hfx⟩ := mem_nhds_iff.mp hv
  obtain ⟨u', hu'sub, hu'open, hxu'⟩ :=
    mem_nhds_iff.mp (inter_mem hu (hf.continuousAt.preimage_mem_nhds (hv'open.mem_nhds hfx)))
  have hmaps : MapsTo f u' v' := fun y hy => (hu'sub hy).2
  have hb := norm_iteratedFDerivWithin_comp_le (hgv.mono hv'v)
    (hfu.mono (fun y hy => (hu'sub hy).1)) (le_refl (n:ℕ∞ω))
    hv'open.uniqueDiffOn hu'open.uniqueDiffOn hmaps hxu'
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i hv'open hfx]; exact hC i hi)
    (fun i hi hin => by rw [iteratedFDerivWithin_of_isOpen i hu'open hxu']; exact hD i hi hin)
  rwa [iteratedFDerivWithin_of_isOpen n hu'open hxu'] at hb

theorem norm_iteratedFDeriv_mul_at_le {n : ℕ} {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤
      ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ) *
        ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n-i) g x‖ := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨v, hv, hgv⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨w, hw, hwo, hxw⟩ := mem_nhds_iff.mp (inter_mem hu hv)
  have hb := norm_iteratedFDerivWithin_mul_le
    (hfu.mono (fun y hy => (hw hy).1)) (hgv.mono (fun y hy => (hw hy).2))
    hwo.uniqueDiffOn hxw (le_refl (n:ℕ∞ω))
  simpa only [iteratedFDerivWithin_of_isOpen _ hwo hxw] using hb

end RadialPower

#print axioms RadialPower.logQuotient_compact_jet_bound
#print axioms RadialPower.norm_iteratedFDeriv_comp_at_le
#print axioms RadialPower.norm_iteratedFDeriv_mul_at_le
