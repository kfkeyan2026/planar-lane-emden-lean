import TransportLogTailBounds
import FiniteTailParameterPowerBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.Transport

theorem parameter_negativeLogTail_two_jet
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m : ℝ} (hm : 2 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 ≤ D → ∀ S : Set H,
      IsOpen S → Convex ℝ S → ∀ F : H → ℝ → ℝ,
      (∀ t ≥ 1, ContDiffOn ℝ 2 (fun x => F x t) S) →
      (∀ n ≤ 1, ∀ x ∈ S, ∀ v,
        ContinuousOn (fun t => iteratedFDeriv ℝ n (fun y => F y t) x v) (Ici 1)) →
      (∀ n ≤ 2, ∀ t ≥ 1, ∀ x ∈ S,
        ‖iteratedFDeriv ℝ n (fun y => F y t) x‖ ≤ D*t^(-m)) →
      ∀ x ∈ S, ∀ v : H, ‖v‖ ≤ 1 →
      (∀ r ≥ 1, fderiv ℝ (fun y => negativeLogTail (F y) r) x v =
        negativeLogTail (fun t => fderiv ℝ (fun y => F y t) x v) r) ∧
      ContDiffOn ℝ 2 (fun r => fderiv ℝ (fun y => negativeLogTail (F y) r) x v) (Ioi 1) ∧
      ∀ r > 1, ∀ j : ℕ, j ≤ 2 →
        |iteratedDeriv j (fun r => fderiv ℝ (fun y => negativeLogTail (F y) r) x v) r| ≤
          C*D*r^(2-m-(j:ℝ)) := by
  obtain ⟨C,hC,hRadial⟩ := negativeLogTail_uniform_two_jet hm
  obtain ⟨_A,_hA,hParameter⟩ := parameter_tail_power_jets (H:=H) (E:=ℝ) hm
  refine ⟨C,hC,?_⟩
  intro D hD S hS hconv F hreg hcont hb x hx v hv
  let g := fun t => fderiv ℝ (fun y => F y t) x v
  have hgc : ContinuousOn g (Ici 1) := by
    simpa only [iteratedFDeriv_one_apply,g] using hcont 1 le_rfl x hx (fun _ => v)
  have hgb : ∀ t ≥ 1, |g t| ≤ D*t^(-m) := by
    intro t ht
    have hdf := hb 1 (by omega) t ht x hx
    rw [norm_iteratedFDeriv_one] at hdf
    calc
      |g t| ≤ ‖fderiv ℝ (fun y => F y t) x‖ * ‖v‖ :=
        (fderiv ℝ (fun y => F y t) x).le_opNorm v
      _ ≤ ‖fderiv ℝ (fun y => F y t) x‖ * 1 :=
        mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ ≤ D*t^(-m) := by simpa only [mul_one] using hdf
  have heq (r : ℝ) (hr : 1 ≤ r) :
      fderiv ℝ (fun y => negativeLogTail (F y) r) x v = negativeLogTail g r := by
    have hkernel := hParameter 1 D hD S hS hconv F hreg hcont hb r hr
      (fun t => t*Real.log (t/r)) (Or.inl rfl)
    have hid := (hkernel.2 1 le_rfl x hx).1 (fun _ => v)
    simp only [iteratedFDeriv_one_apply,smul_eq_mul] at hid
    unfold negativeLogTail
    change (fderiv ℝ (-(fun y => ∫ t in Ioi r,t*Real.log (t/r)*F y t)) x) v = _
    rw [fderiv_neg]
    change -(fderiv ℝ (fun y => ∫ t in Ioi r,t*Real.log (t/r)*F y t) x v) = _
    rw [hid.2]
  have htwo := hRadial D hD g hgc hgb
  refine ⟨heq,htwo.1.congr (fun r hr => heq r hr.le),?_⟩
  intro r hr j hj
  have he : (fun r => fderiv ℝ (fun y => negativeLogTail (F y) r) x v) =ᶠ[𝓝 r]
      negativeLogTail g := by
    filter_upwards [Ioi_mem_nhds hr] with z hz
    exact heq z hz.le
  rw [he.iteratedDeriv_eq j]
  exact htwo.2 r hr j hj

end RadialPower.Transport
