import ReducedVectorPohozaev
import Mathlib.Topology.MetricSpace.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

namespace RadialPower.ReducedEquations

local notation "E" => EuclideanSpace ℝ (Fin 2)

noncomputable section

open Set Filter
open scoped Topology

private theorem uniform_parameter_joint_continuous
    {T X Y : Type*} [TopologicalSpace T] [TopologicalSpace X] [MetricSpace Y]
    (g : T → X → Y)
    (hg : ∀ t, Continuous (g t))
    (hparam : ∀ t₀ : T, ∀ ε > 0,
      ∀ᶠ t in 𝓝 t₀, ∀ x, dist (g t x) (g t₀ x) < ε) :
    Continuous (fun s : T × X => g s.1 s.2) := by
  apply continuous_iff_continuousAt.mpr
  intro s₀
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have ht :
      ∀ᶠ s : T × X in 𝓝 s₀,
        ∀ x, dist (g s.1 x) (g s₀.1 x) < ε / 2 :=
    continuous_fst.continuousAt.tendsto.eventually
      (hparam s₀.1 (ε / 2) hhalf)
  have hx :
      ∀ᶠ s : T × X in 𝓝 s₀,
        dist (g s₀.1 s.2) (g s₀.1 s₀.2) < ε / 2 :=
    Metric.tendsto_nhds.mp
      ((hg s₀.1).continuousAt.comp continuous_snd.continuousAt).tendsto
      (ε / 2) hhalf
  filter_upwards [ht, hx] with s hst hsx
  calc
    dist (g s.1 s.2) (g s₀.1 s₀.2)
        ≤ dist (g s.1 s.2) (g s₀.1 s.2) +
            dist (g s₀.1 s.2) (g s₀.1 s₀.2) :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hst s.2) hsx
    _ = ε := by ring

theorem joint_value_fderiv_of_uniform_closed_C1
    {T : Type*} [TopologicalSpace T]
    {Ω : Set E} (hΩ : IsOpen Ω) (u : T → E → ℝ)
    (hC1 : ∀ t, ContDiffOn ℝ 1 (u t) (closure Ω))
    (hparam : ∀ t₀ : T, ∀ ε > 0, ∀ᶠ t in 𝓝 t₀,
      ∀ x ∈ closure Ω,
        |u t x - u t₀ x| +
          ‖fderivWithin ℝ (u t) (closure Ω) x -
            fderivWithin ℝ (u t₀) (closure Ω) x‖ < ε) :
    Continuous (fun s : T × Ω => u s.1 s.2) ∧
    Continuous (fun s : T × Ω => fderiv ℝ (u s.1) s.2) ∧
    Continuous (fun s : T × Ω => DeGiorgi.smoothGradField (u s.1) s.2) := by
  have hnhds (x : Ω) : closure Ω ∈ 𝓝 (x : E) :=
    Filter.mem_of_superset (hΩ.mem_nhds x.property) subset_closure
  have hAt (t : T) (x : Ω) : ContDiffAt ℝ 1 (u t) (x : E) :=
    (hC1 t x (subset_closure x.property)).contDiffAt (hnhds x)
  have hwithin (t : T) (x : Ω) :
      fderivWithin ℝ (u t) (closure Ω) (x : E) =
        fderiv ℝ (u t) (x : E) :=
    fderivWithin_of_mem_nhds (hnhds x)
  have hValue : Continuous (fun s : T × Ω => u s.1 s.2) := by
    refine uniform_parameter_joint_continuous
      (fun (t : T) (x : Ω) => u t (x : E)) ?_ ?_
    · intro t
      apply continuous_iff_continuousAt.mpr
      intro x
      exact (hAt t x).continuousAt.comp continuous_subtype_val.continuousAt
    · intro t₀ ε hε
      filter_upwards [hparam t₀ ε hε] with t ht
      intro x
      have h := ht x (subset_closure x.property)
      have hbound :
          |u t x - u t₀ x| < ε :=
        lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg _)) h
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hbound
  have hDerivative :
      Continuous (fun s : T × Ω => fderiv ℝ (u s.1) s.2) := by
    refine uniform_parameter_joint_continuous
      (fun (t : T) (x : Ω) => fderiv ℝ (u t) (x : E)) ?_ ?_
    · intro t
      apply continuous_iff_continuousAt.mpr
      intro x
      exact ((hAt t x).continuousAt_fderiv (by norm_num)).comp
        continuous_subtype_val.continuousAt
    · intro t₀ ε hε
      filter_upwards [hparam t₀ ε hε] with t ht
      intro x
      have h := ht x (subset_closure x.property)
      rw [hwithin t x, hwithin t₀ x] at h
      have hbound :
          ‖fderiv ℝ (u t) (x : E) - fderiv ℝ (u t₀) (x : E)‖ < ε :=
        lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) h
      simpa only [dist_eq_norm] using hbound
  refine ⟨hValue, hDerivative, ?_⟩
  unfold DeGiorgi.smoothGradField
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    (continuous_pi (fun i => hDerivative.clm_apply continuous_const))

end

end RadialPower.ReducedEquations
