import SharpClosedDomainHessianCLM
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option autoImplicit false
set_option maxHeartbeats 7000000

noncomputable section

open Set Filter Metric Bornology
open scoped Topology ContDiff

namespace PlanarArxiv.SchauderBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "J" => (E [×1]→L[ℝ] ℝ)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X]

private theorem continuous_of_pointwise_operator_limit
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℕ → X →L[ℝ] F) (f : X → F)
    (hf : ∀ a : X, Tendsto (fun n => g n a) atTop (𝓝 (f a))) :
    Continuous f := by
  have hpoint : ∀ a : X, ∃ C : ℝ, ∀ n, ‖g n a‖ ≤ C := by
    intro a
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((Metric.tendsto_nhds.mp (hf a)) 1 zero_lt_one)
    have hfin : ∀ k : ℕ, ∃ C : ℝ, ∀ n < k, ‖g n a‖ ≤ C := by
      intro k
      induction k with
      | zero =>
          exact ⟨0, fun n hn => (Nat.not_lt_zero n hn).elim⟩
      | succ k ih =>
          obtain ⟨C, hC⟩ := ih
          refine ⟨max C ‖g k a‖, fun n hn => ?_⟩
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with h | h
          · exact (hC n h).trans (le_max_left _ _)
          · subst n
            exact le_max_right _ _
    obtain ⟨C, hC⟩ := hfin N
    refine ⟨max C (1 + ‖f a‖), fun n => ?_⟩
    rcases lt_or_ge n N with hn | hn
    · exact (hC n hn).trans (le_max_left _ _)
    · have hd : ‖g n a - f a‖ < 1 := by
        simpa only [dist_eq_norm] using hN n hn
      have ht := norm_add_le (g n a - f a) (f a)
      rw [sub_add_cancel] at ht
      exact (ht.trans (add_le_add hd.le le_rfl)).trans (le_max_right _ _)
  obtain ⟨C, hC⟩ := banach_steinhaus (g := g) hpoint
  have hb : IsBounded (Set.range g) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hC n
  have ht : Tendsto (fun n a => g n a) atTop (𝓝 f) :=
    tendsto_pi_nhds.mpr hf
  let L : X →L[ℝ] F := ContinuousLinearMap.ofTendstoOfBoundedRange f g ht hb
  exact L.continuous

variable {Ω : Set E}

/-- Pointwise continuity of the values in the data implies pointwise continuity
of the first within jet everywhere on the closure of the open set. -/
theorem closed_first_jet_continuous_of_values
    (hOmega : IsOpen Ω)
    (hUD : UniqueDiffOn ℝ (closure Ω))
    (u : X → E → ℝ)
    (hadd : ∀ a b : X, EqOn (u (a + b)) (u a + u b) (closure Ω))
    (hsmul : ∀ (t : ℝ) (a : X),
      EqOn (u (t • a)) (t • u a) (closure Ω))
    (hC : ∀ a : X, ContDiffOn ℝ 1 (u a) (closure Ω))
    (hvalue : ∀ x ∈ closure Ω, Continuous (fun a : X => u a x)) :
    ∀ x ∈ closure Ω, Continuous
      (fun a : X => iteratedFDerivWithin ℝ 1 (u a) (closure Ω) x) := by
  classical
  let V (x : E) (hx : x ∈ closure Ω) : X →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun a => u a x
          map_add' := fun a b => hadd a b hx
          map_smul' := fun t a => hsmul t a hx }
      cont := hvalue x hx }
  let L (x : E) (hx : x ∈ closure Ω) : X →ₗ[ℝ] J :=
    { toFun := fun a => iteratedFDerivWithin ℝ 1 (u a) (closure Ω) x
      map_add' := fun a b => by
        rw [iteratedFDerivWithin_congr (hadd a b) hx 1]
        exact iteratedFDerivWithin_add_apply (hC a x hx) (hC b x hx) hUD hx
      map_smul' := fun t a => by
        rw [iteratedFDerivWithin_congr (hsmul t a) hx 1]
        exact iteratedFDerivWithin_const_smul_apply (hC a x hx) hUD hx }
  have hinterior (x : E) (hx : x ∈ Ω) :
      Continuous (fun a : X => L x (subset_closure hx) a) := by
    have hxcl : x ∈ closure Ω := subset_closure hx
    have hn : closure Ω ∈ 𝓝 x :=
      mem_of_superset (hOmega.mem_nhds hx) subset_closure
    have hdir (v : Fin 1 → E) :
        Continuous (fun a : X => L x hxcl a v) := by
      let t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
      have ht : Tendsto t atTop (𝓝 0) := by
        simpa only [t] using tendsto_one_div_add_atTop_nhds_zero_nat
      have htne (n : ℕ) : t n ≠ 0 := by
        dsimp [t]
        positivity
      let y (n : ℕ) : E := x + t n • v 0
      have hy : Tendsto y atTop (𝓝 x) := by
        simpa only [y, zero_smul, add_zero] using
          (tendsto_const_nhds.add (ht.smul
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => v 0) atTop (𝓝 (v 0)))))
      let Q (n : ℕ) : X →L[ℝ] ℝ :=
        if hn' : y n ∈ Ω then
          (t n)⁻¹ • (V (y n) (subset_closure hn') - V x hxcl)
        else 0
      apply continuous_of_pointwise_operator_limit Q
      intro a
      have hd : HasFDerivAt (u a)
          (fderivWithin ℝ (u a) (closure Ω) x) x :=
        (((hC a).differentiableOn (by norm_num) x hxcl).hasFDerivWithinAt).hasFDerivAt hn
      have hpath : HasDerivAt (fun s : ℝ => x + s • v 0) (v 0) 0 := by
        simpa only [id_eq, one_smul] using
          (((hasDerivAt_id (0 : ℝ)).smul_const (v 0)).const_add x)
      have hd' : HasFDerivAt (u a)
          (fderivWithin ℝ (u a) (closure Ω) x) (x + (0 : ℝ) • v 0) := by
        simpa only [zero_smul, add_zero] using hd
      have hline : HasDerivAt (fun s : ℝ => u a (x + s • v 0))
          (fderivWithin ℝ (u a) (closure Ω) x (v 0)) 0 :=
        hd'.comp_hasDerivAt 0 hpath
      have htp : Tendsto t atTop (𝓝[≠] (0 : ℝ)) := by
        rw [nhdsWithin, tendsto_inf, tendsto_principal]
        exact ⟨ht, Eventually.of_forall fun n => htne n⟩
      have hs := (hasDerivAt_iff_tendsto_slope.mp hline).comp htp
      have heq : (fun n => slope (fun s : ℝ => u a (x + s • v 0)) 0 (t n))
          =ᶠ[atTop] fun n => Q n a := by
        filter_upwards [hy.eventually (hOmega.mem_nhds hx)] with n hn'
        change y n ∈ Ω at hn'
        simp [Q, hn', V, y, slope_def_module]
      have hj : L x hxcl a v = fderivWithin ℝ (u a) (closure Ω) x (v 0) := by
        change iteratedFDerivWithin ℝ 1 (u a) (closure Ω) x v = _
        exact iteratedFDerivWithin_one_apply (f:=u a) (hUD x hxcl) v
      rw [hj]
      exact hs.congr' heq
    let T : X →L[ℝ] J :=
      ContinuousLinearMap.ofSeqClosedGraph (g := L x hxcl) (by
        intro fn a B ha hB
        ext v
        have hev : Continuous (fun A : J => A v) := by
          exact continuous_eval_const v
        exact tendsto_nhds_unique ((hev.tendsto B).comp hB)
          (((hdir v).tendsto a).comp ha))
    exact T.continuous
  intro x hx
  obtain ⟨z, hz, hzx⟩ := mem_closure_iff_seq_limit.mp hx
  let G (n : ℕ) : X →L[ℝ] J :=
    { toLinearMap := L (z n) (subset_closure (hz n))
      cont := hinterior (z n) (hz n) }
  apply continuous_of_pointwise_operator_limit G
  intro a
  have hzc : Tendsto z atTop (𝓝[closure Ω] x) := by
    rw [nhdsWithin, tendsto_inf, tendsto_principal]
    exact ⟨hzx, Eventually.of_forall fun n => subset_closure (hz n)⟩
  have hc := (hC a).continuousOn_iteratedFDerivWithin le_rfl hUD
  exact (show Tendsto _ (𝓝[closure Ω] x) _ from hc x hx).comp hzc

end PlanarArxiv.SchauderBridge
