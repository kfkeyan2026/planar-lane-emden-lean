import TransportUniformTailMixed
import ProjectionPhysicalFourthRemainder

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.Transport
open ProjectionCell ProjectionTail ProjectionSpatial
local notation "V2" => EuclideanSpace ℝ (Fin 2)

/-- Actual initial-parameter derivatives of the physical tail have two
true spatial jets with the original exponentially small scale. -/
theorem uniform_physical_initial_tail_two_jets {k₀ k₁ m l u d R B : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hd : 0 < d) (hB : 0 ≤ B) :
    ∃ P C : ℝ,0<P ∧ 0<C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ B →
      ∀ ξ x : V2,d ≤ ‖x-ξ‖ → ‖x-ξ‖ ≤ R →
      let L := p*concentrationRate κ+ell
      let δ := Real.exp (-L)
      let eps := Real.exp (-(p*concentrationRate κ))
      let U := fun y : V2 => (amplitudeU p (κ*p) L/(κ*p))*
        deriv (fun τ => originalValueTailU (p,(κ,τ)) (‖y-ξ‖/δ)) s
      let V := fun y : V2 => (amplitudeV p (κ*p) L/p)*
        deriv (fun τ => originalValueTailV (p,(κ,τ)) (‖y-ξ‖/δ)) s
      ContDiffAt ℝ 2 U x ∧ ContDiffAt ℝ 2 V x ∧
      ∀ n≤2,‖iteratedFDeriv ℝ n U x‖+‖iteratedFDeriv ℝ n V x‖≤C*eps^(m-2)/p := by
  obtain ⟨P₀,D,hP₀,hD,hraw⟩ :=
    ExpansionParameterInterval.uniform_original_tail_initial_two_jet hJ hk₀ hk hm
  obtain ⟨K,hK,hcomp⟩ := radial_composition_finite_jets (R:=R) hd hm 2
  obtain ⟨P₁,_B,A,hP₁,_hBA,hA,hamp⟩ :=
    actual_amplitudes_uniform_prefactors hk₀ hk (show (0:ℝ)≤1/2 by norm_num) hB
  have hlow : 0 < k₀/(2*(1+k₁)) := by have hk₁ := hk₀.trans_le hk; positivity
  obtain ⟨P₂,hP₂,hscale⟩ := uniform_physical_scale_small (E := B) hlow (half_pos hd)
  refine ⟨max P₀ (max P₁ P₂),2*A*K*D*Real.exp ((m-2)*B),
    (zero_lt_one.trans hP₀).trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ s ell hp hκ hs hell ξ x hdx hxR
  have hp₀ := (le_max_left P₀ (max P₁ P₂)).trans hp
  have hp₁ := (le_max_left P₁ P₂).trans ((le_max_right P₀ (max P₁ P₂)).trans hp)
  have hp₂ := (le_max_right P₁ P₂).trans ((le_max_right P₀ (max P₁ P₂)).trans hp)
  obtain ⟨hp1,hq1,_hstart,hU,hV,_hid,hjets⟩ := hraw p κ s hp₀ hκ hs
  let L := p*concentrationRate κ+ell
  let δ := Real.exp (-L)
  let eps := Real.exp (-(p*concentrationRate κ))
  let dU := fun r => deriv (fun τ => originalValueTailU (p,(κ,τ)) r) s
  let dV := fun r => deriv (fun τ => originalValueTailV (p,(κ,τ)) r) s
  obtain ⟨_hlow,hlam,hupper⟩ := concentrationRate_compact_bounds hk₀ hκ
  obtain ⟨hδ,hδd⟩ := hscale p (concentrationRate κ) ell hp₂ hlam hell
  have hδd' : δ < d := hδd.trans_lt (by linarith)
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < κ*p := zero_lt_one.trans hq1
  obtain ⟨_hp,_hq,hAU,hAV,_hUB,_hVB,hUA,hVA⟩ := hamp p κ (concentrationRate κ) ell hp₁ hκ hupper hell
  have one (f : ℝ → ℝ) (hf : ContDiffOn ℝ 2 f (Ioi 1))
      (hj : ∀ r>1,∀ n≤2,|iteratedDeriv n f r|≤D*r^(2-m-(n:ℝ))) :
      ContDiffAt ℝ 2 (fun y : V2 => f (‖y-ξ‖/δ)) x ∧
      ∀ n≤2,‖iteratedFDeriv ℝ n (fun y : V2 => f (‖y-ξ‖/δ)) x‖ ≤ K*(D*δ^(m-2)) := by
    apply hcomp (fun t => f (t/δ)) (D*δ^(m-2)) (by positivity) _ ξ x hdx hxR
    intro r hr _hrR
    have hrd : 1 < r/δ := (lt_div_iff₀ hδ).mpr (by linarith)
    have hc := (hf (r/δ) hrd).contDiffAt (isOpen_Ioi.mem_nhds hrd)
    simpa only [mul_assoc] using local_scalar_rescaling 2 hδ (hd.trans_le hr) hc (hj _ hrd)
  have hu := one dU hU (fun r hr n hn =>
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hjets r hr n hn))
  have hv := one dV hV (fun r hr n hn =>
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hjets r hr n hn))
  refine ⟨contDiffAt_const.mul hu.1,contDiffAt_const.mul hv.1,?_⟩
  intro n hn
  have hn' : (n:ℕ∞ω) ≤ 2 := by exact_mod_cast hn
  change ‖iteratedFDeriv ℝ n (fun y : V2 => (amplitudeU p (κ*p) L/(κ*p)) • dU (‖y-ξ‖/δ)) x‖+
    ‖iteratedFDeriv ℝ n (fun y : V2 => (amplitudeV p (κ*p) L/p) • dV (‖y-ξ‖/δ)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hu.1.of_le hn'),
    iteratedFDeriv_const_smul_apply' (hv.1.of_le hn'),norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (div_pos hAU hq0),abs_of_pos (div_pos hAV hp0)]
  have hbU := mul_le_mul hUA (hu.2 n hn) (norm_nonneg _) (div_pos hA hp0).le
  have hbV := mul_le_mul hVA (hv.2 n hn) (norm_nonneg _) (div_pos hA hp0).le
  have hpow := physical_scale_power_bound (p:=p) (lam:=concentrationRate κ) hell (sub_pos.mpr hm).le
  calc
    _ ≤ 2*(A/p)*(K*(D*δ^(m-2))) := by linarith
    _ ≤ 2*(A/p)*(K*(D*(Real.exp ((m-2)*B)*eps^(m-2)))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpow hD.le) hK.le) (by positivity)
    _ = _ := by ring

end RadialPower.Transport
