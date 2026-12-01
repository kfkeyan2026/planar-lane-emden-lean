import PowerFarScalarJets
import PowerNearAffineSource
import PowerParameterInterior

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

theorem norm_iteratedFDeriv_product_uniform {N n : ℕ} {f g : (ℝ×ℝ) → ℝ}
    {x : ℝ×ℝ} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (hn : n≤N) {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hfA : ∀ i≤N, ‖iteratedFDeriv ℝ i f x‖≤A)
    (hgB : ∀ i≤N, ‖iteratedFDeriv ℝ i g x‖≤B) :
    ‖iteratedFDeriv ℝ n (fun y => f y*g y) x‖ ≤ 2^N*A*B := by
  refine (norm_iteratedFDeriv_mul_at_le hf hg).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ)*A*B := by
      gcongr with i hi
      · exact hfA i (by have := Finset.mem_range.mp hi; omega)
      · exact hgB (n-i) (by omega)
    _ = 2^n*A*B := by
      simp only [← Finset.sum_mul]
      rw [← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
    _ ≤ 2^N*A*B := by gcongr; norm_num

theorem inverse_first_coordinate_jet_bound (N n : ℕ) {p : ℝ×ℝ}
    (hr : 0<p.1) (hr1 : p.1≤1) (hn : n≤N) :
    ‖iteratedFDeriv ℝ n (fun q : ℝ×ℝ => q.1⁻¹) p‖ ≤
      (N.factorial:ℝ)^2*(p.1⁻¹)^(N+1) := by
  have hb := norm_iteratedFDeriv_comp_at_le
    (f := fun q : ℝ×ℝ => q.1) (g := fun t : ℝ => t⁻¹)
    (contDiffAt_fst (n := (n:ℕ∞ω))) (contDiffAt_id.inv hr.ne')
    (C := (N.factorial:ℝ)*(p.1⁻¹)^(N+1)) (D := 1)
    (fun i hi => norm_iteratedFDeriv_inv_le N i hr hr1 (hi.trans hn))
    (fun i _ _ => by
      simpa using norm_iteratedFDeriv_linear_le (ContinuousLinearMap.fst ℝ ℝ ℝ) p i
        (show (0:ℝ)≤1 by norm_num) (by simpa [abs_of_pos hr] using hr1)
        (ContinuousLinearMap.norm_fst_le ..))
  change ‖iteratedFDeriv ℝ n (fun q : ℝ×ℝ => q.1⁻¹) p‖ ≤ _ at hb
  simp only [one_pow,mul_one] at hb
  refine hb.trans ?_
  have hf : (n.factorial:ℝ)≤N.factorial := by exact_mod_cast Nat.factorial_le hn
  calc
    _ ≤ (N.factorial:ℝ)*((N.factorial:ℝ)*(p.1⁻¹)^(N+1)) := by gcongr
    _ = _ := by ring

theorem norm_iteratedFDeriv_exp (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n Real.exp t‖=Real.exp t := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_eq_iterate,Real.iter_deriv_exp]
  exact Real.norm_of_nonneg (Real.exp_pos _).le

theorem log_affine_product_jet_bound (N n : ℕ) {p : ℝ×ℝ}
    (ha : 0 < 1+p.1*p.2) (ha1 : 1+p.1*p.2 ≤ 1) (hn : n≤N)
    {K : ℝ} (hK : 1≤K) (hp : |p.1|≤K) (hq : |p.2|≤K) :
    ‖iteratedFDeriv ℝ n (fun q : ℝ×ℝ => Real.log (1+q.1*q.2)) p‖ ≤
      (N.factorial:ℝ)^2*((1+p.1*p.2)⁻¹)^(N+1)*(2*K^2)^N := by
  have hb := norm_iteratedFDeriv_comp_at_le
    (f := fun q : ℝ×ℝ => 1+q.1*q.2) (g := Real.log)
    (contDiffAt_const.add (contDiffAt_fst.mul contDiffAt_snd))
    ((analyticAt_log ha).contDiffAt (n := (n:ℕ∞ω)))
    (C := (N.factorial:ℝ)*((1+p.1*p.2)⁻¹)^(N+1)) (D := 2*K^2)
    (fun i hi => norm_iteratedFDeriv_log_le N i ha ha1 (hi.trans hn))
    (fun i hi _ => iterated_affine_product_geometric_bound i hi p hK hp hq)
  change ‖iteratedFDeriv ℝ n (fun q : ℝ×ℝ => Real.log (1+q.1*q.2)) p‖ ≤ _ at hb
  refine hb.trans ?_
  have hnf : (n.factorial:ℝ)≤N.factorial := by exact_mod_cast Nat.factorial_le hn
  have hB : 1≤2*K^2 := by nlinarith [sq_nonneg (K-1)]
  calc
    _ ≤ (N.factorial:ℝ)*((N.factorial:ℝ)*((1+p.1*p.2)⁻¹)^(N+1))*(2*K^2)^N := by gcongr
    _ = _ := by ring

theorem exp_composition_uniform_jet_bound {N n : ℕ} {h : (ℝ×ℝ) → ℝ}
    {p : ℝ×ℝ} (hh : ContDiffAt ℝ n h p) (hn : n≤N)
    {D : ℝ} (hD : 1 ≤ D)
    (hb : ∀ i, 1 ≤ i → i ≤ N → ‖iteratedFDeriv ℝ i h p‖≤D) :
    ‖iteratedFDeriv ℝ n (fun q => Real.exp (h q)) p‖ ≤
      (N.factorial:ℝ)*Real.exp (h p)*D^N := by
  have he := norm_iteratedFDeriv_comp_at_le hh (Real.contDiff_exp.contDiffAt)
    (C := Real.exp (h p)) (D := D)
    (fun i _ => (norm_iteratedFDeriv_exp i (h p)).le)
    (fun i hi hiN => (hb i hi (hiN.trans hn)).trans (le_self_pow₀ hD (by omega)))
  change ‖iteratedFDeriv ℝ n (fun q => Real.exp (h q)) p‖ ≤ _ at he
  refine he.trans ?_
  gcongr

end RadialPower

#print axioms RadialPower.inverse_first_coordinate_jet_bound
#print axioms RadialPower.exp_composition_uniform_jet_bound

