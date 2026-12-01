import PaperMulticoreNormalizedDefect

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE

private theorem scale_ratio_error {p q K c x : ℝ} (_hp : 0<p) (hq : 0≤q)
    (hc : 0≤c) (hκ : q/p≤K) (hx : x≤c/p) : q*x≤K*c := by
  have h1 := mul_le_mul_of_nonneg_left hx hq
  have h2 := mul_le_mul_of_nonneg_right hκ hc
  calc
    _ ≤ q*(c/p) := h1
    _ = (q/p)*c := by ring
    _ ≤ _ := h2

/-- Uniform normalized upper and center bounds for an actual local core.
The only boundary input is its O(1/p) value bound, supplied below by the
given atomic energy limit. No profile or closeness of maxima is an input. -/
theorem local_normalized_comparison_uniform {k₀ k₁ Cb : ℝ}
    (hk₀ : 0<k₀) (hCb : 0≤Cb) :
    ∃C>0,∀(D B : Domain),closure B.region⊆D.region→
      ∀p q : ℝ,0<p→0<q→q/p∈Icc k₀ k₁→∀Z : Solution D p q,
      (∀x∈frontier B.region,Z.u x≤Cb/p ∧ Z.v x≤Cb/p)→
      ∀ξ∈closure B.region,IsMaxOn Z.v (closure B.region) ξ→(1:ℝ)/2≤Z.v ξ→
      let A := (q/p)^(1/(q+1))*(Z.v ξ)^((p+1)/(q+1))
      (∀x∈closure B.region,q*(Z.u x/A-1)≤C) ∧ |q*(Z.u ξ/A-1)|≤C := by
  let L := |Real.log k₀|+|Real.log k₁|
  let E := Real.exp L*L
  let K := max 1 k₁
  let a := min 1 k₀*((1:ℝ)/2)^(max 1 k₀⁻¹)
  have hL : 0≤L := by dsimp [L]; positivity
  have hE : 0≤E := by dsimp [E]; positivity
  have hK : 0<K := zero_lt_one.trans_le (le_max_left _ _)
  have ha : 0<a := by dsimp [a]; positivity
  let C := 1+K*(E+2*Cb)+E+K*Cb/a
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro D B hBD p q hp hq hκ Z hboundary ξ hξ hmax hN
  let A := (q/p)^(1/(q+1))*(Z.v ξ)^((p+1)/(q+1))
  change (∀x∈closure B.region,q*(Z.u x/A-1)≤C) ∧ |q*(Z.u ξ/A-1)|≤C
  have hNp : 0<Z.v ξ := by linarith
  have hAp : 0<A := by dsimp [A]; positivity
  have hAa : a≤A := normalization_amplitude_lower hp hq hN hk₀ hκ
  have hκK : q/p≤K := hκ.2.trans (le_max_right _ _)
  have hlog := compact_ratio_log_bound hk₀ hκ
  have hb : 0≤Cb/p := div_nonneg hCb hp.le
  rcases le_total p q with hpq | hqp
  · have hupper x (hx : x∈closure B.region) : Z.u x≤A :=
      ordered_core_u_le_amplitude Z hp hpq hNp (subset_closure (hBD hx)) (hmax hx)
    have hnonpos x (hx : x∈closure B.region) : q*(Z.u x/A-1)≤0 :=
      mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.mpr ((div_le_one hAp).mpr (hupper x hx)))
    have hdef := ordered_core_normalized_center_bound Z B hBD hp hpq hb
      (fun x hx=>(hboundary x hx).2) hξ hmax hN
    change 1-Z.u ξ/A≤|(q/p)^(-1/(p+1))-1|+2*(Cb/p) at hdef
    have herror : |(q/p)^(-1/(p+1))-1|≤E/p := by
      exact (inverse_small_power_error (div_pos hq hp) (by linarith) hL hlog).trans
        (div_le_div_of_nonneg_left hE hp (by linarith))
    have hcenter : 1-Z.u ξ/A≤(E+2*Cb)/p := by
      calc
        _ ≤ E/p+2*(Cb/p) := hdef.trans (add_le_add herror le_rfl)
        _ = _ := by ring
    have hc := scale_ratio_error hp hq.le (show 0≤E+2*Cb by positivity) hκK hcenter
    have hbig : K*(E+2*Cb)≤C := by
      dsimp [C]
      have hh : 0≤K*Cb/a := by positivity
      linarith
    refine ⟨fun x hx=>(hnonpos x hx).trans hC.le,?_⟩
    rw [abs_of_nonpos (hnonpos ξ hξ)]
    nlinarith
  · have hlow : A≤Z.u ξ := reversed_center_amplitude_le_u Z hq hqp (hBD hξ)
    have hupper := reversed_core_pointwise_upper Z B hBD hq hqp hb
      (fun x hx=>(hboundary x hx).1) hξ hmax
    change ∀x∈closure B.region,Z.u x≤(q/p)^(-1/(q+1))*A+Cb/p at hupper
    have herror : |(q/p)^(-1/(q+1))-1|≤E/q := by
      exact (inverse_small_power_error (div_pos hq hp) (by linarith) hL hlog).trans
        (div_le_div_of_nonneg_left hE hq (by linarith))
    have hpoint x (hx : x∈closure B.region) : q*(Z.u x/A-1)≤E+K*Cb/a := by
      have hbd : Cb/p/A≤(Cb/a)/p := by
        calc
          _ ≤ Cb/p/a := div_le_div_of_nonneg_left hb ha hAa
          _ = _ := by ring
      have hδ : Z.u x/A-1≤E/q+(Cb/a)/p := by
        have hu := (div_le_div_of_nonneg_right (hupper x hx) hAp.le)
        have he : ((q/p)^(-1/(q+1))*A+Cb/p)/A-1=
            (q/p)^(-1/(q+1))-1+Cb/p/A := by field_simp; ring
        have ht := (le_abs_self ((q/p)^(-1/(q+1))-1)).trans herror
        linarith
      have hbq := scale_ratio_error hp hq.le (div_nonneg hCb ha.le) hκK (le_refl ((Cb/a)/p))
      have hrew : K*(Cb/a)=K*Cb/a := by ring
      rw [hrew] at hbq
      have hh := mul_le_mul_of_nonneg_left hδ hq.le
      have heq : q*(E/q)=E := mul_div_cancel₀ _ hq.ne'
      rw [mul_add,heq] at hh
      linarith
    have hbig : E+K*Cb/a≤C := by
      dsimp [C]
      have hh : 0≤K*(E+2*Cb) := by positivity
      linarith
    refine ⟨fun x hx=>(hpoint x hx).trans hbig,?_⟩
    rw [abs_of_nonneg (mul_nonneg hq.le (sub_nonneg.mpr ((one_le_div hAp).mpr hlow)))]
    exact (hpoint ξ hξ).trans hbig

end PlanarArxiv.Multicore
