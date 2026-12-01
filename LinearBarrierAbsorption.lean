import LinearBarrierWeight
import LinearTailAbsorption
import ResidualGlobalPotential

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace RadialPower.LinearBarrier
open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge

theorem potential_tail_absorption {m σ R δ : ℝ} {ξ x : Plane}
    (hR : 0<R) (hδ : 0<δ) (hx : R*δ≤‖x-ξ‖) (hσ : 0<σ) (hm : 2 + σ < m) :
    Residual.potentialBubbleTail m δ ξ x≤
      R^(-(m-2))*((R*δ)^σ*‖x-ξ‖^(-2-σ)) := by
  have hh := ProjectedLinear.radial_tail_absorption hR hδ hx hσ hm
  have he : δ^(-2:ℝ)=1/δ^2 := by rw [Real.rpow_neg hδ.le,Real.rpow_two,one_div]
  simpa only [Residual.potentialBubbleTail,he,show -(2+σ) = -2-σ by ring,mul_assoc] using hh

/-- The potential majorant is absorbed by the actual radial Laplacian.
The smallness conditions concern the proved potential tail and the scalar
remainder, never the desired differential inequality. -/
theorem barrier_operator_lower {n : ℕ} {w : Plane→ℝ} {m σ R A U Q q : ℝ}
    {δ : Fin n→ℝ} {ξ : Fin n→Plane} {x : Plane}
    (hσ : 0<σ) (hm : 2 + σ < m) (hR : 1≤R) (hδ : ∀i,0<δ i)
    (hx : ∀i,R*δ i≤‖x-ξ i‖) (hA : 0≤A) (hU : 0≤U)
    (hB : barrier w σ R δ ξ x≤U) (hQ : 0≤Q)
    (hmajor : Q≤A*(∑i,Residual.potentialBubbleTail m (δ i) (ξ i) x)+q)
    (hsmall : A*U*R^(-(m-2))≤σ^2/2) (hq : U*q≤1/2)
    (hLap : -Laplacian.laplacian (barrier w σ R δ ξ) x=
      1+∑i,σ^2*(R*δ i)^σ*‖x-ξ i‖^(-2-σ)) :
    (min 1 (σ^2)/2)*Residual.residualWeight σ δ ξ x ≤
      -Laplacian.laplacian (barrier w σ R δ ξ) x-Q*barrier w σ R δ ξ x := by
  have hR0 := zero_lt_one.trans_le hR
  let t (i : Fin n) := (R*δ i)^σ*‖x-ξ i‖^(-2-σ)
  have ht (i : Fin n) : 0≤t i :=
    mul_nonneg (Real.rpow_nonneg (mul_pos hR0 (hδ i)).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hxn (i : Fin n) : x≠ξ i := sub_ne_zero.mp (norm_pos_iff.mp
    ((mul_pos hR0 (hδ i)).trans_le (hx i)))
  have hsum : A*U*(∑i,Residual.potentialBubbleTail m (δ i) (ξ i) x)≤
      (1/2)*(∑i,σ^2*(R*δ i)^σ*‖x-ξ i‖^(-2-σ)) := by
    calc
      _ ≤ A*U*(∑i,R^(-(m-2))*t i) := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun i _=>potential_tail_absorption hR0 (hδ i) (hx i) hσ hm))
        (mul_nonneg hA hU)
      _ = (A*U*R^(-(m-2)))*(∑i,t i) := by rw [←Finset.mul_sum]; ring
      _ ≤ (σ^2/2)*(∑i,t i) := mul_le_mul_of_nonneg_right hsmall
        (Finset.sum_nonneg (fun i _=>ht i))
      _ = _ := by dsimp [t]; rw [Finset.mul_sum,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have hprod : Q*barrier w σ R δ ξ x≤
      1/2+(1/2)*(∑i,σ^2*(R*δ i)^σ*‖x-ξ i‖^(-2-σ)) := by
    have h1 := mul_le_mul_of_nonneg_left hB hQ
    have h2 := mul_le_mul_of_nonneg_right hmajor hU
    nlinarith
  have hweight := radial_weight_domination hσ hR hδ hxn
  rw [hLap]
  nlinarith

/-- A fixed large radius and a later parameter cutoff are genuinely chosen.
The same classical barrier works for every nonnegative potential satisfying
the established power-tail majorant and a remainder bounded by 1/p. -/
theorem uniform_barrier_from_power_majorant {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (n : ℕ) {m σ A : ℝ} (hσ : 0<σ) (hm : 2 + σ < m) (hA : 0≤A) :
    ∃ (w : Plane→ℝ) (R U c P : ℝ),1≤R ∧ 0<U ∧ 0<c ∧ 0<P ∧
      ContDiffOn ℝ 2 w (closure Ω) ∧ IsH01Poisson Ω (fun _=>1) w ∧
      EqOn w (fun _=>0) (frontier Ω) ∧
      ∀p : ℝ,P≤p→∀(δ : Fin n→ℝ) (ξ : Fin n→Plane), (∀i,0<δ i)→
      ∀(Q q : Plane→ℝ),(∀x∈Ω,0≤Q x)→
        (∀x∈Ω,Q x≤A*(∑i,Residual.potentialBubbleTail m (δ i) (ξ i) x)+q x)→
        (∀x∈Ω,q x≤1/p)→∀x∈exteriorDomain Ω R δ ξ,
          ContDiffAt ℝ 2 (barrier w σ R δ ξ) x ∧
          1≤barrier w σ R δ ξ x ∧ barrier w σ R δ ξ x≤U ∧
          c*Residual.residualWeight σ δ ξ x≤
            -Laplacian.laplacian (barrier w σ R δ ξ) x-Q x*barrier w σ R δ ξ x := by
  obtain ⟨w,U,hU,hw,hP,hz,hbase⟩ := exists_barrier_base hΩ hΩb hgraph n
  have hlim : Tendsto (fun R : ℝ=>A*U*R^(-(m-2))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=A*U)).mul
      (tendsto_rpow_neg_atTop (by linarith : 0 < m-2))
  have hev : ∀ᶠ R : ℝ in atTop,1≤R ∧ A*U*R^(-(m-2))≤σ^2/2 := by
    filter_upwards [eventually_ge_atTop (1:ℝ),hlim.eventually
      (gt_mem_nhds (by positivity : (0:ℝ)<σ^2/2))] with R hR hs
    exact ⟨hR,hs.le⟩
  obtain ⟨R,hR,hs⟩ := hev.exists
  refine ⟨w,R,U,min 1 (σ^2)/2,2*U+1,hR,hU,by positivity,by positivity,hw,hP,hz,?_⟩
  intro p hp δ ξ hδ Q q hQ hmajor hq x hx
  have hb := hbase σ R δ ξ hσ.le (zero_lt_one.trans_le hR) hδ x hx
  refine ⟨hb.1,hb.2.1,hb.2.2.1,?_⟩
  have hp0 : 0<p := by linarith
  have hh : U*(q x)≤1/2 := by
    have h1 := mul_le_mul_of_nonneg_left (hq x hx.1) hU.le
    have h2 : U/p≤1/2 := (div_le_iff₀ hp0).mpr (by linarith)
    calc
      U*q x ≤ U*(1/p) := h1
      _ = U/p := by ring
      _ ≤ 1/2 := h2
  exact barrier_operator_lower hσ hm hR hδ (fun i=>(hx.2 i).le) hA hU.le
    hb.2.2.1 (hQ x hx.1) (hmajor x hx.1) hs hh hb.2.2.2

end RadialPower.LinearBarrier
