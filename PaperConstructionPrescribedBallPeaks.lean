import PaperConstructionCenterAmplitude
import PaperConstructionPeakWitness
import PaperConstructionCorrectedExteriorValues

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric RadialShooting
open scoped Topology BoundedContinuousFunction
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual maxima on any pre-given admissible fixed peak balls. The
radius is independent of the construction radius, and the threshold remains
uniform in the exponent, ratio and actual family. -/
theorem actual_family_prescribed_ball_peak_amplitude_rate {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg η M Cc r : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hη : 0 < η) (hM : 0 < M)
    (hK : IsCompact K) (hinside : ∀ ξ ∈ K,∀ i,ball (ξ i) (4*ρ) ⊆ Ω)
    (hr : 0 < r) :
    ∃ P C : ℝ,0 < P ∧ 0 < C ∧ ∀ p : ℝ,P ≤ p →
      ∀ a : ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K,
      ∀ t : Icc k₀ k₁ × K,∀ i : Fin N,
        let d := a.d t
        let L := d.p*concentrationRate d.κ+(d.z i).1
        ∀ ξstar:Fin N→E,
        (∀j,ball (ξstar j) (2*r)⊆Ω) →
        (∀j k,j≠k→Disjoint (ball (ξstar j) (2*r)) (ball (ξstar k) (2*r))) →
        (∀j,‖ξstar j-d.ξ j‖≤r/2) →
        ∃ xU ∈ ball (ξstar i) r,∃ xV ∈ ball (ξstar i) r,
          IsLocalMax (a.correctedU t) xU ∧ IsLocalMax (a.correctedV t) xV ∧
          (∀ y ∈ closedBall (ξstar i) r,a.correctedU t y ≤ a.correctedU t xU) ∧
          (∀ y ∈ closedBall (ξstar i) r,a.correctedV t y ≤ a.correctedV t xV) ∧
          |a.correctedU t xU-amplitudeU d.p (d.κ*d.p) L|+
            |a.correctedV t xV-amplitudeV d.p (d.κ*d.p) L| ≤ C/p := by
  obtain ⟨Pc,D,hPc,hD,hcenter⟩ := actual_family_center_amplitude_rate
    (Cc := Cc) (χ := χ) hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hη hM hinside
  obtain ⟨Pb,B,J,hPb,hB,_hJ,hupper⟩ := actual_corrected_core_bounds
    (Cr := Cg) (K := K) hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCg hη hM
  obtain ⟨Pe,F,hPe,hF,hexterior⟩ := actual_corrected_exterior_value_source_bound
    (Cg := Cg) (Cr := Cg) (σ := 0) (Cc := 0) (χ := fun _ => 0)
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hK hinside
    (by norm_num) (by norm_num) hη (by simp) hM (by norm_num) (show 0 < min ρ r/2 by positivity)
  let b := Real.exp (-(2*H+2/k₀+2*k₁+1))
  have hbpos : 0 < b := Real.exp_pos _
  let P := Pc+Pb+Pe+2+2/k₀+4*(D+F+1)/b
  have hqterm : 0 < 2/k₀ := by positivity
  have hlast : 0 < 4*(D+F+1)/b := by positivity
  refine ⟨P,2*(B+D),by dsimp [P]; positivity,by positivity,?_⟩
  intro p hp a t i d L ξstar hfixedinside hfixedsep hclose
  have hpPc : Pc ≤ p := by dsimp [P] at hp; linarith
  have hpPb : Pb ≤ p := by dsimp [P] at hp; linarith
  have hpPe : Pe ≤ p := by dsimp [P] at hp; linarith
  have hp2 : 2 ≤ p := by dsimp [P] at hp; linarith
  have hpq : 2/k₀ ≤ p := by dsimp [P] at hp; linarith
  have hpL : 4*(D+F+1)/b ≤ p := by dsimp [P] at hp; linarith
  have hp0 : 0 < p := by linarith
  have hd : d.p = p := a.hdp t
  have hκ : 0 < d.κ := hk₀.trans_le d.hκ.1
  have hq2 : 2 ≤ d.κ*d.p := by
    rw [hd]
    have hh := (div_le_iff₀ hk₀).mp hpq
    nlinarith [mul_le_mul_of_nonneg_right d.hκ.1 hp0.le]
  have hDsmall : D/p ≤ b/4 := by
    apply (div_le_iff₀ hp0).mpr
    have hh := (div_le_iff₀ hbpos).mp hpL
    nlinarith
  have hFsmall : F/p ≤ b/4 := by
    apply (div_le_iff₀ hp0).mpr
    have hh := (div_le_iff₀ hbpos).mp hpL
    nlinarith
  have hlam : 0 ≤ concentrationRate d.κ := by unfold concentrationRate; positivity
  have hab := (uniform_compact_amplitude_lower k₀ k₁ H hk₀ hk hH).2
    d.p d.κ (concentrationRate d.κ) (d.z i).1 (by simpa only [hd] using hp2) hq2 d.hκ hlam (d.hz i).1
  change b ≤ amplitudeU d.p (d.κ*d.p) L ∧ b ≤ amplitudeV d.p (d.κ*d.p) L at hab
  have hc := hcenter p hpPc a t i
  change |a.correctedU t (d.ξ i)-amplitudeU d.p (d.κ*d.p) L|+
    |a.correctedV t (d.ξ i)-amplitudeV d.p (d.κ*d.p) L| ≤ D/p at hc
  have hcU : |a.correctedU t (d.ξ i)-amplitudeU d.p (d.κ*d.p) L| ≤ D/p :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans hc
  have hcV : |a.correctedV t (d.ξ i)-amplitudeV d.p (d.κ*d.p) L| ≤ D/p :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans hc
  have hclosed (x:E) (hx:x∈closedBall (ξstar i) r) : x∈closure Ω :=
    subset_closure (hfixedinside i (mem_ball.mpr (by
      have hh:=mem_closedBall.mp hx
      linarith)))
  have hfar_other (x:E) (hx:x∈closedBall (ξstar i) r) (j:Fin N) (hij:i≠j) :
      min ρ r/2≤‖x-d.ξ j‖ := by
    by_contra hn
    have hsmall:dist x (d.ξ j)<r/2 := by
      rw [dist_eq_norm]
      exact (lt_of_not_ge hn).trans_le (by linarith [min_le_right ρ r])
    have hc:dist (d.ξ j) (ξstar j)≤r/2 := by
      simpa only [dist_eq_norm,norm_sub_rev] using hclose j
    have hyj:x∈ball (ξstar j) (2*r) := mem_ball.mpr (by
      linarith [dist_triangle x (d.ξ j) (ξstar j)])
    have hyi:x∈ball (ξstar i) (2*r) := mem_ball.mpr (by
      have hh:=mem_closedBall.mp hx
      linarith)
    exact Set.disjoint_left.mp (hfixedsep i j hij) hyi hyj
  have hexterior' (x:E) (hx:x∈closedBall (ξstar i) r)
      (hfar:∀j,min ρ r/2≤‖x-d.ξ j‖) :
      |a.correctedU t x|+|a.correctedV t x|≤F/p := by
    have hh := hexterior d (by simpa only [hd] using hpPe) (a.z t) (fun _ => 0)
      (a.small t) (by simp) x (hclosed x hx) hfar
    simp only [zero_mul,Finset.sum_const_zero,add_zero] at hh
    change |a.correctedU t x|+|a.correctedV t x|+
      |(max (a.correctedV t x) 0)^d.p|+|(max (a.correctedU t x) 0)^(d.κ*d.p)|≤F/d.p at hh
    have hh' : |a.correctedU t x|+|a.correctedV t x|≤F/d.p := by
      linarith only [hh,abs_nonneg ((max (a.correctedV t x) 0)^d.p),
        abs_nonneg ((max (a.correctedU t x) 0)^(d.κ*d.p))]
    simpa only [hd] using hh'
  have hupper' (x:E) (hx:x∈closedBall (ξstar i) r) :
      a.correctedU t x≤amplitudeU d.p (d.κ*d.p) L+B/p ∧
      a.correctedV t x≤amplitudeV d.p (d.κ*d.p) L+B/p := by
    by_cases hcore:x∈ball (d.ξ i) (3*ρ)
    · have hh:=hupper d (by simpa only [hd] using hpPb) (a.z t) (a.small t) i x
        hcore (hinside d.ξ d.hξ i (ball_subset_ball (by linarith) hcore))
      have hu := hh.1
      have hv := hh.2.1
      change a.correctedU t x≤amplitudeU d.p (d.κ*d.p) L+B/d.p at hu
      change a.correctedV t x≤amplitudeV d.p (d.κ*d.p) L+B/d.p at hv
      exact ⟨by simpa only [hd] using hu,by simpa only [hd] using hv⟩
    · have hfar (j:Fin N) : min ρ r/2≤‖x-d.ξ j‖ := by
        by_cases hij:i=j
        · subst j
          have hh:3*ρ≤‖x-d.ξ i‖ := by
            simpa only [mem_ball,dist_eq_norm,not_lt] using hcore
          linarith [min_le_left ρ r]
        · exact hfar_other x hx j hij
      have hh:=hexterior' x hx hfar
      have hBp:0≤B/p:=div_nonneg hB.le hp0.le
      constructor <;> linarith [le_abs_self (a.correctedU t x),
        le_abs_self (a.correctedV t x),abs_nonneg (a.correctedU t x),
        abs_nonneg (a.correctedV t x),hab.1,hab.2]
  have hboundary (x:E) (hx:x∈sphere (ξstar i) r) :
      |a.correctedU t x|+|a.correctedV t x|≤F/p := by
    apply hexterior' x (sphere_subset_closedBall hx)
    intro j
    by_cases hij:i=j
    · subst j
      have ht:=dist_triangle x (d.ξ i) (ξstar i)
      have he:=mem_sphere.mp hx
      have hc:dist (d.ξ i) (ξstar i)≤r/2 := by
        simpa only [dist_eq_norm,norm_sub_rev] using hclose i
      rw [dist_eq_norm x (d.ξ i)] at ht
      linarith [min_le_right ρ r]
    · exact hfar_other x (sphere_subset_closedBall hx) j hij
  have hUc : ContinuousOn (a.correctedU t) (closedBall (ξstar i) r) :=
    (d.sumU_continuous.add (a.zC1 t).1.continuousOn).mono (fun x hx => hclosed x hx)
  have hVc : ContinuousOn (a.correctedV t) (closedBall (ξstar i) r) :=
    (d.sumV_continuous.add (a.zC1 t).2.continuousOn).mono (fun x hx => hclosed x hx)
  have hDc : D/p ≤ (B+D)/p := div_le_div_of_nonneg_right (by linarith) hp0.le
  have hBc : B/p ≤ (B+D)/p := div_le_div_of_nonneg_right (by linarith) hp0.le
  obtain ⟨xU,hxU,hlocU,hmaxU,hampU⟩ := exists_local_peak_of_witness_bound hr hUc (show d.ξ i∈closedBall (ξstar i) r from
      mem_closedBall.mpr (by rw [dist_eq_norm,norm_sub_rev]; linarith [hclose i]))
    (fun x hx => by
      have hh := hboundary x hx
      have hc' := (abs_le.mp hcU).1
      linarith [le_abs_self (a.correctedU t x),abs_nonneg (a.correctedV t x),hab.1])
    (hcU.trans hDc) (fun x hx => by
      have hh := (hupper' x hx).1
      linarith only [hh,hBc])
  obtain ⟨xV,hxV,hlocV,hmaxV,hampV⟩ := exists_local_peak_of_witness_bound hr hVc (show d.ξ i∈closedBall (ξstar i) r from
      mem_closedBall.mpr (by rw [dist_eq_norm,norm_sub_rev]; linarith [hclose i]))
    (fun x hx => by
      have hh := hboundary x hx
      have hc' := (abs_le.mp hcV).1
      linarith [le_abs_self (a.correctedV t x),abs_nonneg (a.correctedU t x),hab.2])
    (hcV.trans hDc) (fun x hx => by
      have hh := (hupper' x hx).2
      linarith only [hh,hBc])
  exact ⟨xU,hxU,xV,hxV,hlocU,hlocV,hmaxU,hmaxV,
    (add_le_add hampU hampV).trans_eq (by ring)⟩

end PlanarArxiv.Construction
