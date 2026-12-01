import LinearActualLocalPotentialLimit
import LinearActualBranchMultiplier

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology BigOperators
namespace RadialPower.LinearInverse
open ProjectionCell ProjectedLinear Residual Geometric Matching MatchingGreen
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

def rescaledProjectedPotentialU {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (p κ:ℝ) (hp:1<p) (hq:1<κ*p) (ξ:Fin N→E) (z:Fin N→ℝ×ℝ)
    (RV:Fin N→E→ℝ) (i:Fin N) (y:E):ℝ :=
  let δ:=Real.exp (-(p*concentrationRate κ+(z i).1))
  δ^2*projectedPotentialU hΩ hb hgraph p κ hp hq ξ z RV (ξ i+δ•y)

def rescaledProjectedPotentialV {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (p κ:ℝ) (hp:1<p) (hq:1<κ*p) (ξ:Fin N→E) (z:Fin N→ℝ×ℝ)
    (RU:Fin N→E→ℝ) (i:Fin N) (y:E):ℝ :=
  let δ:=Real.exp (-(p*concentrationRate κ+(z i).1))
  δ^2*projectedPotentialV hΩ hb hgraph p κ hp hq ξ z RU (ξ i+δ•y)

/-- The actual projected coefficients are close to the actual own-cell
coefficients after rescaling. The original matching equation, genuine
projection specification and accepted geometric error bounds supply the estimate. -/
theorem actual_rescaled_potential_gap_uniform {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr) :
    ∃P C:ℝ,0<P ∧ 0<C ∧ ∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→
      ∀hp:1<p,∀hq:1<κ*p,∀ξ:Fin N→E,∀z:Fin N→ℝ×ℝ,
      (∀j,|(z j).1|≤H ∧ |(z j).2|≤H)→∀RU RV:Fin N→E→ℝ,
      ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ z RU RV→
      matchingSystem p κ (canonicalRobin hΩ hb hgraph)
        (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) ξ z=0→
      ∀i:Fin N,ball (ξ i) ρ⊆Ω→
      (∀x∈ball (ξ i) ρ,|actualErrorU hΩ hb hgraph p κ ξ z i x|+
        |actualErrorV hΩ hb hgraph p κ ξ z i x|≤Cg*‖x-ξ i‖)→
      (∀x∈ball (ξ i) ρ,|localRemainderU hΩ hb hgraph p κ hp hq ξ z RU i x|+
        |localRemainderV hΩ hb hgraph p κ hp hq ξ z RV i x|≤
          Cr*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p)→
      let L:=p*concentrationRate κ+(z i).1
      let δ:=Real.exp (-L)
      let a:=matchedProfile p κ (z i).2 hp hq
      ∀y:E,δ*‖y‖<ρ→
      |rescaledProjectedPotentialU hΩ hb hgraph p κ hp hq ξ z RV i y-
          δ^2*physicalPotentialFromV p (κ*p) L (a.v ‖y‖)|+
      |rescaledProjectedPotentialV hΩ hb hgraph p κ hp hq ξ z RU i y-
          δ^2*physicalPotentialFromU p (κ*p) L (a.u ‖y‖)|≤
        C*(δ*‖y‖+(Real.exp (-(p*concentrationRate κ)))^(m-2)) := by
  obtain ⟨P,C,hP,hC,hmain⟩:=uniform_actual_local_potential (n:=N)
    hΩ hb hgraph hJ hk₀ hk hm hρ.le hH hCg hCr
  refine ⟨P,C,hP,hC,?_⟩
  intro p κ hpP hκ hp hq ξ z hz RU RV hspec hmatch i hinside herr hrem
  dsimp only
  intro y hy
  let L:=p*concentrationRate κ+(z i).1
  let δ:=Real.exp (-L)
  let x:=ξ i+δ•y
  have hδ:0<δ := Real.exp_pos _
  have hnorm:‖x-ξ i‖=δ*‖y‖ := by
    simp only [x,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
  have hx:x∈ball (ξ i) ρ := by
    rw [mem_ball,dist_eq_norm,hnorm]
    exact hy
  have harg:δ⁻¹*‖x-ξ i‖=‖y‖ := by rw [hnorm,←mul_assoc,inv_mul_cancel₀ hδ.ne',one_mul]
  have hg:=((hmain p κ hpP hκ).2.2 hp hq ξ z hz RU RV hspec hmatch
    i x (hinside hx) hx (herr x hx) (hrem x hx)).1
  change δ^2*(|projectedPotentialU hΩ hb hgraph p κ hp hq ξ z RV x-
      p*(max (matchedCellV p κ hp hq ξ z i x) 0)^(p-1)|+
      |projectedPotentialV hΩ hb hgraph p κ hp hq ξ z RU x-
      (κ*p)*(max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p-1)|)≤
    C*(δ*(δ⁻¹*‖x-ξ i‖)+(Real.exp (-(p*concentrationRate κ)))^(m-2))*
      (1+δ⁻¹*‖x-ξ i‖)^(-m) at hg
  have heV:p*(max (matchedCellV p κ hp hq ξ z i x) 0)^(p-1)=
      physicalPotentialFromV p (κ*p) L ((matchedProfile p κ (z i).2 hp hq).v ‖y‖) := by
    dsimp only [matchedCellV,physicalPotentialFromV]
    rw [show (Real.exp (-(p*concentrationRate κ+(z i).1)))⁻¹*‖x-ξ i‖=‖y‖ from harg]
  have heU:(κ*p)*(max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p-1)=
      physicalPotentialFromU p (κ*p) L ((matchedProfile p κ (z i).2 hp hq).u ‖y‖) := by
    dsimp only [matchedCellU,physicalPotentialFromU]
    rw [show (Real.exp (-(p*concentrationRate κ+(z i).1)))⁻¹*‖x-ξ i‖=‖y‖ from harg]
  rw [heV,heU,harg] at hg
  have htail:(1+‖y‖)^(-m)≤1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith)
  have hcoef:0≤C*(δ*‖y‖+(Real.exp (-(p*concentrationRate κ)))^(m-2)) := by positivity
  have hbnd:=hg.trans ((mul_le_mul_of_nonneg_left htail hcoef).trans_eq (mul_one _))
  change |δ^2*projectedPotentialU hΩ hb hgraph p κ hp hq ξ z RV x-δ^2*_|+
    |δ^2*projectedPotentialV hΩ hb hgraph p κ hp hq ξ z RU x-δ^2*_|≤_
  simpa only [←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg δ),←mul_add] using hbnd

end RadialPower.LinearInverse
