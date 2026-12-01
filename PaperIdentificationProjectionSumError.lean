import PaperIdentificationActualProjectionError
import PaperIdentificationFiniteProjectionAssembly
import PaperIdentificationExteriorPotential

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower
local notation "Plane" => PlanarPDE.Plane

theorem QuantizedFiniteCores.actual_radial_projection_sum_error {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    (hconn:IsPreconnected D.region) {p q:ℕ→ℝ}
    {hp₀:∀n,0<p n} {hq₀:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    {ρ k₀ k₁ κ m m₀ l u γ:ℝ}
    (Q:QuantizedFiniteCores D hg p q hp₀ hq₀ Z k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hγ:0<γ) (hγ1:γ≤1) (hm:2 < m-γ) (hmm:m < m₀)
    (hmass:∀t∈Icc k₀ k₁,m₀<2*(1+t) ∧ m₀<2*(1+t⁻¹))
    (hρ:0<ρ) (hball:∀a∈Q.atoms.points,closedBall (a:Plane) (8*ρ)⊆D.region)
    (hsep:∀a∈Q.atoms.points,∀b∈Q.atoms.points,b≠a→
      Disjoint (closedBall (a:Plane) (8*ρ)) (closedBall (b:Plane) (8*ρ)))
    (ξ:closure D.region→ℕ→Plane)
    (hmax:∀a∈Q.atoms.points,∀n,ξ a n∈closedBall (a:Plane) (4*ρ) ∧
      IsMaxOn (Z n).v (closedBall (a:Plane) (4*ρ)) (ξ a n))
    {r:ℝ} (hr:0<r) (hrρ:4*r≤ρ) :
    ∃c>0,∃C>0,∀ᶠn in atTop,∀x∈closure D.region,
      |(Z n).u x-∑a∈Q.atoms.points,GreenOperator.potential D hg
        (fun z=>(max (actualRadialCellV Z (ξ a) hp hq n z) 0)^(p n)) x|+
      |(Z n).v x-∑a∈Q.atoms.points,GreenOperator.potential D hg
        (fun z=>(max (actualRadialCellU Z (ξ a) hp hq n z) 0)^(q n)) x|≤
          C*Real.exp (-c*p n) := by
  classical
  have H:=Q.entry ρ hρ hball hsep ξ (Eventually.of_forall (fun n a ha=>hmax a ha n))
  let F:=Q.atoms.points
  let err:=fun (a:{a // a∈F}) (n:ℕ) (x:Plane)=>
      |GreenOperator.potential D hg ((ball (ξ a n) (2*r)).indicator (fun z=>((Z n).v z)^(p n))) x-
        GreenOperator.potential D hg (fun z=>(max (actualRadialCellV Z (ξ a) hp hq n z) 0)^(p n)) x|+
      |GreenOperator.potential D hg ((ball (ξ a n) (2*r)).indicator (fun z=>((Z n).u z)^(q n))) x-
        GreenOperator.potential D hg (fun z=>(max (actualRadialCellU Z (ξ a) hp hq n z) 0)^(q n)) x|
  have he (a:{a // a∈F}):∃c>0,∃C>0,∀ᶠn in atTop,∀x∈(univ:Set Plane),|err a n x|≤C*Real.exp (-c*p n):=by
    obtain ⟨c,hc,C,hC,hh⟩:=Q.actual_radial_projection_errors hconn hp hq hpt hqt hk₀ hratio hκ hJ
      hγ hγ1 hm hmm hmass hρ hball hsep ξ hmax a.property hr hrρ
    refine ⟨c,hc,C,hC,hh.mono (fun n hn x _=>?_)⟩
    rw [abs_of_nonneg (show 0≤err a n x from add_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact hn x
  obtain ⟨c₁,hc₁,C₁,hC₁,hsum⟩:=finite_uniform_exponential_sum hpt univ err he
  obtain ⟨C₂,hC₂,hout⟩:=Q.atoms.moving_exterior_green_decay hg hpt hqt hk₀ hratio ξ H.centers
    (show 0<2*r by positivity)
  refine ⟨min c₁ 1,lt_min hc₁ zero_lt_one,C₁+C₂,add_pos hC₁ hC₂,?_⟩
  filter_upwards [hsum,hout 1 zero_le_one,hpt.eventually_ge_atTop 0] with n hsum hout hpn x hx
  have hsub (a:closure D.region) (ha:a∈F):
      ball (ξ a n) (2*r)⊆closedBall (a:Plane) (8*ρ):=by
    intro y hy
    have ht:=dist_triangle y (ξ a n) (a:Plane)
    have hc:=mem_closedBall.mp (hmax a ha n).1
    have hy':=mem_ball.mp hy
    rw [mem_closedBall]
    linarith
  have hin (a:closure D.region) (ha:a∈F):ball (ξ a n) (2*r)⊆D.region:=
    (hsub a ha).trans (hball a ha)
  have hd (a:closure D.region) (ha:a∈F) (b:closure D.region) (hb:b∈F) (hab:a≠b):
      Disjoint (ball (ξ a n) (2*r)) (ball (ξ b n) (2*r)):=
    (hsep a ha b hb hab.symm).mono (hsub a ha) (hsub b hb)
  have hc:∀y:Plane,∑a∈F,
      (|GreenOperator.potential D hg ((ball (ξ a n) (2*r)).indicator (fun z=>((Z n).v z)^(p n))) y-
        GreenOperator.potential D hg (fun z=>(max (actualRadialCellV Z (ξ a) hp hq n z) 0)^(p n)) y|+
      |GreenOperator.potential D hg ((ball (ξ a n) (2*r)).indicator (fun z=>((Z n).u z)^(q n))) y-
        GreenOperator.potential D hg (fun z=>(max (actualRadialCellU Z (ξ a) hp hq n z) 0)^(q n)) y|)
        ≤C₁*Real.exp (-c₁*p n):=by
    intro y
    have hs:=hsum y (mem_univ y)
    let raw:=fun a:closure D.region=>
      |GreenOperator.potential D hg ((ball (ξ a n) (2*r)).indicator (fun z=>((Z n).v z)^(p n))) y-
        GreenOperator.potential D hg (fun z=>(max (actualRadialCellV Z (ξ a) hp hq n z) 0)^(p n)) y|+
      |GreenOperator.potential D hg ((ball (ξ a n) (2*r)).indicator (fun z=>((Z n).u z)^(q n))) y-
        GreenOperator.potential D hg (fun z=>(max (actualRadialCellU Z (ξ a) hp hq n z) 0)^(q n)) y|
    change (∑a∈F,raw a)≤_
    rw [←sum_finset_subtype F raw]
    have hraw:(∑a:{a // a∈F},raw a)≤(∑a:{a // a∈F},|raw a|):=
      Finset.sum_le_sum (fun (a:{a // a∈F}) (_:a∈Finset.univ)=>le_abs_self (raw a))
    exact hraw.trans hs
  have hh:=finite_projection_sum_error D hg F (fun a=>ξ a n) (2*r) hin hd
    (fun z=>((Z n).v z)^(p n)) (fun z=>((Z n).u z)^(q n))
    ((Z n).continuous_v.rpow_const (fun _ _=>Or.inr (hp₀ n).le))
    ((Z n).continuous_u.rpow_const (fun _ _=>Or.inr (hq₀ n).le))
    (fun a z=>(max (actualRadialCellV Z (ξ a) hp hq n z) 0)^(p n))
    (fun a z=>(max (actualRadialCellU Z (ξ a) hp hq n z) 0)^(q n))
    (C₁*Real.exp (-c₁*p n)) (C₂*Real.exp (-1*p n)) (by positivity) (by positivity) hc hout x
  obtain ⟨hu,hv⟩:=GreenOperator.solution_green_identity D hg (hp₀ n) (hq₀ n) (Z n)
  rw [hu hx,hv hx]
  apply hh.trans
  have h₁:Real.exp (-c₁*p n)≤Real.exp (-min c₁ 1*p n):=Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hpn)
  have h₂:Real.exp (-1*p n)≤Real.exp (-min c₁ 1*p n):=Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hpn)
  nlinarith [mul_le_mul_of_nonneg_left h₁ hC₁.le,mul_le_mul_of_nonneg_left h₂ hC₂.le]

end PlanarArxiv.Multicore
