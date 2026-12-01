import PaperIdentificationActualBackgroundDistance
import PaperIdentificationBackgroundSequenceDistance
import PaperIdentificationProjectionSumError

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower RadialPower.Matching RadialPower.Geometric
open PlanarArxiv.Construction
local notation "Plane" => PlanarPDE.Plane

theorem QuantizedFiniteCores.actual_closed_background_distance {D:Domain}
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
    (e:Fin Q.atoms.points.card≃{a // a∈Q.atoms.points})
    {r:ℝ} (hr:0<r) (hrρ:4*r≤ρ)
    {ρb Hb Cg Cr:ℝ} {K:Set (Fin Q.atoms.points.card→Plane)}
    (hK:IsCompact K) (hinside:∀x∈K,∀i,x i∈D.region) (hinj:∀x∈K,Function.Injective x)
    (d:ℕ→ActualLinearBackground D.isOpen (D.compact.isBounded.subset subset_closure) hg
      k₀ k₁ ρb Hb Cg Cr m K)
    (hdata:∀ᶠn in atTop,(d n).p=p n ∧ (d n).κ=q n/p n ∧ (d n).ξ=fun i=>ξ (e i) n) :
    ∃c>0,∃C>0,∀ᶠn in atTop,∀x∈closure D.region,
      |(Z n).u x-(d n).sumU x|+|(Z n).v x-(d n).sumV x|≤C*Real.exp (-c*p n) := by
  classical
  have H:=Q.entry ρ hρ hball hsep ξ (Eventually.of_forall (fun n a ha=>hmax a ha n))
  have hstate:=Q.actual_background_state_distance hconn hp hq hpt hqt hk₀ hratio hκ hJ
    hγ hγ1 hm hmm hmass hρ hball hsep ξ hmax e hr hrρ hK hinside hinj d hdata
  have hbd:=(Q.enumerated_matching_bounds hconn hp hq hpt hqt hk₀ hratio hκ hJ
    hγ hγ1 hm hmm hmass hρ hball hsep ξ hmax e hr hrρ).1
  obtain ⟨c₁,hc₁,C₁,hC₁,hproj⟩:=Q.actual_radial_projection_sum_error hconn hp hq hpt hqt hk₀ hratio hκ hJ
    hγ hγ1 hm hmm hmass hρ hball hsep ξ hmax hr hrρ
  obtain ⟨c₂,hc₂,C₂,hC₂,hbg⟩:=background_projection_sequence_distance D hg hJ hk₀
    ((hratio 0).1.trans (hratio 0).2) (by linarith) hpt d
    (hdata.mono (fun n hn=>⟨hn.1,fun i=>subset_closure (hinside (d n).ξ (d n).hξ i)⟩))
    (fun n i=>actualMatchingState Z (ξ (e i)) n) hbd hstate
  refine ⟨min c₁ c₂,lt_min hc₁ hc₂,C₁+C₂,add_pos hC₁ hC₂,?_⟩
  filter_upwards [hproj,hbg,hdata,hpt.eventually_ge_atTop 0,
    H.actual_matched_cells_identity hp hq (fun i=>(e i).val) (fun i=>(e i).property)]
    with n hproj hbg hd hpn hcell x hx
  have hqn:(q n/p n)*p n=q n:=div_mul_cancel₀ _ (hp₀ n).ne'
  have hqκ:1<(q n/p n)*p n:=hqn.symm ▸ hq n
  have hchange (i:Fin Q.atoms.points.card) (pp kk:ℝ) (hpp:1<pp) (hqq:1<kk*pp)
      (cent:Fin Q.atoms.points.card→Plane) (hpe:pp=p n) (hke:kk=q n/p n)
      (hce:cent=fun j=>ξ (e j) n) :
      matchedCellU pp kk hpp hqq cent (fun j=>actualMatchingState Z (ξ (e j)) n) i=
        actualRadialCellU Z (ξ (e i)) hp hq n ∧
      matchedCellV pp kk hpp hqq cent (fun j=>actualMatchingState Z (ξ (e j)) n) i=
        actualRadialCellV Z (ξ (e i)) hp hq n:=by
    subst pp
    subst kk
    subst cent
    exact hcell i hqq
  have hU (i:Fin Q.atoms.points.card):
      matchedCellU (d n).p (d n).κ (d n).hp (d n).hq (d n).ξ
        (fun j=>actualMatchingState Z (ξ (e j)) n) i=actualRadialCellU Z (ξ (e i)) hp hq n:=by
    exact (hchange i _ _ (d n).hp (d n).hq (d n).ξ hd.1 hd.2.1 hd.2.2).1
  have hV (i:Fin Q.atoms.points.card):
      matchedCellV (d n).p (d n).κ (d n).hp (d n).hq (d n).ξ
        (fun j=>actualMatchingState Z (ξ (e j)) n) i=actualRadialCellV Z (ξ (e i)) hp hq n:=by
    exact (hchange i _ _ (d n).hp (d n).hq (d n).ξ hd.1 hd.2.1 hd.2.2).2
  have hdq:(d n).κ*(d n).p=q n:=by rw [hd.1,hd.2.1,hqn]
  have hb:=hbg x hx
  simp_rw [hU,hV] at hb
  rw [hdq,hd.1] at hb
  rw [sum_point_enumeration Q.atoms.points e (fun a=>GreenOperator.potential D hg
      (fun z=>(max (actualRadialCellV Z (ξ a) hp hq n z) 0)^(p n)) x),
    sum_point_enumeration Q.atoms.points e (fun a=>GreenOperator.potential D hg
      (fun z=>(max (actualRadialCellU Z (ξ a) hp hq n z) 0)^(q n)) x)] at hb
  have hu:=abs_sub_le ((Z n).u x)
    (∑a∈Q.atoms.points,GreenOperator.potential D hg (fun z=>(max (actualRadialCellV Z (ξ a) hp hq n z) 0)^(p n)) x)
    ((d n).sumU x)
  have hv:=abs_sub_le ((Z n).v x)
    (∑a∈Q.atoms.points,GreenOperator.potential D hg (fun z=>(max (actualRadialCellU Z (ξ a) hp hq n z) 0)^(q n)) x)
    ((d n).sumV x)
  have h₁:Real.exp (-c₁*p n)≤Real.exp (-min c₁ c₂*p n):=Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hpn)
  have h₂:Real.exp (-c₂*p n)≤Real.exp (-min c₁ c₂*p n):=Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hpn)
  nlinarith [hproj x hx,mul_le_mul_of_nonneg_left h₁ hC₁.le,mul_le_mul_of_nonneg_left h₂ hC₂.le]

end PlanarArxiv.Multicore
