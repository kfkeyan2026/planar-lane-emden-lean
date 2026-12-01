import PaperIdentificationNeighborhoodFamily
import PaperIdentificationOrderedProperty

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.Matching
local notation "Plane" => PlanarPDE.Plane

/-- A single actual family, chosen for all large real exponents before
the path, represents that path uniquely in its fixed ordered ball. -/
def OrderedNeighborhoodFamily.Represents {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {N:ℕ} {k₀ k₁:ℝ} {a:Fin N→Plane}
    (F:OrderedNeighborhoodFamily D hg k₀ k₁ a)
    (p q:ℕ→ℝ) (Z:∀n,Solution D (p n) (q n)) (hratio:∀n,q n/p n∈Icc k₀ k₁) : Prop :=
  ∃M:ℕ,∃hP:∀n,F.P≤p (n+M),∃β:ℕ→closedBall a F.R,
    Tendsto (fun n=>(β n:Fin N→Plane)) atTop (𝓝 a) ∧
    ∀ᶠn in atTop,(β n:Fin N→Plane)∈ball a F.s ∧
      EqOn (Z (n+M)).u ((F.A (p (n+M)) (hP n)).uf ⟨q (n+M)/p (n+M),hratio (n+M)⟩ (β n))
        (closure D.region) ∧
      EqOn (Z (n+M)).v ((F.A (p (n+M)) (hP n)).vf ⟨q (n+M)/p (n+M),hratio (n+M)⟩ (β n))
        (closure D.region) ∧
      ((F.A (p (n+M)) (hP n)).a (⟨q (n+M)/p (n+M),hratio (n+M)⟩,β n)).c=0 ∧
      (F.A (p (n+M)) (hP n)).ambientForce ⟨q (n+M)/p (n+M),hratio (n+M)⟩ (β n)=0 ∧
      ∀γ:closedBall a F.R,(γ:Fin N→Plane)∈ball a F.s →
        EqOn (Z (n+M)).u ((F.A (p (n+M)) (hP n)).uf ⟨q (n+M)/p (n+M),hratio (n+M)⟩ γ)
          (closure D.region) →
        EqOn (Z (n+M)).v ((F.A (p (n+M)) (hP n)).vf ⟨q (n+M)/p (n+M),hratio (n+M)⟩ γ)
          (closure D.region) → γ=β n

def QuantizedFiniteCores.ConcreteOrderedIdentification {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {hp₀:∀n,0<p n} {hq₀:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    {k₀ k₁:ℝ} (Q:QuantizedFiniteCores D hg p q hp₀ hq₀ Z k₀ k₁)
    (hratio:∀n,q n/p n∈Icc k₀ k₁) : Prop :=
  ∀e:Fin Q.atoms.points.card≃{a // a∈Q.atoms.points},
    ∃F:OrderedNeighborhoodFamily D hg k₀ k₁ (fun i=>(e i).val.val),F.Represents p q Z hratio

theorem QuantizedFiniteCores.concrete_ordered_identification {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    (hconn:IsPreconnected D.region) {p q:ℕ→ℝ}
    {hp₀:∀n,0<p n} {hq₀:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    {k₀ k₁ κ:ℝ} (Q:QuantizedFiniteCores D hg p q hp₀ hq₀ Z k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1) : Q.ConcreteOrderedIdentification hratio := by
  classical
  let :NeZero Q.atoms.points.card:=⟨Finset.card_ne_zero.mpr Q.nonempty⟩
  intro e
  let a:Fin Q.atoms.points.card→Plane:=fun i=>(e i).val.val
  have ha:a∈admissibleConfigurations Q.atoms.points.card D.region:=by
    refine ⟨fun i=>Q.atoms.inside (e i) (e i).property,?_⟩
    intro i j hij he
    apply hij
    apply e.injective
    exact Subtype.ext (Subtype.ext he)
  obtain ⟨F⟩:=exists_ordered_neighborhood_family D hg hholder hα hα1 hconn hk₀
    ((hratio 0).1.trans (hratio 0).2) a ha
  obtain ⟨M,hM⟩:=eventually_atTop.mp (hpt.eventually_ge_atTop F.P)
  have hP:∀n,F.P≤p (n+M):=fun n=>hM (n+M) (Nat.le_add_left _ _)
  let J:ℕ→ℕ:=fun n=>n+M
  have hJ:StrictMono J:=fun i j hij=>Nat.add_lt_add_right hij M
  let Q':=Q.subsequence hconn hpt hqt hk₀ hratio J hJ
  have hKs:closedBall a (F.R/2)⊆interior (closedBall a F.R):=by
    rw [interior_closedBall a F.R_pos.ne']
    exact closedBall_subset_ball (by linarith [F.R_pos])
  have hOKs:ball a F.s⊆closedBall a (F.R/2):=by
    intro x hx
    exact mem_closedBall.mpr ((mem_ball.mp hx).le.trans (by linarith [F.s_le_R,F.R_pos]))
  have hlabel:∀x∈ball a F.s,∀y∈ball a F.s,∀i,‖y i-x i‖≤F.ρ/2:=by
    intro x hx y hy i
    have hx':‖x-a‖<F.s:=by simpa only [mem_ball,dist_eq_norm] using hx
    have hy':‖y-a‖<F.s:=by simpa only [mem_ball,dist_eq_norm] using hy
    calc
      ‖y i-x i‖≤‖y-x‖:=norm_le_pi_norm (y-x) i
      _≤‖y-a‖+‖a-x‖:=norm_sub_le_norm_sub_add_norm_sub y a x
      _≤F.ρ/2:=by rw [norm_sub_rev a x]; linarith [F.s_le_ρ]
  obtain ⟨β,hβt,hβ⟩:=Q'.same_family_ordered_unique hconn (fun n=>hp (J n)) (fun n=>hq (J n))
    (hpt.comp hJ.tendsto_atTop) (hqt.comp hJ.tendsto_atTop) hk₀ (fun n=>hratio (J n))
    (hκ.comp hJ.tendsto_atTop) F.interval e hholder hα hα1 F.hm F.ρ_pos F.H_nonneg F.Cg_nonneg
    (isCompact_closedBall a F.R) (convex_closedBall a F.R) F.admissible
    (isCompact_closedBall a (F.R/2)) hKs (ball a F.s) isOpen_ball hOKs hlabel
    F.inside F.separated F.hσ F.hσ2 F.hη F.hη1 F.hηm F.χsmooth F.χnear F.χrange F.χzero
    F.χone F.Ccorr_pos (fun n=>F.A (p (n+M)) (hP n)) (mem_ball_self F.s_pos)
  exact ⟨F,M,hP,β,hβt,hβ⟩

end PlanarArxiv.Multicore
