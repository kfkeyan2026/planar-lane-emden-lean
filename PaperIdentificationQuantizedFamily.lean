import PaperIdentificationClosedBackgroundDistance
import PaperIdentificationParameterMargins
import PaperIdentificationTubeTransfer

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators NNReal ContDiff
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower RadialPower.Matching
open PlanarArxiv.Construction PlanarArxiv.BoundaryGeometry.HolderGeometry
local notation "Plane" => PlanarPDE.Plane

theorem QuantizedFiniteCores.same_family_identification {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    (hconn:IsPreconnected D.region) {p q:ℕ→ℝ}
    {hp₀:∀n,0<p n} {hq₀:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    {ρ k₀ k₁ κ m l u:ℝ}
    (Q:QuantizedFiniteCores D hg p q hp₀ hq₀ Z k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hρ:0<ρ) (hball:∀a∈Q.atoms.points,closedBall (a:Plane) (8*ρ)⊆D.region)
    (hsep:∀a∈Q.atoms.points,∀b∈Q.atoms.points,b≠a→
      Disjoint (closedBall (a:Plane) (8*ρ)) (closedBall (b:Plane) (8*ρ)))
    (ξ:closure D.region→ℕ→Plane)
    (hmax:∀a∈Q.atoms.points,∀n,ξ a n∈closedBall (a:Plane) (4*ρ) ∧
      IsMaxOn (Z n).v (closedBall (a:Plane) (4*ρ)) (ξ a n))
    (e:Fin Q.atoms.points.card≃{a // a∈Q.atoms.points})
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1) {σ η ρb H Cg Ccorr Cforce:ℝ}
    (hm:2+σ < m) (hρb:0<ρb) (hH:0≤H) (hCg:0≤Cg)
    {K K₀:Set (Fin Q.atoms.points.card→Plane)} (hK:IsCompact K) (hConv:Convex ℝ K)
    (hsub:K⊆admissibleConfigurations Q.atoms.points.card D.region)
    (hK₀:IsCompact K₀) (hK₀sub:K₀⊆interior K)
    (hinside:∀x∈K,∀i,ball (x i) (4*ρb)⊆D.region)
    (hsepb:∀x∈K,∀i j,i≠j→Disjoint (ball (x i) (4*ρb)) (ball (x j) (4*ρb)))
    (hσ:0<σ) (hσ2:σ≤2) (hη:0<η) (hη1:η<1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχ:ContDiff ℝ ∞ χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχ01:∀s,χ s∈Icc (0:ℝ) 1) (hχcut:∀s,2*ρb ≤ s → χ s=0)
    (A:∀n,ActualC1ReducedFamily D.isOpen (D.compact.isBounded.subset subset_closure)
      hg k₀ k₁ ρb H Cg m η Ccorr Cforce (p n) χ K)
    (ξ₀:ℕ→K)
    (hξ₀:∀ᶠn in atTop,(ξ₀ n:Fin Q.atoms.points.card→Plane)=(fun i=>ξ (e i) n) ∧
      (ξ₀ n:Fin Q.atoms.points.card→Plane)∈K₀) :
    ∃C>0,∀ᶠn in atTop,∃β:K,(β:Fin Q.atoms.points.card→Plane)∈interior K ∧
      ‖(β:Fin Q.atoms.points.card→Plane)-(ξ₀ n:Fin Q.atoms.points.card→Plane)‖≤C/p n ∧
      EqOn (Z n).u ((A n).uf ⟨q n/p n,hratio n⟩ β) (closure D.region) ∧
      EqOn (Z n).v ((A n).vf ⟨q n/p n,hratio n⟩ β) (closure D.region) ∧
      ((A n).a (⟨q n/p n,hratio n⟩,β)).c=0 ∧
      (A n).ambientForce ⟨q n/p n,hratio n⟩ β=0 := by
  obtain ⟨m₀,γ,hmm,hγ,hγ1,hmγ,hmass⟩:=identification_parameter_margins hJ hk₀ (by linarith)
  let kn:=fun n=>(⟨q n/p n,hratio n⟩:Icc k₀ k₁)
  let d:=fun n=>(A n).d (kn n,ξ₀ n)
  have hdata:∀ᶠn in atTop,(d n).p=p n ∧ (d n).κ=q n/p n ∧
      (d n).ξ=fun i=>ξ (e i) n:=by
    filter_upwards [hξ₀] with n hn
    exact ⟨(A n).hdp _,(A n).hdk _,((A n).hdx _).trans hn.1⟩
  have herr:=Q.actual_closed_background_distance hconn hp hq hpt hqt hk₀ hratio hκ hJ
    hγ hγ1 hmγ hmm hmass hρ hball hsep ξ hmax e
    (show 0<ρ/8 by positivity) (show 4*(ρ/8)≤ρ by linarith) hK
    (fun x hx=>(hsub hx).1) (fun x hx i j he=>by
      by_contra hij
      exact (hsub hx).2 i j hij he) d hdata
  exact same_family_identification_of_closed_error D hg hholder hα hα1 hJ hk₀
    ((hratio 0).1.trans (hratio 0).2) hm hρb hH hCg hK hConv hsub hK₀ hK₀sub
    hinside hsepb hσ hσ2 hη hη1 hηm hχ hnear hχ01 hχcut hpt kn
    (fun n=>(div_mul_cancel₀ _ (hp₀ n).ne').symm) A ξ₀ (hξ₀.mono (fun _ h=>h.2)) Z herr

end PlanarArxiv.Multicore
