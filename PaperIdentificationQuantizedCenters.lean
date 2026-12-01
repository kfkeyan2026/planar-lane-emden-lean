import PaperIdentificationPeakConfiguration

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric
open scoped Topology NNReal ContDiff
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower RadialPower.Matching
open PlanarArxiv.Construction PlanarArxiv.BoundaryGeometry.HolderGeometry
local notation "Plane" => PlanarPDE.Plane

theorem QuantizedFiniteCores.same_family_centers_tendsto {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    (hconn:IsPreconnected D.region) {p q:ℕ→ℝ}
    {hp₀:∀n,0<p n} {hq₀:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    {k₀ k₁ κ m l u:ℝ}
    (Q:QuantizedFiniteCores D hg p q hp₀ hq₀ Z k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (e:Fin Q.atoms.points.card≃{a // a∈Q.atoms.points})
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1) {σ η ρb H Cg Ccorr Cforce:ℝ}
    (hm:2+σ < m) (hρb:0<ρb) (hH:0≤H) (hCg:0≤Cg)
    {K:Set (Fin Q.atoms.points.card→Plane)} (hK:IsCompact K) (hConv:Convex ℝ K)
    (hsub:K⊆admissibleConfigurations Q.atoms.points.card D.region)
    (hinside:∀x∈K,∀i,ball (x i) (4*ρb)⊆D.region)
    (hsepb:∀x∈K,∀i j,i≠j→Disjoint (ball (x i) (4*ρb)) (ball (x j) (4*ρb)))
    (hσ:0<σ) (hσ2:σ≤2) (hη:0<η) (hη1:η<1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχ:ContDiff ℝ ∞ χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχ01:∀s,χ s∈Icc (0:ℝ) 1) (hχcut:∀s,2*ρb ≤ s → χ s=0)
    (A:∀n,ActualC1ReducedFamily D.isOpen (D.compact.isBounded.subset subset_closure)
      hg k₀ k₁ ρb H Cg m η Ccorr Cforce (p n) χ K)
    (ha:(fun i:Fin Q.atoms.points.card=>(e i).val.val)∈interior K) :
    ∃β:ℕ→K,Tendsto (fun n=>(β n:Fin Q.atoms.points.card→Plane)) atTop
      (𝓝 (fun i=>(e i).val.val)) ∧
      ∀ᶠn in atTop,(β n:Fin Q.atoms.points.card→Plane)∈interior K ∧
        EqOn (Z n).u ((A n).uf ⟨q n/p n,hratio n⟩ (β n)) (closure D.region) ∧
        EqOn (Z n).v ((A n).vf ⟨q n/p n,hratio n⟩ (β n)) (closure D.region) ∧
        ((A n).a (⟨q n/p n,hratio n⟩,β n)).c=0 ∧
        (A n).ambientForce ⟨q n/p n,hratio n⟩ (β n)=0 := by
  obtain ⟨ρ,hρ,ξ,hball,hsep,hmax,Hentry⟩:=Q.core_description_exists
  have hraw:Tendsto (fun n i=>ξ (e i) n) atTop (𝓝 (fun i=>(e i).val.val)):=
    tendsto_pi_nhds.mpr (fun i=>Hentry.centers (e i) (e i).property)
  obtain ⟨K₀,hK₀,hK₀sub,ξ₀,hξ₀t,hξ₀⟩:=compact_inner_configuration_path ha hraw
  have hh:=Q.same_family_identification hconn hp hq hpt hqt hk₀ hratio hκ hJ
    hρ hball hsep ξ hmax e hholder hα hα1 hm hρb hH hCg hK hConv hsub hK₀ hK₀sub
    hinside hsepb hσ hσ2 hη hη1 hηm hχ hnear hχ01 hχcut A ξ₀ hξ₀
  refine center_sequence_of_eventual_representation (interior_subset ha) hpt ξ₀ hξ₀t
    (fun n β=>(β:Fin Q.atoms.points.card→Plane)∈interior K ∧
      EqOn (Z n).u ((A n).uf ⟨q n/p n,hratio n⟩ β) (closure D.region) ∧
      EqOn (Z n).v ((A n).vf ⟨q n/p n,hratio n⟩ β) (closure D.region) ∧
      ((A n).a (⟨q n/p n,hratio n⟩,β)).c=0 ∧
      (A n).ambientForce ⟨q n/p n,hratio n⟩ β=0) ?_
  obtain ⟨C,hC,hh⟩:=hh
  refine ⟨C,hC,?_⟩
  filter_upwards [hh] with n hn
  obtain ⟨β,hint,hmove,hrest⟩:=hn
  exact ⟨β,hmove,hint,hrest⟩

end PlanarArxiv.Multicore
