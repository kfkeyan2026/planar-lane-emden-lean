import PaperIdentificationOrderedFamily
import PaperIdentificationQuantizedSubsequence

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

def QuantizedFiniteCores.OrderedIdentification {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {hp₀:∀n,0<p n} {hq₀:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    {k₀ k₁:ℝ} (Q:QuantizedFiniteCores D hg p q hp₀ hq₀ Z k₀ k₁)
    (hratio:∀n,q n/p n∈Icc k₀ k₁) : Prop :=
  ∀ {m l u:ℝ}
    (_hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (e:Fin Q.atoms.points.card≃{a // a∈Q.atoms.points})
    {σ η ρb H Cg Ccorr Cforce:ℝ}
    (_hm:2+σ < m) (_hρb:0<ρb) (_hH:0≤H) (_hCg:0≤Cg)
    {K Ks:Set (Fin Q.atoms.points.card→Plane)} (_hK:IsCompact K) (_hConv:Convex ℝ K)
    (_hsub:K⊆admissibleConfigurations Q.atoms.points.card D.region)
    (_hKs:IsCompact Ks) (_hKssub:Ks⊆interior K)
    (O:Set (Fin Q.atoms.points.card→Plane)) (_hO:IsOpen O) (_hOKs:O⊆Ks)
    (_hlabel:∀x∈O,∀y∈O,∀i,‖y i-x i‖≤ρb/2)
    (_hinside:∀x∈K,∀i,ball (x i) (4*ρb)⊆D.region)
    (_hsepb:∀x∈K,∀i j,i≠j→Disjoint (ball (x i) (4*ρb)) (ball (x j) (4*ρb)))
    (_hσ:0<σ) (_hσ2:σ≤2) (_hη:0<η) (_hη1:η<1) (_hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (_hχ:ContDiff ℝ ∞ χ) (_hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (_hχ01:∀s,χ s∈Icc (0:ℝ) 1) (_hχcut:∀s,2*ρb ≤ s → χ s=0)
    (_hχone : ∀s, 0 ≤ s → s ≤ ρb → χ s=1) (_hCcorr:0<Ccorr)
    (A:∀n,ActualC1ReducedFamily D.isOpen (D.compact.isBounded.subset subset_closure)
      hg k₀ k₁ ρb H Cg m η Ccorr Cforce (p n) χ K)
    (_ha:(fun i:Fin Q.atoms.points.card=>(e i).val.val)∈O),
    ∃β:ℕ→K,Tendsto (fun n=>(β n:Fin Q.atoms.points.card→Plane)) atTop
      (𝓝 (fun i=>(e i).val.val)) ∧
      ∀ᶠn in atTop,(β n:Fin Q.atoms.points.card→Plane)∈O ∧
        EqOn (Z n).u ((A n).uf ⟨q n/p n,hratio n⟩ (β n)) (closure D.region) ∧
        EqOn (Z n).v ((A n).vf ⟨q n/p n,hratio n⟩ (β n)) (closure D.region) ∧
        ((A n).a (⟨q n/p n,hratio n⟩,β n)).c=0 ∧
        (A n).ambientForce ⟨q n/p n,hratio n⟩ (β n)=0 ∧
        ∀γ:K,(γ:Fin Q.atoms.points.card→Plane)∈O→
          EqOn (Z n).u ((A n).uf ⟨q n/p n,hratio n⟩ γ) (closure D.region)→
          EqOn (Z n).v ((A n).vf ⟨q n/p n,hratio n⟩ γ) (closure D.region) → γ=β n

theorem QuantizedFiniteCores.ordered_identification {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    (hconn:IsPreconnected D.region) {p q:ℕ→ℝ}
    {hp₀:∀n,0<p n} {hq₀:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    {k₀ k₁ κ:ℝ} (Q:QuantizedFiniteCores D hg p q hp₀ hq₀ Z k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1) : Q.OrderedIdentification hratio := by
  intro m l u hJ e σ η ρb H Cg Ccorr Cforce hm hρb hH hCg K Ks hK hConv hsub
    hKs hKssub O hO hOKs hlabel hinside hsep hσ hσ2 hη hη1 hηm χ hχ hnear hχ01 hχcut
    hχone hCcorr A ha
  exact Q.same_family_ordered_unique hconn hp hq hpt hqt hk₀ hratio hκ hJ e hholder hα hα1
    hm hρb hH hCg hK hConv hsub hKs hKssub O hO hOKs hlabel hinside hsep
    hσ hσ2 hη hη1 hηm hχ hnear hχ01 hχcut hχone hCcorr A ha

end PlanarArxiv.Multicore
