import PaperIdentificationQuantizedCenters
import PaperIdentificationOrderedTubeTransfer
import PaperIdentificationRepresentationForce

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

theorem QuantizedFiniteCores.same_family_ordered_unique {D:Domain}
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
    {K Ks:Set (Fin Q.atoms.points.card→Plane)} (hK:IsCompact K) (hConv:Convex ℝ K)
    (hsub:K⊆admissibleConfigurations Q.atoms.points.card D.region)
    (hKs:IsCompact Ks) (hKssub:Ks⊆interior K)
    (O:Set (Fin Q.atoms.points.card→Plane)) (hO:IsOpen O) (hOKs:O⊆Ks)
    (hlabel:∀x∈O,∀y∈O,∀i,‖y i-x i‖≤ρb/2)
    (hinside:∀x∈K,∀i,ball (x i) (4*ρb)⊆D.region)
    (hsepb:∀x∈K,∀i j,i≠j→Disjoint (ball (x i) (4*ρb)) (ball (x j) (4*ρb)))
    (hσ:0<σ) (hσ2:σ≤2) (hη:0<η) (hη1:η<1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχ:ContDiff ℝ ∞ χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχ01:∀s,χ s∈Icc (0:ℝ) 1) (hχcut:∀s,2*ρb ≤ s → χ s=0)
    (hχone : ∀s, 0 ≤ s → s ≤ ρb → χ s=1) (hCcorr:0<Ccorr)
    (A:∀n,ActualC1ReducedFamily D.isOpen (D.compact.isBounded.subset subset_closure)
      hg k₀ k₁ ρb H Cg m η Ccorr Cforce (p n) χ K)
    (ha:(fun i:Fin Q.atoms.points.card=>(e i).val.val)∈O) :
    ∃β:ℕ→K,Tendsto (fun n=>(β n:Fin Q.atoms.points.card→Plane)) atTop
      (𝓝 (fun i=>(e i).val.val)) ∧
      ∀ᶠn in atTop,(β n:Fin Q.atoms.points.card→Plane)∈O ∧
        EqOn (Z n).u ((A n).uf ⟨q n/p n,hratio n⟩ (β n)) (closure D.region) ∧
        EqOn (Z n).v ((A n).vf ⟨q n/p n,hratio n⟩ (β n)) (closure D.region) ∧
        ((A n).a (⟨q n/p n,hratio n⟩,β n)).c=0 ∧
        (A n).ambientForce ⟨q n/p n,hratio n⟩ (β n)=0 ∧
        ∀γ:K,(γ:Fin Q.atoms.points.card→Plane)∈O→
          EqOn (Z n).u ((A n).uf ⟨q n/p n,hratio n⟩ γ) (closure D.region)→
          EqOn (Z n).v ((A n).vf ⟨q n/p n,hratio n⟩ γ) (closure D.region) → γ=β n := by
  classical
  have haK:=hKssub (hOKs ha)
  obtain ⟨β,hβt,hβ⟩:=Q.same_family_centers_tendsto hconn hp hq hpt hqt hk₀ hratio hκ hJ
    e hholder hα hα1 hm hρb hH hCg hK hConv hsub hinside hsepb hσ hσ2 hη hη1 hηm
    hχ hnear hχ01 hχcut A haK
  obtain ⟨ρ,hρ,ξ,hball,hsep,hmax,Hentry⟩:=Q.core_description_exists
  have hraw:Tendsto (fun n i=>ξ (e i) n) atTop (𝓝 (fun i=>(e i).val.val)):=
    tendsto_pi_nhds.mpr (fun i=>Hentry.centers (e i) (e i).property)
  obtain ⟨K₀,hK₀,hK₀sub,y,_hyt,hy⟩:=compact_inner_configuration_path
    (K:=O) (by simpa only [hO.interior_eq] using ha) hraw
  let yK:ℕ→K:=fun n=>⟨(y n).val,interior_subset (hKssub (hOKs (y n).property))⟩
  let kn:=fun n=>(⟨q n/p n,hratio n⟩:Icc k₀ k₁)
  let d:=fun n=>(A n).d (kn n,yK n)
  have hdata:∀ᶠn in atTop,(d n).p=p n ∧ (d n).κ=q n/p n ∧
      (d n).ξ=fun i=>ξ (e i) n:=by
    filter_upwards [hy] with n hn
    exact ⟨(A n).hdp _,(A n).hdk _,((A n).hdx _).trans hn.1⟩
  obtain ⟨m₀,γ,hmm,hγ,hγ1,hmγ,hmass⟩:=identification_parameter_margins hJ hk₀ (by linarith)
  have herr:=Q.actual_closed_background_distance hconn hp hq hpt hqt hk₀ hratio hκ hJ
    hγ hγ1 hmγ hmm hmass hρ hball hsep ξ hmax e
    (show 0<ρ/8 by positivity) (show 4*(ρ/8)≤ρ by linarith) hK
    (fun x hx=>(hsub hx).1) (fun x hx i j he=>by
      by_contra hij
      exact (hsub hx).2 i j hij he) d hdata
  have hu:=same_family_unique_identification_of_closed_error D hg hholder hα hα1 hJ hk₀
    ((hratio 0).1.trans (hratio 0).2) hm hρb hH hCg hK hConv hsub hKs hKssub
    O hO hOKs hlabel hK₀ (fun x hx=>hO.interior_eq ▸ hK₀sub hx)
    hinside hsepb hσ hσ2 hη hη1 hηm hχ hnear hχ01 hχcut hχone hCcorr hpt kn
    (fun n=>(div_mul_cancel₀ _ (hp₀ n).ne').symm) A yK
    (hy.mono (fun _ h=>h.2)) Z herr
  refine ⟨β,hβt,?_⟩
  filter_upwards [hβ,hβt.eventually (hO.mem_nhds ha),hu] with n hn hβO hu
  refine ⟨hβO,hn.2.1,hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2,?_⟩
  intro γ hγO hγu hγv
  have hγf:=same_fields_ambient_force_zero (hp₀ n) (hq₀ n) hρb hinside (A n)
    ⟨q n/p n,hratio n⟩ (div_mul_cancel₀ _ (hp₀ n).ne').symm γ (Z n) hγu hγv
  obtain ⟨z,_hz,hunique⟩:=hu
  have heγ:=hunique ⟨γ,hγO⟩ ⟨hγf,hγu,hγv⟩
  have heβ:=hunique ⟨β n,hβO⟩ ⟨hn.2.2.2.2,hn.2.1,hn.2.2.1⟩
  exact congrArg Subtype.val (heγ.trans heβ.symm)

end PlanarArxiv.Multicore
