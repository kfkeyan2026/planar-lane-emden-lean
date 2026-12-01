import PaperIdentificationConfigurationRestriction
import PaperIdentificationQuantizedCenters
import PaperIdentificationOrderedEnumeration
import PaperAnnulusShellClassification

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology ContDiff NNReal
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry
open Construction Multicore
local notation "E" => PlanarPDE.Plane

theorem EquivariantFamily.identify_quantized_path {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {N:ℕ} {k₀ k₁:ℝ} {K:Set (Fin N→E)}
    (F:EquivariantFamily D hg k₀ k₁ K) (hχ:ContDiff ℝ ∞ F.χ)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα₁:α<1) (hconn:IsPreconnected D.region) (hk₀:0<k₀)
    (p:ℕ→ℝ) (hp:∀n,F.P≤p n) (hp₁:∀n,1<p n) (hpt:Tendsto p atTop atTop)
    (κn:ℕ→Icc k₀ k₁) (hq₁:∀n,1<(κn n:ℝ)*p n)
    {κ:ℝ} (hκ:Tendsto (fun n=>(κn n:ℝ)) atTop (𝓝 κ))
    {hp₀:∀n,0<p n} {hq₀:∀n,0<(κn n:ℝ)*p n}
    (Z:∀n,Solution D (p n) ((κn n:ℝ)*p n))
    (Q:QuantizedFiniteCores D hg p (fun n=>(κn n:ℝ)*p n) hp₀ hq₀ Z k₀ k₁)
    (a:Fin N→E) (ha:a∈K) (himage:Q.atoms.points.image Subtype.val=Finset.univ.image a):
    ∃β:ℕ→Fin N→E,Tendsto β atTop (𝓝 a) ∧ ∀ᶠn in atTop,
      (F.A (p n) (hp n)).ambientForce (κn n) (β n)=0 ∧
      EqOn (Z n).u ((F.A (p n) (hp n)).uf (κn n) (β n)) (closure D.region) ∧
      EqOn (Z n).v ((F.A (p n) (hp n)).vf (κn n) (β n)) (closure D.region):=by
  classical
  have had:=F.admissible (interior_subset (F.inside ha))
  have hinj:Function.Injective a:=by
    intro i j he
    by_contra hn
    exact had.2 i j hn he
  obtain ⟨hcard,e,he⟩:=ordered_energy_atom_enumeration D Q.atoms.points a hinj had.1 himage
  subst N
  have heq:(fun i:Fin Q.atoms.points.card=>(e i).val.val)=a:=funext he
  obtain ⟨R,hR,hball⟩:=Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp (F.inside ha))
  let J:=closedBall a R
  have hJK:J⊆F.neighborhood:=hball
  have hG:=fun x hx=>canonical_configuration_gradient_contDiffAt D.isOpen (D.compact.isBounded.subset subset_closure)
    hg hholder hα hα₁ (F.admissible (a:=x) hx)
  let A':=fun n=>(F.A (p n) (hp n)).restrictTo hJK F.compact hG
  obtain ⟨hρ,hH,hCg,_,_,_⟩:=F.constants
  obtain ⟨hm,hσ,hσ₂,hη,hη₁,hηm⟩:=F.parameters
  have hdiv n:((κn n:ℝ)*p n)/p n=(κn n:ℝ):=mul_div_cancel_right₀ _ (hp₀ n).ne'
  have hr:∀n,((κn n:ℝ)*p n)/p n∈Icc k₀ k₁:=fun n=>(hdiv n).symm ▸ (κn n).property
  have hqt:Tendsto (fun n=>(κn n:ℝ)*p n) atTop atTop:=tendsto_atTop_mono
    (fun n=>mul_le_mul_of_nonneg_right (κn n).property.1 (hp₀ n).le) (hpt.const_mul_atTop hk₀)
  have haj:(fun i:Fin Q.atoms.points.card=>(e i).val.val)∈interior J:=by
    rw [heq,interior_closedBall a hR.ne'];exact mem_ball_self hR
  obtain ⟨β,hβt,hβ⟩:=Q.same_family_centers_tendsto hconn hp₁ hq₁ hpt hqt hk₀ hr
    (by simpa only [hdiv] using hκ) F.interval e hholder hα hα₁ hm hρ hH hCg.le (isCompact_closedBall a R)
    (convex_closedBall a R) (hJK.trans F.admissible)
    (fun x hx=>F.balls x (hJK hx)) (fun x hx=>F.separated x (hJK hx)) hσ hσ₂ hη hη₁ hηm
    hχ F.cutoffNear F.cutoffRange F.cutoffZero A' haj
  refine ⟨fun n=>(β n).val,heq ▸ hβt,?_⟩
  filter_upwards [hβ] with n hn
  have heκ:(⟨((κn n:ℝ)*p n)/p n,hr n⟩:Icc k₀ k₁)=κn n:=Subtype.ext (hdiv n)
  rw [heκ] at hn
  exact ⟨hn.2.2.2.2,hn.2.1,hn.2.2.1⟩

end PlanarArxiv.AnnularGreen
