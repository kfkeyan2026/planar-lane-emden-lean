import PaperAnnulusPolygonForceZero

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
open RadialPower.Matching
local notation "E" => PlanarPDE.Plane

/-- Physical solutions at zeros of one family, for every sufficiently large
exponent and every exponent ratio in the prescribed compact interval. -/
structure PolygonBranch (k:ℕ) [NeZero k] {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x) (k₀ k₁:ℝ) where
  u : ℝ
  v : ℝ
  gap : ℝ
  radii : r<u ∧ u<v ∧ v<b
  gap_pos : 0<gap
  improves : ∀s∈Icc u v,∀x∈annulus r b,
    polygonPotential (k:=k) (annulusDomain r b hr hrb) hg s≤Perron.robinValue (annulusDomain r b hr hrb) hg x-gap
  family : EquivariantFamily (annulusDomain r b hr hrb) hg k₀ k₁ ((@polygon k _) '' Icc u v)
  threshold : ℝ
  large : family.P≤threshold
  radius : (p:ℝ)→threshold≤p→Icc k₀ k₁→Icc u v
  solution : (p:ℝ)→threshold≤p→(κ:Icc k₀ k₁)→Solution (annulusDomain r b hr hrb) p ((κ:ℝ)*p)
  zero : ∀p hp κ,(family.A p (large.trans hp)).ambientForce κ (polygon (radius p hp κ).val)=0
  fields : ∀p hp κ,
    let s:=radius p hp κ
    let x:family.neighborhood:=⟨polygon s,interior_subset (family.inside (mem_image_of_mem _ s.property))⟩
    let A:=family.A p (large.trans hp)
    A.c (κ,x)=0 ∧
      (solution p hp κ).u=(fun y=>(A.d (κ,x)).sumU y+(A.a (κ,x)).φ y) ∧
      (solution p hp κ).v=(fun y=>(A.d (κ,x)).sumV y+(A.a (κ,x)).ψ y)

theorem polygon_branch_exists {k:ℕ} [NeZero k] (hk:2≤k) {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x)
    {k₀ k₁:ℝ} (hk₀:0<k₀) (hκ:k₀≤k₁):Nonempty (PolygonBranch k hr hrb hg k₀ k₁):=by
  classical
  let D:=annulusDomain r b hr hrb
  obtain ⟨u,v,c,hru,huv,hvb,hc,hu,hv,hgap⟩:=polygon_potential_bracket hk hr hrb hg
  let K:=(@polygon k _) '' Icc u v
  have hK:IsCompact K:=isCompact_Icc.image continuous_polygon
  have hsub:K⊆admissibleConfigurations k D.region:=by
    rintro _ ⟨s,hs,rfl⟩
    have ht:s∈Ioo r b:=⟨hru.trans_le hs.1,hs.2.trans_lt hvb⟩
    exact ⟨polygon_mem hr ht,fun _ _ hij=>(polygon_injective (hr.trans ht.1)).ne hij⟩
  let hh:=annulus_holder_geometry hr hrb (α:=(1/2:ℝ≥0)) (by norm_num)
  obtain ⟨F⟩:=equivariant_family_exists D hg hh (by norm_num) (by norm_num) (annulus_preconnected hr)
    hk₀ hκ hK hsub
  obtain ⟨T,hT,hzero⟩:=polygon_force_zero_on_bracket hr hrb hg hru huv hvb F hu hv
  have hs (p:ℝ) (hp:T≤p) (κ:Icc k₀ k₁):∃s:Icc u v,(F.A p (hT.trans hp)).ambientForce κ (polygon s.val)=0:=by
    obtain ⟨s,hs,hz⟩:=hzero p (hT.trans hp) hp κ
    exact ⟨⟨s,hs⟩,hz⟩
  let s (p:ℝ) (hp:T≤p) (κ:Icc k₀ k₁):Icc u v:=(hs p hp κ).choose
  let x (p:ℝ) (hp:T≤p) (κ:Icc k₀ k₁):F.neighborhood:=
    ⟨polygon (s p hp κ),interior_subset (F.inside (mem_image_of_mem _ (s p hp κ).property))⟩
  have exactZero (p:ℝ) (hp:T≤p) (κ:Icc k₀ k₁):(F.A p (hT.trans hp)).ambientForce κ (x p hp κ)=0:=
    (hs p hp κ).choose_spec
  let hphys (p:ℝ) (hp:T≤p) (κ:Icc k₀ k₁):=F.physical p (hT.trans hp) κ (x p hp κ) (exactZero p hp κ)
  exact ⟨⟨u,v,c,⟨hru,huv,hvb⟩,hc,hgap,F,T,hT,s,fun p hp κ=>(hphys p hp κ).2.choose,exactZero,
    fun p hp κ=>⟨(hphys p hp κ).1,(hphys p hp κ).2.choose_spec⟩⟩⟩

end PlanarArxiv.AnnularGreen
