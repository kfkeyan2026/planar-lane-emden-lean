import PaperAnnulusPolygonBarrier

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary
local notation "E" => PlanarPDE.Plane

private theorem bracket_inside_sublevel {f:ℝ→ℝ} {d s e T:ℝ}
    (hds:d < s) (hse:s < e) (hf:∀x∈Icc d e,DifferentiableAt ℝ f x)
    (hd:T≤f d) (he:T≤f e) (hs:f s<T):
    ∃u v,d<u ∧ u<v ∧ v<e ∧ deriv f u<0 ∧ 0<deriv f v ∧ ∀t∈Icc u v,f t<T:=by
  have hcont {a b:ℝ} (hab:Icc a b⊆Icc d e):ContinuousOn f (Icc a b):=
    fun x hx=>(hf x (hab hx)).continuousAt.continuousWithinAt
  let K (a b:ℝ):=f ⁻¹' Ici T ∩ Icc a b
  have hK {a b:ℝ} (hab:Icc a b⊆Icc d e):IsCompact (K a b):=by
    obtain ⟨L,hL,h⟩:=continuousOn_iff_isClosed.mp (hcont hab) (Ici T) isClosed_Ici
    unfold K
    rw [h]
    exact isCompact_Icc.inter_left hL
  obtain ⟨a,ha⟩:=(hK (Icc_subset_Icc_right hse.le)).exists_isGreatest
    (show (K d s).Nonempty from ⟨d,hd,left_mem_Icc.mpr hds.le⟩)
  obtain ⟨b,hb⟩:=(hK (Icc_subset_Icc_left hds.le)).exists_isLeast
    (show (K s e).Nonempty from ⟨e,he,right_mem_Icc.mpr hse.le⟩)
  have haT:T≤f a:=ha.1.1
  have hbT:T≤f b:=hb.1.1
  have hda:d≤a:=ha.1.2.1
  have has:a < s:=lt_of_le_of_ne ha.1.2.2 (fun h=>hs.not_ge (h ▸ haT))
  have hsb:s < b:=lt_of_le_of_ne hb.1.2.1 (fun h=>hs.not_ge (h.symm ▸ hbT))
  have hbe:b≤e:=hb.1.2.2
  have h₁:Icc a s⊆Icc d e:=Icc_subset_Icc hda hse.le
  have h₂:Icc s b⊆Icc d e:=Icc_subset_Icc hds.le hbe
  obtain ⟨u,hu,hur⟩:=exists_deriv_eq_slope f has (hcont h₁)
    (fun x hx=>(hf x (h₁ ⟨hx.1.le,hx.2.le⟩)).differentiableWithinAt)
  obtain ⟨v,hv,hvr⟩:=exists_deriv_eq_slope f hsb (hcont h₂)
    (fun x hx=>(hf x (h₂ ⟨hx.1.le,hx.2.le⟩)).differentiableWithinAt)
  refine ⟨u,v,hda.trans_lt hu.1,hu.2.trans hv.1,hv.2.trans_le hbe,?_,?_,?_⟩
  · rw [hur];exact div_neg_of_neg_of_pos (sub_neg.mpr (hs.trans_le haT)) (sub_pos.mpr has)
  · rw [hvr];exact div_pos (sub_pos.mpr (hs.trans_le hbT)) (sub_pos.mpr hsb)
  · intro t ht
    by_contra! h
    by_cases hts:t ≤ s
    · exact (hu.1.trans_le ht.1).not_ge (ha.2 (show t∈K d s from ⟨h,hda.trans (hu.1.le.trans ht.1),hts⟩))
    · exact (ht.2.trans_lt hv.2).not_ge (hb.2 (show t∈K s e from ⟨h,le_of_not_ge hts,ht.2.trans (hv.2.le.trans hbe)⟩))

/-- For the actual regular polygon potential in the physical annulus,
one fixed compact radial interval has opposing derivative signs and a
strict energy gap along its whole length. -/
theorem polygon_potential_bracket {k:ℕ} [NeZero k] (hk:2≤k) {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x):
    let D:=annulusDomain r b hr hrb
    let f:=polygonPotential (k:=k) D hg
    ∃u v c:ℝ,r<u ∧ u<v ∧ v<b ∧ 0<c ∧ deriv f u<0 ∧ 0<deriv f v ∧
      ∀t∈Icc u v,∀x∈D.region,f t≤Perron.robinValue D hg x-c:=by
  intro D f
  obtain ⟨s,hs,_hz,_hpos,_hu,hmin⟩:=annulus_unique_critical_radius hr hrb hg
  have hx:=polygon_mem hr hs (0:Fin k)
  have hxnorm:=polygon_norm (hr.trans hs.1).le (0:Fin k)
  have hR:=(hmin _ hx).mpr hxnorm
  have hval:f s<Perron.robinValue D hg (polygon s (0:Fin k)):=by
    have he:=robin_eq_logRadius hr hrb hg hx
    rw [hxnorm] at he
    exact (polygon_strict_improvement hk hr hrb hg hs).trans_eq he.symm
  obtain ⟨T,hT,hTR⟩:=exists_between hval
  obtain ⟨d,hd,e,he,hleft,hright⟩:=polygon_sublevel_trapped (k:=k) hr hrb hg T s hs hT.le
  obtain ⟨u,v,hdu,huv,hve,hu,hv,hall⟩:=bracket_inside_sublevel hd.2 he.1
    (fun t ht=>polygonPotential_differentiable (k:=k) hr hrb hg ⟨hd.1.trans_le ht.1,ht.2.trans_lt he.2⟩)
    hleft.le hright.le hT
  refine ⟨u,v,_,hd.1.trans hdu,huv,hve.trans he.2,sub_pos.mpr hTR,hu,hv,?_⟩
  intro t ht x hx'
  have hh:=hR.2 (mem_image_of_mem (Perron.robinValue D hg) hx')
  have hv':f t<T:=hall t ht
  linarith

end PlanarArxiv.AnnularGreen
