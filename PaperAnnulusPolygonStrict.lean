import PaperAnnulusPolygonAtoms
import PaperRobinGapSingle

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal BigOperators
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
open PlanarPDE.LeastEnergy.Actual PlanarArxiv.Concentration PlanarArxiv.Multicore PlanarArxiv.RobinGap
local notation "E" => PlanarPDE.Plane

theorem polygon_two_antipodal (s:ℝ):polygon s (1:Fin 2) = -polygon s (0:Fin 2):=by
  let χ:=ZMod.stdAddChar (N:=2)
  let i:=ZMod.finEquiv 2 (1:Fin 2)
  have hz:i+i=0:=by decide
  have hχ:χ i*χ i=1:=by rw [←AddChar.map_add_eq_mul,hz,AddChar.map_zero_eq_one]
  have hn:χ i≠1:=by
    intro h
    apply (show i≠0 by decide)
    exact ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one χ).symm)
  have hh:χ i=-1:=by
    rcases sq_eq_one_iff.mp ((pow_two _).trans hχ) with h|h
    · exact (hn h).elim
    · exact h
  have hdir:polygonDirection (1:Fin 2) = -polygonDirection (0:Fin 2):=by
    rw [polygonDirection_zero]
    change Complex.orthonormalBasisOneI.repr (χ i)=_
    rw [hh,map_neg]
  rw [polygon,polygon,hdir,smul_neg]

variable {k:ℕ} [NeZero k] {r b k₀ k₁:ℝ} {hr:0<r} {hrb:r<b}
    {hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x}

theorem PolygonBranch.negative_value_gap (S:PolygonBranch k hr hrb hg k₀ k₁) {s:ℝ} (hs:s∈Icc S.u S.v):
    let D:=annulusDomain r b hr hrb
    valueGap D hg k (actualInteractionEnergy D hg (@polygon k _ s))<0:=by
  intro D
  obtain ⟨a,ha,hmin⟩:=robin_minimum_attains_sInf D hg (annulus_preconnected hr)
  have hS:=S.improves s hs a ha
  have hE:actualInteractionEnergy D hg (@polygon k _ s)=(k:ℝ)*polygonPotential (k:=k) D hg s:=
    polygon_energy_eq hr hrb hg ⟨S.radii.1.trans_le hs.1,hs.2.trans_lt S.radii.2.2⟩
  have hc:0<(k:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  unfold valueGap
  rw [hE,←hmin]
  apply mul_neg_of_pos_of_neg (by positivity)
  exact sub_neg.mpr (mul_lt_mul_of_pos_left (by linarith [S.gap_pos]) hc)

theorem PolygonBranch.strict_energy_of_sharp_gap (S:PolygonBranch k hr hrb hg k₀ k₁)
    (hk₀:0<k₀) (hk:k₀ ≤ k₁)
    (hsharp:∀(p:ℕ→ℝ) (hp:∀n,S.threshold ≤ p n),Tendsto p atTop atTop→∀κ:ℕ→Icc k₀ k₁,
      SharpOnAtoms hg (fun n=>S.solution (p n) (hp n) (κ n))):
    let D:=annulusDomain r b hr hrb
    ∃T:ℝ,S.threshold ≤ T ∧ ∀p (hp:S.threshold ≤ p),T ≤ p→∀κ:Icc k₀ k₁,
      solutionEnergy (S.solution p hp κ)<(k:ℝ)*minimumEnergy D p ((κ:ℝ)*p):=by
  intro D
  have hh:=annulus_holder_geometry hr hrb (α:=(1/2:ℝ≥0)) (by norm_num)
  obtain ⟨W⟩:=S.family.profiles S.threshold hh (by norm_num) (by norm_num) hk₀ hk
  have hW:S.threshold ≤ W.start:=(le_max_right _ _).trans W.large
  by_contra! hbad
  have fail (n:ℕ):=hbad (max W.start (n:ℝ)) (hW.trans (le_max_left _ _))
  choose p hp hpn κ hE using fail
  have hpt:Tendsto p atTop atTop:=tendsto_atTop_mono
    (fun n=>(le_max_right _ _).trans (hpn n)) tendsto_natCast_atTop_atTop
  have hstart n:W.start ≤ p n:=(le_max_left _ _).trans (hpn n)
  let Z n:=S.solution (p n) (hp n) (κ n)
  let rad n:ℝ:=S.radius (p n) (hp n) (κ n)
  obtain ⟨a,ha,l,hl,hκ⟩:=(isCompact_Icc:IsCompact (Icc k₀ k₁)).tendsto_subseq'
    (Eventually.of_forall (fun n=>(κ n).property)).frequently
  obtain ⟨s,hs,m,hm,ht⟩:=(isCompact_Icc:IsCompact (Icc S.u S.v)).tendsto_subseq'
    (x:=fun n=>rad (l n)) (Eventually.of_forall (fun n=>(S.radius _ (hp (l n)) (κ (l n))).property)).frequently
  let j:=l∘m
  have hj:StrictMono j:=hl.comp hm
  obtain ⟨hp₀,hq₀,A,hA,_⟩:=S.energy_atoms W hk₀ hk (fun n=>hstart (j n)) (hpt.comp hj.tendsto_atTop)
    (fun n=>κ (j n)) (hκ.comp hm.tendsto_atTop) (hk₀.trans_le ha.1) ht hs
  have hdom:s∈Ioo r b:=⟨S.radii.1.trans_le hs.1,hs.2.trans_lt S.radii.2.2⟩
  have henum (z:closure D.region):z∈A.points ↔ ∃i:Fin k,polygon s i=(z:E):=by
    rw [hA]
    constructor
    · intro h
      obtain ⟨i,_,he⟩:=Finset.mem_map.mp h
      exact ⟨i,congrArg Subtype.val he⟩
    · rintro ⟨i,hi⟩
      exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,Subtype.ext hi⟩
  have hlim:=(hsharp p hp hpt κ) j hj hp₀ hq₀ A k (polygon s) (polygon_injective (hr.trans hdom.1))
    (polygon_mem hr hdom) henum
  have hnn:0 ≤ valueGap D hg k (actualInteractionEnergy D hg (@polygon k _ s)):=le_of_tendsto_of_tendsto'
    (tendsto_const_nhds (x:=(0:ℝ))) hlim (fun n=>mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hE (j n))))
  exact (S.negative_value_gap hs).not_ge hnn

end PlanarArxiv.AnnularGreen
