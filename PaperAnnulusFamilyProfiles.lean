import PaperAnnulusEquivariantFamily
import PaperCentersSelectedInnerScale
import PaperConstructionSelectedEnergyMeasures
import PaperConstructionSelectedLocalPeaks

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal BoundedContinuousFunction
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry PlanarArxiv.Construction
open RadialPower RadialPower.Matching
local notation "E" => PlanarPDE.Plane

variable {k:ℕ} {D:Domain} {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {k₀ k₁:ℝ} {K:Set (Fin k→E)}

structure EquivariantFamily.ProfileFamily (F:EquivariantFamily D hg k₀ k₁ K) (Q:ℝ) where
  start : ℝ
  large : max F.P Q ≤ start
  B : (p:ℝ)→start ≤ p→ActualReducedFamily D.isOpen (D.compact.isBounded.subset subset_closure)
    hg k₀ k₁ F.ρ F.H F.Cg F.m F.η F.Ccorr F.Ccorr p F.χ F.neighborhood
  agrees : ∀p hp,
    let A:=F.A p ((le_max_left _ _).trans (large.trans hp))
    let b:=B p hp
    b.c=A.c ∧ (∀t x,b.correctedU t x=(A.d t).sumU x+(A.a t).φ x) ∧
      (∀t x,b.correctedV t x=(A.d t).sumV x+(A.a t).ψ x)
  inner : ∀Ξ:(p:ℝ)→start ≤ p→Icc k₀ k₁→F.neighborhood,SelectedInnerScale B Ξ
  peaks : ∀Ξ:(p:ℝ)→start ≤ p→Icc k₀ k₁→F.neighborhood,SelectedLocalPeaks B Ξ

theorem EquivariantFamily.profiles (F:EquivariantFamily D hg k₀ k₁ K) (Q:ℝ)
    {α:ℝ≥0} (hh:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x) (hα:0<α) (hα1:α<1)
    (hk₀:0<k₀) (hk:k₀ ≤ k₁):Nonempty (F.ProfileFamily Q):=by
  classical
  obtain ⟨hm,hσ,hσ₂,hη,hη₁,hηm⟩:=F.parameters
  obtain ⟨hρ,hH,hCg,_hP,hM,_hC⟩:=F.constants
  have hcut (s:ℝ) (hs:3*F.ρ ≤ s):F.χ s=0:=F.cutoffZero s (by linarith)
  have hχb (s:ℝ):|F.χ s| ≤ 1:=by rw [abs_of_nonneg (F.cutoffRange s).1];exact (F.cutoffRange s).2
  let hb:=D.compact.isBounded.subset subset_closure
  obtain ⟨R,_hR,hB⟩:=main_properties_same_reduced_family (Ccorr:=F.Ccorr) (C:=F.C)
    D.isOpen hb hg hh hα hα1 F.interval hk₀ hk hm hρ hH hCg.le F.compact F.admissible F.balls F.separated
    hσ hσ₂ hη hη₁ hηm hχb F.cutoffC2 F.cutoffNear hcut
  let T:=max (max F.P Q) R
  have hP:F.P ≤ T:=(le_max_left _ _).trans (le_max_left _ _)
  let B (p:ℝ) (hp:T ≤ p):=(hB p ((le_max_right _ _).trans hp) (F.A p (hP.trans hp))).choose
  refine ⟨⟨T,le_max_left _ _,B,?_,?_,?_⟩⟩
  · intro p hp
    exact (hB p ((le_max_right _ _).trans hp) (F.A p (hP.trans hp))).choose_spec.2.2
  · intro Ξ
    exact actual_selected_inner_scale D.isOpen hb hg hh hα hα1 F.interval hk₀ hk hm hρ hH hCg.le F.compact
      F.balls F.separated hσ hσ₂ hη hη₁ hηm hχb F.cutoffC2 F.cutoffNear F.cutoffOne hcut hM hM.le B Ξ
  · intro Ξ
    exact actual_selected_local_peaks D.isOpen hb hg hh hα hα1 F.interval hk₀ hk (by linarith) hρ hH hCg.le
      hη hM F.compact F.balls F.separated B Ξ

end PlanarArxiv.AnnularGreen
