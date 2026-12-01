import ProjectionSobolevWitnessCongr
import ProjectionCutoffWeakWitness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace RadialPower.ProjectionBoundaryGeometry

theorem weakPartial_congr_ae {Ω : Set EuclideanPlane} {i : Fin 2}
    {f f' g g' : EuclideanPlane → ℝ}
    (hf : f =ᵐ[volume.restrict Ω] f') (hg : g =ᵐ[volume.restrict Ω] g')
    (h : DeGiorgi.HasWeakPartialDeriv i g f Ω) :
    DeGiorgi.HasWeakPartialDeriv i g' f' Ω := by
  intro φ hφ hc hs
  calc
    (∫ x in Ω, f' x*fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x in Ω, f x*fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      rw [hx]
    _ = -(∫ x in Ω, g x*φ x) := h φ hφ hc hs
    _ = -(∫ x in Ω, g' x*φ x) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx]

theorem weakGrad_eq_ae_on_eqOn {S T D : Set EuclideanPlane}
    (hD : IsOpen D) (hDS : D ⊆ S) (hDT : D ⊆ T)
    {u v : EuclideanPlane → ℝ} (wu : DeGiorgi.MemW1pWitness 2 u S)
    (wv : DeGiorgi.MemW1pWitness 2 v T) (he : EqOn v u D) (j : Fin 2) :
    (fun x => wv.weakGrad x j) =ᵐ[volume.restrict D] (fun x => wu.weakGrad x j) := by
  let wuD := wu.restrict hD hDS
  let wvD := wv.restrict hD hDT
  have heae : v =ᵐ[volume.restrict D] u := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact he hx
  let wvU := ProjectionWeak.witnessCongrAE wvD heae
  exact (wvU.isWeakGrad j).ae_eq hD (wuD.isWeakGrad j)
    ((wvU.weakGrad_component_memLp j).locallyIntegrable (by norm_num))
    ((wuD.weakGrad_component_memLp j).locallyIntegrable (by norm_num))

/-- True second weak derivatives transfer where the actual functions agree.
The gradient witnesses are reconciled by genuine L2 weak-derivative uniqueness.
Restriction cannot increase the actual L2 norm. -/
theorem weakSecond_localize_eqOn {S T D : Set EuclideanPlane}
    (hD : IsOpen D) (hDS : D ⊆ S) (hDT : D ⊆ T)
    {u v : EuclideanPlane → ℝ} (wu : DeGiorgi.MemW1pWitness 2 u S)
    (wv : DeGiorgi.MemW1pWitness 2 v T) (he : EqOn v u D)
    {i j : Fin 2} {G : EuclideanPlane → ℝ}
    (hG : MemLp G 2 (volume.restrict T))
    (hder : DeGiorgi.HasWeakPartialDeriv i G (fun x => wv.weakGrad x j) T) :
    MemLp G 2 (volume.restrict D) ∧
    DeGiorgi.HasWeakPartialDeriv i G (fun x => wu.weakGrad x j) D ∧
    eLpNorm G 2 (volume.restrict D) ≤ eLpNorm G 2 (volume.restrict T) := by
  have hm : volume.restrict D ≤ volume.restrict T := Measure.restrict_mono_set volume hDT
  refine ⟨hG.mono_measure hm,?_,eLpNorm_mono_measure G hm⟩
  exact weakPartial_congr_ae (weakGrad_eq_ae_on_eqOn hD hDS hDT wu wv he j)
    (Eventually.of_forall (fun _ => rfl)) (hder.restrict hD hDT)

theorem weakSeconds_localize_eqOn_bound {S T D : Set EuclideanPlane}
    (hD : IsOpen D) (hDS : D ⊆ S) (hDT : D ⊆ T)
    {u v : EuclideanPlane → ℝ} (wu : DeGiorgi.MemW1pWitness 2 u S)
    (wv : DeGiorgi.MemW1pWitness 2 v T) (he : EqOn v u D) {B : ℝ≥0∞}
    (hseconds : ∀ i j : Fin 2, ∃ G : EuclideanPlane → ℝ,
      MemLp G 2 (volume.restrict T) ∧
      DeGiorgi.HasWeakPartialDeriv i G (fun x => wv.weakGrad x j) T ∧
      eLpNorm G 2 (volume.restrict T) ≤ B) :
    ∀ i j : Fin 2, ∃ G : EuclideanPlane → ℝ,
      MemLp G 2 (volume.restrict D) ∧
      DeGiorgi.HasWeakPartialDeriv i G (fun x => wu.weakGrad x j) D ∧
      eLpNorm G 2 (volume.restrict D) ≤ B := by
  intro i j
  obtain ⟨G,hG,hd,hb⟩ := hseconds i j
  obtain ⟨hGD,hdD,hbD⟩ := weakSecond_localize_eqOn hD hDS hDT wu wv he hG hd
  exact ⟨G,hGD,hdD,hbD.trans hb⟩

end RadialPower.ProjectionBoundaryGeometry
