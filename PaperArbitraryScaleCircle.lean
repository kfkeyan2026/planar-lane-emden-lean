import PaperArbitraryScaleGreenPair
import PaperScaledRadialIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open RadialPower.ProjectedLinear RadialPower.ReducedEquations RadialPower.ReversePohozaev
open scoped Topology ContDiff ENNReal BigOperators
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane
namespace ScaledGreenPairData

variable {D:Domain} {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
  {p q s:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
  {F:Finset (closure D.region)} {c d:closure D.region→ℝ}

theorem circle_bounded (G:ScaledGreenPairData D hg p q s Z F c d)
    (hF:∀a∈F,(a:Plane)∈D.region) {a:Plane} {r:ℝ}
    (hr:0<r) (hball:closedBall a r⊆D.region) (hSF:∀z∈F,(z:Plane)∉sphere a r) :
    ∃M>0,∀ᶠn in atTop,∀θ,
      |s n*(Z n).u (physicalCircle a r θ)| ≤ M ∧
      |s n*(Z n).v (physicalCircle a r θ)| ≤ M ∧ ∀j:Fin 2,
      |s n*coordinatePartial (Z n).u j (physicalCircle a r θ)| ≤ M ∧
      |s n*coordinatePartial (Z n).v j (physicalCircle a r θ)| ≤ M := by
  have hS : sphere a r⊆D.region := sphere_subset_closedBall.trans hball
  have hreg (b:closure D.region→ℝ) (x:Plane) (hx:x∈sphere a r) :
      ContDiffAt ℝ 1 (fun z=>∑i∈F,b i*Perron.green D hg z i) x :=
    (Perron.finite_green_harmonic_field D hg F Subtype.val b (hS hx)
      (fun i hi=>⟨hF i hi,fun he=>hSF i hi (he ▸ hx)⟩)).1.of_le (by norm_num)
  have hv := G.values _ (isCompact_sphere a r) (hS.trans subset_closure) hSF
  have hd := G.gradient _ (isCompact_sphere a r) hS hSF
  obtain ⟨Mu,hMu,hUb⟩ := compact_scaled_C1_eventually_bounded (isCompact_sphere a r)
    (fun n=>(Z n).u) s (fun z=>∑i∈F,c i*Perron.green D hg z i)
    (fun n x hx=>((Z n).smooth_u x (hS hx)).differentiableAt (by norm_num)) (hreg _)
    (by intro ε hε; filter_upwards [hv ε hε] with n hn x hx; exact (hn x hx).1)
    (by intro ε hε; filter_upwards [hd ε hε] with n hn x hx; exact (hn x hx).1)
  obtain ⟨Mv,hMv,hVb⟩ := compact_scaled_C1_eventually_bounded (isCompact_sphere a r)
    (fun n=>(Z n).v) s (fun z=>∑i∈F,d i*Perron.green D hg z i)
    (fun n x hx=>((Z n).smooth_v x (hS hx)).differentiableAt (by norm_num)) (hreg _)
    (by intro ε hε; filter_upwards [hv ε hε] with n hn x hx; exact (hn x hx).2)
    (by intro ε hε; filter_upwards [hd ε hε] with n hn x hx; exact (hn x hx).2)
  refine ⟨Mu+Mv,add_pos hMu hMv,?_⟩
  filter_upwards [hUb,hVb] with n hn hm θ
  have hx : physicalCircle a r θ∈sphere a r := by
    rw [mem_sphere,dist_eq_norm,physicalCircle_radius a hr.le]
  exact ⟨(hn _ hx).1.trans (le_add_of_nonneg_right hMv.le),
    (hm _ hx).1.trans (le_add_of_nonneg_left hMu.le),fun j=>
    ⟨((hn _ hx).2 j).trans (le_add_of_nonneg_right hMv.le),
      ((hm _ hx).2 j).trans (le_add_of_nonneg_left hMu.le)⟩⟩

theorem circle_cross_flux_limit (G:ScaledGreenPairData D hg p q s Z F c d)
    (hF:∀a∈F,(a:Plane)∈D.region) {a:Plane} {r:ℝ}
    (hr:0<r) (hball:closedBall a r⊆D.region) (hSF:∀z∈F,(z:Plane)∉sphere a r) :
    Tendsto (fun n=>actualCrossFlux (fun z=>s n*(Z n).u z) (fun z=>s n*(Z n).v z) a r)
      atTop (𝓝 (actualCrossFlux (fun z=>∑i∈F,c i*Perron.green D hg z i)
        (fun z=>∑i∈F,d i*Perron.green D hg z i) a r)) := by
  have hS : sphere a r⊆D.region := sphere_subset_closedBall.trans hball
  have hreg (b:closure D.region→ℝ) (x:Plane) (hx:x∈sphere a r) :
      ContDiffAt ℝ 1 (fun z=>∑i∈F,b i*Perron.green D hg z i) x :=
    (Perron.finite_green_harmonic_field D hg F Subtype.val b (hS hx)
      (fun i hi=>⟨hF i hi,fun he=>hSF i hi (he ▸ hx)⟩)).1.of_le (by norm_num)
  have hd := G.gradient _ (isCompact_sphere a r) hS hSF
  exact fixed_circle_cross_flux_limit hr _ _ _ _
    (fun n x hx=>contDiffAt_const.mul (((Z n).smooth_u x (hS hx)).of_le (by norm_num)))
    (fun n x hx=>contDiffAt_const.mul (((Z n).smooth_v x (hS hx)).of_le (by norm_num)))
    (hreg _) (hreg _)
    (by intro ε hε; filter_upwards [hd ε hε] with n hn x hx; exact (hn x hx).1)
    (by intro ε hε; filter_upwards [hd ε hε] with n hn x hx; exact (hn x hx).2)

theorem circle_nonlinear_vanish (G:ScaledGreenPairData D hg p q s Z F c d)
    (hp:∀n,0<p n) (hq:∀n,0<q n) (hs:∀n,0 ≤ s n)
    (hF:∀a∈F,(a:Plane)∈D.region) {a:Plane} {r:ℝ}
    (hr:0<r) (hball:closedBall a r⊆D.region) (hSF:∀z∈F,(z:Plane)∉sphere a r) :
    ∀ε>0,∀ᶠn in atTop,∀θ,
      |s n^2*nonlinearEnergy (p n) (q n) (Z n).u (Z n).v (physicalCircle a r θ)|<ε := by
  obtain ⟨M,hM,hbound⟩ := G.circle_bounded hF hr hball hSF
  have hS : sphere a r⊆D.region := sphere_subset_closedBall.trans hball
  have hx θ : physicalCircle a r θ∈sphere a r := by
    rw [mem_sphere,dist_eq_norm,physicalCircle_radius a hr.le]
  have hsmall := G.source _ (isCompact_sphere a r) (hS.trans subset_closure) hSF
  intro ε hε
  have hδ : 0<ε/(4*M) := div_pos hε (by positivity)
  filter_upwards [hbound,hsmall (ε/(4*M)) hδ] with n hn hm θ
  have hsrc := hm _ ⟨hx θ,hS (hx θ)⟩
  have hb := scaled_nonlinearEnergy_bound (hp n) (hq n) (hs n) hM.le hδ.le
    ((Z n).positive_u _ (hS (hx θ))) ((Z n).positive_v _ (hS (hx θ)))
    (hn θ).1 (hn θ).2.1 ((le_abs_self _).trans hsrc.2.le) ((le_abs_self _).trans hsrc.1.le)
  have he : 2*M*(ε/(4*M))=ε/2 := by field_simp; ring
  rw [he] at hb
  exact hb.trans_lt (by linarith)

end ScaledGreenPairData
end PlanarArxiv.Concentration
