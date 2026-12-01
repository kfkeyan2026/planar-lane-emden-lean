import ProjectionGraphH3SecondNorm
import ProjectionGraphCommutatorSecondNorm
import ProjectionGraphCommutatorHigher

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators InnerProductSpace
namespace RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem sobolev_forcing_w12Size_le {Ω : Set E} (hΩ : IsOpen Ω) {g : E → ℝ} {F : E → E}
    (wg : DeGiorgi.MemW1pWitness 2 g Ω)
    (wF : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => F x j) Ω)
    (wFd : ∀ j i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => (wF j).weakGrad x i) Ω)
    (ws : DeGiorgi.MemW1pWitness 2 (fun x => g x-∑j:Fin 2,(wF j).weakGrad x j) Ω) :
    w12Size ws ≤ w12Size wg+w22Size (wF 0) (wFd 0)+w22Size (wF 1) (wFd 1) := by
  let wd := (wFd 0 0).add (wFd 1 1)
  let wz := wg.add (wd.smul (-1))
  have he : w12Size ws = w12Size wz := w12Size_congr_ae hΩ ws wz (by
    filter_upwards [] with x
    simp only [Fin.sum_univ_two,neg_one_mul,sub_eq_add_neg])
  rw [he]
  have hs := w12Size_add_le wg (wd.smul (-1))
  have hd := w12Size_add_le (wFd 0 0) (wFd 1 1)
  have hn : w12Size (wd.smul (-1)) ≤ w12Size wd := by simpa using w12Size_smul_le wd (-1)
  have h0 := w22Size_partial_le (wF 0) (wFd 0) 0
  have h1 := w22Size_partial_le (wF 1) (wFd 1) 1
  linarith

/-- A compact finite-C4 graph determines a common actual W22 bound for the
gradient of the tangential derivative, hence for the tangential fourth jets. -/
theorem compact_graph_tangential_H4_estimate {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 4 χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u g : E → ℝ}, DeGiorgi.MemH01 u UpperHalfPlane →
      ∀ (w : DeGiorgi.MemW1pWitness 2 u UpperHalfPlane)
        (wg : DeGiorgi.MemW1pWitness 2 g UpperHalfPlane)
        (wgd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => wg.weakGrad x i) UpperHalfPlane),
      (∀ φ, DeGiorgi.MemH01 φ UpperHalfPlane →
        ∀ wφ : DeGiorgi.MemW1pWitness 2 φ UpperHalfPlane,
        (∫ x in UpperHalfPlane, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
          ∫ x in UpperHalfPlane, g x*φ x) →
      ∀ (wt : DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x 0) UpperHalfPlane)
        (i : Fin 2) (wti : DeGiorgi.MemW1pWitness 2 (fun x => wt.weakGrad x i) UpperHalfPlane)
        (wtid : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => wti.weakGrad x j) UpperHalfPlane),
        w22Size wti wtid ≤ C * (w12Size w+w22Size wg wgd) := by
  have hχ3 : ContDiff ℝ 3 χ := hχ.of_le (by norm_num)
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  obtain ⟨B,hB,hBb⟩ := compact_graph_poisson_H2_w12_estimate hχ2 hc
  obtain ⟨T,hT,hTb⟩ := compact_graph_poisson_H3_w22_estimate hχ3 hc
  obtain ⟨K,hK,hKb⟩ := graph_tangential_commutator_w22_estimate hχ hc
  let C : ℝ := T*(B+1+4*K*T)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro u g hu w wg wgd heq wt i wti wtid
  have hΩ : IsOpen UpperHalfPlane := isOpen_lt continuous_const (by fun_prop)
  let S := w12Size w+w22Size wg wgd
  have hbase : w12Size w+w12Size wg ≤ S := add_le_add le_rfl (w22Size_first_le wg wgd)
  have h3 := compact_graph_poisson_H3 hχ3 hc hu w wg heq
  let wG (j : Fin 2) := (h3.1 j).someWitness
  let wGd (j i : Fin 2) := (h3.2 j (wG j) i).someWitness
  have hG (j : Fin 2) : w22Size (wG j) (wGd j) ≤ T*S :=
    (hTb hu w wg heq j (wG j) (wGd j)).trans (mul_le_mul_of_nonneg_left hbase hT.le)
  have hG2 (j : Fin 2) : MemW2 (fun x => w.weakGrad x j) UpperHalfPlane :=
    ⟨wG j,fun k => (wGd j k).memW1p⟩
  have hF2 := graph_tangential_commutator_memW2 hΩ hχ hc hG2
  let wF (j : Fin 2) := (hF2 j).memW1p.someWitness
  let wFd (j i : Fin 2) := ((hF2 j).gradient_memW12 hΩ (wF j) i).someWitness
  have hFb (j : Fin 2) : w22Size (wF j) (wFd j) ≤ 2*K*T*S := by
    have hh := hKb UpperHalfPlane hΩ w.weakGrad wG wGd j (wF j) (wFd j)
    have hh' := hh.trans (mul_le_mul_of_nonneg_left (add_le_add (hG 0) (hG 1)) hK.le)
    nlinarith only [hh']
  have hA : ContDiff ℝ 1 (graphCoefficientField χ) := graphCoefficientField_contDiff hχ2
  obtain ⟨M,_,_,_,_,hM,_,_⟩ := compact_C2_graph_coefficient_bounds hχ2 hc
  obtain ⟨D,_,hD⟩ := compact_C2_graph_partial_bound hχ2 hc
  have heqt := differentiated_variational_equation hΩ hA hM hD w wt wg wF heq
  have hs := sobolev_forcing_scalar_reduction hΩ wt wF (wg.weakGrad_component_memLp 0) heqt
  have hsource : DeGiorgi.MemW1p 2
      (fun x => wg.weakGrad x 0-∑ j : Fin 2, (wF j).weakGrad x j) UpperHalfPlane := by
    simpa only [Fin.sum_univ_two,neg_one_mul,sub_eq_add_neg] using
      ((wgd 0).add (((wFd 0 0).add (wFd 1 1)).smul (-1))).memW1p
  let ws := hsource.someWitness
  have hsourceN := sobolev_forcing_w12Size_le hΩ (wgd 0) wF wFd ws
  have hsourceB : w12Size ws ≤ (1+4*K*T)*S := by
    have hg0 : w12Size (wgd 0) ≤ S :=
      (w22Size_partial_le wg wgd 0).trans (le_add_of_nonneg_left (w12Size_nonneg w))
    calc
      _ ≤ S+2*K*T*S+2*K*T*S :=
        hsourceN.trans (add_le_add (add_le_add hg0 (hFb 0)) (hFb 1))
      _ = _ := by ring
  have hwt : w12Size wt ≤ B*S :=
    (hBb hu w wg.memLp heq 0 wt).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ((w12Size_value_le wg).trans (w22Size_first_le wg wgd))) hB.le)
  have hut := compact_graph_poisson_tangential_memH01 hχ2 hc hu w wg.memLp heq
  have ht := hTb hut wt ws hs.2 i wti wtid
  calc
    _ ≤ T*(B*S+(1+4*K*T)*S) := ht.trans
      (mul_le_mul_of_nonneg_left (add_le_add hwt hsourceB) hT.le)
    _ = C*S := by dsimp [C]; ring

end RadialPower.ProjectionBoundaryRegularity
