import PaperRiemannSchwarz

/-! Generic Riemann-map bounds, adapted from OAI/Analysis/HotSpots/Riemann.lean
and ClosedChart.lean at revision 3344da59991ed94f9ba711217b29c1d760badfa6.
The assumptions concern actual holomorphic maps and actual two-sided rolling
balls; no closed derivative regularity is presumed. Retain upstream OAI and
inherited Mathlib attribution and licenses. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Metric Complex Function InnerProductSpace
open scoped Topology ComplexConjugate NNReal
namespace PlanarArxiv.Conformal

namespace Rolling
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma nearest_normal_of_balls {Ω : Set E} {x p n : E} {r : ℝ}
    (hn : ‖n‖ = 1) (hr : 0 < r) (hxp : x ≠ p)
    (hin : ball x (dist x p) ⊆ Ω)
    (hout : ball (p+r•n) r ⊆ Ωᶜ) : x = p-dist x p • n := by
  let δ := dist x p
  have hδ : 0 < δ := dist_pos.mpr hxp
  have hdisj : Disjoint (ball x δ) (ball (p+r•n) r) := by
    refine disjoint_left.mpr (fun y hy₁ hy₂ => ?_)
    exact hout hy₂ (hin hy₁)
  have hd : δ+r ≤ ‖(x-p)-r•n‖ := by
    simpa only [dist_eq_norm,sub_add_eq_sub_sub] using
      (disjoint_ball_ball_iff hδ hr).mp hdisj
  have hnorm : ‖x-p‖ = δ := (dist_eq_norm _ _).symm
  have hd2 := (sq_le_sq₀ (by positivity : 0 ≤ δ+r) (norm_nonneg _)).mpr hd
  rw [norm_sub_smul_sq,hn,one_pow,mul_one,hnorm] at hd2
  have hi : inner ℝ (x-p) n ≤ -δ := by nlinarith only [hd2,hr]
  have hi' := mul_le_mul_of_nonneg_left hi hδ.le
  have he : ‖(x-p)+δ•n‖^2 = 0 := by
    have hnn := sq_nonneg ‖(x-p)+δ•n‖
    rw [norm_add_sq_real,hnorm,real_inner_smul_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos hδ,hn,mul_one] at hnn ⊢
    nlinarith only [hi',hnn]
  have hz : (x-p)+δ•n = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp he)
  dsimp [δ] at hz
  calc
    x = (x-p)+p := by abel
    _ = -(dist x p•n)+p := congrArg (fun a => a+p) (eq_neg_of_add_eq_zero_left hz)
    _ = p-dist x p•n := by abel

lemma near_interior_ball {Ω : Set E} {x p n : E} {r : ℝ}
    (hn : ‖n‖ = 1) (hr : 0 < r) (hxp : x ≠ p)
    (hin : ball x (dist x p) ⊆ Ω) (hout : ball (p+r•n) r ⊆ Ωᶜ)
    (hnear : dist x p < r) :
    dist x (p-r•n) = r-dist x p ∧ x ∈ ball (p-r•n) r := by
  have he := nearest_normal_of_balls hn hr hxp hin hout
  have heq : x-(p-r•n) = (r-dist x p) • n := by
    calc
      _ = (p-dist x p•n)-(p-r•n) := congrArg (fun a => a-(p-r•n)) he
      _ = _ := by module
  have hd : dist x (p-r•n) = r-dist x p := by
    rw [dist_eq_norm,heq,norm_smul,hn,mul_one,Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hnear)]
  refine ⟨hd,?_⟩
  change dist x (p-r•n) < r
  rw [hd]
  linarith [dist_pos.mpr hxp]

lemma normals_bound {U : Set E} {p q n m : E} {r : ℝ} (hr : 0 < r)
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (hip : ball (p-r•n) r ⊆ U) (hop : ball (p+r•n) r ⊆ Uᶜ)
    (hiq : ball (q-r•m) r ⊆ U) (hoq : ball (q+r•m) r ⊆ Uᶜ) :
    r*‖n-m‖ ≤ dist p q := by
  have hd₁ : Disjoint (ball (p-r•n) r) (ball (q+r•m) r) :=
    disjoint_left.mpr (fun x h₁ h₂ => hoq h₂ (hip h₁))
  have hd₂ : Disjoint (ball (p+r•n) r) (ball (q-r•m) r) :=
    disjoint_left.mpr (fun x h₁ h₂ => hop h₁ (hiq h₂))
  have h₁ : 2*r ≤ ‖(p-q)-r•(n+m)‖ := by
    have h := (disjoint_ball_ball_iff hr hr).mp hd₁
    simpa only [dist_eq_norm,show (p-r•n)-(q+r•m)=(p-q)-r•(n+m) by module,two_mul] using h
  have h₂ : 2*r ≤ ‖(p-q)+r•(n+m)‖ := by
    have h := (disjoint_ball_ball_iff hr hr).mp hd₂
    simpa only [dist_eq_norm,show (p+r•n)-(q-r•m)=(p-q)+r•(n+m) by module,two_mul] using h
  have h₁sq := (sq_le_sq₀ (by positivity : 0 ≤ 2*r) (norm_nonneg _)).mpr h₁
  have h₂sq := (sq_le_sq₀ (by positivity : 0 ≤ 2*r) (norm_nonneg _)).mpr h₂
  have hp := parallelogram_law_with_norm ℝ (p-q) (r•(n+m))
  have hn' := parallelogram_law_with_norm ℝ n m
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr] at hp
  rw [hn,hm] at hn'
  have hsq : (r*‖n-m‖)^2 ≤ ‖p-q‖^2 := by
    nlinarith only [h₁sq,h₂sq,hp,hn',sq_nonneg r]
  rw [dist_eq_norm]
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq

lemma interior_centers_bound {U : Set E} {p q n m : E} {r : ℝ} (hr : 0 < r)
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (hip : ball (p-r•n) r ⊆ U) (hop : ball (p+r•n) r ⊆ Uᶜ)
    (hiq : ball (q-r•m) r ⊆ U) (hoq : ball (q+r•m) r ⊆ Uᶜ) :
    dist (p-r•n) (q-r•m) ≤ 2*dist p q := by
  have H := normals_bound hr hn hm hip hop hiq hoq
  rw [dist_eq_norm,show (p-r•n)-(q-r•m)=(p-q)-r•(n-m) by module]
  calc
    _ ≤ ‖p-q‖+‖r•(n-m)‖ := norm_sub_le _ _
    _ = dist p q+r*‖n-m‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,dist_eq_norm]
    _ ≤ 2*dist p q := by linarith
end Rolling
section MetricGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
omit [NormedSpace ℝ E] [ProperSpace E] in
lemma boundary_distance_pos {U : Set E} (ho : IsOpen U) (hc : Uᶜ.Nonempty)
    {x : E} (hx : x ∈ U) : 0 < infDist x Uᶜ := by
  apply (infDist_pos_iff_notMem_closure hc).mp
  rwa [ho.isClosed_compl.closure_eq,mem_compl_iff,not_not]



lemma nearest_frontier {U : Set E} (ho : IsOpen U) (hc : Uᶜ.Nonempty)
    {x : E} (hx : x ∈ U) :
    ∃ p ∈ frontier U, dist x p = infDist x Uᶜ ∧ x ≠ p ∧
      ball x (dist x p) ⊆ U := by
  obtain ⟨p,hp,he⟩ := ho.isClosed_compl.exists_infDist_eq_dist hc x
  have hδ := boundary_distance_pos ho hc hx
  have hball : ball x (dist x p) ⊆ U := by
    rw [← he]
    exact ball_infDist_compl_subset
  have hpcl : p ∈ closure U := by
    have hpc : p ∈ closedBall x (dist x p) := by simp [dist_comm]
    rw [← closure_ball x (by linarith : dist x p ≠ 0)] at hpc
    exact closure_mono hball hpc
  refine ⟨p,?_,he.symm,?_,hball⟩
  · rw [frontier_eq_closure_inter_closure,ho.isClosed_compl.closure_eq]
    exact ⟨hpcl,hp⟩
  · exact dist_ne_zero.mp (by linarith)

omit [NormedSpace ℝ E] in


lemma compact_core {U : Set E} (hb : Bornology.IsBounded U) {r : ℝ} (hr : 0 < r) :
    IsCompact {x | x ∈ closure U ∧ r ≤ infDist x Uᶜ} ∧
      {x | x ∈ closure U ∧ r ≤ infDist x Uᶜ} ⊆ U := by
  have hclosed : IsClosed {x : E | r ≤ infDist x Uᶜ} :=
    isClosed_le continuous_const (continuous_infDist_pt Uᶜ)
  refine ⟨hb.isCompact_closure.inter_right hclosed,?_⟩
  intro x hx
  by_contra hnot
  have hz : infDist x Uᶜ = 0 := infDist_zero_of_mem hnot
  linarith [hx.2]

end MetricGeometry

end PlanarArxiv.Conformal
