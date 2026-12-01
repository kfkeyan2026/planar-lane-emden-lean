import PaperKSPeakDrop
import PaperPeakBarrier
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open Set Metric InnerProductSpace
open scoped Topology ContDiff
namespace PlanarArxiv.KS
open PlanarPDE

theorem power_floor_of_small_defect {M u q : ℝ} (hM : 0<M) (hq : 1≤q)
    (hdef : M-u≤M/(2*q)) : M^q/2≤u^q := by
  have hq0 : 0<q := by linarith
  have ha : 0≤1-1/(2*q) := by
    have hh : 1/(2*q)≤1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hs : -1≤-(1/(2*q)) := by linarith
  have hb := one_add_mul_self_le_rpow_one_add hs hq
  have he : 1+q*(-(1/(2*q)))=(1:ℝ)/2 := by field_simp; norm_num
  rw [he] at hb
  have hlow : M*(1-1/(2*q))≤u := by
    have he' : M*(1-1/(2*q))=M-M/(2*q) := by ring
    rw [he']; linarith
  calc
    M^q/2=M^q*((1:ℝ)/2) := by ring
    _ ≤ M^q*(1-1/(2*q))^q :=
      mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hM.le q)
    _ = (M*(1-1/(2*q)))^q := (Real.mul_rpow hM.le ha).symm
    _ ≤ u^q := Real.rpow_le_rpow (mul_nonneg hM.le ha) hlow hq0.le

/-- Domain constants determine actual near-maximum balls on which the
nonlinear power retains at least half of its peak value. -/
theorem actual_near_peak_balls (D : Domain)
    (hg : ∀x∈frontier D.region,NormalizedBoundary.C2GraphBoundaryAt D.region x) :
    ∃δ τ:ℝ,0<δ ∧0<τ ∧∀p q:ℝ,2≤p→2≤q→∀Z:Solution D p q,
      ∃ξ:Plane,∃r:ℝ,ξ∈D.region ∧Z.u ξ=peak D Z.u ∧
        closedBall ξ (2*δ)⊆D.region ∧0<r ∧r≤δ ∧
        r^2=τ*peak D Z.u/(q*(peak D Z.v)^p) ∧
        ∀x∈ball ξ r,(peak D Z.u)^q/2≤(Z.u x)^q := by
  obtain ⟨δ,hδ,hballs⟩ := actual_peak_ball_radius D hg
  obtain ⟨T,hT,hbarrier⟩ := Growth.peak_barrier D
  let τ : ℝ := min (1/6) (δ^2/(T+1))
  have hτ : 0<τ := lt_min (by norm_num) (by positivity)
  have hτ6 : τ≤1/6 := min_le_left _ _
  have hτT : τ*T≤δ^2 := by
    have hh : τ≤δ^2/(T+1) := min_le_right _ _
    have hh' := (le_div_iff₀ (by positivity : 0<T+1)).mp hh
    nlinarith
  refine ⟨δ,τ,hδ,hτ,?_⟩
  intro p q hp hq Z
  let M := peak D Z.u
  let N := peak D Z.v
  have hM : 0<M := peak_pos D Z.continuous_u Z.positive_u
  have hN : 0<N := peak_pos D Z.continuous_v Z.positive_v
  have hNp : 0<N^p := Real.rpow_pos_of_pos hN _
  have hq0 : 0<q := by linarith
  have hmq : M/N^p≤T := (div_le_iff₀ hNp).mpr (hbarrier Z (by linarith))
  let r : ℝ := Real.sqrt (τ*(M/N^p)/q)
  have hr : 0<r := Real.sqrt_pos.mpr (by positivity)
  have hrs : r^2=τ*(M/N^p)/q := Real.sq_sqrt (by positivity)
  have hrs' : r^2=τ*M/(q*N^p) := by rw [hrs]; ring
  have hrδ : r≤δ := by
    have h1 : τ*(M/N^p)/q≤τ*(M/N^p) :=
      div_le_self (by positivity) (by linarith)
    have h2 : τ*(M/N^p)≤τ*T := mul_le_mul_of_nonneg_left hmq hτ.le
    nlinarith [h1,h2]
  obtain ⟨ξ,hξ,hmax,_⟩ := peak_attained D Z.continuous_u
  have hbig := hballs p q hp hq Z ξ hξ (Or.inl hmax)
  have hξD : ξ∈D.region := hbig (mem_closedBall_self (by positivity))
  have hsmall : closedBall ξ (2*r)⊆D.region :=
    (closedBall_subset_closedBall (by linarith)).trans hbig
  refine ⟨ξ,r,hξD,hmax,hbig,hr,hrδ,hrs',?_⟩
  intro x hx
  have hdrop := actual_peak_quadratic_drop D Z (by linarith) hmax hr hsmall x
    (ball_subset_closedBall hx)
  change M-Z.u x≤3*N^p*r^2 at hdrop
  have he : 3*N^p*r^2=3*τ*M/q := by
    rw [hrs']
    field_simp
  rw [he] at hdrop
  apply power_floor_of_small_defect hM (by linarith : 1≤q)
  have hcoef : 3*τ≤1/2 := by linarith
  have hh := mul_le_mul_of_nonneg_right hcoef (div_nonneg hM.le hq0.le)
  calc
    M-Z.u x≤3*τ*M/q := hdrop
    _ = 3*τ*(M/q) := by ring
    _ ≤ (1/2)*(M/q) := hh
    _ = M/(2*q) := by ring

end PlanarArxiv.KS
