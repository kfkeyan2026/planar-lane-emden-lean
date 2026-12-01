import ProjectionLaplacianTwoJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff BigOperators
namespace RadialPower.NonlinearFixedPoint
open ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

def localPartial (f:E→ℝ) (i:Fin 2) : E→ℝ :=
  fun x=>fderiv ℝ f x (EuclideanSpace.single i 1)

theorem norm_iteratedFDeriv_localPartial_le {f:E→ℝ} {x:E} {n:ℕ}
    (hf:ContDiffAt ℝ (n+1) f x) (i:Fin 2) :
    ‖iteratedFDeriv ℝ n (localPartial f i) x‖≤‖iteratedFDeriv ℝ (n+1) f x‖ := by
  have hfd : ContDiffAt ℝ n (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have hh := norm_iteratedFDeriv_clm_apply_const
    (c:=(EuclideanSpace.single i 1:E)) (x:=x) hfd le_rfl
  have he : ‖(EuclideanSpace.single i 1:E)‖=1 := by simp
  change ‖iteratedFDeriv ℝ n (fun y:E=>fderiv ℝ f y (EuclideanSpace.single i 1)) x‖≤_
  simpa only [he,one_mul,norm_iteratedFDeriv_fderiv] using hh

theorem localPartial_contDiffAt {f:E→ℝ} {x:E} {n:ℕ}
    (hf:ContDiffAt ℝ (n+1) f x) (i:Fin 2) :
    ContDiffAt ℝ n (localPartial f i) x :=
  (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem negative_laplacian_eq_localPartials_nhds {f:E→ℝ} {x:E}
    (hf:ContDiffAt ℝ 2 f x) :
    (fun y=>-Laplacian.laplacian f y)=ᶠ[𝓝 x]
      (fun y=>-(localPartial (localPartial f 0) 0 y+localPartial (localPartial f 1) 1 y)) := by
  filter_upwards [hf.eventually (by norm_num)] with y hy
  rw [laplacian_eq_coordinate_sum hy,Fin.sum_univ_two]
  rfl

theorem negative_laplacian_contDiffAt_two {f:E→ℝ} {x:E}
    (hf:ContDiffAt ℝ 4 f x) : ContDiffAt ℝ 2 (fun y=>-Laplacian.laplacian f y) x := by
  have hc (i:Fin 2):ContDiffAt ℝ 2 (localPartial (localPartial f i) i) x :=
    localPartial_contDiffAt (localPartial_contDiffAt hf i) i
  exact ((hc 0).add (hc 1)).neg.congr_of_eventuallyEq
    (negative_laplacian_eq_localPartials_nhds (hf.of_le (by norm_num)))

/-- Genuine local C4 suffices for the actual first two source jets; no
global extension or globally C4 remainder is assumed. -/
theorem norm_iteratedFDeriv_negative_laplacian_local_le {f:E→ℝ} {x:E}
    (hf:ContDiffAt ℝ 4 f x) (n:ℕ) (hn:n≤2) :
    ‖iteratedFDeriv ℝ n (fun y=>-Laplacian.laplacian f y) x‖≤
      2*‖iteratedFDeriv ℝ (n+2) f x‖ := by
  have hn' : (n:ℕ∞ω)≤2 := by exact_mod_cast hn
  have h3 (i:Fin 2):ContDiffAt ℝ 3 (localPartial f i) x := localPartial_contDiffAt hf i
  have h2 (i:Fin 2):ContDiffAt ℝ 2 (localPartial (localPartial f i) i) x :=
    localPartial_contDiffAt (h3 i) i
  have hnorm (i:Fin 2):‖iteratedFDeriv ℝ n (localPartial (localPartial f i) i) x‖≤
      ‖iteratedFDeriv ℝ (n+2) f x‖ := by
    have hni : (n+1:ℕ∞ω)≤3 := by exact_mod_cast (show n+1≤3 by omega)
    have hn4 : (n+1+1:ℕ∞ω)≤4 := by exact_mod_cast (show n+1+1≤4 by omega)
    have hfirst := norm_iteratedFDeriv_localPartial_le ((h3 i).of_le hni) i
    have hnext := norm_iteratedFDeriv_localPartial_le (hf.of_le hn4) i
    exact hfirst.trans (by simpa only [Nat.add_assoc] using hnext)
  have he := (negative_laplacian_eq_localPartials_nhds (hf.of_le (by norm_num))).iteratedFDeriv ℝ n
  rw [he.eq_of_nhds]
  have hneg := congrFun (iteratedFDeriv_neg (𝕜:=ℝ) (i:=n)
    (f:=fun y=>localPartial (localPartial f 0) 0 y+localPartial (localPartial f 1) 1 y)) x
  change iteratedFDeriv ℝ n (fun y=>-(localPartial (localPartial f 0) 0 y+
      localPartial (localPartial f 1) 1 y)) x=
    -iteratedFDeriv ℝ n (fun y=>localPartial (localPartial f 0) 0 y+
      localPartial (localPartial f 1) 1 y) x at hneg
  rw [hneg,norm_neg,fun_iteratedFDeriv_add_apply ((h2 0).of_le hn') ((h2 1).of_le hn')]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (localPartial (localPartial f 0) 0) x‖+
        ‖iteratedFDeriv ℝ n (localPartial (localPartial f 1) 1) x‖ := norm_add_le _ _
    _ ≤ 2*‖iteratedFDeriv ℝ (n+2) f x‖ := by linarith [hnorm 0,hnorm 1]

end RadialPower.NonlinearFixedPoint
