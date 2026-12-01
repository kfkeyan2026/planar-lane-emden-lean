import TransportCutoffTaylor
import ProjectionSpatialFiniteComposition
import ProjectionPhysicalFourthRemainder

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.Transport
open ProjectionSpatial

theorem annular_scaled_radial_contDiff {d δ:ℝ} (_hd:0 < d) (hδ:0 < δ) (hδd:δ < d/4)
    {N:ℕ} {f:ℝ → ℝ} (hf:ContDiffOn ℝ N f (Ioi 1))
    (ξ x:Plane) (hx:d/4≤‖x-ξ‖) :
    ContDiffAt ℝ N (fun y:Plane=>f (‖y-ξ‖/δ)) x := by
  have hnorm : ContDiffAt ℝ N (fun y:Plane=>‖y-ξ‖) x :=
    (contDiffAt_norm ℝ (norm_pos_iff.mp (by linarith : 0 < ‖x-ξ‖))).comp x
      (contDiffAt_id.sub contDiffAt_const)
  have hr : 1 < ‖x-ξ‖/δ := (lt_div_iff₀ hδ).mpr (by linarith)
  exact ((hf _ hr).contDiffAt (isOpen_Ioi.mem_nhds hr)).comp x (hnorm.div_const δ)

/-- A literal radial quadratic error gives a compact-uniform C2 Taylor
family after the fixed exterior cutoff. The cutoff is independent of h. -/
theorem radial_cutoff_initial_two_jet_taylor
    (f:ℝ → ℝ → ℝ) (g:ℝ → ℝ) (ξ:Plane) (A d δ η m B:ℝ)
    (hd:0 < d) (hδ:0 < δ) (hδd:δ < d/4) (hη:0 < η) (hm:2 < m) (hB:0 < B)
    (hf0:ContDiffOn ℝ 3 (f 0) (Ioi 1)) (hg:ContDiffOn ℝ 2 g (Ioi 1))
    (hE:∀h:ℝ,|h|≤η  →  ContDiffOn ℝ 2 (fun r=>f h r-f 0 r-h*g r) (Ioi 1))
    (hT:∀h:ℝ,|h|≤η  →  ∀r:ℝ,1 < r  →  ∀n:ℕ,n≤2  → 
      |iteratedDeriv n (fun t=>f h t-f 0 t-h*g t) r|≤B*h^2*r^(2-m-(n:ℝ))) :
    let F:=fun h:ℝ=>fun x:Plane=>A*f h (‖x-ξ‖/δ)
    let D:=fun x:Plane=>A*g (‖x-ξ‖/δ)
    let G:=cutoffInitialFamily F ξ d hd η
    let V:=fun x=>exteriorCutoff ξ d hd x*D x
    (∀h,ContDiff ℝ 2 (G h)) ∧ ContDiff ℝ 3 (G 0) ∧ ContDiff ℝ 2 V ∧
    ∀K:Set Plane,IsCompact K  →  ∀ε:ℝ,0 < ε  →  ∀ᶠ h in 𝓝 (0:ℝ),∀x∈K,∀n:ℕ,n≤2  → 
      ‖iteratedFDeriv ℝ n (fun y=>G h y-G 0 y-h*V y) x‖≤ε*|h| := by
  let F:=fun h:ℝ=>fun x:Plane=>A*f h (‖x-ξ‖/δ)
  let D:=fun x:Plane=>A*g (‖x-ξ‖/δ)
  have hf (h:ℝ) (hh:|h|≤η) : ContDiffOn ℝ 2 (f h) (Ioi 1) := by
    have heq : f h=(fun r=>(f h r-f 0 r-h*g r)+f 0 r+h*g r) := by funext r; ring
    rw [heq]
    exact ((hE h hh).add (hf0.of_le (by norm_num))).add (contDiffOn_const.mul hg)
  apply cutoff_initial_two_jet_taylor F D ξ d η hd hη
  · intro h hh x hx
    exact contDiffAt_const.mul (annular_scaled_radial_contDiff hd hδ hδd (hf h hh) ξ x hx)
  · intro x hx
    exact contDiffAt_const.mul (annular_scaled_radial_contDiff hd hδ hδd hf0 ξ x hx)
  · intro x hx
    exact contDiffAt_const.mul (annular_scaled_radial_contDiff hd hδ hδd hg ξ x hx)
  intro R
  obtain ⟨K,hK,hcomp⟩ := radial_composition_finite_jets (R:=R) (by linarith : 0 < d/4) hm 2
  refine ⟨(|A|+1)*K*B*δ^(m-2),by positivity,?_⟩
  intro h hh x hx hxR n hn
  let e:=fun r=>f h r-f 0 r-h*g r
  have he : ContDiffOn ℝ 2 e (Ioi 1) := hE h hh
  have hscaled (r:ℝ) (hr:d/4≤r) (_hrR:r≤R) :
      ContDiffAt ℝ 2 (fun t=>e (t/δ)) r ∧
      ∀j≤2,|iteratedDeriv j (fun t=>e (t/δ)) r|≤(B*h^2*δ^(m-2))*r^(2-m-(j:ℝ)) := by
    have hrd : 1 < r/δ := (lt_div_iff₀ hδ).mpr (by linarith)
    have hc := (he _ hrd).contDiffAt (isOpen_Ioi.mem_nhds hrd)
    simpa [mul_assoc] using ProjectionSpatial.local_scalar_rescaling 2 hδ
      (by linarith : 0 < r) hc (hT h hh _ hrd)
  have hc := hcomp (fun r=>e (r/δ)) (B*h^2*δ^(m-2)) (by positivity)
    hscaled ξ x hx hxR
  have heq : (fun y=>F h y-F 0 y-h*D y)=(fun y=>A • e (‖y-ξ‖/δ)) := by
    funext y
    dsimp [F,D,e]
    ring
  rw [heq,iteratedFDeriv_const_smul_apply' (hc.1.of_le (by exact_mod_cast hn)),
    norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ |A| *(K*(B*h^2*δ^(m-2))) := mul_le_mul_of_nonneg_left (hc.2 n hn) (abs_nonneg A)
    _ ≤ (|A|+1)*(K*(B*h^2*δ^(m-2))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end RadialPower.Transport

