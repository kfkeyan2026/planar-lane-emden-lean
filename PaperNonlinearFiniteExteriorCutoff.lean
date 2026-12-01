import PaperNonlinearExteriorCutoffJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open RadialPower.ProjectionSpatial RadialPower.ProjectionWeak
open RadialPower.ProjectedLinear
local notation "E" => PlanarPDE.Plane

def finiteExteriorCutoff {N:ℕ} (ξ:Fin N→E) (r:ℝ) (hr:0<r) (x:E) : ℝ :=
  1-∑i,centreBump (ξ i) r hr x

theorem finiteExteriorCutoff_smooth {N:ℕ} (ξ:Fin N→E) {r:ℝ} (hr:0<r) (n:ℕ∞) :
    ContDiff ℝ n (finiteExteriorCutoff ξ r hr) :=
  contDiff_const.sub (ContDiff.sum (fun i _=>(centreBump (ξ i) r hr).contDiff))

theorem finiteExteriorCutoff_eq_sum {N:ℕ} (ξ:Fin N→E) {r:ℝ} (hr:0<r) :
    finiteExteriorCutoff ξ r hr=(fun x=>1-(N:ℝ)+∑i,exteriorCutoff (ξ i) r hr x) := by
  funext x
  simp only [finiteExteriorCutoff,exteriorCutoff,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  ring

theorem finiteExteriorCutoff_global_jets (N n:ℕ) {r:ℝ} (hr:0<r) :
    ∃B:ℝ,1≤B ∧ ∀ξ:Fin N→E,∀x:E,∀j:ℕ,j≤n→
      ‖iteratedFDeriv ℝ j (finiteExteriorCutoff ξ r hr) x‖≤B := by
  obtain ⟨A,hA,hjets⟩:=exteriorCutoff_global_jets n hr
  let B:=1+(N:ℝ)+(N:ℝ)*A
  have hAN:0≤(N:ℝ)*A := mul_nonneg (by positivity) (by linarith)
  have hB:1≤B := by dsimp [B]; linarith [Nat.cast_nonneg (α:=ℝ) N]
  refine ⟨B,hB,?_⟩
  intro ξ x j hjn
  have hconst : ‖iteratedFDeriv ℝ j (fun _:E=>1-(N:ℝ)) x‖≤1+(N:ℝ) := by
    cases j with
    | zero => simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
        (abs_sub (1:ℝ) (N:ℝ)).trans (by simp)
    | succ j => rw [iteratedFDeriv_succ_const]; simp only [Pi.zero_apply,norm_zero]; positivity
  have hc (i:Fin N) : ContDiff ℝ j (exteriorCutoff (ξ i) r hr) := exteriorCutoff_contDiff (ξ i) r hr j
  rw [finiteExteriorCutoff_eq_sum,fun_iteratedFDeriv_add_apply contDiffAt_const
    (ContDiff.sum (fun i _=>hc i)).contDiffAt]
  have he : iteratedFDeriv ℝ j (fun y=>∑i,exteriorCutoff (ξ i) r hr y) x=
      ∑i,iteratedFDeriv ℝ j (exteriorCutoff (ξ i) r hr) x := by
    simpa only [Finset.sum_apply] using congrFun
      (iteratedFDeriv_sum (𝕜:=ℝ) (i:=j) (u:=Finset.univ) (f:=fun i=>exteriorCutoff (ξ i) r hr)
        (fun i _=>hc i)) x
  rw [he]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (fun _:E=>1-(N:ℝ)) x‖+
        ‖∑i,iteratedFDeriv ℝ j (exteriorCutoff (ξ i) r hr) x‖ := norm_add_le _ _
    _ ≤ (1+(N:ℝ))+∑i,‖iteratedFDeriv ℝ j (exteriorCutoff (ξ i) r hr) x‖ :=
      add_le_add hconst (norm_sum_le _ _)
    _ ≤ (1+(N:ℝ))+∑_i:Fin N,A := add_le_add le_rfl (Finset.sum_le_sum (fun i _=>hjets (ξ i) x j hjn))
    _ = B := by simp [B]

theorem finiteExteriorCutoff_one {N:ℕ} {ξ:Fin N→E} {r:ℝ} (hr:0<r) {x:E}
    (hx:∀i,r/2≤dist x (ξ i)) : finiteExteriorCutoff ξ r hr x=1 := by
  have hz (i:Fin N) : centreBump (ξ i) r hr x=0 :=
    (centreBump (ξ i) r hr).zero_of_le_dist (hx i)
  simp only [finiteExteriorCutoff,hz,Finset.sum_const_zero,sub_zero]

theorem finiteExteriorCutoff_zero {N:ℕ} {ξ:Fin N→E} {r:ℝ} (hr:0<r)
    (hsep:∀i j,i≠j→2*r≤dist (ξ i) (ξ j)) {x:E} {i:Fin N}
    (hx:dist x (ξ i)<r/4) : finiteExteriorCutoff ξ r hr x=0 := by
  have hi : centreBump (ξ i) r hr x=1 :=
    (centreBump (ξ i) r hr).one_of_mem_closedBall hx.le
  have hj (j:Fin N) (hji:j≠i) : centreBump (ξ j) r hr x=0 := by
    apply (centreBump (ξ j) r hr).zero_of_le_dist
    change r/2≤dist x (ξ j)
    have hdist:=dist_triangle (ξ i) x (ξ j)
    rw [dist_comm (ξ i) x] at hdist
    have hs:=hsep i j hji.symm
    linarith
  have hsum : ∑j,centreBump (ξ j) r hr x=1 := by
    rw [Finset.sum_eq_single i]
    · exact hi
    · intro j _ hji
      exact hj j hji
    · simp
  simp only [finiteExteriorCutoff,hsum,sub_self]

theorem finiteExteriorCutoff_one_germ {N:ℕ} {ξ:Fin N→E} {r:ℝ} (hr:0<r) {x:E}
    (hx:∀i,r/2<dist x (ξ i)) :
    finiteExteriorCutoff ξ r hr =ᶠ[𝓝 x] (fun _=>1) := by
  have hn : ∀i:Fin N,∀ᶠy in 𝓝 x,r/2<dist y (ξ i) := fun i=>
    (continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds (hx i))
  filter_upwards [Filter.eventually_all.mpr hn] with y hy
  exact finiteExteriorCutoff_one hr (fun i=>(hy i).le)

theorem finiteExteriorCutoff_zero_germ {N:ℕ} {ξ:Fin N→E} {r:ℝ} (hr:0<r)
    (hsep:∀i j,i≠j→2*r≤dist (ξ i) (ξ j)) {x:E} {i:Fin N}
    (hx:dist x (ξ i)<r/4) :
    finiteExteriorCutoff ξ r hr =ᶠ[𝓝 x] (fun _=>0) := by
  filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually_lt_const hx] with y hy
  exact finiteExteriorCutoff_zero hr hsep hy

def finiteCutoffAnnuli {N:ℕ} (ξ:Fin N→E) (r:ℝ) : Set E :=
  {x|∃i,r/4≤dist x (ξ i) ∧ dist x (ξ i)≤r/2}

theorem finiteExteriorCutoff_derivatives_zero {N:ℕ} {ξ:Fin N→E} {r:ℝ} (hr:0<r)
    (hsep:∀i j,i≠j→2*r≤dist (ξ i) (ξ j)) {x:E} (hx:x∉finiteCutoffAnnuli ξ r) :
    fderiv ℝ (finiteExteriorCutoff ξ r hr) x=0 ∧
      Laplacian.laplacian (finiteExteriorCutoff ξ r hr) x=0 := by
  by_cases hnear:∃i,dist x (ξ i)<r/4
  · obtain ⟨i,hi⟩:=hnear
    have he:=finiteExteriorCutoff_zero_germ hr hsep hi
    exact ⟨by simpa using he.fderiv_eq,by simpa using (laplacian_congr_nhds he).eq_of_nhds⟩
  · have hfar : ∀i,r/2<dist x (ξ i) := by
      intro i
      by_contra hi
      exact hx ⟨i,le_of_not_gt (fun h=>hnear ⟨i,h⟩),le_of_not_gt hi⟩
    have he:=finiteExteriorCutoff_one_germ hr hfar
    exact ⟨by simpa using he.fderiv_eq,by simpa using (laplacian_congr_nhds he).eq_of_nhds⟩

end PlanarArxiv.Construction
