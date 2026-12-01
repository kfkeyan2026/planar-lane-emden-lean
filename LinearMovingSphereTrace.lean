import LinearActualOuterC1
import LinearPhysicalDiskGreen

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory Function
open scoped Topology
namespace RadialPower.LinearInverse
open ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Uniform exterior convergence yields an actually constructed single trace
bound tending to zero on all moving physical circles of radius 3 rho.
The bound applies to every index, including the finite initial segment. -/
theorem outer_zero_gives_moving_circle_trace {N:ℕ} {Ω:Set E} {ρ M:ℝ}
    (hρ:0<ρ) (hM:0≤M) (ξn:ℕ→Fin N→E) (ξ:Fin N→E)
    (hξ:∀i,Tendsto (fun n=>ξn n i) atTop (𝓝 (ξ i)))
    (hinside:∀n i,ball (ξn n i) (4*ρ)⊆Ω)
    (hsep:Pairwise (Disjoint on (fun i=>ball (ξ i) (4*ρ))))
    {u v:ℕ→E→ℝ} (hbound:∀n x,x∈Ω→|u n x|+|v n x|≤M)
    (houter:∀T:Set E,IsClosed T→T⊆closure Ω→(∀i,ξ i∉T)→
      ∀ε>0,∀ᶠn in atTop,∀x∈T,|u n x|+|v n x|<ε) :
    ∃b:ℕ→ℝ,(∀n,0≤b n) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀n i θ,|u n (physicalCircle (ξn n i) (3*ρ) θ)|+
        |v n (physicalCircle (ξn n i) (3*ρ) θ)|≤b n := by
  classical
  let q:=fun n (a:Fin N×ℝ)=>|u n (physicalCircle (ξn n a.1) (3*ρ) a.2)|+
    |v n (physicalCircle (ξn n a.1) (3*ρ) a.2)|
  let S:=fun n=>insert 0 (range (q n))
  let b:=fun n=>sSup (S n)
  have hcircle:∀n i θ,physicalCircle (ξn n i) (3*ρ) θ∈Ω := by
    intro n i θ
    apply hinside n i
    rw [mem_ball,dist_eq_norm,physicalCircle_radius _ (by positivity)]
    linarith
  have hSb:∀n,BddAbove (S n) := by
    intro n
    refine ⟨M,?_⟩
    intro y hy
    rcases hy with rfl | ⟨⟨i,θ⟩,rfl⟩
    · exact hM
    · exact hbound n _ (hcircle n i θ)
  have hbn:∀n,0≤b n := fun n=>le_csSup (hSb n) (mem_insert 0 _)
  refine ⟨b,hbn,?_,fun n i θ=>le_csSup (hSb n) (mem_insert_of_mem 0 (mem_range_self (i,θ)))⟩
  let T:=closure Ω\⋃i,ball (ξ i) (ρ/2)
  have hT:IsClosed T := isClosed_closure.sdiff (isOpen_iUnion (fun _=>isOpen_ball))
  have hTξ:∀i,ξ i∉T := by
    intro i hi
    exact hi.2 (mem_iUnion.mpr ⟨i,mem_ball_self (half_pos hρ)⟩)
  have hcenters:∀ᶠn in atTop,∀i,dist (ξn n i) (ξ i)<ρ/2 := by
    exact eventually_all.mpr (fun i=>(hξ i).eventually (ball_mem_nhds _ (half_pos hρ)))
  have hmove:∀ᶠn in atTop,∀i θ,physicalCircle (ξn n i) (3*ρ) θ∈T := by
    filter_upwards [hcenters] with n hn
    intro i θ
    let x:=physicalCircle (ξn n i) (3*ρ) θ
    have hdist:dist x (ξn n i)=3*ρ := by
      exact physicalCircle_radius _ (by positivity) θ
    refine ⟨subset_closure (hcircle n i θ),?_⟩
    intro hx
    obtain ⟨j,hj⟩:=mem_iUnion.mp hx
    by_cases hji:j=i
    · subst j
      have ht:=dist_triangle x (ξ i) (ξn n i)
      have hc:dist (ξ i) (ξn n i)<ρ/2 := by simpa only [dist_comm] using hn i
      change dist x (ξ i)<ρ/2 at hj
      linarith
    · have hxi:x∈ball (ξ i) (4*ρ) := by
        apply (dist_triangle x (ξn n i) (ξ i)).trans_lt
        rw [hdist]
        linarith [hn i]
      exact (Set.disjoint_left.mp (hsep (Ne.symm hji))) hxi
        (ball_subset_ball (by linarith : ρ/2≤4*ρ) hj)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hmove,houter T hT sdiff_subset hTξ (ε/2) (half_pos hε)] with n hn ho
  have hbsmall:b n≤ε/2 := by
    apply csSup_le ⟨0,mem_insert 0 _⟩
    intro y hy
    rcases hy with rfl | ⟨⟨i,θ⟩,rfl⟩
    · exact (half_pos hε).le
    · exact (ho _ (hn i θ)).le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hbn n)]
  exact hbsmall.trans_lt (half_lt_self hε)

end RadialPower.LinearInverse
