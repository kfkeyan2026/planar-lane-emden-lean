import LinearCompactDiagonal
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BoundedContinuousFunction
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "J" => ℝ × (E →L[ℝ] ℝ)

/-- A compact family of actual local jets yields one genuine global C1
limit, even when early sequence terms are only defined regularly on smaller domains. -/
theorem growing_jet_family_C1_limit
    (u:ℕ→E→ℝ)
    (F:∀k:ℕ,ℕ→closedBall (0:E) ((k:ℝ)+1) →ᵇ J)
    (hc:∀k:ℕ,IsCompact (closure (range (F k))))
    (he:∀k:ℕ,∀ᶠn in atTop,∀x:closedBall (0:E) ((k:ℝ)+1),
      F k n x=(u n x,fderiv ℝ (u n) x))
    (hu:∀k:ℕ,∀ᶠn in atTop,ContDiffOn ℝ 1 (u n) (ball 0 ((k:ℝ)+1))) :
    ∃v:E→ℝ,∃φ:ℕ→ℕ,StrictMono φ ∧ ContDiff ℝ 1 v ∧
      ∀R:ℝ,TendstoUniformlyOn (fun n=>u (φ n)) v atTop (closedBall 0 R) ∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (u (φ n))) (fderiv ℝ v)
          atTop (closedBall 0 R) := by
  classical
  let S (k:ℕ) := closedBall (0:E) ((k:ℝ)+1)
  obtain ⟨g,_hg,φ,hφ,hlim⟩ := countable_compact_subsequence
    (fun k=>closure (range (F k))) hc (fun n k=>F k n)
    (fun n k=>subset_closure (mem_range_self n))
  have hl (k:ℕ) : TendstoUniformly (fun n=>fun x:S k=>F k (φ n) x) (g k) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hlim k)
  have he' k := hφ.tendsto_atTop.eventually (he k)
  have hp (k:ℕ) (x:S k) : Tendsto (fun n=>(u (φ n) x,fderiv ℝ (u (φ n)) x))
      atTop (𝓝 (g k x)) := by
    apply ((hl k).tendsto_at x).congr'
    filter_upwards [he' k] with n hn
    exact hn x
  choose idx hidx using (fun x:E=>exists_nat_gt ‖x‖)
  have hxi (x:E):x∈S (idx x) := by
    apply mem_closedBall.mpr
    simp only [dist_zero_right]
    linarith [hidx x]
  let W:E→J := fun x=>g (idx x) ⟨x,hxi x⟩
  have hmatch (k:ℕ) (x:S k):g k x=W x :=
    tendsto_nhds_unique (hp k x) (hp (idx x) ⟨x,hxi x⟩)
  have hlu (k:ℕ) : TendstoUniformly
      (fun n=>fun x:S k=>(u (φ n) x,fderiv ℝ (u (φ n)) x))
      (fun x:S k=>W x) atTop := by
    have hE : (fun n=>fun x:S k=>F k (φ n) x)=ᶠ[atTop]
        (fun n=>fun x:S k=>(u (φ n) x,fderiv ℝ (u (φ n)) x)) := by
      filter_upwards [he' k] with n hn
      funext x
      exact hn x
    have hh := (tendstoUniformly_congr hE).mp (hl k)
    rwa [show (g k:S k→J)=(fun x:S k=>W x) from funext (hmatch k)] at hh
  let v:E→ℝ := fun x=>(W x).1
  let D:E→E→L[ℝ]ℝ := fun x=>(W x).2
  have hlv k : TendstoUniformlyOn (fun n=>u (φ n)) v atTop (S k) := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    exact uniformContinuous_fst.comp_tendstoUniformly (hlu k)
  have hlD k : TendstoUniformlyOn (fun n=>fderiv ℝ (u (φ n))) D atTop (S k) := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    exact uniformContinuous_snd.comp_tendstoUniformly (hlu k)
  have hDC k : ContinuousOn D (S k) := by
    rw [continuousOn_iff_continuous_domRestrict]
    rw [show (S k).domRestrict D=(fun x:S k=>(g k x).2) by
      funext x
      exact congrArg Prod.snd (hmatch k x).symm]
    exact (g k).continuous.snd
  have hder (k:ℕ) : ∀x∈ball (0:E) ((k:ℝ)+1),HasFDerivAt v (D x) x := by
    have hi : ball (0:E) ((k:ℝ)+1)⊆S k := ball_subset_closedBall
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hφ.tendsto_atTop.eventually (hu k))
    have hs : Tendsto (fun n:ℕ=>n+N) atTop atTop :=
      tendsto_atTop_mono (fun n=>Nat.le_add_right n N) tendsto_id
    intro x hx
    refine hasFDerivAt_of_tendstoUniformlyOn (f:=fun n=>u (φ (n+N))) (g:=v)
      isOpen_ball (((hlD k).seq_tendstoUniformlyOn (fun n=>n+N) hs).mono hi) ?_ ?_ hx
    · intro n y hy
      exact (((hN (n+N) (Nat.le_add_left N n)) y hy).contDiffAt
        (isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num) |>.hasFDerivAt
    · intro y hy
      exact (((hlv k).tendsto_at (hi hy)).comp hs)
  have hDCglobal : Continuous D := by
    rw [continuous_iff_continuousAt]
    intro x
    have hx : x∈ball (0:E) ((idx x:ℝ)+1) := by
      apply mem_ball.mpr
      simp only [dist_zero_right]
      linarith [hidx x]
    exact (hDC (idx x) x (hxi x)).continuousAt
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall)
  have hderglobal (x:E) : HasFDerivAt v (D x) x := by
    apply hder (idx x)
    apply mem_ball.mpr
    simp only [dist_zero_right]
    linarith [hidx x]
  refine ⟨v,φ,hφ,contDiff_one_iff_hasFDerivAt.mpr ⟨D,hDCglobal,hderglobal⟩,?_⟩
  intro R
  obtain ⟨k,hk⟩ := exists_nat_gt R
  have hsub:closedBall (0:E) R⊆S k := closedBall_subset_closedBall (by linarith)
  refine ⟨(hlv k).mono hsub,?_⟩
  apply ((hlD k).mono hsub).congr_right
  intro x _
  exact (hderglobal x).fderiv.symm

end RadialPower.ProjectedLinear
