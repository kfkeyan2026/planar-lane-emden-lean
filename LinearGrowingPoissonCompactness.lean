import LinearGrowingJetGluing
import LinearLocalJetCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff BoundedContinuousFunction
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "J" => ℝ × (E →L[ℝ] ℝ)

/-- Genuine C1-local compactness on expanding domains. Only eventual local
Poisson equations and uniform local value/RHS bounds are required. -/
theorem growing_poisson_C1_subsequence {a:ℝ} (ha:0<a) (ha1:a<1)
    (u f:ℕ→E→ℝ)
    (hloc:∀R:ℝ,0<R→∃M:ℝ,0≤M ∧ ∀ᶠn in atTop,
      ContDiffOn ℝ 2 (u n) (ball 0 (2*R)) ∧
      AEStronglyMeasurable (f n) (volume.restrict (ball 0 R)) ∧
      (∀x∈ball (0:E) R,-Laplacian.laplacian (u n) x=f n x) ∧
      (∀ᵐx ∂volume.restrict (ball 0 R),|f n x|≤M) ∧
      (∀x∈ball (0:E) R,|u n x|≤M)) :
    ∃v:E→ℝ,∃φ:ℕ→ℕ,StrictMono φ ∧ ContDiff ℝ 1 v ∧
      ∀R:ℝ,TendstoUniformlyOn (fun n=>u (φ n)) v atTop (closedBall 0 R) ∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (u (φ n))) (fderiv ℝ v)
          atTop (closedBall 0 R) := by
  classical
  let r (k:ℕ):ℝ := 4*((k:ℝ)+1)
  have hr (k:ℕ):0<r k := by dsimp [r]; positivity
  have hlocal (k:ℕ) := hloc (r k) (hr k)
  choose M hM hlocalM using hlocal
  choose N hN using (fun k=>eventually_atTop.mp (hlocalM k))
  let w (k n:ℕ):E→ℝ := if N k≤n then u n else 0
  let q (k n:ℕ):E→ℝ := if N k≤n then f n else 0
  have hw k n : ContDiffOn ℝ 2 (w k n) (ball 0 (2*r k)) ∧
      AEStronglyMeasurable (q k n) (volume.restrict (ball 0 (r k))) ∧
      (∀x∈ball (0:E) (r k),-Laplacian.laplacian (w k n) x=q k n x) ∧
      (∀ᵐx ∂volume.restrict (ball 0 (r k)),|q k n x|≤M k) ∧
      (∀x∈ball (0:E) (r k),|w k n x|≤M k) := by
    by_cases hn:N k≤n
    · simpa only [w,q,if_pos hn] using hN k n hn
    · simp only [w,q,if_neg hn]
      refine ⟨contDiff_const.contDiffOn,aestronglyMeasurable_const,?_,?_,?_⟩
      · intro x _
        change -Laplacian.laplacian (fun _:E=>(0:ℝ)) x=0
        simp only [laplacian_const,Pi.zero_apply,neg_zero]
      · exact Filter.Eventually.of_forall (fun x=>by simpa only [Pi.zero_apply,abs_zero] using hM k)
      · intro x _
        simpa only [Pi.zero_apply,abs_zero] using hM k
  let S (k:ℕ):Set E := closedBall 0 ((k:ℝ)+1)
  let (k:ℕ):CompactSpace (S k) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hsub k:S k⊆ball (0:E) (2*r k) := by
    intro x hx
    have hh:=mem_closedBall.mp hx
    apply mem_ball.mpr
    dsimp [r]
    have hk:0≤(k:ℝ) := Nat.cast_nonneg _
    linarith
  let F (k n:ℕ):S k→ᵇJ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x=>(w k n x,fderiv ℝ (w k n) x),
      (continuousOn_iff_continuous_domRestrict.mp ((hw k n).1.continuousOn.mono (hsub k))).prodMk
      (continuousOn_iff_continuous_domRestrict.mp
        (((hw k n).1.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono (hsub k)))⟩
  have hc k:IsCompact (closure (range (F k))) := by
    have hh := local_poisson_jet_precompact (hr k) ha ha1 (hM k)
    rw [show r k/4=(k:ℝ)+1 by dsimp [r]; ring] at hh
    apply hh (range (F k))
    rintro g ⟨n,rfl⟩
    exact ⟨w k n,q k n,(hw k n).1,(hw k n).2.1,(hw k n).2.2.1,
      (hw k n).2.2.2.1,(hw k n).2.2.2.2,fun _=>rfl⟩
  have hF k : ∀ᶠn in atTop,∀x:S k,F k n x=(u n x,fderiv ℝ (u n) x) := by
    filter_upwards [eventually_ge_atTop (N k)] with n hn
    intro x
    change (w k n x,fderiv ℝ (w k n) x)=(u n x,fderiv ℝ (u n) x)
    simp only [w,if_pos hn]
  have hu (k:ℕ):∀ᶠn in atTop,ContDiffOn ℝ 1 (u n) (ball 0 ((k:ℝ)+1)) := by
    filter_upwards [eventually_ge_atTop (N k)] with n hn
    exact ((hN k n hn).1.of_le (by norm_num)).mono (ball_subset_closedBall.trans (hsub k))
  exact growing_jet_family_C1_limit u F hc hF hu

end RadialPower.ProjectedLinear
