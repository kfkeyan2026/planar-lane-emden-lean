import PaperMulticoreSubsequenceLogTail

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

theorem eventual_uniform_bound_of_strictMono_further {X : Type*}
    (F : ℕ→X→ℝ) (S : ℕ→Set X)
    (h : ∀j:ℕ→ℕ,StrictMono j→∃k:ℕ→ℕ,StrictMono k ∧
      ∃C>0,∀ᶠn in atTop,∀x∈S (j (k n)),F (j (k n)) x≤C) :
    ∃C>0,∀ᶠn in atTop,∀x∈S n,F n x≤C := by
  by_contra hn
  have hf : ∀m:ℕ,∃ᶠn in atTop,∃x∈S n,(m:ℝ)+1<F n x := by
    intro m
    have hnot : ¬∀ᶠn in atTop,∀x∈S n,F n x≤(m:ℝ)+1 := by
      intro hh
      exact hn ⟨(m:ℝ)+1,by positivity,hh⟩
    change ¬∀ᶠn in atTop,¬∃x∈S n,(m:ℝ)+1<F n x
    intro hh
    apply hnot
    filter_upwards [hh] with n hn x hx
    exact le_of_not_gt (fun hb=>hn ⟨x,hx,hb⟩)
  obtain ⟨j,hj,hbad⟩ := extraction_forall_of_frequently hf
  obtain ⟨k,hk,C,_hC,ht⟩ := h j hj
  obtain ⟨M,hM⟩ := exists_nat_gt C
  obtain ⟨n,hn,hlarge⟩ := (ht.and (eventually_ge_atTop M)).exists
  obtain ⟨x,hx,hbadx⟩ := hbad (k n)
  have hcast : (M:ℝ)≤(k n:ℝ) := by exact_mod_cast hlarge.trans (hk.id_le n)
  have hbound := hn x hx
  linarith

/-- Every slope strictly below both canonical masses on the given
ratio interval yields a single eventual bound on the full original
sequence, not just on an extracted blow-up subsequence. -/
theorem actual_v_peak_full_log_tail (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁) (A : EnergyAtoms D p q hp hq Z)
    {a : closure D.region} (ha : a∈A.points) {R : ℝ} (hR : 0<R)
    (hball : closedBall (a:Plane) (2*R)⊆D.region)
    (hsep : ∀b∈A.points,b≠a→R<dist b a)
    (ξ : ℕ→Plane) (hξ : ∀n,ξ n∈closedBall (a:Plane) R)
    (hmax : ∀n,IsMaxOn (Z n).v (closedBall (a:Plane) R) (ξ n))
    {m : ℝ} (hm : 2 < m)
    (hmass : ∀κ∈Icc k₀ k₁,m<2*(1+κ) ∧ m<2*(1+κ⁻¹)) :
    ∃C>0,∀ᶠn in atTop,∀y:Plane,‖y‖≤(R/4)/peakScale Z ξ n→
      peakNormalizedU Z ξ n y≤C-m*Real.log (1+‖y‖) ∧
      peakNormalizedV Z ξ n y≤C-m*Real.log (1+‖y‖) := by
  let F := fun n y=>max (peakNormalizedU Z ξ n y) (peakNormalizedV Z ξ n y)+m*Real.log (1+‖y‖)
  let S := fun n=>closedBall (0:Plane) ((R/4)/peakScale Z ξ n)
  have hh : ∃C>0,∀ᶠn in atTop,∀y∈S n,F n y≤C := by
    apply eventual_uniform_bound_of_strictMono_further
    intro j hj
    let A' := A.subsequence j hj
    obtain ⟨T⟩ := actual_v_peak_tight_limit D hg hconn (p∘j) (q∘j)
      (fun n=>hp (j n)) (fun n=>hq (j n)) (hpt.comp hj.tendsto_atTop) (hqt.comp hj.tendsto_atTop)
      (fun n=>Z (j n)) hk₀ (fun n=>hratio (j n)) A' (show a∈A'.points from ha) hR hball
      (show ∀b∈A'.points,b≠a→R<dist b a from hsep) (ξ∘j) (fun n=>hξ (j n)) (fun n=>hmax (j n))
    have hbR : closedBall (a:Plane) R⊆D.region :=
      (closedBall_subset_closedBall (by linarith)).trans hball
    obtain ⟨C,hC,ht⟩ := T.pointwise_log_tail hconn (hpt.comp hj.tendsto_atTop) (hqt.comp hj.tendsto_atTop)
      hk₀ (fun n=>hratio (j n)) (show a∈A'.points from ha) hR hbR
      (show ∀b∈A'.points,b≠a→R<dist b a from hsep) (fun n=>hξ (j n)) (fun n=>hmax (j n))
      (by linarith : 0 ≤ m) (hmass T.κ T.ratio_mem).1 (hmass T.κ T.ratio_mem).2
    refine ⟨T.j,T.strictMono,C,hC,ht.mono ?_⟩
    intro n hn y hy
    have hyN : ‖y‖≤(R/4)/peakScale Z ξ (j (T.j n)) := by
      simpa only [S,mem_closedBall,dist_zero_right] using hy
    have hpair := hn y hyN
    change max (peakNormalizedU Z ξ (j (T.j n)) y) (peakNormalizedV Z ξ (j (T.j n)) y)+
      m*Real.log (1+‖y‖)≤C
    have hmaxpair := max_le hpair.1 hpair.2
    change max (peakNormalizedU Z ξ (j (T.j n)) y) (peakNormalizedV Z ξ (j (T.j n)) y)≤
      C-m*Real.log (1+‖y‖) at hmaxpair
    linarith
  obtain ⟨C,hC,ht⟩ := hh
  refine ⟨C,hC,ht.mono ?_⟩
  intro n hn y hy
  have hh := hn y (show y∈S n by simpa only [S,mem_closedBall,dist_zero_right] using hy)
  dsimp [F] at hh
  exact ⟨by linarith [le_max_left (peakNormalizedU Z ξ n y) (peakNormalizedV Z ξ n y)],
    by linarith [le_max_right (peakNormalizedU Z ξ n y) (peakNormalizedV Z ξ n y)]⟩

end PlanarArxiv.Multicore
