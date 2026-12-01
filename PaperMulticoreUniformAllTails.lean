import PaperMulticoreFullSourceDecay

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

theorem finite_eventual_uniform_constant {I : Type*} (F : Finset I)
    (P : I→ℝ→ℕ→Prop)
    (hm : ∀i∈F,∀C C',C≤C'→∀n,P i C n→P i C' n)
    (h : ∀i∈F,∃C>0,∀ᶠn in atTop,P i C n) :
    ∃C>0,∀ᶠn in atTop,∀i∈F,P i C n := by
  classical
  let J := {i // i∈F}
  have hh : ∀i:J,∃C>0,∀ᶠn in atTop,P i C n := fun i=>h i i.property
  choose c hc ht using hh
  let C := (∑i:J,c i)+1
  have hc0 i : 0≤c i := (hc i).le
  have hC : 0<C := by
    have hh : 0≤∑i:J,c i := Finset.sum_nonneg (fun i _=>hc0 i)
    dsimp [C]
    linarith
  have hle i : c i≤C := by
    have hh := Finset.single_le_sum (fun j (_hj:j∈(Finset.univ:Finset J))=>hc0 j) (Finset.mem_univ i)
    dsimp [C]
    linarith
  refine ⟨C,hC,?_⟩
  filter_upwards [Filter.eventually_all.mpr ht] with n hn i hi
  exact hm i hi (c ⟨i,hi⟩) C (hle ⟨i,hi⟩) n (hn ⟨i,hi⟩)

theorem disjoint_eight_balls_separation {a b : Plane} {ρ : ℝ} (hρ : 0<ρ)
    (hd : Disjoint (closedBall a (8*ρ)) (closedBall b (8*ρ))) :
    4*ρ<dist b a := by
  by_contra h
  have hb : a∈closedBall b (8*ρ) := by rw [mem_closedBall,dist_comm]; linarith [not_lt.mp h]
  exact Set.disjoint_left.mp hd (mem_closedBall_self (by positivity)) hb

/-- A single constant and a single eventual index work for every given
core, for both actual fields and both ordinary powers. -/
theorem actual_all_cores_uniform_tails (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁) (A : EnergyAtoms D p q hp hq Z)
    {ρ : ℝ} (hρ : 0<ρ)
    (hball : ∀a∈A.points,closedBall (a:Plane) (8*ρ)⊆D.region)
    (hsep : ∀a∈A.points,∀b∈A.points,b≠a→
      Disjoint (closedBall (a:Plane) (8*ρ)) (closedBall (b:Plane) (8*ρ)))
    (ξ : closure D.region→ℕ→Plane)
    (hξ : ∀a∈A.points,∀n,ξ a n∈closedBall (a:Plane) (4*ρ))
    (hmax : ∀a∈A.points,∀n,IsMaxOn (Z n).v (closedBall (a:Plane) (4*ρ)) (ξ a n))
    {m : ℝ} (hm : 2 < m)
    (hmass : ∀κ∈Icc k₀ k₁,m<2*(1+κ) ∧ m<2*(1+κ⁻¹)) :
    ∃C>0,∀ᶠn in atTop,∀a∈A.points,∀y:Plane,‖y‖≤ρ/peakScale Z (ξ a) n→
      peakNormalizedU Z (ξ a) n y≤C-m*Real.log (1+‖y‖) ∧
      peakNormalizedV Z (ξ a) n y≤C-m*Real.log (1+‖y‖) ∧
      (1+peakNormalizedV Z (ξ a) n y/p n)^(p n)≤C*(1+‖y‖)^(-m) ∧
      (1+peakNormalizedU Z (ξ a) n y/q n)^(q n)≤C*(1+‖y‖)^(-m) := by
  apply finite_eventual_uniform_constant A.points
  · intro a _ha C C' hCC n hn y hy
    obtain ⟨hu,hv,hf,hg'⟩ := hn y hy
    have ht := mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg (by positivity : 0≤1+‖y‖) (-m))
    exact ⟨by linarith,by linarith,hf.trans ht,hg'.trans ht⟩
  · intro a ha
    have hR : 0<4*ρ := by positivity
    have hbR : closedBall (a:Plane) (2*(4*ρ))⊆D.region := by
      rw [show 2*(4*ρ)=8*ρ by ring]
      exact hball a ha
    have hs : ∀b∈A.points,b≠a→4*ρ<dist b a := by
      intro b hb hba
      exact disjoint_eight_balls_separation hρ (hsep a ha b hb hba)
    obtain ⟨C₁,hC₁,ht₁⟩ := actual_v_peak_full_log_tail D hg hconn p q hp hq hpt hqt Z hk₀ hratio A
      ha hR hbR hs (ξ a) (hξ a ha) (hmax a ha) hm hmass
    obtain ⟨C₂,hC₂,ht₂⟩ := actual_v_peak_full_source_decay D hg hconn p q hp hq hpt hqt Z hk₀ hratio A
      ha hR hbR hs (ξ a) (hξ a ha) (hmax a ha) hm hmass
    refine ⟨C₁+C₂+1,by positivity,?_⟩
    filter_upwards [ht₁,ht₂] with n hn₁ hn₂ y hy
    have hy' : ‖y‖≤(4*ρ/4)/peakScale Z (ξ a) n := by simpa only [mul_div_cancel_left₀ ρ (by norm_num : (4:ℝ)≠0)] using hy
    obtain ⟨hu,hv⟩ := hn₁ y hy'
    obtain ⟨hf,hg'⟩ := hn₂ y hy'
    have ht := mul_le_mul_of_nonneg_right (show C₂≤C₁+C₂+1 by linarith)
      (Real.rpow_nonneg (by positivity : 0≤1+‖y‖) (-m))
    exact ⟨by linarith,by linarith,hf.trans ht,hg'.trans ht⟩

end PlanarArxiv.Multicore
