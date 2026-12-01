import PaperMulticoreEntryData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

/-- Complete actual multicore entry on a positive-exponent tail. The
next original-sequence interface removes that finite-prefix restriction. -/
theorem actual_multicore_entry_positive (D : Domain)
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
    (hmax : ∀a∈A.points,∀n,IsMaxOn (Z n).v (closedBall (a:Plane) (4*ρ)) (ξ a n)) :
    (∀a∈A.points,A.weightV a=8*Real.pi*Real.exp 1 ∧ A.weightU a=8*Real.pi*Real.exp 1) ∧
      MulticoreEntry D hg p q Z A.points ξ ρ k₀ k₁ := by
  have hR : 0<4*ρ := by positivity
  have hb a (ha:a∈A.points) : closedBall (a:Plane) (2*(4*ρ))⊆D.region := by
    rw [show 2*(4*ρ)=8*ρ by ring]
    exact hball a ha
  have hb0 a (ha:a∈A.points) : closedBall (a:Plane) (4*ρ)⊆D.region :=
    (closedBall_subset_closedBall (by linarith)).trans (hball a ha)
  have hs a (ha:a∈A.points) : ∀b∈A.points,b≠a→4*ρ<dist b a := by
    intro b hba hne
    exact disjoint_eight_balls_separation hρ (hsep a ha b hba hne)
  have ho := actual_full_outer_C1_limits D hg hconn p q hp hq hpt hqt Z hk₀ hratio A
  refine ⟨A.all_weights_quantized D hg hconn p q hp hq hpt hqt Z hk₀ hratio,{
    centers := ?_
    scales := ?_
    normalization := ?_
    scalar := ?_
    profile := ?_
    tightness := ?_
    tails := ?_
    outer_smooth := ho.1
    outer := ho.2 }⟩
  · intro a ha
    exact (actual_v_peak_locations D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR
      (hb0 a ha) (hs a ha) (ξ a) (hξ a ha) (hmax a ha)).1
  · intro a ha
    exact (actual_v_peak_scale D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR
      (hb0 a ha) (hs a ha) (ξ a) (hξ a ha) (hmax a ha)).1
  · intro a ha
    have hc := actual_v_peak_scale D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR
      (hb0 a ha) (hs a ha) (ξ a) (hξ a ha) (hmax a ha)
    have hl := (actual_v_peak_locations D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR
      (hb0 a ha) (hs a ha) (ξ a) (hξ a ha) (hmax a ha)).2
    filter_upwards [hl] with n hn
    have hB : 0<peakB Z (ξ a) n := (Z n).positive_v (ξ a n) (hb0 a ha (hξ a ha n))
    refine ⟨(hc.2 n).1,hB,(hc.2 n).2.1,(hc.2 n).2.2.1,(hc.2 n).2.2.2,?_⟩
    exact hn.2.2 (peakScale Z (ξ a) n)
  · intro a ha
    exact actual_v_peak_full_scalar_limits D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR
      (hb a ha) (hs a ha) (ξ a) (hξ a ha) (hmax a ha)
  · intro a ha
    exact actual_v_peak_full_C2_limits D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR
      (hb a ha) (hs a ha) (ξ a) (hξ a ha) (hmax a ha)
  · intro a ha
    simpa only [show 4*ρ/2=2*ρ by ring] using
      actual_v_peak_full_extended_tightness D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR
        (hb a ha) (hs a ha) (ξ a) (hξ a ha) (hmax a ha)
  · intro m hm hmasses
    exact actual_all_cores_uniform_tails D hg hconn p q hp hq hpt hqt Z hk₀ hratio A hρ
      hball hsep ξ hξ hmax hm hmasses

end PlanarArxiv.Multicore
