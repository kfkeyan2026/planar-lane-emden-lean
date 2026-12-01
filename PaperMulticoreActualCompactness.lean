import PaperMulticoreLocalBounds

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear
local notation "Plane" => PlanarPDE.Plane

/-- Genuine simultaneous local C¹ compactness of the two actual
normalized solutions, derived solely from the original atomic energy
concentration and compact exponent ratios. -/
theorem actual_v_peak_C1_subsequence (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁) (A : EnergyAtoms D p q hp hq Z)
    {a : closure D.region} (ha : a∈A.points) {R : ℝ} (hR : 0<R)
    (hball : closedBall (a : Plane) R⊆D.region)
    (hsep : ∀b∈A.points,b≠a→R<dist b a)
    (ξ : ℕ→Plane) (hξ : ∀n,ξ n∈closedBall (a : Plane) R)
    (hmax : ∀n,IsMaxOn (Z n).v (closedBall (a : Plane) R) (ξ n)) :
    let B := fun n=>(Z n).v (ξ n)
    let amp := fun n=>(q n/p n)^(1/(q n+1))*(B n)^((p n+1)/(q n+1))
    let δ := fun n=>Real.sqrt (amp n/(q n*(B n)^(p n)))
    let u := fun n y=>q n*((Z n).u (ξ n+δ n • y)/amp n-1)
    let v := fun n y=>p n*((Z n).v (ξ n+δ n • y)/B n-1)
    ∃U V : Plane→ℝ,∃j : ℕ→ℕ,StrictMono j ∧ ContDiff ℝ 1 U ∧ ContDiff ℝ 1 V ∧
      ∀T : ℝ,TendstoUniformlyOn (fun n=>u (j n)) U atTop (closedBall 0 T) ∧
        TendstoUniformlyOn (fun n=>v (j n)) V atTop (closedBall 0 T) ∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (u (j n))) (fderiv ℝ U) atTop (closedBall 0 T) ∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (v (j n))) (fderiv ℝ V) atTop (closedBall 0 T) := by
  let B := fun n=>(Z n).v (ξ n)
  let amp := fun n=>(q n/p n)^(1/(q n+1))*(B n)^((p n+1)/(q n+1))
  let δ := fun n=>Real.sqrt (amp n/(q n*(B n)^(p n)))
  let u := fun n y=>q n*((Z n).u (ξ n+δ n • y)/amp n-1)
  let v := fun n y=>p n*((Z n).v (ξ n+δ n • y)/B n-1)
  have hBp n : 0<B n := (Z n).positive_v (ξ n) (hball (hξ n))
  have hloc := (actual_v_peak_locations D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball hsep ξ hξ hmax).1
  have hscale := actual_v_peak_scale D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball hsep ξ hξ hmax
  change Tendsto δ atTop (𝓝 0) ∧ ∀n,0<amp n ∧ 0<δ n ∧
    (δ n)^2*q n*(B n)^(p n)/amp n=1 ∧ (δ n)^2*p n*(amp n)^(q n)/B n=1 at hscale
  obtain ⟨C,hC,hcomp⟩ := actual_v_peak_normalized_comparison D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball hsep ξ hξ hmax
  have hb := fixed_core_normalized_local_bounds Z hp hq ξ δ amp B
    (fun n=>(hscale.2 n).2.1) (fun n=>(hscale.2 n).1) hBp (fun _=>rfl)
    (fun n=>(hscale.2 n).2.2.1) (fun n=>(hscale.2 n).2.2.2) hloc hscale.1 hR hC.le hball hcomp
  apply growing_poisson_pair_C1_subsequence (by norm_num : (0:ℝ)<1/2) (by norm_num : (1:ℝ)/2<1)
    u v (fun n y=>RadialPower.powerSource (p n) (v n y)) (fun n y=>RadialPower.powerSource (q n) (u n y))
  · intro T hT
    obtain ⟨M,hM,hm⟩ := hb T hT
    refine ⟨M,hM,hm.mono fun n hn=>?_⟩
    exact ⟨hn.1,hn.2.2.1,fun y hy=>(hn.2.2.2.2.1 y hy).1,
      hn.2.2.2.2.2.2.mono (fun _ hy=>hy.1),fun y hy=>(hn.2.2.2.2.2.1 y (ball_subset_closedBall hy)).1⟩
  · intro T hT
    obtain ⟨M,hM,hm⟩ := hb T hT
    refine ⟨M,hM,hm.mono fun n hn=>?_⟩
    exact ⟨hn.2.1,hn.2.2.2.1,fun y hy=>(hn.2.2.2.2.1 y hy).2,
      hn.2.2.2.2.2.2.mono (fun _ hy=>hy.2),fun y hy=>(hn.2.2.2.2.2.1 y (ball_subset_closedBall hy)).2⟩

end PlanarArxiv.Multicore
