import PaperMulticoreActualFiniteMass
import PaperMulticoreHessianJets
import PaperMulticoreEntireClassification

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

/-- Actual local C² compactness at an arbitrary local v maximum, with
finite-mass entire limit. The second derivatives are genuine uniform
limits; neither a profile nor a source-tightness premise is assumed. -/
theorem actual_v_peak_C2_subsequence (D : Domain)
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
    ∃U V : Plane→ℝ,∃j : ℕ→ℕ,StrictMono j ∧ ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
      (∀x,-Laplacian.laplacian U x=Real.exp (V x)) ∧
      (∀x,-Laplacian.laplacian V x=Real.exp (U x)) ∧
      Integrable (fun x=>Real.exp (U x)) ∧ Integrable (fun x=>Real.exp (V x)) ∧
      V 0=0 ∧ (∀x,V x≤0) ∧
      (∀T : ℝ,TendstoUniformlyOn (fun n=>u (j n)) U atTop (closedBall 0 T) ∧
        TendstoUniformlyOn (fun n=>v (j n)) V atTop (closedBall 0 T) ∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (u (j n))) (fderiv ℝ U) atTop (closedBall 0 T) ∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (v (j n))) (fderiv ℝ V) atTop (closedBall 0 T)) ∧
      ∀T > 0,
        TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ 2 (u (j n))) (iteratedFDeriv ℝ 2 U) atTop (closedBall 0 T) ∧
        TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ 2 (v (j n))) (iteratedFDeriv ℝ 2 V) atTop (closedBall 0 T) := by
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
  obtain ⟨U,V,j,hj,hUC,hVC,hpu,hpv,hiU,hiV,hV0,hVmax,hlim⟩ :=
    actual_v_peak_finite_mass_subsequence D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball hsep ξ hξ hmax
  have hlim' : ∀T : ℝ,TendstoUniformlyOn (fun n=>u (j n)) U atTop (closedBall 0 T) ∧
      TendstoUniformlyOn (fun n=>v (j n)) V atTop (closedBall 0 T) ∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (u (j n))) (fderiv ℝ U) atTop (closedBall 0 T) ∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (v (j n))) (fderiv ℝ V) atTop (closedBall 0 T) := hlim
  have h2 := semilinear_second_jets_locally_uniform (p∘j) (q∘j)
    (hpt.comp hj.tendsto_atTop) (hqt.comp hj.tendsto_atTop) (u∘j) (v∘j) hUC hVC hpu hpv
    (fun T=>(hlim' T).1) (fun T=>(hlim' T).2.1)
    (fun T=>(hlim' T).2.2.1) (fun T=>(hlim' T).2.2.2) (by
      intro T hT
      obtain ⟨_M,_hM,hm⟩ := hb T hT
      filter_upwards [hj.tendsto_atTop.eventually hm] with n hn
      exact ⟨hn.1,hn.2.1,hn.2.2.2.2.1⟩)
  exact ⟨U,V,j,hj,hUC,hVC,hpu,hpv,hiU,hiV,hV0,hVmax,hlim',h2⟩

end PlanarArxiv.Multicore
