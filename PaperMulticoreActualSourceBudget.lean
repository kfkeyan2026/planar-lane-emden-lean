import PaperMulticoreLocalBounds
import PaperMulticoreSourceBallMass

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

/-- A common mass budget on every fixed rescaled disk, derived from the
actual original source integrals. No tightness is assumed. -/
theorem actual_normalized_source_ball_budget (D : Domain)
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
    ∃M>0,∀T>0,∀ᶠn in atTop,
      (∫y in closedBall (0:Plane) T,RadialPower.powerSource (p n) (v n y))≤M ∧
      (∫y in closedBall (0:Plane) T,RadialPower.powerSource (q n) (u n y))≤M := by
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
  have hdiv := actual_v_peak_density_diverges D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball hsep ξ hξ hmax
  have hfloor := peak_lower_of_density_divergence hp hpt (fun n=>(hBp n).le) hdiv
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1:ℝ)/2<1)
  obtain ⟨Cb,hCb,hbudget⟩ := energy_limit_source_budget D p q hp hq hpt hqt Z hk₀
    (fun n=>(hratio n).1) A.limitV
  let K := max 1 k₁
  let a₀ := min 1 k₀*((1:ℝ)/2)^(max 1 k₀⁻¹)
  have hK : 0<K := zero_lt_one.trans_le (le_max_left _ _)
  have ha₀ : 0<a₀ := by dsimp [a₀]; positivity
  let M := K*Cb/a₀+2*Cb
  have hM : 0<M := by dsimp [M]; positivity
  refine ⟨M,hM,?_⟩
  intro T hT
  have hcenters := center_ball_eventually_inside hloc hR
  have hsmall := hscale.1.eventually (gt_mem_nhds (show (0:ℝ)<R/(2*T) by positivity))
  filter_upwards [hfloor,hbudget,hcenters,hsmall] with n hf hb hc hs
  have hpn := hp n
  have hqn := hq n
  have hAn := (hscale.2 n).1
  have hdn := (hscale.2 n).2.1
  have hrad : δ n*T≤R/2 := by
    have hh := (lt_div_iff₀ (by positivity : 0<2*T)).mp hs
    nlinarith
  have hBD : closedBall (ξ n) (δ n*T)⊆D.region :=
    (closedBall_subset_closedBall hrad).trans (hc.trans hball)
  have hAmin : a₀≤amp n := normalization_amplitude_lower hpn hqn hf.le hk₀ (hratio n)
  have hu := normalized_source_ball_bound (Z n).continuous_v (Z n).positive_v
    hpn hqn hdn hAn (hBp n) hT (hscale.2 n).2.2.1 hBD hb.1
  have hv := normalized_source_ball_bound (Z n).continuous_u (Z n).positive_u
    hqn hpn hdn (hBp n) hAn hT (hscale.2 n).2.2.2 hBD hb.2
  have hUb : (q n/amp n)*(Cb/p n)≤K*Cb/a₀ := by
    calc
      _ = (q n/p n)*Cb/amp n := by ring
      _ ≤ K*Cb/amp n := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((hratio n).2.trans (le_max_right _ _)) hCb.le) hAn.le
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hK.le hCb.le) ha₀ hAmin
  have hVb : (p n/B n)*(Cb/p n)≤2*Cb := by
    have he : (p n/B n)*(Cb/p n)=Cb/B n := by field_simp
    rw [he]
    apply (div_le_iff₀ (hBp n)).mpr
    nlinarith
  exact ⟨(hu.trans hUb).trans (by dsimp [M]; linarith),
    (hv.trans hVb).trans (by
      dsimp [M]
      exact le_add_of_nonneg_left (by positivity))⟩

end PlanarArxiv.Multicore
