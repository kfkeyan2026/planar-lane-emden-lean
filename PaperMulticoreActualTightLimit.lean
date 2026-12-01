import PaperMulticoreTightData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary PlanarArxiv.Concentration RadialPower.LocalDefects
local notation "Plane" => PlanarPDE.Plane

/-- The actual peak sequence has a tight common blow-up subsequence.
All normalization, boundary averages and source tightness are derived
from the original atomic energy data. -/
theorem actual_v_peak_tight_limit (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁) (A : EnergyAtoms D p q hp hq Z)
    {a : closure D.region} (ha : a∈A.points) {R : ℝ} (hR : 0<R)
    (hball : closedBall (a : Plane) (2*R)⊆D.region)
    (hsep : ∀b∈A.points,b≠a→R<dist b a)
    (ξ : ℕ→Plane) (hξ : ∀n,ξ n∈closedBall (a : Plane) R)
    (hmax : ∀n,IsMaxOn (Z n).v (closedBall (a : Plane) R) (ξ n)) :
    Nonempty (TightPeakLimit D hg p q hp hq Z A ξ k₀ k₁ R) := by
  have hball₀ : closedBall (a:Plane) R⊆D.region :=
    (closedBall_subset_closedBall (by linarith)).trans hball
  obtain ⟨J₀⟩ := actual_v_peak_joint_limit D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball₀ hsep ξ hξ hmax
  have hloc := (actual_v_peak_locations D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball₀ hsep ξ hξ hmax).1
  have hscale := actual_v_peak_scale D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball₀ hsep ξ hξ hmax
  change Tendsto (peakScale Z ξ) atTop (𝓝 0) ∧ ∀n,0<peakA Z ξ n ∧ 0<peakScale Z ξ n ∧
    (peakScale Z ξ n)^2*q n*(peakB Z ξ n)^(p n)/peakA Z ξ n=1 ∧
    (peakScale Z ξ n)^2*p n*(peakA Z ξ n)^(q n)/peakB Z ξ n=1 at hscale
  have hBp n : 0<peakB Z ξ n := (Z n).positive_v _ (hball₀ (hξ n))
  obtain ⟨C,hC,hcomp⟩ := actual_v_peak_normalized_comparison D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball₀ hsep ξ hξ hmax
  change ∀ᶠn in atTop,(∀x∈closedBall (a:Plane) R,
    q n*((Z n).u x/peakA Z ξ n-1)≤C ∧ p n*((Z n).v x/peakB Z ξ n-1)≤0) ∧
    |q n*((Z n).u (ξ n)/peakA Z ξ n-1)|≤C at hcomp
  have hinner := center_ball_eventually_inside hloc hR
  have houter := center_ball_eventually_inside hloc (show 0<2*R by positivity)
  have hall : ∀ᶠ n in atTop,
      closedBall (ξ n) R⊆D.region ∧
      (∀x∈ball (ξ n) (R/2), (Z n).u x/peakA Z ξ n≤1+C/q n ∧
        (Z n).v x/peakB Z ξ n≤1) ∧ C/q n≤1 := by
    filter_upwards [hcomp,hinner,houter,hqt.eventually_ge_atTop C] with n hn hi ho hqC
    refine ⟨?_,?_,(div_le_one (hq n)).mpr hqC⟩
    · have ho' : closedBall (ξ n) R⊆closedBall (a:Plane) (2*R) := by simpa using ho
      exact ho'.trans hball
    · intro x hx
      have hh := hn.1 x (hi (mem_closedBall.mpr (mem_ball.mp hx).le))
      constructor
      · have hu : (Z n).u x/peakA Z ξ n-1≤C/q n :=
          (le_div_iff₀ (hq n)).mpr (by simpa only [mul_comm] using hh.1)
        linarith
      · nlinarith [hp n,hh.2]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (J₀.strictMono.tendsto_atTop.eventually hall)
  let J := J₀.subsequence (fun n=>n+N) (strictMono_id.add_const N)
  have hallJ n : closedBall (ξ (J.j n)) R⊆D.region ∧
      (∀x∈ball (ξ (J.j n)) (R/2), (Z (J.j n)).u x/peakA Z ξ (J.j n)≤1+C/q (J.j n) ∧
        (Z (J.j n)).v x/peakB Z ξ (J.j n)≤1) ∧ C/q (J.j n)≤1 := hN (n+N) (Nat.le_add_left N n)
  have hdom n : closedBall (ξ (J.j n)) (2*(R/2))⊆D.region := by
    rw [show 2*(R/2)=R by ring]
    exact (hallJ n).1
  let s := J.toLocalSequence hpt hqt (half_pos hR) hBp hscale.2 hscale.1 hdom
  let A' : EnergyAtoms D s.p s.q s.p_pos s.q_pos s.solution := A.subsequence J.j J.strictMono
  have hsball : closedBall (a:Plane) (2*s.ρ)⊆D.region := by
    change closedBall (a:Plane) (2*(R/2))⊆D.region
    rw [show 2*(R/2)=R by ring]
    exact hball₀
  have hssep : ∀b∈J.energy.points,b≠a→2*s.ρ<dist b a := by
    intro b hb hba
    have hh := hsep b (J.points_eq ▸ hb) hba
    change 2*(R/2)<dist b a
    linarith
  have hsa : a∈J.energy.points := J.points_eq.symm ▸ ha
  have hsξ : Tendsto s.ξ atTop (𝓝 (a:Plane)) := hloc.comp J.strictMono.tendsto_atTop
  have hEV : Tendsto (fun n=>Real.toNNReal (P (s.p n) (s.q n)) •
      domainPowerClosureFinite D (s.solution n).v (s.solution n).continuous_v (s.p n+1) (by linarith [s.p_pos n]))
      atTop (𝓝 J.energy.measureV) := by
    rw [J.measureV_eq]
    exact A'.limitV
  have hEU : Tendsto (fun n=>Real.toNNReal (P (s.p n) (s.q n)) •
      domainPowerClosureFinite D (s.solution n).u (s.solution n).continuous_u (s.q n+1) (by linarith [s.q_pos n]))
      atTop (𝓝 J.energy.measureU) := by
    rw [J.measureU_eq]
    exact A'.limitU
  have hupper : ∀ᶠn in atTop,∀x∈ball (s.ξ n) s.ρ,
      (s.solution n).u x/s.A n≤1+C/s.q n ∧ (s.solution n).v x/s.B n≤1+C/s.q n := by
    apply Eventually.of_forall
    intro n x hx
    have hh := (hallJ n).2.1 x hx
    refine ⟨hh.1,hh.2.trans ?_⟩
    have hh0 : 0≤C/s.q n := div_nonneg hC.le (s.q_pos n).le
    linarith
  have ht := (source_robin_gives_actual_tightness s hg J.energy J.sourceV J.sourceU J.source
    hEV hEU hsa hsξ hsball hssep J.ratio_pos J.amplitudeU_pos J.amplitudeV_pos
    J.ratio_tendsto J.amplitudeU_tendsto J.amplitudeV_tendsto
    (fun n=>C/s.q n) (s.q_tendsto.const_div_atTop C) hupper J.smoothU J.smoothV
    J.equationU J.equationV J.integrableU J.integrableV J.originV J.maximumV
    (fun T=>(J.firstJets T).1) (fun T=>(J.firstJets T).2.1)).1
  have hsepA : ∀b∈A'.points,b≠a→2*s.ρ<dist b a := by
    intro b hb hba
    have hh := hsep b hb hba
    change 2*(R/2)<dist b a
    linarith
  have hboundary := A'.actual_boundary_averages_vanish s (show a∈A'.points from ha)
    hsξ hsball hsepA hk₀ (fun n=>(hratio (J.j n)).1)
    J.amplitudeU_pos J.amplitudeV_pos J.amplitudeU_tendsto J.amplitudeV_tendsto
  have hu2 x : Tendsto (fun n=>iteratedFDeriv ℝ 2 (s.U n) x) atTop (𝓝 (iteratedFDeriv ℝ 2 J.U x)) :=
    (J.secondJets (‖x‖+1) (by positivity)).1.tendsto_at (by simp only [mem_closedBall,dist_zero_right]; linarith)
  have hv2 x : Tendsto (fun n=>iteratedFDeriv ℝ 2 (s.V n) x) atTop (𝓝 (iteratedFDeriv ℝ 2 J.V x)) :=
    (J.secondJets (‖x‖+1) (by positivity)).2.tendsto_at (by simp only [mem_closedBall,dist_zero_right]; linarith)
  obtain ⟨κ,hnecessary⟩ := s.actual_necessary_mass_amplitude_limits J.smoothU J.smoothV
    (fun T=>(J.firstJets T).1) (fun T=>(J.firstJets T).2.1) hu2 hv2
    (s.extended_tightness_of_ordinary ht) hboundary.1 hboundary.2
  have hκ : κ=J.κ := tendsto_nhds_unique hnecessary.ratio J.ratio_tendsto
  subst κ
  refine ⟨{ J with
    localSequence := s
    p_eq := rfl
    q_eq := rfl
    solutionU_eq := fun _=>rfl
    solutionV_eq := fun _=>rfl
    center_eq := rfl
    scale_eq := rfl
    amplitudeU_eq := rfl
    amplitudeV_eq := rfl
    radius_eq := rfl
    normalizedU_eq := rfl
    normalizedV_eq := rfl
    localEnergyV := hEV
    localEnergyU := hEU
    tightness := ht
    necessary := hnecessary
    relativeHeight := ?_ }⟩
  intro n x hx
  have hh := (hallJ n).2.1 x hx
  have hh' := (hallJ n).2.2
  change (Z (J.j n)).u x/peakA Z ξ (J.j n)+(Z (J.j n)).v x/peakB Z ξ (J.j n)≤3
  linarith

end PlanarArxiv.Multicore
