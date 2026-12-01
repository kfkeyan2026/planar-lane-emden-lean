import PaperMulticoreActualTightLimit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.Concentration RadialPower.LocalDefects
local notation "Plane" => PlanarPDE.Plane

def peakScalarErrors {D : Domain} {p q : ℕ→ℝ} (Z : ∀n,Solution D (p n) (q n))
    (ξ : ℕ→Plane) (n : ℕ) : ℝ×ℝ×ℝ :=
  (peakA Z ξ n-Real.exp (1/(1+q n/p n)),
   peakB Z ξ n-Real.exp ((q n/p n)/(1+q n/p n)),
   Real.log (1/peakScale Z ξ n)/p n-(q n/p n)/(2*(1+q n/p n)))

theorem TightPeakLimit.scalar_errors {D : Domain}
    {hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q : ℕ→ℝ} {hp : ∀n,0<p n} {hq : ∀n,0<q n}
    {Z : ∀n,Solution D (p n) (q n)} {A : EnergyAtoms D p q hp hq Z}
    {ξ : ℕ→Plane} {k₀ k₁ R : ℝ}
    (T : TightPeakLimit D hg p q hp hq Z A ξ k₀ k₁ R) :
    Tendsto (fun n=>peakScalarErrors Z ξ (T.j n)) atTop (𝓝 (0,0,0)) := by
  have h1 : 1+T.κ≠0 := ne_of_gt (by linarith [T.ratio_pos])
  have h2 : 2*(1+T.κ)≠0 := mul_ne_zero (by norm_num) h1
  have heA := Real.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=(1:ℝ))).div (tendsto_const_nhds.add T.ratio_tendsto) h1)
  have heB := Real.continuous_exp.continuousAt.tendsto.comp
    (T.ratio_tendsto.div (tendsto_const_nhds.add T.ratio_tendsto) h1)
  have heL := T.ratio_tendsto.div ((tendsto_const_nhds.add T.ratio_tendsto).const_mul 2) h2
  have hA := T.necessary.amplitude_u
  have hB := T.necessary.amplitude_v
  have hL := T.necessary.scale
  rw [T.amplitudeU_eq] at hA
  rw [T.amplitudeV_eq] at hB
  simp only [PositiveLocalSequence.logScale,T.scale_eq,T.p_eq,Function.comp_apply] at hL
  have hh := (hA.sub heA).prodMk ((hB.sub heB).prodMk (hL.sub heL))
  simpa only [sub_self,peakScalarErrors,Function.comp_apply,Pi.div_apply,nhds_prod_eq] using hh

/-- All three scalar asymptotics hold along the original sequence, with
the actual varying ratio q_n/p_n; no ratio limit is assumed. -/
theorem actual_v_peak_full_scalar_limits (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁) (A : EnergyAtoms D p q hp hq Z)
    {a : closure D.region} (ha : a∈A.points) {R : ℝ} (hR : 0<R)
    (hball : closedBall (a:Plane) (2*R)⊆D.region)
    (hsep : ∀b∈A.points,b≠a→R<dist b a)
    (ξ : ℕ→Plane) (hξ : ∀n,ξ n∈closedBall (a:Plane) R)
    (hmax : ∀n,IsMaxOn (Z n).v (closedBall (a:Plane) R) (ξ n)) :
    Tendsto (peakScalarErrors Z ξ) atTop (𝓝 (0,0,0)) := by
  apply tendsto_of_strictMono_further
  intro j hj
  let A' := A.subsequence j hj
  obtain ⟨T⟩ := actual_v_peak_tight_limit D hg hconn (p∘j) (q∘j)
    (fun n=>hp (j n)) (fun n=>hq (j n)) (hpt.comp hj.tendsto_atTop) (hqt.comp hj.tendsto_atTop)
    (fun n=>Z (j n)) hk₀ (fun n=>hratio (j n)) A' (show a∈A'.points from ha) hR hball
    (show ∀b∈A'.points,b≠a→R<dist b a from hsep) (ξ∘j) (fun n=>hξ (j n)) (fun n=>hmax (j n))
  exact ⟨T.j,T.strictMono,T.scalar_errors⟩

end PlanarArxiv.Multicore
