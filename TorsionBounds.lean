import PlanarPDE
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter InnerProductSpace DifferentialGeometry.Analysis
open scoped Topology

namespace PlanarPDE

/-- A classical torsion solution. Positivity and all comparison bounds
are proved below; they are not structure fields. -/
structure Torsion (D : Domain) where
  τ : Plane → ℝ
  continuous : ContinuousOn τ (closure D.region)
  smooth : ∀ x ∈ D.region, ContDiffAt ℝ 2 τ x
  boundary : ∀ x ∈ frontier D.region, τ x = 0
  equation : ∀ x ∈ D.region, -Laplacian.laplacian τ x = 1

/-- Actual Dirichlet comparison against torsion, proved by the weak
maximum principle for the genuine Euclidean Laplacian. -/
theorem torsion_comparison {D : Domain} (t : Torsion D)
    {a : Plane → ℝ} {C : ℝ}
    (hc : ContinuousOn a (closure D.region))
    (hs : ∀ x ∈ D.region, ContDiffAt ℝ 2 a x)
    (hb : ∀ x ∈ frontier D.region, a x = 0)
    (hsource : ∀ x ∈ D.region, -Laplacian.laplacian a x ≤ C) :
    ∀ x ∈ closure D.region, a x ≤ C * t.τ x := by
  have hh := le_of_laplacian_nonneg_of_le_frontier
    (f := fun x => a x - C * t.τ x) (s := D.region) (C := 0)
    D.compact (hc.sub (continuousOn_const.mul t.continuous)).upperSemicontinuousOn
    (by
      intro x hx
      have hx' : x ∈ D.region := by simpa only [D.isOpen.interior_eq] using hx
      exact (hs x hx').sub (contDiffAt_const.mul (t.smooth x hx')))
    (by
      intro x hx
      have hx' : x ∈ D.region := by simpa only [D.isOpen.interior_eq] using hx
      change 0 ≤ Laplacian.laplacian (a - fun y => C * t.τ y) x
      rw [(hs x hx').laplacian_sub (contDiffAt_const.mul (t.smooth x hx'))]
      have hscale : Laplacian.laplacian (fun y => C * t.τ y) x =
          C * Laplacian.laplacian t.τ x := laplacian_smul C (t.smooth x hx')
      rw [hscale]
      have ht := t.equation x hx'
      have ha := hsource x hx'
      have ht' : Laplacian.laplacian t.τ x = -1 := by linarith
      rw [ht']
      linarith)
    (by intro x hx; simp [hb x hx, t.boundary x hx])
  intro x hx
  exact sub_nonpos.mp (hh x hx)

theorem Solution.le_torsion_u {D : Domain} {p q : ℝ} (s : Solution D p q)
    (t : Torsion D) (hp : 0 ≤ p) :
    ∀ x ∈ closure D.region, s.u x ≤ (peak D s.v) ^ p * t.τ x := by
  apply torsion_comparison t s.continuous_u s.smooth_u s.boundary_u
  intro x hx
  rw [s.equation_u x hx]
  exact Real.rpow_le_rpow (s.positive_v x hx).le
    (le_peak D s.continuous_v (subset_closure hx)) hp

theorem Solution.le_torsion_v {D : Domain} {p q : ℝ} (s : Solution D p q)
    (t : Torsion D) (hq : 0 ≤ q) :
    ∀ x ∈ closure D.region, s.v x ≤ (peak D s.u) ^ q * t.τ x := by
  exact s.exchange.le_torsion_u t hq

theorem Solution.peak_le_torsion_u {D : Domain} {p q : ℝ} (s : Solution D p q)
    (t : Torsion D) (hp : 0 ≤ p) :
    peak D s.u ≤ peak D t.τ * (peak D s.v) ^ p := by
  obtain ⟨x,hx,heq,_⟩ := peak_attained D s.continuous_u
  rw [← heq]
  calc
    s.u x ≤ (peak D s.v) ^ p * t.τ x := s.le_torsion_u t hp x hx
    _ ≤ (peak D s.v) ^ p * peak D t.τ :=
      mul_le_mul_of_nonneg_left (le_peak D t.continuous hx)
        (Real.rpow_nonneg (peak_pos D s.continuous_v s.positive_v).le p)
    _ = _ := mul_comm _ _

theorem Solution.peak_le_torsion_v {D : Domain} {p q : ℝ} (s : Solution D p q)
    (t : Torsion D) (hq : 0 ≤ q) :
    peak D s.v ≤ peak D t.τ * (peak D s.u) ^ q := by
  exact s.exchange.peak_le_torsion_u t hq

/-- The torsion peak is strictly positive, derived from comparison with a
positive solution rather than stipulated as an additional assumption. -/
theorem Solution.torsion_peak_pos {D : Domain} {p q : ℝ} (s : Solution D p q)
    (t : Torsion D) (hp : 0 ≤ p) : 0 < peak D t.τ := by
  have hM : 0 < peak D s.u := peak_pos D s.continuous_u s.positive_u
  have hN : 0 < peak D s.v := peak_pos D s.continuous_v s.positive_v
  have hpow : 0 < (peak D s.v) ^ p := Real.rpow_pos_of_pos hN p
  have hcomp := s.peak_le_torsion_u t hp
  by_contra hn
  have hT : peak D t.τ ≤ 0 := le_of_not_gt hn
  have hprod := mul_nonpos_of_nonpos_of_nonneg hT hpow.le
  linarith

/-- The numerical lower bound follows from the two genuine peak estimates.
This is a real-power calculation, not a stipulated PDE comparison. -/
theorem torsion_lower_of_coupled_bounds
    {M N T p q : ℝ} (hM : 0 < M) (hN : 0 < N) (hT : 0 < T)
    (hp : 1 < p) (hq : 1 < q)
    (hMN : M ≤ T * N ^ p) (hNM : N ≤ T * M ^ q) :
    T ^ (-(p + 1) / (p * q - 1)) ≤ M := by
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hq0 : 0 < q := lt_trans (by norm_num) hq
  have hden : 0 < p * q - 1 := by
    have hh := mul_lt_mul_of_pos_left hq hp0
    nlinarith
  have hlogM : Real.log M ≤ Real.log T + p * Real.log N := by
    have h := Real.log_le_log hM hMN
    rw [Real.log_mul hT.ne' (Real.rpow_pos_of_pos hN p).ne', Real.log_rpow hN] at h
    exact h
  have hlogN : Real.log N ≤ Real.log T + q * Real.log M := by
    have h := Real.log_le_log hN hNM
    rw [Real.log_mul hT.ne' (Real.rpow_pos_of_pos hM q).ne', Real.log_rpow hM] at h
    exact h
  have hmult := mul_le_mul_of_nonneg_left hlogN hp0.le
  have hlinear : -(p + 1) * Real.log T ≤ Real.log M * (p * q - 1) := by
    nlinarith [hlogM, hmult]
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hT _) hM).mp
  rw [Real.log_rpow hT]
  calc
    (-(p + 1) / (p * q - 1)) * Real.log T =
        (-(p + 1) * Real.log T) / (p * q - 1) := by ring
    _ ≤ Real.log M := (div_le_iff₀ hden).mpr hlinear

/-- The torsion lower bounds in Lemma 5.1, derived directly from positive
classical solutions and the torsion equation with zero boundary values. -/
theorem Solution.torsion_peak_lower_bounds {D : Domain} {p q : ℝ}
    (s : Solution D p q) (t : Torsion D) (hp : 1 < p) (hq : 1 < q) :
    (peak D t.τ) ^ (-(p + 1) / (p * q - 1)) ≤ peak D s.u ∧
    (peak D t.τ) ^ (-(q + 1) / (p * q - 1)) ≤ peak D s.v := by
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp.le
  have hq0 : 0 ≤ q := le_trans (by norm_num) hq.le
  have hM := peak_pos D s.continuous_u s.positive_u
  have hN := peak_pos D s.continuous_v s.positive_v
  have hT := s.torsion_peak_pos t hp0
  have hMN := s.peak_le_torsion_u t hp0
  have hNM := s.peak_le_torsion_v t hq0
  constructor
  · exact torsion_lower_of_coupled_bounds hM hN hT hp hq hMN hNM
  · simpa only [mul_comm q p] using
      torsion_lower_of_coupled_bounds hN hM hT hq hp hNM hMN

end PlanarPDE

#print axioms PlanarPDE.torsion_comparison
#print axioms PlanarPDE.Solution.le_torsion_u
#print axioms PlanarPDE.Solution.le_torsion_v
#print axioms PlanarPDE.Solution.peak_le_torsion_u
#print axioms PlanarPDE.Solution.peak_le_torsion_v
#print axioms PlanarPDE.Solution.torsion_peak_pos

#print axioms PlanarPDE.torsion_lower_of_coupled_bounds
#print axioms PlanarPDE.Solution.torsion_peak_lower_bounds

