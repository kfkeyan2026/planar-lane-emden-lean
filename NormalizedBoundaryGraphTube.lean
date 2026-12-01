import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace PlanarPDE.NormalizedBoundary

def verticalGraphBand (f : ℝ → ℝ) (a b h : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc a b ∧ |z.2 - f z.1| < h}

def graphTube (f : ℝ → ℝ) (a b t : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ x ∈ Icc a b, dist z (x, f x) < t}

theorem vertical_graph_band_volume {f : ℝ → ℝ} (hf : Continuous f)
    {a b h : ℝ} (hab : a ≤ b) (hh : 0 ≤ h) :
    volume (verticalGraphBand f a b h) = ENNReal.ofReal (2 * h * (b - a)) := by
  have hset :
      verticalGraphBand f a b h =
        regionBetween (fun x => f x - h) (fun x => f x + h) (Icc a b) := by
    ext z
    change
      (z.1 ∈ Icc a b ∧ |z.2 - f z.1| < h) ↔
        (z.1 ∈ Icc a b ∧ f z.1 - h < z.2 ∧ z.2 < f z.1 + h)
    rw [abs_lt]
    constructor
    · rintro ⟨hz, hlo, hhi⟩
      exact ⟨hz, by linarith, by linarith⟩
    · rintro ⟨hz, hlo, hhi⟩
      exact ⟨hz, by linarith, by linarith⟩
  have hlo : IntegrableOn (fun x => f x - h) (Icc a b) volume :=
    (hf.sub continuous_const).integrableOn_Icc
  have hhi : IntegrableOn (fun x => f x + h) (Icc a b) volume :=
    (hf.add continuous_const).integrableOn_Icc
  have horder : ∀ x ∈ Icc a b, f x - h ≤ f x + h := by
    intro x _
    linarith
  have hfun :
      ((fun x : ℝ => f x + h) - (fun x : ℝ => f x - h)) =
        (fun _ : ℝ => 2 * h) := by
    funext x
    dsimp
    ring
  rw [hset]
  change
    (volume.prod volume)
        (regionBetween (fun x => f x - h) (fun x => f x + h) (Icc a b)) =
      ENNReal.ofReal (2 * h * (b - a))
  rw [volume_regionBetween_eq_integral hlo hhi measurableSet_Icc horder, hfun,
    setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul]
  congr 1
  ring

theorem lipschitz_graph_tube_volume {f : ℝ → ℝ} {L : NNReal}
    (hf : LipschitzWith L f) {a b t : ℝ} (hab : a ≤ b)
    (ht : 0 < t) (ht1 : t ≤ 1) :
    volume (graphTube f a b t) ≤
      ENNReal.ofReal ((2 * ((L : ℝ) + 1) * (b - a + 2)) * t) := by
  have hsub :
      graphTube f a b t ⊆
        verticalGraphBand f (a - 1) (b + 1) (((L : ℝ) + 1) * t) := by
    intro z hz
    rcases hz with ⟨x, hx, hdist⟩
    have hcoords :
        dist z.1 x < t ∧ dist z.2 (f x) < t := by
      simpa only [Prod.dist_eq, max_lt_iff] using hdist
    have hfirst : |z.1 - x| < t := by
      simpa only [Real.dist_eq] using hcoords.1
    have hfirstBounds := abs_lt.mp hfirst
    have hxz : dist x z.1 ≤ t := by
      rw [dist_comm]
      exact hcoords.1.le
    have hgraph : dist (f x) (f z.1) ≤ (L : ℝ) * t :=
      hf.dist_le_mul_of_le hxz
    have hvertical : |z.2 - f z.1| < ((L : ℝ) + 1) * t := by
      calc
        |z.2 - f z.1| = dist z.2 (f z.1) := (Real.dist_eq _ _).symm
        _ ≤ dist z.2 (f x) + dist (f x) (f z.1) :=
          dist_triangle _ _ _
        _ < t + (L : ℝ) * t :=
          add_lt_add_of_lt_of_le hcoords.2 hgraph
        _ = ((L : ℝ) + 1) * t := by ring
    change z.1 ∈ Icc (a - 1) (b + 1) ∧
      |z.2 - f z.1| < ((L : ℝ) + 1) * t
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hvertical⟩
  have hab' : a - 1 ≤ b + 1 := by linarith
  have hheight : 0 ≤ ((L : ℝ) + 1) * t :=
    mul_nonneg (by positivity) ht.le
  calc
    volume (graphTube f a b t) ≤
        volume (verticalGraphBand f (a - 1) (b + 1) (((L : ℝ) + 1) * t)) :=
      measure_mono hsub
    _ = ENNReal.ofReal
        (2 * (((L : ℝ) + 1) * t) * ((b + 1) - (a - 1))) :=
      vertical_graph_band_volume hf.continuous hab' hheight
    _ = ENNReal.ofReal ((2 * ((L : ℝ) + 1) * (b - a + 2)) * t) := by
      congr 1
      ring

theorem lipschitz_graph_tube_real_volume {f : ℝ → ℝ} {L : NNReal}
    (hf : LipschitzWith L f) {a b t : ℝ} (hab : a ≤ b)
    (ht : 0 < t) (ht1 : t ≤ 1) :
    volume.real (graphTube f a b t) ≤
      (2 * ((L : ℝ) + 1) * (b - a + 2)) * t := by
  have hwidth : 0 ≤ b - a + 2 := by linarith
  have hnonneg : 0 ≤ (2 * ((L : ℝ) + 1) * (b - a + 2)) * t :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hwidth) ht.le
  change (volume (graphTube f a b t)).toReal ≤
    (2 * ((L : ℝ) + 1) * (b - a + 2)) * t
  calc
    (volume (graphTube f a b t)).toReal ≤
        (ENNReal.ofReal ((2 * ((L : ℝ) + 1) * (b - a + 2)) * t)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (lipschitz_graph_tube_volume hf hab ht ht1)
    _ = (2 * ((L : ℝ) + 1) * (b - a + 2)) * t :=
      ENNReal.toReal_ofReal hnonneg

end PlanarPDE.NormalizedBoundary
