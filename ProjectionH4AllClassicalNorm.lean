import ProjectionHalfPlaneH2Morrey
import ProjectionClassicalSameJet

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff

namespace RadialPower.ProjectionBoundaryRegularity

open ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- This proof extends frozen Archon ProjectionH4ClassicalHolder (SHA
3e74d251550341a974ad04a730603647789bf408c24bd8a7b87970d12428c59f)
with actual first-derivative and value Holder bounds. Author of the extension:
disk_radial_family. Conditional real H4 bridge: true weak derivatives yield a classical C2
representative with uniform Hölder estimates for its actual within-Hessian.
This does not assert the original PDE statement or a boundary trace condition. -/
theorem halfPlane_compactH4_all_classical_norms_uniform
    {q : ℝ} (hq : 2 < q)
    {K : Set E} (hK : IsCompact K)
    {c : E} (hc : 0 ≤ c 1)
    {r : ℝ} (hr : 0 < r) :
    ∃ CH CS : ℝ, 0 ≤ CH ∧ 0 ≤ CS ∧
      ∀ {f : E → ℝ}
        (w : DeGiorgi.MemW1pWitness 2 f UpperHalfPlane)
        (wd : ∀ i : Fin 2,
          DeGiorgi.MemW1pWitness 2
            (fun x => w.weakGrad x i) UpperHalfPlane)
        (wdd : ∀ i j : Fin 2,
          DeGiorgi.MemW1pWitness 2
            (fun x => (wd i).weakGrad x j) UpperHalfPlane)
        (wddd : ∀ i j k : Fin 2,
          DeGiorgi.MemW1pWitness 2
            (fun x => (wdd i j).weakGrad x k) UpperHalfPlane),
        f =ᵐ[volume.restrict UpperHalfPlane] K.indicator f →
        ∃ v : E → ℝ,
          Continuous v ∧
          (v =ᵐ[volume.restrict (ball c r ∩ UpperHalfPlane)] f) ∧
          ContDiffOn ℝ 2 v (closedBall c r ∩ {x : E | 0 ≤ x 1}) ∧
          (∀ i : Fin 2,
            ∀ x ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
            ∀ y ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
              |fderivWithin ℝ v (closedBall c r ∩ {x : E | 0 ≤ x 1}) x (EuclideanSpace.single i 1) -
                fderivWithin ℝ v (closedBall c r ∩ {x : E | 0 ≤ x 1}) y (EuclideanSpace.single i 1)| ≤
                CH * dist x y ^ (1 - 2/q) * w22Size (wd i) (wdd i)) ∧
          (∀ i : Fin 2,∀ x ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
              |fderivWithin ℝ v (closedBall c r ∩ {x : E | 0 ≤ x 1}) x (EuclideanSpace.single i 1)| ≤
                CS * w22Size (wd i) (wdd i)) ∧
          (∀ x ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
            ∀ y ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
              |v x-v y| ≤ CH * dist x y ^ (1-2/q) * w22Size w wd) ∧
          (∀ i j : Fin 2,
            ∀ x ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
            ∀ y ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
              |iteratedFDerivWithin ℝ 2 v
                  (closedBall c r ∩ {x : E | 0 ≤ x 1}) x
                  ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] -
                iteratedFDerivWithin ℝ 2 v
                  (closedBall c r ∩ {x : E | 0 ≤ x 1}) y
                  ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
                CH * dist x y ^ (1 - 2 / q) *
                  w22Size (wdd j i) (wddd j i)) ∧
          (∀ i j : Fin 2,
            ∀ x ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
              |iteratedFDerivWithin ℝ 2 v
                  (closedBall c r ∩ {x : E | 0 ≤ x 1}) x
                  ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
                CS * w22Size (wdd j i) (wddd j i)) ∧
          (∀ x ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
            |v x| ≤ CS * w22Size w wd) := by
  classical
  have hT : IsOpen UpperHalfPlane :=
    isOpen_lt continuous_const (by fun_prop)
  have hR : 0 < 8 * r := by linarith
  obtain ⟨CH, CS, hCH, hCS, hrep⟩ :=
    halfPlane_compactH2_morrey_uniform hq hK (c := c) hR
  have hscale : 8 * r / 4 = 2 * r := by ring
  rw [hscale] at hrep
  refine ⟨CH, CS, hCH, hCS, ?_⟩
  intro f w wd wdd wddd hs

  have hs₁ (i : Fin 2) :
      (fun x => w.weakGrad x i) =ᵐ[volume.restrict UpperHalfPlane]
        K.indicator (fun x => w.weakGrad x i) :=
    ae_compact_weakGrad hT hK w hs i
  have hs₂ (i j : Fin 2) :
      (fun x => (wd i).weakGrad x j) =ᵐ[volume.restrict UpperHalfPlane]
        K.indicator (fun x => (wd i).weakGrad x j) :=
    ae_compact_weakGrad hT hK (wd i) (hs₁ i) j

  obtain ⟨v, hv, hva, hvhold, hvsup⟩ := hrep w wd hs
  choose g hg hga hghold hgsup using
    (fun i : Fin 2 => hrep (wd i) (wdd i) (hs₁ i))
  choose h hh hha hhhold hhsup using
    (fun i j : Fin 2 => hrep (wdd i j) (wddd i j) (hs₂ i j))

  let G : E → E := fun x =>
    WithLp.toLp 2 (fun i : Fin 2 => g i x)
  let H : Fin 2 → E → E := fun i x =>
    WithLp.toLp 2 (fun j : Fin 2 => h i j x)

  have hG : Continuous G :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (continuous_pi fun i => hg i)
  have hH (i : Fin 2) : Continuous (H i) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (continuous_pi fun j => hh i j)

  let Ω : Set E := ball c r ∩ UpperHalfPlane
  have hΩ : IsOpen Ω := isOpen_ball.inter hT
  have hsub : Ω ⊆ UpperHalfPlane := fun _ hx => hx.2
  have hlarge : Ω ⊆ ball c (2 * r) ∩ UpperHalfPlane := by
    intro x hx
    refine ⟨?_, hx.2⟩
    exact (ball_subset_ball (by linarith : r ≤ 2 * r)) hx.1

  let wr : DeGiorgi.MemW1pWitness 2 f Ω :=
    DeGiorgi.MemW1pWitness.restrict hΩ hsub w
  let wdr : ∀ i : Fin 2,
      DeGiorgi.MemW1pWitness 2 (fun x => wr.weakGrad x i) Ω :=
    fun i => DeGiorgi.MemW1pWitness.restrict hΩ hsub (wd i)

  have hva' : v =ᵐ[volume.restrict Ω] f :=
    ae_restrict_of_ae_restrict_of_subset hlarge hva
  have hga' (i : Fin 2) :
      g i =ᵐ[volume.restrict Ω] (fun x => w.weakGrad x i) :=
    ae_restrict_of_ae_restrict_of_subset hlarge (hga i)
  have hha' (i j : Fin 2) :
      h i j =ᵐ[volume.restrict Ω] (fun x => (wd i).weakGrad x j) :=
    ae_restrict_of_ae_restrict_of_subset hlarge (hha i j)

  have hGw : wr.weakGrad =ᵐ[volume.restrict Ω] G := by
    have hall :
        ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 2,
          g i x = w.weakGrad x i :=
      ae_all_iff.mpr hga'
    filter_upwards [hall] with x hx
    ext i
    change w.weakGrad x i = g i x
    exact (hx i).symm

  have hHw (i : Fin 2) :
      (wdr i).weakGrad =ᵐ[volume.restrict Ω] H i := by
    have hall :
        ∀ᵐ x ∂volume.restrict Ω, ∀ j : Fin 2,
          h i j x = (wd i).weakGrad x j :=
      ae_all_iff.mpr (hha' i)
    filter_upwards [hall] with x hx
    ext j
    change (wd i).weakGrad x j = h i j x
    exact (hx j).symm

  have hjet :=
    closedHalfBall_same_jet_of_sobolev_representatives
      hc hr wr wdr hv hG hH hva'.symm hGw hHw

  have hclosed :
      ∀ x ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
        x ∈ ball c (2 * r) := by
    intro x hx
    rw [mem_ball]
    have hx' : dist x c ≤ r := mem_closedBall.mp hx.1
    linarith

  refine ⟨v, hv, hva', hjet.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x hx y hy
    rw [(hjet.2 x hx).1,(hjet.2 y hy).1]
    simpa [G,innerSL_apply_apply,EuclideanSpace.inner_single_right] using
      hghold i x (hclosed x hx) y (hclosed y hy)
  · intro i x hx
    rw [(hjet.2 x hx).1]
    simpa [G,innerSL_apply_apply,EuclideanSpace.inner_single_right] using
      hgsup i x (hclosed x hx)
  · intro x hx y hy
    simpa only [Real.norm_eq_abs] using hvhold x (hclosed x hx) y (hclosed y hy)
  · intro i j x hx y hy
    rw [(hjet.2 x hx).2.2 i j, (hjet.2 y hy).2.2 i j]
    change |h j i x - h j i y| ≤
      CH * dist x y ^ (1 - 2 / q) * w22Size (wdd j i) (wddd j i)
    simpa only [Real.norm_eq_abs] using
      hhhold j i x (hclosed x hx) y (hclosed y hy)
  · intro i j x hx
    rw [(hjet.2 x hx).2.2 i j]
    change |h j i x| ≤ CS * w22Size (wdd j i) (wddd j i)
    simpa only [Real.norm_eq_abs] using hhsup j i x (hclosed x hx)
  · intro x hx
    simpa only [Real.norm_eq_abs] using hvsup x (hclosed x hx)

end RadialPower.ProjectionBoundaryRegularity
