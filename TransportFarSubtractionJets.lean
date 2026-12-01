import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Filter
open scoped Topology

namespace RadialPower.Matching.TransportData

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem subtracted_spatial_jets_hasDerivAt {Ω : Set Plane} (hΩ : IsOpen Ω)
    {x : Plane} (hx : x ∈ Ω) (F H : ℝ → Plane → ℝ) (D E : Plane → ℝ)
    (hnear : ∀ᶠ t in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ (F t) x ∧ DifferentiableAt ℝ (H t) x)
    (hD : DifferentiableAt ℝ D x) (hE : DifferentiableAt ℝ E x)
    (hF : HasDerivAt (fun t => F t x) (D x) 0)
    (hH : HasDerivAt (fun t => H t x) (E x) 0)
    (hFjet : HasDerivAt (fun t => fderiv ℝ (F t) x) (fderiv ℝ D x) 0)
    (hHjet : HasDerivAt (fun t => fderivWithin ℝ (H t) (closure Ω) x)
      (fderivWithin ℝ E (closure Ω) x) 0) :
    HasDerivAt (fun t => F t x - H t x) ((D - E) x) 0 ∧
    HasDerivAt (fun t => fderiv ℝ (fun y => F t y - H t y) x)
      (fderiv ℝ (D - E) x) 0 := by
  have hn : closure Ω ∈ 𝓝 x :=
    mem_of_superset (hΩ.mem_nhds hx) subset_closure
  have hHjet' :
      HasDerivAt (fun t => fderiv ℝ (H t) x) (fderiv ℝ E x) 0 := by
    simpa only [fderivWithin_of_mem_nhds hn] using hHjet
  have heq :
      (fun t => fderiv ℝ (fun y => F t y - H t y) x) =ᶠ[𝓝 (0 : ℝ)]
        (fun t => fderiv ℝ (F t) x - fderiv ℝ (H t) x) := by
    filter_upwards [hnear] with t ht
    exact fderiv_sub ht.1 ht.2
  constructor
  · convert! hF.sub hH using 1
  · rw [fderiv_sub hD hE]
    exact heq.hasDerivAt_iff.mpr (hFjet.sub hHjet')

end RadialPower.Matching.TransportData
