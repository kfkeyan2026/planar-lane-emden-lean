import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false

noncomputable section

namespace RadialPower.Matching

theorem unique_tube_root_continuous
    {T Z W : Type*} [TopologicalSpace T] [NormedAddCommGroup Z]
    [TopologicalSpace W] [T1Space W] [Zero W]
    {S : Set Z} (hS : IsCompact S) (F : T → Z → W)
    (z0 z : T → Z) (radius : ℝ)
    (hF : Continuous (fun w : T × S => F w.1 w.2))
    (hz0 : Continuous z0)
    (hzS : ∀ t, z t ∈ S)
    (hzroot : ∀ t, F t (z t) = 0)
    (hztube : ∀ t, ‖z t - z0 t‖ ≤ radius)
    (hunique : ∀ t y, y ∈ S → ‖y - z0 t‖ ≤ radius →
      F t y = 0 → y = z t) :
    Continuous z := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  apply continuous_iff_isClosed.mpr
  intro C hC
  let A : Set (T × S) :=
    {p | F p.1 p.2 = 0 ∧
      ‖(p.2 : Z) - z0 p.1‖ ≤ radius ∧ (p.2 : Z) ∈ C}
  have hroot : IsClosed {p : T × S | F p.1 p.2 = 0} := by
    have heq :
        (fun p : T × S => F p.1 p.2) ⁻¹' ({0} : Set W) =
          {p : T × S | F p.1 p.2 = 0} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    rw [← heq]
    exact (isClosed_singleton : IsClosed ({0} : Set W)).preimage hF
  have hnorm :
      Continuous (fun p : T × S => ‖(p.2 : Z) - z0 p.1‖) :=
    ((continuous_subtype_val.comp continuous_snd).sub
      (hz0.comp continuous_fst)).norm
  have htube :
      IsClosed {p : T × S | ‖(p.2 : Z) - z0 p.1‖ ≤ radius} :=
    isClosed_Iic.preimage hnorm
  have hstate : IsClosed {p : T × S | (p.2 : Z) ∈ C} :=
    hC.preimage (continuous_subtype_val.comp continuous_snd)
  have hA : IsClosed A := hroot.inter (htube.inter hstate)
  have heq : z ⁻¹' C = Prod.fst '' A := by
    ext t
    constructor
    · intro ht
      exact ⟨(t, ⟨z t, hzS t⟩), ⟨hzroot t, hztube t, ht⟩, rfl⟩
    · rintro ⟨⟨s, y⟩, hy, hst⟩
      change s = t at hst
      subst s
      change F t y = 0 ∧ ‖(y : Z) - z0 t‖ ≤ radius ∧ (y : Z) ∈ C at hy
      change z t ∈ C
      have hyz : (y : Z) = z t :=
        hunique t y y.property hy.2.1 hy.1
      rw [← hyz]
      exact hy.2.2
  rw [heq]
  exact isClosedMap_fst_of_compactSpace A hA

end RadialPower.Matching
