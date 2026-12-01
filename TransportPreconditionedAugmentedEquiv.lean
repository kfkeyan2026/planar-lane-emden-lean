import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section

namespace RadialPower.TransportCorrection

variable {X C : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C]

theorem preconditioned_augmented_equiv_of_inverse
    (G A : X →L[ℝ] X) (Q : C →L[ℝ] X) (M : X →L[ℝ] C)
    (S : (X×C) →L[ℝ] (X×C))
    (hS : ∀f : X,∀r : C,
      (S (f,r)).1=G (A (S (f,r)).1+f+Q (S (f,r)).2) ∧ M (S (f,r)).1=r)
    (hker : ∀u : X,∀c : C,u=G (A u+Q c) → M u=0 → u=0 ∧ c=0) :
    ∃e : (X×C) ≃L[ℝ] (X×C),
      (∀u : X,∀c : C,e (u,c)=(u-G (A u+Q c),M u)) ∧
      ∀y : X,∀r : C,e.symm (y,r)=
        (y+(S (A y,r-M y)).1,(S (A y,r-M y)).2) := by
  let fst : (X × C) →L[ℝ] X := ContinuousLinearMap.fst ℝ X C
  let snd : (X × C) →L[ℝ] C := ContinuousLinearMap.snd ℝ X C
  let F : (X × C) →L[ℝ] (X × C) :=
    (fst - G.comp (A.comp fst + Q.comp snd)).prod (M.comp fst)
  have hzero : ∀ p : X × C, F p = 0 → p = 0 := by
    intro p hp
    have hu := congrArg Prod.fst hp
    have hc := congrArg Prod.snd hp
    change p.1 - G (A p.1 + Q p.2) = 0 at hu
    change M p.1 = 0 at hc
    obtain ⟨hu0, hc0⟩ := hker p.1 p.2 (sub_eq_zero.mp hu) hc
    exact Prod.ext hu0 hc0
  have hinj : Function.Injective F := by
    intro p q hpq
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub, hpq, sub_self]
  have hright : ∀ y : X, ∀ r : C,
      F (y + (S (A y, r - M y)).1, (S (A y, r - M y)).2) = (y, r) := by
    intro y r
    let w : X × C := S (A y, r - M y)
    have hs : w.1 = G (A w.1 + A y + Q w.2) ∧ M w.1 = r - M y :=
      hS (A y) (r - M y)
    have hg : G (A (y + w.1) + Q w.2) = w.1 := by
      rw [A.map_add]
      calc
        G (A y + A w.1 + Q w.2) =
            G (A w.1 + A y + Q w.2) := by
              congr 1
              abel
        _ = w.1 := hs.1.symm
    change F (y + w.1, w.2) = (y, r)
    apply Prod.ext
    · change y + w.1 - G (A (y + w.1) + Q w.2) = y
      rw [hg]
      abel
    · change M (y + w.1) = r
      rw [map_add, hs.2]
      abel
  have hsurj : Function.Surjective F := by
    rintro ⟨y, r⟩
    exact ⟨(y + (S (A y, r - M y)).1, (S (A y, r - M y)).2),
      hright y r⟩
  let e : (X × C) ≃L[ℝ] (X × C) :=
    ContinuousLinearEquiv.ofBijective F
      (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨e, ?_, ?_⟩
  · intro u c
    rfl
  · intro y r
    apply e.injective
    rw [e.apply_symm_apply]
    change (y, r) =
      F (y + (S (A y, r - M y)).1, (S (A y, r - M y)).2)
    exact (hright y r).symm

end RadialPower.TransportCorrection
