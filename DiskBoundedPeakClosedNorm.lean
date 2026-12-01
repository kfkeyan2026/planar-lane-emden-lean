import DiskBoundedPeakClosedC2

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace PlanarPDE.DiskAllPath

def diskClosedAnnulus (ρ : ℝ) : Set Plane := {x | ρ ≤ ‖x‖ ∧ ‖x‖ ≤ 1}

/-- The sum of the actual value, gradient operator, and Hessian operator
supremum norms on the closed annulus. -/
def diskClosedC2Norm (f : Plane → ℝ) (ρ : ℝ) : ℝ :=
  sSup ((fun x => |f x|) '' diskClosedAnnulus ρ) +
  sSup ((fun x => ‖fderivWithin ℝ f (closure unitDisk.region) x‖) '' diskClosedAnnulus ρ) +
  sSup ((fun x => ‖fderivWithin ℝ (fderivWithin ℝ f (closure unitDisk.region))
    (closure unitDisk.region) x‖) '' diskClosedAnnulus ρ)

theorem disk_closed_C2_norm_le {f g : Plane → ℝ} {ρ B : ℝ} (hρ1 : ρ ≤ 1)
    (hb : ∀x,ρ ≤ ‖x‖ → ‖x‖ ≤ 1 → diskClosedC2Size f g x ≤ B) :
    diskClosedC2Norm f ρ + diskClosedC2Norm g ρ ≤ 6*B := by
  have hn : (diskClosedAnnulus ρ).Nonempty := by
    refine ⟨EuclideanSpace.basisFun (Fin 2) ℝ 0,?_⟩
    simpa [diskClosedAnnulus] using hρ1
  have sup_le (k : Plane → ℝ) (hk : ∀x∈diskClosedAnnulus ρ,k x ≤ B) :
      sSup (k '' diskClosedAnnulus ρ) ≤ B :=
    csSup_le (hn.image k) (by rintro y ⟨x,hx,rfl⟩; exact hk x hx)
  have hfu := sup_le (fun x => |f x|) (by
    intro x hx
    have hh := hb x hx.1 hx.2
    unfold diskClosedC2Size at hh
    linarith [abs_nonneg (g x),norm_nonneg (fderivWithin ℝ f (closure unitDisk.region) x),
      norm_nonneg (fderivWithin ℝ g (closure unitDisk.region) x),
      norm_nonneg (fderivWithin ℝ (fderivWithin ℝ f (closure unitDisk.region)) (closure unitDisk.region) x),
      norm_nonneg (fderivWithin ℝ (fderivWithin ℝ g (closure unitDisk.region)) (closure unitDisk.region) x)])
  have hgu := sup_le (fun x => |g x|) (by
    intro x hx
    have hh := hb x hx.1 hx.2
    unfold diskClosedC2Size at hh
    linarith [abs_nonneg (f x),norm_nonneg (fderivWithin ℝ f (closure unitDisk.region) x),
      norm_nonneg (fderivWithin ℝ g (closure unitDisk.region) x),
      norm_nonneg (fderivWithin ℝ (fderivWithin ℝ f (closure unitDisk.region)) (closure unitDisk.region) x),
      norm_nonneg (fderivWithin ℝ (fderivWithin ℝ g (closure unitDisk.region)) (closure unitDisk.region) x)])
  have hfd := sup_le (fun x => ‖fderivWithin ℝ f (closure unitDisk.region) x‖) (by
    intro x hx
    have hh := hb x hx.1 hx.2
    unfold diskClosedC2Size at hh
    linarith [abs_nonneg (f x),abs_nonneg (g x),norm_nonneg (fderivWithin ℝ g (closure unitDisk.region) x),
      norm_nonneg (fderivWithin ℝ (fderivWithin ℝ f (closure unitDisk.region)) (closure unitDisk.region) x),
      norm_nonneg (fderivWithin ℝ (fderivWithin ℝ g (closure unitDisk.region)) (closure unitDisk.region) x)])
  have hgd := sup_le (fun x => ‖fderivWithin ℝ g (closure unitDisk.region) x‖) (by
    intro x hx
    have hh := hb x hx.1 hx.2
    unfold diskClosedC2Size at hh
    linarith [abs_nonneg (f x),abs_nonneg (g x),norm_nonneg (fderivWithin ℝ f (closure unitDisk.region) x),
      norm_nonneg (fderivWithin ℝ (fderivWithin ℝ f (closure unitDisk.region)) (closure unitDisk.region) x),
      norm_nonneg (fderivWithin ℝ (fderivWithin ℝ g (closure unitDisk.region)) (closure unitDisk.region) x)])
  have hfh := sup_le (fun x => ‖fderivWithin ℝ (fderivWithin ℝ f (closure unitDisk.region)) (closure unitDisk.region) x‖) (by
    intro x hx
    have hh := hb x hx.1 hx.2
    unfold diskClosedC2Size at hh
    linarith [abs_nonneg (f x),abs_nonneg (g x),norm_nonneg (fderivWithin ℝ f (closure unitDisk.region) x),
      norm_nonneg (fderivWithin ℝ g (closure unitDisk.region) x),
      norm_nonneg (fderivWithin ℝ (fderivWithin ℝ g (closure unitDisk.region)) (closure unitDisk.region) x)])
  have hgh := sup_le (fun x => ‖fderivWithin ℝ (fderivWithin ℝ g (closure unitDisk.region)) (closure unitDisk.region) x‖) (by
    intro x hx
    have hh := hb x hx.1 hx.2
    unfold diskClosedC2Size at hh
    linarith [abs_nonneg (f x),abs_nonneg (g x),norm_nonneg (fderivWithin ℝ f (closure unitDisk.region) x),
      norm_nonneg (fderivWithin ℝ g (closure unitDisk.region) x),
      norm_nonneg (fderivWithin ℝ (fderivWithin ℝ f (closure unitDisk.region)) (closure unitDisk.region) x)])
  unfold diskClosedC2Norm
  linarith only [hfu,hgu,hfd,hgd,hfh,hgh]

theorem actual_disk_closed_exterior_C2_norm {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : ℝ, 2 ≤ p → 2 ≤ q →
      ∀ S : Solution unitDisk p q,
        ContDiffOn ℝ 2 S.u (closure unitDisk.region) ∧
        ContDiffOn ℝ 2 S.v (closure unitDisk.region) ∧
        diskClosedC2Norm S.u ρ + diskClosedC2Norm S.v ρ ≤ C/min p q := by
  obtain ⟨C,hC,hbound⟩ := actual_disk_closed_exterior_C2 hρ hρ1
  refine ⟨6*C,by positivity,?_⟩
  intro p q hp hq S
  have hh := hbound p q hp hq S
  refine ⟨hh.1,hh.2.1,?_⟩
  simpa only [mul_div_assoc] using disk_closed_C2_norm_le hρ1 hh.2.2

end PlanarPDE.DiskAllPath
