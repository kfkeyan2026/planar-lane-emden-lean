import DiskRadialFamilyPlanar

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section
namespace DiskRadialFamily

def scalingAlpha (p q : ℝ) : ℝ := 2*(p+1)/(p*q-1)
def scalingBeta (p q : ℝ) : ℝ := 2*(q+1)/(p*q-1)

theorem scaling_exponents {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    0 < scalingAlpha p q ∧ 0 < scalingBeta p q ∧
      scalingAlpha p q+2=p*scalingBeta p q ∧ scalingBeta p q+2=q*scalingAlpha p q := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hd : 0 < p*q-1 := by nlinarith
  have ha : scalingAlpha p q*(p*q-1)=2*(p+1) := div_mul_cancel₀ _ hd.ne'
  have hb : scalingBeta p q*(p*q-1)=2*(q+1) := div_mul_cancel₀ _ hd.ne'
  refine ⟨div_pos (by linarith) hd,div_pos (by linarith) hd,?_,?_⟩
  · apply mul_right_cancel₀ hd.ne'
    calc
      (scalingAlpha p q+2)*(p*q-1) = 2*(p+1)+2*(p*q-1) := by rw [add_mul,ha]
      _ = p*(2*(q+1)) := by ring
      _ = (p*scalingBeta p q)*(p*q-1) := by rw [mul_assoc,hb]
  · apply mul_right_cancel₀ hd.ne'
    calc
      (scalingBeta p q+2)*(p*q-1) = 2*(q+1)+2*(p*q-1) := by rw [add_mul,hb]
      _ = q*(2*(p+1)) := by ring
      _ = (q*scalingAlpha p q)*(p*q-1) := by rw [mul_assoc,ha]

theorem positivePower_mul {m c x : ℝ} (hc : 0 ≤ c) :
    positivePower m (c*x)=c^m*positivePower m x := by
  have he : max (c*x) 0=c*max x 0 := by
    simpa only [mul_zero] using (mul_max_of_nonneg x 0 hc).symm
  rw [positivePower,he,Real.mul_rpow hc (le_max_right _ _)]
  rfl

theorem scaling_power_balances {p q R : ℝ} (hp : 1 < p) (hq : 1 < q) (hR : 0 < R) :
    R^(scalingAlpha p q)*R^2=(R^(scalingBeta p q))^p ∧
      R^(scalingBeta p q)*R^2=(R^(scalingAlpha p q))^q := by
  have hh := scaling_exponents hp hq
  constructor
  · rw [←Real.rpow_two,←Real.rpow_add hR,hh.2.2.1,mul_comm p,
      Real.rpow_mul hR.le]
  · rw [←Real.rpow_two,←Real.rpow_add hR,hh.2.2.2,mul_comm q,
      Real.rpow_mul hR.le]

/-- Actual planar disk existence, obtained by rescaling the unique common-zero
shooting solution. The Laplacian is the true two-dimensional Fréchet Laplacian. -/
theorem disk_positive_radial_existence {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    ∃ U V : RadialLaplacian.Plane → ℝ,
      ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
      (∀ x y, ‖x‖=‖y‖ → U x=U y ∧ V x=V y) ∧
      (∀ x, ‖x‖<1 → 0 < U x ∧ 0 < V x ∧
        -Laplacian.laplacian U x=(V x)^p ∧ -Laplacian.laplacian V x=(U x)^q) ∧
      (∀ x, ‖x‖=1 → U x=0 ∧ V x=0) ∧
      (∀ x y, ‖x‖<‖y‖ → U y<U x ∧ V y<V x) := by
  let family := fun s => globalSolution p q s hp hq
  obtain ⟨s,hs,R,hR,huR,hvR,hpos,_hunique⟩ := simultaneous_zero_exists_unique family hp hq
  let sol := family s
  let A := R^(scalingAlpha p q)
  let B := R^(scalingBeta p q)
  have hA : 0 < A := Real.rpow_pos_of_pos hR _
  have hB : 0 < B := Real.rpow_pos_of_pos hR _
  have hb := scaling_power_balances hp hq hR
  have hrem := sol.source_quadratic_remainders hp hq
  have hU := scaled_planar_regular sol.equation_u sol.initial_du hrem.1 A hR
  have hV := scaled_planar_regular sol.equation_v sol.initial_dv hrem.2 B hR
  let U := fun x : RadialLaplacian.Plane => A*sol.u (R*‖x‖)
  let V := fun x : RadialLaplacian.Plane => B*sol.v (R*‖x‖)
  refine ⟨U,V,hU.1,hV.1,?_,?_,?_,?_⟩
  · intro x y hxy
    exact ⟨by dsimp [U]; rw [hxy],by dsimp [V]; rw [hxy]⟩
  · intro x hx
    have hr : R*‖x‖ ∈ Ico 0 R := ⟨mul_nonneg hR.le (norm_nonneg _),by nlinarith⟩
    have hv := (hpos _ hr).2
    have hu := (hpos _ hr).1
    have hUx : 0 < U x := mul_pos hA hu
    have hVx : 0 < V x := mul_pos hB hv
    refine ⟨hUx,hVx,?_,?_⟩
    · change -Laplacian.laplacian (fun y : RadialLaplacian.Plane => A*sol.u (R*‖y‖)) x=(B*sol.v (R*‖x‖))^p
      rw [hU.2 x,Real.mul_rpow hB.le hv.le]
      change -(R^(scalingAlpha p q)*R^2 * -positivePower p (sol.v (R*‖x‖))) = _
      rw [hb.1,positivePower,max_eq_left hv.le]
      ring
    · change -Laplacian.laplacian (fun y : RadialLaplacian.Plane => B*sol.v (R*‖y‖)) x=(A*sol.u (R*‖x‖))^q
      rw [hV.2 x,Real.mul_rpow hA.le hu.le]
      change -(R^(scalingBeta p q)*R^2 * -positivePower q (sol.u (R*‖x‖))) = _
      rw [hb.2,positivePower,max_eq_left hu.le]
      ring
  · intro x hx
    constructor
    · change A*sol.u (R*‖x‖)=0
      rw [hx,mul_one]
      change A*(family s).u R=0
      rw [huR,mul_zero]
    · change B*sol.v (R*‖x‖)=0
      rw [hx,mul_one]
      change B*(family s).v R=0
      rw [hvR,mul_zero]
  · intro x y hxy
    have hrxy : R*‖x‖ < R*‖y‖ := mul_lt_mul_of_pos_left hxy hR
    have hrx : R*‖x‖ ∈ Ici 0 := mul_nonneg hR.le (norm_nonneg _)
    have hry : R*‖y‖ ∈ Ici 0 := mul_nonneg hR.le (norm_nonneg _)
    exact ⟨mul_lt_mul_of_pos_left ((sol.strict_and_limits hs).1 hrx hry hrxy) hA,
      mul_lt_mul_of_pos_left ((sol.strict_and_limits hs).2.1 hrx hry hrxy) hB⟩

end DiskRadialFamily
#print axioms DiskRadialFamily.scaling_exponents
#print axioms DiskRadialFamily.scaling_power_balances
#print axioms DiskRadialFamily.disk_positive_radial_existence


