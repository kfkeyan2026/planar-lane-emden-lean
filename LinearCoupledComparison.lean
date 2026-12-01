import PlaneLogBarrier
import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A choice of an actual constant sign realizes the absolute value at
one point, while its signed linear function stays below absolute value
at every point. No differentiability of absolute value is asserted. -/
theorem exists_supporting_sign (a : ℝ) :
    ∃s : ℝ,(s=1 ∨ s= -1) ∧ s*a=|a| ∧ ∀b : ℝ,s*b≤|b| := by
  by_cases ha : 0≤a
  · refine ⟨1,Or.inl rfl,by simp [abs_of_nonneg ha],?_⟩
    intro b
    simpa using le_abs_self b
  · refine ⟨-1,Or.inr rfl,by simp [abs_of_neg (lt_of_not_ge ha)],?_⟩
    intro b
    simpa using neg_le_abs b

/-- Classical coupled comparison by four smooth signed combinations.
Only the signed functions and the barrier are differentiated; the maximum
ratio of the sum of absolute values needs continuity, not C2 regularity. -/
theorem coupled_barrier_comparison {D : Set E} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {u v B a b f g weight : E→ℝ}
    (hu : ContinuousOn u (closure D)) (hv : ContinuousOn v (closure D))
    (hB : ContinuousOn B (closure D))
    (hu2 : ∀x∈D,ContDiffAt ℝ 2 u x) (hv2 : ∀x∈D,ContDiffAt ℝ 2 v x)
    (hB2 : ∀x∈D,ContDiffAt ℝ 2 B x)
    (hBp : ∀x∈closure D,0<B x) (ha : ∀x∈D,0≤a x) (hb : ∀x∈D,0≤b x)
    (heqU : ∀x∈D,-Laplacian.laplacian u x=a x*v x+f x)
    (heqV : ∀x∈D,-Laplacian.laplacian v x=b x*u x+g x)
    {c H M : ℝ} (hc : 0<c) (hH : 0≤H) (hM : 0≤M)
    (hweight : ∀x∈D,0<weight x)
    (hsup : ∀x∈D,c*weight x≤ -Laplacian.laplacian B x-(a x+b x)*B x)
    (hf : ∀x∈D,|f x|+|g x|≤H*weight x)
    (hboundary : ∀x∈frontier D,|u x|+|v x|≤M*B x) :
    ∀x∈closure D,|u x|+|v x|≤(M+H/c)*B x := by
  let F := fun x:E=>(|u x|+|v x|)/B x
  have hFc : ContinuousOn F (closure D) := (hu.abs.add hv.abs).div hB
    (fun x hx=>(hBp x hx).ne')
  intro x hx
  by_contra hfail
  have hxlt : M+H/c<F x := (lt_div_iff₀ (hBp x hx)).mpr (lt_of_not_ge hfail)
  obtain ⟨y,hy,hmax⟩ := hFc.upperSemicontinuousOn.exists_isMaxOn ⟨x,hx⟩ hDb.isCompact_closure
  have hlt : M+H/c<F y := hxlt.trans_le (hmax hx)
  have hyD : y∈D := by
    by_contra hny
    have hyf : y∈frontier D := ⟨hy,by simpa only [hD.interior_eq] using hny⟩
    have hh : F y≤M := (div_le_iff₀ (hBp y hy)).mpr (hboundary y hyf)
    have hh0 : 0≤H/c := div_nonneg hH hc.le
    linarith
  let t := F y
  have ht : H/c<t := by dsimp [t]; linarith
  have htc : H<t*c := (div_lt_iff₀ hc).mp ht
  have ht0 : 0<t := (div_nonneg hH hc.le).trans_lt ht
  have hcontact : |u y|+|v y|=t*B y := by
    dsimp [t,F]
    rw [div_mul_cancel₀ _ (hBp y hy).ne']
  obtain ⟨s,hs,hsu,hsle⟩ := exists_supporting_sign (u y)
  obtain ⟨q,hq,hqv,hqle⟩ := exists_supporting_sign (v y)
  let Z := fun z:E=>s*u z+q*v z-t*B z
  have hZy : Z y=0 := by dsimp [Z]; rw [hsu,hqv,hcontact]; ring
  have hZle (z : E) (hz : z∈closure D) : Z z≤0 := by
    have hr : |u z|+|v z|≤t*B z := (div_le_iff₀ (hBp z hz)).mp (hmax hz)
    dsimp [Z]
    linarith [hsle (u z),hqle (v z)]
  have hZmax : IsMaxOn Z (closure D) y := by
    intro z hz
    rw [hZy]
    exact hZle z hz
  have hZlocal := hZmax.isLocalMax (mem_of_superset (hD.mem_nhds hyD) subset_closure)
  have hsc : ContDiffAt ℝ 2 (fun z:E=>s*u z) y := contDiffAt_const.mul (hu2 y hyD)
  have hqc : ContDiffAt ℝ 2 (fun z:E=>q*v z) y := contDiffAt_const.mul (hv2 y hyD)
  have htc2 : ContDiffAt ℝ 2 (fun z:E=>t*B z) y := contDiffAt_const.mul (hB2 y hyD)
  have hZc : ContDiffAt ℝ 2 Z y := (hsc.add hqc).sub htc2
  have hΔ := DifferentialGeometry.Analysis.laplacian_nonpos_of_localMax hZc hZlocal
  have hls : Laplacian.laplacian (fun z:E=>s*u z) y=s*Laplacian.laplacian u y :=
    laplacian_smul s (hu2 y hyD)
  have hlq : Laplacian.laplacian (fun z:E=>q*v z) y=q*Laplacian.laplacian v y :=
    laplacian_smul q (hv2 y hyD)
  have hltB : Laplacian.laplacian (fun z:E=>t*B z) y=t*Laplacian.laplacian B y :=
    laplacian_smul t (hB2 y hyD)
  have hLZ : Laplacian.laplacian Z y=
      s*Laplacian.laplacian u y+q*Laplacian.laplacian v y-t*Laplacian.laplacian B y := by
    change Laplacian.laplacian ((fun z:E=>s*u z+q*v z)-(fun z:E=>t*B z)) y=_
    have hadd := hsc.laplacian_add hqc
    change Laplacian.laplacian (fun z:E=>s*u z+q*v z) y = _ at hadd
    rw [(hsc.add hqc).laplacian_sub htc2,hadd,hls,hlq,hltB]
  have hsrc : s*(a y*v y+f y)+q*(b y*u y+g y)≤
      (a y+b y)*(|u y|+|v y|)+H*weight y := by
    have h1 := mul_le_mul_of_nonneg_left (hsle (v y)) (ha y hyD)
    have h2 := mul_le_mul_of_nonneg_left (hqle (u y)) (hb y hyD)
    have h3 := hsle (f y)
    have h4 := hqle (g y)
    have h5 := mul_nonneg (ha y hyD) (abs_nonneg (u y))
    have h6 := mul_nonneg (hb y hyD) (abs_nonneg (v y))
    nlinarith [hf y hyD]
  have hsb := mul_le_mul_of_nonneg_left (hsup y hyD) ht0.le
  have hstrict := mul_lt_mul_of_pos_right htc (hweight y hyD)
  rw [hLZ] at hΔ
  rw [←heqU y hyD,←heqV y hyD,hcontact] at hsrc
  nlinarith only [hΔ,hsrc,hsb,hstrict]

end RadialPower.ProjectedLinear
