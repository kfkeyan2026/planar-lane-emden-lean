import DiskCompactRatioRepresentation
import DiskCompactRatioGeometry
import DiskCompactRatioLimits

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
namespace RadialPower.DiskCompactRatio
open ProjectionCell Matching MatchingGreen Geometric ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

def compactRatioError (p κ : ℝ) (S : PlanarPDE.Solution PlanarPDE.unitDisk p (κ*p)) (e : E) : ℝ :=
  |S.u 0-Real.exp (1/(1+κ))|+|S.v 0-Real.exp (κ/(1+κ))|+
    |p*radialMass (fun r=>(rayProfile S.v e r)^p) 1-radialB κ*Real.exp (1/(1+κ))|+
    |p*radialMass (fun r=>(rayProfile S.u e r)^(κ*p)) 1-radialB κ*Real.exp (κ/(1+κ))|

theorem centered_matching_is_canonical {p κ ell t : ℝ} (hp : 1<p) (hq : 1<κ*p)
    (hU : κ*p+tailC (matchedProfile p κ t hp hq)-massA (matchedProfile p κ t hp hq)*(p*concentrationRate κ+ell)=0)
    (hV : p+tailD (matchedProfile p κ t hp hq)-massB (matchedProfile p κ t hp hq)*(p*concentrationRate κ+ell)=0) :
    matchingSystem p κ
      (canonicalRobin Metric.isOpen_ball Metric.isBounded_ball (SharpSchauder.actual_disk_C4_graph 1 (by norm_num)))
      (fun x y=>canonicalGreen Metric.isOpen_ball Metric.isBounded_ball (SharpSchauder.actual_disk_C4_graph 1 (by norm_num)) (x,y))
      (fun _:Fin 1=>(0:E)) (fun _:Fin 1=>(ell,t))=0 := by
  ext i <;> fin_cases i <;>
    simpa [matchingSystem,shiftedCoefficient_eq_actual p κ t hp hq,
      disk_canonical_robin_center_zero,matchedProfile] using (by assumption)

/-- Full centered disk representation at compact positive ratios, together
with a uniform quantitative rate for all four original peak/source limits. -/
theorem original_disk_compact_ratio {k₀ k₁ : ℝ} (hk₀ : 0<k₀) (hk : k₀≤k₁) :
    ∃ P C D : ℝ, 0<P ∧ 0<C ∧ 0<D ∧ ∀ p κ : ℝ,
      P≤p → κ∈Icc k₀ k₁ → ∃ (ell t : ℝ) (hp : 1<p) (hq : 1<κ*p),
        |ell-radialLambda κ|≤C/p ∧ |t-radialT κ|≤C/p ∧ |ell|≤D ∧ |t|≤D ∧
        let s := massRatioParameter globalSolution κ+t/p;
        let L := p*concentrationRate κ+ell;
        let a := matchedProfile p κ t hp hq;
        -(κ*p)<s ∧ |s|≤D ∧ κ*p+tailC a-massA a*L=0 ∧ p+tailD a-massB a*L=0 ∧
        matchingSystem p κ
          (canonicalRobin Metric.isOpen_ball Metric.isBounded_ball (SharpSchauder.actual_disk_C4_graph 1 (by norm_num)))
          (fun x y=>canonicalGreen Metric.isOpen_ball Metric.isBounded_ball (SharpSchauder.actual_disk_C4_graph 1 (by norm_num)) (x,y))
          (fun _:Fin 1=>(0:E)) (fun _:Fin 1=>(ell,t))=0 ∧
        ∀ S : PlanarPDE.Solution PlanarPDE.unitDisk p (κ*p),
          (∀ x∈closure PlanarPDE.unitDisk.region,
            S.u x=(amplitudeU p (κ*p) L/(κ*p))*(κ*p+a.u (Real.exp L*‖x‖)) ∧
            S.v x=(amplitudeV p (κ*p) L/p)*(p+a.v (Real.exp L*‖x‖))) ∧
          S.u 0=amplitudeU p (κ*p) L*(1+s/(κ*p)) ∧ S.v 0=amplitudeV p (κ*p) L ∧
          ∀ e:E, ‖e‖=1 →
            radialMass (fun r=>(rayProfile S.v e r)^p) 1=amplitudeU p (κ*p) L*massA a/(κ*p) ∧
            radialMass (fun r=>(rayProfile S.u e r)^(κ*p)) 1=amplitudeV p (κ*p) L*massB a/p ∧
            compactRatioError p κ S e≤C*(1+Real.log p)/p
    := by
  obtain ⟨Pm,Cm,D,hPm,hCm,hD,hmatch⟩ := centered_matching_parameters hk₀ hk
  obtain ⟨Pr,Cr,hPr,hCr,hrate⟩ := centered_physical_uniform_rate hk₀ hk hD.le
  refine ⟨max Pm Pr,Cm+Cr,D,hPm.trans_le (le_max_left _ _),by positivity,hD,?_⟩
  intro p κ hpP hκ
  obtain ⟨ell,t,hp,hq,he,ht,hel,htt,hsD,hs,hU,hV⟩ := hmatch p κ ((le_max_left _ _).trans hpP) hκ
  have hp0 : 0<p := zero_lt_one.trans hp
  have he' : |ell-radialLambda κ|≤(Cm+Cr)/p := he.trans (div_le_div_of_nonneg_right (by linarith) hp0.le)
  have ht' : |t-radialT κ|≤(Cm+Cr)/p := ht.trans (div_le_div_of_nonneg_right (by linarith) hp0.le)
  refine ⟨ell,t,hp,hq,he',ht',hel,htt,hs,hsD,hU,hV,centered_matching_is_canonical hp hq hU hV,?_⟩
  intro S
  have hre := centered_matching_representation hp hq hs (matchedProfile p κ t hp hq) hU hV S
  refine ⟨hre.1,hre.2.1,hre.2.2.1,?_⟩
  intro e he
  have hf := hre.2.2.2 e he
  refine ⟨hf.1,hf.2,?_⟩
  have herr := hrate p κ ell t ((le_max_right _ _).trans hpP) hκ hel htt hp hq hsD
  have heA (A a : ℝ) : p*(A*a/(κ*p))=A*a/κ := by field_simp
  have heB (B b : ℝ) : p*(B*b/p)=B*b := by field_simp
  dsimp only [compactRatioError]
  rw [hre.2.1,hre.2.2.1,hf.1,hf.2,heA,heB]
  refine herr.trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : Cr≤Cm+Cr)
      (by linarith [Real.log_nonneg hp.le] : 0≤1+Real.log p)) hp0.le

/-- All four limits have one cutoff before all ratios in the prescribed
compact positive interval and all positive classical disk solutions. -/
theorem original_disk_compact_ratio_uniform_limits {k₀ k₁ : ℝ}
    (hk₀ : 0<k₀) (hk : k₀≤k₁) :
    ∀ ε>0, ∃ P>0, ∀ p κ : ℝ, P≤p → κ∈Icc k₀ k₁ →
      ∀ S : PlanarPDE.Solution PlanarPDE.unitDisk p (κ*p),
      ∀ e:E, ‖e‖=1 → compactRatioError p κ S e≤ε := by
  obtain ⟨P,C,D,hP,_hC,_hD,h⟩ := original_disk_compact_ratio hk₀ hk
  intro ε hε
  have hlim : Tendsto (fun p:ℝ=>C*(1+Real.log p)/p) atTop (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero] using logarithmic_error_scale_tendsto.const_mul C
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max P Q,hP.trans_le (le_max_left _ _),?_⟩
  intro p κ hp hκ S e he
  obtain ⟨ell,t,hp1,hq1,_he,_ht,_hel,_htt,_hs,_hsD,_hU,_hV,_hcan,hS⟩ :=
    h p κ ((le_max_left _ _).trans hp) hκ
  exact ((hS S).2.2.2 e he).2.2.trans (hQ p ((le_max_right _ _).trans hp)).le

end RadialPower.DiskCompactRatio
