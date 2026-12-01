import MatchingExchangeActualMatching
import MatchingExchangeShape

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory RadialShooting
open scoped Topology
namespace RadialPower.MatchingExchange
open Matching ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_power_coefficients_unique {p q s : ℝ} (hp : 1<p) (hq : 1<q)
    (a b : PowerSolution p q s) :
    ((massA a,massB a),(tailC a,tailD a))=((massA b,massB b),(tailC b,tailD b)) := by
  have hu : EqOn a.u b.u (Ioi 0) := fun r hr=>(power_solution_unique hp hq a b r hr.le).1
  have hv : EqOn a.v b.v (Ioi 0) := fun r hr=>(power_solution_unique hp hq a b r hr.le).2
  have hA : massA a=massA b := setIntegral_congr_fun measurableSet_Ioi
    (fun r hr=>by rw [hv hr])
  have hB : massB a=massB b := setIntegral_congr_fun measurableSet_Ioi
    (fun r hr=>by rw [hu hr])
  have hC : tailC a=tailC b := congrArg (s+·) (setIntegral_congr_fun measurableSet_Ioi
    (fun r hr=>show r*Real.log r*powerSource p (a.v r)=r*Real.log r*powerSource p (b.v r) by rw [hv hr]))
  have hD : tailD a=tailD b := setIntegral_congr_fun measurableSet_Ioi
    (fun r hr=>by rw [hu hr])
  rw [hA,hB,hC,hD]

theorem profile_matching_identification {n : ℕ} {p q κ : ℝ}
    (hp : 1<p) (hq : 1<q) (he : q=κ*p)
    (s L : Fin n→ℝ) (a : ∀i,PowerSolution p q (s i))
    (R : E→ℝ) (G : E→E→ℝ) (ξ : Fin n→E) (z : Fin n→ℝ×ℝ)
    (hs : ∀i,s i=massRatioParameter globalSolution κ+(z i).2/p)
    (hL : ∀i,L i=p*concentrationRate κ+(z i).1) :
    profileMatchingSystem s L a R G ξ=matchingSystem p κ R G ξ z := by
  subst q
  have hs' : s=(fun i=>massRatioParameter globalSolution κ+(z i).2/p) := funext hs
  have hL' : L=(fun i=>p*concentrationRate κ+(z i).1) := funext hL
  subst s L
  have hc i : shiftedCoefficient p κ (z i).2=((massA (a i),massB (a i)),(tailC (a i),tailD (a i))) :=
    (shiftedCoefficient_eq_actual p κ (z i).2 hp hq).trans
      (actual_power_coefficients_unique hp hq _ (a i))
  funext i
  rw [matchingSystem_eq_coefficient_components]
  dsimp only [profileMatchingSystem]
  simp_rw [hc]

def exchangedMatchingState {n : ℕ} (p κ : ℝ) (z : Fin n→ℝ×ℝ) : Fin n→ℝ×ℝ := fun i=>
  let s:=massRatioParameter globalSolution κ+(z i).2/p
  let C:=1+s/(κ*p)
  let D:=C^((κ*p+1)/(p+1))
  let τ:=C^(-(p*(κ*p)-1)/(2*(p+1)))
  ((z i).1-Real.log τ,κ*p*(p*(D⁻¹-1)-massRatioParameter globalSolution (1/κ)))

theorem concentrationRate_reciprocal {κ : ℝ} (hκ : 0<κ) (p : ℝ) :
    (κ*p)*concentrationRate (1/κ)=p*concentrationRate κ := by
  dsimp [concentrationRate]
  field_simp
  ring

/-- Exact symmetry of the canonical matching system at every admissible
finite state; both sides retain their original constructed coefficients. -/
theorem canonical_matching_system_exchange {n : ℕ} {p κ : ℝ}
    (hp : 1<p) (hκ : 0<κ) (hq : 1<κ*p)
    (R : E→ℝ) (G : E→E→ℝ) (ξ : Fin n→E) (z : Fin n→ℝ×ℝ)
    (hs : ∀i,-(κ*p) < massRatioParameter globalSolution κ+(z i).2/p) :
    matchingSystem (κ*p) (1/κ) R G ξ (exchangedMatchingState p κ z)=
      fun i=>((matchingSystem p κ R G ξ z i).2/
        (1+(massRatioParameter globalSolution κ+(z i).2/p)/(κ*p))^((κ*p+1)/(p+1)),
        (matchingSystem p κ R G ξ z i).1/
        (1+(massRatioParameter globalSolution κ+(z i).2/p)/(κ*p))) := by
  let s:=fun i=>massRatioParameter globalSolution κ+(z i).2/p
  let L:=fun i=>p*concentrationRate κ+(z i).1
  let C:=fun i=>1+s i/(κ*p)
  let D:=fun i=>(C i)^((κ*p+1)/(p+1))
  let τ:=fun i=>(C i)^(-(p*(κ*p)-1)/(2*(p+1)))
  let a:=fun i=>globalPowerSolution p (κ*p) (s i) hp hq
  let b:=fun i=>globalPowerSolution (κ*p) p (p*((D i)⁻¹-1)) hq hp
  have hsource := profile_matching_identification hp hq rfl s L a R G ξ z
    (fun _=>rfl) (fun _=>rfl)
  have he : p=(1/κ)*(κ*p) := by field_simp
  have htarget := profile_matching_identification hq hp he
    (fun i=>p*((D i)⁻¹-1)) (fun i=>L i-Real.log (τ i)) b R G ξ
    (exchangedMatchingState p κ z) (fun i=>by
      change p*((D i)⁻¹-1)=massRatioParameter globalSolution (1/κ)+
        (κ*p*(p*((D i)⁻¹-1)-massRatioParameter globalSolution (1/κ)))/(κ*p)
      field_simp;ring) (fun i=>by
      change L i-Real.log (τ i)=(κ*p)*concentrationRate (1/κ)+((z i).1-Real.log (τ i))
      rw [concentrationRate_reciprocal hκ]
      dsimp [L]
      ring)
  have hx := actual_profile_matching_exchange hp hq s L hs a R G ξ b
  rw [htarget,hsource] at hx
  exact hx

end RadialPower.MatchingExchange
