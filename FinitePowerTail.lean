import FinitePowerCrossing
import RadialCompactSourceTail

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower

def massA {p q s : ℝ} (sol : PowerSolution p q s) : ℝ :=
  ∫ r in Ioi 0,r*powerSource p (sol.v r)
def massB {p q s : ℝ} (sol : PowerSolution p q s) : ℝ :=
  ∫ r in Ioi 0,r*powerSource q (sol.u r)
def tailC {p q s : ℝ} (sol : PowerSolution p q s) : ℝ :=
  s+∫ r in Ioi 0,r*Real.log r*powerSource p (sol.v r)
def tailD {p q s : ℝ} (sol : PowerSolution p q s) : ℝ :=
  ∫ r in Ioi 0,r*Real.log r*powerSource q (sol.u r)

theorem PowerSolution.exact_logarithmic_tail {p q s : ℝ} (sol : PowerSolution p q s)
    (hp : 0 < p) (hq : 0 < q) (hs : -q<s) :
    IntegrableOn (fun r => r*powerSource p (sol.v r)) (Ioi 0) ∧
    IntegrableOn (fun r => r*powerSource q (sol.u r)) (Ioi 0) ∧
    IntegrableOn (fun r => r*Real.log r*powerSource p (sol.v r)) (Ioi 0) ∧
    IntegrableOn (fun r => r*Real.log r*powerSource q (sol.u r)) (Ioi 0) ∧
    0 < massA sol ∧ 0 < massB sol ∧ ∃ R > 0, ∀ r ≥ R,
      sol.u r < -q ∧ sol.v r < -p ∧
      powerSource p (sol.v r)=0 ∧ powerSource q (sol.u r)=0 ∧
      sol.u r = -massA sol*Real.log r+tailC sol ∧
      sol.v r = -massB sol*Real.log r+tailD sol := by
  obtain ⟨R,hR,hcross⟩ := sol.eventually_below_thresholds hp hq hs
  have hU := sol.equation_u.exact_tail_of_compact_source
    sol.negative_equation_u.continuous_source hR (fun r hr => (hcross r hr).2.2.1)
  have hV := sol.equation_v.exact_tail_of_compact_source
    sol.negative_equation_v.continuous_source hR (fun r hr => (hcross r hr).2.2.2)
  have hflux := sol.strict_and_limits hq hs |>.2.2.2.2 R hR
  have ha : 0 < massA sol := by
    have hf := (hU.2.2 R le_rfl).2
    change R*sol.du R = -massA sol at hf
    nlinarith [hflux.1]
  have hb : 0 < massB sol := by
    have hf := (hV.2.2 R le_rfl).2
    change R*sol.dv R = -massB sol at hf
    nlinarith [hflux.2]
  refine ⟨hU.1,hV.1,hU.2.1,hV.2.1,ha,hb,R,hR,?_⟩
  intro r hr
  have hu := (hU.2.2 r hr).1
  have hv := (hV.2.2 r hr).1
  rw [sol.initial_u] at hu
  rw [sol.initial_v,zero_add] at hv
  exact ⟨(hcross r hr).1,(hcross r hr).2.1,(hcross r hr).2.2.1,
    (hcross r hr).2.2.2,hu,hv⟩

end RadialPower

#print axioms RadialPower.PowerSolution.exact_logarithmic_tail
