import MatchingExchangeProfiles
import ProjectionPhysicalCell

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology
namespace RadialPower.MatchingExchange
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_physical_profiles_exchange {p q s A B δ : ℝ}
    (hp : 1<p) (hq : 1<q) (hs : -q<s) (hδ : 0<δ)
    (a : PowerSolution p q s) (ξ : E) :
    let C := 1+s/q
    let D := C^((q+1)/(p+1))
    let τ := C^(-(p*q-1)/(2*(p+1)))
    ∀b : PowerSolution q p (p*(D⁻¹-1)),
      (fun x:E=>(B*D/p)*(p+b.u ((τ*δ)⁻¹*‖x-ξ‖)))=
        (fun x:E=>(B/p)*(p+a.v (δ⁻¹*‖x-ξ‖))) ∧
      (fun x:E=>(A*C/q)*(q+b.v ((τ*δ)⁻¹*‖x-ξ‖)))=
        (fun x:E=>(A/q)*(q+a.u (δ⁻¹*‖x-ξ‖))) := by
  let C := 1+s/q
  let D := C^((q+1)/(p+1))
  let τ := C^(-(p*q-1)/(2*(p+1)))
  change ∀b : PowerSolution q p (p*(D⁻¹-1)),
    (fun x:E=>(B*D/p)*(p+b.u ((τ*δ)⁻¹*‖x-ξ‖)))=
      (fun x:E=>(B/p)*(p+a.v (δ⁻¹*‖x-ξ‖))) ∧
    (fun x:E=>(A*C/q)*(q+b.v ((τ*δ)⁻¹*‖x-ξ‖)))=
      (fun x:E=>(A/q)*(q+a.u (δ⁻¹*‖x-ξ‖)))
  obtain ⟨hC,hD,hτ,_hU,_hV,_hs⟩ := exchange_factors hp hq hs
  change 0<C at hC
  change 0<D at hD
  change 0<τ at hτ
  intro b
  have he (x:E) : τ*((τ*δ)⁻¹*‖x-ξ‖)=δ⁻¹*‖x-ξ‖ := by
    field_simp
  have hh (x:E) := exchanged_power_solution_unique hp hq hs a b
    ((τ*δ)⁻¹*‖x-ξ‖) (mul_nonneg (inv_nonneg.mpr (mul_pos hτ hδ).le) (norm_nonneg _))
  change ∀x:E,b.u ((τ*δ)⁻¹*‖x-ξ‖)=(a.v (τ*((τ*δ)⁻¹*‖x-ξ‖))+p)/D-p ∧
    b.v ((τ*δ)⁻¹*‖x-ξ‖)=(a.u (τ*((τ*δ)⁻¹*‖x-ξ‖))+q)/C-q at hh
  constructor
  · funext x
    rw [(hh x).1,he]
    field_simp [hD.ne']
    ring
  · funext x
    rw [(hh x).2,he]
    field_simp [hC.ne']
    ring

end RadialPower.MatchingExchange
