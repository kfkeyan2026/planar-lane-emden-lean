import MatchingExchangeTails
import MatchingExchangeMatchingAlgebra
import ProjectionAmplitudes

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set RadialShooting
open scoped BigOperators
namespace RadialPower.MatchingExchange
open ProjectionCell Matching
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_amplitudes_exchange {p q s : ℝ}
    (hp : 1<p) (hq : 1<q) (hs : -q<s) (L : ℝ) :
    let C := 1+s/q
    let D := C^((q+1)/(p+1))
    let τ := C^(-(p*q-1)/(2*(p+1)))
    amplitudeU q p (L-Real.log τ)=amplitudeV p q L*D ∧
    amplitudeV q p (L-Real.log τ)=amplitudeU p q L*C := by
  let C := 1+s/q
  let D := C^((q+1)/(p+1))
  let τ := C^(-(p*q-1)/(2*(p+1)))
  change amplitudeU q p (L-Real.log τ)=amplitudeV p q L*D ∧
    amplitudeV q p (L-Real.log τ)=amplitudeU p q L*C
  obtain ⟨hC,hD,hτ,hscaleU,hscaleV,_hshape⟩ := exchange_factors hp hq hs
  change 0<C at hC
  change 0<D at hD
  change 0<τ at hτ
  obtain ⟨hA,hB,hU,hV⟩ := actual_amplitude_balances hp hq L
  have hh := exchanged_amplitude_balances (zero_lt_one.trans hp) (zero_lt_one.trans hq)
    (Real.exp_pos (-L)) hA hB hC hD hτ hscaleU hscaleV hU hV
  have he : Real.exp (-(L-Real.log τ))=τ*Real.exp (-L) := by
    rw [neg_sub,sub_eq_add_neg,Real.exp_add,Real.exp_log hτ]
  have heq := actual_amplitude_uniqueness hq hp (mul_pos hB hD) (mul_pos hA hC)
    (L:=L-Real.log τ) (by rw [he];exact hh.1) (by rw [he];exact hh.2)
  exact ⟨heq.1.symm,heq.2.symm⟩

def profileMatchingSystem {n : ℕ} {p q : ℝ}
    (s L : Fin n→ℝ) (a : ∀i,PowerSolution p q (s i))
    (R : E→ℝ) (G : E→E→ℝ) (ξ : Fin n→E) : Fin n→ℝ×ℝ := fun i=>
    (coefficientMatchingComponent q (fun j=>amplitudeU p q (L j)) L
      (fun j=>massA (a j)) (fun j=>tailC (a j)) R G ξ i,
     coefficientMatchingComponent p (fun j=>amplitudeV p q (L j)) L
      (fun j=>massB (a j)) (fun j=>tailD (a j)) R G ξ i)

/-- Both literal matching equations exchange exactly, using the genuine
finite-profile masses and tails and the uniquely determined amplitudes. -/
theorem actual_profile_matching_exchange {n : ℕ} {p q : ℝ}
    (hp : 1<p) (hq : 1<q) (s L : Fin n→ℝ) (hs : ∀i,-q<s i)
    (a : ∀i,PowerSolution p q (s i))
    (R : E→ℝ) (G : E→E→ℝ) (ξ : Fin n→E) :
    let C := fun i=>1+s i/q
    let D := fun i=>(C i)^((q+1)/(p+1))
    let τ := fun i=>(C i)^(-(p*q-1)/(2*(p+1)))
    ∀b : ∀i,PowerSolution q p (p*((D i)⁻¹-1)),
      profileMatchingSystem (fun i=>p*((D i)⁻¹-1)) (fun i=>L i-Real.log (τ i)) b R G ξ=
      fun i=>((profileMatchingSystem s L a R G ξ i).2/D i,
        (profileMatchingSystem s L a R G ξ i).1/C i) := by
  let C := fun i=>1+s i/q
  let D := fun i=>(C i)^((q+1)/(p+1))
  let τ := fun i=>(C i)^(-(p*q-1)/(2*(p+1)))
  change ∀b : ∀i,PowerSolution q p (p*((D i)⁻¹-1)),
    profileMatchingSystem (fun i=>p*((D i)⁻¹-1)) (fun i=>L i-Real.log (τ i)) b R G ξ=
    fun i=>((profileMatchingSystem s L a R G ξ i).2/D i,
      (profileMatchingSystem s L a R G ξ i).1/C i)
  intro b
  have hc i : 0<C i := (exchange_factors hp hq (hs i)).1
  have hd i : 0<D i := (exchange_factors hp hq (hs i)).2.1
  have hA : (fun i=>amplitudeU q p (L i-Real.log (τ i)))=
      (fun i=>amplitudeV p q (L i)*D i) := funext fun i=>
    (actual_amplitudes_exchange hp hq (hs i) (L i)).1
  have hB : (fun i=>amplitudeV q p (L i-Real.log (τ i)))=
      (fun i=>amplitudeU p q (L i)*C i) := funext fun i=>
    (actual_amplitudes_exchange hp hq (hs i) (L i)).2
  have ht i := exchanged_power_tail_data hp hq (hs i) (a i) (b i)
  have hmA : (fun i=>massA (b i))=(fun i=>massB (a i)/D i) := funext fun i=>(ht i).1
  have hmB : (fun i=>massB (b i))=(fun i=>massA (a i)/C i) := funext fun i=>(ht i).2.1
  have htC : (fun i=>tailC (b i))=
      (fun i=>(tailD (a i)+p-massB (a i)*Real.log (τ i))/D i-p) := funext fun i=>(ht i).2.2.1
  have htD : (fun i=>tailD (b i))=
      (fun i=>(tailC (a i)+q-massA (a i)*Real.log (τ i))/C i-q) := funext fun i=>(ht i).2.2.2
  funext i
  dsimp only [profileMatchingSystem]
  rw [hA,hB,hmA,hmB,htC,htD]
  apply Prod.ext
  · simpa only using coefficient_matching_component_scale p _ L (fun j=>massB (a j))
      (fun j=>tailD (a j)) D (fun j=>Real.log (τ j))
      (fun j=>(actual_amplitude_balances hp hq (L j)).2.1.ne') (fun j=>(hd j).ne') R G ξ i
  · simpa only using coefficient_matching_component_scale q _ L (fun j=>massA (a j))
      (fun j=>tailC (a j)) C (fun j=>Real.log (τ j))
      (fun j=>(actual_amplitude_balances hp hq (L j)).1.ne') (fun j=>(hc j).ne') R G ξ i

end RadialPower.MatchingExchange
