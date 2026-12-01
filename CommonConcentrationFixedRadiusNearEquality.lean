import CommonConcentrationNearEquality

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.CommonConcentration
open GreenQuotient

/-- The radius is supplied by the genuine localized PDE estimate, so that
near equality and all local bounds use exactly the same kernel. -/
theorem energy_kernel_near_equality_of_norm_domination
    {ι : Type*} {l : Filter ι} {p q E : ι→ℝ}
    {R : ℝ} (hR : 0<R) (hp : ∀n,2≤p n) (hq : ∀n,2≤q n)
    (hpt : Tendsto p l atTop) (hqt : Tendsto q l atTop)
    (hE : ∀n,0<E n)
    (hEt : Tendsto (fun n=>(2*p n*q n/(p n+q n))*E n)
      l (𝓝 (8*Real.pi*Real.exp 1)))
    (hdom : ∀n,(E n)^(-(1-(1/(p n+1)+1/(q n+1)))) ≤
      lpNorm (logKernel R) (ENNReal.ofReal (1/(1/(p n+1)+1/(q n+1)))) volume) :
    let σ := fun n=>1/(p n+1)+1/(q n+1)
    let C := fun n=>lpNorm (logKernel R) (ENNReal.ofReal (1/σ n)) volume
    Tendsto (fun n=>(E n)^(-(1-σ n))/C n) l (𝓝 1) ∧
      Tendsto C l atTop ∧
      Tendsto (fun n=>4*Real.pi*Real.exp 1*σ n*C n) l (𝓝 1) := by
  dsimp only
  let σ := fun n=>1/(p n+1)+1/(q n+1)
  let C := fun n=>lpNorm (logKernel R) (ENNReal.ofReal (1/σ n)) volume
  let A := fun n=>(E n)^(-(1-σ n))
  have hσ (n : ι) : 0<σ n := (exponent_sigma_bounds (hp n) (hq n)).1
  have hσu (n : ι) : σ n≤(2:ℝ)/3 := (exponent_sigma_bounds (hp n) (hq n)).2
  have hA (n : ι) : 0<A n := Real.rpow_pos_of_pos (hE n) _
  have hAC (n : ι) : A n≤C n := hdom n
  have hC (n : ι) : 0<C n := (hA n).trans_le (hAC n)
  have hσt : Tendsto σ l (𝓝 0) := exponent_sigma_tendsto_zero hpt hqt
  have hratio := energy_sigma_ratio_limit hp hq hpt hqt hEt
  have hAt := (scaled_energy_power_limit
    (by positivity : 0<4*Real.pi*Real.exp 1) hσ hE hσt hratio).2
  have hbounds := norm_ratio_from_scaled_bounds
    (by positivity : 0<4*Real.pi*Real.exp 1) hσ hC hAC
    (fun n=>scaled_kernel_upper hR (hσ n) (hσu n)) hAt
    (scaled_kernel_upper_limit R hσ hσt)
  exact ⟨hbounds.2,norm_tendsto_infinity_of_scaled_limit
    (by positivity : 0<4*Real.pi*Real.exp 1) hσ hσt hbounds.1,hbounds.1⟩

end PlanarPDE.CommonConcentration
