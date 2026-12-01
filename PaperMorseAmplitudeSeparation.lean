import PaperMorseCutoffRayleigh
import PaperMorseCutoffLimits

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap DeGiorgi
open scoped Topology ENNReal InnerProductSpace BigOperators
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE
local notation "E" => PlanarPDE.Plane

/-- The k amplitude directions eventually lie below every fixed weighted
spectral threshold. Their reciprocal compact eigenvalues therefore separate
from the near-one translation and dilation sector. -/
theorem scalar_cutoffs_eventually_below_threshold (D:Domain) (p:ℕ→ℝ)
    (hp:∀n,2≤p n) (hpt:Tendsto p atTop atTop) (Z:∀n,Solution D (p n) (p n))
    {N:ℕ} (η:Fin N→E→ℝ) (hη:∀i,ContDiff ℝ 1 (η i))
    (hηc:∀i,HasCompactSupport (η i)) (hηs:∀i,tsupport (η i)⊆D.region)
    (hsep:∀i j,i≠j→Disjoint (tsupport (η i)) (tsupport (η j)))
    (M:Fin N→ℝ) (hM:∀i,0<M i)
    (hmass:∀i,Tendsto (fun n=>p n*(∫x in D.region,η i x^2*((Z n).u x)^(p n+1))) atTop (𝓝 (M i)))
    (hsmall:∀i,∀ε>0,∀ᶠn in atTop,∀x∈tsupport (smoothGradField (η i)),|(Z n).u x|<ε)
    (R:ℝ):
    ∀ᶠn in atTop,N∈PaperRelativeIndex.negativeDimensions (fun s:Energy D.isOpen=>
      inner ℝ (((R • (1:Energy D.isOpen→L[ℝ]Energy D.isOpen))-weightU D (Z n) (hp n)) s) s):=by
  classical
  have hn(i:Fin N):∀ᶠn in atTop,
      R*(∫x in D.region,((Z n).u x)^2*‖smoothGradField (η i) x‖^2)-
      (p n-R)*(∫x in D.region,η i x^2*((Z n).u x)^(p n+1))<0:=by
    have hcost:=cutoff_cost_tendsto_zero D (fun n=>(Z n).u) (fun n=>(Z n).continuous_u)
      (η i) (hη i) (hsmall i)
    have hinv:Tendsto (fun n=>(p n)⁻¹) atTop (𝓝 (0:ℝ)):=tendsto_inv_atTop_zero.comp hpt
    have he:Tendsto (fun n=>(p n-R)*(∫x in D.region,η i x^2*((Z n).u x)^(p n+1)))
        atTop (𝓝 (M i)):=by
      have hh:=((tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).sub
        (hinv.const_mul R)).mul (hmass i)
      have hpn(n:ℕ):p n≠0:=by have:=hp n;linarith
      convert hh using 1
      · funext n
        field_simp[hpn n]
      · simp
    have hlim: Tendsto (fun n=>R*(∫x in D.region,((Z n).u x)^2*‖smoothGradField (η i) x‖^2)-
        (p n-R)*(∫x in D.region,η i x^2*((Z n).u x)^(p n+1))) atTop (𝓝 (-M i)):=by
      simpa using (hcost.const_mul R).sub he
    exact hlim.eventually (eventually_lt_nhds (neg_neg_iff_pos.mpr (hM i)))
  filter_upwards[eventually_all.mpr hn] with n hn
  choose g hgv hgg hgQ using fun i=>scalar_cutoff_rayleigh D (hp n) (Z n) (η i) (hη i) (hηc i) (hηs i)
  apply MorseDirections.negative_dimension_of_orthogonal_family _ g
  · intro i
    rw[hgQ i R]
    exact hn i
  · intro i j hij
    exact disjoint_cutoff_rayleigh_pairing D (hp n) (Z n) (η i) (η j) (hsep i j hij)
      (g i) (g j) (hgv i) (hgv j) (hgg i) (hgg j) R

end PlanarArxiv.GroundStateEnergy
