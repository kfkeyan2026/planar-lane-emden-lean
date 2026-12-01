import UniqueReducedZeroLocalBudget
import UniqueReducedZeroChosenExistence
import UniqueReducedZeroContinuity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open ReducedC1
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Uniform closure for a fixed given family: C1 approximation and a canonical
derivative budget give unique zeros, their continuous selection, true derivative
invertibility, both configuration rates, and inclusion in any prescribed ball.
All thresholds precede p and t. The family is never replaced. -/
theorem chosen_family_uniform_unique_zero_selection
    {N:ℕ} [NeZero N] {T:Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    {K:Set (Fin N→E)} (hK:IsCompact K) (hConv:Convex ℝ K)
    {ξstar:Fin N→E} (hξstar:ξstar∈interior K)
    (G:(Fin N→E)→(Fin N→E)) (hG:∀x∈K,ContDiffAt ℝ 1 G x)
    (H:(Fin N→E)≃L[ℝ](Fin N→E))
    (hHess:HasFDerivAt G H.toContinuousLinearMap ξstar) (hcrit:G ξstar=0)
    {δ:ℝ} (hδ:0<δ)
    (hbudget:∀x∈K,∀D:(Fin N→E)→L[ℝ](Fin N→E),
      ‖D-fderiv ℝ G x‖≤δ →
      ‖H.symm.toContinuousLinearMap.comp D-ContinuousLinearMap.id ℝ (Fin N→E)‖≤(1/2:ℝ))
    {P₀ D R:ℝ} (hP₀:0<P₀) (hD:0<D) (hR:0<R)
    (Ffamily:(p:ℝ)→P₀≤p→T×K→(Fin N→E))
    (F:(p:ℝ)→P₀≤p→T→(Fin N→E)→(Fin N→E))
    (hContinuous:∀p hp,Continuous (Ffamily p hp))
    (hIdentity:∀p hp t (x:K),F p hp t x=Ffamily p hp (t,x))
    (hF:∀p hp t x,x∈K → ContDiffAt ℝ 1 (F p hp t) x)
    (hError:∀p hp t,configurationC1Error K (F p hp t) G≤D*Real.log p/p) :
    ∃(P C:ℝ)(hPP₀:P₀≤P),0<P ∧ 0<C ∧ ∀p(hp:P≤p),
      ∃z:T→K,Continuous z ∧
        (∀t,Ffamily p (hPP₀.trans hp) (t,z t)=0) ∧
        (∀t(x:K),Ffamily p (hPP₀.trans hp) (t,x)=0 → x=z t) ∧
        (∀t(x:K),∃L:(Fin N→E)≃L[ℝ](Fin N→E),
          L.toContinuousLinearMap=fderiv ℝ (F p (hPP₀.trans hp) t) x) ∧
        ∀t,‖(z t:Fin N→E)-ξstar‖≤C*Real.log p/p ∧
          ‖WithLp.toLp 2 (z t:Fin N→E)-WithLp.toLp 2 ξstar‖≤C*Real.log p/p ∧
          (z t:Fin N→E)∈ball ξstar R := by
  classical
  let :CompactSpace K:=isCompact_iff_compactSpace.mp hK
  have hFamily:∀p hp,Continuous (Ffamily p hp) ∧
      ∀t:T×K,∀i:Fin N,‖Ffamily p hp t i-G t.2 i‖≤D*Real.log p/p := by
    intro p hp
    refine ⟨hContinuous p hp,?_⟩
    intro t i
    have hvalue:‖F p hp t.1 t.2-G t.2‖≤D*Real.log p/p :=
      (configurationC1Error_pointwise hK (hF p hp t.1) hG t.2.property).1.trans
        (hError p hp t.1)
    rw [hIdentity] at hvalue
    exact (norm_le_pi_norm (Ffamily p hp t-G t.2) i).trans hvalue
  obtain ⟨PE,C,hPE₀,hPE,hC,hExists⟩ :=
    chosen_normalized_family_nondegenerate_existence hP₀ hD Ffamily G hFamily hξstar H hHess hcrit
  obtain ⟨PD,_hPD,hSmall⟩:=logarithmic_error_eventually_small (C:=D) hδ
  obtain ⟨PR,_hPR,hRate⟩:=logarithmic_error_eventually_small (C:=C) hR
  let P:=max PE (max PD PR)
  have hPP₀:P₀≤P:=hPE₀.trans (le_max_left _ _)
  refine ⟨P,C,hPP₀,hPE.trans_le (le_max_left _ _),hC,?_⟩
  intro p hp
  have hpE:PE≤p:=(le_max_left _ _).trans hp
  have hpD:PD≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpR:PR≤p:=(le_max_right _ _).trans ((le_max_right _ _).trans hp)
  let hp₀:P₀≤p:=hPP₀.trans hp
  have hNorm (t:T) (x:Fin N→E) (hx:x∈K):
      ‖H.symm.toContinuousLinearMap.comp (fderiv ℝ (F p hp₀ t) x)-
        ContinuousLinearMap.id ℝ (Fin N→E)‖≤(1/2:ℝ) := by
    apply hbudget x hx
    exact ((configurationC1Error_pointwise hK (hF p hp₀ t) hG hx).2.trans
      (hError p hp₀ t)).trans (hSmall p hpD).le
  have hInj (t:T):InjOn (F p hp₀ t) K :=
    (convex_normalized_derivative_lower_bound hConv (F p hp₀ t) H
      (fun x hx=>(hF p hp₀ t x hx).differentiableAt (by norm_num)) (hNorm t)).2
  have hUnique:∀t,∃!x:K,Ffamily p hp₀ (t,x)=0 := by
    intro t
    obtain ⟨x,hx,_hrate⟩:=hExists p hpE t
    refine ⟨x,hx,?_⟩
    intro y hy
    apply Subtype.ext
    apply hInj t y.property x.property
    rw [hIdentity,hIdentity,hy,hx]
  obtain ⟨z,hz,hzero,huniq⟩:=continuous_unique_zero_selection (Ffamily p hp₀)
    (hContinuous p hp₀) hUnique
  refine ⟨z,hz,hzero,huniq,?_,?_⟩
  · intro t x
    exact normalized_derivative_half_is_equiv H (fderiv ℝ (F p hp₀ t) x)
      (hNorm t x x.property)
  · intro t
    obtain ⟨x,hx,hpi,heucl⟩:=hExists p hpE t
    have he:x=z t:=huniq t x hx
    rw [he] at hpi heucl
    refine ⟨hpi,heucl,?_⟩
    rw [mem_ball,dist_eq_norm]
    exact hpi.trans_lt (hRate p hpR)

end RadialPower.ReducedEquations
