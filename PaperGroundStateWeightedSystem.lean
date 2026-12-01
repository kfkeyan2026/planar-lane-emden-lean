import PaperGroundStateWeightedNorms
import PaperGroundStateActualStability

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.LeastEnergy.Actual
variable (D:Domain) {p q:ℝ} (Z:Solution D p q) (hp:2≤p) (hq:2≤q)
local notation "μ" => volume.restrict D.region

def rootU:Lp ℝ 2 μ→L[ℝ]Lp ℝ 2 μ:=
  mulL2 μ (fun x=>rootPower q (Z.u x))
    (rootPower_memLp D Z.continuous_u (by linarith :1≤q) ∞)

def rootV:Lp ℝ 2 μ→L[ℝ]Lp ℝ 2 μ:=
  mulL2 μ (fun x=>rootPower p (Z.v x))
    (rootPower_memLp D Z.continuous_v (by linarith :1≤p) ∞)

def factorU:Energy D.isOpen→L[ℝ]Lp ℝ 2 μ:=
  (rootU D Z hq).comp (valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure))

def factorV:Energy D.isOpen→L[ℝ]Lp ℝ 2 μ:=
  (rootV D Z hp).comp (valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure))

def birmanSchwinger:Lp ℝ 2 μ→L[ℝ]Lp ℝ 2 μ:=
  (factorU D Z hq).comp (factorV D Z hp).adjoint

theorem birmanSchwinger_apply (f:Lp ℝ 2 μ):
    birmanSchwinger D Z hp hq f=rootU D Z hq
      (valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
        ((valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)).adjoint
          (rootV D Z hp f))) := by
  simp only[birmanSchwinger,factorU,factorV,adjoint_comp,comp_apply]
  rw[show (rootV D Z hp).adjoint=rootV D Z hp from mulL2_adjoint μ _ _]

def stateV:Lp ℝ 2 μ:=
  (statePower_memLp D Z.continuous_v (by linarith :-1≤p) 2).toLp
    (fun x=>statePower p (Z.v x))

def stateU:Lp ℝ 2 μ:=
  (statePower_memLp D Z.continuous_u (by linarith :-1≤q) 2).toLp
    (fun x=>statePower q (Z.u x))

theorem stateV_ae:stateV D Z hp=ᵐ[μ]fun x=>statePower p (Z.v x):=
  (statePower_memLp D Z.continuous_v (by linarith :-1≤p) 2).coeFn_toLp

theorem stateU_ae:stateU D Z hq=ᵐ[μ]fun x=>statePower q (Z.u x):=
  (statePower_memLp D Z.continuous_u (by linarith :-1≤q) 2).coeFn_toLp

theorem stateV_pos:∀ᵐx∂μ,0<stateV D Z hp x:=by
  filter_upwards [stateV_ae D Z hp,ae_restrict_mem D.isOpen.measurableSet] with x hx ho
  rw[hx]
  exact Real.rpow_pos_of_pos (Z.positive_v x ho) _

theorem states_norm_sq:
    ‖stateV D Z hp‖^2=solutionEnergy Z ∧ ‖stateU D Z hq‖^2=solutionEnergy Z:=by
  obtain ⟨_,hEV,hVU⟩:=LevelTest.solution_energy D (by linarith :1<p) (by linarith :1<q) Z
  constructor
  · rw[L2_norm_sq_of_ae μ _ (stateV_ae D Z hp)]
    change _=(∫x in D.region,inner ℝ (DeGiorgi.smoothGradField Z.u x) (DeGiorgi.smoothGradField Z.v x))
    rw[hEV]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact statePower_sq (Z.positive_v x hx)
  · rw[L2_norm_sq_of_ae μ _ (stateU_ae D Z hq)]
    change _=(∫x in D.region,inner ℝ (DeGiorgi.smoothGradField Z.u x) (DeGiorgi.smoothGradField Z.v x))
    rw[hEV,hVU]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact statePower_sq (Z.positive_u x hx)

end PlanarArxiv.GroundStateEnergy
