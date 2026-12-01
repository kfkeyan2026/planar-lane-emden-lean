import PaperIdentificationPhysicalMoments
import PaperIdentificationCoreTestEstimate

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open RadialPower
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem physical_core_test_estimate {m γ:ℝ}
    (hγ:0≤γ) (hγ1:γ≤1) (hm:2 < m-γ) :
    ∃K>0,∀p q δ A B R C M:ℝ,0<p→0<δ→0<A→0<B→0<R→0≤C→0≤M→
      δ^2*q*B^p/A=1→∀w:Plane→ℝ,∀ξ:Plane,(∀z∈ball ξ R,0≤w z)→
      AEStronglyMeasurable ((ball (0:Plane) (R/δ)).indicator
        (fun z=>powerSource p (p*(w (ξ+δ • z)/B-1)))) volume→
      (∀y,|(ball (0:Plane) (R/δ)).indicator
        (fun z=>powerSource p (p*(w (ξ+δ • z)/B-1))) y|≤C*(1+‖y‖)^(-m))→
      ∀θ:Plane→ℝ,ContinuousOn θ (closedBall ξ R)→
      (∀z∈closedBall ξ R,|θ z|≤M)→
      (∀z∈closedBall ξ R,|θ z-θ ξ|≤M*‖z-ξ‖)→
      |(q/A)*(∫z in ball ξ R,θ z*(w z)^p)-θ ξ*((q/A)*(∫z in ball ξ R,(w z)^p))|≤
        K*C*M*δ^γ := by
  obtain ⟨K,hK,hest⟩:=localized_source_test_estimate hγ hγ1 hm
  refine ⟨K,hK,?_⟩
  intro p q δ A B R C M hp hδ hA hB hR hC hM hbal w ξ hw hF hbound θ hθ hθB hθL
  have hh:=hest δ C M R hδ hC hM hR ξ _ θ hF hbound
    (fun z hz=>indicator_of_notMem hz _) hθ hθB hθL
  have hi:=normalized_core_test_integral hp hδ hA hB hbal w ξ hw θ
  have hmass:=normalized_core_test_integral hp hδ hA hB hbal w ξ hw (fun _=>1)
  simp only [one_mul] at hmass
  rw [hi,hmass]
  exact hh.2.2

end PlanarArxiv.Multicore
