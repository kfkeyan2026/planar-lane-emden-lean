import PaperCoupledWeakRepresentatives
import PaperContinuousDirichletRegularity
import PaperConstructedNondegenerateClassicalKernel

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear RadialPower.ProjectionWeak
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Every weak coupled kernel element has simultaneous classical zero-boundary
representatives, without assuming continuity of the original representatives. -/
theorem coupled_weak_classical_representatives {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {a b f g:E→ℝ} (ha:ContinuousOn a (closure Ω)) (hb':ContinuousOn b (closure Ω))
    (ha1:ContDiffOn ℝ 1 a Ω) (hb1:ContDiffOn ℝ 1 b Ω)
    (hf:IsH01Poisson Ω (fun x=>a x*g x) f)
    (hgg:IsH01Poisson Ω (fun x=>b x*f x) g) :
    ∃F G:E→ℝ,F=ᵐ[volume.restrict Ω]f ∧ G=ᵐ[volume.restrict Ω]g ∧
      ContDiffOn ℝ 1 F (closure Ω) ∧ ContDiffOn ℝ 1 G (closure Ω) ∧
      ContDiffOn ℝ 2 F Ω ∧ ContDiffOn ℝ 2 G Ω ∧
      EqOn F 0 (frontier Ω) ∧ EqOn G 0 (frontier Ω) ∧
      IsH01Poisson Ω (fun x=>a x*G x) F ∧ IsH01Poisson Ω (fun x=>b x*F x) G ∧
      ∀x∈Ω,-Laplacian.laplacian F x=a x*G x ∧ -Laplacian.laplacian G x=b x*F x := by
  obtain ⟨F,G,hF,hG,hFc,hGc,hFw,hGw,_⟩ :=
    prescribed_coupled_continuous_representatives (ι:=Fin 0)
      (q:=fun _ _=>0) (c:=fun _=>0) (r:=fun _=>0) (f:=0) (g:=0)
      hΩ hb hg ha hb' continuousOn_const continuousOn_const (fun _=>continuousOn_const)
      (by simpa using hf) (by simpa using hgg) (by simp)
  have hFw':IsH01Poisson Ω (fun x=>a x*G x) F := by simpa using hFw
  have hGw':IsH01Poisson Ω (fun x=>b x*F x) G := by simpa using hGw
  obtain ⟨hF1,hF0⟩:=continuous_forcing_weak_solution_C1 hΩ hb hg (ha.mul hGc) hFw' hFc
  obtain ⟨hG1,hG0⟩:=continuous_forcing_weak_solution_C1 hΩ hb hg (hb'.mul hFc) hGw' hGc
  obtain ⟨hF2,hFe⟩:=isH01Poisson_C1_interior_classical hΩ hb hFw'
    (hF1.mono subset_closure) (ha1.mul (hG1.mono subset_closure))
  obtain ⟨hG2,hGe⟩:=isH01Poisson_C1_interior_classical hΩ hb hGw'
    (hG1.mono subset_closure) (hb1.mul (hF1.mono subset_closure))
  exact ⟨F,G,hF,hG,hF1,hG1,hF2,hG2,hF0,hG0,hFw',hGw',fun x hx=>⟨hFe x hx,hGe x hx⟩⟩

/-- For continuous representatives, the weak kernel and the literal
classical Dirichlet kernel are identical under the original C2 boundary. -/
theorem continuous_coupled_kernel_iff_classical {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {a b f g:E→ℝ} (ha:ContinuousOn a (closure Ω)) (hb':ContinuousOn b (closure Ω))
    (ha1:ContDiffOn ℝ 1 a Ω) (hb1:ContDiffOn ℝ 1 b Ω)
    (hf:ContinuousOn f (closure Ω)) (hgg:ContinuousOn g (closure Ω)) :
    (IsH01Poisson Ω (fun x=>a x*g x) f ∧ IsH01Poisson Ω (fun x=>b x*f x) g) ↔
      (ContDiffOn ℝ 2 f Ω ∧ ContDiffOn ℝ 2 g Ω ∧
       EqOn f 0 (frontier Ω) ∧ EqOn g 0 (frontier Ω) ∧
       ∀x∈Ω,-Laplacian.laplacian f x=a x*g x ∧ -Laplacian.laplacian g x=b x*f x) := by
  constructor
  · rintro ⟨hfw,hgw⟩
    obtain ⟨hf1,hf0⟩:=continuous_forcing_weak_solution_C1 hΩ hb hg (ha.mul hgg) hfw hf
    obtain ⟨hg1,hg0⟩:=continuous_forcing_weak_solution_C1 hΩ hb hg (hb'.mul hf) hgw hgg
    obtain ⟨hf2,hfe⟩:=isH01Poisson_C1_interior_classical hΩ hb hfw
      (hf1.mono subset_closure) (ha1.mul (hg1.mono subset_closure))
    obtain ⟨hg2,hge⟩:=isH01Poisson_C1_interior_classical hΩ hb hgw
      (hg1.mono subset_closure) (hb1.mul (hf1.mono subset_closure))
    exact ⟨hf2,hg2,hf0,hg0,fun x hx=>⟨hfe x hx,hge x hx⟩⟩
  · rintro ⟨hf2,hg2,hf0,hg0,he⟩
    exact ⟨classical_C1_source_dirichlet_weak hΩ hb hg hf2 hf hf0 (ha.mul hgg)
      (ha1.mul (hg2.of_le (by norm_num))) (fun x hx=>(he x hx).1),
      classical_C1_source_dirichlet_weak hΩ hb hg hg2 hgg hg0 (hb'.mul hf)
        (hb1.mul (hf2.of_le (by norm_num))) (fun x hx=>(he x hx).2)⟩

end PlanarArxiv.Construction
