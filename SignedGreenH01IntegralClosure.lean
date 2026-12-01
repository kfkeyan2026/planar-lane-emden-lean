import SignedGreenHarmonicStability
import ProjectionH01Closure
import Mathlib.Analysis.Convex.Integral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RadialPower.SignedGreen
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

abbrev SobolevPair (Ω : Set E) :=
  Lp ℝ 2 (volume.restrict Ω) × Lp E 2 (volume.restrict Ω)

def witnessPair {Ω : Set E} {u : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω) :
    SobolevPair Ω := (w.memLp.toLp u,DeGiorgi.gradLpOfWitness w)

theorem witnessPair_add {Ω : Set E} {u v : E → ℝ}
    (wu : DeGiorgi.MemW1pWitness 2 u Ω) (wv : DeGiorgi.MemW1pWitness 2 v Ω) :
    witnessPair (wu.add wv)=witnessPair wu+witnessPair wv := by
  apply Prod.ext
  · exact MemLp.toLp_add wu.memLp wv.memLp
  · exact MemLp.toLp_add wu.weakGrad_memLp wv.weakGrad_memLp

theorem witnessPair_smul {Ω : Set E} {u : E → ℝ}
    (wu : DeGiorgi.MemW1pWitness 2 u Ω) (c : ℝ) :
    witnessPair (wu.smul c)=c • witnessPair wu := by
  apply Prod.ext
  · exact MemLp.toLp_const_smul c wu.memLp
  · exact MemLp.toLp_const_smul c wu.weakGrad_memLp

/-- Pairs of genuine H01 functions and their actual Sobolev gradients form
a linear subspace of the real L2 product. No formal jets are admitted. -/
def zeroTracePairs {Ω : Set E} (hΩ : IsOpen Ω) : Submodule ℝ (SobolevPair Ω) where
  carrier := {q | ∃u : E → ℝ,DeGiorgi.MemH01 u Ω ∧
    ∃w : DeGiorgi.MemW1pWitness 2 u Ω,witnessPair w=q}
  zero_mem' := by
    have hz : DeGiorgi.MemH01 (fun _ : E=>(0:ℝ)) Ω :=
      DeGiorgi.memW01p_of_contDiff_hasCompactSupport_subset hΩ contDiff_const
        (by change HasCompactSupport (0:E→ℝ); exact HasCompactSupport.zero)
        (by change tsupport (0:E→ℝ)⊆Ω; simp)
    let w := DeGiorgi.MemW1p.someWitness hz.1
    refine ⟨fun _=>(0:ℝ)*0,hz.smul 0,w.smul 0,?_⟩
    rw [witnessPair_smul,zero_smul]
  add_mem' := by
    rintro a b ⟨u,hu,wu,rfl⟩ ⟨v,hv,wv,rfl⟩
    exact ⟨fun x=>u x+v x,hu.add hv,wu.add wv,witnessPair_add wu wv⟩
  smul_mem' := by
    rintro c a ⟨u,hu,wu,rfl⟩
    exact ⟨fun x=>c*u x,hu.smul c,wu.smul c,witnessPair_smul wu c⟩

/-- The accepted strong H01 closure theorem applies to the actual product
of value and gradient L2 classes. A real Sobolev witness for the limit is used. -/
theorem memH01_of_witnessPair_mem_closure {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (hw : witnessPair w∈closure (zeroTracePairs hΩ : Set (SobolevPair Ω))) :
    DeGiorgi.MemH01 u Ω := by
  obtain ⟨q,hq,hlim⟩ := mem_closure_iff_seq_limit.mp hw
  choose f hf wf he using hq
  have hqeq : q=fun n=>witnessPair (wf n) := funext fun n=>(he n).symm
  rw [hqeq] at hlim
  have hv : Tendsto (fun n=>(wf n).memLp.toLp (f n)) atTop (𝓝 (w.memLp.toLp u)) := by
    exact (continuous_fst.tendsto (witnessPair w)).comp hlim
  have hg : Tendsto (fun n=>DeGiorgi.gradLpOfWitness (wf n)) atTop
      (𝓝 (DeGiorgi.gradLpOfWitness w)) := by
    exact (continuous_snd.tendsto (witnessPair w)).comp hlim
  have hfun := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (f := f)
    (f_ℒp := fun n=>(wf n).memLp) (f_lim := u) (f_lim_ℒp := w.memLp)).mp hv
  have hgrad := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (f := fun n=>(wf n).weakGrad) (f_ℒp := fun n=>(wf n).weakGrad_memLp)
    (f_lim := w.weakGrad) (f_lim_ℒp := w.weakGrad_memLp)).mp hg
  apply memH01_of_l2_witness_limit hΩ w hf wf hfun
  intro i
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgrad
    (fun _=>bot_le)
  intro n
  apply eLpNorm_mono_ae
  exact Eventually.of_forall fun x=>PiLp.norm_apply_le ((wf n).weakGrad x-w.weakGrad x) i

/-- Integrating actual H01 Sobolev pairs preserves genuine H01 zero trace.
The identity with the actual limit witness is explicit; it may be established
by Fubini and real differentiation under the integral. -/
theorem memH01_of_integral_witnessPairs {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsFiniteMeasure μ] {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω)
    {F : A → SobolevPair Ω} (hi : Integrable F μ)
    (hF : ∀ᵐy∂μ,F y∈zeroTracePairs hΩ)
    (he : witnessPair w=∫y,F y∂μ) : DeGiorgi.MemH01 u Ω := by
  apply memH01_of_witnessPair_mem_closure hΩ w
  rw [he]
  by_cases hm : μ=0
  · simp only [hm,integral_zero_measure]
    exact subset_closure (zeroTracePairs hΩ).zero_mem
  let : NeZero μ := ⟨hm⟩
  have ha := (zeroTracePairs hΩ).topologicalClosure.convex.average_mem
    (zeroTracePairs hΩ).isClosed_topologicalClosure
    (hF.mono fun _ hy=>subset_closure hy) hi
  have hs := (zeroTracePairs hΩ).topologicalClosure.smul_mem (μ.real univ) ha
  rw [measure_smul_average] at hs
  exact hs

end RadialPower.SignedGreen
