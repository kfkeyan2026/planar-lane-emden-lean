import ProjectionExteriorCutoffJets
import Mathlib.Topology.UniformSpace.HeineCantor

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.Transport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem affine_iteratedFDeriv {N : ℕ} (f : E→F) (hf : ContDiff ℝ N f)
    (a : ℝ) (b x : E) (n : ℕ) (hn : n≤N) :
    iteratedFDeriv ℝ n (fun y=>f (a • y+b)) x =
      a^n • iteratedFDeriv ℝ n f (a • x+b) := by
  let L : E→L[ℝ]E := a • ContinuousLinearMap.id ℝ E
  have hshift : ContDiff ℝ N (fun y=>f (y+b)) :=
    hf.comp (contDiff_id.add contDiff_const)
  have hh := L.iteratedFDeriv_comp_right hshift x (show (n:ℕ∞ω)≤N by exact_mod_cast hn)
  change iteratedFDeriv ℝ n (fun y=>f (a • y+b)) x = _ at hh
  rw [iteratedFDeriv_comp_add_right] at hh
  rw [hh]
  ext v
  change iteratedFDeriv ℝ n f (a • x+b) (fun i=>a • v i) =
    a^n • iteratedFDeriv ℝ n f (a • x+b) v
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- For a genuine C^N function, all affine pullback jets are jointly
continuous through order N, with no extra mixed regularity premise. -/
theorem affine_jet_joint_continuous {N : ℕ} (f : E→F) (hf : ContDiff ℝ N f)
    (n : ℕ) (hn : n≤N) :
    Continuous (fun z : (ℝ×E)×E =>
      iteratedFDeriv ℝ n (fun y=>f (z.1.1 • y+z.1.2)) z.2) := by
  have hjet : Continuous (iteratedFDeriv ℝ n f) :=
    continuous_iff_continuousAt.mpr (fun x=>hf.contDiffAt.continuousAt_iteratedFDeriv
      (by exact_mod_cast hn))
  have heq : (fun z : (ℝ×E)×E =>
      iteratedFDeriv ℝ n (fun y=>f (z.1.1 • y+z.1.2)) z.2) =
      (fun z => z.1.1^n • iteratedFDeriv ℝ n f (z.1.1 • z.2+z.1.2)) := by
    funext z
    exact affine_iteratedFDeriv f hf _ _ _ n hn
  rw [heq]
  exact (continuous_fst.fst.pow n).smul (hjet.comp
    ((continuous_fst.fst.smul continuous_snd).add continuous_fst.snd))

/-- Compact-uniform continuity of actual affine jets requires only C^N. -/
theorem affine_jet_uniform_continuity [FiniteDimensional ℝ E]
    {N : ℕ} (f : E→F) (hf : ContDiff ℝ N f) {K : Set E} (hK : IsCompact K)
    (a : ℝ×E) (n : ℕ) (hn : n≤N) :
    ∀ ε:ℝ,0<ε → ∀ᶠ b in 𝓝 a,∀ x∈K,
      ‖iteratedFDeriv ℝ n (fun y=>f (b.1 • y+b.2)) x-
        iteratedFDeriv ℝ n (fun y=>f (a.1 • y+a.2)) x‖<ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let J := fun b : ℝ×E => fun x : K =>
    iteratedFDeriv ℝ n (fun y=>f (b.1 • y+b.2)) (x:E)
  have hJ : Continuous (fun z : (ℝ×E)×K => J z.1 z.2) :=
    (affine_jet_joint_continuous f hf n hn).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hU := Continuous.tendstoUniformly J hJ a
  intro ε hε
  filter_upwards [(Metric.tendstoUniformly_iff.mp hU) ε hε] with b hb
  intro x hx
  simpa only [J,dist_eq_norm,norm_sub_rev] using hb ⟨x,hx⟩

end RadialPower.Transport
