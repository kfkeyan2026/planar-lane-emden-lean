import SignedGreenHarmonicStability

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.SignedGreen
open RadialPower.ProjectionWeak RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- L2 convergence is measured by the actual finite L2 norm, not a formal
choice of representatives. -/
theorem tendsto_toLp_of_l2Size_difference {Ω : Set E} {u : ℕ → E → ℝ} {v : E → ℝ}
    (hu : ∀ n,MemLp (u n) 2 (volume.restrict Ω))
    (hv : MemLp v 2 (volume.restrict Ω))
    (ht : Tendsto (fun n=>l2Size Ω (fun x=>u n x-v x)) atTop (𝓝 0)) :
    Tendsto (fun n=>(hu n).toLp (u n)) atTop (𝓝 (hv.toLp v)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  convert ht using 1
  funext n
  rw [← MemLp.toLp_sub (hu n) hv,Lp.norm_toLp]
  rfl

/-- A limit of genuine harmonic replacements is identified with the same
weak replacement whenever the actual lifting converges in H1 and the proposed
representative is its actual L2 limit. No zero-trace claim for the limit is
assumed: the conclusion identifies it with the independently constructed one. -/
theorem harmonic_replacements_limit_ae {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {H N K : E → ℝ} {Hs Ns : ℕ → E → ℝ}
    (hH : IsWeakHarmonic Ω H) (hs : ∀ n,IsWeakHarmonic Ω (Hs n))
    (wH : DeGiorgi.MemW1pWitness 2 H Ω) (wN : DeGiorgi.MemW1pWitness 2 N Ω)
    (ws : ∀ n,DeGiorgi.MemW1pWitness 2 (Hs n) Ω)
    (wn : ∀ n,DeGiorgi.MemW1pWitness 2 (Ns n) Ω)
    (ht : DeGiorgi.MemH01 (fun x=>H x-N x) Ω)
    (hts : ∀ n,DeGiorgi.MemH01 (fun x=>Hs n x-Ns n x) Ω)
    (hvalue : Tendsto (fun n=>l2Size Ω (fun x=>Ns n x-N x)) atTop (𝓝 0))
    (hgrad : Tendsto (fun n=>‖DeGiorgi.gradLpOfWitness (wn n)-
      DeGiorgi.gradLpOfWitness wN‖) atTop (𝓝 0))
    (hK : MemLp K 2 (volume.restrict Ω))
    (hlimit : Tendsto (fun n=>l2Size Ω (fun x=>Hs n x-K x)) atTop (𝓝 0)) :
    K =ᵐ[volume.restrict Ω] H := by
  obtain ⟨C,_hC,hb⟩ := weak_harmonic_replacement_stability hΩ hΩb
  have he (n : ℕ) := (hb (Hs n) H (Ns n) N (hs n) hH (ws n) wH (wn n) wN
    (hts n) ht).2
  have hzero : Tendsto (fun n=>l2Size Ω (fun x=>Hs n x-H x)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n=>l2Size_nonneg _ _) he
    simpa using hvalue.add (tendsto_const_nhds.mul hgrad)
  have hHlim := tendsto_toLp_of_l2Size_difference (fun n=>(ws n).memLp) wH.memLp hzero
  have hKlim := tendsto_toLp_of_l2Size_difference (fun n=>(ws n).memLp) hK hlimit
  exact (MemLp.toLp_eq_toLp_iff hK wH.memLp).mp (tendsto_nhds_unique hKlim hHlim)

end RadialPower.SignedGreen
