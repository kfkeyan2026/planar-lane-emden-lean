import ConstructedNondegenerateWeakDuality

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal ContDiff
namespace RadialPower.Nondegenerate
open ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem ae_zero_of_smooth_pairing {Ω:Set E} (hΩ:IsOpen Ω)
    {f:E→ℝ} (hf:MemLp f 2 (volume.restrict Ω))
    (htest:∀φ:E→ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆Ω →
      (∫x in Ω,φ x*f x)=0) : f=ᵐ[volume.restrict Ω]0 := by
  change ∀ᵐ x ∂volume.restrict Ω, f x = 0
  rw [ae_restrict_iff' hΩ.measurableSet]
  apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
  · exact locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable (by norm_num))
  · intro φ hφ hc hs
    have hz:∀x,x∉Ω → φ x • f x=0:=by
      intro x hx
      have hp:φ x=0:=by
        by_contra hn
        exact hx (hs (subset_tsupport _ hn))
      rw [hp,zero_smul]
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    simpa only [smul_eq_mul] using htest φ hφ hc hs

/-- Solvability of the actual nonsymmetric system for smooth data excludes
every H01 weak kernel element by true variational duality and test density.
No continuity or boundedness of the weak kernel representatives is assumed. -/
theorem weak_coupled_kernel_zero_of_smooth_solvability {Ω:Set E} (hΩ:IsOpen Ω)
    {a b:E→ℝ}
    (hsol:∀F G:E→ℝ,ContDiff ℝ ∞ F → HasCompactSupport F →
      ContDiff ℝ ∞ G → HasCompactSupport G →
      ∃U V:E→ℝ,IsH01Poisson Ω (fun x=>a x*V x+F x) U ∧
        IsH01Poisson Ω (fun x=>b x*U x+G x) V)
    {u v:E→ℝ} (hu:IsH01Poisson Ω (fun x=>a x*v x) u)
    (hv:IsH01Poisson Ω (fun x=>b x*u x) v) :
    u=ᵐ[volume.restrict Ω]0 ∧ v=ᵐ[volume.restrict Ω]0 := by
  have huLp:MemLp u 2 (volume.restrict Ω):=(DeGiorgi.MemW1p.someWitness hu.1.1).memLp
  have hvLp:MemLp v 2 (volume.restrict Ω):=(DeGiorgi.MemW1p.someWitness hv.1.1).memLp
  constructor
  · apply ae_zero_of_smooth_pairing hΩ huLp
    intro φ hφ hc _hs
    obtain ⟨U,V,hU,hV⟩:=hsol 0 φ contDiff_const (by simp [HasCompactSupport]) hφ hc
    have hφLp:MemLp φ 2 (volume.restrict Ω):=
      (hφ.continuous.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
    have hh:=weak_coupled_kernel_forcing_orthogonal hu hv hU hV
      (by simp only [Pi.zero_apply,zero_mul]; exact integrable_zero _ _ _)
      (hφLp.integrable_mul huLp)
    simpa only [Pi.zero_apply,zero_mul,integral_zero,add_zero] using hh
  · apply ae_zero_of_smooth_pairing hΩ hvLp
    intro φ hφ hc _hs
    obtain ⟨U,V,hU,hV⟩:=hsol φ 0 hφ hc contDiff_const (by simp [HasCompactSupport])
    have hφLp:MemLp φ 2 (volume.restrict Ω):=
      (hφ.continuous.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
    have hh:=weak_coupled_kernel_forcing_orthogonal hu hv hU hV
      (hφLp.integrable_mul hvLp)
      (by simp only [Pi.zero_apply,zero_mul]; exact integrable_zero _ _ _)
    simpa only [Pi.zero_apply,zero_mul,integral_zero,zero_add] using hh

end RadialPower.Nondegenerate
