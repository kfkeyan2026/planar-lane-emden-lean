import DiskEndpointInnerActualTail

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner

theorem compact_parameter_uniform_envelope {τ : ℕ → ℝ} {T : ℝ}
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hg : ∀r≥0,0 ≤ g r)
    (hτ : ∀ᶠn in atTop,τ n∈Icc 0 T)
    (hsub : ∀j : ℕ → ℕ,Tendsto j atTop atTop → ∀σ∈Icc 0 T,
      Tendsto (τ ∘ j) atTop (𝓝 σ) → ∃C : ℝ,0 < C ∧
        ∀ᶠn in atTop,∀r≥0,f (j n) r ≤ C*g r) :
    ∃C : ℝ,0 < C ∧ ∀ᶠn in atTop,∀r≥0,f n r ≤ C*g r := by
  classical
  suffices hh : ∃C : ℝ,0 < C ∧ ∃N : ℕ,∀n≥N,∀r≥0,f n r ≤ C*g r by
    obtain ⟨C,hC,N,hbound⟩ := hh
    exact ⟨C,hC,eventually_atTop.2 ⟨N,hbound⟩⟩
  by_contra hn
  push Not at hn
  choose j hj r hr hbad using fun n : ℕ => hn ((n:ℝ)+1) (by positivity) n
  have hjt : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  have hjmem : ∀ᶠn in atTop,τ (j n)∈Icc 0 T := hjt.eventually hτ
  obtain ⟨σ,hσ,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq' hjmem.frequently
  obtain ⟨C,_hC,hbound⟩ := hsub (j ∘ φ) (hjt.comp hφ.tendsto_atTop) σ hσ hlim
  have hnlim : Tendsto (fun n => (φ n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  obtain ⟨n,hbn,hcn⟩ := (hbound.and (hnlim.eventually_ge_atTop C)).exists
  have hle := (hbn (r (φ n)) (hr (φ n))).trans
    (mul_le_mul_of_nonneg_right hcn (hg (r (φ n)) (hr (φ n))))
  exact (not_lt_of_ge hle) (hbad (φ n))

/-- One common actual source envelope for the original arbitrary path.
No convergence of its central parameters is required. -/
theorem actual_uniform_source_envelope (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop) :
    ∃C : ℝ,0 < C ∧ ∀ᶠn in atTop,∀r≥0,
      powerSource (exponentQ (z n)) (centralZ (z n) r) ≤ C*(1+r)^(-(3:ℝ)) := by
  apply compact_parameter_uniform_envelope (T:=8)
    (fun r hr0 => Real.rpow_nonneg (by linarith) _)
    ((actual_central_tau_eventually_bounded z hp hq hr).mono fun _ hn => ⟨hn.1.le,hn.2.le⟩)
  intro j hj σ hσ ht
  exact actual_source_envelope (z ∘ j) (hp.comp hj) (hq.comp hj) (hr.comp hj) hσ.1 ht

theorem actual_logarithmic_tail_tight (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop) :
    ∀ε>0,∃R≥1,∀ᶠn in atTop,
      (∫r in Ioi R,radialSourceWeight r*powerSource (exponentQ (z n)) (centralZ (z n) r)) < ε := by
  obtain ⟨C,hC,hbound⟩ := actual_uniform_source_envelope z hp hq hr
  have hi := radial_source_decay_integrable (by norm_num : (2:ℝ)<3) hC.le
  intro ε hε
  have ht : Tendsto (fun R : ℝ => ∫r in Ioi R,radialSourceWeight r*(C*(1+r)^(-(3:ℝ))))
      atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id
  obtain ⟨R,hR,hsmall⟩ := ((eventually_ge_atTop (1:ℝ)).and (ht.eventually (gt_mem_nhds hε))).exists
  refine ⟨R,hR,?_⟩
  filter_upwards [hbound] with n hn
  have hfi := weighted_source_integrable (by norm_num : (2:ℝ)<3) hC.le
    (actual_source_continuous (z n)) (fun r _ => powerSource_nonneg _ _) hn
  apply lt_of_le_of_lt (integral_mono_ae
    (hfi.mono_set (Ioi_subset_Ioi (zero_le_one.trans hR)))
    (hi.mono_set (Ioi_subset_Ioi (zero_le_one.trans hR))) ?_) hsmall
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hrR
  have hr0 : 0 ≤ r := (zero_le_one.trans hR).trans hrR.le
  exact mul_le_mul_of_nonneg_left (hn r hr0) (radialSourceWeight_nonneg hr0)

end DiskEndpointInner
