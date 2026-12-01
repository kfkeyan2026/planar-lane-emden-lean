import TransportLogTailBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.Transport

theorem negativeLogTail_source_remainder (f₀ f₁ g : ℝ → ℝ) (h r : ℝ)
    (hi₀ : IntegrableOn (fun t => t*Real.log (t/r)*f₀ t) (Ioi r))
    (hi₁ : IntegrableOn (fun t => t*Real.log (t/r)*f₁ t) (Ioi r))
    (hig : IntegrableOn (fun t => t*Real.log (t/r)*g t) (Ioi r)) :
    negativeLogTail (fun t => f₁ t-f₀ t-h*g t) r =
      negativeLogTail f₁ r-negativeLogTail f₀ r-h*negativeLogTail g r := by
  have he : (fun t => t*Real.log (t/r)*(f₁ t-f₀ t-h*g t)) =
      (fun t => (t*Real.log (t/r)*f₁ t-t*Real.log (t/r)*f₀ t)-h*(t*Real.log (t/r)*g t)) := by
    funext t
    ring
  unfold negativeLogTail
  have hd : IntegrableOn (fun t => t*Real.log (t/r)*f₁ t-t*Real.log (t/r)*f₀ t) (Ioi r) :=
    hi₁.sub hi₀
  rw [he,integral_sub hd (hig.const_mul h),integral_sub hi₁ hi₀,integral_const_mul]
  ring

/-- A genuine quadratic source Taylor error yields a quadratic error in
every actual radial tail derivative up to order two. -/
theorem negativeLogTail_remainder_two_jet {m : ℝ} (hm : 2 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ A D h : ℝ, 0 ≤ A → 0 ≤ D →
      ∀ f₀ f₁ g : ℝ → ℝ,
      ContinuousOn f₀ (Ici 1) → ContinuousOn f₁ (Ici 1) → ContinuousOn g (Ici 1) →
      (∀ t ≥ 1, |f₀ t| ≤ A*t^(-m) ∧ |f₁ t| ≤ A*t^(-m) ∧ |g t| ≤ A*t^(-m)) →
      (∀ t ≥ 1, |f₁ t-f₀ t-h*g t| ≤ D*h^2*t^(-m)) →
      let rem := fun r => negativeLogTail f₁ r-negativeLogTail f₀ r-h*negativeLogTail g r
      ContDiffOn ℝ 2 rem (Ioi 1) ∧ ∀ r > 1, ∀ j : ℕ, j ≤ 2 →
        |iteratedDeriv j rem r| ≤ C*D*h^2*r^(2-m-(j:ℝ)) := by
  obtain ⟨C,hC,hbound⟩ := negativeLogTail_uniform_two_jet hm
  obtain ⟨_B,_hB,hint⟩ := RadialShooting.tail_banach_power_bounds (E:=ℝ) hm
  refine ⟨C,hC,?_⟩
  intro A D h hA hD f₀ f₁ g hc₀ hc₁ hcg hb hrem
  have hsource := hbound (D*h^2) (mul_nonneg hD (sq_nonneg h))
    (fun t => f₁ t-f₀ t-h*g t) (hc₁.sub hc₀ |>.sub (hcg.const_mul h)) hrem
  have hi (f : ℝ → ℝ) (hc : ContinuousOn f (Ici 1))
      (hbf : ∀ t ≥ 1, |f t| ≤ A*t^(-m)) (r : ℝ) (hr : 1 ≤ r) :
      IntegrableOn (fun t => t*Real.log (t/r)*f t) (Ioi r) := by
    have hh := hint A hA f r hr
      ((hc.mono (fun t ht => hr.trans ht.le)).aestronglyMeasurable measurableSet_Ioi)
      (fun t ht => by simpa only [Real.norm_eq_abs] using hbf t (hr.trans ht.le))
    simpa only [smul_eq_mul] using hh.1
  have heq (r : ℝ) (hr : 1 ≤ r) :
      negativeLogTail (fun t => f₁ t-f₀ t-h*g t) r =
        negativeLogTail f₁ r-negativeLogTail f₀ r-h*negativeLogTail g r :=
    negativeLogTail_source_remainder f₀ f₁ g h r
      (hi f₀ hc₀ (fun t ht => (hb t ht).1) r hr)
      (hi f₁ hc₁ (fun t ht => (hb t ht).2.1) r hr)
      (hi g hcg (fun t ht => (hb t ht).2.2) r hr)
  refine ⟨hsource.1.congr (fun r hr => (heq r hr.le).symm),?_⟩
  intro r hr j hj
  have he : (fun r => negativeLogTail f₁ r-negativeLogTail f₀ r-h*negativeLogTail g r) =ᶠ[𝓝 r]
      negativeLogTail (fun t => f₁ t-f₀ t-h*g t) := by
    filter_upwards [Ioi_mem_nhds hr] with z hz
    exact (heq z hz.le).symm
  rw [he.iteratedDeriv_eq j]
  convert! hsource.2 r hr j hj using 1
  ring

end RadialPower.Transport
