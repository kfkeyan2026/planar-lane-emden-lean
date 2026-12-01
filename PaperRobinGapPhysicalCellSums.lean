import PaperRobinGapAmplitudeRatio

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
noncomputable section
open Filter
open scoped Topology BigOperators
namespace PlanarArxiv.RobinGap
open Concentration

/-- At the same exponents the single-cell observable and its amplitude
cancel between the reference solution and every peak of the given solution. -/
theorem physical_gap_of_cell_sums {k:ℕ} (p q E M G Jg:ℕ→ℝ) (L J:Fin k→ℕ→ℝ) (Δ:Fin k→ℝ)
    (hp:Tendsto p atTop atTop) (hq:Tendsto q atTop atTop)
    (hL:∀i,Tendsto (fun n=>L i n-G n) atTop (𝓝 (2*Real.pi*Δ i)))
    {b j:ℝ} (hb:0<b) (hj:0<j)
    (hB:Tendsto (fun n=>cellAmplitudeProduct (p n) (q n) (G n)) atTop (𝓝 b))
    (hg:Tendsto Jg atTop (𝓝 j))
    (hJ:∀i,Tendsto (fun n=>P (p n) (q n)*(J i n-Jg n)) atTop (𝓝 0))
    (hE:Tendsto (fun n=>P (p n) (q n)*(p n*E n-∑i,cellAmplitudeProduct (p n) (q n) (L i n)*J i n)) atTop (𝓝 0))
    (hM:Tendsto (fun n=>P (p n) (q n)*(p n*M n-cellAmplitudeProduct (p n) (q n) (G n)*Jg n)) atTop (𝓝 0))
    (hmin:Tendsto (fun n=>P (p n) (q n)*M n) atTop (𝓝 atomMass)):
    Tendsto (fun n=>(P (p n) (q n))^2*(E n-(k:ℝ)*M n)) atTop
      (𝓝 (64*Real.pi^2*Real.exp 1*(∑i,Δ i))):=by
  let H:=fun n=>P (p n) (q n)
  let B:=fun n=>cellAmplitudeProduct (p n) (q n) (G n)
  let A:=fun i n=>cellAmplitudeProduct (p n) (q n) (L i n)
  have hHt:Tendsto H atTop atTop:=PlanarPDE.EnergyBoundary.harmonic_parameter_tendsto hp hq
  have unscale {x:ℕ→ℝ} (hx:Tendsto (fun n=>H n*x n) atTop (𝓝 0)):Tendsto x atTop (𝓝 0):=by
    have hh:=hx.mul (tendsto_inv_atTop_zero.comp hHt)
    rw [mul_zero] at hh
    exact hh.congr' ((hHt.eventually_gt_atTop 0).mono (fun n hn=>by change H n*x n*(H n)⁻¹=x n;field_simp [hn.ne']))
  have hJi (i:Fin k):Tendsto (J i) atTop (𝓝 j):=by
    have hh:=(unscale (hJ i)).add hg
    simpa only [sub_add_cancel,zero_add] using hh
  have hPM:Tendsto (fun n=>p n*M n) atTop (𝓝 (b*j)):=by
    simpa only [sub_add_cancel,zero_add] using (unscale hM).add (hB.mul hg)
  have hB₀ n:B n≠0:=by
    dsimp only [B,cellAmplitudeProduct,RadialPower.ProjectionCell.amplitudeU,RadialPower.ProjectionCell.amplitudeV]
    positivity
  have hcell (i:Fin k):Tendsto (fun n=>H n*(A i n*J i n-B n*Jg n)) atTop (𝓝 ((b*j)*(8*Real.pi*Δ i))):=by
    have hh:=hB.mul (((matched_amplitude_ratio_limit hp hq (hL i)).mul (hJi i)).add (hJ i))
    rw [add_zero] at hh
    have hnum:b*((8*Real.pi*Δ i)*j)=(b*j)*(8*Real.pi*Δ i):=by ring
    rw [hnum] at hh
    apply hh.congr'
    filter_upwards with n
    change B n*(H n*(A i n/B n-1)*J i n+H n*(J i n-Jg n))=_
    field_simp [hB₀ n]
    ring
  have hsum:Tendsto (fun n=>∑i,H n*(A i n*J i n-B n*Jg n)) atTop
      (𝓝 ((b*j)*(8*Real.pi*(∑i,Δ i)))):=by
    simpa only [Finset.mul_sum] using tendsto_finsetSum Finset.univ (fun i _=>hcell i)
  have hd:Tendsto (fun n=>H n*(p n*E n-(k:ℝ)*(p n*M n))) atTop
      (𝓝 ((b*j)*(8*Real.pi*(∑i,Δ i)))):=by
    have hh:=(hE.add hsum).sub (hM.const_mul (k:ℝ))
    simp only [zero_add,mul_zero,sub_zero] at hh
    apply hh.congr'
    filter_upwards with n
    change H n*(p n*E n-∑i,A i n*J i n)+(∑i,H n*(A i n*J i n-B n*Jg n))-
      (k:ℝ)*(H n*(p n*M n-B n*Jg n))=_
    simp only [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hquot:=hd.div hPM (mul_pos hb hj).ne'
  rw [mul_div_cancel_left₀ _ (mul_pos hb hj).ne'] at hquot
  have hh:=hmin.mul hquot
  have hc:atomMass*(8*Real.pi*(∑i,Δ i))=64*Real.pi^2*Real.exp 1*(∑i,Δ i):=by unfold atomMass;ring
  rw [hc] at hh
  apply hh.congr'
  filter_upwards [hPM.eventually_ne (mul_pos hb hj).ne'] with n hn
  change H n*M n*(H n*(p n*E n-(k:ℝ)*(p n*M n))/(p n*M n))=(H n)^2*(E n-(k:ℝ)*M n)
  field_simp [hn, left_ne_zero_of_mul hn,right_ne_zero_of_mul hn]


end PlanarArxiv.RobinGap
