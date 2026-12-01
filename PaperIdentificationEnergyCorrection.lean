import PaperIdentificationAmplitudeProduct
import PaperRobinGapAtomicTests

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarArxiv.Multicore
open RobinGap Concentration RadialPower RadialPower.ProjectionCell RadialPower.ReducedEquations RadialPower.Matching

theorem harmonic_log_adjustment (p κ:ℝ) (hp:0<p) (hk:0<κ):
    2*Real.log (P p (κ*p))/P p (κ*p)-
      (Real.log p/(κ*p)+Real.log p/p)=2*Real.log (endpointExponentRatio κ)/P p (κ*p):=by
  have hR:0<endpointExponentRatio κ:=(endpointExponentRatio_bounds hk).1
  have he:P p (κ*p)=endpointExponentRatio κ*p:=(endpointExponent_eq hp hk).symm
  rw [he,Real.log_mul hR.ne' hp.ne']
  set r:=endpointExponentRatio κ
  have hbal:r*(1+κ)=2*κ:=by dsimp [r,endpointExponentRatio];field_simp
  field_simp [hR.ne',hk.ne',hp.ne']
  linear_combination -Real.log p*hbal

/-- The first logarithmic energy correction for a finite-index cell sum.
Only the estimates for its actual energy observables enter. -/
theorem cell_sum_log_energy_correction {N:ℕ} [NeZero N] {k₀ k₁ H:ℝ}
    (hk₀:0<k₀) (hk:k₀≤k₁) (hH:0≤H)
    (p κ E:ℕ→ℝ) (ell J:Fin N→ℕ→ℝ) (hpt:Tendsto p atTop atTop)
    (hr:∀n,κ n∈Icc k₀ k₁) (hell:∀ᶠn in atTop,∀i,|ell i n|≤H)
    {t:ℝ} (hκ:Tendsto κ atTop (𝓝 t)) (ht:0<t)
    (hJ:∃C>0,∀ᶠn in atTop,∀i,|J i n-2*Real.pi*radialB (κ n)|≤C/p n)
    (hE:∃C>0,∀ᶠn in atTop,|p n*E n-(∑i,cellAmplitudeProduct (p n) (κ n*p n)
      (p n*concentrationRate (κ n)+ell i n)*J i n)|≤C/p n):
    ∃C>0,∀ᶠn in atTop,|P (p n) (κ n*p n)*E n/(atomMass*(N:ℝ))-
      (1-2*Real.log (P (p n) (κ n*p n))/P (p n) (κ n*p n))|≤C/P (p n) (κ n*p n):=by
  classical
  obtain ⟨CA,hCA,hAB⟩:=matched_product_log_correction hk₀ hk hH
  obtain ⟨CJ,hCJ,hJ⟩:=hJ
  obtain ⟨CE,hCE,hE⟩:=hE
  let R n:=endpointExponentRatio (κ n)
  let ex n:=P (p n) (κ n*p n)
  let f n:=1-Real.log (p n)/(κ n*p n)-Real.log (p n)/p n
  let A i n:=cellAmplitudeProduct (p n) (κ n*p n) (p n*concentrationRate (κ n)+ell i n)
  have hR n:=endpointExponentRatio_bounds (hk₀.trans_le (hr n).1)
  have hRt:Tendsto R atTop (𝓝 (endpointExponentRatio t)):=by
    unfold R endpointExponentRatio
    exact (tendsto_const_nhds.mul hκ).div (tendsto_const_nhds.add hκ) (by positivity)
  have hlog:∀ᶠn in atTop,|Real.log (R n)|≤|Real.log (endpointExponentRatio t)|+1:=
    ((hRt.log (endpointExponentRatio_bounds ht).1.ne').abs.eventually
      (gt_mem_nhds (lt_add_of_pos_right _ zero_lt_one))).mono fun _ h=>h.le
  have hlogp:Tendsto (fun n=>Real.log (p n)/p n) atTop (𝓝 0):=by
    have hh:Tendsto (fun t:ℝ=>Real.log t/t) atTop (𝓝 0):=by
      simpa only [pow_one,one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hh.comp hpt
  have hf:Tendsto f atTop (𝓝 1):=by
    have hh:=((tendsto_const_nhds (x:=(1:ℝ))).sub (hlogp.div hκ ht.ne')).sub hlogp
    simp only [zero_div,sub_zero] at hh
    apply hh.congr'
    filter_upwards with n
    change 1-(Real.log (p n)/p n)/(κ n)-Real.log (p n)/p n=_
    dsimp only [f]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hf':∀ᶠn in atTop,|f n|≤2:=(hf.abs.eventually (gt_mem_nhds (by norm_num: |(1:ℝ)|<2))).mono fun _ hh=>hh.le
  let B:=2*CJ+8*Real.pi
  let K:=CA*B+Real.exp 1*2*(2*CJ)
  have hN:0<(N:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let C:=(2*CE+(N:ℝ)*K)/(atomMass*(N:ℝ))
  have hC:0<C:=by dsimp [C,K,B];positivity [atomMass_pos]
  refine ⟨2*C+2*(|Real.log (endpointExponentRatio t)|+1),by positivity,?_⟩
  filter_upwards [hpt.eventually hAB,hell,hJ,hE,hpt.eventually_ge_atTop 1,hlog,hf'] with n hAB hell hJ hE hp hlog hf
  have hp₀:=zero_lt_one.trans_le hp
  have hkκ:=hk₀.trans_le (hr n).1
  have he:ex n=R n*p n:=(endpointExponent_eq hp₀ hkκ).symm
  have hex:0<ex n:=he ▸ mul_pos (hR n).1 hp₀
  have hzero:R n*(2*Real.pi*radialB (κ n))=8*Real.pi:=by
    have hh:=endpointExponentRatio_radialB hkκ
    change R n*radialB (κ n)=4 at hh
    linear_combination 2*Real.pi*hh
  have cell (i:Fin N):|R n*(A i n*J i n)-atomMass*f n|≤K/p n:=by
    have hD:|R n*J i n-8*Real.pi|≤2*CJ/p n:=by
      rw [←hzero,←mul_sub,abs_mul,abs_of_pos (hR n).1]
      exact (mul_le_mul (hR n).2 (hJ i) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    have hJB:|R n*J i n|≤B:=by
      calc
        _=|(R n*J i n-8*Real.pi)+8*Real.pi|:=by rw [sub_add_cancel]
        _≤|R n*J i n-8*Real.pi|+|8*Real.pi|:=abs_add_le _ _
        _≤B:=by
          rw [abs_of_nonneg (by positivity : 0≤8*Real.pi)]
          exact add_le_add (hD.trans (div_le_self (by positivity) hp)) le_rfl
    have hA:|A i n-Real.exp 1*f n|≤CA/p n:=hAB (κ n) (hr n) (ell i n) (hell i)
    have heq:R n*(A i n*J i n)-atomMass*f n=
        (A i n-Real.exp 1*f n)*(R n*J i n)+(Real.exp 1*f n)*(R n*J i n-8*Real.pi):=by unfold atomMass;ring
    rw [heq]
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_of_pos (Real.exp_pos _)]
    rw [←abs_mul (R n) (J i n)]
    exact (add_le_add (mul_le_mul hA hJB (abs_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left hf (Real.exp_pos 1).le) hD (abs_nonneg _) (by positivity))).trans_eq (by dsimp [K];ring)
  have htotal:|ex n*E n-atomMass*(N:ℝ)*f n|≤(2*CE+(N:ℝ)*K)/p n:=by
    have hS:=Finset.abs_sum_le_sum_abs (fun i:Fin N=>R n*(A i n*J i n)-atomMass*f n) Finset.univ
    have hb:|∑i:Fin N,(R n*(A i n*J i n)-atomMass*f n)|≤(N:ℝ)*(K/p n):=by
      exact hS.trans ((Finset.sum_le_sum (fun i _=>cell i)).trans_eq (by simp))
    have heq:ex n*E n-atomMass*(N:ℝ)*f n=R n*(p n*E n-∑i,A i n*J i n)+
      ∑i:Fin N,(R n*(A i n*J i n)-atomMass*f n):=by
      rw [he,Finset.sum_sub_distrib,←Finset.mul_sum];simp;ring
    rw [heq]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (hR n).1]
    exact (add_le_add (mul_le_mul (hR n).2 hE (abs_nonneg _) (by norm_num)) hb).trans_eq (by ring)
  have hd:0<atomMass*(N:ℝ):=mul_pos atomMass_pos hN
  have hmain:|ex n*E n/(atomMass*(N:ℝ))-f n|≤C/p n:=by
    rw [show ex n*E n/(atomMass*(N:ℝ))-f n=(ex n*E n-atomMass*(N:ℝ)*f n)/(atomMass*(N:ℝ)) by field_simp [atomMass_pos.ne',hN.ne'],abs_div,abs_of_pos hd]
    exact (div_le_div_of_nonneg_right htotal hd.le).trans_eq (by dsimp [C];ring)
  have hsize:C/p n≤2*C/ex n:=by
    apply (le_div_iff₀ hex).mpr
    rw [he]
    calc
      C/p n*(R n*p n)=R n*C:=by field_simp
      _≤2*C:=mul_le_mul_of_nonneg_right (hR n).2 hC.le
  have hadj:=harmonic_log_adjustment (p n) (κ n) hp₀ hkκ
  change 2*Real.log (ex n)/ex n-(Real.log (p n)/(κ n*p n)+Real.log (p n)/p n)=2*Real.log (R n)/ex n at hadj
  have eq:ex n*E n/(atomMass*(N:ℝ))-(1-2*Real.log (ex n)/ex n)=
      (ex n*E n/(atomMass*(N:ℝ))-f n)+2*Real.log (R n)/ex n:=by dsimp [f];linarith
  change |ex n*E n/(atomMass*(N:ℝ))-(1-2*Real.log (ex n)/ex n)|≤_
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_mul,abs_of_pos hex,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (add_le_add (hmain.trans hsize) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num)) hex.le)).trans_eq (by ring)

end PlanarArxiv.Multicore
