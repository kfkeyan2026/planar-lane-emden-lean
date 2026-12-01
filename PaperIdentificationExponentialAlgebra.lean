import PaperIdentificationExponentialScale

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace PlanarArxiv.Multicore

/-- An actual scalar error has one positive exponential rate and one
constant before the sequence index is selected. -/
def ExpSmall (p f:ℕ→ℝ) : Prop :=
  ∃c>0,∃C>0,∀ᶠn in atTop,|f n|≤C*Real.exp (-c*p n)

theorem ExpSmall.zero (p:ℕ→ℝ) : ExpSmall p (fun _=>0) :=
  ⟨1,zero_lt_one,1,zero_lt_one,Eventually.of_forall (fun _=>by
    rw [abs_zero,one_mul]
    exact (Real.exp_pos _).le)⟩

theorem ExpSmall.congr {p f g:ℕ→ℝ} (h:ExpSmall p f) (he:∀ᶠn in atTop,f n=g n) :
    ExpSmall p g := by
  obtain ⟨c,hc,C,hC,hb⟩:=h
  refine ⟨c,hc,C,hC,?_⟩
  filter_upwards [hb,he] with n hn he
  rwa [←he]

theorem ExpSmall.mono {p f g:ℕ→ℝ} (h:ExpSmall p f)
    (he:∀ᶠn in atTop,|g n|≤|f n|) : ExpSmall p g := by
  obtain ⟨c,hc,C,hC,hb⟩:=h
  exact ⟨c,hc,C,hC,hb.and he |>.mono (fun _ hn=>hn.2.trans hn.1)⟩

theorem ExpSmall.of_le {p f g:ℕ→ℝ} (h:ExpSmall p g)
    (he:∀ᶠn in atTop,|f n|≤g n) : ExpSmall p f :=
  h.mono (he.mono (fun _ hn=>hn.trans (le_abs_self _)))

theorem ExpSmall.abs {p f:ℕ→ℝ} (hf:ExpSmall p f) : ExpSmall p (fun n=>|f n|) := by
  apply hf.mono
  exact Eventually.of_forall (fun _=>by simp)

theorem ExpSmall.add {p f g:ℕ→ℝ} (hp:Tendsto p atTop atTop)
    (hf:ExpSmall p f) (hg:ExpSmall p g) : ExpSmall p (fun n=>f n+g n) := by
  obtain ⟨c,hc,C,hC,hf⟩:=hf
  obtain ⟨d,hd,D,hD,hg⟩:=hg
  refine ⟨min c d,lt_min hc hd,C+D,by positivity,?_⟩
  filter_upwards [hf,hg,hp.eventually_ge_atTop 0] with n hf hg hpn
  have hce:Real.exp (-c*p n)≤Real.exp (-min c d*p n):=by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left c d) hpn]
  have hde:Real.exp (-d*p n)≤Real.exp (-min c d*p n):=by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right c d) hpn]
  calc
    _ ≤ |f n|+|g n| := abs_add_le _ _
    _ ≤ C*Real.exp (-c*p n)+D*Real.exp (-d*p n) := add_le_add hf hg
    _ ≤ C*Real.exp (-min c d*p n)+D*Real.exp (-min c d*p n) :=
      add_le_add (mul_le_mul_of_nonneg_left hce hC.le) (mul_le_mul_of_nonneg_left hde hD.le)
    _ = _ := by ring

theorem ExpSmall.neg {p f:ℕ→ℝ} (hf:ExpSmall p f) : ExpSmall p (fun n=>-f n) := by
  apply hf.mono
  exact Eventually.of_forall (fun _=>by simp)

theorem ExpSmall.sub {p f g:ℕ→ℝ} (hp:Tendsto p atTop atTop)
    (hf:ExpSmall p f) (hg:ExpSmall p g) : ExpSmall p (fun n=>f n-g n) := by
  simpa only [sub_eq_add_neg] using hf.add hp hg.neg

theorem ExpSmall.mul_bounded {p f g:ℕ→ℝ} (hf:ExpSmall p f)
    {B:ℝ} (hB:0<B) (hg:∀ᶠn in atTop,|g n|≤B) : ExpSmall p (fun n=>g n*f n) := by
  obtain ⟨c,hc,C,hC,hf⟩:=hf
  refine ⟨c,hc,B*C,by positivity,?_⟩
  filter_upwards [hf,hg] with n hf hg
  rw [abs_mul]
  calc
    _ ≤ B*(C*Real.exp (-c*p n)) := mul_le_mul hg hf (abs_nonneg _) hB.le
    _ = _ := by ring

theorem ExpSmall.mul_tendsto {p f g:ℕ→ℝ} {g₀:ℝ} (hf:ExpSmall p f)
    (hg:Tendsto g atTop (𝓝 g₀)) : ExpSmall p (fun n=>g n*f n) := by
  apply hf.mul_bounded (show 0 < |g₀|+1 by positivity)
  have ht:=(continuous_abs.tendsto g₀).comp hg
  exact (ht.eventually (gt_mem_nhds (show |g₀| < |g₀|+1 by linarith))).mono (fun _ hn=>hn.le)

theorem ExpSmall.mul_p {p f:ℕ→ℝ} (hp:Tendsto p atTop atTop)
    (hf:ExpSmall p f) : ExpSmall p (fun n=>p n*f n) := by
  obtain ⟨c,hc,C,hC,hf⟩:=hf
  have ht:Tendsto (fun n=>p n*Real.exp (-(c/2)*p n)) atTop (𝓝 0):=by
    simpa only [Real.rpow_one,Function.comp_def] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (c/2) (by positivity)).comp hp
  refine ⟨c/2,by positivity,C,hC,?_⟩
  filter_upwards [hf,hp.eventually_ge_atTop 0,ht.eventually (gt_mem_nhds zero_lt_one)] with n hf hpn hn
  rw [abs_mul,abs_of_nonneg hpn]
  calc
    _ ≤ p n*(C*Real.exp (-c*p n)) := mul_le_mul_of_nonneg_left hf hpn
    _ = C*(p n*Real.exp (-(c/2)*p n))*Real.exp (-(c/2)*p n) := by
      have he:Real.exp (-c*p n)=Real.exp (-(c/2)*p n)*Real.exp (-(c/2)*p n):=by
        rw [←Real.exp_add]
        congr 1
        ring
      rw [he]
      ring
    _ ≤ C*Real.exp (-(c/2)*p n) := by
      nlinarith [mul_le_mul_of_nonneg_left hn.le (mul_nonneg hC.le (Real.exp_pos (-(c/2)*p n)).le)]

theorem ExpSmall.finset_sum {ι:Type*} (F:Finset ι) {p:ℕ→ℝ} (hp:Tendsto p atTop atTop)
    (f:ι→ℕ→ℝ) (hf:∀i∈F,ExpSmall p (f i)) : ExpSmall p (fun n=>∑i∈F,f i n) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using ExpSmall.zero p
  | @insert i F hi ih =>
    simpa only [Finset.sum_insert hi] using (hf i (Finset.mem_insert_self _ _)).add hp
      (ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj)))

theorem ExpSmall.tendsto_zero {p f:ℕ→ℝ} (hp:Tendsto p atTop atTop) (hf:ExpSmall p f) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨c,hc,C,_hC,hb⟩:=hf
  have ht:Tendsto (fun n=>Real.exp (-c*p n)) atTop (𝓝 0):=
    Real.tendsto_exp_atBot.comp (hp.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs] using
    squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) hb (by simpa using ht.const_mul C)

end PlanarArxiv.Multicore
