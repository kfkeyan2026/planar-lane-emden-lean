import PaperMorseFiniteDirections
import Mathlib.Topology.Compactness.Compact

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Filter Set Metric
open scoped Topology InnerProductSpace BigOperators
namespace PlanarArxiv.MorseDirections

variable {ι:Type*} [Fintype ι]

def finiteGramForm (B:ι→ι→ℝ) (x:ι→ℝ):ℝ:=∑i,∑j,x i*x j*B i j

/-- Strict negativity on a fixed finite-dimensional coefficient space
persists under entrywise convergence. The physical ambient space may vary. -/
theorem eventually_negative_gram (B:ℕ→ι→ι→ℝ) (L:ι→ι→ℝ)
    (hB:∀i j,Tendsto (fun n=>B n i j) atTop (𝓝 (L i j)))
    (hL:∀x:ι→ℝ,x≠0→finiteGramForm L x<0):
    ∀ᶠn in atTop,∀x:ι→ℝ,x≠0→finiteGramForm (B n) x<0:=by
  let Q:=fun z:(ι→ι→ℝ)×(ι→ℝ)=>finiteGramForm z.1 z.2
  have hc:Continuous Q:=by unfold Q finiteGramForm;fun_prop
  have hu:∀ᶠY in 𝓝 L,∀x∈sphere (0:ι→ℝ) 1,finiteGramForm Y x<0:=by
    apply (isCompact_sphere (0:ι→ℝ) 1).eventually_forall_of_forall_eventually
    intro x hx
    have hnorm:‖x‖=1:=by simpa only [mem_sphere,dist_zero_right] using hx
    exact hc.continuousAt (gt_mem_nhds (hL x (by intro h;rw [h,norm_zero] at hnorm;exact zero_ne_one hnorm)))
  have hb:Tendsto B atTop (𝓝 L):=tendsto_pi_nhds.mpr (fun i=>tendsto_pi_nhds.mpr (hB i))
  filter_upwards [hb hu] with n hn x hx
  have hpos:0<‖x‖:=norm_pos_iff.mpr hx
  have hs:‖x‖⁻¹ • x∈sphere (0:ι→ℝ) 1:=by
    simp [norm_smul,hpos.ne']
  have hd:=hn _ hs
  have hscale:finiteGramForm (B n) (‖x‖⁻¹ • x)=‖x‖⁻¹^2*finiteGramForm (B n) x:=by
    simp only [finiteGramForm,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hscale] at hd
  exact neg_of_mul_neg_right hd (sq_nonneg _)

theorem physical_negative_dimension_of_gram_limit
    {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F:ℕ→H→L[ℝ]H) (s:ℕ→ι→H) (L:ι→ι→ℝ)
    (hB:∀i j,Tendsto (fun n=>inner ℝ (F n (s n i)) (s n j)) atTop (𝓝 (L i j)))
    (hL:∀x:ι→ℝ,x≠0→finiteGramForm L x<0):
    ∀ᶠn in atTop,Fintype.card ι∈PaperRelativeIndex.negativeDimensions (fun x=>inner ℝ (F n x) x):=by
  classical
  filter_upwards [eventually_negative_gram _ L hB hL] with n hn
  let T:(ι→ℝ)→ₗ[ℝ]H:={
    toFun:=fun x=>∑i,x i • s n i
    map_add':=by intro x y;simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul':=by intro a x;simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]}
  let q:=finiteGramForm (fun i j=>inner ℝ (F n (s n i)) (s n j))
  have hq:∀x,inner ℝ (F n (T x)) (T x)=q x:=by
    intro x
    simp only [T,q,finiteGramForm,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,
      sum_inner,inner_sum,inner_smul_left,inner_smul_right,RCLike.conj_to_real]
    simp_rw [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hm:Fintype.card ι∈PaperRelativeIndex.negativeDimensions q:=
    ⟨⊤,fun x _ hx=>hn x hx,by simp⟩
  exact PaperRelativeIndex.negativeDimensions_subset_of_le q _ T (by simp) (fun x=>(hq x).le) hm

end PlanarArxiv.MorseDirections
