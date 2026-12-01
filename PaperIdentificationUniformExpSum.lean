import PaperIdentificationFiniteEnumeration

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace PlanarArxiv.Multicore

theorem finite_uniform_exponential_sum {ι X:Type*} [Fintype ι] {p:ℕ→ℝ}
    (hp:Tendsto p atTop atTop) (S:Set X) (f:ι→ℕ→X→ℝ)
    (hf:∀i,∃c>0,∃C>0,∀ᶠn in atTop,∀x∈S,|f i n x|≤C*Real.exp (-c*p n)) :
    ∃c>0,∃C>0,∀ᶠn in atTop,∀x∈S,∑i,|f i n x|≤C*Real.exp (-c*p n) := by
  classical
  choose c hc C hC hb using hf
  have hsingle (i:ι):ExpSmall p (fun n=>C i*Real.exp (-c i*p n)):=by
    refine ⟨c i,hc i,C i,hC i,Eventually.of_forall (fun n=>?_)⟩
    rw [abs_of_pos (mul_pos (hC i) (Real.exp_pos _))]
  have hsum:=ExpSmall.finset_sum Finset.univ hp (fun i n=>C i*Real.exp (-c i*p n)) (fun i _=>hsingle i)
  obtain ⟨a,ha,B,hB,hsum⟩:=hsum
  refine ⟨a,ha,B,hB,?_⟩
  filter_upwards [Filter.eventually_all.mpr hb,hsum] with n hn hsum x hx
  exact (Finset.sum_le_sum (fun i _=>hn i x hx)).trans ((le_abs_self _).trans hsum)

theorem two_uniform_exponential_bounds {X:Type*} {p:ℕ→ℝ}
    (hp:Tendsto p atTop atTop) (S:Set X) (f g:ℕ→X→ℝ)
    (hf:∃c>0,∃C>0,∀ᶠn in atTop,∀x∈S,|f n x|≤C*Real.exp (-c*p n))
    (hg:∃c>0,∃C>0,∀ᶠn in atTop,∀x∈S,|g n x|≤C*Real.exp (-c*p n)) :
    ∃c>0,∃C>0,∀ᶠn in atTop,∀x∈S,|f n x|+|g n x|≤C*Real.exp (-c*p n) := by
  have hh:=finite_uniform_exponential_sum hp S (fun b:Bool=>if b then f else g) (by
    intro b
    cases b
    · exact hg
    · exact hf)
  simpa only [Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true] using hh

theorem finite_pair_row_error {ι:Type*} [Fintype ι]
    (a b u v:ι→ℝ) (r s w z:ℝ) (hu:w=(∑i,a i)+r) (hv:z=(∑i,b i)+s) :
    |w-(∑i,u i)|+|z-(∑i,v i)|≤(∑i,(|a i-u i|+|b i-v i|))+(|r|+|s|) := by
  classical
  have he₁:w-(∑i,u i)=(∑i,(a i-u i))+r:=by rw [hu,Finset.sum_sub_distrib]; ring
  have he₂:z-(∑i,v i)=(∑i,(b i-v i))+s:=by rw [hv,Finset.sum_sub_distrib]; ring
  rw [he₁,he₂]
  have h₁:|(∑i,(a i-u i))|≤(∑i,|a i-u i|):=Finset.abs_sum_le_sum_abs _ _
  have h₂:|(∑i,(b i-v i))|≤(∑i,|b i-v i|):=Finset.abs_sum_le_sum_abs _ _
  rw [Finset.sum_add_distrib]
  linarith [abs_add_le (∑i,(a i-u i)) r,abs_add_le (∑i,(b i-v i)) s]

theorem finite_pair_finset_row_error {ι:Type*} (F:Finset ι)
    (a b u v:ι→ℝ) (r s w z:ℝ) (hu:w=(∑i∈F,a i)+r) (hv:z=(∑i∈F,b i)+s) :
    |w-(∑i∈F,u i)|+|z-(∑i∈F,v i)|≤(∑i∈F,(|a i-u i|+|b i-v i|))+(|r|+|s|) := by
  classical
  have he₁:w-(∑i∈F,u i)=(∑i∈F,(a i-u i))+r:=by rw [hu,Finset.sum_sub_distrib]; ring
  have he₂:z-(∑i∈F,v i)=(∑i∈F,(b i-v i))+s:=by rw [hv,Finset.sum_sub_distrib]; ring
  rw [he₁,he₂]
  have h₁:|(∑i∈F,(a i-u i))|≤(∑i∈F,|a i-u i|):=Finset.abs_sum_le_sum_abs _ _
  have h₂:|(∑i∈F,(b i-v i))|≤(∑i∈F,|b i-v i|):=Finset.abs_sum_le_sum_abs _ _
  rw [Finset.sum_add_distrib]
  linarith [abs_add_le (∑i∈F,(a i-u i)) r,abs_add_le (∑i∈F,(b i-v i)) s]

end PlanarArxiv.Multicore
