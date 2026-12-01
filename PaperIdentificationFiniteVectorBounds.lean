import PaperIdentificationFiniteEnumeration

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Filter
open scoped Topology BigOperators
namespace PlanarArxiv.Multicore

theorem ExpSmall.finite_pair_norm {ι:Type*} [Fintype ι] {p:ℕ→ℝ}
    (hp:Tendsto p atTop atTop) (f g:ι→ℕ→ℝ)
    (hf:∀i,ExpSmall p (f i)) (hg:∀i,ExpSmall p (g i)) :
    ExpSmall p (fun n=>‖fun i=>(f i n,g i n)‖) := by
  classical
  have hsum:=ExpSmall.finset_sum Finset.univ hp (fun i n=>|f i n|+|g i n|)
    (fun i _=>(hf i).abs.add hp (hg i).abs)
  apply hsum.mono
  refine Eventually.of_forall (fun n=>?_)
  have hn:0≤∑i, (|f i n|+|g i n|):=Finset.sum_nonneg (fun _ _=>by positivity)
  rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg hn]
  apply (pi_norm_le_iff_of_nonneg hn).mpr
  intro i
  have hi:=Finset.single_le_sum (s:=Finset.univ)
    (fun j _=>show 0≤|f j n|+|g j n| by positivity) (Finset.mem_univ i)
  change max |f i n| |g i n|≤_
  exact (max_le (by linarith [abs_nonneg (g i n)])
    (by linarith [abs_nonneg (f i n)])).trans hi

theorem finite_eventually_norm_bounded {ι Z:Type*} [Fintype ι] [NormedAddCommGroup Z]
    (f:ι→ℕ→Z) (hf:∀i,∃C>0,∀ᶠn in atTop,‖f i n‖≤C) :
    ∃C>0,∀ᶠn in atTop,‖fun i=>f i n‖≤C := by
  classical
  choose C hC hb using hf
  have hsum:0≤∑i,C i:=Finset.sum_nonneg (fun i _=>(hC i).le)
  refine ⟨1+∑i,C i,by linarith,?_⟩
  filter_upwards [Filter.eventually_all.mpr hb] with n hn
  apply (pi_norm_le_iff_of_nonneg (by linarith)).mpr
  intro i
  have hi:=Finset.single_le_sum (s:=Finset.univ) (fun j _=>(hC j).le) (Finset.mem_univ i)
  exact (hn i).trans (by linarith)

end PlanarArxiv.Multicore
