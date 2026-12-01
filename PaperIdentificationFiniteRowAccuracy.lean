import PaperIdentificationMatchingResidualAlgebra
import PaperIdentificationExponentialAlgebra

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Filter
open scoped Topology BigOperators
namespace PlanarArxiv.Multicore

theorem ExpSmall.of_finite_green_row {ι:Type*} [DecidableEq ι]
    (F:Finset ι) (i:ι) {p:ℕ→ℝ} (hp:Tendsto p atTop atTop)
    (q s a L c R:ℕ→ℝ) (J ratio target:ℕ→ι→ℝ) (e:ℕ→ℝ)
    (hrow:∀ᶠn in atTop,q n+s n=J n i+(∑j∈F.erase i,ratio n j*J n j)+e n)
    (hself:ExpSmall p (fun n=>J n i-(a n*L n-c n+s n-2*Real.pi*a n*R n)))
    (hother:∀j∈F.erase i,ExpSmall p (fun n=>J n j-target n j))
    (hratio:∀j∈F.erase i,∃t,Tendsto (fun n=>ratio n j) atTop (𝓝 t))
    (he:ExpSmall p e) :
    ExpSmall p (fun n=>q n+c n-a n*L n+2*Real.pi*a n*R n-
      ∑j∈F.erase i,ratio n j*target n j) := by
  have hsum:ExpSmall p (fun n=>∑j∈F.erase i,ratio n j*(J n j-target n j)):=by
    apply ExpSmall.finset_sum (F.erase i) hp
    intro j hj
    obtain ⟨t,ht⟩:=hratio j hj
    exact (hother j hj).mul_tendsto ht
  apply ((hself.add hp hsum).add hp he).congr
  filter_upwards [hrow] with n hn
  simp only [mul_sub,Finset.sum_sub_distrib]
  linarith only [hn]

end PlanarArxiv.Multicore
