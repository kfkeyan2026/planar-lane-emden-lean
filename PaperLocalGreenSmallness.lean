import PaperLocalPotential
import PaperSourceMassBound
import LeastEnergyMaximumFromEnergy
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.LeastEnergy.Actual PlanarPDE.NormalizedBoundary
open scoped Topology
namespace PlanarArxiv.Regularity

private theorem concentric_separation {a x y : PlanarPDE.Plane} {s t : ℝ}
    (hx : x∈ball a s) (hy : y∉ball a t) : t-s≤‖x-y‖ := by
  have h1 : dist x a< s := hx
  have h2 : t≤ dist y a := le_of_not_gt hy
  have h3 := dist_triangle y x a
  rw [dist_comm y x,dist_eq_norm x y] at h3
  linarith

/-- Three nested Green splits give the two-component local bound. The energy
threshold is fixed before the sequence, energy bound, center and radius. -/
theorem local_smallness_of_eventual_energy (D : Domain) (d : ℝ) :
    ∃ ε : ℝ,0<ε ∧ ∀B r : ℝ,0<r → ∃K : ℝ,0<K ∧ ∀p q : ℕ→ℝ,
      Tendsto p atTop atTop → Tendsto q atTop atTop →
      ∀Z : ∀n,Solution D (p n) (q n),
      (∀n,P (p n) (q n)*solutionEnergy (Z n)≤ B) →
      (∀ᶠn in atTop,p n/P (p n) (q n)≤ d) →
      ∀a : PlanarPDE.Plane,
      (∀ᶠn in atTop,P (p n) (q n)*(∫x in D.region∩ball a (4*r),((Z n).v x)^(p n+1))≤ε) →
      ∀ᶠn in atTop,∀x∈D.region∩ball a r,
        (Z n).u x+(Z n).v x≤ K/min (p n) (q n) := by
  obtain ⟨R,C,hR,hC,_hdiam,hlocal⟩ := actual_local_power_potential_bounds D
  obtain ⟨S,hS,hbounded⟩ := actual_local_bounded_potential D
  obtain ⟨ε,hε,hthreshold⟩ := exists_local_energy_threshold hC d
  refine ⟨ε,hε,?_⟩
  intro B r hr
  let A := max B 1+1
  have hA : 0<A := by dsimp [A]; linarith [le_max_right B 1]
  let b := max (Real.log (R/r)) 0/(2*Real.pi)
  let c := max (Real.log (S/r)) 0/(2*Real.pi)
  let K := S^2/Real.log 2+c*A
  have hb : 0≤ b := by dsimp [b]; positivity
  have hc : 0≤ c := by dsimp [c]; positivity
  have hK : 0< K := by dsimp [K]; have := Real.log_pos (by norm_num : (1:ℝ)<2); positivity
  refine ⟨2*K,by positivity,?_⟩
  intro p q hpt hqt Z hB hratio a hsmall
  let m := fun n=> min (p n) (q n)
  have hmass := source_mass_explicit_bound D p q hpt hqt Z hB
  have hmt : Tendsto m atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro z
    filter_upwards [hpt.eventually_ge_atTop z,hqt.eventually_ge_atTop z] with n hp hq
    exact le_min hp hq
  have hfar : ∀ᶠn in atTop,b*A/m n≤1/4 :=
    ((hmt.const_div_atTop (b*A)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))).mono
      (fun _ hn=> hn.le)
  have hKsmall : ∀ᶠn in atTop,K/m n≤1/2 :=
    ((hmt.const_div_atTop K).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).mono
      (fun _ hn=> hn.le)
  filter_upwards [hpt.eventually_ge_atTop 2,hqt.eventually_ge_atTop 2,
    hmass,hratio,hsmall,hfar,hKsmall] with n hp hq hmassn hratioN hsmallN hfarN hKN
  have hp0 : 0< p n := by linarith
  have hq0 : 0< q n := by linarith
  have hm0 : 0 < m n := lt_min hp0 hq0
  have hP : 0< P (p n) (q n) := by unfold P; positivity
  have hJ : 0≤∫x in D.region∩ball a (4*r),((Z n).v x)^(p n+1) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (D.isOpen.measurableSet.inter measurableSet_ball)] with x hx
    exact Real.rpow_nonneg ((Z n).positive_v x hx.1).le _
  have hfirst : ∀x∈D.region∩ball a (3*r),(Z n).u x≤1/2 := by
    intro x hx
    have h := (hlocal hp hq (Z n) (ball a (4*r)) measurableSet_ball r hr x
      (subset_closure hx.1) (fun y hy=> by
        have hdist := concentric_separation hx.2 hy.2
        linarith)).1
    have hn := hthreshold _ _ _ hp hP hJ hratioN hsmallN
    have hf := mul_le_mul_of_nonneg_left hmassn.1 hb
    change _≤ b*(A/m n) at hf
    rw [←mul_div_assoc] at hf
    change (Z n).u x≤ C*(p n+1)*_+b*_ at h
    linarith only [h,hn,hf,hfarN]
  have hpower (z : ℝ) (hz : 0< z) (hmz : m n≤ z) :
      (1/2 : ℝ)^z≤(1/Real.log 2)/m n := by
    have hl : 0< Real.log 2 := Real.log_pos (by norm_num)
    have h := (half_power_le_inverse hz).trans (one_div_le_one_div_of_le
      (mul_pos hm0 hl) (mul_le_mul_of_nonneg_right hmz hl.le))
    simpa only [div_div,mul_comm] using h
  have hsecond : ∀x∈D.region∩ball a (2*r),(Z n).v x≤ K/m n := by
    intro x hx
    have h := (hbounded hp hq (Z n) (ball a (3*r)) measurableSet_ball r hr x
      (subset_closure hx.1) (fun y hy=> by
        have hdist := concentric_separation hx.2 hy.2
        linarith) ((1/2 : ℝ)^(q n)) (by positivity)).2 (by
          intro y hy
          exact Real.rpow_le_rpow ((Z n).positive_u y hy.1).le (hfirst y hy) hq0.le)
    have hn := mul_le_mul_of_nonneg_left (hpower _ hq0 (min_le_right _ _)) (sq_nonneg S)
    have hf := mul_le_mul_of_nonneg_left hmassn.2 hc
    change (Z n).v x≤ S^2*(1/2 : ℝ)^(q n)+c*_ at h
    calc
      (Z n).v x ≤ S^2*((1/Real.log 2)/m n)+c*(A/m n) := by linarith only [h,hn,hf]
      _ = K/m n := by dsimp [K]; ring
  intro x hx
  have hx2 : x∈D.region∩ball a (2*r) :=
    ⟨hx.1,ball_subset_ball (by linarith) hx.2⟩
  have hv := hsecond x hx2
  have hu : (Z n).u x≤ K/m n := by
    have h := (hbounded hp hq (Z n) (ball a (2*r)) measurableSet_ball r hr x
      (subset_closure hx.1) (fun y hy=> by
        have hdist := concentric_separation hx.2 hy.2
        linarith) ((1/2 : ℝ)^(p n)) (by positivity)).1 (by
          intro y hy
          exact Real.rpow_le_rpow ((Z n).positive_v y hy.1).le
            ((hsecond y hy).trans hKN) hp0.le)
    have hn := mul_le_mul_of_nonneg_left (hpower _ hp0 (min_le_left _ _)) (sq_nonneg S)
    have hf := mul_le_mul_of_nonneg_left hmassn.1 hc
    change (Z n).u x≤ S^2*(1/2 : ℝ)^(p n)+c*_ at h
    calc
      (Z n).u x ≤ S^2*((1/Real.log 2)/m n)+c*(A/m n) := by linarith only [h,hn,hf]
      _ = K/m n := by dsimp [K]; ring
  change (Z n).u x+(Z n).v x≤2*K/m n
  calc
    (Z n).u x+(Z n).v x≤ K/m n+K/m n := add_le_add hu hv
    _=2*K/m n := by ring

/-- Lemma 2.7 with the literal strict limsup hypothesis. The estimate is
pointwise and uniform on the small ball, hence implies the stated supremum
bound, including balls meeting the boundary. -/
theorem lemma_2_7 (D : Domain) (d : ℝ) :
    ∃ ε : ℝ,0<ε ∧ ∀B r : ℝ,0<r → ∃K : ℝ,0<K ∧ ∀p q : ℕ→ℝ,
      Tendsto p atTop atTop → Tendsto q atTop atTop →
      ∀Z : ∀n,Solution D (p n) (q n),
      (∀n,P (p n) (q n)*solutionEnergy (Z n)≤ B) →
      (∀ᶠn in atTop,p n/P (p n) (q n)≤ d) →
      ∀a : PlanarPDE.Plane,
      (limsup (fun n=> P (p n) (q n)*
        (∫x in D.region∩ball a (4*r),((Z n).v x)^(p n+1))) atTop<ε) →
      ∀ᶠn in atTop,∀x∈D.region∩ball a r,
        (Z n).u x+(Z n).v x≤ K/min (p n) (q n) := by
  obtain ⟨ε,hε,hlocal⟩ := local_smallness_of_eventual_energy D d
  refine ⟨ε,hε,?_⟩
  intro B r hr
  obtain ⟨K,hK,hlocalK⟩ := hlocal B r hr
  refine ⟨K,hK,?_⟩
  intro p q hpt hqt Z hB hratio a hlim
  apply hlocalK p q hpt hqt Z hB hratio a
  have hbound : atTop.IsBoundedUnder (·≤·) (fun n=> P (p n) (q n)*
      (∫x in D.region∩ball a (4*r),((Z n).v x)^(p n+1))) := by
    refine ⟨B,?_⟩
    change ∀ᶠn in atTop,P (p n) (q n)*
      (∫x in D.region∩ball a (4*r),((Z n).v x)^(p n+1))≤ B
    filter_upwards [hpt.eventually_ge_atTop 2,hqt.eventually_ge_atTop 2] with n hp hq
    have hp1 : 1< p n := by linarith
    have hq1 : 1< q n := by linarith
    have hP : 0≤ P (p n) (q n) := by unfold P; positivity
    have hi := domain_positive_power_integrable D (Z n).continuous_v
      (show 0< p n+1 by linarith)
    have he := (LevelTest.solution_energy D hp1 hq1 (Z n)).2.1
    change solutionEnergy (Z n)=_ at he
    have hI : (∫x in D.region∩ball a (4*r),((Z n).v x)^(p n+1))≤ solutionEnergy (Z n) := by
      rw [he]
      apply setIntegral_mono_set hi
      · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
        exact Real.rpow_nonneg ((Z n).positive_v x hx).le _
      · exact .of_forall inter_subset_left
    exact (mul_le_mul_of_nonneg_left hI hP).trans (hB n)
  exact (eventually_lt_of_limsup_lt hlim hbound).mono fun _ hn=> hn.le

/-- The interchanged exponent/component version has the same uniformity. -/
theorem lemma_2_7_swapped (D : Domain) (d : ℝ) :
    ∃ ε : ℝ,0<ε ∧ ∀B r : ℝ,0<r → ∃K : ℝ,0<K ∧ ∀p q : ℕ→ℝ,
      Tendsto p atTop atTop → Tendsto q atTop atTop →
      ∀Z : ∀n,Solution D (p n) (q n),
      (∀n,P (p n) (q n)*solutionEnergy (Z n)≤B) →
      (∀ᶠn in atTop,q n/P (p n) (q n)≤d) →
      ∀a : PlanarPDE.Plane,
      (limsup (fun n=>P (p n) (q n)*
        (∫x in D.region∩ball a (4*r),((Z n).u x)^(q n+1))) atTop<ε) →
      ∀ᶠn in atTop,∀x∈D.region∩ball a r,
        (Z n).u x+(Z n).v x≤K/min (p n) (q n) := by
  obtain ⟨ε,hε,hmain⟩ := lemma_2_7 D d
  refine ⟨ε,hε,?_⟩
  intro B r hr
  obtain ⟨K,hK,hmainK⟩ := hmain B r hr
  refine ⟨K,hK,?_⟩
  intro p q hpt hqt Z hB hratio a hlim
  have hP (n : ℕ) : P (q n) (p n)=P (p n) (q n) := by unfold P; ring
  have hB' (n : ℕ) : P (q n) (p n)*solutionEnergy (Z n).exchange≤B := by
    rw [hP n,LeastEnergy.solutionEnergy_exchange]
    exact hB n
  have hr' : ∀ᶠn in atTop,q n/P (q n) (p n)≤d := by simpa only [hP] using hratio
  have hl' : limsup (fun n=>P (q n) (p n)*
      (∫x in D.region∩ball a (4*r),((Z n).exchange.v x)^(q n+1))) atTop<ε := by
    simpa only [hP,Solution.exchange] using hlim
  have h := hmainK q p hqt hpt (fun n=>(Z n).exchange) hB' hr' a hl'
  filter_upwards [h] with n hn x hx
  simpa only [Solution.exchange,add_comm,min_comm] using hn x hx

end PlanarArxiv.Regularity
