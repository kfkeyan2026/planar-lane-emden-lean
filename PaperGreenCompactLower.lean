import PaperGreenStrictPositive

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric PlanarPDE
open PlanarPDE.NormalizedBoundary
open scoped Topology
namespace PlanarArxiv.Perron
local notation "E" => PlanarPDE.Plane

/-- On any two interior compact sets the actual Green kernel has a
strictly positive common lower bound off the diagonal. The total-logarithm
value at a pole is not used. -/
theorem green_compact_pair_lower (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region)
    {S K : Set E} (hS : IsCompact S) (hSD : S⊆D.region)
    (hK : IsCompact K) (hKD : K⊆D.region) :
    ∃c>0,∀x∈S,∀a∈K,x≠a → c ≤ green D hg x a := by
  classical
  let F : E×E→ℝ := fun z=>if z.1=z.2 then 1 else min (green D hg z.1 z.2) 1
  obtain ⟨r,hr,hnear⟩ := green_near_compact_diagonal_lower D hg hK hKD
  have hF : ContinuousOn F (S×ˢ K) := by
    intro z hz
    by_cases he : z.1=z.2
    · have hdist : ∀ᶠw:E×E in 𝓝 z,‖w.1-w.2‖<r :=
        ((continuous_fst.sub continuous_snd).norm.continuousAt)
          (gt_mem_nhds (by simpa only [Pi.sub_apply,he,sub_self,norm_zero] using hr))
      have heq : F =ᶠ[𝓝[S×ˢ K] z] fun _=>1 := by
        filter_upwards [self_mem_nhdsWithin,hdist.filter_mono nhdsWithin_le_nhds] with w hw hd
        dsimp only [F]
        split_ifs with hwa
        · rfl
        · exact min_eq_right (hnear w.1 (subset_closure (hSD hw.1)) w.2 hw.2 hwa hd)
      exact (continuousWithinAt_const : ContinuousWithinAt (fun _ : E×E => (1:ℝ)) (S×ˢ K) z).congr_of_eventuallyEq_of_mem heq hz
    · have hc := (green_C1 D hg (hSD hz.1) (hKD hz.2) he).continuousAt
      have hne : ∀ᶠw:E×E in 𝓝 z,w.1≠w.2 :=
        (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds he
      have heq : F =ᶠ[𝓝 z] fun w=>min (green D hg w.1 w.2) 1 := by
        filter_upwards [hne] with w hw
        exact if_neg hw
      have hcm : ContinuousAt (fun w : E×E => min (green D hg w.1 w.2) 1) z :=
        hc.min continuousAt_const
      exact (hcm.congr_of_eventuallyEq heq).continuousWithinAt
  have hpos : ∀z∈S×ˢ K,0<F z := by
    intro z hz
    dsimp only [F]
    split_ifs with he
    · norm_num
    · exact lt_min (green_strict_positive D hg hconn (hKD hz.2) (hSD hz.1) he) (by norm_num)
  by_cases hne : (S×ˢ K).Nonempty
  · obtain ⟨z,hz,hmin⟩ := (hS.prod hK).exists_isMinOn hne hF
    refine ⟨F z,hpos z hz,?_⟩
    intro x hx a ha hxa
    have hh : F z ≤ F (x,a) := hmin (show (x,a)∈S×ˢ K from ⟨hx,ha⟩)
    have heq : F (x,a)=min (green D hg x a) 1 := if_neg hxa
    rw [heq] at hh
    exact hh.trans (min_le_left _ _)
  · refine ⟨1,by norm_num,?_⟩
    intro x hx a ha _hxa
    exact False.elim (hne ⟨(x,a),hx,ha⟩)

end PlanarArxiv.Perron
