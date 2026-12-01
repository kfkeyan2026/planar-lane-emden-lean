import MatchingSystemJointContinuity
import MatchingUniqueRootContinuity
import MatchingBranch

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology
namespace RadialPower.Matching
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual matching system gives continuity in kappa as well as the
configuration. The selected roots need not be assumed continuous. -/
theorem _root_.RadialPower.ExpansionParameterInterval.uniform_matching_root_continuity
    {n : ℕ} {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {R : Plane → ℝ} {G : Plane → Plane → ℝ} {K : Set (Fin n → Plane)}
    (hK : IsCompact K)
    (hR : ∀ ξ∈K, ∀ i, ContDiffAt ℝ 1 R (ξ i))
    (hG : ∀ ξ∈K, ∀ i j, i≠j → ContDiffAt ℝ 1
      (fun y:Plane×Plane=>G y.1 y.2) (ξ i,ξ j)) :
    ∃ P : ℝ, 0 < P ∧ ∀ p : ℝ, P ≤ p →
      ∀ z : Icc k₀ k₁ × K → Fin n → ℝ×ℝ,
      (∀ t, matchingSystem p t.1 R G t.2 (z t)=0) →
      (∀ t, ‖z t-leadingConfiguration t.1 R G (t.2:Fin n→Plane)‖≤1) →
      (∀ t y, ‖y-leadingConfiguration t.1 R G (t.2:Fin n→Plane)‖≤1 →
        matchingSystem p t.1 R G t.2 y=0 → y=z t) → Continuous z := by
  obtain ⟨L,hL,hlead⟩ := leadingConfiguration_uniform_C1 (k₁:=k₁) hk₀ hK hR hG
  obtain ⟨P,hP,hmain⟩ := hJ.uniform_matchingSystem_continuous hk₀ hk
    (show 0≤L+1 by linarith)
  refine ⟨P,hP,?_⟩
  intro p hp z hz hzbound hunique
  let T := Icc k₀ k₁ × K
  let Z := Fin n → ℝ×ℝ
  let S : Set Z := Metric.closedBall 0 (L+1)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hzS (t:T) : z t∈S := by
    have hh := (hlead t.1 t.1.property t.2 t.2.property).1
    have hn := norm_le_norm_sub_add (z t) (leadingConfiguration t.1 R G (t.2:Fin n→Plane))
    change ‖z t-0‖≤L+1
    simpa only [sub_zero] using (show ‖z t‖≤L+1 by linarith [hzbound t])
  have hkC : Continuous (fun w:T×S=>(w.1.1:ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hξC : Continuous (fun w:T×S=>(w.1.2:Fin n→Plane)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have hzC : Continuous (fun w:T×S=>(w.2:Z)) := continuous_subtype_val.comp continuous_snd
  have hRC (i:Fin n) : Continuous (fun w:T×S=>R ((w.1.2:Fin n→Plane) i)) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    exact ContinuousAt.comp (f := fun w:T×S => ((w.1.2:Fin n→Plane) i)) (x:=w)
      (hR w.1.2 w.1.2.property i).continuousAt (((continuous_apply i).comp hξC).continuousAt)
  have hGC (i j:Fin n) (hij:i≠j) :
      Continuous (fun w:T×S=>G ((w.1.2:Fin n→Plane) i) ((w.1.2:Fin n→Plane) j)) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    exact ContinuousAt.comp (f := fun w:T×S => (((w.1.2:Fin n→Plane) i),((w.1.2:Fin n→Plane) j)))
      (x:=w) (hG w.1.2 w.1.2.property i j hij).continuousAt
      ((((continuous_apply i).comp hξC).prodMk ((continuous_apply j).comp hξC)).continuousAt)
  have hF : Continuous (fun w:T×S=>matchingSystem p w.1.1 R G w.1.2 (w.2:Z)) := by
    apply hmain p hp (T×S) n (fun w=>w.1.1) (fun w=>w.1.2) (fun w=>(w.2:Z)) R G
      hkC hzC (fun w=>w.1.1.property) ?_ hRC hGC
    intro w j
    have hn : ‖(w.2:Z)‖≤L+1 := by simpa only [S,Metric.mem_closedBall,dist_zero_right] using w.2.property
    exact (by simpa only [Real.norm_eq_abs] using
      (norm_snd_le ((w.2:Z) j)).trans ((norm_le_pi_norm (w.2:Z) j).trans hn))
  have hlC : Continuous (fun t:T=>leadingConfiguration t.1 R G (t.2:Fin n→Plane)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hm : Continuous (fun t:T=>((t.1:ℝ),(t.2:Fin n→Plane))) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    exact ContinuousAt.comp (f := fun t:T=>((t.1:ℝ),(t.2:Fin n→Plane))) (x:=t)
      (leadingConfiguration_joint_contDiffAt (hk₀.trans_le t.1.property.1)
      (hR t.2 t.2.property) (hG t.2 t.2.property)).continuousAt hm.continuousAt
  exact unique_tube_root_continuous hS
    (fun (t:T) (y:Z)=>matchingSystem p t.1 R G t.2 y)
    (fun t:T=>leadingConfiguration t.1 R G (t.2:Fin n→Plane)) z 1 hF hlC hzS hz hzbound
    (fun t y _ ht hy=>hunique t y ht hy)

/-- A simultaneous choice of the genuinely constructed unique matching
branches is continuous in (kappa,configuration). This derives the missing
parameter continuity from actual existence and uniqueness, not from an
assumption about independently chosen branches. -/
theorem actual_matching_branch_joint_continuous {n : ℕ} {k₀ k₁ m l u : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {R : Plane → ℝ} {G : Plane → Plane → ℝ}
    {U K : Set (Fin n → Plane)} (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hR : ∀ ξ∈closure U, ∀ i, ContDiffAt ℝ 1 R (ξ i))
    (hG : ∀ ξ∈closure U, ∀ i j, i≠j → ContDiffAt ℝ 1
      (fun y:Plane×Plane=>G y.1 y.2) (ξ i,ξ j)) :
    ∃ P C : ℝ, 0<P ∧ 0<C ∧ ∀ p : ℝ,P≤p →
      ∃ z : Icc k₀ k₁ → (Fin n→Plane) → (Fin n→ℝ×ℝ),
        Continuous (fun t:Icc k₀ k₁ × K=>z t.1 t.2) ∧
        ∀ κ : Icc k₀ k₁, ContDiffOn ℝ 1 (z κ) U ∧
        ∀ ξ∈U, ‖z κ ξ-leadingConfiguration κ R G ξ‖≤C/p ∧
          ‖z κ ξ-leadingConfiguration κ R G ξ‖<1 ∧
          matchingSystem p κ R G ξ (z κ ξ)=0 ∧
          ∀ y, ‖y-leadingConfiguration κ R G ξ‖≤1 →
            matchingSystem p κ R G ξ y=0 → y=z κ ξ := by
  obtain ⟨P₀,C,hP₀,hC,hex⟩ := actual_matching_branch_on_open hJ hk₀ hk hU hUc hR hG
  obtain ⟨P₁,hP₁,hcont⟩ := hJ.uniform_matching_root_continuity hk₀ hk hK
    (fun ξ hξ=>hR ξ (subset_closure (hKU hξ)))
    (fun ξ hξ=>hG ξ (subset_closure (hKU hξ)))
  refine ⟨max P₀ P₁,C,hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro p hp
  have hh (κ:Icc k₀ k₁) := (hex p κ ((le_max_left _ _).trans hp) κ.property).2.2
  choose z hzC hz using hh
  refine ⟨z,?_,?_⟩
  · exact hcont p ((le_max_right _ _).trans hp) (fun t=>z t.1 t.2)
      (fun t=>(hz t.1 t.2 (hKU t.2.property)).2.2.2.1)
      (fun t=>(hz t.1 t.2 (hKU t.2.property)).2.2.1.le)
      (fun t y ht hy=>(hz t.1 t.2 (hKU t.2.property)).2.2.2.2.2 y ht hy)
  · intro κ
    refine ⟨hzC κ,?_⟩
    intro ξ hξ
    have hh:=hz κ ξ hξ
    exact ⟨hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.2⟩

end RadialPower.Matching
