import PaperNonlinearFiniteExteriorCutoff
import PaperNonlinearExteriorCutoffEstimates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
local notation "E" => PlanarPDE.Plane

/-- The annular geometry and the uniform cutoff coefficients are genuinely
constructed from a fixed core radius and separated centers. No geometric
certificate is required from the nonlinear solution. -/
theorem finiteExteriorCutoff_control (N:ℕ) {r α:ℝ} (hr:0<r)
    (hα:0≤α) (hα1:α≤1) :
    ∃R d K:ℝ,0<R ∧ R≤1 ∧ 0<d ∧ 0<K ∧
      ∀Ω:Set E,IsOpen Ω → ∀ξ:Fin N→E,
      (∀i,ball (ξ i) r⊆Ω) → (∀i j,i≠j→2*r≤dist (ξ i) (ξ j)) →
      ∃a:ExteriorCutoffControl Ω α R d K (finiteExteriorCutoff ξ r hr),
        a.region=Ω∩{x|∀i,r/16<dist x (ξ i)} := by
  obtain ⟨B,hB,hjets⟩:=finiteExteriorCutoff_global_jets N 4 hr
  let R:=min (r/512) 1
  have hR:0<R := lt_min (by positivity) (by norm_num)
  have hR1:R≤1 := min_le_right _ _
  have hsmall:8*R≤r/64 := by
    have hh:=min_le_left (r/512) (1:ℝ)
    dsimp [R]
    linarith
  have hB0:0≤B := by linarith
  refine ⟨R,r/32,6*B,hR,hR1,by positivity,by linarith,?_⟩
  intro Ω hΩ ξ hinside hsep
  let S:=finiteCutoffAnnuli ξ r
  let T:Set E:={x|∃i,r/8≤dist x (ξ i) ∧ dist x (ξ i)≤3*r/4}
  let O:=Ω∩{x|∀i,r/16<dist x (ξ i)}
  have hO:IsOpen O := by
    have ho : IsOpen (⋂i:Fin N,{x:E|r/16<dist x (ξ i)}) :=
      isOpen_iInter_of_finite (fun i=>isOpen_lt continuous_const (continuous_id.dist continuous_const))
    convert hΩ.inter ho using 1
    ext x
    simp [O]
  have hST:S⊆T := by
    rintro x ⟨i,hl,hu⟩
    exact ⟨i,by linarith,by linarith⟩
  have hn:∀x∈S,∀y:E,dist x y≤r/32→y∈T := by
    rintro x ⟨i,hl,hu⟩ y hxy
    have htri1:=dist_triangle x y (ξ i)
    have htri2:=dist_triangle y x (ξ i)
    rw [dist_comm y x] at htri2
    exact ⟨i,by linarith,by linarith⟩
  have hballs:∀x∈T,ball x (8*R)⊆O := by
    rintro x ⟨i,hl,hu⟩ y hy
    have hyx:dist y x<8*R := hy
    have hyi:dist y (ξ i)<r := by
      have hh:=dist_triangle y x (ξ i)
      linarith
    refine ⟨hinside i hyi,?_⟩
    intro j
    by_cases hji:j=i
    · subst j
      have hh:=dist_triangle x y (ξ i)
      rw [dist_comm x y] at hh
      linarith
    · have hh:=dist_triangle (ξ i) y (ξ j)
      rw [dist_comm (ξ i) y] at hh
      have hs:=hsep i j (Ne.symm hji)
      linarith
  have hsmooth:=finiteExteriorCutoff_smooth ξ hr 4
  obtain ⟨hv,hh,hd,hdh⟩:=cutoff_coefficients_of_four_jets hsmooth hB0 hα hα1 (hjets ξ)
  let a:ExteriorCutoffControl Ω α R (r/32) (6*B) (finiteExteriorCutoff ξ r hr) :=
    { region:=O
      supportSet:=S
      buffer:=T
      region_open:=hO
      region_subset:=inter_subset_left
      support_subset:=hST
      neighborhood:=hn
      interior_balls:=hballs
      smooth:=hsmooth.of_le (by norm_num)
      value_bound:=fun x=>(hv x).trans (by linarith)
      value_holder:=fun x y=>(hh x y).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _))
      derivatives_zero:=fun x hx=>finiteExteriorCutoff_derivatives_zero hr hsep hx
      coefficient_bound:=fun x=>(hd x).trans (by linarith)
      coefficient_holder:=hdh }
  exact ⟨a,rfl⟩

end PlanarArxiv.Construction
