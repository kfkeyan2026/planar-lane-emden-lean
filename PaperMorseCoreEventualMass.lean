import PaperMorseCoreMass
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.GroundStateEnergy
open RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)
theorem physical_core_mass_convergence_eventually {m ρ A M:ℝ} (hm : 2 < m)
    (hρ:0<ρ) (hA:0≤A) (hM:0≤M) {δ:ℕ→ℝ}
    (hd:∀n,0<δ n) (hδ:Tendsto δ atTop (𝓝 0))
    (ξ:ℕ→E) (q w:ℕ→E→ℝ) (Q W:E→ℝ)
    (hqc:∀n,ContinuousOn (q n) (ball (ξ n) ρ))
    (hwm:∀n,AEStronglyMeasurable (w n) (volume.restrict (ball (ξ n) ρ)))
    (hqb:∀ᶠn in atTop,∀y∈ball (0:E) (ρ/δ n),
      |δ n^2*q n (ξ n+δ n•y)|≤A*(1+‖y‖)^(-m))
    (hwb:∀ᶠn in atTop,∀x∈ball (ξ n) ρ,|w n x|≤M)
    (hq:∀y,Tendsto (fun n=>δ n^2*q n (ξ n+δ n•y)) atTop (𝓝 (Q y)))
    (hw:∀y,Tendsto (fun n=>w n (ξ n+δ n•y)) atTop (𝓝 (W y))) :
    (∀ᶠn in atTop,IntegrableOn (fun x=>q n x*w n x) (ball (ξ n) ρ)) ∧
    Integrable (fun y=>Q y*W y) ∧
    Tendsto (fun n=>∫x in ball (ξ n) ρ,q n x*w n x) atTop
      (𝓝 (∫y:E,Q y*W y)) := by
  let qr:ℕ→E→ℝ:=fun n y=>δ n^2*q n (ξ n+δ n•y)
  let wr:ℕ→E→ℝ:=fun n y=>w n (ξ n+δ n•y)
  have hmap (n:ℕ):MapsTo (fun y:E=>ξ n+δ n•y) (ball 0 (ρ/δ n)) (ball (ξ n) ρ) :=
    fun y hy=>(affine_core_mem_iff (hd n) (ξ n) y ρ).mpr hy
  have hcont (n:ℕ):Continuous (fun y:E=>ξ n+δ n•y) :=
    continuous_const.add (continuous_id.const_smul (δ n))
  have hqc' (n:ℕ):ContinuousOn (qr n) (ball 0 (ρ/δ n)) := by
    exact ((hqc n).comp (hcont n).continuousOn (hmap n)).const_mul ((δ n)^2)
  have hwm' (n:ℕ):AEStronglyMeasurable (wr n) (volume.restrict (ball 0 (ρ/δ n))) :=
    core_aestronglyMeasurable_affine (hd n) (ξ n) ρ (hwm n)
  have hwb':∀ᶠn in atTop,∀y∈ball (0:E) (ρ/δ n),|wr n y|≤M :=
    hwb.mono (fun n hn y hy=>hn _ (hmap n hy))
  have hQm:AEStronglyMeasurable Q := growing_core_limit_measurable hd hδ hρ
    (fun n=>(hqc' n).aestronglyMeasurable measurableSet_ball) hq
  have hWm:AEStronglyMeasurable W := growing_core_limit_measurable hd hδ hρ
    hwm' hw
  obtain ⟨hi,hlI,ht⟩:=growing_core_mass_convergence hm hρ hA hM hd hδ qr wr Q W
    (Eventually.of_forall (fun n=>(hqc' n).aestronglyMeasurable measurableSet_ball))
    (Eventually.of_forall hwm')
    hqb hwb' hq hw hQm hWm
  refine ⟨?_,hlI,?_⟩
  · filter_upwards [hi] with n hn
    apply (plane_core_integrable_affine_iff _ (hd n) (ξ n) ρ).mpr
    apply (hn.const_mul ((δ n)^2)⁻¹).congr
    filter_upwards [] with y
    dsimp [qr,wr]
    field_simp [(hd n).ne']
  · have he:(fun n=>∫x in ball (ξ n) ρ,q n x*w n x)=
        (fun n=>∫y in ball (0:E) (ρ/δ n),qr n y*wr n y) := by
      funext n
      rw [plane_core_integral_affine _ (hd n) (ξ n) ρ,←integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ (fun y=>by dsimp only [qr,wr]; ring)
    rw [he]
    exact ht

end PlanarArxiv.GroundStateEnergy
