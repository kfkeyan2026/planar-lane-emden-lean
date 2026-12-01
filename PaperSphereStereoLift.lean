import PaperSphereStereoMeasure

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
namespace PlanarArxiv.MorseSphere
open OAI.CKSSphericalHarmonics
local notation "E" => EuclideanSpace ℝ (Fin 2)

def stereoInverse (s:Sphere) : E :=
  WithLp.toLp 2 (fun i:Fin 2=>s.val i.castSucc/(1-s.val 2))

theorem stereoInverse_measurable : Measurable stereoInverse := by
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply measurable_pi_lambda
  intro i
  have hcoord (j:Fin 3):Continuous (fun s:Sphere=>s.val j):=
    (EuclideanSpace.proj (𝕜:=ℝ) j).continuous.comp continuous_subtype_val
  exact (hcoord i.castSucc).measurable.div (measurable_const.sub (hcoord 2).measurable)

theorem stereoInverse_stereoSphere (x:E) : stereoInverse (stereoSphere x)=x := by
  ext i
  exact stereoSphere_inverse_coordinate x i

theorem stereo_lift_memLp {u:E→ℝ} (hu:Measurable u) {M:ℝ} (hub:∀x,|u x|≤M) :
    MemLp (fun s:Sphere=>u (stereoInverse s)) 2 surfaceMeasure :=
  MemLp.of_bound (hu.comp stereoInverse_measurable).aestronglyMeasurable M
    (Eventually.of_forall fun s=>by simpa only [Real.norm_eq_abs] using hub (stereoInverse s))

theorem stereo_lift_inner {u:E→ℝ} {f:SphereL2}
    (hf:f=ᵐ[surfaceMeasure]fun s=>u (stereoInverse s)) (p:Poly) :
    inner ℝ f (toL2 (sphereEval p))=
      ∫s,u (stereoInverse s)*sphereEval p s ∂surfaceMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,(sphereEval p).coeFn_toLp (p:=2) (𝕜:=ℝ) surfaceMeasure] with s hs hp
  simp only [hs,toL2,hp,Real.inner_apply]

theorem stereo_lift_zero_implies {u:E→ℝ} (hu:Continuous u)
    (hz:(fun s:Sphere=>u (stereoInverse s))=ᵐ[surfaceMeasure]fun _=>0) :
    u=fun _=>0 := by
  obtain ⟨c,hc,hmeasure⟩:=stereoSurfaceMeasure_eq_surface
  have hm:(fun s:Sphere=>u (stereoInverse s))=ᵐ[stereoSurfaceMeasure]fun _=>0:=by
    rw [hmeasure]
    exact Measure.ae_smul_measure hz _
  have hp:∀ᵐx∂stereoPlaneMeasure,u x=0:=by
    have ht:=(ae_map_iff stereoSphere_continuous.measurable.aemeasurable
      (measurableSet_eq_fun (hu.measurable.comp stereoInverse_measurable) measurable_const)).mp hm
    change ∀ᵐx∂stereoPlaneMeasure,u (stereoInverse (stereoSphere x))=0 at ht
    simpa only [stereoInverse_stereoSphere] using ht
  have hv:∀ᵐx:E∂volume,u x=0:=by
    have ht:=(ae_withDensity_iff (f:=fun x:E=>ENNReal.ofReal (stereoDensity x))
      (ENNReal.measurable_ofReal.comp stereoDensity_continuous.measurable)).mp hp
    filter_upwards [ht] with x hx
    exact hx (ENNReal.ofReal_pos.mpr (stereoDensity_pos x)).ne'
  exact (hu.ae_eq_iff_eq volume continuous_const).mp hv

end PlanarArxiv.MorseSphere
