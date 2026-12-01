import PaperMorsePolynomialTesting
import PaperSphereStereoLift

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
namespace PlanarArxiv.MorseSphere
open OAI.CKSSphericalHarmonics
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual bounded planar equation gives a genuine spherical L2 weak
eigenfunction, and the lift loses no nonzero continuous solution. -/
theorem bounded_planar_sphere_eigenfunction {u:E→ℝ} {lam M:ℝ}
    (hu:ContDiff ℝ 2 u) (hub:∀x,|u x|≤M)
    (hPDE:∀x,-Laplacian.laplacian u x=(2*lam)*stereoDensity x*u x) :
    ∃f:SphereL2,WeakEigenfunction lam f ∧
      (f=ᵐ[surfaceMeasure]fun s=>u (stereoInverse s)) ∧
      (f=0 ↔ u=fun _=>0) := by
  let hm:=stereo_lift_memLp hu.continuous.measurable hub
  let f:SphereL2:=hm.toLp (fun s=>u (stereoInverse s))
  have hf:f=ᵐ[surfaceMeasure]fun s=>u (stereoInverse s):=hm.coeFn_toLp
  obtain ⟨c,hc,hmeasure⟩:=stereoSurfaceMeasure_eq_surface
  have hpair (p:Poly):c*inner ℝ f (toL2 (sphereEval p))=
      ∫x:E,stereoDensity x*u x*stereoEval p x:=by
    rw [stereo_lift_inner hf p]
    have hgm:Measurable (fun s:Sphere=>u (stereoInverse s)*sphereEval p s):=
      (hu.continuous.measurable.comp stereoInverse_measurable).mul (sphereEval p).continuous.measurable
    have hi:=stereoSurfaceMeasure_integral hgm.aestronglyMeasurable
    rw [hmeasure,integral_smul_measure,ENNReal.toReal_ofReal hc.le] at hi
    change c*(∫s,u (stereoInverse s)*sphereEval p s ∂surfaceMeasure)=_ at hi
    rw [hi]
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>by
      change stereoDensity x*(u (stereoInverse (stereoSphere x))*sphereEval p (stereoSphere x))=
        stereoDensity x*u x*stereoEval p x
      rw [stereoInverse_stereoSphere,←stereoEval_sphere]
      ring
  refine ⟨f,?_,hf,?_⟩
  · intro p
    apply mul_left_cancel₀ hc.ne'
    rw [hpair]
    calc
      _=-(2*lam)*(∫x:E,stereoDensity x*u x*stereoEval p x):=
        bounded_planar_sphere_polynomial_identity hu hub hPDE p
      _=c*(-(2*lam)*inner ℝ f (toL2 (sphereEval p))):=by rw [←hpair]; ring
  · constructor
    · intro h0
      apply stereo_lift_zero_implies hu.continuous
      exact hf.symm.trans (h0 ▸ Lp.coeFn_zero ℝ 2 surfaceMeasure)
    · intro h0
      apply Lp.ext
      exact hf.trans (by rw [h0]; exact (Lp.coeFn_zero ℝ 2 surfaceMeasure).symm)

theorem bounded_planar_sphere_low_parameter {u:E→ℝ} {lam M:ℝ}
    (hu:ContDiff ℝ 2 u) (hub:∀x,|u x|≤M)
    (hPDE:∀x,-Laplacian.laplacian u x=(2*lam)*stereoDensity x*u x)
    (hlo:0≤lam) (hhi:lam≤1) (hne:u≠fun _=>0) : lam=0 ∨lam=1 := by
  obtain ⟨f,hf,_,hzero⟩:=bounded_planar_sphere_eigenfunction hu hub hPDE
  exact weak_eigenfunction_parameter_zero_or_one hf hlo hhi (fun h=>hne (hzero.mp h))

end PlanarArxiv.MorseSphere
