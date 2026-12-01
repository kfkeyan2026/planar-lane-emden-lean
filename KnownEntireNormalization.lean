import RadialMassCoordinatePlanar
import KnownEntireCommonCenter

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter MeasureTheory RadialShooting InnerProductSpace
open scoped Topology
namespace PlanarPDE.KnownEntire

def centeredEntire {u v:Plane → ℝ} (hu:ContDiff ℝ 2 u) (hv:ContDiff ℝ 2 v)
    (hPu:∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hPv:∀x,-Laplacian.laplacian v x=Real.exp (u x)) (c:Plane)
    (hrad:∀x y:Plane,‖x-c‖=‖y-c‖ → u x=u y ∧ v x=v y) :
    PlanarEntireSolution where
  u := fun x => u (c+x)
  v := fun x => v (c+x)
  smooth_u := hu.comp (contDiff_const.add contDiff_id)
  smooth_v := hv.comp (contDiff_const.add contDiff_id)
  radial_u := fun x y h => (hrad (c+x) (c+y) (by simpa only [add_sub_cancel_left] using h)).1
  radial_v := fun x y h => (hrad (c+x) (c+y) (by simpa only [add_sub_cancel_left] using h)).2
  equation_u := fun x => by
    simpa only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,iteratedFDeriv_comp_add_left] using hPu (c+x)
  equation_v := fun x => by
    simpa only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,iteratedFDeriv_comp_add_left] using hPv (c+x)

theorem centeredEntire_mass {u v:Plane → ℝ} (hu:ContDiff ℝ 2 u) (hv:ContDiff ℝ 2 v)
    (hPu:∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hPv:∀x,-Laplacian.laplacian v x=Real.exp (u x)) (c:Plane)
    (hrad:∀x y:Plane,‖x-c‖=‖y-c‖ → u x=u y ∧ v x=v y)
    (hiu:Integrable (fun x => Real.exp (u x)))
    (hiv:Integrable (fun x => Real.exp (v x))) :
    let A:=centeredEntire hu hv hPu hPv c hrad
    A.HasFiniteMass ∧ A.massA=(∫x,Real.exp (v x))/(2*Real.pi) ∧
      A.massB=(∫x,Real.exp (u x))/(2*Real.pi) := by
  let hm := measurePreserving_add_left (volume:Measure Plane) c
  refine ⟨⟨hm.integrable_comp_of_integrable hiu,hm.integrable_comp_of_integrable hiv⟩,?_,?_⟩
  · change (1/(2*Real.pi))*(∫x,Real.exp (v (c+x)))=_
    rw [hm.integral_comp (Homeomorph.addLeft c).measurableEmbedding (fun x => Real.exp (v x))]
    ring
  · change (1/(2*Real.pi))*(∫x,Real.exp (u (c+x)))=_
    rw [hm.integral_comp (Homeomorph.addLeft c).measurableEmbedding (fun x => Real.exp (u x))]
    ring

/-- Genuine radialization at the supplied common center followed by the
actual central-value normalization. The two physical masses are retained. -/
theorem actual_centered_normalization {u v:Plane → ℝ}
    (hu:ContDiff ℝ 2 u) (hv:ContDiff ℝ 2 v)
    (hPu:∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hPv:∀x,-Laplacian.laplacian v x=Real.exp (u x))
    (hiu:Integrable (fun x => Real.exp (u x)))
    (hiv:Integrable (fun x => Real.exp (v x))) (c:Plane)
    (hrad:∀x y:Plane,‖x-c‖=‖y-c‖ → u x=u y ∧ v x=v y) :
    ∃s:ℝ,s∈finiteMassParameters globalSolution ∧ s=u c-v c ∧
      ∃t:ℝ,0<t ∧ 2*Real.log t=v c ∧
      shootingMassA globalSolution s=(∫x,Real.exp (v x))/(2*Real.pi) ∧
      shootingMassB globalSolution s=(∫x,Real.exp (u x))/(2*Real.pi) ∧
      ∀x:Plane,u x=(globalSolution s).u (t*‖x-c‖)+2*Real.log t ∧
        v x=(globalSolution s).v (t*‖x-c‖)+2*Real.log t := by
  let A:=centeredEntire hu hv hPu hPv c hrad
  have hA := centeredEntire_mass hu hv hPu hPv c hrad hiu hiv
  let B:=A.toRadial
  have hB : B.HasFiniteMass := A.finiteMass_toRadial_iff.mp hA.1
  have h0u : B.u 0=u c := by
    simpa only [B,A,norm_zero,centeredEntire,add_zero] using (A.toRadial_profiles 0).1
  have h0v : B.v 0=v c := by
    simpa only [B,A,norm_zero,centeredEntire,add_zero] using (A.toRadial_profiles 0).2
  let s:=B.u 0-B.v 0
  let t:=Real.exp (B.v 0/2)
  have ht : 0<t := Real.exp_pos _
  have hlog : 2*Real.log t=B.v 0 := by dsimp only [t]; rw [Real.log_exp]; ring
  have hm:=B.normalized_masses globalSolution
  refine ⟨s,(B.normalized_finite_iff globalSolution).mpr hB,?_,t,ht,hlog.trans h0v,?_,?_,?_⟩
  · dsimp only [s]
    rw [h0u,h0v]
  · exact hm.1.trans (A.toRadial_mass_identity.1.symm.trans hA.2.1)
  · exact hm.2.trans (A.toRadial_mass_identity.2.symm.trans hA.2.2)
  · intro x
    have he := B.normalized_eq globalSolution (mul_nonneg ht.le (norm_nonneg (x-c)))
    have hcancel : Real.exp (-B.v 0/2)*(t*‖x-c‖)=‖x-c‖ := by
      dsimp only [t]
      rw [←mul_assoc,←Real.exp_add,show -B.v 0/2+B.v 0/2=0 by ring,Real.exp_zero,one_mul]
    rw [hcancel] at he
    have hxu : B.u ‖x-c‖=u x := by
      simpa only [B,A,centeredEntire,add_sub_cancel] using (A.toRadial_profiles (x-c)).1
    have hxv : B.v ‖x-c‖=v x := by
      simpa only [B,A,centeredEntire,add_sub_cancel] using (A.toRadial_profiles (x-c)).2
    change (globalSolution s).u (t*‖x-c‖)=B.u ‖x-c‖-B.v 0 ∧
      (globalSolution s).v (t*‖x-c‖)=B.v ‖x-c‖-B.v 0 at he
    rw [hxu,hxv] at he
    constructor <;> linarith [he.1,he.2]

end PlanarPDE.KnownEntire
