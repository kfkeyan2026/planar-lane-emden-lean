import PaperAnnulusTranslationWeights
import LinearContinuousCoupledFredholm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear
local notation "E" => PlanarPDE.Plane

def pullClosed (D:Domain) (e:E≃ₗᵢ[ℝ]E) (he:∀x,x∈D.region↔e x∈D.region)
    (f:closure D.region→ᵇℝ):closure D.region→ᵇℝ:=
  f.compContinuous ⟨fun x=>⟨e x,symmetry_closure_maps e he x.property⟩,
    (e.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem pullClosed_norm (D:Domain) (e:E≃ₗᵢ[ℝ]E) (he:∀x,x∈D.region↔e x∈D.region) (f:closure D.region→ᵇℝ):
    ‖pullClosed D e he f‖≤‖f‖:=by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
  intro x
  exact f.norm_coe_le_norm _

theorem pullClosed_extension (D:Domain) (e:E≃ₗᵢ[ℝ]E) (he:∀x,x∈D.region↔e x∈D.region) (f:closure D.region→ᵇℝ):
    EqOn ((closedDatumExtension f)∘e) (closedDatumExtension (pullClosed D e he f)) (closure D.region):=by
  intro x hx
  simp only [Function.comp_apply,closedDatumExtension_apply f _ (symmetry_closure_maps e he hx),
    closedDatumExtension_apply _ _ hx]
  rfl

theorem coupled_weak_transport {N:ℕ} (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (e:E≃ₗᵢ[ℝ]E)
    (he:∀x,x∈D.region↔e x∈D.region) (σ:Equiv.Perm (Fin N)) (χ:ℝ→ℝ) (hχ:Continuous χ)
    (δ:Fin N→ℝ) (ξ:Fin N→E) (c:Fin N×Fin 2→ℝ)
    {a b a' b' f g f' g' u v u' v':E→ℝ}
    (ha:ContinuousOn a (closure D.region)) (ha':ContinuousOn a' (closure D.region))
    (hb:ContinuousOn b (closure D.region)) (hb':ContinuousOn b' (closure D.region))
    (hf:ContinuousOn f (closure D.region)) (hf':ContinuousOn f' (closure D.region))
    (hg₀:ContinuousOn g (closure D.region)) (hg₁:ContinuousOn g' (closure D.region))
    (hu:ContinuousOn u (closure D.region)) (hv:ContinuousOn v (closure D.region))
    (hA:EqOn (a'∘e) a D.region) (hB:EqOn (b'∘e) b D.region)
    (hF:EqOn (f'∘e) f D.region) (hG:EqOn (g'∘e) g D.region)
    (hU:EqOn (u'∘e) u (closure D.region)) (hV:EqOn (v'∘e) v (closure D.region)):
    let Q:=fun (ij:Fin N×Fin 2)=>translationTestingWeight χ (δ ij.1) (ξ ij.1) ij.2
    let Q':=fun (ij:Fin N×Fin 2)=>translationTestingWeight χ (δ (σ ij.1)) (e (ξ (σ ij.1))) ij.2
    ContinuousCoupledSolution D.region a' b' Q' f' g' u' v' c→
      ContinuousCoupledSolution D.region a b Q f g u v (pullMultipliers e σ c):=by
  intro Q Q' h
  let S:=fun x=>∑i,pullMultipliers e σ c i*Q i x
  let S':=fun x=>∑i,c i*Q' i x
  have hS:Continuous S:=continuous_finsetSum _ (fun i _=>continuous_const.mul (translationTestingWeight_continuous hχ _ _ _))
  have hS':Continuous S':=continuous_finsetSum _ (fun i _=>continuous_const.mul (translationTestingWeight_continuous hχ _ _ _))
  have hsource (x:E):S' (e x)=S x:=(multiplier_source_isometry χ δ ξ e σ c x).symm
  refine ⟨hu,hv,?_,?_,?_⟩
  · apply poisson_isometry D hg e he ((ha.mul hv).add (hf.add hS.continuousOn))
      ((ha'.mul h.hv).add (hf'.add hS'.continuousOn)) hu h.hu _ hU h.hPu
    intro x hx
    change a' (e x)*v' (e x)+(f' (e x)+S' (e x))=a x*v x+(f x+S x)
    rw [show a' (e x)=a x from hA hx,show v' (e x)=v x from hV (subset_closure hx),
      show f' (e x)=f x from hF hx,hsource]
  · apply poisson_isometry D hg e he ((hb.mul hu).add (hg₀.add hS.continuousOn))
      ((hb'.mul h.hu).add (hg₁.add hS'.continuousOn)) hv h.hv _ hV h.hPv
    intro x hx
    change b' (e x)*u' (e x)+(g' (e x)+S' (e x))=b x*u x+(g x+S x)
    rw [show b' (e x)=b x from hB hx,show u' (e x)=u x from hU (subset_closure hx),
      show g' (e x)=g x from hG hx,hsource]
  · rintro ⟨i,j⟩
    have hz (j':Fin 2):(∫x in D.region,translationTestingWeight χ (δ i) (e (ξ i)) j' x*(u' x+v' x))=0:=by
      simpa only [Q',σ.apply_symm_apply] using h.horth (σ.symm i,j')
    have ht:=pullback_moment_zero D e he χ hχ (δ i) (ξ i) (fun x=>u' x+v' x) (h.hu.add h.hv) hz j
    refine Eq.trans (setIntegral_congr_fun D.isOpen.measurableSet (fun x hx=>?_)) ht
    rw [show u' (e x)=u x from hU (subset_closure hx),show v' (e x)=v x from hV (subset_closure hx)]

end PlanarArxiv.AnnularGreen
