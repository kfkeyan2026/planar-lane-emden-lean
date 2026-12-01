import PaperAnnulusPolygonMeasures
import PaperCorollary29

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE MeasureTheory
open scoped Topology NNReal BigOperators BoundedContinuousFunction
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.ReducedEquations PlanarPDE.LeastEnergy.Actual
open PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

variable {k:ℕ} [NeZero k] {r b k₀ k₁:ℝ} {hr:0<r} {hrb:r<b}
    {hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x}

theorem PolygonBranch.scaled_energy_path (S:PolygonBranch k hr hrb hg k₀ k₁) (W:S.family.ProfileFamily S.threshold)
    (hk₀:0<k₀) (hk:k₀ ≤ k₁) {p:ℕ→ℝ} (hp:∀n,W.start ≤ p n) (hpt:Tendsto p atTop atTop)
    (κ:ℕ→Icc k₀ k₁):
    let Z:=fun n=>S.solution (p n) ((le_max_right _ _).trans (W.large.trans (hp n))) (κ n)
    Tendsto (fun n=>P (p n) ((κ n:ℝ)*p n)*solutionEnergy (Z n)) atTop (𝓝 (atomMass*(k:ℝ))):=by
  intro Z
  have hp0 n:0<p n:=(S.family.constants.2.2.2.1).trans_le ((le_max_left _ _).trans (W.large.trans (hp n)))
  have hqt:Tendsto (fun n=>(κ n:ℝ)*p n) atTop atTop:=tendsto_atTop_mono
    (fun n=>mul_le_mul_of_nonneg_right (κ n).property.1 (hp0 n).le) (hpt.const_mul_atTop hk₀)
  apply tendsto_of_strictMono_further
  intro j hj
  let rad n:ℝ:=S.radius (p n) ((le_max_right _ _).trans (W.large.trans (hp n))) (κ n)
  obtain ⟨a,ha,l,hl,hκ⟩:=(isCompact_Icc:IsCompact (Icc k₀ k₁)).tendsto_subseq'
    (Eventually.of_forall (fun n=>(κ (j n)).property)).frequently
  obtain ⟨s,_hs,m,hm,hs⟩:=(isCompact_Icc:IsCompact (Icc S.u S.v)).tendsto_subseq'
    (x:=fun n=>rad (j (l n))) (Eventually.of_forall
      (fun n=>(S.radius _ ((le_max_right _ _).trans (W.large.trans (hp (j (l n)))) ) (κ (j (l n)))).property)).frequently
  let J:=j∘l∘m
  have hJ:StrictMono J:=hj.comp (hl.comp hm)
  have hκ':Tendsto (fun n=>(κ (J n):ℝ)) atTop (𝓝 a):=hκ.comp hm.tendsto_atTop
  have hapos:=hk₀.trans_le ha.1
  have he:=(S.path_energy W hk₀ hk (fun n=>hp (J n)) (hpt.comp hJ.tendsto_atTop)
    (fun n=>κ (J n)) hκ' hapos hs (BoundedContinuousFunction.const E (1:ℝ))).1
  have hV:Tendsto (fun n=>p (J n)*(∫x in annulus r b,(Z (J n)).v x^(p (J n)+1))) atTop
      (𝓝 (2*Real.pi*Real.exp 1*radialB a*(k:ℝ))):=by simpa [Z,annulusDomain] using he
  have hratio:Tendsto (fun n=>endpointExponentRatio (κ (J n):ℝ)) atTop (𝓝 (endpointExponentRatio a)):=by
    unfold endpointExponentRatio
    exact (tendsto_const_nhds.mul hκ').div (tendsto_const_nhds.add hκ') (by positivity)
  have H:=hratio.mul hV
  have halg:endpointExponentRatio a*(2*Real.pi*Real.exp 1*radialB a*(k:ℝ))=atomMass*(k:ℝ):=by
    unfold atomMass
    calc
      _=2*Real.pi*Real.exp 1*(endpointExponentRatio a*radialB a)*(k:ℝ):=by ring
      _=_:=by rw [endpointExponentRatio_radialB hapos];ring
  rw [halg] at H
  refine ⟨l∘m,hl.comp hm,H.congr' ?_⟩
  filter_upwards [(hpt.comp hJ.tendsto_atTop).eventually_gt_atTop 1,
    (hqt.comp hJ.tendsto_atTop).eventually_gt_atTop 1] with n hn hq
  have hq':1<(κ (J n):ℝ)*p (J n):=hq
  have ht:1<p (J n):=hn
  have hx:solutionEnergy (Z (J n))=∫x in annulus r b,(Z (J n)).v x^(p (J n)+1):=
    (PlanarPDE.EnergyGrowth.classical_solution_energy_identity _ (annulus_C4_graph hr hrb) ht hq' _).2.2.2.1
  have hscale:P (p (J n)) ((κ (J n):ℝ)*p (J n))=endpointExponentRatio (κ (J n):ℝ)*p (J n):=
    (endpointExponent_eq (hp0 _) (hk₀.trans_le (κ (J n)).property.1)).symm
  change endpointExponentRatio (κ (J n):ℝ)*(p (J n)*_) = P (p (J n)) ((κ (J n):ℝ)*p (J n))*solutionEnergy (Z (J n))
  rw [hscale,hx,mul_assoc]

end PlanarArxiv.AnnularGreen
