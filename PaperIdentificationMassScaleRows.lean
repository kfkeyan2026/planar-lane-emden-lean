import PaperIdentificationActualMatchingResidual
import PaperIdentificationRadialCoefficientBounds

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower RadialShooting
local notation "Plane" => PlanarPDE.Plane

theorem eventual_abs_bound_of_tendsto {f:ℕ→ℝ} {a:ℝ} (hf:Tendsto f atTop (𝓝 a)) :
    ∀ᶠn in atTop,|f n|≤|a|+1 :=
  (((continuous_abs.tendsto a).comp hf).eventually
    (gt_mem_nhds (show |a| < |a|+1 by linarith))).mono (fun _ hn=>hn.le)

theorem QuantizedFiniteCores.actual_mass_scale_rows_bounded {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    (hconn:IsPreconnected D.region) {p q:ℕ→ℝ}
    {hp₀:∀n,0<p n} {hq₀:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    {ρ k₀ k₁ κ m m₀ l u γ:ℝ}
    (Q:QuantizedFiniteCores D hg p q hp₀ hq₀ Z k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hγ:0<γ) (hγ1:γ≤1) (hm:2 < m-γ) (hmm:m < m₀)
    (hmass:∀t∈Icc k₀ k₁,m₀<2*(1+t) ∧ m₀<2*(1+t⁻¹))
    (hρ:0<ρ) (hball:∀a∈Q.atoms.points,closedBall (a:Plane) (8*ρ)⊆D.region)
    (hsep:∀a∈Q.atoms.points,∀b∈Q.atoms.points,b≠a→
      Disjoint (closedBall (a:Plane) (8*ρ)) (closedBall (b:Plane) (8*ρ)))
    (ξ:closure D.region→ℕ→Plane)
    (hmax:∀a∈Q.atoms.points,∀n,ξ a n∈closedBall (a:Plane) (4*ρ) ∧
      IsMaxOn (Z n).v (closedBall (a:Plane) (4*ρ)) (ξ a n))
    {a:closure D.region} (ha:a∈Q.atoms.points) {r:ℝ} (hr:0<r) (hrρ:4*r≤ρ) :
    ∃C>0,∀ᶠn in atTop,
      |q n-massA (sameCenterRadial Z (ξ a) hp hq n)*Real.log (1/peakScale Z (ξ a) n)|≤C ∧
      |p n-massB (sameCenterRadial Z (ξ a) hp hq n)*Real.log (1/peakScale Z (ξ a) n)|≤C := by
  classical
  have H:=Q.entry ρ hρ hball hsep ξ (Eventually.of_forall (fun n a ha=>hmax a ha n))
  have hkI:κ∈Icc k₀ k₁:=isClosed_Icc.mem_of_tendsto hκ (Eventually.of_forall hratio)
  have hk:0<κ:=hk₀.trans_le hkI.1
  have hres:=Q.actual_matching_residual_expSmall hconn hp hq hpt hqt hk₀ hratio hκ hJ
    hγ hγ1 hm hmm hmass hρ hball hsep ξ hmax ha hr hrρ
  have hc (b:closure D.region) (hb:b∈Q.atoms.points):=
    H.radial_coefficients_tendsto hp hq hpt hk₀ hratio hκ hJ hb
  have hca:=hc a ha
  have haA:=H.fixed_ratio_scalar_limits hk hκ ha
  have hR:Tendsto (fun n=>Perron.robinValue D hg (ξ a n)) atTop (𝓝 (Perron.robinValue D hg a)):=
    ((Perron.robinValue_C2 D hg).continuousOn.continuousAt
      (D.isOpen.mem_nhds (Q.atoms.inside a ha))).tendsto.comp (H.centers a ha)
  have hG (b:closure D.region) (hb:b∈Q.atoms.points.erase a):
      Tendsto (fun n=>Perron.green D hg (ξ a n) (ξ b n)) atTop (𝓝 (Perron.green D hg a b)):=by
    have hbF:=(Finset.mem_erase.mp hb).2
    have hne:(a:Plane)≠(b:Plane):=by
      intro he
      exact (Finset.mem_erase.mp hb).1 (Subtype.ext he.symm)
    have hcg:ContinuousAt (fun z:Plane×Plane=>Perron.green D hg z.1 z.2) ((a:Plane),(b:Plane)):=
      (Perron.green_C1 D hg (Q.atoms.inside a ha) (Q.atoms.inside b hbF) hne).continuousAt
    have hpair:Tendsto (fun n=>(ξ a n,ξ b n)) atTop (𝓝 ((a:Plane),(b:Plane))):=
      (H.centers a ha).prodMk_nhds (H.centers b hbF)
    have hlim:=hcg.tendsto.comp hpair
    simpa only [Function.comp_def] using hlim
  let c₀:=entireCoefficientMap globalSolution (massRatioParameter globalSolution κ)
  have hsumU:Tendsto (fun n=>∑b∈Q.atoms.points.erase a,
      (peakA Z (ξ b) n/peakA Z (ξ a) n)*massA (sameCenterRadial Z (ξ b) hp hq n)*
        Perron.green D hg (ξ a n) (ξ b n)) atTop
      (𝓝 (∑b∈Q.atoms.points.erase a,c₀.1.1*Perron.green D hg a b)):=by
    apply tendsto_finsetSum
    intro b hb
    have hbF:=(Finset.mem_erase.mp hb).2
    have hratio':=(H.fixed_ratio_scalar_limits hk hκ hbF).1.div haA.1 (Real.exp_pos _).ne'
    simpa only [Pi.div_apply,c₀,div_self (Real.exp_pos (1/(1+κ))).ne',one_mul] using
      (hratio'.mul (hc b hbF).fst_nhds.fst_nhds).mul (hG b hb)
  have hsumV:Tendsto (fun n=>∑b∈Q.atoms.points.erase a,
      (peakB Z (ξ b) n/peakB Z (ξ a) n)*massB (sameCenterRadial Z (ξ b) hp hq n)*
        Perron.green D hg (ξ a n) (ξ b n)) atTop
      (𝓝 (∑b∈Q.atoms.points.erase a,c₀.1.2*Perron.green D hg a b)):=by
    apply tendsto_finsetSum
    intro b hb
    have hbF:=(Finset.mem_erase.mp hb).2
    have hratio':=(H.fixed_ratio_scalar_limits hk hκ hbF).2.1.div haA.2.1 (Real.exp_pos _).ne'
    simpa only [Pi.div_apply,c₀,div_self (Real.exp_pos (κ/(1+κ))).ne',one_mul] using
      (hratio'.mul (hc b hbF).fst_nhds.snd_nhds).mul (hG b hb)
  let LU:=-c₀.2.1-2*Real.pi*c₀.1.1*Perron.robinValue D hg a+
    2*Real.pi*(∑b∈Q.atoms.points.erase a,c₀.1.1*Perron.green D hg a b)
  let LV:=-c₀.2.2-2*Real.pi*c₀.1.2*Perron.robinValue D hg a+
    2*Real.pi*(∑b∈Q.atoms.points.erase a,c₀.1.2*Perron.green D hg a b)
  have htU:Tendsto (fun n=>q n-massA (sameCenterRadial Z (ξ a) hp hq n)*Real.log (1/peakScale Z (ξ a) n))
      atTop (𝓝 LU):=by
    have ht:=(((hres.1.tendsto_zero hpt).sub hca.snd_nhds.fst_nhds).sub
      ((hca.fst_nhds.fst_nhds.mul hR).const_mul (2*Real.pi))).add (hsumU.const_mul (2*Real.pi))
    convert ht using 1
    · funext n
      dsimp only [Prod.fst,Prod.snd]
      ring
    · dsimp only [LU,c₀]
      ring
  have htV:Tendsto (fun n=>p n-massB (sameCenterRadial Z (ξ a) hp hq n)*Real.log (1/peakScale Z (ξ a) n))
      atTop (𝓝 LV):=by
    have ht:=(((hres.2.tendsto_zero hpt).sub hca.snd_nhds.snd_nhds).sub
      ((hca.fst_nhds.snd_nhds.mul hR).const_mul (2*Real.pi))).add (hsumV.const_mul (2*Real.pi))
    convert ht using 1
    · funext n
      dsimp only [Prod.fst,Prod.snd]
      ring
    · dsimp only [LV,c₀]
      ring
  refine ⟨|LU|+|LV|+1,by positivity,?_⟩
  filter_upwards [eventual_abs_bound_of_tendsto htU,eventual_abs_bound_of_tendsto htV] with n hu hv
  exact ⟨hu.trans (by linarith [abs_nonneg LV]),hv.trans (by linarith [abs_nonneg LU])⟩

end PlanarArxiv.Multicore
