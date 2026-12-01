import PaperIdentificationExteriorPotential
import PaperIdentificationExponentialAlgebra
import PaperIdentificationScalarBounds

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

theorem MulticoreEntry.normalized_exterior_expSmall {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {hp:∀n,0<p n} {hq:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    (A:EnergyAtoms D p q hp hq Z)
    {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁ κ:ℝ}
    (H:MulticoreEntry D hg p q Z A.points ξ ρ k₀ k₁)
    (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    {a:closure D.region} (ha:a∈A.points) {r:ℝ} (hr:0<r) :
    ExpSmall p (fun n=>(q n/peakA Z (ξ a) n)*
      (∫z in D.region\⋃b∈A.points,ball (ξ b n) r,Perron.green D hg (ξ a n) z*((Z n).v z)^(p n))) ∧
    ExpSmall p (fun n=>(p n/peakB Z (ξ a) n)*
      (∫z in D.region\⋃b∈A.points,ball (ξ b n) r,Perron.green D hg (ξ a n) z*((Z n).u z)^(q n))) := by
  obtain ⟨C,hC,hbound⟩:=A.moving_exterior_green_decay hg hpt hqt hk₀ hratio ξ H.centers hr
  have hx:∀ᶠn in atTop,ξ a n∈D.region:=(H.centers a ha).eventually (D.isOpen.mem_nhds (A.inside a ha))
  let f:=fun n=>∫z in D.region\⋃b∈A.points,ball (ξ b n) r,
    Perron.green D hg (ξ a n) z*((Z n).v z)^(p n)
  let g:=fun n=>∫z in D.region\⋃b∈A.points,ball (ξ b n) r,
    Perron.green D hg (ξ a n) z*((Z n).u z)^(q n)
  have hfg:∀ᶠn in atTop,|f n|+|g n|≤C*Real.exp (-(1:ℝ)*p n):=by
    filter_upwards [hbound 1 zero_le_one,hx] with n hn hx
    exact hn (ξ a n) hx
  have hf:ExpSmall p f:=⟨1,zero_lt_one,C,hC,hfg.mono (fun n hn=>
    (le_add_of_nonneg_right (abs_nonneg (g n))).trans hn)⟩
  have hg':ExpSmall p g:=⟨1,zero_lt_one,C,hC,hfg.mono (fun n hn=>
    (le_add_of_nonneg_left (abs_nonneg (f n))).trans hn)⟩
  have hkI:κ∈Icc k₀ k₁:=isClosed_Icc.mem_of_tendsto hκ (Eventually.of_forall hratio)
  have hscalar:=H.fixed_ratio_scalar_limits (hk₀.trans_le hkI.1) hκ ha
  have hfacU:=hκ.div hscalar.1 (Real.exp_pos _).ne'
  have hfacV:=(tendsto_const_nhds (x:=(1:ℝ))).div hscalar.2.1 (Real.exp_pos _).ne'
  constructor
  · apply ((hf.mul_p hpt).mul_tendsto hfacU).congr
    exact Eventually.of_forall (fun n=>by
      dsimp only [Pi.div_apply,f]
      field_simp [(hp n).ne'] )
  · apply ((hg'.mul_p hpt).mul_tendsto hfacV).congr
    exact Eventually.of_forall (fun n=>by
      dsimp only [Pi.div_apply,g]
      ring)

end PlanarArxiv.Multicore
