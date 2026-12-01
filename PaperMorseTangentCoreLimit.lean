import PaperMorseTangentTransport
import PaperMorseRescaledSpatialDerivative

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.Construction
open GroundStateEnergy RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Compact rescaled disks eventually lie in the plateau of their own
transport cutoff and outside the support of every other centre cutoff. -/
theorem transported_cutoff_on_core {N:ℕ} {Ω:Set E} {ρ:ℝ} (hρ:0<ρ)
    (ξ:ℕ→Fin N→E) (δ:ℕ→Fin N→ℝ) (hd:∀n i,0<δ n i)
    (hdt:∀i,Tendsto (fun n=>δ n i) atTop (𝓝 0))
    (hi:∀n i,ball (ξ n i) (4*ρ)⊆Ω)
    (hs:∀n i j,i≠j→Disjoint (ball (ξ n i) (4*ρ)) (ball (ξ n j) (4*ρ)))
    {ζ:ℝ→ℝ} (hone:∀s,0 ≤ s → s ≤ 13*ρ/4 → ζ s=1) (hcut:∀s,7*ρ/2 ≤ s → ζ s=0)
    (i j:Fin N) (R:ℝ):
    ∀ᶠn in atTop,∀y∈closedBall (0:E) R,
      let x:=ξ n j+δ n j • y
      x∈Ω ∧ ζ ‖x-ξ n i‖=if j=i then 1 else 0:=by
  have hlim:Tendsto (fun n=>δ n j*R) atTop (𝓝 0):=by simpa only [zero_mul] using (hdt j).mul_const R
  filter_upwards [hlim.eventually (gt_mem_nhds hρ)] with n hn y hy x
  have hrad:‖x-ξ n j‖<ρ:=by
    simp only [x,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (hd _ _)]
    exact (mul_le_mul_of_nonneg_left (by simpa only [mem_closedBall,dist_zero_right] using hy) (hd _ _).le).trans_lt hn
  have hball:x∈ball (ξ n j) (4*ρ):=by rw [mem_ball,dist_eq_norm];linarith
  refine ⟨hi n j hball,?_⟩
  by_cases hji:j=i
  · subst j
    simpa only [if_true] using hone _ (norm_nonneg _) (by linarith : ‖x-ξ n i‖≤13*ρ/4)
  · have hh:x∉ball (ξ n i) (4*ρ):=fun hh=>Set.disjoint_left.mp (hs n j i hji) hball hh
    simp only [mem_ball,dist_eq_norm,not_lt] at hh
    simpa only [if_neg hji] using hcut _ (by linarith : 7*ρ/2≤‖x-ξ n i‖)

/-- Local profile of the *ordinary* centre tangent. The sign comes from
the conversion between ordinary and transported derivatives. -/
theorem ordinary_tangent_core_limit {N:ℕ} {Ω:Set E} {ρ:ℝ} (hρ:0<ρ)
    {p:ℕ→ℝ} (hp:∀n,0<p n) (ξ:ℕ→Fin N→E) (δ:ℕ→Fin N→ℝ)
    (hd:∀n i,0<δ n i) (hdt:∀i,Tendsto (fun n=>δ n i) atTop (𝓝 0))
    (hi:∀n i,ball (ξ n i) (4*ρ)⊆Ω)
    (hs:∀n i j,i≠j→Disjoint (ball (ξ n i) (4*ρ)) (ball (ξ n j) (4*ρ)))
    {ζ:ℝ→ℝ} (hone:∀s,0 ≤ s → s ≤ 13*ρ/4 → ζ s=1) (hcut:∀s,7*ρ/2 ≤ s → ζ s=0)
    (i:Fin N) (T g:ℕ→E→ℝ) (G:E→ℝ) {C:ℝ}
    (ht:∀n x,x∈Ω→|T n x+ζ ‖x-ξ n i‖*(2*g n x)|≤C/p n)
    (hg:∀R,TendstoUniformlyOn (fun n y=>p n*δ n i*g n (ξ n i+δ n i • y))
      G atTop (closedBall 0 R)):
    ∀j R,TendstoUniformlyOn (fun n y=>p n*δ n i*T n (ξ n j+δ n j • y))
      (fun y=>if j=i then -2*G y else 0) atTop (closedBall 0 R):=by
  intro j R
  have hsmall:Tendsto (fun n=>C*δ n i) atTop (𝓝 0):=by simpa only [mul_zero] using (hdt i).const_mul C
  have hplateau:=transported_cutoff_on_core hρ ξ δ hd hdt hi hs hone hcut i j R
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hg':=Metric.tendstoUniformlyOn_iff.mp (hg R) (ε/4) (by positivity)
  filter_upwards [hplateau,hsmall.eventually (gt_mem_nhds (half_pos hε)),hg'] with n hn hc hgn y hy
  let x:=ξ n j+δ n j • y
  have h:=ht n x (hn y hy).1
  rw [(hn y hy).2] at h
  have hB:|p n*δ n i*(T n x+(if j=i then 1 else 0)*(2*g n x))|≤C*δ n i:=by
    rw [abs_mul,abs_of_pos (mul_pos (hp _) (hd _ _))]
    exact (mul_le_mul_of_nonneg_left h (mul_nonneg (hp _).le (hd _ _).le)).trans_eq (by field_simp [(hp n).ne'])
  rw [Real.dist_eq]
  by_cases hji:j=i
  · subst j
    simp only [if_true,one_mul] at hB ⊢
    have hg₁:=hgn y hy
    rw [Real.dist_eq] at hg₁
    change |G y-p n*δ n i*g n x|<ε/4 at hg₁
    change |(-2)*G y-p n*δ n i*T n x|<ε
    apply abs_lt.mpr
    constructor <;> nlinarith only [(abs_le.mp hB).1,(abs_le.mp hB).2,(abs_lt.mp hg₁).1,(abs_lt.mp hg₁).2,hc]
  · simp only [if_neg hji,zero_mul,add_zero] at hB
    simp only [if_neg hji,zero_sub,abs_neg]
    exact hB.trans_lt (hc.trans (half_lt_self hε))

end PlanarArxiv.Construction
