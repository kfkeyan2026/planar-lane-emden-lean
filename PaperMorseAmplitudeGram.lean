import PaperMorseCutoffLimits
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory DeGiorgi
open scoped Topology BigOperators InnerProductSpace
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE
local notation "E" => PlanarPDE.Plane

/-- The localized amplitude tests are actual energy vectors and their
entire finite Gram matrix tends to the strictly negative diagonal mass matrix. -/
theorem actual_cutoff_amplitude_gram (D:Domain) (p:ℕ→ℝ)
    (hp:∀n,2≤p n) (hpt:Tendsto p atTop atTop) (Z:∀n,Solution D (p n) (p n))
    {N:ℕ} (η:Fin N→E→ℝ) (hη:∀i,ContDiff ℝ 1 (η i))
    (hηc:∀i,HasCompactSupport (η i)) (hηs:∀i,tsupport (η i)⊆D.region)
    (hsep:∀i j,i≠j→Disjoint (tsupport (η i)) (tsupport (η j)))
    (M:Fin N→ℝ)
    (hmass:∀i,Tendsto (fun n=>p n*(∫x in D.region,η i x^2*((Z n).u x)^(p n+1))) atTop (𝓝 (M i)))
    (hsmall:∀i,∀ε>0,∀ᶠn in atTop,∀x∈tsupport (smoothGradField (η i)),|(Z n).u x|<ε):
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    ∃g:ℕ→Fin N→Energy D.isOpen,
      (∀n i,(j (g n i):E→ℝ)=ᵐ[volume.restrict D.region](fun x=>η i x*(Z n).u x)) ∧
      ∀i k,Tendsto (fun n=>inner ℝ (groundStateSchur D (Z n) (hp n) (hp n) (g n i)) (g n k))
        atTop (𝓝 (if i=k then -M i else 0)):=by
  classical
  intro j
  choose g hgv hgg hgQ using fun n i=>scalar_cutoff_energy D (hp n) (Z n) (η i) (hη i) (hηc i) (hηs i)
  refine ⟨g,hgv,?_⟩
  intro i k
  by_cases hik:i=k
  · subst k
    rw [if_pos rfl]
    have hcost:=cutoff_cost_tendsto_zero D (fun n=>(Z n).u) (fun n=>(Z n).continuous_u)
      (η i) (hη i) (hsmall i)
    have hinv:Tendsto (fun n=>(p n)⁻¹) atTop (𝓝 (0:ℝ)):=tendsto_inv_atTop_zero.comp hpt
    have he:Tendsto (fun n=>(p n-1)*(∫x in D.region,η i x^2*((Z n).u x)^(p n+1)))
        atTop (𝓝 (M i)):=by
      have hh:=((tendsto_const_nhds:Tendsto (fun _:ℕ=>(1:ℝ)) atTop (𝓝 1)).sub hinv).mul (hmass i)
      have hpn(n:ℕ):p n≠0:=by have:=hp n;linarith
      convert hh using 1
      · funext n;field_simp [hpn n]
      · simp
    have hh:=hcost.sub he
    simp only [zero_sub] at hh
    apply hh.congr'
    filter_upwards with n
    rw [←physicalQ_eq_schur,hgQ n i]
  · rw [if_neg hik]
    have he(n:ℕ):inner ℝ (groundStateSchur D (Z n) (hp n) (hp n) (g n i)) (g n k)=0:=
      disjoint_cutoff_schur_pairing D (hp n) (Z n) (η i) (η k) (hsep i k hik)
        (g n i) (g n k) (hgv n i) (hgv n k) (hgg n i) (hgg n k)
    simp only [he]
    exact tendsto_const_nhds

end PlanarArxiv.GroundStateEnergy
