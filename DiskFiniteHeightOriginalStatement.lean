import DiskFiniteHeightRealization

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarPDE.DiskFiniteHeight

/-- Finite limits of the actual closed-disk maximum values, with no
ordering or uniform early-exponent threshold imposed on the real path. -/
def FinitePeakLimitPair (M N:ℝ) : Prop :=
  ∃p q:ℕ→ℝ,Tendsto p atTop atTop ∧ Tendsto q atTop atTop ∧
    ∃S:∀n,Solution unitDisk (p n) (q n),
      Tendsto (fun n=>peak unitDisk (S n).u) atTop (𝓝 M) ∧
      Tendsto (fun n=>peak unitDisk (S n).v) atTop (𝓝 N)

theorem actual_peak_center_eventually (p q:ℕ→ℝ)
    (hp:Tendsto p atTop atTop) (hq:Tendsto q atTop atTop)
    (S:∀n,Solution unitDisk (p n) (q n)) :
    ∀ᶠn in atTop,peak unitDisk (S n).u=(S n).u 0 ∧ peak unitDisk (S n).v=(S n).v 0 := by
  filter_upwards [hp.eventually_gt_atTop 1,hq.eventually_gt_atTop 1] with n hpn hqn
  have hrad := DiskAllPositive.actual_disk_radial (S n) hpn hqn
  exact ⟨(S n).disk_peak_at_center_u hrad.1 hrad.2,(S n).disk_peak_at_center_v hrad.1 hrad.2⟩

theorem finitePeakLimitPair_iff_central (M N:ℝ) :
    FinitePeakLimitPair M N ↔ CentralRealizable M N := by
  constructor
  · rintro ⟨p,q,hp,hq,S,hM,hN⟩
    have he := actual_peak_center_eventually p q hp hq S
    exact ⟨p,q,hp,hq,S,hM.congr' (he.mono fun _ hn=>hn.1),hN.congr' (he.mono fun _ hn=>hn.2)⟩
  · rintro ⟨p,q,hp,hq,S,hM,hN⟩
    have he := actual_peak_center_eventually p q hp hq S
    exact ⟨p,q,hp,hq,S,hM.congr' (he.mono fun _ hn=>hn.1.symm),hN.congr' (he.mono fun _ hn=>hn.2.symm)⟩

/-- The complete set of finite pairs is the original compact-ratio
curve together with the two endpoint rays, with actual realization. -/
theorem original_disk_finite_height_limits :
    {z:ℝ×ℝ | FinitePeakLimitPair z.1 z.2} =
      {z:ℝ×ℝ | ∃κ:ℝ,0 < κ ∧ z=(Real.exp (1/(1+κ)),Real.exp (κ/(1+κ)))} ∪
        ({1} ×ˢ Ici (Real.exp 1)) ∪ (Ici (Real.exp 1) ×ˢ {1}) := by
  ext z
  simp only [mem_ofPred_eq,mem_union,mem_prod,mem_singleton_iff,mem_Ici,
    finitePeakLimitPair_iff_central,centralRealizable_iff_allowed,AllowedPair,Prod.ext_iff]
  constructor
  · rintro (⟨κ,hκ,hM,hN⟩|h|h)
    · exact Or.inl (Or.inl ⟨κ,hκ,hM,hN⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rintro ((h|h)|h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

end PlanarPDE.DiskFiniteHeight
