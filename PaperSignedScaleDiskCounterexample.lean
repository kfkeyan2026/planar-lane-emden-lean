import PaperSignedScaleDiskData
import CommonConcentrationOriginalStatement
import SignedScaleAudit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open scoped Topology
namespace PlanarArxiv.SignedScale
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration PlanarPDE.DiskAllPath
open PlanarArxiv.Multicore
local notation "E" => PlanarPDE.Plane

/-- An actual unit-disk path satisfying the hypotheses of Lemma 5.12
under the alternative convention that permits negative blow-up scales. -/
structure SignedDiskExample where
  j : ℕ→ℕ
  increasing : StrictMono j
  δ : ℕ→ℝ
  A : ℕ→ℝ
  B : ℕ→ℝ
  U : E→ℝ
  V : E→ℝ
  tends : Tendsto (diskExponent∘j) atTop atTop
  shrinks : Tendsto δ atTop (𝓝 0)
  negative : ∀n,δ n<0
  positive : ∀n,0<A n ∧ 0<B n
  prefactors : ∀n,(δ n)^2*diskExponent (j n)*(B n)^(diskExponent (j n))/A n=1 ∧
    (δ n)^2*diskExponent (j n)*(A n)^(diskExponent (j n))/B n=1
  entire : ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
    (∀x,-Laplacian.laplacian U x=Real.exp (V x)) ∧ (∀x,-Laplacian.laplacian V x=Real.exp (U x)) ∧
    Integrable (fun x=>Real.exp (U x)) ∧ Integrable (fun x=>Real.exp (V x))
  localC2 :
    let u:=fun n (y:E)=>diskExponent (j n)*((diskPair (j n)).u (δ n • y)/A n-1)
    let v:=fun n (y:E)=>diskExponent (j n)*((diskPair (j n)).v (δ n • y)/B n-1)
    ∀T>0,
      TendstoUniformlyOn u U atTop (closedBall 0 T) ∧ TendstoUniformlyOn v V atTop (closedBall 0 T) ∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (u n)) (fderiv ℝ U) atTop (closedBall 0 T) ∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (v n)) (fderiv ℝ V) atTop (closedBall 0 T) ∧
      TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ 2 (u n)) (iteratedFDeriv ℝ 2 U) atTop (closedBall 0 T) ∧
      TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ 2 (v n)) (iteratedFDeriv ℝ 2 V) atTop (closedBall 0 T)
  masses : 2 < (∫x,Real.exp (V x))/(2*Real.pi) ∧ 2 < (∫x,Real.exp (U x))/(2*Real.pi)

theorem signed_disk_example_exists : Nonempty SignedDiskExample := by
  let hg:=fun x (hx:x∈frontier unitDisk.region)=>c4_graph_implies_c2_graph (disk_C4_graph x hx)
  have hr:∀n,diskExponent n/diskExponent n∈Icc (1:ℝ) 1:=fun n=>by simp [(diskExponent_pos n).ne']
  have ha:diskOrigin∈diskPairAtoms.points:=by rw [diskPairAtoms_points];simp
  have hball:closedBall (diskOrigin:E) (1/2)⊆unitDisk.region:=by
    apply closedBall_subset_ball
    norm_num
  have hs:∀b∈diskPairAtoms.points,b≠diskOrigin→(1/2:ℝ)<dist b diskOrigin:=by
    intro b hb hne
    rw [diskPairAtoms_points] at hb
    exact (hne (Finset.mem_singleton.mp hb)).elim
  have hcenter:∀_n:ℕ,(0:E)∈closedBall (diskOrigin:E) (1/2):=fun _=>mem_closedBall_self (by norm_num)
  let B:=fun n=>(diskPair n).v 0
  let A:=fun n=>(diskExponent n/diskExponent n)^(1/(diskExponent n+1))*(B n)^((diskExponent n+1)/(diskExponent n+1))
  let s:=fun n=>Real.sqrt (A n/(diskExponent n*(B n)^(diskExponent n)))
  have hB(n:ℕ):0<B n:=(diskPair n).positive_v 0 (by change dist (0:E) 0 < 1;simp)
  obtain ⟨ht,hpref⟩:=actual_v_peak_scale unitDisk hg disk_preconnected diskExponent diskExponent
    diskExponent_pos diskExponent_pos diskExponent_tendsto diskExponent_tendsto diskPair (by norm_num : (0:ℝ)<1)
    hr diskPairAtoms ha (by norm_num : (0:ℝ)<1/2) hball hs (fun _=>0) hcenter diskPair_max
  change Tendsto s atTop (𝓝 0) at ht
  change ∀n,0<A n ∧ 0<s n ∧ (s n)^2*diskExponent n*(B n)^(diskExponent n)/A n=1 ∧
    (s n)^2*diskExponent n*(A n)^(diskExponent n)/B n=1 at hpref
  obtain ⟨U,V,j,hj,hU,hV,heU,heV,hiU,hiV,hV0,hVmax,h01,h2⟩:=actual_v_peak_C2_subsequence
    unitDisk hg disk_preconnected diskExponent diskExponent diskExponent_pos diskExponent_pos
    diskExponent_tendsto diskExponent_tendsto diskPair (by norm_num : (0:ℝ)<1) hr diskPairAtoms ha
    (by norm_num : (0:ℝ)<1/2) hball hs (fun _=>0) hcenter diskPair_max
  have hmass:=(finite_mass_limit_centered_at_origin hU hV heU heV hiU hiV hV0 hVmax).2.2
  refine ⟨⟨j,hj,(fun n=> -(s (j n))),A∘j,B∘j,U,V,diskExponent_tendsto.comp hj.tendsto_atTop,
    by simpa using (ht.comp hj.tendsto_atTop).neg,fun n=>neg_lt_zero.mpr (hpref (j n)).2.1,
    fun n=>⟨(hpref (j n)).1,hB _⟩,fun n=>by simpa only [neg_sq,Function.comp_apply] using (hpref (j n)).2.2,
    ⟨hU,hV,heU,heV,hiU,hiV⟩,?_,⟨hmass.1,hmass.2.1⟩⟩⟩
  intro u v T hT
  let u₀:=fun n (y:E)=>diskExponent (j n)*((diskPair (j n)).u (s (j n) • y)/A (j n)-1)
  let v₀:=fun n (y:E)=>diskExponent (j n)*((diskPair (j n)).v (s (j n) • y)/B (j n)-1)
  have heu:u=u₀:=by funext n y;dsimp [u,u₀];rw [neg_smul,(diskPair_even _ _).1]
  have hev:v=v₀:=by funext n y;dsimp [v,v₀];rw [neg_smul,(diskPair_even _ _).2]
  rw [heu,hev]
  obtain ⟨h₁,h₂,h₃,h₄⟩:=h01 T
  obtain ⟨h₅,h₆⟩:=h2 T hT
  simp only [zero_add] at h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

/-- Both masses in the printed rescaled balls are identically zero,
although the limiting entire profile has positive masses. -/
theorem signed_disk_mass_contradiction (X:SignedDiskExample):
    let u:=fun n (y:E)=>diskExponent (X.j n)*((diskPair (X.j n)).u (X.δ n • y)/X.A n-1)
    let v:=fun n (y:E)=>diskExponent (X.j n)*((diskPair (X.j n)).v (X.δ n • y)/X.B n-1)
    (∀n,(∫y in ball (0:E) ((1/2)/X.δ n),(1+v n y/diskExponent (X.j n))^(diskExponent (X.j n)))=0 ∧
      (∫y in ball (0:E) ((1/2)/X.δ n),(1+u n y/diskExponent (X.j n))^(diskExponent (X.j n)))=0) ∧
    (0:ℝ)*0≤2*(0+0) ∧
    (0≠(∫x,Real.exp (X.V x))/(2*Real.pi) ∧ 0≠(∫x,Real.exp (X.U x))/(2*Real.pi)) := by
  intro u v
  refine ⟨?_,by norm_num,ne_of_lt (lt_trans (by norm_num) X.masses.1),ne_of_lt (lt_trans (by norm_num) X.masses.2)⟩
  intro n
  rw [ball_eq_empty.mpr (div_neg_of_pos_of_neg (by norm_num : 0<(1/2:ℝ)) (X.negative n)).le]
  simp

end PlanarArxiv.SignedScale
