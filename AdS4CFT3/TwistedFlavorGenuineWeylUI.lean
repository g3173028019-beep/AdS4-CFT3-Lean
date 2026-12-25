import AdS4CFT3.TwistedFlavorWeylLayer
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
/-!
# Uniform integrability of the actual vector-multiplet Weyl logarithm

The original four-flavor Bethe saddle enters through the signed variational
curvature, recovery of its quantitative Gram budget, phase quantization
and disk chord clearance. The resulting short-distance bound requires
no density replacement, no neighbor-spacing ansatz, and no independence
of the two angular marks. Both physical chiral rows follow at once.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent Baryonic
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

theorem genuine_weyl_modulus {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) :
    ∃ B:ℝ,0<B ∧ ∀ {δ ε:ℝ},0<δ → 2*δ≤1 → 0<ε →
      ∀ᶠ N:ℕ in atTop,∀ w:Point N,State p (levelTime k hk) η w →
      nearMass w δ (weylChordCost w)≤B*(δ*(log 2+2)-δ*log δ)+ε := by
  obtain ⟨B,bp,census⟩:=true_mesoscopic_census hk ha hb h
  obtain ⟨A,ap,cap⟩:=genuine_weyl_log_cap ha hb hk
  refine ⟨B,bp,?_⟩
  intro δ ε dp d1 ep
  have tiny:Tendsto (fun N:ℕ=>(A*B)*(logProfile N*coreRadius N)) atTop (𝓝 0) := by
    simpa using core_radius_log_vanish.const_mul (A*B)
  filter_upwards [eventually_gt_atTop (0:ℕ),census,core_radius_vanish.eventually_lt_const dp,
    tiny.eventually_lt_const ep] with N hn vc ra t
  intro w S
  have small : coreRadius N≤δ:=ra.le
  have pp:=logProfile_one hn
  have wl : 0≤A*logProfile N:=mul_nonneg ap.le (zero_le_one.trans pp)
  have finite:= finite_weyl_window hk hn S (core_radius_pos hn) small (by linarith) wl bp.le
    (fun i j ij near=>cap hn S i j ij (by linarith only [near,small,d1,dp]))
    (fun t ht=>vc w S t ht.1 (by linarith only [ht.2,d1]))
  have c0:=mul_nonneg bp.le (core_radius_pos hn).le
  change (A*B)*(logProfile N*coreRadius N)<ε at t
  nlinarith only [finite,t,c0]

private theorem microscopic_window_choice (B:ℝ) {ε:ℝ} (ep:0<ε) :
    ∃δ:ℝ,0<δ ∧ 2*δ≤1 ∧ B*(δ*(log 2+2)-δ*log δ)<ε := by
  let f:=fun t:ℝ=>B*(t*(log 2+2)-t*log t)
  have ct : Continuous f := continuous_const.mul ((continuous_id.mul_const _).sub Real.continuous_mul_log)
  have lim : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have v : f 0=0 := by simp [f]
    simpa only [v] using ((ct.continuousAt (x:=0)).continuousWithinAt (s:=Ioi (0:ℝ))).tendsto
  have sb : ∀ᶠ x:ℝ in 𝓝[>] 0,x<1/2 := by
    exact eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num))
  have above : ∀ᶠ x:ℝ in 𝓝[>] (0:ℝ),0<x := self_mem_nhdsWithin
  obtain ⟨δ,a,b,c⟩ := (above.and
    (sb.and (lim.eventually_lt_const ep))).exists
  exact ⟨δ,a,by linarith,c⟩

theorem genuine_weyl_uniform_integrability {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) {ε:ℝ} (ep:0<ε) :
    ∃δ:ℝ,0<δ ∧ 2*δ≤1 ∧ ∀ᶠ N:ℕ in atTop,∀ w:Point N,State p (levelTime k hk) η w →
    nearMass w δ (weylChordCost w)<ε := by
  obtain ⟨B,_,modulus⟩:=genuine_weyl_modulus hk ha hb h
  obtain ⟨δ,dp,small,e⟩:=microscopic_window_choice B (half_pos ep)
  refine ⟨δ,dp,small,?_⟩
  filter_upwards [modulus dp small (half_pos ep)] with N near
  intro w S;linarith only [near w S,e]

theorem true_chiral_uv_integrable {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) {ε:ℝ} (ep:0<ε) :
    ∃δ:ℝ,0<δ ∧ 2*δ≤1 ∧ ∀ᶠ N:ℕ in atTop,∀ w:Point N,State p (levelTime k hk) η w →
      nearMass w δ (fun i j=>genuineDiskPair p w i j+|signedPairAt p w i j|)<ε := by
  obtain ⟨δ,dp,small,E⟩:=genuine_weyl_uniform_integrability hk ha hb h (show 0<ε/8 by linarith)
  refine ⟨δ,dp,small,?_⟩
  filter_upwards [E] with N r;intro w S
  linarith only [true_small_window_cost hk S δ,r w S]
#print axioms genuine_weyl_modulus
#print axioms genuine_weyl_uniform_integrability
#print axioms true_chiral_uv_integrable
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
