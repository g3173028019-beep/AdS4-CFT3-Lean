import AdS4CFT3.AnnularRTExactRoundFit
import AdS4CFT3.AnnularRTExactRegulator

/-!
# Regulator admissibility of the fitted connected annulus

Matching the endpoints alone does not guarantee the intervening surface
remains in z≥δ. For near-unit log stretch both ends admit the same
worst-case exponential tilt −2. Its height is strictly increasing
near the rim and bounded below on the compact remaining half-branch.
This yields a uniform true-height inequality for all retained points.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

theorem worst_edge_retains {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (l : ℝ→ℝ)
    (L : Tendsto l (𝓝[>] (0:ℝ)) (𝓝[>] 0)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀s∈Icc (l δ) (π/2),sideHeight a 0 (-2) (l δ)≤sideHeight a 0 (-2) s := by
  obtain ⟨c,C,inc⟩ := strictly_monotone_cap A 0 (-2)
  have co : c≤π/2 := by linarith only [C.2,pi_pos]
  obtain ⟨m,M,minimum⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr co) (sideHeight_cont A 0 (-2)).continuousOn
  have pos := sideHeight_pos A.1 (show m∈Ioo (0:ℝ) π from ⟨C.1.trans_le M.1,by linarith only [M.2,pi_pos]⟩) 0 (-2)
  have U := (sideHeight_cont A 0 (-2)).continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.mp L).1
  rw [sideHeight_zero] at U
  filter_upwards [L.eventually (Ioo_mem_nhdsGT C.1),U.eventually_lt_const pos] with δ D H
  intro s S
  rcases le_total s c with sc|cs
  · exact inc.monotoneOn ⟨D.1.le,D.2.le⟩ ⟨D.1.le.trans S.1,sc⟩ S.1
  · exact H.le.trans (minimum (show s∈Icc c (π/2) from ⟨cs,S.2⟩))

theorem edge_above_its_rim {a s l k : ℝ} (A : a∈Ioo (0:ℝ) 1) (L : 0<l) (S : s∈Icc l (π/2)) (K : -2≤k)
    (H : sideHeight a 0 (-2) l≤sideHeight a 0 (-2) s) :
    zeta a l≤exp (k*(profile a 0 s-profile a 0 l))*zeta a s := by
  let D := profile a 0 s-profile a 0 l
  have p : 0≤D := sub_nonneg.mpr ((profile_strict_mono A 0).monotoneOn
    (show l∈Icc (0:ℝ) π from ⟨L.le,by linarith only [S.1,S.2,pi_pos]⟩)
    (show s∈Icc (0:ℝ) π from ⟨L.le.trans S.1,by linarith only [S.2,pi_pos]⟩) S.1)
  have down : zeta a l≤exp (-2*D)*zeta a s := by
    apply (mul_le_mul_iff_right₀ (exp_pos (-2*profile a 0 l))).mp
    rw [←mul_assoc,←exp_add,show -2*profile a 0 l+-2*D= -2*profile a 0 s by unfold D; ring]
    simpa only [sideHeight,zero_add,zeta] using H
  have t : 0≤zeta a s := (zeta_interior A ⟨L.trans_le S.1,by linarith only [S.2,pi_pos]⟩).1.le
  exact down.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_right K p)) t)

theorem fitted_depth_retains {a r R : ℝ} (A : a∈Ioo (0:ℝ) 1) (rp : 0<r) (sep : r<R) (fit : halfWidth a=boundaryWidth r R) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀s∈Icc (exactAngle a r δ) (π-exactAngle a R δ),δ≤(fittedRZ a r R δ s).2 := by
  let l := exactAngle a r
  let h := exactAngle a R
  let k := fitSlope a r R
  have Hk := fit_slope_tends A rp sep fit
  filter_upwards [worst_edge_retains A l (exact_angle_tends rp A.1),worst_edge_retains A h (exact_angle_tends (rp.trans sep) A.1),
    exact_angle_spec rp A.1,exact_angle_spec (rp.trans sep) A.1,Hk.eventually_const_lt (by norm_num : (0:ℝ)<1),
    Hk.eventually_lt_const (by norm_num : (1:ℝ)<2),fixed_rims_exact A rp sep] with δ L H lf hf kpos k2 ends
  have lt : 0<l δ := lf.1.1
  have ht : 0<h δ := hf.1.1
  let U := fittedLog a r R δ
  have scale (s t : ℝ) : U s=U t+k δ*(profile a 0 s-profile a 0 t) := by unfold U k fittedLog; ring
  have changeZ {s t w : ℝ} (rel : U s=U t+w) (cost : zeta a t≤exp w*zeta a s) :
      (fittedRZ a r R δ t).2≤(fittedRZ a r R δ s).2 := by
    change exp (U t)*zeta a t≤exp (U s)*zeta a s
    rw [rel,exp_add,mul_assoc]; exact mul_le_mul_of_nonneg_left cost (exp_pos _).le
  intro s S
  rcases le_total s (π/2) with front|back
  · have D : s∈Icc (l δ) (π/2) := ⟨S.1,front⟩
    have U := edge_above_its_rim A lt D (show -2≤k δ by linarith only [kpos]) (L s D)
    have B := changeZ (scale s (l δ)) U
    simpa only [l,ends.1] using B
  · let x := π-s
    have X : x∈Icc (h δ) (π/2) := ⟨by dsimp [x,h]; linarith only [S.2],by unfold x; linarith only [back]⟩
    have Z := edge_above_its_rim A ht X (show -2≤ -k δ by linarith only [k2]) (H x X)
    have e1 := profile_reflection a 0 A x
    have e2 := profile_reflection a 0 A (h δ)
    have sx : π-x=s := by unfold x; ring
    rw [sx] at e1
    have U' : U s=U (π-h δ)+(-k δ)*(profile a 0 x-profile a 0 (h δ)) := by
      rw [scale s (π-h δ)]
      linear_combination (norm:=ring_nf) k δ*e1-k δ*e2
    have eq : zeta a (π-h δ)=zeta a (h δ) := by simp [zeta]
    have ex : zeta a x=zeta a s := by simp [x,zeta]
    rw [ex,←eq] at Z
    have B := changeZ U' Z
    simpa only [h,ends.2] using B

#print axioms fitted_depth_retains
end AdS4CFT3.AnnularRT
