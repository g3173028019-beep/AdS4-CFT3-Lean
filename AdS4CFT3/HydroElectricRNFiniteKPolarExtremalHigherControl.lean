import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalThirdJet
/-!
# Closure of actual differentiated forcing bounds

All smooth coefficients and previously controlled radial derivatives
are uniformly bounded on the finite extremal exterior. The next
two forcing derivatives are affine in the highest unknown T,T'.
The abstract endpoint estimate therefore applies without imposing
any independent high-derivative boundary regularity.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

def RadialBound (F:ℝ→ℂ):Prop:=∃B:ℝ,0≤B∧∀x∈Ioo (0:ℝ) 1,‖F x‖≤B

lemma RadialBound.cont {F:ℝ→ℂ} (C:ContinuousOn F (Icc (0:ℝ) 1)) : RadialBound F:=by
  obtain ⟨M,Mb⟩:=isCompact_Icc.bddAbove_image C.norm
  exact ⟨max M 0,le_max_right _ _,fun x X=>(Mb ⟨x,⟨X.1.le,X.2.le⟩,rfl⟩).trans (le_max_left _ _)⟩

lemma RadialBound.add {F G:ℝ→ℂ} (A:RadialBound F) (B:RadialBound G):
    RadialBound (fun x=>F x+G x):=by
  obtain ⟨m,m0,mb⟩:=A
  obtain ⟨n,n0,nb⟩:=B
  exact ⟨m+n,by positivity,fun x X=>(norm_add_le _ _).trans (add_le_add (mb x X) (nb x X))⟩
lemma RadialBound.sub {F G:ℝ→ℂ} (A:RadialBound F) (B:RadialBound G):
    RadialBound (fun x=>F x-G x):=by
  obtain ⟨m,m0,mb⟩:=A
  obtain ⟨n,n0,nb⟩:=B
  exact ⟨m+n,by positivity,fun x X=>(norm_sub_le _ _).trans (add_le_add (mb x X) (nb x X))⟩
lemma RadialBound.mul {F G:ℝ→ℂ} (A:RadialBound F) (B:RadialBound G):
    RadialBound (fun x=>F x*G x):=by
  obtain ⟨m,m0,mb⟩:=A
  obtain ⟨n,n0,nb⟩:=B
  exact ⟨m*n,by positivity,fun x X=>by rw [norm_mul];exact mul_le_mul (mb x X) (nb x X) (norm_nonneg _) m0⟩
lemma RadialBound.scale {F:ℝ→ℂ} (A:RadialBound F) (b:ℂ):
    RadialBound (fun x=>b*F x):=by
  obtain ⟨m,m0,mb⟩:=A
  exact ⟨‖b‖*m,by positivity,fun x X=>by rw [norm_mul];exact mul_le_mul_of_nonneg_left (mb x X) (norm_nonneg _)⟩

lemma RadialBound.affine {F C:ℝ→ℂ} (A:RadialBound F) (B:RadialBound C) (T:ℝ→ℂ):
    ∃M:ℝ,0≤M∧∀x∈Ioo (0:ℝ) 1,‖F x+C x*T x‖≤M*(1+‖T x‖):=by
  obtain ⟨m,m0,mb⟩:=A
  obtain ⟨n,n0,nb⟩:=B
  refine ⟨m+n,by positivity,?_⟩
  intro x X
  calc
    _≤‖F x‖+‖C x*T x‖:=norm_add_le _ _
    _≤m+n*‖T x‖:=by rw [norm_mul];exact add_le_add (mb x X) (mul_le_mul_of_nonneg_right (nb x X) (norm_nonneg _))
    _≤(m+n)*(1+‖T x‖):=by nlinarith [mul_nonneg m0 (norm_nonneg (T x))]
lemma RadialBound.affine2 {F C D:ℝ→ℂ} (A:RadialBound F) (B:RadialBound C) (E:RadialBound D)
    (T Td:ℝ→ℂ):
    ∃M:ℝ,0≤M∧∀x∈Ioo (0:ℝ) 1,‖F x+C x*T x+D x*Td x‖≤M*(1+‖T x‖+‖Td x‖):=by
  obtain ⟨m,m0,mb⟩:=A
  obtain ⟨n,n0,nb⟩:=B
  obtain ⟨k,k0,kb⟩:=E
  refine ⟨m+n+k,by positivity,?_⟩
  intro x X
  calc
    _≤‖F x‖+‖C x*T x‖+‖D x*Td x‖:=(norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _≤m+n*‖T x‖+k*‖Td x‖:=by
      rw [norm_mul,norm_mul]
      exact add_le_add (add_le_add (mb x X) (mul_le_mul_of_nonneg_right (nb x X) (norm_nonneg _)))
        (mul_le_mul_of_nonneg_right (kb x X) (norm_nonneg _))
    _≤(m+n+k)*(1+‖T x‖+‖Td x‖):=by
      nlinarith [mul_nonneg m0 (norm_nonneg (T x)),mul_nonneg m0 (norm_nonneg (Td x)),
        mul_nonneg n0 (norm_nonneg (Td x)),mul_nonneg k0 (norm_nonneg (T x))]

lemma ext_V4_bound {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c):RadialBound (extV4 K c):=
  RadialBound.cont (fun x X=>(ext_V5 K0 rt X).continuousAt.continuousWithinAt)
lemma ext_V5_bound {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c):RadialBound (extV5 K c):=by
  apply RadialBound.cont
  intro x X
  exact (((((((ext_load_smooth_order 5 K0 rt X).derivWithin (m:=4) (by norm_num)).derivWithin
    (m:=3) (by norm_num)).derivWithin (m:=2) (by norm_num)).derivWithin
    (m:=1) (by norm_num)).derivWithin (m:=0) (by norm_num))).continuousAt.continuousWithinAt

structure ExtLowerBounds (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ):Prop where
  y:RadialBound Y
  q:RadialBound (extLightSlope K c s Y)
  z:RadialBound (extZ K c s Y)
  v:RadialBound (loadP 3 K c)
  v1:RadialBound (extVD K c)
  v2:RadialBound (extVDD K c)
  v3:RadialBound (extVDDD K c)
  v4:RadialBound (extV4 K c)
  v5:RadialBound (extV5 K c)
  p2:RadialBound extPDD
  p3:RadialBound extPDDD
  p4:RadialBound extPDDDD

lemma ext_lower_bounds {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):ExtLowerBounds K c s Y:=by
  obtain ⟨B,B1,Bb⟩:=ext_Z_coeff_bounds K0 rt S s0 A
  have B0:0≤B:=by linarith
  exact ⟨⟨B,B0,fun x X=>(Bb x X).1⟩,⟨B,B0,fun x X=>(Bb x X).2.1⟩,
    ext_Z_bounded K0 rt S s0 A,⟨B,B0,fun x X=>(Bb x X).2.2.1⟩,
    ⟨B,B0,fun x X=>(Bb x X).2.2.2.1⟩,⟨B,B0,fun x X=>(Bb x X).2.2.2.2.1⟩,
    ⟨B,B0,fun x X=>(Bb x X).2.2.2.2.2.1⟩,ext_V4_bound K0 rt,ext_V5_bound K0 rt,
    ⟨B,B0,fun x X=>(Bb x X).2.2.2.2.2.2.2.1⟩,
    ⟨B,B0,fun x X=>(Bb x X).2.2.2.2.2.2.2.2.1⟩,
    ⟨B,B0,fun x X=>(Bb x X).2.2.2.2.2.2.2.2.2.1⟩⟩

lemma ext_third_control {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    ForcedControl 3 s (extZD K c s Y) (extTD K c s Y) (extTF K c s Y)
      (extTFD K c s Y) (extTFDD K c s Y):=by
  have B:=ext_lower_bounds K0 rt S s0 A
  have C:=B.v.sub (B.p2.scale 3)
  refine ⟨ext_third_jet K0 rt S s0 A,?_,ext_ZD_weak2 K0 rt S s0 A,?_,?_⟩
  · exact ((B.v2.mul B.y).add (((B.v1.scale 2).sub B.p3).mul B.q)).add (C.mul B.z)
  · exact (((B.v3.mul B.y).add (((B.v2.scale 3).sub B.p4).mul B.q)).add
      (((B.v1.scale 3).sub (B.p3.scale 4)).mul B.z)).affine C _
  · exact (((B.v4.mul B.y).add ((B.v3.scale 4).mul B.q)).add
      (((B.v2.scale 6).sub (B.p4.scale 5)).mul B.z)).affine2
      ((B.v1.scale 4).sub (B.p3.scale 7)) C _ _

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
