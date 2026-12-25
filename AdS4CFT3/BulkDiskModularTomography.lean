import AdS4CFT3.BulkDiskScalarModularEnergy

/-!
# Inverting the CFT₃ ball modular-energy transform of a radial bulk density

On the time-symmetric ball slice c(z)=T_nn(z)/z⁴. Angular and
transverse integration leave the kernel (R²−z²)² with double
vanishing at the RT hemisphere. Three radius derivatives recover
c(R). The source need only be continuous away from the UV boundary
and integrable down to it, so the noninteger Δ>3/2 scalar profiles
are included even when c diverges as z→0.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.BulkDiskModular

structure RadialDensity (c : ℝ→ℝ) : Prop where
  positive_cont : ContinuousOn c (Ioi 0)
  finite : ∀r>0,IntervalIntegrable c volume 0 r

def moment (c : ℝ→ℝ) (k : ℕ) (R : ℝ) := ∫z in (0:ℝ)..R,z^k*c z
def ballTransform (c : ℝ→ℝ) (R : ℝ) := ∫z in (0:ℝ)..R,(R^2-z^2)^2*c z
def firstPrimitive (c : ℝ→ℝ) (R : ℝ) := R^2*moment c 0 R-moment c 2 R
def stripOuter (F : ℝ→ℝ) (R : ℝ) := deriv F R/(4*R)
def stripInner (F : ℝ→ℝ) (R : ℝ) := deriv F R/(2*R)
def localEnergy (F : ℝ→ℝ) (R : ℝ) := deriv (stripInner (stripOuter F)) R

theorem RadialDensity.sub {a b : ℝ→ℝ} (A : RadialDensity a) (B : RadialDensity b) :
    RadialDensity (fun z=>a z-b z) :=
  ⟨A.positive_cont.sub B.positive_cont,fun r R=>(A.finite r R).sub (B.finite r R)⟩

theorem RadialDensity.of_cont {c : ℝ→ℝ} (C : Continuous c) : RadialDensity c :=
  ⟨C.continuousOn,fun _ _=>C.intervalIntegrable _ _⟩

theorem moment_finite {c : ℝ→ℝ} (C : RadialDensity c) (k : ℕ) {R : ℝ} (P : 0<R) :
    IntervalIntegrable (fun z:ℝ=>z^k*c z) volume 0 R :=
  (C.finite R P).continuousOn_mul (continuous_id.pow k).continuousOn

theorem moment_d {c : ℝ→ℝ} (C : RadialDensity c) (k : ℕ) {R : ℝ} (P : 0<R) :
    HasDerivAt (moment c k) (R^k*c R) R := by
  have H : ContinuousOn (fun z:ℝ=>z^k*c z) (Ioi 0) := (continuous_id.pow k).continuousOn.mul C.positive_cont
  exact intervalIntegral.integral_hasDerivAt_right (moment_finite C k P)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi H R P) (H.continuousAt (Ioi_mem_nhds P))

theorem moment_split {c : ℝ→ℝ} (C : RadialDensity c) {R : ℝ} (P : 0<R) :
    ballTransform c R=R^4*moment c 0 R-2*R^2*moment c 2 R+moment c 4 R := by
  have I:=moment_finite C 0 P; have J:=moment_finite C 2 P; have K:=moment_finite C 4 P
  calc
    _=∫z in (0:ℝ)..R,R^4*(z^0*c z)-2*R^2*(z^2*c z)+z^4*c z := by
      apply intervalIntegral.integral_congr; intro z _; dsimp only []; ring
    _=_ := by unfold moment; rw [intervalIntegral.integral_add ((I.const_mul _).sub (J.const_mul _)) K,
      intervalIntegral.integral_sub (I.const_mul _) (J.const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

theorem transform_d {c : ℝ→ℝ} (C : RadialDensity c) {R : ℝ} (P : 0<R) :
    HasDerivAt (ballTransform c) (4*R*firstPrimitive c R) R := by
  have D:=hasDerivAt_id' R
  have A := (((D.fun_pow 4).fun_mul (moment_d C 0 P)).fun_sub
    (((D.fun_pow 2).const_mul 2).fun_mul (moment_d C 2 P))).fun_add (moment_d C 4 P)
  have B := A.congr_of_eventuallyEq (f₁:=ballTransform c) (by
    filter_upwards [Ioi_mem_nhds P] with r hr; exact moment_split C hr)
  apply B.congr_deriv; unfold firstPrimitive; ring

theorem primitive_d {c : ℝ→ℝ} (C : RadialDensity c) {R : ℝ} (P : 0<R) :
    HasDerivAt (firstPrimitive c) (2*R*moment c 0 R) R := by
  apply ((((hasDerivAt_id' R).fun_pow 2).fun_mul (moment_d C 0 P)).fun_sub (moment_d C 2 P)).congr_deriv
  ring

theorem peel_outer {c : ℝ→ℝ} (C : RadialDensity c) {R : ℝ} (P : 0<R) :
    stripOuter (ballTransform c) R=firstPrimitive c R := by
  unfold stripOuter; rw [(transform_d C P).deriv]; field_simp [P.ne']

theorem peel_inner {c : ℝ→ℝ} (C : RadialDensity c) {R : ℝ} (P : 0<R) :
    stripInner (stripOuter (ballTransform c)) R=moment c 0 R := by
  have E : stripOuter (ballTransform c) =ᶠ[𝓝 R] firstPrimitive c := by
    filter_upwards [Ioi_mem_nhds P] with x X; exact peel_outer C X
  unfold stripInner; rw [E.deriv_eq,(primitive_d C P).deriv]; field_simp [P.ne']

theorem inversion {c : ℝ→ℝ} (C : RadialDensity c) {R : ℝ} (P : 0<R) :
    localEnergy (ballTransform c) R=c R := by
  have E : stripInner (stripOuter (ballTransform c)) =ᶠ[𝓝 R] moment c 0 := by
    filter_upwards [Ioi_mem_nhds P] with x X; exact peel_inner C X
  unfold localEnergy; rw [E.deriv_eq,(moment_d C 0 P).deriv]; simp

theorem strip_germs {F G : ℝ→ℝ} {R : ℝ} (E : F=ᶠ[𝓝 R] G) :
    localEnergy F R=localEnergy G R := by
  have A : stripOuter F=ᶠ[𝓝 R] stripOuter G := by
    filter_upwards [eventually_eventually_nhds.mpr E] with r H; have D : F=ᶠ[𝓝 r] G := H
    unfold stripOuter; rw [D.deriv_eq]
  have B : stripInner (stripOuter F)=ᶠ[𝓝 R] stripInner (stripOuter G) := by
    filter_upwards [eventually_eventually_nhds.mpr A] with r H; have D : stripOuter F=ᶠ[𝓝 r] stripOuter G := H
    unfold stripInner; rw [D.deriv_eq]
  exact B.deriv_eq

theorem all_balls_injective {c e : ℝ→ℝ} (C : RadialDensity c) (E : RadialDensity e) {a b R : ℝ}
    (L0 : 0≤a) (U : R∈Ioo a b) (H : EqOn (ballTransform c) (ballTransform e) (Ioo a b)) : c R=e R := by
  have Z:=L0.trans_lt U.1
  rw [←inversion C Z,←inversion E Z]
  apply strip_germs; filter_upwards [Ioo_mem_nhds U.1 U.2] with x X; exact H X

#print axioms inversion
#print axioms all_balls_injective
end AdS4CFT3.BulkDiskModular
