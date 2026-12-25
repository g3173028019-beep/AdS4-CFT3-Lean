import AdS4CFT3.HydroDensityMixedThermalRays

/-!
# Exact real-frequency ingoing horizon current

Work with the regular Eddington–Finkelstein fields, not the Schwarzschild
phase, which need not have any pointwise limit at the horizon. The flux
can be evaluated *at* the endpoint. This gives an exact real-frequency
optical theorem for the actual normalized radial solution on each sheet
where the project Volterra operator is invertible.
-/
noncomputable section
set_option maxHeartbeats 650000
open Real Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.Optical

/-- Imaginary Hermitian pairing, written in real coordinates to make the
real-linear derivative and its sign convention transparent. -/
def wedge (X Y : ℂ) : ℝ := X.re*Y.im-X.im*Y.re

@[simp] theorem wedge_zero_left (Y : ℂ) : wedge 0 Y=0 := by simp [wedge]
@[simp] theorem wedge_zero_right (X : ℂ) : wedge X 0=0 := by simp [wedge]

theorem wedge_quotient (X J : ℂ) : (J/X).im=wedge X J/Complex.normSq X := by
  rw [Complex.div_im]; unfold wedge; ring

/-- The real moment k is wave number squared; m is either of the two
real master-mixing eigenvalues. Frequency is ω, not the Laplace parameter. -/
structure RealData (a : ℝ) (p : E) (k m ω : ℝ) : Prop where
  momentum : K a p.1=(k:ℂ)
  mixing : mix a p.1=(m:ℂ)
  freq : p.2=lap ω

def current {a : ℝ} (ha : a<3) (p : E) (ω u : ℝ) : ℝ :=
  wedge (fld ha p u) (flux ha p u)+ω*Complex.normSq (fld ha p u)

private theorem reD {F : ℝ → ℂ} {z : ℂ} {u : ℝ} (H : HasDerivAt F z u) :
    HasDerivAt (fun x => (F x).re) z.re u :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt u H

private theorem imD {F : ℝ → ℂ} {z : ℂ} {u : ℝ} (H : HasDerivAt F z u) :
    HasDerivAt (fun x => (F x).im) z.im u :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt u H

/-- Cancellation between the regular-field current and the phase current.
No division by the blackening factor is made, even at the horizon. -/
theorem current_derivative {a k m ω u : ℝ} (ha : a<3) {p : E}
    (R : RealData a p k m ω) (unit : IsUnit (S ha p)) (hu : u∈Icc (0:ℝ) 1) :
    HasDerivAt (current ha p ω) 0 u := by
  obtain ⟨dF,fP,dJ⟩ := charged_shear_equation ha unit hu
  have rF := reD dF
  have iF := imD dF
  have rJ := reD dJ
  have iJ := imD dJ
  have dW := (rF.fun_mul iJ).fun_sub (iF.fun_mul rJ)
  have dN := (rF.fun_mul rF).fun_add (iF.fun_mul iF)
  apply (dW.fun_add (dN.const_mul ω)).congr_deriv
  rw [←fP,R.momentum,R.mixing,R.freq]
  simp [lap,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,pow_two]
  ring

theorem horizon_current {a k m ω u : ℝ} (ha : a<3) {p : E} (R : RealData a p k m ω)
    (unit : IsUnit (S ha p)) (hu : u∈Icc (0:ℝ) 1) : current ha p ω u=ω := by
  have eq := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=current ha p ω)
    (f':=fun _:ℝ=>0) (C:=0) (fun x hx => (current_derivative ha R unit hx).hasDerivWithinAt)
    (fun _ _ => by norm_num) (convex_Icc (0:ℝ) 1) (show (1:ℝ)∈Icc (0:ℝ) 1 by norm_num) hu
  have iden : current ha p ω u=current ha p ω 1 := sub_eq_zero.mp (by simpa using eq)
  rw [iden,current,(horizon_regular ha p).1,(horizon_regular ha p).2.1]
  simp

/-- Optical theorem with the *physical* Schwarzschild normal derivative:
the EF shift −s times the source is essential to recover the unit
horizon flux. No æ, long-wavelength or weak-field approximation occurs. -/
theorem boundary_current {a k m ω : ℝ} (ha : a<3) {p : E} (R : RealData a p k m ω)
    (unit : IsUnit (S ha p)) : wedge (src ha p) (Double.Jsrc ha p)=ω := by
  have e := horizon_current ha R unit (u:=0) (by norm_num)
  have F : fld ha p 0=src ha p := (fld_eq ha p (u:=0) (by norm_num)).symm
  have J : flux ha p 0=derivUV ha p := by
    have e := flux_eq ha unit (u:=0) (by norm_num)
    simpa only [f0,Complex.ofReal_one,one_mul,derivUV] using e.symm
  rw [current,F,J] at e
  unfold Double.Jsrc
  rw [R.freq]
  simp [wedge,lap,Complex.mul_re,Complex.mul_im,Complex.normSq_apply] at e ⊢
  linarith only [e]

theorem no_axial_real_zero {a k m ω : ℝ} (ha : a<3) {p : E}
    (R : RealData a p k m ω) (unit : IsUnit (S ha p)) (wn : ω≠0) :
    src ha p≠0 ∧ Double.Jsrc ha p≠0 := by
  have H := boundary_current ha R unit
  constructor
  · intro X; rw [X,wedge_zero_left] at H; exact wn H.symm
  · intro J; rw [J,wedge_zero_right] at H; exact wn H.symm

theorem axial_absorption {a k m ω : ℝ} (ha : a<3) {p : E} (R : RealData a p k m ω)
    (unit : IsUnit (S ha p)) :
    (Double.Jsrc ha p/src ha p).im=ω/Complex.normSq (src ha p) := by
  rw [wedge_quotient,boundary_current ha R unit]

/-- At any nonzero frequency a real Robin combination of axial traces
cannot vanish unless both of its real coefficients vanish. This excludes
unseen Dirichlet as well as momentum/Robin poles on the real axis. -/
theorem traces_independent {a k m ω x y : ℝ} (ha : a<3) {p : E}
    (R : RealData a p k m ω) (unit : IsUnit (S ha p)) (wn : ω≠0)
    (eq : (x:ℂ)*src ha p+(y:ℂ)*Double.Jsrc ha p=0) : x=0 ∧ y=0 := by
  have H := boundary_current ha R unit
  have er := congrArg Complex.re eq
  have ei := congrArg Complex.im eq
  simp [Complex.mul_re,Complex.mul_im] at er ei
  have xw : x*ω=0 := by
    rw [←H,wedge]; linear_combination (norm:=ring) (Double.Jsrc ha p).im*er-(Double.Jsrc ha p).re*ei
  have yw : y*ω=0 := by
    rw [←H,wedge]; linear_combination (norm:=ring) (src ha p).re*ei-(src ha p).im*er
  exact ⟨(mul_eq_zero.mp xw).resolve_right wn,(mul_eq_zero.mp yw).resolve_right wn⟩

end AdS4CFT3.Planar.Hydro.Spectral.Optical
