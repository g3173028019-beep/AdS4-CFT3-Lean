import AdS4CFT3.HydroSpectralGlobalRNWave
import AdS4CFT3.HydroDensityRNOpticalTheorem

/-!
# Global real-frequency RN optical theorem from the regular ingoing wave

For the real charged master potential V=k−mu+4au², both source/normal
traces are defined by an actual integral solution for *every* real
frequency. A unit horizon current excludes real poles of the axial and
polar Robin responses. The construction agrees exactly with the old
analytic hydrodynamic germ wherever that chart is invertible.
-/
noncomputable section
set_option maxHeartbeats 650000
open Real Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Hor.RN
open Optical (wedge)

def potential (a k m : ℝ) : X :=
  (k:ℂ) • (1:X)-(m:ℂ) • Mode.U+(4*(a:ℂ)) • Mode.U^2

theorem potential_real (a k m : ℝ) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    DC.lift (potential a k m) u=((k-m*u+4*a*u^2:ℝ):ℂ) := by
  unfold potential DC.lift Mode.U
  change (k:ℂ)*1-(m:ℂ)*((DC.clip u:ℝ):ℂ)+4*(a:ℂ)*((DC.clip u:ℝ):ℂ)^2=_
  rw [DC.clip_val hu]; push_cast; ring

theorem agrees_potential {a k m ω : ℝ} {p : E} (R : Optical.RealData a p k m ω) :
    V a p=potential a k m := by unfold V potential; rw [R.momentum,R.mixing]

/-- Compact-interval retarded source/normal data. The frequency
argument is the Laplace coordinate s, with Re s≥0. -/
def source {a : ℝ} (ha : a<3) (k m : ℝ) {s : ℂ} (hs : 0≤s.re) :=
  field ha hs (potential a k m) 0

def normal {a : ℝ} (ha : a<3) (k m : ℝ) {s : ℂ} (hs : 0≤s.re) :=
  current ha hs (potential a k m) 0-s*source ha k m hs

theorem realAxis (ω : ℝ) : 0≤(lap ω).re := by simp

def srcR {a : ℝ} (ha : a<3) (k m ω : ℝ) := source ha k m (realAxis ω)
def normR {a : ℝ} (ha : a<3) (k m ω : ℝ) := normal ha k m (realAxis ω)

private theorem realD {Y : ℝ → ℂ} {u : ℝ} {A : ℂ} (H : HasDerivAt Y A u) :
    HasDerivAt (fun t=>(Y t).re) A.re u := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u H
private theorem imagD {Y : ℝ → ℂ} {u : ℝ} {A : ℂ} (H : HasDerivAt Y A u) :
    HasDerivAt (fun t=>(Y t).im) A.im u := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u H

theorem global_current {a : ℝ} (ha : a<3) (k m ω : ℝ) :
    wedge (srcR ha k m ω) (normR ha k m ω)=ω := by
  let W:=potential a k m
  let Y:=field ha (realAxis ω) W
  let J:=current ha (realAxis ω) W
  let fluxForm:=fun u=>wedge (Y u) (J u)+ω*Complex.normSq (Y u)
  have I := actual_wave ha (realAxis ω) W
  have D (u : ℝ) (hu : u∈Ico (0:ℝ) 1) : HasDerivAt fluxForm 0 u := by
    have F := I.dy u hu
    have P := I.dj u hu
    let g:=Planar.f a u
    have gn : (g:ℂ)≠0 := Axial.fn ha hu
    let A := J u/(g:ℂ)
    have mulA : (g:ℂ)*A=J u := by unfold A; field_simp [gn]
    have F' : HasDerivAt Y A u := F
    have P' : HasDerivAt J (2*lap ω*A+((k-m*u+4*a*u^2:ℝ):ℂ)*Y u) u := by
      apply P.congr_deriv
      rw [potential_real a k m ⟨hu.1,hu.2.le⟩]; unfold A g; ring
    have Z := (((realD F').fun_mul (imagD P')).fun_sub ((imagD F').fun_mul (realD P')))
    have N := ((realD F').fun_mul (realD F')).fun_add ((imagD F').fun_mul (imagD F'))
    apply (Z.fun_add (N.const_mul ω)).congr_deriv
    rw [←mulA]
    simp [lap,pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
    ring
  have Y1 : Tendsto Y (𝓝[<](1:ℝ)) (𝓝 1) := by
    have H := ((field_continuous ha (realAxis ω) W).tendsto 1).mono_left
      (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
    rwa [(unit_at_horizon ha (realAxis ω) W).1] at H
  have J1 : Tendsto J (𝓝[<](1:ℝ)) (𝓝 0) := I.Jtip
  have cont : Continuous (fun x : ℂ × ℂ => wedge x.1 x.2+ω*Complex.normSq x.1) := by
    unfold wedge; fun_prop
  have lim : Tendsto fluxForm (𝓝[<](1:ℝ)) (𝓝 ω) := by
    have H := (cont.tendsto ((1,0):ℂ × ℂ)).comp (Y1.prodMk_nhds J1)
    simpa only [fluxForm,Function.comp_def,Prod.fst,Prod.snd,Optical.wedge_zero_right,
      Complex.normSq_one,mul_one,zero_add] using H
  have eq : fluxForm 0=ω := by
    have const (u : ℝ) (hu : u∈Ico (0:ℝ) 1) : fluxForm u=fluxForm 0 := by
      have b := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=fluxForm)
        (f':=fun _:ℝ=>0) (C:=0) (fun x hx => (D x hx).hasDerivWithinAt)
        (fun _ _ => by norm_num) (convex_Ico (0:ℝ) 1)
        (show (0:ℝ)∈Ico (0:ℝ) 1 by norm_num) hu
      exact sub_eq_zero.mp (by simpa using b)
    exact tendsto_nhds_unique tendsto_const_nhds (lim.congr'
      (Hor.SoundK.left_dom.mono fun u h=>const u ⟨h.1.le,h.2⟩))
  change wedge (Y 0) (J 0-lap ω*Y 0)=ω
  change wedge (Y 0) (J 0)+ω*Complex.normSq (Y 0)=ω at eq
  simp [wedge,lap,Complex.mul_re,Complex.mul_im,Complex.normSq_apply] at eq ⊢
  linarith only [eq]

theorem global_axial {a : ℝ} (ha : a<3) (k m ω : ℝ) :
    (normR ha k m ω/srcR ha k m ω).im=ω/Complex.normSq (srcR ha k m ω) := by
  rw [Optical.wedge_quotient,global_current]

def robin {a : ℝ} (ha : a<3) (k m : ℝ) {s : ℂ} (hs : 0≤s.re) :=
  (s^2+(k:ℂ)/2)*source ha k m hs-(Optical.B k m:ℂ)*normal ha k m hs

def numerator {a : ℝ} (ha : a<3) (k m : ℝ) {s : ℂ} (hs : 0≤s.re) :=
  (k:ℂ)*normal ha k m hs-((Optical.B k m*k+m:ℝ):ℂ)*source ha k m hs

def master {a : ℝ} (ha : a<3) (k m : ℝ) {s : ℂ} (hs : 0≤s.re) :=
  numerator ha k m hs/robin ha k m hs

theorem global_polar_flux {a : ℝ} (ha : a<3) (k m ω : ℝ) (mn : m≠0) :
    wedge (robin ha k m (realAxis ω)) (numerator ha k m (realAxis ω))=
      -k*(ω^2+(Optical.B k m)^2)*ω := by
  have r : robin ha k m (realAxis ω)=
      ((-(ω^2)+k/2:ℝ):ℂ)*srcR ha k m ω+
        ((-Optical.B k m:ℝ):ℂ)*normR ha k m ω := by
    unfold robin srcR normR; rw [Optical.lap_sq]; push_cast; ring
  have w : numerator ha k m (realAxis ω)=
      ((-(Optical.B k m*k+m):ℝ):ℂ)*srcR ha k m ω+(k:ℂ)*normR ha k m ω := by
    unfold numerator srcR normR; push_cast; ring
  rw [r,w,Optical.wedge_transform,global_current]
  linear_combination (norm:=ring) -(ω/2)*(Optical.beta_identity (k:=k) mn)

theorem global_polar_regular {a k m ω : ℝ} (ha : a<3) (kp : 0<k) (mn : m≠0) (wn : ω≠0) :
    robin ha k m (realAxis ω)≠0 ∧ numerator ha k m (realAxis ω)≠0 := by
  have flux := global_polar_flux ha k m ω mn
  have nz := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr kp.ne')
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero wn) (sq_nonneg (Optical.B k m))).ne') wn
  constructor
  · intro z; rw [z,Optical.wedge_zero_left] at flux; exact nz flux.symm
  · intro z; rw [z,Optical.wedge_zero_right] at flux; exact nz flux.symm

/-- All real frequencies on both normalized global sheets; the remaining
denominator is the *measured polar Robin source*, never an independent
free fit to a pole. -/
theorem global_optical {a : ℝ} (ha : a<3) (k m ω : ℝ) (mn : m≠0) :
    (master ha k m (realAxis ω)).im=
      -k*(ω^2+(Optical.B k m)^2)*ω/Complex.normSq (robin ha k m (realAxis ω)) := by
  rw [master,Optical.wedge_quotient,global_polar_flux ha k m ω mn]

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
