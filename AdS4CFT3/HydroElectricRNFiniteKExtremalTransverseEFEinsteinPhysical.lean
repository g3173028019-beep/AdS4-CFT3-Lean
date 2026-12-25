import AdS4CFT3.HydroElectricRNFiniteKExtremalTransverseEFEinsteinRows
/-!
# Actual source-class odd Einstein rows from two true radial equations

Write C=h_vy'−s h_uy. It is exactly
  C=−kuY+n u²A.
Its actual radial derivative follows by differentiating this
identity along the genuine mixed master solution. In the
covariant normalization B=nA/4, all three independent
Einstein rows then vanish as exact algebraic consequences
of C,C', and the original mixed shear equation.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat

def axialEFBackground (k:ℝ) (s:ℂ) (u:ℝ):Background:=
  ⟨3,(k:ℂ)/(Real.sqrt 3:ℝ),-I*s/(Real.sqrt 3:ℝ),(u:ℂ),
    (f 3 u:ℂ),((k^2+12*u*(1-u):ℝ):ℂ)⟩

lemma axial_EF_background_identity (k:ℝ) (s:ℂ) {u:ℝ} (u0:u≠0):
    let b:=axialEFBackground k s u
    b.a=3 ∧ b.x=(u:ℂ)∧b.f=(f 3 u:ℂ)∧b.fp=(fp 3 u:ℂ)∧axialBackgroundCoef b=0:=by
  have q2:((Real.sqrt 3:ℝ):ℂ)^2=3:=by exact_mod_cast Real.sq_sqrt (by norm_num:0≤(3:ℝ))
  have q0:((Real.sqrt 3:ℝ):ℂ)≠0:=by intro H;rw [H] at q2;norm_num at q2
  have x0:(u:ℂ)≠0:=ofReal_ne_zero.mpr u0
  have F:(axialEFBackground k s u).fp=(fp 3 u:ℂ):=by
    unfold Background.fp Background.K axialEFBackground fp
    push_cast
    rw [div_pow,q2]
    ring
  refine ⟨rfl,rfl,rfl,F,?_⟩
  unfold axialBackgroundCoef
  rw [F]
  unfold axialEFBackground f fp
  push_cast
  field_simp [x0]
  ring

theorem axial_EF_einstein_three_algebra {k n u:ℝ} {s Y D Z A DA:ℂ}
    (hk:k≠0) (u0:u≠0) (E:(f 3 u:ℂ)*Z+((fp 3 u:ℂ)-2*s)*D-
      (mixY 3 (k^2) u:ℂ)*Y+((k*n)*u:ℝ)*A=0)
    (dd:AxialEFComponents)
    (C:dd.vy-s*(axialPhysicalEFSlope k n s Y D A Z DA u).uy=
      -(k:ℂ)*(Y+(u:ℂ)*D)+(n:ℂ)*(2*(u:ℂ)*A+(u:ℂ)^2*DA)):
    let b:=axialEFBackground k s u
    let e:=axialPhysicalEF k n s (fun _=>Y) (fun _=>D) (fun _=>A) u
    let d:=axialPhysicalEFSlope k n s Y D A Z DA u
    axialOddEinstein b s (I*(k:ℂ)) e d dd 0 3=0 ∧
    axialOddEinstein b s (I*(k:ℂ)) e d dd 1 3=0 ∧
    axialOddEinstein b s (I*(k:ℂ)) e d dd 2 3=0:=by
  let b:=axialEFBackground k s u
  let e:=axialPhysicalEF k n s (fun _=>Y) (fun _=>D) (fun _=>A) u
  let d:=axialPhysicalEFSlope k n s Y D A Z DA u
  obtain ⟨ha,hx,hf,hfp,BG⟩:=axial_EF_background_identity k s u0
  have a0:b.a≠0:=by change (3:ℂ)≠0;norm_num
  have x0:b.x≠0:=ofReal_ne_zero.mpr u0
  have k0:(k:ℂ)≠0:=ofReal_ne_zero.mpr hk
  have H:d.vy-s*e.uy= -(k:ℂ)*(u:ℂ)*Y+(n:ℂ)*(u:ℂ)^2*A:=
    axial_ef_shear_identity hk E
  change dd.vy-s*d.uy= _ at C
  have U:axialEinsteinUY b s (I*(k:ℂ)) e d dd=0:=by
    rw [axial_einstein_uy_constraint b s _ e d dd BG,H,C]
    change 2*((n:ℂ)/4*DA)*(u:ℂ)^2-
      (-(k:ℂ)*(Y+(u:ℂ)*D)+(n:ℂ)*(2*(u:ℂ)*A+(u:ℂ)^2*DA))/2+
      (-(k:ℂ)*(u:ℂ)*Y+(n:ℂ)*(u:ℂ)^2*A)/(u:ℂ)-
      (I*(k:ℂ))^2*((Y-(u:ℂ)*D)/(k:ℂ))/2=0
    rw [mul_pow,I_sq]
    field_simp [ofReal_ne_zero.mpr u0,k0]
    ring
  have V:=axial_einstein_vy_constraint b s (I*(k:ℂ)) e d dd BG
  rw [U,mul_zero,sub_zero,H] at V
  have V0:axialEinsteinVY b s (I*(k:ℂ)) e d dd=0:=by
    rw [V]
    dsimp [e,d,axialPhysicalEF,axialEFUy,axialEFVy,b,axialEFBackground]
    rw [mul_pow,I_sq]
    field_simp [k0]
    ring
  have X:axialEinsteinZY b s (I*(k:ℂ)) e d=0:=by
    rw [axial_einstein_zy_constraint,H]
    change I*(k:ℂ)/2*((f 3 u:ℂ)*(-(u:ℂ)*Z/(k:ℂ))+
      2*(axialEFVy k s (fun _=>Y) (fun _=>D) u-(f 3 u:ℂ)*((Y-(u:ℂ)*D)/(k:ℂ)))/(u:ℂ)-
      (-(k:ℂ)*(u:ℂ)*Y+(n:ℂ)*(u:ℂ)^2*A)+((b.fp)-2*s)*((Y-(u:ℂ)*D)/(k:ℂ)))=0
    rw [hfp]
    unfold mixY AdS4CFT3.Planar.Hydro.FiniteKStability.V c0 f fp at E
    unfold axialEFVy f fp
    push_cast at E ⊢
    field_simp [x0,k0]
    linear_combination (norm:=ring) -I*(u:ℂ)^2*E
  exact ⟨(axial_einstein_vy_direct b s _ e d dd a0 x0).trans V0,
    (axial_einstein_uy_direct b s _ e d dd a0 x0).trans U,
    (axial_einstein_zy_direct b s _ e d dd a0 x0).trans X⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
