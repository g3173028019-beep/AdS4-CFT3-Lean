import AdS4CFT3.HydroElectricRNStandardTensorEinstein
/-!
# Time-dependent homogeneous transverse strain: actual Einstein operator

For a flat boundary with a time-dependent homogeneous shear source, the
mixed spatial Ricci component of the four-dimensional charged brane reduces
to the massless tensor wave operator. We differentiate the actual metric
curvature. Transforming a harmonic Schwarzschild amplitude to the regular
ingoing amplitude cancels the lam²/U horizon singular term exactly.
-/
noncomputable section
set_option maxHeartbeats 700000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Wave
open AdS4CFT3.Graviton AdS4CFT3.Renyi.Shape.Tensor Ricci

def harmonic (r F D D₂ lam σ:ℝ) (i:I):J :=
  let c:=if i=2 then σ else if i=3 then -σ else 0
  times c ⟨2*r^2*F,
    fun a=>if a=0 then 4*r*F+2*r^2*D else if a=1 then 2*r^2*lam*F else 0,
    fun a b=>if a=0 ∧ b=0 then 4*F+8*r*D+2*r^2*D₂ else
      if (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) then lam*(4*r*F+2*r^2*D) else
      if a=1 ∧ b=1 then 2*r^2*lam^2*F else 0⟩

theorem harmonic_ricci {r U:ℝ} (rn:r≠0) (un:U≠0) (P B F D D₂ lam σ:ℝ) :
    δRic (Base.metric r U P B) (harmonic r F D D₂ lam σ) 2 2=
      2*F*σ*(-r*P-U)-σ*(r^2*U*D₂+(r^2*P+2*r*U)*D-r^2*lam^2/U*F) := by
  norm_num [δRic,δDΓ,δΓ,Γ,di,dg0,dg1,lo,dlo,inv,Base.metric,harmonic,radial,times,Fin.sum_univ_four]
  field_simp [rn,un];ring

theorem actual_harmonic {r U:ℝ} (rn:r≠0) (un:U≠0) (P B F D D₂ lam σ:ℝ) :
    let g:=Base.metric r U P B;let h:=harmonic r F D D₂ lam σ
    HasDerivAt (fun e:ℝ=>inv (affine g h e) 2*Ric (affine g h e) 2 2)
      (-σ*(r^2*U*D₂+(r^2*P+2*r*U)*D-r^2*lam^2/U*F)/r^2) 0 := by
  let g:=Base.metric r U P B;let h:=harmonic r F D D₂ lam σ
  apply ((invD g h (Base.nondegenerate rn un P B 2)).fun_mul (actual g h (Base.nondegenerate rn un P B) 2 2)).congr_deriv
  rw [at0,show Ric g 2 2=_ from Base.ricci_spatial rn un P B,show δRic g h 2 2=_ from harmonic_ricci rn un P B F D D₂ lam σ]
  norm_num [dg0,inv,g,h,Base.metric,harmonic,radial,times];field_simp [rn,un];ring

def ingoing (r U P Y Y' Y'' lam:ℝ) :=
  r^2*U*Y''+(r^2*P+2*r*U)*Y'+lam*(2*r^2*Y'+2*r*Y)

/-- At the chosen point the ingoing time shift H has H=0, H′=1/U,
H″=−U′/U². The corresponding two radial jets of exp(lamH)Y are inserted
into the true time-dependent mixed Ricci variation. -/
theorem ingoing_operator {r U:ℝ} (rn:r≠0) (un:U≠0) (P B Y Y' Y'' lam σ:ℝ) :
    let Z':=Y'+lam*Y/U;let Z'':=Y''+2*lam*Y'/U+(lam^2-lam*P)*Y/U^2
    let g:=Base.metric r U P B;let h:=harmonic r Y Z' Z'' lam σ
    HasDerivAt (fun e:ℝ=>inv (affine g h e) 2*Ric (affine g h e) 2 2)
      (-σ*ingoing r U P Y Y' Y'' lam/r^2) 0 := by
  apply (actual_harmonic rn un P B Y _ _ lam σ).congr_deriv
  unfold ingoing;field_simp [un,rn];ring

/-- Two-jet verification of the time shift, without postulating a harmonic
radial transformation law. -/
theorem time_shift_jets {H J Y D:ℝ→ℝ} {r U P y' y'' lam:ℝ}
    (U0:U≠0) (h0:H r=0) (J0:J r=1/U) (h:HasDerivAt H (1/U) r)
    (dh:HasDerivAt J (-P/U^2) r) (F:HasDerivAt Y y' r)
    (D0:D r=y') (dF:HasDerivAt D y'' r) :
    HasDerivAt (fun t=>Real.exp (lam*H t)*Y t) (y'+lam*Y r/U) r ∧
    HasDerivAt (fun t=>Real.exp (lam*H t)*(D t+lam*J t*Y t))
      (y''+2*lam*y'/U+(lam^2-lam*P)*Y r/U^2) r := by
  have E:=(h.const_mul lam).exp
  constructor
  · apply (E.fun_mul F).congr_deriv;simp only [h0,mul_zero,Real.exp_zero,one_mul];ring
  · apply (E.fun_mul (dF.fun_add ((dh.const_mul lam).fun_mul F))).congr_deriv
    rw [h0,J0,D0];simp only [mul_zero,Real.exp_zero,one_mul];field_simp [U0];ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Wave
