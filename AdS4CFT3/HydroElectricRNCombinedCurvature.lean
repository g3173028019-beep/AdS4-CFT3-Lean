import AdS4CFT3.HydroElectricRNVelocityEinsteinSource
/-! # One-parameter variation of the simultaneously boosted and corrected metric
The radial tensor perturbation changes the diagonal metric at the center. The
velocity jet changes the off-diagonal coordinate derivatives. Using the
two-amplitude family of the *same* mixed Ricci component proves additivity
of their first variations, without dropping terms of the nonlinear contraction.
-/
noncomputable section
set_option maxHeartbeats 570000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Ricci.Full
open AdS4CFT3.Graviton AdS4CFT3.Renyi.Shape.Tensor

theorem derivative_diagonal {f:ℝ×ℝ→ℝ} {A B:ℝ}
    (D:DifferentiableAt ℝ f (0,0)) (X:HasDerivAt (fun e:ℝ=>f (e,0)) A 0)
    (Y:HasDerivAt (fun e:ℝ=>f (0,e)) B 0) :
    HasDerivAt (fun e:ℝ=>f (e,e)) (A+B) 0 := by
  let J:=fderiv ℝ f (0,0)
  have d:HasFDerivAt f J (0,0):=D.hasFDerivAt
  have x:HasDerivAt (fun e:ℝ=>(e,(0:ℝ))) ((1,0):ℝ×ℝ) 0 :=
    (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
  have y:HasDerivAt (fun e:ℝ=>((0:ℝ),e)) ((0,1):ℝ×ℝ) 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id' (0:ℝ))
  have z:HasDerivAt (fun e:ℝ=>(e,e)) ((1,1):ℝ×ℝ) 0 :=
    (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_id' (0:ℝ))
  have dx:HasDerivAt (fun e:ℝ=>f (e,0)) (J (1,0)) 0:=HasFDerivAt.comp_hasDerivAt (f:=fun e:ℝ=>(e,(0:ℝ))) 0 d x
  have dy:HasDerivAt (fun e:ℝ=>f (0,e)) (J (0,1)) 0:=HasFDerivAt.comp_hasDerivAt (f:=fun e:ℝ=>((0:ℝ),e)) 0 d y
  apply (HasFDerivAt.comp_hasDerivAt (f:=fun e:ℝ=>(e,e)) 0 d z).congr_deriv
  rw [show ((1,1):ℝ×ℝ)=(1,0)+(0,1) by ext <;>simp,map_add,dx.unique X,dy.unique Y]

def two (g s:I→J) (h:Off.H) (i:I) (z:ℝ×ℝ) :=
  inv (affine g s z.1) i*Off.ricci (affine g s z.1) h z.2 i i

/-- All coordinate contractions are rational on the nondegenerate diagonal
seed; only the background metric values are divided by here. -/
theorem smooth_two (g s:I→J) (h:Off.H) (nz:∀i,(g i).x≠0) (i:I) :
    DifferentiableAt ℝ (two g s h i) (0,0) := by
  let o:ℝ×ℝ:=(0,0)
  let b:=fun z:ℝ×ℝ=>affine g s z.1
  have V (k:I):DifferentiableAt ℝ (fun z=>inv (b z) k) o := by
    simp only [b,inv,affine];fun_prop (disch := simp [o,nz])
  have D (a k:I):DifferentiableAt ℝ (fun z=>di (b z) a k) o := by
    simp only [b,di,affine];fun_prop (disch := simp [o,nz])
  have L (k j m:I):DifferentiableAt ℝ (fun z=>lo (b z) k j m) o := by
    unfold lo;split_ifs <;> (try simp only [b,affine]) <;> fun_prop
  have S (a k j m:I):DifferentiableAt ℝ (fun z=>dlo (b z) a k j m) o := by
    unfold dlo;split_ifs <;> (try simp only [b,affine]) <;> fun_prop
  have I0 (a k m:I):DifferentiableAt ℝ (fun z=>Off.baseInvSlope (b z) a k m) o := by
    unfold Off.baseInvSlope;split_ifs <;> fun_prop
  have I1 (a k m:I):DifferentiableAt ℝ (fun z=>Off.pertInvSlope (b z) h a k m) o := by
    unfold Off.pertInvSlope;fun_prop
  have l (k j m:I):DifferentiableAt ℝ (fun z=>Off.lower (b z) h z.2 k j m) o := by
    unfold Off.lower;fun_prop
  have C (k j m:I):DifferentiableAt ℝ (fun z=>Off.connection (b z) h z.2 k j m) o := by
    unfold Off.connection;fun_prop
  have K (a k j m:I):DifferentiableAt ℝ (fun z=>Off.dConnection (b z) h z.2 a k j m) o := by
    unfold Off.dConnection;fun_prop
  change DifferentiableAt ℝ (fun z=>inv (b z) i*Off.ricci (b z) h z.2 i i) o
  unfold Off.ricci;fun_prop

theorem actual_total {r U:ℝ} (rn:r≠0) (un:U≠0) (P B F D D₂ σ:ℝ) :
    let g:=Base.metric r U P B;let s:=Base.channel r F D D₂ σ;let h:=Source.jet r U P σ
    HasDerivAt (fun e:ℝ=>two g s h 2 (e,e))
      (-σ*(r^2*U*D₂+(r^2*P+2*r*U)*D+2*r)/r^2) 0 := by
  let g:=Base.metric r U P B;let s:=Base.channel r F D D₂ σ;let h:=Source.jet r U P σ
  have X:HasDerivAt (fun e:ℝ=>two g s h 2 (e,0))
      (-σ*(r^2*U*D₂+(r^2*P+2*r*U)*D)/r^2) 0 := by
    simpa only [two,Off.ricci_zero] using Base.actual_radial_variation rn un P B F D D₂ σ
  have Y:HasDerivAt (fun e:ℝ=>two g s h 2 (0,e)) (-2*σ/r) 0 := by
    simpa only [two,at0] using Source.actual_velocity_source rn un P B σ
  apply (derivative_diagonal (smooth_two g s h (Base.nondegenerate rn un P B) 2) X Y).congr_deriv
  field_simp [rn];ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Ricci.Full
