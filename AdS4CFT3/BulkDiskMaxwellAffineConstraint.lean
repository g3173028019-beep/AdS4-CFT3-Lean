import AdS4CFT3.BulkDiskMaxwellAffineFisher

/-!
# A time-symmetric spatial constraint solution for an affine electric density

In the isotropic FG slice take spatial warp exp(η H), z=exp(−u/L).
The standard Gauss scalar relation uses the intrinsic conformal-plane
curvature −η z²exp(−ηH)ΔH/L², as well as the radial warp terms.
The transverse Laplacian is indispensable: it changes the z⁶
coefficient to 1/6. This constructs time-symmetric initial data at
linear order, not the complete static nonlinear four-metric.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.BulkDiskModular.Maxwell.Affine

def backreaction (c : ℝ) (p : Profile) (x y z : ℝ) :=
  -c*(z^4*(charge p x y)^2+z^6*slopeSq p/6)
def hz (c : ℝ) (p : Profile) (x y z : ℝ) :=
  -c*(4*z^3*(charge p x y)^2+z^5*slopeSq p)
def hzz (c : ℝ) (p : Profile) (x y z : ℝ) :=
  -c*(12*z^2*(charge p x y)^2+5*z^4*slopeSq p)

theorem radial_jets (c : ℝ) (p : Profile) (x y z : ℝ) :
    HasDerivAt (backreaction c p x y) (hz c p x y z) z ∧ HasDerivAt (hz c p x y) (hzz c p x y z) z := by
  have I:=hasDerivAt_id' z
  constructor
  · apply ((((I.fun_pow 4).mul_const ((charge p x y)^2)).fun_add (((I.fun_pow 6).mul_const (slopeSq p)).div_const 6)).const_mul (-c)).congr_deriv
    unfold hz; ring
  · apply (((((I.fun_pow 3).const_mul 4).mul_const ((charge p x y)^2)).fun_add ((I.fun_pow 5).mul_const (slopeSq p))).const_mul (-c)).congr_deriv
    unfold hzz; ring

theorem plane_laplacian (c : ℝ) (p : Profile) (x y z : ℝ) :
    deriv (deriv (fun w=>backreaction c p w y z)) x+deriv (deriv (fun w=>backreaction c p x w z)) y=
      -2*c*z^4*slopeSq p := by
  have J (a b v : ℝ) : deriv (deriv (fun w:ℝ=> -c*(z^4*(a+b*w)^2+z^6*slopeSq p/6))) v =
      -2*c*z^4*b^2 := by
    have E : deriv (fun w:ℝ=> -c*(z^4*(a+b*w)^2+z^6*slopeSq p/6))=
        fun w=> -2*c*z^4*b*(a+b*w) := by
      funext w
      have D:=((((((hasDerivAt_id' w).const_mul b).const_add a).fun_pow 2).const_mul (z^4)).add_const (z^6*slopeSq p/6)).const_mul (-c)
      rw [D.deriv]; ring
    rw [E,(((((hasDerivAt_id' v).const_mul b).const_add a).const_mul (-2*c*z^4*b))).deriv]; ring
  have X : (fun w=>backreaction c p w y z)=(fun w=> -c*(z^4*((p.a+p.c*y)+p.b*w)^2+z^6*slopeSq p/6)) := by funext w; unfold backreaction charge; ring
  rw [X,J]; change _+deriv (deriv (fun w=> -c*(z^4*((p.a+p.b*x)+p.c*w)^2+z^6*slopeSq p/6))) y=_
  rw [J]; unfold slopeSq; ring

def scalarGauss (L z H Hz Hzz lap η : ℝ) :=
  -η*z^2/L^2*exp (-η*H)*lap-2*η/L^2*(z*Hz+z^2*Hzz)-6*(1/L-η*z*Hz/(2*L))^2+6/L^2

theorem constraint_solution {L g2 : ℝ} (LP : 0<L) (g : 0<g2) (G : ℝ) (p : Profile) (x y z : ℝ) :
    let c:=π*G/(g2*L^2)
    HasDerivAt (scalarGauss L z (backreaction c p x y z) (hz c p x y z) (hzz c p x y z)
      (deriv (deriv (fun w=>backreaction c p w y z)) x+deriv (deriv (fun w=>backreaction c p x w z)) y))
      (16*π*G*z^4/(2*g2*L^4)*energyD p x y z) 0 := by
  let c:=π*G/(g2*L^2)
  dsimp only; rw [plane_laplacian]
  let H:=backreaction c p x y z; let V:=hz c p x y z; let W:=hzz c p x y z
  have I:=hasDerivAt_id' (0:ℝ)
  have Ei:=((I.neg.mul_const (z^2)).div_const (L^2)).fun_mul ((I.neg.mul_const H).exp)
  have Er:=((I.const_mul 2).div_const (L^2)).mul_const (z*V+z^2*W)
  have S:=(Ei.mul_const (-2*c*z^4*slopeSq p)).fun_sub Er
  have N:=(((I.mul_const z).mul_const V).div_const (2*L)).const_sub (1/L)
  apply ((S.fun_sub ((N.fun_pow 2).const_mul 6)).add_const (6/L^2)).congr_deriv
  dsimp [c,V,W,hz,hzz,energyD]; field_simp [LP.ne',g.ne'] <;> ring_nf <;> rw [exp_zero] <;> ring

#print axioms plane_laplacian
#print axioms constraint_solution
end AdS4CFT3.BulkDiskModular.Maxwell.Affine
