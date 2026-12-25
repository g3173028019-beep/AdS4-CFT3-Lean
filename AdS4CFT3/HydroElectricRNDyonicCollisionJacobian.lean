import AdS4CFT3.HydroElectricRNDyonicMagneticCrossing
import AdS4CFT3.HydroElectricRNDyonicCollisionMinor
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
/-!
# Exactly one candidate exceptional magnetic orientation

The linearized measured numerator and denominator at the RN chaos point
are related to their pure-electric counterparts by a matrix with
determinant (c²+s² U X B/F)², where B and F are the antisymmetric
value and Robin traces at the central mode. The double root is a
consequence of the canonical Maxwell Ward contact, not a generic
perturbation-theory bound. The theorem tests a particular orientation;
a zero determinant is not by itself proof that the correlator is regular.
-/
noncomputable section
open Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
namespace Orientation
open MagneticCrossing Collision

def matrix (b m k q:ℂ):Plane→L[ℂ]Plane :=
  (b • ContinuousLinearMap.fst ℂ ℂ ℂ + (m*(k/6)*q^2) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
  ((-m*(6/k)) • ContinuousLinearMap.fst ℂ ℂ ℂ+(b+2*m*q) • ContinuousLinearMap.snd ℂ ℂ ℂ)

lemma apply_matrix (b m k q:ℂ) (v:Plane):matrix b m k q v=
    (b*v.1+m*(k/6)*q^2*v.2, -m*(6/k)*v.1+(b+2*m*q)*v.2):=rfl

theorem determinant {k:ℂ} (kn:k≠0) (b m q:ℂ):
    b*(b+2*m*q)-m*(k/6)*q^2*(-m*(6/k))=(b+m*q)^2:=by
  field_simp [kn];ring

def backward (b m k q:ℂ) (y:Plane):Plane:=
  (((b+2*m*q)*y.1-m*(k/6)*q^2*y.2)/(b+m*q)^2,
   (m*(6/k)*y.1+b*y.2)/(b+m*q)^2)

theorem nonsingular {k b m q:ℂ} (kn:k≠0) (nz:b+m*q≠0):
    (matrix b m k q).IsInvertible:=by
  have l:Function.LeftInverse (backward b m k q) (matrix b m k q):=by
    intro v;rw [apply_matrix];apply Prod.ext <;> dsimp [backward] <;>
      field_simp [kn,nz] <;> ring
  have r:Function.RightInverse (backward b m k q) (matrix b m k q):=by
    intro v;rw [apply_matrix];apply Prod.ext <;> dsimp [backward] <;>
      field_simp [kn,nz] <;> ring
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr l.injective)
    (LinearMap.range_eq_top.mpr r.surjective),rfl⟩

/-- For nonzero electric charge use β=(B_magnetic/ρ_electric)²; after
normalizing c² out there cannot be two distinct singular slopes. -/
theorem at_most_one {b b' w:ℂ} (zero:1+b*w=0) (zero':1+b'*w=0):
    b=b':=by
  have n:w≠0:=by intro h;rw [h,mul_zero,add_zero] at zero;exact one_ne_zero zero
  have eq:(b-b')*w=0:=by linear_combination (norm:=ring) zero-zero'
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right n)

/-- The four linearized algebraic trace combinations. The discarded
higher terms are products of two functions vanishing at the centre. -/
theorem first_traces {η A B D F:ℂ→ℂ} {p i j l u v:ℂ}
    (hi:HasDerivAt η i p) (ha:HasDerivAt A j p) (hb:HasDerivAt B l p)
    (hd:HasDerivAt D u p) (hf:HasDerivAt F v p)
    (η0:η p=0) (a0:A p=0) (d0:D p=0):
    let X:=fun z=>Traces.mk (η z) (A z) (B z) (D z) (F z)
    HasDerivAt (fun z=>src (X z)) (-i*(F p)^2) p ∧
    HasDerivAt (fun z=>av (X z)) (-i*B p*F p) p ∧
    HasDerivAt (fun z=>dif (X z)) (B p*u-j*F p) p ∧
    HasDerivAt (fun z=>normV (X z)) (-i*(B p)^2) p:=by
  dsimp only
  constructor
  · apply ((hd.fun_pow 2).fun_sub (hi.fun_mul (hf.fun_pow 2))).congr_deriv
    rw [η0,d0];ring
  constructor
  · apply ((ha.fun_mul hd).fun_sub ((hi.fun_mul hb).fun_mul hf)).congr_deriv
    rw [η0,a0,d0];ring
  constructor
  · apply ((hb.fun_mul hd).fun_sub (ha.fun_mul hf)).congr_deriv
    rw [a0,d0];ring
  · apply ((ha.fun_pow 2).fun_sub (hi.fun_mul (hb.fun_pow 2))).congr_deriv
    rw [η0,a0];ring

theorem differential_algebra {k F:ℂ} (kn:k≠0) (fn:F≠0)
    (b m B C i w:ℂ):
    let z:Plane:=(k/6*(C*w-i*B*F), -i*F^2)
    matrix b m k (B/F) z=
      (b*(k/6*(C*w-i*B*F))+m*(k/6*(-i*B^2)),
       b*(-i*F^2)+m*(-i*B*F-C*w)):=by
  dsimp only;rw [apply_matrix];apply Prod.ext <;> dsimp only <;>
    field_simp [kn,fn] <;> ring

/-- Central value and derivative of the measured divisors along *any*
differentiable curve of actual traces. Neither the derivatives of the
transverse admittance nor the derivatives of the magnetic calibration
enter: the unperturbed numerators vanish there. -/
theorem physical_jet {η A B D F K U:ℂ→ℂ} {p i j l u v dk du:ℂ}
    (hi:HasDerivAt η i p) (ha:HasDerivAt A j p) (hb:HasDerivAt B l p)
    (hd:HasDerivAt D u p) (hf:HasDerivAt F v p)
    (hk:HasDerivAt K dk p) (hU:HasDerivAt U du p)
    (η0:η p=0) (a0:A p=0) (d0:D p=0) (kn:K p≠0) (fn:F p≠0) (C b m:ℂ):
    let X:=fun z=>Traces.mk (η z) (A z) (B z) (D z) (F z)
    let N:=fun z=>K z/6*(C*dif (X z)+av (X z))
    let Y:=fun z=>(N z,src (X z))
    let Z:=fun z=>(b*N z+m*U z*(K z/6*normV (X z)),
      b*src (X z)+m*U z*(av (X z)-C*dif (X z)))
    let y:Plane:=(K p/6*(C*(B p*u-j*F p)-i*B p*F p),-i*(F p)^2)
    Z p=0 ∧ HasDerivAt Y y p ∧
      HasDerivAt Z (matrix b (m*U p) (K p) (B p/F p) y) p:=by
  obtain ⟨S,T,W,V⟩:=first_traces hi ha hb hd hf η0 a0 d0
  let X:=fun z=>Traces.mk (η z) (A z) (B z) (D z) (F z)
  have zS:src (X p)=0:=by simp [src,X,d0,η0]
  have zT:av (X p)=0:=by simp [av,X,a0,η0]
  have zW:dif (X p)=0:=by simp [dif,X,d0,a0]
  have zV:normV (X p)=0:=by simp [normV,X,a0,η0]
  let N:=fun z=>K z/6*(C*dif (X z)+av (X z))
  have zn:N p=0:=by simp [N,zW,zT]
  have sn:HasDerivAt N (K p/6*(C*(B p*u-j*F p)-i*B p*F p)) p:=by
    apply ((hk.div_const 6).fun_mul ((W.const_mul C).fun_add T)).congr_deriv
    change _*(C*dif (X p)+av (X p))+_=_
    rw [zW,zT];ring
  refine ⟨?_,sn.prodMk S,?_⟩
  · change (b*N p+m*U p*(K p/6*normV (X p)),b*src (X p)+m*U p*(av (X p)-C*dif (X p)))=0
    rw [zn,zV,zS,zT,zW];simp
  rw [differential_algebra kn fn]
  apply HasDerivAt.prodMk
  · apply ((sn.const_mul b).fun_add ((hU.const_mul m).fun_mul ((hk.div_const 6).fun_mul V))).congr_deriv
    change _+(_*(K p/6*normV (X p))+_ * (_*normV (X p)+_))=_
    rw [zV];ring
  · apply ((S.const_mul b).fun_add ((hU.const_mul m).fun_mul (T.fun_sub (W.const_mul C)))).congr_deriv
    change _+(_*(av (X p)-C*dif (X p))+_)=_
    rw [zT,zW];ring

end Orientation
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
