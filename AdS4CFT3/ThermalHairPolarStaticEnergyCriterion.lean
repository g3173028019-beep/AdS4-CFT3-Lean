import AdS4CFT3.ThermalHairPolarStaticCanonicalHamiltonian
import AdS4CFT3.ThermalHairPolarStaticCurrentConservation
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A static coupled stability criterion in the true canonical fields

With real background, write q=(x,y), p=(P,Q). The canonical kinetic
matrix is positive when r,S,γ>0. A real diagonal momentum deformation
A=diag(a,b) shifts the exact exterior flux by q* A q. The resulting
identity yields a controlled sufficient exclusion criterion, including
the off-diagonal scalar/gravity mixing rather than assuming that a
positive scalar test excludes all coupled modes. No sign of the
deformed potentials on arbitrary finite-hair backgrounds is asserted.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.StaticCore
open Complex Set Filter
open scoped Topology ComplexConjugate

def energyFlux (q : Canonical):= (conj q.x*q.P+conj q.y*q.Q).re
def shiftedFlux (a b : ℝ) (q : Canonical):=energyFlux q+a*normSq q.x+b*normSq q.y

def shiftedMomentum (a b : ℝ) (q : Canonical):Canonical:=
  ⟨q.x,q.y,q.P+(a:ℂ)*q.x,q.Q+(b:ℂ)*q.y⟩

def metricKinetic (r s : ℝ):=2/(r^2*s)
def scalarKinetic (r s γ : ℝ):=1/(2*γ*r^2*s)

def canonicalRealVelocity (A K L B C D : ℝ) (q : Canonical):Canonical:=
  ⟨-(A:ℂ)*q.x+(K:ℂ)*q.P,(L:ℂ)*q.Q,
    (B:ℂ)*q.x+(C:ℂ)*q.y+(A:ℂ)*q.P,(C:ℂ)*q.x+(D:ℂ)*q.y⟩

def energyDensity (K L B C D : ℝ) (q : Canonical):=
  K*normSq q.P+L*normSq q.Q+B*normSq q.x+2*C*(conj q.x*q.y).re+D*normSq q.y

def shiftedGravity (A K B a a' : ℝ):=B+a'-2*A*a-K*a^2
def shiftedScalar (L D b b' : ℝ):=D+b'-L*b^2

theorem exact_local_shifted_energy (A K L B C D a b a' b' : ℝ) (q : Canonical) :
    let v:=canonicalRealVelocity A K L B C D q
    (conj v.x*q.P+conj q.x*v.P+conj v.y*q.Q+conj q.y*v.Q).re+
      a'*normSq q.x+a*2*(conj q.x*v.x).re+b'*normSq q.y+b*2*(conj q.y*v.y).re=
      energyDensity K L (shiftedGravity A K B a a') C (shiftedScalar L D b b') (shiftedMomentum a b q):=by
  dsimp [canonicalRealVelocity,energyDensity,shiftedGravity,shiftedScalar,shiftedMomentum,Complex.normSq]
  simp only [map_add,map_mul,map_neg,Complex.conj_ofReal,Complex.add_re,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  ring

theorem coupled_square {B : ℝ} (bp : 0<B) (C D : ℝ) (x y : ℂ):
    B*normSq x+2*C*(conj x*y).re+D*normSq y=
      B*normSq (x+((C/B:ℝ):ℂ)*y)+(D-C^2/B)*normSq y:=by
  dsimp [Complex.normSq]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im]
  field_simp [bp.ne'] <;> ring

theorem energy_nonnegative {K L B C D : ℝ} (kp : 0≤K) (lp : 0≤L) (bp : 0<B)
    (positive : C^2/B≤D) (q : Canonical) : 0≤energyDensity K L B C D q:=by
  have h:=coupled_square bp C D q.x q.y
  have a:=mul_nonneg kp (normSq_nonneg q.P)
  have b:=mul_nonneg lp (normSq_nonneg q.Q)
  have c:=mul_nonneg bp.le (normSq_nonneg (q.x+((C/B:ℝ):ℂ)*q.y))
  have d:=mul_nonneg (sub_nonneg.mpr positive) (normSq_nonneg q.y)
  unfold energyDensity
  linarith

theorem energy_zero_faithful {K L B C D : ℝ} (kp : 0<K) (lp : 0<L) (bp : 0<B)
    (positive : C^2/B<D) {q : Canonical} (zero : energyDensity K L B C D q=0) :
    q.x=0 ∧ q.y=0 ∧ q.P=0 ∧ q.Q=0:=by
  have h:=coupled_square bp C D q.x q.y
  have a:=mul_nonneg kp.le (normSq_nonneg q.P)
  have b:=mul_nonneg lp.le (normSq_nonneg q.Q)
  have c:=mul_nonneg bp.le (normSq_nonneg (q.x+((C/B:ℝ):ℂ)*q.y))
  have d:=mul_nonneg (sub_nonneg.mpr positive.le) (normSq_nonneg q.y)
  unfold energyDensity at zero
  have y: q.y=0:=normSq_eq_zero.mp ((mul_eq_zero.mp (show (D-C^2/B)*normSq q.y=0 by linarith)).resolve_left (sub_pos.mpr positive).ne')
  have x: q.x=0:=by
    have e:normSq (q.x+((C/B:ℝ):ℂ)*q.y)=0:=(mul_eq_zero.mp (show B*normSq (q.x+((C/B:ℝ):ℂ)*q.y)=0 by linarith)).resolve_left bp.ne'
    simpa [y] using normSq_eq_zero.mp e
  have p:q.P=0:=normSq_eq_zero.mp ((mul_eq_zero.mp (show K*normSq q.P=0 by linarith)).resolve_left kp.ne')
  have q':q.Q=0:=normSq_eq_zero.mp ((mul_eq_zero.mp (show L*normSq q.Q=0 by linarith)).resolve_left lp.ne')
  exact ⟨x,y,p,q'⟩

structure CanonicalJets (r : ℝ) (q : ℝ→Canonical) (v : Canonical) : Prop where
  x : HasDerivAt (fun t=>(q t).x) v.x r
  y : HasDerivAt (fun t=>(q t).y) v.y r
  P : HasDerivAt (fun t=>(q t).P) v.P r
  Q : HasDerivAt (fun t=>(q t).Q) v.Q r

theorem normSq_jet {r : ℝ} {u : ℝ→ℂ} {v : ℂ} (J : HasDerivAt u v r) :
    HasDerivAt (fun t=>normSq (u t)) (2*(conj (u r)*v).re) r:=by
  have K:=J.star.fun_mul J
  have V:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r K
  convert V using 1
  · funext t;dsimp [Function.comp_def,Complex.normSq];simp [Complex.mul_re,Complex.conj_re,Complex.conj_im] <;> ring
  · simp [Complex.mul_re,Complex.conj_re,Complex.conj_im] <;> ring

end AdS4CFT3.Scalar.Thermal.Polar.StaticCore
