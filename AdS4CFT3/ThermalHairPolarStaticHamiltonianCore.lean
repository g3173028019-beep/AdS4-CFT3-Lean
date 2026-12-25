import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-!
# The coupled static polar Hamiltonian system without any frequency division

The mixed Einstein row at zero frequency constrains the stationary
shift itself rather than its quotient by frequency. The Hamiltonian row
determines the area derivative by division only by the nonzero background
redshift factor. The resulting four-field system has a nondegenerate
radial symplectic form, INCLUDING the scalar/metric cross terms.
This is the undivided static problem: it does not identify the static
solution with a limit of normalized nonstatic responses.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.StaticCore
open Complex Set Filter
open scoped Topology

structure State where
  lapse : ℂ
  area : ℂ
  matter : ℂ
  normal : ℂ

def areaVelocity (r d s Z p b γ lam : ℂ) (u : State) :=
  (d*(lam+2)/r^2*u.area-(lam*d/2-s*(1-γ*r^2*p^2))/r^2*u.lapse-
    (2*γ*d*b-4*γ*s*p/r)*u.matter+2*γ*p*u.normal/r^2)/Z

def evolution (r d s Z p b M γ lam : ℂ) (u : State) : State :=
  let c:=areaVelocity r d s Z p b γ lam u
  ⟨2*c+4*γ*p*u.matter-Z/s*u.lapse,c,u.normal/(r^2*s),
    (d*(lam+r^2*M)+4*γ*r^2*s*p^2)*u.matter-r^2*(p*Z-d*b)*u.lapse⟩

def alt (a b x y : ℂ) := a*y-b*x

def areaCoeff (d s Z lam : ℂ) := d*s*(lam+2)/Z
def metricMatterCoeff (r d s Z p b γ : ℂ) := 2*γ*r^2*s/Z*(p*Z-d*b+2*s*p/r)
def metricNormalCoeff (s Z p γ : ℂ) := 2*γ*s*p/Z

def symplectic (a b c k : ℂ) (u v : State) :=
  a*alt u.lapse u.area v.lapse v.area +
    b*alt u.lapse u.matter v.lapse v.matter+
    c*alt u.lapse u.normal v.lapse v.normal+
    k*alt u.matter u.normal v.matter v.normal

def physicalForm (r d s Z p b γ lam : ℂ) :=
  symplectic (areaCoeff d s Z lam) (metricMatterCoeff r d s Z p b γ)
    (metricNormalCoeff s Z p γ) (2*γ)

def staticCut (r s p γ : ℂ) (u v : State) (u' v' : ℂ) :=
  -r^2*s*(u'*v.lapse-v'*u.lapse)-2*γ*(u.normal*v.matter-u.matter*v.normal)+
    2*γ*r^2*s*p*(u.lapse*v.matter-u.matter*v.lapse)

theorem cut_is_physical_form {r Z : ℂ} (rn : r≠0) (zn : Z≠0) (d s p b γ lam : ℂ) (u v : State) :
    staticCut r s p γ u v (areaVelocity r d s Z p b γ lam u) (areaVelocity r d s Z p b γ lam v)
    =physicalForm r d s Z p b γ lam u v:=by
  dsimp [staticCut,physicalForm,symplectic,areaCoeff,metricMatterCoeff,metricNormalCoeff,areaVelocity,alt]
  field_simp [rn,zn] <;> ring

theorem physical_form_alternates (r d s Z p b γ lam : ℂ) (u v : State) :
    physicalForm r d s Z p b γ lam u v = -physicalForm r d s Z p b γ lam v u:=by
  dsimp [physicalForm,symplectic,alt];ring

theorem symplectic_faithful {a b c k : ℂ} (an : a≠0) (kn : k≠0) {u : State}
    (van : ∀v,symplectic a b c k u v=0) :
    u.lapse=0 ∧ u.area=0 ∧ u.matter=0 ∧ u.normal=0 :=by
  have H:=van ⟨0,1,0,0⟩
  have h:u.lapse=0:=by
    apply (mul_eq_zero.mp (show a*u.lapse=0 by simpa [symplectic,alt] using H)).resolve_left an
  have P:=van ⟨0,0,0,1⟩
  have n:u.matter=0:=by
    simpa [symplectic,alt,h,kn] using P
  have V:=van ⟨0,0,1,0⟩
  have p:u.normal=0:=by
    simpa [symplectic,alt,h,kn] using V
  have C:=van ⟨1,0,0,0⟩
  have q:u.area=0:=by
    simpa [symplectic,alt,h,n,p,an] using C
  exact ⟨h,q,n,p⟩

theorem true_nondegenerate {r d s Z p b γ lam : ℂ} (dn : d≠0) (sn : s≠0) (zn : Z≠0)
    (gn : γ≠0) (ln : lam+2≠0) {u : State} (zero : ∀v,physicalForm r d s Z p b γ lam u v=0) :
    u.lapse=0 ∧ u.area=0 ∧ u.matter=0 ∧ u.normal=0 :=
  symplectic_faithful (div_ne_zero (mul_ne_zero (mul_ne_zero dn sn) ln) zn) (mul_ne_zero (by norm_num) gn) zero

def speedJ (r s Z p γ : ℂ) := Z-γ*r*p^2*s
def lapseJ (r d p γ : ℂ) := d*γ*r*p^2
def redshiftJ (r d s p γ : ℂ) := 2*(d+s)/r^2-2*γ*p^2*s
def profileJ (r d s Z p b γ : ℂ) := d*b/s-2*p/r-Z*p/s+γ*r*p^3

def areaCoeffJ (r d s Z p γ lam : ℂ) :=
  (lam+2)*((lapseJ r d p γ*s+d*speedJ r s Z p γ)/Z-
    d*s*redshiftJ r d s p γ/Z^2)

def metricNormalCoeffJ (r d s Z p b γ : ℂ) :=
  2*γ*((speedJ r s Z p γ*p+s*profileJ r d s Z p b γ)/Z-
    s*p*redshiftJ r d s p γ/Z^2)

def metricMatterCoeffJ (r d s Z p b M γ : ℂ) :=
  let R:=p*Z-d*b+2*s*p/r
  let Q:=profileJ r d s Z p b γ*Z+p*redshiftJ r d s p γ-lapseJ r d p γ*b-d*(M*p)+
    2*(speedJ r s Z p γ*p+s*profileJ r d s Z p b γ)/r-2*s*p/r^2
  2*γ*((2*r*s+r^2*speedJ r s Z p γ)/Z-r^2*s*redshiftJ r d s p γ/Z^2)*R+
    2*γ*r^2*s/Z*Q

set_option maxHeartbeats 1300000 in
theorem radial_symplectic_identity {r s Z : ℂ} (rn : r≠0) (sn : s≠0) (zn : Z≠0)
    (d p b M γ lam : ℂ) (u v : State) :
    symplectic (areaCoeffJ r d s Z p γ lam) (metricMatterCoeffJ r d s Z p b M γ)
      (metricNormalCoeffJ r d s Z p b γ) 0 u v+
    physicalForm r d s Z p b γ lam (evolution r d s Z p b M γ lam u) v+
    physicalForm r d s Z p b γ lam u (evolution r d s Z p b M γ lam v)=0:=by
  dsimp [symplectic,physicalForm,areaCoeff,metricMatterCoeff,metricNormalCoeff,areaCoeffJ,metricMatterCoeffJ,
    metricNormalCoeffJ,speedJ,lapseJ,redshiftJ,profileJ,evolution,areaVelocity,alt]
  field_simp [rn,sn,zn] <;> ring

#print axioms cut_is_physical_form
#print axioms true_nondegenerate
#print axioms radial_symplectic_identity
end AdS4CFT3.Scalar.Thermal.Polar.StaticCore
