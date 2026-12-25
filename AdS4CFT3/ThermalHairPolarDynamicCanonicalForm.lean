import AdS4CFT3.ThermalHairPolarDynamicGeometricChart

/-!
# Nondegenerate finite-hair radial Darboux structure at nonzero frequency

In X=rC−sJ/(2z), W=V−rpC the restricted actual ±z radial form
has **no** C∧P entry. Its remaining terms yield an ordinary
canonical two-pair structure by explicit linear momenta Π_X,
Π_W. The momentum-coordinate determinant is
2 d² γ λ(λ+2)/T, independent of growth frequency z, proving
nondegeneracy on the positive physical exterior without dividing
by a frequency-dependent Schur polynomial.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

def flipTime (w : Cell):Cell:=pack (w 0) (-w 1) (w 2) (w 3) (w 4)

def rawRestore (r s p z H : ℂ) (u : Quad):Cell:=
  pack H (2*z*(r*u.area-u.grav)/s) u.area (u.scalar+r*p*u.area) u.normal

def weightedConfiguration (r d s Z p γ lam : ℂ) (u : Quad):ℂ:=
  r*ell r d s Z lam*u.area/2-lam*d*u.grav/2+
    γ*r^2*s*p*(u.scalar+r*p*u.area)

theorem raw_pair_exact {s z : ℂ} (sn : s≠0) (zn : z≠0) (r d Z p γ lam H I : ℂ) (u v : Quad):
    redPair r d s Z p γ lam z (rawRestore r s p z H u) (flipTime (rawRestore r s p z I v))=
      alt H (weightedConfiguration r d s Z p γ lam u) I (weightedConfiguration r d s Z p γ lam v)
      -2*z^2*r^2/s*alt u.grav u.area v.grav v.area+
      2*γ*alt (u.scalar+r*p*u.area) u.normal (v.scalar+r*p*v.area) v.normal:=by
  dsimp [redPair,polarForm,symm,alt,rawRestore,flipTime,pack,weightedConfiguration,ell]
  field_simp [sn,zn] <;> ring

def formA (r d s Z p b γ lam : ℂ):=
  d*lam*(2*Z*γ*p^2*r^3-2*b*d*γ*p*r^3+d*lam+2*d+4*γ*p^2*r^2*s)/total r d s Z p γ lam
def formB (r d s Z p b γ lam z : ℂ):=
  2*γ*r*(Z*d*lam*p*r-b*d^2*lam*r+2*d*lam*p*s+2*p*z^2*r^2)/total r d s Z p γ lam
def formC (r d s Z p γ lam : ℂ):=2*d*γ*lam*p/total r d s Z p γ lam
def formD (r d s Z p b γ lam : ℂ):=
  -2*γ*r^2*(Z^2*p*r^2-Z*b*d*r^2+Z*d*lam*p*r-b*d^2*lam*r+
    2*b*d*r*s+d*lam*p*s-2*d*p*s-4*p*s^2)/total r d s Z p γ lam
def formK (r d s Z p γ lam : ℂ):=2*γ*ell r d s Z lam/total r d s Z p γ lam

def gravMomentum (r d s Z p b γ lam z : ℂ) (u : Quad):ℂ:=
  formA r d s Z p b γ lam*u.area+formB r d s Z p b γ lam z*u.scalar+
    formC r d s Z p γ lam*u.normal
def scalarMomentum (r d s Z p b γ lam : ℂ) (u : Quad):ℂ:=
  formK r d s Z p γ lam*u.normal-formD r d s Z p b γ lam*u.area

def canonicalPair (r d s Z p b γ lam z : ℂ) (u v : Quad):ℂ:=
  alt u.grav (gravMomentum r d s Z p b γ lam z u) v.grav (gravMomentum r d s Z p b γ lam z v)+
    alt u.scalar (scalarMomentum r d s Z p b γ lam u) v.scalar (scalarMomentum r d s Z p b γ lam v)

theorem true_canonical_pair {s z : ℂ} (sn : s≠0) (zn : z≠0) (r d Z p b γ lam : ℂ)
    (tn : total r d s Z p γ lam≠0) (u v : Quad):
    redPair r d s Z p γ lam z (restore r d s Z p b γ lam z u)
      (flipTime (restore r d s Z p b γ lam z v))=canonicalPair r d s Z p b γ lam z u v:=by
  change redPair r d s Z p γ lam z (rawRestore r s p z (lapseRead r d s Z p b γ lam z u) u)
    (flipTime (rawRestore r s p z (lapseRead r d s Z p b γ lam z v) v))=_
  rw [raw_pair_exact sn zn]
  dsimp [canonicalPair,gravMomentum,scalarMomentum,formA,formB,formC,formD,formK,lapseRead,hx,hc,hv,hp,
    weightedConfiguration,alt]
  field_simp [sn,tn]
  dsimp [total,ell]
  ring

theorem momentum_det_exact (r d s Z p b γ lam : ℂ) (tn : total r d s Z p γ lam≠0):
    formA r d s Z p b γ lam*formK r d s Z p γ lam+
      formC r d s Z p γ lam*formD r d s Z p b γ lam=
      2*d^2*γ*lam*(lam+2)/total r d s Z p γ lam:=by
  dsimp [formA,formK,formC,formD]
  field_simp [tn]
  dsimp [total,ell]
  ring

theorem canonical_momenta_faithful {r d s Z p b γ lam z : ℂ} (dn : d≠0) (gn : γ≠0)
    (ln : lam≠0) (l2 : lam+2≠0) (tn : total r d s Z p γ lam≠0) {u : Quad}
    (x : u.grav=0) (v : u.scalar=0)
    (a : gravMomentum r d s Z p b γ lam z u=0) (b' : scalarMomentum r d s Z p b γ lam u=0):
    u.area=0 ∧ u.normal=0:=by
  have det:=momentum_det_exact r d s Z p b γ lam tn
  have detn:formA r d s Z p b γ lam*formK r d s Z p γ lam+
    formC r d s Z p γ lam*formD r d s Z p b γ lam≠0:=by
    rw [det]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 dn)) gn) ln) l2) tn
  unfold gravMomentum at a;rw [v,mul_zero,add_zero] at a
  unfold scalarMomentum at b'
  have h:(formA r d s Z p b γ lam*formK r d s Z p γ lam+
    formC r d s Z p γ lam*formD r d s Z p b γ lam)*u.area=0:=by
    linear_combination formK r d s Z p γ lam*a-formC r d s Z p γ lam*b'
  have j:(formA r d s Z p b γ lam*formK r d s Z p γ lam+
    formC r d s Z p γ lam*formD r d s Z p b γ lam)*u.normal=0:=by
    linear_combination formD r d s Z p b γ lam*a+formA r d s Z p b γ lam*b'
  exact ⟨(mul_eq_zero.mp h).resolve_left detn,(mul_eq_zero.mp j).resolve_left detn⟩

#print axioms true_canonical_pair
#print axioms momentum_det_exact
#print axioms canonical_momenta_faithful
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
