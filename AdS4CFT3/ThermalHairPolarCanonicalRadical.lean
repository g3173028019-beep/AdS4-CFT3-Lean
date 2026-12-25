import AdS4CFT3.ThermalHairPolarFluxConservation

/-!
# The genuine radial symplectic form is nondegenerate on both constrained polar planes

The raw five stationary slots cannot form a symplectic space of odd
dimension. Compute the one spurious radial direction explicitly. Its
Einstein Hamiltonian is −λ(λ+2) S D²/(4r⁴z²), independent of the hair,
its potential or its coupling. For a compact nonconstant harmonic,
this line is therefore transverse to the physical four-plane. The
opposite-frequency physical Cauchy data detect every physical mode;
the statement applies to nonzero complex z, not only real frequency.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Canonical
open Complex

def nullVector (r d s Z p lam z : ℂ) : Cell :=pack 1 (-(r^2*Z/2-r*s)/(z*r^2))
  (lam*d*s/(4*z^2*r^2)) 0 (r^2*s*p/2)

def remove (w : Cell) (a : ℂ) (v : Cell) : Cell :=fun i=>w i-a*v i

theorem null_left {r z : ℂ} (rn : r≠0) (zn : z≠0) (d s Z p γ lam : ℂ) (v : Cell) :
    redPair r d s Z p γ lam z (nullVector r d s Z p lam z) v=0 := by
  dsimp [redPair,polarForm,alt,symm,nullVector,pack];field_simp [rn,zn] <;> ring

theorem null_right {r z : ℂ} (rn : r≠0) (zn : z≠0) (d s Z p γ lam : ℂ) (v : Cell) :
    redPair r d s Z p γ lam z v (nullVector r d s Z p lam (-z))=0 := by
  dsimp [redPair,polarForm,alt,symm,nullVector,pack];field_simp [rn,zn] <;> ring

theorem constraint_on_null {r s z : ℂ} (rn : r≠0) (sn : s≠0) (zn : z≠0)
    (d Z p b γ lam : ℂ) :
    diagonal r d s Z p b γ lam z (nullVector r d s Z p lam z)=
      -(lam*(lam+2)*s*d^2)/(4*r^4*z^2) := by
  dsimp [diagonal,hamiltonLoad,offSlope,nullVector,pack];field_simp [rn,sn,zn] <;> ring

theorem transverse {r d s lam z : ℂ} (rn : r≠0) (dn : d≠0) (sn : s≠0) (ln : lam≠0)
    (lp : lam+2≠0) (zn : z≠0) (Z p b γ : ℂ) :
    diagonal r d s Z p b γ lam z (nullVector r d s Z p lam z)≠0 := by
  rw [constraint_on_null rn sn zn]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero ln lp) sn) (pow_ne_zero _ dn)))
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ rn)) (pow_ne_zero _ zn))

theorem subtract_witness (r d s Z p b γ lam z : ℂ) (w y k : Cell) (a : ℂ) :
    diagonal r d s Z p b γ lam z (remove y a k)=diagonal r d s Z p b γ lam z y-a*diagonal r d s Z p b γ lam z k ∧
    redPair r d s Z p γ lam z w (remove y a k)=redPair r d s Z p γ lam z w y-a*redPair r d s Z p γ lam z w k ∧
    redPair r d s Z p γ lam z (remove y a k) w=redPair r d s Z p γ lam z y w-a*redPair r d s Z p γ lam z k w := by
  dsimp [diagonal,offSlope,hamiltonLoad,redPair,polarForm,alt,symm,remove];constructor
  · ring
  · constructor <;> ring

theorem no_other_radical {r z γ : ℂ} (rn : r≠0) (zn : z≠0) (gn : γ≠0) (d s Z p lam : ℂ)
    {w : Cell} (h : w 0=0) (test : ∀y : Cell,redPair r d s Z p γ lam z w y=0) : w=0 := by
  have m:=test (pack 0 1 0 0 0);have c:=test (pack 0 0 1 0 0)
  have v:=test (pack 0 0 0 0 1);have t:=test (pack 0 0 0 1 0)
  dsimp [redPair,polarForm,alt,symm,pack] at m c v t
  rw [h] at m c t
  have a:w 1=0:=(mul_eq_zero.mp (show z*r^2*w 1=0 by linear_combination (norm:=ring) c)).resolve_left (mul_ne_zero zn (pow_ne_zero _ rn))
  have b:w 2=0:=(mul_eq_zero.mp (show z*r^2*w 2=0 by linear_combination (norm:=ring) m)).resolve_left (mul_ne_zero zn (pow_ne_zero _ rn))
  have f:w 3=0:=(mul_eq_zero.mp (show 2*γ*w 3=0 by linear_combination (norm:=ring) v)).resolve_left (mul_ne_zero (by norm_num) gn)
  have k:w 4=0:=(mul_eq_zero.mp (show 2*γ*w 4=0 by linear_combination (norm:=ring) -t)).resolve_left (mul_ne_zero (by norm_num) gn)
  funext i;fin_cases i <;> assumption

theorem nondegenerate_on_physical {r d s lam z γ : ℂ} (rn : r≠0) (dn : d≠0) (sn : s≠0)
    (ln : lam≠0) (lp : lam+2≠0) (zn : z≠0) (gn : γ≠0) (Z p b : ℂ) {w : Cell}
    (full : diagonal r d s Z p b γ lam z w=0)
    (test : ∀y : Cell,diagonal r d s Z p b γ lam (-z) y=0 → redPair r d s Z p γ lam z w y=0) :
    w=0 := by
  let K:=nullVector r d s Z p lam z;let J:=nullVector r d s Z p lam (-z)
  let Δ:=diagonal r d s Z p b γ lam (-z) J
  have n:Δ≠0:=transverse rn dn sn ln lp (neg_ne_zero.mpr zn) Z p b γ
  have all (y : Cell) : redPair r d s Z p γ lam z w y=0:=by
    let a:=diagonal r d s Z p b γ lam (-z) y/Δ
    have da:diagonal r d s Z p b γ lam (-z) (remove y a J)=0:=by
      rw [(subtract_witness r d s Z p b γ lam (-z) w y J a).1]
      change _-(_/Δ)*Δ=0
      field_simp [n] <;> ring
    have m:=test _ da
    rw [(subtract_witness r d s Z p b γ lam z w y J a).2.1,null_right rn zn,mul_zero,sub_zero] at m
    exact m
  let v:=remove w (w 0) K
  have k0 : v 0=0:=by dsimp [v,remove,K,nullVector,pack];ring
  have annih (y : Cell) : redPair r d s Z p γ lam z v y=0:=by
    rw [(subtract_witness r d s Z p b γ lam z y w K (w 0)).2.2,all,null_left rn zn];ring
  have eq:v=0:=no_other_radical rn zn gn d s Z p lam k0 annih
  have e:diagonal r d s Z p b γ lam z v=0:=by rw [eq];dsimp [diagonal,offSlope,hamiltonLoad];ring
  rw [(subtract_witness r d s Z p b γ lam z w w K (w 0)).1,full,zero_sub,neg_eq_zero] at e
  have h: w 0=0:=(mul_eq_zero.mp e).resolve_right (transverse rn dn sn ln lp zn Z p b γ)
  exact no_other_radical rn zn gn d s Z p lam h all

#print axioms constraint_on_null
#print axioms nondegenerate_on_physical
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Canonical
