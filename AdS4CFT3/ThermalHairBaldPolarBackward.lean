import AdS4CFT3.ThermalHairBaldPolarMaster

/-!
# Complete inverse of the longitudinal gravitational reduction

A solution of the massless hyperbolic scalar-type master need not be
taken on trust as an Einstein perturbation. We reconstruct the original
lapse H, shift J and angular volume C, verify both mixed Einstein rows
and the diagonal Hamiltonian, and recover the original master and
momentum. The scalar KG component is set to zero; this is legitimate
on the vacuum, decoupled background.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald
open Set Filter Complex
open scoped Topology

def hCoeff (r lam z : ℂ) :=4*r*z^2/f r+2*lam/r
def hCoeffD (r lam z : ℂ) :=4*z^2*(f r-2*r^2)/(f r)^2-2*lam/r^2

def decode (r lam z u p : ℂ) :=pack ((hCoeff r lam z*u-4*p/f r)/(lam+2))
  ((4*z*(r*p-u)/f r)/(lam+2)) ((2*p+lam*u/r)/(lam+2)) 0 0

def decodedD (r lam z u p du dp : ℂ) :=
  pack ((hCoeffD r lam z*u+hCoeff r lam z*du-4*(dp*f r-p*(2*r))/(f r)^2)/(lam+2))
    (4*z*((p+r*dp-du)*f r-(r*p-u)*(2*r))/(f r)^2/(lam+2))
    ((2*dp+lam*(du*r-u)/r^2)/(lam+2)) 0 0

def reconstruct (lam z : ℂ) (u p : ℝ→ℂ) (r : ℝ) :=decode r lam z (u r) (p r)

theorem decoded_jet {r : ℝ} (er : 1<r) (lam z : ℂ) {u p : ℝ→ℂ} {du dp : ℂ}
    (A : HasDerivAt u du r) (B : HasDerivAt p dp r) (i : Fin 5) :
    HasDerivAt (fun r=>reconstruct lam z u p r i) (decodedD r lam z (u r) (p r) du dp i) r := by
  have idj:HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have rn:=nonzero_radius er;have fnz:=speed_nonzero er
  have fj:HasDerivAt speed (2*(r:ℂ)) r:=by apply ((idj.fun_pow 2).sub_const 1).congr_deriv;ring
  have hc:HasDerivAt (fun r : ℝ=>hCoeff r lam z) (hCoeffD r lam z) r:=by
    apply (((((idj.const_mul 4).mul_const (z^2)).fun_div fj fnz)).fun_add
      ((hasDerivAt_const r (2*lam)).fun_div idj rn)).congr_deriv
    dsimp [hCoeffD,speed];ring
  fin_cases i
  · apply (((hc.fun_mul A).fun_sub ((B.const_mul 4).fun_div fj fnz)).div_const (lam+2)).congr_deriv
    dsimp [decodedD,pack,speed];ring
  · apply (((((idj.fun_mul B).fun_sub A).const_mul (4*z)).fun_div fj fnz).div_const (lam+2)).congr_deriv
    dsimp [decodedD,pack,speed];ring
  · apply (((B.const_mul 2).fun_add ((A.const_mul lam).fun_div idj rn)).div_const (lam+2)).congr_deriv
    dsimp [decodedD,pack];ring
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _

theorem inverse_rows {r lam z : ℂ} (rn : r≠0) (fnz : f r≠0) (ln : lam+2≠0) (zn : z≠0) (u p γ M : ℂ) :
    decodedD r lam z u p (p/f r) ((z^2/f r+lam/r^2)*u)=
      velocity r 1 (f r) (2*r) 0 0 M γ lam z (decode r lam z u p) ∧
    diagonal r 1 (f r) (2*r) 0 0 γ lam z (decode r lam z u p)=0 := by
  constructor
  · funext i;fin_cases i <;> dsimp [hCoeff,hCoeffD,decode,decodedD,velocity,offSlope,pack] <;>
    field_simp [rn,fnz,ln,zn] <;> dsimp [f] <;> ring
  · dsimp [hCoeff,decode,diagonal,offSlope,hamiltonLoad,pack]
    field_simp [rn,fnz,ln,zn] <;> dsimp [f] <;> ring

theorem master_roundtrip {r lam z : ℂ} (rn : r≠0) (fnz : f r≠0) (ln : lam+2≠0) (zn : z≠0) (u p : ℂ) :
    master r z (decode r lam z u p)=u ∧ impulse r lam z (decode r lam z u p)=p := by
  constructor <;> dsimp [impulse,master,decode,pack] <;> field_simp [rn,fnz,ln,zn] <;> ring

theorem reconstructs_einstein {lam z : ℂ} (ln : lam+2≠0) (zn : z≠0) {u p : ℝ→ℂ} (P : Propagates lam z u p) (γ : ℂ) (M : ℝ→ℂ) :
    Einstein M γ lam z (reconstruct lam z u p) := by
  constructor
  · intro r er i
    apply (decoded_jet er lam z (P.field r er) (P.normal r er) i).congr_deriv
    exact congrFun (inverse_rows (nonzero_radius er) (speed_nonzero er) ln zn (u r) (p r) γ (M r)).1 i
  · intro r er;exact (inverse_rows (nonzero_radius er) (speed_nonzero er) ln zn (u r) (p r) γ (M r)).2

#print axioms reconstructs_einstein
#print axioms master_roundtrip
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald
