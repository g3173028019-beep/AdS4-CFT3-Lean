import AdS4CFT3.ThermalHairBaldPolarMaster
import AdS4CFT3.ThermalHairPolarExteriorPolynomial

/-!
# A nonsingular static longitudinal gravitational master

The usual dynamic expression rC−fJ/(2z) is not defined at zero
frequency. The actual undivided mixed Einstein equation instead gives
λJ=0. Eliminate the angular derivative with the diagonal Hamiltonian
row, not with the mixed row, to get a master built only from H and C.
It satisfies the positive static Sturm–Liouville system and retains
all physical metric information for λ>0. No continuation in frequency
or completeness of analytic incoming families enters this reduction.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Static
open Set Complex
open scoped Topology

/-- This is the five-field polynomial Hamiltonian evolution, regular at z=0.
The last row is the remaining genuine undivided mixed constraint. -/
structure Equations (lam γ : ℂ) (M : ℝ→ℂ) (w : ℝ→Cell) : Prop where
  radial : ∀r : ℝ,1<r → ∀i : Fin 5,HasDerivAt (fun t=>w t i)
    (polynomialVelocity r 1 (f r) (2*r) 0 0 (M r) γ lam 0 (w r) i) r
  mixed : ∀r : ℝ,1<r → lam*w r 1/(2*(r:ℂ)^2)=0

def U (r lam : ℂ) (w : Cell) :=(lam+2)/(2*lam)*((f r*w 0+2*w 2)/r)
def P (r lam : ℂ) (w : Cell) :=(1+lam/2)*w 2-lam*U r lam w/(2*r)
def field (lam : ℂ) (w : ℝ→Cell) (r : ℝ):=U r lam (w r)
def push (lam : ℂ) (w : ℝ→Cell) (r : ℝ):=P r lam (w r)

def Ujet (r lam : ℂ) (w v : Cell) :=
  (lam+2)/(2*lam)*(((2*r*w 0+f r*v 0+2*v 2)*r-(f r*w 0+2*w 2))/r^2)

theorem constraints_to_jets {r lam : ℂ} (rn : r≠0) (fnz : f r≠0) (ln : lam≠0) (γ M : ℂ) (w : Cell) :
    let v:=polynomialVelocity r 1 (f r) (2*r) 0 0 M γ lam 0 w
    Ujet r lam w v=P r lam w/f r ∧
    (1+lam/2)*v 2-lam/2*((P r lam w/f r*r-U r lam w)/r^2)=lam/r^2*U r lam w := by
  dsimp [Ujet,P,U,polynomialVelocity,hamiltonLoad,pack]
  constructor <;> field_simp [rn,fnz,ln] <;> dsimp [f] <;> ring

theorem actual_static_master {lam γ : ℂ} {M : ℝ→ℂ} {w : ℝ→Cell}
    (E : Equations lam γ M w) (ln : lam≠0) :
    Propagates lam 0 (field lam w) (push lam w) := by
  have jet (r : ℝ) (er : 1<r) : HasDerivAt (field lam w) (P r lam (w r)/f r) r :=by
    have t:HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
    have d:HasDerivAt speed (2*(r:ℂ)) r:=by apply ((t.fun_pow 2).sub_const 1).congr_deriv;ring
    have j:=((((d.fun_mul (E.radial r er 0)).fun_add ((E.radial r er 2).const_mul 2)).fun_div t (nonzero_radius er)).const_mul ((lam+2)/(2*lam)))
    apply j.congr_deriv
    simpa only [Ujet,one_mul,mul_one,speed] using
      (constraints_to_jets (nonzero_radius er) (speed_nonzero er) ln γ (M r) (w r)).1
  constructor
  · exact jet
  · intro r er
    have t:HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
    have a:=(E.radial r er 2).const_mul (1+lam/2)
    have b:=((jet r er).fun_div t (nonzero_radius er)).const_mul (lam/2)
    have d:=constraints_to_jets (nonzero_radius er) (speed_nonzero er) ln γ (M r) (w r)
    convert a.fun_sub b using 1
    · funext t;dsimp [push,P,field];ring
    · dsimp [field];rw [show (0:ℂ)^2=0 by norm_num,zero_div,zero_add]
      simpa only [mul_one,field] using d.2.symm

theorem no_lost_metric {r lam : ℂ} (rn : r≠0) (fnz : f r≠0) (ln : lam≠0) (lp : lam+2≠0)
    (w : Cell) (m : lam*w 1/(2*r^2)=0) (u : U r lam w=0) (p : P r lam w=0) :
    w 0=0 ∧ w 1=0 ∧ w 2=0 := by
  have j: w 1=0 :=(mul_eq_zero.mp ((div_eq_zero_iff.mp m).resolve_right (mul_ne_zero (by norm_num) (pow_ne_zero _ rn)))).resolve_left ln
  have n:1+lam/2≠0:=by intro v;apply lp;linear_combination 2*v
  have c: w 2=0:=by unfold P at p;rw [u,mul_zero,zero_div,sub_zero] at p;exact (mul_eq_zero.mp p).resolve_left n
  unfold U at u;rw [c,mul_zero,add_zero] at u
  have q: f r*w 0=0 :=(div_eq_zero_iff.mp ((mul_eq_zero.mp u).resolve_left (div_ne_zero lp (mul_ne_zero (by norm_num) ln)))).resolve_right rn
  exact ⟨(mul_eq_zero.mp q).resolve_left fnz,j,c⟩

#print axioms actual_static_master
#print axioms no_lost_metric
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Static
