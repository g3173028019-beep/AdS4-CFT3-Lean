import AdS4CFT3.M2AllRankPairedMassShift
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
/-! # All mass-source derivatives of a finite-rank Cauchy determinant mask
Write h_ab(b)=tanh((x_a−x_b)/2+b). The exact insertion at every
order d is M_b P_d(h), where P_0=1 and
P_(d+1)=Σ_ab(1−h_ab²)∂_ab P_d −(Σ_ab h_ab)P_d.
This is a single recursive algorithm, not a list of low-order examples.
The polynomial is spin-independent and the FI Fourier factor has no
derivatives in the independent Cauchy displacement b. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankOrdered
open Finset Real Oscillatory MvPolynomial
abbrev PairAxis (N:ℕ):=Fin N×Fin N
abbrev ContactPoly (N:ℕ):=MvPolynomial (PairAxis N) ℝ
variable {N:ℕ}

def highContact (b:ℝ)(x:Vec N)(p:PairAxis N):ℝ:=tanh (pairGap x p+b)
def evalContact (P:ContactPoly N)(b:ℝ)(x:Vec N):ℝ:=MvPolynomial.eval (highContact b x) P
def heatVector (N:ℕ):Derivation ℝ (ContactPoly N) (ContactPoly N):=
  MvPolynomial.mkDerivation ℝ (fun p=>1-(X p)^2)
def traceVariable (N:ℕ):ContactPoly N:=∑p:PairAxis N,X p

theorem thermal_generator (x:Vec N)(p:PairAxis N)(b:ℝ):
    HasDerivAt (fun t=>highContact t x p) (1-highContact b x p^2) b:=by
  have e:=M2FIRankTwo.tanh_gap_deriv (pairGap x p+b)
  have s:=M2FIRankTwo.hyperbolic_unit (pairGap x p+b)
  have h:=e.comp b ((hasDerivAt_id b).const_add (pairGap x p))
  apply h.congr_deriv;unfold highContact;nlinarith only [s]

theorem polynomial_source_chain (P:ContactPoly N)(b:ℝ)(x:Vec N):
    HasDerivAt (fun t=>evalContact P t x) (evalContact (heatVector N P) b x) b:=by
  induction P using MvPolynomial.induction_on with
  | C w =>
    simpa only [evalContact,MvPolynomial.eval_C,MvPolynomial.derivation_C,map_zero] using hasDerivAt_const b w
  | add P Q p q=>
    rw [show (fun t=>evalContact (P+Q) t x)=(fun t=>evalContact P t x+evalContact Q t x) from
      funext (fun t=>by simp only [evalContact,map_add])]
    convert (p.add q) using 1 <;>simp only [evalContact,map_add]
  | mul_X P j p=>
    have h:=p.mul (thermal_generator x j b)
    rw [show (fun t=>evalContact (P*X j) t x)=(fun t=>evalContact P t x*highContact t x j) from
      funext (fun t=>by simp only [evalContact,map_mul,MvPolynomial.eval_X])]
    apply h.congr_deriv
    simp only [evalContact,Derivation.leibniz,smul_eq_mul,heatVector,MvPolynomial.mkDerivation_X,map_add,map_mul,
      MvPolynomial.eval_X,map_sub,map_one,map_pow];ring

def thermalPolynomial (N:ℕ):ℕ→ContactPoly N
  | 0=>1
  | d+1=>heatVector N (thermalPolynomial N d)-traceVariable N*thermalPolynomial N d

def weightedContact (d:ℕ)(b:ℝ)(x:Vec N):ℝ:=mirrorMask b x*evalContact (thermalPolynomial N d) b x

theorem literal_trace_row (b:ℝ)(x:Vec N):evalContact (traceVariable N) b x=tanhSum b x:=by
  simp only [evalContact,traceVariable,map_sum,MvPolynomial.eval_X,highContact,tanhSum]

theorem every_configuration_jet (d:ℕ)(x:Vec N)(b:ℝ):
    HasDerivAt (fun t=>weightedContact d t x) (weightedContact (d+1) b x) b:=by
  apply ((true_mask_first b x).mul (polynomial_source_chain (thermalPolynomial N d) b x)).congr_deriv
  unfold weightedContact maskFirst
  rw [thermalPolynomial];simp only [evalContact,map_sub,map_mul]
  change -(mirrorMask b x)*tanhSum b x*evalContact (thermalPolynomial N d) b x+
    mirrorMask b x*evalContact (heatVector N (thermalPolynomial N d)) b x=
    mirrorMask b x*(evalContact (heatVector N (thermalPolynomial N d)) b x-
      evalContact (traceVariable N) b x*evalContact (thermalPolynomial N d) b x)
  rw [literal_trace_row] <;>ring

theorem weight_at_zero_degree (b:ℝ)(x:Vec N):weightedContact 0 b x=mirrorMask b x:=by simp [weightedContact,thermalPolynomial,evalContact]
theorem microscopic_all_orders (d:ℕ)(x:Vec N):
    iteratedDeriv d (fun b=>mirrorMask b x)=(fun b=>weightedContact d b x):=by
  induction d with
  | zero=>funext b;simp only [iteratedDeriv_zero,weight_at_zero_degree]
  | succ d ih=>rw [iteratedDeriv_succ,ih];exact funext (fun b=>(every_configuration_jet d x b).deriv)

theorem first_contact_polynomial:thermalPolynomial N 1= -traceVariable N:=by simp [thermalPolynomial]
theorem explicit_second_contact:thermalPolynomial N 2=(traceVariable N)^2-
    ∑p:PairAxis N,(1-(X p:ContactPoly N)^2):=by
  change heatVector N (thermalPolynomial N 1)-traceVariable N*thermalPolynomial N 1=_
  rw [first_contact_polynomial];simp only [map_neg,mul_neg]
  have e:heatVector N (traceVariable N)=∑p:PairAxis N,(1-(X p)^2):=by
    simp only [traceVariable,map_sum,heatVector,MvPolynomial.mkDerivation_X]
  rw [e];ring

#print axioms polynomial_source_chain
#print axioms microscopic_all_orders
end AdS4CFT3.M2AllRankOrdered
