import AdS4CFT3.M2LocalContactTraceHamiltonian
import Mathlib.Algebra.MvPolynomial.PDeriv
/-! # Classical adjoint color symbols and the single-trace Poisson bracket
The independent polynomial construction uses the actual partial
derivatives of the matrix symbols. Its optional rank-one subtraction
is precisely the traceless color projector. This is an equality of
commutative symbols before the moment-map quotient, not a replacement
of finite-rank quantum traces by cyclic ones. -/
noncomputable section
namespace AdS4CFT3.M2LocalSymbol
open Finset Matrix MvPolynomial M2LocalHamiltonian
abbrev Color (n:ℕ):=Fin n×Fin n
abbrev Vars (n:ℕ):=Color n⊕Color n
abbrev Symbols (n:ℕ):=MvPolynomial (Vars n) ℝ
abbrev MatrixSymbol (n:ℕ):=Matrix (Fin n) (Fin n) (Symbols n)
variable {n:ℕ}
def fieldMatrix (side:Bool):MatrixSymbol n:=fun i j=>X (if side then Sum.inr (i,j) else Sum.inl (i,j))
def partialMatrix (a:Vars n)(M:MatrixSymbol n):MatrixSymbol n:=fun i j=>pderiv a (M i j)

theorem partial_mul (a:Vars n)(U V:MatrixSymbol n):
    partialMatrix a (U*V)=U*partialMatrix a V+partialMatrix a U*V:=by
  apply Matrix.ext;intro i j
  simp only [partialMatrix,Matrix.mul_apply,Matrix.add_apply,map_sum,Derivation.leibniz,smul_eq_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro k hk;ring

theorem partial_power (a:Vars n)(U:MatrixSymbol n)(m:ℕ):
    partialMatrix a (U^m)=dPower U (partialMatrix a U) m:=by
  induction m with
  | zero=>apply Matrix.ext;intro i j;by_cases e:i=j <;>simp [partialMatrix,dPower,Matrix.one_apply,e]
  | succ m ih=>rw [pow_succ,partial_mul,ih];rfl

theorem partial_trace (a:Vars n)(U:MatrixSymbol n):
    pderiv a U.trace=(partialMatrix a U).trace:=by simp [Matrix.trace,Matrix.diag,partialMatrix]
theorem partial_trace_power (a:Vars n)(U:MatrixSymbol n)(m:ℕ):
    pderiv a ((U^(m+1)).trace)=(m+1) • ((partialMatrix a U)*U^m).trace:=by
  rw [partial_trace,partial_power]
  simpa using traced_dPower U (partialMatrix a U) m 0

def label (side:Bool)(i j:Fin n):Vars n:=if side then Sum.inr (i,j) else Sum.inl (i,j)
theorem same_color_derivative (side:Bool)(i j:Fin n):
    partialMatrix (label side i j) (fieldMatrix side)=Matrix.single i j 1:=by
  apply Matrix.ext;intro a b;cases side <;>simp [partialMatrix,fieldMatrix,label,MvPolynomial.pderiv_X,
    Matrix.single,Pi.single_apply,Prod.ext_iff,and_comm,eq_comm]
theorem opposite_color_derivative (side:Bool)(i j:Fin n):
    partialMatrix (label (!side) i j) (fieldMatrix side)=0:=by
  apply Matrix.ext;intro a b;cases side <;>simp [partialMatrix,fieldMatrix,label,MvPolynomial.pderiv_X,Pi.single_apply]

/-- Trace gradients carry the transpose of the slot derivative,
because the double-line contraction reverses the two matrix indices. -/
def gradient (side:Bool)(P:Symbols n):MatrixSymbol n:=fun i j=>pderiv (label side j i) P
def tracePower (n:ℕ)(side:Bool)(m:ℕ):Symbols n:=((fieldMatrix side:MatrixSymbol n)^m).trace

theorem measured_gradient (side:Bool)(m:ℕ):
    gradient side (tracePower n side (m+1))=(m+1) • (fieldMatrix side:MatrixSymbol n)^m:=by
  apply Matrix.ext;intro i j;change pderiv (label side j i) ((fieldMatrix side^(m+1)).trace)=(m+1) • _
  rw [partial_trace_power,same_color_derivative,Matrix.trace_single_mul,one_smul]
theorem crossed_gradient_zero (side:Bool)(m:ℕ):
    gradient (!side) (tracePower n side (m+1))=0:=by
  apply Matrix.ext;intro i j;change pderiv (label (!side) j i) ((fieldMatrix side^(m+1)).trace)=0
  rw [partial_trace_power,opposite_color_derivative,zero_mul,Matrix.trace_zero,nsmul_zero]

def bilinearColor (d:Symbols n)(U V:MatrixSymbol n):Symbols n:=
  (U*V).trace-d*U.trace*V.trace
def poisson (c d:Symbols n)(P Q:Symbols n):Symbols n:=
  c*(bilinearColor d (gradient false P) (gradient true Q)-
     bilinearColor d (gradient true P) (gradient false Q))

theorem color_bilinear_scales (d:Symbols n)(U V:MatrixSymbol n)(m r:ℕ):
    bilinearColor d (m • U) (r • V)=(m*r) • bilinearColor d U V:=by
  unfold bilinearColor
  rw [smul_mul_assoc,mul_smul_comm,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_smul]
  simp only [nsmul_eq_mul,Nat.cast_mul];ring

/-- Exact necklace Poisson bracket of single traces in the adjoint
symbols. Choosing d=0 gives both full U(N) double lines; choosing
d=1/N removes the trace singlet. -/
theorem classical_single_trace_bracket (c d:Symbols n)(m r:ℕ):
    poisson c d (tracePower n false (m+1)) (tracePower n true (r+1))=
      c*(((m+1)*(r+1)) • bilinearColor d (fieldMatrix false^m) (fieldMatrix true^r)):=by
  have zeroL:=crossed_gradient_zero (n:=n) false m
  have zeroR:=crossed_gradient_zero (n:=n) true r
  simp only [Bool.not_false] at zeroL
  simp only [Bool.not_true] at zeroR
  rw [poisson,measured_gradient,measured_gradient,zeroL,zeroR,color_bilinear_scales]
  simp [bilinearColor]

#print axioms measured_gradient
#print axioms classical_single_trace_bracket
end AdS4CFT3.M2LocalSymbol

