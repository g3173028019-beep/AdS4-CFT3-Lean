import AdS4CFT3.D4FluxHopfCurrentNormalization
import AdS4CFT3.D4FluxNeutralLensToeplitzKernel

/-! # Absolute U(4) current metric, including mixing on the lens background

A general common-phase-commuting generator acts by K_A(z)=iAz on the
cover, so it descends regardless of k. For Hermitian A it is tangent to
the sphere. The action is governed by the *integral* of the kinetic
inner product of these Killing fields; their pointwise norms are not
generally constant. Polarizing the universal massless metric/flux norm
gives a multiple of tr(A†B)/4. In particular Hopf and SU(4) currents
have zero mixed two-point function. For k=1,2 additional Killing vectors
complete SO(8); the formula here is the U(4) subalgebra, not the whole
enhanced theory. -/
noncomputable section
namespace AdS4CFT3.D4FluxFlavorKillingCurrentMetric
open ComplexConjugate
open scoped ComplexConjugate
open Real MeasureTheory Gravity HarmonicNorm
open D4FluxNeutralLensToeplitzKernel (neutral coordinates)
abbrev M:=Matrix (Fin 4) (Fin 4) ℂ
abbrev Vec:=Fin 4→ℂ
def act (A:M) (z:Vec) (i:Fin 4):ℂ:=Complex.I*∑j,A i j*z j
def herm (z w:Vec):ℂ:=∑i,conj (z i)*w i
def pair (k:ℕ) [NeZero k] (A B:M) (x:Lens k):ℂ:=
  ∑a,∑i,∑j,conj (A a i)*B a j*neutral k i j x
def frobenius (A B:M):ℂ:=∑a,∑i,conj (A a i)*B a i
theorem pointwise (k:ℕ) [NeZero k] (A B:M) (x:SevenSphere):
    pair k A B (Quotient.mk'' x)=herm (act A (fun i=>x.val i)) (act B (fun i=>x.val i)) :=by
  simp only [pair,herm,act,map_mul,map_sum,Complex.conj_I,coordinates]
  apply Finset.sum_congr rfl;intro a _
  rw [show -Complex.I*(∑i,conj (A a i)*conj (x.val i))*(Complex.I*∑j,B a j*x.val j)=
    (∑i,conj (A a i)*conj (x.val i))*(∑j,B a j*x.val j) by
    linear_combination -((∑i,conj (A a i)*conj (x.val i))*(∑j,B a j*x.val j))*Complex.I_mul_I]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl;intro i _;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
theorem equivariant (A:M) (c:ℂ) (z:Vec) (i:Fin 4):act A (fun a=>c*z a) i=c*act A z i :=by
  have h:(∑j,A i j*(c*z j))=c*∑j,A i j*z j:=by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
  change Complex.I*(∑j,A i j*(c*z j))=c*(Complex.I*∑j,A i j*z j)
  rw [h];ring
theorem neutral_integrable (k:ℕ) [NeZero k] (i j:Fin 4):Integrable (neutral k i j) (lensProbability k):=by
  apply (integrable_const (1:ℝ)).mono' (D4FluxNeutralLensToeplitzKernel.neutral_measurable k i j).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x=>D4FluxNeutralLensToeplitzKernel.bounded_neutral i j x
theorem orthogonal (k:ℕ) [NeZero k] (i j:Fin 4):
    (∫x,neutral k i j x ∂lensProbability k)=if i=j then 1/4 else 0 :=by
  have h:k∣weight (0:Row):=by simp [weight]
  have z (x:Lens k):lensMon (0:Row) h x=1:=by
    induction x using Quotient.inductionOn with | _ u=>simp [lensMon_mk,mon]
  have e:=D4FluxNeutralLensToeplitzKernel.kernel_weight (0:Row) 0 h h i j
  by_cases ij:i=j
  · subst j;norm_num [z,weight,multiFact,moment] at e ⊢;linear_combination e/4
  · have ne:atom j≠atom i:=by
      intro hi;have H:=congrFun hi i;simp [atom,ij] at H
    norm_num [z,weight,multiFact,moment,ij,ne] at e ⊢
    exact e
theorem integrated (k:ℕ) [NeZero k] (A B:M):
    (∫x,pair k A B x ∂lensProbability k)=frobenius A B/4 :=by
  have v (a i j:Fin 4):Integrable (fun x=>conj (A a i)*B a j*neutral k i j x) (lensProbability k):=
    (neutral_integrable k i j).const_mul _
  simp only [pair,integral_finsetSum _ (fun a _=>integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>v a i j),
    integral_finsetSum _ (fun i _=>integrable_finsetSum _ fun j _=>v _ i j),
    integral_finsetSum _ (fun j _=>v _ _ j),integral_const_mul,orthogonal]
  simp [frobenius,mul_ite,Finset.sum_div,div_eq_mul_inv,Finset.sum_mul]
theorem trace_formula (A B:M):frobenius A B=Matrix.trace (A.conjTranspose*B):=by
  simp only [frobenius,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def]
  rw [Finset.sum_comm]
def physical (R G:ℝ) (k:ℕ) [NeZero k] (A B:M):ℂ:=
  (D4FluxHopfCurrentNormalization.CJ (D4FluxHopfCurrentNormalization.totalInv G R 1):ℂ)*
    ∫x,pair k A B x ∂lensProbability k
theorem absolute {k N:ℕ} [NeZero k] {R ell:ℝ} (U:0<R) (E:0<ell)
    (F:(6/R)*(R^7*unitLensVolume k)=(2*π*ell)^6*N) (A B:M):
    physical R (reducedNewton ell R k) k A B=
      ((sqrt (2*(k:ℝ)*(N:ℝ)^3)/(3*π^3):ℝ):ℂ)*Matrix.trace (A.conjTranspose*B) :=by
  rw [physical,integrated,trace_formula,←D4FluxHopfCurrentNormalization.consistent_cover _ _ k (NeZero.pos k),
    (D4FluxHopfCurrentNormalization.two_point (NeZero.pos k) U E F).1]
  have h:(k:ℂ)≠0:=by exact_mod_cast NeZero.ne k
  have p:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
  push_cast;field_simp [h,p] <;>ring
/-- The full mixed kinetic term vanishes, not just the separate
canonical charges: trace-free flavor has no Hopf-current admixture. -/
theorem mixed_zero (R G:ℝ) (k:ℕ) [NeZero k] (A:M) (H:Matrix.trace A=0):
    physical R G k (1:M) A=0 :=by
  rw [physical,integrated,trace_formula];simp [H]
end AdS4CFT3.D4FluxFlavorKillingCurrentMetric
#print axioms AdS4CFT3.D4FluxFlavorKillingCurrentMetric.absolute
