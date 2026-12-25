import AdS4CFT3.M2AllRankLocalizedOrdered
/-! # Every finite source coefficient splits into center and interacting moments
At order 2d in linear adjoint sources, exp(Q) contributes Q^d/d!.
The pure trace factor is a genuine free Gaussian, while all dependence
on Cartan positions and on the oscillatory FI integration is retained
in the interacting coefficient. Coefficient extraction is finite: it
does not need a contour, positivity of FI weights, or exchanging an
infinite series with the localized integral. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankOrdered
open Finset Oscillatory QuantumGas MassGas MeasureTheory M2FIRankTwo.Ordered
variable {N r:ℕ}{I:Type*}[Fintype I]

def wickDegree (d:ℕ)(q:ℂ):ℂ:=q^d/(d.factorial:ℂ)

theorem binomial_gaussian (d:ℕ)(a b:ℂ):wickDegree d (a+b)=
    ∑k∈range (d+1),wickDegree k a*wickDegree (d-k) b:=by
  unfold wickDegree;rw [add_pow,sum_div];apply sum_congr rfl;intro k hk
  have fac:(d.choose k:ℂ)*(k.factorial:ℂ)*((d-k).factorial:ℂ)=(d.factorial:ℂ):=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hk))
  have dk:(d.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero d
  have kk:(k.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
  have rk:((d-k).factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero (d-k)
  field_simp [dk,kk,rk];linear_combination (a^k*b^(d-k))*fac

theorem spinor_source_homogeneous (v:ℂ)(x:Vec N)(y:Fin r→Spinor)(site:I→Fin r)
    (A:I→ColorMatrix N)(z:I→ℂ):gaussianExponent x y site A (fun i=>v*z i)=
    v^2*gaussianExponent x y site A z:=by
  unfold gaussianExponent
  have eq (i j:I):(v*z i)*(v*z j)*matrixPair x y (site i) (site j) (A i) (A j)=
      v^2*(z i*z j*matrixPair x y (site i) (site j) (A i) (A j)):=by ring
  simp only [eq,←Finset.mul_sum];ring

theorem degree_is_physical (d:ℕ)(v:ℂ)(x:Vec N)(y:Fin r→Spinor)(site:I→Fin r)
    (A:I→ColorMatrix N)(z:I→ℂ):wickDegree d (gaussianExponent x y site A (fun i=>v*z i))=
    v^(2*d)*wickDegree d (gaussianExponent x y site A z):=by
  rw [spinor_source_homogeneous,wickDegree,wickDegree,mul_pow,←pow_mul];ring

theorem bounded_grade (d:ℕ)(y:Fin r→Spinor)(site:I→Fin r)(A:I→ColorMatrix N)(z:I→ℂ):
    Tame (fun x:Vec N=>wickDegree d (gaussianExponent x y site A z)):=by
  unfold wickDegree;simp only [div_eq_mul_inv]
  exact ((exponent_tame y site A z).power d).mul (tame_const _)

theorem readout_sum {J:Type*}(s:Finset J)(F:J→Vec N→ℂ)(h:∀j∈s,Tame (F j))(ζ:ℝ):
    normalized ζ (fun x=>∑j∈s,F j x)=∑j∈s,normalized ζ (F j):=by
  unfold normalized unnormalized;simp only [Finset.mul_sum,Finset.sum_div]
  rw [integral_finsetSum s (fun j hj=>absolute_convergence ζ (h j hj)),Finset.mul_sum,Finset.sum_div]
  
def physicalGrade (d:ℕ)(ζ:ℝ)(y:Fin r→Spinor)(site:I→Fin r)(A:I→ColorMatrix N)(z:I→ℂ):ℂ:=
  normalized ζ (fun x=>wickDegree d (gaussianExponent x y site A z))

theorem finite_center_convolution (h:0<N)(d:ℕ)(ζ:ℝ)(y:Fin r→Spinor)(site:I→Fin r)
    (A:I→ColorMatrix N)(z:I→ℂ):physicalGrade d ζ y site A z=
    ∑k∈range (d+1),wickDegree k (freeExponent y site A z)*
      physicalGrade (d-k) ζ y site (fun i=>traceless (A i)) z:=by
  unfold physicalGrade
  rw [show (fun x:Vec N=>wickDegree d (gaussianExponent x y site A z))=
      (fun x=>∑k∈range (d+1),wickDegree k (freeExponent y site A z)*
        wickDegree (d-k) (gaussianExponent x y site (fun i=>traceless (A i)) z)) from
      funext (fun x=>by rw [exact_gaussian_exponent h,binomial_gaussian])]
  rw [readout_sum (range (d+1)) _ (fun k _=>(tame_const _).mul (bounded_grade _ _ _ _ _))]
  simp_rw [factored_readout]

/-- In particular, literal linear trace sources have a free center
for all even degrees, without an interacting insert. Normalization is
only cancelled when its physical denominator is nonzero. -/
theorem scalar_source_is_free (h:0<N)(d:ℕ)(ζ:ℝ)(y:Fin r→Spinor)(site:I→Fin r)(a z:I→ℂ)
    (nz:partition 1 N (2*ζ)≠0):physicalGrade (N:=N) d ζ y site
      (fun i=>a i • (1:ColorMatrix N)) z=
    wickDegree d (freeExponent y site (fun i=>a i • (1:ColorMatrix N)) z):=by
  have tr (i:I):traceless (a i • (1:ColorMatrix N))=0:=by
    have nonz:(N:ℂ)≠0:=by exact_mod_cast h.ne'
    simp [traceless,centralPiece,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,nonz]
  have eg(x:Vec N):gaussianExponent x y site (fun i=>a i • (1:ColorMatrix N)) z=
      freeExponent y site (fun i=>a i • (1:ColorMatrix N)) z:=by
    rw [exact_gaussian_exponent h];simp [tr,gaussianExponent,matrixPair]
  simp only [physicalGrade,eg]
  have c:=factored_readout (N:=N) ζ
    (wickDegree d (freeExponent y site (fun i=>a i • (1:ColorMatrix N)) z)) (fun _=>1)
  simpa [normalized,unnormalized_vacuum,nz] using c

#print axioms finite_center_convolution
#print axioms scalar_source_is_free
end AdS4CFT3.M2AllRankOrdered
