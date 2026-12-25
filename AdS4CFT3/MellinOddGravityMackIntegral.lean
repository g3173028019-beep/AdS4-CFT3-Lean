import AdS4CFT3.MellinOddGravityNewton
/-! # Exact angular integration of every odd 22pp Mack descendant

Shifted-factorial moments on a true Barnes line have a common
Γ(a)⁴/Γ(2a) and a rational remainder at rational a>0.  Arbitrary
degree polynomial insertions are integrated using the Newton lemma;
there is no bounded-spin numerical quadrature hypothesis. -/
namespace AdS4CFT3.MellinOddGravityMackIntegral
open Real MeasureTheory Finset Polynomial BarnesProfile BarnesAsym MellinMackMoments
open MellinOddGravityJetQ (R castR)
open MellinOddKKThreshold (positive_shift)
open MellinEvenKKNewton (newton)
noncomputable section
def base (a:ℚ):ℝ:=Gamma (a:ℝ)^4/Gamma (2*(a:ℝ))
def moment (a:ℚ)(n k:ℕ):ℚ:=R (n+k) a*R n a*R k a/(R (n+k) (2*a)*n.factorial)
def row (a:ℚ)(n k:ℕ)(y:ℝ):ℂ:=BarnesFirst.P ((a:ℝ)/2+k) (a/2) ((a:ℝ)/2+n) (a/2) y/(n.factorial:ℂ)
theorem analytic {a:ℚ}(ha:0<a)(n k:ℕ):Integrable (row a n k):=by
  have hp:0<(a:ℝ)/2:=by exact_mod_cast (show 0<a/2 by positivity)
  exact (BarnesFirst.integrable (by positivity) hp (by positivity) hp).div_const _
theorem scalar {a:ℚ}(ha:0<a)(n k:ℕ):BarnesFirst.B (row a n k)=((base a*(moment a n k:ℝ):ℝ):ℂ):=by
  have h:0<(a:ℝ):=by exact_mod_cast ha
  have f:=BarnesFirst.barnes (show 0<(a:ℝ)/2+k by positivity) (show 0<(a:ℝ)/2 by positivity)
      (show 0<(a:ℝ)/2+n by positivity) (show 0<(a:ℝ)/2 by positivity)
  have e:BarnesFirst.B (row a n k)=((BarnesFirst.val ((a:ℝ)/2+k) (a/2) ((a:ℝ)/2+n) (a/2):ℝ):ℂ)/(n.factorial:ℂ):=by
    unfold BarnesFirst.B at f ⊢;unfold row;rw [integral_div,←f];ring
  rw [e];norm_cast
  unfold base moment BarnesFirst.val
  push_cast
  rw [show (a:ℝ)/2+k+(a/2+n)=a+((n+k:ℕ):ℝ) by push_cast;ring,
    show (a:ℝ)/2+a/2=a by ring,show (a:ℝ)/2+k+a/2=a+k by ring,
    show (a:ℝ)/2+(a/2+n)=a+n by ring,
    show (a:ℝ)+k+(a/2+n)+a/2=2*a+((n+k:ℕ):ℝ) by push_cast;ring,
    positive_shift h,positive_shift h,positive_shift h,positive_shift (show 0<2*(a:ℝ) by positivity)]
  simp only [castR,Rat.cast_mul,Rat.cast_ofNat];ring_nf
  all_goals field_simp <;>ring
def mesh (a:ℚ)(f:ℕ→ℚ)(J n:ℕ):ℚ:=∑k∈range (J+1),newton f k*moment a n k
def kernel (a:ℚ)(P:ℂ[X])(n:ℕ)(y:ℝ):ℂ:=
  BarnesFirst.P (a/2) (a/2) (a/2) (a/2) y*P.eval ((y:ℂ)*Complex.I)*
  rise (z (a/2) (-y)) n/(n.factorial:ℂ)
theorem quadrature {a:ℚ}(ha:0<a)(P:ℂ[X])(J n:ℕ)(deg:P.natDegree≤J)(f:ℕ→ℚ)
    (nodes:∀j:ℕ,j≤J→P.eval (-(a:ℂ)/2-j)=(f j:ℂ)):
    Integrable (kernel a P n) ∧ BarnesFirst.B (kernel a P n)=((base a*(mesh a f J n:ℝ):ℝ):ℂ):=by
  have hp:0<(a:ℝ)/2:=by exact_mod_cast (show 0<a/2 by positivity)
  have nod:∀j:ℕ,j≤J→P.eval (-((a/2:ℚ):ℂ)-j)=(f j:ℂ):=by intro j hj;push_cast;simpa only [neg_div] using nodes j hj
  have e:kernel a P n=fun y=>∑k∈range (J+1),((newton f k:ℚ):ℂ)*row a n k y:=by
    funext y;unfold kernel
    rw [MellinOddGravityNewton.expand (a/2) P J deg f nod,mul_sum,sum_mul,sum_div]
    apply sum_congr rfl;intro k hk
    unfold row BarnesFirst.P;rw [addNatG hp y k,addNatG hp (-y) n]
    have zc:z ((a:ℝ)/2) y=((a/2:ℚ):ℂ)+(y:ℂ)*Complex.I:=by unfold z;push_cast;rfl
    rw [zc];ring
  rw [e];constructor
  · apply integrable_finsetSum;intro k hk;exact (analytic ha n k).const_mul _
  · rw [MellinEvenKKSupport.weighted_integral _ _ _ (fun k _=>analytic ha n k)];unfold mesh
    push_cast;simp only [scalar ha,mul_sum];apply sum_congr rfl;intro k hk;push_cast;ring
def node (a h η τ:ℚ)(J k:ℕ):ℚ:=MellinEvenKKMackQ.value h η τ (-a/2-k) J
theorem mack {a:ℚ}(ha:0<a)(h η τ:ℚ)(J n:ℕ):
    BarnesFirst.B (kernel a (MellinEvenKKMack.mack h η τ J) n)=
      ((base a*(mesh a (node a h η τ J) J n:ℝ):ℝ):ℂ):=by
  apply (quadrature ha _ _ _ (MellinEvenKKMack.degree ..) _ ?_).2
  intro j hj;unfold node;rw [MellinEvenKKMackQ.evaluates];push_cast;rfl
#print axioms mack
end
end AdS4CFT3.MellinOddGravityMackIntegral
