import AdS4CFT3.MellinEvenKKOrthogonal
/-! # Actual all-charge continuous Hahn spin projection on a four-Gamma contour

The integration line v=iy is inside the common strip for every p. We
identify its integrand with a genuine Barnes-first-lemma integral, prove
absolute integrability, and only then use finite differences to annihilate
all polynomials below the exchanged conformal spin. -/
namespace AdS4CFT3.MellinEvenKKBarnes
open Real MeasureTheory Finset BarnesProfile BarnesAsym BarnesFirst MellinMackMoments
open MellinQuadrature MellinProjection MellinEvenKKOrthogonal
noncomputable section
def d (b:ℕ):ℝ:=((b:ℝ)+1)/2
def v (r:ℝ):ℂ:=(r:ℂ)*Complex.I
def K (b:ℕ)(r:ℝ):=P (d b) (d b) (d b) (d b) r
def basis (b n j:ℕ)(r:ℝ):=K b r*rise (z (d b) r) n*binomC (v r-(d b:ℂ)) j
theorem neg_binom (x:ℂ)(j:ℕ):binomC (-x) j=(-1)^j*rise x j/(j.factorial:ℂ):=by
  induction j with
  | zero=>simp [binomC,rise]
  | succ j ih=>
    rw [binomC,ih,rise,Nat.factorial_succ,pow_succ];push_cast
    field_simp <;>ring
theorem shift (b n j:ℕ)(r:ℝ):basis b n j r=
    ((-1:ℂ)^j/(j.factorial:ℂ))*P (d b+n) (d b) (d b+j) (d b) r:=by
  have pos:0<d b:=by unfold d;positivity
  rw [basis,show v r-(d b:ℂ)= -z (d b) (-r) by unfold v z;push_cast;ring,neg_binom,K,P,P,
    addNatG pos r n,addNatG pos (-r) j];ring
theorem parameters (b n j:ℕ):val (d b+n) (d b) (d b+j) (d b)=(MellinEvenKKOrthogonal.moment b n j:ℝ):=by
  unfold BarnesFirst.val
  have f (h:ℕ):Gamma ((h:ℝ)+1)=(F h:ℝ):=by rw [Gamma_nat_eq_factorial];simp [F]
  rw [show d b+n+d b+(d b+j)+d b=((2*b+n+j+1:ℕ):ℝ)+1 by unfold d;push_cast;ring,
    show d b+n+(d b+j)=((b+n+j:ℕ):ℝ)+1 by unfold d;push_cast;ring,
    show d b+d b=(b:ℝ)+1 by unfold d;ring,show d b+n+d b=((b+n:ℕ):ℝ)+1 by unfold d;push_cast;ring,
    show d b+(d b+j)=((b+j:ℕ):ℝ)+1 by unfold d;push_cast;ring]
  simp only [f,MellinEvenKKOrthogonal.moment];push_cast;ring
theorem contour (b n j:ℕ):Integrable (basis b n j) ∧ B (basis b n j)=
    ((-1:ℚ)^j/F j*MellinEvenKKOrthogonal.moment b n j:ℚ):=by
  have h:0<d b:=by unfold d;positivity
  have h₁:0<d b+n:=by positivity
  have h₂:0<d b+j:=by positivity
  have E:basis b n j=fun r=>((-1:ℂ)^j/(j.factorial:ℂ))*P (d b+n) (d b) (d b+j) (d b) r:=funext (shift b n j)
  rw [E];constructor
  · exact (BarnesFirst.integrable h₁ h h₂ h).const_mul _
  · have L (a:ℂ)(f:ℝ→ℂ):B (fun r=>a*f r)=a*B f:=by unfold B;rw [integral_const_mul];ring
    rw [L,BarnesFirst.barnes h₁ h h₂ h,parameters]
    unfold F;push_cast;ring
def proj (b m:ℕ)(A:ℕ→ℝ→ℂ):ℂ:=∑i∈range (m+1),(anti (b+m) (m-i):ℂ)*B (A i)
theorem measured (b m n:ℕ):proj b m (basis b n)=(MellinEvenKKOrthogonal.projected b m n:ℂ):=by
  simp only [proj,MellinEvenKKOrthogonal.projected,(contour ..).2,Rat.cast_sum,Rat.cast_mul]
  apply sum_congr rfl;intro i _;push_cast;ring
theorem orthogonal (b m n:ℕ)(h:n<m):proj b m (basis b n)=0:=by rw [measured,MellinEvenKKOrthogonal.orthogonal b m n h];simp
#print axioms contour
#print axioms orthogonal
end
end AdS4CFT3.MellinEvenKKBarnes
