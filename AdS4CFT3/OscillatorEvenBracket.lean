import AdS4CFT3.OscillatorCommutator
/-! The CCR/CAR oscillator map satisfies all three homogeneous
orthosymplectic brackets, not just the real-odd symmetric square. -/
noncomputable section
namespace AdS4CFT3.OscillatorEvenBracket
open OscillatorCommutator OscillatorAction GravitinoClifford AdSSymplectic Orthosymplectic SingletonQuadratures
open Matrix
variable {T ι I J:Type*} [Ring T] [Algebra ℂ T] [Fintype ι] [DecidableEq ι]
variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def tensorAction (A:Matrix I I ℝ) (B:Matrix J J ℝ) : Matrix I J ℝ→ₗ[ℝ]Matrix I J ℝ where
  toFun M:=A*M+M*B.transpose
  map_add' M N:=by rw [Matrix.mul_add,Matrix.add_mul];abel
  map_smul' t M:=by rw [Matrix.mul_smul,Matrix.smul_mul,←smul_add];rfl

private theorem left_single (v:I→J→T) (A:Matrix I I ℝ) (i:I) (j:J) :
    weighted v (A*Matrix.single i j (1:ℝ))=∑ r,(A r i:ℂ) • v r j := by
  rw [weightedC];apply Finset.sum_congr rfl;intro r _
  rw [Finset.sum_eq_single j]
  · simp
  · intro s _ hs;simp [hs]
  · simp

private theorem right_single (v:I→J→T) (B:Matrix J J ℝ) (i:I) (j:J) :
    weighted v (Matrix.single i j (1:ℝ)*B.transpose)=∑ s,(B s j:ℂ) • v i s := by
  rw [weightedC,Finset.sum_eq_single i]
  · simp
  · intro r _ hr;simp [hr]
  · simp

theorem quadratic (e:T) (u:I→T) (g:J→T) (A:Matrix I I ℝ) (B:Matrix J J ℝ)
    (hu:∀ i,rot e (u i)=col u A i) (hg:∀ j,rot e (g j)=col g B j) (Q:Matrix I J ℝ) :
    rot e (weighted (fun i j=>u i*g j) Q)=weighted (fun i j=>u i*g j) (tensorAction A B Q) := by
  let W:=weighted (fun i j=>u i*g j)
  have he:((rot e).restrictScalars ℝ).comp W=W.comp (tensorAction A B):=by
    apply (Matrix.stdBasis ℝ I J).ext;rintro ⟨i,j⟩;simp only [Matrix.stdBasis_eq_single]
    change rot e (weighted (fun i j=>u i*g j) (Matrix.single i j (1:ℝ)))=weighted (fun i j=>u i*g j) (A*Matrix.single i j (1:ℝ)+Matrix.single i j (1:ℝ)*B.transpose)
    rw [weighted_single,one_smul,OscillatorCommutator.deriv,hu,hg,map_add,left_single,right_single]
    simp only [OscillatorCommutator.col,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm]
  exact LinearMap.congr_fun he Q

theorem weighted_scale (v:I→J→T) (t:ℂ) (Q:Matrix I J ℝ) : weighted (fun i j=>t • v i j) Q=t • weighted v Q := by
  rw [weightedC,weightedC];simp only [Finset.smul_sum];apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _;rw [smul_comm]

theorem odd_formula (D:Data ι T) (Q:Odd ι) : odd D Q=h • weighted (fun i a=>D.u i*D.g a) Q := weighted_scale _ _ _

theorem mixed (D:Data ι T) (A:Internal ι) (M:RMat) (Q:Odd ι) (ha:A.transpose= -A) (hm:IsSymplecticLie M) :
    rot (even D (A,M)) (odd D Q)=odd D (M*Q-Q*A) := by
  obtain ⟨hu,hg⟩:=fundamentals D A M ha hm
  rw [odd_formula,odd_formula,map_smul,quadratic _ _ _ _ _ hu hg]
  congr 2;change M*Q+Q*A.transpose=M*Q-Q*A;rw [ha,Matrix.mul_neg,sub_eq_add_neg]

theorem even_even (D:Data ι T) (A B:Internal ι) (M N:RMat) (ha:A.transpose= -A) (hm:IsSymplecticLie M) :
    rot (even D (A,M)) (even D (B,N))=even D (A*B-B*A,M*N-N*M) := by
  obtain ⟨hu,hg⟩:=fundamentals D A M ha hm
  have hΩ:Ω*M.transpose= -(M*Ω):=by
    have hs:=symmetric_Domega M hm;rw [Matrix.transpose_mul,omega_skew,Matrix.neg_mul] at hs;exact neg_eq_iff_eq_neg.mp hs
  have hA:tensorAction A A B=A*B-B*A:=by change A*B+B*A.transpose=_;rw [ha,Matrix.mul_neg,sub_eq_add_neg]
  have hM:tensorAction M M (N*Ω)=(M*N-N*M)*Ω:=by
    change M*(N*Ω)+(N*Ω)*M.transpose=(M*N-N*M)*Ω
    rw [Matrix.mul_assoc N Ω M.transpose,hΩ,Matrix.mul_neg,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,sub_eq_add_neg]
  change rot (even D (A,M)) ((-Complex.I/4) • weighted (fun a b=>D.g a*D.g b) B+
    (1/2:ℂ) • weighted (fun i j=>D.u i*D.u j) (N*Ω))=_
  rw [map_add,map_smul,map_smul,quadratic _ _ _ _ _ hg hg,quadratic _ _ _ _ _ hu hu,hA,hM];rfl

/-- Converting Hermitian physics observables to ordinary
supercommutators requires a square root of i on the odd block. -/
def phase : ℂ:=(1+Complex.I)*h
theorem phase_sq : phase*phase=Complex.I := by
  unfold phase;rw [mul_mul_mul_comm,h2];ring_nf;simp [Complex.I_sq]
def evenRep (D:Data ι T) (A:Internal ι) (M:RMat) : T:=Complex.I • even D (A,M)
def oddRep (D:Data ι T) (Q:Odd ι):T:=phase • odd D Q

private theorem scaled_sub (c d:ℂ) (x y:T) :
    (c • x)*(d • y)-(d • y)*(c • x)=(c*d) • (x*y-y*x):=by
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,smul_sub,mul_comm c d]

theorem even_even_rep (D:Data ι T) (A B:Internal ι) (M N:RMat) (ha:A.transpose= -A) (hm:IsSymplecticLie M) :
    superBracket false false (evenRep D A M) (evenRep D B N)=evenRep D (A*B-B*A) (M*N-N*M) := by
  change (Complex.I • _)*(Complex.I • _)-(Complex.I • _)*(Complex.I • _)=_
  rw [scaled_sub,←smul_smul,←rot_apply,even_even D A B M N ha hm];rfl

theorem even_odd_rep (D:Data ι T) (A:Internal ι) (M:RMat) (Q:Odd ι) (ha:A.transpose= -A) (hm:IsSymplecticLie M) :
    superBracket false true (evenRep D A M) (oddRep D Q)=oddRep D (M*Q-Q*A) := by
  change (Complex.I • _)*(phase • _)-(phase • _)*(Complex.I • _)=_
  rw [scaled_sub,mul_comm Complex.I phase,←smul_smul,←rot_apply,mixed D A M Q ha hm];rfl

theorem odd_odd_rep (D:Data ι T) (Q P:Odd ι) :
    superBracket true true (oddRep D Q) (oddRep D P)=evenRep D (ri Q P) (ad Q P) := by
  change (phase • _)*(phase • _)+(phase • _)*(phase • _)=Complex.I • _
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,phase_sq,←smul_add,
    ←OscillatorBracket.anticommutator]

end AdS4CFT3.OscillatorEvenBracket
#print axioms AdS4CFT3.OscillatorEvenBracket.even_even_rep
#print axioms AdS4CFT3.OscillatorEvenBracket.even_odd_rep
#print axioms AdS4CFT3.OscillatorEvenBracket.odd_odd_rep
