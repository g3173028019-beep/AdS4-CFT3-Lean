import AdS4CFT3.ScalarRobinGaussianLaw

/-! Positive reflected characteristic functions are now derived from the
actual Gaussian probability law, for arbitrary finite linear combinations
of the sampled observables, not merely from symbolic exponential factors. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real ComplexConjugate MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped Topology ComplexOrder ENNReal BigOperators
noncomputable section

variable {ι J P:Type*}[Fintype ι][Fintype J][MeasurableSpace P]

def mirrorTime (τ:ι→ℝ):ι⊕ι→ℝ:=Sum.elim (fun i=> -τ i) τ
def mirrorPacket (a:ι→P→ℝ):ι⊕ι→P→ℝ:=Sum.elim a a
def mirrorTest (u v:ι→ℝ):EuclideanSpace ℝ (ι⊕ι):=WithLp.toLp 2 (Sum.elim (-u) v)
def mixedCross (ν:Measure P)(s f c ε:ℝ)(q:P→ℝ)(τ:ι→ℝ)(a:ι→P→ℝ):Matrix ι ι ℝ:=
  Matrix.of fun i j=>∫p,a i p*a j p*timeKernel s f c (q p) (ε+(τ i+τ j)) ∂ν

private theorem cross_symmetric (ν:Measure P)(s f c ε:ℝ)(q:P→ℝ)(τ:ι→ℝ)(a:ι→P→ℝ):
    (mixedCross ν s f c ε q τ a).IsSymm := by
  ext i j;change (∫p,a j p*a i p*timeKernel s f c (q p) (ε+(τ j+τ i)) ∂ν)=_
  apply integral_congr_ae;filter_upwards with p
  change a j p*a i p*timeKernel s f c (q p) (ε+(τ j+τ i))=a i p*a j p*timeKernel s f c (q p) (ε+(τ i+τ j))
  rw[mul_comm (a j p),add_comm (τ j)]

private theorem mirror_covariance (ν:Measure P)(s f c ε:ℝ)(q:P→ℝ)(τ:ι→ℝ)(hτ:∀i,0<τ i)(a:ι→P→ℝ):
    regulatedCov ν s f c ε q (mirrorTime τ) (mirrorPacket a)=
      Matrix.fromBlocks (regulatedCov ν s f c ε q τ a) (mixedCross ν s f c ε q τ a)
        (mixedCross ν s f c ε q τ a) (regulatedCov ν s f c ε q τ a) := by
  ext i j;cases i with
  | inl i =>
    cases j with
    | inl j =>
      change (∫p,a i p*a j p*timeKernel s f c (q p) (ε+|-τ i- -τ j|) ∂ν)=_
      rw[neg_sub_neg,abs_sub_comm];rfl
    | inr j =>
      change (∫p,a i p*a j p*timeKernel s f c (q p) (ε+|-τ i-τ j|) ∂ν)=_
      rw[show -τ i-τ j= -(τ i+τ j) by ring,abs_neg,abs_of_pos (add_pos (hτ i) (hτ j))];rfl
  | inr i =>
    cases j with
    | inl j =>
      change (∫p,a i p*a j p*timeKernel s f c (q p) (ε+|τ i- -τ j|) ∂ν)=_
      rw[sub_neg_eq_add,abs_of_pos (add_pos (hτ i) (hτ j))];rfl
    | inr j =>rfl

private theorem quad_mirror (S H:Matrix ι ι ℝ)(hH:H.IsSymm)(u v:ι→ℝ):
    mirrorTest u v ⬝ᵥ Matrix.fromBlocks S H H S *ᵥ mirrorTest u v =
      (u ⬝ᵥ S*ᵥ u)+(v ⬝ᵥ S*ᵥ v)-2*(u⬝ᵥ H*ᵥ v) := by
  change Sum.elim (-u) v ⬝ᵥ Matrix.fromBlocks S H H S *ᵥ Sum.elim (-u) v=_
  rw[Matrix.fromBlocks_mulVec,sumElim_dotProduct_sumElim]
  change (-u ⬝ᵥ (S*ᵥ (-u)+H*ᵥv))+(v⬝ᵥ(H*ᵥ(-u)+S*ᵥv))=_
  rw[Matrix.mulVec_neg,Matrix.mulVec_neg,neg_dotProduct,dotProduct_add,dotProduct_add,dotProduct_neg,dotProduct_neg,hH.dotProduct_mulVec_comm (x:=v) (y:=u)];ring

private theorem mixedCross_complex (ν:Measure P)(s f c ε:ℝ)(q:P→ℝ)(τ:ι→ℝ)(a:ι→P→ℝ):
    Matrix.of (fun i j=>(mixedCross ν s f c ε q τ a i j:ℂ))=
      spatialPacketOS ν s f c q (fun i=>ε/2+τ i) (fun i p=>(a i p:ℂ)) := by
  ext i j;change ((∫p,a i p*a j p*timeKernel s f c (q p) (ε+(τ i+τ j)) ∂ν:ℝ):ℂ)=_
  rw[←integral_complex_ofReal];apply integral_congr_ae;filter_upwards with p
  change ((a i p*a j p*timeKernel s f c (q p) (ε+(τ i+τ j)):ℝ):ℂ)=conj (a i p:ℂ)*(a j p:ℂ)*(timeKernel s f c (q p) ((ε/2+τ i)+(ε/2+τ j)):ℂ)
  rw[show (ε/2+τ i)+(ε/2+τ j)=ε+(τ i+τ j) by ring,Complex.conj_ofReal];push_cast;rfl

private theorem linearSource_psd {H:Matrix ι ι ℝ}(hH:Matrix.PosSemidef (Matrix.of fun i j=>(H i j:ℂ)))(A:J→ι→ℝ):
    Matrix.PosSemidef (Matrix.of fun i j=>((A i⬝ᵥ H*ᵥ A j:ℝ):ℂ)) := by
  let V:Matrix ι J ℂ:=Matrix.of fun i j=>(A j i:ℂ)
  have HH:=hH.conjTranspose_mul_mul_same V
  have e:Matrix.of (fun i j=>((A i⬝ᵥ H*ᵥ A j:ℝ):ℂ))=Vᴴ*(Matrix.of fun i j=>(H i j:ℂ))*V:=by
    ext i j
    simp only[V,Matrix.of_apply,Matrix.conjTranspose_apply,Matrix.mul_apply,Matrix.mulVec,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,Complex.star_def,Complex.conj_ofReal,Finset.mul_sum,Finset.sum_mul]
    rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro x _;apply Finset.sum_congr rfl;intro y _;ring
  rw[e];exact HH

/-- Reflection positivity of the characteristic expectation under the
constructed positive probability law. Each row of A may combine arbitrary
positive-time Cauchy samples and their distinct real L² spatial packets.
Both diagonal self contractions, both cross terms, and the Gaussian half
are obtained by evaluating the actual finite-dimensional characteristic. -/
theorem finiteLaw_reflection_positivity [DecidableEq ι]{ν:Measure P}{s f c ε:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(he:0<ε)
    {q:P→ℝ}(hq:Measurable q)(hn:∀p,0≤q p)(τ:ι→ℝ)(hτ:∀i,0<τ i)(a:ι→P→ℝ)(ha:∀i,MemLp (a i) 2 ν)(A:J→ι→ℝ):
    Matrix.PosSemidef (Matrix.of (fun i j=>charFun (packetGaussian ν s f c ε q (mirrorTime τ) (mirrorPacket a)) (mirrorTest (A i) (A j)))) := by
  let S:=regulatedCov ν s f c ε q τ a;let H:=mixedCross ν s f c ε q τ a
  have hH:Matrix.PosSemidef (Matrix.of fun i j=>(H i j:ℂ)):=by
    rw[mixedCross_complex]
    exact spatialPacketOS_psd hs ht hf hc hq hn _ (fun i=>by linarith [hτ i]) _ (fun i=>(ha i).ofReal)
  let d:=fun i:J=>(exp (-(A i⬝ᵥ S*ᵥ A i)/2):ℂ)
  let K:Matrix J J ℂ:=Matrix.of fun i j=>((A i⬝ᵥ H*ᵥ A j:ℝ):ℂ)
  have HP:=wickGaussian_psd (linearSource_psd hH A) d
  have hmir:∀b:ι⊕ι,MemLp (mirrorPacket a b) 2 ν:=by intro b;cases b with | inl i=>exact ha i | inr i=>exact ha i
  have ee:Matrix.of (fun i j=>charFun (packetGaussian ν s f c ε q (mirrorTime τ) (mirrorPacket a)) (mirrorTest (A i) (A j)))=
      Matrix.of (fun i j=>conj (d i)*Complex.exp (K i j)*d j):=by
    ext i j;rw[Matrix.of_apply,Matrix.of_apply,packetGaussian_char hs ht hf hc he hq hn (mirrorTime τ) (mirrorPacket a) hmir,mirror_covariance ν s f c ε q τ hτ a]
    rw[quad_mirror S H (cross_symmetric ν s f c ε q τ a)]
    change Complex.exp (-(((A i⬝ᵥ S*ᵥ A i)+(A j⬝ᵥ S*ᵥ A j)-2*(A i⬝ᵥ H*ᵥ A j):ℝ):ℂ)/2)=
      conj (exp (-(A i⬝ᵥ S*ᵥ A i)/2):ℂ)*Complex.exp ((A i⬝ᵥ H*ᵥ A j:ℝ):ℂ)*(exp (-(A j⬝ᵥ S*ᵥ A j)/2):ℂ)
    rw[Complex.conj_ofReal,Complex.ofReal_exp,Complex.ofReal_exp,←Complex.exp_add,←Complex.exp_add];congr 1;push_cast;ring
  rw[ee];exact HP

#print axioms finiteLaw_reflection_positivity
end
end AdS4CFT3.Scalar.RobinSpectral
