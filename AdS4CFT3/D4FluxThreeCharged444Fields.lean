import AdS4CFT3.D4FluxThreeChargedLens444

/-! # The off-axis 444 Witten vertex uses genuine traceless scalar fields

On the supersymmetric radius-R lens space reconstruct the two charged
(3,1) spin-zero waves as actual trace-free bi-homogeneous polynomials.
Compute the lens restriction rather than pretending a non-extremal
product is trace-free. Insert the three such boundary source legs in the
original polarized 11d action and separate its internal and AdS integrals.
The 3/2 scalar trace/form mixing is not used: all three KK modes have
degree four and positive standard-quantization weight Δ=2. -/
noncomputable section
namespace AdS4CFT3.D4FluxThreeCharged444Fields
open ABJM Gravity MeasureTheory HarmonicNorm MvPolynomial
open scoped ComplexConjugate
open D4FluxThreeChargedLens444 (pos₁ pos₂ target)
def field (i j:Fin 4):MixedPolynomial:=
  MvPolynomial.X (.inl 0)^2 * MvPolynomial.X (.inl i)*MvPolynomial.X (.inr j)
theorem bidegree (i j:Fin 4):field i j∈biSpace 3 1:=by
  have a:=(isWeightedHomogeneous_X ℂ biWeight (.inl (0:Fin 4))).pow 2
  have b:=isWeightedHomogeneous_X ℂ biWeight (.inl i)
  have c:=isWeightedHomogeneous_X ℂ biWeight (.inr j)
  exact (a.mul b).mul c
theorem traceless {i j:Fin 4} (a:j≠0) (b:j≠i):mixedTrace (field i j)=0:=by
  rw [mixedTrace_apply];apply Finset.sum_eq_zero;intro t _
  by_cases h:t=j
  · subst t
    rw [pderiv_comm];simp [field,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply,a,b,Ne.symm a,Ne.symm b]
  · simp [field,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply,h,Ne.symm h]
theorem eigen {i j:Fin 4} (a:j≠0) (b:j≠i):
    flatLaplacian (mixedLift (field i j))=0 ∧
    sphereCasimir (mixedLift (field i j))=40*mixedLift (field i j):=by
  have E:=mixed_sphere_harmonic (a:=3) (b:=1) (p:=field i j) (bidegree i j) (traceless a b)
  have v:(((3+1)*(3+1+6):ℕ):AmbientPolynomial)=40:=by norm_num
  rw [v] at E;exact E
theorem restriction (k:ℕ) [NeZero k] (K:k∣2) (s:SevenSphere):
    mixedEval (fun i=>s.val i) (field 1 2)=pos₁ K (Quotient.mk'' s) ∧
    mixedEval (fun i=>s.val i) (field 2 1)=pos₂ K (Quotient.mk'' s) :=by
  simp [field,mixedEval,Complex.star_def,pos₁,pos₂,mixedMon_mk,overlap,mon,
    D4FluxThreeChargedLens444.X,D4FluxThreeChargedLens444.Y,D4FluxThreeChargedLens444.xbar,
    D4FluxThreeChargedLens444.ybar,Fin.prod_univ_four]
variable {Z:Type*} [MeasurableSpace Z] {k:ℕ} [NeZero k]
open D4FluxChargedQuadrupoleCubic (source leg coupling mixed contact)
open D4FluxThreeChargedLens444 (externalNorm outputNorm strip ope thirdMoment)
def tree (K:k∣2) (P:ℝ) (μ:Measure Z) (volume a b c:Z→ℝ):ℂ:=
  ∫z,((volume z:ℝ):ℂ)*(∫s,mixed (P*coupling)
    (((source P externalNorm*leg*a z:ℝ):ℂ)*pos₁ K s)
    (((source P externalNorm*leg*b z:ℝ):ℂ)*pos₂ K s)
    (((source P outputNorm*leg*c z:ℝ):ℂ)*conj (target K s)) ∂lensProbability k) ∂μ
theorem factor (K:k∣2) (P:ℝ) (μ:Measure Z) (volume a b c:Z→ℝ):
    tree K P μ volume a b c=((strip P*∫z,volume z*a z*b z*c z ∂μ:ℝ):ℂ) := by
  have inner (z:Z):
      (∫s,mixed (P*coupling) (((source P externalNorm*leg*a z:ℝ):ℂ)*pos₁ K s)
        (((source P externalNorm*leg*b z:ℝ):ℂ)*pos₂ K s)
        (((source P outputNorm*leg*c z:ℝ):ℂ)*conj (target K s)) ∂lensProbability k)=
        ((strip P*a z*b z*c z:ℝ):ℂ):=by
    let v:=2*P*coupling*(source P externalNorm*leg)^2*(source P outputNorm*leg)*a z*b z*c z
    have one (s:Lens k):mixed (P*coupling) (((source P externalNorm*leg*a z:ℝ):ℂ)*pos₁ K s)
        (((source P externalNorm*leg*b z:ℝ):ℂ)*pos₂ K s)
        (((source P outputNorm*leg*c z:ℝ):ℂ)*conj (target K s))=
          (v:ℂ)*(pos₁ K s*pos₂ K s*conj (target K s)):=by
      rw [D4FluxChargedQuadrupoleCubic.mixed_eq];dsimp [v];push_cast;ring
    simp_rw [one];rw [integral_const_mul,D4FluxThreeChargedLens444.triangle]
    dsimp [v,strip,thirdMoment];push_cast;ring
  rw [tree];simp_rw [inner]
  have E (z:Z):((volume z:ℝ):ℂ)*((strip P*a z*b z*c z:ℝ):ℂ)=
      (strip P:ℂ)*((volume z*a z*b z*c z:ℝ):ℂ):=by push_cast;ring
  simp_rw [E];rw [integral_const_mul,integral_complex_ofReal,Complex.ofReal_mul]
theorem separated (K:k∣2) (P:ℝ) (μ:Measure Z) (volume a b c:Z→ℝ) (position:ℝ)
    (D:(∫z,volume z*a z*b z*c z ∂μ)=contact*position):
    tree K P μ volume a b c=((ope P*position:ℝ):ℂ):=by rw [factor,D,ope];push_cast;ring
end AdS4CFT3.D4FluxThreeCharged444Fields
#print axioms AdS4CFT3.D4FluxThreeCharged444Fields.eigen
#print axioms AdS4CFT3.D4FluxThreeCharged444Fields.separated
