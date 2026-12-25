import AdS4CFT3.RadialNormDictionary
import AdS4CFT3.SphereHilbertCasimir

/-! # Angular calibration in the true round-sphere Hilbert space
The identity for the sum of Cartesian gradients follows from the round
measure, skewness of the actual rotations, and the solid harmonic
Casimir eigenvalue. No normalization of individual angular states is assumed. -/
namespace AdS4CFT3.AngularNormDictionary
open CartesianHarmonics BoundaryFischer BallGenerators BallEquation BallPBW TraceShapovalov RadialNormDictionary
open JacobiNorm BallJacobi SphereHilbertCasimir UniformRotation EuclideanRotations MvPolynomial MeasureTheory
open scoped BigOperators InnerProductSpace
noncomputable section

private theorem pa (p q r : CPoly) : pair (p+q) r=pair p r+pair q r := by simp [pair,inner_add_left]
private theorem ap (p q r : CPoly) : pair p (q+r)=pair p q+pair p r := by simp [pair,inner_add_right]
private theorem ps (p q r : CPoly) : pair (p-q) r=pair p r-pair q r := by simp [pair,inner_sub_left]
private theorem sp (p q r : CPoly) : pair p (q-r)=pair p q-pair p r := by simp [pair,inner_sub_right]
private theorem np (p q : CPoly) : pair p (-q)= -pair p q := by simp [pair]
theorem pc (a : ℂ) (p q : CPoly) : pair (C a*p) q=star a*pair p q := by
  simp only [C_mul',pair,map_smul,inner_smul_left];rfl
theorem cp (a : ℂ) (p q : CPoly) : pair p (C a*q)=a*pair p q := by
  simp only [C_mul',pair,map_smul,inner_smul_right]

theorem pair_radius (p q : CPoly) : pair p (radius*q)=pair p q := by
  have hr : realPoly radius=1 := by
    ext x
    have h := EuclideanSpace.real_norm_sq_eq x.val
    rw [mem_sphere_zero_iff_norm.mp x.property,one_pow] at h
    have hc := congrArg Complex.ofReal h.symm
    simpa [radius,realPoly,xCoord,Fin.sum_univ_three] using hc
  change cPair _ (realPoly p) (realPoly (radius*q))=cPair _ (realPoly p) (realPoly q)
  rw [map_mul,hr,one_mul]

theorem pair_coord (i : Fin 3) (p q : CPoly) : pair (X i*p) q=pair p (X i*q) := by
  change cPair _ (realPoly (X i*p)) (realPoly q)=cPair _ (realPoly p) (realPoly (X i*q))
  rw [cPair_integral,cPair_integral]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall;intro x
  simp only [realPoly,map_mul,aeval_X,ContinuousMap.mul_apply,RCLike.inner_apply,map_mul]
  change _*(star ((x.val i:ℝ):ℂ)*_)=((x.val i:ℝ):ℂ)*_*_
  rw [Complex.star_def,Complex.conj_ofReal];ring

private theorem swap (i j : Fin 3) (p : CPoly) : X i*(X j*p)=X j*(X i*p) := by ring

theorem gradient_split (p q : CPoly) :
    (∑ i : Fin 3,pair (pderiv i p) (pderiv i q))=
      pair (E p) (E q)+(1/2:ℂ)*∑ i : Fin 3,∑ j : Fin 3,pair (J i j p) (J i j q) := by
  calc
    _=∑ i : Fin 3,pair (pderiv i p) (radius*pderiv i q) := by simp only [pair_radius]
    _=_ := by
      simp only [E,J,AngularCasimir.planeRotation,Fin.sum_univ_three,radius,add_mul,pow_two,mul_assoc,
        pa,ap,ps,sp,pair_coord,swap]
      ring

theorem angular_energy (p q : CPoly) :
    (1/2:ℂ)*(∑ i : Fin 3,∑ j : Fin 3,pair (J i j p) (J i j q))=pair p (AngularCasimir.sphereCasimir q) := by
  have h (i j : Fin 3) : pair p (J i j (J i j q))= -pair (J i j p) (J i j q) := by
    linear_combination skew_rotation i j p (J i j q)
  simp only [AngularCasimir.sphereCasimir,np,cp,Fin.sum_univ_three,ap,J] at h ⊢
  simp only [h]
  ring

theorem angular_eigen {d : ℕ} {q : CPoly} (hq : q.IsHomogeneous d) (hz : lap q=0) :
    AngularCasimir.sphereCasimir q=C ((d:ℂ)*(d+1))*q := by
  rw [casimir_identity,E_hom hq,E_C_mul,E_hom hq,hz,mul_zero,sub_zero]
  simp only [map_mul,map_add,map_one];ring

/-- Angular gradient identity in actual round L², valid for off-diagonal
polarizations as well as norms. -/
theorem gradient_pair {d : ℕ} {p q : CPoly} (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d) (hz : lap q=0) :
    (∑ i : Fin 3,pair (pderiv i p) (pderiv i q))=(d:ℂ)*(2*d+1)*pair p q := by
  rw [gradient_split,angular_energy,angular_eigen hq hz,E_hom hp,E_hom hq,pc,cp,cp]
  simp;ring

theorem bd_gradient {Δ : ℝ} {B : Form} (hB : Adjoint Δ B) {d : ℕ} {p q : CPoly}
    (hp : p.IsHomogeneous (d+1)) (hq : q.IsHomogeneous (d+1)) (hz : lap q=0) :
    ((d:ℂ)+1)*B p q=(2*((Δ:ℂ)+d))*∑ i : Fin 3,B (pderiv i p) (pderiv i q) := by
  have h1 : B (E p) q=(((d:ℂ)+1)*B p q) := by
    rw [E_hom hp,C_mul',map_smulₛₗ]
    simp
  rw [←h1]
  unfold E Adjoint at *
  simp only [map_sum,LinearMap.sum_apply,hB,K_hom_eq (Δ:ℂ) _ hq,hz,mul_zero,sub_zero,C_mul',
    map_smul,smul_eq_mul,Finset.mul_sum]

def spinFactor (Δ : ℝ) (l : ℕ) := (4:ℝ)^l*rising (3/2) l*rising Δ l

theorem spin_succ (Δ : ℝ) (l : ℕ) : spinFactor Δ (l+1)=
    2*(2*((l:ℝ)+1)+1)*(Δ+l)*spinFactor Δ l := by
  unfold spinFactor;rw [pow_succ,rising_succ_right,rising_succ_right];ring

private theorem form_c (B : Form) (a b : ℂ) (p q : CPoly) :
    B (C a*p) (C b*q)=star a*b*B p q := by
  rw [C_mul',C_mul',map_smulₛₗ];simp [mul_assoc,mul_left_comm]

/-- Every spin is calibrated against the *same* vacuum. This compares
the true area-measure scalar product against conformal radial conjugation. -/
theorem spin_match {Δ : ℝ} {B : Form} (hB : Adjoint Δ B) (l : ℕ) (p q : CPoly)
    (hp : p.IsHomogeneous l) (hq : q.IsHomogeneous l) (hzp : lap p=0) (hzq : lap q=0) :
    pair (1:CPoly) 1*B p q=(spinFactor Δ l:ℂ)*pair p q*B 1 1 := by
  induction l generalizing p q with
  | zero =>
    have he (f : CPoly) (hf : f.IsHomogeneous 0) : f=C (f.coeff 0)*1 := by
      simpa using (homogeneousComponent_eq_self hf).symm
    rw [he p hp,he q hq,form_c,pc,cp]
    simp [spinFactor,rising];ring
  | succ l ih =>
    have h (i : Fin 3) : pair (1:CPoly) 1*B (pderiv i p) (pderiv i q)=
        (spinFactor Δ l:ℂ)*pair (pderiv i p) (pderiv i q)*B 1 1 := by
      apply ih
      · simpa using (hp.pderiv (i:=i))
      · simpa using (hq.pderiv (i:=i))
      · rw [lap_D,hzp,map_zero]
      · rw [lap_D,hzq,map_zero]
    have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => h i)
    rw [←Finset.mul_sum,←Finset.sum_mul,←Finset.mul_sum,gradient_pair hp hq hzq] at hs
    have he := bd_gradient hB hp hq hzq
    have hn : (l:ℂ)+1≠0 := by exact_mod_cast (show l+1≠0 by omega)
    apply mul_left_cancel₀ hn
    rw [spin_succ];push_cast at hs ⊢
    linear_combination (pair (1:CPoly) 1)*he + (2*((Δ:ℂ)+l))*hs


theorem kg_spin {Δ : ℝ} (hΔ : 1/2<Δ) (l : ℕ) : kg Δ l 0=spinFactor Δ l*kg Δ 0 0 := by
  have hd : 0<Δ := by linarith
  rw [kg_gamma hΔ,kg_gamma hΔ,spinFactor,rising_gamma (by norm_num : (0:ℝ)<3/2),rising_gamma hd]
  simp only [freq,Nat.zero_mul,Nat.mul_zero,Nat.zero_add,Nat.factorial_zero,Nat.cast_zero,
    Nat.cast_one,add_zero,zero_add,pow_zero,mul_one,one_mul,α]
  rw [show (3/2:ℝ)+l=l+3/2 by ring]
  field_simp [(Real.Gamma_pos_of_pos hd).ne',(Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<3/2)).ne'] <;> ring

/-- Arbitrary angular polarizations in every (n,ℓ) shell have a single
universal vacuum calibration, no independent spin-dependent constants. -/
theorem mode_pair {Δ : ℝ} (hΔ : 1/2<Δ) {B : Form} (hB : Adjoint Δ B) (l n : ℕ) (p q : CPoly)
    (hp : p.IsHomogeneous l) (hq : q.IsHomogeneous l) (hzp : lap p=0) (hzq : lap q=0) :
    ((kg Δ 0 0:ℂ)*pair (1:CPoly) 1)*B (radius^n*p) (radius^n*q)=
        ((kg Δ l n:ℂ)*pair p q)*B 1 1 := by
  rw [adjoint_trace_pow hB,trace_power Δ l n q hq hzq,C_mul',map_smul,kg_relative hΔ l n,kg_spin hΔ l]
  simp only [Complex.ofReal_mul,smul_eq_mul]
  linear_combination (kg Δ 0 0:ℂ)*(factor Δ l n:ℂ)*spin_match hB l p q hp hq hzp hzq

#print axioms mode_pair

#print axioms spin_match
end
end AdS4CFT3.AngularNormDictionary

