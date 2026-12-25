import AdS4CFT3.D4FluxNeutralHolomorphicProjection

/-! # Unit-normalized k=q=2 ABJM angular overlaps

Use z₁² and z₁z₂ in the charged degree-two multiplet on RP⁷. A
diagonal traceless harmonic is D=4|z₁|²−1; its angular norm square
is 3/5. The off-diagonal harmonic O=bar z₁ z₂+bar z₂ z₁ is left
*unnormalized*. The resulting integrals are respectively √15/3
(unit D) and √2/6 (original O), not effective cubic KK couplings. -/
noncomputable section
namespace AdS4CFT3.D4FluxLensNeutralPolarizationTwo
open Gravity ABJM MeasureTheory
open scoped ComplexConjugate
open HarmonicNorm (Row weight moment normFactor normalizedMon lensMon lensProbability)
open D4FluxNeutralLensSource (source meson realized traceless_amplitude representative)
open D4FluxNeutralLensDifferential (response transfer basisPoly exponent generator generator_coeff move_iff)
def aa:Row:=![2,0,0,0]
def ab:Row:=![1,1,0,0]
theorem degree_aa:weight aa=2:=by decide
theorem degree_ab:weight ab=2:=by decide
def D:ColorMatrix 4:=Matrix.diagonal ![3,-1,-1,-1]
def O:ColorMatrix 4:=fun i j=>if (i=0∧j=1)∨(i=1∧j=0) then 1 else 0
theorem trace_d:Matrix.trace D=0:=by norm_num [D,Matrix.trace,Matrix.diag,Fin.sum_univ_four]
theorem trace_o:Matrix.trace O=0:=by
  have z (i:Fin 4):O i i=0:=by fin_cases i <;>norm_num [O]
  simp [Matrix.trace,Matrix.diag,z]
theorem bank (i j:Fin 4):Matrix.diagonal ![(3:ℂ),-1,-1,-1] i j=if i=j then ![(3:ℂ),-1,-1,-1] i else 0:=by rfl
theorem scalar_diagonal {k:ℕ} [NeZero k] (x:SevenSphere):
    source k D (Quotient.mk'' x)=4*(conj (x.val 0)*x.val 0)-1 := by
  have one:(∑i:Fin 4,conj (x.val i)*x.val i)=1:=by
    have h:=EuclideanSpace.norm_sq_eq x.val;rw [mem_sphere_zero_iff_norm.mp x.property,one_pow] at h
    have he (z:ℂ):conj z*z=((‖z‖^2:ℝ):ℂ):=by rw [Complex.sq_norm,mul_comm];exact Complex.mul_conj z
    simp only [he,←Complex.ofReal_sum,h.symm,Complex.ofReal_one]
  rw [representative]
  simp only [Fin.sum_univ_four] at one
  norm_num [D,bank,Fin.sum_univ_four];linear_combination -one
theorem scalar_off {k:ℕ} [NeZero k] (x:SevenSphere):
    source k O (Quotient.mk'' x)=conj (x.val 0)*x.val 1+conj (x.val 1)*x.val 0 := by
  rw [representative];norm_num [O,Fin.sum_univ_four]
theorem diagonal_gram (k:ℕ) [NeZero k]:
    (∫x,source k D x*conj (source k D x) ∂lensProbability k)=(3:ℂ)/5 := by
  rw [realized k D trace_d,HarmonicNorm.traceless_meson_angular_inner _ _ D.transpose D.transpose rfl rfl]
  have c:conj (3:ℂ)=3:=by exact_mod_cast (map_natCast (starRingEnd ℂ) 3)
  norm_num [c,D,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply,Matrix.conjTranspose_apply,bank,Fin.sum_univ_four]
theorem diag_scale (a:Row) (i:Fin 4):response a a i i=(a i:ℂ):=by
  by_cases h:0<a i
  · rw [response,if_pos ((move_iff h).mp rfl)]
  · have z:a i=0:=by omega
    simp [response,z]
theorem d_generator:(generator D (basisPoly aa)).coeff (exponent aa)=6 := by
  rw [generator_coeff]
  norm_num [D,bank,Fin.sum_univ_four,diag_scale,aa]
theorem o_generator:(generator O (basisPoly ab)).coeff (exponent aa)=1 := by
  have a:transfer ab 0 1≠aa:=by decide
  have b:transfer ab 1 0=aa:=by decide
  rw [generator_coeff]
  norm_num [O,Fin.sum_univ_four,response,a,b]
  rfl
theorem weight_aa:moment aa=1/10:=by
  rw [moment,degree_aa];norm_num [HarmonicNorm.multiFact,aa,Fin.prod_univ_four,Nat.factorial]
theorem weight_ab:moment ab=1/20:=by
  rw [moment,degree_ab];norm_num [HarmonicNorm.multiFact,ab,Fin.prod_univ_four,Nat.factorial]
theorem perm_aa:2∣weight aa:=by rw [degree_aa]
theorem perm_ab:2∣weight ab:=by rw [degree_ab]
theorem diagonal_bare:
    (∫x,source 2 D x*lensMon aa perm_aa x*conj (lensMon aa perm_aa x) ∂lensProbability 2)=(1:ℂ)/10 := by
  rw [traceless_amplitude D trace_d,d_generator,weight_aa,degree_aa];norm_num
theorem off_bare:
    (∫x,source 2 O x*lensMon ab perm_ab x*conj (lensMon aa perm_aa x) ∂lensProbability 2)=(1:ℂ)/60 := by
  rw [traceless_amplitude O trace_o,o_generator,weight_aa,degree_aa];norm_num
theorem normalize {k:ℕ} [NeZero k] (F:Lens k→ℂ) (a b:Row) (A:k∣weight a) (B:k∣weight b):
    (∫x,F x*normalizedMon a A x*conj (normalizedMon b B x) ∂lensProbability k)=
    ((normFactor a*normFactor b:ℝ):ℂ)*(∫x,F x*lensMon a A x*conj (lensMon b B x) ∂lensProbability k) := by
  have e (x:Lens k):F x*normalizedMon a A x*conj (normalizedMon b B x)=
      ((normFactor a*normFactor b:ℝ):ℂ)*(F x*lensMon a A x*conj (lensMon b B x)):=by
    simp only [normalizedMon,Complex.ofReal_mul,map_mul,Complex.conj_ofReal];ring
  simp_rw [e];rw [integral_const_mul]
theorem scale_aa:normFactor aa=Real.sqrt 10:=by
  have h:=HarmonicNorm.normFactor_sq aa;rw [weight_aa] at h
  apply (sq_eq_sq₀ (by unfold normFactor;positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by norm_num)];nlinarith
theorem scale_ab:normFactor ab=Real.sqrt 20:=by
  have h:=HarmonicNorm.normFactor_sq ab;rw [weight_ab] at h
  apply (sq_eq_sq₀ (by unfold normFactor;positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by norm_num)];nlinarith
def unitD (k:ℕ) [NeZero k] (x:Lens k):ℂ:=((Real.sqrt 15/3:ℝ):ℂ)*source k D x
theorem unit_gram (k:ℕ) [NeZero k]:
    (∫x,unitD k x*conj (unitD k x) ∂lensProbability k)=1 := by
  have E (x:Lens k):unitD k x*conj (unitD k x)=(((Real.sqrt 15/3)^2:ℝ):ℂ)*(source k D x*conj (source k D x)):=by
    simp only [unitD,map_mul,Complex.conj_ofReal,Complex.ofReal_pow];ring
  simp_rw [E];rw [integral_const_mul,diagonal_gram,div_pow,Real.sq_sqrt (by norm_num)];norm_num
theorem diagonal_fixture:
    (∫x,unitD 2 x*normalizedMon aa perm_aa x*conj (normalizedMon aa perm_aa x) ∂lensProbability 2)=
      ((Real.sqrt 15/3:ℝ):ℂ) := by
  have E (x:Lens 2):unitD 2 x*lensMon aa perm_aa x*conj (lensMon aa perm_aa x)=
      ((Real.sqrt 15/3:ℝ):ℂ)*(source 2 D x*lensMon aa perm_aa x*conj (lensMon aa perm_aa x)):=by unfold unitD;ring
  rw [normalize];simp_rw [E];rw [integral_const_mul,diagonal_bare,scale_aa,←sq,Real.sq_sqrt (by norm_num)]
  push_cast;ring
theorem off_fixture:
    (∫x,source 2 O x*normalizedMon ab perm_ab x*conj (normalizedMon aa perm_aa x) ∂lensProbability 2)=
      ((Real.sqrt 2/6:ℝ):ℂ) := by
  have E:Real.sqrt 20*Real.sqrt 10=10*Real.sqrt 2:=by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)];norm_num
  rw [normalize,off_bare,scale_ab,scale_aa,E];push_cast;ring
end AdS4CFT3.D4FluxLensNeutralPolarizationTwo
#print axioms AdS4CFT3.D4FluxLensNeutralPolarizationTwo.unit_gram
#print axioms AdS4CFT3.D4FluxLensNeutralPolarizationTwo.diagonal_fixture
#print axioms AdS4CFT3.D4FluxLensNeutralPolarizationTwo.off_fixture
