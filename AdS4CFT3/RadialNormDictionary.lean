import AdS4CFT3.TraceShapovalov

/-! # Exact radial Klein–Gordon / CFT Shapovalov normalization
At fixed harmonic seed, all relative radial descendant norms agree, not
merely multiplicities and frequencies. The bulk integral is computed
independently from the boundary conformal adjoint algebra. -/
namespace AdS4CFT3.RadialNormDictionary
open BallEquation MvPolynomial CartesianHarmonics BoundaryFischer BallGenerators BallPBW BallRank BallJacobi JacobiNorm TraceShapovalov GlobalSpectrum
open scoped BigOperators
noncomputable section

def amp (Δ : ℝ) (l n : ℕ) : ℝ := (2:ℝ)^(freq l n)*rising Δ (freq l n)/a Δ l n n

theorem topFactor_eq (Δ : ℝ) (k : ℕ) : topFactor (Δ:ℂ) k=(((2:ℝ)^k*rising Δ k:ℝ):ℂ) := by
  induction k with
  | zero => simp [topFactor,rising]
  | succ k ih => rw [topFactor,ih,rising_succ_right,pow_succ];push_cast;ring

theorem amp_cast (Δ : ℝ) (l n : ℕ) : (amp Δ l n:ℂ)=topFactor (Δ:ℂ) (freq l n)/(a Δ l n n:ℂ) := by
  rw [topFactor_eq,amp,Complex.ofReal_div]

/-- The radial contribution to the KG product of a positive-frequency
PBW mode: factor 2ω multiplies the *actual* tan²ρ density changed to x.
No convention for the angular norm or unit vacuum has been chosen. -/
def kg (Δ : ℝ) (l n : ℕ) : ℝ := 2*(Δ+freq l n)*
  (∫ x in (0:ℝ)..1,(amp Δ l n)^2*normWeight Δ l (hyperPoly Δ l n) x)

theorem kg_integral (Δ : ℝ) (l n : ℕ) :
    kg Δ l n=(Δ+freq l n)*(amp Δ l n)^2*JNorm Δ l n := by
  unfold kg
  have hf : normWeight Δ l (hyperPoly Δ l n)=fun x=>(1/2:ℝ)*
      (RadialOrthogonality.weight Δ l x*((hyperPoly Δ l n).eval x)^2) := by
    funext x;unfold normWeight RadialOrthogonality.weight;ring
  rw [intervalIntegral.integral_const_mul,hf,intervalIntegral.integral_const_mul]
  unfold JNorm;ring

theorem neg_one_sq (n : ℕ) : ((-1:ℝ)^n)^2=1 := by
  rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num

/-- Absolute bulk radial factor, including geometrically fixed normalization. -/
theorem kg_gamma {Δ : ℝ} (hΔ : 1/2<Δ) (l n : ℕ) :
    kg Δ l n=(4:ℝ)^(freq l n)*n.factorial*Real.Gamma (β Δ+n)*Real.Gamma (Δ+l+n)*
      Real.Gamma (α l+n)/(Real.Gamma Δ)^2 := by
  have hd : 0<Δ := by linarith
  have ha : 0<α l := by unfold α;positivity
  have haz : 0<α l+n := by positivity
  have hl : 0<Δ+l+n := by positivity
  have he : 0<Δ+freq l n := by positivity
  have hs : Δ+l+n+n=Δ+freq l n := by unfold freq;push_cast;ring
  have h4 : (4:ℝ)^(freq l n)=((2:ℝ)^(freq l n))^2 := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  rw [kg_integral,amp,leading_coeff,norm_gamma hΔ,rising_gamma hd,rising_gamma hl,
    show (l:ℝ)+3/2=α l by rfl,rising_gamma ha,hs,h4]
  simp only [div_pow,mul_pow,neg_one_sq,one_mul]
  field_simp [(Real.Gamma_pos_of_pos ha).ne',(Real.Gamma_pos_of_pos haz).ne',(Real.Gamma_pos_of_pos hl).ne',
    (Real.Gamma_pos_of_pos hd).ne',(Real.Gamma_pos_of_pos he).ne',he.ne'] <;> ring

theorem kg_relative {Δ : ℝ} (hΔ : 1/2<Δ) (l n : ℕ) : kg Δ l n=factor Δ l n*kg Δ l 0 := by
  have hb : 0<β Δ := by unfold β;linarith
  have ha : 0<α l := by unfold α;positivity
  have hd : 0<Δ := by linarith
  have hl : 0<Δ+l := by positivity
  have hp : (4:ℝ)^(freq l n)=16^n*4^l := by unfold freq;rw [pow_add,pow_mul];norm_num
  rw [kg_gamma hΔ,kg_gamma hΔ,hp,factor,rising_gamma ha,rising_gamma hb,rising_gamma hl]
  simp only [freq,Nat.mul_zero,Nat.zero_add,Nat.factorial_zero,Nat.cast_one,Nat.cast_zero,add_zero,mul_one]
  field_simp [(Real.Gamma_pos_of_pos ha).ne',(Real.Gamma_pos_of_pos hb).ne',(Real.Gamma_pos_of_pos hl).ne',
    (Real.Gamma_pos_of_pos hd).ne'] <;> ring

/-- Standard radial-quantization adjoint, with no norm given in its
hypotheses. Sesquilinearity is carried by Mathlib linear maps. -/
abbrev Form := CPoly →ₛₗ[starRingEnd ℂ] (CPoly →ₗ[ℂ] ℂ)
def Adjoint (Δ : ℝ) (B : Form) : Prop :=
  ∀ i : Fin 3,∀ p q:CPoly,B (X i*p) q=B p (bdK (Δ:ℂ) i q)

theorem adjoint_trace {Δ : ℝ} {B : Form} (hB : Adjoint Δ B) (p q : CPoly) :
    B (radius*p) q=B p (Ksq (Δ:ℂ) q) := by
  unfold Adjoint at hB
  simp only [radius,add_mul,pow_two,mul_assoc,map_add,LinearMap.add_apply,hB,Ksq,Fin.sum_univ_three]

theorem adjoint_trace_pow {Δ : ℝ} {B : Form} (hB : Adjoint Δ B) (n : ℕ) (p q : CPoly) :
    B (radius^n*p) q=B p (((Ksq (Δ:ℂ))^[n]) q) := by
  induction n generalizing q with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_assoc,adjoint_trace hB,ih,Function.iterate_succ_apply]

/-- The boundary conformal pairings all have precisely the same radial
norm ratios as the bulk. Valid without division even for a zero seed or
a degenerate sesquilinear form. -/
theorem norm_match {Δ : ℝ} (hΔ : 1/2<Δ) {B : Form} (hB : Adjoint Δ B) (l n : ℕ)
    (H : CPoly) (hh : H.IsHomogeneous l) (hz : lap H=0) :
    (kg Δ l 0:ℂ)*B (radius^n*H) (radius^n*H)=(kg Δ l n:ℂ)*B H H := by
  rw [adjoint_trace_pow hB,trace_power Δ l n H hh hz,C_mul',map_smul,kg_relative hΔ l n,Complex.ofReal_mul]
  simp only [smul_eq_mul];ring

#print axioms kg_gamma
#print axioms norm_match
end
end AdS4CFT3.RadialNormDictionary

