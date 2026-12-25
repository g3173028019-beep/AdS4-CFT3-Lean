import AdS4CFT3.D4FluxActualFockRealCliffordCombination
import AdS4CFT3.D4FluxActualHaarAmbientGradientEnergy

/-! # All-degree physical scalar–constant-spinor Dirac gradient norm

For a real scalar harmonic polarization of degree ℓ,
its actual Euclidean Cartesian gradient has real
components on the sphere. Clifford multiplication by
that vector has exactly its Euclidean squared norm
times the true constant Fock spinor norm. Integrating
with the genuine angular measure and using the new
ambient scalar gradient energy gives
 ||D(fη)||² = ℓ(2ℓ+6) ||fη||².

The positive normal multiplication is a pointwise
isometry. For the degree-ℓ spinor harmonic Fischer split
the lower monogenic coefficient is D(fη)/(2ℓ+6);
its actual normal-transformed sphere norm is therefore
exactly ℓ/(2ℓ+6) times the scalar-polarized sphere norm.
At ℓ=1 this recovers the earlier explicit 1/8.
A real gradient polarization is a necessary stated
restriction here: a generic complex scalar harmonic
can have antisymmetric Clifford cross terms and even
annihilate an individual constant polarization.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualRealScalarSpinGradientNorm
open D4FluxActualFockRealCliffordCombination (comboP comboM normSquared real_combo_P_norm real_normal_isometry)
open D4FluxActualHaarAmbientGradientEnergy (all_levels pairing_smul_left pairing_smul_right)
open D4FluxActualRaritaProjectionHermitian (spinPair)
open D4FluxActualTensorPolynomialTT (scalarHarmonic)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open D4FluxRealSpherePolynomialDensity (evalPoly coord)
open D4FluxRealSphereAngularMeasure (angular)
open D4FluxRealSphereRotationalGreen (pair integral_pair)
open D4FluxChiralRaritaTwoFormRank (Axis)
open D4FluxEightCliffordChiralRealization (Ket S G gamma roots phase flip)
open MvPolynomial MeasureTheory
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

abbrev Field:=Ket→C(Sphere,ℂ)
def atPoint (w:Field) (n:Sphere):S:=fun s=>w s n
def fieldPair (v w:Field):ℂ:=∑s:Ket,pair (v s) (w s)
def constantPolarized (η:S) (f:P):Field:=fun s=>η s • evalPoly f
def gradient (c:Bool) (η:S) (f:P):Field:=fun s=>
  ∑i:Axis,((gamma (!c)).p i η s) • evalPoly (pderiv i f)
def normalLift (c:Bool) (w:Field):Field:=fun s=>
  ∑i:Axis,roots (phase c i s) • (coord i*w (flip i s))

theorem pair_integral (v w:Field):
    fieldPair v w=∫n,spinPair (atPoint v n) (atPoint w n) ∂angular:=by
  unfold fieldPair
  simp_rw [integral_pair]
  rw [←integral_finsetSum]
  · rfl
  · intro i _
    exact Continuous.integrable_of_hasCompactSupport ((v i).continuous.inner (w i).continuous)
      (HasCompactSupport.of_compactSpace _)

theorem at_polarized (η:S) (f:P) (n:Sphere):
    atPoint (constantPolarized η f) n=evalPoly f n • η:=by
  funext s
  simp [atPoint,constantPolarized,smul_eq_mul,mul_comm]
theorem point_normal (c:Bool) (w:Field) (n:Sphere):
    atPoint (normalLift c w) n=comboM c n.1 (atPoint w n):=by
  funext s
  simp only [atPoint,normalLift,comboM,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    ContinuousMap.mul_apply,Finset.sum_apply,Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [gamma,G,coord,D4FluxRaritaHomogeneousSphereRestriction.complexify,smul_eq_mul,atPoint] <;>ring

theorem normal_isometry (c:Bool) (w:Field):
    fieldPair (normalLift c w) (normalLift c w)=fieldPair w w:=by
  rw [pair_integral,pair_integral]
  apply integral_congr_ae
  filter_upwards [] with n
  rw [point_normal,real_normal_isometry c n.1 n.2]

def realGradient (f:P):Prop:=∀i:Axis,∀n:Sphere,(evalPoly (pderiv i f) n).im=0
def gradReal (f:P) (n:Sphere) (i:Axis):ℝ:=(evalPoly (pderiv i f) n).re
theorem gradReal_eq {f:P} (h:realGradient f) (n:Sphere) (i:Axis):
    (gradReal f n i:ℂ)=evalPoly (pderiv i f) n:=by
  apply Complex.ext <;>simp [gradReal,h i n]

theorem at_gradient {f:P} (h:realGradient f) (c:Bool) (η:S) (n:Sphere):
    atPoint (gradient c η f) n=comboP c (gradReal f n) η:=by
  funext s
  simp only [atPoint,gradient,comboP,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    Finset.sum_apply,Pi.smul_apply,gradReal_eq h,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem scalar_pair_fact (η:S) (f:P):
    fieldPair (constantPolarized η f) (constantPolarized η f)=
      pair (evalPoly f) (evalPoly f)*spinPair η η:=by
  unfold fieldPair constantPolarized spinPair
  simp only [pairing_smul_left,pairing_smul_right,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  change η s*(star (η s)*pair (evalPoly f) (evalPoly f))=
    pair (evalPoly f) (evalPoly f)*(η s*star (η s))
  ring

theorem gradient_pair_fact {f:P} (h:realGradient f) (c:Bool) (η:S):
    fieldPair (gradient c η f) (gradient c η f)=
      (∑i:Axis,pair (evalPoly (pderiv i f)) (evalPoly (pderiv i f)))*spinPair η η:=by
  rw [pair_integral]
  have E (n:Sphere):
      spinPair (atPoint (gradient c η f) n) (atPoint (gradient c η f) n)=
        (∑i:Axis,inner ℂ (evalPoly (pderiv i f) n) (evalPoly (pderiv i f) n))*spinPair η η:=by
    rw [at_gradient h,real_combo_P_norm]
    congr 1
    unfold normSquared
    apply Finset.sum_congr rfl
    intro i _
    rw [←gradReal_eq h n i]
    change (gradReal f n i:ℂ)^2=(gradReal f n i:ℂ)*star (gradReal f n i:ℂ)
    simp [pow_two]
  rw [integral_congr_ae (Filter.Eventually.of_forall E),integral_mul_const,integral_finsetSum]
  · simp only [←integral_pair]
  · intro i _
    exact Continuous.integrable_of_hasCompactSupport
      ((evalPoly (pderiv i f)).continuous.inner (evalPoly (pderiv i f)).continuous)
      (HasCompactSupport.of_compactSpace _)

theorem actual_gradient_norm {n:ℕ} {f:P} (hf:scalarHarmonic n f) (hn:0<n)
    (h:realGradient f) (c:Bool) (η:S):
    fieldPair (gradient c η f) (gradient c η f)=
      (n:ℂ)*(2*(n:ℂ)+6)*fieldPair (constantPolarized η f) (constantPolarized η f):=by
  rw [gradient_pair_fact h,all_levels hf hn,scalar_pair_fact]
  ring

def partner (c:Bool) (n:ℕ) (η:S) (f:P):Field:=
  fun s=>(2*(n:ℂ)+6)⁻¹ • normalLift c (gradient c η f) s
theorem scaled_field_norm (r:ℂ) (w:Field):
    fieldPair (fun s=>r • w s) (fun s=>r • w s)=star r*r*fieldPair w w:=by
  unfold fieldPair
  simp only [pairing_smul_left,pairing_smul_right,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem physical_normal_partner_fraction {n:ℕ} {f:P} (hf:scalarHarmonic n f) (hn:0<n)
    (h:realGradient f) (c:Bool) (η:S):
    fieldPair (partner c n η f) (partner c n η f)=
      ((n:ℂ)/(2*(n:ℂ)+6))*fieldPair (constantPolarized η f) (constantPolarized η f):=by
  unfold partner
  rw [scaled_field_norm,normal_isometry,actual_gradient_norm hf hn h]
  have E:star ((2*(n:ℂ)+6)⁻¹)=(2*(n:ℂ)+6)⁻¹:=by simp
  rw [E]
  have NZ:2*(n:ℂ)+6≠0:=by exact_mod_cast (by omega:2*n+6≠0)
  field_simp [NZ] <;>ring

end D4FluxActualRealScalarSpinGradientNorm
#print axioms AdS4CFT3.D4FluxActualRealScalarSpinGradientNorm.actual_gradient_norm
#print axioms AdS4CFT3.D4FluxActualRealScalarSpinGradientNorm.physical_normal_partner_fraction
