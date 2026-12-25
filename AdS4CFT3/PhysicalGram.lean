import AdS4CFT3.CanonicalShapovalov
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Original spacetime Klein–Gordon product of the canonical waves
Integrates their actual time derivatives over a global Cauchy slice in
ρ and on the true round unit sphere. The substitution x=sin²ρ is made
in the integral, not just in a formal density. -/
namespace AdS4CFT3.PhysicalGram
open CartesianHarmonics BoundaryFischer BallGenerators BallEquation BallPBW BallJacobi JacobiNorm RadialNormDictionary
open AngularNormDictionary FullGram GlobalSpectrum GlobalWave SphereHilbertCasimir UniformRotation EuclideanRotations
open MvPolynomial MeasureTheory Set
open scoped BigOperators
noncomputable section

abbrev S2 := SphereInvariance.S (V (Fin 3))
def toS (s : S2) : TwoSphere := ⟨fun j => s.val j,by
  have h:=EuclideanSpace.real_norm_sq_eq s.val
  rw [mem_sphere_zero_iff_norm.mp s.property,one_pow] at h
  exact h.symm⟩

theorem restrict_real (p : CPoly) (s : S2) : restrictSphere p (toS s)=realPoly p s := by
  change eval (fun i=>(s.val i:ℂ)) p=realPoly p s
  induction p using MvPolynomial.induction_on with
  | C c => simp [realPoly]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,eval_X,ContinuousMap.mul_apply,hp]
    rw [realPoly,aeval_X];rfl

def radial (Δ : ℝ) (l n : ℕ) (ρ : ℝ) := (Real.cos ρ)^Δ*(Real.sin ρ)^l*(hyperPoly Δ l n).eval (radialX ρ)

def wave (Δ : ℝ) (u : ModeSeed) (t ρ : ℝ) (s : S2) := BallSpacetime.field Δ (freq u.l u.n)
    (embed (Δ:ℂ) (src u) (freq u.l u.n:ℤ)) t ρ (toS s)

theorem wave_phase {Δ : ℝ} (hΔ : 0<Δ) (u : ModeSeed) (t ρ : ℝ) (s : S2) :
    wave Δ u t ρ s=phase (Δ+freq u.l u.n) t*
      ((((amp Δ u.l u.n*radial Δ u.l u.n ρ:ℝ):ℂ))*realPoly u.h s) := by
  unfold wave src
  rw [canonical_wave_jacobi hΔ u.l u.n _ u.homogeneous u.harmonic,←amp_cast]
  simp only [separated,restrict_real,radial,radialX,Complex.ofReal_mul]
  ring

def current (f g : ℝ→ℂ) : ℂ := Complex.I*(star (f 0)*deriv g 0-star (deriv f 0)*g 0)

theorem phase_current (ω ν : ℝ) (a b : ℂ) :
    current (fun t=>phase ω t*a) (fun t=>phase ν t*b)=((ω+ν:ℝ):ℂ)*(star a*b) := by
  have h (w : ℝ) (c : ℂ) : deriv (fun t=>phase w t*c) 0=(-Complex.I*(w:ℂ))*c := by
    simpa [phase] using ((phase_hasDerivAt w 0).mul_const c).deriv
  unfold current
  rw [h ω a,h ν b]
  simp only [phase,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul,star_mul,star_neg,
    Complex.star_def,Complex.conj_I,Complex.conj_ofReal,neg_neg,Complex.ofReal_add]
  linear_combination -((ω:ℂ)+(ν:ℂ))*((starRingEnd ℂ) a)*b*Complex.I_mul_I

def angularCurrent (Δ : ℝ) (u v : ModeSeed) (ρ : ℝ) : ℂ :=
  ∫ s : S2,current (fun t=>wave Δ u t ρ s) (fun t=>wave Δ v t ρ s) ∂(angular (Fin 3))

theorem angular_actual {Δ : ℝ} (hΔ : 0<Δ) (u v : ModeSeed) (ρ : ℝ) :
    angularCurrent Δ u v ρ=
    (((Δ+freq u.l u.n+(Δ+freq v.l v.n))*(amp Δ u.l u.n*radial Δ u.l u.n ρ)*
      (amp Δ v.l v.n*radial Δ v.l v.n ρ):ℝ):ℂ)*pair u.h v.h := by
  unfold angularCurrent
  simp_rw [wave_phase hΔ,phase_current]
  change _=_*cPair (angular (Fin 3)) (realPoly u.h) (realPoly v.h)
  rw [cPair_integral,←integral_const_mul]
  apply integral_congr_ae;apply Filter.Eventually.of_forall;intro s
  simp only [star_mul,Complex.star_def,Complex.conj_ofReal,RCLike.inner_apply,Complex.ofReal_mul,Complex.ofReal_add]
  ring

def rhoIntegrand (Δ : ℝ) (l n m s : ℕ) (ρ : ℝ) := ((Real.sin ρ)^2/(Real.cos ρ)^2)*
    radial Δ l n ρ*radial Δ m s ρ

theorem rho_density (Δ : ℝ) (l n m s : ℕ) {ρ : ℝ} (hρ : 0<ρ) (hπ : ρ<Real.pi/2) :
    rhoIntegrand Δ l n m s ρ=(1/2:ℝ)*crossPoly Δ l n m s (radialX ρ)*(2*Real.sin ρ*Real.cos ρ) := by
  have hs : 0<Real.sin ρ := Real.sin_pos_of_pos_of_lt_pi hρ (by linarith [Real.pi_pos])
  have hc : 0<Real.cos ρ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hπ⟩
  have he : 1-(Real.sin ρ)^2=(Real.cos ρ)^2 := by linarith [Real.sin_sq_add_cos_sq ρ]
  have hs' : ((Real.sin ρ)^2)^(((l:ℝ)+m)/2+1/2)=(Real.sin ρ)^l*(Real.sin ρ)^m*Real.sin ρ := by
    rw [←Real.rpow_two,←Real.rpow_mul hs.le,show (2:ℝ)*(((l:ℝ)+m)/2+1/2)=((l:ℝ)+m)+1 by ring,
      Real.rpow_add hs,Real.rpow_add hs,Real.rpow_natCast,Real.rpow_natCast,Real.rpow_one]
  have hc' : ((Real.cos ρ)^2)^(Δ-3/2)=(Real.cos ρ)^Δ*(Real.cos ρ)^Δ/(Real.cos ρ)^3 := by
    rw [←Real.rpow_two,←Real.rpow_mul hc.le,show (2:ℝ)*(Δ-3/2)=(Δ+Δ)-3 by ring,
      Real.rpow_sub hc,Real.rpow_add hc]
    norm_num
  unfold rhoIntegrand radial crossPoly crossWeight radialX
  rw [hs',he,hc'];field_simp [hc.ne'] <;> ring

theorem rho_integral (Δ : ℝ) (l n m s : ℕ) :
    (∫ ρ in (0:ℝ)..Real.pi/2,rhoIntegrand Δ l n m s ρ)=
      (1/2:ℝ)*(∫ x in (0:ℝ)..1,crossPoly Δ l n m s x) := by
  have hπ : 0<Real.pi/2 := by positivity
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a:=0) (b:=Real.pi/2) (f:=radialX) (f':=fun ρ=>2*Real.sin ρ*Real.cos ρ) (g:=crossPoly Δ l n m s)
    ((Real.continuous_sin.pow 2).continuousOn) (fun x hx=>radialX_deriv x) (by
      intro ρ hρ
      rw [min_eq_left hπ.le,max_eq_right hπ.le] at hρ
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi hρ.1.le (by linarith [hρ.2]))) 
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ.1],hρ.2⟩).le)
  have hz : radialX 0=0 := by simp [radialX]
  have ho : radialX (Real.pi/2)=1 := by simp [radialX]
  rw [hz,ho] at hsub
  rw [←hsub,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_uIoo
  intro ρ hρ
  rw [uIoo_of_lt hπ] at hρ
  dsimp only [Function.comp_apply]
  rw [rho_density _ _ _ _ _ hρ.1 hρ.2];ring

/-- Original global-coordinate geometric current: no Jacobi polynomial
or radial-spectral measure appears in this definition. -/
def KG (Δ : ℝ) (u v : ModeSeed) : ℂ :=
    ∫ ρ in (0:ℝ)..Real.pi/2,(((Real.sin ρ)^2/(Real.cos ρ)^2:ℝ):ℂ)*angularCurrent Δ u v ρ

theorem KG_eq_kernel {Δ : ℝ} (hΔ : 0<Δ) (u v : ModeSeed) : KG Δ u v=kernel Δ u v := by
  let c : ℝ := (Δ+freq u.l u.n+(Δ+freq v.l v.n))*amp Δ u.l u.n*amp Δ v.l v.n
  have he (ρ : ℝ) : (((Real.sin ρ)^2/(Real.cos ρ)^2:ℝ):ℂ)*angularCurrent Δ u v ρ=
      ((c*rhoIntegrand Δ u.l u.n v.l v.n ρ:ℝ):ℂ)*pair u.h v.h := by
    rw [angular_actual hΔ];unfold rhoIntegrand c;push_cast;ring
  unfold KG; simp_rw [he]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,intervalIntegral.integral_const_mul,
    rho_integral]
  unfold kernel mixed c
  push_cast;ring

theorem canonical_physical_gram {Δ : ℝ} (hΔ : 1/2<Δ)
    {ι κ : Type*} (s : Finset ι) (t : Finset κ) (u : ι→ModeSeed) (v : κ→ModeSeed)
    (a : ι→ℂ) (b : κ→ℂ) :
    ((kg Δ 0 0:ℂ)*pair (1:CPoly) 1)*
      CanonicalShapovalov.B (by linarith : 0<Δ) (∑ i∈s,a i • src (u i)) (∑ j∈t,b j • src (v j))=
      ∑ i∈s,∑ j∈t,star (a i)*b j*KG Δ (u i) (v j) := by
  simp only [KG_eq_kernel (by linarith : 0<Δ)]
  exact CanonicalShapovalov.canonical_finite hΔ s t u v a b

#print axioms canonical_physical_gram
end
end AdS4CFT3.PhysicalGram

