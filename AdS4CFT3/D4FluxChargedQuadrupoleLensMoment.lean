import AdS4CFT3.D4FluxNeutralLensToeplitzKernel

/-! # A non-extremal charged/anti-charged/quadrupole angular tensor

Let s=|z₁|² on S⁷/ℤₖ, Y=15s²−10s+1. The harmonic is the restriction
of 15|z₁|⁴−10|z₁|²|z|²+|z|⁴ (the ambient trace is checked separately).
For every k|q insert Y into the norm of the actual holomorphic z₁^q.
The exact sphere probability moments imply a diagonal ratio
6q(q−1)/((q+4)(q+5)); the neutral angular norm is 3/7. In particular
for q=4 the angular amplitude for three individually normalized waves
is √(7/3). These tensors are inputs to a separate interacting cubic
calculation; the measure here is not a bulk Witten integral. -/
noncomputable section
namespace AdS4CFT3.D4FluxChargedQuadrupoleLensMoment
open Gravity HarmonicNorm MeasureTheory
open scoped ComplexConjugate
open D4FluxNeutralLensToeplitzKernel (neutral coordinates)
variable (k:ℕ) [NeZero k]
def row (n:ℕ):Row:=![n,0,0,0]
theorem degree (n:ℕ):weight (row n)=n:=by simp [weight,row,Fin.sum_univ_four]
theorem axis (n:ℕ) (x:Transverse):mon (row n) x=(x 0)^n:=by simp [mon,row,Fin.prod_univ_four]
def beta (n:ℕ):ℝ:=6/(((n:ℝ)+1)*(n+2)*(n+3))
theorem row_moment (n:ℕ):moment (row n)=beta n:=by
  have h:(n.factorial:ℝ)≠0:=by positivity
  have m:multiFact (row n)=(n.factorial:ℝ):=by simp [multiFact,row,Fin.prod_univ_four]
  rw [moment,degree,beta,m];simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  field_simp [h] <;>ring
def rho:Lens k→ℂ:=neutral k 0 0
def quadrupole (x:Lens k):ℂ:=15*(rho k x)^2-10*rho k x+1
theorem rho_real (x:Lens k):conj (rho k x)=rho k x:=by
  induction x using Quotient.inductionOn with | _ s=>simp [rho,coordinates,mul_comm]
theorem reality (x:Lens k):conj (quadrupole k x)=quadrupole k x:=by simp only [quadrupole,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,rho_real]
theorem moments (n:ℕ):(∫x,(rho k x)^n ∂lensProbability k)=(beta n:ℂ):=by
  let a:=row n
  have h:Allowed k a a:=by simp [Allowed]
  have e:Allowed k (0:Row) 0:=by simp [Allowed]
  have E (x:Lens k):(rho k x)^n=mixedMon a a h x*conj (mixedMon 0 0 e x):=by
    induction x using Quotient.inductionOn with | _ s=>
      have z:mon 0 s.val=1:=by simp [mon]
      simp only [rho,coordinates,mixedMon_mk,overlap,a,axis,z,map_one,mul_one,mul_pow,map_pow];ring
  simp_rw [E];rw [mixed_gram];simp [gramEntry,a,row_moment]
theorem integrable (n:ℕ):Integrable (fun x=>(rho k x)^n) (lensProbability k):=by
  apply (integrable_const (1:ℝ)).mono'
  · exact ((D4FluxNeutralLensToeplitzKernel.neutral_measurable k 0 0).pow_const n).aestronglyMeasurable
  · filter_upwards with x;rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (D4FluxNeutralLensToeplitzKernel.bounded_neutral 0 0 x)
def bare (n:ℕ):ℝ:=15*beta (n+2)-10*beta (n+1)+beta n
theorem expansion (n:ℕ) (x:Lens k):quadrupole k x*(rho k x)^n=
    15*(rho k x)^(n+2)-10*(rho k x)^(n+1)+(rho k x)^n :=by unfold quadrupole;rw [pow_add,pow_add];ring
theorem weighted_integrable (n:ℕ):Integrable (fun x=>quadrupole k x*(rho k x)^n) (lensProbability k):=by
  simp only [expansion]
  exact (((integrable k (n+2)).const_mul 15).sub ((integrable k (n+1)).const_mul 10)).add (integrable k n)
theorem integral_combo (f g h:Lens k→ℂ) (F:Integrable f (lensProbability k))
    (G:Integrable g (lensProbability k)) (H:Integrable h (lensProbability k)):
    (∫x,15*f x-10*g x+h x ∂lensProbability k)=
      15*(∫x,f x ∂lensProbability k)-10*(∫x,g x ∂lensProbability k)+(∫x,h x ∂lensProbability k):=by
  have A:Integrable (fun x=>15*f x-10*g x) (lensProbability k):=(F.const_mul 15).sub (G.const_mul 10)
  rw [integral_add A H,integral_sub (F.const_mul 15) (G.const_mul 10),integral_const_mul,integral_const_mul]
theorem expectation (n:ℕ):(∫x,quadrupole k x*(rho k x)^n ∂lensProbability k)=(bare n:ℂ):=by
  simp_rw [expansion]
  rw [integral_combo k _ _ _ (integrable k (n+2)) (integrable k (n+1)) (integrable k n),moments,moments,moments]
  push_cast [bare];ring
theorem projection (n:ℕ):bare n=beta n*(6*n*((n:ℝ)-1)/((n+4)*(n+5))) := by
  unfold bare beta;push_cast
  field_simp <;>ring
theorem normalized_norm:
    (∫x,quadrupole k x*conj (quadrupole k x) ∂lensProbability k)=(3:ℂ)/7:=by
  have E (x:Lens k):quadrupole k x*conj (quadrupole k x)=
      15*(quadrupole k x*(rho k x)^2)-10*(quadrupole k x*(rho k x)^1)+quadrupole k x*(rho k x)^0:=by
    rw [reality];unfold quadrupole;ring
  simp_rw [E]
  rw [integral_combo k _ _ _ (weighted_integrable k 2) (weighted_integrable k 1) (weighted_integrable k 0),
    expectation,expectation,expectation];norm_num [bare,beta]
def charged (n:ℕ) (K:k∣n):Lens k→ℂ:=lensMon (row n) ((degree n).symm ▸ K)
theorem abs_wave (n:ℕ) (K:k∣n) (x:Lens k):charged k n K x*conj (charged k n K x)=(rho k x)^n := by
  induction x using Quotient.inductionOn with | _ s=>simp [charged,lensMon_mk,axis,rho,coordinates,mul_pow,mul_comm]
theorem charged_norm (n:ℕ) (K:k∣n):
    (∫x,charged k n K x*conj (charged k n K x) ∂lensProbability k)=(beta n:ℂ):=by simp_rw [abs_wave];exact moments k n
theorem triple (n:ℕ) (K:k∣n):
    (∫x,quadrupole k x*(charged k n K x*conj (charged k n K x)) ∂lensProbability k)=
      ((beta n*(6*n*((n:ℝ)-1)/((n+4)*(n+5))):ℝ):ℂ) := by
  simp_rw [abs_wave];rw [expectation,projection]
/-- Non-extremal ordinary-quantization polarizations for three degree-4
KK primaries; eligible quotients have k=1,2,4. -/
theorem quartic (K:k∣4):
    (∫x,quadrupole k x*(charged k 4 K x*conj (charged k 4 K x)) ∂lensProbability k)=1/35 ∧
    (∫x,charged k 4 K x*conj (charged k 4 K x) ∂lensProbability k)=1/35 ∧
    (∫x,quadrupole k x*conj (quadrupole k x) ∂lensProbability k)=3/7 :=by
  rw [triple,charged_norm,normalized_norm];norm_num [beta]
end AdS4CFT3.D4FluxChargedQuadrupoleLensMoment
#print axioms AdS4CFT3.D4FluxChargedQuadrupoleLensMoment.quartic
