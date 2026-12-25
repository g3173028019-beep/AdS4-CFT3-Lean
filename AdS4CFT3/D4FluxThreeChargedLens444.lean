import AdS4CFT3.D4FluxChargedQuadrupoleCubic

/-! # Three nonzero Hopf charges in the M2 scalar cubic: 2+2−4=0

Take X=z₁²z₂ bar(z₃), Y=z₁²z₃ bar(z₂), V=z₁⁴. The common
flavor of an index and its conjugate never occurs in an individual
leg. These are homogeneous harmonic polynomials, not powers of a
single holomorphic polarization. The product is traceful and has
a nonzero projection on V, even though its total degree is eight.
Unlike the neutral axial quadrupole example, this coefficient samples
an interaction which changes single-particle monopole charge across
all three insertions. It survives precisely k=1,2. -/
noncomputable section
namespace AdS4CFT3.D4FluxThreeChargedLens444
open HarmonicNorm Gravity MeasureTheory Real
open scoped ComplexConjugate
def X:Row:=![2,1,0,0]
def xbar:Row:=![0,0,1,0]
def Y:Row:=![2,0,1,0]
def ybar:Row:=![0,1,0,0]
def V:Row:=![4,0,0,0]
theorem charges:(weight X:ℤ)-weight xbar=2 ∧ (weight Y:ℤ)-weight ybar=2 ∧
    (weight V:ℤ)-weight (0:Row)=4 :=by decide
theorem flavor_balance:X+Y+(0:Row)=xbar+ybar+V :=by decide
theorem no_self_trace:∀i:Fin 4,X i*xbar i=0 ∧ Y i*ybar i=0 :=by decide
theorem permitted (k:ℕ):
    Allowed k X xbar ∧ Allowed k Y ybar ∧ Allowed k V 0 ↔k∣2 :=by
  simp only [Allowed,charges.1,charges.2.1,charges.2.2]
  constructor
  · rintro ⟨h,_,_⟩;exact_mod_cast h
  · intro h
    have a:(k:ℤ)∣2:=by exact_mod_cast h
    exact ⟨a,a,dvd_trans a (by decide)⟩
theorem level (k:ℕ):k∣2 ↔ k=1 ∨ k=2 :=by
  constructor
  · intro h;have u:=Nat.le_of_dvd (by decide:0<2) h;interval_cases k <;>norm_num at *
  · rintro (rfl|rfl) <;>norm_num
variable {k:ℕ} [NeZero k]
def pos₁ (K:k∣2):Lens k→ℂ:=mixedMon X xbar ((permitted k).mpr K).1
def pos₂ (K:k∣2):Lens k→ℂ:=mixedMon Y ybar ((permitted k).mpr K).2.1
def target (K:k∣2):Lens k→ℂ:=mixedMon V 0 ((permitted k).mpr K).2.2
theorem weight_add (a b:Row):weight (a+b)=weight a+weight b:=by
  simp [weight,Pi.add_apply,Finset.sum_add_distrib]
theorem add_allowed {a b c d:Row} (h:Allowed k a b) (g:Allowed k c d):
    Allowed k (a+c) (b+d) :=by
  unfold Allowed at *;rw [weight_add,weight_add];push_cast
  convert dvd_add h g using 1 <;>ring
theorem multiply {a b c d:Row} (h:Allowed k a b) (g:Allowed k c d) (s:Lens k):
    mixedMon a b h s*mixedMon c d g s=
      mixedMon (a+c) (b+d) (add_allowed h g) s :=by
  induction s using Quotient.inductionOn with
  | _ y=>simp only [mixedMon_mk,overlap,mon_add,map_mul];ring
theorem gram_values:moment (X+xbar)=1/420 ∧ moment (Y+ybar)=1/420 ∧
    moment (V+0)=1/35 ∧ moment (X+Y+0)=1/2520 :=by
  norm_num [moment,multiFact,weight,X,xbar,Y,ybar,V,Fin.sum_univ_four,Fin.prod_univ_four,Nat.factorial]
theorem diagonal {a b:Row} (H:Allowed k a b):
    (∫s,mixedMon a b H s*conj (mixedMon a b H s) ∂lensProbability k)=(moment (a+b):ℂ):=by
  rw [mixed_gram,if_pos (add_comm a b)]
theorem norms (K:k∣2):
    (∫s,pos₁ K s*conj (pos₁ K s) ∂lensProbability k)=1/420 ∧
    (∫s,pos₂ K s*conj (pos₂ K s) ∂lensProbability k)=1/420 ∧
    (∫s,target K s*conj (target K s) ∂lensProbability k)=1/35 :=by
  simp only [pos₁,pos₂,target,diagonal,gram_values.1,gram_values.2.1,gram_values.2.2.1]
  norm_num
theorem triangle (K:k∣2):
    (∫s,pos₁ K s*pos₂ K s*conj (target K s) ∂lensProbability k)=1/2520 :=by
  simp only [pos₁,pos₂,target,multiply]
  rw [mixed_gram,if_pos flavor_balance,gram_values.2.2.2];norm_num

open D4FluxChargedQuadrupoleCubic (kinetic coupling leg contact source two mixed)
def externalNorm:ℝ:=1/420
def outputNorm:ℝ:=1/35
def thirdMoment:ℝ:=1/2520
def angular:ℝ:=thirdMoment/(sqrt externalNorm*sqrt externalNorm*sqrt outputNorm)
theorem angular_squared:angular^2=35/36 :=by
  unfold angular externalNorm outputNorm thirdMoment
  rw [div_pow,mul_pow,mul_pow,sq_sqrt (by norm_num),sq_sqrt (by norm_num)];norm_num
def strip (P:ℝ):ℝ:=2*P*coupling*(source P externalNorm*leg)^2*(source P outputNorm*leg)*thirdMoment
def ope (P:ℝ):ℝ:=strip P*contact
theorem source_in {P:ℝ} (H:0<P):source P externalNorm^2=45*π^2/P :=by
  have A:two P externalNorm=P/(45*π^2):=by unfold two externalNorm leg kinetic;ring
  rw [source,A,inv_pow,sq_sqrt (by positivity),inv_div]
theorem source_out {P:ℝ} (H:0<P):source P outputNorm^2=15*π^2/(4*P):=
  D4FluxChargedQuadrupoleCubic.charged_source H
theorem combined (P:ℝ):ope P=P/(3*π^4)*source P externalNorm^2*source P outputNorm :=by
  unfold ope strip coupling leg contact thirdMoment;field_simp [pi_ne_zero] <;>ring
theorem squared {P:ℝ} (H:0<P):ope P^2=3375/(4*π^2*P):=by
  rw [combined,mul_pow,source_out H,mul_pow,source_in H];field_simp [pi_ne_zero,H.ne'] <;>ring
theorem ratio {P:ℝ} (H:0<P):ope P^2=5/12*D4FluxChargedQuadrupoleCubic.ope P^2 :=by
  rw [squared H,D4FluxChargedQuadrupoleCubic.coefficient_sq H];ring
theorem quantized {N:ℕ} {R ell:ℝ} (hk:0<k) (hN:0<N) (hr:0<R) (he:0<ell)
    (F:(6/R)*(R^7*unitLensVolume k)=(2*π*ell)^6*N):
    ope (D4FluxChargedQuadrupoleCubic.actionScale (R/2) (reducedNewton ell R k))^2=
      125/(6*π*sqrt (2*(k:ℝ)*(N:ℝ)^3)) :=by
  have g:=reducedNewton_pos he hr hk
  rw [ratio (by unfold D4FluxChargedQuadrupoleCubic.actionScale;positivity),
    D4FluxChargedQuadrupoleCubic.quantized hk hN hr he F]
  ring
end AdS4CFT3.D4FluxThreeChargedLens444
#print axioms AdS4CFT3.D4FluxThreeChargedLens444.triangle
#print axioms AdS4CFT3.D4FluxThreeChargedLens444.quantized
