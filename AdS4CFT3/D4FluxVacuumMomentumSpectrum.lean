import AdS4CFT3.D4FluxVacuumGeometricBigrading

/-! # Exact momentum/energy support on a finite stack of M2 branes

A nonzero chiral eigenfunction with p forward and q reverse letters
requires k|(p−q), by the independent compact phase law of every row.
Conversely *every* such pair occurs at each positive finite rank.
One explicit realization is the Weyl sum of the single-brane word
A₁ᵖB₁ᑫ. This is a genuine nonzero polynomial on the physical
angular configuration, including at the completely coincident locus.
Consequently Δ=(p+q)/2 is at least |J_H|/2; neutral pairs account
for exactly the excess. Here Δ is the geometric protected grading. -/
noncomputable section
namespace AdS4CFT3.D4FluxVacuumMomentumSpectrum
open Gravity ABJM
open scoped ComplexConjugate
open ABJM.Hilbert (Slot Polys Exp chiralCharge row chiralCoords physicalChiralCoords chiralCoords_phase chiralPhase)
open D4FluxVacuumGeometricBigrading (A B eigenspace point factor moved character)
open D4FluxFiniteVacuumAngularExtraction (support)
open D4FluxTorusLensRestriction (unordered values)
open D4FluxFiniteRankVacuumLensAlgebra (value invariant realize on_spheres compact_weyl)
def measured {n k:ℕ} (P:invariant n k) (p q:ℕ):Prop:=∀(u v:Circle) (x:Fin n→SevenSphere),
  realize n k P (unordered k (fun i=>point u v (x i)))=character u v p q*realize n k P (unordered k x)
theorem necessary {n k p q:ℕ} [NeZero k] (P:invariant n k) (N:P.val≠0) (H:measured P p q):(k:ℤ)∣(p:ℤ)-q := by
  have ex:∃e,e∈P.val.support:=Finset.nonempty_iff_ne_empty.mpr (fun E=>N (MvPolynomial.support_eq_empty.mp E))
  obtain ⟨e,E⟩:=ex;obtain ⟨hp,hq⟩:=(eigenspace P p q).mp H e E
  have C:(A e:ℤ)-B e=∑i,chiralCharge (row e i):=by simp [A,B,chiralCharge,Finset.sum_sub_distrib]
  rw [←hp,←hq,C];exact Finset.dvd_sum (fun i _=>support P e E i)
def traceWord (n p q:ℕ):Polys n:=∑i:Fin n,(MvPolynomial.X (i,0):Polys n)^p*MvPolynomial.X (i,2)^q
theorem alg_eval {n:ℕ} (p q:ℕ) (x:Slot n→ℂ):MvPolynomial.eval x (traceWord n p q)=∑i,x (i,0)^p*x (i,2)^q := by
  simp [traceWord]
def word (p q:ℕ) (x:C4):ℂ:=(chiralCoords x 0)^p*(chiralCoords x 2)^q
theorem physical {n:ℕ} (p q:ℕ) (x:Fin n→C4):value (traceWord n p q) x=∑i,word p q (x i) := by
  rw [value,alg_eval];rfl
theorem hopf (p q:ℕ) (g:Circle) (x:C4):word p q (g • x)=(g:ℂ)^((p:ℤ)-q)*word p q x := by
  unfold word;rw [chiralCoords_phase,chiralCoords_phase,zpow_sub₀ (Circle.coe_ne_zero g),zpow_natCast,zpow_natCast]
  simp [chiralPhase,mul_pow,inv_pow,div_eq_mul_inv];ring
def state (n k p q:ℕ) [NeZero k] (G:(k:ℤ)∣(p:ℤ)-q):invariant n k:=⟨traceWord n p q,by
  apply (compact_weyl n k _).mpr;intro π g x
  simp only [physical]
  have W (i:Fin n):word p q (g i • x (π i))=word p q (x (π i)):=by
    change word p q ((g i:Circle) • _)=_;rw [hopf,(residual_int_character_iff k _).mpr G (g i),one_mul]
  simp only [W];exact Equiv.sum_comp π (fun i=>word p q (x i))⟩
theorem nonzero {n k p q:ℕ} [NeZero k] (N:0<n) (G:(k:ℤ)∣(p:ℤ)-q):(state n k p q G).val≠0 := by
  intro z
  have s:=congrArg (MvPolynomial.eval (fun _:Slot n=>(1:ℂ))) z
  change MvPolynomial.eval _ (traceWord n p q)=MvPolynomial.eval _ 0 at s
  rw [alg_eval] at s;simp at s;omega
theorem coincident {n k p q:ℕ} [NeZero k] (G:(k:ℤ)∣(p:ℤ)-q):
    ∃x:Fin n→SevenSphere,(∀i j,x i=x j) ∧
      realize n k (state n k p q G) (unordered k x)=(n:ℂ)*(1/2:ℂ)^(p+q) := by
  let f:Slot n→ℂ:=fun _=>1/2
  have H:∀j,f j∈D4FluxTorusLensRestriction.circleSet:=by intro j;change ‖(1/2:ℂ)‖=(1/2:ℝ);norm_num
  refine ⟨D4FluxTorusLensRestriction.sample f H,fun i j=>Subtype.ext rfl,?_⟩
  rw [on_spheres,D4FluxTorusLensRestriction.recovers]
  change MvPolynomial.eval f (traceWord n p q)=_
  rw [alg_eval];simp [f,pow_add,nsmul_eq_mul]
theorem response {n k p q:ℕ} [NeZero k] (G:(k:ℤ)∣(p:ℤ)-q):measured (state n k p q G) p q := by
  intro u v x;rw [on_spheres,on_spheres]
  change MvPolynomial.eval _ (traceWord n p q)=_*MvPolynomial.eval _ (traceWord n p q)
  rw [alg_eval,alg_eval,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  simp [moved,factor,character,mul_pow];ring
theorem spectrum {n k:ℕ} [NeZero k] (N:0<n) (p q:ℕ):
    (∃P:invariant n k,P.val≠0 ∧ measured P p q) ↔ (k:ℤ)∣(p:ℤ)-q := by
  constructor
  · rintro ⟨P,Z,H⟩;exact necessary P Z H
  · intro G;exact ⟨state n k p q G,nonzero N G,response G⟩
theorem excitation (p q:ℕ):((p:ℤ)+q)-|(p:ℤ)-q|=2*(min p q:ℕ) := by
  by_cases h:p≤q
  · rw [Nat.min_eq_left h,abs_of_nonpos (by omega)];omega
  · rw [Nat.min_eq_right (by omega),abs_of_nonneg (by omega)];omega
end AdS4CFT3.D4FluxVacuumMomentumSpectrum
#print axioms AdS4CFT3.D4FluxVacuumMomentumSpectrum.spectrum
