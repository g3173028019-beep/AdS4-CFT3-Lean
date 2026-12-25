import AdS4CFT3.D4FluxFiniteVacuumAngularExtraction

/-! # Measuring the complete mixed chiral bigrading on actual lens positions

A finite-rank vacuum polynomial can be inhomogeneous and contain many
separate brane charges. The two independent angular rotations of
(A₁,A₂) and (B₁,B₂) nevertheless measure its exact *total* bidegree:
the corresponding eigenfunction condition holds precisely when every
nonzero coefficient has that bidegree. Equal rotations give protected
twice-R-degree; opposite rotations give the geometric Hopf momentum.
The converse uses density of the actual compact configuration, not a
purely formal declaration of quantum numbers. -/
noncomputable section
namespace AdS4CFT3.D4FluxVacuumGeometricBigrading
open Gravity ABJM
open scoped ComplexConjugate
open ABJM.Hilbert (Slot Polys Exp physicalChiralCoords chiralCoords plusDegree minusDegree row)
open D4FluxTorusLensRestriction (values unordered separates)
open D4FluxFiniteRankVacuumLensAlgebra (invariant realize on_spheres)
def axis (u v:Circle) (j:Fin 4):Circle:=if j.val<2 then u else v⁻¹
def point (u v:Circle) (a:SevenSphere):SevenSphere:=
  SphereInvariance.onSphere (HarmonicNorm.torusRotation (axis u v)) a
theorem entry (u v:Circle) (a:SevenSphere) (i:Fin 4):(point u v a).val i=(axis u v i:ℂ)*a.val i := by
  simp [point,SphereInvariance.onSphere,HarmonicNorm.torusRotation,LinearIsometryEquiv.piLpCongrRight_apply,rotation_apply]
def factor (u v:Circle) (a:Fin 4):ℂ:=if a.val<2 then u else v
theorem moved {n:ℕ} (u v:Circle) (x:Fin n→SevenSphere) (j:Slot n):
    values (fun i=>point u v (x i)) j=factor u v j.2*values x j := by
  by_cases h:j.2.val<2
  · simp [values,physicalChiralCoords,chiralCoords,factor,h,entry,axis]
  · simp [values,physicalChiralCoords,chiralCoords,factor,h,entry,axis,Complex.star_def,←Circle.coe_inv_eq_conj]
def A {n:ℕ} (e:Exp n):ℕ:=∑i,plusDegree (row e i)
def B {n:ℕ} (e:Exp n):ℕ:=∑i,minusDegree (row e i)
def character (u v:Circle) (a b:ℕ):ℂ:=(u:ℂ)^a*(v:ℂ)^b
theorem row_phase (u v:Circle) (r:Fin 4→ℕ):
    (∏j,factor u v j^r j)=character u v (plusDegree r) (minusDegree r) := by
  rw [Fin.prod_univ_add (a:=2) (b:=2)]
  have hl (i:Fin 2):factor u v (Fin.castAdd 2 i)=u:=ite_eq_left i.isLt
  have hr (i:Fin 2):factor u v (Fin.natAdd 2 i)=v:=by apply ite_eq_right;change ¬2+i.val<2;omega
  simp only [hl,hr,Finset.prod_pow_eq_pow_sum,character,plusDegree,minusDegree]
theorem monomial {n:ℕ} (e:Exp n) (u v:Circle):
    (∏j:Slot n,factor u v j.2^e j)=character u v (A e) (B e) := by
  rw [Fintype.prod_prod_type]
  change (∏i,∏j,factor u v j^(row e i j))=_
  simp only [row_phase,character,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,A,B]
def rotated {n:ℕ} (u v:Circle) (P:Polys n):Polys n:=
  ∑e∈P.support,MvPolynomial.monomial e (character u v (A e) (B e)*P.coeff e)
theorem coefficients {n:ℕ} (u v:Circle) (P:Polys n) (e:Exp n):
    (rotated u v P).coeff e=character u v (A e) (B e)*P.coeff e := by
  classical
  by_cases h:e∈P.support
  · simp [rotated,MvPolynomial.coeff_monomial,Finset.sum_ite_eq,h]
  · simp [rotated,MvPolynomial.coeff_monomial,Finset.sum_ite_eq,h,MvPolynomial.notMem_support_iff.mp h]
theorem evaluate {n:ℕ} (u v:Circle) (P:Polys n) (x:Fin n→SevenSphere):
    MvPolynomial.eval (values x) (rotated u v P)=MvPolynomial.eval (values (fun i=>point u v (x i))) P := by
  classical
  rw [rotated,map_sum,MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl;intro e he
  simp only [MvPolynomial.eval_monomial,Finsupp.prod_fintype e (fun i t=>values x i^t) (fun _=>pow_zero _),
    moved,mul_pow,Finset.prod_mul_distrib,monomial];ring
theorem distinct (a b c d:ℕ) (E:∀u v:Circle,character u v a b=character u v c d):a=c ∧ b=d := by
  have N {h j:ℕ} (H:∀u:Circle,(u:ℂ)^h=(u:ℂ)^j):h=j:=by
    have z:((h:ℤ)-(j:ℤ))=0:=(ABJM.Hilbert.circle_character_zero_iff _).mp (by
      intro u;rw [zpow_sub₀ (Circle.coe_ne_zero u),zpow_natCast,zpow_natCast,H,div_self (pow_ne_zero _ (Circle.coe_ne_zero _))])
    omega
  exact ⟨N (by intro u;simpa [character] using E u 1),N (by intro v;simpa [character] using E 1 v)⟩
theorem eigenspace {n k:ℕ} (P:invariant n k) (p q:ℕ):
    (∀(u v:Circle) (x:Fin n→SevenSphere),
      realize n k P (unordered k (fun i=>point u v (x i)))=character u v p q*realize n k P (unordered k x)) ↔
    ∀e∈P.val.support,A e=p ∧ B e=q := by
  classical
  have F (u v:Circle):
      (∀x:Fin n→SevenSphere,realize n k P (unordered k (fun i=>point u v (x i)))=character u v p q*realize n k P (unordered k x)) ↔
      rotated u v P.val=MvPolynomial.C (character u v p q)*P.val:=by
    constructor
    · intro h;apply separates;intro x
      simpa only [evaluate,map_mul,MvPolynomial.eval_C,on_spheres] using h x
    · intro h x;rw [on_spheres,on_spheres,←evaluate,h,map_mul,MvPolynomial.eval_C]
  constructor
  · intro h e he;apply distinct;intro u v
    have H:=congrArg (fun f:Polys n=>f.coeff e) ((F u v).mp (h u v))
    change (rotated u v P.val).coeff e=(MvPolynomial.C (character u v p q)*P.val).coeff e at H
    rw [coefficients,MvPolynomial.coeff_C_mul] at H
    exact mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp he) H
  · intro h u v;apply (F u v).mpr
    ext e;rw [coefficients,MvPolynomial.coeff_C_mul]
    by_cases H:e∈P.val.support
    · rw [(h e H).1,(h e H).2]
    · simp [MvPolynomial.notMem_support_iff.mp H]
end AdS4CFT3.D4FluxVacuumGeometricBigrading
#print axioms AdS4CFT3.D4FluxVacuumGeometricBigrading.eigenspace
