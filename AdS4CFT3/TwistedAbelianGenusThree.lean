import AdS4CFT3.TwistedAbelianFlavorIndex
/-! # Explicit rank-one full index at genus three, with independent flavors
The terms of Fourier frequency ±1 survive only at k=1, and those at
±2 survive only at k=1,2. All remaining levels share one simple expression.
The genus-three balanced angular prefactor is fixed as in the unexpanded
localized weight, so interference signs have not been discarded. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Abelian
open Complex Finset Polynomial AdS4CFT3.RankOneBF
def Czero (Y:Four):ℂ:=1+(Y 0+Y 1)*(Y 2+Y 3)+(Y 0*Y 1)*(Y 2*Y 3)
def Cfirst (Y:Four):ℂ:= -(Y 2+Y 3)-(Y 0+Y 1)*(Y 2*Y 3)
def Cminus (Y:Four):ℂ:= -(Y 0+Y 1)-(Y 0*Y 1)*(Y 2+Y 3)
def rootChar (k j:ℕ)(n:ℤ):ℂ:=(unitRoot k^n)^j
theorem five_modes (k j:ℕ)(Y:Four):
    (flavourPoly Y).eval (unitRoot k^j)/(unitRoot k^j)^2=Czero Y+
    Cfirst Y*rootChar k j 1+Cminus Y*rootChar k j (-1)+(Y 2*Y 3)*rootChar k j 2+(Y 0*Y 1)*rootChar k j (-2):=by
  let w:=unitRoot k;let r:=w^j
  have nz:r≠0:=pow_ne_zero _ (Complex.exp_ne_zero _)
  have eq(n:ℤ):rootChar k j n=r^n:=by
    change (w^n)^j=(w^j)^n
    rw [←zpow_natCast,←zpow_mul,←zpow_natCast w,←zpow_mul,Int.mul_comm]
  change (flavourPoly Y).eval r/r^2=_;simp_rw [eq]
  rw [eval_poly];simp only [zpow_one,zpow_neg,zpow_ofNat];unfold Czero Cfirst Cminus numer denom;field_simp [nz];ring
def gate (k n:ℕ):ℂ:=if k∣n then 1 else 0
theorem root_sum {k:ℕ}(hk:0<k)(n:ℕ):
    (∑j∈range k,rootChar k j n)=(k:ℂ)*gate k n ∧ (∑j∈range k,rootChar k j (-(n:ℤ)))=(k:ℂ)*gate k n:=by
  have h:=character_sum hk (n:ℤ);have g:=character_sum hk (-(n:ℤ))
  by_cases d:k∣n <;>simp [rootChar,gate,d,Int.natCast_dvd_natCast] at h g ⊢ <;>exact ⟨h,g⟩
theorem genus_three_gates {k:ℕ}(hk:0<k){Y:Four}(nz:∀a,Y a≠0):
    fullOdd k 1 Y= -(k:ℂ)^6*(Czero Y+(Cfirst Y+Cminus Y)*gate k 1+(Y 2*Y 3+Y 0*Y 1)*gate k 2):=by
  have f(j:ℕ):fibre k 1 Y (unitRoot k^j)=(-(k:ℂ)^5)*((flavourPoly Y).eval (unitRoot k^j)/(unitRoot k^j)^2):=by
    rw [fibre_power hk (by decide:0<1) nz (show unitRoot k^j≠0 from pow_ne_zero _ (Complex.exp_ne_zero _)),pow_one];ring
  unfold fullOdd;simp_rw [f];rw [←Finset.mul_sum];simp_rw [five_modes];simp only [sum_add_distrib]
  rw [←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum]
  have s1:=root_sum hk 1;have s2:=root_sum hk 2
  simp only [Nat.cast_one,Nat.cast_ofNat] at s1 s2
  rw [s1.1,s1.2,s2.1,s2.2,sum_const,card_range,nsmul_eq_mul];ring
theorem balanced_fug (p:Mass):fug p 0*fug p 1*(fug p 2*fug p 3)=1:=by
  have H:=fug_product p;rw [Fin.prod_univ_four] at H;linear_combination H
theorem genus_three_large_level {k:ℕ}(hk:3≤k){Y:Four}(nz:∀a,Y a≠0)(balanced:Y 0*Y 1*(Y 2*Y 3)=1):
    fullOdd k 1 Y= -(k:ℂ)^6*(2+(Y 0+Y 1)*(Y 2+Y 3)):=by
  rw [genus_three_gates (by omega) nz]
  have e:¬k∣1:=by intro d;have :=Nat.le_of_dvd (by norm_num:0<1) d;omega
  have d:¬k∣2:=by intro d;have :=Nat.le_of_dvd (by norm_num:0<2) d;omega
  simp only [gate,if_neg e,if_neg d,mul_zero,add_zero,Czero,balanced];ring
theorem genus_three_level_two {Y:Four}(nz:∀a,Y a≠0)(balanced:Y 0*Y 1*(Y 2*Y 3)=1):
    fullOdd 2 1 Y= -(2:ℂ)^6*(2+(Y 0+Y 1)*(Y 2+Y 3)+Y 0*Y 1+Y 2*Y 3):=by
  rw [genus_three_gates (by decide) nz];norm_num [gate,Czero,balanced];ring
theorem genus_three_level_one {Y:Four}(nz:∀a,Y a≠0):
    fullOdd 1 1 Y= -((1-Y 0)*(1-Y 1)*(1-Y 2)*(1-Y 3)):=by
  rw [genus_three_gates (by decide) nz];simp [gate,Czero,Cfirst,Cminus];ring
#print axioms genus_three_gates
#print axioms genus_three_large_level
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Abelian
