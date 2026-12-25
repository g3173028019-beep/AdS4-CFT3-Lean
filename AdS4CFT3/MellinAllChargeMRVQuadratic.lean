import AdS4CFT3.MellinAllChargeMRVSignedMoments
/-!
# General MRV quadratic sign cancellations at finite AdS energy

Use the original shifted energies T_+=T+g_t and U_+=U+g_u
and label p=L+2r, L=g_u+g_t. The exact Jacobi signed moments
give the original full i=0 quadratic angular sum. Both factors
U and U−2 are present before the high-energy limit or any radial
sum. We allow complexified polarization elsewhere; the momentum
variables here are real and the rational weights are cast to ℝ.
-/
namespace AdS4CFT3.MellinAllChargeMRVQuadratic
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeReadout (newton₀)
open MellinAllChargeMRVSignedMoments (D first second mark_one mark_two)
noncomputable section

def P (r gu gt:ℕ):ℝ:=(r:ℝ)*(r+gu+gt+1)

def raw (r gu gt:ℕ) (T U:ℝ) (j:ℕ):ℝ:=
  4*U*((j:ℝ)*(j+gt)*(U+gu)-j*(1+gu)*(T+gt)+P r gu gt*T-P r gu gt*j)

def rad (r gu gt:ℕ):ℝ:=
  P r gu gt*(P r gu gt+(gt:ℝ)*(gu+1))/(((gu:ℝ)+1)*((gu:ℝ)+2))

def read (r:ℕ) (f:ℕ→ℝ):ℝ:=
  (∑j∈range (r+1),(-1:ℝ)^j*(r.choose j:ℝ)*f j)/(r.factorial:ℝ)

def functional (r:ℕ):(ℕ→ℝ)→ₗ[ℝ]ℝ where
  toFun:=read r
  map_add' f g:=by unfold read;simp only [Pi.add_apply,mul_add,sum_add_distrib,add_div]
  map_smul' c f:=by
    unfold read;simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [←mul_div_assoc]
    congr 1;rw [mul_sum];apply sum_congr rfl;intro j hj;ring

theorem cast_read (r:ℕ) (f:ℕ→ℚ):
    functional r (fun j=>(f j:ℝ))=(newton₀ f r:ℝ):=by
  change read r _=_
  unfold read newton₀;push_cast;rfl

theorem linear (r gu gt:ℕ) (T U:ℝ):
    functional r (fun j=>raw r gu gt T U j*
      (poch ((gt:ℚ)+1+j) (r+gu):ℝ))=
    4*U*(U+gu)*(second ((gt:ℚ)+1) (r+gu) r:ℝ)+
      (4*U*((U+gu)*(gt+1)-(T+gt)*(1+gu)-P r gu gt))*(first ((gt:ℚ)+1) (r+gu) r:ℝ)+
      (4*U*P r gu gt*T)*(D ((gt:ℚ)+1) (r+gu) r:ℝ):=by
  let a:ℚ:=gt+1;let n:=r+gu
  let f:ℕ→ℚ:=fun j=>(j:ℚ)*((j:ℚ)-1)*poch (a+j) n
  let g:ℕ→ℚ:=fun j=>(j:ℚ)*poch (a+j) n
  let h:ℕ→ℚ:=fun j=>poch (a+j) n
  let A:=4*U*(U+gu)
  let B:=4*U*((U+gu)*(gt+1)-(T+gt)*(1+gu)-P r gu gt)
  let C:=4*U*P r gu gt*T
  calc
    _=functional r (A • (fun j=>(f j:ℝ))+B • (fun j=>(g j:ℝ))+C • (fun j=>(h j:ℝ))) :=by
      congr 1;funext j
      dsimp only [a,n,f,g,h,A,B,C,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      unfold raw;push_cast;ring
    _=_:=by simp only [map_add,map_smul,smul_eq_mul,cast_read,D,first,second,A,B,C,a,n,f,g,h]

theorem measured (r gu gt:ℕ) (T U:ℝ):
    functional r (fun j=>raw r gu gt T U j*(poch ((gt:ℚ)+1+j) (r+gu):ℝ))=
      4*rad r gu gt*U*(U-2)*(D ((gt:ℚ)+1) (r+gu) r:ℝ):=by
  rw [linear,mark_one,mark_two]
  unfold rad P;push_cast
  field_simp (disch:=positivity) <;> ring

theorem first_zero (r gu gt:ℕ) (T:ℝ):
    functional r (fun j=>raw r gu gt T 0 j*(poch ((gt:ℚ)+1+j) (r+gu):ℝ))=0:=by
  rw [measured];ring

theorem second_zero (r gu gt:ℕ) (T:ℝ):
    functional r (fun j=>raw r gu gt T 2 j*(poch ((gt:ℚ)+1+j) (r+gu):ℝ))=0:=by
  rw [measured];ring

#print axioms measured
end
end AdS4CFT3.MellinAllChargeMRVQuadratic
