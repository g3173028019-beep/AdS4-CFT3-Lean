import AdS4CFT3.MellinProtectedCollinearDbar
/-!
# Resolve the protected twist-two [0200] polynomial into collinear spins

With y on the angular contour, Q(y)=3(y)₂−6(y)₁+2. The full
angular integral of this polynomial is *not* the [0040] scalar
function, even though both V=1 integrals equal one. A single exact
total derivative splits its Euler representation into the normalized
j=0 and j=2 collinear blocks. This asserts no identification
of the parent supermultiplet for the j=2 conformal primary.
-/
namespace AdS4CFT3.MellinProtectedEulerSpinResolution
open Real Set MeasureTheory
noncomputable section

def den (v u:ℝ):=v+(1-v)*u
def weight (v u:ℝ):=v*(1-u)
def mon (v:ℝ) (n:ℕ) (u:ℝ):=weight v u^n/den v u^(n+1)
def kernel (v u:ℝ):=6*mon v 2 u-6*mon v 1 u+2*mon v 0 u
def spin (v u:ℝ):=u^2*(1-u)^2/den v u^3
def block0 (v:ℝ):=MellinProtectedCollinearDbar.euler v
/-- (1−V)² ₂F₁(3,3;6;1−V) in its real, normalized Euler convention. -/
def block2 (v:ℝ):=30*(1-v)^2*(∫u in (0:ℝ)..1,spin v u)
def primary (v u:ℝ):=
  -(1-u)*u*(1+(3*(1-v)/2-2)*(1-u)-(1-v)*(1-u)^2/2)/den v u^2

theorem den_pos {v u:ℝ} (hv:0<v) (hu:u∈Icc (0:ℝ) 1):0<den v u:=by
  dsimp [den]
  rcases eq_or_lt_of_le hu.2 with h|h
  · rw [h];linarith
  · nlinarith [mul_pos hv (sub_pos.mpr h),hu.1]

theorem jacobian {v u:ℝ} (h:den v u≠0):
    HasDerivAt (primary v) (kernel v u-1/den v u-(1-v)^2*spin v u) u:=by
  have X:HasDerivAt (fun s:ℝ=>1-s) (-1) u:=by simpa only [Pi.sub_def,id_eq,zero_sub] using (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)
  have I:=hasDerivAt_id u
  have D:HasDerivAt (den v) (1-v) u:=by
    change HasDerivAt (fun s:ℝ=>v+(1-v)*s) (1-v) u
    simpa only [id_eq,mul_one] using ((hasDerivAt_id u).const_mul (1-v)).const_add v
  have P:=((X.const_mul (3*(1-v)/2-2)).const_add 1).sub (((X.pow 2).const_mul (1-v)).div_const 2)
  have E:=(((X.neg.mul I).mul P).div (D.pow 2) (pow_ne_zero _ h))
  convert! E using 1
  simp only [Pi.mul_apply,Pi.neg_apply,Pi.sub_apply,Pi.pow_apply,id_eq]
  unfold kernel mon weight spin
  field_simp [h]
  unfold den
  ring

theorem cont_mon {v:ℝ} (hv:0<v) (n:ℕ):ContinuousOn (mon v n) (Icc 0 1):=by
  unfold mon
  exact ((by unfold weight;fun_prop : Continuous (fun u=>weight v u^n))).continuousOn.div
    ((by unfold den;fun_prop:Continuous (fun u=>den v u^(n+1)))).continuousOn
    (fun u hu=>pow_ne_zero _ (den_pos hv hu).ne')

theorem readout {v:ℝ} (hv:0<v):(∫u in (0:ℝ)..1,kernel v u)=block0 v+block2 v/30:=by
  have S:ContinuousOn (spin v) (Icc 0 1):=by
    unfold spin den
    exact ((by fun_prop:Continuous (fun u:ℝ=>u^2*(1-u)^2))).continuousOn.div
      (by fun_prop) (fun u hu=>pow_ne_zero _ (den_pos hv hu).ne')
  have K:ContinuousOn (kernel v) (Icc 0 1):=
    (((cont_mon hv 2).const_mul 6).sub ((cont_mon hv 1).const_mul 6)).add ((cont_mon hv 0).const_mul 2)
  have O:ContinuousOn (fun u=>1/den v u) (Icc 0 1):=
    continuousOn_const.div (show ContinuousOn (den v) (Icc 0 1) by unfold den;fun_prop) (fun u hu=>(den_pos hv hu).ne')
  have B0:IntervalIntegrable (fun u=>1/den v u) volume 0 1:=O.intervalIntegrable_of_Icc zero_le_one
  have B2:IntervalIntegrable (fun u=>(1-v)^2*spin v u) volume 0 1:=((S.const_mul ((1-v)^2)).intervalIntegrable_of_Icc zero_le_one)
  have A:IntervalIntegrable (kernel v) volume 0 1:=K.intervalIntegrable_of_Icc zero_le_one
  have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=primary v) (a:=0) (b:=1)
    (fun u hu=>jacobian (den_pos hv (by simpa [uIcc_of_le zero_le_one] using hu)).ne')
    ((A.sub B0).sub B2)
  rw [intervalIntegral.integral_sub (A.sub B0) B2,intervalIntegral.integral_sub A B0,
    intervalIntegral.integral_const_mul] at F
  simp [primary] at F
  unfold block0 MellinProtectedCollinearDbar.euler block2
  simp only [den] at F
  simp only [one_div]
  linear_combination F

/-- Euler prefactor 30 normalizes the initial spin-two wave to one:
at V=1 the coefficient of (1−V)² is exactly unity. -/
theorem norm_two:30*(∫u in (0:ℝ)..1,spin 1 u)=1:=by
  have d (u:ℝ):HasDerivAt (fun s:ℝ=>s^3/3-s^4/2+s^5/5) (spin 1 u) u:=by
    convert! ((((hasDerivAt_id u).pow 3).div_const 3).sub (((hasDerivAt_id u).pow 4).div_const 2)).add
      (((hasDerivAt_id u).pow 5).div_const 5) using 1 <;> (try simp only [spin,den,sub_self,zero_mul,add_zero,one_pow,div_one,Pi.pow_apply,Pi.add_apply,Pi.sub_apply,id_eq]);ring
  have C:Continuous (spin 1):=by unfold spin den;norm_num;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>d u) (C.intervalIntegrable ..)]
  norm_num

theorem only_two {a b:ℝ} (at0:a=1)
    (at2:a/3+b=11/30):a=1 ∧ b=1/30:=by
  constructor <;> linarith

#print axioms jacobian
#print axioms readout
end
end AdS4CFT3.MellinProtectedEulerSpinResolution
