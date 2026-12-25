import AdS4CFT3.HydroElectricRNFiniteKPolarInvariantRadial
/-!
# Explicit root-independent coefficients of electric RN polar invariant ODE

The coupled equations have a single physical rational denominator
H=K+3(1+a)u−4a u², not two independent master denominators.
Using the RN eigenvalue polynomial one obtains a simple interpolation
P(c)=α+B(c−4au) for either master potential. This evaluates the
coupled system coefficients completely in terms of the RN background.
The common denominator is strictly positive on the whole exterior.
-/
noncomputable section
open Complex Real Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

def invariantDen (a K u:ℝ):ℝ:=K+c0 a*u-4*a*u^2
def invariantAlpha (a K u:ℝ):ℝ:=K+8*a*f a u/invariantDen a K u
def invariantBeta (a K u:ℝ):ℝ:=
  -(K*u+fp a u)/invariantDen a K u+
    2*f a u*(c0 a-8*a*u)/(invariantDen a K u)^2

lemma common_den_product {a K c e u:ℝ} (sum:c+e=c0 a) (prod:c*e= -4*a*K):
    denom K c u*denom K e u=K*invariantDen a K u:=by
  unfold denom invariantDen
  linear_combination (norm:=ring) K*u*sum+u^2*prod

theorem invariant_den_positive {a K u:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (U:u∈Icc 0 1): 0 < invariantDen a K u:=by
  have C:=denom_positive ha hot.le K0 (roots ha K0.le).1 U
  have E:=denom_positive ha hot.le K0 (roots ha K0.le).2 U
  have h:denom K (rootP a K) u*denom K (rootM a K) u>0:=
    mul_pos (C.1.trans_le C.2) (E.1.trans_le E.2)
  have S:rootP a K+rootM a K=c0 a:=by rw [root_sum];rfl
  rw [common_den_product S (root_product ha K0.le)] at h
  exact pos_of_mul_pos_right h K0.le

lemma root_ratio {a K c u:ℝ} (rt:rootEq a K c) (D:denom K c u≠0)
    (H:invariantDen a K u≠0):
    c/denom K c u=(c-4*a*u)/invariantDen a K u:=by
  apply (div_eq_div_iff D H).mpr
  unfold denom invariantDen rootEq at *
  linear_combination (norm:=ring) -u*rt

lemma shifted_root {a K c u:ℝ} (rt:rootEq a K c):
    (c-4*a*u)^2=(c0 a-8*a*u)*(c-4*a*u)+4*a*invariantDen a K u:=by
  unfold invariantDen rootEq at *
  linear_combination (norm:=ring) rt

theorem invariant_interpolation {a K c u:ℝ} (rt:rootEq a K c)
    (D:denom K c u≠0) (H:invariantDen a K u≠0):
    potential a K c u=invariantAlpha a K u+invariantBeta a K u*(c-4*a*u):=by
  have x:=root_ratio rt D H
  have P:(K^2-c*fp a u)/denom K c u=K-(K*u+fp a u)*(c/denom K c u):=by
    unfold denom at *
    field_simp [D] <;>ring
  rw [potential,P,show 2*c^2*f a u/(denom K c u)^2=2*f a u*(c/denom K c u)^2 by ring,x,div_pow,shifted_root rt]
  unfold invariantAlpha invariantBeta
  field_simp [H] <;>ring

theorem mixing_sum_product {a K c e u:ℝ} (sum:c+e=c0 a) (prod:c*e= -4*a*K):
    mixing a c u+mixing a e u=((c0 a-8*a*u)/4:ℝ) ∧
    mixing a c u*mixing a e u=(-(a*invariantDen a K u)/4:ℝ):=by
  have S:(c:ℂ)+(e:ℂ)=(c0 a:ℂ):=by exact_mod_cast sum
  have P:(c:ℂ)*(e:ℂ)= -4*(a:ℂ)*(K:ℂ):=by exact_mod_cast prod
  unfold mixing invariantDen
  push_cast
  constructor
  · linear_combination (norm:=ring) S/4
  · linear_combination (norm:=ring) P/16 -(a:ℂ)*(u:ℂ)*S/4

lemma coupled_interpolation {a K c e u:ℝ} (ce:c≠e)
    (sum:c+e=c0 a) (prod:c*e= -4*a*K)
    (C:rootEq a K c) (E:rootEq a K e)
    (CD:denom K c u≠0) (ED:denom K e u≠0) (H:invariantDen a K u≠0):
    ppCoeff a K c e u=(invariantAlpha a K u+(c0 a-8*a*u)*invariantBeta a K u:ℝ) ∧
    pvCoeff a K c e u=(4*invariantBeta a K u:ℝ) ∧
    vpCoeff a K c e u=(a*invariantDen a K u*invariantBeta a K u:ℝ) ∧
    vvCoeff a K c e u=(invariantAlpha a K u:ℝ):=by
  have P:(potential a K c u:ℂ)=(invariantAlpha a K u:ℂ)+4*(invariantBeta a K u:ℂ)*mixing a c u:=by
    rw [invariant_interpolation C CD H]
    unfold mixing
    push_cast;ring
  have Q:(potential a K e u:ℂ)=(invariantAlpha a K u:ℂ)+4*(invariantBeta a K u:ℂ)*mixing a e u:=by
    rw [invariant_interpolation E ED H]
    unfold mixing
    push_cast;ring
  obtain ⟨s,p⟩:=mixing_sum_product (u:=u) sum prod
  have n:=gap_ne ce
  have g:=mixing_gap a c e u
  unfold ppCoeff pvCoeff vpCoeff vvCoeff
  rw [P,Q]
  push_cast at s p ⊢
  refine ⟨?_,?_,?_,?_⟩ <;>field_simp [n]
  · linear_combination (norm:=ring) ((invariantAlpha a K u:ℂ)+((c0 a:ℂ)-8*(a:ℂ)*u)*(invariantBeta a K u:ℂ))*g+
      4*(invariantBeta a K u:ℂ)*(mixing a c u-mixing a e u)*s
  · linear_combination (norm:=ring) 4*(invariantBeta a K u:ℂ)*g
  · linear_combination (norm:=ring) (-4*(invariantBeta a K u:ℂ)*mixing a c u*mixing a e u)*g-
      4*(invariantBeta a K u:ℂ)*gap c e*p
  · linear_combination (norm:=ring) (invariantAlpha a K u:ℂ)*g

/-- Evaluated RN coefficients at both physical roots, throughout
the physical exterior including the UV and horizon endpoints. -/
theorem actual_coupled_coefficients {a K u:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (U:u∈Icc 0 1):
    ppCoeff a K (rootP a K) (rootM a K) u=
      (invariantAlpha a K u+(c0 a-8*a*u)*invariantBeta a K u:ℝ) ∧
    pvCoeff a K (rootP a K) (rootM a K) u=(4*invariantBeta a K u:ℝ) ∧
    vpCoeff a K (rootP a K) (rootM a K) u=(a*invariantDen a K u*invariantBeta a K u:ℝ) ∧
    vvCoeff a K (rootP a K) (rootM a K) u=(invariantAlpha a K u:ℝ):=by
  have ce:(rootP a K)≠(rootM a K):=(roots_order ha K0.le).2.2.ne'
  have s:rootP a K+rootM a K=c0 a:=by rw [root_sum];rfl
  have c:=denom_positive ha hot.le K0 (roots ha K0.le).1 U
  have e:=denom_positive ha hot.le K0 (roots ha K0.le).2 U
  exact coupled_interpolation ce s (root_product ha K0.le) (roots ha K0.le).1
    (roots ha K0.le).2 (c.1.trans_le c.2).ne' (e.1.trans_le e.2).ne'
    (invariant_den_positive ha hot K0 U).ne'

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

