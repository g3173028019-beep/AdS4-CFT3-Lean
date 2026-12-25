import AdS4CFT3.HydroElectricRNFiniteKDeformedPotential
/-!
# Exact polar partner potential at arbitrary physical RN charge

The Chandrasekhar/EJL denominator D=K+c u remains positive on
the full exterior for every real K>0, both axial roots and all
0≤a≤3. The polar potential is not the axial one: its positive
deformation with S=c f/D leaves exactly K²/D. The UV Robin
source is the shifted canonical momentum, so this is the energy
adapted to the actual polar holographic source condition.
-/
noncomputable section
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

def denom (K c u:ℝ):ℝ:=K+c*u
def b (K c:ℝ):ℝ:=K^2/(2*c)
def S (a K c u:ℝ):ℝ:=c*f a u/denom K c u
def Sp (a K c u:ℝ):ℝ:=c*fp a u/denom K c u-c^2*f a u/(denom K c u)^2
def potential (a K c u:ℝ):ℝ:=
  (K^2-c*fp a u)/denom K c u+2*c^2*f a u/(denom K c u)^2
def deformation (K c u:ℝ):ℝ:=K^2/denom K c u

lemma denom_gap {a K c:ℝ} (ha:0≤a) (A:a≤3) (K0:0<K) (rt:rootEq a K c):
    0<K+c:=by
  by_contra! H
  have h:c≤-K:=by linarith
  have p:0<c0 a:=by unfold c0;linarith
  have e:=mul_le_mul_of_nonneg_left h p.le
  have r:K^2≤c^2:=by nlinarith [mul_nonneg (show 0≤-c-K by linarith) (show 0≤K-c by linarith)]
  have q:4*a≤c0 a:=by unfold c0;linarith
  have q':4*a*K≤c0 a*K:=mul_le_mul_of_nonneg_right q K0.le
  unfold rootEq at rt
  nlinarith only [e,r,q',rt,sq_pos_of_pos K0]

theorem denom_positive {a K c u:ℝ} (ha:0≤a) (A:a≤3) (K0:0<K)
    (rt:rootEq a K c) (U:u∈Icc 0 1):
    0<min K (K+c) ∧ min K (K+c)≤denom K c u:=by
  have g:=denom_gap ha A K0 rt
  refine ⟨lt_min K0 g,?_⟩
  unfold denom
  by_cases c0:0≤c
  · exact (min_le_left _ _).trans (by nlinarith [mul_nonneg c0 U.1])
  · have h:0≤-c:=by linarith
    exact (min_le_right _ _).trans (by nlinarith [mul_nonneg h (sub_nonneg.mpr U.2)])

lemma denomD (K c u:ℝ):HasDerivAt (denom K c) c u:=by
  exact ((hasDerivAt_id' u).const_mul c).const_add K |>.congr_deriv (by ring)

lemma SD {a K c u:ℝ} (D:denom K c u≠0):
    HasDerivAt (S a K c) (Sp a K c u) u:=by
  apply (((fp_is_deriv a u).const_mul c).fun_div (denomD K c u) D).congr_deriv
  unfold Sp;field_simp [D] <;>ring

theorem exact_deformation {a K c u:ℝ} (D:denom K c u≠0) (F:f a u≠0):
    potential a K c u+Sp a K c u-(S a K c u)^2/f a u=deformation K c u:=by
  unfold potential Sp S deformation;field_simp [D,F] <;>ring

lemma deformation_positive {a K c u:ℝ} (ha:0≤a) (A:a≤3) (K0:0<K)
    (rt:rootEq a K c) (U:u∈Icc 0 1):
    0<deformation K c u:=by
  have p:=denom_positive ha A K0 rt U
  exact div_pos (sq_pos_of_pos K0) (p.1.trans_le p.2)

lemma axial_identity {a K c u:ℝ} (rt:rootEq a K c) (D:denom K c u≠0):
    V a K c u=(K^2+c*fp a u)/denom K c u:=by
  unfold V fp denom rootEq c0 at *
  apply (eq_div_iff D).mpr
  linear_combination (norm:=ring) -(u^2)*rt

lemma b_identity {K c:ℝ} (C:c≠0):2*c*b K c=K^2:=by
  unfold b;field_simp [C]

/-- The genuine partner factorization uses a first-order shift
with the algebraically special constant b. No division by s±b
appears, so the differential identity also holds at those points. -/
theorem partner_factorization {a K c u:ℝ} (rt:rootEq a K c)
    (C:c≠0) (D:denom K c u≠0):
    f a u*V a K c u=(b K c+S a K c u)^2-(b K c)^2+f a u*Sp a K c u ∧
    f a u*potential a K c u=(b K c+S a K c u)^2-(b K c)^2-f a u*Sp a K c u:=by
  rw [axial_identity rt D]
  have bE:=b_identity (K:=K) C
  unfold S Sp potential
  constructor <;>field_simp [D] <;>linear_combination (norm:=ring) -f a u*denom K c u*bE

lemma uv_shift (a K c:ℝ) (K0:K≠0):S a K c 0=c/K:=by simp [S,denom,f]
lemma tip_shift {a K c:ℝ} (D:denom K c 1≠0):S a K c 1=0:=by
  have z:f a 1=0:=by unfold f;ring
  simp [S,z]

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
