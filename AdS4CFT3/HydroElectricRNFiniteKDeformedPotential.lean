import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-!
# Positive deformation of both charged transverse master potentials

Use inverse radius u=h/r and charge a=n²/(4h⁴), with horizon at u=1.
The finite-momentum transverse equation has the axial Einstein-Maxwell
master potential V=K-cu+4a u², c²-3(1+a)c-4aK=0, K=k²/h².
It need not be positive. Removing the radial factor u from the master
field gives the deformation V-f'/u=K+(3(1+a)-c)u. Both roots obey
strict positivity on the entire exterior for real nonzero momentum and
0≤a<3. This is a stability estimate, not the pole-skipping continuation
at complex K near a special thermal state.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

def c0 (a:ℝ):ℝ:=3*(1+a)
def f (a u:ℝ):ℝ:=1-(1+a)*u^3+a*u^4
def fp (a u:ℝ):ℝ:=-3*(1+a)*u^2+4*a*u^3
def V (a K c u:ℝ):ℝ:=K-c*u+4*a*u^2
def Vdef (a K c u:ℝ):ℝ:=K+(c0 a-c)*u
def rootP (a K:ℝ):ℝ:=(c0 a+Real.sqrt ((c0 a)^2+16*a*K))/2
def rootM (a K:ℝ):ℝ:=(c0 a-Real.sqrt ((c0 a)^2+16*a*K))/2
def rootEq (a K c:ℝ):Prop:=c^2-c0 a*c-4*a*K=0
def lowerBound (a K:ℝ):ℝ:=((3-a)/c0 a)*K

theorem roots {a K:ℝ} (ha:0≤a) (hK:0≤K):
    rootEq a K (rootP a K) ∧ rootEq a K (rootM a K):=by
  have p:0≤(c0 a)^2+16*a*K:=by positivity
  have q:=Real.sq_sqrt p
  unfold rootEq rootP rootM
  constructor <;> nlinarith

theorem roots_order {a K:ℝ} (ha:0≤a) (hK:0≤K):
    rootM a K≤0 ∧ c0 a≤rootP a K ∧ rootM a K<rootP a K:=by
  have pc:0<c0 a:=by unfold c0;linarith
  have t:c0 a≤Real.sqrt ((c0 a)^2+16*a*K):=by
    calc c0 a=Real.sqrt ((c0 a)^2):=(Real.sqrt_sq pc.le).symm
      _≤_:=Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  unfold rootM rootP;constructor
  · linarith
  · exact ⟨by linarith,by linarith⟩

/-- The dangerous root displacement is at most 4aK/c0. The strict
nonextremality margin is therefore retained even at large K. -/
theorem root_displacement {a K c:ℝ} (ha:0≤a) (hK:0≤K) (eq:rootEq a K c):
    c-c0 a≤4*a*K/c0 a:=by
  have cp:0<c0 a:=by unfold c0;linarith
  by_cases h:c≤c0 a
  · exact (sub_nonpos.mpr h).trans (by positivity)
  · have d:0≤c-c0 a:=sub_nonneg.mpr (le_of_not_ge h)
    apply (le_div_iff₀ cp).mpr
    have m:=mul_le_mul_of_nonneg_left (le_of_not_ge h) d
    unfold rootEq at eq
    nlinarith

theorem uniform_deformed_bound {a K c u:ℝ} (ha:0≤a) (hot:a<3) (hK:0<K)
    (eq:rootEq a K c) (hu:u∈Icc (0:ℝ) 1):
    0<lowerBound a K ∧ lowerBound a K≤Vdef a K c u:=by
  have cp:0<c0 a:=by unfold c0;linarith
  have fac:0≤4*a*K/c0 a:=by positivity
  have d:=root_displacement ha hK.le eq
  have m:=mul_le_mul_of_nonneg_right d hu.1
  have b:=mul_le_mul_of_nonneg_left hu.2 fac
  have ident:K-4*a*K/c0 a=lowerBound a K:=by
    unfold lowerBound c0 at *;field_simp <;> ring
  refine ⟨by unfold lowerBound;positivity,?_⟩
  rw [←ident];unfold Vdef
  nlinarith
theorem positive_deformation {a K c u:ℝ} (ha:0≤a) (hot:a<3) (hK:0<K)
    (eq:rootEq a K c) (hu:u∈Icc (0:ℝ) 1):0<Vdef a K c u:=
  let h:=uniform_deformed_bound ha hot hK eq hu;h.1.trans_le h.2

theorem fp_is_deriv (a u:ℝ):HasDerivAt (f a) (fp a u) u:=by
  unfold f fp
  apply (((hasDerivAt_const u (1:ℝ)).fun_sub ((hasDerivAt_id' u).fun_pow 3 |>.const_mul (1+a))).fun_add
    ((hasDerivAt_id' u).fun_pow 4 |>.const_mul a)).congr_deriv
  ring

theorem effective_potential {a K c u:ℝ} (hu:u≠0):
    V a K c u-fp a u/u=Vdef a K c u:=by
  unfold V fp Vdef c0;field_simp [hu] <;> ring

theorem exterior_factor (a u:ℝ):
    f a u=(1-u)*(1+u+u^2-a*u^3):=by unfold f;ring

theorem exterior_positive {a u:ℝ} (ha:0≤a) (hot:a<3)
    (hu:u∈Ico (0:ℝ) 1):0<f a u:=by
  rw [exterior_factor]
  apply mul_pos (sub_pos.mpr hu.2)
  have u1:u^3≤u^2:=by nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu.2.le)]
  have u2:u^2≤u:=by nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2.le)]
  have e:0≤(3-a)*u^3:=mul_nonneg (sub_nonneg.mpr hot.le) (pow_nonneg hu.1 _)
  linarith [hu.2] 

end AdS4CFT3.Planar.Hydro.FiniteKStability
