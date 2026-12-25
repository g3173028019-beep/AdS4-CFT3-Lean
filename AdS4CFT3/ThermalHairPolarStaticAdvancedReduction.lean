import AdS4CFT3.ThermalHairPolarStaticCurrentConservation

/-!
# The actual undivided advanced EKG rows imply the four static fields

This records the original, regular advanced-coordinate equations
before the frequency-dependent off-diagonal ADM equation was divided
by z. For λ,D≠0 its zero-frequency value fixes X=-S²Y, hence J=0.
Substituting this relation directly recovers the other four stationary
differential rows. Thus the static reduction does not assume the
singular z-dependent velocity formula at z=0.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.StaticCore
open Complex Set Filter
open scoped Topology

structure Advanced where
  size : ℂ
  matter : ℂ
  shift : ℂ
  normal : ℂ
  lapse : ℂ
  volume : ℂ

def mixedRow (d s lam : ℂ) (u : Advanced) :=
  lam*d*u.lapse+lam*d*s^2*u.shift

def areaRow (r d s Z p b γ lam : ℂ) (u : Advanced) :=
  2*r^2*Z*u.volume-2*(1-γ*r^2*p^2)*u.lapse-
    (2*d*(lam+2)*u.size+s*lam*d*u.shift-4*γ*r^2*d*b*u.matter+
      8*γ*r*s*p*u.matter+4*γ*r^2*s*p*u.normal)

def reconstructed (r s : ℂ) (u : Advanced) : State:=⟨-s*u.shift,u.size,u.matter,r^2*s*u.normal⟩

def stationary_shift (s : ℂ) (u : Advanced) :=u.lapse/s+s*u.shift

theorem mixed_elimination {d s lam : ℂ} (dn : d≠0) (ln : lam≠0) {u : Advanced} (h : mixedRow d s lam u=0) :
    u.lapse= -s^2*u.shift:=by
  rw [neg_mul]
  apply eq_neg_of_add_eq_zero_left
  apply (mul_eq_zero.mp (show (lam*d)*(u.lapse+s^2*u.shift)=0 by dsimp [mixedRow] at h;linear_combination h)).resolve_left (mul_ne_zero ln dn)

theorem zero_stationary_shift {d s lam : ℂ} (dn : d≠0) (sn : s≠0) (ln : lam≠0) {u : Advanced} (h : mixedRow d s lam u=0) :
    stationary_shift s u=0 ∧ u.lapse/s=(reconstructed 1 s u).lapse:=by
  have e:=mixed_elimination dn ln h
  dsimp [stationary_shift,reconstructed];rw [e]
  constructor <;> field_simp [sn] <;> ring

theorem area_reconstruction {r d s Z p b γ lam : ℂ} (rn : r≠0) (zn : Z≠0) (dn : d≠0) (ln : lam≠0)
    {u : Advanced} (m : mixedRow d s lam u=0) (h : areaRow r d s Z p b γ lam u=0) :
    areaVelocity r d s Z p b γ lam (reconstructed r s u)=u.volume:=by
  have e:=mixed_elimination dn ln m
  dsimp [areaVelocity,reconstructed,areaRow] at *
  rw [e] at h
  apply (div_eq_iff zn).mpr
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ)≠0) (pow_ne_zero 2 rn))
  linear_combination (norm:=field_simp [rn] <;> ring) -h

structure RegularRows (r : ℝ) (d s Z p b M S' dLog γ lam : ℂ) (u : ℝ→Advanced) : Prop where
  size : HasDerivAt (fun t=>(u t).size) (u r).volume r
  matter : HasDerivAt (fun t=>(u t).matter) (u r).normal r
  shift : ∃y',HasDerivAt (fun t=>(u t).shift) y' r ∧
    s*y'+(2*S'+s*dLog)*(u r).shift= -2*(u r).volume-4*γ*p*(u r).matter
  normal : ∃v',HasDerivAt (fun t=>(u t).normal) v' r ∧
    (r:ℂ)^2*s*v'+(2*(r:ℂ)*s+(r:ℂ)^2*S')*(u r).normal=
      (d*(lam+(r:ℂ)^2*M)+4*γ*(r:ℂ)^2*s*p^2)*(u r).matter-
        ((r:ℂ)^2*(p*Z-d*b)/s)*(u r).lapse
  mixed : mixedRow d s lam (u r)=0
  area : areaRow r d s Z p b γ lam (u r)=0

def stationary (s : ℝ→ℂ) (u : ℝ→Advanced) (r : ℝ) :=reconstructed r (s r) (u r)

theorem actual_regular_rows_to_static {r : ℝ} {d Z p b M S' dLog γ lam : ℂ} {s : ℝ→ℂ}
    {u : ℝ→Advanced} (rn : (r:ℂ)≠0) (zn : Z≠0) (dn : d≠0) (ln : lam≠0) (sn : s r≠0)
    (sj : HasDerivAt s S' r) (zj : Z=S'+s r*dLog)
    (F : RegularRows r d (s r) Z p b M S' dLog γ lam u) :
    Jets r (stationary s u) (evolution r d (s r) Z p b M γ lam (stationary s u r)):=by
  have C:=area_reconstruction rn zn dn ln F.mixed F.area
  have m:=mixed_elimination dn ln F.mixed
  obtain ⟨y,dy,E⟩:=F.shift
  obtain ⟨v,dv,J⟩:=F.normal
  constructor
  · have K:HasDerivAt (fun t=>-(s t*(u t).shift)) (-(S'*(u r).shift+s r*y)) r:=(sj.fun_mul dy).neg
    have K':HasDerivAt (fun t=>-s t*(u t).shift) _ r:=K.congr_of_eventuallyEq (Eventually.of_forall fun t=>by ring)
    apply K'.congr_deriv
    dsimp only [stationary,evolution]
    rw [C,zj]
    dsimp only [reconstructed]
    linear_combination (norm:=field_simp [sn] <;> ring) -E
  · apply F.size.congr_deriv;exact C.symm
  · apply F.matter.congr_deriv
    dsimp [evolution,stationary,reconstructed];field_simp [rn,sn]
  · have A:=(((coordinate_jet r).fun_pow 2).fun_mul sj).fun_mul dv
    apply A.congr_deriv
    dsimp [evolution,stationary,reconstructed]
    rw [m] at J
    linear_combination (norm:=field_simp [sn] <;> ring) J

#print axioms zero_stationary_shift
#print axioms actual_regular_rows_to_static
end AdS4CFT3.Scalar.Thermal.Polar.StaticCore
