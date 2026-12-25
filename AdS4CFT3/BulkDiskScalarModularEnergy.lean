import AdS4CFT3.BulkDiskScalarStress
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Explicit modular-energy integral of the AdS₄ coherent bulk mode

Integrate the minimally coupled scalar energy through the *actual
three-dimensional hemisphere wedge*, including its proper volume,
modular redshift and the 2π angular factor. At Δ>3/2 all radial
moments are absolutely integrable, including noninteger dimensions.
At and below the BF endpoint the derivation here does not apply.
-/
noncomputable section
open Real Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.BulkDiskModular

def crossRadius (R z : ℝ) := sqrt (R^2-z^2)
def energyIntegral (L R d A : ℝ) := 2*π*∫z in (0:ℝ)..R,
  ∫ρ in (0:ℝ)..crossRadius R z,stressDensity L R d A z ρ
def wedgeMoment (R p : ℝ) := ∫z in (0:ℝ)..R,z^p*(R^2-z^2)^2
def closedEnergy (L R d A : ℝ) := 2*π^2*L^2*A^2*d*R^(2*d)/((2*d-1)*(2*d+1))

theorem transverse_integral {R z : ℝ} (Z : 0≤R^2-z^2) :
    (∫ρ in (0:ℝ)..crossRadius R z,ρ*(R^2-z^2-ρ^2))=(R^2-z^2)^2/4 := by
  let c:=R^2-z^2
  let u:=crossRadius R z
  have W : u^2=c := sq_sqrt Z
  have C : Continuous (fun x:ℝ=>x*(c-x^2)) := by fun_prop
  have D (x:ℝ) : HasDerivAt (fun w:ℝ=>c*w^2/2-w^4/4) (x*(c-x^2)) x := by
    have X:=hasDerivAt_id' x
    apply ((((X.fun_pow 2).const_mul c).div_const 2).fun_sub ((X.fun_pow 4).div_const 4)).congr_deriv
    ring
  have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=u) (fun x _=>D x) (C.intervalIntegrable _ _)
  change (∫x in (0:ℝ)..u,x*(c-x^2))=c^2/4
  rw [F]; rw [show u^4=(u^2)^2 by ring,W]; ring

theorem power_moment {R p : ℝ} (P : -1<p) :
    (∫z in (0:ℝ)..R,z^p)=R^(p+1)/(p+1) := by
  rw [integral_rpow (Or.inl P),zero_rpow (by linarith : p+1≠0),sub_zero]

theorem eval_moment {R p : ℝ} (rp : 0<R) (P : -1<p) :
    wedgeMoment R p=8*R^(p+5)/((p+1)*(p+3)*(p+5)) := by
  have I (q:ℝ) (Q : -1<q) : IntervalIntegrable (fun x:ℝ=>x^q) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' Q
  have i0:=I p P; have i2:=I (p+2) (by linarith); have i4:=I (p+4) (by linarith)
  have eq := calc
    wedgeMoment R p=∫z in (0:ℝ)..R,R^4*z^p-2*R^2*z^(p+2)+z^(p+4) := by
      apply intervalIntegral.integral_congr_uIoo; intro z T; rw [uIoo_of_le rp.le] at T
      dsimp only []; rw [rpow_add T.1 p 2,rpow_add T.1 p 4,rpow_two]
      norm_num; ring
    _=R^4*(R^(p+1)/(p+1))-2*R^2*(R^(p+2+1)/(p+2+1))+R^(p+4+1)/(p+4+1) := by
      rw [intervalIntegral.integral_add ((i0.const_mul _).sub (i2.const_mul _)) i4,
        intervalIntegral.integral_sub (i0.const_mul _) (i2.const_mul _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,power_moment P,
        power_moment (p:=p+2) (by linarith),power_moment (p:=p+4) (by linarith)]
  rw [eq]
  have r2 : R^(p+2+1)=R^(p+1)*R^2 := by rw [show p+2+1=(p+1)+2 by ring,rpow_add rp,rpow_two]
  have r4 : R^(p+5)=R^(p+1)*R^4 := by rw [show p+5=(p+1)+4 by ring,rpow_add rp]; norm_num
  rw [r2,show p+4+1=p+5 by ring,r4,show p+2+1=p+3 by ring]
  field_simp [(by linarith : p+1≠0),(by linarith : p+3≠0),(by linarith : p+5≠0)] <;> ring

theorem wedge_energy {L R d : ℝ} (lp : 0<L) (rp : 0<R) (D : 3/2<d) (A : ℝ) :
    energyIntegral L R d A=closedEnergy L R d A := by
  let c:=π*L^2*A^2*d*(2*d-3)/(2*R)
  have I : (∫z in (0:ℝ)..R,∫ρ in (0:ℝ)..crossRadius R z,stressDensity L R d A z ρ)=
      c/4*wedgeMoment R (2*d-4) := by
    unfold wedgeMoment; rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_uIoo; intro z T; rw [uIoo_of_le rp.le] at T
    have G : 0≤R^2-z^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr T.2.le) (show 0≤R+z by linarith [T.1])]
    calc
      _=∫ρ in (0:ℝ)..crossRadius R z,(c*z^(2*d-4))*(ρ*(R^2-z^2-ρ^2)) := by
        apply intervalIntegral.integral_congr; intro ρ _; rw [normal_stress T.1 lp]; unfold weight c; ring
      _=_ := by rw [intervalIntegral.integral_const_mul,transverse_integral G]; ring
  unfold energyIntegral closedEnergy; rw [I,eval_moment rp (by linarith : -1<2*d-4)]
  rw [show 2*d-4+5=2*d+1 by ring,rpow_add rp,Real.rpow_one]
  unfold c; field_simp [rp.ne',(by linarith : 2*d-4+1≠0),(by linarith : 2*d-4+3≠0),
    (by linarith : 2*d+1≠0),(by linarith : 2*d-1≠0)] <;> ring

theorem massive_and_massless (L A : ℝ) {R : ℝ} (rp : 0<R) :
    closedEnergy L R 2 A=4*π^2*L^2*A^2*R^4/15 ∧
    closedEnergy L R 3 A=6*π^2*L^2*A^2*R^6/35 := by
  constructor <;> unfold closedEnergy <;> norm_num <;> ring <;> simp

theorem coherent_energy_positive {L R d A : ℝ} (lp : 0<L) (rp : 0<R) (D : 3/2<d) (a : A≠0) :
    0<energyIntegral L R d A := by
  rw [wedge_energy lp rp D]; unfold closedEnergy
  have Dp : 0<d := by linarith
  have l : 0<2*d-1 := by linarith
  have r : 0<2*d+1 := by linarith
  have aa:=sq_pos_of_ne_zero a
  positivity

#print axioms wedge_energy
#print axioms coherent_energy_positive
end AdS4CFT3.BulkDiskModular
