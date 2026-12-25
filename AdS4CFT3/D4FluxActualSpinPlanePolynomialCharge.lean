import AdS4CFT3.D4FluxActualFockPlaneWeights
import AdS4CFT3.D4FluxRaritaHopfPolynomialCharge

/-! # Exact per-plane charge conservation of actual null Dirac and slash

Each of the four complex planes has a separate doubled integer
weight: twice the scalar null occupation imbalance plus the
actual doubled Fock spin weight. The actual null Clifford action
only changes the spin occupation in its own plane. Its degree
removing derivative and the genuine dual-normal multiplication
then preserve all four exact weights separately, not merely the
sum used for the diagonal Hopf deck projection.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualSpinPlanePolynomialCharge
open D4FluxActualFockPlaneWeights (slotPlaneWeight spinPlaneWeight2 plane_step slot_plane_sum spin_plane_sum)
open D4FluxRaritaHopfNullClifford (dual coefficient coefficient_zero active)
open D4FluxRaritaHopfPolynomialDirac (nullD nullGamma null_apply)
open D4FluxRaritaHopfPolynomialCharge (nullSlash monoWeight totalWeight)
open D4FluxRaritaActualPolynomialOps (P F dp_apply)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxEightCliffordChiralRealization (Ket flip)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def planeMonWeight (a:Fin 4) (e:Axis→₀ℕ):ℤ:=∑i:Axis,(e i:ℤ)*slotPlaneWeight a i

def totalPlane2 (a:Fin 4) (c:Bool) (s:Ket) (e:Axis→₀ℕ):ℤ:=
  2*planeMonWeight a e+spinPlaneWeight2 c s a

def PlaneCharged (a:Fin 4) (q:ℤ) (f:F):Prop:=
  ∀c:Bool,∀s:Ket,∀e:Axis→₀ℕ,(f c s).coeff e≠0→totalPlane2 a c s e=q

theorem plane_weight_add (a:Fin 4) (e:Axis→₀ℕ) (i:Axis):
    planeMonWeight a (e+Finsupp.single i 1)=planeMonWeight a e+slotPlaneWeight a i:=by
  unfold planeMonWeight
  simp only [Finsupp.add_apply,Nat.cast_add,add_mul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h;simp [Finsupp.single_apply,h,Ne.symm h]
  · simp

theorem dual_plane_weight : ∀(a:Fin 4)(i:Axis),slotPlaneWeight a (dual i)= -slotPlaneWeight a i:=by decide

theorem charged_zero (a:Fin 4) (q:ℤ):PlaneCharged a q 0:=by
  intro c s e H
  simp at H

theorem charged_add {a:Fin 4} {q:ℤ} {f g:F} (hf:PlaneCharged a q f) (hg:PlaneCharged a q g):
    PlaneCharged a q (f+g):=by
  intro c s e H
  change ((f c s+g c s).coeff e)≠0 at H
  rw [MvPolynomial.coeff_add] at H
  by_cases E:(f c s).coeff e=0
  · rw [E,zero_add] at H
    exact hg c s e H
  · exact hf c s e E

theorem charged_sum {I:Type*} [Fintype I] {a:Fin 4} {q:ℤ} (u:I→F)
    (h:∀i,PlaneCharged a q (u i)):PlaneCharged a q (∑i,u i):=by
  classical
  induction (Finset.univ:Finset I) using Finset.induction_on with
  | empty=>simpa using charged_zero a q
  | @insert i t hi IH=>rw [Finset.sum_insert hi];exact charged_add (h i) IH

theorem charged_dirac_term {a:Fin 4} {q:ℤ} {f:F} (H:PlaneCharged a q f) (i:Axis):
    PlaneCharged a q (nullGamma i (D4FluxRaritaActualPolynomialOps.dp i f)):=by
  intro c s e he
  rw [null_apply,coeff_C_mul,dp_apply,coeff_pderiv] at he
  have A:active c i s=true:=by
    by_contra N
    have Z:=coefficient_zero (Bool.eq_false_iff.mpr N)
    rw [Z,Int.cast_zero,zero_mul] at he
    exact he rfl
  have E:(f (!c) (flip i s)).coeff (e+Finsupp.single i 1)≠0:=by
    intro V
    rw [V,zero_mul,mul_zero] at he
    exact he rfl
  have T:=H (!c) (flip i s) (e+Finsupp.single i 1) E
  unfold totalPlane2 at T ⊢
  rw [plane_weight_add] at T
  rw [plane_step c s i a A]
  omega

theorem actual_plane_D {a:Fin 4} {q:ℤ} {f:F} (H:PlaneCharged a q f):
    PlaneCharged a q (nullD f):=
  charged_sum _ (charged_dirac_term H)

theorem charged_slash_term {a:Fin 4} {q:ℤ} {f:F} (H:PlaneCharged a q f) (i:Axis):
    PlaneCharged a q (fun c s=>X i*C (((coefficient c (dual i) s:ℂ)/2))*f (!c) (flip (dual i) s)):=by
  intro c s e he
  change ((X i*C (((coefficient c (dual i) s:ℂ)/2))*f (!c) (flip (dual i) s)).coeff e)≠0 at he
  rw [mul_assoc,coeff_X_mul'] at he
  by_cases E:i∈e.support
  · rw [if_pos E,coeff_C_mul] at he
    have T:active c (dual i) s=true:=by
      by_contra N
      have Z:=coefficient_zero (Bool.eq_false_iff.mpr N)
      rw [Z,Int.cast_zero,zero_div,zero_mul] at he
      exact he rfl
    let d:=e-Finsupp.single i 1
    have D:d+Finsupp.single i 1=e:=Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp E)
    have Z:(f (!c) (flip (dual i) s)).coeff d≠0:=by
      intro A
      change ((coefficient c (dual i) s:ℂ)/2)*((f (!c) (flip (dual i) s)).coeff d)≠0 at he
      rw [A,mul_zero] at he
      exact he rfl
    have R:=H (!c) (flip (dual i) s) d Z
    unfold totalPlane2 at R ⊢
    rw [←D,plane_weight_add,plane_step c s (dual i) a T,dual_plane_weight]
    omega
  · simp [E] at he

theorem actual_plane_slash {a:Fin 4} {q:ℤ} {f:F} (H:PlaneCharged a q f):
    PlaneCharged a q (nullSlash f):=by
  have E:nullSlash f=∑i:Axis,(fun c s=>X i*C (((coefficient c (dual i) s:ℂ)/2))*f (!c) (flip (dual i) s)):=by
    funext c s
    simp [nullSlash,Finset.sum_apply]
  rw [E]
  exact charged_sum _ (charged_slash_term H)

def TorusCharged (q:Fin 4→ℤ) (f:F):Prop:=∀a:Fin 4,PlaneCharged a (q a) f

theorem actual_torus_D {q:Fin 4→ℤ} {f:F} (H:TorusCharged q f):TorusCharged q (nullD f):=
  fun a=>actual_plane_D (H a)
theorem actual_torus_slash {q:Fin 4→ℤ} {f:F} (H:TorusCharged q f):TorusCharged q (nullSlash f):=
  fun a=>actual_plane_slash (H a)

theorem planeMon_sum (e:Axis→₀ℕ):(∑a:Fin 4,planeMonWeight a e)=monoWeight e:=by
  unfold planeMonWeight monoWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.mul_sum,slot_plane_sum]

theorem total_plane_sum (c:Bool) (s:Ket) (e:Axis→₀ℕ):
    (∑a:Fin 4,totalPlane2 a c s e)=2*totalWeight c s e:=by
  unfold totalPlane2 totalWeight
  rw [Finset.sum_add_distrib,←Finset.mul_sum,planeMon_sum,spin_plane_sum]
  ring

end AdS4CFT3.D4FluxActualSpinPlanePolynomialCharge
#print axioms AdS4CFT3.D4FluxActualSpinPlanePolynomialCharge.actual_torus_D
#print axioms AdS4CFT3.D4FluxActualSpinPlanePolynomialCharge.actual_torus_slash
