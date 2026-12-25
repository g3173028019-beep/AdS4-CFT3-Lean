import AdS4CFT3.AdSSpinInfinitesimal
import AdS4CFT3.MajoranaGeometry
/-! Lorentzian active Kosmann action on the physical AdS Killing
parameters. The tangent skew spin motion preserves the normal, covers
the projected derivative of K=L A n, and preserves the symplectic spin
metric. Subtracting the actual spin connection recovers the external
osp matrix with the same active convention as on the lens. -/
noncomputable section
namespace AdS4CFT3.AdSKosmann
open Geometry GravitinoClifford AdSSymplectic AdSSpinConnection AdSKillingCurrent
open AdSSpinInfinitesimal Orthosymplectic Matrix
def tangential (M : RMat) (n : Ambient) := M+(1/2:ℝ) • effective n (generator M n)
def tangVec (M : RMat) (n x : Ambient) : Ambient :=
  generator M x+(-B (generator M n) x) • n+B n x • generator M n

theorem gamma_comm (u v x : Ambient) :
    comm (slash u*slash v) (slash x)=(2*B v x) • slash u-(2*B u x) • slash v := by
  calc _=slash u*(slash v*slash x+slash x*slash v)-(slash u*slash x+slash x*slash u)*slash v := by unfold AdSSpinInfinitesimal.comm;noncomm_ring
       _=_ := by rw [ambient_Clifford,ambient_Clifford,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]

theorem covers_tang (M : RMat) (hM : IsSymplecticLie M) (n x : Ambient) :
    comm (tangential M n) (slash x)=slash (tangVec M n x) := by
  change R (slash x) (M+(1/2:ℝ) • effective n (generator M n))=_
  rw [map_add,map_smul];change comm M (slash x)+(1/2:ℝ) • R (slash x) (-(slash n*slash (generator M n)))=_
  rw [map_neg];change comm M (slash x)+(1/2:ℝ) • -(comm (slash n*slash (generator M n)) (slash x))=_
  rw [covers M hM,gamma_comm,tangVec,slash_add,slash_add,slash_smul,slash_smul]
  ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul];ring

theorem preserves_normal (M : RMat) (hM : IsSymplecticLie M) (n : Ambient) (hn : B n n= -1) :
    comm (tangential M n) (slash n)=0 := by
  rw [covers_tang M hM,tangVec,hn,B_symmetric (generator M n) n,tangent_field,neg_zero,
    zero_smul,add_zero,neg_one_smul,add_neg_cancel];simp [slash]

theorem projected_derivative (L : ℝ) (hL : L≠0) (M : RMat) (n x : Ambient) (hx : B n x=0) :
    tangVec M n x=projected L n x (L • generator M n) (generator M x) := by
  have hs : B x (L • generator M n)=L*B x (generator M n) := by
    simpa only [one_smul,one_mul] using B_smul 1 L x (generator M n)
  simp only [tangVec,hx,zero_smul,add_zero,projected,hs,mul_div_cancel_left₀ _ hL,
    B_symmetric x (generator M n)]

theorem actual_K_derivative (L : ℝ) (hL : L≠0) (M : RMat) {n : ℝ→Ambient} {t : ℝ} {x : Ambient}
    (hd : HasDerivAt n (L⁻¹ • x) t) : HasDerivAt (fun s=>L • generator M (n s)) (generator M x) t := by
  let F:Ambient→L[ℝ]Ambient := LinearMap.toContinuousLinearMap (L • generator M)
  have he:=F.hasFDerivAt.comp_hasDerivAt t hd
  change HasDerivAt (fun s=>L • generator M (n s)) (L • generator M (L⁻¹ • x)) t at he
  simpa only [map_smul,smul_smul,mul_inv_cancel₀ hL,one_smul] using he

theorem tangent_spin (M : RMat) (hM : IsSymplecticLie M) (n x : Ambient) (hn : B n n= -1) :
    comm (tangential M n) (effective n x)=effective n (tangVec M n x) := by
  let T:=tangential M n
  have he:comm T (slash n)=0:=preserves_normal M hM n hn
  have hx:comm T (slash x)=slash (tangVec M n x):=covers_tang M hM n x
  calc _= -((comm T (slash n))*slash x+slash n*comm T (slash x)) := by
         change comm T (-(slash n*slash x))=_
         unfold AdSSpinInfinitesimal.comm;noncomm_ring
       _=_ := by rw [he,hx,Matrix.zero_mul,zero_add];rfl

theorem symplectic (M : RMat) (hM : IsSymplecticLie M) (n : Ambient) : IsSymplecticLie (tangential M n) := by
  let E:=effective n (generator M n)
  have hh : (Ω*E).transpose=Ω*E := MajoranaGeometry.external_symmetry n _ (tangent_field M n)
  rw [Matrix.transpose_mul,omega_skew,Matrix.mul_neg] at hh
  have he : E.transpose*Ω+Ω*E=0 := by rw [←hh,add_neg_cancel]
  change M.transpose*Ω+Ω*M=0 at hM
  change (M+(1/2:ℝ) • E).transpose*Ω+Ω*(M+(1/2:ℝ) • E)=0
  rw [Matrix.transpose_add,Matrix.transpose_smul,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul]
  linear_combination (norm := module) hM + (1/2:ℝ) • he

def active (L : ℝ) (n : Ambient) (M : RMat) (v vd : S4) : S4 :=
  tangential M n *ᵥ v-(vd+term L n (L • generator M n) *ᵥ v)

theorem active_formula (L : ℝ) (hL : L≠0) (n : Ambient) (M : RMat) (v vd : S4) :
    active L n M v vd=M *ᵥ v-vd := by
  have e : term L n (L • generator M n)=(1/2:ℝ) • effective n (generator M n) := by
    simp only [term,effective,slash_smul,Matrix.mul_smul,←smul_neg,smul_smul]
    congr 1;field_simp
  rw [active,e,tangential,Matrix.add_mulVec];abel

theorem external_even_odd {ι : Type*} [Fintype ι] (L : ℝ) (hL : L≠0) (n : Ambient)
    (Q P : Odd ι) (v : S4) : active L n (ad Q P) v 0=ad Q P *ᵥ v := by
  rw [active_formula L hL,sub_zero]
end AdS4CFT3.AdSKosmann
#print axioms AdS4CFT3.AdSKosmann.tangent_spin
#print axioms AdS4CFT3.AdSKosmann.external_even_odd
