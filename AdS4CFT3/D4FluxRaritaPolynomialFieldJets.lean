import AdS4CFT3.D4FluxRaritaActualPolynomialOps
import AdS4CFT3.D4FluxRaritaPolynomialGrades
import AdS4CFT3.D4FluxRaritaTangencySecondJet

/-! # Evaluation of actual homogeneous tangent-monogenic polynomials

A polynomial in the eight ambient coordinates with true Fock spinor
coefficients produces its first and second jets by evaluating the
actual pderivs. Its homogeneous Euler equation and monogenic
equation imply the local jet conditions. Differentiating the single
polynomial identity Σ x_i W_i=0 gives both tangency jet conditions.
Consequently every such polynomial realizes the two unprojected
intrinsic eigen-equations on the round sphere at its own degree.
No existence/completeness statement about other smooth fields is
used in the differential calculation. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaPolynomialFieldJets
open D4FluxRaritaActualPolynomialOps
open D4FluxRaritaPolynomialGrades (mono hom)
open D4FluxRaritaWeylCliffordAlgebra (D Euler tangency D_apply Euler_apply)
open D4FluxAmbientSphereCliffordSplit (Axis X unit full)
abbrev Spin:=Bool→D4FluxEightCliffordChiralRealization.Ket→ℂ
def G (i:Axis):Spin→ₗ[ℂ] Spin where
  toFun f c:=D4FluxEightCliffordChiralRealization.G c i (f (!c))
  map_add' f g:=by funext c;simp [map_add]
  map_smul' r f:=by funext c;simp [map_smul]
theorem G_full:full G:=by
  intro i j f
  funext c
  change D4FluxEightCliffordChiralRealization.G c i
    (D4FluxEightCliffordChiralRealization.G (!c) j (f (!(!c))))+
    D4FluxEightCliffordChiralRealization.G c j
    (D4FluxEightCliffordChiralRealization.G (!c) i (f (!(!c))))=_
  rw [Bool.not_not,D4FluxEightCliffordChiralRealization.mixed]
  split <;>rfl
theorem valX (n:X) (i:Axis) (f:F):
    value n (actual.X i f)=n i • value n f:=by
  funext c b;exact value_x n i f c b
theorem valGamma (n:X) (i:Axis) (f:F):
    value n (actual.Γ i f)=G i (value n f):=by
  funext c b;exact value_gp n i f c b

def evaluate (n:X):F→ₗ[ℂ] Spin where
  toFun:=value n
  map_add':=value_add n
  map_smul':=value_smul n
theorem evaluate_X (n:X) (i:Axis) (f:F):evaluate n (actual.X i f)=n i • evaluate n f:=valX n i f
theorem evaluate_Gamma (n:X) (i:Axis) (f:F):
    evaluate n (actual.Γ i f)=G i (evaluate n f):=valGamma n i f

theorem deriv_tangency (i:Axis) (w:Axis→F):
    actual.deriv i (tangency actual w)=w i+∑j,actual.X j (actual.deriv i (w j)):=by
  simp only [tangency,map_sum,actual.dX,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj;simp [Ne.symm hj]
  · simp
theorem deriv2_tangency (i j:Axis) (w:Axis→F):
    actual.deriv i (actual.deriv j (tangency actual w))=
      actual.deriv i (w j)+actual.deriv j (w i)+
      ∑a,actual.X a (actual.deriv i (actual.deriv j (w a))):=by
  rw [deriv_tangency j]
  simp only [map_add,map_sum,actual.dX,Finset.sum_add_distrib]
  have H:(∑a:Axis,if i=a then actual.deriv j (w a) else 0)=actual.deriv j (w i):=by
    rw [Finset.sum_eq_single i];simp
    · intro a _ ha;simp [Ne.symm ha]
    · simp
  rw [H]
  abel

def data (p:ℕ) (w:Axis→F) (h:∀a,mono actual (p:ℂ) (w a))
    (ht:tangency actual w=0) (n:X):D4FluxRaritaHomogeneousSphereJets.Data G n p where
  w a:=evaluate n (w a)
  J i a:=evaluate n (actual.deriv i (w a))
  euler a:=by
    have H:Euler actual (w a)=(p:ℂ) • w a:=(h a).1
    have E:=congrArg (evaluate n) H
    simpa only [Euler_apply,map_sum,evaluate_X,map_smul] using E
  monogenic a:=by
    have E:=congrArg (evaluate n) (h a).2
    simpa only [D_apply,map_sum,evaluate_Gamma,map_zero] using E
  tangent:=by
    have E:=congrArg (evaluate n) ht
    simpa only [tangency,map_sum,evaluate_X,map_zero] using E
  tangent_d i:=by
    have E:=congrArg (evaluate n) (congrArg (actual.deriv i) ht)
    rw [deriv_tangency,map_zero,map_add,map_zero,map_sum] at E
    simp only [evaluate_X] at E
    exact eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact E)

def hessian (p:ℕ) (w:Axis→F) (h:∀a,mono actual (p:ℂ) (w a))
    (ht:tangency actual w=0) (n:X):
    D4FluxRaritaTangencySecondJet.Hessian (data p w h ht n) where
  K i j a:=evaluate n (actual.deriv i (actual.deriv j (w a)))
  symmetric i j a:=by rw [actual.dd i j]
  diff_monogenic j a:=by
    have e:=congrArg (actual.deriv j) (h a).2
    rw [D_apply,map_sum,map_zero] at e
    simp only [actual.dΓ] at e
    have E:=congrArg (evaluate n) e
    simpa only [map_sum,evaluate_Gamma,map_zero] using E
  diff_tangent i j:=by
    have E:=congrArg (evaluate n) (congrArg (actual.deriv i) (congrArg (actual.deriv j) ht))
    rw [deriv2_tangency,map_zero,map_zero,map_zero] at E
    simp only [map_add,map_sum,evaluate_X] at E
    change evaluate n (actual.deriv i (w j))+evaluate n (actual.deriv j (w i))+
      (∑a,n a • evaluate n (actual.deriv i (actual.deriv j (w a))))=0
    exact E

theorem actual_negative (p:ℕ) (w:Axis→F) (h:∀a,mono actual (p:ℂ) (w a))
    (ht:tangency actual w=0) (n:X) (hn:unit n):
    let d:=data p w h ht n
    (∑i,D4FluxAmbientSphereCliffordSplit.intrinsic G n i (d.w i))=0 ∧
    D4FluxRaritaHomogeneousSphereJets.sphereDiv d=0 ∧
    ∀a,D4FluxRaritaHomogeneousSphereJets.sphereD d a= -((p:ℂ)+7/2) • d.w a:=
  D4FluxRaritaTangencySecondJet.physical_negative (hessian p w h ht n) G_full hn
theorem actual_positive (p:ℕ) (w:Axis→F) (h:∀a,mono actual (p:ℂ) (w a))
    (ht:tangency actual w=0) (n:X) (hn:unit n):
    let d:=data p w h ht n
    (∑i,D4FluxAmbientSphereCliffordSplit.intrinsic G n i
      (D4FluxAmbientSphereCliffordSplit.normal G n (d.w i)))=0 ∧
    (∑i,D4FluxRaritaHomogeneousSphereJets.conjugateJet d i i)=0 ∧
    ∀a,(∑i,D4FluxAmbientSphereCliffordSplit.intrinsic G n i
      (D4FluxRaritaHomogeneousSphereJets.conjugateJet d i a))=
      ((p:ℂ)+7/2) • D4FluxAmbientSphereCliffordSplit.normal G n (d.w a):=
  D4FluxRaritaTangencySecondJet.physical_positive (hessian p w h ht n) G_full hn
end AdS4CFT3.D4FluxRaritaPolynomialFieldJets
#print axioms AdS4CFT3.D4FluxRaritaPolynomialFieldJets.actual_negative
#print axioms AdS4CFT3.D4FluxRaritaPolynomialFieldJets.actual_positive
