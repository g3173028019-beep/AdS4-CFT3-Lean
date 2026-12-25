import AdS4CFT3.RChargeVertex

/-! # Non-neutral SU(4) components from the free N=8 fields
Reuse the existing rank-one complex Gaussian Wick theorem. This module
contracts one neutral meson, a holomorphic bilinear and an antiholomorphic
bilinear. It does not assume the SO(8) Ward tensor to do the contractions. -/
namespace AdS4CFT3.ChargedGaussian
open RPolarization RChargeVertex MesonGaussian MeasureTheory
open scoped ComplexConjugate
noncomputable section
abbrev Idx := Fin 4
abbrev I3 := Fin 3→Idx
def co (H S T : M4) (I J : I3) := H (J 0) (I 0)*S (I 1) (I 2)*conj (T (J 1) (J 2))
abbrev Z {ι : Type*} [Fintype ι] (u : ι→ℂ) (z : ι×Idx→ℂ) := fun a=>field (flavorRow u a) z
def mixed {ι : Type*} [Fintype ι] (u v w : ι→ℂ) (H S T : M4) (z : ι×Idx→ℂ) :=
  neutralQuad H (Z u z)*plus S (Z v z)*conj (plus T (Z w z))

theorem swap (f : Idx→Idx→Idx→Idx→ℂ) :
    (∑ i,∑ j,∑ k,∑ l,f i j k l)=∑ j,∑ k,∑ l,∑ i,f i j k l := by
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro j _
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro k _;exact Finset.sum_comm

theorem perm6 (F:Idx→Idx→Idx→Idx→Idx→Idx→ℂ) :
    (∑a,∑b,∑c,∑d,∑e,∑f,F a b c d e f)=∑f,∑c,∑d,∑e,∑a,∑b,F a b c d e f := by
  calc
    _=∑f,∑a,∑b,∑c,∑d,∑e,F a b c d e f:=by
      symm
      iterate 4 (rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro _ _)
      exact Finset.sum_comm
    _=_:=by
      apply Finset.sum_congr rfl;intro f _
      have h (a:Idx) := swap (fun b c d e=>F a b c d e f)
      simp_rw [h]
      exact swap _
theorem vtwo {α : Type*} (a b c:α) : (![a,b,c]:Fin 3→α) 2=c:=rfl

set_option maxHeartbeats 400000 in
theorem expand {ι : Type*} [Fintype ι] (u v w : ι→ℂ) (H S T : M4) (z : ι×Idx→ℂ) :
    mixed u v w H S T z=∑ I:I3,∑ J:I3,co H S T I J*
      balance (flavorRows ![u,v,v] I) (flavorRows ![u,w,w] J) z := by
  simp only [mixed,neutralQuad,plus,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,sum_tuple3,
    co,balance,flavorRows,Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    vtwo,Z]
  rw [perm6]
  repeat' (apply Finset.sum_congr rfl;intro _ _)
  ring

def line {ι : Type*} [Fintype ι] (u v : Fin 3→ι→ℂ) (π : Equiv.Perm (Fin 3)) :=
  ∏ r,covariance (u r) (v (π r))
def flavor (H S T : M4) (π : Equiv.Perm (Fin 3)) := ∑ I:I3,co H S T I (I ∘ π.symm)

theorem crossed {ι : Type*} [Fintype ι] (u v : Fin 3→ι→ℂ) (I J : I3) (π : Equiv.Perm (Fin 3)) :
    (∏ r,covariance (flavorRows u I r) (flavorRows v J (π r)))=
      if I ∘ π.symm=J then line u v π else 0 := by
  simp only [flavorRows,flavor_covariance,Fintype.prod_ite_zero,line]
  have eqv : (∀ r,I r=J (π r)) ↔ I ∘ π.symm=J := by
    constructor
    · intro h;funext r;simpa using h (π.symm r)
    · intro h r;simpa using congrFun h (π r)
  simp only [eqv]

theorem pairing {ι : Type*} [Fintype ι] (u v w : ι→ℂ) (H S T : M4) :
    (∫ z,mixed u v w H S T z ∂samples (ι×Idx))=
      ∑ π:Equiv.Perm (Fin 3),flavor H S T π*line ![u,v,v] ![u,w,w] π := by
  let hh (I J:I3) := (balance_integrable (flavorRows ![u,v,v] I) (flavorRows ![u,w,w] J)).const_mul (co H S T I J)
  simp_rw [expand]
  rw [integral_finsetSum _ fun I _=>integrable_finsetSum _ fun J _=>hh I J]
  simp_rw [integral_finsetSum _ fun J _=>hh _ J,integral_const_mul,gaussian_wick,Finset.mul_sum,crossed]
  let E:=line ![u,v,v] ![u,w,w]
  let F (I J:I3) (π:Equiv.Perm (Fin 3)) := co H S T I J*(if I ∘ π.symm=J then E π else 0)
  change (∑ I,∑ J,∑ π,F I J π)=_
  calc
    _=∑ I,∑ π,∑ J,F I J π:=Finset.sum_congr rfl fun _ _=>Finset.sum_comm
    _=∑ π,∑ I,∑ J,F I J π:=Finset.sum_comm
    _=_:=by apply Finset.sum_congr rfl;intro π _;simp [F,E,mul_ite,flavor,Finset.sum_mul]

theorem diag (H S T:M4) (hH:H.trace=0) :
    (∑ a,∑ b,∑ c,H a a*S b c*conj (T b c))=0 := by
  have hh : (∑ a,H a a)=0:=hH
  simp_rw [mul_assoc,←Finset.mul_sum,←Finset.sum_mul,hh,zero_mul]

theorem tr3 (H S T:M4) : (H*(bar T*S)).trace=∑ a,∑ b,∑ c,H a b*conj (T b c)*S c a := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Finset.mul_sum,bar,Matrix.map_apply]
  repeat' (apply Finset.sum_congr rfl;intro _ _)
  ring

theorem fs (H S T : M4) (hH:H.trace=0) (hS:S.IsSymm) (hT:T.IsSymm) :
    flavor H S T 1=0 ∧ flavor H S T s12=0 ∧ flavor H S T s01=(H*(bar T*S)).trace ∧
    flavor H S T s02=(H*(bar T*S)).trace ∧ flavor H S T rot3=(H*(bar T*S)).trace ∧
    flavor H S T rev3=(H*(bar T*S)).trace := by
  have first : (∑ a,∑ b,∑ c, H b a*S b c*conj (T a c))=(H*(bar T*S)).trace := by
    rw [tr3,Finset.sum_comm];apply Finset.sum_congr rfl;intro b _
    apply Finset.sum_congr rfl;intro a _;apply Finset.sum_congr rfl;intro c _
    rw [hS.apply b c];ring
  have last : (∑ a,∑ b,∑ c,H c a*S b c*conj (T a b))=(H*(bar T*S)).trace := by
    rw [tr3]
    symm
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro a _
    rw [Finset.sum_comm];repeat' (apply Finset.sum_congr rfl;intro _ _)
    ring
  simp only [flavor,sum_tuple3]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact diag H S T hH
  · change (∑ a,∑ b,∑ c,H a a*S b c*conj (T c b))=0
    simpa only [hT.apply] using diag H S T hH
  · exact first
  · change (∑ a,∑ b,∑ c,H c a*S b c*conj (T b a))=_
    simpa only [hT.apply] using last
  · exact last
  · change (∑ a,∑ b,∑ c,H b a*S b c*conj (T c a))=_
    simpa only [hT.apply] using first

theorem contraction {ι : Type*} [Fintype ι] (u v w : ι→ℂ) (H S T : M4)
    (hH:H.trace=0) (hS:S.IsSymm) (hT:T.IsSymm) :
    (∫ z,mixed u v w H S T z ∂samples (ι×Idx))=
      4*(H*(bar T*S)).trace*covariance u w*covariance v u*covariance v w := by
  obtain ⟨h1,h12,h01,h02,hr,hr'⟩:=fs H S T hH hS hT
  rw [pairing,sum_perm3,h1,h12,h01,h02,hr,hr']
  have h01' : s01 0=1 ∧ s01 1=0 ∧ s01 2=2:=by decide
  have h02' : s02 0=2 ∧ s02 1=1 ∧ s02 2=0:=by decide
  have hr'': rot3 0=1 ∧ rot3 1=2 ∧ rot3 2=0:=by decide
  have hv' : rev3 0=2 ∧ rev3 1=0 ∧ rev3 2=1:=by decide
  simp only [line,Fin.prod_univ_three,h01'.1,h01'.2.1,h01'.2.2,h02'.1,h02'.2.1,h02'.2.2,hr''.1,hr''.2.1,hr''.2.2,hv'.1,hv'.2.1,hv'.2.2,zero_mul,zero_add,Matrix.cons_val_zero,Matrix.cons_val_one,vtwo]
  ring

theorem separated (p:Triangle) (H:Neutral) (S T:Charged) :
    (∫ z,mixed u₀ (pairData p.toPair) (triData p) H.val S.val T.val z ∂samples (Fin 3×Idx))=
      4*(H.val*(bar T.val*S.val)).trace*
        (green p.x p.y*green p.y p.z*green p.z p.x:ℝ) := by
  obtain ⟨_,h10,h12,_,_,h02⟩:=triangle_gram (green p.x p.y) (green p.y p.z) (green p.z p.x)
  rw [contraction _ _ _ _ _ _ H.traceless S.symm T.symm,pairData,triData,h10,h12,h02]
  push_cast;ring

#print axioms separated
end
end AdS4CFT3.ChargedGaussian
