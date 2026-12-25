import AdS4CFT3.HopfFlavor

/-! Classify the geometric ambient-linear round Killing fields which
descend to a positive standard lens. At k>2 commuting with the finite
deck generator forces complex linearity, and the metric condition is
exactly skew-Hermiticity of the resulting four-by-four matrix. -/
noncomputable section
namespace AdS4CFT3.LensUnitary
open HopfClifford BivectorLift SphereSpinConnection SphereKillingCurrent HopfFlavor Matrix
open scoped ComplexConjugate
abbrev Map := Vec→ₗ[ℝ]Vec
abbrev CMat := Matrix Slot Slot ℂ
def Skew (A : Map) := ∀ x y,dot (A x) y+dot x (A y)=0
def Deck (k : ℕ) (A : Map) := ∀ g : ABJM.residual k,∀ x,A (rotate g.val x)=rotate g.val (A x)
def ComplexLinear (A : Map) := ∀ x,A (hopf x)=hopf (A x)

theorem circle_decomp (g : Circle) (x : Vec) : rotate g x=(g:ℂ).re • x+(g:ℂ).im • hopf x := by
  funext ⟨j,b⟩;cases b <;> simp [rotate,hopf,Pi.add_apply,Pi.smul_apply] <;> ring

private theorem nonreal {k : ℕ} (hk : 2<k) : ∃ g:ABJM.residual k,(g.val:ℂ).im≠0 := by
  let t:=2*Real.pi/(k:ℝ)
  have hkt : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have ht : 0<t := by dsimp [t];positivity
  have ht' : t<Real.pi := by
    apply (div_lt_iff₀ hkt).mpr
    have h : (2:ℝ)<k := by exact_mod_cast hk
    nlinarith only [mul_pos (sub_pos.mpr h) Real.pi_pos]
  refine ⟨⟨Circle.exp t,(ABJM.residual_angles (by omega) t).mpr ⟨1,by simp [t]⟩⟩,?_⟩
  simpa only [Circle.coe_exp,Complex.exp_ofReal_mul_I_im] using (Real.sin_pos_of_pos_of_lt_pi ht ht').ne'

theorem deck_iff {k : ℕ} (hk : 2<k) (A : Map) : Deck k A ↔ ComplexLinear A := by
  constructor
  · intro hg x;obtain ⟨g,him⟩:=nonreal hk
    have hh:=hg g x
    rw [circle_decomp,circle_decomp,map_add,map_smul,map_smul] at hh
    have e:=add_left_cancel hh
    funext i;exact (mul_left_cancel₀ him) (congrFun e i)
  · intro hh g x;simp only [circle_decomp,map_add,map_smul,hh x]

private theorem basis_ext (A B : Map) (he : ∀ i,A (unit i)=B (unit i)) : A=B := by
  apply LinearMap.ext;intro x;rw [←unit_expansion x];simp only [map_sum,map_smul,he]

theorem skew_iff (A : Map) : Skew A ↔ ∀ i j,A (unit i) j= -(A (unit j) i) := by
  constructor
  · intro h i j;have hh:=h (unit i) (unit j)
    rw [dot_unit,show dot (unit i) (A (unit j))=dot (A (unit j)) (unit i) by simp [dot,mul_comm],dot_unit] at hh;linarith
  · intro h x y
    have ex (z : Vec) (j : Axis) : A z j=∑ i,z i*A (unit i) j := by
      have e:=congrArg (fun v=>A v j) (unit_expansion z)
      simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using e.symm
    simp only [dot,ex x,ex y,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm (f:=fun j i=>x i*A (unit i) j*y j),←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero;intro i _;rw [←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero;intro j _;rw [h i j];ring

def realify (Z : CMat) : Map where
  toFun x a := if a.2 then ∑ j, ((Z a.1 j).im*x (j,false)+(Z a.1 j).re*x (j,true))
               else ∑ j, ((Z a.1 j).re*x (j,false)-(Z a.1 j).im*x (j,true))
  map_add' x y := by
    funext ⟨j,b⟩;cases b <;> simp only [Pi.add_apply,Bool.false_eq_true,if_false,if_true,←Finset.sum_add_distrib]
    all_goals apply Finset.sum_congr rfl;intro i _;ring
  map_smul' t x := by
    funext ⟨j,b⟩;cases b <;> simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Bool.false_eq_true,if_false,if_true,Finset.mul_sum]
    all_goals apply Finset.sum_congr rfl;intro i _;ring

def coeff (A : Map) : CMat := fun i j=> ⟨A (unit (j,false)) (i,false),A (unit (j,false)) (i,true)⟩

theorem entries (Z : CMat) (i j : Slot) (s t : Bool) :
    realify Z (unit (j,s)) (i,t)=
      if s then (if t then (Z i j).re else -(Z i j).im)
      else (if t then (Z i j).im else (Z i j).re) := by
  cases s <;> cases t <;> simp [realify,unit,Pi.single_apply,mul_ite,Finset.sum_neg_distrib]

theorem coeff_realify (Z : CMat) : coeff (realify Z)=Z := by
  ext i j <;> simp [coeff,entries]

theorem realify_injective : Function.Injective realify := fun x y h=>
  (coeff_realify x).symm.trans ((congrArg coeff h).trans (coeff_realify y))

theorem realify_complex (Z : CMat) : ComplexLinear (realify Z) := by
  intro x;funext ⟨i,b⟩
  cases b <;> simp only [realify,hopf,LinearMap.coe_mk,AddHom.coe_mk,Bool.false_eq_true,if_false,if_true,←Finset.sum_neg_distrib]
  all_goals apply Finset.sum_congr rfl;intro j _;ring

private theorem hopf_unit (j : Slot) : hopf (unit (j,false))=unit (j,true) := by
  funext ⟨i,t⟩;cases t <;> simp [hopf,unit,Pi.single_apply]

theorem realify_coeff (A : Map) (hc : ComplexLinear A) : realify (coeff A)=A := by
  apply basis_ext;rintro ⟨j,s⟩;funext ⟨i,t⟩
  rw [entries];cases s <;> cases t
  · rfl
  · rfl
  · have e:=congrFun (hc (unit (j,false))) (i,false)
    rw [hopf_unit] at e;exact e.symm
  · have e:=congrFun (hc (unit (j,false))) (i,true)
    rw [hopf_unit] at e;exact e.symm

theorem skew_hermitian (Z : CMat) : Skew (realify Z) ↔ Z.conjTranspose= -Z := by
  rw [skew_iff];constructor
  · intro h;ext i j;apply Complex.ext
    · simpa [Matrix.conjTranspose_apply,entries] using h (i,false) (j,false)
    · have hi:=h (i,true) (j,false)
      simp only [entries,if_true,Bool.false_eq_true,if_false] at hi
      simp only [Matrix.conjTranspose_apply,Matrix.neg_apply,Complex.neg_im,Complex.star_def,Complex.conj_im]
      linarith
  · intro h
    have re (i j : Slot) := congrArg Complex.re (congrFun (congrFun h j) i)
    have im (i j : Slot) := congrArg Complex.im (congrFun (congrFun h j) i)
    simp only [Matrix.conjTranspose_apply,Matrix.neg_apply,Complex.neg_re,Complex.neg_im,
      Complex.star_def,Complex.conj_re,Complex.conj_im] at re im
    rintro ⟨j,s⟩ ⟨i,t⟩
    cases s <;> cases t <;> simp only [entries,if_true,Bool.false_eq_true,if_false,neg_neg] <;> first | exact re i j | linarith only [im i j]

/-- Exactly the skew-Hermitian u(4) matrices, with a unique complex
matrix for each commuting infinitesimal round isometry. -/
theorem centralizer {k : ℕ} (hk : 2<k) (A : Map) :
    Skew A ∧ Deck k A ↔ ∃! Z : CMat,Z.conjTranspose= -Z ∧ realify Z=A := by
  constructor
  · rintro ⟨hs,hc⟩;have hA:=realify_coeff A ((deck_iff hk A).mp hc)
    exact ⟨coeff A,⟨(skew_hermitian _).mp (hA.symm ▸ hs),hA⟩,fun Z hZ=>realify_injective (hZ.2.trans hA.symm)⟩
  · rintro ⟨Z,⟨hz,rfl⟩,_⟩
    exact ⟨(skew_hermitian _).mpr hz,(deck_iff hk _).mpr (realify_complex Z)⟩

theorem trace_realify (Z : CMat) : traceHopf (realify Z)=Z.trace.im := by
  change (∑ j:Slot, realify Z (unit (j,false)) (j,true))=_
  simp [entries,Matrix.trace,Complex.im_sum]

end AdS4CFT3.LensUnitary
#print axioms AdS4CFT3.LensUnitary.centralizer
