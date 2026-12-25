import AdS4CFT3.RChargeVertex

/-! # Polynomial charge selection in the existing finite Gaussian sample law
This is the U(1) projection needed to assemble the charged and neutral SU(4)
components of the same SO(8) correlator. We use the established monomial
moments directly; no new Gaussian construction or Wick axiom is introduced. -/
namespace AdS4CFT3.FieldPolynomial
open MesonGaussian MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*} [Fintype ι]
abbrev F (ι:Type*) := (ι→ℂ)→ℂ
inductive Poly (ι:Type*) [Fintype ι] : F ι→Prop where
  | mono (p q:ι→ℕ) : Poly ι (multi p q)
  | scale (c:ℂ) {f} : Poly ι f→Poly ι (fun z=>c*f z)
  | add {f g} : Poly ι f→Poly ι g→Poly ι (fun z=>f z+g z)

theorem intg {f:F ι} (h:Poly ι f) : Integrable f (samples ι) := by
  induction h with
  | mono p q=>exact multi_integrable _ _
  | scale c _ ih=>exact ih.const_mul _
  | add _ _ ih ih'=>exact ih.add ih'

theorem oneP : Poly ι (fun _=>1) := by
  convert (Poly.mono (ι:=ι) 0 0) using 1;funext z;simp [multi,scalar]
theorem constP (c:ℂ) : Poly ι (fun _=>c) := by simpa using (Poly.scale c (oneP (ι:=ι)))

theorem mul {f g:F ι} (h:Poly ι f) (hg:Poly ι g) : Poly ι (fun z=>f z*g z) := by
  induction h with
  | mono p q=>
    induction hg with
    | mono r s=>
      convert (Poly.mono (ι:=ι) (p+r) (q+s)) using 1
      funext z;simp [multi,scalar,pow_add,Finset.prod_mul_distrib];ring
    | scale c _ ih=>simpa only [mul_left_comm] using Poly.scale c ih
    | add _ _ ih ih'=>simpa only [mul_add] using Poly.add ih ih'
  | scale c _ ih=>simpa only [mul_assoc] using Poly.scale c ih
  | add _ _ ih ih'=>simpa only [add_mul] using Poly.add ih ih'

theorem conjugate {f:F ι} (h:Poly ι f) : Poly ι (fun z=>conj (f z)) := by
  induction h with
  | mono p q=>
    convert Poly.mono (ι:=ι) q p using 1
    funext z;simp [multi,scalar,map_prod,map_mul,mul_comm]
  | scale c _ ih=>simpa only [map_mul] using Poly.scale (conj c) ih
  | add _ _ ih ih'=>simpa only [map_add] using Poly.add ih ih'

theorem sumP {α:Type*} (s:Finset α) (f:α→F ι) (h:∀i∈s,Poly ι (f i)) :
    Poly ι (fun z=>∑i∈s,f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using constP (ι:=ι) 0
  | insert a s ha ih=>
    simp only [Finset.sum_insert ha]
    exact Poly.add (h _ (Finset.mem_insert_self _ _)) (ih fun i hi=>h i (Finset.mem_insert_of_mem hi))

theorem coord (i:ι) : Poly ι (fun z=>z i) := by
  classical
  let p (j:ι) : ℕ:=if j=i then 1 else 0
  convert Poly.mono (ι:=ι) p 0 using 1
  funext z;simp [multi,scalar,p,apply_ite]

theorem fieldP (u:ι→ℂ) : Poly ι (field u) :=
  sumP Finset.univ _ fun i _=>Poly.scale _ (coord i)

def rotate (t:Circle) (z:ι→ℂ) := fun i=>(t:ℂ)*z i

theorem multi_rot (t:Circle) (p q:ι→ℕ) (z:ι→ℂ) :
    multi p q (rotate t z)=(∏ i,scalar (p i) (q i) (t:ℂ))*multi p q z := by
  simp [multi,scalar,rotate,mul_pow,Finset.prod_mul_distrib];ring

theorem invariant {f:F ι} (hf:Poly ι f) (t:Circle) :
    (∫ z,f (rotate t z) ∂samples ι)=∫ z,f z ∂samples ι := by
  induction hf with
  | mono p q=>
    simp_rw [multi_rot,integral_const_mul,multi_moment]
    split_ifs with h
    · subst q
      have hh (n:ℕ) : scalar n n (t:ℂ)=1 := by
        rw [scalar,map_pow,←mul_pow,Complex.mul_conj'];simp
      simp [hh]
    · simp
  | scale c hp ih=>simp only [integral_const_mul,ih]
  | @add f g hp hq i j=>
    have repl {v : F ι} (hv:Poly ι v) : Poly ι (fun z=>v (rotate t z)) := by
      induction hv with
      | mono p q=>simpa only [multi_rot] using Poly.scale (∏ i,scalar (p i) (q i) (t:ℂ)) (Poly.mono p q)
      | scale c _ ih=>exact Poly.scale _ ih
      | add _ _ ih ih'=>exact Poly.add ih ih'
    rw [integral_add (intg (repl hp)) (intg (repl hq)),integral_add (intg hp) (intg hq),i,j]

/-- Actual polynomial Gaussian expectations carrying nonzero total U(1) charge vanish. -/
theorem selection {f:F ι} (hf:Poly ι f) {q:ℤ} (hq:q≠0)
    (hp:∀ (t:Circle) z,f (rotate t z)=(t:ℂ)^q*f z) : (∫ z,f z ∂samples ι)=0 := by
  by_contra hn
  apply hq
  apply (ABJM.Hilbert.circle_character_zero_iff _).mp
  intro t
  have h:=invariant hf t
  simp_rw [hp,integral_const_mul] at h
  exact mul_right_cancel₀ hn (h.trans (one_mul _).symm)

#print axioms selection
end
end AdS4CFT3.FieldPolynomial
