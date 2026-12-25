import AdS4CFT3.TwistedAllRankRegular
import Mathlib.RingTheory.RootsOfUnity.Complex
/-! # Actual equal-fugacity Bethe roots at every positive level
The earlier homotopy already contains the k-level equation at t=1/k,
up to one common imaginary log shift. Central phases produce distinct
Weyl orbits, not new saddle ansätze. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Complex Finset Set

def levelTime (k:ℕ) (hk:0<k):TwistedContinuation.Interval :=
  ⟨(k:ℝ)⁻¹,inv_nonneg.mpr (Nat.cast_nonneg _),inv_le_one_of_one_le₀ (by exact_mod_cast hk)⟩

def levelShift (k:ℕ):ℂ := -((k:ℂ)-1)*center/(k:ℂ)

def shiftPoint {N:ℕ}(c:ℂ)(w:Point N):Point N :=fun u=>w u+c

theorem shift_dif {N:ℕ}(w:Point N)(c:ℂ)(i j:Fin N):
    dif (shiftPoint c w) i j=dif w i j:=by unfold dif shiftPoint;ring

theorem shift_chamber {N:ℕ}{w:Point N}(h:chamber w)(c:ℂ):chamber (shiftPoint c w):=by
  intro i j;rw [shift_dif];exact h i j

theorem shift_logged {N:ℕ}(k:ℝ)(w:Point N)(c:ℂ)(u:Cartan N):
    logged k (shiftPoint c w) u=logged k w u+(k:ℂ)*c:=by
  rw [log_row,log_row];have e:row (shiftPoint c w) u=row w u:=by cases u <;>simp [row,shift_dif]
  rw [e];unfold shiftPoint;ring

theorem level_logged {N k:ℕ}(hk:0<k){w:Point N}(S:State (levelTime k hk) w)(u:Cartan N):
    logged k w u=(canonical u:ℂ)*period+((k:ℂ)-1)*center:=by
  have kn:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  have kr:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  have e:=congrFun S.2 u
  change field ((k:ℝ)⁻¹) w u=goal ((k:ℝ)⁻¹) u at e
  rw [scaled_field (inv_ne_zero kr)] at e
  rw [one_div,inv_inv] at e
  simp only [goal,Complex.ofReal_inv,Complex.ofReal_natCast] at e
  calc
    logged k w u=(k:ℂ)*((k:ℂ)⁻¹*logged k w u):=by rw [←mul_assoc,mul_inv_cancel₀ kn,one_mul]
    _=_:=by rw [e];field_simp [kn];ring

theorem level_label {N k:ℕ}(hk:0<k){w:Point N}(S:State (levelTime k hk) w):
    label k (shiftPoint (levelShift k) w) canonical:=by
  intro u;rw [shift_logged,level_logged hk S u]
  have kn:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  simp only [levelShift,Complex.ofReal_natCast];field_simp [kn];unfold period;ring

theorem level_solution {N k:ℕ}(hk:0<k){w:Point N}(S:State (levelTime k hk) w):
    hol (shiftPoint (levelShift k) w)∈solutionSet N k:=
  (exponentiation_iff k (shift_chamber S.1 _)).mpr ⟨canonical,level_label hk S⟩

theorem level_exists (N k:ℕ)(hk:0<k):∃!v:Point N,chamber v ∧ label k v canonical ∧ hol v∈solutionSet N k:=by
  obtain ⟨w,S⟩:=every_stage N (levelTime k hk)
  exact ⟨_,⟨shift_chamber S.1 _,level_label hk S,level_solution hk S⟩,fun v h=>unique_with_label hk h.1 (shift_chamber S.1 _) h.2.1 (level_label hk S)⟩


/-- Every original low holonomy is strictly in the left half-plane. -/
theorem level_low_negative {N:ℕ}{t:ℝ}{w:Point N}(S:State t w)(i:Fin N):
    (hol w (low i)).re<0:=by
  have a:=angles S i
  have lp:Real.pi/2<(w (low i)).im:=by unfold apart at a;linarith [a.1,Real.pi_pos]
  have up:(w (low i)).im<Real.pi+Real.pi/2:=by unfold apart at a;linarith [a.2,Real.pi_pos]
  unfold hol;rw [Complex.exp_re]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (Real.cos_neg_of_pi_div_two_lt_of_lt lp up)

theorem level_sum_nonzero {N:ℕ}(hN:0<N){t:ℝ}{w:Point N}(S:State t w):
    (∑i:Fin N,hol w (low i))≠0:=by
  have e:(∑i:Fin N,hol w (low i)).re<0:=by
    rw [Complex.re_sum]
    exact Finset.sum_neg (fun i _=>level_low_negative S i) ⟨⟨0,hN⟩,mem_univ _⟩
  intro eq;rw [eq,Complex.zero_re] at e;exact lt_irrefl _ e

theorem level_shift_sum_nonzero {N k:ℕ}(hN:0<N){t:ℝ}{w:Point N}(S:State t w):
    (∑i:Fin N,hol (shiftPoint (levelShift k) w) (low i))≠0:=by
  simp only [hol,shiftPoint,Complex.exp_add]
  rw [←Finset.sum_mul]
  exact mul_ne_zero (level_sum_nonzero hN S) (Complex.exp_ne_zero _)

def centerRotate {N:ℕ}(ζ:ℂ)(z:Point N):Point N:=fun u=>ζ*z u

theorem rotate_solution {N k:ℕ}{z:Point N}(sol:z∈solutionSet N k){ζ:ℂ}(nz:ζ≠0)(pow:ζ^k=1):
    centerRotate ζ z∈solutionSet N k:=by
  have rat(i j:Fin N):centerRotate ζ z (high j)/centerRotate ζ z (low i)=z (high j)/z (low i):=by
    unfold centerRotate;exact mul_div_mul_left _ _ nz
  intro u
  cases u with
  | inl i=>
    change centerRotate ζ z (low i)^k*(∏ j,FiniteBethe.hyper (centerRotate ζ z (high j)/centerRotate ζ z (low i)))=1
    simp_rw [rat]
    change (ζ*z (low i))^k*(∏ j,FiniteBethe.hyper (z (high j)/z (low i)))=1
    rw [mul_pow,pow,one_mul]
    exact sol (low i)
  | inr j=>
    change centerRotate ζ z (high j)^k*(∏ i,FiniteBethe.hyper (centerRotate ζ z (high j)/centerRotate ζ z (low i)))=1
    simp_rw [rat]
    change (ζ*z (high j))^k*(∏ i,FiniteBethe.hyper (z (high j)/z (low i)))=1
    rw [mul_pow,pow,one_mul]
    exact sol (high j)

theorem rotate_sum {N:ℕ}(ζ:ℂ)(z:Point N)(g:Weyl N):
    ∑i:Fin N,act g (centerRotate ζ z) (low i)=ζ*(∑i:Fin N,z (low i)):=by
  change (∑i:Fin N,ζ*z (low (g.1 i)))=_
  rw [←Finset.mul_sum,Equiv.sum_comp g.1 (fun i:Fin N=>z (low i))]

theorem distinct_rotations {N:ℕ}{z:Point N}(h:(∑i:Fin N,z (low i))≠0){ζ η:ℂ}
    {g q:Weyl N}(eq:act g (centerRotate ζ z)=act q (centerRotate η z)):ζ=η:=by
  have e:=congrArg (fun p:Point N=>∑i:Fin N,p (low i)) eq
  rw [rotate_sum,rotate_sum] at e
  exact mul_right_cancel₀ h e

theorem level_distinct_roots (N k:ℕ)(hN:0<N)(hk:0<k):
    ∃ z:rootsOfUnity k ℂ→Point N,(∀a,z a∈solutionSet N k) ∧
      ∀a b,∀g q:Weyl N,act g (z a)=act q (z b)→a=b:=by
  obtain ⟨w,S⟩:=every_stage N (levelTime k hk)
  let v:=hol (shiftPoint (levelShift k) w)
  refine ⟨fun ζ=>centerRotate (ζ.val:ℂ) v,?_,?_⟩
  · intro a;apply rotate_solution (level_solution hk S) (Units.ne_zero a.val)
    exact congrArg (fun u:ℂˣ=>(u:ℂ)) a.property
  · intro a b g q eq
    apply Subtype.ext
    apply Units.ext
    exact distinct_rotations (level_shift_sum_nonzero hN S) eq

#print axioms level_exists
#print axioms level_distinct_roots
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
