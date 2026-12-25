import AdS4CFT3.MellinProtectedAllTaylorBarnes
/-!
# The finite Barnes transform needed by every tensor of the local R⁴ vertex

A polynomial insertion is evaluated in Horner order inside the
absolute vertical integral. Multiplication by y sends a normalized
moment F(n) to (n+1)F(n+1)−nF(n). Applying this identity up to the
physical polynomial degree four suffices for all six tensor channels.
-/
namespace AdS4CFT3.MellinR4HarmonicMomentTransform
open MeasureTheory
open MellinProtectedScalarBarnesMoments (y shifted shifted_abs shifted_value)
open MellinProtectedR4SemishortAmputation (wave hyper)
noncomputable section

def eval : List ℚ→ℂ→ℂ
  | [],_=>0
  | x::xs,z=>(x:ℂ)+z*eval xs z

def jet : List ℚ→ℕ→ℝ
  | [],_=>0
  | a::as,n=>(a:ℝ)/((n:ℝ)+1)+((n:ℝ)+1)*jet as (n+1)-(n:ℝ)*jet as n

def trace (a:List ℚ) (n:ℕ) (ξ:ℝ):ℂ:=eval a (y ξ)*shifted n ξ

theorem exact_integral (a:List ℚ):∀n,Integrable (trace a n) ∧
    (∫ξ,trace a n ξ)=(n.factorial:ℂ)*(jet a n:ℂ):=by
  induction a with
  | nil=>intro n;simp [trace,eval,jet]
  | cons a as ih=>
    intro n
    have A:=ih n
    have B:=ih (n+1)
    have C:Integrable (fun ξ=>(a:ℂ)*shifted n ξ):=(shifted_abs n).const_mul _
    have D:Integrable (fun ξ=>(n:ℂ)*trace as n ξ):=A.1.const_mul _
    have H (ξ:ℝ):trace (a::as) n ξ=(a:ℂ)*shifted n ξ+trace as (n+1) ξ-(n:ℂ)*trace as n ξ:=by
      unfold trace
      rw [eval,MellinProtectedAllTaylorBarnes.recur];ring
    simp_rw [H]
    refine ⟨(C.add B.1).sub D,?_⟩
    rw [integral_sub (f:=fun ξ=>(a:ℂ)*shifted n ξ+trace as (n+1) ξ) (g:=fun ξ=>(n:ℂ)*trace as n ξ)
      (C.add B.1) D,integral_add C B.1]
    simp_rw [integral_const_mul]
    rw [A.2,B.2,shifted_value,jet,Nat.factorial_succ]
    push_cast
    ring

/-- Contact polynomials normalized so that the Barnes transform of
each is a single bosonic collinear spin J. -/
inductive Spin | scalar | vector | tensor | three | four
  deriving DecidableEq

def degree : Spin→ℕ | .scalar=>0 | .vector=>1 | .tensor=>2 | .three=>3 | .four=>4
def den : Spin→ℝ | .scalar=>1 | .vector=>6 | .tensor=>30 | .three=>140 | .four=>630

def coefficients : Spin→List ℚ
  | .scalar=>[1]
  | .vector=>[1,-2]
  | .tensor=>[1,-3,3]
  | .three=>[1,-11/3,5,-10/3]
  | .four=>[1,-25/6,85/12,-35/6,35/12]

def falling (x:ℝ):ℕ→ℝ |0=>1 | k+1=>falling x k*(x-k)
def rising (x:ℝ):ℕ→ℝ |0=>1 | k+1=>rising x k*(x+k)
def rationalHead (j n:ℕ):ℝ:=falling n j/rising ((n:ℝ)+1) (j+1)

theorem five_integrals (j:Spin) (n:ℕ):
    jet (coefficients j) n=rationalHead (degree j) n:=by
  cases j <;> simp only [degree,coefficients,jet,rationalHead,falling,rising] <;>
    push_cast <;> field_simp <;> ring

theorem rational_zeros (j:ℕ) (n:ℕ) (h:n<j):rationalHead j n=0:=by
  have F:∀k,n<k→falling n k=0:=by
    intro k
    induction k with
    | zero=>omega
    | succ k ih=>
      intro H
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ H) with E|E
      · rw [←E,falling,sub_self,mul_zero]
      · rw [falling,ih E,zero_mul]
  rw [rationalHead,F _ h,zero_div]

/-- Relative channel head at its first nonzero Taylor order. -/
theorem initial (j:Spin):rationalHead (degree j) (degree j)=1/den j:=by
  cases j <;> norm_num [degree,den,rationalHead,falling,rising]

theorem shift (j:Spin) (m:ℕ):
    rationalHead (degree j) (degree j+m+1)=
      rationalHead (degree j) (degree j+m)*
      (((degree j:ℝ)+(m:ℝ)+1)^2/((2*(degree j:ℝ)+m+2)*((m:ℝ)+1))):=by
  cases j <;> simp only [degree,rationalHead,falling,rising] <;> push_cast <;> field_simp <;> ring

theorem spin_spectrum (j:Spin) (n:ℕ):
    jet (coefficients j) n=wave (degree j) n/den j:=by
  rw [five_integrals]
  by_cases h:degree j≤n
  · obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le h
    rw [wave,if_pos (by omega),Nat.add_sub_cancel_left]
    induction m with
    | zero=>simpa [hyper] using initial j
    | succ m ih=>rw [show degree j+(m+1)=degree j+m+1 by omega,shift,ih,hyper];ring
  · rw [rational_zeros _ _ (Nat.lt_of_not_ge h),wave,if_neg h,zero_div]

theorem projected (j:Spin) (n:ℕ):
    (∫ξ,trace (coefficients j) n ξ)=(n.factorial:ℂ)*((wave (degree j) n/den j:ℝ):ℂ):=by
  rw [(exact_integral _ _).2,spin_spectrum]

#print axioms exact_integral
#print axioms projected
end
end AdS4CFT3.MellinR4HarmonicMomentTransform
