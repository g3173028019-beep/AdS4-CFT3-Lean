import AdS4CFT3.D4FluxElevenDimensionalKKFields

/-! # Refined, all-level polarization identity before the M-theory circle quotient

When all fifteen SO(8) families are restricted to the Hopf circle, the
individual characters differ from scalar harmonics. Their *helicity-weighted*
sum at each level, separately for bosons and for fermions, does factor:
the degree-n scalar harmonic times 32(z²+2+z⁻²). The computation below
acts on arbitrary probe values of the Weyl numerator, so it retains all
charges simultaneously. The massless shortenings and the exceptional
endpoints n=0 and n=1 are included rather than extrapolated. -/
namespace AdS4CFT3.D4FluxAllSpinPolarizationNumerator
open D4FluxElevenDimensionalKKFields (Family table fermion allowed helicities)
def offsets (s:Family):Fin 4→ℤ:=![2*s.d+2*s.b+s.c+s.shift+6,2*s.b+s.c+s.shift+4,s.c+s.shift+2,s.shift-s.c]
/-- The confluent Vandermonde minor for λᵢ = n+uᵢ, with the vacuum cofactor normalization. -/
def cofactor (n:ℚ) (a b c:ℤ):ℚ:=
  ((a:ℚ)-b)*(2*n+a+b)*((a:ℚ)-c)*(2*n+a+c)*((b:ℚ)-c)*(2*n+b+c)/768
def response (n:ℚ) (s:Family) (T:ℤ→ℚ):ℚ:=
  let u:=offsets s
  cofactor n (u 1) (u 2) (u 3)*T (u 0)-
  cofactor n (u 0) (u 2) (u 3)*T (u 1)+
  cofactor n (u 0) (u 1) (u 3)*T (u 2)-
  cofactor n (u 0) (u 1) (u 2)*T (u 3)
def shifted (T:ℤ→ℚ) (d:ℤ):ℚ:=32*(T (d-2)+2*T d+T (d+2))
def generic (n:ℚ) (isF:Bool) (T:ℤ→ℚ):ℚ:=∑j:Fin 15,
  if fermion (table j)=isF then ((table j).spin2+1:ℚ)*response n (table j) T else 0
def physical (n:ℕ) (isF:Bool) (T:ℤ→ℚ):ℚ:=∑j:Fin 15,
  if allowed n (table j) ∧fermion (table j)=isF then (helicities n (table j):ℚ)*response n (table j) T else 0
set_option maxHeartbeats 1000000 in
theorem polynomial (n:ℚ) (f:Bool) (T:ℤ→ℚ):generic n f T=response n (table 0) (shifted T) := by
  cases f <;>norm_num [generic,Fin.sum_univ_succ,table,fermion,response,offsets,cofactor,shifted,Matrix.cons_val_succ] <;>ring
theorem beyond (n:ℕ) (f:Bool) (T:ℤ→ℚ) (N:2≤n):physical n f T=generic n f T := by
  unfold physical generic;apply Finset.sum_congr rfl;intro j _
  have a:allowed n (table j):=(D4FluxElevenDimensionalKKFields.cutoff j).trans N
  have e:n≠0:=by omega
  simp [a,helicities,e]
set_option maxHeartbeats 550000 in
theorem massless (f:Bool) (T:ℤ→ℚ) (H:T (-2)=T 2):physical 0 f T=response 0 (table 0) (shifted T) := by
  cases f <;>norm_num [physical,Fin.sum_univ_succ,table,fermion,helicities,allowed,response,offsets,cofactor,shifted,Matrix.cons_val_succ,H] <;>ring
set_option maxHeartbeats 550000 in
theorem first (f:Bool) (T:ℤ→ℚ) (H:T (-2)=T 0):physical 1 f T=response 1 (table 0) (shifted T) := by
  cases f <;>norm_num [physical,Fin.sum_univ_succ,table,fermion,helicities,allowed,response,offsets,cofactor,shifted,Matrix.cons_val_succ,H] <;>ring
theorem complete (n:ℕ) (f:Bool) (T:ℤ→ℚ) (symmetric:∀v,T (-2*(n:ℤ)-v)=T v):
    physical n f T=response n (table 0) (shifted T) := by
  cases n with
  | zero=>apply massless;simpa using symmetric 2
  | succ n=>cases n with
    | zero=>apply first;simpa using symmetric 0
    | succ n=>rw [beyond _ _ _ (by omega),polynomial]
theorem cancellation (n:ℕ) (T:ℤ→ℚ) (symmetric:∀v,T (-2*(n:ℤ)-v)=T v):
    physical n true T=physical n false T:=by rw [complete n true T symmetric,complete n false T symmetric]
end AdS4CFT3.D4FluxAllSpinPolarizationNumerator
#print axioms AdS4CFT3.D4FluxAllSpinPolarizationNumerator.complete
