import Mathlib

/-! # The complete propagating round M2 Kaluza–Klein field content

Input: the standard linearized OSp(8|4) spectrum of eleven-dimensional
supergravity on AdS₄×S⁷, in triality convention 8_v=[1000] for the
embedding coordinates and 8_s=[0001] for the preserved spinors. The
fifteen field families, their conformal energies and allowed initial levels
are the physical spectrum input from Liu–Zhao, arXiv:1609.02558, Table 1
(SO(8) columns). They are not inferred from the ABJM index.

From these irreps we compute the actual number of propagating on-shell
polarizations. The three shortened conserved fields at n=0 keep two
helicities, not 2j+1. At EVERY level, separately before any orbifold,
bosons and fermions give 128 times the degree-n scalar harmonic dimension.
This is a per-level degree-of-freedom statement, not an interacting OPE
or an equality of determinants with boundary or ghost modes. -/
namespace AdS4CFT3.D4FluxElevenDimensionalKKFields
structure Label where
  a:ℤ
  b:ℤ
  c:ℤ
  d:ℤ
  deriving DecidableEq
structure Family where
  shift:ℤ
  b:ℤ
  c:ℤ
  d:ℤ
  start:ℕ
  spin2:ℕ
  energyShift:ℕ
  deriving DecidableEq
/-- Ordered by spin: graviton; two gravitini; three vectors; four spinors;
metric/flux scalar, internal three-form, TT scalar, opposite three-form, breathing. -/
def table :Fin 15→Family:=![
  ⟨0,0,0,0,0,4,6⟩,
  ⟨0,0,0,1,0,3,5⟩,⟨-1,0,1,0,1,3,7⟩,
  ⟨0,1,0,0,0,2,4⟩,⟨-1,0,1,1,1,2,6⟩,⟨-2,1,0,0,2,2,8⟩,
  ⟨1,0,1,0,0,1,3⟩,⟨-1,1,1,0,1,1,5⟩,⟨-2,1,0,1,2,1,7⟩,⟨-2,0,0,1,2,1,9⟩,
  ⟨2,0,0,0,0,0,2⟩,⟨0,0,2,0,0,0,4⟩,
  ⟨-2,2,0,0,2,0,6⟩,⟨-2,0,0,2,2,0,8⟩,⟨-2,0,0,0,2,0,10⟩]
def primary (n:ℕ) (s:Family):Label:=⟨(n:ℤ)+s.shift,s.b,s.c,s.d⟩
def energy (n:ℕ) (s:Family):ℚ:=((n:ℚ)+s.energyShift)/2
def spin (s:Family):ℚ:=(s.spin2:ℚ)/2
def allowed (n:ℕ) (s:Family):Prop:=s.start≤n
instance (n:ℕ) (s:Family):Decidable (allowed n s):=inferInstanceAs (Decidable (s.start≤n))
def dimension (a b c d:ℚ):ℚ:=(a+1)*(b+1)*(c+1)*(d+1)*(a+b+2)*(b+c+2)*(b+d+2)*
  (a+b+c+3)*(a+b+d+3)*(b+c+d+3)*(a+b+c+d+4)*(a+2*b+c+d+5)/4320
def degeneracy (w:Label):ℚ:=dimension w.a w.b w.c w.d
def helicities (n:ℕ) (f:Family):ℕ:=if n=0 ∧ 2≤f.spin2 then 2 else f.spin2+1
def fermion (s:Family):Bool:=s.spin2%2==1
def polarizations (n:ℕ) (s:Family):ℚ:=if allowed n s then (helicities n s:ℚ)*degeneracy (primary n s) else 0
def fields (n:ℕ) (f:Bool):ℚ:=∑j:Fin 15,if fermion (table j)=f then polarizations n (table j) else 0
def sphereHarmonic (n:ℚ):ℚ:=(n+1)*(n+2)*(n+3)^2*(n+4)*(n+5)/360
theorem triality (a b c d:ℚ):dimension a b c d=dimension d b c a:=by unfold dimension;ring
theorem scalar_harmonic (n:ℚ):dimension n 0 0 0=sphereHarmonic n:=by unfold dimension sphereHarmonic;ring
theorem dominant (j:Fin 15) (n:ℕ):allowed n (table j) ↔0≤(primary n (table j)).a := by
  fin_cases j <;>simp [allowed,primary,table,Matrix.cons_val_succ] <;>omega
theorem cutoff (j:Fin 15):(table j).start≤2:=by fin_cases j <;>decide
theorem conserved (n:ℕ) (j:Fin 15) (A:allowed n (table j)) (J:2≤(table j).spin2):
    energy n (table j)=spin (table j)+1 ↔n=0 := by
  have L:(table j).spin2+2≤(table j).energyShift:=by fin_cases j <;>decide
  constructor
  · intro e
    have H:((table j).spin2:ℚ)+2≤(table j).energyShift:=by exact_mod_cast L
    have N:(n:ℚ)=0:=by unfold energy spin at e;linarith [Nat.cast_nonneg (α:=ℚ) n]
    exact_mod_cast N
  · rintro rfl;fin_cases j <;>norm_num [allowed,table,Matrix.cons_val_succ,energy,spin] at *
theorem lowest (f:Bool):fields 0 f=128:=by
  cases f <;>norm_num [fields,Fin.sum_univ_succ,table,Matrix.cons_val_succ,polarizations,allowed,helicities,degeneracy,dimension,primary,fermion]
theorem next (f:Bool):fields 1 f=1024:=by
  cases f <;>norm_num [fields,Fin.sum_univ_succ,table,Matrix.cons_val_succ,polarizations,allowed,helicities,degeneracy,dimension,primary,fermion]
set_option maxHeartbeats 1200000 in
theorem massive (n:ℕ) (f:Bool):fields (n+2) f=128*sphereHarmonic (n+2) := by
  have e (j:Fin 15):allowed (n+2) (table j):=(cutoff j).trans (by omega)
  cases f <;>simp only [fields,polarizations,e,ite_true] <;>simp only [helicities,Nat.add_eq_zero_iff,and_false,ite_false,degeneracy,
    primary,Fin.sum_univ_succ,table,Matrix.cons_val_succ,fermion,dimension,sphereHarmonic] <;>norm_num <;>push_cast <;>ring
theorem complete (n:ℕ) (f:Bool):fields n f=128*sphereHarmonic n := by
  cases n with
  | zero=>rw [lowest];norm_num [sphereHarmonic]
  | succ n=>cases n with
    | zero=>rw [next];norm_num [sphereHarmonic]
    | succ n=>convert massive n f using 1 <;>push_cast <;>ring
theorem paired (n:ℕ):fields n true=fields n false:=by rw [complete,complete]
/-- Twice the first orthogonal highest weight after the triality exchanging
the vector node and the even spinor node; hence the maximal |Hopf charge|. -/
def chargeBound (w:Label):ℤ:=w.a+2*w.b+w.c+2*w.d
theorem hopf_parity (n:ℕ) (j:Fin 15):2∣chargeBound (primary n (table j))-(n:ℤ):=by
  fin_cases j <;>simp [chargeBound,primary,table,Matrix.cons_val_succ] <;>omega
end AdS4CFT3.D4FluxElevenDimensionalKKFields
#print axioms AdS4CFT3.D4FluxElevenDimensionalKKFields.complete
