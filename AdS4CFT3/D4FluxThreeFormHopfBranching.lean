import AdS4CFT3.RankOneBFHaar

/-! # Charge-resolved internal three-form towers on S⁷/ℤₖ

The harmonic branching rule SO(8)→SU(4)×U(1) for [p,0,2,0] and
[p,0,0,2] is the standard representation-theoretic input (Liu–Zhao,
arXiv:1609.02558, Eq. (2.3) and Table 1, with the second tower at KK
level p+2). Each component below is an SU(4) Weyl dimension and an
integer Hopf weight, not a count estimated from low p. A Dynkin label
of −1 on an endpoint means the zero character. The actual finite group
average of these characters is evaluated; it projects nonzero winding
sectors as well as the neutral type-IIA sector. -/
namespace AdS4CFT3.D4FluxThreeFormHopfBranching
open RankOneBF (T ch rootMean mean_character)
structure Row where
  a:ℤ
  b:ℤ
  c:ℤ
  charge:ℤ
  deriving DecidableEq
/-- Weyl dimension polynomial continued to the adjacent Weyl walls. -/
def weyl (a b c:ℚ):ℚ:=(a+1)*(b+1)*(c+1)*(a+b+2)*(b+c+2)*(a+b+c+3)/12
def dim (v:Row):ℚ:=weyl v.a v.b v.c
def light (a c:ℤ) :Fin 6→Row:=![
  ⟨a+1,0,c+1,a-c⟩,⟨a+2,0,c,a-c-2⟩,⟨a,0,c+2,a-c+2⟩,
  ⟨a-1,2,c-1,a-c⟩,⟨a+1,1,c-1,a-c⟩,⟨a-1,1,c+1,a-c⟩]
def heavy (a c:ℤ) :Fin 6→Row:=![
  ⟨a,0,c,a-c⟩,⟨a,0,c,a-c-4⟩,⟨a,0,c,a-c+4⟩,
  ⟨a,2,c,a-c⟩,⟨a,1,c,a-c-2⟩,⟨a,1,c,a-c+2⟩]
def branch (h:Bool) (p i:ℤ):Fin 6→Row:=if h then heavy (p-i) i else light (p-i) i
def ok (v:Row):Prop:=0≤v.a ∧ 0≤v.b ∧ 0≤v.c
theorem wall (h:Bool) (p i:ℕ) (ip:i≤p) (j:Fin 6) (H:¬ok (branch h p i j)):
    dim (branch h p i j)=0 := by
  have G:(i:ℤ)≤p:=by exact_mod_cast ip
  let v:=branch h (p:ℤ) i j
  have bounds: -1≤v.a ∧ 0≤v.b ∧ -1≤v.c:=by
    cases h <;>fin_cases j <;>simp [v,branch,heavy,light,Matrix.cons_val_succ] <;>omega
  change ¬(0≤v.a ∧ 0≤v.b ∧ 0≤v.c) at H
  have E:v.a= -1 ∨v.c= -1:=by omega
  change dim v=0
  rcases E with A|C
  · simp [dim,weyl,A]
  · simp [dim,weyl,C]
theorem positive {v:Row} (H:ok v):0<dim v:=by
  rcases H with ⟨a,b,c⟩
  have A:0≤(v.a:ℚ):=by exact_mod_cast a
  have B:0≤(v.b:ℚ):=by exact_mod_cast b
  have C:0≤(v.c:ℚ):=by exact_mod_cast c
  unfold dim weyl;positivity
theorem physical_nonneg (h:Bool) (p i:ℕ) (ip:i≤p) (j:Fin 6):0≤dim (branch h p i j):=by
  by_cases e:ok (branch h p i j)
  · exact (positive e).le
  · rw [wall h p i ip j e]
def unprojected (h:Bool) (p:ℕ):ℚ:=∑i∈Finset.range (p+1),∑j:Fin 6,dim (branch h p i j)
def projected (k:ℕ) (h:Bool) (p:ℕ):ℚ:=∑i∈Finset.range (p+1),∑j:Fin 6,
  if (k:ℤ)∣(branch h p i j).charge then dim (branch h p i j) else 0
def charged (q:ℤ) (h:Bool) (p:ℕ):ℚ:=∑i∈Finset.range (p+1),∑j:Fin 6,
  if (branch h p i j).charge=q then dim (branch h p i j) else 0
noncomputable def character (h:Bool) (p:ℕ) (z:T):ℂ:=∑i∈Finset.range (p+1),∑j:Fin 6,
  (dim (branch h p i j):ℂ)*ch (branch h p i j).charge z
theorem finite_mean {A:Type*} (S:Finset A) (k:ℕ) (z:T) (F:A→T→ℂ):
    rootMean k z (fun x=>∑a∈S,F a x)=∑a∈S,rootMean k z (F a) := by
  unfold rootMean;rw [Finset.sum_comm,Finset.mul_sum]
theorem constant_mul (k:ℕ) (z:T) (c:ℂ) (f:T→ℂ):
    rootMean k z (fun x=>c*f x)=c*rootMean k z f:=by
  unfold rootMean;rw [←Finset.mul_sum];ring
theorem lens_character (k:ℕ) [NeZero k] (h:Bool) (p:ℕ) (z:T):
    rootMean k z (character h p)=∑i∈Finset.range (p+1),∑j:Fin 6,
      if (k:ℤ)∣(branch h p i j).charge then (dim (branch h p i j):ℂ)*ch (branch h p i j).charge z else 0 := by
  unfold character;rw [finite_mean];apply Finset.sum_congr rfl;intro i _
  rw [finite_mean];apply Finset.sum_congr rfl;intro j _;rw [constant_mul,mean_character];split_ifs <;>simp
theorem multiplicity (k:ℕ) [NeZero k] (h:Bool) (p:ℕ):
    rootMean k 0 (character h p)=(projected k h p:ℂ) := by
  rw [lens_character,projected];push_cast
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
  split_ifs <;>simp [AddCircle.fourier_eval_zero]
theorem support (h:Bool) (p i:ℕ) (ip:i≤p) (j:Fin 6):
    |(branch h p i j).charge|≤(p:ℤ)+(if h then 4 else 2) := by
  have G:(i:ℤ)≤p:=by exact_mod_cast ip
  cases h <;>fin_cases j <;>simp [branch,heavy,light,Matrix.cons_val_succ,abs_le] <;> omega
theorem parity (h:Bool) (p i:ℕ) (j:Fin 6):2∣(branch h p i j).charge-(p:ℤ) := by
  cases h <;>fin_cases j <;>simp [branch,heavy,light,Matrix.cons_val_succ] <;>omega
theorem beyond (k:ℕ) (h:Bool) (p:ℕ) (H:(p:ℤ)+(if h then 4 else 2)<k):
    projected k h p=charged 0 h p := by
  unfold projected charged;apply Finset.sum_congr rfl;intro i hi;apply Finset.sum_congr rfl;intro j _
  have G:=support h p i (by simpa using hi) j
  have K:0<(k:ℤ):=by cases h <;>simp_all <;>omega
  by_cases e:(branch h p i j).charge=0
  · simp [e]
  · have nd:¬(k:ℤ)∣(branch h p i j).charge:=by
      intro D
      have U:(k:ℤ)≤|(branch h p i j).charge|:=Int.le_of_dvd (abs_pos.mpr e) (by rcases le_or_gt 0 (branch h p i j).charge with T|T;simpa [abs_of_nonneg T] using D;simpa [abs_of_neg T] using (dvd_neg.mpr D))
      omega
    simp [e,nd]
theorem even_quotient (k p:ℕ) (K:Even k) (P:Odd p) (h:Bool):projected k h p=0 := by
  obtain ⟨a,A⟩:=K;obtain ⟨b,B⟩:=P
  have E:(2:ℤ)∣(k:ℤ):=by use a;exact_mod_cast (by omega : k=2*a)
  unfold projected;apply Finset.sum_eq_zero;intro i _;apply Finset.sum_eq_zero;intro j _
  rw [if_neg];intro D;have S:=E.trans D;have T:=parity h p i j;omega
theorem full_sphere (h:Bool) (p:ℕ):projected 1 h p=unprojected h p:=by simp [projected,unprojected]
end AdS4CFT3.D4FluxThreeFormHopfBranching
#print axioms AdS4CFT3.D4FluxThreeFormHopfBranching.multiplicity
