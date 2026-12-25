import AdS4CFT3.MellinOddKKAllDepthPolarizedAdjacent
/-!
# Strict physical scalar Einstein–R⁴ tree Gram at every nontrivial odd shell

Use the actual independent Einstein spectrum in every charge,
the original R⁴ contact vertex and the same positive free Gram
norm. The two outer physical charges are strictly independent
for every m≥1. Consequently the polarized quadratic energy
is strictly positive definite and its Schur complement is
strictly positive; this is a true all-depth tree statement.
The mixed RR bulk loop entry is not equated to the tree entry
without the independent optical equality at the given shell.
-/
namespace AdS4CFT3.MellinOddKKAllDepthPolarizedTreeGram
open Finset
open MellinOddKKFiniteTwistCutFrame (contact free gravity loop tree)
open MellinOddKKAllDepthPolarizedAdjacent (E independent contact_ne)
noncomputable section

def einstein (m:ℕ):ℚ:=∑b∈range (m+1),E m b^2/free m b

def mixed (m:ℕ):ℚ:=∑b∈range (m+1),E m b*contact m b/free m b

def contactSquare (m:ℕ):ℚ:=∑b∈range (m+1),contact m b^2/free m b

def energy (m:ℕ) (u v:ℚ):ℚ:=
    ∑b∈range (m+1),(u*E m b+v*contact m b)^2/free m b

theorem free_pos (m b:ℕ) (B:b ≤ m):0<free m b:=by
  rw [←MellinOddKKSpinningFreeNorm.scalar m b]
  exact MellinOddRRAllOddTreeCutPositive.norm_pos m b B 0

theorem expansion (m:ℕ) (u v:ℚ):
    energy m u v=u^2*einstein m+2*u*v*mixed m+v^2*contactSquare m:=by
  unfold energy einstein mixed contactSquare
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro b _
  ring

theorem mixed_actual (m:ℕ):
    mixed m=∑b∈range (m+1),tree (fun c q=>MellinOddKKChargeReadout.spectrum (2*(c:ℚ)+3) q 0) m b:=by
  unfold mixed E tree
  rfl

theorem contact_pos (m:ℕ):0<contactSquare m:=by
  unfold contactSquare
  apply sum_pos
  · intro b B
    exact div_pos (sq_pos_of_ne_zero (contact_ne _ _)) (free_pos m b (by have:=mem_range.mp B;omega))
  · exact ⟨0,mem_range.mpr (by omega)⟩

private theorem nonzero_pair (a b c d u v:ℚ) (D:a*d≠b*c) (C:c≠0)
    (H:u≠0∨v≠0):u*a+v*c≠0∨u*b+v*d≠0:=by
  by_contra N
  push_neg at N
  have T:u*(a*d-b*c)=0:=by linear_combination d*N.1-c*N.2
  have U:u=0:=(mul_eq_zero.mp T).resolve_right (sub_ne_zero.mpr D)
  have V:v=0:=by
    have Z:=N.1
    rw [U,zero_mul,zero_add] at Z
    exact (mul_eq_zero.mp Z).resolve_right C
  exact H.elim (fun e=>e U) (fun e=>e V)

theorem nonzero_channels (n:ℕ) (u v:ℚ) (H:u≠0∨v≠0):
    u*E (n+1) n+v*contact (n+1) n≠0∨
      u*E (n+1) (n+1)+v*contact (n+1) (n+1)≠0:=
  nonzero_pair _ _ _ _ u v (independent n) (contact_ne _ _) H

theorem energy_pos {m:ℕ} (M:0 < m) (u v:ℚ) (H:u≠0∨v≠0):0<energy m u v:=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero M.ne'
  unfold energy
  apply sum_pos' (fun b B=>div_nonneg (sq_nonneg _) (free_pos _ _ (by have:=mem_range.mp B;omega)).le)
  obtain N|L:=nonzero_channels n u v H
  · exact ⟨n,mem_range.mpr (by omega),div_pos (sq_pos_of_ne_zero N) (free_pos _ _ (by omega))⟩
  · exact ⟨n+1,mem_range.mpr (by omega),div_pos (sq_pos_of_ne_zero L) (free_pos _ _ (by omega))⟩

def determinant (m:ℕ):ℚ:=einstein m*contactSquare m-(mixed m)^2

theorem schur (m:ℕ) (u v:ℚ):
    energy m u v=contactSquare m*(v+u*mixed m/contactSquare m)^2+
      u^2*(determinant m/contactSquare m):=by
  rw [expansion];unfold determinant
  field_simp [(contact_pos m).ne'] <;> ring

theorem determinant_pos {m:ℕ} (M:0 < m):0<determinant m:=by
  have H:=energy_pos M 1 (-mixed m/contactSquare m) (Or.inl (by norm_num))
  rw [schur] at H
  have E:-mixed m/contactSquare m+1*mixed m/contactSquare m=0:=by ring
  rw [E,zero_pow (by omega:2≠0),mul_zero,zero_add,one_pow,one_mul] at H
  exact (div_pos_iff_of_pos_right (contact_pos m)).mp H

theorem physical_mixed_gap {m:ℕ} (M:0 < m) (Match:mixed m=loop m):
    0<einstein m*contactSquare m-(loop m)^2:=by
  rw [←Match]
  exact determinant_pos M

/-- The actual independent Einstein-square scalar cut has the
odd double-discontinuity factor two. This is the original
scalar free Gram norm, not the physical spin-one norm. -/
theorem rr_scalar (m:ℕ):
    MellinOddRRAllOddTreeCut.prediction m 0=2*einstein m:=by
  unfold MellinOddRRAllOddTreeCut.prediction einstein
  congr 1
  apply sum_congr rfl
  intro b _
  rw [Nat.mul_zero,MellinOddKKSpinningFreeNorm.scalar]
  rfl

/-- The two independently inverted bulk entries may replace the
tree entries only at a shell where their actual optical equalities
have been established. The positive R⁴ tree-square remains the
original scalar charge sum. -/
theorem bulk_gap {m:ℕ} (M:0 < m)
    (RR:MellinOddRRAllOddPrimaryRecurrence.solve m 0=MellinOddRRAllOddTreeCut.prediction m 0)
    (Mixed:mixed m=loop m):
    0<(MellinOddRRAllOddPrimaryRecurrence.solve m 0/2)*contactSquare m-(loop m)^2:=by
  rw [RR,rr_scalar,show (2*einstein m)/2=einstein m by ring]
  exact physical_mixed_gap M Mixed

#print axioms bulk_gap
#print axioms determinant_pos
#print axioms physical_mixed_gap
end
end AdS4CFT3.MellinOddKKAllDepthPolarizedTreeGram
