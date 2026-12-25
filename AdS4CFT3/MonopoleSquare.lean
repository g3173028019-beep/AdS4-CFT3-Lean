import AdS4CFT3.MonopoleIndex
/-! Complete angular spectrum of the genuine chiral square D₋D₊
on the charged Hilbert space, via its weak equation against every smooth test.
The second, left SU(2) index supplies the exact multiplicity. -/
noncomputable section
namespace AdS4CFT3.MonopoleSquare
open OneLoop.MatrixModes OneLoop.BPS MonopoleWeakCharge MonopoleWeakDirac MonopoleEdgeSpan
open scoped InnerProductSpace
theorem dv_const (i:Fin 3) (c:ℂ) (f:Sm):dv i (c • f)=c • dv i f:=by
  ext q;exact MonopoleHorizontal.dscale c ((sc f).differentiable (by simp) q) i
theorem horiz_const (c:ℂ) (f:Sm):up (c • f)=c • up f ∧ down (c • f)=c • down f:=by
  unfold up down;rw [dv_const,dv_const];constructor <;> module
def sqOp (g:Sm):Sm:=down (up g)
def num (r s:ℕ):ℕ:=(r+1)*s
theorem action (z:ℂ) (r s:ℕ):sqOp (modeSm z r s)=(num r s:ℂ) • modeSm z r s:=by
  rw [sqOp,mode_up,(horiz_const _ _).2,mode_down,smul_smul,Nat.add_one_sub_one]
  cases s with
  | zero=>simp [num]
  | succ s=>simp only [Nat.add_one_sub_one,num,Nat.cast_mul];rw [mul_comm]
theorem symmetric (f g:Sm):inner ℂ (lift (sqOp f)) (lift g)=inner ℂ (lift f) (lift (sqOp g)):=by
  unfold sqOp;rw [(adjoints (up f) g).2,(adjoints f (up g)).1]
def eig (w:ℤ) (a:ℝ):Submodule ℂ Hilb:=sector w ⊓
  { carrier:={v|∀g:Sm,inner ℂ v (lift (sqOp g))=(a:ℂ)*inner ℂ v (lift g)}
    zero_mem':=by simp
    add_mem':=by intro x y hx hy g;rw [inner_add_left,inner_add_left,hx g,hy g,mul_add]
    smul_mem':=by intro c x hx g;rw [inner_smul_left,inner_smul_left,hx g];ring }

theorem actual_eig (z:ℂ) (r s:ℕ):embed (actual z r s)∈eig ((r:ℤ)-s) (num r s):=by
  refine ⟨actual_charge z r s,?_⟩;intro g
  change inner ℂ (lift (modeSm z r s)) (lift (sqOp g))=_
  rw [←symmetric,action,map_smul,inner_smul_left,lift_mode];simp

theorem mismatch {w:ℤ} {a:ℝ} {v:Hilb} (hv:v∈eig w a) (z:ℂ) (r s:ℕ)
    (h:(num r s:ℝ)≠a):inner ℂ v (embed (actual z r s))=0:=by
  have e:=hv.2 (modeSm z r s)
  rw [action,map_smul,inner_smul_right,lift_mode] at e
  have nz:(num r s:ℂ)≠(a:ℂ):=by exact_mod_cast h
  exact (mul_eq_zero.mp (show ((num r s:ℂ)-(a:ℂ))*inner ℂ v (embed (actual z r s))=0 by rw [sub_mul,e,sub_self])).resolve_left (sub_ne_zero.mpr nz)
theorem num_unique {r s i j:ℕ} (hc:(r:ℤ)-s=(i:ℤ)-j) (hm:num r s=num i j):r=i ∧ s=j:=by
  have lt {a b c d:ℕ} (h:a<c) (g:b<d):num a b<num c d:=by
    unfold num;exact (Nat.mul_lt_mul_of_pos_left g (by omega)).trans_le (Nat.mul_le_mul_right d (by omega))
  rcases lt_trichotomy r i with h|h|h
  · exact False.elim ((ne_of_lt (lt h (by omega))) hm)
  · exact ⟨h,by omega⟩
  · exact False.elim ((ne_of_lt (lt h (by omega))) hm.symm)

def row (r s:ℕ):Fin (r+s+1):=⟨r,by omega⟩
theorem exact_block (r s:ℕ):eig ((r:ℤ)-s) (num r s)=block (r+s) (row r s):=by
  let W:=block (r+s) (row r s)
  have sub:W≤eig ((r:ℤ)-s) (num r s):=block_le _ _ (fun z=>by simpa [row] using actual_eig z r s)
  have dis:Wᗮ ⊓ eig ((r:ℤ)-s) (num r s)=⊥:=by
    apply eq_bot_iff.mpr;intro v hv;apply testing_zero;intro z i j
    by_cases hc:(r:ℤ)-s=(i:ℤ)-j
    · by_cases hm:num r s=num i j
      · obtain ⟨rfl,rfl⟩:=num_unique hc hm
        exact (W.mem_orthogonal' v).mp hv.1 _ (by simpa [W,row] using actual_mem (r+s) (row r s) z)
      · exact mismatch hv.2 z i j (by exact_mod_cast Ne.symm hm)
    · exact MonopoleWeakCharge.orthogonal hc hv.2.1 (actual_charge z i j)
  have eq:=Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection sub
  rw [dis,sup_bot_eq] at eq;exact eq.symm
theorem no_other {w:ℤ} {a:ℝ} (h:¬∃r s:ℕ,w=(r:ℤ)-s ∧ a=num r s):eig w a=⊥:=by
  apply eq_bot_iff.mpr;intro v hv;apply testing_zero;intro z r s
  by_cases hc:w=(r:ℤ)-s
  · exact mismatch hv z r s (fun e=>h ⟨r,s,hc,e.symm⟩)
  · exact MonopoleWeakCharge.orthogonal hc hv.1 (actual_charge z r s)
end AdS4CFT3.MonopoleSquare
#print axioms AdS4CFT3.MonopoleSquare.exact_block
#print axioms AdS4CFT3.MonopoleSquare.no_other
