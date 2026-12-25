import AdS4CFT3.ChiralAngularBlocks
/-! # Conserved magnetic-weight doublets of the finite spin–orbit operator
The product basis is independent of the block definition: diagonal S₃/cartan
terms and the raising/lowering nearest-neighbour entries are specified
directly. An explicit permutation conjugates that matrix to the proved blocks.
-/
noncomputable section
namespace AdS4CFT3.OneLoop.Angular
open Matrix
abbrev Raw (l:ℕ) := Fin 2 × Fin (l+1)
abbrev Channels (l:ℕ) := Fin 2 ⊕ (Fin 2×Fin l)
def productSpinOrbit (l : ℕ) (α β γ : ℂ) : Matrix (Raw l) (Raw l) ℂ :=
  Matrix.of fun a b =>
    if a.1=b.1 then
      if a.2=b.2 then (if a.1=0 then (1:ℂ) else -1)*(α*(magnetic l a.2:ℂ)+β)+γ else 0
    else if a.1=0 then
      if a.2.val+1=b.2.val then α*(b.2.val:ℂ) else 0
    else if a.2.val=b.2.val+1 then α*((l:ℂ)-b.2.val) else 0

def unpack {l:ℕ} : Channels l → Raw l
  | .inl e => if e=0 then (0,Fin.last l) else (1,0)
  | .inr (s,q) => if s=0 then (0,q.castSucc) else (1,q.succ)
def pack {l:ℕ} (y:Raw l) : Channels l :=
  if y.1=0 then if h : y.2.val<l then .inr (0,⟨y.2.val,h⟩) else .inl 0
  else if h0 : y.2.val=0 then .inl 1 else .inr (1,⟨y.2.val-1,by have := y.2.isLt;omega⟩)
theorem pack_unpack {l:ℕ} (x : Channels l) : pack (unpack x)=x := by
  rcases x with e|⟨s,q⟩
  · fin_cases e <;> simp [pack,unpack]
  · fin_cases s <;> simp [pack,unpack,q.isLt]
theorem unpack_pack {l:ℕ} (y : Raw l) : unpack (pack y)=y := by
  rcases y with ⟨s,q⟩;fin_cases s
  · by_cases h:q.val<l
    · simp [pack,unpack,h]
    · have hq : q=Fin.last l := Fin.ext (by have := q.isLt;dsimp;omega)
      subst q;simp [pack,unpack]
  · by_cases h:q.val=0
    · have hq : q=(0:Fin (l+1)) := Fin.ext h
      subst q;simp [pack,unpack]
    · have h1 : (1:Fin 2)≠0 := by decide
      change unpack (pack ((1:Fin 2),q))=((1:Fin 2),q)
      simp [pack,unpack,h,h1]
      apply Fin.ext;dsimp;omega
def channelsEquiv (l : ℕ) : Channels l ≃ Raw l :=
  ⟨unpack,pack,pack_unpack,unpack_pack⟩

private theorem cast_ne_last {l:ℕ} (q:Fin l) : q.castSucc≠Fin.last l := by
  intro h;have hv := congrArg Fin.val h;simpa using q.isLt.ne hv
private theorem last_ne_cast {l:ℕ} (q:Fin l) : Fin.last l≠q.castSucc := (cast_ne_last q).symm

theorem in_channels (l : ℕ) (α β γ : ℂ) :
    (productSpinOrbit l α β γ).submatrix (channelsEquiv l) (channelsEquiv l) =
      fermionTotal l α β γ := by
  ext u v
  change productSpinOrbit l α β γ (unpack u) (unpack v) = _
  rcases u with i|⟨s,q⟩ <;> rcases v with j|⟨t,r⟩
  · fin_cases i <;> fin_cases j <;>
      simp [unpack,productSpinOrbit,fermionTotal,Matrix.diagonal_apply,edge0,edge1,magnetic] <;> ring
  · fin_cases i <;> fin_cases t <;>
      simp [unpack,productSpinOrbit,fermionTotal,last_ne_cast,cast_ne_last,Fin.succ_ne_zero,
        Ne.symm (Fin.succ_ne_zero r),r.isLt.ne,r.isLt.ne']
  · fin_cases s <;> fin_cases j <;>
      simp [unpack,productSpinOrbit,fermionTotal,last_ne_cast,cast_ne_last,Fin.succ_ne_zero,
        Ne.symm (Fin.succ_ne_zero q),q.isLt.ne,q.isLt.ne']
  · by_cases he : q=r
    · subst r;fin_cases s <;> fin_cases t <;>
        simp [unpack,productSpinOrbit,fermionTotal,Matrix.blockDiagonal_apply_eq,doublet,magnetic] <;> ring
    · have hn : q.val≠r.val := fun h => he (Fin.ext h)
      fin_cases s <;> fin_cases t <;>
        simp [unpack,productSpinOrbit,fermionTotal,Matrix.blockDiagonal_apply,he,hn] <;>
        first | omega | (intro h;exact (hn (by omega)).elim)
theorem productBasis_det (l : ℕ) (α β γ : ℂ) :
    (productSpinOrbit l α β γ).det=(fermionTotal l α β γ).det := by
  rw [←in_channels,Matrix.det_submatrix_equiv_self]
theorem product_basis_chiral_shell (u : ℝ) (l : ℕ) :
    ((productSpinOrbit l (-2) (1-(1/2:ℂ)) (-1-(u:ℂ)*Complex.I)).det/
      (bosonTotal l (1/2) u).det)^(l+1) =
      AdS4CFT3.OneLoop.chiralFactorC ((u:ℂ)*Complex.I) l := by
  rw [productBasis_det]
  simpa [fermionChiral] using chiral_shell_from_matrices u l
#print axioms product_basis_chiral_shell
end AdS4CFT3.OneLoop.Angular
