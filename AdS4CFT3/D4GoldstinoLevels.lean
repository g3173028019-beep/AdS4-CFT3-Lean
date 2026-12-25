import AdS4CFT3.D4GoldstinoBundle
/-! Bottom/top level of the holomorphic Goldstino orbit quantization.
Signed degree is treated on the punctured cone; no regularity at its tip
and no algebro-geometric vanishing or Borel–Weil theorem is assumed. -/
noncomputable section
namespace AdS4CFT3.D4GoldstinoLevels
open DibaryonSections ProjectiveHolomorphic
def signed (d:ℤ) (f:C4→ℂ):Prop:=
 DifferentiableOn ℂ f {0}ᶜ ∧ ∀(a:ℂ) (x:C4),a≠0→x≠0→f (a • x)=a^d*f x
theorem nonneg (n:ℕ) (f:C4→ℂ):signed (n:ℤ) f ↔ Punctured n f:=by simp [signed,Punctured]
def other (i:Fin 4):C4:=fun j=>if j=i then 0 else 1
theorem other_ne (i:Fin 4):other i≠0:=by
 intro h
 have e:=congrFun h (i+1)
 have k:i+1≠i:=by fin_cases i <;> decide
 simpa [other,k] using e
theorem negative {r:ℕ} (hr:0<r) {f:C4→ℂ} (h:signed (-(r:ℤ)) f):
 ∀x≠0,f x=0:=by
 intro x hx
 obtain ⟨i,hi⟩:∃i,x i≠0:=by by_contra! h;exact hx (funext h)
 let g:C4→ℂ:=fun y=>y i^r*f y
 have G:Punctured 0 g:=by
  refine ⟨((differentiable_apply i).differentiableOn.pow _).mul h.1,?_⟩
  intro a y ha hy
  simp only [g,Pi.smul_apply,smul_eq_mul,mul_pow,h.2 a y ha hy,zpow_neg,zpow_natCast,pow_zero,one_mul]
  field_simp [ha]
 have c:=degree_zero G x (other i) hx (other_ne i)
 change x i^r*f x=(other i i)^r*f (other i) at c
 simpa [other,zero_pow hr.ne',hi] using c
def sections (d:ℤ):Submodule ℂ (NZ→ℂ) where
 carrier:={g | ∃f:C4→ℂ,signed d f ∧ ∀v:NZ,f v.val=g v}
 zero_mem':=⟨0,⟨differentiableOn_const _,by simp⟩,fun _=>rfl⟩
 add_mem':=by
  rintro g h ⟨f,F,fg⟩ ⟨q,Q,qh⟩
  refine ⟨f+q,⟨F.1.add Q.1,?_⟩,fun v=>congrArg₂ (·+·) (fg v) (qh v)⟩
  intro a v ha hv;simp only [Pi.add_apply,F.2 _ _ ha hv,Q.2 _ _ ha hv,mul_add]
 smul_mem':=by
  rintro c g ⟨f,F,fg⟩
  refine ⟨fun x=>c*f x,⟨(differentiableOn_const _).mul F.1,?_⟩,fun v=>congrArg (c*·) (fg v)⟩
  intro a v ha hv;simp only [F.2 _ _ ha hv];ring
theorem nat_sections (n:ℕ):sections (n:ℤ)=sectionSpace n:=by
 ext g;change (∃f, signed (n:ℤ) f ∧ _) ↔ (∃f,Punctured n f ∧ _)
 simp_rw [nonneg]
theorem neg_sections (n:ℕ) (hn:0<n):sections (-(n:ℤ))=⊥:=by
 rw [eq_bot_iff];rintro g ⟨f,F,fg⟩;change g=0
 funext x;exact (fg x).symm.trans (negative hn F x.val x.property)
theorem ranks (N:ℕ):Module.finrank ℂ (sections (N:ℤ))=(N+3).choose 3 ∧
 Module.finrank ℂ (sections ((N:ℤ)-4))=(N-1).choose 3:=by
 have posRank (m:ℕ):Module.finrank ℂ (sections (m:ℤ))=(m+3).choose 3:=by
  rw [nat_sections,←(equivalence m).finrank_eq,ABJM.four_variable_homogeneous_rank]
 refine ⟨posRank N,?_⟩
 by_cases h:4≤N
 · rw [show (N:ℤ)-4=((N-4:ℕ):ℤ) by omega,posRank,show N-4+3=N-1 by omega]
 · have q:(N:ℤ)-4= -((4-N:ℕ):ℤ):=by omega
   rw [q,neg_sections _ (by omega),Nat.choose_eq_zero_of_lt (by omega : N-1<3)];simp
end AdS4CFT3.D4GoldstinoLevels
#print axioms AdS4CFT3.D4GoldstinoLevels.negative
#print axioms AdS4CFT3.D4GoldstinoLevels.ranks
