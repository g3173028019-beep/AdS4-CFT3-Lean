import AdS4CFT3.D4FluxAbelianFirstIndexCharacter
import Mathlib.Data.Finsupp.Fintype

/-! # Complete finite energy shell of the abelian superconformal index

Unlike a scalar Hilbert ring, the ordinary localized ABJM index
has both bosonic doublets, both Pauli fermion doublets, and every
allowed angular derivative level. In twice-index grading a
boson costs 1+4n and a fermion costs 3+4n. An arbitrary *finite
support* oscillator state of total degree d is encoded uniquely
in a finite product: no derivative above floor(d/4) can occur,
and each boson occupation is bounded by d/(1+4n). These bounds
are proved from energy, not an experimental truncation. -/
noncomputable section
namespace AdS4CFT3.D4FluxAbelianAllOrderFock
abbrev Atom:=Bool×Bool×Bool×ℕ
abbrev Local (d:ℕ):=Bool×Bool×Bool×Fin (d/4+1)
def includeAtom {d:ℕ} (u:Local d):Atom:=(u.1,u.2.1,u.2.2.1,u.2.2.2.val)
theorem include_injective {d:ℕ}:Function.Injective (includeAtom (d:=d)) := by
  rintro ⟨a,b,c,i⟩ ⟨a',b',c',j⟩ e
  have h:a=a' ∧ b=b' ∧ c=c' ∧ i.val=j.val:=by simpa [includeAtom] using e
  rcases h with ⟨rfl,rfl,rfl,d⟩;rw [Fin.ext d]
def fermion (a:Atom):Bool:=a.2.1
def deg (a:Atom):ℕ:=1+4*a.2.2.2+(if fermion a then 2 else 0)
def charge1 (a:Atom):ℤ:=if a.1 then 1 else -1
def flav (a:Atom) (r s:ℂ):ℂ:=
  let t:=if a.1!=fermion a then r else s
  if a.2.2.1 then t else t⁻¹
abbrev Global:=Atom→₀ℕ
def energy (f:Global):ℕ:=f.sum (fun a n=>n*deg a)
def pauli (f:Global):Prop:=∀a,fermion a=true→f a≤1
theorem positive (a:Atom):1≤deg a := by unfold deg;omega
theorem contribution (f:Global) (a:Atom):f a*deg a≤energy f := by
  classical
  by_cases h:a∈f.support
  · exact Finset.single_le_sum (fun b (_:b∈f.support)=>Nat.zero_le (f b*deg b)) h
  · simp [Finsupp.notMem_support_iff.mp h]
theorem cutoff {f:Global} {d:ℕ} (E:energy f≤d) (a:Atom) (H:f a≠0):a.2.2.2≤d/4 := by
  have b:deg a≤f a*deg a:=by have :=Nat.mul_le_mul_right (deg a) (show 1≤f a by omega);simpa using this
  have c:deg a≤d:=b.trans ((contribution f a).trans E)
  unfold deg at c;omega
def cap {d:ℕ} (a:Local d):ℕ:=if fermion (includeAtom a) then 1 else d/deg (includeAtom a)
abbrev State (d:ℕ):=(a:Local d)→Fin (cap a+1)
theorem bounded {f:Global} {d:ℕ} (E:energy f≤d) (F:pauli f) (a:Local d):f (includeAtom a)≤cap a := by
  by_cases h:fermion (includeAtom a)=true
  · simpa [cap,h] using F _ h
  · rw [cap,if_neg h];exact (Nat.le_div_iff_mul_le (positive _)).mpr ((contribution f _).trans E)
def encode {f:Global} {d:ℕ} (E:energy f≤d) (F:pauli f):State d:=fun a=>⟨f (includeAtom a),Nat.lt_succ_of_le (bounded E F a)⟩
def construct {d:ℕ} (v:State d):Global:=∑a:Local d,Finsupp.single (includeAtom a) (v a).val
theorem at_entry {d:ℕ} (v:State d) (a:Local d):construct v (includeAtom a)=(v a).val := by
  classical
  simp [construct,Finset.sum_apply,Finsupp.single_apply,include_injective.eq_iff]
theorem outside {d:ℕ} (v:State d) (a:Atom) (h:d/4<a.2.2.2):construct v a=0 := by
  classical
  have n (i:Local d):includeAtom i≠a:=by intro eq;have e:=congrArg (fun t:Atom=>t.2.2.2) eq;change i.2.2.2.val=a.2.2.2 at e;have l:=i.2.2.2.isLt;omega
  simp [construct,Finset.sum_apply,Finsupp.single_apply,n]
theorem complete {f:Global} {d:ℕ} (E:energy f≤d) (F:pauli f):construct (encode E F)=f := by
  ext a;by_cases t:a.2.2.2≤d/4
  · let i:Local d:=(a.1,a.2.1,a.2.2.1,⟨a.2.2.2,by omega⟩)
    have e:includeAtom i=a:=rfl
    rw [←e,at_entry];rfl
  · rw [outside _ a (by omega)];by_contra e;exact t (cutoff E a (Ne.symm e))
theorem unique (d:ℕ):Function.Injective (construct (d:=d)) := by
  intro u v e;funext i;apply Fin.ext
  simpa only [at_entry] using DFunLike.congr_fun e (includeAtom i)
def degree {d:ℕ} (v:State d):ℕ:=∑a:Local d,(v a).val*deg (includeAtom a)
def electric {d:ℕ} (v:State d):ℤ:=∑a:Local d,(v a).val*charge1 (includeAtom a)
def sign {d:ℕ} (v:State d):ℂ:=∏a:Local d,(if fermion (includeAtom a) then (-1:ℂ) else 1)^(v a).val
def spin {d:ℕ} (r s:ℂ) (v:State d):ℂ:=∏a:Local d,(flav (includeAtom a) r s)^(v a).val
theorem electric_bound {d:ℕ} (v:State d):|electric v|≤degree v := by
  calc |electric v|≤∑a:Local d,|((v a).val:ℤ)*charge1 (includeAtom a)|:=Finset.abs_sum_le_sum_abs _ _
       _≤degree v:=by
         unfold degree;push_cast
         apply Finset.sum_le_sum;intro a _
         have D:=positive (includeAtom a);rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
         have C:|charge1 (includeAtom a)|=1:=by unfold charge1;split <;>decide
         rw [C,mul_one];exact_mod_cast (by have H:=Nat.mul_le_mul_left (v a).val D;simpa using H:(v a).val≤(v a).val*deg (includeAtom a))
theorem physical_pauli {d:ℕ} (v:State d):pauli (construct v) := by
  intro a h
  by_cases t:a.2.2.2≤d/4
  · let i:Local d:=(a.1,a.2.1,a.2.2.1,⟨a.2.2.2,by omega⟩)
    have e:includeAtom i=a:=rfl
    rw [←e,at_entry]
    have b: (v i).val≤cap i:=Nat.le_of_lt_succ (v i).isLt
    simpa [cap,e,h] using b
  · rw [outside _ a (by omega)];omega
theorem physical_energy {d:ℕ} (v:State d):energy (construct v)=degree v := by
  classical
  let S:Finset Atom:=Finset.univ.image (includeAtom (d:=d))
  have incl:(construct v).support⊆S:=by
    intro a ha
    have t:a.2.2.2≤d/4:=by by_contra! b;exact Finsupp.mem_support_iff.mp ha (outside v a b)
    exact Finset.mem_image.mpr ⟨(a.1,a.2.1,a.2.2.1,⟨a.2.2.2,by omega⟩),Finset.mem_univ _,rfl⟩
  change (∑a∈(construct v).support,construct v a*deg a)=_
  rw [Finset.sum_subset incl (by intro a _ ha;simp [Finsupp.notMem_support_iff.mp ha])]
  dsimp [S];rw [Finset.sum_image include_injective.injOn];simp only [at_entry,degree]
def globalShell (d:ℕ):= {f:Global //energy f=d ∧ pauli f}
def finiteShell (d:ℕ):= {v:State d //degree v=d}
def shells (d:ℕ):finiteShell d ≃globalShell d where
  toFun u:=⟨construct u.val,(physical_energy _).trans u.property,physical_pauli _⟩
  invFun f:=⟨encode f.property.1.le f.property.2,by rw [←physical_energy,complete,f.property.1]⟩
  left_inv u:=by apply Subtype.ext;apply unique d;exact complete ((physical_energy u.val).trans u.property).le (physical_pauli u.val)
  right_inv f:=Subtype.ext (complete f.property.1.le f.property.2)
end AdS4CFT3.D4FluxAbelianAllOrderFock
#print axioms AdS4CFT3.D4FluxAbelianAllOrderFock.complete
