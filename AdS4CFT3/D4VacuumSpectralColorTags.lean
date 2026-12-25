import AdS4CFT3.D4VacuumBiunitaryHessian

/-! # Color projectors derived from dynamical matter, rather than fixed indices

To read a particular color pair one cannot simply insert a fixed matrix unit:
that would break gauge invariance. The two scalar moment matrices transform
by independent left and right adjoint actions. Spectral interpolation in
either moment matrix gives the corresponding color projector on a brane
vacuum with a separating observable. The interpolants remain gauge-covariant
polynomials off shell; they need not remain projectors away from the vacuum.
The complex flavor smearing is arbitrary and is not assumed Hermitian. -/
noncomputable section
namespace AdS4CFT3.D4VacuumSpectralColorTags
open Matrix
open ABJM (UN ColorMatrix bifundamental)
open D4VacuumMatterVariation (Field)
open D4VacuumBiunitaryHessian (transform)
open D4CollectiveCSDiagonalVacua (V)
open D4VacuumColorBlocks (diagonalField)
abbrev Smear:=Fin 4→Fin 4→ℂ
def hadj {n : ℕ} (u:UN n) (H:ColorMatrix n):ColorMatrix n:=u.val*H*star u.val
theorem hadj_one {n : ℕ} (u:UN n) : hadj u 1=1 := by simpa only [hadj,mul_one] using u.property.2
theorem hadj_mul {n : ℕ} (u:UN n) (A B:ColorMatrix n) : hadj u A*hadj u B=hadj u (A*B) := by
  change u.val*A*star u.val*(u.val*B*star u.val)=_
  rw [show u.val*A*star u.val*(u.val*B*star u.val)=
    u.val*A*(star u.val*u.val)*B*star u.val by simp only [mul_assoc]]
  simp only [Matrix.UnitaryGroup.star_mul_self,mul_one,hadj,mul_assoc]
def adjMap {n : ℕ} (u:UN n):ColorMatrix n→ₗ[ℂ]ColorMatrix n where
  toFun:=hadj u
  map_add' A B:=by simp [hadj,mul_add,add_mul]
  map_smul' c A:=by simp [hadj,Matrix.smul_mul,Matrix.mul_smul]
theorem left_product {n : ℕ} (p:UN n×UN n) (A B:ColorMatrix n) :
    bifundamental p A*star (bifundamental p B)=hadj p.1 (A*star B) := by
  simp only [bifundamental,star_mul,star_star,hadj]
  calc
    _=p.1.val*A*(star p.2.val*p.2.val)*star B*star p.1.val:=by simp only [mul_assoc]
    _=_:=by simp only [Matrix.UnitaryGroup.star_mul_self,mul_one,mul_assoc]
theorem right_product {n : ℕ} (p:UN n×UN n) (A B:ColorMatrix n) :
    star (bifundamental p B)*bifundamental p A=hadj p.2 (star B*A) := by
  simp only [bifundamental,star_mul,star_star,hadj]
  calc
    _=p.2.val*star B*(star p.1.val*p.1.val)*A*star p.2.val:=by simp only [mul_assoc]
    _=_:=by simp only [Matrix.UnitaryGroup.star_mul_self,mul_one,mul_assoc]

def momentL {n : ℕ} (s:Smear) (Y:Field n):ColorMatrix n:=∑a,∑b,s a b • (Y a*star (Y b))
def momentR {n : ℕ} (s:Smear) (Y:Field n):ColorMatrix n:=∑a,∑b,s a b • (star (Y b)*Y a)
def level (s:Smear) (v:V):ℂ:=∑a,∑b,s a b*(v a*star (v b))
theorem left_covariant {n : ℕ} (s:Smear) (p:UN n×UN n) (Y:Field n) :
    momentL s (transform p Y)=hadj p.1 (momentL s Y) := by
  change _=adjMap p.1 (∑a,∑b,s a b • (Y a*star (Y b)))
  simp only [momentL,transform,map_sum,map_smul,left_product];rfl
theorem right_covariant {n : ℕ} (s:Smear) (p:UN n×UN n) (Y:Field n) :
    momentR s (transform p Y)=hadj p.2 (momentR s Y) := by
  change _=adjMap p.2 (∑a,∑b,s a b • (star (Y b)*Y a))
  simp only [momentR,transform,map_sum,map_smul,right_product];rfl

theorem left_diagonal {n : ℕ} (s:Smear) (v:Fin n→V) :
    momentL s (diagonalField v)=diagonal (fun i=>level s (v i)) := by
  ext i j
  by_cases e:i=j
  · subst j;simp [momentL,level,diagonalField,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal,Matrix.sum_apply]
  · simp [momentL,diagonalField,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal,Matrix.sum_apply,Matrix.diagonal_apply_ne _ e]
theorem right_diagonal {n : ℕ} (s:Smear) (v:Fin n→V) :
    momentR s (diagonalField v)=diagonal (fun i=>level s (v i)) := by
  ext i j
  by_cases e:i=j
  · subst j;simp [momentR,level,diagonalField,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal,Matrix.sum_apply,mul_comm]
  · simp [momentR,diagonalField,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal,Matrix.sum_apply,Matrix.diagonal_apply_ne _ e]

def factor {n : ℕ} (w:Fin n→ℂ) (i j:Fin n) (H:ColorMatrix n) :=
  (w i-w j)⁻¹ • (H-w j • (1:ColorMatrix n))
def interpolate {n : ℕ} (w:Fin n→ℂ) (i:Fin n) (H:ColorMatrix n) : List (Fin n)→ColorMatrix n
  | []=>1
  | j::js=>if j=i then interpolate w i H js else factor w i j H*interpolate w i H js
def tag {n : ℕ} (w:Fin n→ℂ) (i:Fin n) (H:ColorMatrix n) := interpolate w i H (List.ofFn id)
theorem factor_covariant {n : ℕ} (w:Fin n→ℂ) (i j:Fin n) (p:UN n) (H:ColorMatrix n) :
    factor w i j (hadj p H)=hadj p (factor w i j H) := by
  change _=adjMap p ((w i-w j)⁻¹ • (H-w j • (1:ColorMatrix n)))
  simp only [factor,map_smul,map_sub];change _=_ • (hadj p H-_ • hadj p 1);rw [hadj_one]
theorem covariance {n : ℕ} (w:Fin n→ℂ) (i:Fin n) (p:UN n) (H:ColorMatrix n) (ls:List (Fin n)) :
    interpolate w i (hadj p H) ls=hadj p (interpolate w i H ls) := by
  induction ls with
  | nil=>simp [interpolate,hadj_one]
  | cons j js ih=>by_cases e:j=i <;> simp [interpolate,e,ih,factor_covariant,hadj_mul]

def selector {n : ℕ} (w:Fin n→ℂ) (i k:Fin n) : List (Fin n)→ℂ
  | []=>1
  | j::js=>if j=i then selector w i k js else ((w i-w j)⁻¹*(w k-w j))*selector w i k js
theorem diagonal_factor {n : ℕ} (w:Fin n→ℂ) (i j:Fin n) :
    factor w i j (diagonal w)=diagonal (fun k=>(w i-w j)⁻¹*(w k-w j)) := by
  ext a b;by_cases e:a=b
  · subst b;simp [factor]
  · simp [factor,Matrix.diagonal_apply_ne _ e,Matrix.one_apply_ne e]
theorem interpolate_diagonal {n : ℕ} (w:Fin n→ℂ) (i:Fin n) (ls:List (Fin n)) :
    interpolate w i (diagonal w) ls=diagonal (fun k=>selector w i k ls) := by
  induction ls with
  | nil=>simp [interpolate,selector,Matrix.diagonal_one]
  | cons j js ih=>by_cases e:j=i <;> simp [interpolate,selector,e,diagonal_factor,ih,Matrix.diagonal_mul_diagonal]
theorem selected_self {n : ℕ} {w:Fin n→ℂ} (sep:Function.Injective w) (i:Fin n) (ls:List (Fin n)) :
    selector w i i ls=1 := by
  induction ls with
  | nil=>rfl
  | cons j js ih=>
    by_cases e:j=i
    · simp [selector,e,ih]
    · have ne:w i-w j≠0:=sub_ne_zero.mpr (fun h=>e (sep h).symm)
      simp [selector,e,ih,ne]
theorem selected_other {n : ℕ} (w:Fin n→ℂ) {i k:Fin n} (ne:k≠i) (ls:List (Fin n)) (mem:k∈ls) :
    selector w i k ls=0 := by
  induction ls with
  | nil=>simp at mem
  | cons j js ih=>
    rcases List.mem_cons.mp mem with eq|tail
    · subst j;simp [selector,ne]
    · by_cases e:j=i <;> simp [selector,e,ih tail]
def projector {n : ℕ} (i:Fin n):ColorMatrix n:=diagonal (fun k=>if k=i then 1 else 0)
theorem projection {n : ℕ} {w:Fin n→ℂ} (sep:Function.Injective w) (i:Fin n) :
    tag w i (diagonal w)=projector i := by
  rw [tag,interpolate_diagonal,projector]
  congr 1;funext k;by_cases e:k=i
  · subst k;simp [selected_self sep]
  · have mem:k∈List.ofFn (@id (Fin n)):=List.mem_ofFn.mpr ⟨k,rfl⟩
    simp [e,selected_other _ e _ mem]

end AdS4CFT3.D4VacuumSpectralColorTags
#print axioms AdS4CFT3.D4VacuumSpectralColorTags.projection
#print axioms AdS4CFT3.D4VacuumSpectralColorTags.covariance
