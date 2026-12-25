import AdS4CFT3.HorizonEinstein
import AdS4CFT3.PlanarRNThermo
/-! # Which nonzero-frequency horizon constraints actually lose rank?
This statement concerns the displayed horizon Einstein row, **not** the fully
propagated retarded boundary stress Green function. -/
noncomputable section
open Real
namespace AdS4CFT3.Planar.Hor
def rowL(κ s q:ℂ):(Idx→ℂ)→ₗ[ℂ]ℂ where
  toFun z:=row κ s q (z 0) (z 1) (z 2) (z 3)
  map_add' a b:=by simp [row]; ring
  map_smul' a b:=by simp [row]; ring
lemma vanish_iff (κ s q:ℂ):rowL κ s q=0 ↔ (s=0 ∧ q=0) ∨ (s=κ ∧ q^2=2*κ):=by
  constructor
  · intro e
    have eH:=LinearMap.congr_fun e (fun i:Idx=>if i=0 then (1:ℂ) else 0)
    have eT:=LinearMap.congr_fun e (fun i:Idx=>if i=2 then (1:ℂ) else 0)
    norm_num [rowL,row] at eH eT
    rcases eT with z|z
    · right;constructor
      · linear_combination z
      · linear_combination -eH+2*z
    · left
      have a:s=0:=by linear_combination z
      exact ⟨a,by rw [a] at eH;simpa using eH⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,h⟩) <;> apply LinearMap.ext <;> intro z <;> simp_all [rowL,row]
/-- Every nonzero row is onto the scalar constraint space. -/
lemma surjective_row {κ s q:ℂ}(nz:rowL κ s q≠0):Function.Surjective (rowL κ s q):=by
  have ne:∃z,rowL κ s q z≠0:=by
    by_contra! h;apply nz;apply LinearMap.ext;intro z;exact h z
  obtain ⟨v,h⟩:=ne;intro y
  refine ⟨(y/rowL κ s q v) • v,?_⟩
  rw [map_smul];change (y/rowL κ s q v)*rowL κ s q v=y;field_simp
theorem rank_loss {κ s q:ℂ}(s0:s≠0):
    (rowL κ s q=0 ↔ s=κ ∧ q^2=2*κ) ∧
    (¬(s=κ ∧ q^2=2*κ) → Function.Surjective (rowL κ s q)):=by
  have h:rowL κ s q=0 ↔ s=κ ∧ q^2=2*κ:=by simp [vanish_iff,s0]
  exact ⟨h,fun n=>surjective_row (fun z=>n (h.mp z))⟩
/-- The approach direction already affects which horizon data survive.
This local fact is weaker than a direction-dependent boundary Green function. -/
theorem tangent_rows {κ q:ℂ}(hq:q^2=2*κ)(u v H X T U:ℂ):
  row κ κ q H X T U=0 ∧ HasDerivAt (fun e:ℂ=>row κ (κ+e*u) (q+e*v) H X T U)
    ((2*u-2*q*v)*H+u*(2*q*X-κ*(T+U))) 0:=by
  refine ⟨by simp [row,hq],?_⟩
  have du:HasDerivAt (fun e:ℂ=>κ+e*u) u 0:=by
    convert (hasDerivAt_const (0:ℂ) κ).fun_add ((hasDerivAt_id' (0:ℂ)).mul_const u) using 1 <;> ring
  have dv:HasDerivAt (fun e:ℂ=>q+e*v) v 0:=by
    convert (hasDerivAt_const (0:ℂ) q).fun_add ((hasDerivAt_id' (0:ℂ)).mul_const v) using 1 <;> ring
  apply ((((du.const_mul 2).fun_sub (dv.fun_pow 2)).mul_const H).fun_add
    ((du.sub_const κ).fun_mul (((dv.const_mul 2).mul_const X).fun_sub (du.mul_const (T+U))))).congr_deriv
  simp <;> ring
def kap(α:ℝ):=(3-α)/2
def screening(α:ℝ):=Real.sqrt (3-α)
theorem thermal(α:ℝ):kap α=2*π*DC.temp α ∧ deriv (BG.U α) 1=2*kap α ∧
    deriv (BG.Up α) 1=4*α:=by
  refine ⟨?_,?_,?_⟩
  · unfold kap DC.temp;field_simp [Real.pi_ne_zero] <;> ring
  · rw [(BG.horizon α).2];unfold kap;ring
  · rw [(BG.UpD one_ne_zero α).deriv];norm_num [BG.Upp];ring
/-- Fourier convention e^(−iωv+ikx). At either imaginary momentum the
incoming horizon row vanishes at frequency +i2πT. -/
theorem imaginary_pair {α:ℝ}(h:α<3):
  rowL (kap α) (-Complex.I*(Complex.I*(kap α))) (Complex.I*(Complex.I*(screening α)))=0 ∧
  rowL (kap α) (-Complex.I*(Complex.I*(kap α))) (Complex.I*(-Complex.I*(screening α)))=0:=by
  have m:(screening α:ℂ)^2=2*(kap α:ℂ):=by
    exact_mod_cast (show (screening α)^2=2*kap α by unfold screening kap;rw [Real.sq_sqrt (by linarith)];ring)
  have p:(-Complex.I)*(Complex.I*(kap α))=(kap α:ℂ):=by rw [←mul_assoc,neg_mul,Complex.I_mul_I];ring
  have k:Complex.I*(Complex.I*(screening α))= -(screening α:ℂ):=by rw [←mul_assoc,Complex.I_mul_I];ring
  have l:Complex.I*(-Complex.I*(screening α))=(screening α:ℂ):=by rw [←mul_assoc,mul_neg,Complex.I_mul_I];ring
  rw [p,k,l];constructor <;> apply (vanish_iff ..).2 <;> right <;> simp [m]
end AdS4CFT3.Planar.Hor
