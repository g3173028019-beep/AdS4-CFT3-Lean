import AdS4CFT3.M2LocalContactFullMatrix
import AdS4CFT3.M2FiniteCenter
/-! # Exact finite-rank k=1 local mirror OPE, before any Cartan integration
The entries below are the archived MPW microscopic operators with
the actual oriented propagator. Its gap-dependent part cancels from
commutators. Removing the free U(1) trace changes the contact by the
rank-one projection delta_ij delta_kl/N, including the diagonal
entries. The theorem treats arbitrary real polarizations, ranks and
ordered multi-traces on each side; it is not a Bethe Wilson identity. -/
noncomputable section
namespace AdS4CFT3.M2LocalContact
open M2MatrixWard M2FiniteCenter MesonPolarization
variable {N:ℕ}
def interacting (z:Config N)(u:Mark N):Op N:=remF (left z) (toField u)
def projectedWeight (u v:Mark N):ℝ:=
  contactWeight u v-(if u.2.1=u.2.2 ∧ v.2.1=v.2.2 then (N:ℝ)⁻¹*(2*skew u.1 v.1) else 0)

theorem left_against_center (z:Config N)(f:Field N)(p:Spinor):
    br (left z f) (cm (left z) p)=(factor f*(2*skew f.p p)) • (1:Op N):=by
  calc
    _= -br (cm (left z) p) (left z f):=by simp [br_eq]
    _= _:=by
      rw [sum_comm_field _ _ 2 (L_comm_diag z)]
      calc
        -((factor f*(2*skew p f.p)) • (1:Op N))=(-(factor f*(2*skew p f.p))) • (1:Op N):=(neg_smul _ _).symm
        _= _:=by
          congr 1;unfold skew;ring

theorem traceless_entry_contact [NeZero N] (z:Config N)(f g:Field N):
    br (remF (left z) f) (remF (left z) g)=
      (jump f g-factor g*(factor f*(2*skew f.p g.p))) • (1:Op N):=by
  have e:br (remF (left z) f) (remF (left z) g)=br (left z f) (remF (left z) g):=by
    change opCom (remF (left z) g) (left z f-factor f • cm (left z) f.p)=_
    rw [map_sub,map_smul,opCom_apply,opCom_apply,
      show br (cm (left z) f.p) (remF (left z) g)=0 from sub_eq_zero.mpr (center_relative_commute z f.p g).eq,
      smul_zero,sub_zero]
  rw [e];change br (left z f) (left z g-factor g • cm (left z) g.p)=_
  rw [map_sub,map_smul,left_against_center,br_eq,elementary,smul_smul]
  exact (sub_smul (jump f g) (factor g*(factor f*(2*skew f.p g.p))) (1:Op N)).symm

theorem actual_interacting_cross [NeZero N] (z:Config N)(u v:Mark N):
    interacting z u*interacting z v=
    interacting z v*interacting z u+projectedWeight u v • (1:Op N):=by
  have scaleEq:factor (toField v)*(factor (toField u)*(2*skew u.1 v.1))=
      (if u.2.1=u.2.2 ∧ v.2.1=v.2.2 then (N:ℝ)⁻¹*(2*skew u.1 v.1) else 0):=by
    by_cases a:u.2.1=u.2.2 <;>by_cases b:v.2.1=v.2.2 <;>
      simp [toField,field,factor,a,b,←mul_assoc,scale_square]
  have e:=traceless_entry_contact z (toField u) (toField v)
  change interacting z u*interacting z v-interacting z v*interacting z u=
    (contactWeight u v-factor (toField v)*(factor (toField u)*(2*skew u.1 v.1))) • (1:Op N) at e
  rw [scaleEq] at e
  exact (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)

theorem traceless_matrix_is_projection [NeZero N] (z:Config N)(p:Spinor)(i j:Fin N):
    pack (interacting z) p i j=mat z p i j-
      (if i=j then (N:ℝ)⁻¹ • (mat z p).trace else 0):=
  relative_mask z (field p (i,j))

/-- In the genuinely interacting (center-subtracted) sector the same
partial-match table uses the projected double-line propagator. No
trace functional, matrix integral or equality modulo it is assumed. -/
theorem actual_interacting_multitrace_ope [NeZero N] (z:Config N)(s t:List (List Spinor)):
    orderedMultiTrace (interacting z) s*orderedMultiTrace (interacting z) t=
    colorProduct (interacting z) (interacting z) projectedWeight s t:=
  exact_color_ope _ _ _ (actual_interacting_cross z) s t

theorem actual_interacting_single_product [NeZero N] (z:Config N)(s t:List Spinor):
    (matrixWord (interacting z) s).trace*(matrixWord (interacting z) t).trace=
    colorProduct (interacting z) (interacting z) projectedWeight [s] [t]:=
  exact_single_trace_ope _ _ _ (actual_interacting_cross z) s t

#print axioms actual_interacting_cross
#print axioms traceless_matrix_is_projection
#print axioms actual_full_trace_product
#print axioms actual_interacting_multitrace_ope
end AdS4CFT3.M2LocalContact

