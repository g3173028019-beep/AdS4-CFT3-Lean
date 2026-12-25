import AdS4CFT3.M2LocalContactColorOPE
import AdS4CFT3.M2MatrixWard
/-! # Multi-contact products of the full finite-rank k=1 MPW matrix traces
These are the named microscopic adjoint matter operators at the actual
Cartan point. Their trace words match the earlier local Ward operator,
before testing with spectators or integrating over configurations. -/
noncomputable section
namespace AdS4CFT3.M2LocalContact
open M2MatrixWard MesonPolarization
variable {N:ℕ}
abbrev Mark (N:ℕ):=Entry N Spinor
def toField (u:Mark N):Field N:=field u.1 u.2
def full (z:Config N)(u:Mark N):Op N:=left z (toField u)
def contactWeight (u v:Mark N):ℝ:=jump (toField u) (toField v)
theorem double_line_weight (u v:Mark N):
    contactWeight u v=(if v.2=u.2.swap then 2*skew u.1 v.1 else 0):=rfl

theorem actual_full_cross (z:Config N)(u v:Mark N):
    full z u*full z v=full z v*full z u+contactWeight u v • (1:Op N):=by
  exact (sub_eq_iff_eq_add.mp (elementary z (toField u) (toField v))).trans (add_comm _ _)

/-- The entire single-trace local OPE, on the already named full-color
protected entries used for the integrated Ward identities. -/
theorem actual_full_trace_product (z:Config N)(s t:List Spinor):
    trWord z s*trWord z t=colorProduct (full z) (full z) contactWeight [s] [t]:=
  exact_single_trace_ope (full z) (full z) contactWeight (actual_full_cross z) s t

theorem actual_full_multitrace_ope (z:Config N)(s t:List (List Spinor)):
    orderedMultiTrace (full z) s*orderedMultiTrace (full z) t=
    colorProduct (full z) (full z) contactWeight s t:=
  exact_color_ope _ _ _ (actual_full_cross z) s t

#print axioms actual_full_cross
#print axioms actual_full_trace_product
#print axioms actual_full_multitrace_ope
end AdS4CFT3.M2LocalContact
