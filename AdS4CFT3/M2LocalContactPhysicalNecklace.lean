import AdS4CFT3.M2LocalContactClosedCut
import AdS4CFT3.M2LocalContactInteracting
/-! # Closed arbitrary-power commutators of actual k=1 protected single traces
At either polarization all matrix entries commute, permitting a
cyclic opening of that trace. The opposite polarization lives in the
genuine noncommutative operator algebra. Its n+1 cuts must retain their
order. The free-trace subtraction in the first opening is explicit. -/
noncomputable section
namespace AdS4CFT3.M2LocalPhysicalNecklace
open Finset M2MatrixWard M2FiniteCenter MesonPolarization M2LocalContact M2LocalHamiltonian
variable {N:ℕ}
def node (z:Config N)(removeCenter:Bool)(p:Spinor):M2MatrixWard.Mat N:=
  if removeCenter then pack (interacting z) p else mat z p
def traceFraction (N:ℕ)(removeCenter:Bool):ℝ:=if removeCenter then (N:ℝ)⁻¹ else 0

theorem forward_contact [NeZero N] (z:Config N)(r:Bool)(p q:Spinor)(a b i j:Fin N):
    delta (node z r q i j) (node z r p a b)=
      (if j=a ∧ i=b then 2*skew p q else 0) • (1:Op N)-
      (if a=b then (if i=j then traceFraction N r*(2*skew p q) else 0) else 0) • (1:Op N):=by
  have flip:(i,j)=(b,a) ↔ j=a ∧ i=b:=by simp [Prod.ext_iff,and_comm]
  cases r with
  | false=>
    change full z (p,(a,b))*full z (q,(i,j))-full z (q,(i,j))*full z (p,(a,b))=_
    rw [actual_full_cross,add_sub_cancel_left,double_line_weight]
    simp [Prod.swap,flip,traceFraction]
  | true=>
    change interacting z (p,(a,b))*interacting z (q,(i,j))-interacting z (q,(i,j))*interacting z (p,(a,b))=_
    rw [actual_interacting_cross,add_sub_cancel_left,projectedWeight,double_line_weight]
    change ((if (i,j)=(b,a) then 2*skew p q else 0)-
      (if a=b ∧ i=j then (N:ℝ)⁻¹*(2*skew p q) else 0)) • (1:Op N)=_
    rw [sub_smul (if (i,j)=(b,a) then 2*skew p q else 0)
      (if a=b ∧ i=j then (N:ℝ)⁻¹*(2*skew p q) else 0) (1:Op N)]
    by_cases h:a=b <;>by_cases d:i=j <;>simp [flip,traceFraction,h,d,and_comm]

theorem one_polarization_commutes [NeZero N] (z:Config N)(r:Bool)(p:Spinor)(a b i j:Fin N):
    Commute (node z r p a b) (node z r p i j):=by
  have f:=forward_contact z r p p a b i j
  have sp:skew p p=0:=by simp [skew,mul_comm]
  apply sub_eq_zero.mp
  simpa only [delta,sp,mul_zero,ite_self,zero_smul,sub_zero] using f

/-- The matrix left by opening a W_p^(m+1) trace next to one W_q
field. It is proportional to the traceless projection of W_p^m in
the interacting case, and to W_p^m itself in the full-color case. -/
def opening (z:Config N)(r:Bool)(p q:Spinor)(m:ℕ):M2MatrixWard.Mat N:=fun i j=>
  (m+1) • ((2*skew p q) • ((node z r p)^m) i j-
      (if i=j then traceFraction N r*(2*skew p q) else 0) • ((node z r p)^m).trace)

theorem actual_trace_opens [NeZero N] (z:Config N)(r:Bool)(p q:Spinor)(m:ℕ):
    hact (((node z r p)^(m+1)).trace) (node z r q)=opening z r p q m:=by
  apply Matrix.ext;intro i j
  exact opened_trace (node z r p) (node z r q i j) i j (2*skew p q)
    (if i=j then traceFraction N r*(2*skew p q) else 0)
    (one_polarization_commutes z r p) (fun a b=>forward_contact z r p q a b i j) m

/-- Finite-rank closed commutator for *all* degrees, not just the
large-N Poisson bracket or an equality after a vacuum expectation.
Taking r=true removes the U(1) center exactly, not asymptotically. -/
theorem actual_necklace_cuts [NeZero N] (z:Config N)(r:Bool)(p q:Spinor)(m n:ℕ):
    ((node z r p)^(m+1)).trace*((node z r q)^(n+1)).trace-
      ((node z r q)^(n+1)).trace*((node z r p)^(m+1)).trace=
    ∑s∈range (n+1),((node z r q)^s*opening z r p q m*(node z r q)^(n-s)).trace:=
  finite_trace_cuts _ _ _ (actual_trace_opens z r p q m) n

#print axioms forward_contact
#print axioms actual_trace_opens
#print axioms actual_necklace_cuts
end AdS4CFT3.M2LocalPhysicalNecklace

