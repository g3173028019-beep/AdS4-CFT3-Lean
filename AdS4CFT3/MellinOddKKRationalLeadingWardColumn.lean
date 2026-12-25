import AdS4CFT3.MellinOddKKContinuousCollinearColumn
import AdS4CFT3.MellinOddKKBarnesNewtonCoordinates
/-! Unconditional rational-charge leading Ward columns, using the original Newton functionals. -/
namespace AdS4CFT3.MellinOddKKRationalLeadingWardColumn
open MellinOddKKChargeReadout (a₀ head₀ block₀)
open MellinOddKKPhysicalCollinearKernel (kernel)
open MellinOddKKBarnesNewtonCoordinates (base_coordinate other_coordinate)
noncomputable section

theorem physical {p:ℚ} (hp:1<p) (i J n:ℕ):
    block₀ p i J 0 n=head₀ p i J*kernel (a₀ p+i) J n:=
  MellinOddKKContinuousCollinearColumn.column hp i J n (fun j _ k _=>base_coordinate j k)
    (fun A=>other_coordinate A n J)

theorem first_nonzero {p:ℚ} (hp:1<p) (i J:ℕ):block₀ p i J 0 J=head₀ p i J:=by
  rw [physical hp];simp [kernel,MellinOddKKCompositionQuadrature.poch]

theorem absent {p:ℚ} (hp:1<p) (i J n:ℕ) (h:n<J):block₀ p i J 0 n=0:=by
  rw [physical hp];simp [kernel,show ¬J≤n by omega]

#print axioms physical
end
end AdS4CFT3.MellinOddKKRationalLeadingWardColumn
