import AdS4CFT3.MellinOddKKPublishedSpinTree
import AdS4CFT3.MellinOddKKLoopPoleCalculus
import AdS4CFT3.MellinOddKKSeventhSpinCandidates
import AdS4CFT3.MellinOddKKFirstRadialSpinTransfer
/-!
# What the original 22pp ancillary gives at every spin and odd charge

The authors' two general treeOPEForm functions, read independently
from the input notebook, imply exactly the threshold and first
radial transfer used by the four-leg Ward solver, with its single
orientation conversion made explicit. This all-spin statement is
about the *published OPE input*. The self-contained four-leg
extraction is still distinguished from the range where it has
actually been checked without that input.
-/
namespace AdS4CFT3.MellinOddKKPublishedRadialTransfer
open MellinOddKKFiniteTwistCutFrame (h f gravity)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKPublishedSpinTree (leading first sign)
open MellinOddKKSeventhSpinCandidates (lead)
open MellinOddKKFirstRadialSpinTransfer (transfer)
open MellinOddKKLoopPoleCalculus (half_step fact_step hpos fpos)
theorem initial (b:ℕ):leading b 0= -gravity b:=by
  have E:(2:ℚ)^(2*b+7)=2^(2*b+3)*16:=by rw [show 2*b+7=(2*b+3)+4 by omega,pow_add];norm_num
  have S:(-1:ℚ)^(b+3)= -((-1)^(b+2)):=by rw [show b+3=(b+2)+1 by omega,pow_succ];ring
  unfold leading sign gravity oddCharge
  simp only [Nat.zero_add,show h 0=1 by decide +kernel,show f 0=1 by decide +kernel,one_mul,mul_one,E,S]
  ring
theorem neighboring (b J:ℕ):leading b (J+1)=leading b J*
    ((2*(J:ℚ)+2)/(2*J+1))*((oddCharge b+2*J)/(oddCharge b+2*J+1)):=by
  unfold leading
  rw [show J+1+b+1=(J+b+1)+1 by omega,half_step (J+b+1),fact_step (J+b+1),
    half_step J,fact_step J]
  unfold oddCharge;push_cast
  field_simp (disch:=first | positivity | exact (hpos _).ne' | exact (fpos _).ne') <;>ring
theorem published_leading (b J:ℕ):leading b J= -(gravity b*lead (oddCharge b) J):=by
  induction J with
  | zero=>simpa [lead] using initial b
  | succ J ih=>rw [neighboring,ih,lead];ring
theorem gain (b J:ℕ):first b J=leading b J*transfer J (oddCharge b):=by
  unfold first leading transfer
  rw [show J+b+2=(J+b+1)+1 by omega,half_step (J+b+1),fact_step (J+b+1),
    show J+2=(J+1)+1 by omega,half_step (J+1),half_step J,
    show 2*b+7=(2*b+6)+1 by omega,pow_succ]
  unfold oddCharge;push_cast
  field_simp (disch:=first | positivity | exact (hpos _).ne' | exact (fpos _).ne') <;> ring
theorem published_first (b J:ℕ):first b J= -(gravity b*lead (oddCharge b) J*transfer J (oddCharge b)):=by
  rw [gain,published_leading];ring
#print axioms published_leading
#print axioms published_first
end AdS4CFT3.MellinOddKKPublishedRadialTransfer
