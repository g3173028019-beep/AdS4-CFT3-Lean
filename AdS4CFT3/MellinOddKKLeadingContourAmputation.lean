import AdS4CFT3.MellinOddKKPublishedRadialTransfer
import AdS4CFT3.MellinOddKKThresholdProjectorRay
import AdS4CFT3.MellinOddKKUndividedWardScore
/-!
# Absolute normalization of every leading-twist projected Einstein spin

The crossed Barnes contour supplies a collinear-projected pole
coefficient, not a unit-normalized three-point product. The complete
spin-dependent superblock head is essential when amputating that
coefficient. Here the source ray divided by the head agrees at every
even spin and every physical odd charge with the signed general ACR
ancillary, not just the finite comparison window. A separate step is
needed to identify an arbitrary Mack expansion with that collinear
projection; no unproved all-spin orthogonality is substituted here.
-/
namespace AdS4CFT3.MellinOddKKLeadingContourAmputation
open MellinOddKKChargeReadout (ward₀ head₀ a₀ B₀)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKRegularChargeContinuation (rising_pos)
open MellinOddKKSeventhSpinCandidates (lead)
open MellinOddKKThresholdProjectorRay (ray project)
open MellinOddKKPublishedSpinTree (leading)
open MellinOddKKFiniteTwistCutFrame (gravity)
open MellinOddKKChargeValuation (oddCharge)
def core (p:ℚ) (J:ℕ):ℚ:=poch (a₀ p) J/(4^J*poch (B₀ p+1) J)
theorem ward_step {p:ℚ} (hp:1<p) (J:ℕ):ward₀ p (J+1)=ward₀ p J*
    ((p+2*J+4)*(p+2*J+1)/((p+2*J)*(p+2*J+5))):=by
  have pos:0<p:=zero_lt_one.trans hp
  unfold ward₀;push_cast
  field_simp (disch:=positivity) <;> ring
theorem head_step {p:ℚ} (hp:1<p) (J:ℕ):
    head₀ p 0 (J+1)=head₀ p 0 J*((J:ℚ)+1/2)/(4*(J+1))*
        ((p+2*J+4)*(p+2*J+1)/((p+2*J)*(p+2*J+5))):=by
  unfold head₀
  simp only [Nat.cast_zero,mul_zero,add_zero,Nat.zero_add,Nat.zero_mul]
  rw [ward_step hp J,poch,pow_succ,Nat.factorial_succ];push_cast
  simp only [div_eq_mul_inv,_root_.mul_inv_rev];ring

theorem multiply {p:ℚ} (hp:1<p) (J:ℕ):lead p J*head₀ p 0 J=core p J:=by
  have pp:0<p:=zero_lt_one.trans hp
  have B:0<B₀ p+1:=by unfold B₀;linarith
  induction J with
  | zero=>
    have W:ward₀ p 0≠0:=by
      unfold ward₀;push_cast;simp only [mul_zero,add_zero]
      positivity [sub_pos.mpr hp]
    simp [lead,head₀,core,poch,W]
  | succ i ih=>
    rw [lead,head_step hp]
    let k:ℚ:=i
    change (lead p i*((2*k+2)/(2*k+1))*((p+2*k)/(p+2*k+1)))*
      (head₀ p 0 i*(k+1/2)/(4*(k+1))*((p+2*k+4)*(p+2*k+1)/((p+2*k)*(p+2*k+5))))=_
    have k0:0≤k:=Nat.cast_nonneg _
    have Z:2*(B₀ p+1+k)=p+2*k+5:=by unfold B₀;ring
    have K:2*(a₀ p+k)=p+2*k+4:=by unfold a₀;ring
    calc
      _=(lead p i*head₀ p 0 i)*((p+2*k+4)/(4*(p+2*k+5))):=by
        field_simp (disch:=positivity) <;>ring
      _=core p (i+1):=by
        rw [ih];unfold core;rw [poch,poch,pow_succ]
        change _=(a₀ p+k)*poch (a₀ p) i/(4^i*4*((B₀ p+1+k)*poch (B₀ p+1) i))
        rw [←Z,←K];simp only [div_eq_mul_inv,_root_.mul_inv_rev];ring

theorem even_ray {p:ℚ} (hp:1<p) (l:ℕ):ray p (2*l)=lead p (2*l)*head₀ p 0 (2*l):=by
  rw [multiply hp];unfold ray core;rw [pow_mul];norm_num
theorem stripped {p:ℚ} (hp:1<p) (l:ℕ)
    (archive:project p (2*l)=ray p (2*l)):project p (2*l)/head₀ p 0 (2*l)=lead p (2*l):=by
  rw [archive,even_ray hp,mul_div_cancel_right₀ _ (MellinOddKKUndividedWardScore.no_head_zero hp 0 (2*l))]
theorem signed (b l:ℕ)
    (archive:project (oddCharge b) (2*l)=ray (oddCharge b) (2*l)):
    gravity b*(project (oddCharge b) (2*l)/head₀ (oddCharge b) 0 (2*l))= -leading b (2*l):=by
  have reg:1<oddCharge b:=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b]
  rw [stripped reg _ archive,MellinOddKKPublishedRadialTransfer.published_leading,neg_neg]
#print axioms signed
end AdS4CFT3.MellinOddKKLeadingContourAmputation
