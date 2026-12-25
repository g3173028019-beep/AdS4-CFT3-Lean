import AdS4CFT3.MellinOddKKFirstRadialSpinTransfer
/-! # Analytic sign certificates for the first-excited primary correction
The same-spin transfer approaches p from below at each fixed physical
spin. At finite KK charge the sign need not agree with that limit.
The inner interval is handled by an exact cubic chord identity, and
the outer ray by a translated cubic. There is no enumeration of the
hundreds of charges inside the windows. -/
namespace AdS4CFT3.MellinOddKKFirstRadialSignGeometry
open MellinOddKKFirstRadialSpinTransfer (difference)
def A (J:ℚ) : ℚ := 8*J^2+2*J-13
def B (J:ℚ) : ℚ := 8*(J^3+2*J^2-3*J-5)
def C (J:ℚ) : ℚ := -16*J*(J^2+5*J+5)
def F (a b c p:ℚ) : ℚ := -p^3+a*p^2+b*p+c
theorem reflected (J p:ℚ) : difference J p=F (A J) (B J) (C J) p := by
  unfold difference F A B C;ring
theorem chord (a b c L H p:ℚ) :
    (H-L)*F a b c p=(H-p)*F a b c L+(p-L)*F a b c H+
      (H-L)*(p-L)*(H-p)*(p+H+L-a) := by unfold F;ring
theorem between {a b c L H p:ℚ} (lh:L<H) (lo:L≤p) (hi:p≤H)
    (left:0<F a b c L) (right:0<F a b c H) (bend:0≤2*L+H-a) : 0<F a b c p := by
  have d:0<H-L:=sub_pos.mpr lh
  have l:0≤p-L:=sub_nonneg.mpr lo
  have h:0≤H-p:=sub_nonneg.mpr hi
  have w:0≤p+H+L-a:=by linarith
  have q:=chord a b c L H p
  have rem:=mul_nonneg (mul_nonneg (mul_nonneg d.le l) h) w
  have mix:0<(H-p)*F a b c L+(p-L)*F a b c H:=by
    rcases eq_or_lt_of_le lo with e|e
    · subst p; nlinarith [mul_pos d left]
    · have r:=mul_pos (sub_pos.mpr e) right
      have s:=mul_nonneg h left.le;linarith
  exact pos_of_mul_pos_right (by linarith : 0<(H-L)*F a b c p) d.le
theorem shifted (a b c v t:ℚ) :
    F a b c (v+t)=F a b c v+((-3*v^2+2*a*v+b)+(a-3*v)*t-t^2)*t := by
  unfold F;ring
theorem after {a b c v p:ℚ} (lo:v≤p) (start:F a b c v<0)
    (slope:-3*v^2+2*a*v+b≤0) (bend:a-3*v≤0) : F a b c p<0 := by
  let t:=p-v
  have z:0≤t:=sub_nonneg.mpr lo
  have R:0≤t^2:=sq_nonneg _
  have e:p=v+t:=by unfold t;ring
  rw [e,shifted]
  have w: (-3*v^2+2*a*v+b)+(a-3*v)*t-t^2≤0:=by linarith [mul_nonpos_of_nonpos_of_nonneg bend z]
  linarith [mul_nonpos_of_nonpos_of_nonneg w z]
end AdS4CFT3.MellinOddKKFirstRadialSignGeometry
