import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring
/-!
# Exact composition of independently proved physical fractions

The physical primary and optical residue terms are products of
already proved exact rational factors. Compose their equality
certificates abstractly, before instantiating the actual large
Ward functions. This avoids repeatedly unfolding those physical
functions inside a ring normalization.
-/
namespace AdS4CFT3.MellinOddKKPhysicalFractionAttachment

theorem two (a b an ad bn bd:ℚ) (A:a=an/ad) (B:b=bn/bd):
    a*b=(an*bn)/(ad*bd):=by
  rw [A,B]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem three (a b c an ad bn bd cn cd:ℚ)
    (A:a=an/ad) (B:b=bn/bd) (C:c=cn/cd):
    a*b*c=(an*bn*cn)/(ad*bd*cd):=by
  rw [A,B,C]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms two
#print axioms three
end AdS4CFT3.MellinOddKKPhysicalFractionAttachment
