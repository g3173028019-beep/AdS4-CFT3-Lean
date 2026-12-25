import AdS4CFT3.DiskBlackBraneSector

/-!
# Positive second variation on the physical sector

After multiplication by the positive denominator t² G^(3/2), the slope
Hessian entry is the metric discriminant. The *joint* Hessian generally
need not be positive; the exact determinant is factored here so the
regular-disk incline and momentum inequalities control its last factor.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskThermal.BlackBrane

def slopeN (t k p : ℝ) : ℝ := coeffA t k*p+coeffB t k
def radiusN (t k p : ℝ) : ℝ := 3*k*ang t*(1+t*p)^2/(2*(1-k)^2)
def mixedN (t k p : ℝ) : ℝ := 3*k*ang t*t*(1+t*p)/(1-k)^2
def radiusNN (t k p : ℝ) : ℝ := 9*k*ang t*(1+k)*(1+t*p)^2/(2*(1-k)^3)

def Hpp (t k : ℝ) : ℝ := ang t/(1-k)
def Hup (t k p : ℝ) : ℝ := mixedN t k p*gram t k p-radiusN t k p*slopeN t k p
def Huu (t k p : ℝ) : ℝ := radiusNN t k p*gram t k p-(radiusN t k p)^2

def hessianQ (t k p a b : ℝ) : ℝ :=
  Huu t k p*a^2+2*Hup t k p*a*b+Hpp t k*b^2

def determinantFactor (t k p : ℝ) : ℝ :=
  2*(1-k)^2 + 3*(1+t*p)*k*ang t*(1-k) +
    (1+t*p)*k*ang t*((1-k)-(1+t*p)*taper t k)

theorem Hpp_gram {t k : ℝ} (hk : k<1) (p : ℝ) :
    Hpp t k=coeffA t k*gram t k p-(slopeN t k p)^2 :=
  (gram_legendre hk.ne p).symm

/-- The polynomial after the geometric discriminant has been removed. -/
private theorem hessian_remainder {t k : ℝ} (hk : k<1) (p : ℝ) :
    Hpp t k*radiusNN t k p-(mixedN t k p)^2*gram t k p +
        2*mixedN t k p*radiusN t k p*slopeN t k p-coeffA t k*(radiusN t k p)^2 =
      9*k*(ang t)^2*(1+t*p)^2/(4*(1-k)^5)*determinantFactor t k p := by
  unfold Hpp radiusNN mixedN radiusN slopeN gram coeffA coeffB determinantFactor taper
  field_simp [(sub_pos.mpr hk).ne']
  unfold ang
  ring

theorem hessian_determinant {t k : ℝ} (hk : k<1) (p : ℝ) :
    Hpp t k*Huu t k p-(Hup t k p)^2 =
      gram t k p * (9*k*(ang t)^2*(1+t*p)^2/(4*(1-k)^5)) * determinantFactor t k p := by
  let G := gram t k p
  let N := slopeN t k p
  let U := radiusN t k p
  let Y := mixedN t k p
  let Z := radiusNN t k p
  let A := coeffA t k
  let D := Hpp t k
  have L : D=A*G-N^2 := Hpp_gram hk p
  have algebra : D*(Z*G-U^2)-(Y*G-U*N)^2 =
      G*(D*Z-Y^2*G+2*Y*U*N-A*U^2) := by rw [L]; ring
  change D*(Z*G-U^2)-(Y*G-U*N)^2=_
  rw [algebra]
  dsimp only [D,Z,Y,G,U,N,A]
  rw [hessian_remainder hk p]
  ring

theorem sector_det_factor_pos {m t u p : ℝ} (s : DiskSector m t u p) (hm : 0≤m)
    (ht : t∈Ioo (0:ℝ) 1) : 0 < determinantFactor t (load m t u) p := by
  let k := load m t u
  have K : 0≤k := load_nonneg hm ht.1.le _
  have w : 0<1-k := sub_pos.mpr s.exterior
  have e : 0 ≤ (1-k)-(1+t*p)*taper t k := sub_nonneg.mpr (s.incline_bound ht)
  have x := mul_nonneg (mul_nonneg s.incline.le K) (ang_pos ht).le
  have D : 0 ≤ 3*(1+t*p)*k*ang t*(1-k) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) s.incline.le) K) (ang_pos ht).le) w.le
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (mul_pos (by norm_num) (sq_pos_of_pos w)) D) (mul_nonneg x e)

theorem sector_det_pos {m t u p : ℝ} (s : DiskSector m t u p) (hm : 0<m)
    (ht : t∈Ioo (0:ℝ) 1) :
    0 < Hpp t (load m t u)*Huu t (load m t u) p-(Hup t (load m t u) p)^2 := by
  let k := load m t u
  have K : 0<k := mul_pos (mul_pos hm (exp_pos _)) (pow_pos ht.1 _)
  rw [hessian_determinant s.exterior]
  exact mul_pos (mul_pos (gram_pos ht s.exterior p)
    (div_pos (mul_pos (mul_pos (mul_pos (by norm_num) K) (sq_pos_of_pos (ang_pos ht)))
      (sq_pos_of_pos s.incline)) (mul_pos (by norm_num) (pow_pos (sub_pos.mpr s.exterior) _))))
    (sector_det_factor_pos s hm.le ht)

theorem hessian_square (t k p a b : ℝ) :
    Hpp t k*hessianQ t k p a b =
      (Hpp t k*b+Hup t k p*a)^2 + (Hpp t k*Huu t k p-(Hup t k p)^2)*a^2 := by
  unfold hessianQ
  ring

theorem sector_hessian_positive {m t u p a b : ℝ} (s : DiskSector m t u p) (hm : 0<m)
    (ht : t∈Ioo (0:ℝ) 1) (nonzero : a≠0 ∨ b≠0) :
    0 < hessianQ t (load m t u) p a b := by
  let k := load m t u
  have D : 0 < Hpp t k := div_pos (ang_pos ht) (sub_pos.mpr s.exterior)
  by_cases z : a=0
  · have B : b≠0 := nonzero.resolve_left (not_not_intro z)
    simpa [hessianQ,z] using mul_pos D (sq_pos_of_ne_zero B)
  · have K := sector_det_pos s hm ht
    have W : 0 < Hpp t k*hessianQ t k p a b := by
      rw [hessian_square]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos K (sq_pos_of_ne_zero z))
    exact pos_of_mul_pos_right W D.le

#print axioms hessian_determinant
#print axioms sector_hessian_positive
end AdS4CFT3.DiskThermal.BlackBrane
