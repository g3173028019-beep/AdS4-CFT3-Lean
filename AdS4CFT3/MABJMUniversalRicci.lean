import AdS4CFT3.MABJMUniversalExterior
/-! Universal Warner black-hole exterior, now with physical radius
rather than unit AdS units. Derive the exact lapse derivatives and
reuse the checked general static-hyperbolic Ricci formula. The
magnetic stress coefficient is the independently computed STU
norm, not a Maxwell charge fitted to the Einstein equation. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Graviton Renyi.Shape.Tensor

def warnerLapseD (g r:ℝ):ℝ:=2*r/WarnerL2 g-WarnerL2 g/(2*r^3)
def warnerLapseDD (g r:ℝ):ℝ:=2/WarnerL2 g+3*WarnerL2 g/(2*r^4)

theorem warner_lapse_deriv {g r:ℝ}(hg:0<g)(hr:r≠0):
    HasDerivAt (warnerLapse g) (warnerLapseD g r) r:=by
  unfold warnerLapse warnerLapseD
  rw [universal_magnetic_norm hg]
  have A:=((hasDerivAt_id' r).pow 2).div_const (WarnerL2 g)
  have B:HasDerivAt (fun r=>WarnerL2 g/2/(2*r^2)) (-WarnerL2 g/(2*r^3)) r:=by
    convert (hasDerivAt_const r (WarnerL2 g/2)).fun_div (((hasDerivAt_id' r).pow 2).const_mul 2) (by simpa only [Pi.pow_apply] using (mul_ne_zero (by norm_num: (2:ℝ)≠0) (pow_ne_zero 2 hr))) using 1
    simp only [Pi.pow_apply]
    field_simp [hr];ring
  convert (A.sub_const 1).fun_add B using 1 <;>ring

theorem warner_lapse_second (g:ℝ){r:ℝ}(hr:r≠0):
    HasDerivAt (warnerLapseD g) (warnerLapseDD g r) r:=by
  unfold warnerLapseD warnerLapseDD
  have A:=((hasDerivAt_id' r).const_mul 2).div_const (WarnerL2 g)
  have B:HasDerivAt (fun r=>WarnerL2 g/(2*r^3)) (-3*WarnerL2 g/(2*r^4)) r:=by
    convert (hasDerivAt_const r (WarnerL2 g)).fun_div (((hasDerivAt_id' r).pow 3).const_mul 2) (mul_ne_zero (by norm_num) (pow_ne_zero _ hr)) using 1
    simp only [Pi.pow_apply]
    field_simp [hr];ring
  convert A.fun_sub B using 1 <;>ring

theorem universal_ricci_factor {g r:ℝ}(hg:0<g)(hr:r≠0)(i:I):
    Twisted.Romans.ricFactor r (warnerLapse g r) (warnerLapseD g r) (warnerLapseDD g r) i=
      -3/WarnerL2 g+(if i=0 ∨ i=1 then -1 else 1)*magneticNorm g (1/3) (1/3) (1/3)/(2*r^4):=by
  have p:0<WarnerL2 g:=by unfold WarnerL2;positivity
  unfold Twisted.Romans.ricFactor warnerLapse warnerLapseD warnerLapseDD
  rw [universal_magnetic_norm hg]
  split_ifs <;>field_simp [hr,p.ne'] <;>ring

#print axioms warner_lapse_deriv
#print axioms universal_ricci_factor
end AdS4CFT3.MABJM.Magnetic
