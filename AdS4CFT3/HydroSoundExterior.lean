import AdS4CFT3.HydroSoundPolar
/-! # The regular ingoing polar field extends differentiably to the horizon
The chart does not differentiate a quotient by the vanishing blackening
factor at the horizon. Multiplication by f changes the entire coefficient
there into the differentiated radial force primitive. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Sound
def extension{a:ℝ}(ha:a<3)(p:E)(u:ℝ):=
 Hor.RN.d (K a p.1) (mix a p.1) u*flux ha p u-
 ((p.2+beta a p)*Hor.RN.d (K a p.1) (mix a p.1) u+mix a p.1*Hor.RN.f a u)*fld ha p u
lemma extension_eq{a:ℝ}(ha:a<3)(p:E):EqOn (W ha p) (extension ha p) (Icc (0:ℝ) 1):=by
 intro u hu
 have fl:Hor.RN.f a u*PP ha p u=flux ha p u:=by
   by_cases e:u=1
   · subst u;rw[(horizon_regular ha p).2.1];unfold PP;rw[(horizon_regular ha p).2.1,zero_div,mul_zero]
   · have fn:Hor.RN.f a u≠0:=Hor.RN.Radial.fE a u ▸ Axial.fn ha ⟨hu.1,lt_of_le_of_ne hu.2 e⟩
     unfold PP;field_simp[fn]
 unfold W Hor.RN.even extension;rw[mul_assoc,fl]
theorem horizon_differentiable{a:ℝ}(ha:a<3)(p:E):DifferentiableOn ℝ (W ha p) (Icc (0:ℝ) 1):=by
 apply DifferentiableOn.congr _ (extension_eq ha p)
 intro u _;apply DifferentiableAt.differentiableWithinAt
 have d:=(Hor.RN.dd (K a p.1) (mix a p.1) (u:ℂ)).comp_ofReal.differentiableAt
 have f:=(Hor.RN.fd (a:ℂ) (u:ℂ)).comp_ofReal.differentiableAt
 exact (d.mul (fluxD ha p u).differentiableAt).sub (((d.const_mul _).add (f.const_mul _)).mul (fldD ha p u).differentiableAt)
end AdS4CFT3.Planar.Hydro.Sound
