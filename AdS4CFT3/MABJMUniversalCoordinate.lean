import AdS4CFT3.MABJMUniversalRicci
/-! Actual universal Warner exterior: construct coordinate jets
from derivatives of the physical lapse and show the complete
Ricci/Maxwell stress equality, not only the formal radial factors.
This is the global static exterior for the universal twist,
not for generic magnetic charges. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Graviton Renyi.Shape.Tensor

def universalFields (g:ℝ)(i:I)(x:Point):J:=
  Twisted.Romans.jet x.r (warnerLapse g x.r) (warnerLapseD g x.r) (warnerLapseDD g x.r) x.ρ i

theorem universal_lapse_pos {g r:ℝ}(hg:0<g)(hr:sqrt (WarnerL2 g)/sqrt 2<r):
    0<warnerLapse g r:=by
  have p:0<WarnerL2 g:=by unfold WarnerL2;positivity
  have s:0<sqrt (WarnerL2 g):=sqrt_pos.mpr p
  have rp:0<r:= (by positivity : 0<sqrt (WarnerL2 g)/sqrt 2).trans hr
  rw [warner_lapse_rescale hg rp.ne']
  apply Twisted.Romans.lapse_pos
  exact (lt_div_iff₀ s).mpr (by simpa [div_eq_mul_inv,mul_comm] using hr)

theorem universal_coords {g:ℝ}(hg:0<g){x:Point}(hr:x.r≠0)(hz:x.ρ≠0)(hf:warnerLapse g x.r≠0)(i:I):
    Coords (universalFields g i) x:=by
  have df:=warner_lapse_deriv hg hr
  have dd:=warner_lapse_second g hr
  unfold universalFields Twisted.Romans.jet
  by_cases hi:i=0
  · simp only [hi,ite_true]
    apply Crad (fun t=>1/warnerLapse g t) (fun t=> -warnerLapseD g t/(warnerLapse g t)^2)
      (fun t=>2*(warnerLapseD g t)^2/(warnerLapse g t)^3-warnerLapseDD g t/(warnerLapse g t)^2) x
    · simpa using (hasDerivAt_const x.r (1:ℝ)).fun_div df hf
    · apply (dd.neg.fun_div (df.fun_pow 2) (pow_ne_zero 2 hf)).congr_deriv
      simp only [Pi.neg_apply];field_simp [hf];ring
  · by_cases hj:i=1
    · simp only [hi,hj,ite_false,ite_true]
      apply Crad (fun t=> -warnerLapse g t) (fun t=> -warnerLapseD g t) (fun t=> -warnerLapseDD g t) x
      · exact df.neg
      · exact dd.neg
    · simp only [hi,hj,ite_false]
      apply Chorm (Crad (fun t=>2*t^2) (fun t=>4*t) (fun _=>4) x (quadratic x.r) (q2 x.r))
      apply Cspace (fun t=>1/t^2) (fun t=> -2/t^3) (fun t=>6/t^4) x
      · simpa using scaled_inv_sq_deriv 1 hz
      · simpa using scaled_inv_sq_second 1 hz

theorem universal_coordinate_einstein {g:ℝ}(hg:0<g){x:Point}
    (hr:sqrt (WarnerL2 g)/sqrt 2<x.r)(hz:x.ρ≠0)(i j:I):
    coordinateRic (universalFields g) x i j=
      if i=j then (universalFields g i x).x*
        (-3/WarnerL2 g+(if i=0 ∨ i=1 then -1 else 1)*magneticNorm g (1/3) (1/3) (1/3)/(2*x.r^4)) else 0:=by
  have p:0<WarnerL2 g:=by unfold WarnerL2;positivity
  have rp:0<x.r:=(by positivity : 0<sqrt (WarnerL2 g)/sqrt 2).trans hr
  have hf:=universal_lapse_pos hg hr
  have nz(k:I):(universalFields g k x).x≠0:=by
    fin_cases k <;> simp [universalFields,Twisted.Romans.jet,radial,spread,hor,rp.ne',hf.ne',hz]
  rw [realization (universal_coords hg rp.ne' hz hf.ne') nz]
  change Ric (Twisted.Romans.jet _ _ _ _ _) i j=_
  rw [Twisted.Romans.curvature rp.ne' hf.ne' hz,universal_ricci_factor hg rp.ne']
  rfl

#print axioms universal_coordinate_einstein
end AdS4CFT3.MABJM.Magnetic
