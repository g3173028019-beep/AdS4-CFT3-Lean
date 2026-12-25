import AdS4CFT3.HydroElectricRNDyonicCollisionMinor
/-!
# The finite-k transverse admittance comes from two true odd radial modes

Use Edalati–Jottar–Leigh, arXiv:1001.0779 (A.7)–(A.9), valid for
nonextremal RN. Their field Φ_+ has UV coefficient −c_+ a_y but
the odd radial potential with eigenvalue c_−; this opposite assignment
matters. The vanishing transverse metric source removes the common UV
term in (A.7). Difference of the *full* fields recovers the photon, so
its radial derivative gives the transverse current too, with no arbitrary
mixed response or extra source determinant.
-/
noncomputable section
open Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.Odd
open Collision

/-- EJL A.7 in inverse radius: the metric and common photon terms need
not be evaluated to extract the photon, at any radial position. -/
def phi (common c Y:ℂ):ℂ:=common-c*Y
theorem reconstruct {c e:ℂ} (ne:c≠e) (common Y:ℂ):
    (phi common e Y-phi common c Y)/(c-e)=Y:=by
  unfold phi;field_simp [sub_ne_zero.mpr ne];ring

/-- The transformed potential has the *other* RN root. Written after
multiplying the reciprocal-radius equation by f, so no spurious division
at a zero of f is needed in this identity. -/
theorem opposite_potential {a c e:ℂ} (sum:c+e=3*(1+a))
    (K u:ℂ):
    K-(3*(1+a)-c)*u+4*a*u^2=K-e*u+4*a*u^2:=by
  linear_combination (norm:=ring) u*sum

/-- At the boundary r_h=1 the Schwarzschild slope of a regular infalling
EF wave of UV value V and derivative P is P−sV.  The Y current is this
slope; E_y=−s a_y. The normalization cancels in their ratio. -/
def conductivity (t:Traces) (C freq:ℂ):ℂ:=
  ((av t-C*dif t)/src t-freq)/(-freq)

theorem electric_drive {x:Traces} {t:ℂ} (tt:t^2=x.eta) (nt:t≠0)
    (nv:src x≠0) {freq:ℂ} (nf:freq≠0) (C A:ℂ):
    let vp:=x.D+t*x.F
    let vm:=x.D-t*x.F
    let pp:=x.A+t*x.B
    let pm:=x.A-t*x.B
    let cp:=C+t
    let cm:=C-t
    let plusAmp:= -cp*A/vm
    let minusAmp:= -cm*A/vp
    plusAmp*vm= -cp*A ∧ minusAmp*vp= -cm*A ∧
    ((minusAmp*(pp-freq*vp)-plusAmp*(pm-freq*vm))/(cp-cm))=
      conductivity x C freq*(-freq*A):=by
  have prod:(x.D+t*x.F)*(x.D-t*x.F)=src x:=by unfold src;rw [←tt];ring
  have ds:(x.D+t*x.F)*(x.D-t*x.F)≠0:=prod ▸ nv
  have hp:=left_ne_zero_of_mul ds;have hm:=right_ne_zero_of_mul ds
  dsimp only;refine ⟨div_mul_cancel₀ _ hm,div_mul_cancel₀ _ hp,?_⟩
  unfold conductivity av dif;rw [←prod,←tt,show C+t-(C-t)=2*t by ring]
  field_simp [nf,hp,hm,nt];ring

/-- Opposite-channel source product is nonzero on the collision if the
UV value of the explicit central infalling seed is nonzero. Unlike the
polar Robin source, no numerator and denominator vanish together. -/
theorem regular_centre (P B V F C freq:ℂ) (v0:V≠0) (fs:freq≠0):
    let x:Traces:=⟨0,P,B,V,F⟩
    src x≠0 ∧ conductivity x C freq=
      (P/V-C*(B*V-P*F)/V^2-freq)/(-freq):=by
  dsimp [src,conductivity,av,dif]
  simp only [zero_mul,sub_zero]
  refine ⟨pow_ne_zero 2 v0,?_⟩;field_simp [v0,fs] <;> ring

/-- The physical chart is (k²−k*²,−iω−2πT); no square root of the
quasimomentum variable is required. -/
theorem analytic_admittance {η P B V F f:ℂ × ℂ → ℂ} {p:ℂ × ℂ}
    (hη:AnalyticAt ℂ η p) (hp:AnalyticAt ℂ P p) (hb:AnalyticAt ℂ B p)
    (hv:AnalyticAt ℂ V p) (hf:AnalyticAt ℂ F p) (hw:AnalyticAt ℂ f p)
    (same:η p=0) (v0:V p≠0) (fs:f p≠0) (C:ℂ):
    AnalyticAt ℂ (fun i=>conductivity ⟨η i,P i,B i,V i,F i⟩ C (f i)) p:=by
  have d:AnalyticAt ℂ (fun i=>V i^2-η i*F i^2) p:= (hv.pow 2).fun_sub (hη.fun_mul (hf.pow 2))
  have dn:V p^2-η p*F p^2≠0:=by simpa [same] using pow_ne_zero 2 v0
  have a:AnalyticAt ℂ (fun i=>P i*V i-η i*B i*F i) p:=
    (hp.fun_mul hv).fun_sub ((hη.fun_mul hb).fun_mul hf)
  have b:AnalyticAt ℂ (fun i=>B i*V i-P i*F i) p:=(hb.fun_mul hv).fun_sub (hp.fun_mul hf)
  exact ((((a.fun_sub (analyticAt_const.fun_mul b)).fun_div d dn).fun_sub hw).fun_div hw.neg (neg_ne_zero.mpr fs))

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.Odd
