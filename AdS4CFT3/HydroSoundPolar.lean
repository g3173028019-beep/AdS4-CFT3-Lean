import AdS4CFT3.HydroTransportMatrix
/-! # Physical charged polar Robin trace from an actual radial field
In the full nonextremal exterior the Darboux transform of the regular shear
solution solves the even Einstein--Maxwell master equation. In particular its
physical UV Robin source is not the Dirichlet value of either shear master. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 590000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Sound
open Hor.RN (Sector)
def beta(a:ℝ)(p:E):=K a p.1^2/(2*mix a p.1)
def PP{a:ℝ}(ha:a<3)(p:E)(u:ℝ):=flux ha p u/Hor.RN.f a u
def RR{a:ℝ}(ha:a<3)(p:E)(u:ℝ):=((2*p.2-Hor.RN.fp a u)*PP ha p u+Axial.pot a p u*fld ha p u)/Hor.RN.f a u
def W{a:ℝ}(ha:a<3)(p:E)(u:ℝ):=Hor.RN.even a (K a p.1) (mix a p.1) (beta a p) p.2 u (fld ha p u) (PP ha p u)
def W1{a:ℝ}(ha:a<3)(p:E)(u:ℝ):=Hor.RN.one (K a p.1) (mix a p.1) (beta a p) p.2 u (fld ha p u) (PP ha p u)
def W2{a:ℝ}(ha:a<3)(p:E)(u:ℝ):=Hor.RN.two (K a p.1) (mix a p.1) (beta a p) p.2 u (RR ha p u)
def ev{a:ℝ}(ha:a<3)(p:E):=(p.2^2+K a p.1/2)*src ha p-beta a p*Double.Jsrc ha p
def phi{a:ℝ}(ha:a<3)(p:E):=Hor.RN.Sch.phi a (K a p.1) (mix a p.1) p.2 (W ha p)
lemma fst_sector{a:ℝ}(h:0<a)(p:E)(hc:mix a p.1≠0):Sector a (K a p.1) (mix a p.1) (beta a p):=by
 constructor
 · unfold K mix c0;push_cast;field_simp[Complex.ofReal_ne_zero.mpr h.ne'] <;> ring
 · unfold beta;field_simp[hc]
lemma ppE{a u:ℝ}(ha:a<3){p:E}(unit:IsUnit (S ha p))(hu:u∈Ico (0:ℝ) 1):PP ha p u=DC.lift (P ha p) u:=by
 unfold PP;rw[Hor.RN.Radial.fE,←flux_eq ha unit ⟨hu.1,hu.2.le⟩];field_simp[Axial.fn ha hu]
theorem radial_wave{a:ℝ}(h:0<a)(ha:a<3){p:E}(unit:IsUnit (S ha p))(hc:mix a p.1≠0):
 Hor.RN.Radial.Wave a (K a p.1) (mix a p.1) (beta a p) p.2 (W ha p) (W1 ha p) (W2 ha p):=by
 apply Hor.RN.Radial.transform (fst_sector h p hc)
 · intro u hu;rw[ppE ha unit hu];exact fldD ha p u
 · intro u hu;obtain ⟨_,fl,df⟩:=charged_shear_equation ha unit ⟨hu.1,hu.2.le⟩
   have nf:Hor.RN.f a u≠0:=Hor.RN.Radial.fE a u ▸ Axial.fn ha hu
   apply (df.fun_div (Hor.RN.fd (a:ℂ) (u:ℂ)).comp_ofReal nf).congr_deriv
   unfold RR;rw[ppE ha unit hu,←fl,←Hor.RN.Radial.fE];unfold Axial.pot;field_simp[nf] <;> ring
 · intro u hu;have nf:Hor.RN.f a u≠0:=Hor.RN.Radial.fE a u ▸ Axial.fn ha hu
   unfold Hor.RN.odd RR Axial.pot Hor.RN.v;field_simp[nf] <;> ring
theorem horizon{a:ℝ}(ha:a<3)(p:E):W ha p 1= -(p.2+beta a p)*(K a p.1+mix a p.1):=by
 unfold W;rw[Complex.ofReal_one,Hor.RN.horizon,(horizon_regular ha p).1,mul_one]
lemma W0{a:ℝ}(ha:a<3){p:E}(unit:IsUnit (S ha p)):W ha p 0=K a p.1*Double.Jsrc ha p-(beta a p*K a p.1+mix a p.1)*src ha p:=by
 have ho:(0:ℝ)∈Ico 0 1:=by norm_num
 unfold W;rw[ppE ha unit ho,←fld_eq ha p (u:=0) (by norm_num)]
 change Hor.RN.even a _ _ _ _ (0:ℝ) (src ha p) (derivUV ha p)=_
 unfold Hor.RN.even Hor.RN.d Hor.RN.f Double.Jsrc;push_cast;ring
lemma W10{a:ℝ}(ha:a<3){p:E}(unit:IsUnit (S ha p)):W1 ha p 0=(p.2-beta a p)*(K a p.1*derivUV ha p-mix a p.1*src ha p):=by
 unfold W1;rw[ppE ha unit (by norm_num),←fld_eq ha p (u:=0) (by norm_num)]
 change Hor.RN.one _ _ _ _ (0:ℝ) (src ha p) (derivUV ha p)=_;simp[Hor.RN.one,Hor.RN.d]
theorem physical_uv{a:ℝ}(h:0<a)(ha:a<3){p:E}(unit:IsUnit (S ha p))(hc:mix a p.1≠0):
 Hor.RN.UV.source p.2 (W ha p 0) (W1 ha p 0)=K a p.1*ev ha p:=by
 have b:2*mix a p.1*beta a p=K a p.1^2:=(fst_sector h p hc).2
 unfold Hor.RN.UV.source ev;rw[W0 ha unit,W10 ha unit];unfold Double.Jsrc
 linear_combination (norm:=ring) (src ha p/2)*b
theorem physical_robin{a:ℝ}(h:0<a)(ha:a<3){p:E}(unit:IsUnit (S ha p))(hc:mix a p.1≠0)(hk:K a p.1≠0):
 phi ha p 0=W ha p 0/K a p.1 ∧ mix a p.1/K a p.1*phi ha p 0+deriv (phi ha p) 0=ev ha p:=by
 obtain ⟨v,z⟩:=Hor.RN.Sch.uv_robin ha (radial_wave h ha unit hc) hk
 refine ⟨v,?_⟩;change _*Hor.RN.Sch.phi _ _ _ _ _ 0+deriv (Hor.RN.Sch.phi _ _ _ _ _) 0=_
 rw[z,physical_uv h ha unit hc];field_simp[hk]
end AdS4CFT3.Planar.Hydro.Sound
