import AdS4CFT3.HorizonRNPhysicalPoleCurvature
import AdS4CFT3.HorizonRNSeedCertificate
/-! # A certified number for the pure-energy pole dispersion
In r_h=L=1 units, 193.748 < lim (k²−k*²)/(−iω−κ)² < 193.752 at Q²=3/5.
The displayed rational interval is a theorem about the global incoming
Einstein-Maxwell boundary problem, not a fit to nearby numerical modes. -/
noncomputable section
open Real Complex Set Filter
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hor.RN.Exceptional.Cert
open Mode Angular Skipping
def low:ℝ:=midpoint-3*eps/2
def high:ℝ:=midpoint+3*eps/2
lemma domain:0≤low ∧ low≤mass ∧ mass≤high ∧ high<1:=⟨by norm_num[low,midpoint,eps],mass_enclosure.1,mass_enclosure.2,by norm_num[high,midpoint,eps]⟩
lemma positive:0<1-mass:=sub_pos.mpr (domain.2.2.1.trans_lt domain.2.2.2)
lemma ev:Exceptional.e0= -(144/25:ℝ)*mass:=by unfold Exceptional.e0 M0 L0 kr chi mass a;ring
lemma hv:Exceptional.h0=72/25*(1-mass):=by unfold Exceptional.h0;rw[ev];unfold kr chi a;ring
lemma bform:Quotient.bend=5/3*(mass/(1-mass))^2:=by
 unfold Quotient.bend;rw[ev,hv];field_simp[positive.ne'] <;> ring
lemma ratio{u v:ℝ}(a:u≤v)(b:v<1):u/(1-u)≤v/(1-v):=by
 apply (div_le_div_iff₀ (sub_pos.mpr (a.trans_lt b)) (sub_pos.mpr b)).mpr;nlinarith
theorem certified:(193748/1000:ℝ)<Quotient.bend ∧ Quotient.bend<(193752/1000:ℝ):=by
 rw[bform]
 obtain ⟨lp,xl,xh,hp⟩:=domain
 have ml:=lp.trans xl;have xc:=xh.trans_lt hp
 have l:=ratio xl xc;have h:=ratio xh hp
 have lr:0≤low/(1-low):=div_nonneg lp (sub_nonneg.mpr (xl.trans_lt xc).le)
 have xr:0≤mass/(1-mass):=div_nonneg ml positive.le
 have hr:0≤high/(1-high):=div_nonneg (ml.trans xh) (sub_nonneg.mpr hp.le)
 have b₁:=mul_le_mul_of_nonneg_left ((sq_le_sq₀ lr xr).mpr l) (by norm_num : 0≤(5/3:ℝ))
 have b₂:=mul_le_mul_of_nonneg_left ((sq_le_sq₀ xr hr).mpr h) (by norm_num : 0≤(5/3:ℝ))
 exact ⟨lt_of_lt_of_le (by norm_num[low,midpoint,eps]) b₁, lt_of_le_of_lt b₂ (by norm_num[high,midpoint,eps])⟩
theorem measured_pole:∃B:ℝ,(193748/1000:ℝ)<B ∧ B<(193752/1000:ℝ) ∧
 Tendsto (fun w:ℂ=>((Quotient.poles w).1-Quotient.point.1)/((Quotient.poles w).2-Quotient.point.2)^2) (𝓝[≠]0) (𝓝 (B:ℂ)):=
 ⟨Quotient.bend,certified.1,certified.2,Quotient.bending.1⟩
end AdS4CFT3.Planar.Hor.RN.Exceptional.Cert

