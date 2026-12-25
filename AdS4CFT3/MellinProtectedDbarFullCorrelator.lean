import AdS4CFT3.MellinProtectedDbarSmallULimit
import AdS4CFT3.MellinProtectedDbarMellinFubini
import AdS4CFT3.MellinProtectedShortChargeMatch
/-!
# The normalized small-U limit of the actual five-term [0040] correlator

No assumption about a shifted Mellin contour at infinity enters:
each positive D̄ is first integrated, then the finite source combination
is taken, then U→0⁺. Its full real double Mellin transform is checked
on an open strip in MellinProtectedDbarMellinFubini.genuine.
Matching an arbitrary CFT distribution from finitely many moments
is neither assumed nor asserted here.
-/
namespace AdS4CFT3.MellinProtectedDbarFullCorrelator
open Real Filter
open scoped Topology
open MellinProtectedDbarRealMellin (diagram)
open MellinProtectedDbarSmallULimit (actual_limit exchange)
open MellinProtectedCollinearDbar (collinear)
open MellinProtectedShortChargeMatch (dbarScale)
noncomputable section

def A (p:ℝ):=6*(p-2)*p
def B (p:ℝ):=4*(p-3)*(p-2)*(p+2)
def C (p:ℝ):=192+p*(p-1)*((p-1)*p-26)
def D (p:ℝ):= -312+4*p*(p*(p+2)-29)
def E (p:ℝ):=4*p*(p+8)+60
def combined (p U V:ℝ):=A p*diagram (p/2) 1 U V+B p*diagram (p/2) 2 U V+
    C p*diagram (p/2) 3 U V+D p*diagram (p/2) 4 U V+E p*diagram (p/2) 5 U V
def source (p U V:ℝ):=dbarScale p*combined p U V

theorem fresh {p v:ℝ} (hp:2<p) (hv:0<v):
    Tendsto (fun U=>combined p U v/U) (𝓝[>] 0)
      (𝓝 (12*p*Gamma (p/2)*collinear v)):=by
  have ha:1<p/2:=by linarith
  have A1:=actual_limit ha hv 0
  have B1:=actual_limit ha hv 1
  have C1:=actual_limit ha hv 2
  have D1:=actual_limit ha hv 3
  have E1:=actual_limit ha hv 4
  norm_num at A1 B1 C1 D1 E1
  have H:=(((((tendsto_const_nhds (x:=A p)).mul A1).add
    ((tendsto_const_nhds (x:=B p)).mul B1)).add
    ((tendsto_const_nhds (x:=C p)).mul C1)).add
    ((tendsto_const_nhds (x:=D p)).mul D1)).add
    ((tendsto_const_nhds (x:=E p)).mul E1)
  have g:=Gamma_add_one (s:=p/2-1) (by linarith)
  rw [show p/2-1+1=p/2 by ring] at g
  have Eq:A p*(Gamma (p/2-1)*collinear v)=12*p*Gamma (p/2)*collinear v:=by
    unfold A;rw [g];ring
  simp only [mul_zero,add_zero,Eq] at H
  apply H.congr'
  exact .of_forall fun U=>by unfold combined;ring

theorem double_source {v:ℝ} (hv:0<v):
    Tendsto (fun U=>combined 2 U v/U) (𝓝[>] 0) (𝓝 (24*collinear v)):=by
  have C1:=actual_limit (a:=3) (by norm_num) hv 0
  have D1:=actual_limit (a:=4) (by norm_num) hv 0
  have E1:=actual_limit (a:=5) (by norm_num) hv 0
  have g4:Gamma 4=6:=by convert! Gamma_nat_eq_factorial 3 using 1 <;> norm_num
  norm_num [g4] at C1 D1 E1
  have H:=((((tendsto_const_nhds (x:=(144:ℝ))).mul C1).add
    ((tendsto_const_nhds (x:=(-480:ℝ))).mul D1))).add
    ((tendsto_const_nhds (x:=(140:ℝ))).mul E1)
  convert H using 1
  · funext U
    unfold combined
    norm_num [A,B,C,D,E]
    rw [exchange 1 3,exchange 1 4,exchange 1 5];ring
  · congr 1;ring

theorem normalized {p v:ℝ} (hp:2≤p) (hv:0<v):
    Tendsto (fun U=>source p U v/U) (𝓝[>] 0)
      (𝓝 ((256/3)*p*(p^2-1)*collinear v)):=by
  have H:Tendsto (fun U=>combined p U v/U) (𝓝[>] 0)
      (𝓝 (12*p*Gamma (p/2)*collinear v)):=by
    rcases eq_or_lt_of_le hp with a|a
    · subst p;norm_num;exact double_source hv
    · exact fresh a hv
  have P:= (tendsto_const_nhds (x:=dbarScale p)).mul H
  have G:Gamma (p/2)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
  have E:dbarScale p*(12*p*Gamma (p/2)*collinear v)=(256/3)*p*(p^2-1)*collinear v:=by
    unfold dbarScale;field_simp <;> ring
  rw [E] at P
  apply P.congr';exact .of_forall fun U=>by unfold source;ring

/-- The leading amplitude after the bulk position and angular integrations
is compared with the independently localized OPE product, in the
normalization fixed by the generalized-free p=2 short multiplet. -/
theorem dictionary (p:ℕ) (hp:2≤p) {v:ℝ} (hv:0<v):
    Tendsto (fun U=>16*source p U v/U) (𝓝[>] 0)
      (𝓝 ((MellinMixedShortTreeData.p4 (p:ℚ):ℝ)*collinear v)):=by
  have H:=(tendsto_const_nhds (x:=(16:ℝ))).mul (normalized (p:=p) (by exact_mod_cast hp) hv)
  unfold MellinMixedShortTreeData.p4
  push_cast
  convert H using 1
  · funext U;ring
  · congr 1;ring
#print axioms double_source
#print axioms dictionary
end
end AdS4CFT3.MellinProtectedDbarFullCorrelator
