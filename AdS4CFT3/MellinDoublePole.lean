import AdS4CFT3.MellinSinglet
import AdS4CFT3.MellinGamma
/-! # The actual s=2 external Gamma double pole isolates U log U
Subtract the constant U from U^{s/2}; its difference quotient leaves a
genuine simple-pole residue. All other analytic pieces are U times a
U-independent coefficient, and cannot contribute U log U. -/
namespace AdS4CFT3.MellinDoublePole
open Filter Set Real MellinTree MellinTreePole MellinScalarTower MellinSpin MellinSinglet
open scoped Topology
noncomputable section
def clean (s:ℂ):=Regular s ∧ s≠0 ∧ s+2≠0
def closedEx (l x y z s w:ℂ):=l*(D s w x y z*F s+H s w x y z)
theorem lex {s t u:ℂ→ℂ} {c:ℂ} (hs:ContinuousAt s c) (h:clean (s c)) (l x y z:ℂ):
    (fun v=>exchange l (s v) (t v) (u v) x y z)=ᶠ[𝓝 c] fun v=>closedEx l x y z (s v) (t v-u v):=by
  have E:∀ᶠ v in 𝓝 c,Regular (s v) ∧ s v≠0 ∧ s v+2≠0:=hs.tendsto.eventually ((near h.1).and (polene _ h.2.1 h.2.2))
  filter_upwards [E] with v hv
  exact MellinTree.closed hv.2.1 hv.2.2 hv.1 l _ _ x y z

theorem cex {s w:ℂ→ℂ} {c:ℂ} (hs:ContinuousAt s c) (hw:ContinuousAt w c) (h:clean (s c)) (l x y z:ℂ):
    ContinuousAt (fun v=>closedEx l x y z (s v) (w v)) c:=by
  have hc:ContinuousAt F (s c):=(MellinPole.F_holomorphic (s:=s c) h.1).continuousAt
  have hf:ContinuousAt (F ∘ s) c:=hc.comp (f:=s) hs
  have hh:=((dcont hs hw h.2.1 h.2.2 x y z).mul hf).add (hcont hs hw h.2.1 h.2.2 x y z)
  exact (continuousAt_const (y:=l)).mul hh
theorem econt {s t u:ℂ→ℂ} {c:ℂ} (hs:ContinuousAt s c) (ht:ContinuousAt t c) (hu:ContinuousAt u c)
    (h:clean (s c)) (l x y z:ℂ):ContinuousAt (fun v=>exchange l (s v) (t v) (u v) x y z) c:=
  (continuousAt_congr (lex (t:=t) (u:=u) hs h l x y z)).2 (cex hs (ht.sub hu) h l x y z)
theorem scont {t:ℂ} (ht:clean t) (hu:clean (2-t)) (l:ℂ):
    ContinuousAt (fun s:ℂ=>sing (amplitude l s t (4-s-t))) 2:=by
  let s (v:ℂ):=v
  let tc (v:ℂ):=t
  let u (v:ℂ):=4-v-t
  have h2:clean (s 2):=⟨by simpa [s] using MellinShift.regularEven 1,by norm_num [s],by norm_num [s]⟩
  have hu':clean (u 2):=by rw [show u 2=2-t by dsimp only [u];ring];exact hu
  have hsc:ContinuousAt s 2:=continuousAt_id
  have htc:ContinuousAt tc 2:=continuousAt_const
  have huc:ContinuousAt u 2:=by unfold u;fun_prop
  have M (x y z:ℂ):ContinuousAt (fun v=>amplitude l (s v) (tc v) (u v) x y z) 2:=
    (((econt hsc htc huc h2 l x y z).add (econt htc hsc huc ht l z y x)).add
        (econt huc htc hsc hu' l y x z)).add (ccont hsc htc huc l x y z)
  change ContinuousAt (fun v=>sing (amplitude l (s v) (tc v) (u v))) 2
  simp only [sing,project,components];fun_prop (disch:=exact M _ _ _)

def powU (U:ℝ) (s:ℂ):=Complex.exp ((s/2)*(log U:ℂ))
theorem pval {U:ℝ}(hU:0<U):powU U 2=(U:ℂ):=by rw [powU,div_self (by norm_num : (2:ℂ)≠0),one_mul,←Complex.ofReal_exp,exp_log hU]
theorem pderiv {U:ℝ}(hU:0<U): HasDerivAt (powU U) (((U:ℂ)*(log U:ℂ))/2) 2:=by
  have h:=(((hasDerivAt_id (2:ℂ)).div_const 2).mul_const (log U:ℂ)).cexp
  convert! h using 1
  change (U:ℂ)*(log U:ℂ)/2=powU U 2*(1/2*(log U:ℂ))
  rw [pval hU];ring

def outer (t s:ℂ):=Complex.Gamma (1-t/2)^2*Complex.Gamma (1-(4-s-t)/2)^2
def pref (l t s:ℂ):=outer t s*sing (amplitude l s t (4-s-t))
theorem precont {t:ℂ} (ht:clean t)(hu:clean (2-t))(hr:0<t.re)(l:ℂ): ContinuousAt (pref l t) 2:=by
  have hz:0<(1-(4-(2:ℂ)-t)/2).re:=by norm_num [Complex.div_re,Complex.sub_re];linarith
  have arg:ContinuousAt (fun s:ℂ=>1-(4-s-t)/2) 2:=by fun_prop
  have hg:ContinuousAt (fun s:ℂ=>Complex.Gamma (1-(4-s-t)/2)) 2:= (Complex.hasDerivAt_Gamma_of_re_pos hz).continuousAt.comp (f:=fun s:ℂ=>1-(4-s-t)/2) arg
  exact (continuousAt_const.mul (hg.pow 2)).mul (scont ht hu l)

theorem main_pole : Tendsto (fun s:ℂ=>(s-2)^2*Complex.Gamma (1-s/2)^2) (𝓝[≠] 2) (𝓝 4):=by
  have hc:ContinuousAt (fun s:ℂ=>4*Complex.Gamma (2-s/2)^2) 2:=by
    have hg:ContinuousAt (fun s:ℂ=>Complex.Gamma (2-s/2)) 2 := Complex.continuousAt_Gamma_one.comp_of_eq (by fun_prop) (by norm_num)
    exact continuousAt_const.mul (hg.pow 2)
  have H:Tendsto (fun s:ℂ=>4*Complex.Gamma (2-s/2)^2) (𝓝[≠] 2) (𝓝 4):=by
    have e:=hc.continuousWithinAt.tendsto (s:={(2:ℂ)}ᶜ);norm_num at e;exact e
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hn':s≠2:=hs
  have hn:1-s/2≠0:=by intro e;apply hn';linear_combination -2*e
  rw [show 2-s/2=(1-s/2)+1 by ring,Complex.Gamma_add_one _ hn];ring

/-- Residue of the part that carries the logarithm, before the signed
clockwise ds/(4πi) factor −1/2 is applied. -/
theorem log_residue {U:ℝ} (hU:0<U) {t:ℂ} (ht:clean t)(hu:clean (2-t))(hr:0<t.re)(l:ℂ) :
    Tendsto (fun s:ℂ=>(s-2)*(powU U s-(U:ℂ))*Complex.Gamma (1-s/2)^2*pref l t s)
      (𝓝[≠] 2) (𝓝 (2*(U:ℂ)*(log U:ℂ)*pref l t 2)) :=by
  have h:=hasDerivAt_iff_tendsto_slope.mp (pderiv hU)
  simp only [slope_fun_def_field,pval hU] at h
  have H:=(main_pole.mul h).mul ((precont ht hu hr l).continuousWithinAt.tendsto (s:={(2:ℂ)}ᶜ))
  rw [show (4:ℂ)*((U:ℂ)*↑(log U)/2)*pref l t 2=2*(U:ℂ)*↑(log U)*pref l t 2 by ring] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change ((s-2)^2*Complex.Gamma (1-s/2)^2)*((powU U s-(U:ℂ))/(s-2))*pref l t s=_
  field_simp [sub_ne_zero.mpr hs] <;>ring
#print axioms log_residue
end
end AdS4CFT3.MellinDoublePole
