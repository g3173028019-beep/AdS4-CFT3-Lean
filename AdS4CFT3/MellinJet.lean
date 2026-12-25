import AdS4CFT3.MellinTaylor
/-! # The integrated Y11 contour projector really differentiates its nonlocal powers of V
The t- and u-exchange masters are kept on distinct unpinched contours. -/
namespace AdS4CFT3.MellinJet
open Real MeasureTheory Filter BarnesProfile BarnesFirst MellinExchangeMoment MellinQuadrature MellinProjection MellinRCurrent MellinTaylor
open scoped Topology
noncomputable section
def Kt (v:ℝ):ℂ:=let q:=line v;let q':=MellinAnomalous.complement v;-K₀ v*(D 2 q q'+C 2 q q'+T 2 q q')
def Ku (v:ℝ):ℂ:=let q:=line v;let q':=MellinAnomalous.complement v;-K₀ v*U 2 q' q
theorem adm₀:adm B₀:=integrand B₀ ki 0
theorem admx:adm Bx:=integrand Bx xi 0
theorem adm_add {K H:ℝ→ℂ}(k:adm K)(r:adm H):adm (fun y=>K y+H y):=by
  intro p;apply ((k p).add (r p)).congr;apply Filter.Eventually.of_forall;intro y;change _*K y+_*H y=_*(K y+H y);ring
theorem adm_scale (a:ℂ){K:ℝ→ℂ}(k:adm K):adm (fun y=>a*K y):=by
  intro p;apply ((k p).const_mul a).congr;apply Filter.Eventually.of_forall;intro y
  change a*(_*K y)=_*(_*_);ring
theorem adm_z {K:ℝ→ℂ}(k:adm K):adm (fun y=>z (1/4) y*K y):=by
  intro p;apply (k (mulZ 0 p)).congr;apply Filter.Eventually.of_forall;intro y;dsimp only;rw [eval_z];ring
theorem both_adm:adm Kt ∧ adm Ku:=by
  let A (y:ℝ):=(-4:ℂ)*Bx y + (-8*(π:ℂ)/9)*B₀ y + (-2*(π:ℂ)/9)*(z (1/4) y*B₀ y)
  have hA:adm A:=adm_add (adm_add (adm_scale _ admx) (adm_scale _ adm₀)) (adm_scale _ (adm_z adm₀))
  have E (v:ℝ):Kt v=A v+(-6*(π:ℂ))*B₀ v ∧ Ku v=A v:=by
    have h:=MellinAnomalous.qa v;have hs:=MellinAnomalous.sum v
    have hq:=crossed hs h.2.1 h.2.2 h.1
    simp only [Kt,Ku,A,B₀,Bx,hq.1,hq.2,direct,contactS _ _ hs];unfold line;constructor <;>ring
  constructor
  · simpa only [funext (fun v=>(E v).1)] using (adm_add hA (adm_scale (-6*(π:ℂ)) adm₀))
  · simpa only [funext (fun v=>(E v).2)] using hA
def correlator (V:ℝ):=channel 1 (-1) Kt V+channel (-1) 0 Ku V
theorem jet (n:ℕ){v:ℝ}(hv:0<v):iteratedDeriv n correlator v=
    B (density 1 (-1) n Kt v)+B (density (-1) 0 n Ku v):=by
  induction n generalizing v with
  | zero=>
    rw [←iter 1 (-1) 0 both_adm.1 hv,←iter (-1) 0 0 both_adm.2 hv];simp [correlator]
  | succ n ih=>
    rw [iteratedDeriv_succ]
    have H:iteratedDeriv n correlator=ᶠ[𝓝 v] (fun x=>B (density 1 (-1) n Kt x)+B (density (-1) 0 n Ku x)):=
      (show ∀ᶠ x in 𝓝 v,0<x from Ioi_mem_nhds hv).mono (fun _ hx=>ih hx)
    exact H.deriv_eq.trans ((d_integral 1 (-1) n both_adm.1 hv).add (d_integral (-1) 0 n both_adm.2 hv)).deriv
theorem bin_int (a b:ℚ)(n:ℕ)(K:ℝ→ℂ)(h:adm K):Integrable (fun y=>binomC (ν a b y) n*K y):=by
  simpa only [eval_taylor,ν] using h (MellinQuadrature.taylor a b n)
theorem coefficient (n:ℕ):iteratedDeriv n correlator 1/(n.factorial:ℂ)=B (pointCoeff n):=by
  rw [jet n (by norm_num),←iter 1 (-1) n both_adm.1 (by norm_num),←iter (-1) 0 n both_adm.2 (by norm_num),add_div,at_one 1 (-1) n both_adm.1,at_one (-1) 0 n both_adm.2]
  unfold B;rw [←mul_add,←integral_add (bin_int 1 (-1) n Kt both_adm.1) (bin_int (-1) 0 n Ku both_adm.2)]
  apply congrArg (fun w:ℂ=>((1/(2*π):ℝ):ℂ)*w);apply integral_congr_ae;apply Filter.Eventually.of_forall;intro y
  simp [ν,Kt,Ku,pointCoeff];ring
theorem projected (j:ℕ):
    (∑ k∈Finset.range (j+3),(anti (j+2) k:ℂ)*(iteratedDeriv (j+2-k) correlator 1/((j+2-k).factorial:ℂ)))=
    (π:ℂ)*(coeffBlock j:ℂ):=by simp only [coefficient];exact block j
#print axioms projected
end
end AdS4CFT3.MellinJet
