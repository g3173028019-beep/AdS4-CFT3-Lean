import AdS4CFT3.STUMomentum
/-! # The exact (untruncated) scalar superpotential counterterm
Replacing the cubic local expression by the full supersymmetric
superpotential does not change any renormalized alternate-quantization
momentum. The outward normal and the scalar disk metric are retained. -/
noncomputable section
namespace AdS4CFT3.STU
open Real Filter Set
open scoped Topology
def S0 (p x:ℝ) := 1+p*x^2
def V0 (p x:ℝ) := sqrt ((1+p*x^3)*(1-p^2*x^3)/(S0 p x)^3)
def R0 (p x:ℝ) := V0 p x/S0 p x
def Rc (p e x:ℝ) := V0 p x/(1+e*x^3)
def Pfull (p e:ℝ) (v w:Triple) (i:Fin 3) (q:ℝ) : ℂ :=
  Pcut p v w i q + (scaledArea p q:ℝ)*
    (w i *((uv p q/q*(R0 p (uv p q)-1)/q):ℝ)
      +cof v i *(((uv p q/q)^2*(Rc p e (uv p q)-1)):ℝ))
lemma Rjet (p e:ℝ) : HasDerivAt (R0 p) 0 0 ∧ HasDerivAt (Rc p e) 0 0 := by
  have h:HasDerivAt (fun x:ℝ=>x^2) 0 0 := by simpa using (hasDerivAt_id' (0:ℝ)).fun_pow 2
  have h':HasDerivAt (fun x:ℝ=>x^3) 0 0 := by simpa using (hasDerivAt_id' (0:ℝ)).fun_pow 3
  have hS:HasDerivAt (S0 p) 0 0:=by apply ((h.const_mul p).const_add 1).congr_deriv;ring
  have D:HasDerivAt (fun x:ℝ=>1+p*x^3) 0 0:=by simpa using (h'.const_mul p).const_add 1
  have E:HasDerivAt (fun x:ℝ=>1-p^2*x^3) 0 0:=by simpa using (h'.const_mul (p^2)).const_sub 1
  have W:HasDerivAt (V0 p) 0 0:=by
    have H:=((D.mul E).div (hS.fun_pow 3) (by simp [S0])).sqrt (by simp [S0])
    apply H.congr_deriv;simp [S0]
  have De:HasDerivAt (fun x:ℝ=>1+e*x^3) 0 0:=by apply ((h'.const_mul e).const_add 1).congr_deriv;ring
  constructor
  · apply (W.div hS (by simp [S0])).congr_deriv;simp
  · apply (W.div De (by simp)).congr_deriv;simp
lemma pole_correction {p:ℝ} (hp:-1<p) (e:ℝ) : Tendsto (fun q:ℝ=>(R0 p (uv p q)-1)/q) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun q=>Rc p e (uv p q)-1) (𝓝[>] 0) (𝓝 0) := by
  have hd:0<1+p:=by linarith
  have h:=uv_deriv (p:=p) (q:=0) (by simpa [den] using hd.ne')
  have hx:uv p 0=0:=by simp [uv]
  have hR:HasDerivAt (fun q=>R0 p (uv p q)) 0 0 := by
    have H:=((hx.symm ▸ (Rjet p e).1) : HasDerivAt (R0 p) 0 (uv p 0)).comp 0 h;simpa [Function.comp_def] using H
  have hC:ContinuousAt (fun q=>Rc p e (uv p q)) 0:=((hx.symm ▸ (Rjet p e).2.continuousAt) : ContinuousAt (Rc p e) (uv p 0)).comp h.continuousAt
  refine ⟨?_,?_⟩
  · have H:=(hasDerivAt_iff_tendsto_slope_left_right.mp hR).2
    have hfun:(_root_.slope (fun q=>R0 p (uv p q)) 0)=(fun q=>(R0 p (uv p q)-1)/q):=by
      funext q;rw [_root_.slope_def_field,hx];simp [R0,V0,S0]
    rwa [hfun] at H
  · have H:ContinuousAt (fun q=>Rc p e (uv p q)-1) 0:=hC.sub continuousAt_const
    simpa only [hx,show Rc p e 0=1 by simp [Rc,V0,S0],sub_self] using H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
lemma exact_momentum {u:ℝ} (hu:|u|<1) (i:Fin 3) :
  Tendsto (Pfull (parm u) (parm u) (C u) (Ct u) i) (𝓝[>] 0) (𝓝 (momentum u i)) ∧
  Tendsto (Pfull (parm u) (-(parm u)^2) (Ct u) (C u) i) (𝓝[>] 0) (𝓝 (momentumT u i)) := by
  have h:=momentum_coeff_limit (p_range hu).1
  have H(e:ℝ) (v w:Triple) : Tendsto (fun q:ℝ=>Pfull (parm u) e v w i q-Pcut (parm u) v w i q) (𝓝[>] 0) (𝓝 0) := by
    have hp:=pole_correction (p_range hu).1 e
    have h₁:=h.2.1.mul hp.1
    have h₂:=(h.2.1.pow 2).mul hp.2
    have HH:=h.2.2.ofReal.mul (((h₁.ofReal).const_mul (w i)).add ((h₂.ofReal).const_mul (cof v i)))
    simpa [Pfull,mul_div_assoc] using HH
  obtain ⟨hZ,hT⟩:=momentum_limits hu i
  constructor
  · simpa using (H (parm u) (C u) (Ct u)).add hZ
  · simpa using (H (-(parm u)^2) (Ct u) (C u)).add hT
end AdS4CFT3.STU
