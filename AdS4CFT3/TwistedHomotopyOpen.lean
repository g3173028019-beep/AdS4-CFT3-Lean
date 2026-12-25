import AdS4CFT3.TwistedHomotopyStage
import AdS4CFT3.TwistedContinuation
/-! # The actual all-rank homotopy has locally persistent regular solutions
The parameter is real and the Cartan space is complex viewed as a real
Banach space. The partial real derivative is computed in every complex
direction. At positive time its matrix is strictly dissipative; at zero
it is the identity. Thus the analytic implicit-function argument is valid
even though at t=0 all starting holonomies coincide. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Complex Finset Filter
open scoped Topology
def residual {N:ℕ}(p:ℝ×Point N):Point N:=field p.1 p.2-goal p.1
theorem open_chamber (N:ℕ):IsOpen {w:Point N|chamber w}:=by
  have E:{w:Point N|chamber w}=⋂i:Fin N,⋂j:Fin N,{w:Point N|(dif w i j).im∈Set.Ioo (-(Real.pi/2)) (Real.pi/2)}:=by ext w;simp [chamber,InStrip]
  rw [E];apply isOpen_iInter_of_finite;intro i;apply isOpen_iInter_of_finite;intro j
  exact isOpen_Ioo.preimage (by unfold dif;fun_prop)
attribute [local fun_prop] Complex.contDiffAt_log in
private theorem smooth_L {a:ℂ}(h:InStrip a):ContDiffAt ℝ 1 L a:=by
  obtain ⟨l,u⟩:=cut_free (inside h)
  have e:ContDiffAt ℂ 1 L a:=by
    unfold L;fun_prop (disch:=first | exact l | exact u)
  exact e.restrict_scalars ℝ
attribute [local irreducible] L in
theorem smooth_resid {N:ℕ}(t:ℝ){w:Point N}(h:chamber w):ContDiffAt ℝ 1 (@residual N) (t,w):=by
  have p(i j:Fin N):ContDiffAt ℝ 1 (fun y:ℝ×Point N=>L (dif y.2 i j)) (t,w):=by
    have d:ContDiffAt ℝ 1 (fun y:ℝ×Point N=>dif y.2 i j) (t,w):=by unfold dif;fun_prop
    exact ContDiffAt.comp (g:=L) (f:=fun y:ℝ×Point N=>dif y.2 i j) (t,w) (smooth_L (h i j)) d
  apply contDiffAt_pi.mpr;intro u
  have r:ContDiffAt ℝ 1 (fun y:ℝ×Point N=>row y.2 u) (t,w):=by
    cases u with
    | inl i=>exact ContDiffAt.sum (fun j _=>p i j)
    | inr j=>exact ContDiffAt.sum (fun i _=>p i j)
  unfold residual;change ContDiffAt ℝ 1 (fun y:ℝ×Point N=> y.2 u+(y.1:ℂ)*row y.2 u-goal y.1 u) (t,w)
  have tc:ContDiffAt ℝ 1 (fun y:ℝ×Point N=>(y.1:ℂ)) (t,w):=Complex.ofRealCLM.contDiff.contDiffAt.comp (t,w) contDiffAt_fst
  have x:ContDiffAt ℝ 1 (fun y:ℝ×Point N=>y.2 u) (t,w):=by fun_prop
  exact (x.add (tc.mul r)).sub (contDiffAt_const.add (tc.mul contDiffAt_const))
def linPath {N:ℕ}(w v:Point N)(s:ℂ):Point N:=fun u=>w u+s*v u
private theorem path_coord {N:ℕ}(w v:Point N)(u:Cartan N):HasDerivAt (fun s:ℂ=>linPath w v s u) (v u) 0:=by
  simpa [linPath] using ((hasDerivAt_id' (0:ℂ)).mul_const (v u)).const_add (w u)
private theorem path_dif {N:ℕ}(w v:Point N)(i j:Fin N):
    HasDerivAt (fun s:ℂ=>dif (linPath w v s) i j) (dif v i j) 0:=(path_coord w v (high j)).sub (path_coord w v (low i))
def jStage {N:ℕ}(t:ℝ)(w:Point N):Matrix (Cartan N) (Cartan N) ℂ:=
  jMatrix 1 (fun i j=>(t:ℂ)*scatter (Complex.exp (dif w i j)))
attribute [local irreducible] L scatter in
theorem partial_direction {N:ℕ}(t:ℝ){w:Point N}(h:chamber w)(v:Point N):
    HasDerivAt (fun s:ℂ=>residual (t,linPath w v s)) ((jStage t w).mulVec v) 0:=by
  have S(i j:Fin N):HasDerivAt (fun s:ℂ=>L (dif (linPath w v s) i j)) (scatter (Complex.exp (dif w i j))*dif v i j) 0:=by
    have H:=L_deriv (h i j)
    have e:dif (linPath w v 0) i j=dif w i j:=by simp [dif,linPath]
    have V:HasDerivAt L (scatter (Complex.exp (dif w i j))) (dif (linPath w v 0) i j):=e.symm ▸ H
    exact V.comp (0:ℂ) (path_dif w v i j)
  apply hasDerivAt_pi.mpr;intro u
  unfold jStage;rw [jac_action];cases u with
  | inl i=>
    have a:=HasDerivAt.fun_sum (u:=univ) (fun j _=>S i j)
    apply (((path_coord w v (low i)).add (a.const_mul (t:ℂ))).sub_const (goal t (low i))).congr_deriv
    simp only [tangent,dif,one_mul,Finset.mul_sum,mul_assoc,low,high]
  | inr j=>
    have a:=HasDerivAt.fun_sum (u:=univ) (fun i _=>S i j)
    apply (((path_coord w v (high j)).add (a.const_mul (t:ℂ))).sub_const (goal t (high j))).congr_deriv
    simp only [tangent,dif,one_mul,Finset.mul_sum,mul_assoc,low,high]
theorem jStage_nz {N:ℕ}{t:ℝ}(ht:0≤t){w:Point N}(h:chamber w):(jStage t w).det≠0:=by
  rcases ht.eq_or_lt with e|p
  · subst t;have J:jStage 0 w=1:=by
      ext u v;cases u <;>cases v <;>simp [jStage,jMatrix,Matrix.one_apply]
    rw [J,Matrix.det_one];exact one_ne_zero
  · apply det_ne_zero_dissipative (k:=1) one_ne_zero
    intro i j;have e:=scatter_dissipative (inside (h i j))
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero];nlinarith
theorem partial_fderiv {N:ℕ}(t:ℝ){w:Point N}(h:chamber w)(v:Point N):
    fderiv ℝ (@residual N) (t,w) (0,v)=(jStage t w).mulVec v:=by
  have D:HasDerivAt (fun s:ℝ=>(t,linPath w v (s:ℂ))) (0,v) 0:=by
    apply HasDerivAt.prodMk (hasDerivAt_const _ _)
    apply hasDerivAt_pi.mpr;intro u;exact (path_coord w v u).comp_ofReal
  have e:(t,linPath w v (↑(0:ℝ):ℂ))=(t,w):=by congr 1;funext u;simp [linPath]
  have d:=((smooth_resid t h).differentiableAt one_ne_zero).hasFDerivAt
  have V:=d.comp_hasDerivAt_of_eq (0:ℝ) D e.symm
  have c:HasDerivAt (fun s:ℂ=>residual (t,linPath w v s)) ((jStage t w).mulVec v) ((0:ℝ):ℂ):=by simpa only [Complex.ofReal_zero] using partial_direction t h v
  have realc:HasDerivAt (fun s:ℝ=>residual (t,linPath w v (s:ℂ))) ((jStage t w).mulVec v) 0:=by
    apply hasDerivAt_pi.mpr;intro u;exact (hasDerivAt_pi.mp c u).comp_ofReal
  exact V.unique realc
theorem open_state {N:ℕ}(t:TwistedContinuation.Interval)(w:Point N)(S:State t w):
    ∀ᶠ s:TwistedContinuation.Interval in 𝓝 t,∃v:Point N,State s v:=by
  let D:=fderiv ℝ (@residual N) ((t:ℝ),w);let J:=D.comp (ContinuousLinearMap.inr ℝ ℝ (Point N))
  have hd:HasStrictFDerivAt residual D ((t:ℝ),w):=(smooth_resid _ S.1).hasStrictFDerivAt ((smooth_resid _ S.1).differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have ji:Function.Injective (jStage t w).mulVec:=Matrix.mulVec_injective_iff_isUnit.mpr
    ((jStage t w).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (jStage_nz t.2.1 S.1)))
  have eq(v:Point N):J v=(jStage t w).mulVec v:=partial_fderiv t S.1 v
  have inj:Function.Injective J:=fun a b e=>ji ((eq a).symm.trans (e.trans (eq b)))
  let equiv:Point N≃L[ℝ]Point N:=((J:Point N→ₗ[ℝ]Point N).linearEquivOfInjective inj rfl).toContinuousLinearEquiv
  have H:J.IsInvertible:=⟨equiv,rfl⟩
  have root:TwistedContinuation.Root residual {x:Point N|chamber x} t w:=⟨S.1,sub_eq_zero.mpr S.2⟩
  have G:=TwistedContinuation.local_persistence residual _ (open_chamber N) t w root D hd H
  filter_upwards [G] with s hs;obtain ⟨v,hv⟩:=hs;exact ⟨v,hv.1,sub_eq_zero.mp hv.2⟩
#print axioms open_state
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
