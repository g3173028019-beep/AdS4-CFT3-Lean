import AdS4CFT3.RenyiFourEinstein
/-! # Closed matter equations and the original Euclidean STU action
The projected scalar force uses actual electric F=dA and scalar X,
including the zero-sum constraint. The computation of the bulk integral
is justified *from* the trace of Einstein, not a separate assumption. -/
noncomputable section
namespace AdS4CFT3.Renyi.Four
open Real Filter Set Graviton
open scoped Topology
def physicalFlux(b:V)(i:Fin 4)(r:ℝ):=area b r*lapse b r*deriv (psi b i) r
def physicalForce(b:V)(h:ℝ)(i:Fin 4)(r:ℝ):=4*area b r*(deriv (gauge b h i) r)^2/(scalarX b i r)^2+
  area b r*scalarX b i r*(sum4 (fun j=>scalarX b j r)-scalarX b i r)
lemma physical_flux(b:V)(i:Fin 4){r:ℝ}(hl:∀i,0<r+b i):physicalFlux b i r=sflux b i r:=by
  have pp:0<P b r:=mul_pos (mul_pos (mul_pos (hl 0) (hl 1)) (hl 2)) (hl 3)
  have a:area b r≠0:=(sqrt_pos.mpr pp).ne'
  rw [physicalFlux,(psi_first b i hl).deriv];unfold lapse sflux;field_simp [a] <;> ring
lemma physical_force(b:V)(h:ℝ)(i:Fin 4){r:ℝ}(hl:∀i,0<r+b i):physicalForce b h i r=drive b i r:=by
  have pp:0<P b r:=mul_pos (mul_pos (mul_pos (hl 0) (hl 1)) (hl 2)) (hl 3)
  have a:0<area b r:=sqrt_pos.mpr pp
  have X(j:Fin 4):scalarX b j r=sqrt (area b r)*invL b j r:=by unfold scalarX invL;ring
  have e:4*area b r*(deriv (gauge b h i) r)^2/(scalarX b i r)^2=(1-r*invL b i r)^2:=by
    rw [(profile_gauge_deriv b h i (hl i).ne').deriv]
    unfold scalarX invL;rw [show (sqrt (area b r)/(r+b i))^2=area b r/(r+b i)^2 by rw [div_pow,sq_sqrt a.le]]
    field_simp [a.ne',(hl i).ne'] <;> ring
  have su:sum4 (fun j=>scalarX b j r)=sqrt (area b r)*invsum b r:=by simp only [sum4,X,invsum,invL];ring
  unfold physicalForce drive;rw [e,su,X]
  have aa:area b r^2=P b r:=sq_sqrt pp.le
  have s:(sqrt (area b r))^2=area b r:=sq_sqrt a.le
  calc _=(1-r*invL b i r)^2+area b r*(sqrt (area b r))^2*invL b i r*(invsum b r-invL b i r):=by ring
       _=_:=by rw [s,←sq,aa]
theorem physical_scalar_equation(b:V)(h:ℝ)(i:Fin 4){r:ℝ}(hl:∀i,0<r+b i):
    deriv (physicalFlux b i) r+physicalForce b h i r-sum4 (fun j=>physicalForce b h j r)/4=0:=by
  have ne:∀ᶠ t:ℝ in 𝓝 r,∀j,0<t+b j:=Filter.eventually_all.mpr (fun j=>
    (continuous_id.add (continuous_const (y:=b j))).continuousAt.tendsto.eventually_const_lt (hl j))
  have eq:physicalFlux b i=ᶠ[𝓝 r] sflux b i:=ne.mono (fun t ht=>physical_flux b i ht)
  simp only [eq.deriv_eq,physical_force _ _ _ hl];exact scalar_eq b i hl
def scalarR(c:Chart)(r u:ℝ):=let A:=wa c r;let g:=warped A (wa₁ c r) (wa₂ c r) (wu c r) (wu₁ c r) (wu₂ c r) (exp (2*u))
  ∑i:I,ricci g i i/(g i).v
def lagrangian(c:Chart)(r u:ℝ):=scalarR c r u-lapse c.b r*sum4 (fun j=>(deriv (psi c.b j) r)^2)/2-
  2*sum4 (fun j=>(deriv (gauge c.b c.h j) r)^2/(scalarX c.b j r)^2)+e2 (fun j=>scalarX c.b j r)
lemma trace_from_geometry(c:Chart){r:ℝ}(hr:c.h<r)(u:ℝ):
    scalarR c r u= -2*e2 (fun j=>scalarX c.b j r)+lapse c.b r*sum4 (fun j=>(deriv (psi c.b j) r)^2)/2:=by
  have hl:=c.lines r hr
  have pp:0<P c.b r:=mul_pos (mul_pos (mul_pos (hl 0) (hl 1)) (hl 2)) (hl 3)
  have ha:wa c r≠0:=(sqrt_pos.mpr pp).ne'
  have hu:wu c r≠0:=(c.exterior r hr).ne';have hh:exp (2*u)≠0:=(exp_pos _).ne'
  let g:=warped (wa c r) (wa₁ c r) (wa₂ c r) (wu c r) (wu₁ c r) (wu₂ c r) (exp (2*u))
  have gp(i:I):(g i).v≠0:=by fin_cases i <;> norm_num [g,warped,ha,hu,hh]
  unfold scalarR;dsimp only
  simp_rw [tensor _ _ _ _ _ _ _ ha hu hh,if_true,warped_source c hr]
  change ∑i:I,((g i).v*sourceFactor c.b c.h r i)/(g i).v=_
  simp_rw [mul_div_cancel_left₀ _ (gp _)]
  norm_num [Fin.sum_univ_four,sourceFactor];ring
theorem actual_bulk(c:Chart){r:ℝ}(hr:c.h<r)(u:ℝ):
    -(area c.b r)/2*lagrangian c r u=bareDensity c.b r:=by
  have hl:=c.lines r hr
  unfold lagrangian;rw [trace_from_geometry c hr u,Vfield _ hl]
  simp only [sum4,(profile_gauge_deriv c.b c.h _ (hl _).ne').deriv,neg_div,neg_sq]
  ring
end AdS4CFT3.Renyi.Four
