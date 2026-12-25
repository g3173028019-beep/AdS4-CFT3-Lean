import AdS4CFT3.RenyiFourMatter
/-! # Genuine coordinate Einstein equation for all unequal electric charges
The local chart is z=r−r_H>0; the angular section has metric
du²+e^(2u)dv². Both sides are actual derivatives of the metric, logarithmic
scalars, and gauge potentials. No prespecified Ricci tensor is used. -/
noncomputable section
namespace AdS4CFT3.Renyi.Four
open Real Graviton
structure Chart where
  b:V
  h:ℝ
  lines:∀r,h<r→∀i,0<r+b i
  exterior:∀r,h<r→0<lapse b r
def from_sources {x:V}(hx:∀i,0<x i)(hs:2<sum4 x)(he:1≤e2 x):Chart where
  b:=params x
  h:=bolt x
  lines:=fun _ hr=>line_pos hx hr.le
  exterior:=fun _ hr=>outer hx hs he hr
variable (c:Chart)
def wa(r:ℝ):=area c.b r
def wa₁(r:ℝ):=area1 (wa c r) (invsum c.b r)
def wa₂(r:ℝ):=area2 (wa c r) (invsum c.b r) (invsq c.b r)
def wu(r:ℝ):=lapse c.b r
def wu₁(r:ℝ):=U1 (wa c r) r (invsum c.b r)
def wu₂(r:ℝ):=U2 (wa c r) r (invsum c.b r) (invsq c.b r)
def vU(r:ℝ):= -wu₁ c r/(wu c r)^2
def vvU(r:ℝ):=2*(wu₁ c r)^2/(wu c r)^3-wu₂ c r/(wu c r)^2
lemma shiftD {f:ℝ→ℝ}{p h z:ℝ}(hd:HasDerivAt f p (h+z)):HasDerivAt (fun t=>f (h+t)) p z:=by
  apply (hd.comp z ((hasDerivAt_id' z).const_add h)).congr_deriv;ring
def shiftField(f p a:ℝ→ℝ)(df:∀r,c.h<r→HasDerivAt f (p r) r)(dp:∀r,c.h<r→HasDerivAt p (a r) r):Field:=
  Renyi.single (fun z=>f (c.h+z)) (fun z=>p (c.h+z)) (fun z=>a (c.h+z))
   (fun _ hz=>shiftD (df _ (by linarith))) (fun _ hz=>shiftD (dp _ (by linarith)))
def areaField:Field:=shiftField c (wa c) (wa₁ c) (wa₂ c)
  (fun r hr=>area_first _ (c.lines r hr)) (fun r hr=>area_second _ (c.lines r hr))
def timeField:Field:=shiftField c (wu c) (wu₁ c) (wu₂ c)
  (fun r hr=>lapse_first _ (c.lines r hr)) (fun r hr=>lapse_second _ (c.lines r hr))
def radialField:Field:=shiftField c (fun r=>1/wu c r) (vU c) (vvU c)
  (fun r hr=>by
    have l:=lapse_first _ (c.lines r hr)
    apply ((hasDerivAt_const r (1:ℝ)).fun_div l (c.exterior r hr).ne').congr_deriv;simp [vU,wu,wu₁,wa])
  (fun r hr=>by
    have a:wu c r≠0:=(c.exterior r hr).ne'
    have d:HasDerivAt (wu c) (wu₁ c r) r:=lapse_first _ (c.lines r hr)
    have e:HasDerivAt (wu₁ c) (wu₂ c r) r:=lapse_second _ (c.lines r hr)
    apply (e.neg.fun_div (d.fun_pow 2) (pow_ne_zero _ a)).congr_deriv
    unfold vvU;simp only [Pi.neg_apply];field_simp [a] <;> ring)
def field(i:I):Field:=if i=0 then radialField c else if i=1 then timeField c else if i=2 then (areaField c).prod Renyi.horo else areaField c
lemma jet(z u:ℝ):eval (field c) z u=warped (wa c (c.h+z)) (wa₁ c (c.h+z)) (wa₂ c (c.h+z))
    (wu c (c.h+z)) (wu₁ c (c.h+z)) (wu₂ c (c.h+z)) (exp (2*u)):=by
  funext i;fin_cases i <;> simp [eval,field,radialField,timeField,areaField,Renyi.horo,Renyi.single,shiftField,Field.prod,Grid.prod,warped,vU,vvU] <;> ring_nf <;> simp
def sourceFactor(b:V)(h r:ℝ)(i:I):= -e2 (fun j=>scalarX b j r)/2+
  (if i=0 then lapse b r*sum4 (fun j=>(deriv (psi b j) r)^2)/2 else 0)+
  (if i=0 ∨ i=1 then 1 else -1)*sum4 (fun j=>(deriv (gauge b h j) r)^2/(scalarX b j r)^2)
lemma warped_source {r:ℝ}(hr:c.h<r)(i:I):warpRic (wa c r) (wa₁ c r) (wa₂ c r) (wu c r) (wu₁ c r) (wu₂ c r) i=sourceFactor c.b c.h r i:=by
  have hl:=c.lines r hr
  have pp:0<P c.b r:=mul_pos (mul_pos (mul_pos (hl 0) (hl 1)) (hl 2)) (hl 3)
  have a:area c.b r≠0:=(sqrt_pos.mpr pp).ne'
  simp only [wa,wa₁,wa₂,wu,wu₁,wu₂,sourceFactor]
  rw [lapse_eq _ pp,einstein_reduction _ _ _ _ a,scalar_potential _ hl,scalar_kinetic _ hl,charge_eq _ _ hl]
  fin_cases i <;> simp [matter,wa]
theorem actual_Einstein(z u:ℝ)(hz:0<z)(i j:I):
    let g:=field c
    let e:=eval g z u
    ((∑k:I,(coordD k (fun t s=>gamma (eval g t s) k i j) z u-coordD j (fun t s=>gamma (eval g t s) k i k) z u))+
      ∑k:I,∑l:I,(gamma e k k l*gamma e l i j-gamma e k j l*gamma e l i k))=
      (if i=j then (e i).v*sourceFactor c.b c.h (c.h+z) i else 0):=by
  have hr:c.h<c.h+z:=by linarith
  have hl:=c.lines _ hr
  have pp:0<P c.b (c.h+z):=mul_pos (mul_pos (mul_pos (hl 0) (hl 1)) (hl 2)) (hl 3)
  have a:wa c (c.h+z)≠0:=(sqrt_pos.mpr pp).ne'
  have b:wu c (c.h+z)≠0:=(c.exterior _ hr).ne'
  have e:exp (2*u)≠0:=(exp_pos _).ne'
  have h0(k:I):(((field c k).jet z u).v)≠0:=by
    change (eval (field c) z u k).v≠0;rw [jet];fin_cases k <;> norm_num [warped,a,b,e]
  dsimp only;refine (ricci_from_actual_derivatives (field c) hz h0 i j).symm.trans ?_
  rw [jet,tensor _ _ _ _ _ _ _ a b e,warped_source c hr]
end AdS4CFT3.Renyi.Four
