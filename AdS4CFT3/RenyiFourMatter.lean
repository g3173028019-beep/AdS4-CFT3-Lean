import AdS4CFT3.RenyiFourCurvature
/-! # Actual STU scalar and gauge response in the four-electric-charge geometry
The constrained logarithmic scalars ψᵢ=log Xᵢ have Σψᵢ=0. The three
independent equations are precisely the four projected variations (subtract
their mean). F=dA is differentiated, rather than inferred from a charge. -/
noncomputable section
namespace AdS4CFT3.Renyi.Four
open Real Set
def invL(b:V)(i:Fin 4)(r:ℝ):=1/(r+b i)
def psi(b:V)(i:Fin 4)(r:ℝ):=log (scalarX b i r)
def drift(b:V)(i:Fin 4)(r:ℝ):=invsum b r/4-invL b i r
def sflux(b:V)(i:Fin 4)(r:ℝ):=(P b r-r^2)*drift b i r
def drive(b:V)(i:Fin 4)(r:ℝ):=(1-r*invL b i r)^2+P b r*invL b i r*(invsum b r-invL b i r)
lemma invLD(b:V)(i:Fin 4){r:ℝ}(hl:r+b i≠0):HasDerivAt (invL b i) (-(invL b i r)^2) r:=by
  apply ((hasDerivAt_const r (1:ℝ)).fun_div ((hasDerivAt_id' r).add_const (b i)) hl).congr_deriv;unfold invL;field_simp [hl] <;> ring
lemma driftD(b:V)(i:Fin 4){r:ℝ}(hl:∀j,r+b j≠0):HasDerivAt (drift b i) (-invsq b r/4+(invL b i r)^2) r:=by
  apply (((invsumD b hl).div_const 4).fun_sub (invLD b i (hl i))).congr_deriv;ring
lemma psi_first (b:V)(i:Fin 4){r:ℝ}(hl:∀i,0<r+b i):HasDerivAt (psi b i) (drift b i r) r:=by
  have pp:0<P b r:=mul_pos (mul_pos (mul_pos (hl 0) (hl 1)) (hl 2)) (hl 3)
  have a:0<area b r:=sqrt_pos.mpr pp
  have hX:0<scalarX b i r:=div_pos (sqrt_pos.mpr a) (hl i)
  apply ((((area_first b hl).sqrt a.ne').fun_div ((hasDerivAt_id' r).add_const (b i)) (hl i).ne').log hX.ne').congr_deriv
  have hs:(sqrt (area b r))^2=area b r:=sq_sqrt a.le
  simp only [area1,drift,invL,scalarX]
  set t:=sqrt (area b r)
  have ht:t≠0:=(sqrt_pos.mpr a).ne'
  rw [←hs];field_simp [(hl i).ne',ht] <;> ring
lemma product_scalars(b:V){r:ℝ}(hl:∀i,0<r+b i):prod4 (fun i=>scalarX b i r)=1:=by
  have pp:0<P b r:=mul_pos (mul_pos (mul_pos (hl 0) (hl 1)) (hl 2)) (hl 3)
  have a:0<area b r:=sqrt_pos.mpr pp
  calc _=(sqrt (area b r))^4/P b r:=by unfold prod4 scalarX P;field_simp [fun i=>(hl i).ne'] <;> ring
       _=1:=by rw [show (sqrt (area b r))^4=((sqrt (area b r))^2)^2 by ring,sq_sqrt a.le,show area b r^2=P b r from sq_sqrt pp.le];exact div_self pp.ne'
lemma profile_gauge_deriv(b:V)(h:ℝ)(i:Fin 4){r:ℝ}(hl:r+b i≠0):
    HasDerivAt (gauge b h i) (-b i/(2*(r+b i)^2)) r:=by
  apply ((((hasDerivAt_const r (b i)).fun_div ((hasDerivAt_id' r).add_const (b i)) hl).sub_const (b i/(h+b i))).div_const 2).congr_deriv;field_simp [hl] <;> ring
lemma mean_drive(b:V)(r:ℝ):
    sum4 (fun i=>drive b i r)=4-2*r*invsum b r+r^2*invsq b r+P b r*((invsum b r)^2-invsq b r):=by
  simp only [sum4,drive,invsum,invsq,invL,one_div,←inv_pow];ring
lemma scalar_eq(b:V)(i:Fin 4){r:ℝ}(hl:∀i,0<r+b i):
    deriv (sflux b i) r+drive b i r-sum4 (fun j=>drive b j r)/4=0:=by
  have nz(j):r+b j≠0:=(hl j).ne'
  have dd:=((dpoly b r).fun_sub ((hasDerivAt_id' r).fun_pow 2)).fun_mul (driftD b i nz)
  unfold sflux;rw [dd.deriv,mean_drive,logarithmic b nz]
  change (_-_) * drift b i r + _ + _ - _ = 0
  change (P b r*invsum b r-↑(2:ℕ)*r^(2-1)*1)*drift b i r+_+_-_=0
  unfold drift drive;ring
lemma charge_eq(b:V)(h:ℝ){r:ℝ}(hl:∀i,0<r+b i):
    sum4 (fun i=>(deriv (gauge b h i) r)^2/(scalarX b i r)^2)=chargeTerm (area b r) r (invsum b r) (invsq b r):=by
  have pp:0<P b r:=mul_pos (mul_pos (mul_pos (hl 0) (hl 1)) (hl 2)) (hl 3)
  have a:0<area b r:=sqrt_pos.mpr pp
  have z(i:Fin 4):(deriv (gauge b h i) r)^2/(scalarX b i r)^2= (1-r*invL b i r)^2/(4*area b r):=by
    rw [(profile_gauge_deriv b h i (hl i).ne').deriv]
    unfold scalarX invL
    rw [show (sqrt (area b r)/(r+b i))^2=area b r/(r+b i)^2 by rw [div_pow,sq_sqrt a.le]]
    field_simp [a.ne',(hl i).ne'] <;> ring
  have s:sum4 (fun i=>(1-r*invL b i r)^2)=4-2*r*invsum b r+r^2*invsq b r:=by
    simp only [sum4,invL,invsum,invsq,one_div,←inv_pow];ring
  unfold chargeTerm;rw [←s];unfold sum4;simp only [z];ring
lemma scalar_kinetic(b:V){r:ℝ}(hl:∀i,0<r+b i):sum4 (fun i=>(deriv (psi b i) r)^2)=invsq b r-(invsum b r)^2/4:=by
  simp only [sum4,(psi_first b _ hl).deriv,drift,invL,invsum,invsq,one_div,←inv_pow];ring
lemma scalar_potential(b:V){r:ℝ}(hl:∀i,0<r+b i):
    e2 (fun i=>scalarX b i r)=potential (area b r) (invsum b r) (invsq b r):=by
  have pp:0<P b r:=mul_pos (mul_pos (mul_pos (hl 0) (hl 1)) (hl 2)) (hl 3)
  have a:0<area b r:=sqrt_pos.mpr pp
  have X(i:Fin 4):scalarX b i r=sqrt (area b r)*invL b i r:=by unfold scalarX invL;ring
  calc _=(sqrt (area b r))^2*((invsum b r)^2-invsq b r)/2:=by simp only [e2,X,invsum,sum4,invsq,invL,one_div,←inv_pow];ring
       _=_:=by rw [sq_sqrt a.le,potential]
end AdS4CFT3.Renyi.Four
