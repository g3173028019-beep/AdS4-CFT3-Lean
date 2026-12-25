import AdS4CFT3.HydroElectricRNDyonicChargeNeighborhood
import AdS4CFT3.HydroElectricRNDyonicCollisionMinor
/-!
# Both genuine UV Darboux rows at a moving total charge

The polar intertwiner of an ingoing axial wave uses the wave's UV
value, UV derivative, and radial integral. On the two-sheeted EJL
spectral cover these are all even/odd pairs. Square-root-free
multiplication gives the holomorphic pair; specialization to either
root gives the original measured trace. The chaos section has a
zero of one full source/response row for every regular total charge.
-/
noncomputable section
open Complex
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.ChargeVariation.Fold
open Longitudinal.Collision

structure Moments where
  ve:ℂ
  vo:ℂ
  pe:ℂ
  po:ℂ
  ie:ℂ
  io:ℂ

def c (p:Parameters):ℂ:=ChargeVariation.center (charge p)
def xo (p:Parameters):ℂ:=mom p^2/(2*(c p^2-p.2.1))
def xe (p:Parameters):ℂ:=freq p-c p*xo p
def le (p:Parameters) (m:Moments):ℂ:=mom p*m.ve+2*(c p*m.ie+p.2.1*m.io)
def lo (p:Parameters) (m:Moments):ℂ:=mom p*m.vo+2*(c p*m.io+m.ie)
def me (p:Parameters) (m:Moments):ℂ:=mom p*m.pe-(c p*m.ve+p.2.1*m.vo)
def mo (p:Parameters) (m:Moments):ℂ:=mom p*m.po-(c p*m.vo+m.ve)

def A (p:Parameters) (m:Moments):ℂ:=
  -2*freq p*(mom p+c p)+xe p*le p m+p.2.1*xo p*lo p m
def B (p:Parameters) (m:Moments):ℂ:=
  -2*freq p+xe p*lo p m+xo p*le p m
def D (p:Parameters) (m:Moments):ℂ:=
  xe p*me p m+p.2.1*xo p*mo p m-freq p*A p m
def F (p:Parameters) (m:Moments):ℂ:=
  xe p*mo p m+xo p*me p m-freq p*B p m
def entries (p:Parameters) (m:Moments):Traces:=⟨p.2.1,A p m,B p m,D p m,F p m⟩

lemma channels {p:Parameters} {t:ℂ} (sheet:t^2=p.2.1) (m:Moments):
    le p m+t*lo p m=mom p*(m.ve+t*m.vo)+2*(c p+t)*(m.ie+t*m.io) ∧
    me p m+t*mo p m=mom p*(m.pe+t*m.po)-(c p+t)*(m.ve+t*m.vo):=by
  unfold le lo me mo;rw [←sheet];constructor <;>ring

lemma split_inverse {p:Parameters} {t:ℂ} (sheet:t^2=p.2.1) (regular:c p^2-p.2.1≠0):
    xe p+t*xo p=freq p-mom p^2/(2*(c p+t)):=by
  have nz:c p+t≠0:=by
    intro h;apply regular;rw [←sheet];linear_combination (c p-t)*h
  unfold xe xo;rw [←sheet] at regular ⊢;field_simp [regular,nz]
  ring

theorem rows {p:Parameters} {t:ℂ} (sheet:t^2=p.2.1) (regular:c p^2-p.2.1≠0)
    (m:Moments):
    let s:=freq p; let K:=mom p; let e:=c p+t; let b:=K^2/(2*e)
    let v:=m.ve+t*m.vo;let w:=m.pe+t*m.po;let i:=m.ie+t*m.io
    A p m+t*B p m= -2*s*(K+e)+(s-b)*(K*v+2*e*i) ∧
    D p m+t*F p m=(s-b)*(K*w-e*v)-s*(A p m+t*B p m):=by
  dsimp only
  obtain ⟨l,n⟩:=channels sheet m
  rw [←l,←n,←split_inverse sheet regular]
  constructor
  · unfold A B;rw [←sheet];ring
  · unfold D F;rw [←sheet];ring

theorem active (v:ℂ) (m:Moments) (charged:a0+v≠0) (hot:chi (a0+v)≠0):
    let p:=chaos v;let t:=split (a0+v)
    A p m+t*B p m=0 ∧D p m+t*F p m=0:=by
  dsimp only
  obtain ⟨chargeVal,K,s,cPlus,cMinus⟩:=chaos_section v charged
  have t:(split (a0+v))^2=(chaos v).2.1:=rfl
  have pc:c (chaos v)=ChargeVariation.center (a0+v):=rfl
  have cp:c (chaos v)+split (a0+v)=chi (a0+v):=pc ▸ cPlus
  have cm:c (chaos v)-split (a0+v)=4*(a0+v):=pc ▸ cMinus
  have reg:c (chaos v)^2-(chaos v).2.1≠0:=by
    rw [←t,sq_sub_sq,cp,cm];exact mul_ne_zero hot (mul_ne_zero (by norm_num) charged)
  have b:(-(chi (a0+v)))^2/(2*chi (a0+v))=chi (a0+v)/2:=by field_simp [hot]
  obtain ⟨a,d⟩:=rows t reg m
  simp only [cp,K,s,b,sub_self,zero_mul] at a d
  have az:A (chaos v) m+split (a0+v)*B (chaos v) m=0:=a.trans (by ring)
  exact ⟨az,by rw [d,az];ring⟩

theorem all_minors {p:Parameters} {t:ℂ} (sheet:t^2=p.2.1) (m:Moments)
    (val:A p m+t*B p m=0) (rob:D p m+t*F p m=0):
    src (entries p m)=0 ∧ av (entries p m)=0 ∧dif (entries p m)=0 ∧normV (entries p m)=0:=by
  have a:A p m= -t*B p m:=by linear_combination val
  have d:D p m= -t*F p m:=by linear_combination rob
  unfold src av dif normV entries;dsimp only;rw [a,d,←sheet]
  refine ⟨by ring,by ring,by ring,by ring⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.ChargeVariation.Fold
