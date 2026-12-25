import AdS4CFT3.RenyiFlavorDictionary
/-! # Flavor one-point functions from two independent sides
Taking a *constrained* variation eliminates the undetermined common
Lagrange multiplier. The derivative of the genuine matrix action equals
the conserved radial Maxwell flux of each active linear combination. -/
noncomputable section
namespace AdS4CFT3.Renyi.Flavored
open Real Filter Set Four FlavorMatrix
open scoped Topology
def contraction(v z:V):=sum4 (fun i=>v i*z i)
def flux(b:V)(h r:ℝ)(i:Fin 4):=area b r/(scalarX b i r)^2*deriv (gauge b h i) r
lemma log_bolt {X:ℝ→V}{v:V}{t:ℝ}(hd:∀i,HasDerivAt (fun s=>X s i) (2*v i) t)(hp:∀i,0<X t i):
    HasDerivAt (fun s=>bolt (X s)) (bolt (X t)*sum4 (fun i=>v i/X t i)) t:=by
  have d:= (((hd 0).fun_mul (hd 1)).fun_mul (hd 2)).fun_mul (hd 3)
  have p:0<prod4 (X t):=mul_pos (mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)) (hp 3)
  apply (d.sqrt p.ne').congr_deriv
  change _/(2*bolt (X t))=_
  calc _=(2*prod4 (X t)*sum4 (fun i=>v i/X t i))/(2*bolt (X t)):=by
         congr 1;unfold prod4 sum4;field_simp [(hp 0).ne',(hp 1).ne',(hp 2).ne',(hp 3).ne'] <;> ring
       _=_:=by rw [←hsq hp];field_simp [(hpos hp).ne'] <;> ring
lemma constrained {x v:V}(hp:∀i,0<x i)(hs:sum4 v=0):bolt x*sum4 (fun i=>v i/x i)=contraction v (params x):=by
  unfold contraction;have h:sum4 (fun i=>v i*params x i)=bolt x*sum4 (fun i=>v i/x i)-bolt x*sum4 v:=by unfold sum4 params;ring
  rw [h,hs];ring
lemma same_shape(p:Trial){k q:ℝ}(hk:0<k)(hq:0<q):
    value p k q=q*bolt (flavor q (trials p))*(π*sqrt (2*k)/3):=by
  rw [field_value p hk hq,mapped_bolt hq,trials_prod];ring
theorem current_path {k q t r:ℝ}(hk:0<k)(hq:0<q)(p:ℝ→Trial)(v:V)
    (hd:∀i,HasDerivAt (fun s=>source (flavor q (trials (p s))) i) (v i) t)
    (hr:bolt (flavor q (trials (p t)))≤r):
    HasDerivAt (fun s=>value (p s) k q)
      (-2*q*(π*sqrt (2*k)/3)*contraction v (flux (params (flavor q (trials (p t)))) (bolt (flavor q (trials (p t)))) r)) t:=by
  let X:=fun s=>flavor q (trials (p s))
  have hX:∀i,HasDerivAt (fun s=>X s i) (2*v i) t:=by
    intro i
    have eq:(fun s=>X s i)=(fun s=>(2*source (X s) i)+1):=by funext s;unfold source;ring
    rw [eq];exact ((hd i).const_mul 2).add_const 1
  have pos:∀i,0<X t i:=flavor_pos hq (trials_pos _)
  have sum:sum4 v=0:=by
    have H:=(((hX 0).fun_add (hX 1)).fun_add (hX 2)).fun_add (hX 3)
    have eq:(fun s=>X s 0+X s 1+X s 2+X s 3)=(fun _=>2+2/q):=by
      funext s;have e:=flavor_sum hq (trials_sum (p s));change sum4 (X s)=_;linarith only [e]
    rw [eq] at H;have u:=H.unique (hasDerivAt_const t (2+2/q));unfold sum4;linarith only [u]
  have eqval:(fun s=>value (p s) k q)=(fun s=>q*bolt (X s)*(π*sqrt (2*k)/3)):=funext (fun s=>same_shape (p s) hk hq)
  rw [eqval]
  apply (((log_bolt hX pos).const_mul q).mul_const (π*sqrt (2*k)/3)).congr_deriv
  rw [constrained pos sum]
  have ee:contraction v (flux (params (X t)) (bolt (X t)) r)= -contraction v (params (X t))/2:=by
    unfold contraction sum4 flux;simp only [Four.maxwell_flux pos hr];ring
  change _= -2*q*(π*sqrt (2*k)/3)*contraction v (flux (params (X t)) (bolt (X t)) r)
  rw [ee];ring
end AdS4CFT3.Renyi.Flavored
