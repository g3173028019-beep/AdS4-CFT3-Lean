import AdS4CFT3.HydroElectricRNDyonicChaosHorizon
/-!
# No parity truncation in the dyonic horizon constraint

A magnetic field mixes sound and shear channels. At a chosen wavevector
along x, the regular radial gauge has six simultaneous metric
amplitudes (vv,vx,vy,xx,yy,xy). The two odd amplitudes have arbitrary
values and first/second radial jets here, just like the even
amplitudes. They do not enter the vv constraint; this follows from the
curvature and Maxwell contractions rather than setting them to zero.
-/
noncomputable section
set_option maxHeartbeats 1900000
open AdS4CFT3.Planar.Hor
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.ChaosHorizon
namespace Full

structure Odd where
  vy:RJ
  xy:RJ

def amp6 (A:Sound) (o:Odd) (i k:Idx):RJ:=
  if (i=0 ∧ k=3) ∨ (i=3 ∧ k=0) then o.vy else
  if (i=2 ∧ k=3) ∨ (i=3 ∧ k=2) then o.xy else amp A i k
def inv6 (A:Sound) (o:Odd) (i k:Idx):RJ:=
  if (i=1 ∧ k=3) ∨ (i=3 ∧ k=1) then ⟨-o.vy.v,2*o.vy.v-o.vy.d,0⟩ else
  if (i=2 ∧ k=3) ∨ (i=3 ∧ k=2) then ⟨-o.xy.v,4*o.xy.v-o.xy.d,0⟩ else iamp A i k

def metric (A:Sound) (o:Odd):Frame D:=
  ⟨fun i k=>j (back A i k).v (amp6 A o i k).v,
   fun i k=>j (iback A i k).v (inv6 A o i k).v,
   fun a i k=>j (dR (back A i k) a) (dW A (amp6 A o i k) a),
   fun a i k=>j (dR (iback A i k) a) (dW A (inv6 A o i k) a),
   fun a b i k=>j (ddR (back A i k) a b) (ddW A (amp6 A o i k) a b)⟩

theorem inverse_jet (A:Sound) (o:Odd) (i k:Idx):
    S (fun l=>(metric A o).g i l*(metric A o).gi l k)=j (if i=k then 1 else 0) 0:=by
  fin_cases i <;>fin_cases k <;>ext <;>
    norm_num [S,metric,amp6,inv6,amp,iamp,back,iback,zeroJ,jmul] <;>ring

theorem curvature_divergence (A:Sound) (o:Odd):
    (divergence (metric A o) 0 0).snd=(divergence (tensor A) 0 0).snd:=by
  rw [div_calc]
  norm_num [divergence,dgamma,lo,dlo,S,metric,amp6,inv6,back,amp,iback,iamp,dR,ddR,dW,ddW,wave,zeroJ,jmul] <;>ring

theorem curvature_products (A:Sound) (o:Odd):
    (product (metric A o) 0 0).snd=(product (tensor A) 0 0).snd:=by
  rw [prod_calc]
  norm_num [product,gamma,lo,S,metric,amp6,inv6,back,amp,iback,iamp,dR,dW,wave,zeroJ,jmul] <;>ring

theorem arbitrary_Maxwell (A:Sound) (o:Odd) (n b:ℂ) (da:Idx→Idx→ℂ):
    (matter (metric A o) n b da).snd= -2*A.h.v*(n^2+b^2):=by
  have N:(normF (metric A o) n b da).fst=2*(n^2-b^2):=by
    norm_num [normF,raisedF,F,S,electric,magnetic,metric,iback,zeroJ];ring
  have V:(vvF (metric A o) n b da).snd= -A.h.v*n^2:=by
    norm_num [vvF,raisedF,F,S,electric,magnetic,metric,iback,inv6,iamp,jmul,zeroJ] <;>ring
  simp only [matter,TrivSqZeroExt.snd_add,jmul,jfst,jsnd,zero_mul,add_zero,V,N]
  change 4*(-A.h.v*n^2)+(0*_+A.h.v*(2*(n^2-b^2)))=_
  ring

theorem complete_vv (A:Sound) (o:Odd) (n b a:ℂ) (p:A.p=3-a) (dd:A.b=4*a) (norm:n^2+b^2=4*a) (da:Idx→Idx→ℂ):
    (einstein (metric A o) n b da).snd=4*row ((3-a)/2) A.s A.q A.h.v A.x.v A.t.v A.u.v:=by
  simp only [einstein,TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_add,jmul,jfst,jsnd,zero_mul,add_zero,
    fourRic,curvature_divergence,curvature_products,div_calc,prod_calc,arbitrary_Maxwell]
  change _+(24:ℂ)*A.h.v-_=_
  rw [p,dd,norm];unfold row;ring

theorem local_degeneracy (A:Sound) (o:Odd) (n b a:ℂ) (p:A.p=3-a) (dd:A.b=4*a) (norm:n^2+b^2=4*a)
    (s:A.s=(3-a)/2) (q:A.q^2=3-a) (da:Idx→Idx→ℂ):
    (einstein (metric A o) n b da).snd=0:=by
  rw [complete_vv A o n b a p dd norm da];unfold row;rw [s,q];ring

end Full
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.ChaosHorizon
