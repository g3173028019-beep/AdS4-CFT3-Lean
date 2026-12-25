import AdS4CFT3.MABJMMagneticBPS
/-! Independent constrained I-extremization of the mABJM boundary
trial index (1801.03135 eq.2.30), and equality of its value
with the actual horizon area. We do not extremize the ABJM
index before imposing the mass constraint. The fluxes obey
n1=genus−1, n2+n3+n4=genus−1, and nu_i=n_i/(genus−1). -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Set Filter
open scoped Topology

def weighted (a b c u v w:ℝ):ℝ:=u/a+v/b+w/c
def trialIndex (a b c u v w:ℝ):ℝ:=rootProd a b c*(1+weighted a b c u v w)
def inverseWeight (a b c u v w A B C:ℝ):ℝ:=u*A/a^2+v*B/b^2+w*C/c^2

theorem index_derivative {a b c:ℝ}(h:simplex a b c)(u v w A B C:ℝ):
    HasDerivAt (fun t=>trialIndex (a+A*t) (b+B*t) (c+C*t) u v w)
      (rootProd a b c*((1+weighted a b c u v w)/2*weighted a b c A B C-
        inverseWeight a b c u v w A B C)) 0:=by
  have p:0<a*b*c:=by positivity [h.1,h.2.1,h.2.2.1]
  have r:0<rootProd a b c:=root_pos h
  have hd (x dx:ℝ):HasDerivAt (fun t=>x+dx*t) dx 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul dx).const_add x
  have P:=((hd a A).fun_mul (hd b B)).fun_mul (hd c C)
  have S:HasDerivAt (fun t=>rootProd (a+A*t) (b+B*t) (c+C*t))
    ((A*b*c+a*B*c+a*b*C)/(2*rootProd a b c)) 0:=by
    simpa [rootProd,add_mul,mul_add] using P.sqrt (by simpa using p.ne')
  have hw (x dx u:ℝ)(hx:0<x):
      HasDerivAt (fun t=>u/(x+dx*t)) (-u*dx/x^2) 0:=by
    convert (hasDerivAt_const (0:ℝ) u).fun_div (hd x dx) (by simpa using hx.ne') using 1 <;> simp
  have W:HasDerivAt (fun t=>1+weighted (a+A*t) (b+B*t) (c+C*t) u v w)
    (-inverseWeight a b c u v w A B C) 0:=by
    unfold weighted inverseWeight
    convert (((hw a A u h.1).fun_add (hw b B v h.2.1)).fun_add (hw c C w h.2.2.1)).const_add 1 using 1 <;>ring
  unfold trialIndex
  convert S.fun_mul W using 1
  simp
  have e:rootProd a b c^2=a*b*c:=sq_sqrt p.le
  unfold inverseWeight weighted
  field_simp [h.1.ne',h.2.1.ne',h.2.2.1.ne',r.ne']
  rw [e]
  ring

theorem weighted_attractor {a b c:ℝ}(h:simplex a b c):
    1+weighted a b c (nu a (ps a b c)) (nu b (ps a b c)) (nu c (ps a b c))=
      2*(1-ps a b c)/ps a b c:=by
  unfold weighted nu
  field_simp [h.1.ne',h.2.1.ne',h.2.2.1.ne',(pair_pos h).ne']
  linarith [h.2.2.2]

theorem boundary_critical {a b c:ℝ}(h:simplex a b c){A B C:ℝ}(hdir:A+B+C=0):
    HasDerivAt (fun t=>trialIndex (a+A*t) (b+B*t) (c+C*t)
      (nu a (ps a b c)) (nu b (ps a b c)) (nu c (ps a b c))) 0 0:=by
  have d:=index_derivative h (nu a (ps a b c)) (nu b (ps a b c)) (nu c (ps a b c)) A B C
  rw [weighted_attractor h] at d
  convert d using 1
  unfold weighted inverseWeight nu
  field_simp [h.1.ne',h.2.1.ne',h.2.2.1.ne',(pair_pos h).ne']
  linear_combination (-(a*b*c)*rootProd a b c)*hdir

theorem index_value {a b c:ℝ}(h:simplex a b c):
    trialIndex a b c (nu a (ps a b c)) (nu b (ps a b c)) (nu c (ps a b c))=
      2*rootProd a b c*(1-ps a b c)/ps a b c:=by
  unfold trialIndex
  rw [weighted_attractor h]
  ring

def freeUV (G g:ℝ):ℝ:=π/(4*G*g^2)
def magneticEntropy (G g genusMinusOne a b c:ℝ):ℝ:=π*genusMinusOne*horizonH2 g a b c/G
def boundaryIndex (G g genusMinusOne a b c u v w:ℝ):ℝ:=
    freeUV G g*genusMinusOne*trialIndex a b c u v w

theorem entropy_match {G g a b c:ℝ}(hG:0<G)(hg:0<g)(h:simplex a b c)(genusMinusOne:ℝ):
    magneticEntropy G g genusMinusOne a b c=
      boundaryIndex G g genusMinusOne a b c (nu a (ps a b c)) (nu b (ps a b c)) (nu c (ps a b c)):=by
  unfold magneticEntropy boundaryIndex freeUV horizonH2
  rw [index_value h]
  ring

theorem all_flux_entropy {G g u v w:ℝ}(hG:0<G)(hg:0<g)(h:simplex u v w)(genusMinusOne:ℝ):
    ∃ a b c, simplex a b c ∧ nu a (ps a b c)=u ∧ nu b (ps a b c)=v ∧ nu c (ps a b c)=w ∧
      (∀ A B C:ℝ,A+B+C=0→HasDerivAt (fun t=>trialIndex (a+A*t) (b+B*t) (c+C*t) u v w) 0 0) ∧
      magneticEntropy G g genusMinusOne a b c=boundaryIndex G g genusMinusOne a b c u v w:=by
  obtain ⟨a,b,c,hs,ha,hb,hc⟩:=flux_surjective h
  refine ⟨a,b,c,hs,ha,hb,hc,?_,?_⟩
  · intro A B C ht
    rw [←ha,←hb,←hc]
    exact boundary_critical hs ht
  · rw [←ha,←hb,←hc]
    exact entropy_match hG hg hs genusMinusOne

#print axioms boundary_critical
#print axioms all_flux_entropy
end AdS4CFT3.MABJM.Magnetic
