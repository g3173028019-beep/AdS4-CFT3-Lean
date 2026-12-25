import AdS4CFT3.TwistedFlavorHandleShape
import AdS4CFT3.TwistedFlavorJacobi
/-! # The analytic second-order physical observable on an actual vacuum
For the two SU(2) splittings the holonomy germ and the original
genus-three handle both factor through cosh(t)-1. Thus a first jet of
the reduced handle is exactly the true quadratic response. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Physical
open Complex Finset Filter Abelian
open scoped Topology Matrix ContDiff
def av (num:Bool):ℂ:=if num then 0 else 1
def bv (num:Bool):ℂ:=if num then 1 else 0
def physPath (num:Bool)(t:ℂ):Mass:=rchart (line (axis num) t)
theorem phys_form (num:Bool)(t:ℂ):physPath num t=raw 0 (av num*t) (bv num*t):=by
  funext i;cases num <;>fin_cases i <;>simp [physPath,rchart,line,axis,av,bv,raw,Pi.smul_apply,smul_eq_mul]
theorem physicalPath_zero (num:Bool):physPath num 0=0:=by simp [physPath,line,rchart_zero]
theorem physicalPath_tendsto (num:Bool):Tendsto (physPath num) (𝓝 0) (𝓝 0):=by
  apply (show Tendsto rchart (𝓝 0) (𝓝 0) by simpa only [rchart_zero] using rchart_cont.tendsto 0).comp
  simpa [line] using (line_deriv (axis num)).continuousAt.tendsto
theorem raw_zero_regular {N:ℕ}{z:Point N}(sc:noScatteringZero z):regularFour (fug 0) z:=by
  intro i j;apply (scattering_nz (fug_nz 0)).mp
  rw [←physical_scattering,kernel_zero];exact div_ne_zero (pow_ne_zero _ (sc i j).1) (pow_ne_zero _ (sc i j).2)
theorem nonzero_shape_divisor {N k:ℕ}{z:Point N}(wt:handleAt k z≠0):denominator z≠0:=by
  intro d;unfold denominator at d;apply wt;simp [handleAt,d]
theorem initially_n {N:ℕ}{z:Point N}(sc:noScatteringZero z)(i j:Fin N):sN 0 (z (high j)/z (low i))≠0:=by simp [sN,(sc i j).1]
theorem initially_d {N:ℕ}{z:Point N}(sc:noScatteringZero z)(i j:Fin N):sD 0 (z (high j)/z (low i))≠0:=by
  let r:=z (high j)/z (low i)
  have e:I-r=I*(1+I*r):=by linear_combination -r*Complex.I_sq
  change (I-r)^2-2*I*r*0≠0;rw [mul_zero,sub_zero,e];exact pow_ne_zero _ (mul_ne_zero Complex.I_ne_zero (sc i j).2)
theorem live_regular {N:ℕ}(p:ℂ→Mass)(z:ℂ→Point N)(hP:ContinuousAt p 0)(hZ:ContinuousAt z 0)
    (nz:∀u,z 0 u≠0)(R:regularFour (fug (p 0)) (z 0)):∀ᶠ t in 𝓝 0,regularFour (fug (p t)) (z t):=by
  have u(a:Fin 4):ContinuousAt (fun t=>fug (p t) a) 0:=by
    have Q(i:Fin 3):ContinuousAt (fun t=>p t i) 0:=(continuous_apply i).continuousAt.comp hP
    fin_cases a <;>simp [fug,fourth] <;>fun_prop
  have X(u:Cartan N):ContinuousAt (fun t=>z t u) 0:=(continuous_apply u).continuousAt.comp hZ
  apply Filter.eventually_all.mpr;intro i;apply Filter.eventually_all.mpr;intro j
  have r:= (X (high j)).div (X (low i)) (nz _)
  have n:ContinuousAt (fun t=>numer (fug (p t)) (z t (high j)/z t (low i))) 0:=((continuousAt_const.sub ((u 2).mul r)).mul (continuousAt_const.sub ((u 3).mul r)))
  have d:ContinuousAt (fun t=>denom (fug (p t)) (z t (high j)/z t (low i))) 0:=((u 0).sub r).mul ((u 1).sub r)
  exact (n.eventually_ne (R i j).1).and (d.eventually_ne (R i j).2)
theorem shape_analytic {N:ℕ}(k:ℕ)(A B:ℂ→ℂ)(z:ℂ→Point N)(hA:AnalyticAt ℂ A 0)(hB:AnalyticAt ℂ B 0)(hZ:AnalyticAt ℂ z 0)
    (nz:∀u,z 0 u≠0)(n:∀i j:Fin N,sN (B 0) (z 0 (high j)/z 0 (low i))≠0)
    (e:∀i j:Fin N,sD (A 0) (z 0 (high j)/z 0 (low i))≠0)(d:denominator (z 0)≠0):AnalyticAt ℂ (fun t=>sHandle k (A t) (B t) (z t)) 0:=by
  have ca:=hA.contDiffAt (n:=ω);have cb:=hB.contDiffAt (n:=ω)
  have X(u:Cartan N):ContDiffAt ℂ ω (fun t=>z t u) 0:=(analyticAt_pi_iff.mp hZ u).contDiffAt
  have R(i j:Fin N):ContDiffAt ℂ ω (fun t=>z t (high j)/z t (low i)) 0:=(X _).div (X _) (nz _)
  have K(q:ℂ):ContDiffAt ℂ ω (fun _:ℂ=>q) 0:=contDiffAt_const
  have G(i j:Fin N):ContDiffAt ℂ ω (fun t=>sG (A t) (B t) (z t) i j) 0:=by
    let r:=R i j;let v:=(K I).mul r
    let n0:=((K 1).sub v).pow 2
    let n2:=(((K (2*I)).mul r).mul cb)
    let d0:=((K I).sub r).pow 2
    let d2:=(((K (2*I)).mul r).mul ca)
    let np:=((K (-2*I)).mul ((K 1).sub v)).sub ((K (2*I)).mul cb)
    let dp:=((K (-2)).mul ((K I).sub r)).sub ((K (2*I)).mul ca)
    exact r.mul ((np.div (n0.sub n2) (n i j)).sub (dp.div (d0.sub d2) (e i j)))
  let J:=fun t:ℂ=>jMatrix k (sG (A t) (B t) (z t))
  have j:ContDiffAt ℂ ω (fun t u v=>J t u v) 0:=by
    apply contDiffAt_pi.mpr;intro u;apply contDiffAt_pi.mpr;intro v
    cases u with
    | inl i=>cases v with
      | inl j=>by_cases h:i=j
               · simpa only [J,jMatrix,if_pos h] using (K (k:ℂ)).sub (ContDiffAt.sum (s:=univ) (fun j _=>G i j))
               · simpa only [J,jMatrix,if_neg h] using K 0
      | inr j=>exact G i j
    | inr j=>cases v with
      | inl i=>exact (G i j).neg
      | inr l=>by_cases h:j=l
               · simpa only [J,jMatrix,if_pos h] using (K (k:ℂ)).add (ContDiffAt.sum (s:=univ) (fun i _=>G i j))
               · simpa only [J,jMatrix,if_neg h] using K 0
  have det:ContDiffAt ℂ ω (fun t=>(J t).det) 0:=by
    have F:ContDiffAt ℂ ω (fun t=>detFun (fun u v=>J t u v)) 0:=(analytic_detFun _).contDiffAt.comp 0 j
    convert F using 1 <;> first | rfl | (funext t;congr 1)
  have V(i j:Fin N):ContDiffAt ℂ ω (fun t=>vectorAt (z t) i j) 0:=by
    by_cases h:i=j
    · simpa only [vectorAt,if_pos h] using K 1
    · simp only [vectorAt,if_neg h]
      exact ((K 1).sub ((X _).div (X _) (nz _))).mul ((K 1).sub ((X _).div (X _) (nz _)))
  have den:ContDiffAt ℂ ω (fun t=>denominator (z t)) 0:=(contDiffAt_prod (t:=univ) (fun (i:Fin N) _=>((X (low i)).mul (X (high i))).pow N)).mul (contDiffAt_prod (t:=univ) (fun (i:Fin N) _=>contDiffAt_prod (t:=univ) (fun (j:Fin N) _=>V i j)))
  have M(i j:Fin N):ContDiffAt ℂ ω (fun t=>sMatter (A t) (B t) (z t (low i)) (z t (high j))) 0:=by
    let x:=X (low i);let y:=X (high j);let q:=((K (2*I)).mul x).mul y
    exact (((y.sub ((K I).mul x)).pow 2).sub (q.mul ca)).mul (((x.sub ((K I).mul y)).pow 2).sub (q.mul cb))
  have P:=contDiffAt_prod (t:=univ) (fun (i:Fin N) _=>contDiffAt_prod (t:=univ) (fun (j:Fin N) _=>M i j))
  have ans:=(((K ((-1:ℂ)^(N^2))).mul (det.pow 2)).mul P).div (den.pow 2) (pow_ne_zero 2 d)
  exact ans.analyticAt
def reducedObs {N:ℕ}(k:ℕ)(num:Bool)(c:Mass→Point N)(t:ℂ):ℂ:=sHandle k (av num*t) (bv num*t) (c (line (axis num) t))
def realObs {N:ℕ}(k:ℕ)(num:Bool)(b:Mass→Point N)(t:ℂ):ℂ:=fourHandle k 1 (fug (physPath num t)) (b (physPath num t))
theorem shape_tracking {N k:ℕ}{z:Point N}{b c:Mass→Point N}(hk:0<k)(s:z∈solutionSet N k)(w:handleAt k z≠0)(B:Germ k z b)(C:ReducedGerm k z c)(num:Bool):
    (realObs k num b =ᶠ[𝓝 0] fun t=>reducedObs k num c (gap t)) ∧ AnalyticAt ℂ (reducedObs k num c) 0:=by
  obtain ⟨rz,sc⟩:=solution_domain hk s
  have lim:=physicalPath_tendsto num
  have lim' :Tendsto (line (axis num)) (𝓝 0) (𝓝 0):=by simpa [line] using (line_deriv (axis num)).continuousAt.tendsto
  have bz: b (physPath num 0)=z:=by rw [physicalPath_zero,B.1]
  have CP:ContinuousAt (physPath num) 0:=by unfold ContinuousAt;rw [physicalPath_zero];exact lim
  have R:=live_regular (physPath num) (fun t=>b (physPath num t)) CP (B.2.1.continuousAt.comp_of_eq CP (physicalPath_zero _)) (by simpa only [bz] using rz.1) (by simpa only [physicalPath_zero,B.1] using raw_zero_regular sc)
  have fac:=lim'.eventually (exact_factor_germ B C)
  have ev:(realObs k num b)=ᶠ[𝓝 0] (fun t=>reducedObs k num c (gap t)):=by
    filter_upwards [R,fac,lim.eventually B.2.2.1] with t rg E ss
    change b (physPath num t)=c (ichart (line (axis num) t)) at E
    rw [invariant_axis] at E
    have eqt:=phys_form num t
    rw [eqt] at rg ss;have X:=true_shape_handle rg ss
    unfold realObs;rw [eqt];unfold splitY at X;rw [X,←eqt,E]
    unfold reducedObs;change _=sHandle k (av num*gap t) (bv num*gap t) _
    cases num <;>simp [av,bv,gap]
  let curve:=fun t=>c (line (axis num) t)
  have c0:curve 0=z:=by simp [curve,line,C.1]
  have ca:AnalyticAt ℂ curve 0:=by
    apply AnalyticAt.comp;simpa [line] using C.2.1;unfold line;fun_prop
  have ha:AnalyticAt ℂ (reducedObs k num c) 0:=shape_analytic k _ _ curve (by apply ContDiffAt.analyticAt;fun_prop) (by apply ContDiffAt.analyticAt;fun_prop) ca
    (by simpa only [c0] using rz.1) (by simpa only [mul_zero,c0] using initially_n sc) (by simpa only [mul_zero,c0] using initially_d sc) (by simpa only [c0] using nonzero_shape_divisor w)
  exact ⟨ev,ha⟩
theorem shape_reduction {N k:ℕ}{z:Point N}{b c:Mass→Point N}(hk:0<k)(s:z∈solutionSet N k)(w:handleAt k z≠0)(B:Germ k z b)(C:ReducedGerm k z c)(num:Bool):
    iteratedDeriv 2 (realObs k num b) 0=deriv (reducedObs k num c) 0:=by
  obtain ⟨ev,ha⟩:=shape_tracking hk s w B C num
  exact (ev.iteratedDeriv_eq 2).trans (cosh_composition_second _ ha)
#print axioms shape_reduction
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Physical
