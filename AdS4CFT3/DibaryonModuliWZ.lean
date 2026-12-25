import AdS4CFT3.DibaryonModuliMotion
import AdS4CFT3.DibaryonModuliMoment
import AdS4CFT3.DibaryonBerryFlux
/-! All-direction RR transgression and normal Hermitian metric at every
wrapped CP². The six-form on the actual normal and four horizontal fiber
velocities is distinguished from its restriction to the CP¹ pencil. -/
noncomputable section
set_option maxHeartbeats 1200000
namespace AdS4CFT3.DibaryonModuliWZ
open DibaryonHyperplanes DibaryonModuliMotion DibaryonAngularAverage DibaryonModuliMoment ToricGram ToricLift ToricVolume TypeIIAScales TypeIIAFlux Complex RankOneBF MeasureTheory Set
open scoped BigOperators ComplexConjugate
def J (a b:E 3):ℝ:=(inner ℂ a b).im
def minor (a b c d:E 3):ℝ:=J a b*J c d-J a c*J b d+J a d*J b c
/-- Pfaffian expansion of J∧J∧J/3! on six vectors, with all fifteen
perfect matchings and their orientation signs. -/
def volume6 (a b c d e f:E 3):ℝ:=
  J a b*minor c d e f-J a c*minor b d e f+J a d*minor b c e f-
  J a e*minor b c d f+J a f*minor b c d e
def fiberT {x:Mods} (F:Frame x) (t p:Vec 2) (i:Fin 4):E 3:=
  (F.coord (D4GravitationalWZ.horizontal (z t p) (dz t p (D4WZ.basis i).1 (D4WZ.basis i).2))).val
theorem shell_inner {x:Mods} (F:Frame x) (v w:E 2):inner ℂ (F.coord v).val (F.coord w).val=inner ℂ v w:=by
  have h:=LinearIsometryEquiv.inner_map_map (𝕜:=ℂ) (E:=E 2) (E':= ↥(ker x)) F.coord v w
  exact h
theorem tangent {x:Mods} (F:Frame x) (t p:Vec 2) (ht:∀i,0<t i) (h0:0<head t) (i j:Fin 4):
    J (fiberT F t p i) (fiberT F t p j)=D4WZ.K (D4WZ.basis i) (D4WZ.basis j):=by
  unfold J fiberT;rw [shell_inner]
  exact (congrArg Complex.im (D4GravitationalWZ.ip_inner _ _)).symm.trans (D4GravitationalWZ.kahler _ _ _ _ ht h0)
theorem cross {x:Mods} (F:Frame x) (c:Fin 3→ℂ) (t p:Vec 2) (i:Fin 4):
    J (normal F c (z t p)) (fiberT F t p i)=0:=by
  have h:inner ℂ (fiberT F t p i) (normal F c (z t p))=0:=horizontal F c _ _
  rw [J,←inner_conj_symm, h,map_zero,Complex.zero_im]
theorem jacobian {x:Mods} (F:Frame x) (c d:Fin 3→ℂ) (t p:Vec 2) (ht:∀i,0<t i) (h0:0<head t):
    volume6 (normal F c (z t p)) (normal F d (z t p)) (fiberT F t p 0) (fiberT F t p 1) (fiberT F t p 2) (fiberT F t p 3)=
      (conj (test c (z t p))*test d (z t p)).im * jac t:=by
  simp only [volume6,cross,zero_mul,sub_zero,add_zero,minor,tangent F t p ht h0]
  rw [J,normal_gram,jac,ToricGram.density _ ht h0];norm_num [D4WZ.basis,D4WZ.K,ToricKahler.bracket,Fin.sum_univ_two]
def complexPush {x:Mods} (F:Frame x) (c d:Fin 3→ℂ):ℂ:=
    ((2*Real.pi)^2:ℝ)*∫u in Ioo (0:ℝ) 1,∫v in Ioo (0:ℝ) (1-u),
      (jac ![u,v]:ℂ)*avg (fun s t=>inner ℂ (normal F c (sampled (DibaryonAngularAverage.roots ![u,v]) s t)) (normal F d (sampled (DibaryonAngularAverage.roots ![u,v]) s t)))
theorem push {x:Mods} (F:Frame x) (c d:Fin 3→ℂ):complexPush F c d=(Real.pi^2/6:ℝ)*∑i,conj (c i)*d i:=by
  unfold complexPush;simp_rw [normal_gram];exact moment c d
def pairing (c d:Fin 3→ℂ):ℂ:=∑i,conj (c i)*d i
def berry {k N:ℕ} {x:Mods} (v:Data k N) (F:Frame x) (c d:Fin 3→ℂ):ℝ:=
  2*Real.pi*magnetic v/(2*Real.pi)^5*(complexPush F c d).im
theorem full_curvature {k N:ℕ} [NeZero k] {x:Mods} (v:Data k N) (F:Frame x) (c d:Fin 3→ℂ):
    berry v F c d=2*N*(pairing c d).im:=by
  have H:=D2_flux v;rw [fluxPeriod,volume_three] at H
  rw [berry,push];change 2*Real.pi*magnetic v/(2*Real.pi)^5*((Real.pi^2/6:ℝ)*pairing c d:ℂ).im=_
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero];field_simp [Real.pi_ne_zero] at H ⊢;rw [H] <;> ring
theorem full_metric {x:Mods} (F:Frame x) (c d:Fin 3→ℂ):
    (complexPush F c d).re/cp2=(pairing c d).re/3:=by
  rw [push,volume_two];change ((Real.pi^2/6:ℝ)*pairing c d:ℂ).re/(Real.pi^2/2)=_
  simp only [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero];field_simp [Real.pi_ne_zero];ring
end AdS4CFT3.DibaryonModuliWZ
#print axioms AdS4CFT3.DibaryonModuliWZ.jacobian
#print axioms AdS4CFT3.DibaryonModuliWZ.full_curvature
#print axioms AdS4CFT3.DibaryonModuliWZ.full_metric
