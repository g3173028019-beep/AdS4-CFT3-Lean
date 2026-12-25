import AdS4CFT3.TwistedABJMOriginalRowLogDerivative
import AdS4CFT3.TwistedABJMCyclicActualTransverseEdges
/-! # Genuine chemical and holonomy response of the microscopic matter edge

For arbitrary infinitesimal complex log flavor variations h_a
and relative log holonomy velocity δ, write the four true
normalized letters L=(r/Y₀,r/Y₁,Y₂r,Y₃r). The actual rational
matter factor has logarithmic first variation

 d log M = η δ − ∑_a h_a L_a/(1−L_a).

The chemical signs are ALL minus, unlike the relative
holonomy signs (+,+,−,−). This uses the actual Y₀Y₁
prefactor in the original matter factor; missing it would
give an incorrect mass source. No genericity or large-N
approximation is made beyond true regularity and nonzero
fugacities. The result holds for arbitrary differentiable
local paths, not just a formal exponential deformation. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {Y:Flavors}{r δ:ℂ}

def microscopicChemicalScore (Y:Flavors)(r:ℂ)(h:Flavors):ℂ:=
  ∑a:Fin 4,h a*chiralSlope (normalizedLetter Y r a)

def normalizedMatterFactor (Y:Flavors)(r:ℂ)(a:Fin 4):ℂ:=1-normalizedLetter Y r a

theorem actual_normalized_matter_factorization (Y:Flavors)(r:ℂ)(ny:∀a,Y a≠0):
    matter Y r=(normalizedMatterFactor Y r 2*normalizedMatterFactor Y r 3)/
      (normalizedMatterFactor Y r 0*normalizedMatterFactor Y r 1):=by
  change (Y 0*Y 1)*((1-Y 2*r)*(1-Y 3*r)/((Y 0-r)*(Y 1-r)))=
    ((1-Y 2*r)*(1-Y 3*r))/((1-r/Y 0)*(1-r/Y 1))
  have E0:1-r/Y 0=(Y 0-r)/Y 0:=by field_simp [ny 0]
  have E1:1-r/Y 1=(Y 1-r)/Y 1:=by field_simp [ny 1]
  rw [E0,E1,div_mul_div_comm]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem actual_normalized_matter_factor_nonzero (Y:Flavors)(r:ℂ)(ny:∀a,Y a≠0)(R:regular Y r):
    ∀a:Fin 4,normalizedMatterFactor Y r a≠0:=by
  have H:=mul_ne_zero_iff.mp R.2
  have L:=mul_ne_zero_iff.mp R.1
  intro a
  fin_cases a
  · change 1-r/Y 0≠0
    rw [show 1-r/Y 0=(Y 0-r)/Y 0 by field_simp [ny 0]]
    exact div_ne_zero H.1 (ny _)
  · change 1-r/Y 1≠0
    rw [show 1-r/Y 1=(Y 1-r)/Y 1 by field_simp [ny 1]]
    exact div_ne_zero H.2 (ny _)
  · exact L.1
  · exact L.2

def letterLogVelocity (δ:ℂ)(h:Flavors)(a:Fin 4):ℂ:=if a.val<2 then δ-h a else δ+h a

theorem actual_normalized_letter_path_derivative
    {Yt:ℂ→Flavors}{rt:ℂ→ℂ}{h:Flavors}
    (Y0:Yt 0=Y)(r0:rt 0=r)(ny:∀a,Y a≠0)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (V:HasDerivAt rt (r*δ) 0)(a:Fin 4):
    HasDerivAt (fun t=>normalizedLetter (Yt t) (rt t) a)
      (normalizedLetter Y r a*letterLogVelocity δ h a) 0:=by
  fin_cases a
  · change HasDerivAt (fun t=>rt t/Yt t 0) ((r/Y 0)*(δ-h 0)) 0
    have E:=V.div (D 0) (by rw [Y0];exact ny 0)
    apply E.congr_deriv
    rw [Y0,r0]
    field_simp [ny 0] <;>ring
  · change HasDerivAt (fun t=>rt t/Yt t 1) ((r/Y 1)*(δ-h 1)) 0
    have E:=V.div (D 1) (by rw [Y0];exact ny 1)
    apply E.congr_deriv
    rw [Y0,r0]
    field_simp [ny 1] <;>ring
  · change HasDerivAt (fun t=>Yt t 2*rt t) (Y 2*r*(δ+h 2)) 0
    apply ((D 2).mul V).congr_deriv
    rw [Y0,r0]
    ring
  · change HasDerivAt (fun t=>Yt t 3*rt t) (Y 3*r*(δ+h 3)) 0
    apply ((D 3).mul V).congr_deriv
    rw [Y0,r0]
    ring

theorem actual_normalized_factor_path_derivative
    {Yt:ℂ→Flavors}{rt:ℂ→ℂ}{h:Flavors}
    (Y0:Yt 0=Y)(r0:rt 0=r)(ny:∀a,Y a≠0)(R:regular Y r)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (V:HasDerivAt rt (r*δ) 0)(a:Fin 4):
    HasDerivAt (fun t=>normalizedMatterFactor (Yt t) (rt t) a)
      (normalizedMatterFactor Y r a*(-chiralSlope (normalizedLetter Y r a)*letterLogVelocity δ h a)) 0:=by
  have E:normalizedMatterFactor Y r a≠0:=actual_normalized_matter_factor_nonzero Y r ny R a
  have L:=actual_normalized_letter_path_derivative Y0 r0 ny D V a
  apply (L.const_sub (1:ℂ)).congr_deriv
  unfold normalizedMatterFactor at E ⊢
  unfold chiralSlope
  field_simp [E] <;>ring

theorem actual_matter_path_log_derivative
    {Yt:ℂ→Flavors}{rt:ℂ→ℂ}{h:Flavors}
    (Y0:Yt 0=Y)(r0:rt 0=r)(ny:∀a,Y a≠0)(R:regular Y r)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (V:HasDerivAt rt (r*δ) 0):
    HasDerivAt (fun t=>matter (Yt t) (rt t))
      (matter Y r*(tangentEdge Y r*δ-microscopicChemicalScore Y r h)) 0:=by
  let A(a:Fin 4):ℂ:=normalizedMatterFactor Y r a
  let B(a:Fin 4):ℂ:= -chiralSlope (normalizedLetter Y r a)*letterLogVelocity δ h a
  let f(a:Fin 4)(t:ℂ):ℂ:=normalizedMatterFactor (Yt t) (rt t) a
  have f0(a:Fin 4):f a 0=A a:=by simp only [f,A,Y0,r0]
  have HA(a:Fin 4):A a≠0:=actual_normalized_matter_factor_nonzero Y r ny R a
  have HD(a:Fin 4):HasDerivAt (f a) (A a*B a) 0:=
    actual_normalized_factor_path_derivative Y0 r0 ny R D V a
  have E:HasDerivAt (fun t=>f 2 t*f 3 t/(f 0 t*f 1 t))
      ((A 2*A 3)/(A 0*A 1)*(B 2+B 3-B 0-B 1)) 0:=by
    have H:=((HD 2).mul (HD 3)).div ((HD 0).mul (HD 1)) (by change f 0 0*f 1 0≠0;rw [f0,f0];exact mul_ne_zero (HA 0) (HA 1))
    apply H.congr_deriv
    simp only [Pi.mul_apply,f0]
    field_simp [HA 0,HA 1] <;>ring
  have EQ:A 2*A 3/(A 0*A 1)=matter Y r:=(actual_normalized_matter_factorization Y r ny).symm
  have EB:B 2+B 3-B 0-B 1=tangentEdge Y r*δ-microscopicChemicalScore Y r h:=by
    rw [actual_slope_orientations Y r R ny]
    simp only [B,microscopicChemicalScore,Fin.sum_univ_four,fourSlope,orientationDifference]
    change -chiralSlope (normalizedLetter Y r 2)*(δ+h 2)+
      -chiralSlope (normalizedLetter Y r 3)*(δ+h 3)-
      -chiralSlope (normalizedLetter Y r 0)*(δ-h 0)-
      -chiralSlope (normalizedLetter Y r 1)*(δ-h 1)=_
    ring
  rw [EQ,EB] at E
  have NZ:∀ᶠt:ℂ in 𝓝 0,∀a:Fin 4,Yt t a≠0:=by
    apply Filter.eventually_all.mpr
    intro a
    exact (D a).continuousAt.eventually_ne (by rw [Y0];exact ny a)
  apply E.congr_of_eventuallyEq
  filter_upwards [NZ] with t nt
  exact actual_normalized_matter_factorization (Yt t) (rt t) nt

#print axioms actual_normalized_matter_factorization
#print axioms actual_matter_path_log_derivative
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
