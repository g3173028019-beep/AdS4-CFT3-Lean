import AdS4CFT3.TwistedBaryonicState
import AdS4CFT3.TwistedFlavorTopological
import AdS4CFT3.TwistedIndependentGenuine
import AdS4CFT3.TwistedFlavorPairedMatter
/-! # The baryonic angle is restored in the *original* four-chiral equations
The opposite logarithmic shifts transfer the deformed target back to
four independent fugacities with their unit product and τ=1. Exponentiation
is an identity for the real unwrapped interaction; no arbitrary branch is
identified only modulo 2π. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Baryonic
open Complex Finset Set Chamber Chamber.Homotopy Independent Physical Abelian
def fullMass (p:Region)(η:ℝ):Mass:=raw (Strip.imShift η) (Strip.imShift p.α) (Strip.imShift p.β)
def unshift {N:ℕ}(η:ℝ)(v:Point N):Point N:=fun u=>v u+twist η u
def physicalPoint {N:ℕ}(k:ℕ)(η:ℝ)(w:Point N):Point N:=fun u=>w u+levelShift k-twist η u
def fullLog {N:ℕ}(p:Region)(k:ℝ)(η:ℝ)(v:Point N)(u:Cartan N):ℂ:=logBAE p k (unshift η v) u-k*twist η u
def fullWindow {N:ℕ}(p:Region)(η:ℝ)(v:Point N):Prop:=space p (unshift η v)
def fullLabel {N:ℕ}(k:ℕ)(p:Region)(η:ℝ)(v:Point N):Prop:=∀u,fullLog p k η v u=(canonical u:ℂ)*period
theorem mass_dress (p:Region)(η:ℝ):dress (Strip.phaseM η) (fug (lift p))=fug (fullMass p η):=dress_mass _ _ _
theorem unshift_phys {N:ℕ}(k:ℕ)(η:ℝ)(w:Point N):unshift η (physicalPoint k η w)=shiftPoint (levelShift k) w:=by funext u;simp [unshift,physicalPoint,shiftPoint]
theorem unshiftDif {N:ℕ}(η:ℝ)(v:Point N)(i j:Fin N):dif (unshift η v) i j=dif v i j-Strip.imShift η:=by
  change (v (high j)+ -Strip.imShift (η/2))-(v (low i)+Strip.imShift (η/2))=(v (high j)-v (low i))-Strip.imShift η
  unfold Strip.imShift;push_cast;ring
theorem log_form {N:ℕ}(p:Region)(k η:ℝ)(v:Point N)(u:Cartan N):fullLog p k η v u=k*v u+forceRow p (unshift η v) u:=by
  unfold fullLog logBAE unshift;ring
theorem exponentiation {N k:ℕ}{p:Region}{η:ℝ}{v:Point N}(h:fullWindow p η v)(u:Cartan N):
    Complex.exp (fullLog p k η v u)=fourRows k 1 (fug (fullMass p η)) (hol v) u:=by
  have E(i j:Fin N):Complex.exp (logChi p (dif (unshift η v) i j))=scattering (fug (fullMass p η)) (hol v (high j)/hol v (low i)):=by
    rw [lift_scatter (h i j),←mass_dress,holRat]
    have X:Complex.exp (dif v i j)=Strip.phaseM η*Complex.exp (dif (unshift η v) i j):=by rw [unshiftDif,Strip.phaseM,←Complex.exp_add];congr 1;ring
    rw [X,shifted_scat (Strip.phase_nz η)]
  cases u with
  | inl i=>
    rw [log_form];change Complex.exp ((k:ℂ)*v (low i)+(∑j,logChi p (dif (unshift η v) i j)))=_
    simp only [Complex.exp_add,Complex.exp_natCast_mul,Complex.exp_sum,E,fourRows,hol,low]
  | inr j=>
    rw [log_form];change Complex.exp ((k:ℂ)*v (high j)+(∑i,logChi p (dif (unshift η v) i j)))=_
    simp only [Complex.exp_add,Complex.exp_natCast_mul,Complex.exp_sum,E,fourRows,hol,high,one_mul]
theorem fullInj {N:ℕ}(p:Region){k:ℝ}(n:k≠0)(η:ℝ):Set.InjOn (fullLog (N:=N) p k η) {v|fullWindow p η v}:=by
  intro v hv w hw eq
  have E:unshift η v=unshift η w:=Independent.unique_logs p n hv hw (by
    funext u;have G:=congrFun eq u;unfold fullLog at G;linear_combination G)
  funext u;exact add_right_cancel (congrFun E u)
theorem baseLog {N k:ℕ}{p:Region}{η:ℝ}(hk:0<k){w:Point N}(S:State p (levelTime k hk) η w)(u:Cartan N):
    logBAE p k w u=(canonical u:ℂ)*period+((k:ℂ)-1)*Homotopy.center+(k:ℂ)*twist η u:=by
  have kn:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  have kr:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  have e:=eqField S u
  change mField p ((k:ℝ)⁻¹) w u=goal ((k:ℝ)⁻¹) u+twist η u at e
  rw [scaledField p (inv_ne_zero kr),one_div,inv_inv] at e
  simp only [goal,Complex.ofReal_inv,Complex.ofReal_natCast] at e
  calc
    logBAE p k w u=(k:ℂ)*((k:ℂ)⁻¹*logBAE p k w u):=by rw [←mul_assoc,mul_inv_cancel₀ kn,one_mul]
    _=_:=by rw [e];field_simp [kn];ring
theorem logPhysical {N k:ℕ}{p:Region}{η:ℝ}(hk:0<k){w:Point N}(S:State p (levelTime k hk) η w):fullLabel k p η (physicalPoint k η w):=by
  intro u
  have kn:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  have f:forceRow p (shiftPoint (levelShift k) w) u=forceRow p w u:=by cases u <;>simp only [forceRow,shift_dif]
  rw [fullLog,unshift_phys,logBAE,f]
  have e:=baseLog hk S u;unfold logBAE at e
  simp only [shiftPoint,levelShift,Complex.ofReal_natCast] at e ⊢;field_simp [kn] at *;linear_combination e
theorem physical_window {N:ℕ}{p:Region}{η t:ℝ}(k:ℕ){w:Point N}(S:State p t η w):fullWindow p η (physicalPoint k η w):=by
  unfold fullWindow;rw [unshift_phys];exact shiftedSpace S.1 _
theorem physical_equations {N k:ℕ}{p:Region}{η:ℝ}(hk:0<k){w:Point N}(S:State p (levelTime k hk) η w):
    ∀u,fourRows k 1 (fug (fullMass p η)) (hol (physicalPoint k η w)) u=1:=by
  intro u;rw [←exponentiation (physical_window k S)];exact Complex.exp_eq_one_iff.mpr ⟨canonical u,logPhysical hk S u⟩
#print axioms physical_equations
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Baryonic
