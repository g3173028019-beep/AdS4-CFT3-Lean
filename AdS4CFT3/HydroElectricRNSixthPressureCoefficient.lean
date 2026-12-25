import AdS4CFT3.HydroElectricRNModalDivision

/-!
# The pressure-sensitive sixth retarded coefficient on a physical sheet

The previous absorptive coefficient measures density squared. The next
coefficient is instead dispersive. On either RN sheet its dependence
reduces to the first two source matrices; a pure current detector has
no second/fourth dispersive coefficient but its sixth responds to
pressure. This file separates exact transfer algebra from control of
the additional radial order.
-/
noncomputable section
set_option maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false
open Complex Polynomial Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet

def currentFourth (a k m : ℂ) := 3*(1+a)*k/8-k*m/4

theorem boundary_current_fourth (a k m : ℝ) :
    Radial.val (Radial.c₄ (Radial.black a) (Radial.drive a k m)) 0=currentFourth a k m := by
  simp [Radial.val,Radial.c₄,Radial.c₃,Radial.c₂,Radial.c₁,Radial.black,Radial.drive,
    currentFourth,Polynomial.derivative_mul,Polynomial.derivative_pow]; ring

def modalSixth (a k m : ℂ) := -k^2*m/2-3*(1+a)*k^2/8

/-- The sheet equation is essential: treating m as an independent
free parameter would leave a spurious mixing coefficient in the result. -/
theorem physical_sixth {B a k m : ℂ} (bm : B*m=k^2/2) (sheet : m^2=3*(1+a)*m+4*a*k) :
    Transfer.sixthTail B k m a 0+k*currentFourth a k m=modalSixth a k m := by
  have am:2*B*a*k=k^2*(m-3*(1+a))/4 := by
    calc 2*B*a*k=B*(4*a*k)/2 := by ring
         _=(B*m)*(m-3*(1+a))/2 := by linear_combination (norm:=ring) -(B/2)*sheet
         _=_ := by rw [bm]; ring
  calc Transfer.sixthTail B k m a 0+k*currentFourth a k m=
        (2*B*a*k)-(B*m)*m/4-3*k^2*m/8+k*(3*(1+a)*k/8-k*m/4) := by unfold Transfer.sixthTail currentFourth; ring
       _=modalSixth a k m := by rw [am,bm]; unfold modalSixth; ring

/-- Pure-JJ picks out pressure at sixth order even if its integrated
static dispersive moment vanishes. The physical pressure `P` appears
after undoing the same radial scaling used for the charged UV fifth. -/
theorem pair_sixth {a k m n x y U V : ℝ} (uv : x*(-k)-y*(-k)=U) (sv : x*(-m)-y*(-n)=V) :
    (x:ℂ)*modalSixth a k m-(y:ℂ)*modalSixth a k n=(k:ℂ)^2*(V:ℂ)/2+3*(1+(a:ℂ))*(k:ℂ)*(U:ℂ)/8 := by
  rw [←uv,←sv]; unfold modalSixth; push_cast; ring

theorem physical_units_sixth {r : ℝ} (rn : r≠0) (Q K T U V : ℝ) :
    (r^7*T)*(((K/r)^2)^2*V/2+3*(1+Q^2)*(K/r)^2*U/8)=
      K^4*(r^3*T*V)/2+3*((1+Q^2)*r^3)*K^2*(r^2*T*U)/8 := by field_simp [rn]

/-- Controlled division yielding a full next coefficient, rather
than a bound on its possible magnitude. -/
theorem sixth_from_current {ι : Type*} {l : Filter ι} {B a k m : ℂ} (bm : B*m=k^2/2)
    (sheet : m^2=3*(1+a)*m+4*a*k) {w t : ι→ℂ} (small : Tendsto t l (𝓝 0)) (nn : ∀ᶠ i in l,t i≠0)
    (wc : Tendsto (fun i=>(w i-Transfer.localCurrent a k m (t i))/(t i)^4) l (𝓝 (currentFourth a k m))) :
    Tendsto (fun i=>(Transfer.reducedResponse B k m (w i) (t i)/Transfer.reducedSource B k (w i) (t i)-
      Transfer.masterJet a k m (t i))/(t i)^6) l (𝓝 (modalSixth a k m)) := by
  have mc:Continuous (Transfer.masterJet a k m) := by unfold Transfer.masterJet; fun_prop
  have lc:Continuous (Transfer.localCurrent a k m) := by unfold Transfer.localCurrent; fun_prop
  have tc:Continuous (Transfer.sixthTail B k m a) := by unfold Transfer.sixthTail; fun_prop
  have M:Tendsto (fun i=>Transfer.masterJet a k m (t i)) l (𝓝 0) := by simpa [Transfer.masterJet,Function.comp_def] using (mc.tendsto 0).comp small
  have L:Tendsto (fun i=>Transfer.localCurrent a k m (t i)) l (𝓝 0) := by simpa [Transfer.localCurrent,Function.comp_def] using (lc.tendsto 0).comp small
  have W:Tendsto w l (𝓝 0) := by
    have j:=(wc.mul (small.pow 4)).add L; simp only [zero_pow (by decide : 4≠0),mul_zero,add_zero] at j
    apply j.congr'; filter_upwards [nn] with i p; field_simp [p];ring
  have dc:Continuous (fun z : Prod ℂ ℂ =>Transfer.reducedSource B k z.1 z.2) := by unfold Transfer.reducedSource; fun_prop
  have D:Tendsto (fun i=>Transfer.reducedSource B k (w i) (t i)) l (𝓝 1) := by
    simpa [Transfer.reducedSource,Function.comp_def] using (dc.tendsto (0,0)).comp (W.prodMk_nhds small)
  have E:=(((tc.tendsto 0).comp small).add (((tendsto_const_nhds (x:=k)).add (M.const_mul B)).mul wc)).div D (by norm_num)
  rw [mul_zero,add_zero,div_one,physical_sixth bm sheet] at E
  apply E.congr'; filter_upwards [nn,D.eventually_ne (by norm_num : (1:ℂ)≠0)] with i p d
  let z:=t i; let g:=w i; let N:=Transfer.reducedResponse B k m g z; let S:=Transfer.reducedSource B k g z
  let P:=Transfer.masterJet a k m z; let R:=Transfer.sixthTail B k m a z; let A:=Transfer.localCurrent a k m z
  have h:N-S*P=z^6*R+z^2*(k+B*P)*(g-A) := Transfer.perturbed_rational bm a g z
  change (R+(k+B*P)*((g-A)/z^4))/S=(N/S-P)/z^6
  have sn:S≠0 := d; have zn:z≠0 := p
  calc _=(z^6*R+z^2*(k+B*P)*(g-A))/(S*z^6) := by field_simp [sn,zn]
       _=(N-S*P)/(S*z^6) := by rw [h]
       _=_ := by field_simp [sn,zn]

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
