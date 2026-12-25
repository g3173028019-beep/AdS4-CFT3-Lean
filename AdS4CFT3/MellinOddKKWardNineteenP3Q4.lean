import AdS4CFT3.MellinOddKKNineteenTraceQ4
import AdS4CFT3.MellinOddKKNineteenTraceQ5
/-! The measured original Ward/Barnes equations, assembled from bounded radial and spin strips. -/
namespace AdS4CFT3.MellinOddKKWardNineteenP3Q4
open MellinOddKKNineteenIntegerChargeGrid (at3)
open MellinOddKKHigherRowCertificate (trial)
theorem radial4 : trial at3 3 4 4=at3 4 4 := MellinOddKKNineteenTraceQ4.measured
theorem radial5 : trial at3 3 5 3=at3 5 3 := MellinOddKKNineteenTraceQ5.measured
end AdS4CFT3.MellinOddKKWardNineteenP3Q4
