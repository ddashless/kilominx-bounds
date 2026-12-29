import Kilominx.Runs.Count22
import Kilominx.Upper
/-! # The bounds -/
namespace Kilominx
/-- Some position of the Kilominx needs at least 23 fifth turns. -/
theorem at_least_23 : GodsNumberAtLeast 23 := lower_bound count22
end Kilominx

#print axioms Kilominx.lower_bound
#print axioms Kilominx.at_least_23
#print axioms Kilominx.stages_add
#print axioms Kilominx.at_most_26
