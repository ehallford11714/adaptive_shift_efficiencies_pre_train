import SharpReconstruct
import SharpSupport

/-!
The planar bound uses 32 scalar projections. No numerical trigonometry
or auxiliary approximation of the support function is used in the proof.
-/
namespace Sharp

/-- A planar bound strictly smaller than the certified spatial witness. -/
theorem good_plane_upper : Good 2 0.636898 := Frame.good_of_support Frame.support

end Sharp
