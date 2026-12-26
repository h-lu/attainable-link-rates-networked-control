module

public import RateReview.C.Statement
public import RateReview.Proofs.Realize.Range
public import RateReview.Proofs.Slow.Conclusion

@[expose] public section
noncomputable section
namespace Attainable

/-- A contractive box-union construction supplies the bounded-memory witness. -/
theorem theorem_C : SlowRegion Valid := by
  apply Slow.conclusion
  intro d h β hr w q ha g hg hd
  obtain ⟨p,⟨he,hv,hc,ht,hm,_,hl⟩,hj,hf,hb⟩ :=
    Realize.range_realization Geometry.available_boxes d h β hr w q ha g hg hd
  exact ⟨p,⟨he,hv,hc,ht,hm,hv,hl⟩,hj,hf,hb⟩

end Attainable
end
