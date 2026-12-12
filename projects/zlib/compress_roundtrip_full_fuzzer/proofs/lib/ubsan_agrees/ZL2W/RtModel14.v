(** * ZL2W.RtModel14 (unit-d,           ;            unit-d owns RT_MODEL14). NEW.
    RT_MODEL at zlib 1.4, the one premise of the plain 1.4 halts row (ZL2W/RtHalts14's [WH.RT_MODEL_txt], the
    1.4 RtWireHarn's text over [zo14w]), from pc-inflate's Z2Glue14.rt_glue64_zo14 at ptr := gptr and
    ie := fun _ => RZ_OK.  [zo14w] is Z2Glue14's [zo14] by its text (Z2Glue14.zo14_is_zo14RT).  The 1.4 twin of
    ZL2W/RtPlainNil's RTM131 (Z2HaltsPlain.rt_model at 1.3.1). *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.ZL2.RtLoop ubsan_agrees.ZL2.Z2IH17 ubsan_agrees.ZL2.Z2Glue14 ubsan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtWireHarn.
Local Open Scope Z_scope.

Module WH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtWireHarn.
Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.

Theorem rt_model14 : WH.RT_MODEL_txt.
Proof.
  intros p junk grant fs Hfs inp Hb Hl. unfold WH.zo14w. rewrite <- Z2Glue14.zo14_is_zo14RT.
  exact (@Z2Glue14.rt_glue64_zo14 RMS.gptr p junk grant (fun _ => RtLoop.RZ_OK) (Z2IH17.ie_ok_const RMS.gptr)
           fs Hfs inp Hb Hl).
Qed.
