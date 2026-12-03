(** * UB.ZL2.Z2BTU —        's two BT facts in the UB world, from the live ones (pc-inflate,           ;        R-3).
      NEW.

    The UB twin UB.ZL2.Z2IH3iiS keeps BT_STOP_DECR_S (form C) and BT_RANGE ((d0)) as named premises of
    ii_ref_seqz31 / iii_ref_seqz31. Live closes them in ZL2/Z2BTCallS / ZL2/Z2BTCall over the live model. Here:
    - [bt_range_u]: the UB statement is the live one (the twin texts convert);
    - [bt_stop_decr_s_u]: on a call with UI, WCL and zcall_ok (premises of form C) the never-wrap call is the live
      one (UB.spec.zmodel.InflateUCall.inflate_p_agree), so form C carries over unchanged.
    No twin of the Z2BT* chain is needed. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inflate HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Z2IH3iiS Z2BTCall Z2BTCallS.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateUCall.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z2IH3iiS.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module UC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateUCall expanded *)
(* kitfix4 alias stage: Module U3 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z2IH3iiS expanded *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.

Theorem bt_range_u : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z2IH3iiS.BT_RANGE.
Proof. exact Z2BTCall.bt_range. Qed.

Theorem bt_stop_decr_s_u : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z2IH3iiS.BT_STOP_DECR_S.
Proof.
  intros iv ans st zc fl s1 zr asked Hiv U ZC WC Hck Hfl E Hrc Hc0 Ho0 Hao Hin32 Hao32 Hscn.
  assert (ZCl : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvCall.zcall_ok zc).
  { destruct ZC as (Z1 & Z2 & Z3 & Z4).
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvCall.zcall_ok.
    split; [exact Z1|]. split; [exact Hin32|]. split; [lia | exact Z4]. }
  rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateUCall.inflate_p_agree iv ans st zc fl U ZCl WC) in E.
  exact (Z2BTCallS.bt_stop_decr_s iv ans st zc fl s1 zr asked Hiv U ZCl WC Hck Hfl E Hrc Hc0 Ho0 Hao Hscn).
Qed.

End RtBudS.
