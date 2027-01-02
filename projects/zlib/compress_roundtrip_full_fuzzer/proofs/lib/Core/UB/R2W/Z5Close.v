(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of              (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.Z5Close — Z1 with        's traversal facts and leave_ui plugged in (pc-inflate,           ; Z1's (5))

    [TRAV14_ok]: the fourteen traversal facts of UB.R2W.ZS2n.TRAV other than T_RETRET, each one of        's theorems
    (packages       and      , laid read only by md5 into this twin).
    [Z1_closed]: Z1 (UB.R2W.Z5Fin.Z1_stmt_x: ZRun's Z1_stmt plus        's room hypothesis) for every ptr, from UI0 alone
    (the UI of gz_look's handle, item D). *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2W.ZS2n.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2W.ZTrav.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2W.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2W.ZPartner.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2W.ZExit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2W.ZLeaveUI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2W.Z5Fin.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma TRAV14_ok : UB.R2W.Z5Fin.TRAV14.
Proof.
  unfold UB.R2W.Z5Fin.TRAV14.
  split; [exact UB.R2W.ZTrav.GZ_dispatch|].
  split; [exact UB.R2W.ZTrav.PH_dispatch|].
  split; [exact UB.R2W.ZTrav.PHC_dispatch|].
  split; [exact UB.R2W.ZTrav.WIN_dispatch|].
  split; [exact UB.R2W.ZTrav.OF_dispatch|].
  split; [exact UB.R2W.ZBridge.PRE_of_pinv|].
  split; [exact UB.R2W.ZBridge.QH_of_pinv_T|].
  split; [exact UB.R2W.ZPartner.pinv_partner_T|].
  split; [exact UB.R2W.ZExit.exit_T|].
  split; [exact UB.R2W.ZTrav.KEEP_dispatch|].
  split; [exact UB.R2W.ZTrav.RET_dispatch_T|].
  split; [exact UB.R2W.ZTrav.NOIN_dispatch|].
  split; [exact UB.R2W.ZTrav.LEAVE_LEN|].
  exact UB.R2W.ZBridge.pinv_more.
Qed.

(** I4a: Z1 at every window. For every distance bound D and wbits WB in 1..15 with D <= 2^WB, from any start handle
    with i0's facts at wbits WB (UI is one of them, so UI0 is no longer a premise), UB.R2W.Z5Fin.Z1W_stmt. Its one named
    premise beyond R2's is UB.R2W.ZS2n.BaseD: the one call's run is within D. *)
Theorem Z1W_closed : forall D WB : Z, (0 < WB <= 15)%Z -> (D <= 2 ^ WB)%Z ->
  forall ptr : Type, (UB.R2W.Z5Fin.Z1W_stmt (ptr := ptr)) D WB.
Proof. intros D WB HWB HDW. exact (UB.R2W.Z5Fin.Z1W_final14 D WB HWB HDW TRAV14_ok UB.R2W.ZLeaveUI.leave_ui). Qed.

End RtBudS.
