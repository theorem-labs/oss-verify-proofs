(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* R2W twin of              (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.Z5Close — Z1 with        's traversal facts and leave_ui plugged in (pc-inflate,           ; Z1's (5))

    [TRAV14_ok]: the fourteen traversal facts of ZS2n.TRAV other than T_RETRET, each one of        's theorems
    (packages       and      , laid read only by md5 into this twin).
    [Z1_closed]: Z1 (Z5Fin.Z1_stmt_x: ZRun's Z1_stmt plus        's room hypothesis) for every ptr, from UI0 alone
    (the UI of gz_look's handle, item D). *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.R2W.ZS2n Core.R2W.ZTrav Core.R2W.ZBridge
  Core.R2W.ZPartner Core.R2W.ZExit Core.R2W.ZLeaveUI Core.R2W.Z5Fin.

Lemma TRAV14_ok : Z5Fin.TRAV14.
Proof.
  unfold Z5Fin.TRAV14.
  split; [exact ZTrav.GZ_dispatch|].
  split; [exact ZTrav.PH_dispatch|].
  split; [exact ZTrav.PHC_dispatch|].
  split; [exact ZTrav.WIN_dispatch|].
  split; [exact ZTrav.OF_dispatch|].
  split; [exact ZBridge.PRE_of_pinv|].
  split; [exact ZBridge.QH_of_pinv_T|].
  split; [exact ZPartner.pinv_partner_T|].
  split; [exact ZExit.exit_T|].
  split; [exact ZTrav.KEEP_dispatch|].
  split; [exact ZTrav.RET_dispatch_T|].
  split; [exact ZTrav.NOIN_dispatch|].
  split; [exact ZTrav.LEAVE_LEN|].
  exact ZBridge.pinv_more.
Qed.

(** I4a: Z1 at every window. For every distance bound D and wbits WB in 1..15 with D <= 2^WB, from any start handle
    with i0's facts at wbits WB (UI is one of them, so UI0 is no longer a premise), Z5Fin.Z1W_stmt. Its one named
    premise beyond R2's is ZS2n.BaseD: the one call's run is within D. *)
Theorem Z1W_closed : forall D WB : Z, (0 < WB <= 15)%Z -> (D <= 2 ^ WB)%Z ->
  forall ptr : Type, @Z5Fin.Z1W_stmt ptr D WB.
Proof. intros D WB HWB HDW. exact (Z5Fin.Z1W_final14 D WB HWB HDW TRAV14_ok ZLeaveUI.leave_ui). Qed.
