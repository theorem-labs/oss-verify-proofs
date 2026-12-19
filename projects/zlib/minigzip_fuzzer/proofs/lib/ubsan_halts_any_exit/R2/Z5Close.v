(** * R2.Z5Close — Z1 with        's traversal facts and leave_ui plugged in (pc-inflate, 2026-11-03; Z1's (5))

    [TRAV14_ok]: the fourteen traversal facts of ZS2n.TRAV other than T_RETRET, each one of        's theorems
    (packages       and      , laid read only by md5 into this twin).
    [Z1_closed]: Z1 (Z5Fin.Z1_stmt_x: ZRun's Z1_stmt plus        's room hypothesis) for every ptr, from UI0 alone
    (the UI of gz_look's handle, item D). *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.R2 Require ZS2n ZTrav ZBridge ZPartner ZExit ZLeaveUI Z5Fin.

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

Theorem Z1_closed : ZS2n.UI0 -> forall ptr : Type, @Z5Fin.Z1_stmt_x ptr.
Proof. intros U. exact (Z5Fin.Z1_final14 TRAV14_ok ZLeaveUI.leave_ui U). Qed.
