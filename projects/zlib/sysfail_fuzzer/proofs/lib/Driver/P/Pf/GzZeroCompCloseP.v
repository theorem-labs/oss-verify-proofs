(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallConcP GzRepsC GzWriteDS GzWriteS GzCompAtCP GzZrC0b GzZrPremF
  GzZrPrem GzZrTopC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzCompAtPBind GzCompAtCPg GzCompBodyTopP GzZeroDBridgeP.
Open Scope Z_scope.

Section GzZeroCompClose.
  Context {rc : runConstT}.

   
  Lemma gzinit_depth_P_value : GzWriteDS.GZINIT_DEPTH_P = 16400.
  Proof. vm_compute. reflexivity. Qed.
  Lemma gzinit_ticks_D_value : GzWriteDS.GZINIT_TICKS_D = 8.
  Proof. vm_compute. reflexivity. Qed.
  Lemma gzcomp_ticks_D_value : GzWriteDS.GZCOMP_TICKS_D = 8.
  Proof. vm_compute. reflexivity. Qed.
  Lemma gzcomp_stack_S_value : GzWriteS.GZCOMP_STACK_S = 20480.
  Proof. vm_compute. reflexivity. Qed.
  Lemma gzcomp_ticks_S_value : GzWriteS.GZCOMP_TICKS_S = 8.
  Proof. vm_compute. reflexivity. Qed.
  Lemma gzzero_stack_S_value : GzWriteS.GZZERO_STACK_S = 20480.
  Proof. vm_compute. reflexivity. Qed.

   
  Lemma gzz_ticks_tight : 7 + GzWriteDS.GZCOMP_TICKS_D = 15.
  Proof. rewrite gzcomp_ticks_D_value. reflexivity. Qed.

   
  Theorem zcomp_at5_c_P_ge : forall D T, 16576 <= D -> 8 <= T -> @GzCompAtCP.zcomp_at5_c rc D T.
  Proof.
    intros D T HD HT.
    pose proof gzinit_depth_P_value as DI. pose proof gzinit_ticks_D_value as TI.
    exact (@GzCompAtCPg.zcomp_at5_c_general rc D T GzWriteDS.GZINIT_DEPTH_P GzWriteDS.GZINIT_TICKS_D 16576 1
             (@GzCompAtPBind.zinit_at5_P_closed rc) (@GzCompBodyTopP.zcomp_body_at5_c_ok rc 16576 1 ltac:(lia) ltac:(lia))
             ltac:(rewrite DI, TI; lia)).
  Qed.

   
  Theorem zzero_at5_P_ge : forall Dz Tz, 16624 <= Dz -> 15 <= Tz -> @GzZrC0b.zzero_at5 rc Dz Tz.
  Proof.
    intros Dz Tz HD HT.
    pose proof gzinit_depth_P_value as DI. pose proof gzinit_ticks_D_value as TI. pose proof gzz_ticks_tight as TT.
    exact (@GzZrTopC.gz_zero_at_c rc Dz Tz 16576 GzWriteDS.GZCOMP_TICKS_D GzWriteDS.GZINIT_DEPTH_P GzWriteDS.GZINIT_TICKS_D
             (@GzCompAtPBind.zcomp_at5_P_ge rc 16576 GzWriteDS.GZCOMP_TICKS_D ltac:(lia)
                ltac:(rewrite gzcomp_ticks_D_value; lia))
             (@GzCompAtPBind.zinit_at5_P_closed rc) GzZrPremF.f2g8 GzZrPrem.want8
             ltac:(rewrite DI, TI; lia)).
  Qed.

   
  Theorem gz_zero_stmtD_P :
    @GzWriteDS.gz_zero_stmtD rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_bmap GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
      GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC.
  Proof.
    apply GzZeroDBridgeP.gz_zero_stmtD_of_at5.
    destruct GzWriteDS.depths_values_P as (_ & _ & _ & _ & EZ & _). destruct GzWriteDS.ticks_values_D as (ET & _).
    rewrite EZ, ET. apply zzero_at5_P_ge; lia.
  Qed.

   
  Theorem zcomp_at5_c_P : @GzCompAtCP.zcomp_at5_c rc GzWriteDS.GZCOMP_DEPTH_P GzWriteDS.GZCOMP_TICKS_D.
  Proof.
    destruct GzWriteDS.depths_values_P as (_ & _ & _ & EC & _).
    rewrite EC, gzcomp_ticks_D_value. apply zcomp_at5_c_P_ge; lia.
  Qed.

   
  Theorem zzero_at5_S : @GzZrC0b.zzero_at5 rc GzWriteS.GZZERO_STACK_S 15.
  Proof. rewrite gzzero_stack_S_value. apply zzero_at5_P_ge; lia. Qed.

   
  Theorem zcomp_at5_c_S : @GzCompAtCP.zcomp_at5_c rc GzWriteS.GZCOMP_STACK_S GzWriteS.GZCOMP_TICKS_S.
  Proof. rewrite gzcomp_stack_S_value, gzcomp_ticks_S_value. apply zcomp_at5_c_P_ge; lia. Qed.
End GzZeroCompClose.
