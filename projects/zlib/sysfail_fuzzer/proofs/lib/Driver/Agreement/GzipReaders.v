(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel StrError GzErrorS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS GzRdArmsS GzGetsArmS GzReadArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokRoomSA MokInvSA MokPrimSA MokLogicSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require GzipBound GzipActions GzipInputs GzipReadRuns DriverWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require GzRunsKeepRd.
Local Open Scope Z_scope.
Section Readers.
  Context {rc : runConstT}.
  Variables (resv : list (Z * Z)) (sc B6 L6 B8 NL0 NA0 N0 Y0 : Z).
  Hypothesis room : MokInvSA.ROOM_MAX MokRoomSA.NMAX_A NL0 NA0 N0 Y0 MokRoomSA.CARVE_MAX_A MokRoomSA.PTR_MAX_A
    MokRoomSA.SEC_MAX_A MokPrimSA.K_SEC_SA MokRoomSA.RMAP_MAX_A MokRoomSA.LIM_A.
  #[local] Abbreviation frame := (DriverWalk.framed resv sc B6 L6 B8 NL0 NA0 N0 Y0).
  #[local] Abbreviation dm := (amallocD resv).
  #[local] Abbreviation lk := (fun G => @GzReadFuel.rd_look StrError.strerror_m G).
  #[local] Abbreviation dc := (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G).
  Local Opaque MokRoomSA.NMAX_A.
  Local Ltac start code allowance term :=
    apply GzipBound.arm with (cost:=allowance); [lia|lia|]; intros X kb ceiling L;
    change (DriverWalk.arm resv sc code) with term.
  Local Ltac find_gz w i e g E :=
    destruct w as [[i e]|]; [destruct (DslState.h_p e) as [o|] eqn:E; [destruct o as [?|?|? ?|? ?|g|?]|]|];
    cbv beta iota zeta; try solve [GzipActions.finish].
  Local Ltac use_gz ticks_left reserve slot entry stream E run :=
    eapply MokLogicSA.dspecT_bind; [eapply GzipActions.slot with (ticks:=ticks_left) (c:=reserve) (i:=slot) (e:=entry) (g:=stream) (out:=snd);
      [exact room|exact E|lia|lia|lia|assumption|apply run; try lia]|].
  Lemma ready_38 : frame 38%N.
  Proof.
    start 38%N 9 (@GzCfgArmsS.op_gz_setparams PStateA aptr dm afreeD psa_so set_so_psa StrError.strerror_m (@GzErrorS.gz_error_h)).
    unfold GzCfgArmsS.op_gz_setparams. GzipActions.raw. intros w. GzipActions.choice. intros lv. GzipActions.choice. intros sv.
    find_gz w i e g E. use_gz 9 0 i e g E GzipReadRuns.params.
    intros [r next]. GzipActions.store. GzipActions.note. GzipActions.finish.
  Qed.
  Lemma ready_41 : frame 41%N.
  Proof.
    start 41%N 9 (@GzRdArmsS.op_gz_getc PStateA aptr dm afreeD psa_so set_so_psa StrError.strerror_m (@GzErrorS.gz_error_h) lk dc).
    unfold GzRdArmsS.op_gz_getc, GzRdArmsS.gz_of. GzipActions.raw. intros w. GzipActions.choice. intros v.
    find_gz w i e g E. use_gz 9 0 i e g E GzipReadRuns.getc.
    intros [r next]. GzipActions.store. GzipActions.note. GzipActions.finish.
  Qed.
  Lemma ready_42 : frame 42%N.
  Proof.
    start 42%N 12 (@GzRdArmsS.op_gz_ungetc PStateA aptr dm afreeD psa_so set_so_psa StrError.strerror_m (@GzErrorS.gz_error_h) lk dc).
    unfold GzRdArmsS.op_gz_ungetc, GzRdArmsS.gz_of. GzipActions.raw. intros w.
    GzipActions.bounded n B.
    find_gz w i e g E. use_gz 12 0 i e g E GzipReadRuns.ungetc.
    intros [r next]. GzipActions.store. GzipActions.note. GzipActions.finish.
  Qed.
  Lemma ready_43 : frame 43%N.
  Proof.
    start 43%N 8 (@GzGetsArmS.op_gz_gets PStateA aptr dm afreeD psa_so set_so_psa).
    unfold GzGetsArmS.op_gz_gets. GzipActions.raw. intros w. GzipActions.bounded b B.
    find_gz w i e g E. use_gz 8 0 i e g E GzipReadRuns.gets.
    intros [bytes next]. GzipActions.store. GzipActions.note. destruct bytes; [GzipActions.report|]; GzipActions.finish.
  Qed.
  Lemma ready_40 : frame 40%N.
  Proof.
    start 40%N 9 (@GzRdArmsS.op_gz_fread PStateA aptr dm afreeD psa_so set_so_psa StrError.strerror_m (@GzErrorS.gz_error_h) lk dc).
    unfold GzRdArmsS.op_gz_fread, GzRdArmsS.gz_of. GzipActions.raw. intros w.
    GzipActions.choice. intros size. GzipActions.bounded n B. GzipActions.flag. intros ov.
    assert (Size : 0 <= if ov then 4294967297 else Z.of_N size) by (destruct ov; lia).
    pose proof (proj1 (GzRunsKeepRd.fread_operands _ (Z.of_N n) ov Size ltac:(lia) ltac:(intros ->; reflexivity))) as Count.
    find_gz w i e g E. use_gz 9 0 i e g E GzipReadRuns.fread.
    intros [[r bytes] next]. GzipActions.store. GzipActions.note.
    destruct (negb ov && (0 <? r))%bool.
    - GzipActions.report. GzipActions.finish.
    - eapply MokLogicSA.dspecT_bind; [eapply GzipInputs.simple; [apply MokPrimSA.VMP_ret'|intros h S; apply SysWfKeepD.KHSa_ret|GzipActions.stable]|intros].
      GzipActions.finish.
  Qed.
  Lemma ready_39 : frame 39%N.
  Proof.
    start 39%N 25 (@GzReadArmS.op_gz_read PStateA aptr dm afreeD psa_so set_so_psa).
    unfold GzReadArmS.op_gz_read. GzipActions.raw. intros w. GzipActions.bounded b B. GzipActions.flag. intros keepit.
    find_gz w i e g E. use_gz 9 16 i e g E GzipReadRuns.read.
    intros [[r bytes] next]. GzipActions.store. GzipActions.note.
    eapply MokLogicSA.dspecT_bind with (Q1:=fun _ => MokPrimSA.DB MokRoomSA.NMAX_A B6 L6 B8 NL0 NA0 N0 Y0 MokPrimSA.K_SEC_SA MokRoomSA.H_A
      (MokRulesSA.OWNA_A MokRoomSA.LIM_A) X kb 0 (GzipGrant.account X ceiling 0)).
    - destruct (0 <? r); [GzipActions.report; destruct keepit|]; try solve [GzipActions.finish].
      eapply MokLogicSA.dspecT_conseq; [apply (GzipActions.keep resv B6 L6 B8 NL0 NA0 N0 Y0 room bytes X kb 0 ceiling (64-9)); lia|intros; assumption|].
      intros ans d s mo R ar z (D & (Cap & [N T] & W) & K). split; [exact D|].
      split; [split; [exact Cap|split; [unfold SlotBudget.remaining; lia|exact W]]|exact K].
    - intros. GzipActions.finish.
  Qed.
End Readers.
