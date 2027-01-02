(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel StrError GzErrorS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS GzPutArmsS GzWriteArmS GzPrintfArmS ArmsGz4951S GzPutDinvS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokRoomSA MokInvSA MokPrimSA MokLogicSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require GzipBound GzipActions GzipInputs GzipWriteRuns GzipBuffers DriverWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsFactsS44_58.
Local Open Scope Z_scope.
Section Writers.
  Context {rc : runConstT}.
  Variables (resv : list (Z * Z)) (sc B6 L6 B8 NL0 NA0 N0 Y0 : Z).
  Hypothesis room : MokInvSA.ROOM_MAX MokRoomSA.NMAX_A NL0 NA0 N0 Y0 MokRoomSA.CARVE_MAX_A MokRoomSA.PTR_MAX_A
    MokRoomSA.SEC_MAX_A MokPrimSA.K_SEC_SA MokRoomSA.RMAP_MAX_A MokRoomSA.LIM_A.
  #[local] Abbreviation frame := (DriverWalk.framed resv sc B6 L6 B8 NL0 NA0 N0 Y0).
  #[local] Abbreviation dm := (amallocD resv).
  #[local] Abbreviation stage := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD PStateA aptr).
  Local Opaque MokRoomSA.NMAX_A.
  Local Ltac start code allowance term :=
    apply GzipBound.arm with (cost:=allowance); [lia|lia|]; intros X kb ceiling L;
    change (DriverWalk.arm resv sc code) with term.
  Local Ltac find_gz w i e g E :=
    destruct w as [[i e]|]; [destruct (DslState.h_p e) as [o|] eqn:E; [destruct o as [?|?|? ?|? ?|g|?]|]|];
    cbv beta iota zeta; try solve [GzipActions.finish].
  Local Ltac use_gz ticks_left reserve slot entry stream E run :=
    eapply MokLogicSA.dspecT_bind; [eapply GzipActions.slot with (ticks:=ticks_left) (c:=reserve) (i:=slot) (e:=entry) (g:=stream) (out:=snd);
      [exact room|exact E|lia|lia|lia|assumption|apply run; try assumption; try lia]|].
  Local Ltac input_stage bs B Len :=
    eapply MokLogicSA.dspecT_bind; [apply GzipBuffers.stage|intros bs];
    apply MokPrimSA.dspecT_pure_pre; intros [B Len].
  Local Ltac cstring reserve str B :=
    eapply MokLogicSA.dspecT_bind; [apply GzipBuffers.cstr with (c:=reserve); [exact room|lia]|intros str];
    apply MokPrimSA.dspecT_pure_pre; intro B.
  Local Ltac seal := intros [r next]; GzipActions.store; GzipActions.note; GzipActions.finish.
  Lemma ready_44 : frame 44%N.
  Proof.
    start 44%N 8 (@GzWriteArmS.op_gz_write PStateA aptr dm afreeD psa_so set_so_psa stage sc).
    unfold GzWriteArmS.op_gz_write, GzWriteArmS.gzw_of. GzipActions.raw. intros w.
    input_stage bs B Len. GzipActions.flag. intros sent.
    set (len := if sent then GzWriteArmS.GZW_SENT_LEN else Z.of_nat (length bs)).
    apply Nat2Z.inj_le in Len. change (Z.of_nat (length bs) <= 32768) in Len.
    assert (L32 : 0<=len<2^32) by (unfold len, GzWriteArmS.GZW_SENT_LEN; destruct sent; lia).
    assert (Src : len < 2^31 -> len <= GzWrite_m.zlen bs /\ GzWrite_m.byte_list bs).
    { unfold len, GzWriteArmS.GZW_SENT_LEN, GzWrite_m.zlen. destruct sent; [lia|auto with zarith]. }
    find_gz w i e g E. use_gz 8 0 i e g E GzipWriteRuns.write. seal.
  Qed.
  Lemma ready_45 : frame 45%N.
  Proof.
    start 45%N 8 (@GzPutArmsS.op_gz_fwrite PStateA aptr dm afreeD psa_so set_so_psa stage sc).
    unfold GzPutArmsS.op_gz_fwrite, GzPutArmsS.gz_of. GzipActions.raw. intros w.
    input_stage bs B Len.
    eapply MokLogicSA.dspecT_bind; [apply GzipBuffers.choice; [discriminate|GzipActions.stable]|intros size0].
    apply MokPrimSA.dspecT_pure_pre; intros S. GzipActions.flag. intros ov.
    set (n:=Z.of_nat (length bs)). set (size:=Z.of_N size0).
    apply Nat2Z.inj_le in Len. change (n <= 32768) in Len. assert (N : 0<=n<=32768) by (unfold n in *; lia).
    assert (Sz : 0<=size<17) by (unfold size; lia).
    pose proof (ZArmsFactsS44_58.wk_nitems n size ltac:(lia) ltac:(lia)) as Nit.
    find_gz w i e g E. use_gz 8 0 i e g E GzipWriteRuns.fwrite.
    - destruct ov; lia.
    - destruct ov; lia.
    - destruct ov; [right; left; lia|right; right; lia].
    - destruct ov; [lia|]. intros _. split; [unfold GzWrite_m.zlen; fold n; lia|exact B].
    - seal.
  Qed.
  Lemma ready_46 : frame 46%N.
  Proof.
    start 46%N 16 (@GzPutArmsS.op_gz_putc PStateA aptr dm afreeD psa_so set_so_psa).
    unfold GzPutArmsS.op_gz_putc, GzPutArmsS.gz_of. GzipActions.raw. intros w.
    GzipActions.read_private MokPrimSA.VMP_u16 (@SysWfKeepD.KHS_u16 PStateA aptr). intros c.
    find_gz w i e g E. use_gz 16 0 i e g E GzipWriteRuns.putc. seal.
  Qed.
  Lemma ready_47 : frame 47%N.
  Proof.
    start 47%N 9 (@GzPutArmsS.op_gz_puts PStateA aptr dm afreeD psa_so set_so_psa).
    unfold GzPutArmsS.op_gz_puts, GzPutArmsS.gz_of. GzipActions.raw. intros w.
    cstring 8 str B. destruct str as [bs|]; [specialize (B bs eq_refl)|].
    all: find_gz w i e g E.
    use_gz 8 0 i e g E GzipWriteRuns.puts. apply GzPutDinvS.cstr_bytes, B. seal.
  Qed.
  Lemma ready_48 : frame 48%N.
  Proof.
    start 48%N 17 (@GzPrintfArmS.op_gz_printf PStateA aptr dm afreeD psa_so set_so_psa).
    unfold GzPrintfArmS.op_gz_printf, GzPrintfArmS.gz_of. GzipActions.raw. intros w. GzipActions.choice. intros fmt.
    GzipActions.read_private MokPrimSA.VMP_u32 (@SysWfKeepD.KHS_u32 PStateA aptr). intros a.
    cstring 16 str B. GzipActions.read_private MokPrimSA.VMP_u16 (@SysWfKeepD.KHS_u16 PStateA aptr). intros wc.
    destruct str as [bs|]; [specialize (B bs eq_refl)|]. all: find_gz w i e g E.
    use_gz 16 0 i e g E GzipWriteRuns.printf. apply GzPutDinvS.cstr_bytes, B. seal.
  Qed.
  Lemma ready_49 : frame 49%N.
  Proof.
    start 49%N 16 (@ArmsGz4951S.op_gz_flush PStateA aptr dm afreeD psa_so set_so_psa).
    unfold ArmsGz4951S.op_gz_flush. GzipActions.raw. intros w. GzipActions.choice. intros choice.
    find_gz w i e g E. use_gz 16 0 i e g E GzipWriteRuns.flush. seal.
  Qed.
End Writers.
