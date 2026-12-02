(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel StrError GzErrorS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS GzPutArmsS GzWriteArmS GzPrintfArmS ArmsGz4951S GzPutDinvS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokRoomSA MokInvSA MokPrimSA MokLogicSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require GzipBound GzipActions GzipInputs GzipSeekRuns GzipBuffers DriverWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsFactsS44_58.
Local Open Scope Z_scope.
Section Seeks.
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
  Lemma ready_51 : frame 51%N.
  Proof.
    start 51%N 0 (@ArmsGz4951S.op_gz_rewind PStateA aptr dm afreeD psa_so set_so_psa).
    unfold ArmsGz4951S.op_gz_rewind. GzipActions.raw. intros w. find_gz w i e g E.
    use_gz 0 0 i e g E GzipSeekRuns.rewind. intros [r next]. GzipActions.store. GzipActions.note. GzipActions.finish.
  Qed.
End Seeks.
