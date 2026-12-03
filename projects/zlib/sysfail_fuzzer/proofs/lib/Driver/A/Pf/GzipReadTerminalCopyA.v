(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzipBufferedRead GzipReadBufferedPrefix
  GzipReadFileReloadModel GzipReadFileRetryModel ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileLoopRunA GzipReadFileLoopLiftA GzipReadFileHandleA
  GzipReadBufferLoopEndA GzipReadSmallCopyStepA GzipReadSmallCopyReturnA.
Import ListNotations. Local Open Scope Z_scope.
Module Run := GzipReadFileLoopRunA.
Module Lift := GzipReadFileLoopLiftA.
Module Buf := GzipBufferedRead.
Module Retry := GzipReadFileRetryModel.
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).

Definition terminal g n :=
  (gz_have g=0 /\ gz_eof g<>0) \/ (0<gz_have g<n /\ (gz_eof g<>0 \/ gz_err g<>0)).

Theorem from_header {rc:runConstT} resv D n L R st lb lib fk lo B p ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f ff m d g ms :
  4368<=D -> 0<n<=32768 -> gz_mode g=GZ_READ -> gz_how g=COPY -> gz_skip g=0 -> terminal g n ->
  (0<f)%nat -> GzipReadFileHandleA.room g n ->
  Run.frame resv D L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g [] ms ->
  ImplA.implMDA R (lift resv (Lift.program f ff n [] g) d) st
    (Run.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms.
Proof.
  intros depth width mode how skip stopped fuel room frame.
  pose proof frame as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    _ & _ & _ & hand & _).
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & _ & _ & _ & copy).
  pose proof (copy how) as avail.
  pose proof rh as (_ & _ & _ & _ & _ & _ & _ & _ & _ & flag & _).
  destruct stopped as [(empty & eof)|(short & stop)].
  - apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _ (Retry.returned n [] g) d st).
    + unfold Lift.program,Lift.loop,ZIface.sbind. rewrite Z.sub_0_r.
      rewrite GzipReadFileReloadModel.eof_loop by (first [assumption|lia]);reflexivity.
    + destruct frame as (suffix & j0 & j8 & j56 & r2 & r4 & r9 & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 &
        a6 & a7 & t3 & t4 & t5 & t6 & fr & fc & -> & pre & pin & represented & spill & prefix & window).
      unfold Run.result;cbn [fst snd]. eapply (GzipReadBufferLoopEndA.finish resv D L R m st d lb lib fk lo B p n g [] suffix true);
        first [eassumption|exact (proj2 width)|cbn;lia].
  - destruct f as [|f];[lia|].
    set (k:=gz_have g) in *. set (out:=Buf.bytes g k). set (h:=Buf.consumed g k).
    assert (measured:count out=k) by (apply Buf.bytes_length;[exact rh|unfold k in *;lia]).
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _ (Retry.returned n out h) d st).
    + unfold Lift.program,Lift.loop,ZIface.sbind. rewrite Z.sub_0_r.
      rewrite GzipReadBufferedPrefix.consume by lia. cbn [app]. fold k out h.
      destruct (Z.eqb_spec (gz_err g) ZIface.Z_OK) as [ok|error];[|reflexivity].
      change (gz_err g=0) in ok.
      rewrite GzipReadFileReloadModel.eof_loop;[reflexivity|change (k-k=0);lia|change (gz_eof g=1);lia|exact avail|exact how].
    + pose proof (GzipReadSmallCopyReturnA.occupied resv D n L R st lb lib fk lo B p ra sp gp tp
        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g ms depth short (proj2 width) mode how skip avail measured room frame) as native.
      cbv zeta in native;fold k out h in native.
      assert (done:(negb (gz_eof g=?0) || negb (gz_err g=?0))%bool=true).
      { apply Bool.orb_true_iff. destruct stop as [eof|error];[left|right];now apply Bool.negb_true_iff,Z.eqb_neq. }
      rewrite done in native. exact native.
Qed.
