(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzReadM GzipReadAtSkipBufferModel SysState ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcReadTraceA GzipReadFileLoopLiftA GzipReadFileHandleA.
Import ListNotations. Local Open Scope Z_scope.
Module M := GzipReadAtSkipBufferModel.
Module Lift := GzipReadFileLoopLiftA.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).

Lemma entry {rc:runConstT} resv R f sf n g d st Q ms : 0<n -> 0<gz_skip g<=gz_have g ->
  impl R (lift resv (Lift.program f f n [] (M.skipped g)) d) st Q ms ->
  impl R (lift resv (GzipGetcReadTraceA.read_n n g f (S sf)) d) st Q ms.
Proof.
  intros pos skip native. unfold ZHooksS.zliftS in native |- *.
  apply ZliftSKitF.implMF_get_l. apply ZliftSKitF.implMF_get_r in native. cbv beta in native |- *.
  unfold GzipGetcReadTraceA.read_n,GzReadM.gz_read_m.
  rewrite (proj2 (Z.eqb_neq n 0) ltac:(lia)),(proj2 (Z.eqb_neq (gz_skip g) 0) ltac:(lia)).
  cbn [GzReadM.gz_skip_m GzReadM.gz_skip_loop].
  rewrite (proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia)),M.skip_have by lia.
  change (gz_skip (M.skipped g)) with 0.
  cbn [ZIface.sbind ZIface.sret Prog.mbind fst snd]. change (0 =? -1) with false.
  unfold Lift.program,Lift.loop,ZIface.sbind in native |- *. rewrite Z.sub_0_r in native. exact native.
Qed.

Lemma room g n : gz_ranges g -> 0<gz_skip g<=gz_have g -> GzipReadFileHandleA.room g n ->
  GzipReadFileHandleA.room (M.skipped g) n.
Proof.
  intros ranges take room. pose proof (GzUngetcRepP.s64_skip_have g ranges) as pos.
  rewrite Z.min_r in pos by lia. unfold GzipReadFileHandleA.room,GzBoundS.gz_sum in room |- *.
  change (SysState.s64 (gz_pos g+gz_skip g)+0+(gz_have g-gz_skip g)+n<=GZ_OFF_MAX).
  rewrite pos;lia.
Qed.
