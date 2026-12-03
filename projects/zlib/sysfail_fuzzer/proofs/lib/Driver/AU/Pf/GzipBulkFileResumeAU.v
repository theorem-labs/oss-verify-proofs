(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame Cells SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileModel GzipReadTurnProgress GzBoundS DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzDpostMonoAU GzDpostSeqAU GzWriteSAU GzReadSAUW2 GzReadSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkProgressCallAU GzipBulkProgressAU GzipBulkReadLoopAU GzipReadPrefixOutputAU
  GzipAvailFrameAU GzipReadBufferLoopFrameAU GzipGetcInvokeAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFuelSPf SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileHandleA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkFileMeasureAU GzipBulkFileLoadStopAU GzipBulkFileReadyAU GzipBulkProgressResultAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module Loop:=GzipBulkReadLoopAU. Module H:=GzipReadFileHandleA.
Local Notation len xs:=(Z.of_nat (length xs)).
Local Notation flag:=GzipBulkFileReadyAU.flagged. Local Notation step:=GzipReadFileModel.advance.
Lemma resume f d0 n g0 fuel acc g d r bytes sy er :
  let got:=len acc in let left:=n-got in let k:=len bytes in let h:=flag g r er in let dx:=F.state d sy er in
  0<left<=32768 -> n<=32768 -> k<left -> GzipReadTurnProgress.state (S fuel) left g d ->
  Loop.ticks f d0 n (S fuel) acc g d -> GzReadSAUW2.rd_f2sA g d -> gz_mode g=GZ_READ -> gz_skip g=0 ->
  gz_have g=0 -> (gz_eof g=0 \/ gz_avail_in g<>0) -> gz_how g=COPY -> 0<gz_size g -> 2*gz_size g<=left ->
  gz_ranges h -> H.room h k -> GzBoundS.gz_lowU g -> gz_pos g+gz_skip g<=GzBoundS.GZ_BND+got ->
  d_alloc_n d0<=d_alloc_n d<=d_alloc_n d0+GzReadP.GZREAD_TICKS_S ->
  gz_self h=gz_self g0 -> (forall id,In id (gz_blks h) -> In id (gz_blks g0) \/ d_alloc_n d0<=Z.of_N id) ->
  (forall id e,ZHooksD.blk_lookup id (d_blocks dx)=Some e -> ZHooksD.blk_lookup id (d_blocks d0)=Some e \/ d_alloc_n d0<=Z.of_N id) ->
  GzLoadKitP.load_run (S (Z.to_nat left)) (gz_fd g) left [] (DslZlibS.zt_sys (d_t d)) 0=(r,bytes,sy,er) ->
  GzipBulkFileLoadStopAU.reported r er bytes=false ->
  GzipBulkProgressResultAU.continuing f d0 n g0 fuel acc bytes h dx.
Proof.
  intros got left k h dx width size short oldfuel oldticks file mode clean empty live copy positive large ranges room low upper clocks self owners fresh trace normal.
  destruct (GzipBulkFileMeasureAU.next d g left r bytes sy er f fuel acc (d_alloc_n d0+GzReadP.GZREAD_TICKS_S)
     oldfuel oldticks width empty live copy large trace normal short) as (fuel1 & ticks1).
  assert (length_out:len (acc++bytes)=got+k) by (unfold got,k;rewrite length_app,Nat2Z.inj_add;reflexivity).
  pose proof (proj1 (H.offsets_room h k ranges room ltac:(unfold k;lia))) as position.
  change (SysState.s64 (gz_pos g+k)=gz_pos g+k) in position.
  unfold GzipBulkProgressResultAU.continuing;cbv zeta;fold k.
  split;[rewrite length_out;replace (n-(got+k)) with (left-k) by (unfold left;ring);exact fuel1|].
  split;[unfold Loop.ticks;rewrite length_out;replace (n-(got+k)) with (left-k) by (unfold left;ring);exact ticks1|].
  split;[exact (H.file_state d g left (S (Z.to_nat left)) r bytes sy er file ltac:(lia) trace)|].
  split.
  - split;[intros contradiction;change (gz_how g<>COPY) in contradiction;tauto|intros zero;change (gz_size g=0) in zero;lia].
  - split;[exact mode|]. split;[exact clean|]. split.
    + destruct low as [skip nonnegative]. change (0<=gz_skip g /\ 0<=SysState.s64 (gz_pos g+k)+gz_have g);rewrite position;unfold k;lia.
    + split.
      * change (SysState.s64 (gz_pos g+k)+gz_skip g+gz_have g<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP).
        rewrite position,empty. unfold GzBoundS.GZ_STEP;unfold left in *;lia.
      * split;[exact clocks|]. split.
        -- change (SysState.s64 (gz_pos g+k)+gz_skip g<=GzBoundS.GZ_BND+len (acc++bytes));rewrite position,length_out;lia.
        -- exact (conj self (conj owners fresh)).
Qed.
