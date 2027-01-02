(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Frame Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA GzReadSA GzRepsCA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileStartFrameA GzipReadBufferLoopA GzipReadBufferLoopFrameA
  GzipGetcRangeA GzipReadFrameA GzipReadInputsA GzipReadPrefixUpdateA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Module Buf := GzipBufferedRead.
Local Notation wz := (Z_to_bv 64).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation buffer := (GzReadSA.buf_preA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA).
Local Notation pre := GzipReadFileStartFrameA.pre.
Local Notation update := GzipReadPrefixUpdateA.target.
Local Notation status := GzipReadPrefixUpdateA.status.

Theorem copy {rc:runConstT} resv D T L R m st d lb lib fk lo B p h dest got n k
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j56 r2 r4 r9 link
    t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let top:=bv_unsigned sp in let out:=Buf.bytes h k in
  let saved:=F.grd_spill2A j0 j8 j56 p++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  4368<=D -> 0<n<2^31 -> k=Z.min (gz_have h) n -> 0<gz_have h -> gz_mode h=GZ_READ -> gz_skip h=0 ->
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p h ->
  F.grd_st_preA p m R top lo saved -> buffer p h dest k m (bmapA (DState.d_blocks d) lib) tp ->
  (forall x,dest<=x<dest+k -> x<top-D \/ top<=x) ->
  rng R dest k -> Callee6a.asan_win m dest k -> CalleeF6a.win_shad_rng R dest k ->
  evtF psegsAS R (fun ms=>exists i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 mf,
    handle mf d lib p (Buf.consumed h k) /\ GzReadSA.buf_bytesA dest out mf /\
    munch [(dest,dest+k);(top-4368,top);(p,p+248)] m mf /\ wmono psegsAS m mf /\
    if n<=?gz_have h then
      ms=MS (mkR ra (wz top) gp tp i0 i1 i2 s0 s1 (wz (got+k)) y1 y2 y3 y4 y5 y6 y7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr (ret_pc ra) fc None mf (seg_rom psegsAS) /\
      mem_inv psegsAS mf /\ stk psegsAS mf lo top
    else exists r9',ms=F.grd_ms2A (update (gz_err h)) p (wz n) (wz (dest+k)) (wz k) (wz (n-k)) (wz (got+k)) r9'
      (wz (AddrAS.f_gz_read+936)) gp tp i0 i1 i2 (wz (status (gz_err h))) y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr fc mf top /\
      F.grd_st_preA p mf R top lo saved)
    (F.grd_ms2A (AddrAS.f_gz_read+848) p r2 (wz dest) r4 (wz n) (wz got) r9 link gp tp
      t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros top out saved depth width amount occupied mode skip parent hand spill buf separate rdst win area.
  assert (take:0<k<=gz_have h) by lia.
  destruct (GzipReadBufferLoopFrameA.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p h depth parent hand)
    as (above & bound & floor & space & owned).
  assert (p_range:0<=p<2^64) by (pose proof (@RunDraw.atop_range rc);assert (0<=AddrAS.img_hi) by (apply Z.leb_le;reflexivity);lia).
  pose proof (GzipReadInputsA.prepare resv D T L R m st d lb lib fk ra sp tp fc lo B (wz p) p h dest (Z.to_nat k)) as input.
  cbv zeta in input;rewrite Z2Nat.id in input by lia.
  destruct (input depth parent ltac:(apply wa_unsigned;exact p_range) hand mode skip take buf separate rdst win area)
    as (cursor & junk & entered & copy & sep & below & old_have & old_cursor & old_pos & old_err & err32 & have32).
  pose proof (GzipReadBufferLoopA.copy R p top lo dest cursor (gz_pos h) (gz_err h) got n (gz_have h) (Z.to_nat k)
    (GzStateP.zbytes out) junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j56 r2 r4 r9 link gp tp
    t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m) as native.
  cbv zeta in native;rewrite Z2Nat.id in native by lia.
  specialize (native amount ltac:(lia) width err32 spill copy sep old_have old_cursor old_pos old_err).
  eapply evtF_mono;[exact native|].
  intros ms (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & mf & copied & left & next & position & changed & wm & next_pc).
  exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,mf. split.
  - eapply GzipGetcRangeA.pending_at;first [exact hand|exact mode|exact take|exact old_cursor|exact wm|exact left|exact next|exact position|idtac].
    eapply (GzipReadInputsA.unchanged resv D T L R m mf st d lb lib fk ra sp tp fc lo B p h dest k);first [eassumption|lia|idtac].
    eapply munch_weaken;[|exact changed]. intros x outside_all;cbn [outside] in *;intuition lia.
  - split.
    + pose proof (Buf.bytes_length h k (proj1 ((proj1 (proj2 (proj1 hand))) mode)) take) as length_ok.
      unfold GzReadSA.buf_bytesA,out. replace (length (Buf.bytes h k)) with (Z.to_nat k) by lia. exact copied.
    + split;[|exact (conj wm next_pc)]. eapply munch_weaken;[|exact changed]. intros x outside_all;cbn [outside] in *;intuition lia.
Qed.
