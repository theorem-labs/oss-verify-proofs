(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Tac Walk FP Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA GzReadSA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadBufferedA GzipReadTransferA GzipReadInputsA
  GzipReadModelA GzipGetcRangeA GzipReadAtSkipBufferFrameA BufferSourceA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module F := GzipReadFrameA.
Module Rd := GzipReadModelA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation bytes := GzipBufferedRead.bytes.
Local Notation consumed := GzipBufferedRead.consumed.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).

Lemma from_loop {rc:runConstT} resv D T L R m st d lb lib fk lo B p g (n:nat) ra sp gp tp t0 t1 t2 s0 s1 (file:word)
  a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc r2 r4 r9 j0 j8 j56 :
  let SP:=bv_unsigned sp in let len:=Z.of_nat n in
  4368<=D -> GzipReadAtSkipBufferFrameA.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> bv_unsigned file=p ->
  handle m d lib p g -> gz_mode g=GZ_READ -> gz_skip g=0 -> 0<len<=gz_have g -> len<=32768 ->
  GzReadSA.buf_preA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA p g io len m (bmapA (DState.d_blocks d) lib) tp ->
  (forall x,io<=x<io+len -> x<SP-D \/ SP<=x) ->
  F.grd_st_preA p m R SP lo (F.grd_spill2A j0 j8 j56 p ++ F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  evtF psegsAS R (Rd.returned st d R m lib p g io len lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc
    ((bytes g len,consumed g len),d) st R)
    (F.grd_ms2A (AddrAS.f_gz_read+848) p r2 (wz io) r4 (wz len) (wz 0) r9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof.
  intros SP len deep orig address hand read skip take width dst frame ready.
  pose proof (proj1 ((proj1 (proj2 (proj1 hand))) read)) as rh.
  pose proof orig as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & glob & _ & _ & (_ & _ & image & shadow) & _) _].
  destruct (BufferSourceA.image_geometry false R m len ltac:(change (0<len<=32769);lia) image shadow glob) as (_ & win & rng & area).
  destruct (GzipReadInputsA.prepare resv D T L R m st d lb lib fk ra sp tp fc lo B file p g io n
    deep orig address hand read skip take dst frame rng win area) as
    (cursor & junk & _ & copy & separated & _ & have & pointer & position & err & errbound & bounded).
  eapply evtF_cut;[eapply GzipReadBufferedA.copy_count with (cursor:=cursor)(have:=gz_have g);first [exact ready|eassumption|lia]|].
  intros ms ->. rewrite Z.min_r by lia.
  eapply evtF_mono.
  - eapply GzipReadTransferA.copy_and_return with (got:=0)(err:=gz_err g)(bs:=GzStateP.zbytes (bytes g len))(junk:=junk)
     (pos:=gz_pos g)(have:=gz_have g)(j0:=j0)(j8:=j8)(j56:=j56)(lo:=lo);first [eassumption|lia].
  - intros ms (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & mf & -> & data & remaining & advanced & offset & writes & wm & valid & stack).
    assert (changed:munch [(io,io+len);(SP-4368,SP);(p,p+4);(p+8,p+24)] m mf).
    { eapply munch_weaken;[|exact writes]. intros a away;cbn [outside] in *;intuition lia. }
    unfold Rd.returned. do 4 (split;[reflexivity|]). exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,mf.
    split;[unfold SP,len;rewrite Z_to_bv_bv_unsigned;reflexivity|]. split.
    + eapply GzipGetcRangeA.pending_at with (addr:=cursor);try eassumption.
      eapply GzipReadInputsA.unchanged with (n:=len)(dest:=io);[exact deep|exact orig|exact hand|lia|exact dst|exact changed].
    + split;[|exact (conj changed (conj wm (conj valid stack)))]. unfold GzReadSA.buf_bytesA;cbn [fst].
      replace (length (bytes g len)) with n;[exact data|pose proof (GzipBufferedRead.bytes_length _ _ rh take);unfold len in *;lia].
Qed.
