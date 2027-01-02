(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBulkBufferedModel GzipBufferedRead GzipReadTicks GzipReadTurnProgress GzBoundS GzStateBlkA ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzReadSA GzReadSAW2 GzWriteSA GzRepsCA ZliftSKitA ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipBulkReadLoopA GzipBulkReadComposeA GzipBulkReadDestinationA
 GzipBulkBufferedNativeA GzipBulkBufferedOutputA GzipGetcCallerA GzipReadBufferLoopFrameA.
Import ListNotations. Local Open Scope Z_scope.
Module Loop:=GzipBulkReadLoopA. Module Dst:=GzipBulkReadDestinationA. Module Comp:=GzipBulkReadComposeA.
Module M:=GzipBulkBufferedModel. Module Buf:=GzipBufferedRead. Module Move:=GzipBulkBufferedNativeA. Module Output:=GzipBulkBufferedOutputA.
Module W:=GzReadSAW2. Module C:=GzCallA.
Local Notation len xs:=(Z.of_nat (length xs)). Local Notation img:=psegsAS.
Local Notation tab d lib:=(bmapA (d_blocks d) lib).
Local Notation fp d lib p g:=(GzStateBlkA.gzfpA (tab d lib) p g).
Local Notation win base n d lib p g:=(fun a=>fp d lib p g a \/ GzReadP.in_buf base n a).
Local Notation hand:=(GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pre:=GzipGetcCallerA.pre.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipBulkShortEffectA GzipReadBufferLoopEndA GzipReadFrameA.
Module Effect:=GzipBulkShortEffectA. Module Frame:=GzipReadFrameA.
Local Notation wz:=(Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadPrefixFinishA.
Section Return.
Context {rc:runConstT} (resv:list (Z*Z)) (D:Z) (L:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout) (orig:footprint) (entry:word->option byte)
 (d0:dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) (lb lib0:list (AsanCtrl.aptr*Z*Z)) (fk:list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock) (lo B p base n:Z) (g0:gzst)
  (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word).
Local Notation top:=(bv_unsigned sp).
Local Notation regs:=(Frame.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).

Definition at_tail R m fc got ms := exists j0 j8 j56 v2 dest v4 left v9 link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
  ms=Frame.grd_ms2A (AddrAS.f_gz_read+1876) p v2 dest v4 left (wz got) v9 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top /\
  Frame.grd_st_preA p m R top lo (Frame.grd_spill2A j0 j8 j56 p++regs).
Lemma from_state st0 fc0 T R m st d lib fc g acc ms :
  4368<=D -> 0<n<=32768 -> 0<n-len acc -> Dst.placed entry fk B base n ->
  pre resv D GzReadPW2.GZREAD_TICKS_W L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo B -> hand entry d0 lib0 p g0 ->
  Effect.state resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp tp T R m st d lib fc g acc ->
  at_tail R m fc (len acc) ms ->
  evtF img R (Loop.exit D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (acc,g,d) st R) ms.
Proof.
  intros depth width pending place orig_pre orig_hand state frame.
  pose proof state as (parent & held & mode & _).

  destruct frame as (j0 & j8 & j56 & v2 & dest & v4 & left & v9 & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & -> & saved).
  destruct (GzipReadBufferLoopEndA.fields m _ p g (proj1 (proj1 held)) mode) as (_ & eof & past & _ & _ & _ & signed & _).
  eapply evtF_mono.
  - exact (GzipReadPrefixFinishA.tail p lo (gz_eof g) (gz_past g) R j0 j8 j56 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
     gp tp t0 t1 t2 a6 a7 t3 t4 t5 t6 fr fc m v2 dest v4 left (wz (len acc)) v9 link a0 a1 a2 a3 a4 a5 saved eof past signed).
  - intros last (b1 & b2 & b3 & b4 & b5 & mf & -> & field & writes & mono & valid & stack).
    pose proof (GzipReadBufferLoopEndA.restored resv D T L R m mf st d lb lib fk ra sp tp fc lo B p g depth parent held mode writes mono field) as updated.
    eapply (Effect.finish resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp tp st0 fc0 T R m st d lib fc g acc gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 mf);
      first [eassumption|exists t0,t1,t2,b1,b2,b3,b4,b5,a6,a7,t3,t4,t5,t6,fr;reflexivity].
Qed.
Theorem run st0 fc0 R m st d lib fc g acc ms :
  4368<=D -> 0<n<=32768 -> 0<n-len acc -> Dst.placed entry fk B base n ->
  pre resv D GzReadPW2.GZREAD_TICKS_W L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo B -> hand entry d0 lib0 p g0 ->
  Loop.contents resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp tp R m st d lib fc g acc ->
  at_tail R m fc (len acc) ms ->
  evtF img R (Loop.exit D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (acc,g,d) st R) ms.
Proof.
  intros depth width pending place parent held state frame.
  eapply from_state;first [eassumption|eapply Effect.from_contents;exact state].
Qed.
End Return.
