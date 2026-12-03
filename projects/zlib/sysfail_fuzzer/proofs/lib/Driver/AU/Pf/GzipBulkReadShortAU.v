(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBulkBufferedModel GzipBufferedRead GzipReadTicks GzipReadTurnProgress GzBoundS GzStateBlkA ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzReadSAU GzReadSAUW2 GzWriteSAU GzRepsCAU ZliftSKitA ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadLoopAU GzipBulkReadComposeAU GzipBulkReadDestinationAU
 GzipBulkBufferedNativeAU GzipBulkBufferedOutputAU GzipGetcCallerAU GzipReadBufferLoopFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module Loop:=GzipBulkReadLoopAU. Module Dst:=GzipBulkReadDestinationAU. Module Comp:=GzipBulkReadComposeAU.
Module M:=GzipBulkBufferedModel. Module Buf:=GzipBufferedRead. Module Move:=GzipBulkBufferedNativeAU. Module Output:=GzipBulkBufferedOutputAU.
Module W:=GzReadSAUW2. Module C:=GzCallAU.
Local Notation len xs:=(Z.of_nat (length xs)). Local Notation img:=psegsAUS.
Local Notation tab d lib:=(bmapA (d_blocks d) lib).
Local Notation fp d lib p g:=(GzStateBlkA.gzfpA (tab d lib) p g).
Local Notation win base n d lib p g:=(fun a=>fp d lib p g a \/ GzReadP.in_buf base n a).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pre:=GzipGetcCallerAU.pre.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkShortEffectAU GzipReadBufferLoopEndAU GzipReadFrameAU.
Module Effect:=GzipBulkShortEffectAU. Module Frame:=GzipReadFrameAU.
Local Notation wz:=(Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadLoopExitAU GzipReadHaveStartAU GzipBulkReadFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.
Module Reg:=GzipBulkReadFrameAU. Module Start:=GzipReadHaveStartAU.
Section Return.
Context {rc:runConstT} (resv:list (Z*Z)) (D:Z) (L:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (orig:footprint) (entry:word->option byte)
 (d0:dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) (lb lib0:list (AsanCtrl.aptr*Z*Z)) (fk:list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (lo B p base n:Z) (g0:gzst)
  (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word).
Local Notation top:=(bv_unsigned sp).
Local Notation regs:=(Frame.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).

Local Notation q:=(top-240).
Definition at_tail R m fc got ms := exists pad old temp dest remain link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
  ms=MS (Reg.registers link (wz q) gp tp t0 t1 t2 p got remain a0 a1 a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6)
    fr (wz (AddrAUS.f_gz_read+1064)) fc None m (seg_rom img) /\
  Frame.grd_midA m R top lo (Start.saved p pad old regs) /\ gz_blkA m p /\ gz_fpA R p.
Lemma from_state st0 fc0 T R m st d lib fc g acc ms :
  4368<=D -> 0<n<=32768 -> 0<n-len acc -> Dst.placed entry fk B base n ->
  pre resv D GzReadPW2.GZREAD_TICKS_W L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo B -> hand entry d0 lib0 p g0 ->
  Effect.state resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp tp T R m st d lib fc g acc ->
  at_tail R m fc (len acc) ms ->
  evtF img R (Loop.exit D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (acc,g,d) st R) ms.
Proof.
  intros depth width pending place orig_pre orig_hand state frame.
  pose proof state as (parent & held & mode & _).

  destruct frame as (pad & old & temp & dest & remain & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & -> &
    (frame & stack & valid & geo & cover) & block & fp).
  assert (locals:Reg.locals q p m) by (unfold Reg.locals;replace q with (q+0) at 1 by lia;exact (GzqRepCellsP.rw_cells_slice img m q _ 0 16 frame)).
  assert (saved:rw_cells img m (q+136) regs) by (exact (GzqRepCellsP.rw_cells_slice img m q _ 18 13 frame)).
  eapply evtF_mono.
  - exact (GzipReadLoopExitAU.return_from resv D T L R m st d lb lib fk ra sp gp tp fc lo B p g (len acc) remain temp dest link
      t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr depth parent held mode block fp geo cover locals saved valid stack).
  - intros last (b1 & mf & -> & updated & writes & mono & inv & full).
    eapply (Effect.finish resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp tp st0 fc0 T R m st d lib fc g acc gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 mf);
      first [eassumption|exists t0,t1,t2,b1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr;reflexivity].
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
