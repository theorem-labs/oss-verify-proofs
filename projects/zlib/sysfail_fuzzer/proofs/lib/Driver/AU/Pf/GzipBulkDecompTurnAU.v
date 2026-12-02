(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Frame Mem Cells Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzInflCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkDecompEnterAU GzipBulkDecompRoundAU GzipBulkDecompFinishAU.
Import ListNotations. Local Open Scope Z_scope.
Module Loop:=GzipBulkReadLoopAU.
Module F:=GzipAvailFrameAU. Module Base:=GzipDecompUserAU.Base. Module Body:=GzipReadFrameAU.
Local Notation U:=GzipDecompUserAU.Iter.Native.INFZ_STACK_A. Local Notation io:=AddrAUS.d_sc_io. Local Notation wz:=(Z_to_bv 64).
Local Notation len xs:=(Z.of_nat (length xs)). Local Notation frame:=GzipBulkFetchCallAU.frame_size.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Theorem run {rc:runConstT} resv D child f L orig entry d0 lb lib0 fk lo B p n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st0 fc0 :
  4368<=D -> 0<child<=D-frame -> child mod 8=0 ->
  U<=child-160 -> 208+GzStackDepthsSA.GZERROR_STACK_SA<=child-160 ->
  GzipFetchLayoutAU.required L fk -> In [Base.AMALLOC_PC;GzInflCallSAU.GZI_UPW_MRA_SAU] (Base.al_U L) ->
  (GzReadM.GZ_RD_FUEL<=f)%nat -> 0<n<=32768 ->
  F.pre resv D GzReadPW2.GZREAD_TICKS_W L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo B -> hand entry d0 lib0 p g0 ->
  Loop.turn resv D f L orig entry d0 lb lib0 fk lo B p io n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (Loop.exit D L orig entry d0 lb lib0 fk lo B p io n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) GzReadLoopInvP.C_GZIPD.
Proof.
  intros depth fits align inflate error layout row enough size original owned fuel ih R m st d lib fc g acc ms width measure ready ticks branch.
  set (got:=len acc) in *. set (remain:=n-got) in *. set (dst:=io+got). set (top:=bv_unsigned sp).
  set (regs:=Body.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
  destruct (GzipReadBufferLoopFrameAU.bounds resv D _ L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo B p g0 depth original owned)
    as (above & upper & floor & stack & _).
  assert (static:io+32768<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity).
  assert (image:io+n<=p) by lia. assert (apart:io+n<=top-240) by (unfold top;lia).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
  eapply evtF_cut.
  - exact (GzipBulkDecompEnterAU.run resv D L orig entry d0 lb lib0 fk lo B p io n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      R m st d lib fc g acc ms depth size width apart ready branch).
  - intros call (before & after & contents & pad & mid & slots & stores & mono & valid & ptr & cap &
      temp & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & ->).
    fold top regs got remain dst in mid,slots,ptr,cap |- *. apply evtF_done.
    eapply (GzipBulkDecompRoundAU.run resv D child GzReadPW2.GZREAD_TICKS_W f L orig entry st0 d0 lb lib0 fk lo B p n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      fc0 R before after st d lib fc g acc fuel (GzipReadHaveStartAU.saved p pad (wz remain) regs) GzipBulkDecompEntryAU.link);
      first [eassumption|exact (proj2 size)|exact (proj2 owned)|reflexivity|idtac].
    intros code bytes h dx sx Rx mx libx fcx u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 fx returned heap parent pinned restore count codes room.
    exists (GzipBulkDecompFinishAU.writes p sp). split.
    + intros a w lower bound;unfold GzipBulkDecompFinishAU.writes,disjoint_from;cbn [fst snd];clear -image apart lower bound;unfold top in *;intuition lia.
    + assert (positive:0<io) by (apply Z.ltb_lt;reflexivity). assert (limit:io+32768<2^64) by (apply Z.ltb_lt;reflexivity).
      eapply (GzipBulkDecompFinishAU.run resv D (Loop.budget d0 dx) L Rx mx sx dx lb libx fk lo B p h dst got remain bytes code ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        GzipBulkDecompEntryAU.link u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 temp u3 u4 u5 u6 fx fcx pad (wz remain));
        first [eassumption|exact (proj1 restore)|clear -count width size positive limit;unfold dst,remain,got in *;lia].
Qed.
