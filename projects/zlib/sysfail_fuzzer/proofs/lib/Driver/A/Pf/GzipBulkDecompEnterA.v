(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Frame Mem Cells Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipBulkReadLoopA GzipFetchGzipRepresentationA GzipFetchGzipDispatchA GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipBulkFetchEnterA GzipReadFetchA.
Module Enter:=GzipBulkFetchEnterA. Module Walk:=GzipReadFetchA.
Import ListNotations. Local Open Scope Z_scope.
Module Fr:=GzipReadFrameA. Module Loop:=GzipBulkReadLoopA. Module Fields:=GzipFetchGzipRepresentationA. Module Cases:=GzReadLoopInvP.
Local Notation wz:=(Z_to_bv 64). Local Notation img:=psegsAS. Local Notation len xs:=(Z.of_nat (length xs)).
Theorem run {rc:runConstT} resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  R m st d lib fc g acc ms :
  let top:=bv_unsigned sp in let q:=top-272 in let got:=len acc in let left:=n-got in let dst:=base+got in
  let regs:=Fr.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  4368<=D -> 0<n<=32768 -> 0<left<=32768 -> base+n<=q -> Loop.ready resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 R m st d lib fc g acc ms ->
  Cases.C_GZIPD left g ->
  evtF img R (fun last=>exists before after,Loop.contents resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp tp R before st d lib fc g acc /\
    exists j0 j8 j56,let saved:=Fr.grd_spill2A j0 j8 j56 p++regs in Fr.grd_midA before R top lo saved /\ rw_cells img after q saved /\
    munch (GzipFetchGzipDispatchA.writes p) before after /\ wmono img before after /\ mem_inv img after /\
    rw_cells img after (p+160) [C8 (wz dst)] /\ rw_cells img after (p+168) [C4 (wz left)] /\
    exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,last=Fr.grd_ms2A AddrAS.f_gz_decomp p (wz left) (wz dst) (wz left) (wz left) (wz got) (wz 0)
      (wz (AddrAS.f_gz_read+1420)) gp tp t0 t1 t2 (wz p) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc after top) ms.
Proof.
  intros top q got left dst regs depth total width room [head contents] (empty & running & other & large & compressed).
  pose proof contents as (parent & pin & held & _ & _ & mode & _).
  pose proof (proj1 (proj1 held)) as physical. pose proof (proj1 ((proj1 (proj2 (proj1 held))) mode)) as read.
  assert (how:gz_how g=GZIP) by (destruct (proj1 (proj2 read)) as [x|[x|x]];unfold LOOK,COPY,GZIP in *;lia).
  destruct (Fields.fields m _ p g physical read how) as (bo & oo & k & oldptr & oldcap & _ & _ & size & howcell & sizecell & _ & ptr & cap).
  rewrite Z.min_l in large by lia. eapply evtF_cut.
  - exact (Enter.empty R m lo p dst got left ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc g _ ms physical read width empty running head).
  - intros middle (j0 & j8 & j56 & r4 & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & -> & saved).
    eapply evtF_cut.
    + eapply Walk.gz_read_mode_direct_walkA;first [exact saved|exact howcell|exact sizecell|lia].
    + intros mid ->. eapply evtF_mono.
      * eapply Walk.gz_read_direct_decomp_walkA;first [exact saved|exact cap|exact ptr|lia].
      * intros last (b1 & b2 & after & -> & count & output & region & preserved).
        destruct preserved as (slots & valid & stack & mono). exists m,after;split;[exact contents|]. exists j0,j8,j56.
        split;[exact (proj1 (proj2 saved))|]. split;[exact slots|].
        split;[eapply munch_weaken;[|exact region];intros a away;unfold GzipFetchGzipDispatchA.writes,outside in *;cbn in *;tauto|].
        do 4 (split;[assumption|]). exists t0,t1,t2,b1,b2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr;reflexivity.
Qed.
