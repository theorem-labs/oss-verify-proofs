(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Frame Mem Cells Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadLoopAU GzipFetchGzipRepresentationAU GzipFetchGzipDispatchAU GzipReadFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadSelectAU GzipBulkReadSpillAU GzipReadHaveStartAU GzipBulkEofFrameAU GzipBulkDecompEntryAU GzipBulkReadFrameAU.
Module Select:=GzipBulkReadSelectAU. Module Entry:=GzipBulkDecompEntryAU. Module Reg:=GzipBulkReadFrameAU. Module Start:=GzipReadHaveStartAU.
Import ListNotations. Local Open Scope Z_scope.
Module Fr:=GzipReadFrameAU. Module Loop:=GzipBulkReadLoopAU. Module Fields:=GzipFetchGzipRepresentationAU. Module Cases:=GzReadLoopInvP.
Local Notation wz:=(Z_to_bv 64). Local Notation img:=psegsAUS. Local Notation len xs:=(Z.of_nat (length xs)).
Theorem run {rc:runConstT} resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  R m st d lib fc g acc ms :
  let top:=bv_unsigned sp in let q:=top-240 in let got:=len acc in let left:=n-got in let dst:=base+got in
  let regs:=Fr.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  4368<=D -> 0<n<=32768 -> 0<left<=32768 -> base+n<=q -> Loop.ready resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 R m st d lib fc g acc ms ->
  Cases.C_GZIPD left g ->
  evtF img R (fun last=>exists before after,Loop.contents resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp tp R before st d lib fc g acc /\
    exists pad,let saved:=Start.saved p pad (wz left) regs in Fr.grd_midA before R top lo saved /\ rw_cells img after q saved /\
    munch (GzipFetchGzipDispatchAU.writes p) before after /\ wmono img before after /\ mem_inv img after /\
    rw_cells img after (p+160) [C8 (wz dst)] /\ rw_cells img after (p+168) [C4 (wz left)] /\
    exists temp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,last=MS (Reg.registers Entry.link (wz q) gp tp t0 t1 t2 p got left (wz p) a1 a2 a3 a4 a5 a6 a7 temp (wz dst) t3 t4 t5 t6)
       fr (wz AddrAUS.f_gz_decomp) fc None after (seg_rom img)) ms.
Proof.
  intros top q got left dst regs depth total width room [head contents] branch.
  pose proof contents as (parent & pin & held & _ & _ & mode & _).
  eapply evtF_cut.
  - exact (Select.run resv D _ L R m st d lb lib fk ra sp gp tp lo B p g dst got left s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms depth width parent pin held mode head).
  - intros middle (before & pad & rr & t0 & t1 & t2 & b1 & b2 & b3 & a4 & a5 & a6 & a7 & temp & t3 & t4 & t5 & t6 & fr & -> & _ & _ & mid & post & pre1 & pin1 & held1 & changed & wm).
    rewrite (proj2 (proj2 (Select.choices g left width)) branch). fold q.
    pose proof (GzipBulkReadSpillAU.keep resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp tp R m before st d lib fc g acc
      ltac:(unfold left,got in *;lia) room contents (post _) pre1 pin1 held1 changed wm) as current.
    pose proof (proj1 (proj1 held1)) as physical. pose proof (proj1 ((proj1 (proj2 (proj1 held1))) mode)) as read.
    assert (how:gz_how g=GZIP) by (destruct branch as (_ & _ & a & _ & b);destruct (proj1 (proj2 read)) as [x|[x|x]];unfold LOOK,COPY,GZIP in *;lia).
    destruct (Fields.fields before _ p g physical read how) as (bo & oo & key & oldptr & oldcap & _ & _ & _ & _ & _ & _ & ptr & cap).
    pose proof (proj1 mid) as slots. fold q in slots.
    destruct (GzipBulkEofFrameAU.facts resv D _ L R before st d lb lib fk ra sp tp fc lo B p g _ depth pre1 held1 slots) as (_ & blk & fp & strip).
    destruct (GzipReadBufferLoopFrameAU.bounds resv D _ L R before st d lb lib fk ra sp tp fc lo B p g depth pre1 held1) as (_ & upper & floor & _).
    pose proof mid as (_ & _ & valid & geo & cover).
    assert (locals:Reg.locals q p before) by (unfold Reg.locals;replace q with (q+0) at 1 by lia;exact (GzqRepCellsP.rw_cells_slice img before q _ 0 16 slots)).
    eapply evtF_mono.
    + eapply Entry.start;first [exact width|exact locals|exact blk|exact fp|exact ptr|exact cap|exact geo|exact cover|exact valid|lia].
    + intros last (after & c1 & c2 & -> & output & count & changes & mono & good).
      exists before,after;split;[exact current|]. exists pad. split;[exact mid|].
      split;[eapply rw_cells_transport;[exact slots|exact changes|exact mono|];unfold Entry.writes,disjoint_from;cbn [fst snd];change (p+248<=top-240) in strip;unfold q;intuition lia|].
      split;[eapply munch_weaken;[|exact changes];intros a away;unfold GzipFetchGzipDispatchAU.writes,Entry.writes,outside in *;cbn in *;tauto|].
      do 4 (split;[assumption|]). exists temp,t0,t1,t2,c1,c2,b3,a4,a5,a6,a7,t3,t4,t5,t6,fr;reflexivity.
Qed.
