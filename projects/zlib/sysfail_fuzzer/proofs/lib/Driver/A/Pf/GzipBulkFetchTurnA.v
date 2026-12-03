(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Frame Mem Cells Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipBulkFetchNextA GzipBulkFetchEnterA GzipBulkFetchReturnA.
Import ListNotations. Local Open Scope Z_scope.
Module Loop:=GzipBulkReadLoopA. Module Next:=GzipBulkFetchNextA. Module Enter:=GzipBulkFetchEnterA.
Module Dst:=GzipBulkReadDestinationA. Module F:=GzipAvailFrameA.
Module Body:=GzipReadFrameA. Module Call:=GzipBulkFetchCallA. Module Ret:=GzipBulkFetchReturnA.
Local Notation wz:=(Z_to_bv 64). Local Notation len xs:=(Z.of_nat (length xs)).
Local Notation hand:=(GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Theorem run {rc:runConstT} resv D child f L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st0 fc0 :
  4368<=D -> GzipFetchIndexedA.specification resv child -> GzipFetchLayoutA.required L fk ->
  0<child<=D-Call.frame_size -> child mod 8=0 -> (GzReadM.GZ_RD_FUEL<=f)%nat ->
  0<n<=32768 -> Dst.placed entry fk B base n ->
  F.pre resv D GzReadPW2.GZREAD_TICKS_W L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo B -> hand entry d0 lib0 p g0 ->
  Loop.turn resv D f L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (Loop.exit D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) GzReadLoopInvP.C_FETCH.
Proof.
  intros depth native layout fits align enough size placed original owned fuel ih R m st d lib fc g acc ms remaining measure [head resources] ticks branch.
  set (left:=n-len acc) in *. set (dest:=base+len acc) in *.
  pose proof resources as (parent & pin & held & _ & _ & mode & _).
  destruct (Dst.geometry resv D _ L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo B p g0 base n placed size depth original owned)
    as (_ & _ & below & disjoint).
  apply A_zallocA.implMDA_prefix. eapply evtF_cut.
  - exact (Enter.run R m lo p dest (len acc) left ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc g _ ms
      (proj1 (proj1 held)) (proj1 ((proj1 (proj2 (proj1 held))) mode)) remaining branch head).
  - intros called (j0 & j8 & j56 & r4 & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & -> &
      (block0 & frame & apart0 & fp0)).
    apply evtF_done.
    eapply (GzipBulkFetchRoundA.run resv D child GzReadPW2.GZREAD_TICKS_W f L orig entry st0 d0 lb lib0 fk ra sp gp tp fc0 lo B p base n g0
        R m st d lib fc g acc fuel);first [eassumption|exact (proj2 owned)|exact (proj2 size)|apply Next.destination in placed;exact placed|reflexivity|idtac].
    intros code h dx sx Rx mx libx fcx restored cost smaller codes frame1 blk fp lower u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 fx.
    pose proof restored as (_ & _ & held1 & _ & _ & mode1 & _).
    destruct (GzipBulkReadFieldsA.dispatch mx _ p h (proj1 (proj1 held1)) (proj1 ((proj1 (proj2 (proj1 held1))) mode1)))
      as (have & _ & _ & _ & _ & count & _).
    pose proof frame1 as (_ & _ & _ & geo & cover).
    assert (outside:p+248<=bv_unsigned sp-272 \/ bv_unsigned sp<=p) by (left;pose proof (proj1 geo);lia).
    apply A_zallocA.implMDA_prefix. eapply evtF_cut.
    + eapply (Ret.returned p left (gz_have h) code (wz dest) r4 (wz (len acc)) Call.resume gp tp u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 fx fcx mx Rx (bv_unsigned sp));
        first [lia|exact codes|intros _;exact (conj blk (conj fp (conj have count)))|exact cover].
    + intros after (a0 & ->). apply evtF_done.
      eapply (Next.run resv D f L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          st0 fc0 fuel acc code h dx sx Rx mx libx fcx);try eassumption.
      destruct ((code=? -1) && (gz_have h=?0))%bool.
      * unfold GzipBulkReadShortA.at_tail. exists j0,j8,j56,(wz left),(wz dest),r4,(wz left),(wz 0),Call.resume,u0,u1,u2,a0,(wz (-1)),y2,y3,y4,y5,y6,y7,u3,u4,u5,u6,fx.
        exact (conj eq_refl (conj blk (conj frame1 (conj outside fp)))).
      * unfold GzipBulkReadHeadA.at_head. exists j0,j8,j56,(wz left),r4,(wz 0),Call.resume,u0,u1,u2,a0,(wz (-1)),y2,y3,y4,y5,y6,y7,u3,u4,u5,u6,fx.
        exact (conj eq_refl (conj blk (conj frame1 (conj outside fp)))).
Qed.
