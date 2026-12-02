(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Frame Mem Cells Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkFetchNextAU GzipBulkReadSelectAU GzipBulkReadSpillAU GzipBulkFetchReturnAU.
Import ListNotations. Local Open Scope Z_scope.
Module Loop:=GzipBulkReadLoopAU. Module Next:=GzipBulkFetchNextAU. Module Select:=GzipBulkReadSelectAU.
Module Dst:=GzipBulkReadDestinationAU. Module F:=GzipAvailFrameAU. Module Reg:=GzipBulkReadFrameAU.
Module Body:=GzipReadFrameAU. Module Call:=GzipBulkFetchCallAU. Module Ret:=GzipBulkFetchReturnAU.
Local Notation wz:=(Z_to_bv 64). Local Notation len xs:=(Z.of_nat (length xs)).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Theorem run {rc:runConstT} resv D child f L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st0 fc0 :
  4368<=D -> GzipFetchIndexedAU.specification resv child -> GzipFetchLayoutAU.required L fk ->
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
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. eapply evtF_cut.
  - exact (Select.run resv D _ L R m st d lb lib fk ra sp gp tp lo B p g dest (len acc) left s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms depth remaining parent pin held mode head).
  - intros selected (mf & pad & link & t0 & t1 & t2 & b1 & b2 & b3 & a4 & a5 & a6 & a7 & temp & t3 & t4 & t5 & t6 & fr &
      -> & _ & _ & frame & posts & pre1 & pin1 & hand1 & changed & mono).
    rewrite (proj1 (Select.choices g left remaining) branch).
    pose proof (GzipBulkReadSpillAU.keep resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp tp R m mf st d lib fc g acc
      ltac:(unfold left in *;lia) ltac:(lia) resources (posts _) pre1 pin1 hand1 changed mono) as contents.
    eapply evtF_cut.
    + eapply Ret.enter. exact (proj1 (proj2 (proj2 (proj2 (proj2 frame))))).
    + intros at_call ->. apply evtF_done.
      eapply (GzipBulkFetchRoundAU.run resv D child GzReadPW2.GZREAD_TICKS_W f L orig entry st0 d0 lb lib0 fk ra sp gp tp fc0 lo B p base n g0
        R mf st d lib fc g acc fuel);first [eassumption|exact (proj2 owned)|exact (proj2 size)|apply Next.destination in placed;exact placed|reflexivity|idtac].
      intros code h dx sx Rx mx libx fcx restored cost smaller codes frame1 blk fp lower u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 fx.
      pose proof restored as (_ & _ & held1 & _ & _ & mode1 & _).
      destruct (GzipBulkReadFieldsAU.dispatch mx _ p h (proj1 (proj1 held1)) (proj1 ((proj1 (proj2 (proj1 held1))) mode1)))
        as (have & _ & _ & _ & _ & count & _).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. eapply evtF_cut.
      * eapply (Ret.returned Rx mx p (len acc) left _ _ gp tp u0 u1 u2 code (gz_have h));
          first [exact (proj1 (proj2 (proj2 (proj2 (proj2 frame1)))))|exact codes|intros _;exact (conj blk (conj fp (conj have count)))].
      * intros after (a0 & a1 & ->). apply evtF_done.
        eapply (Next.run resv D f L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          st0 fc0 fuel acc code h dx sx Rx mx libx fcx);try eassumption.
        unfold Ret.next. destruct ((code=? -1) && (gz_have h=?0))%bool.
        -- unfold GzipBulkReadShortAU.at_tail. exists pad,(wz left),temp,(wz dest),left,Call.resume,u0,u1,u2,a0,a1,y2,y3,y4,y5,y6,y7,u3,u4,u5,u6,fx.
           exact (conj eq_refl (conj frame1 (conj blk fp))).
        -- unfold GzipBulkReadHeadAU.at_head. exists pad,(wz left),Call.resume,u0,u1,u2,a0,a1,y2,y3,y4,y5,y6,y7,temp,u3,u4,u5,u6,fx.
           exact (conj eq_refl (conj frame1 (conj blk (conj fp lower)))).
Qed.
