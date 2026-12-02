(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzReadSAU GzReadSAUW2 GzWriteSAU GzRepsCAU ZliftSKitA ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadLoopAU GzipBulkReadDestinationAU GzipGetcCallerAU.
Import ListNotations. Local Open Scope Z_scope.
Module Loop:=GzipBulkReadLoopAU. Module Dst:=GzipBulkReadDestinationAU.
Local Notation len xs:=(Z.of_nat (length xs)). Local Notation img:=psegsAUS.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pre:=GzipGetcCallerAU.pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBulkEofModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkEofReportAU GzipBulkEofFrameAU GzipBulkReadShortAU
 GzipGetcReadEofAU GzipReadBufferLoopEndAU GzipReadFrameAU.
Module Report:=GzipBulkEofReportAU. Module Short:=GzipBulkReadShortAU. Module Frame:=GzipReadFrameAU.
Module End:=GzipBulkEofModel. Module Call:=GzipGetcReadEofAU.
Local Notation wz:=(Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadSelectAU GzipBulkReadDispatchAU GzipBulkReadSpillAU GzipReadLoopHeadAU GzipReadHaveStartAU GzipBulkReadFrameAU.
Module Select:=GzipBulkReadSelectAU. Module Walk:=GzipReadLoopHeadAU. Module Reg:=GzipBulkReadFrameAU. Module Start:=GzipReadHaveStartAU.
Theorem run {rc:runConstT} resv D f L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st0 fc0 :
  4368<=D -> GzStackDepthsSA.GZERROR_STACK_SA+GzipBulkFetchCallAU.frame_size<=D -> 0<n<=32768 -> Dst.placed entry fk B base n ->
  pre resv D GzReadPW2.GZREAD_TICKS_W L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo B -> hand entry d0 lib0 p g0 ->
  Loop.turn resv D f L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (Loop.exit D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) GzReadLoopInvP.C_EOF.
Proof.
  intros depth deep width placed0 original held0 fuel ih R m st d lib fc g acc ms active progress [head contents] ticks [empty [eof no_input]].
  set (got:=len acc) in *. set (left:=n-got) in *. set (dst:=base+got). set (T:=Loop.budget d0 d).
  pose proof contents as (parent & pin & held & _ & _ & mode & _). fold T in parent.

  set (q:=bv_unsigned sp-240). set (regs:=Frame.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
  pose proof contents as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & previous & _).
  pose proof (Dst.transport resv D GzReadPW2.GZREAD_TICKS_W L orig R entry m st0 st d0 d lb lib0 lib fk ra sp tp fc0 fc lo B p g0 base n
     placed0 ltac:(lia) original held0 previous) as placed.
  destruct (Dst.geometry resv D T L R m st d lb lib fk ra sp tp fc lo B p g base n placed width depth parent held)
    as (nonnull & _ & floor & _).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
  eapply evtF_cut.
  - exact (Select.run resv D T L R m st d lb lib fk ra sp gp tp lo B p g dst got left s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms depth active parent pin held mode head).
  - intros last (mf & pad & link & t0 & t1 & t2 & b1 & b2 & b3 & a4 & a5 & a6 & a7 & temp & t3 & t4 & t5 & t6 & fr & -> & _ & _ & spill &
      post & pre1 & pin1 & held1 & change1 & wm1).
    assert (off:Select.target g left=996).
    { unfold Select.target,GzipBulkReadDispatchAU.target;rewrite empty,Z.eqb_refl,(proj2 (Z.eqb_neq _ _) eof),no_input,Z.eqb_refl;reflexivity. }
    rewrite off.
    pose proof (GzipBulkReadSpillAU.keep resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp tp R m mf st d lib fc g acc
       ltac:(unfold left,got in *;lia) ltac:(lia) contents (post _) pre1 pin1 held1 change1 wm1) as current.
    set (saved:=Start.saved p pad (wz left) regs). fold saved in spill.
    pose proof (proj1 spill) as slots. fold q in slots.
    destruct (GzipBulkEofFrameAU.facts resv D T L R mf st d lb lib fk ra sp tp fc lo B p g saved depth pre1 held1 slots)
       as ((_ & stk & inv & geo & cover) & blk & fp & below).
    destruct (GzipReadBufferLoopEndAU.fields mf _ p g (proj1 (proj1 held1)) mode) as (_ & _ & _ & how & error & _ & _ & hw32 & er32).
    assert (local:Reg.locals q p mf) by (unfold Reg.locals;replace q with (q+0) at 1 by lia;exact (GzqRepCellsP.rw_cells_slice img mf q _ 0 16 slots)).
    assert (range:0<=gz_how g<=2).
    { destruct (proj1 (proj2 (proj1 ((proj1 (proj2 (proj1 held1))) mode)))) as [->|[->| ->]];unfold LOOK,COPY,GZIP;lia. }
    eapply evtF_cut.
    + exact (Walk.exhausted p got left (gz_how g) (gz_err g) (bv_unsigned sp) lo R mf link gp tp t0 t1 t2 (wz left) b1 b2 b3 a4 a5 a6 a7
        temp (wz dst) t3 t4 t5 t6 fr fc range er32 blk fp local geo cover how error).
    + intros selected branch. change (Walk.report (gz_how g) (gz_err g)) with (End.report g) in branch.
      destruct (End.report g) eqn:reports.
      * subst selected. apply evtF_done.
        eapply (Report.run resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp tp f fuel st0 fc0 R mf st d lib fc g acc gp
         s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 saved t0 t1 t2 (wz p) (wz got) b3 a4 a5 a6 a7
         (wz (shadow_of p)) (wz left) (wz (p+120)) (wz (p+72)) (wz (p+8)) (wz SHB) (wz 4294967295) (wz (p+16)) temp (wz dst) t3 t4 t5 t6 fr);
          first [assumption|reflexivity|lia|idtac].
        intros sx dx Rx mx libx fcx h parent2 held2 slots2 v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 fx.
        destruct (GzipBulkEofFrameAU.facts resv D (T-1) L Rx mx sx dx lb libx fk ra sp tp fcx lo B p h saved depth parent2 held2 slots2)
          as (mid & block2 & fp2 & _).
        exists pad,(wz left),temp,(wz dst),left,Call.link,v0,v1,v2,c0,c1,c2,c3,c4,c5,c6,c7,v3,v4,v5,v6,fx.
        exact (conj eq_refl (conj mid (conj block2 fp2))).
      * destruct branch as (v0 & v1 & ->). apply evtF_done.
        apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _ (acc,g) d st).
        -- unfold Loop.model;rewrite End.turn by assumption;now rewrite reports.
        -- eapply (Short.run resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               st0 fc0 R mf st d lib fc g acc);first [assumption|lia|idtac].
           exists pad,(wz left),temp,(wz dst),left,link,t0,t1,t2,v0,v1,b2,b3,a4,a5,a6,a7,t3,t4,t5,t6,fr.
           exact (conj eq_refl (conj spill (conj blk fp))).
Qed.
