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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzReadSA GzReadSAW2 GzWriteSA GzRepsCA ZliftSKitA ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipBulkReadLoopA GzipBulkReadDestinationA GzipGetcCallerA.
Import ListNotations. Local Open Scope Z_scope.
Module Loop:=GzipBulkReadLoopA. Module Dst:=GzipBulkReadDestinationA.
Local Notation len xs:=(Z.of_nat (length xs)). Local Notation img:=psegsAS.
Local Notation hand:=(GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pre:=GzipGetcCallerA.pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBulkEofModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipBulkEofReportA GzipBulkEofFrameA GzipBulkReadShortA
 GzipGetcReadEofA GzipReadBufferLoopEndA GzipReadFrameA.
Module Report:=GzipBulkEofReportA. Module Short:=GzipBulkReadShortA. Module Frame:=GzipReadFrameA.
Module End:=GzipBulkEofModel. Module Call:=GzipGetcReadEofA.
Local Notation wz:=(Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadEofA.
Module Walk:=GzipReadEofA.
Theorem run {rc:runConstT} resv D f L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st0 fc0 :
  4368<=D -> GzStackDepthsSA.GZERROR_STACK_SA+GzipBulkFetchCallA.frame_size<=D -> 0<n<=32768 -> Dst.placed entry fk B base n ->
  pre resv D GzReadPW2.GZREAD_TICKS_W L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo B -> hand entry d0 lib0 p g0 ->
  Loop.turn resv D f L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (Loop.exit D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) GzReadLoopInvP.C_EOF.
Proof.
  intros depth deep width placed0 original held0 fuel ih R m st d lib fc g acc ms active progress [head contents] ticks [empty [eof no_input]].
  set (got:=len acc) in *. set (left:=n-got) in *. set (dst:=base+got). set (T:=Loop.budget d0 d).
  pose proof contents as (parent & pin & held & _ & _ & mode & _). fold T in parent.

  destruct (GzipReadBufferLoopEndA.fields m _ p g (proj1 (proj1 held)) mode) as (have & eof_cell & past & how & error & avail & end32 & how32 & err32).
  rewrite empty in have. rewrite no_input in avail.
  destruct head as (j0 & j8 & j56 & r2 & r4 & r9 & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & -> & spill).
  fold dst left.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
  eapply evtF_cut.
  - eapply Walk.gz_read_loop_nohave_end_walkA;[exact spill|exact have|exact eof_cell|exact avail|lia|exact end32|exact eof].
  - intros after ->. destruct (End.report g) eqn:reports.
    + pose proof reports as required. apply Bool.andb_true_iff in required as [gzip okay].
      apply Z.eqb_eq in gzip,okay. change (gz_how g=2) in gzip. rewrite gzip in how;rewrite okay in error.
      eapply evtF_cut;[eapply Walk.gz_read_end_err_walkA;[exact spill|exact how|exact error]|].
      intros callee ->. apply evtF_done.
      set (saved:=Frame.grd_spill2A j0 j8 j56 p++Frame.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
      eapply (Report.run resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp tp f fuel st0 fc0 R m st d lib fc g acc gp
        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 saved t0 t1 t2 (wz p) (wz 4294967295) a3 a4 a5 a6 a7
        (wz left) (wz dst) r4 (wz left) (wz (shadow_of p)) (wz (p+16)) (wz got) (wz 0) (wz SHB) (wz (p+28)) t3 t4 t5 t6 fr);
        first [assumption|exact (proj1 (proj1 (proj2 spill)))|reflexivity|lia|idtac].
      intros sx dx Rx mx libx fcx h parent1 held1 saved1 v0 v1 v2 b0 b1 b2 b3 b4 b5 b6 b7 v3 v4 v5 v6 fx.
      destruct (GzipBulkEofFrameA.facts resv D (T-1) L Rx mx sx dx lb libx fk ra sp tp fcx lo B p h saved depth parent1 held1 saved1)
        as (mid & block & fp & below).
      exists j0,j8,j56,(wz left),(wz dst),r4,(wz left),(wz 0),Call.link,v0,v1,v2,b0,b1,b2,b3,b4,b5,b6,b7,v3,v4,v5,v6,fx.
      exact (conj eq_refl (conj block (conj mid (conj (or_introl below) fp)))).
    + apply evtF_done. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _ (acc,g) d st).
      * unfold Loop.model;rewrite End.turn by assumption;now rewrite reports.
      * eapply evtF_cut.
        -- destruct (Z.eq_dec (gz_how g) 2) as [gzip|other].
           ++ assert (bad:gz_err g<>0) by (intros zero;unfold End.report,GZIP in reports;rewrite gzip,zero in reports;discriminate).
              rewrite gzip in how. eapply Walk.gz_read_end_plain_err_walkA;[exact spill|exact how|exact error|exact err32|exact bad].
           ++ eapply Walk.gz_read_end_plain_how_walkA;[exact spill|exact how|exact how32|exact other].
        -- intros tail (b0 & b1 & b2 & ->).
           eapply (Short.run resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               st0 fc0 R m st d lib fc g acc);first [assumption|lia|idtac].
           exists j0,j8,j56,(wz left),(wz dst),r4,(wz left),(wz 0),link,t0,t1,t2,b0,b1,b2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr.
           exact (conj eq_refl spill).
Qed.
