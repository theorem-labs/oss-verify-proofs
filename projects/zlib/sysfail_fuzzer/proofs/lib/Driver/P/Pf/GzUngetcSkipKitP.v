(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzCallP GzDpostSeqP GzReadP GzLoopAccP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP GzUngetcErrP.
Import ListNotations.
Open Scope Z_scope.

Module GC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallP.
Module GK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzWalkKitP.
Module TS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section UngetcSkipKit.
  Context {rc : runConstT}.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables GZFETCH_DEPTH_S GZERROR_STACK_S : Z.

  Hypothesis GZ_PRELRO_RPRES : GC.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_RPRES_CLIENT : GC.GZ_RPRES_CLIENT DPSImg.psegsS rpresS rclientS.
  Hypothesis GZ_TLS_CLIENT : GC.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS.
  Hypothesis GZ_RHEAP_TLS0 : GC.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RCLIENT_ABOVE : GC.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_RHEAP_BELOW : @GC.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_SCHED_BELOW : @GC.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_TSYS_BELOW : @GC.GZ_TSYS_BELOW rc SYS_B RATPS.

  #[local] Abbreviation Lof d LBL := (bmapS (DState.d_blocks d) LBL).
  #[local] Abbreviation cpre := (@GC.gz_call_pre rc DPSImg.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GC.gz_call_post DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
                                    rauxv_okS).

   
  Lemma skip_call_pre : forall (D2 TICKS2 : Z) (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL : list block)
      (ra ra2 sp tp : word) (fc0 : bv 32) (lo B p : Z) (g0 : gzst) (st : PState) (d : DS) (m : mem)
      (LBL1 : list block) (fc : bv 32) (g : gzst),
    cpre (Z.max GZFETCH_DEPTH_S GZERROR_STACK_S) (6 + GzReadPW2.GZFETCH_TICKS_W) m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
    GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m0 (Lof d0 LBL) p g0 ->
    GzStateP.gz_in_heap (Lof d0 LBL) g0 (LB ++ LBL) ->
    GzLoopAccP.acc DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS sp tp LB LBL lo B p
      (fun _ => False) m0 d0 g0 st d m LBL1 fc g ->
    D2 <= Z.max GZFETCH_DEPTH_S GZERROR_STACK_S -> bv_unsigned ra2 mod 2 = 0 -> DState.d_alloc_n d + TICKS2 < 2 ^ 31 ->
    cpre D2 TICKS2 m st d LB LBL1 ra2 sp tp fc lo B.
  Proof using GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT GZ_RHEAP_TLS0.
    intros D2 TICKS2 m0 st0 d0 LB LBL ra ra2 sp tp fc0 lo B p g0 st d m LBL1 fc g PRE REP0 HEAP0 ACC HD RA2 TK.
    destruct ACC as (CP & _ & _ & _ & _ & S1 & C1 & A1).
    pose proof PRE as ((HR & _) & (HTP & _)).
    assert (XB : forall a, (GzStateP.gzfp (Lof d0 LBL) p g0 a \/ False) -> GC.gz_in_blks (LB ++ LBL) a).
    { intros a [HF|[]]. exact (GzUngetcErrP.ue_fp_in_blks gz_defrep gz_infrep m0 _ p g0 (LB ++ LBL) a REP0 HEAP0 HF). }
    eapply (GzDpostSeqP.gz_call_pre_next DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
              prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT); [exact PRE| exact CP| exact XB| | exact HD|
      exact RA2| exact S1| exact C1| exact A1| exact TK].
    intros i Hi HX.
    eapply GK.gzk_tls_ok with (GZ_RHEAP_TLS0 := GZ_RHEAP_TLS0); [exact HR| exact HTP| exact XB| exact Hi| exact HX].
  Qed.

   
  Lemma frame_kept : forall (D2 TICKS2 : Z) (m : mem) (st : PState) (d : DS) (LB LBL1 : list block) (ra2 sp tp : word)
      (fc : bv 32) (lo B q : Z) (X : Z -> Prop) (st2 : PState) (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32)
      (sv2 sv1 sv0 ra0 : word),
    cpre D2 TICKS2 m st d LB LBL1 ra2 sp tp fc lo B -> bv_unsigned sp = q - 32 -> 0 <= D2 ->
    cpost sp tp LB LBL1 X lo m st2 d2 m2 LBL2 fc2 B -> (forall a, X a -> GC.gz_in_blks (LB ++ LBL1) a) ->
    rw_cells DPSImg.psegsS m (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] ->
    rw_cells DPSImg.psegsS m2 (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0].
  Proof using GZ_RCLIENT_ABOVE GZ_RPRES_CLIENT GZ_RHEAP_BELOW GZ_SCHED_BELOW GZ_TSYS_BELOW.
    intros D2 TICKS2 m st d LB LBL1 ra2 sp tp fc lo B q X st2 d2 m2 LBL2 fc2 sv2 sv1 sv0 ra0 PRE USP D0 CP XB FR.
    pose proof PRE as ((HR & _ & _ & _ & _ & (_ & _ & LOD & _) & _ & _ & HATOP & _) & (HTP & _)).
    eapply GK.gzk_keep_frame with (GZ_RCLIENT_ABOVE := GZ_RCLIENT_ABOVE) (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT);
      [exact CP| exact USP| | exact FR].
    intros a Ha. replace (Z.of_nat (cells_size [C8 sv2; C8 sv1; C8 sv0; C8 ra0])) with 32 in Ha by reflexivity.
    split.
    - intros HX. destruct (XB a HX) as (k & Ik & Hk).
      destruct (GZ_RHEAP_BELOW st _ m k HR Ik) as (_ & _ & HB). lia.
    - intros [H|[H|H]].
      + assert (HT : a < ATOP) by (apply GZ_TSYS_BELOW; left; exact H). lia.
      + subst tp. assert (HT : a < ATOP) by (apply GZ_TSYS_BELOW; right; exact H). lia.
      + pose proof (GZ_SCHED_BELOW _ H). lia.
  Qed.
End UngetcSkipKit.
