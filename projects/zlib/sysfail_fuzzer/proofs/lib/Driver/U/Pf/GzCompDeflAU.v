(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem RunConst FP Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzStateS GzWrite_m GzErrorS GzRunFacts
  GzWriteRun StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunCPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS GzOpenS TrampSysStmt TrampSysStmtS
  StrErrorStmt GzCallP GzStateP GzDpostSeqP ZliftSKitP GzDeflCallS GzBmapLawsP GzStrKeptRoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS StrErrorStmtSU GzOpenSU ArmStmtSU GzRheapGapU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Gz_compWalkSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GZ_ERRNO_NONNULL_lawSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import GzCompModelU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzCompDirU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzDeflCallSU LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRclientNotLblS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinvDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz GzHeader Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
Import ListNotations.
Open Scope Z_scope.

Module GW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteS.
Module GO := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzOpenS.
Module GOU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzOpenSU.
Module TS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.
Module SEU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.StrErrorStmtSU.
Module GC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallP.
Module GSP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.
Module GS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.
Module WM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWrite_m.
Module ZH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.
Module ZK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ZliftSKitP.
Module WR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.
Module KIT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzWalkKitP.
Module CU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Gz_compWalkSU.
Module CD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.GzCompDirU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
Module FR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.
Module LM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
Module DRA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.
Module SCP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SysCellsP.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).

Section GzCompDeflAU.
  Context {rc : runConstT}.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
   
  Variable D T : Z.
  Hypothesis HD_WRITE : 176 <= D.
  Hypothesis HT_ERR : GO.GZERROR_TICKS <= T.

  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).

  Hypothesis GZ_RHEAP_BELOW : @GC.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis FDH : GSP.GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GSP.GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
  Hypothesis GZ_RHEAP_FRAME : @GC.GZ_RHEAP_FRAME rc psegsUS RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GC.GZ_RAUXV_FRAME rc psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GC.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GC.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_RPRES_STK : @GC.GZ_RPRES_STK rc psegsUS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis BMAP_IN : GC.BMAP_IN bmapS.
  Hypothesis GZ_PRELRO_FRAME : @GC.GZ_PRELRO_FRAME rc psegsUS prelro0S.
  Hypothesis TLSB0 : @GC.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_CLIENT : GC.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GC.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_PRELRO_RPRES : GC.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GC.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS.
  Hypothesis GZ_RPRES_BLK : GC.GZ_RPRES_BLK psegsUS rpresS.
  Hypothesis GZ_HEAP_APART_XSYS : GC.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS.
  Hypothesis GZ_RHEAP_DISJ : @GC.GZ_RHEAP_DISJ RHEAP.
  Hypothesis GZ_RHEAP_TLS0 : GC.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RHEAP_TSYS : GC.GZ_RHEAP_TSYS psegsUS SYS_B RHEAP RATPS.
  Hypothesis GZ_RAUXV_TSYS : GC.GZ_RAUXV_TSYS psegsUS SYS_B RHEAP rauxv_okS RATPS.
  Hypothesis GZ_RPRES_X : @GC.GZ_RPRES_X rc psegsUS rpresS.
  Hypothesis GZ_SCHED_APART_TSYS : GC.GZ_SCHED_APART_TSYS SYS_B sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE : GC.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW : @GC.GZ_TSYS_BELOW rc SYS_B RATPS.
  Hypothesis GZ_RHEAP_POS : GC.GZ_RHEAP_POS RHEAP.
   
  Hypothesis GZ_RHEAP_ALIGN : forall (st : PState) (LB : list block) (m : mem) (k : block),
    RHEAP st LB m -> In k LB -> blk_addr k mod 16 = 0.
  Hypothesis H_WRITE : TS.tramp_sys_write_stmt psegsUS SYS_B AddrUS.f_tramp_sys_write.
  Hypothesis H_STRERR : SEU.strerrorSU_stmt.

  #[local] Abbreviation cpre := (@GC.gz_call_pre rc psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GC.gz_call_post psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).

   
  Variable str_out : Z -> Z -> Prop.
  Variable GZERROR_STACK_S : Z.
  Hypothesis GZERR_DEPTH : 0 <= GZERROR_STACK_S /\ GZERROR_STACK_S + 96 <= D.
  Hypothesis GZ_STR_OUT_RO : forall a n, 0 <= n ->
    (forall x, a <= x < a + n -> LM.ro_addr psegsUS (Z_to_bv 64 x) = true) -> str_out a n.
  Hypothesis GZ_RHEAP_NOT_RO : forall (st : PState) (LB : list block) (m : mem) (a : Z),
    RHEAP st LB m -> GC.gz_in_blks LB a -> LM.ro_addr psegsUS (Z_to_bv 64 a) = false.
  Hypothesis GZ_BMAP_KEEP : GC.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis GZ_BMAP_LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis GZ_RHEAP_NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
   
  Hypothesis H_ERR : @GOU.gz_error_spec_sU_stmtD rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
    str_out RATPS prelro0S rclientS AddrUS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.
   
  Hypothesis GZ_RHEAP_GAP : GzRheapGapU.GZ_RHEAP_GAP RHEAP.
   
  Hypothesis GZ_ERRNO_NONNULL : GZ_ERRNO_NONNULL_lawSU.GZ_ERRNO_NONNULL RATPS.
  Hypothesis GZ_ERRNO_ALIGN : (bv_unsigned (Z_to_bv 64 RATPS) + -164) mod 4 = 0.
   
  Hypothesis GZ_RHEAP_IMG : forall (st : PState) (LB : list block) (m : mem) (k : block), RHEAP st LB m -> In k LB ->
    blk_addr k + blk_size k <= AddrUS.img_lo \/ AddrUS.img_hi <= blk_addr k.
   
  Hypothesis GZ_PRELRO_IS : forall m : mem,
    prelro0S m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ArmStmtSU.prelro_cells0 m.

   
  Let comp_listed_apart := @CD.comp_listed_apart SYS_B RHEAP sched_fp RATPS GZ_HEAP_APART_XSYS.
  Let comp_notx_apart := @CD.comp_notx_apart SYS_B sched_fp.
  Let comp_wnext_store := @CD.comp_wnext_store rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
    D T HD_WRITE GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_WEAKEN GZ_RPRES_TRANS GZ_HEAP_APART_XSYS
    GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW.
  Let comp_hstore := @CD.comp_hstore rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
    D T HD_WRITE GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS
    GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW.

  

  Lemma comp_wstep_callU :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p XN NO fd : Z) (ag : word) (bs : list Z)
           (frame : list cell) (mk : mem) (dk : DS) (F : bvmap 5 word)
           (x1 x5 x6 x7 x9 x10 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
      cpre D T m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m0 st0 dk mk LBL fc0 B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      DState.d_sched32 dk = DState.d_sched32 d0 -> DState.d_cfg dk = DState.d_cfg d0 ->
      DState.d_alloc_n dk = DState.d_alloc_n d0 ->
      0 < p -> p + 248 <= ATOP -> 0 < XN -> XN < NO -> NO <= ATOP -> -2^31 <= fd < 2^31 ->
      (forall a, XN <= a < NO -> ~ GC.gz_xsys SYS_B sched_fp tp a) ->
      (NO <= lo \/ bv_unsigned sp <= XN) -> (NO <= p \/ p + 248 <= XN) ->
      length bs = Z.to_nat (NO - XN) -> Forall (fun b => 0 <= b < 256) bs ->
      rw_cells psegsUS mk (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk psegsUS mk lo (bv_unsigned sp + -96) ->
      rw_cells psegsUS mk (p + 8) [C8 (wz XN)] -> rw_cells psegsUS mk (p + 160) [C8 (wz NO)] ->
      rw_cells psegsUS mk (p + 28) [C4 (wz fd)] -> rw_cells psegsUS mk (p + 76) [C4 ag] ->
      bytes_at psegsUS mk XN (map (Z_to_bv 8) bs) ->
      (forall (r e' : Z) (s' : SysState.sysS) (m2 : mem) (t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 : word),
         SysState.sys_write (DslZlibS.zt_sys (DState.d_t dk)) 0 fd (WM.zfirst (Z.min (NO - XN) WM.WMAX) bs)
           (Prelim.zlength (WM.zfirst (Z.min (NO - XN) WM.WMAX) bs)) false = (r, e', s') ->
         cpost sp tp LB LBL (fun a => X a \/ False) lo m0 st0
           (ZK.zexit (ZH.mkGS (DState.d_alloc_n dk) (DState.d_sched32 dk) (DState.d_cfg dk) s' e' []) dk) m2 LBL fc0 B ->
         rw_cells psegsUS m2 (bv_unsigned sp + -96) frame -> stk psegsUS m2 lo (bv_unsigned sp + -96) ->
         mem_inv psegsUS m2 -> FR.wmono psegsUS mk m2 ->
         rw_cells psegsUS m2 (p + 8) [C8 (wz XN)] -> rw_cells psegsUS m2 (p + 160) [C8 (wz NO)] ->
         rw_cells psegsUS m2 (p + 28) [C4 (wz fd)] -> rw_cells psegsUS m2 (p + 76) [C4 (wz 0)] ->
         bytes_at psegsUS m2 XN (map (Z_to_bv 8) bs) ->
         (forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 76 <= a < p + 80) -> m2 (wa a) = mk (wa a)) ->
         evt psegsUS Q (MS (mkR (wz CU.CP_1d0) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) x9 (wz r)
                                b1 b2 b3 b4 b5 b6 b7 x18 (wz (bv_unsigned tp + -164)) x20 x21 x22 x23 x24 (wz NO)
                                x26 x27 t3 t4 t5 t6)
                         F (wz CU.CP_1d0) fc0 None m2 (seg_rom psegsUS))) ->
      evt psegsUS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) x9 x10 (wz XN) x12 x13 x14 x15 x16
                             x17 x18 (wz (bv_unsigned tp + -164)) x20 x21 x22 x23 x24 (wz NO) x26 x27 x28 x29 x30 x31)
                      F (wz CU.CP_1a8) fc0 None mk (seg_rom psegsUS)).
  Proof.
    intros Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p XN NO fd ag bs frame mk dk F
           x1 x5 x6 x7 x9 x10 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31
           PRE0 RP XIN XSB DS DC DA P0 PB XN0 XNO NOA FD SRCX0 POS NIAP LBS BYT FR FRS STk HX8 HX160 C28 C76 CIN K.
    set (av := NO - XN) in *. assert (AVD : av = NO - XN) by reflexivity.
    assert (AV : 0 < av) by (rewrite AVD; lia).
    destruct (LM.bytes_at_bound psegsUS _ _ _ CIN) as (_ & NIR).
    rewrite length_map, LBS, Z2Nat.id in NIR by (clear - AV; lia).
    assert (SRCX : forall a, XN <= a < XN + av -> ~ GC.gz_xsys SYS_B sched_fp tp a)
      by (intros a Ha; apply SRCX0; clear - Ha AVD; lia).
    change (keep (NO <= lo \/ bv_unsigned sp <= XN)) in POS.
    change (keep (NO <= p \/ p + 248 <= XN)) in NIAP.
    pose proof PRE0 as ((HR0 & HL0 & HND0 & HAUX0 & HSPB & (SC0 & ST0 & LOD & MI0 & SAP & TPR) & (EC0 & EAP1 & EAP2) &
                         HSCH & HATOP & HBRK) &
                        (HTP & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof RP as ((MIk & STkk & RAk & RHk & LRk & RPk & SCk & ECk & SRk & LSk) & XPk & NDk & IDSk).
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
    assert (ENN : 0 < bv_unsigned tp + -164).
    { pose proof GZ_ERRNO_NONNULL as H. unfold GZ_ERRNO_NONNULL_lawSU.GZ_ERRNO_NONNULL in H. rewrite <- HTP in H.
      clear - H. lia. }
    set (SP := bv_unsigned sp) in *. set (E := bv_unsigned tp + -164) in *.
     
    assert (EBL : E + 4 <= ATOP).
    { assert (Ht : GC.gz_tsys SYS_B tp (E + 3)) by (unfold GC.gz_tsys; right; unfold E; lia).
      rewrite HTP in Ht. pose proof (GZ_TSYS_BELOW _ Ht). lia. }
    assert (EQE : E = errno_addr (Z_to_bv 64 RATPS)) by (subst E; subst tp; reflexivity).
    assert (SEPH : E + 4 <= p \/ p + 248 <= E).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia) E 4
                  (or_introl (conj EQE eq_refl))); lia. }
     
    set (put := Z.min av 1073741824).
    assert (PUT : 0 < put <= av /\ put <= 1073741824) by (unfold put; clear - AV; lia).
    apply (CU.cp_dwl _ p E fd XN NO (wz (DslZlibS.zt_errno (DState.d_t dk))) ag mk F fc0);
      [clear - P0; lia| clear - PB HA1; lia| clear - ENN; unfold E; lia| clear - EBL HA1; lia| exact SEPH|
       clear - XN0 XNO; lia| clear - NOA HA1; lia| exact FD| exact MIk| exact ECk| exact C76| exact C28|].
    intros m1 MU1 WM1 MI1 CE1 C76'.
    change (Z.min (NO - XN) (2^30)) with put.
    assert (AG1 : forall a, 0 <= a < 2^64 -> ~ (E <= a < E + 4) -> ~ (p + 76 <= a < p + 80) -> m1 (wa a) = mk (wa a))
      by exact (munch2_agree E (E + 4) (p + 76) (p + 80) mk m1 MU1).
    assert (C28' : rw_cells psegsUS m1 (p + 28) [C4 (wz fd)]).
    { apply (GSP.rw_cells_agree psegsUS mk m1 _ _ C28 WM1). intros a Ha. cbn [cells_size csize] in Ha.
      apply AG1; clear - Ha SEPH P0 PB HA1; lia. }
    assert (FR1 : rw_cells psegsUS m1 (SP + -96) frame).
    { apply (GSP.rw_cells_agree psegsUS mk m1 _ _ FR WM1). intros a Ha. rewrite FRS in Ha.
      apply AG1; clear - Ha SPR LOD HATOP HD_WRITE EBL PB P0; unfold TS.WRITE_DEPTH in *; lia. }
    assert (ST1 : stk psegsUS m1 lo (SP + -96)).
    { apply (FR.stk_transport_disjoint psegsUS _ mk m1 lo (SP + -96) STk MU1 WM1). cbn. lia. }
    assert (C8' : rw_cells psegsUS m1 (p + 8) [C8 (wz XN)]).
    { apply (GSP.rw_cells_agree psegsUS mk m1 _ _ HX8 WM1). intros a Ha. cbn [cells_size csize] in Ha.
      apply AG1; clear - Ha SEPH P0 PB HA1; lia. }
    assert (C160' : rw_cells psegsUS m1 (p + 160) [C8 (wz NO)]).
    { apply (GSP.rw_cells_agree psegsUS mk m1 _ _ HX160 WM1). intros a Ha. cbn [cells_size csize] in Ha.
      apply AG1; clear - Ha SEPH P0 PB HA1; lia. }
    assert (CIN1 : bytes_at psegsUS m1 XN (map (Z_to_bv 8) bs)).
    { apply (bytes_at_agree psegsUS mk m1 XN _ CIN). intros a Ha.
      rewrite length_map, LBS, Z2Nat.id in Ha by (clear - AV; lia).
      apply AG1; [clear - Ha XN0 NIR; lia| |].
      - intros Hx. apply (SRCX a ltac:(clear - Ha; lia)). unfold GC.gz_xsys. right. left. clear - Hx. unfold E in Hx. lia.
      - intros Hx. clear - Hx Ha NIAP AVD. unfold keep in NIAP. lia. }
     
    assert (APT : keep (XN + av <= TS.PLAN_TAB SYS_B \/ TS.SYS_END SYS_B <= XN)).
    { unfold keep. destruct (comp_notx_apart tp XN av SRCX ltac:(clear - AV; lia) (TS.PLAN_TAB SYS_B)
                  (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl))) as [H|H];
        [left| right]; clear - H; lia. }
    assert (APS : keep (XN + av <= SP + -96 - TS.WRITE_DEPTH \/ SP + -96 <= XN)).
    { unfold keep in POS |- *. unfold TS.WRITE_DEPTH in *. destruct POS as [H|H]; [left| right];
        clear - H HATOP LOD HD_WRITE AVD; lia. }
    assert (APE : keep (XN + av <= E \/ E + 4 <= XN)).
    { unfold keep. destruct (comp_notx_apart tp XN av SRCX ltac:(clear - AV; lia) E 4 (or_introl (conj eq_refl eq_refl)))
        as [H|H]; [left| right]; exact H. }
     
    set (d1 := ZK.zexit (ZH.mkGS (DState.d_alloc_n dk) (DState.d_sched32 dk) (DState.d_cfg dk)
                                 (DslZlibS.zt_sys (DState.d_t dk)) 0 []) dk).
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW st0 _ m0 k HR0 Hk)))).
    assert (STF1 : stk psegsUS m1 lo SP).
    { pose proof (FR.stk_of_rw_cells psegsUS m1 _ _ FR1) as SK. rewrite FRS in SK.
      replace (SP + -96 + Z.of_nat 96) with SP in SK by lia. exact (FR.stk_merge psegsUS m1 lo (SP + -96) SP ST1 SK ltac:(lia)). }
    assert (SC1 : TS.sys_cells psegsUS SYS_B m1 (DslZlibS.zt_sys (DState.d_t d1))).
    { apply (SCP.sys_cells_magree psegsUS SYS_B _ mk m1 _ (munch2_magree psegsUS _ _ _ _ mk m1 MU1 WM1)); [| exact SCk].
      intros a Ha. split.
      - intros He. unfold TS.PLAN_TAB, TS.SYS_END in *. lia.
      - intros Hp. destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                               (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl)));
          unfold TS.PLAN_TAB, TS.SYS_END in *; lia. }
    pose proof (@KIT.gzk_store_cpost rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS
                  GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW) as STORE.
    assert (RP1 : cpost sp tp LB LBL X lo m0 st0 d1 m1 LBL fc0 B).
    { apply (STORE sp tp LB LBL X lo m0 st0 dk mk LBL fc0 B d1 m1 RP HTP HATOP ltac:(lia) HSPB BLW WM1 MI1 STF1);
        [| exact SC1| exact CE1| reflexivity| reflexivity| reflexivity| reflexivity].
      intros x Hx1 Hx2 Hx3. apply MU1. cbn [FR.outside]. split; [| split; [| exact I]].
      - intros He. apply Hx3. unfold GC.gz_tsys. right. exact He.
      - intros Hp. apply Hx2. split; [apply XSB; lia| apply XIN, XSB; lia]. }
     
    pose proof (@KIT.gzk_pre_k rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                  GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_CLIENT
                  GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RHEAP_TLS0 D T TS.WRITE_DEPTH 0 96
                  m0 st0 d0 LB LBL ra (wz CU.CP_1d0) sp tp fc0 lo B X st0 d1 m1 LBL fc0) as CP1.
    specialize (CP1 ltac:(lia) eq_refl ltac:(unfold TS.WRITE_DEPTH; lia)
                  ltac:(clear - HD_WRITE; unfold TS.WRITE_DEPTH in *; lia) ltac:(clear - HT_ERR; unfold GO.GZERROR_TICKS in *; lia)
                  PRE0 RP1 XIN DS DC DA ltac:(replace (SP - 96) with (SP + -96) by lia; exact ST1)
                  ltac:(unfold CU.CP_1d0; rewrite unsigned_lit by lia; reflexivity)).
    replace (SP - 96) with (SP + -96) in CP1 by lia.
    assert (USP : bv_unsigned (wz (SP + -96)) = SP + -96) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof (KIT.gzk_write_pre psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S TS.WRITE_DEPTH 0
                  m1 st0 d1 LB LBL (wz CU.CP_1d0) (wz (SP + -96)) tp fc0 lo B CP1 (Z.le_refl _))
      as (WSC & WEC & WST & WLO & WMI & WS1 & WS2 & WS3 & WTP).
     
    assert (Hw : TS.write_src_len put = put).
    { unfold TS.write_src_len, SysState.zmin, SysState.SSIZE_MAX, SysState.MAX_RW_COUNT.
      replace (put >? 2 ^ 63 - 1) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
      replace (put <? 2147479552) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
    assert (LBP : length (firstn (Z.to_nat put) bs) = Z.to_nat put) by (rewrite length_firstn, LBS; clear - PUT; lia).
    assert (CINP : bytes_at psegsUS m1 XN (map (Z_to_bv 8) (firstn (Z.to_nat put) bs))).
    { pose proof CIN1 as CINc. rewrite <- (firstn_skipn (Z.to_nat put) bs), map_app in CINc.
      exact (proj1 (proj1 (LM.bytes_at_app psegsUS m1 XN _ _) CINc)). }
    apply (CD.comp_wcall_at SYS_B H_WRITE CU.CP_1d0 _ m1 F fc0 (DslZlibS.zt_sys (DState.d_t d1))
             (wz (DslZlibS.zt_errno (DState.d_t d1))) fd put (map (Z_to_bv 8) (firstn (Z.to_nat put) bs)) lo);
      [unfold CU.CP_1d0; lia| unfold CU.CP_1d0; reflexivity|
       exact WSC| exact WEC| exact WST| exact WLO| exact FD| lia| | exact WMI| exact WS1| exact WS2| exact WS3| | exact WTP|].
    { intros _. rewrite unsigned_lit by (clear - XN0 NIR AV; lia). split.
      - exact CINP.
      - rewrite length_map, LBP, Hw. reflexivity. }
    { intros _. rewrite unsigned_lit by (clear - XN0 NIR AV; lia). rewrite USP, Hw.
      unfold keep in APT, APS, APE.
      split; [destruct APT as [H|H]; [left| right]; clear - H PUT; lia|].
      split; [destruct APS as [H|H]; [left| right]; clear - H PUT; lia| destruct APE as [H|H]; [left| right];
        clear - H PUT; lia]. }
    rewrite (bytes_unsigned (firstn (Z.to_nat put) bs) (forall_firstn_keep _ _ _ BYT)).
    replace (bv_unsigned (wz (DslZlibS.zt_errno (DState.d_t d1)))) with 0 by (cbn; rewrite unsigned_lit by lia; reflexivity).
    replace (bv_unsigned (wz XN) =? 0) with false
      by (symmetry; apply Z.eqb_neq; rewrite unsigned_lit by (clear - XN0 NIR AV; lia); clear - XN0; lia).
    change (DslZlibS.zt_sys (DState.d_t d1)) with (DslZlibS.zt_sys (DState.d_t dk)).
    assert (ZL : Prelim.zlength (WM.zfirst (Z.min av WM.WMAX) bs) = put).
    { unfold Prelim.zlength, WM.zfirst, WM.WMAX. fold put. rewrite LBP. clear - PUT. lia. }
    assert (ZF : firstn (Z.to_nat put) bs = WM.zfirst (Z.min av WM.WMAX) bs)
      by (unfold WM.zfirst; f_equal; f_equal; unfold put, WM.WMAX; reflexivity).
    rewrite ZF.
    rewrite <- ZL.
    destruct (SysState.sys_write (DslZlibS.zt_sys (DState.d_t dk)) 0 fd (WM.zfirst (Z.min av WM.WMAX) bs)
                (Prelim.zlength (WM.zfirst (Z.min av WM.WMAX) bs)) false) as [[r e'] s'] eqn:SW.
    intros t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 m2 MU2 WM2 MI2 ST2 SC2 EC2.
     
    set (d2 := ZK.zexit (ZH.mkGS (DState.d_alloc_n dk) (DState.d_sched32 dk) (DState.d_cfg dk) s' e' []) dk).
    pose proof (@KIT.gzk_tsys_cpost rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS
                  GZ_SCHED_DSTATE GZ_TSYS_BELOW TS.WRITE_DEPTH 0 m1 m2 st0 d1 d2 LB LBL (wz CU.CP_1d0) (wz (SP + -96)) tp
                  fc0 lo B ltac:(unfold TS.WRITE_DEPTH; lia) CP1 MU2 WM2 MI2 ST2 SC2 EC2 eq_refl eq_refl eq_refl eq_refl)
      as CPC.
    pose proof RP1 as ((_ & _ & _ & RH1 & _) & _).
    assert (HXF : forall a, SP + -96 <= a < SP + -96 + Z.of_nat (cells_size frame) ->
                    ~ False /\ ~ GC.gz_xsys SYS_B sched_fp tp a).
    { intros a Ha. rewrite FRS in Ha. split; [exact (fun f => f)|].
      exact (KIT.gzk_frame_not_xsys psegsUS SYS_B RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
               GZ_SCHED_BELOW D T 96 m0 st0 d0 LB LBL ra sp tp fc0 lo B
               ltac:(clear - HD_WRITE; unfold TS.WRITE_DEPTH in *; lia) PRE0 a ltac:(clear - Ha; lia)). }
    assert (FR2 : rw_cells psegsUS m2 (SP + -96) frame)
      by exact (KIT.gzk_keep_frame psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS
                  GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE LB LBL (wz (SP + -96)) tp (fun _ => False) lo m1 st0 d2 m2 LBL fc0 B
                  (SP + -96) frame CPC USP HXF FR1).
    assert (KB : forall A cs, (forall a, A <= a < A + Z.of_nat (cells_size cs) -> GC.gz_in_blks (LB ++ LBL) a) ->
                   rw_cells psegsUS m1 A cs -> rw_cells psegsUS m2 A cs).
    { intros A cs HA C. apply (KIT.gzk_keep_blk psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                                GZ_RPRES_BLK GZ_HEAP_APART_XSYS st0 LB LBL (wz (SP + -96)) tp (fun _ => False) lo m1 st0
                                d2 m2 LBL fc0 B A cs CPC RH1 HTP); [| exact C].
      intros a Ha. split; [exact (HA a Ha)| exact (fun f => f)]. }
    assert (HSB : forall o n, 0 <= o -> o + n <= 248 ->
                    forall a, p + o <= a < p + o + n -> GC.gz_in_blks (LB ++ LBL) a)
      by (intros o n H0 H1 a Ha; apply XIN, XSB; clear - H0 H1 Ha; lia).
    pose proof (KB (p + 8) [C8 (wz XN)]
                  (fun a Ha => HSB 8 8 ltac:(lia) ltac:(lia) a ltac:(cbn [cells_size csize] in Ha; lia)) C8') as C8''.
    pose proof (KB (p + 160) [C8 (wz NO)]
                  (fun a Ha => HSB 160 8 ltac:(lia) ltac:(lia) a ltac:(cbn [cells_size csize] in Ha; lia)) C160') as C160''.
    pose proof (KB (p + 28) [C4 (wz fd)]
                  (fun a Ha => HSB 28 4 ltac:(lia) ltac:(lia) a ltac:(cbn [cells_size csize] in Ha; lia)) C28') as C28''.
    pose proof (KB (p + 76) [C4 (wz 0)]
                  (fun a Ha => HSB 76 4 ltac:(lia) ltac:(lia) a ltac:(cbn [cells_size csize] in Ha; lia)) C76') as C76''.
    assert (CIN2 : bytes_at psegsUS m2 XN (map (Z_to_bv 8) bs)).
    { apply (bytes_at_agree psegsUS m1 m2 XN _ CIN1). intros a Ha.
      rewrite length_map, LBS, Z2Nat.id in Ha by (clear - AV; lia).
      apply MU2. rewrite (LM.wa_unsigned a) by (clear - Ha XN0 NIR; lia). cbn [FR.outside]. rewrite USP.
      split; [clear - Ha APS; unfold keep in APS; lia| split; [clear - Ha APT; unfold keep in APT; lia|
        split; [clear - Ha APE; unfold keep, E in APE; lia| exact I]]]. }
    rewrite USP in ST2.
    assert (STK2 : stk psegsUS m2 (SP - 96) SP).
    { pose proof (FR.stk_of_rw_cells psegsUS m2 _ _ FR2) as SK. rewrite FRS in SK.
      replace (SP + -96 + Z.of_nat 96) with SP in SK by lia. replace (SP - 96) with (SP + -96) by lia. exact SK. }
    replace (wz (SP + -96)) with (wz (SP - 96)) in CPC by (f_equal; lia).
    pose proof (@KIT.gzk_inv_extend rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  rclientS GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                  GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_PRELRO_RPRES GZ_TLS_CLIENT
                  D T 96 m0 st0 d0 LB LBL ra sp tp fc0 lo B X (fun _ => False)
                  st0 d1 m1 LBL fc0 st0 d2 m2 LBL fc0 ltac:(clear - HD_WRITE; unfold TS.WRITE_DEPTH in *; lia) PRE0 RP1 XIN
                  (KIT.gzk_tls_ok RHEAP RATPS GZ_RHEAP_TLS0 st0 (LB ++ LBL) m0 tp X HR0 HTP XIN) DS DC DA CPC STK2) as RP2.
    assert (LAG2 : forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 76 <= a < p + 80) ->
                     m2 (wa a) = mk (wa a)).
    { intros a Ha Hl Hn.
      assert (HlA : a < ATOP).
      { destruct Hl as (k & Ik & Rk). pose proof (GZ_RHEAP_BELOW st0 _ m0 k HR0 Ik). clear - Rk H; lia. }
      destruct (comp_listed_apart st0 (LB ++ LBL) m0 a 1 HR0 ltac:(intros y Hy; replace y with a by lia; exact Hl)
                  ltac:(clear; lia) E 4 (or_introl (conj EQE eq_refl))) as [HE|HE];
      destruct (comp_listed_apart st0 (LB ++ LBL) m0 a 1 HR0 ltac:(intros y Hy; replace y with a by lia; exact Hl)
                  ltac:(clear; lia) (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B)
                  (or_intror (conj eq_refl eq_refl))) as [HP|HP];
      (transitivity (m1 (wa a));
       [ apply MU2; rewrite (LM.wa_unsigned a) by (clear - Ha; lia); cbn [FR.outside]; rewrite USP;
         unfold TS.WRITE_DEPTH, TS.PLAN_TAB, TS.SYS_END in *;
         split; [clear - HlA HATOP LOD HD_WRITE; lia| split; [clear - HP; lia| split; [clear - HE; unfold E in HE; lia| exact I]]]
       | apply AG1; [exact Ha| clear - HE; lia| exact Hn] ]). }
    exact (K r e' s' m2 t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 eq_refl RP2 FR2 ST2 MI2
             (FR.wmono_trans psegsUS _ _ _ WM1 WM2) C8'' C160'' C28'' C76'' CIN2 LAG2).
  Qed.

  

  Lemma comp_wafter_moreU :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p XN NO r : Z) (frame : list cell) (m2 : mem) (d2 : DS)
           (F : bvmap 5 word) (x1 x3 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29
                               x30 x31 : word),
      cpre D T m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL (fun a => X a \/ False) lo m0 st0 d2 m2 LBL fc0 B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      0 < p -> p + 248 <= ATOP -> 0 <= r < 2^31 -> 0 < XN -> XN + r < NO -> NO < 2^64 ->
      rw_cells psegsUS m2 (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk psegsUS m2 lo (bv_unsigned sp + -96) -> mem_inv psegsUS m2 ->
      rw_cells psegsUS m2 (p + 8) [C8 (wz XN)] -> rw_cells psegsUS m2 (p + 160) [C8 (wz NO)] ->
      (forall (m3 : mem) (y10 y12 y14 : word),
         FR.munch [(p + 8, p + 16)] m2 m3 -> FR.wmono psegsUS m2 m3 ->
         cpost sp tp LB LBL X lo m0 st0 d2 m3 LBL fc0 B ->
         rw_cells psegsUS m3 (bv_unsigned sp + -96) frame -> stk psegsUS m3 lo (bv_unsigned sp + -96) ->
         mem_inv psegsUS m3 ->
         rw_cells psegsUS m3 (p + 8) [C8 (wz (XN + r))] -> rw_cells psegsUS m3 (p + 160) [C8 (wz NO)] ->
         evt psegsUS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) x3 tp x5 x6 x7 (wz p) x9 y10 (wz (XN + r)) y12 x13
                                y14 x15 x16 x17 x18 x19 x20 (wz (2^31 - 1)) (wz (2^31)) x23 x24 (wz NO) x26 x27
                                x28 x29 x30 x31)
                         F (wz CU.CP_1a8) fc0 None m3 (seg_rom psegsUS))) ->
      evt psegsUS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) x3 tp x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17
                             x18 x19 x20 (wz (2^31 - 1)) (wz (2^31)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (wz CU.CP_1d0) fc0 None m2 (seg_rom psegsUS)).
  Proof.
    intros Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p XN NO r frame m2 d2 F
           x1 x3 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31
           PRE0 RP XIN XSB P0 PB RR XR XNR NR FR FRS STk MI C8 C160 K.
    pose proof (@ATOP_hi rc) as HA1.
    apply (CU.cp_dwupd _ p r XN NO m2 F fc0); [lia| lia| lia| lia| lia| lia| exact MI| exact C8| exact C160|].
    intros m3 y10 y12 y14 MU3 WM3 MI3 C8' C160'.
    apply (CU.cp_dwmore _ (XN + r) NO m3 F fc0); [lia| lia|].
    destruct (comp_wnext_store ra sp tp fc0 m0 st0 d0 LB LBL lo B X p frame m2 m3 d2 PRE0 RP XIN XSB
                (Z.lt_le_incl _ _ P0) PB FR FRS STk
                MU3 WM3 MI3) as (RP3 & FR3 & ST3).
    exact (K m3 y10 y12 y14 MU3 WM3 RP3 FR3 ST3 MI3 C8' C160').
  Qed.

   
  Lemma comp_wafter_doneU :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p XN NO r ao : Z) (frame : list cell) (m2 : mem) (d2 : DS)
           (F : bvmap 5 word) (x1 x3 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29
                               x30 x31 : word),
      cpre D T m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL (fun a => X a \/ False) lo m0 st0 d2 m2 LBL fc0 B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      0 < p -> p + 248 <= ATOP -> 0 <= r < 2^31 -> 0 < XN -> XN + r = NO -> NO < 2^64 -> -2^31 <= ao < 2^31 ->
      rw_cells psegsUS m2 (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk psegsUS m2 lo (bv_unsigned sp + -96) -> mem_inv psegsUS m2 ->
      rw_cells psegsUS m2 (p + 8) [C8 (wz XN)] -> rw_cells psegsUS m2 (p + 160) [C8 (wz NO)] ->
      rw_cells psegsUS m2 (p + 168) [C4 (wz ao)] ->
      (forall (m3 : mem) (y10 y12 y14 : word),
         FR.munch [(p + 8, p + 16)] m2 m3 -> FR.wmono psegsUS m2 m3 ->
         cpost sp tp LB LBL X lo m0 st0 d2 m3 LBL fc0 B ->
         rw_cells psegsUS m3 (bv_unsigned sp + -96) frame -> stk psegsUS m3 lo (bv_unsigned sp + -96) ->
         mem_inv psegsUS m3 ->
         rw_cells psegsUS m3 (p + 8) [C8 (wz NO)] -> rw_cells psegsUS m3 (p + 160) [C8 (wz NO)] ->
         rw_cells psegsUS m3 (p + 168) [C4 (wz ao)] ->
         evt psegsUS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) x3 tp x5 x6 x7 (wz p) x9 y10 (wz ao) y12 x13
                                y14 x15 x16 x17 x18 x19 x20 (wz (2^31 - 1)) (wz (2^31)) x23 x24 (wz NO) x26 x27
                                x28 x29 x30 x31)
                         F (wz CU.CP_208) fc0 None m3 (seg_rom psegsUS))) ->
      evt psegsUS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) x3 tp x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17
                             x18 x19 x20 (wz (2^31 - 1)) (wz (2^31)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (wz CU.CP_1d0) fc0 None m2 (seg_rom psegsUS)).
  Proof.
    intros Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p XN NO r ao frame m2 d2 F
           x1 x3 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31
           PRE0 RP XIN XSB P0 PB RR XR XNE NR AR FR FRS STk MI C8 C160 C168 K.
    pose proof (@ATOP_hi rc) as HA1.
    apply (CU.cp_dwupd _ p r XN NO m2 F fc0); [lia| lia| lia| lia| lia| lia| exact MI| exact C8| exact C160|].
    intros m3 y10 y12 y14 MU3 WM3 MI3 C8' C160'.
     
    assert (C168' : rw_cells psegsUS m3 (p + 168) [C4 (wz ao)]).
    { apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ C168 WM3). intros a Ha. cbn [cells_size csize] in Ha.
      apply (munch1_agree (p + 8) (p + 16) m2 m3 MU3); clear - Ha P0 PB HA1; lia. }
    apply (CU.cp_dwdone _ p (XN + r) NO ao m3 F fc0); [lia| lia| lia| lia| exact AR| exact C168'|].
    destruct (comp_wnext_store ra sp tp fc0 m0 st0 d0 LB LBL lo B X p frame m2 m3 d2 PRE0 RP XIN XSB
                (Z.lt_le_incl _ _ P0) PB FR FRS STk
                MU3 WM3 MI3) as (RP3 & FR3 & ST3).
    rewrite XNE in C8'.
    exact (K m3 y10 y12 y14 MU3 WM3 RP3 FR3 ST3 MI3 C8' C160' C168').
  Qed.

  

  Lemma comp_wloopU :
    forall (f : nat) (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p OB fd ao : Z) (frame : list cell) (F : bvmap 5 word)
           (g : GS.gzst) (mk : mem) (dk : DS) (ag : word)
           (x1 x5 x6 x7 x9 x10 x12 x13 x14 x15 x16 x17 x18 x20 x23 x24 x26 x27 x28 x29 x30 x31 : word),
      cpre D T m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      0 < p -> p + 248 <= ATOP -> -2^31 <= fd < 2^31 -> GS.gz_fd g = fd -> cells_size frame = 96%nat ->
      -2^31 <= ao < 2^31 -> 0 < OB -> 0 <= wnx g < wno g -> OB + wno g <= ATOP ->
      (forall a, OB + wnx g <= a < OB + wno g -> ~ GC.gz_xsys SYS_B sched_fp tp a) ->
      (OB + wno g <= lo \/ bv_unsigned sp <= OB + wnx g) -> (OB + wno g <= p \/ p + 248 <= OB + wnx g) ->
      (Z.to_nat (wno g - wnx g) < f)%nat ->
      length (wsrc g) = Z.to_nat (wno g - wnx g) -> Forall (fun b => 0 <= b < 256) (wsrc g) ->
      cpost sp tp LB LBL X lo m0 st0 dk mk LBL fc0 B ->
      DState.d_sched32 dk = DState.d_sched32 d0 -> DState.d_cfg dk = DState.d_cfg d0 ->
      DState.d_alloc_n dk = DState.d_alloc_n d0 -> dk = ZK.zexit (ghost_of dk) d0 ->
      rw_cells psegsUS mk (bv_unsigned sp + -96) frame -> stk psegsUS mk lo (bv_unsigned sp + -96) ->
      rw_cells psegsUS mk (p + 8) [C8 (wz (OB + wnx g))] -> rw_cells psegsUS mk (p + 160) [C8 (wz (OB + wno g))] ->
      rw_cells psegsUS mk (p + 28) [C4 (wz fd)] -> rw_cells psegsUS mk (p + 76) [C4 ag] ->
      rw_cells psegsUS mk (p + 168) [C4 (wz ao)] ->
      bytes_at psegsUS mk (OB + wnx g) (map (Z_to_bv 8) (wsrc g)) ->
      (forall (gh' : ZH.zgS) (m3 : mem) (d3 : DS) (y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         WM.wr_out (ZH.hooksS ZHooksD.G0) f g (ghost_of dk) =
           Prog.MRet ((true, GS.gz_set_next (wno g) (GS.gz_set_again 0 g)), gh') ->
         gh' = ghost_of d3 -> d3 = ZK.zexit (ghost_of d3) d0 -> cpost sp tp LB LBL X lo m0 st0 d3 m3 LBL fc0 B ->
         DState.d_sched32 d3 = DState.d_sched32 d0 -> DState.d_cfg d3 = DState.d_cfg d0 ->
         DState.d_alloc_n d3 = DState.d_alloc_n d0 ->
         rw_cells psegsUS m3 (bv_unsigned sp + -96) frame -> stk psegsUS m3 lo (bv_unsigned sp + -96) ->
         mem_inv psegsUS m3 -> FR.wmono psegsUS mk m3 ->
         rw_cells psegsUS m3 (p + 8) [C8 (wz (OB + wno g))] -> rw_cells psegsUS m3 (p + 160) [C8 (wz (OB + wno g))] ->
         rw_cells psegsUS m3 (p + 168) [C4 (wz ao)] -> rw_cells psegsUS m3 (p + 76) [C4 (wz 0)] ->
         (forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 76 <= a < p + 80) ->
            ~ (p + 8 <= a < p + 16) -> m3 (wa a) = mk (wa a)) ->
         evt psegsUS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) x9 y10 (wz ao) y12 y13 y14 y15 y16
                                y17 x18 (wz (bv_unsigned tp + -164)) x20 (wz (2^31 - 1)) (wz (2^31)) x23 x24
                                (wz (OB + wno g)) x26 x27 y28 y29 y30 y31)
                         F (wz CU.CP_208) fc0 None m3 (seg_rom psegsUS))) ->
      (forall (k : Z) (gh' : ZH.zgS) (m2 : mem) (d2 : DS)
              (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         0 <= k < wno g - wnx g ->
         WM.wr_out (ZH.hooksS ZHooksD.G0) f g (ghost_of dk) =
           Prog.MRet ((false, GS.gz_set_next (wnx g + k) (GS.gz_set_again 0 g)), gh') ->
         gh' = ghost_of d2 -> d2 = ZK.zexit (ghost_of d2) d0 ->
         cpost sp tp LB LBL X lo m0 st0 d2 m2 LBL fc0 B ->
         DState.d_sched32 d2 = DState.d_sched32 d0 -> DState.d_cfg d2 = DState.d_cfg d0 ->
         DState.d_alloc_n d2 = DState.d_alloc_n d0 ->
         rw_cells psegsUS m2 (bv_unsigned sp + -96) frame -> stk psegsUS m2 lo (bv_unsigned sp + -96) ->
         mem_inv psegsUS m2 -> FR.wmono psegsUS mk m2 ->
         rw_cells psegsUS m2 (p + 8) [C8 (wz (OB + wnx g + k))] ->
         rw_cells psegsUS m2 (p + 160) [C8 (wz (OB + wno g))] ->
         rw_cells psegsUS m2 (p + 168) [C4 (wz ao)] -> rw_cells psegsUS m2 (p + 76) [C4 (wz 0)] ->
         (forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 76 <= a < p + 80) ->
            ~ (p + 8 <= a < p + 16) -> m2 (wa a) = mk (wa a)) ->
         evt psegsUS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) x9 (wz (-1)) y11 y12 y13 y14 y15
                                y16 y17 x18 (wz (bv_unsigned tp + -164)) x20 (wz (2^31 - 1)) (wz (2^31)) x23 x24
                                (wz (OB + wno g)) x26 x27 y28 y29 y30 y31)
                         F (wz CU.CP_280) fc0 None m2 (seg_rom psegsUS))) ->
      evt psegsUS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) x9 x10 (wz (OB + wnx g)) x12 x13 x14
                             x15 x16 x17 x18 (wz (bv_unsigned tp + -164)) x20 (wz (2^31 - 1)) (wz (2^31)) x23 x24
                             (wz (OB + wno g)) x26 x27 x28 x29 x30 x31)
                      F (wz CU.CP_1a8) fc0 None mk (seg_rom psegsUS)).
  Proof.
    induction f as [|f IH];
      intros Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p OB fd ao frame F g mk dk ag
             x1 x5 x6 x7 x9 x10 x12 x13 x14 x15 x16 x17 x18 x20 x23 x24 x26 x27 x28 x29 x30 x31
             PRE0 XIN XSB P0 PB FD GFD FRS AOR OB0 NXR NOA SRCX POS NIAP FUEL LBS BYT RP DS DC DA DKE FR STk C8 C160 C28
             C76 C168 CIN KOK KERR;
      [exfalso; lia|].
    pose proof (@ATOP_hi rc) as HAH. pose proof (@ATOP_lo rc) as HAL.
    eapply (comp_wstep_callU Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p (OB + wnx g) (OB + wno g) fd ag (wsrc g) frame
              mk dk F x1 x5 x6 x7 x9 x10 x12 x13 x14 x15 x16 x17 x18 x20 (wz (2^31 - 1)) (wz (2^31)) x23 x24 x26 x27
              x28 x29 x30 x31
              PRE0 RP XIN XSB DS DC DA P0 PB ltac:(lia) ltac:(lia) NOA FD SRCX POS NIAP
              ltac:(rewrite LBS; f_equal; lia) BYT FR FRS STk C8 C160 C28 C76 CIN).
    intros r e' s' m2 t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 SW RP2 FR2 ST2 MI2 WMK2 C8' C160' C28' C76' CIN2 LAG2.
    replace (OB + wno g - (OB + wnx g)) with (wno g - wnx g) in SW by lia.
    set (d2 := ZK.zexit (ZH.mkGS (DState.d_alloc_n dk) (DState.d_sched32 dk) (DState.d_cfg dk) s' e' []) dk) in *.
    assert (DKE2 : d2 = ZK.zexit (ghost_of d2) d0).
    { change (ghost_of d2) with (ZH.mkGS (DState.d_alloc_n dk) (DState.d_sched32 dk) (DState.d_cfg dk) s' e' []).
      unfold d2. rewrite <- (zexit_zexit (ghost_of dk) _ d0). f_equal. exact DKE. }
     
    assert (MSTEP : WM.wr_out (ZH.hooksS ZHooksD.G0) (S f) g (ghost_of dk) =
                    if r <? 0 then Prog.MRet ((false, GS.gz_set_again 0 g), ghost_of d2)
                    else WM.wr_out (ZH.hooksS ZHooksD.G0) f (GS.gz_set_next (wnx g + r) (GS.gz_set_again 0 g))
                           (ghost_of d2)).
    { rewrite (wr_out_step f g (ghost_of dk)) by lia. cbv zeta.
      change (ZH.gs_sys (ghost_of dk)) with (DslZlibS.zt_sys (DState.d_t dk)). rewrite GFD, SW. reflexivity. }
     
    assert (ZLW : Prelim.zlength (WM.zfirst (Z.min (wno g - wnx g) WM.WMAX) (wsrc g))
                  = Z.min (wno g - wnx g) 1073741824).
    { unfold Prelim.zlength, WM.zfirst, WM.WMAX. rewrite length_firstn, LBS. lia. }
    pose proof (GzRunFacts.sys_write_res (DslZlibS.zt_sys (DState.d_t dk)) 0 fd
                  (WM.zfirst (Z.min (wno g - wnx g) WM.WMAX) (wsrc g))
                  (Prelim.zlength (WM.zfirst (Z.min (wno g - wnx g) WM.WMAX) (wsrc g)))
                  false ltac:(rewrite ZLW; lia)) as RES.
    rewrite SW in RES. cbn [fst] in RES. rewrite ZLW in RES.
    pose proof (sys_write_pos (DslZlibS.zt_sys (DState.d_t dk)) 0 fd (WM.zfirst (Z.min (wno g - wnx g) WM.WMAX) (wsrc g))
                  (Prelim.zlength (WM.zfirst (Z.min (wno g - wnx g) WM.WMAX) (wsrc g))) ltac:(rewrite ZLW; lia))
      as WPOS.
    rewrite SW in WPOS. cbn [fst] in WPOS.
    assert (C168m : rw_cells psegsUS m2 (p + 168) [C4 (wz ao)]).
    { apply (GSP.rw_cells_agree psegsUS mk m2 _ _ C168 WMK2). intros a Ha. cbn [cells_size csize] in Ha.
      apply LAG2; [lia| apply XIN, XSB; lia| lia]. }
    destruct (Z_lt_dec r 0) as [RN|RNN].
    -  
      assert (RM1 : r = -1) by (clear - RES RN; lia). subst r.
      apply CU.cp_dwneg. intros y11.
      rewrite <- (Z.add_0_r (OB + wnx g)) in C8'.
      apply (KERR 0 (ghost_of d2) m2 d2);
        [lia| | reflexivity| exact DKE2| | exact DS| exact DC| exact DA| exact FR2| exact ST2| exact MI2| exact WMK2|
         exact C8'| exact C160'| exact C168m| exact C76'| ].
      + rewrite MSTEP, Z.add_0_r. reflexivity.
      + apply (KIT.gzk_cpost_weaken psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
                 sp tp LB LBL (fun a => X a \/ False) X lo m0 st0 d2 m2 LBL fc0 B RP2). intros a [H|[]]. exact H.
      + intros a Ha Hl H76 H8. exact (LAG2 a Ha Hl H76).
    - assert (R1 : 1 <= r <= Z.min (wno g - wnx g) 1073741824) by (clear - RES RNN WPOS; lia).
      set (g1 := GS.gz_set_next (wnx g + r) (GS.gz_set_again 0 g)).
      assert (MSTEP2 : WM.wr_out (ZH.hooksS ZHooksD.G0) (S f) g (ghost_of dk)
                       = WM.wr_out (ZH.hooksS ZHooksD.G0) f g1 (ghost_of d2)).
      { rewrite MSTEP. replace (r <? 0) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
      assert (WNX1 : wnx g1 = wnx g + r) by reflexivity.
      assert (WNO1 : wno g1 = wno g) by reflexivity.
      destruct (Z.eq_dec (wnx g + r) (wno g)) as [RA|RA].
      +  
        eapply (comp_wafter_doneU Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p (OB + wnx g) (OB + wno g) r ao frame m2 d2
                  F);
          [exact PRE0| exact RP2| exact XIN| exact XSB| exact P0| exact PB| lia| lia| lia| lia| exact AOR| exact FR2|
           exact FRS| exact ST2| exact MI2| exact C8'| exact C160'| exact C168m|].
        intros m3 y10 y12 y14 MU3 WM3 RP3 FR3 ST3 MI3 C8'' C160'' C168''.
        apply (KOK (ghost_of d2) m3 d2);
          [ | reflexivity| exact DKE2| exact RP3| exact DS| exact DC| exact DA| exact FR3| exact ST3| exact MI3|
            exact (FR.wmono_trans psegsUS _ _ _ WMK2 WM3)| exact C8''| exact C160''| exact C168''| | ].
        * rewrite MSTEP2.
          destruct f as [|f']; [exfalso; lia|].
          rewrite (wr_out_done f' g1 (ghost_of d2)) by (rewrite WNX1, WNO1; lia).
          unfold g1. rewrite RA. reflexivity.
        * apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ C76' WM3). intros a Ha. cbn [cells_size csize] in Ha.
          apply (munch1_agree _ _ m2 m3 MU3); lia.
        * intros a Ha Hl H76 H8. rewrite (munch1_agree _ _ m2 m3 MU3 a Ha H8). exact (LAG2 a Ha Hl H76).
      +  
        assert (R2 : wnx g + r < wno g) by lia.
        eapply (comp_wafter_moreU Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p (OB + wnx g) (OB + wno g) r frame m2 d2 F);
          [exact PRE0| exact RP2| exact XIN| exact XSB| exact P0| exact PB| lia| lia| lia| lia| exact FR2| exact FRS|
           exact ST2| exact MI2| exact C8'| exact C160'|].
        intros m3 y10 y12 y14 MU3 WM3 RP3 FR3 ST3 MI3 C8'' C160''.
        assert (AG3 : forall a, 0 <= a < 2^64 -> ~ (p + 8 <= a < p + 16) -> m3 (wa a) = m2 (wa a))
          by exact (munch1_agree _ _ m2 m3 MU3).
        assert (C28m : rw_cells psegsUS m3 (p + 28) [C4 (wz fd)]).
        { apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ C28' WM3). intros a Ha. cbn [cells_size csize] in Ha.
          apply AG3; lia. }
        assert (C76m : rw_cells psegsUS m3 (p + 76) [C4 (wz 0)]).
        { apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ C76' WM3). intros a Ha. cbn [cells_size csize] in Ha.
          apply AG3; lia. }
        assert (C168m3 : rw_cells psegsUS m3 (p + 168) [C4 (wz ao)]).
        { apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ C168m WM3). intros a Ha. cbn [cells_size csize] in Ha.
          apply AG3; lia. }
        assert (CINm : bytes_at psegsUS m3 (OB + wnx g) (map (Z_to_bv 8) (wsrc g))).
        { apply (bytes_at_agree psegsUS m2 m3 _ _ CIN2). intros a Ha.
          rewrite length_map, LBS, Z2Nat.id in Ha by lia.
          apply AG3; lia. }
        pose proof (bytes_at_skip psegsUS m3 _ _ (Z.to_nat r) ltac:(rewrite length_map, LBS; lia) CINm) as CIN3.
        rewrite skipn_map, <- (wsrc_adv g r ltac:(lia) ltac:(lia)), Z2Nat.id in CIN3 by lia.
        replace (OB + wnx g + r) with (OB + wnx g1) in CIN3, C8'' |- * by (rewrite WNX1; lia).
        change (wz (OB + wno g)) with (wz (OB + wno g1)).
        apply (IH Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p OB fd ao frame F g1 m3 d2 (wz 0));
          [exact PRE0| exact XIN| exact XSB| exact P0| exact PB| exact FD| exact GFD| exact FRS| exact AOR| exact OB0|
           rewrite WNX1, WNO1; lia| rewrite WNO1; exact NOA| | rewrite WNX1, WNO1; lia| rewrite WNX1, WNO1; lia|
           rewrite WNX1, WNO1; lia| | | exact RP3| exact DS| exact DC| exact DA| exact DKE2| exact FR3| exact ST3|
           exact C8''| exact C160''| exact C28m| exact C76m| exact C168m3| exact CIN3| | ].
        * intros a Ha. rewrite WNX1, WNO1 in Ha. apply SRCX. lia.
        * rewrite WNX1, WNO1. unfold g1. rewrite (wsrc_adv g r ltac:(lia) ltac:(lia)), length_skipn, LBS. lia.
        * unfold g1. rewrite (wsrc_adv g r ltac:(lia) ltac:(lia)). apply forall_skipn_keep. exact BYT.
        * intros gh' m4 d3 w1 w5 w6 w7 w10 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 EQ GH DKE3 RP4 DS3 DC3 DA3 FR4 ST4
                 MI4 WMK4 C8f C160f C168f C76f AG4.
          apply (KOK gh' m4 d3 w1 w5 w6 w7 w10 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31);
            [ | exact GH| exact DKE3| exact RP4| exact DS3| exact DC3| exact DA3| exact FR4| exact ST4| exact MI4|
              exact (FR.wmono_trans psegsUS _ _ _ (FR.wmono_trans psegsUS _ _ _ WMK2 WM3) WMK4)|
              exact C8f| exact C160f| exact C168f| exact C76f| ].
          -- rewrite MSTEP2, EQ. reflexivity.
          -- intros a Ha Hl H76 H8. rewrite (AG4 a Ha Hl H76 H8), (AG3 a Ha H8). exact (LAG2 a Ha Hl H76).
        * intros k' gh' m4 d4 w1 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 K' EQ GH DKE4 RP4 DS4 DC4 DA4 FR4
                 ST4 MI4 WMK4 C8f C160f C168f C76f AG4.
          rewrite WNX1, WNO1 in K'. rewrite WNX1 in C8f, EQ.
          replace (OB + (wnx g + r) + k') with (OB + wnx g + (r + k')) in C8f by lia.
          apply (KERR (r + k') gh' m4 d4 w1 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31);
            [lia| | exact GH| exact DKE4| exact RP4| exact DS4| exact DC4| exact DA4| exact FR4| exact ST4| exact MI4|
             exact (FR.wmono_trans psegsUS _ _ _ (FR.wmono_trans psegsUS _ _ _ WMK2 WM3) WMK4)|
             exact C8f| exact C160f| exact C168f| exact C76f| ].
          -- rewrite MSTEP2, EQ. replace (wnx g + r + k') with (wnx g + (r + k')) by lia. reflexivity.
          -- intros a Ha Hl H76 H8. rewrite (AG4 a Ha Hl H76 H8), (AG3 a Ha H8). exact (LAG2 a Ha Hl H76).
  Qed.

  

  Lemma comp_weLU : forall (Q : machine_state -> Prop) (p E e : Z) (c76 : word) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < E -> E + 4 <= 2^64 -> (E + 4 <= p \/ p + 248 <= E) -> -2^31 <= e < 2^31 ->
    rw_cells psegsUS m E [C4 (wz e)] -> rw_cells psegsUS m (p + 76) [C4 c76] -> mem_inv psegsUS m ->
    (forall m' : mem,
       FR.munch [(p + 76, p + 80)] m m' -> FR.wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' E [C4 (wz e)] -> rw_cells psegsUS m' (p + 76) [C4 (if e =? 11 then wz 1 else c76)] ->
       (e <> 11 -> m' = m) ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (if e =? 11 then wz 1 else wz e) (wz 11) x12 x13 x14 x15 x16
                              x17 x18 (wz E) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                       F (wz CU.CP_294) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz E) x20 x21 x22 x23 x24
                           x25 x26 x27 x28 x29 x30 x31)
                   F (wz CU.CP_280) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q p E e c76 m F fc x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 P0 PB E0 EB SEP ER CE CG MI K.
    destruct (Z.eq_dec e 11) as [->|NE].
    - apply (CU.cp_de_a _ p E c76 m F fc); [exact P0| exact PB| exact E0| exact EB| exact SEP| exact MI| exact CE| exact CG|].
      intros m' MU WM MI' CG' CE'. exact (K m' MU WM MI' CE' CG' (fun H => False_ind _ (H eq_refl))).
    - apply (CU.cp_de_n _ E e m F fc); [exact E0| exact EB| exact ER| exact NE| exact CE|].
      replace (if e =? 11 then wz 1 else c76) with c76 in K by (destruct (Z.eqb_spec e 11); [contradiction| reflexivity]).
      replace (if e =? 11 then wz 1 else wz e) with (wz e) in K
        by (destruct (Z.eqb_spec e 11); [contradiction| reflexivity]).
      exact (K m (FR.munch_refl _ m) (FR.wmono_refl psegsUS m) MI CE CG (fun _ => eq_refl)).
  Qed.

  

  Lemma comp_werr_preLU :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 fc : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p fl rt : Z) (c104 c108 : word) (frame : list cell)
           (m2 : mem) (d2 : DS) (F : bvmap 5 word)
           (y1 y5 y6 y7 x9 y11 y12 y13 y14 y15 y16 y17 x20 x21 x22 x23 y25 x26 x27 y28 y29 y30 y31 : word),
      cpre D T m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m0 st0 d2 m2 LBL fc B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      DState.d_sched32 d2 = DState.d_sched32 d0 -> DState.d_cfg d2 = DState.d_cfg d0 ->
      DState.d_alloc_n d2 = DState.d_alloc_n d0 ->
      0 < p -> p + 248 <= ATOP ->
      rw_cells psegsUS m2 (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk psegsUS m2 lo (bv_unsigned sp + -96) -> mem_inv psegsUS m2 ->
      rw_cells psegsUS m2 (p + 76) [C4 (wz 0)] ->
      rw_cells psegsUS m2 (p + 104) [C4 c104] -> rw_cells psegsUS m2 (p + 108) [C4 c108] ->
      0 <= fl <= 5 -> -2^31 <= rt < 2^31 ->
      -2^31 <= DslZlibS.zt_errno (DState.d_t d2) < 2^31 ->
      (forall (m3 m4 : mem) (b0 : word),
         FR.munch [(p + 76, p + 80)] m2 m3 -> FR.wmono psegsUS m2 m3 ->
         rw_cells psegsUS m3 (p + 76) [C4 (if DslZlibS.zt_errno (DState.d_t d2) =? 11 then wz 1 else wz 0)] ->
         (DslZlibS.zt_errno (DState.d_t d2) <> 11 -> m3 = m2) ->
         (fl <> 4 -> m4 = m3) ->
         (fl = 4 -> rt = 1 -> FR.munch [(p + 104, p + 108)] m3 m4 /\ rw_cells psegsUS m4 (p + 104) [C4 (wz 1)]) ->
         (fl = 4 -> rt <> 1 -> FR.munch [(p + 108, p + 112)] m3 m4 /\ rw_cells psegsUS m4 (p + 108) [C4 (wz 1)]) ->
         FR.wmono psegsUS m3 m4 -> mem_inv psegsUS m4 ->
         cpost sp tp LB LBL X lo m0 st0 d2 m4 LBL fc B ->
         rw_cells psegsUS m4 (bv_unsigned sp + -96) frame -> stk psegsUS m4 lo (bv_unsigned sp + -96) ->
         AddrUS.d_errmsgstr <= bv_unsigned b0 ->
         bv_unsigned b0 + Z.of_nat (length (StrError.strerror_m (DslZlibS.zt_errno (DState.d_t d2)))) + 1
           <= AddrUS.d_errmsgstr + AddrUS.dz_errmsgstr ->
         bytes_at psegsUS m4 (bv_unsigned b0)
           (map (Z_to_bv 8) (StrError.strerror_m (DslZlibS.zt_errno (DState.d_t d2)) ++ [0])) ->
         evt psegsUS Q (MS (mkR (wz CU.CP_2d4) (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) x9 (wz p)
                                (wz (-1)) b0 y13 y14 y15 y16 y17 (wz fl) (wz (-1)) x20 x21 x22 x23
                                (wz rt) y25 x26 x27 y28 y29 y30 y31)
                         F (wz AddrUS.f_gz_error) fc None m4 (seg_rom psegsUS))) ->
      evt psegsUS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) x9 (wz (-1)) y11 y12 y13 y14
                             y15 y16 y17 (wz fl) (wz (bv_unsigned tp + -164)) x20 x21 x22 x23 (wz rt) y25 x26 x27 y28 y29
                             y30 y31)
                      F (wz CU.CP_280) fc None m2 (seg_rom psegsUS)).
  Proof.
    intros Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p fl rt c104 c108 frame m2 d2 F
           y1 y5 y6 y7 x9 y11 y12 y13 y14 y15 y16 y17 x20 x21 x22 x23 y25 x26 x27 y28 y29 y30 y31
           PRE0 RP XIN XSB DS DC DA P0 PB FR FRS STk MI C76 C104 C108 FLR RTR ER K.
    pose proof PRE0 as ((HR0 & _ & _ & _ & HSPB & (_ & _ & LOD & _ & _ & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    pose proof RP as ((MIk & STkk & RAk & RHk & LRk & RPk & SCk & ECk & SRk & LSk) & XPk & NDk & IDSk).
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
    assert (ENN : 0 < bv_unsigned tp + -164).
    { pose proof GZ_ERRNO_NONNULL as H. unfold GZ_ERRNO_NONNULL_lawSU.GZ_ERRNO_NONNULL in H. rewrite <- HTP in H.
      clear - H. lia. }
    assert (SEPH : bv_unsigned tp + -164 + 4 <= p \/ p + 248 <= bv_unsigned tp + -164).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (errno_addr (Z_to_bv 64 RATPS)) 4 (or_introl (conj eq_refl eq_refl))) as [H|H];
        rewrite <- HTP in H; [right| left]; exact H. }
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW st0 _ m0 k HR0 Hk)))).
    assert (APT : TS.SYS_END SYS_B <= p \/ p + 248 <= TS.PLAN_TAB SYS_B).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl)))
        as [H|H]; [right| left]; clear - H; lia. }
    pose proof (@KIT.gzk_store_cpost rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS
                  GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW) as STORE.
     
    assert (KEEPST : forall (ma mb : mem) (lo1 hi1 : Z), 0 <= lo1 -> hi1 <= 248 ->
              cpost sp tp LB LBL X lo m0 st0 d2 ma LBL fc B -> rw_cells psegsUS ma (bv_unsigned sp + -96) frame ->
              stk psegsUS ma lo (bv_unsigned sp + -96) ->
              FR.munch [(p + lo1, p + hi1)] ma mb -> FR.wmono psegsUS ma mb -> mem_inv psegsUS mb ->
              rw_cells psegsUS mb (bv_unsigned tp + -164) [C4 (wz (DslZlibS.zt_errno (DState.d_t d2)))] ->
              cpost sp tp LB LBL X lo m0 st0 d2 mb LBL fc B /\ rw_cells psegsUS mb (bv_unsigned sp + -96) frame
              /\ stk psegsUS mb lo (bv_unsigned sp + -96)).
    { intros ma mb lo1 hi1 L1 H1 RPa FRa STa MUb WMb MIb CEb.
      pose proof RPa as ((_ & _ & _ & _ & _ & _ & SCa & _ & _ & _) & _ & _ & _).
      assert (AGb : forall a, 0 <= a < 2^64 -> ~ (p + lo1 <= a < p + hi1) -> mb (wa a) = ma (wa a))
        by exact (munch1_agree _ _ ma mb MUb).
      assert (FRb : rw_cells psegsUS mb (bv_unsigned sp + -96) frame).
      { apply (GSP.rw_cells_agree psegsUS ma mb _ _ FRa WMb). intros a Ha. rewrite FRS in Ha.
        apply AGb; clear - Ha PB HATOP LOD SPR HA0 L1 H1 HD_WRITE; lia. }
      assert (STb : stk psegsUS mb lo (bv_unsigned sp + -96)).
      { apply (FR.stk_transport_disjoint psegsUS _ ma mb lo (bv_unsigned sp + -96) STa MUb WMb). cbn.
        clear - PB HATOP LOD L1 H1 HD_WRITE; lia. }
      assert (STFb : stk psegsUS mb lo (bv_unsigned sp)).
      { pose proof (FR.stk_of_rw_cells psegsUS mb _ _ FRb) as SK. rewrite FRS in SK.
        replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SK by (clear; lia).
        exact (FR.stk_merge psegsUS mb lo (bv_unsigned sp + -96) (bv_unsigned sp) STb SK
                 ltac:(clear - LOD HD_WRITE; lia)). }
      split; [| split; [exact FRb| exact STb]].
      apply (STORE sp tp LB LBL X lo m0 st0 d2 ma LBL fc B d2 mb RPa HTP HATOP ltac:(clear - LOD HD_WRITE; lia) HSPB BLW
               WMb MIb STFb); [| | | reflexivity| reflexivity| reflexivity| reflexivity].
      - intros x Hx1 Hx2 Hx3. apply MUb. cbn [FR.outside]. split; [| exact I].
        intros Hp; apply Hx2. split; [apply XSB; clear - Hp L1 H1; lia| apply XIN, XSB; clear - Hp L1 H1; lia].
      - apply (SCP.sys_cells_magree psegsUS SYS_B _ ma mb _ (munch1_magree psegsUS _ _ ma mb MUb WMb)); [| exact SCa].
        intros a Ha. unfold TS.PLAN_TAB, TS.SYS_END in *. clear - Ha APT L1 H1; lia.
      - exact CEb. }
     
    assert (CEKEEP : forall (ma mb : mem) (lo1 hi1 : Z), 0 <= lo1 -> hi1 <= 248 ->
              FR.munch [(p + lo1, p + hi1)] ma mb -> FR.wmono psegsUS ma mb ->
              rw_cells psegsUS ma (bv_unsigned tp + -164) [C4 (wz (DslZlibS.zt_errno (DState.d_t d2)))] ->
              rw_cells psegsUS mb (bv_unsigned tp + -164) [C4 (wz (DslZlibS.zt_errno (DState.d_t d2)))]).
    { intros ma mb lo1 hi1 L1 H1 MUb WMb CEa.
      apply (GSP.rw_cells_agree psegsUS ma mb _ _ CEa WMb). intros a Ha. cbn [cells_size csize] in Ha.
      apply (munch1_agree _ _ ma mb MUb); clear - Ha SEPH L1 H1 TPRg ENN; lia. }
    set (e := DslZlibS.zt_errno (DState.d_t d2)) in *.
     
    apply (comp_weLU _ p (bv_unsigned tp + -164) e (wz 0) m2 F fc);
      [clear - P0; lia| clear - PB HA1; lia| clear - ENN; lia| clear - TPRg; lia| exact SEPH| exact ER| exact ECk|
       exact C76| exact MIk|].
    intros m3 MU3 WM3 MI3 CE3 C763 M32.
    destruct (KEEPST m2 m3 76 80 ltac:(clear; lia) ltac:(clear; lia) RP FR STk MU3 WM3 MI3 CE3) as (RP3 & FR3 & ST3).
    assert (AG3 : forall a, 0 <= a < 2^64 -> ~ (p + 76 <= a < p + 80) -> m3 (wa a) = m2 (wa a))
      by exact (munch1_agree _ _ m2 m3 MU3).
    assert (C1043 : rw_cells psegsUS m3 (p + 104) [C4 c104]).
    { apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ C104 WM3). intros a Ha. cbn [cells_size csize] in Ha.
      apply AG3; clear - Ha P0 PB HA1; lia. }
    assert (C1083 : rw_cells psegsUS m3 (p + 108) [C4 c108]).
    { apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ C108 WM3). intros a Ha. cbn [cells_size csize] in Ha.
      apply AG3; clear - Ha P0 PB HA1; lia. }
     
    assert (TAIL : forall (m4 : mem) (x10' x11' : word),
              (fl <> 4 -> m4 = m3) ->
              (fl = 4 -> rt = 1 -> FR.munch [(p + 104, p + 108)] m3 m4 /\ rw_cells psegsUS m4 (p + 104) [C4 (wz 1)]) ->
              (fl = 4 -> rt <> 1 -> FR.munch [(p + 108, p + 112)] m3 m4 /\ rw_cells psegsUS m4 (p + 108) [C4 (wz 1)]) ->
              FR.wmono psegsUS m3 m4 -> mem_inv psegsUS m4 ->
              cpost sp tp LB LBL X lo m0 st0 d2 m4 LBL fc B ->
              rw_cells psegsUS m4 (bv_unsigned sp + -96) frame -> stk psegsUS m4 lo (bv_unsigned sp + -96) ->
              rw_cells psegsUS m4 (bv_unsigned tp + -164) [C4 (wz e)] ->
              evt psegsUS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) x9 x10' x11' y12 y13 y14
                                     y15 y16 y17 (wz fl) (wz (bv_unsigned tp + -164)) x20 x21 x22 x23 (wz rt) y25 x26 x27
                                     y28 y29 y30 y31)
                              F (wz CU.CP_2b8) fc None m4 (seg_rom psegsUS))).
    { intros m4 x10' x11' M43 MR MF WM4 MI4 RP4 FR4 ST4 CE4.
      apply (CU.cp_dlerr _ (bv_unsigned tp + -164) e m4 F fc);
        [clear - ENN; lia| clear - TPRg; lia| exact ER| exact CE4|].
      apply CU.cp_se.
      pose proof (@KIT.gzk_pre_k rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                    rclientS GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0
                    GZ_RPRES_CLIENT GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RHEAP_TLS0 D T 0 0 96
                    m0 st0 d0 LB LBL ra (wz CU.CP_2c0) sp tp fc0 lo B X st0 d2 m4 LBL fc) as CP1.
      specialize (CP1 ltac:(clear; lia) eq_refl ltac:(clear; lia) ltac:(clear - HD_WRITE; lia)
                    ltac:(clear - HT_ERR; unfold GO.GZERROR_TICKS in *; lia) PRE0 RP4 XIN DS DC DA
                    ltac:(replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by lia; exact ST4)
                    ltac:(unfold CU.CP_2c0; rewrite unsigned_lit by lia; reflexivity)).
      pose proof CP1 as (_ & (_ & _ & _ & _ & _ & _ & (LT & L & c & RL & RC & _) & _)).
      eapply (CD.comp_scall_at H_STRERR CU.CP_2c0 _ m4 F fc e L c);
        [unfold CU.CP_2c0; lia| unfold CU.CP_2c0; reflexivity| reflexivity| exact ER| exact LT| exact RL| exact RC|
         exact MI4|].
      intros b0 b1 b2 B1 B2 BA.
      apply (CU.cp_ge _ p m4 F fc).
      exact (K m3 m4 b0 MU3 WM3 C763 M32 M43 MR MF WM4 MI4 RP4 FR4 ST4 B1 B2 BA). }
    destruct (Z.eq_dec fl 4) as [F4|F4].
    - destruct (Z.eq_dec rt 1) as [R1|R1].
      +  
        rewrite F4, R1. rewrite F4, R1 in TAIL.
        apply (CU.cp_df_r _ p c104 m3 F fc); [clear - P0; lia| clear - PB HA1; lia| exact MI3| exact C1043|].
        intros m4 MU4 WM4 MI4 C1044.
        pose proof (CEKEEP m3 m4 104 108 ltac:(clear; lia) ltac:(clear; lia) MU4 WM4 CE3) as CE4.
        destruct (KEEPST m3 m4 104 108 ltac:(clear; lia) ltac:(clear; lia) RP3 FR3 ST3 MU4 WM4 MI4 CE4)
          as (RP4 & FR4 & ST4).
        apply (TAIL m4 (wz 4) (wz 1)); [intros H; exfalso; apply H; reflexivity| intros _ _; exact (conj MU4 C1044)|
                                        intros _ H; exfalso; apply H; reflexivity| exact WM4| exact MI4| exact RP4|
                                        exact FR4| exact ST4| exact CE4].
      +  
        rewrite F4. rewrite F4 in TAIL.
        apply (CU.cp_df_f _ p rt c108 m3 F fc); [clear - P0; lia| clear - PB HA1; lia| exact RTR| exact R1| exact MI3|
                                                 exact C1083|].
        intros m4 MU4 WM4 MI4 C1084.
        pose proof (CEKEEP m3 m4 108 112 ltac:(clear; lia) ltac:(clear; lia) MU4 WM4 CE3) as CE4.
        destruct (KEEPST m3 m4 108 112 ltac:(clear; lia) ltac:(clear; lia) RP3 FR3 ST3 MU4 WM4 MI4 CE4)
          as (RP4 & FR4 & ST4).
        apply (TAIL m4 (wz 1) (wz 1)); [intros H; exfalso; apply H; reflexivity| intros _ H; exfalso; exact (R1 H)|
                                        intros _ _; exact (conj MU4 C1084)| exact WM4| exact MI4| exact RP4| exact FR4|
                                        exact ST4| exact CE4].
    -  
      apply (CU.cp_df_o _ fl m3 F fc); [exact FLR| exact F4|].
      apply (TAIL m3 (wz 4) (wz 11)); [intros _; reflexivity| intros H; exfalso; exact (F4 H)|
                                       intros H; exfalso; exact (F4 H)| exact (FR.wmono_refl psegsUS m3)| exact MI3|
                                       exact RP3| exact FR3| exact ST3| exact CE3].
  Qed.

   
   
   
   
  Hypothesis H_DEFL : @GzDeflCallSU.gz_deflate_stmtU rc gz_defrep.
   
  Hypothesis HD_DEFL : 96 + ZdStmtDU.ZD_STACK_U <= D.
   
  Hypothesis BR_DCALL_PRE : forall (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (b : N) (os : list Z) (q : Z),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_size g <> 0 -> GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) ->
    GS.gz_next_out g = GS.GpBuf q -> GS.gz_avail_out g = WM.zlen os - q ->
    exists ia NI kout j2,
      L b = Some kout /\ gz_defrep m L (p + 136) z ds
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.zs_cursors m (p + 136) NI (GS.gz_avail_in g)
           (blk_addr kout + q) (GS.gz_avail_out g)
      /\ (GS.gz_avail_in g <> 0 -> NI = GSP.gz_ptr_val ia (GS.gz_next_in g))
      /\ rw_cells psegsUS m (blk_addr kout + q) [CB (Z.to_nat (GS.gz_avail_out g)) j2]
      /\ 0 <= q /\ WM.zlen os <= blk_size kout
      /\ (forall bi si, GS.gz_in g = Some (bi, si) -> exists ki, L bi = Some ki /\ blk_addr ki = ia).
  Hypothesis BR_DUPD : forall (m m' : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (z' : ZIface.zstrm) (ds' : DeflateState.deflate_state) (o : list Z) (c : Z)
      (b : N) (os : list Z) (q : Z) (kout : block) (W : list (Z * Z)) (NI : Z) (junk' : list byte),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_size g <> 0 -> GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) ->
    GS.gz_next_out g = GS.GpBuf q -> GS.gz_avail_out g = WM.zlen os - q -> L b = Some kout ->
    0 <= c <= GS.gz_avail_in g -> WM.zlen o <= GS.gz_avail_out g -> Forall (fun x => 0 <= x < 256) o ->
    GS.gz_def_blks ds' = GS.gz_def_blks ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds' ->
    FR.munch W m m' -> FR.wmono psegsUS m m' -> (p + 248 <= AddrUS.img_lo \/ AddrUS.img_hi <= p) ->
    FR.disjoint_from W p 136 ->
    (forall k, L (GS.gz_path_blk g) = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    (forall bi si k, GS.gz_in g = Some (bi, si) -> L bi = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    (forall bm sm k, GS.gz_msg g = GS.GzMsg bm sm -> L bm = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    FR.disjoint_from W (blk_addr kout) q ->
    gz_defrep m' L (p + 136) z' ds' ->
    rw_cells psegsUS m' (p + 136) [C8 (wz NI)] ->
    rw_cells psegsUS m' (p + 144) [C4 (wz (GS.gz_avail_in g - c))] ->
    rw_cells psegsUS m' (p + 160) [C8 (wz (blk_addr kout + q + WM.zlen o))] ->
    rw_cells psegsUS m' (p + 168) [C4 (wz (GS.gz_avail_out g - WM.zlen o))] ->
    (GS.gz_avail_in g - c <> 0 -> exists bi si ki, GS.gz_in g = Some (bi, si) /\ L bi = Some ki
                                   /\ NI = GSP.gz_ptr_val (blk_addr ki) (WM.ptr_add (GS.gz_next_in g) c)) ->
    rw_cells psegsUS m' (blk_addr kout + q)
      [CB (length o) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes o);
       CB (Z.to_nat (GS.gz_avail_out g - WM.zlen o)) junk'] ->
    GSP.gzrep psegsUS gz_defrep gz_infrep m' L p (comp_dupd g z' ds' o c).
  Hypothesis BR_DWIN : forall (st : PState) (LB : list block) (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst)
      (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (b : N) (os : list Z) (kout : block) (q ao lo sp : Z),
    GSP.gz_in_heap L g LB -> RHEAP st LB m -> GSP.gz_apart L g p -> GSP.blk_is L (GS.gz_self g) p 248 ->
    GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) -> L b = Some kout ->
    0 <= q -> 0 <= ao -> q + ao <= blk_size kout -> ATOP <= lo ->
    FR.disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L (p + 136) ds
                        ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)]) p 136
    /\ (forall k, L (GS.gz_path_blk g) = Some k ->
          FR.disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L (p + 136) ds
                              ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)]) (blk_addr k) (blk_size k))
    /\ (forall bi si k, GS.gz_in g = Some (bi, si) -> L bi = Some k ->
          FR.disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L (p + 136) ds
                              ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)]) (blk_addr k) (blk_size k))
    /\ (forall bm sm k, GS.gz_msg g = GS.GzMsg bm sm -> L bm = Some k ->
          FR.disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L (p + 136) ds
                              ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)]) (blk_addr k) (blk_size k))
    /\ FR.disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L (p + 136) ds
                           ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)]) (blk_addr kout) q.
  Hypothesis BR_STK : forall (st : PState) (LB : list block) (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst)
      (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (lo : Z) (sp : word),
    GSP.gz_in_heap L g LB -> RHEAP st LB m -> GSP.blk_is L (GS.gz_self g) p 248 -> GS.gz_strm g = GS.GzDef z ds ->
    ATOP <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.stk_apart L (p + 136) ds lo sp.
  Hypothesis BR_OUTP : forall (st : PState) (LB : list block) (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst)
      (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (b : N) (os : list Z) (kout : block) (q ao : Z),
    GSP.gz_in_heap L g LB -> RHEAP st LB m -> GSP.blk_is L (GS.gz_self g) p 248 ->
    GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) -> L b = Some kout ->
    0 <= q -> 0 <= ao -> q + ao <= blk_size kout ->
    forall a, blk_addr kout + q - 1 <= a < blk_addr kout + q + ao ->
      ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.fp_strm (p + 136) a
      /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.fp_blks L
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a.

   
  Let comp_in_notin_strm := CD.comp_in_notin_strm.
  Let comp_strm_in_blks := CD.comp_strm_in_blks.
  Let comp_inp_below := @CD.comp_inp_below RHEAP GZ_RHEAP_GAP.
  Let comp_in_ne_out := CD.comp_in_ne_out.
  Let comp_cell104 := @CD.comp_cell104 gz_defrep gz_infrep.
  Let comp_rfcells := @CD.comp_rfcells gz_defrep gz_infrep.
  Let comp_xown_fp := @CD.comp_xown_fp gz_defrep gz_infrep.
  Let comp_wcells := @CD.comp_wcells gz_defrep gz_infrep.
  Let comp_inb := @CD.comp_inb gz_defrep gz_infrep.
  Let comp_fields := @CD.comp_fields gz_defrep gz_infrep.
  Let comp_gzrep_wout := @CD.comp_gzrep_wout gz_defrep gz_infrep FDH FIH.
  Let comp_gzrep_bufr := @CD.comp_gzrep_bufr gz_defrep gz_infrep FDH FIH.
  Let cpre_fc := @CD.cpre_fc rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S.
  Let comp_gzfp_below_r := @CD.comp_gzfp_below_r rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW.
  Let comp_gzfp_listed_r := @CD.comp_gzfp_listed_r gz_defrep gz_infrep.

  

   
   
  Definition comp_strlist (LB LBL : list block) : list block := LB.
  Hypothesis GZ_RCLIENT_MONO : GC.GZ_RCLIENT_MONO rclientS.
   
  Hypothesis GZ_RCLIENT_SPLIT : GC.GZ_RCLIENT_SPLIT rclientS.
  

  

  Hypothesis GZ_RCLIENT_NOT_LBL :
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRclientNotLblS.GZ_RCLIENT_NOT_LBL rc RHEAP rclientS.
  

  Definition comp_nik3 (g : GS.gzst) (ia qi : Z) : Prop :=
    comp_nik g ia qi \/ (GS.gz_next_in g = GS.GpAt (ia + qi) /\ (0 < GS.gz_avail_in g -> 0 < ia + qi)).
  

  Definition comp_inroom (LBs : list block) (sp tp : word) (X : Z -> Prop) (m0 : mem) (g : GS.gzst)
      (ext : list Z) (ki : block) (qi : Z) : Prop :=
    match GS.gz_next_in g with
    | GS.GpBuf _ => qi + GS.gz_avail_in g <= blk_size ki
    | GS.GpAt _ =>
        

        (GS.gz_avail_in g = 0 /\ blk_addr ki + qi = 0)
        \/ exists a0 n0, 0 < n0 /\ 0 < a0 /\ a0 <= blk_addr ki + qi /\ blk_addr ki + qi + GS.gz_avail_in g <= a0 + n0
             /\ a0 + n0 < 2 ^ 63
             /\ GC.gz_str_kept SYS_B sched_fp rclientS LBs sp tp a0 n0
             /\ (0 < GS.gz_avail_in g -> forall x, a0 <= x < a0 + n0 -> ~ X x)
             /\ bytes_at psegsUS m0 (blk_addr ki + qi) (map (Z_to_bv 8) (WM.in_src g ext))
    end.
  

  Definition comp_entry_gpat0 (LB : list block) (sp tp : word) (L : N -> option block) (p : Z) (g : GS.gzst) : Prop :=
    forall a, GS.gz_next_in g = GS.GpAt a -> GS.gz_avail_in g = 0 ->
      a = 0 \/ (exists n0, 0 < n0 /\ 0 < a /\ a + n0 < 2 ^ 63
                /\ GC.gz_str_kept SYS_B sched_fp rclientS LB sp tp a n0
                /\ (forall x, a <= x < a + n0 -> ~ GSP.gzfp L p g x)).
   
  Definition comp_winv_at (g : GS.gzst) (ext : list Z) : Prop :=
    GS.gz_mode g = GS.GZ_WRITE /\ GS.gz_size g <> 0 /\ GS.gz_size g = GS.gz_want g /\ GS.gz_direct g = 0
    /\ 2 * GS.gz_want g <= 8388640
    /\ (exists z ds, GS.gz_strm g = GS.GzDef z ds /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvDef.gz_dinv z ds
          /\ DeflateState.ds_gzhead ds = 0
          /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.deflateStateCheck ds = false)
    /\ (exists b os q, GS.gz_out g = Some (b, os) /\ WM.zlen os = GS.gz_size g /\ Forall (fun x => 0 <= x < 256) os
          /\ GS.gz_next_out g = GS.GpBuf q /\ 0 <= GS.gz_next g <= q /\ q <= GS.gz_size g
          /\ GS.gz_avail_out g = GS.gz_size g - q)
    /\ (exists bi bsi a, GS.gz_in g = Some (bi, bsi) /\ WM.zlen bsi = 2 * GS.gz_want g
          /\ Forall (fun x => 0 <= x < 256) bsi
          /\ GS.gz_next_in g = GS.GpAt a /\ 0 <= GS.gz_avail_in g < 2 ^ 31 /\ a + GS.gz_avail_in g < 2 ^ 63
          /\ GS.gz_avail_in g <= Z.of_nat (length ext) /\ WM.byte_list ext)
    /\ length (WM.in_src g ext) = Z.to_nat (GS.gz_avail_in g).
   
  Definition comp_xfacts (LBs : list block) (sp tp : word) (X : Z -> Prop) (m0 m : mem) (p : Z)
      (g0 g' : GS.gzst) (ext' : list Z) (bi : N) (bsi : list Z) (ki : block) (b : N) : Prop :=
    (comp_winv g' ext' \/ comp_winv_at g' ext') /\ GS.gz_blks g' = GS.gz_blks g0 /\ GS.gz_in g' = Some (bi, bsi)
    /\ (exists os', GS.gz_out g' = Some (b, os'))
    /\ (exists qi', comp_nik3 g' (blk_addr ki) qi' /\ rw_cells psegsUS m (p + 136) [C8 (wz (blk_addr ki + qi'))]
                    /\ comp_inroom LBs sp tp X m0 g' ext' ki qi')
    /\ (forall q0, GS.gz_next_in g0 = GS.GpBuf q0 -> exists q', GS.gz_next_in g' = GS.GpBuf q').
  Lemma comp_xfacts_trans : forall LBs sp tp X m0 m p g0 g3 g' ext' bi bsi ki b,
    comp_xfacts LBs sp tp X m0 m p g3 g' ext' bi bsi ki b -> GS.gz_blks g3 = GS.gz_blks g0 ->
    (forall q0, GS.gz_next_in g0 = GS.GpBuf q0 -> exists q3, GS.gz_next_in g3 = GS.GpBuf q3) ->
    comp_xfacts LBs sp tp X m0 m p g0 g' ext' bi bsi ki b.
  Proof.
    intros LBs sp tp X m0 m p g0 g3 g' ext' bi bsi ki b (W & BL & EI & EO & QX & GP) E NE.
    split; [exact W|]. split; [exact (eq_trans BL E)|]. split; [exact EI|]. split; [exact EO|]. split; [exact QX|].
    intros q0 H0. destruct (NE q0 H0) as (q3 & H3). exact (GP q3 H3).
  Qed.

   
  Lemma comp_inp_negU : forall (st : PState) (LB : list block) (m : mem) (L : N -> option block) (p : Z)
      (g : GS.gzst) (z : ZIface.zstrm) (ds : DeflateState.deflate_state),
    GSP.gz_in_heap L g LB -> RHEAP st LB m -> GSP.blk_is L (GS.gz_self g) p 248 -> GS.gz_strm g = GS.GzDef z ds ->
    forall a, a < 0 ->
      ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.fp_strm (p + 136) a
      /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.fp_blks L
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a.
  Proof.
    intros st LB m L p g z ds GIH RH BIS ES a Ha.
    pose proof GIH as (ND0 & HIN & INJ).
    pose proof BIS as (ks & Lks & Aks & Nks).
    destruct (HIN (GS.gz_self g) ltac:(left; reflexivity)) as (ks' & Lks' & Iks).
    rewrite Lks in Lks'. injection Lks' as <-.
    pose proof (GZ_RHEAP_POS st LB m ks RH Iks) as POSs.
    split.
    - intros FS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.fp_strm in FS.
      match type of FS with context [Z.of_N ?s] => assert (E112 : Z.of_N s = 112) by reflexivity end.
      rewrite E112 in FS. first [clear - FS Ha POSs Aks; lia| zlia].
    - intros (d & kd & Hd & Ld & Hr).
      assert (DS : In d (GS.gz_strm_blks (GS.gz_strm g))) by (rewrite ES; exact Hd).
      destruct (HIN d (comp_strm_in_blks g d DS)) as (kd' & Ld' & Ikd).
      rewrite Ld in Ld'. injection Ld' as <-.
      pose proof (GZ_RHEAP_POS st LB m kd RH Ikd) as POSd.
      first [clear - Hr Ha POSd; lia| zlia].
  Qed.

  

  Lemma comp_forall_skipn : forall (P : Z -> Prop) (n : nat) (l : list Z), Forall P l -> Forall P (skipn n l).
  Proof.
    intros P n. induction n as [|n IH]; intros l H; [exact H|].
    destruct l as [|x l]; [constructor|]. inversion H as [|y l' Hy Hl]; subst. cbn [skipn]. exact (IH l Hl).
  Qed.
  Lemma comp_skipn_map_firstn : forall (f : Z -> byte) (n m : nat) (l : list Z),
    skipn n (map f (firstn m l)) = map f (firstn (m - n) (skipn n l)).
  Proof.
    intros f n. induction n as [|n IH]; intros m l.
    - cbn [skipn]. rewrite Nat.sub_0_r. reflexivity.
    - destruct m as [|m]; [reflexivity|].
      destruct l as [|x l]; [cbn [firstn map skipn]; first [rewrite firstn_nil; reflexivity| destruct (m - n)%nat; reflexivity]|].
      cbn [firstn map skipn Nat.sub]. exact (IH m l).
  Qed.
  Lemma comp_winv_at_na : forall g ext x y, comp_winv_at g ext ->
    (forall b os q, GS.gz_out g = Some (b, os) -> GS.gz_next_out g = GS.GpBuf q -> GS.gz_next g <= x <= q) ->
    comp_winv_at (GS.gz_set_next x (GS.gz_set_again y g)) ext.
  Proof.
    intros g ext x y (MD & SZ & SW & DR & W2 & STRM & (b & os & q & EO & LO & BO & EQ & NX & QS & AO) & INB & LBS) HX.
    pose proof (HX b os q EO EQ) as Hx.
    split; [exact MD|]. split; [exact SZ|]. split; [exact SW|]. split; [exact DR|]. split; [exact W2|].
    split; [exact STRM|]. split; [| split; [exact INB| exact LBS]].
    exists b, os, q. cbn [GS.gz_out GS.gz_set_next GS.gz_set_again GS.gz_next_out GS.gz_next GS.gz_avail_out GS.gz_size].
    repeat split; try assumption; lia.
  Qed.
  Lemma comp_winv_at_reset : forall g ext, comp_winv_at g ext ->
    comp_winv_at (GS.gz_set_next 0 (GS.gz_set_next_out (GS.GpBuf 0) (GS.gz_set_avail_out (GS.gz_size g) g))) ext.
  Proof.
    intros g ext (MD & SZ & SW & DR & W2 & STRM & (b & os & q & EO & LO & BO & EQ & NX & QS & AO) & INB & LBS).
    split; [exact MD|]. split; [exact SZ|]. split; [exact SW|]. split; [exact DR|]. split; [exact W2|].
    split; [exact STRM|]. split; [| split; [exact INB| exact LBS]].
    exists b, os, 0. cbn [GS.gz_out GS.gz_set_next GS.gz_set_next_out GS.gz_set_avail_out GS.gz_next_out GS.gz_next
                          GS.gz_avail_out GS.gz_size].
    repeat split; try assumption; lia.
  Qed.
  Lemma comp_g2_winv_at : forall (g : GS.gzst) (ext : list Z), comp_winv_at g ext -> comp_winv_at (comp_g2 g) ext.
  Proof. intros g ext W. unfold comp_g2. destruct (GS.gz_avail_out g =? 0); [apply comp_winv_at_reset|]; exact W. Qed.
  Lemma comp_winv_at_src_bytes : forall g ext, comp_winv_at g ext ->
    Forall (fun x => 0 <= x < 256) (WM.in_src g ext).
  Proof.
    intros g ext (_ & _ & _ & _ & _ & _ & _ & (bi & bsi & a & _ & _ & _ & NQ & _ & _ & _ & BL) & _).
    unfold WM.in_src. rewrite NQ. unfold WM.zfirst. apply forall_firstn_keep. exact BL.
  Qed.
  Lemma comp_winv_at_dupd : forall (g : GS.gzst) (ext : list Z) (fl : Z) (z : ZIface.zstrm)
      (ds ds' : DeflateState.deflate_state) (zr : ZIface.ZRet),
    comp_winv_at g ext -> GS.gz_strm g = GS.GzDef z ds ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateGz.deflate_gm
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header_zero ds
      (ZIface.mkZCall (WM.in_src g ext) (GS.gz_avail_out g) z) fl = (ds', zr) ->
    0 <= fl < 16 -> 0 <= ZIface.zr_consumed zr <= GS.gz_avail_in g ->
    WM.zlen (ZIface.zr_output zr) <= GS.gz_avail_out g -> Forall (fun x => 0 <= x < 256) (ZIface.zr_output zr) ->
    comp_winv_at (comp_dupd g (ZIface.zr_strm zr) ds' (ZIface.zr_output zr) (ZIface.zr_consumed zr))
                 (snd (WM.in_adv g ext (ZIface.zr_consumed zr))).
  Proof.
    intros g ext fl z ds ds' zr WV ES DG FLR C0 OL OB.
    pose proof WV as (MD & SZ & SW & DR & W2 & (z0 & ds0 & ES0 & DV & GH & CK) & (b & os & q & EO & LO & BO & EQ & NX & QS & AO)
                      & (bi & bsi & a & EI & LI & BI & NQ & AV & AT & AL & BL) & LBS).
    rewrite ES in ES0. injection ES0 as <- <-.
    assert (ZC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.RefDeflateRel.zcall_ok
                   (ZIface.mkZCall (WM.in_src g ext) (GS.gz_avail_out g) z)).
    { apply (comp_zcall_ok z ds); [exact DV| lia| rewrite LBS; lia| exact (comp_winv_at_src_bytes g ext WV)]. }
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvFacts.defl_gm_keep z ds (WM.in_src g ext)
                (GS.gz_avail_out g) fl ds' zr DV GH CK ZC FLR DG) as (DV' & GH' & CK' & _).
    clear DG ZC.
    set (c := ZIface.zr_consumed zr) in *. set (o := ZIface.zr_output zr) in *.
    assert (SPL : WM.zlen (WM.splice os q o) = WM.zlen os) by (apply comp_splice_len; unfold WM.zlen in *; lia).
    assert (SPB : Forall (fun x => 0 <= x < 256) (WM.splice os q o)) by (apply comp_splice_bytes; assumption).
    unfold comp_dupd, WM.in_adv. rewrite EQ, NQ. cbn [fst snd WM.ptr_off WM.ptr_add].
    split; [exact MD|]. split; [exact SZ|]. split; [exact SW|]. split; [exact DR|]. split; [exact W2|].
    split.
    { exists (ZIface.zr_strm zr), ds'. split; [reflexivity|]. split; [exact DV'|]. split; [exact GH'| exact CK']. }
    split.
    { exists b, (WM.splice os q o), (q + WM.zlen o).
      cbn [GS.gz_out GS.gz_set_strm GS.gz_set_out GS.gz_set_next_out GS.gz_set_avail_out GS.gz_set_avail_in
           GS.gz_set_next_in GS.gz_next_out GS.gz_next GS.gz_avail_out GS.gz_size WM.buf_set WM.buf_bytes].
      rewrite EO. cbn [WM.buf_set WM.buf_bytes].
      split; [reflexivity|]. split; [rewrite SPL; exact LO|]. split; [exact SPB|]. split; [reflexivity|].
      split; [unfold WM.zlen in *; lia|]. split; [unfold WM.zlen in *; lia|]. unfold WM.zlen in *; lia. }
    split.
    { exists bi, bsi, (a + c).
      cbn [GS.gz_in GS.gz_set_strm GS.gz_set_out GS.gz_set_next_out GS.gz_set_avail_out GS.gz_set_avail_in
           GS.gz_set_next_in GS.gz_next_in GS.gz_avail_in GS.gz_want].
      split; [exact EI|]. split; [exact LI|]. split; [exact BI|]. split; [reflexivity|].
      split; [lia|]. split; [lia|]. split.
      - unfold WM.zskip. rewrite length_skipn. lia.
      - unfold WM.byte_list, WM.zskip. apply comp_forall_skipn. exact BL. }
    unfold WM.in_src.
    cbn [GS.gz_in GS.gz_set_strm GS.gz_set_out GS.gz_set_next_out GS.gz_set_avail_out GS.gz_set_avail_in
         GS.gz_set_next_in GS.gz_next_in GS.gz_avail_in].
    unfold WM.zfirst, WM.zskip. rewrite length_firstn, length_skipn. lia.
  Qed.
   
  Lemma comp_nik3_dupd : forall g z' ds' o c ia qi, comp_nik3 g ia qi -> 0 <= c <= GS.gz_avail_in g ->
    comp_nik3 (comp_dupd g z' ds' o c) ia (qi + c).
  Proof.
    intros g z' ds' o c ia qi [NK|(NQ & QP)] C.
    - left. exact (comp_nik_dupd g z' ds' o c ia qi NK C).
    - right. rewrite comp_dupd_next_in, NQ, comp_dupd_avail_in. cbn [WM.ptr_add].
      split; [f_equal; lia| intros H; specialize (QP ltac:(lia)); lia].
  Qed.
   
  Lemma comp_in_src_at_dupd : forall g ext z' ds' o c a, GS.gz_next_in g = GS.GpAt a -> 0 <= c ->
    map (Z_to_bv 8) (WM.in_src (comp_dupd g z' ds' o c) (snd (WM.in_adv g ext c)))
    = skipn (Z.to_nat c) (map (Z_to_bv 8) (WM.in_src g ext)).
  Proof.
    intros g ext z' ds' o c a NQ C0.
    unfold WM.in_src. rewrite comp_dupd_next_in, comp_dupd_avail_in. unfold WM.in_adv. rewrite NQ.
    cbn [WM.ptr_add snd]. unfold WM.zfirst, WM.zskip. rewrite comp_skipn_map_firstn.
    replace (Z.to_nat (GS.gz_avail_in g - c)) with (Z.to_nat (GS.gz_avail_in g) - Z.to_nat c)%nat by lia.
    reflexivity.
  Qed.
   
  Lemma comp_inroom_dupd : forall LBs sp tp X m0 g ext z' ds' o c ki qi,
    GS.gz_next_in g = GS.GpAt (blk_addr ki + qi) -> 0 <= c <= GS.gz_avail_in g ->
    length (WM.in_src g ext) = Z.to_nat (GS.gz_avail_in g) ->
    comp_inroom LBs sp tp X m0 g ext ki qi ->
    comp_inroom LBs sp tp X m0 (comp_dupd g z' ds' o c) (snd (WM.in_adv g ext c)) ki (qi + c).
  Proof.
    intros LBs sp tp X m0 g ext z' ds' o c ki qi NQ C LBS QIR.
    unfold comp_inroom in QIR |- *. rewrite NQ in QIR. rewrite comp_dupd_next_in, NQ. cbn [WM.ptr_add].
    hnf in QIR |- *. rewrite comp_dupd_avail_in.
    destruct QIR as [(A0 & QZ)|(a0 & n0 & N0 & A0P & A0L & A0U & A063 & SK & NX & BY0)].
    - left. split; lia.
    - right. exists a0, n0.
      split; [exact N0|]. split; [exact A0P|]. split; [lia|]. split; [lia|]. split; [exact A063|].
      split; [exact SK|]. split; [intros AP; apply NX; lia|].
      rewrite (comp_in_src_at_dupd g ext z' ds' o c (blk_addr ki + qi) NQ ltac:(lia)).
      replace (blk_addr ki + (qi + c)) with (blk_addr ki + qi + Z.of_nat (Z.to_nat c)) by lia.
      apply bytes_at_skip; [rewrite length_map, LBS; lia| exact BY0].
  Qed.
   
  Lemma comp_inroom_eq : forall LBs sp tp X m0 g g' ext ki qi,
    GS.gz_next_in g' = GS.gz_next_in g -> GS.gz_avail_in g' = GS.gz_avail_in g -> WM.in_src g' ext = WM.in_src g ext ->
    comp_inroom LBs sp tp X m0 g ext ki qi -> comp_inroom LBs sp tp X m0 g' ext ki qi.
  Proof. intros LBs sp tp X m0 g g' ext ki qi NQ AV IS QIR. unfold comp_inroom in *. rewrite NQ, AV, IS. exact QIR. Qed.
  

  Lemma comp_inroom_bytes : forall (sp tp : word) (LB LBL : list block) (X : Z -> Prop) (lo : Z) (m0 : mem)
      (st0 : PState) (dk : DS) (mk : mem) (fc : bv 32) (B : Z) (g : GS.gzst) (ext : list Z) (ki : block) (qi : Z),
    cpost sp tp LB LBL X lo m0 st0 dk mk LBL fc B ->
    GS.gz_next_in g = GS.GpAt (blk_addr ki + qi) -> GS.gz_avail_in g <> 0 ->
    length (WM.in_src g ext) = Z.to_nat (GS.gz_avail_in g) ->
    comp_inroom (comp_strlist LB LBL) sp tp X m0 g ext ki qi ->
    bytes_at psegsUS mk (blk_addr ki + qi) (map (Z_to_bv 8) (WM.in_src g ext)).
  Proof.
    intros sp tp LB LBL X lo m0 st0 dk mk fc B g ext ki qi CP NQ AN LBS QIR.
    unfold comp_inroom in QIR. rewrite NQ in QIR. hnf in QIR.
    destruct QIR as [(A0 & _)|(a0 & n0 & N0 & A0P & A0L & A0U & A063 & SK & NX & BY0)]; [contradiction|].
    pose proof CP as ((_ & _ & _ & _ & _ & RPk & _) & _).
    apply (bytes_at_agree psegsUS m0 mk _ _ BY0).
    intros x Hx. rewrite length_map, LBS in Hx.
    assert (Xw : a0 <= x < a0 + n0) by lia.
    destruct (SK x Xw) as (CL & NXS).
    assert (CL2 : rclientS (LB ++ LBL) (bv_unsigned sp) x).
    { apply (GZ_RCLIENT_MONO LB (LB ++ LBL) (bv_unsigned sp) (bv_unsigned sp) x CL ltac:(lia)).
      intros (k & Ik & Rk). exists k. split; [apply in_or_app; left; exact Ik| exact Rk]. }
    assert (AP : 0 < GS.gz_avail_in g) by lia.
    exact (proj1 (GZ_RPRES_CLIENT _ _ _ _ _ x RPk ltac:(lia) CL2
                    ltac:(intros [H|H]; [exact (NX AP x Xw H)| exact (NXS H)]))).
  Qed.
   
  Lemma comp_ibk_trans : forall L g m1 m2 m3, CD.comp_ibk L g m1 m2 -> CD.comp_ibk L g m2 m3 -> CD.comp_ibk L g m1 m3.
  Proof. intros L g m1 m2 m3 H1 H2 b s k a E Lb R. rewrite (H2 b s k a E Lb R). exact (H1 b s k a E Lb R). Qed.
  Lemma comp_ibk_eq : forall L g g' m m', GS.gz_in g' = GS.gz_in g -> CD.comp_ibk L g' m m' -> CD.comp_ibk L g m m'.
  Proof. intros L g g' m m' E H b s k a Eg Lb R. apply (H b s k a); [rewrite E; exact Eg| exact Lb| exact R]. Qed.
  

  Lemma comp_ibk_ag : forall (st : PState) (LB LBL : list block) (m0 m m' : mem) (L : N -> option block) (p : Z)
      (g : GS.gzst),
    RHEAP st (LB ++ LBL) m0 -> GSP.gzrep psegsUS gz_defrep gz_infrep m L p g -> GSP.gz_in_heap L g LBL ->
    (forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p <= a < p + 248) -> m' (wa a) = m (wa a)) ->
    CD.comp_ibk L g m m'.
  Proof.
    intros st LB LBL m0 m m' L p g RH REP GIH AG b s k a E Lb Ra.
    pose proof REP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                       & _ & _ & _ & APT).
    pose proof (APT b k (GSP.in_owned_in g b s E) Lb) as KAP.
    pose proof GIH as (_ & HIN & _).
    assert (IB : In b (GS.gz_blks g)).
    { pose proof (GSP.in_owned_in g b s E) as H. unfold GSP.gz_owned in H.
      destruct (GS.gz_blks g); [destruct H| right; exact H]. }
    destruct (HIN b IB) as (k' & Lk' & Ik'). rewrite Lb in Lk'. injection Lk' as <-.
    assert (IK : In k (LB ++ LBL)) by (apply in_or_app; right; exact Ik').
    destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m0 k RH IK) as (A0 & S0 & AB).
    pose proof (@ATOP_hi rc) as HA1.
    apply AG; [first [clear - Ra A0 AB HA1; lia| zlia]| exists k; split; [exact IK| exact Ra]|].
    intros Hr. first [clear - Hr Ra KAP; destruct KAP; lia| destruct KAP; zlia].
  Qed.
  Lemma comp_ibk_store : forall (st : PState) (LB LBL : list block) (m0 m m' : mem) (L : N -> option block) (p : Z)
      (g : GS.gzst) (lo hi : Z),
    RHEAP st (LB ++ LBL) m0 -> GSP.gzrep psegsUS gz_defrep gz_infrep m L p g -> GSP.gz_in_heap L g LBL ->
    p <= lo -> hi <= p + 248 -> FR.munch [(lo, hi)] m m' -> CD.comp_ibk L g m m'.
  Proof.
    intros st LB LBL m0 m m' L p g lo hi RH REP GIH HL HH MU.
    apply (comp_ibk_ag st LB LBL m0 m m' L p g RH REP GIH).
    intros a Ha _ Hp. apply MU. rewrite (LM.wa_unsigned a) by exact Ha. cbn [FR.outside].
    split; [first [clear - Hp HL HH; lia| zlia]| exact I].
  Qed.
   
  Definition comp_wcm (g : GS.gzst) (ext : list Z) : Prop :=
    GS.gz_mode g = GS.GZ_WRITE /\ GS.gz_size g <> 0 /\ GS.gz_size g = GS.gz_want g /\ GS.gz_direct g = 0
    /\ 2 * GS.gz_want g <= 8388640
    /\ (exists z ds, GS.gz_strm g = GS.GzDef z ds /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvDef.gz_dinv z ds
          /\ DeflateState.ds_gzhead ds = 0
          /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.deflateStateCheck ds = false)
    /\ (exists b os q, GS.gz_out g = Some (b, os) /\ WM.zlen os = GS.gz_size g /\ Forall (fun x => 0 <= x < 256) os
          /\ GS.gz_next_out g = GS.GpBuf q /\ 0 <= GS.gz_next g <= q /\ q <= GS.gz_size g
          /\ GS.gz_avail_out g = GS.gz_size g - q)
    /\ 0 <= GS.gz_avail_in g < 2 ^ 31
    /\ length (WM.in_src g ext) = Z.to_nat (GS.gz_avail_in g)
    /\ Forall (fun x => 0 <= x < 256) (WM.in_src g ext).
  Lemma comp_winvx_wcm : forall g ext, comp_winv g ext \/ comp_winv_at g ext -> comp_wcm g ext.
  Proof.
    intros g ext [W|W].
    - pose proof (comp_winv_src_bytes g ext W) as BY.
      destruct W as (MD & SZ & SW & DR & W2 & STR & OUT & (bi & bsi & qi & _ & _ & _ & _ & QI & AI & QA) & LBS).
      split; [exact MD|]. split; [exact SZ|]. split; [exact SW|]. split; [exact DR|]. split; [exact W2|].
      split; [exact STR|]. split; [exact OUT|]. split; [lia|]. split; [exact LBS| exact BY].
    - pose proof (comp_winv_at_src_bytes g ext W) as BY.
      destruct W as (MD & SZ & SW & DR & W2 & STR & OUT & (bi & bsi & a & _ & _ & _ & _ & AI & _ & _ & _) & LBS).
      split; [exact MD|]. split; [exact SZ|]. split; [exact SW|]. split; [exact DR|]. split; [exact W2|].
      split; [exact STR|]. split; [exact OUT|]. split; [exact AI|]. split; [exact LBS| exact BY].
  Qed.

  Lemma comp_dcall_stepU :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 fc : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p fl : Z) (g : GS.gzst) (ext : list Z)
           (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (b : N) (os : list Z) (q qi : Z) (bi : N)
           (bsi : list Z) (ki : block) (frame : list cell) (mk : mem) (dk : DS) (F : bvmap 5 word)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      cpre D T m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m0 st0 dk mk LBL fc B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      (forall b0 k a, In b0 (GSP.gz_owned g) -> (forall s0, GS.gz_in g <> Some (b0, s0)) -> Lof dk LBL b0 = Some k ->
         blk_addr k <= a < blk_addr k + blk_size k -> X a) ->
      DState.d_sched32 dk = DState.d_sched32 d0 -> DState.d_cfg dk = DState.d_cfg d0 ->
      DState.d_alloc_n dk = DState.d_alloc_n d0 ->
      rw_cells psegsUS mk (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk psegsUS mk lo (bv_unsigned sp + -96) ->
      GSP.gzrep psegsUS gz_defrep gz_infrep mk (Lof dk LBL) p g -> GSP.gz_in_heap (Lof dk LBL) g LBL ->
      GS.gz_mode g = GS.GZ_WRITE -> GS.gz_size g <> 0 ->
      GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) -> GS.gz_next_out g = GS.GpBuf q ->
      GS.gz_avail_out g = WM.zlen os - q -> 0 < GS.gz_avail_out g < 2^31 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvDef.gz_dinv z ds -> DeflateState.ds_gzhead ds = 0 ->
      comp_nik3 g (blk_addr ki) qi -> GS.gz_in g = Some (bi, bsi) -> Lof dk LBL bi = Some ki ->
      rw_cells psegsUS mk (p + 136) [C8 (wz (blk_addr ki + qi))] ->
      comp_inroom (comp_strlist LB LBL) sp tp X m0 g ext ki qi -> 0 <= GS.gz_avail_in g < 2^31 ->
      length (WM.in_src g ext) = Z.to_nat (GS.gz_avail_in g) -> Forall (fun x => 0 <= x < 256) (WM.in_src g ext) ->
      (GS.gz_avail_in g <> 0 -> bytes_at psegsUS mk (blk_addr ki + qi) (map (Z_to_bv 8) (WM.in_src g ext))) ->
      0 <= fl <= 5 ->
      (forall (ds' : DeflateState.deflate_state) (zr : ZIface.ZRet),
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateGz.deflate_gm
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header_zero ds
           (ZIface.mkZCall (WM.in_src g ext) (GS.gz_avail_out g) z) fl = (ds', zr) ->
         GS.gz_def_blks ds' = GS.gz_def_blks ds /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds') ->
      (forall (ds' : DeflateState.deflate_state) (zr : ZIface.ZRet) (m' : mem) (fc' : bv 32)
              (t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 : word),
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateGz.deflate_gm
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header_zero ds
           (ZIface.mkZCall (WM.in_src g ext) (GS.gz_avail_out g) z) fl = (ds', zr) ->
         -2^31 <= ZIface.zr_rc zr < 2^31 ->
         0 <= ZIface.zr_consumed zr <= GS.gz_avail_in g -> WM.zlen (ZIface.zr_output zr) <= GS.gz_avail_out g ->
         Forall (fun x => 0 <= x < 256) (ZIface.zr_output zr) ->
         cpost sp tp LB LBL X lo m0 st0 dk m' LBL fc' B ->
         rw_cells psegsUS m' (bv_unsigned sp + -96) frame -> stk psegsUS m' lo (bv_unsigned sp + -96) ->
         FR.wmono psegsUS mk m' -> CD.comp_ibk (Lof dk LBL) g mk m' ->
         GSP.gzrep psegsUS gz_defrep gz_infrep m' (Lof dk LBL) p
           (comp_dupd g (ZIface.zr_strm zr) ds' (ZIface.zr_output zr) (ZIface.zr_consumed zr)) ->
         rw_cells psegsUS m' (p + 136) [C8 (wz (blk_addr ki + qi + ZIface.zr_consumed zr))] ->
         rw_cells psegsUS m' (p + 168) [C4 (wz (GS.gz_avail_out g - WM.zlen (ZIface.zr_output zr)))] ->
         evt psegsUS Q (MS (mkR (wz CU.CP_238) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz (p + 136))
                                (wz (ZIface.zr_rc zr)) b1 b2 b3 b4 b5 b6 b7 (wz fl) x19 x20 x21 x22 x23 x24
                                x25 x26 x27 t3 t4 t5 t6)
                         F (wz CU.CP_238) fc' None m' (seg_rom psegsUS))) ->
      evt psegsUS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz (p + 136)) x10 x11
                             x12 x13 x14 x15 x16 x17 (wz fl) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (wz CU.CP_22c) fc None mk (seg_rom psegsUS)).
  Proof.
    intros Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p fl g ext z ds b os q qi bi bsi ki frame mk dk F
           x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           PRE0 RP XIN XSB XOWN DS DC DA FR FRS STk REP GIH MDW SZ ES EO EQ AOEQ AOB DINV GH0
           NIK GIN LKi C136 QIR AVB LBS BYT INB FLR DKEEP K.
    pose proof PRE0 as ((HR0 & _ & _ & _ & HSPB & (SC0 & ST0 & LOD & MI0 & SAP & TPR) & (EC0 & EAP1 & EAP2) & _ &
                         HATOP & _) & (HTP & HSP16 & _ & _ & HB47 & _)).
    pose proof RP as ((MIk & STkk & RAk & RHk & LRk & RPk & SCk & ECk & SRk & LSk) & XPk & NDk & IDSk).
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
    set (SP := bv_unsigned sp) in *.
    set (L := Lof dk LBL) in *.
    set (av := GS.gz_avail_in g) in *.
    set (ao := GS.gz_avail_out g) in *.
    assert (USP : bv_unsigned (wz (SP + -96)) = SP + -96) by (rewrite unsigned_lit by zlia; reflexivity).
     
    pose proof REP as (pa & ma & ia0 & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao0 & pad1 & pad2 & zr1 & zr2
                       & BS & _ & _ & _ & _ & _ & _ & _ & _ & _ & APTg).
    pose proof BS as (ks & Lks & Aks & Nks).
    pose proof GIH as (ND0 & HIN & INJ).
    assert (ND : List.NoDup (GS.gz_blks g)) by (apply NoDup_ListNoDup; exact ND0).
    assert (GIH2 : GSP.gz_in_heap L g (LB ++ LBL)).
    { split; [exact ND0|]. split; [| exact INJ].
      intros x Ix. destruct (HIN x Ix) as (k & Lk & Ik). exists k. split; [exact Lk| apply in_or_app; right; exact Ik]. }
    assert (LBLK : forall x k, In x (GS.gz_blks g) -> L x = Some k ->
                     In k (LB ++ LBL) /\ 0 < blk_addr k /\ 0 <= blk_size k /\ blk_addr k + blk_size k <= ATOP).
    { intros x k Ix Lx. destruct (HIN x Ix) as (k' & Lk' & Ik'). rewrite Lx in Lk'. injection Lk' as <-.
      assert (Ik : In k (LB ++ LBL)) by (apply in_or_app; right; exact Ik').
      destruct (GZ_RHEAP_BELOW st0 (LB ++ LBL) mk k RHk Ik) as (A0 & S0 & AB).
      pose proof (GZ_RHEAP_POS st0 (LB ++ LBL) mk k RHk Ik) as POS.
      split; [exact Ik| zlia]. }
    assert (IBB : In bi (GS.gz_blks g)).
    { pose proof (GSP.in_owned_in g bi bsi GIN) as H. unfold GSP.gz_owned in H.
      destruct (GS.gz_blks g); [destruct H| right; exact H]. }
    assert (OBB : In b (GS.gz_blks g)).
    { pose proof (GSP.in_owned_out g b os EO) as H. unfold GSP.gz_owned in H.
      destruct (GS.gz_blks g); [destruct H| right; exact H]. }
     
    destruct (BR_DCALL_PRE mk L p g z ds b os q REP MDW SZ ES EO EQ AOEQ)
      as (ia & NI & kout & j2 & LK & DREP & DSK & CUR & NIE & OUTC & Q0 & OSZ & INA).
    destruct CUR as (_ & CAI & CNO & CAO).
    destruct (LBLK bi ki IBB LKi) as (IKi & KIP & KIS & KIB).
    destruct (LBLK b kout OBB LK) as (IKo & KOP & KOS & KOB).
    destruct (LBLK (GS.gz_self g) ks ltac:(left; reflexivity) Lks) as (IKs & KSP & KSS & KSB).
    pose proof (GZ_RHEAP_IMG st0 (LB ++ LBL) mk ks RHk IKs) as IMGs.
    pose proof (GZ_RHEAP_IMG st0 (LB ++ LBL) mk kout RHk IKo) as IMGo.
    assert (NEio : bi <> b) by exact (comp_in_ne_out g bi bsi b os ND GIN EO).
    assert (GAPio : blk_addr ki + blk_size ki < blk_addr kout \/ blk_addr kout + blk_size kout < blk_addr ki).
    { apply (GZ_RHEAP_GAP st0 (LB ++ LBL) mk ki kout RHk IKi IKo).
      intros E. exact (NEio (INJ bi b ki kout IBB OBB LKi LK E)). }
    assert (ZL : Prelim.zlength (WM.in_src g ext) = av) by (unfold Prelim.zlength; rewrite LBS; zlia).
    assert (QAO : q + ao <= blk_size kout) by (unfold WM.zlen in *; zlia).
     
    assert (QIB : GS.gz_next_in g = GS.GpBuf qi -> qi + av <= blk_size ki).
    { intros NQ. unfold comp_inroom in QIR. rewrite NQ in QIR. exact QIR. }
    assert (EIN0 : av = 0 -> WM.in_src g ext = [])
      by (intros A0; destruct (WM.in_src g ext); [reflexivity| cbn in LBS; first [clear - LBS A0; lia| zlia]]).
     
    pose proof (@KIT.gzk_pre_k rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                  GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_CLIENT
                  GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RHEAP_TLS0 D T ZdStmtDU.ZD_STACK_U 0 96
                  m0 st0 d0 LB LBL ra (wz CU.CP_238) sp tp fc0 lo B X st0 dk mk LBL fc) as CP1.
    specialize (CP1 ltac:(clear; lia) eq_refl
                  ltac:(unfold ZdStmtDU.ZD_STACK_U; clear; lia)
                  ltac:(clear - HD_DEFL; unfold ZdStmtDU.ZD_STACK_U in *; lia)
                  ltac:(clear - HT_ERR; unfold GO.GZERROR_TICKS in *; lia)
                  PRE0 RP XIN DS DC DA ltac:(replace (SP - 96) with (SP + -96) by (clear; lia); exact STk)
                  ltac:(unfold CU.CP_238; rewrite unsigned_lit by (clear; lia); reflexivity)).
    replace (SP - 96) with (SP + -96) in CP1 by (clear; lia).
    pose proof CP1 as ((_ & _ & _ & _ & _ & (_ & STc & LODc & MIc & _ & _) & _ & _ & _ & _) &
                       (_ & HSP16c & HRAc & HFRMc & _ & HPRLc & _)).
    

    pose proof (HIN (GS.gz_self g) ltac:(left; reflexivity)) as (ks1 & Lks1 & IksL).
    rewrite Lks in Lks1. injection Lks1 as <-.
    pose proof (HIN b OBB) as (ko1 & Lko1 & IkoL).
    rewrite LK in Lko1. injection Lko1 as <-.
    assert (ATSP : ATOP < SP)
      by first [clear - LOD HATOP HD_DEFL; unfold ZdStmtDU.ZD_STACK_U in *; lia|
                clear - LOD HATOP HD_WRITE; lia|
                clear - LODc USP HATOP; rewrite ?USP in *; unfold ZdStmtDU.ZD_STACK_U in *; lia| zlia].
    assert (WIN : forall a0 n0, GC.gz_str_kept SYS_B sched_fp rclientS (comp_strlist LB LBL) sp tp a0 n0 ->
                    (forall x k, a0 <= x < a0 + n0 -> In k LBL -> ~ (blk_addr k - 1 <= x <= blk_addr k + blk_size k))
                    /\ (0 < n0 -> SP <= a0 \/ a0 + n0 <= ATOP)).
    { intros a0 n0 SK. split.
      - intros x k Hx Ik Hr.
        apply (GZ_RCLIENT_NOT_LBL st0 LB LBL mk SP x RHk ltac:(clear - ATSP; lia) (proj1 (SK x Hx))).
        destruct (Z.eq_dec x (blk_addr k - 1)) as [E1|E1].
        + right. exists k. split; [apply in_or_app; right; exact Ik| right; exact E1].
        + destruct (Z.eq_dec x (blk_addr k + blk_size k)) as [E2|E2].
          * right. exists k. split; [apply in_or_app; right; exact Ik| left; exact E2].
          * left. exists k. split; [exact Ik| clear - Hr E1 E2; lia].
      - intros N0.
        assert (LBA : forall x, GC.gz_in_blks LB x -> x < ATOP).
        { intros x (k & Ik & Rk).
          pose proof (proj2 (proj2 (GZ_RHEAP_BELOW st0 (LB ++ LBL) mk k RHk (in_or_app _ _ _ (or_introl Ik))))) as AB.
          clear - Rk AB; lia. }
        assert (SA0 : SP <= a0 \/ a0 < ATOP).
        { destruct (GZ_RCLIENT_SPLIT LB SP a0 (proj1 (SK a0 ltac:(clear - N0; lia)))) as [H|[H|H]];
            [left; exact H| right; exact H| right; exact (LBA a0 H)]. }
        destruct SA0 as [SA0|SA0]; [left; exact SA0| right].
        destruct (Z_le_gt_dec (a0 + n0) ATOP) as [H2|H2]; [exact H2| exfalso].
        assert (HXA : a0 <= ATOP < a0 + n0) by (split; [apply Z.lt_le_incl; exact SA0| apply Z.gt_lt; exact H2]).
        destruct (GZ_RCLIENT_SPLIT LB SP ATOP (proj1 (SK ATOP HXA))) as [H3|[H3|H3]].
        + clear - H3 ATSP; lia.
        + clear - H3; lia.
        + pose proof (LBA ATOP H3) as H4. clear - H4; lia. }
     
    assert (INX : (GS.gz_next_in g = GS.GpBuf qi /\ 0 <= qi /\ qi + av <= blk_size ki)
                  \/ (GS.gz_next_in g = GS.GpAt (blk_addr ki + qi) /\ av = 0 /\ blk_addr ki + qi = 0)
                  \/ (GS.gz_next_in g = GS.GpAt (blk_addr ki + qi)
                      /\ exists a0 n0, 0 < n0 /\ 0 < a0 /\ a0 <= blk_addr ki + qi /\ blk_addr ki + qi + av <= a0 + n0
                           /\ a0 + n0 < 2 ^ 63
                           /\ (forall x k, a0 <= x < a0 + n0 -> In k LBL ->
                                 ~ (blk_addr k - 1 <= x <= blk_addr k + blk_size k))
                           /\ (SP <= a0 \/ a0 + n0 <= ATOP))).
    { destruct NIK as [[(NQ & QI)|(NQ & A0 & QZ)]|(NQ & _)].
      - left. split; [exact NQ| split; [exact QI| exact (QIB NQ)]].
      - right; left. split; [rewrite NQ; f_equal; clear - QZ; lia| split; [exact A0| exact QZ]].
      - unfold comp_inroom in QIR. rewrite NQ in QIR. hnf in QIR.
        destruct QIR as [(A0 & QZ)|(a0 & n0 & N0 & A0P & A0L & A0U & A063 & SK & _ & _)].
        + right; left. split; [exact NQ| split; [exact A0| exact QZ]].
        + right; right. split; [exact NQ|]. exists a0, n0.
          destruct (WIN a0 n0 SK) as (W1 & W2).
          split; [exact N0| split; [exact A0P| split; [exact A0L| split; [exact A0U|]]]].
          split; [exact A063| split; [exact W1| exact (W2 N0)]]. }
    assert (NI0 : 0 <= blk_addr ki + qi).
    { destruct INX as [(_ & QI & _)|[(_ & _ & QZ)|(_ & a0 & n0 & _ & A0P & A0L & _)]];
        first [clear - KIP QI; lia| clear - QZ; lia| clear - A0P A0L; lia]. }
    assert (INP63 : blk_addr ki + qi + av < 2 ^ 63).
    { destruct INX as [(_ & QI & QB)|[(_ & A0 & QZ)|(_ & a0 & n0 & _ & _ & _ & A0U & A063 & _)]].
      - first [clear - QI QB KIB HA1; lia| zlia].
      - clear - A0 QZ; lia.
      - clear - A0U A063; lia. }
    assert (QP : av <> 0 -> 0 < blk_addr ki + qi).
    { intros AN. destruct INX as [(_ & QI & _)|[(_ & A0 & _)|(_ & a0 & n0 & _ & A0P & A0L & _)]].
      - clear - KIP QI; lia.
      - exact (False_ind _ (AN A0)).
      - clear - A0P A0L; lia. }
    assert (SIDE : SP + -96 <= blk_addr ki + qi \/ blk_addr ki + qi + av <= lo).
    { destruct INX as [(_ & QI & QB)|[(_ & A0 & QZ)|(_ & a0 & n0 & _ & _ & A0L & A0U & _ & _ & [S1|S1])]].
      - right. first [clear - QI QB KIB HATOP; lia| zlia].
      - right. first [clear - A0 QZ HATOP HA0; lia| zlia].
      - left. clear - S1 A0L; lia.
      - right. clear - S1 A0U HATOP; lia. }
     
    assert (INW : forall a, blk_addr ki + qi - 1 <= a < blk_addr ki + qi + av ->
                    ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.fp_strm (p + 136) a
                    /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.fp_blks L
                           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a).
    1: try clear OUTS; try clear DSK'; try clear DBLKS; try clear OB; try clear OUT'; try clear junk'; try clear CUR'; try clear DREP'; try clear ST'; try clear MI'; try clear WMm; try clear MU; try clear W; try clear FRM'; try clear m'; try clear fc'; try clear t6; try clear t5; try clear t4; try clear t3; try clear a7; try clear a6; try clear a5; try clear a4; try clear a3; try clear a2; try clear a1; try clear t2; try clear t1; try clear t0; try clear OUTW; try clear INW; try clear SIDE; try clear QP; try clear WIN; try clear IkoL; try clear HPRLc; try clear HFRMc; try clear MIc; try clear STc; try clear CP1; try clear EIN0; try clear QIB; try clear GAPio; try clear NEio; try clear IMGo; try clear IMGs; try clear IKs; try clear IKo; try clear IKi; try clear INA; try clear OUTC; try clear NIE; try clear CAO; try clear CNO; try clear CAI; try clear DSK; try clear DREP; try clear LK; try clear j2; try clear kout; try clear NI; try clear ia; try clear OBB; try clear IBB; try clear LBLK; try clear ND; try clear INJ; try clear ND0; try clear Lks; try clear APTg; try clear zr2; try clear zr1; try clear pad2; try clear pad1; try clear ao0; try clear no; try clear ni; try clear fn; try clear rs; try clear ef; try clear hw; try clear jk; try clear st; try clear nx; try clear oa; try clear ia0; try clear ma; try clear pa; try clear IDSk; try clear NDk; try clear XPk; try clear LSk; try clear SRk; try clear ECk; try clear SCk; try clear RPk; try clear LRk; try clear RAk; try clear STkk; try clear MIk; try clear HTP; try clear EAP2; try clear EAP1; try clear EC0; try clear SAP; try clear MI0; try clear ST0; try clear SC0; try clear HR0; try clear K; try clear DKEEP; try clear DG; try clear zr; try clear ds'; try clear INB; try clear BYT; try clear QIR; try clear C136; try clear NIK; try clear DINV; try clear ao; try clear EQ; try clear EO; try clear SZ; try clear GIH; try clear REP; try clear STk; try clear FR; try clear SP; try clear DC; try clear XOWN; try clear XSB; try clear XIN; try clear RP; try clear PRE0; try clear x31; try clear x30; try clear x29; try clear x28; try clear x27; try clear x26; try clear x25; try clear x24; try clear x23; try clear x22; try clear x21; try clear x20; try clear x19; try clear x17; try clear x16; try clear x15; try clear x14; try clear x13; try clear x12; try clear x11; try clear x10; try clear x7; try clear x6; try clear x5; try clear x1; try clear F; try clear dk; try clear frame; try clear q; try clear os; try clear b; try clear ext; try clear fl; try clear X; try clear B; try clear lo; try clear d0; try clear m0; try clear fc; try clear fc0; try clear tp; try clear gp; try clear sp; try clear ra; try clear Q.
    { intros a Ha.
      destruct INX as [(NQ & QI & QB)|[(_ & A0 & QZ)|(_ & a0 & n0 & N0 & _ & A0L & A0U & _ & W1 & _)]].
      - exact (comp_inp_below st0 (LB ++ LBL) mk L p g z ds bi bsi ki qi av GIH2 RHk BS ES GIN LKi QI
                 ltac:(zlia) QB a Ha).
      - exact (comp_inp_negU st0 (LB ++ LBL) mk L p g z ds GIH2 RHk BS ES a ltac:(clear - Ha A0 QZ; lia)).
      -  
        assert (WX : forall k, In k LBL -> blk_addr k <= a < blk_addr k + blk_size k -> False).
        { intros k Ik Hr. destruct (Z_lt_ge_dec a a0) as [La|La].
          - apply (W1 a0 k ltac:(clear - N0; lia) Ik). clear - Ha La A0L Hr; lia.
          - apply (W1 a k ltac:(clear - La Ha A0U; lia) Ik). clear - Hr; lia. }
        split.
        + intros FS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.fp_strm in FS.
          match type of FS with context [Z.of_N ?s] => assert (E112 : Z.of_N s = 112) by reflexivity end.
          rewrite E112 in FS. apply (WX ks IksL). first [clear - FS Aks Nks; lia| zlia].
        + intros (d & kd & Hd & Ld & Hr).
          assert (DS0 : In d (GS.gz_strm_blks (GS.gz_strm g))) by (rewrite ES; exact Hd).
          destruct (HIN d (comp_strm_in_blks g d DS0)) as (kd' & Ld' & Ikd).
          rewrite Ld in Ld'. injection Ld' as <-.
          exact (WX kd Ikd Hr). }
     
    assert (OUTW : forall a, blk_addr kout + q - 1 <= a < blk_addr kout + q + ao ->
                     ~ (blk_addr ki + qi - 1 <= a < blk_addr ki + qi + av)).
    { intros a Ha Hi.
      destruct INX as [(NQ & QI & QB)|[(_ & A0 & QZ)|(_ & a0 & n0 & N0 & _ & A0L & A0U & _ & W1 & _)]].
      - first [clear - Ha Hi GAPio QAO Q0 QI QB AOB AVB; destruct GAPio; lia| destruct GAPio; zlia].
      - first [clear - Ha Hi Q0 KOP A0 QZ; lia| zlia].
      - destruct (Z_lt_ge_dec a a0) as [La|La].
        + apply (W1 a0 kout ltac:(clear - N0; lia) IkoL). first [clear - Ha Hi La A0L Q0 QAO; lia| zlia].
        + apply (W1 a kout ltac:(clear - La Hi A0U; lia) IkoL). first [clear - Ha Q0 QAO; lia| zlia]. }
     
    apply CU.cp_dfl.
    eapply evt_cut.
    1: try clear OUTS; try clear DSK'; try clear DBLKS; try clear OB; try clear OUT'; try clear junk'; try clear CUR'; try clear DREP'; try clear ST'; try clear MI'; try clear WMm; try clear MU; try clear W; try clear FRM'; try clear m'; try clear fc'; try clear t6; try clear t5; try clear t4; try clear t3; try clear a7; try clear a6; try clear a5; try clear a4; try clear a3; try clear a2; try clear a1; try clear t2; try clear t1; try clear t0; try clear INX; try clear WIN; try clear IkoL; try clear IksL; try clear CP1; try clear QIB; try clear GAPio; try clear NEio; try clear IKs; try clear IKo; try clear IKi; try clear INA; try clear NIE; try clear DSK; try clear NI; try clear ia; try clear OBB; try clear IBB; try clear LBLK; try clear ND; try clear INJ; try clear HIN; try clear ND0; try clear Lks; try clear ks; try clear APTg; try clear zr2; try clear zr1; try clear pad2; try clear pad1; try clear ao0; try clear no; try clear ni; try clear fn; try clear rs; try clear ef; try clear hw; try clear jk; try clear st; try clear nx; try clear oa; try clear ia0; try clear ma; try clear pa; try clear IDSk; try clear NDk; try clear XPk; try clear LSk; try clear SRk; try clear ECk; try clear SCk; try clear RPk; try clear LRk; try clear RAk; try clear STkk; try clear MIk; try clear HTP; try clear EAP2; try clear EAP1; try clear EC0; try clear SAP; try clear MI0; try clear ST0; try clear SC0; try clear HR0; try clear K; try clear DKEEP; try clear DG; try clear zr; try clear ds'; try clear QIR; try clear LKi; try clear GIN; try clear NIK; try clear EQ; try clear SZ; try clear GIH; try clear REP; try clear STk; try clear FR; try clear DC; try clear XOWN; try clear XSB; try clear XIN; try clear RP; try clear PRE0; try clear x11; try clear x10; try clear x1; try clear dk; try clear frame; try clear bsi; try clear bi; try clear X; try clear B; try clear d0; try clear m0; try clear fc0; try clear sp; try clear ra; try clear Q.
    { apply (H_DEFL L mk F fc (wz CU.CP_238) (wz (SP + -96)) gp tp x5 x6 x7 (wz p) (wz (p + 136)) x12 x13 x14 x15 x16 x17
               (wz fl) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
               lo (p + 136) fl (blk_addr ki + qi) (blk_addr kout + q) ao (WM.in_src g ext) z ds j2).
      - exact DREP.
      - exact DINV.
      - exact GH0.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.zd_pre.
        split; [exact MIc|]. split; [exact STc|].
        split; [clear - LODc USP; rewrite ?USP in *; unfold ZdStmtDU.ZD_STACK_U in *; zlia|].
        split; [exact HSP16c|]. split; [exact HRAc| exact HFRMc].
      - exact (BR_STK st0 (LB ++ LBL) mk L p g z ds lo (wz (SP + -96)) GIH2 RHk BS ES HATOP).
      - exact (GZ_PRELRO_IS mk HPRLc).
      - exact HATOP.
      - first [clear - IMGs Aks Nks; lia| zlia].
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.zs_cursors.
        split; [| split; [| split]].
        + match goal with |- rw_cells _ _ ?a _ => replace a with (p + 136) by (cbn; zlia) end. exact C136.
        + rewrite ZL. exact CAI.
        + exact CNO.
        + exact CAO.
      - destruct (Z.eq_dec av 0) as [A0|A0].
        + rewrite (EIN0 A0). apply LM.bytes_at_nil. first [clear - NI0 INP63 HA1; lia| zlia].
        + exact (INB A0).
      - exact BYT.
      - zlia.
      - exact OUTC.
      - first [clear - AOB; lia| zlia].
      - first [clear - IMGo Q0 QAO AOB; lia| zlia].
      - first [clear - KOP Q0; lia| zlia].
      - right. first [clear - KOB QAO HATOP; lia| zlia].
      - match goal with |- ?a <= fl <= ?c => change a with 0; change c with 5 end. exact FLR.
      - intros NE. apply QP. intros A0. exact (NE (EIN0 A0)).
      - exact NI0.
      - rewrite ZL. first [rewrite USP; exact SIDE| destruct SIDE; [left| right]; zlia].
      - intros a Ha. rewrite ZL in Ha. exact (INW a Ha).
      - intros a Ha.
        destruct (BR_OUTP st0 (LB ++ LBL) mk L p g z ds b os kout q ao GIH2 RHk BS ES EO LK Q0 ltac:(zlia) QAO a Ha)
          as (H1 & H2).
        split; [exact H1| split; [exact H2|]]. rewrite ZL. exact (OUTW a Ha).
      - rewrite USP. zlia.
      - unfold ZdStmtDU.ZSTRM_SIZE. zlia.
      - rewrite ZL. first [exact INP63| zlia].
      - zlia. }
    try clear OUTW; try clear INW; try clear SIDE; try clear QP; try clear WIN; try clear IkoL; try clear IksL; try clear HPRLc; try clear HFRMc; try clear MIc; try clear STc; try clear CP1; try clear EIN0; try clear QIB; try clear GAPio; try clear IMGo; try clear IKs; try clear IKo; try clear IKi; try clear INA; try clear OUTC; try clear NIE; try clear CAO; try clear CNO; try clear CAI; try clear DSK; try clear DREP; try clear j2; try clear NI; try clear ia; try clear OBB; try clear IBB; try clear LBLK; try clear INJ; try clear HIN; try clear ND0; try clear Lks; try clear ks; try clear zr2; try clear zr1; try clear pad2; try clear pad1; try clear ao0; try clear no; try clear ni; try clear fn; try clear rs; try clear ef; try clear hw; try clear jk; try clear st; try clear nx; try clear oa; try clear ia0; try clear ma; try clear pa; try clear IDSk; try clear NDk; try clear XPk; try clear LSk; try clear SRk; try clear RPk; try clear LRk; try clear RAk; try clear STkk; try clear MIk; try clear EAP2; try clear EAP1; try clear EC0; try clear SAP; try clear MI0; try clear ST0; try clear SC0; try clear INB; try clear BYT; try clear QIR; try clear C136; try clear NIK; try clear DINV; try clear GIH; try clear STk; try clear DC; try clear PRE0; try clear x31; try clear x30; try clear x29; try clear x28; try clear x27; try clear x26; try clear x25; try clear x24; try clear x23; try clear x22; try clear x21; try clear x20; try clear x19; try clear x17; try clear x16; try clear x15; try clear x14; try clear x13; try clear x12; try clear x11; try clear x10; try clear x7; try clear x6; try clear x5; try clear x1; try clear F; try clear d0; try clear fc0; try clear gp; try clear ra; try clear Q.
     
    intros ms' POST. revert POST.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateGz.deflate_gm
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header_zero ds
                (ZIface.mkZCall (WM.in_src g ext) ao z) fl) as [ds' zr] eqn:DG.
    intros POST.
    destruct POST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fc' & m' & EMS & FRM' & RCR &
                      MU & WMm & MI' & ST' & (DREP' & CUR' & (junk' & OUT') & C0 & OL & OB)).
    subst ms'.
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [unfold CU.CP_238; zlia| reflexivity]) end.
    rewrite USP in MU, ST'.
    rewrite ZL in CUR', C0.
    destruct (DKEEP ds' zr ltac:(first [exact DG| reflexivity])) as (DBLKS & DSK').
     
    set (W := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L (p + 136) ds
                ++ [(blk_addr kout + q, blk_addr kout + q + ao)]) in MU.
    assert (OUTS : forall a, ~ (lo <= a < SP + -96) -> ~ (X a /\ GC.gz_in_blks (LB ++ LBL) a) ->
                     FR.outside (W ++ [(lo, SP + -96)]) a).
    { intros a Hs Hx. apply comp_outside_app; [apply comp_outside_app|].
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls. cbn [FR.outside]. split.
        + intros Hp. unfold ZdStmtDU.ZSTRM_SIZE in Hp.
          apply Hx. split; [apply XSB; clear - Hp; lia| apply XIN, XSB; clear - Hp; lia].
        + apply comp_outside_blk_ivls. intros d kd Hd Ld Hr. apply Hx.
          assert (Id : In d (GSP.gz_owned g)) by (apply GSP.in_owned_strm; rewrite ES; exact Hd).
          assert (Nd : forall s0, GS.gz_in g <> Some (d, s0))
            by (intros s0 E0; apply (comp_in_notin_strm g d s0 ND E0); rewrite ES; exact Hd).
          split; [exact (XOWN d kd a Id Nd Ld Hr)| apply XIN; exact (XOWN d kd a Id Nd Ld Hr)].
      - cbn [FR.outside]. split; [| exact I]. intros Ho. apply Hx.
        pose proof (GSP.in_owned_out g b os EO) as OBO.
        assert (Nb : forall s0, GS.gz_in g <> Some (b, s0))
          by (intros s0 E0; rewrite GIN in E0; injection E0 as E1 _; exact (NEio E1)).
        split; [exact (XOWN b kout a OBO Nb LK ltac:(clear - Ho Q0 QAO; lia))|
                apply XIN; exact (XOWN b kout a OBO Nb LK ltac:(clear - Ho Q0 QAO; lia))].
      - cbn [FR.outside]. split; [| exact I]. exact Hs. }
    assert (LSTD : forall a, GC.gz_in_blks (LB ++ LBL) a -> a < ATOP).
    { intros a (k & Ik & Rk). pose proof (proj2 (proj2 (GZ_RHEAP_BELOW st0 (LB ++ LBL) mk k RHk Ik))). zlia. }
    assert (AGm : forall a, 0 <= a < 2^64 -> ~ (lo <= a < SP + -96) -> ~ (X a /\ GC.gz_in_blks (LB ++ LBL) a) ->
                    m' (wa a) = mk (wa a)).
    { intros a Ha Hs Hx. apply MU. rewrite (LM.wa_unsigned a) by zlia. exact (OUTS a Hs Hx). }
     
    assert (FR' : rw_cells psegsUS m' (SP + -96) frame).
    { apply (GSP.rw_cells_agree psegsUS mk m' _ _ FR WMm). intros a Ha. rewrite FRS in Ha.
      apply AGm; [first [clear - Ha SPR LOD HATOP HA0 HD_WRITE; lia| zlia]| first [clear - Ha; lia| zlia]|
                  intros (_ & Hl); pose proof (LSTD a Hl) as HL; first [clear - Ha HATOP LOD HL HD_WRITE; lia| zlia]]. }
    assert (STF' : stk psegsUS m' lo SP).
    { pose proof (FR.stk_of_rw_cells psegsUS m' _ _ FR') as SKf. rewrite FRS in SKf.
      replace (SP + -96 + Z.of_nat 96) with SP in SKf by zlia.
      exact (FR.stk_merge psegsUS m' lo (SP + -96) SP ST' SKf ltac:(zlia)). }
     
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW st0 _ m0 k HR0 Hk)))).
    pose proof (@KIT.gzk_store_cpost rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS
                  GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW) as STORE.
    assert (RPd : cpost sp tp LB LBL X lo m0 st0 dk m' LBL fc B).
    { apply (STORE sp tp LB LBL X lo m0 st0 dk mk LBL fc B dk m' RP HTP HATOP ltac:(zlia) HSPB BLW WMm MI' STF');
        [| | | reflexivity| reflexivity| reflexivity| reflexivity].
      - intros x Hx1 Hx2 Hx3. apply MU. apply OUTS; [first [clear - Hx1; lia| zlia]| exact Hx2].
      - apply (SCP.sys_cells_magree psegsUS SYS_B (fun a => FR.outside (W ++ [(lo, SP + -96)]) a) mk m' _);
          [| | exact SCk].
        + intros a Ha HP. split; [apply MU; rewrite (LM.wa_unsigned a) by zlia; exact HP| apply WMm].
        + intros a Ha. apply OUTS.
          * intros Hs. assert (Ht : GC.gz_tsys SYS_B tp a) by (unfold GC.gz_tsys; left; exact Ha).
            rewrite HTP in Ht. pose proof (GZ_TSYS_BELOW _ Ht). zlia.
          * intros (_ & Hl).
            destruct (comp_listed_apart st0 (LB ++ LBL) m0 a 1 HR0
                        ltac:(intros y Hy; replace y with a by (clear - Hy; lia); exact Hl) ltac:(clear; lia)
                        (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl)))
              as [Hap|Hap];
              first [clear - Hap Ha; unfold TS.PLAN_TAB, TS.SYS_END in *; lia|
                     unfold TS.PLAN_TAB, TS.SYS_END in *; zlia].
      - apply (GSP.rw_cells_agree psegsUS mk m' _ _ ECk WMm). intros a Ha. cbn [cells_size csize] in Ha.
        assert (Ht : GC.gz_tsys SYS_B tp a)
          by (unfold GC.gz_tsys; right; first [clear - Ha; lia| unfold errno_addr in Ha |- *; clear - Ha; lia| zlia]).
        pose proof Ht as Ht0. rewrite HTP in Ht0. pose proof (GZ_TSYS_BELOW _ Ht0) as HtB.
        apply AGm; [first [clear - Ha TPRg TPR; unfold errno_addr in Ha; lia| zlia]| first [clear - HtB HATOP; lia| zlia]|].
        intros (_ & Hl).
        destruct (comp_listed_apart st0 (LB ++ LBL) m0 a 1 HR0
                    ltac:(intros y Hy; replace y with a by (clear - Hy; lia); exact Hl) ltac:(clear; lia)
                    (errno_addr (Z_to_bv 64 RATPS)) 4 (or_introl (conj eq_refl eq_refl))) as [Hap|Hap];
          first [clear - Hap Ha HTP; rewrite <- HTP in Hap; lia| rewrite <- HTP in *; zlia]. }
    assert (RPf : cpost sp tp LB LBL X lo m0 st0 dk m' LBL fc' B).
    { destruct RPd as (DPd & (_ & BRKd) & NDd & IDSd). exact (conj DPd (conj (conj FRM' BRKd) (conj NDd IDSd))). }
     
    destruct (BR_DWIN st0 (LB ++ LBL) mk L p g z ds b os kout q ao lo (SP + -96) GIH2 RHk APTg BS ES EO LK Q0
                ltac:(zlia) QAO HATOP) as (DJS & DJP & DJI & DJM & DJO).
    destruct CUR' as (CNI' & CAI' & CNO' & CAO').
    assert (C136' : rw_cells psegsUS m' (p + 136) [C8 (wz (blk_addr ki + qi + ZIface.zr_consumed zr))]).
    { match type of CNI' with rw_cells _ _ ?a _ => replace (p + 136) with a by (cbn; zlia) end. exact CNI'. }
    assert (C144' : rw_cells psegsUS m' (p + 144) [C4 (wz (av - ZIface.zr_consumed zr))]).
    { match type of CAI' with rw_cells _ _ ?a _ => replace (p + 144) with a by (cbn; zlia) end. exact CAI'. }
    assert (C160' : rw_cells psegsUS m' (p + 160) [C8 (wz (blk_addr kout + q + WM.zlen (ZIface.zr_output zr)))]).
    { match type of CNO' with rw_cells _ _ ?a _ => replace (p + 160) with a by (cbn; zlia) end. exact CNO'. }
    assert (C168' : rw_cells psegsUS m' (p + 168) [C4 (wz (ao - WM.zlen (ZIface.zr_output zr)))]).
    { match type of CAO' with rw_cells _ _ ?a _ => replace (p + 168) with a by (cbn; zlia) end. exact CAO'. }
    assert (MU2 : FR.munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L (p + 136) ds
                              ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, SP + -96)]) mk m').
    { unfold W in MU. rewrite <- app_assoc in MU. exact MU. }
    pose proof (BR_DUPD mk m' L p g z ds (ZIface.zr_strm zr) ds' (ZIface.zr_output zr) (ZIface.zr_consumed zr)
                  b os q kout _ (blk_addr ki + qi + ZIface.zr_consumed zr) junk'
                  REP MDW SZ ES EO EQ AOEQ LK C0 OL OB DBLKS DSK' MU2 WMm
                  ltac:(first [clear - IMGs Aks Nks; lia| zlia]) DJS DJP DJI DJM DJO DREP'
                  C136' C144' C160' C168') as REP'.
    specialize (REP' ltac:(intros _; exists bi, bsi, ki; split; [exact GIN| split; [exact LKi|]];
                           destruct INX as [(NQ & _)|[(NQ & _)|(NQ & _)]]; rewrite NQ; cbn [WM.ptr_add GSP.gz_ptr_val];
                           first [clear; lia| zlia])).
    specialize (REP' OUT').
     
    assert (IBK : CD.comp_ibk L g mk m').
    { intros b1 s1 k1 a E1 L1 Ra. rewrite GIN in E1. injection E1 as <- <-. rewrite LKi in L1. injection L1 as <-.
      apply MU2. rewrite (LM.wa_unsigned a) by (first [clear - Ra KIP KIB HA1; lia| zlia]).
      exact (FR.disjoint_outside _ _ _ a (DJI bi bsi ki GIN LKi) Ra). }
    exact (K ds' zr m' fc' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 ltac:(first [exact DG| reflexivity]) RCR C0 OL OB
             RPf FR' ST' WMm IBK REP' C136' C168').
  Qed.

End GzCompDeflAU.
