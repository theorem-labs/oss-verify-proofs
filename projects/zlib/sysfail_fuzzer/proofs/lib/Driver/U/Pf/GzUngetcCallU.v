(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel
  GzReadRun GzBoundS GzRdSFuel GzRunFacts GzReadRunPd GzReadRunW2 GzEAKeepLoad GzReadSzPf GzBytesS GzReadCP0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzDpostSeqP GzRclientLaws GzLoopAccP GzBmapLawsP
  GzGrantLaws GzLoopTurnP GzFetchTurnP GzReadPW2 GzReadRunW2Pf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzOpenSU GzHandleSU GzReadSUW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP GzWalkKitFrameP GzUngetcInvP GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzUngetcErrU.
Import ListNotations.
Open Scope Z_scope.
 
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Module GC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallP.
Module GK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzWalkKitP.
Module GKF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzWalkKitFrameP.
Module GLS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzLiftSeqP.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation hk0 := (ZHooksS.hooksS ZHooksD.G0).

 
#[local] Ltac uc_ret E := apply GzReadCP0.sret_mret in E as (E & _); injection E as E _; subst; lia.

 
Lemma uc_skip_loop_rc : forall (f fuel ffuel : nat) (g : gzst) (gh : ZHooksS.zgS) (rc : Z) (g1 : gzst) (gh1 : ZHooksS.zgS),
  GzReadM.gz_skip_loop strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0
    fuel ffuel g gh = Prog.MRet ((rc, g1), gh1) ->
  rc = 0 \/ rc = -1.
Proof.
  intros f fuel ffuel. induction fuel as [|fu IH]; intros g gh rc g1 gh1 E; cbn [GzReadM.gz_skip_loop] in E.
  { uc_ret E. }
  cbv zeta in E.
  destruct (negb (gz_have g =? 0)).
  - match type of E with context [if ?b then _ else _] => destruct b end; [uc_ret E | exact (IH _ _ _ _ _ E)].
  - destruct ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)).
    + apply GzReadCP0.sbind_mret in E as (g0 & gh0 & _ & E). uc_ret E.
    + apply GzReadCP0.sbind_mret in E as ([rc0 g0] & gh0 & _ & E). cbv beta iota in E.
      destruct ((rc0 =? -1) && (gz_have g0 =? 0)); [uc_ret E|].
      match type of E with context [if ?b then _ else _] => destruct b end; [uc_ret E | exact (IH _ _ _ _ _ E)].
Qed.

Lemma uc_skip_m_rc : forall (f fuel ffuel : nat) (g : gzst) (gh : ZHooksS.zgS) (rc : Z) (g1 : gzst) (gh1 : ZHooksS.zgS),
  GzReadM.gz_skip_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0
    fuel ffuel g gh = Prog.MRet ((rc, g1), gh1) ->
  rc = 0 \/ rc = -1.
Proof. intros f fuel ffuel g gh rc g1 gh1 E. unfold GzReadM.gz_skip_m in E. exact (uc_skip_loop_rc f fuel ffuel g gh rc g1 gh1 E). Qed.

#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.

 
Section UcMachU.
   
  Lemma uc_look_call_machineU : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                        t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
      (P : machine_state -> Prop),
    evt DUSImg.psegsUS P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzungetc + 84)) sp gp tp t0 t1 t2 s0 s1 s0 a1 a2 a3 a4 a5 a6 a7 s2
                                  s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (Z_to_bv 64 AddrUS.f_gz_look) fc None m (seg_rom DUSImg.psegsUS)) ->
    evt DUSImg.psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                                  t5 t6)
                         F (Z_to_bv 64 (AddrUS.f_gzungetc + 76)) fc None m (seg_rom DUSImg.psegsUS)).
  Proof. intros until P. intros HP. zstep. zstep. exact HP. Qed.

   
  Lemma uc_skip_call_machineU : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                        t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
      (P : machine_state -> Prop),
    evt DUSImg.psegsUS P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzungetc + 156)) sp gp tp t0 t1 t2 s0 s1 s0 a1 a2 a3 a4 a5 a6 a7 s2
                                  s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (Z_to_bv 64 AddrUS.f_gz_skip) fc None m (seg_rom DUSImg.psegsUS)) ->
    evt DUSImg.psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                                  t5 t6)
                         F (Z_to_bv 64 (AddrUS.f_gzungetc + 148)) fc None m (seg_rom DUSImg.psegsUS)).
  Proof. intros until P. intros HP. zstep. zstep. exact HP. Qed.
End UcMachU.

Section GzUngetcCallU.
  Context {rc : runConstT}.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables (GZERROR_STACK_S GZUNGETC_DEPTH_S GZUNGETC_TICKS_W : Z).
  Hypothesis GZERROR_STACK_NN : 0 <= GZERROR_STACK_S.

   
  Hypothesis ERRD : @GzOpenSU.gz_error_spec_sU_stmtD rc DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
                      rauxv_okS str_out RATPS prelro0S rclientS AddrUS.f_gz_error bmapS gz_defrep gz_infrep
                      GZERROR_STACK_S.
   
  Hypothesis GZ_RHEAP_FRAME : @GC.GZ_RHEAP_FRAME rc DUSImg.psegsUS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GC.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GC.GZ_RAUXV_FRAME rc DUSImg.psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GC.GZ_SCHED_FRAME DUSImg.psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GC.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_PRELRO_FRAME : @GC.GZ_PRELRO_FRAME rc DUSImg.psegsUS prelro0S.
  Hypothesis GZ_PRELRO_RPRES : GC.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_RPRES_STK : @GC.GZ_RPRES_STK rc DUSImg.psegsUS rpresS.
  Hypothesis GZ_RPRES_CLIENT : GC.GZ_RPRES_CLIENT DUSImg.psegsUS rpresS rclientS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_TLS_CLIENT : GC.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS.
  Hypothesis GZ_RHEAP_TLS0 : GC.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis TLSB0 : @GC.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RCLIENT_ABOVE : GC.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis BMAP_IN : GC.BMAP_IN bmapS.
   
  Hypothesis GZ_HEAP_APART_XSYS : GC.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS.
  Hypothesis GZ_RAUXV_TSYS : GC.GZ_RAUXV_TSYS DUSImg.psegsUS SYS_B RHEAP rauxv_okS RATPS.
  Hypothesis GZ_RHEAP_TSYS : GC.GZ_RHEAP_TSYS DUSImg.psegsUS SYS_B RHEAP RATPS.
  Hypothesis GZ_RPRES_X : @GC.GZ_RPRES_X rc DUSImg.psegsUS rpresS.
  Hypothesis GZ_SCHED_APART_TSYS : GC.GZ_SCHED_APART_TSYS SYS_B sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE : GC.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW : @GC.GZ_TSYS_BELOW rc SYS_B RATPS.
   
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME DUSImg.psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME DUSImg.psegsUS gz_infrep.
   
  Hypothesis GZ_STR_OUT_RO : forall a n, 0 <= n ->
    (forall x, a <= x < a + n -> Mem.ro_addr DUSImg.psegsUS (Z_to_bv 64 x) = true) -> str_out a n.
  Hypothesis GZ_RHEAP_NOT_RO : forall (st : PState) (LB : list block) (m : mem) (k : block) (a : Z),
    RHEAP st LB m -> In k LB -> blk_addr k <= a < blk_addr k + blk_size k ->
    Mem.ro_addr DUSImg.psegsUS (Z_to_bv 64 a) = false.
   
  Hypothesis GZ_RPRES_NONCLIENT : GzRclientLaws.GZ_RPRES_NONCLIENT rpresS rclientS.
  Hypothesis GZ_RCLIENT_HEAP : GzRclientLaws.GZ_RCLIENT_HEAP RHEAP rclientS.
  Hypothesis BKEEP : GC.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis GZ_RHEAP_DISJ : GC.GZ_RHEAP_DISJ RHEAP.
  Hypothesis UNKEPT : GzGrantLaws.GZ_GRANT_UNKEPT RHEAP lbl_relS bmapS.
  Hypothesis NAMED : GzBmapLawsP.GZ_LBL_NAMED lbl_relS bmapS.
  Variable GZSKIP_DEPTH_SU GZLOOK_DEPTH_SU : Z.
  Hypothesis GZSKIP_DEPTH_NN : 0 <= GZSKIP_DEPTH_SU.
  Hypothesis GZLOOK_DEPTH_NN : 0 <= GZLOOK_DEPTH_SU.
  Hypothesis SYS_B_U : SYS_B = AddrUS.d_fabsent.
  Hypothesis HGSKIP : @GzReadSUW.gz_skip_stmtSUW2 rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                        rclientS bmapS gz_defrep gz_infrep GZSKIP_DEPTH_SU.
  Hypothesis HGLOOK : @GzReadSUW.gz_look_stmtSUW2 rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                        rclientS bmapS gz_defrep gz_infrep GZLOOK_DEPTH_SU.

  

  Lemma uc_acc_pre : forall (ra tp s0 s1 s2 : word) (fc fc1 : bv 32) (m_pre m m1 : mem) (st st1 : PState) (d d1 : DS)
                            (LB LBL LBL1 : list block) (p q lo B : Z) (g g1 : gzst) (D' TICKS' : Z) (RA2 : word),
    GC.gz_call_pre DUSImg.psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_S
      GZUNGETC_TICKS_W m_pre st d LB LBL ra (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DUSImg.psegsUS m_pre m -> mem_inv DUSImg.psegsUS m ->
    rw_cells DUSImg.psegsUS m (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk DUSImg.psegsUS m lo (q - 32) ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m_pre (bmapS (DState.d_blocks d) LBL) p g ->
    GzLoopAccP.acc DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS (Z_to_bv 64 (q - 32)) tp
      LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1 ->
    rw_cells DUSImg.psegsUS m1 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk DUSImg.psegsUS m1 lo (q - 32) ->
    0 <= D' -> D' + 32 <= GZUNGETC_DEPTH_S -> 0 <= TICKS' -> DState.d_alloc_n d1 + TICKS' < 2 ^ 31 ->
    bv_unsigned RA2 mod 2 = 0 ->
    GC.gz_call_pre DUSImg.psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D' TICKS' m1 st1 d1 LB LBL1
      RA2 (Z_to_bv 64 (q - 32)) tp fc1 lo B
    /\ 32 <= q < 2 ^ 64 /\ 0 <= DState.d_alloc_n d1.
  Proof using GZ_PRELRO_FRAME GZ_PRELRO_RPRES GZ_RAUXV_FRAME GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RHEAP_TLS0 GZ_RPRES_CLIENT
    GZ_RPRES_STK GZ_RPRES_LIST GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_SCHED_BELOW GZ_SCHED_FRAME GZ_TLS_CLIENT TLSB0.
    intros ra tp s0 s1 s2 fc fc1 m_pre m m1 st st1 d d1 LB LBL LBL1 p q lo B g g1 D' TICKS' RA2
      PRE MU WM MI FR ST HEAP0 REP0 ACC FR1 ST1 DN DEP TK0 TKB RAE.
    pose proof PRE as PRE0.
    destruct PRE0 as ((HR & HL & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSAP & HTPS) & HERRP & HSCH & HATL & HBRK) &
                      (HTP & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof FR as (_ & FA0 & FA1 & _). cbn [cells_size csize Nat.add] in FA1.
    assert (QR : 32 <= q < 2 ^ 64).
    { split; [lia|]. destruct (Z.eq_dec q (2 ^ 64)) as [Eq|Nq]; [|lia]. exfalso. subst q.
      assert (U0 : bv_unsigned (Z_to_bv 64 (2 ^ 64)) = 0) by (vm_compute; reflexivity).
      rewrite U0 in HLOD. lia. }
    assert (UQ : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    assert (MU' : Frame.munch [(bv_unsigned (Z_to_bv 64 q) - 32, bv_unsigned (Z_to_bv 64 q))] m_pre m)
      by (rewrite UQ; exact MU).
    assert (ST' : stk DUSImg.psegsUS m lo (bv_unsigned (Z_to_bv 64 q) - 32)) by (rewrite UQ; exact ST).
    assert (FR' : rw_cells DUSImg.psegsUS m (bv_unsigned (Z_to_bv 64 q) - 32) [C8 s2; C8 s1; C8 s0; C8 ra])
      by (rewrite UQ; exact FR).
    assert (CP0 : GC.gz_call_post DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q) tp
                    LB LBL (fun _ => False) lo m_pre st d m LBL fc B).
    { exact (GKF.gzk_post_push DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
               GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
               GZUNGETC_DEPTH_S GZUNGETC_TICKS_W 32 m_pre st d LB LBL ra (Z_to_bv 64 q) tp fc lo B m
               [C8 s2; C8 s1; C8 s0; C8 ra] ltac:(lia) PRE MU' WM MI ST' FR' eq_refl). }
    pose proof ACC as (CPA & LKA & MKA & FPA & R0 & SA & CA & AA).
    assert (FP0 : forall a, gzfp (bmapS (DState.d_blocks d) LBL) p g a -> GC.gz_in_blks (LB ++ LBL) a).
    { intros a Ha.
      destruct (GzUngetcErrU.ue_fp_in_blks gz_defrep gz_infrep m_pre _ p g (LB ++ LBL) a REP0 HEAP0 Ha) as (k & Hk & Hr).
      exists k. split; [exact Hk| exact Hr]. }
    pose proof (stk_of_rw_cells DUSImg.psegsUS m1 (q - 32) _ FR1) as SK1.
    replace (Z.of_nat (cells_size [C8 s2; C8 s1; C8 s0; C8 ra])) with 32 in SK1 by reflexivity.
    replace (q - 32 + 32) with q in SK1 by lia.
    assert (CPq1 : GC.gz_call_post DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q)
                     tp LB LBL (fun a => False \/ (gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ False)) lo m_pre st1 d1
                     m1 LBL1 fc1 B).
    { eapply GKF.gzk_inv_extend_t with (GZ_PRELRO_RPRES := GZ_PRELRO_RPRES) (GZ_RAUXV_FRAME := GZ_RAUXV_FRAME)
        (GZ_RHEAP_BELOW := GZ_RHEAP_BELOW) (GZ_RHEAP_FRAME := GZ_RHEAP_FRAME) (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT)
        (GZ_RPRES_LIST := GZ_RPRES_LIST) (GZ_RPRES_STK := GZ_RPRES_STK) (GZ_RPRES_TRANS := GZ_RPRES_TRANS)
        (GZ_RPRES_WEAKEN := GZ_RPRES_WEAKEN) (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (GZ_SCHED_FRAME := GZ_SCHED_FRAME)
        (GZ_TLS_CLIENT := GZ_TLS_CLIENT) (k := 32) (D := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W);
        [lia| exact PRE| exact CP0| intros a []| intros i _ []| reflexivity| reflexivity| lia| lia| | ].
      + rewrite UQ. exact CPA.
      + rewrite UQ. exact SK1. }
    split; [| split; [exact QR | lia]].
    replace (q - 32) with (bv_unsigned (Z_to_bv 64 q) - 32) by lia.
    eapply GKF.gzk_pre_kt with (GZ_PRELRO_FRAME := GZ_PRELRO_FRAME) (GZ_PRELRO_RPRES := GZ_PRELRO_RPRES)
      (GZ_RAUXV_FRAME := GZ_RAUXV_FRAME) (GZ_RHEAP_FRAME := GZ_RHEAP_FRAME) (GZ_RHEAP_TLS0 := GZ_RHEAP_TLS0)
      (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT) (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (GZ_SCHED_FRAME := GZ_SCHED_FRAME)
      (GZ_TLS_CLIENT := GZ_TLS_CLIENT) (TLSB0 := TLSB0) (STACK := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W) (k := 32).
    - lia.
    - reflexivity.
    - exact DN.
    - lia.
    - exact PRE.
    - exact CPq1.
    - intros a [[]|[Ha|[]]]. exact (FP0 a Ha).
    - first [exact SA | symmetry; exact SA].
    - first [exact CA | symmetry; exact CA].
    - lia.
    - exact TKB.
    - rewrite UQ. exact ST1.
    - exact RAE.
  Qed.

   
  Lemma ungetc_look_accU : forall (ra gp tp t0 t1 t2 s0 s1 s2 a0 a1 a2 a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11
                                   t3 t4 t5 t6 ra1 : word) (F1 : bvmap 5 word) (fc fc1 : bv 32) (m_pre m m1 : mem)
                                  (st st1 : PState) (d d1 : DS) (LB LBL LBL1 : list block) (p c q lo B : Z)
                                  (g g1 : gzst) (Kx : (Z * gzst) * DS -> PState -> machine_state -> Prop),
    GC.gz_call_pre DUSImg.psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_S
      GZUNGETC_TICKS_W m_pre st d LB LBL ra (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DUSImg.psegsUS m_pre m -> mem_inv DUSImg.psegsUS m ->
    rw_cells DUSImg.psegsUS m (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk DUSImg.psegsUS m lo (q - 32) ->
    GzHandleSU.gz_ptrU p -> errno_addr tp mod 4 = 0 ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m_pre (bmapS (DState.d_blocks d) LBL) p g ->
    GzLoopAccP.acc DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS (Z_to_bv 64 (q - 32)) tp
      LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1 ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
    GzUngetcInvP.INV g1 -> GzBoundS.gz_lowU g1 -> GzReadPW2.rd_f2s g1 d1 ->
    rw_cells DUSImg.psegsUS m1 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk DUSImg.psegsUS m1 lo (q - 32) ->
    mem_inv DUSImg.psegsUS m1 ->
    GZLOOK_DEPTH_SU + 32 <= GZUNGETC_DEPTH_S ->
    DState.d_alloc_n d1 + GzReadP.GZLOOK_TICKS_S < 2 ^ 31 ->
    gz_how g1 = LOOK -> gz_have g1 = 0 -> GzBoundS.gz_sum g1 <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP ->
    (forall (r : Z * gzst) (d2 : DS) (st2 : PState) (m2 : mem) (LBL2 : list block)
            (a1' a2' a3' a4' a5' a6' a7' t0' t1' t2' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
       GzLoopAccP.acc DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS (Z_to_bv 64 (q - 32))
         tp LB LBL lo B p (fun _ => False) m d g st2 d2 m2 LBL2 fc' (snd r) ->
       GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m2 (bmapS (DState.d_blocks d2) LBL2) p (snd r) ->
       gz_in_heap (bmapS (DState.d_blocks d2) LBL2) (snd r) (LB ++ LBL2) ->
       GzUngetcInvP.INV (snd r) -> GzBoundS.gz_lowU (snd r) -> GzReadPW2.rd_f2s (snd r) d2 ->
       DState.d_alloc_n d2 <= DState.d_alloc_n d1 + GzReadP.GZLOOK_TICKS_S ->
       (gz_size (snd r) = 0 -> GzReadM.gz_serious (snd r) = true) ->
       rw_cells DUSImg.psegsUS m2 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk DUSImg.psegsUS m2 lo (q - 32) ->
       mem_inv DUSImg.psegsUS m2 ->
       evt DUSImg.psegsUS (Kx (r, d2) st2)
         (MS (mkR (Z_to_bv 64 (AddrUS.f_gzungetc + 84)) (Z_to_bv 64 (q - 32)) gp tp t0' t1' t2' (Z_to_bv 64 p)
                  (Z_to_bv 64 c) (GzReadP.wz (fst r)) a1' a2' a3' a4' a5' a6' a7' s2' s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6')
             F' (Z_to_bv 64 (AddrUS.f_gzungetc + 84)) fc' None m2 (seg_rom DUSImg.psegsUS))) ->
    implM DUSImg.psegsUS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzReadFuel.rd_look StrError.strerror_m hk g1) d1) st1 Kx
      (MS (mkR ra1 (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7 s2' s3 s4
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F1 (Z_to_bv 64 (AddrUS.f_gzungetc + 76)) fc1 None m1 (seg_rom DUSImg.psegsUS)).
  Proof using All.
    intros ra gp tp t0 t1 t2 s0 s1 s2 a0 a1 a2 a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra1 F1 fc fc1
      m_pre m m1 st st1 d d1 LB LBL LBL1 p c q lo B g g1 Kx PRE MU WM MI FR ST HPTR HAL HEAP0 REP0 ACC REP1 HEAP1 HINV LOW
      F2S FR1 ST1 MI1 DEP TKB HHOW HHV HSUM K.
    set (raL := Z_to_bv 64 (AddrUS.f_gzungetc + 84)).
    destruct (uc_acc_pre ra tp s0 s1 s2 fc fc1 m_pre m m1 st st1 d d1 LB LBL LBL1 p q lo B g g1 GZLOOK_DEPTH_SU
                GzReadP.GZLOOK_TICKS_S raL PRE MU WM MI FR ST HEAP0 REP0 ACC FR1 ST1 GZLOOK_DEPTH_NN DEP
                ltac:(unfold GzReadP.GZLOOK_TICKS_S; lia) TKB
                ltac:(unfold raL; vm_compute; reflexivity)) as (HPRE & QR & AN1).
    pose proof PRE as PRE0.
    destruct PRE0 as ((HR & HL & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSAP & HTPS) & HERRP & HSCH & HATL & HBRK) &
                      (HTP & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof HPTR as (Hp0 & Hp8).
    assert (UQ : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    assert (USP : bv_unsigned (Z_to_bv 64 (q - 32)) = q - 32)
      by (rewrite unsigned_lit by (clear - QR; lia); reflexivity).
    pose proof ACC as (CPA & _).
    pose proof CPA as ((_ & _ & _ & RH1 & _) & _ & ND1 & IDS1).
    pose proof HINV as (RH & RW & MO & CPY & EA & SZ0 & RNG).
    pose proof RW as (RWB & WQ & UI).
    pose proof F2S as (FB & SW & ER).
    pose proof (GzUngetcErrU.ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st1 (LB ++ LBL1) m1 m1 _ p g1 p RH1 REP1
                  HEAP1 ltac:(left; lia)) as (_ & P0 & PB).
    assert (UP : bv_unsigned (Z_to_bv 64 p) = p) by (rewrite unsigned_lit by (clear - P0 PB AH; lia); reflexivity).
     
    assert (HPL : GzHandleSU.gz_ptrU p /\ GzReadM.gz_rinv g1 /\ GzReadRun.gz_wq g1 /\ GzReadRun.gz_ui g1
                  /\ GzReadRun.gz_msgok g1 /\ GzReadRun.gz_rdWB g1 /\ gz_how g1 = LOOK
                  /\ GzBoundS.gz_lowU g1 /\ GzBoundS.gz_sum g1 <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP).
    { split; [exact HPTR|]. split; [exact (conj RH HHV)|]. split; [exact WQ|]. split; [exact UI|]. split; [exact MO|].
      split; [exact RWB|]. split; [exact HHOW|]. split; [exact LOW | exact HSUM]. }
    pose proof (GzReadRunPd.gz_look_runW g1 (conj (conj RH HHV) MO) RW) as RL.
    pose proof (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ RL) as RLD.
     
    pose (Pc := fun ms' : machine_state =>
      ms' = MS (mkR raL (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) (Z_to_bv 64 p) a1 a2 a3 a4 a5
                    a6 a7 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F1 (Z_to_bv 64 AddrUS.f_gz_look) fc1 None m1 (seg_rom DUSImg.psegsUS)).
    apply (implM_evt DUSImg.psegsUS _ st1 Kx Pc).
    { apply uc_look_call_machineU. apply evt_done. reflexivity. }
    intros ms' ->.
    rewrite SYS_B_U in HPRE.
    pose proof (HGLOOK p g1 a1 a2) as HC.
    unfold GzReadPW2.rd_contractBKDH, GzReadPW2.rdo_contractBKDH in HC.
    pose proof (HC d1 st1 LB LBL1 m1 raL (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c)
                  (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F1 fc1 lo B
                  (conj UP (conj eq_refl eq_refl)) HPRE REP1 HEAP1 HPL F2S HAL
                  (fun a H => False_ind _ H) (fun a H => False_ind _ H)) as H0.
    clear HC.
    rewrite <- SYS_B_U in H0.
    pose proof (GzFetchTurnP.gf_leaves DUSImg.psegsUS _ _ _ _ _ d1 st1 _ _ RLD SW AN1
                  ltac:(intro; cbv beta; unfold GzReadP.GZLOOK_TICKS_S in TKB; lia) H0) as H1.
    pose proof (GzFetchTurnP.gf_leaves_run DUSImg.psegsUS _ _ _ _ _ d1 st1 _ _ RLD SW H1) as H2.
    pose proof (GzFetchTurnP.gf_leaves_blk DUSImg.psegsUS _ _ _ _ _ d1 st1 _ _ RLD SW AN1
                  ltac:(intro; cbv beta; unfold GzReadP.GZLOOK_TICKS_S in TKB; lia) ND1
                  ltac:(intros y Hy; exact (proj1 (Forall_forall _ _) (proj1 IDS1) y Hy)) H2) as H3.
    eapply GLS.gzl_post_evt; [exact H3|].
    intros [r d2] st2 ms2 HQ. cbn [fst snd] in HQ.
    destruct HQ as (((QC & S2 & C2 & A2 & _) & (gh' & RUNEQ & _)) & FRb & DRb & (kept & RK & GR)).
    cbv beta iota in QC.
    destruct QC as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m' & LBL'
                    & EMS & CP2 & LK2 & HEAP2 & DP2 & (HP2 & MK2 & MO2 & RWB2)).
    subst ms2.
     
    destruct HP2 as ((REPr & RHr) & WQr & UIr & CPr).
    destruct RK as ((Ir & PK & SELF) & RDWr).
    assert (NCOPY : gz_how g1 <> COPY) by (rewrite HHOW; unfold LOOK, COPY; lia).
    pose proof (GzEAKeepLoad.gz_look_ea StrError.strerror_m hk0 g1 (ZHooksS.gs0 d1) r gh' NCOPY EA RUNEQ) as EAr.
    destruct (GzReadSzPf.look_sz ZHooksD.G0 g1 SZ0 (GzReadSzPf.rhinv_want g1 RH) (ZHooksS.gs0 d1) r gh' RUNEQ)
      as ((SZr & _) & SER).
    assert (RGr : gz_ranges (snd r)).
    { pose proof REPr as REPr'. unfold GzReadP.rep, GzStateP.gzrep in REPr'.
      destruct REPr' as (pa & ma & ia & oa & nx & stx & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & _ & _ & _ & _ & _ & _ & RGr & _).
      exact RGr. }
    assert (INVr : GzUngetcInvP.INV (snd r)).
    { split; [exact RHr|]. split; [exact (conj RWB2 (conj WQr UIr))|]. split; [exact MO2|]. split; [exact CPr|].
      split; [exact EAr|]. split; [exact SZr | exact RGr]. }
    assert (LOWr : GzBoundS.gz_lowU (snd r)) by exact (proj1 (GzBytesS.gz_ranges_posbound _ RGr)).
     
    assert (FPB : forall a, gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a ->
                            GC.gz_in_blks (LB ++ LBL1) a /\ a < bv_unsigned (Z_to_bv 64 (q - 32))).
    { intros a F1'. split.
      - destruct (GzUngetcErrU.ue_fp_in_blks gz_defrep gz_infrep m1 _ p g1 (LB ++ LBL1) a REP1 HEAP1 F1') as (k & Hk & Hr).
        exists k. split; [exact Hk| exact Hr].
      - pose proof (GzUngetcErrU.ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st1 (LB ++ LBL1) m1 m1 _ p g1 a RH1
                      REP1 HEAP1 F1') as (HB & _).
        rewrite USP. clear - HB HATL HLOD UQ DEP GZLOOK_DEPTH_NN. lia. }
    pose proof (GzLoopTurnP.acc_turn DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS bmapS
                  GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP GZ_RHEAP_DISJ
                  UNKEPT NAMED LOOKUP (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1
                  (fun a => gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a \/ GzReadP.no_buf a) st2 d2 m' LBL' fc' (snd r)
                  kept ACC HEAP0 HIDS CP2
                  (fun a H => match H with or_introl H1 => or_introl H1 | or_intror H2 => False_ind _ H2 end)
                  (fun a H => False_ind _ H) LK2 HEAP2 MK2 FPB FRb DRb PK GR SELF S2 C2 (proj1 A2)) as ACCr.
     
    pose proof CP2 as ((MI2 & ST2 & _) & _). rewrite USP in ST2.
    assert (FR2 : rw_cells DUSImg.psegsUS m' (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply GK.gzk_keep_frame with (GZ_RCLIENT_ABOVE := GZ_RCLIENT_ABOVE) (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT);
        [exact CP2| exact USP| | exact FR1].
      intros a Ha. replace (Z.of_nat (cells_size [C8 s2; C8 s1; C8 s0; C8 ra])) with 32 in Ha by reflexivity.
      split.
      - intros [HX|[]].
        pose proof (GzUngetcErrU.ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st1 (LB ++ LBL1) m1 m1 _ p g1 a RH1
                      REP1 HEAP1 HX) as (HB & _).
        clear - HB Ha HATL HLOD UQ DEP GZLOOK_DEPTH_NN. lia.
      - eapply GK.gzk_frame_not_xsys with (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (k := 32)
          (D := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W);
          [clear - DEP GZLOOK_DEPTH_NN; lia| exact PRE| rewrite UQ; clear - Ha; lia]. }
     
    assert (RP : ret_pc raL = raL).
    { unfold raL. apply ret_pc_even; [split|]; vm_compute; first [discriminate | reflexivity]. }
    rewrite RP.
    apply (K r d2 st2 m' LBL' a1' a2' a3' a4' a5' a6' a7' t0' t1' t2' t3' t4' t5' t6' F' fc' ACCr REPr HEAP2 INVr LOWr DP2).
    - cbv beta in A2. unfold GzReadP.GZLOOK_TICKS_S. clear - A2. lia.
    - exact SER.
    - exact FR2.
    - exact ST2.
    - exact MI2.
  Qed.

   
  Lemma ungetc_skip_accU : forall (ra gp tp t0 t1 t2 s0 s1 s2 a0 a1 a2 a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11
                                   t3 t4 t5 t6 ra1 : word) (F1 : bvmap 5 word) (fc fc1 : bv 32) (m_pre m m1 : mem)
                                  (st st1 : PState) (d d1 : DS) (LB LBL LBL1 : list block) (p c q lo B : Z)
                                  (g g1 : gzst) (f sf : nat) (Kx : (Z * gzst) * DS -> PState -> machine_state -> Prop),
    GC.gz_call_pre DUSImg.psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_S
      GZUNGETC_TICKS_W m_pre st d LB LBL ra (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DUSImg.psegsUS m_pre m -> mem_inv DUSImg.psegsUS m ->
    rw_cells DUSImg.psegsUS m (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk DUSImg.psegsUS m lo (q - 32) ->
    GzHandleSU.gz_ptrU p -> errno_addr tp mod 4 = 0 ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m_pre (bmapS (DState.d_blocks d) LBL) p g ->
    GzLoopAccP.acc DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS (Z_to_bv 64 (q - 32)) tp
      LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1 ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
    GzUngetcInvP.INV g1 -> GzBoundS.gz_lowU g1 -> GzReadPW2.rd_f2s g1 d1 ->
    rw_cells DUSImg.psegsUS m1 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk DUSImg.psegsUS m1 lo (q - 32) ->
    mem_inv DUSImg.psegsUS m1 ->
    GZSKIP_DEPTH_SU + 32 <= GZUNGETC_DEPTH_S ->
    DState.d_alloc_n d1 + GzReadSUW.GZSKIP_TICKS_WU < 2 ^ 31 ->
    (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g1 <= sf)%nat ->
    0 < gz_skip g1 -> GzBoundS.gz_sum g1 <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP ->
    (forall (r : Z * gzst) (d2 : DS) (st2 : PState) (m2 : mem) (LBL2 : list block)
            (a1' a2' a3' a4' a5' a6' a7' t0' t1' t2' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
       GzLoopAccP.acc DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS (Z_to_bv 64 (q - 32))
         tp LB LBL lo B p (fun _ => False) m d g st2 d2 m2 LBL2 fc' (snd r) ->
       GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m2 (bmapS (DState.d_blocks d2) LBL2) p (snd r) ->
       gz_in_heap (bmapS (DState.d_blocks d2) LBL2) (snd r) (LB ++ LBL2) ->
       GzUngetcInvP.INV (snd r) -> GzBoundS.gz_lowU (snd r) -> GzReadPW2.rd_f2s (snd r) d2 ->
       (fst r = 0 \/ fst r = -1) ->
       DState.d_alloc_n d2 <= DState.d_alloc_n d1 + GzReadSUW.GZSKIP_TICKS_WU ->
       (0 < gz_size g1 -> 0 < gz_size (snd r)) ->
       rw_cells DUSImg.psegsUS m2 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk DUSImg.psegsUS m2 lo (q - 32) ->
       mem_inv DUSImg.psegsUS m2 ->
       evt DUSImg.psegsUS (Kx (r, d2) st2)
         (MS (mkR (Z_to_bv 64 (AddrUS.f_gzungetc + 156)) (Z_to_bv 64 (q - 32)) gp tp t0' t1' t2' (Z_to_bv 64 p)
                  (Z_to_bv 64 c) (GzReadP.wz (fst r)) a1' a2' a3' a4' a5' a6' a7' s2' s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6')
             F' (Z_to_bv 64 (AddrUS.f_gzungetc + 156)) fc' None m2 (seg_rom DUSImg.psegsUS))) ->
    implM DUSImg.psegsUS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
         (fun hk => GzReadM.gz_skip_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
                      (@GzReadFuel.rd_decomp StrError.strerror_m f) hk sf f g1) d1) st1 Kx
      (MS (mkR ra1 (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7 s2' s3 s4
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F1 (Z_to_bv 64 (AddrUS.f_gzungetc + 148)) fc1 None m1 (seg_rom DUSImg.psegsUS)).
  Proof using All.
    intros ra gp tp t0 t1 t2 s0 s1 s2 a0 a1 a2 a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra1 F1 fc fc1
      m_pre m m1 st st1 d d1 LB LBL LBL1 p c q lo B g g1 f sf Kx PRE MU WM MI FR ST HPTR HAL HEAP0 REP0 ACC REP1 HEAP1 HINV
      LOW F2S FR1 ST1 MI1 DEP TKB HF HSF HSK HSUM K.
    set (raS := Z_to_bv 64 (AddrUS.f_gzungetc + 156)).
    destruct (uc_acc_pre ra tp s0 s1 s2 fc fc1 m_pre m m1 st st1 d d1 LB LBL LBL1 p q lo B g g1 GZSKIP_DEPTH_SU
                GzReadSUW.GZSKIP_TICKS_WU raS PRE MU WM MI FR ST HEAP0 REP0 ACC FR1 ST1 GZSKIP_DEPTH_NN DEP
                ltac:(unfold GzReadSUW.GZSKIP_TICKS_WU; lia) TKB
                ltac:(unfold raS; vm_compute; reflexivity)) as (HPRE & QR & AN1).
    pose proof PRE as PRE0.
    destruct PRE0 as ((HR & HL & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSAP & HTPS) & HERRP & HSCH & HATL & HBRK) &
                      (HTP & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof HPTR as (Hp0 & Hp8).
    assert (UQ : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    assert (USP : bv_unsigned (Z_to_bv 64 (q - 32)) = q - 32)
      by (rewrite unsigned_lit by (clear - QR; lia); reflexivity).
    pose proof ACC as (CPA & _).
    pose proof CPA as ((_ & _ & _ & RH1 & _) & _ & ND1 & IDS1).
    pose proof HINV as (RH & RW & MO & CPY & EA & SZ0 & RNG).
    pose proof RW as (RWB & WQ & UI).
    pose proof F2S as (FB & SW & ER).
    pose proof (GzUngetcErrU.ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st1 (LB ++ LBL1) m1 m1 _ p g1 p RH1 REP1
                  HEAP1 ltac:(left; lia)) as (_ & P0 & PB).
    assert (UP : bv_unsigned (Z_to_bv 64 p) = p) by (rewrite unsigned_lit by (clear - P0 PB AH; lia); reflexivity).
     
    assert (HPS : GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g1 /\ GzReadRun.gz_wq g1 /\ GzReadRun.gz_ui g1
                  /\ GzReadRun.gz_msgok g1 /\ GzReadRun.gz_rdWB g1
                  /\ 0 < gz_skip g1 /\ (gz_how g1 = COPY -> gz_avail_in g1 = 0)
                  /\ (GzStateS.gz_how g1 <> GzStateS.COPY -> GzStateS.gz_eof g1 <> 0 ->
                      GzStateS.gz_again g1 = 0 \/ GzStateS.gz_avail_in g1 = 0)
                  /\ GzBoundS.gz_lowU g1 /\ GzBoundS.gz_sum g1 <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP
                  /\ (GzStateS.gz_size g1 = 0 -> GzStateS.gz_how g1 = GzStateS.LOOK /\ GzStateS.gz_again g1 = 0)).
    { split; [exact HPTR|]. split; [exact RH|]. split; [exact WQ|]. split; [exact UI|]. split; [exact MO|].
      split; [exact RWB|]. split; [exact HSK|]. split; [exact CPY|]. split; [exact EA|]. split; [exact LOW|].
      split; [exact HSUM | exact SZ0]. }
    pose proof (GzReadRunW2Pf.gz_skip_runW2 g1 f sf (conj RH MO) RW) as RL.
    pose proof (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ RL) as RLD.
     
    pose (Pc := fun ms' : machine_state =>
      ms' = MS (mkR raS (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) (Z_to_bv 64 p) a1 a2 a3 a4 a5
                    a6 a7 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F1 (Z_to_bv 64 AddrUS.f_gz_skip) fc1 None m1 (seg_rom DUSImg.psegsUS)).
    apply (implM_evt DUSImg.psegsUS _ st1 Kx Pc).
    { apply uc_skip_call_machineU. apply evt_done. reflexivity. }
    intros ms' ->.
    rewrite SYS_B_U in HPRE.
    pose proof (HGSKIP p g1 a1 a2 f sf HF HSF) as HC.
    unfold GzReadPW2.rd_contractBKDH, GzReadPW2.rdo_contractBKDH in HC.
    pose proof (HC d1 st1 LB LBL1 m1 raS (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c)
                  (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F1 fc1 lo B
                  (conj UP (conj eq_refl eq_refl)) HPRE REP1 HEAP1 HPS F2S HAL
                  (fun a H => False_ind _ H) (fun a H => False_ind _ H)) as H0.
    clear HC.
    rewrite <- SYS_B_U in H0.
    pose proof (GzFetchTurnP.gf_leaves DUSImg.psegsUS _ _ _ _ _ d1 st1 _ _ RLD SW AN1
                  ltac:(intro; cbv beta; unfold GzReadSUW.GZSKIP_TICKS_WU in TKB; lia) H0) as H1.
    pose proof (GzFetchTurnP.gf_leaves_run DUSImg.psegsUS _ _ _ _ _ d1 st1 _ _ RLD SW H1) as H2.
    pose proof (GzFetchTurnP.gf_leaves_blk DUSImg.psegsUS _ _ _ _ _ d1 st1 _ _ RLD SW AN1
                  ltac:(intro; cbv beta; unfold GzReadSUW.GZSKIP_TICKS_WU in TKB; lia) ND1
                  ltac:(intros y Hy; exact (proj1 (Forall_forall _ _) (proj1 IDS1) y Hy)) H2) as H3.
    eapply GLS.gzl_post_evt; [exact H3|].
    intros [[rcS gS] d2] st2 ms2 HQ. cbn [fst snd] in HQ |- *.
    destruct HQ as (((QC & S2 & C2 & A2 & _) & (gh' & RUNEQ & _)) & FRb & DRb & (kept & RK & GR)).
    cbv beta iota in QC.
    destruct QC as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m' & LBL'
                    & EMS & CP2 & LK2 & HEAP2 & DP2 & (HP2 & MK2 & MO2 & RWB2)).
    subst ms2. cbn [fst snd] in *.
     
    destruct HP2 as ((REPr & RHr) & WQr & UIr & CPr).
    destruct RK as ((Ir & PK & SELF) & RDWr).
    pose proof (GzEAKeepLoad.gz_skip_m_ea StrError.strerror_m f hk0 sf f g1 (ZHooksS.gs0 d1) (rcS, gS) gh' EA RUNEQ) as EAr.
    destruct (GzReadSzPf.skip_sz ZHooksD.G0 f sf f g1 SZ0 (GzReadSzPf.rhinv_want g1 RH) (ZHooksS.gs0 d1) (rcS, gS) gh' RUNEQ)
      as (SZr & _ & SZP).
    pose proof (uc_skip_m_rc f sf f g1 (ZHooksS.gs0 d1) rcS gS gh' RUNEQ) as RC.
    assert (RGr : gz_ranges gS).
    { pose proof REPr as REPr'. unfold GzReadP.rep, GzStateP.gzrep in REPr'.
      destruct REPr' as (pa & ma & ia & oa & nx & stx & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & _ & _ & _ & _ & _ & _ & RGr & _).
      exact RGr. }
    assert (INVr : GzUngetcInvP.INV gS).
    { split; [exact RHr|]. split; [exact (conj RWB2 (conj WQr UIr))|]. split; [exact MO2|]. split; [exact CPr|].
      split; [exact EAr|]. split; [exact SZr | exact RGr]. }
    assert (LOWr : GzBoundS.gz_lowU gS) by exact (proj1 (GzBytesS.gz_ranges_posbound _ RGr)).
     
    assert (FPB : forall a, gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a ->
                            GC.gz_in_blks (LB ++ LBL1) a /\ a < bv_unsigned (Z_to_bv 64 (q - 32))).
    { intros a F1'. split.
      - destruct (GzUngetcErrU.ue_fp_in_blks gz_defrep gz_infrep m1 _ p g1 (LB ++ LBL1) a REP1 HEAP1 F1') as (k & Hk & Hr).
        exists k. split; [exact Hk| exact Hr].
      - pose proof (GzUngetcErrU.ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st1 (LB ++ LBL1) m1 m1 _ p g1 a RH1
                      REP1 HEAP1 F1') as (HB & _).
        rewrite USP. clear - HB HATL HLOD UQ DEP GZSKIP_DEPTH_NN. lia. }
    pose proof (GzLoopTurnP.acc_turn DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS bmapS
                  GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP GZ_RHEAP_DISJ
                  UNKEPT NAMED LOOKUP (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1
                  (fun a => gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a \/ GzReadP.no_buf a) st2 d2 m' LBL' fc' gS
                  kept ACC HEAP0 HIDS CP2
                  (fun a H => match H with or_introl H1 => or_introl H1 | or_intror H2 => False_ind _ H2 end)
                  (fun a H => False_ind _ H) LK2 HEAP2 MK2 FPB FRb DRb PK GR SELF S2 C2 (proj1 A2)) as ACCr.
     
    pose proof CP2 as ((MI2 & ST2 & _) & _). rewrite USP in ST2.
    assert (FR2 : rw_cells DUSImg.psegsUS m' (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply GK.gzk_keep_frame with (GZ_RCLIENT_ABOVE := GZ_RCLIENT_ABOVE) (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT);
        [exact CP2| exact USP| | exact FR1].
      intros a Ha. replace (Z.of_nat (cells_size [C8 s2; C8 s1; C8 s0; C8 ra])) with 32 in Ha by reflexivity.
      split.
      - intros [HX|[]].
        pose proof (GzUngetcErrU.ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st1 (LB ++ LBL1) m1 m1 _ p g1 a RH1
                      REP1 HEAP1 HX) as (HB & _).
        clear - HB Ha HATL HLOD UQ DEP GZSKIP_DEPTH_NN. lia.
      - eapply GK.gzk_frame_not_xsys with (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (k := 32)
          (D := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W);
          [clear - DEP GZSKIP_DEPTH_NN; lia| exact PRE| rewrite UQ; clear - Ha; lia]. }
     
    assert (RP : ret_pc raS = raS).
    { unfold raS. apply ret_pc_even; [split|]; vm_compute; first [discriminate | reflexivity]. }
    rewrite RP.
    apply (K (rcS, gS) d2 st2 m' LBL' a1' a2' a3' a4' a5' a6' a7' t0' t1' t2' t3' t4' t5' t6' F' fc' ACCr REPr HEAP2 INVr LOWr
             DP2 RC).
    - cbv beta in A2. unfold GzReadSUW.GZSKIP_TICKS_WU. clear - A2. lia.
    - exact SZP.
    - exact FR2.
    - exact ST2.
    - exact MI2.
  Qed.
End GzUngetcCallU.
