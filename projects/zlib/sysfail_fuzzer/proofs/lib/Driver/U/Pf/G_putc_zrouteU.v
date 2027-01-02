(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation Znumtheory.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzReadM GzPut_m GzWriteRun GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS GzRunFacts GzErrorRun StrError GzPutRunPf GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP GzOpenS GzWriteS ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsP GzKeepSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzPutSUw GzOpenSU GzWriteSUc GzHandleSU GzWriteDSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require G_lkeep2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzPutcWalkU G_put_jalU G_gzrep_fieldsU G_put_nrU G_put_postU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require G_put_call3U G_put_kitU G_put_fwU G_putc_auxU G_put_kit2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require G_putc_smodelU G_write_callU G_zero_callU G_putc_zmodelU G_in_appendU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_putc_model G_fold2 G_fp_keep G_zok_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRpresFreshP GzWriteDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
Local Notation wz z := (Z_to_bv 64 z).
Local Ltac dlia := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ].


Section PutcZero.
  Context {rc : runConstT}.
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
  Variable GZERROR_STACK_S : Z.
  Hypothesis HERRD : @GzOpenSU.gz_error_spec_sU_stmtD rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep
    sched_fp rauxv_okS str_out RATPS prelro0S rclientS AddrUS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.
  Hypothesis HWR : @GzWriteSUc.gz_write_stmtU rc RHEAP rpresS lbl_relS bmapS sched_rep
    sched_fp rauxv_okS RATPS prelro0S rclientS gz_defrep gz_infrep.
   
  Hypothesis HZR : @G_zero_callU.gz_zero_at rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS
    gz_defrep gz_infrep GzWriteDSU.GZZERO_DEPTH_U 15.
  Hypothesis NFF : GzCompRunPf.DLOOP_FUEL.
  Hypothesis HWRUN : GzWriteRun.gz_write_run_pb_stmt.
  Hypothesis HLFR : GzWriteRun.gz_write_lfr_stmt.
  Hypothesis GE0 : 0 <= GZERROR_STACK_S.
  Hypothesis L1 : GzCallP.GZ_RHEAP_FRAME DUSImg.psegsUS RHEAP.
  Hypothesis L2 : GzCallP.GZ_RHEAP_BELOW RHEAP.
  Hypothesis L4 : GzCallP.GZ_RAUXV_FRAME DUSImg.psegsUS rauxv_okS.
  Hypothesis L5 : GzCallP.GZ_SCHED_FRAME DUSImg.psegsUS sched_rep sched_fp.
  Hypothesis L6 : GzCallP.GZ_SCHED_BELOW sched_fp.
  Hypothesis PRF : GzCallP.GZ_PRELRO_FRAME DUSImg.psegsUS prelro0S.
  Hypothesis TLSB : @GzDpostSeqP.GZ_TLS_BELOW rc RATPS.
  Hypothesis HST : GzCallP.GZ_RHEAP_HSTORE DUSImg.psegsUS RHEAP.
  Hypothesis RPX : GzCallP.GZ_RPRES_X DUSImg.psegsUS rpresS.
  Hypothesis AHS : GzCallP.GZ_RAUXV_HSTORE DUSImg.psegsUS RHEAP rauxv_okS.
  Hypothesis TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis WEAK : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis HAX : GzCallP.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis RBLK : GzCallP.GZ_RPRES_BLK DUSImg.psegsUS rpresS.
  Hypothesis RCLI : GzCallP.GZ_RPRES_CLIENT DUSImg.psegsUS rpresS rclientS.
  Hypothesis RCAB : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis DISJ : GzCallP.GZ_RHEAP_DISJ RHEAP.
  Hypothesis HPR : GzCallP.GZ_PRELRO_RPRES AddrUS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis HTLS : GzCallP.GZ_TLS_CLIENT AddrUS.d_fabsent sched_fp RATPS rclientS.
  Hypothesis TLSH : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis BKEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis FDH : GzStateP.GZ_DEFREP_HEAP_FRAME DUSImg.psegsUS gz_defrep.
  Hypothesis FIH : GzStateP.GZ_INFREP_HEAP_FRAME DUSImg.psegsUS gz_infrep.
  Hypothesis RPOS : GzCallP.GZ_RHEAP_POS RHEAP.
  

  Hypothesis RRS : GzRpresFreshP.GZ_RPRES_RESTRICT rpresS rclientS.
  Hypothesis RCF : GzRpresFreshP.GZ_RCLIENT_FRESH RHEAP rclientS.
  Hypothesis FPK : forall (st' : PState) (d0 d' : DS) (LB0 LBL0 LBL' : list block) (m' : mem) (p0 : Z) (gc g' : gzst)
      (X : Z -> Prop),
    RHEAP st' (LB0 ++ LBL') m' ->
    lbl_relS (DState.d_blocks d0) LBL0 -> List.NoDup (map fst (DState.d_blocks d0)) ->
    lbl_relS (DState.d_blocks d') LBL' -> List.NoDup (map fst (DState.d_blocks d')) ->
    (forall k, In k LBL0 -> In k LBL' \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a)) ->
    GzCallP.gz_bkeep d0 d' LBL0 X ->
    GzCallP.gz_ids_ok (DState.d_blocks d0) (DState.d_alloc_n d0) ->
    gz_self g' = gz_self gc ->
    (forall b, In b (gz_blks g') -> In b (gz_blks gc) \/ DState.d_alloc_n d0 <= Z.of_N b) ->
    forall a, GzStateP.gzfp (bmapS (DState.d_blocks d') LBL') p0 g' a ->
      GzStateP.gzfp (bmapS (DState.d_blocks d0) LBL0) p0 gc a \/ X a \/ ~ GzCallP.gz_in_blks (LB0 ++ LBL0) a.

  Theorem gzputc_zero : forall (ra gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                                  : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p c : Z) (g : gzst)
      (D TICKS lo B SP : Z),
    0 <= SP < 2^64 -> SP < 2 ^ 63 -> 32 + GZERROR_STACK_S <= D ->
    32 + Z.max GzWriteDSU.GZZERO_DEPTH_U GzWriteDSU.GZWRITE_DEPTH_U <= D ->
    GzOpenS.GZERROR_TICKS + GzWriteS.GZZERO_TICKS_S + GzWriteDS.GZWRITE_TICKS_D <= TICKS ->
    GzPut_m.gz_guard_w g = true -> gz_skip g <> 0 ->
    bv_unsigned a0 = p -> 0 < p -> p mod 8 = 0 -> -2^31 <= c < 2^31 ->
    gz_pos g + gz_skip g + gz_have g + 1 <= GZ_OFF_MAX -> GzBoundS.gz_lowU g ->
    gzrep DUSImg.psegsUS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
    (gz_mode g = GZ_WRITE -> gz_have g = 0 /\ GzCallP.gz_whinv DUSImg.psegsUS m (bmapS (DState.d_blocks d) LBL) p g) ->
    @GzCallP.gz_call_pre rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d
      LB LBL ra (wz SP) tp fc lo B ->
    implM DUSImg.psegsUS (GzPutSUw.gzputc_zU g (bv_unsigned (wz SP) - 32 + 7) c d) st
      (GzPutSUw.gzput_postU RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
         ra (wz SP) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 s0 s1 a0 (wz c) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrUS.f_gzputc) fc None m (seg_rom DUSImg.psegsUS)).
  Proof.
    intros until SP. intros SPR S63 DGE DGZ TKG HG SK Ha0 P0 P8 CR PBI LOW Hrep Hheap Hw Hpre.
    assert (A0 : a0 = wz p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned). subst a0.
    pose proof HG as HG0.
    unfold GzPut_m.gz_guard_w in HG. apply andb_prop in HG. destruct HG as (HM & HEA). apply Z.eqb_eq in HM.
    assert (ATOP0 : 0 <= ATOP) by (pose proof (@ATOP_lo rc) as AT; lia).
    assert (TKW0 : GzWriteDS.GZWRITE_TICKS_D = 24) by reflexivity.
    assert (TKZ0 : GzWriteS.GZZERO_TICKS_S = 8) by reflexivity.
    assert (TKE1 : GzOpenS.GZERROR_TICKS = 1) by reflexivity.
    assert (TKE : GzOpenS.GZERROR_TICKS <= TICKS) by lia.
    assert (DGW : 32 + GzWriteDSU.GZWRITE_DEPTH_U <= D) by lia.
    assert (DGZ' : 32 + GzWriteDSU.GZZERO_DEPTH_U <= D) by lia.
    assert (WS0 : 0 <= GzWriteDSU.GZWRITE_DEPTH_U) by (vm_compute; discriminate).
    assert (USP : bv_unsigned (wz SP) = SP) by (apply unsigned_lit; lia).
    pose proof Hpre as Hpre0.
    assert (LK0 : lbl_relS (DState.d_blocks d) LBL /\
                  Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d))
      by (destruct Hpre0 as ((_ & R0 & _) & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (IDS & _))); exact (conj R0 IDS)).
    assert (HALT0 : DState.d_alloc_n d + TICKS < 2^31)
      by (destruct Hpre0 as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & HALT & _)); exact HALT).
    destruct Hpre as (Hdpre & Hxpre).
    pose proof Hdpre as Hdpre0.
    destruct Hdpre as (HR & _ & _ & _ & _ & (_ & HSTK & HLO & HMI & HSYS & _) & (_ & HEW & _) & _ & HATOP & _).
    destruct Hxpre as (HTP & _).
    rewrite USP in HSTK, HLO, HSYS, HEW.
    assert (U32 : bv_unsigned (wz (SP + -32)) = SP + -32) by (apply unsigned_lit; lia).
    assert (LOS : lo <= SP + -32) by (clear - HLO DGE GE0; lia).
    pose proof (G_put_nrU.gzrep_bounds _ _ _ _ _ _ Hrep) as (P0' & PB).
    destruct (G_gzrep_fieldsU.gzrep_wfields gz_defrep gz_infrep _ _ _ _ Hrep) as (CM & CS & CA & CK & CE & CI & CP & RG).
    unfold gz_ranges, gz_s32, gz_u32 in RG.
    assert (SKR : -2^63 <= gz_skip g < 2^63).
    { clear - RG. unfold gz_s64 in RG. repeat match goal with H : _ /\ _ |- _ => destruct H end. lia. }
    set (L := bmapS (DState.d_blocks d) LBL) in *.
    pose proof Hrep as Hrep1.
    destruct Hrep1 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                       HBI & _ & _ & _ & _ & _ & _ & _ & _ & _ & HAP).
    assert (FPB : forall x, gzfp L p g x -> 0 <= x < ATOP)
      by (apply (G_put_fwU.fp_below RHEAP gz_defrep gz_infrep L2 st (LB ++ LBL) m L p g LBL HR
                   (incl_appr LB (incl_refl LBL)) Hrep Hheap)).
    assert (PAT : p + 248 <= ATOP) by (pose proof (FPB (p + 247) ltac:(left; lia)); lia).
    destruct (Hw HM) as (HH & HWI).
    pose proof (proj1 HWI) as HWOK.
    assert (SKP : 0 < gz_skip g).
    { pose proof (proj1 HWOK) as (_ & _ & _ & _ & SK0 & _). clear - SK0 SK. lia. }
    pose proof (G_put_kitU.errx_fp L p g HAP HBI) as XINC.
     
    assert (E4 : (0 <=? GzPutcWalkU.PUTC_54) && (GzPutcWalkU.PUTC_54 <? 2^64) && (GzPutcWalkU.PUTC_54 mod 2 =? 0) = true)
      by (vm_compute; reflexivity).
    apply andb_prop in E4. destruct E4 as (E4 & E4c). apply andb_prop in E4. destruct E4 as (E4a & E4b).
    apply Z.leb_le in E4a. apply Z.ltb_lt in E4b. apply Z.eqb_eq in E4c.
    assert (E4r : 0 <= GzPutcWalkU.PUTC_54 < 2^64) by lia.
    assert (E6 : (0 <=? GzPutcWalkU.PUTC_68) && (GzPutcWalkU.PUTC_68 <? 2^64) && (GzPutcWalkU.PUTC_68 mod 2 =? 0) = true)
      by (vm_compute; reflexivity).
    apply andb_prop in E6. destruct E6 as (E6 & E6c). apply andb_prop in E6. destruct E6 as (E6a & E6b).
    apply Z.leb_le in E6a. apply Z.ltb_lt in E6b. apply Z.eqb_eq in E6c.
    assert (E6r : 0 <= GzPutcWalkU.PUTC_68 < 2^64) by lia.
     
    unfold GzPutSUw.gzputc_zU. rewrite (G_putc_model.putc_z_split g _ c HG0).
    eapply implM_evt; [| intros ms' Hms; exact Hms].
    match goal with |- evt _ ?P _ =>
      assert (K18 : forall (m1 : mem) (j : list byte),
        Frame.munch [(SP + -32, SP)] m m1 -> Frame.wmono DUSImg.psegsUS m m1 -> mem_inv DUSImg.psegsUS m1 ->
        stk DUSImg.psegsUS m1 lo (SP + -32) -> rw_cells DUSImg.psegsUS m1 (SP + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
        evt DUSImg.psegsUS P
          (MS (mkR ra (wz (SP + -32)) gp tp t0 t1 t2 (wz p) (wz c) (wz p) (wz 0) (wz 0) (wz 31153) (wz 31153) a5 a6 a7 s2
                   s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz GzPutcWalkU.PUTC_50) fc None m1 (seg_rom DUSImg.psegsUS)))
    end.
    { intros m1 j MU1 WM1 MI1 ST1 FR1.
      apply G_put_jalU.putc_jal50. apply evt_done. cbv beta.
      assert (KEEP1 : forall x, gzfp L p g x -> m1 (wa x) = m (wa x))
        by (apply (G_put_fwU.fp_kept m m1 L p g lo (SP + -32) SP MU1 HATOP ltac:(first [clear - LOS; lia | lia])
                     ltac:(first [clear - SPR; lia | lia]) ltac:(first [clear - SPR; lia | lia]) FPB)).
      assert (CP0 : @GzCallP.gz_call_pre rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                      GZERROR_STACK_S GzOpenS.GZERROR_TICKS m1 st d LB LBL (wz GzPutcWalkU.PUTC_54) (wz (SP + -32)) tp fc lo B).
      { eapply (GzDpostSeqP.gz_call_pre_push DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep sched_fp rauxv_okS
                  RATPS prelro0S L1 L4 L5 L6 PRF TLSB D TICKS GZERROR_STACK_S GzOpenS.GZERROR_TICKS m m1 st d LB LBL ra
                  (wz GzPutcWalkU.PUTC_54) (wz SP) tp fc (SP + -32) lo B Hpre0).
        all: rewrite ?USP.
        all: try exact GE0; try exact TKE; try exact MU1; try exact WM1; try exact MI1; try exact ST1.
        all: first [ (clear - HLO DGE GE0 SPR; lia) | (rewrite unsigned_lit by exact E4r; exact E4c) | lia ]. }
      assert (REP1 : gzrep DUSImg.psegsUS gz_defrep gz_infrep m1 L p g)
        by exact (G_put_fwU.rep_agree gz_defrep gz_infrep FDH FIH m m1 L L p g Hrep WM1 (fun _ _ => eq_refl) KEEP1).
      eapply (G_put_call3U.call_err_dD RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS
                bmapS gz_defrep gz_infrep GZERROR_STACK_S HERRD (Z * gzst)
                (G_putc_model.putc_cont (bv_unsigned (wz SP) - 32 + 7) c) 16 16 (gz_blks (gz_error_m g Z_OK None None))
                (fun _ _ => True)).
      - lia.
      - split; [exact P0 | exact P8].
      - reflexivity.
      - unfold gz_s32, Z_OK. lia.
      - reflexivity.
      - exact (proj1 (proj2 HWOK)).
      - exact (proj2 (proj2 (proj2 HWOK))).
      - intros s Hs. discriminate Hs.
      - exact REP1.
      - exact Hheap.
      - exact CP0.
      - intros alloc. apply (G_putc_zmodelU.putc_cont_zero_runL HWRUN HLFR);
          [apply GzErrorRun.gz_error_m_wokw; exact HWOK | exact SKP].
      - intros alloc. apply (G_putc_zmodelU.putc_cont_zero_lfr HLFR). exact SK.
      - intros alloc d1 st1 ms1 F1 fc1 _ HP AN SC CF.
        rename F into F0, fc into fc0. rename F1 into F, fc1 into fc. cbv beta.
        set (g1 := gz_error_m g Z_OK None alloc) in *.
        destruct HP as (HPE & KEEPC).
        destruct HPE as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2
                         & LBL1 & EMS & HCP & HBK1 & HLK1 & HREP1 & HHEAP1).
        subst ms1.
        apply G_putc_zmodelU.putc_zero_split; [exact SK |].
        eapply implM_evt; [| intros ms' Hms; exact Hms].
        rewrite (MState.ret_pc_even GzPutcWalkU.PUTC_54 E4r E4c).
        pose proof HCP as HCP0.
        destruct HCP as ((MI2 & STK2 & _ & HR2 & _ & RP2 & _ & _ & _ & _) & _).
        rewrite U32 in STK2.
        set (LM1 := bmapS (DState.d_blocks d1) LBL1) in *.
        assert (HWOK1 : GzWriteRun.gz_wokw g1) by (apply GzErrorRun.gz_error_m_wokw; exact HWOK).
        destruct (G_gzrep_fieldsU.gzrep_wfields gz_defrep gz_infrep _ _ _ _ HREP1)
          as (CM1 & CS1 & CA1 & CK1 & CE1 & CI1 & CP1 & RG1).
        clear RG RG1.
        assert (FR2 : rw_cells DUSImg.psegsUS m2 (SP + -32) [CB 8 j; C8 s1; C8 s0; C8 ra]).
        { apply (G_put_kitU.frame_keep rpresS sched_fp rclientS L6 RCLI RCAB (LB ++ LBL)
                   (bv_unsigned (wz (SP + -32))) _ tp m1 m2 (SP + -32) _ SP D lo RP2 FR1).
          all: try (rewrite U32; clear - HLO DGE GE0 SPR; lia).
          all: try (cbn [cells_size csize]; clear - HLO DGE GE0 SPR; lia).
          all: try (clear - HLO HATOP DGE GE0 SPR; lia).
          all: try exact HSYS; try exact HEW.
          all: intros a Xa; pose proof (FPB a (XINC a Xa)) as FX; first [clear - FX HATOP LOS; lia | lia]. }
        change (gz_skip g1) with (gz_skip g) in CK1.
        apply (GzPutcWalkU.putc_mid1 _ p c (gz_skip g)); [exact P0 | exact PB | exact SKR | exact SK | exact CK1 |].
        apply G_put_jalU.putc_jal64. apply evt_done. cbv beta.
         
        set (P48 := fun a => p + 48 <= a < p + 56 \/ p + 136 <= a < p + 144).
        assert (KP1 : magree DUSImg.psegsUS P48 m m1).
        { intros a Ha Pa. apply (magree_of_munch DUSImg.psegsUS _ _ _ MU1 WM1 a Ha). cbn [Frame.outside].
          unfold P48 in Pa. split; [clear - Pa PAT HATOP LOS; lia | exact I]. }
        assert (KP2 : magree DUSImg.psegsUS P48 m1 m2).
        { apply (G_put_kitU.state_keep RHEAP rpresS sched_fp RATPS RBLK HAX st LB LBL m L p g _ _ tp m1 m2 P48
                   RP2 HR HTP HBI Hheap).
          intros a Pa. unfold P48 in Pa. split; [lia |]. intros [Xa | [Xa | (bb & FB & (b' & k' & Ib & Lk & Rk))]];
            [lia | lia |].
          destruct Ib as [<- | []]. pose proof (HAP bb k' (G_put_fwU.msg_freed_owned g bb FB) Lk). lia. }
        pose proof (magree_trans DUSImg.psegsUS _ m m1 m2 KP1 KP2) as KP.
        assert (HWI1 : GzCallP.gz_whinv DUSImg.psegsUS m2 LM1 p g1)
          by exact (G_put_postU.whinv_keep gz_defrep gz_infrep m m2 L LM1 p g g1 HWI Hrep HREP1 eq_refl eq_refl eq_refl
                      HWOK1 KP).
         
        assert (RAE : bv_unsigned ra mod 2 = 0) by (destruct Hpre0 as (_ & (_ & _ & RA & _)); exact RA).
        assert (XB : forall a, gzfp L p g a -> GzCallP.gz_in_blks (LB ++ LBL) a)
          by (intros a; exact (G_put_kit2U.gzfp_in_blks L p g LB LBL a HBI Hheap)).
        assert (XT : forall i, 0 <= i < 8 -> ~ gzfp L p g (bv_unsigned tp - 48 + i)).
        { rewrite HTP. eapply GzDpostSeqP.gz_tls_off_X; [exact TLSH | exact HR | exact XB]. }
        assert (STF2 : stk DUSImg.psegsUS m2 (SP + -32) SP).
        { pose proof (Frame.stk_of_rw_cells _ _ _ _ FR2) as SF. cbn [cells_size csize] in SF.
          match type of SF with stk _ _ _ ?h => replace h with SP in SF by (cbn; lia) end. exact SF. }
        assert (F2 : @GzCallP.gz_call_post DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                       (wz SP) tp LB LBL (gzfp L p g) lo m st1 d1 m2 LBL1 fc B
                     /\ @GzCallP.gz_call_pre rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS
                          prelro0S (32 + Z.max GzWriteDSU.GZZERO_DEPTH_U GzWriteDSU.GZWRITE_DEPTH_U) 15 m2 st1 d1 LB LBL1 ra
                          (wz SP) tp fc lo B).
        { eapply (G_fold2.fold2_mid DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                    RATPS prelro0S rclientS HST L2 RPX AHS L5 L6 HAX TRANS WEAK HPR RCLI HTLS D TICKS _ _ m st d LB LBL ra
                    ra (wz SP) (wz (SP + -32)) tp fc0 lo B m1 m2 m2 (gzfp L p g) (GzOpenS.gz_error_x L p g) st1 d1 LBL1
                    fc).
          - exact Hpre0.
          - rewrite USP, U32. lia.
          - intros x Hx _. apply MU1. cbn [Frame.outside]. rewrite USP, U32 in Hx. split; [exact Hx | exact I].
          - exact WM1.
          - exact HCP0.
          - intros x _ _. reflexivity.
          - apply Frame.wmono_refl.
          - exact MI2.
          - rewrite USP, U32. exact STF2.
          - exact XINC.
          - exact XB.
          - exact XT.
          - lia.
          - exact RAE.
          - exact SC.
          - exact CF.
          - lia.
          - clear - AN HALT0 TKG TKE1 TKZ0 TKW0. lia. }
        destruct F2 as (CPm1 & CPn1).
        assert (WZ0 : 0 <= GzWriteDSU.GZZERO_DEPTH_U) by (vm_compute; discriminate).
        assert (CPz : @GzCallP.gz_call_pre rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS
                        prelro0S GzWriteDSU.GZZERO_DEPTH_U 15 m2 st1 d1 LB LBL1
                        (wz GzPutcWalkU.PUTC_68) (wz (SP + -32)) tp fc lo B).
        { eapply (GzDpostSeqP.gz_call_pre_push DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep sched_fp rauxv_okS
                    RATPS prelro0S L1 L4 L5 L6 PRF TLSB (32 + Z.max GzWriteDSU.GZZERO_DEPTH_U GzWriteDSU.GZWRITE_DEPTH_U) 15
                    GzWriteDSU.GZZERO_DEPTH_U 15 m2 m2 st1 d1 LB LBL1 ra (wz GzPutcWalkU.PUTC_68)
                    (wz SP) tp fc (SP + -32) lo B CPn1).
          all: rewrite ?USP.
          all: try exact WZ0; try exact MI2; try exact STK2.
          all: try (rewrite unsigned_lit by exact E6r; exact E6c).
          all: try (clear - HLO DGE DGZ GE0 WZ0 SPR; lia).
          - apply munch_refl.
          - apply Frame.wmono_refl. }
         
        match goal with |- implM _ (ZHooksS.zliftS _ _ _ ?M _) _ _ _ =>
          assert (RUNC : GzRunFacts.gz_runL 16 16 ZHooksD.G0 M (gz_blks g1) (fun _ _ => True)) end.
        { exact (G_putc_zmodelU.putc_zrest_runL HWRUN HLFR _ c g1 HWOK1 SKP). }
        pose proof CPn1 as CPn1'.
        destruct CPn1' as ((_ & R1n & _ & _ & _ & (HSC1 & _) & _) & (_ & _ & _ & _ & _ & _ & _ & _ & HAL01 & HALT1 & _ & HIDS1)).
        assert (SW1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))) by exact (sys_cells_wf _ _ _ _ HSC1).
        assert (INCO : incl (gz_blks g1) (map fst (DState.d_blocks d1))).
        { intros b0 Ib. destruct (proj1 (proj2 HHEAP1) b0 Ib) as (k & Lk & _).
          exact (GzKeepSeqP.lookup_some_in_k _ b0 _ (LOOKUP _ _ b0 k R1n Lk)). }
        apply (G_lkeep2U.lkeep_wrap _ _ 16 16 (gz_blks g1) (fun _ _ => True) d1 st1 _ _ RUNC SW1 (proj1 HHEAP1) INCO
                 (proj2 HIDS1) (proj1 HIDS1) HAL01 ltac:(clear - HALT1; lia)).
        eapply (G_zero_callU.call_zero_d RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS
                  gz_defrep gz_infrep GzWriteDSU.GZZERO_DEPTH_U 15 HZR NFF ltac:(lia) (Z * gzst)
                  (G_putc_zmodelU.putc_zcont (bv_unsigned (wz SP) - 32 + 7) c) 8 8 (fun _ _ => True)).
        + first [ clear - P0 P0' PB; lia | lia ].
        + split; [exact HM |]. split; [exact HREP1 |]. split; [exact HH |]. split; [exact HWI1 | exact HHEAP1].
        + exact SKP.
        + exact HWOK1.
        + exact CPz.
        + intros r (kept & Wr). exists (gz_blks (snd r)).
          exact (G_putc_zmodelU.putc_zcont_runL HWRUN HLFR _ c r (proj1 Wr)).
        + intros r. exact (G_putc_zmodelU.putc_zcont_lfr HLFR _ c r).
        + intros [z g2] d2 st2 ms2 WREL RR2 SK2 PB2 SM2 HV2 KF2 HPW AN2 SC2 CF2.
          cbn [fst snd] in RR2, SK2, PB2, SM2, HV2, KF2.
          destruct HPW as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6''
                           & F'' & fc'' & m3 & LBL2 & EMS2 & HCP2 & HBK2 & HLK2 & HWH2).
          subst ms2.
          rewrite (MState.ret_pc_even GzPutcWalkU.PUTC_68 E6r E6c).
          pose proof HCP2 as HCP2'.
          destruct HCP2' as ((MI3 & STK3 & _ & HR3 & _ & RP3 & _ & _ & _ & _) & _).
          rewrite U32 in STK3.
          assert (FPB1 : forall y, gzfp LM1 p g1 y -> 0 <= y < ATOP)
            by (apply (G_put_fwU.fp_below RHEAP gz_defrep gz_infrep L2 st1 (LB ++ LBL1) m2 LM1 p g1 LBL1 HR2
                         (incl_appr LB (incl_refl LBL1)) HREP1 HHEAP1)).
          assert (FR3 : rw_cells DUSImg.psegsUS m3 (SP + -32) [CB 8 j; C8 s1; C8 s0; C8 ra]).
          { apply (G_put_kitU.frame_keep rpresS sched_fp rclientS L6 RCLI RCAB (LB ++ LBL1)
                     (bv_unsigned (wz (SP + -32))) _ tp m2 m3 (SP + -32) _ SP D lo RP3 FR2).
            all: try (rewrite U32; clear - HLO DGE GE0 SPR; lia).
            all: try (cbn [cells_size csize]; clear - HLO DGE GE0 SPR; lia).
            all: try (clear - HLO HATOP DGE GE0 SPR; lia).
            all: try exact HSYS; try exact HEW.
            all: intros a Xa; pose proof (FPB1 a Xa); lia. }
          assert (STF3 : stk DUSImg.psegsUS m3 (SP + -32) SP).
          { pose proof (Frame.stk_of_rw_cells _ _ _ _ FR3) as SF. cbn [cells_size csize] in SF.
            match type of SF with stk _ _ _ ?h => replace h with SP in SF by (cbn; lia) end. exact SF. }
          assert (X2X : forall a, gzfp LM1 p g1 a -> gzfp L p g a).
          { intros a Fa.
            destruct Hdpre0 as (_ & R0 & _).
            destruct HCP0 as ((_ & _ & _ & _ & R1 & _) & _).
            exact (G_fp_keep.gzfp_keep_err0 RHEAP lbl_relS bmapS LOOKUP NODUP d d1 LB LBL LBL1 st1 m2 p g alloc a R0 R1
                     HR2 Hheap HHEAP1 HLK1 KEEPC Fa). }
          

          assert (CPF : @GzCallP.gz_call_post DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                          rauxv_okS (wz SP) tp LB LBL (gzfp L p g) lo m st2 d2 m3 LBL2 fc'' B).
          { eapply (G_fold2.fold2_end DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                      RATPS prelro0S HST L2 RPX AHS L5 L6 HAX TRANS WEAK LIST
                      (32 + Z.max GzWriteDSU.GZZERO_DEPTH_U GzWriteDSU.GZWRITE_DEPTH_U) 15 m m2 st1 d1 LB LBL LBL1 ra (wz SP)
                      (wz (SP + -32)) tp fc lo B (gzfp L p g) (gzfp LM1 p g1) m3 m3 st2 d2 LBL2 fc'' CPm1 CPn1).
            - rewrite USP, U32. first [clear - WS0; lia | lia].
            - exact HCP2.
            - intros x _ _. reflexivity.
            - apply Frame.wmono_refl.
            - exact MI3.
            - rewrite USP, U32. exact STF3.
            - exact X2X. }
          destruct HWH2 as (HM3 & REP3 & HH3 & HWI3 & HHEAP3).
          destruct (Z.eq_dec z (-1)) as [ZE | ZN].
          *  
            subst z.
            apply G_put_nrU.put_nr_implM with (r := (-1, g2)); [reflexivity |].
            apply (GzPutcWalkU.putc_zerr _ p c m3).
            apply (GzPutcWalkU.putc_epi _ SP lo j ra s0 s1 m3); [exact MI3 | exact STK3 | exact LOS | exact FR3 |].
            intros ST4. apply evt_done. cbv beta. intros OK12. unfold GzPutSUw.gzput_postU. cbv beta iota.
            do 14 eexists. exists F'', fc'', m3, LBL2.
            split; [reflexivity |].
            split; [exact CPF |].
            split; [exact (G_lkeep2U.lkeep_comp RHEAP lbl_relS bmapS BKEEP NODUP d d1 d2 LBL LBL1 LBL2 LB st1 m2
                             (proj1 LK0) R1n HR2 HLK1 HLK2 OK12 (proj2 LK0) ltac:(clear - AN; lia)) |].
            split; [exact REP3 |].
            split; [exact HHEAP3 |].
            split; [intros _; split; [exact HH3 | exact HWI3] |].
            intros HRd. exfalso. rewrite HM3 in HRd. unfold GZ_WRITE, GZ_READ in HRd. discriminate HRd.
          *  
            pose proof (SK2 ZN) as SKZ.
            assert (Z0 : z = 0) by (destruct RR2 as [R0 | R0]; [exact R0 | contradiction]).
            subst z.
            set (LM2 := bmapS (DState.d_blocks d2) LBL2) in *.
            assert (HWOK2 : GzWriteRun.gz_wokw g2) by exact (proj1 HWI3).
             
            assert (BK02 : GzCallP.gz_bkeep d d2 LBL (gzfp L p g)).
            { pose proof HCP0 as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & LKE) & _).
              eapply G_zok_kit.bkeep_trans; [exact HBK1 | exact HBK2 | | |].
              - intros k Hk. destruct (LKE k Hk) as [I | A]; [left; exact I |].
                right. intros a Ha. first [exact (A a Ha) | exact (XINC a (A a Ha))].
              - intros a Ha. first [exact Ha | exact (XINC a Ha)].
              - exact X2X. }
            assert (SELF2 : gz_self g2 = gz_self g).
            { destruct WREL as (kept2 & (_ & _ & SE2 & _)). cbn [snd] in SE2. rewrite SE2. reflexivity. }
            assert (BLK2 : forall b, In b (gz_blks g2) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b).
            { intros b Hb. destruct (KF2 b Hb) as [H | H].
              - left. exact (G_zok_kit.err_null_blks g alloc b H).
              - right. clear - H AN. lia. }
            assert (FRF : forall a, gzfp LM2 p g2 a -> gzfp L p g a \/ ~ GzCallP.gz_in_blks (LB ++ LBL) a).
            { intros a Fa.
              pose proof CPF as ((_ & _ & _ & _ & LR2 & _ & _ & _ & _ & LK2) & _ & ND2 & _).
              pose proof Hdpre0 as (_ & _ & ND0 & _).
              pose proof Hpre0 as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IDS0)).
              destruct (FPK st2 d d2 LB LBL LBL2 m3 p g g2 (gzfp L p g) HR3 (proj1 LK0) ND0 LR2 ND2 LK2 BK02 IDS0
                          SELF2 BLK2 a Fa) as [H | [H | H]]; [left; exact H | left; exact H | right; exact H]. }
            pose proof HWOK2 as ((HWM2 & HW12 & HW22 & _ & _ & _ & _ & _ & _ & HWS2) & _).
            destruct (G_gzrep_fieldsU.gzrep_wfields gz_defrep gz_infrep _ _ _ _ REP3)
              as (CM3 & CS3 & CA3 & CK3 & CE3 & CI3 & CP3 & RG3).
            assert (PBG : gz_posbound g1).
            { destruct (G_gzrep_fieldsU.gzrep_wfields gz_defrep gz_infrep _ _ _ _ HREP1) as (_ & _ & _ & _ & _ & _ & _ & RG1').
              first [destruct RG1' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                       & PBG1); exact PBG1
                    | unfold gz_ranges in RG1'; tauto]. }
            assert (PB2' : gz_pos g2 + gz_skip g2 + gz_have g2 + 1 <= GZ_OFF_MAX).
            { assert (U1 : gz_u32 (gz_have g1)) by (unfold gz_u32; change (gz_have g1) with (gz_have g); lia).
              pose proof (SM2 PBG U1) as S2.
              assert (E1 : GzBoundS.gz_sum g1 = gz_pos g + gz_skip g + gz_have g) by reflexivity.
              assert (E2 : GzBoundS.gz_sum g2 = gz_pos g2 + gz_skip g2 + gz_have g2) by reflexivity.
              rewrite E1, E2 in S2. lia. }
            unfold gz_ranges, gz_s32, gz_u32 in RG3.
            assert (PSB3 : gz_posbound g2)
              by (clear - RG3; repeat match type of RG3 with _ /\ ?R => destruct RG3 as [_ RG3] end; exact RG3).
            assert (POSR2 : 0 <= gz_pos g2 < 2^63 - 1)
              by (destruct PSB3 as ((SKP0 & PH0) & PSM); unfold GZ_OFF_MAX in *; clear - SKP0 PH0 PSM HH3 PB2'; lia).
            assert (LOW2 : GzBoundS.gz_lowU g2) by exact (proj1 PSB3).
            pose proof REP3 as REP3'.
            destruct REP3' as (pa3 & ma3 & ia3 & oa3 & nx3 & st03 & jk3 & hw3 & ef3 & rs3 & fn3 & ni3 & no3 & ao3 & pad13
                               & pad23 & zr13 & zr23 & HBI3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & HAP3).
            pose proof HREP1 as HREP1'.
            destruct HREP1' as (pa1 & ma1 & ia1 & oa1 & nx1 & st01 & jk1 & hw1 & ef1 & rs1 & fn1 & ni1 & no1 & ao1 & pad11
                                & pad21 & zr11 & zr21 & HBI1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & HAP1).
             
            match goal with |- ?G =>
              assert (SLOWK : gz_size g2 = 0 \/ (gz_size g2 <> 0 /\ gz_size g2 <= G_putc_model.putc_have g2) -> G) end.
            { intros SLOW.
              match goal with |- implM ?S (ZHooksS.zliftS ?dm ?df ?G0 (G_putc_zmodelU.putc_zcont ?a ?c0 (0, g2)) ?dd) ?st0 ?Q0
                                 ?ms0 =>
                change (implM S (ZHooksS.zliftS dm df G0
                          (fun hk => ZIface.sbind
                             (GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g2 a [c0 mod 256] 1)
                             (fun rg => G_putc_smodelU.putc_wcont c0 rg hk)) dd) st0 Q0 ms0) end.
              eapply implM_evt; [| intros ms' Hms; exact Hms].
              apply (GzPutcWalkU.putc_zok _ p c 0 m3); [lia | lia |].
              match goal with |- evt _ ?Q _ =>
                assert (KE0 : forall (x12 x13 x14 x15 : word),
                  evt DUSImg.psegsUS Q
                    (MS (mkR (wz GzPutcWalkU.PUTC_68) (wz (SP + -32)) gp tp t0'' t1'' t2'' (wz p) (wz c) (wz p) (wz c) x12 x13
                             x14 x15 a6'' a7'' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3'' t4'' t5'' t6'')
                        F'' (wz GzPutcWalkU.PUTC_12c) fc'' None m3 (seg_rom DUSImg.psegsUS)))
              end.
              { intros x12 x13 x14 x15.
                apply (GzPutcWalkU.putc_slow _ p c SP lo j ra s0 s1 m3); [exact MI3 | exact STK3 | lia | exact FR3 |].
                intros m3' cb ECB MU3' WM3' MI3' ST3' FR3'.
                apply G_put_jalU.putc_jal13c. apply evt_done. cbv beta.
                rewrite USP.
                replace (SP + -25) with (SP - 32 + 7) by lia.
                assert (EF4 : bv_unsigned (wz GzPutcWalkU.PUTC_140) mod 2 = 0) by (vm_compute; reflexivity).
                assert (XB1 : forall a, gzfp LM1 p g1 a -> GzCallP.gz_in_blks (LB ++ LBL1) a)
                  by (intros a; exact (G_put_kit2U.gzfp_in_blks LM1 p g1 LB LBL1 a HBI1 HHEAP1)).
                assert (XT1 : forall i, 0 <= i < 8 -> ~ gzfp LM1 p g1 (bv_unsigned tp - 48 + i)).
                { rewrite HTP. eapply GzDpostSeqP.gz_tls_off_X; [exact TLSH | exact HR2 | exact XB1]. }
                assert (STF3' : stk DUSImg.psegsUS m3' (SP + -32) SP).
                { pose proof (Frame.stk_of_rw_cells _ _ _ _ FR3') as SF. cbn [cells_size csize] in SF.
                  match type of SF with stk _ _ _ ?h => replace h with SP in SF by (cbn; lia) end. exact SF. }
                 
                assert (F3 : @GzCallP.gz_call_post DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                               rauxv_okS (wz SP) tp LB LBL1 (gzfp LM1 p g1) lo m2 st2 d2 m3' LBL2 fc'' B
                             /\ @GzCallP.gz_call_pre rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS
                                  prelro0S (32 + GzWriteDSU.GZWRITE_DEPTH_U) GzWriteDS.GZWRITE_TICKS_D m3' st2 d2 LB LBL2 ra
                                  (wz SP) tp fc'' lo B).
                { eapply (G_fold2.fold2_mid DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                            rauxv_okS RATPS prelro0S rclientS HST L2 RPX AHS L5 L6 HAX TRANS WEAK HPR RCLI HTLS
                            (32 + Z.max GzWriteDSU.GZZERO_DEPTH_U GzWriteDSU.GZWRITE_DEPTH_U) 15 _ _ m2 st1 d1 LB LBL1 ra
                            ra (wz SP) (wz (SP + -32)) tp fc lo B m2 m3 m3' (gzfp LM1 p g1) (gzfp LM1 p g1) st2 d2 LBL2
                            fc'').
                  - exact CPn1.
                  - rewrite USP, U32. first [clear - WS0; lia | lia].
                  - intros x _ _. reflexivity.
                  - apply Frame.wmono_refl.
                  - exact HCP2.
                  - intros x Hx _. apply MU3'. cbn [Frame.outside]. rewrite USP, U32 in Hx. split; [exact Hx | exact I].
                  - exact WM3'.
                  - exact MI3'.
                  - rewrite USP, U32. exact STF3'.
                  - intros a Ha. exact Ha.
                  - exact XB1.
                  - exact XT1.
                  - lia.
                  - exact RAE.
                  - exact SC2.
                  - exact CF2.
                  - lia.
                  - clear - AN AN2 HALT0 TKG TKE1 TKZ0 TKW0. lia. }
                destruct F3 as (CPm2 & CPn2).
                assert (CPw : @GzCallP.gz_call_pre rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS
                                prelro0S GzWriteDSU.GZWRITE_DEPTH_U GzWriteDS.GZWRITE_TICKS_D m3' st2 d2 LB LBL2
                                (wz GzPutcWalkU.PUTC_140) (wz (SP + -32)) tp fc'' lo B).
                { eapply (GzDpostSeqP.gz_call_pre_push DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep sched_fp
                            rauxv_okS RATPS prelro0S L1 L4 L5 L6 PRF TLSB (32 + GzWriteDSU.GZWRITE_DEPTH_U)
                            GzWriteDS.GZWRITE_TICKS_D GzWriteDSU.GZWRITE_DEPTH_U GzWriteDS.GZWRITE_TICKS_D m3' m3' st2 d2 LB LBL2
                            ra (wz GzPutcWalkU.PUTC_140) (wz SP) tp fc'' (SP + -32) lo B CPn2).
                  all: rewrite ?USP.
                  all: try exact WS0; try exact EF4; try exact MI3'; try exact ST3'.
                  all: try (clear - HLO DGE DGZ DGW GE0 WS0 SPR; lia).
                  - apply munch_refl.
                  - apply Frame.wmono_refl. }
                 
                assert (CPF' : @GzCallP.gz_call_post DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                 rauxv_okS (wz SP) tp LB LBL (gzfp L p g) lo m st2 d2 m3' LBL2 fc'' B).
                { eapply (G_fold2.fold2_end DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                            RATPS prelro0S HST L2 RPX AHS L5 L6 HAX TRANS WEAK LIST
                            (32 + Z.max GzWriteDSU.GZZERO_DEPTH_U GzWriteDSU.GZWRITE_DEPTH_U) 15 m m2 st1 d1 LB LBL LBL1 ra
                            (wz SP) (wz (SP + -32)) tp fc lo B (gzfp L p g) (gzfp LM1 p g1) m3 m3' st2 d2 LBL2 fc'' CPm1 CPn1).
                  - rewrite USP, U32. first [clear - WS0; lia | lia].
                  - exact HCP2.
                  - intros x Hx _. apply MU3'. cbn [Frame.outside]. rewrite USP, U32 in Hx. split; [exact Hx | exact I].
                  - exact WM3'.
                  - exact MI3'.
                  - rewrite USP, U32. exact STF3'.
                  - exact X2X. }
                 
                assert (BL1 : GzWrite_m.byte_list [c mod 256]).
                { unfold GzWrite_m.byte_list. constructor; [pose proof (Z.mod_pos_bound c 256 ltac:(lia)); lia | constructor]. }
                match goal with |- implM _ (ZHooksS.zliftS _ _ _ ?M _) _ _ _ =>
                  assert (RUNC2 : GzRunFacts.gz_runL 8 8 ZHooksD.G0 M (gz_blks g2) (fun _ _ => True)) end.
                { eapply (GzRunFacts.gz_runL_weaken (8 + 0) (8 + 0) 8 8); [lia | lia | intros r k H; exact H |].
                  eapply (GzRunFacts.gz_runL_bind 8 8 0 0);
                    [lia | exact (GzPutRunPf.write_runL HWRUN HLFR g2 _ [c mod 256] 1 HWOK2 ltac:(lia)
                                    ltac:(change (GzWrite_m.zlen [c mod 256]) with 1; lia) BL1) |].
                  intros [put g3] k _. cbv beta iota. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I]. }
                pose proof CPn2 as CPn2'.
                destruct CPn2' as ((_ & R2n & _ & _ & _ & (HSC2 & _) & _)
                                   & (_ & _ & _ & _ & _ & _ & _ & _ & HAL02 & HALT2 & _ & HIDS2)).
                assert (SW2 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d2))) by exact (sys_cells_wf _ _ _ _ HSC2).
                assert (INCO2 : incl (gz_blks g2) (map fst (DState.d_blocks d2))).
                { intros b0 Ib. destruct (proj1 (proj2 HHEAP3) b0 Ib) as (k & Lk & _).
                  exact (GzKeepSeqP.lookup_some_in_k _ b0 _ (LOOKUP _ _ b0 k R2n Lk)). }
                apply (G_lkeep2U.lkeep_wrap _ _ 8 8 (gz_blks g2) (fun _ _ => True) d2 st2 _ _ RUNC2 SW2 (proj1 HHEAP3) INCO2
                         (proj2 HIDS2) (proj1 HIDS2) HAL02
                         ltac:(clear - HALT2; change GzWriteDS.GZWRITE_TICKS_D with 24 in HALT2; lia)).
                eapply (G_write_callU.call_write_d RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                          bmapS gz_defrep gz_infrep HWR HWRUN HLFR (Z * gzst) (G_putc_smodelU.putc_wcont c) 0 0 []
                          (fun _ _ => True)).
                - first [ clear - P0 P0' PB; lia | lia ].
                - unfold GzHandleSU.gz_ptrU. split; [exact P0 | exact P8].
                - first [ clear - SPR LOS HATOP ATOP0; lia | lia ].
                - first [ clear; lia | lia ].
                - first [ clear - SPR LOS HATOP ATOP0; lia | lia ].
                - first [ clear - SPR S63; lia | lia ].
                -  
                  assert (FPB2 : forall y, gzfp LM2 p g2 y -> 0 <= y < ATOP)
                    by (apply (G_put_fwU.fp_below RHEAP gz_defrep gz_infrep L2 st2 (LB ++ LBL2) m3 LM2 p g2 LBL2 HR3
                                 (incl_appr LB (incl_refl LBL2)) REP3 HHEAP3)).
                  assert (KEEP3 : forall y, gzfp LM2 p g2 y -> m3' (wa y) = m3 (wa y))
                    by (apply (G_put_fwU.fp_kept m3 m3' LM2 p g2 lo (SP + -32) SP MU3' HATOP ltac:(first [clear - LOS; lia | lia])
                                 ltac:(first [clear - SPR; lia | lia]) ltac:(first [clear - SPR; lia | lia]) FPB2)).
                  assert (REP3w : gzrep DUSImg.psegsUS gz_defrep gz_infrep m3' LM2 p g2)
                    by exact (G_put_fwU.rep_agree gz_defrep gz_infrep FDH FIH m3 m3' LM2 LM2 p g2 REP3 WM3'
                                (fun _ _ => eq_refl) KEEP3).
                  assert (KP3 : magree DUSImg.psegsUS P48 m3 m3').
                  { intros a Ha Pa. apply (magree_of_munch DUSImg.psegsUS _ _ _ MU3' WM3' a Ha). cbn [Frame.outside].
                    unfold P48 in Pa. split; [clear - Pa PAT HATOP LOS; lia | exact I]. }
                  assert (HWI3w : GzCallP.gz_whinv DUSImg.psegsUS m3' LM2 p g2)
                    by exact (G_put_postU.whinv_keep gz_defrep gz_infrep m3 m3' LM2 LM2 p g2 g2 HWI3 REP3 REP3w eq_refl
                                eq_refl eq_refl HWOK2 KP3).
                  split; [exact HM3 |]. split; [exact REP3w |]. split; [exact HH3 |]. split; [exact HWI3w | exact HHEAP3].
                - exact LOW2.
                - exact PB2'.
                - exact HWOK2.
                -  
                  pose proof (G_gzrep_fieldsU.rw_cells_nth1 _ _ _ _ 1 _ FR3' eq_refl) as C1F.
                  pose proof (SysStep.rw_cells_bytes_at _ _ _ _ C1F) as B1.
                  rewrite <- (Z_to_bv_mod64 c) in ECB.
                  pose proof (G_putc_auxU.cb_val (c mod 2^64) cb ltac:(apply Z.mod_pos_bound; lia) ECB) as CBV.
                  replace (zbytes [c mod 256]) with (cells_bytes [C1 cb]).
                  + eapply InitMem.bytes_at_eqa; [exact B1 |]. first [reflexivity | cbn; lia | lia].
                  + cbn [cells_bytes cbytes zbytes map app]. rewrite CBV. f_equal. apply G_put_kit2U.z8_eqm.
                    rewrite Z.mod_mod by lia. apply G_put_kit2U.mod64_256.
                - change (1 <= Z.of_nat 1). lia.
                - constructor; [pose proof (Z.mod_pos_bound c 256 ltac:(lia)); lia | constructor].
                - intros x Hx. try (cbn [length] in Hx); try (change (Z.of_nat 1) with 1 in Hx). rewrite U32. split.
                  + apply RCAB. first [ clear - Hx LOS HATOP ATOP0; lia | lia ].
                  + unfold GzCallP.gz_xsys. intros [X2 | [X2 | X2]].
                    * first [ clear - Hx X2 HSYS DGE DGW GE0 SPR; destruct HSYS; lia | destruct HSYS; lia ].
                    * first [ clear - Hx X2 HEW DGE DGW GE0 SPR; destruct HEW; lia | destruct HEW; lia ].
                    * pose proof (L6 x X2) as L6x. first [ clear - Hx L6x LOS HATOP ATOP0; lia | lia ].
                - intros x Hx Fx. try (cbn [length] in Hx); try (change (Z.of_nat 1) with 1 in Hx).
                  pose proof (G_put_fwU.fp_below RHEAP gz_defrep gz_infrep L2 st2 (LB ++ LBL2) m3 LM2 p g2 LBL2 HR3
                                (incl_appr LB (incl_refl LBL2)) REP3 HHEAP3 x Fx) as FX.
                  first [ clear - Hx FX LOS HATOP; lia | lia ].
                - exact CPw.
                - intros [put g3] _. unfold G_putc_smodelU.putc_wcont.
                  apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
                - intros [put g3]. unfold G_putc_smodelU.putc_wcont. apply GzRunFacts.gz_lfr_ret.
                - intros [put g3] d3 st3 ms3 WREL3 RR3 WPB3 HPW3 AN3 SC3 CF3. cbn [fst] in RR3.
                  destruct HPW3 as (t0w & t1w & t2w & a1w & a2w & a3w & a4w & a5w & a6w & a7w & t3w & t4w & t5w & t6w
                                    & Fw & fcw & m4 & LBL3 & EMS3 & HCP3 & HBK3 & HLK3 & HWH3).
                  subst ms3.
                  apply G_put_nrU.put_nr_implM with (r := (if put =? 1 then c mod 256 else -1, g3));
                    [unfold G_putc_smodelU.putc_wcont; reflexivity |].
                  assert (EF4r : 0 <= GzPutcWalkU.PUTC_140 < 2^64) by (vm_compute; split; congruence).
                  rewrite (MState.ret_pc_even GzPutcWalkU.PUTC_140 EF4r ltac:(vm_compute; reflexivity)).
                  pose proof HCP3 as HCP3'.
                  destruct HCP3' as ((MI4 & STK4 & _ & HR4 & _ & RP4 & _ & _ & _ & _) & _).
                  rewrite U32 in STK4.
                  assert (FPB2 : forall y, gzfp LM2 p g2 y -> 0 <= y < ATOP)
                    by (apply (G_put_fwU.fp_below RHEAP gz_defrep gz_infrep L2 st2 (LB ++ LBL2) m3 LM2 p g2 LBL2 HR3
                                 (incl_appr LB (incl_refl LBL2)) REP3 HHEAP3)).
                  assert (FR4 : rw_cells DUSImg.psegsUS m4 (SP + -32) [CB 7 (firstn 7 j); C1 cb; C8 s1; C8 s0; C8 ra]).
                  { apply (G_put_kitU.frame_keep rpresS sched_fp rclientS L6 RCLI RCAB (LB ++ LBL2)
                             (bv_unsigned (wz (SP + -32))) _ tp m3' m4 (SP + -32) _ SP D lo RP4 FR3').
                    all: try (rewrite U32; clear - HLO DGE GE0 SPR; lia).
                    all: try (cbn [cells_size csize]; clear - HLO DGE GE0 SPR; lia).
                    all: try (clear - HLO HATOP DGE GE0 SPR; lia).
                    all: try exact HSYS; try exact HEW.
                    all: intros a Xa; pose proof (FPB2 a Xa); lia. }
                  assert (STF4 : stk DUSImg.psegsUS m4 (SP + -32) SP).
                  { pose proof (Frame.stk_of_rw_cells _ _ _ _ FR4) as SF. cbn [cells_size csize] in SF.
                    match type of SF with stk _ _ _ ?h => replace h with SP in SF by (cbn; lia) end. exact SF. }
                   
                  assert (SEG3 : @GzCallP.gz_call_post DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                   rauxv_okS (wz SP) tp LB LBL2 (fun a => gzfp L p g a \/ gzfp LM2 p g2 a) lo m3' st3 d3 m4
                                   LBL3 fcw B).
                  { exact (GzDpostSeqP.gz_call_post_seq_w DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                             sched_fp rauxv_okS RATPS prelro0S HST L2 RPX AHS L5 L6 HAX TRANS WEAK
                             (32 + GzWriteDSU.GZWRITE_DEPTH_U) GzWriteDS.GZWRITE_TICKS_D m3' st2 d2 LB LBL2 ra (wz SP)
                             (wz (SP + -32)) tp fc'' fcw lo B m3' m4 m4 (gzfp LM2 p g2)
                             (fun a => gzfp L p g a \/ gzfp LM2 p g2 a) st3 d3 LBL3
                             CPn2 ltac:(rewrite USP, U32; lia) (fun _ _ _ => eq_refl) (Frame.wmono_refl DUSImg.psegsUS m3')
                             HCP3 (fun _ _ _ => eq_refl) (Frame.wmono_refl DUSImg.psegsUS m4) MI4
                             ltac:(rewrite USP, U32; exact STF4) (fun a H => or_intror H)). }
                  assert (CPfin : @GzCallP.gz_call_post DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                                    sched_fp rauxv_okS (wz SP) tp LB LBL (gzfp L p g) lo m st3 d3 m4 LBL3 fcw B).
                  { eapply G_zok_kit.cpost_trans_fresh.
                    all: first [exact L2 | exact TRANS | exact WEAK | exact LIST | exact RRS | exact RCF | exact DISJ
                                | exact NODUP | exact CPF' | idtac].
                    1: rewrite USP; clear - HATOP HLO DGE GE0; lia.
                    1: exact SEG3.
                    1: intros a; exact (G_put_kit2U.gzfp_in_blks LM2 p g2 LB LBL2 a HBI3 HHEAP3).
                    1: exact FRF. }
                  destruct HWH3 as (HM4 & REP4 & HH4 & HWI4 & HHEAP4).
                  pose proof (proj1 HIDS1) as IDF1.
                  assert (LND : Z.land c 255 = c mod 256).
                  { change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. }
                  destruct (Z.eq_dec put 1) as [P1 | PN].
                  ++ subst put. cbn [Z.eqb].
                     apply (GzPutcWalkU.putc_sret1 _ c m4); [exact CR |].
                     apply (GzPutcWalkU.putc_epiS _ SP lo (firstn 7 j) cb ra s0 s1 m4);
                       [exact MI4 | exact STK4 | exact LOS | exact FR4 |].
                     intros ST5. apply evt_done. cbv beta. intros OK23 OK13. unfold GzPutSUw.gzput_postU. cbv beta iota.
                     rewrite LND.
                     do 14 eexists. exists Fw, fcw, m4, LBL3.
                     split; [reflexivity |].
                     split; [exact CPfin |].
                     split; [exact (G_lkeep2U.lkeep_comp RHEAP lbl_relS bmapS BKEEP NODUP d d1 d3 LBL LBL1 LBL3 LB st1 m2
                                      (proj1 LK0) R1n HR2 HLK1
                                      (G_lkeep2U.lkeep_comp RHEAP lbl_relS bmapS BKEEP NODUP d1 d2 d3 LBL1 LBL2 LBL3 LB st2 m3
                                         R1n R2n HR3 HLK2 HLK3 OK23 IDF1 ltac:(clear - AN2; lia))
                                      OK13 (proj2 LK0) ltac:(clear - AN; lia)) |].
                     split; [exact REP4 |].
                     split; [exact HHEAP4 |].
                     split; [intros _; split; [exact HH4 | exact HWI4] |].
                     intros HRd. exfalso. rewrite HM4 in HRd. unfold GZ_WRITE, GZ_READ in HRd. discriminate HRd.
                  ++ assert (PB0 : put =? 1 = false) by (apply Z.eqb_neq; exact PN). rewrite PB0.
                     apply (GzPutcWalkU.putc_sretF _ c put m4); [exact CR | lia | exact PN |].
                     apply (GzPutcWalkU.putc_epiS _ SP lo (firstn 7 j) cb ra s0 s1 m4);
                       [exact MI4 | exact STK4 | exact LOS | exact FR4 |].
                     intros ST5. apply evt_done. cbv beta. intros OK23 OK13. unfold GzPutSUw.gzput_postU. cbv beta iota.
                     do 14 eexists. exists Fw, fcw, m4, LBL3.
                     split; [reflexivity |].
                     split; [exact CPfin |].
                     split; [exact (G_lkeep2U.lkeep_comp RHEAP lbl_relS bmapS BKEEP NODUP d d1 d3 LBL LBL1 LBL3 LB st1 m2
                                      (proj1 LK0) R1n HR2 HLK1
                                      (G_lkeep2U.lkeep_comp RHEAP lbl_relS bmapS BKEEP NODUP d1 d2 d3 LBL1 LBL2 LBL3 LB st2 m3
                                         R1n R2n HR3 HLK2 HLK3 OK23 IDF1 ltac:(clear - AN2; lia))
                                      OK13 (proj2 LK0) ltac:(clear - AN; lia)) |].
                     split; [exact REP4 |].
                     split; [exact HHEAP4 |].
                     split; [intros _; split; [exact HH4 | exact HWI4] |].
                     intros HRd. exfalso. rewrite HM4 in HRd. unfold GZ_WRITE, GZ_READ in HRd. discriminate HRd. }
               
              destruct SLOW as [S0 | (SZ2 & FULL2)].
              ++ rewrite S0 in CS3.
                 apply (GzPutcWalkU.putc_size0 _ p m3); [exact P0 | exact PB | exact CS3 |].
                 apply KE0.
              ++ destruct (HWS2 SZ2) as (HSW2 & (b & bs & IN2 & LEN2 & BL2) & NIA2 & _ & _).
                 unfold GzWrite_m.zlen in LEN2.
                 destruct (G_put_kit2U.in_blk_rep gz_defrep gz_infrep m3 LM2 p g2 b bs REP3 SZ2 IN2)
                   as (k1 & Lk1 & Sk1 & C48_1).
                 destruct (proj2 HWI3 SZ2) as (bw & sw & kw & INw & Lkw & C136w).
                 rewrite IN2 in INw. injection INw as <- <-. rewrite Lk1 in Lkw. injection Lkw as <-.
                 assert (AVN : gz_avail_in g2 <> 0).
                 { intros AZ. unfold G_putc_model.putc_have, G_putc_model.putc_ni in FULL2. rewrite AZ in FULL2.
                   cbn in FULL2. lia. }
                 destruct NIA2 as [(AZ & _) | (q0 & NQ & Q0 & AP & QS)]; [contradiction |].
                 assert (NQ0 : G_putc_model.putc_ni g2 = GpBuf q0).
                 { unfold G_putc_model.putc_ni. rewrite (proj2 (Z.eqb_neq _ _) AVN). exact NQ. }
                 assert (HV0 : G_putc_model.putc_have g2 = q0 + gz_avail_in g2)
                   by (unfold G_putc_model.putc_have; rewrite NQ0; reflexivity).
                 rewrite NQ in C136w. cbn [gz_ptr_val] in C136w.
                 pose proof HHEAP3 as (ND3 & HIN3 & HID3).
                 assert (BK1 : 0 <= blk_addr k1 /\ blk_addr k1 + blk_size k1 <= ATOP).
                 { destruct (HIN3 b) as (kk & Lkk & Ikk); [apply in_cons; exact (in_owned_in g2 b bs IN2) |].
                   rewrite Lk1 in Lkk. injection Lkk as <-.
                   destruct (L2 st2 (LB ++ LBL2) m3 k1 HR3) as (B0 & B1 & B2);
                     [apply in_or_app; right; exact Ikk | clear - B0 B1 B2; lia]. }
                 assert (BPOS : 0 < blk_addr k1).
                 { destruct (HIN3 b) as (kk & Lkk & Ikk); [apply in_cons; exact (in_owned_in g2 b bs IN2) |].
                   rewrite Lk1 in Lkk. injection Lkk as <-.
                   exact (RPOS st2 (LB ++ LBL2) m3 k1 HR3 ltac:(apply in_or_app; right; exact Ikk)). }
                 assert (HVS : q0 + gz_avail_in g2 = gz_size g2)
                   by (first [clear - HV0 FULL2 AP QS Q0 HSW2 LEN2; lia | lia]).
                 apply (GzPutcWalkU.putc_full _ p (gz_size g2) (gz_avail_in g2) (blk_addr k1 + q0) (blk_addr k1) m3).
                 all: try exact P0; try exact PB; try exact MI3; try exact CS3; try exact CI3; try exact C48_1; try exact C136w.
                 all: try (clear - HSW2 HW12 HW22 AVN AP Q0 QS HVS BK1 BPOS Sk1 LEN2 HATOP HLO SPR DGE GE0 ATOP0; lia).
                 apply KE0. }
            destruct (Z.eq_dec (gz_size g2) 0) as [SZ0 | SZ2]; [exact (SLOWK (or_introl SZ0)) |].
            destruct (Z_lt_ge_dec (G_putc_model.putc_have g2) (gz_size g2)) as [ROOM2 | FULL2];
              [| exact (SLOWK (or_intror (conj SZ2 (Z.ge_le _ _ FULL2))))].
             
            destruct (HWS2 SZ2) as (HSW2 & (b & bs & IN2 & LEN2 & BL2) & NIA2 & _ & _).
            unfold GzWrite_m.zlen in LEN2.
            assert (NIQ : exists q0, G_putc_model.putc_ni g2 = GpBuf q0 /\ 0 <= q0
                          /\ (gz_avail_in g2 <> 0 -> gz_next_in g2 = GpBuf q0)).
            { unfold G_putc_model.putc_ni. destruct (gz_avail_in g2 =? 0) eqn:A0.
              - exists 0. split; [reflexivity |]. split; [lia |]. intros H. apply Z.eqb_eq in A0. contradiction.
              - destruct NIA2 as [(AZ & _) | (q0 & NQ & Q0 & _ & _)]; [apply Z.eqb_neq in A0; contradiction |].
                exists q0. split; [exact NQ |]. split; [exact Q0 | intros _; exact NQ]. }
            destruct NIQ as (q0 & NQ0 & Q00 & NQA).
            assert (HV0 : G_putc_model.putc_have g2 = q0 + gz_avail_in g2)
              by (unfold G_putc_model.putc_have; rewrite NQ0; reflexivity).
            assert (AV0 : 0 <= gz_avail_in g2) by lia.
            assert (SZR : 0 < gz_size g2 < 2^31) by (first [clear - HSW2 SZ2 RG3 AV0 HV0 ROOM2 Q00; lia | lia]).
            apply G_put_nrU.put_nr_implM with (r := (c mod 256, G_putc_model.putc_g' g2 c)).
            assert (ZS1 : 1 < gz_size g2) by (first [clear - HSW2 SZ2 SZR; lia | lia]).
            assert (ZSU : gz_u32 (gz_size g2)) by (unfold gz_u32; first [clear - SZR; lia | lia]).
            assert (ZH0 : 0 <= G_putc_model.putc_have g2) by (first [clear - HV0 Q00 AV0; lia | lia]).
            { apply G_putc_zmodelU.putc_zcont_eq; [first [discriminate | lia] | exact SKZ | exact ZS1 | exact ZSU | exact ZH0
                                                  | exact ROOM2]. }
            apply (GzPutcWalkU.putc_zok _ p c 0 m3); [lia | lia |].
            clear RG3.
            destruct (G_put_kit2U.in_blk_rep gz_defrep gz_infrep m3 LM2 p g2 b bs REP3 SZ2 IN2) as (k1 & Lk1 & Sk1 & C48_1).
            pose proof HHEAP3 as (ND3 & HIN3 & HID3).
            assert (BK1 : 0 <= blk_addr k1 /\ blk_addr k1 + blk_size k1 <= ATOP).
            { destruct (HIN3 b) as (kk & Lkk & Ikk); [apply in_cons; exact (in_owned_in g2 b bs IN2) |].
              rewrite Lk1 in Lkk. injection Lkk as <-.
              destruct (L2 st2 (LB ++ LBL2) m3 k1 HR3) as (B0 & B1 & B2);
                [apply in_or_app; right; exact Ikk | clear - B0 B1 B2; lia]. }
            assert (BPOS : 0 < blk_addr k1).
            { destruct (HIN3 b) as (kk & Lkk & Ikk); [apply in_cons; exact (in_owned_in g2 b bs IN2) |].
              rewrite Lk1 in Lkk. injection Lkk as <-.
              exact (RPOS st2 (LB ++ LBL2) m3 k1 HR3 ltac:(apply in_or_app; right; exact Ikk)). }
            destruct (proj2 HWI3 SZ2) as (bw & sw & kw & INw & Lkw & C136w).
            rewrite IN2 in INw. injection INw as <- <-. rewrite Lk1 in Lkw. injection Lkw as <-.
            assert (LV : snd (gz_in_live g2) = G_putc_model.putc_have g2).
            { unfold gz_in_live, G_putc_model.putc_have, G_putc_model.putc_ni.
              destruct (gz_avail_in g2 =? 0) eqn:A0.
              - apply Z.eqb_eq in A0. rewrite A0. destruct (gz_next_in g2); reflexivity.
              - rewrite (NQA (proj1 (Z.eqb_neq _ _) A0)). cbn. reflexivity. }
            destruct (G_putc_auxU.in_byte_cell gz_defrep gz_infrep m3 LM2 p g2 b bs k1 REP3 SZ2 IN2 Lk1
                        ltac:(rewrite LV; lia)) as (w0 & CW0).
            rewrite LV in CW0.
            assert (APK1 : blk_addr k1 + blk_size k1 <= p \/ p + 248 <= blk_addr k1)
              by exact (HAP3 b k1 (in_owned_in g2 b bs IN2) Lk1).
            assert (LND : Z.land (c mod 2^64) 255 = c mod 256).
            { change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2^8) with 256.
              apply G_put_kit2U.mod64_256. }
            rewrite <- (Z_to_bv_mod64 c).
            match goal with |- evt _ ?Q _ =>
              assert (KB : forall (mB : mem) (t hv : Z),
                Frame.munch [(p + 136, p + 144)] m3 mB -> Frame.wmono DUSImg.psegsUS m3 mB -> mem_inv DUSImg.psegsUS mB ->
                rw_cells DUSImg.psegsUS mB (p + 136) [c8 (gz_ptr_val (blk_addr k1) (G_putc_model.putc_ni g2))] ->
                0 <= t < 2^64 -> hv = (t - blk_addr k1) mod 2^32 -> hv = G_putc_model.putc_have g2 ->
                evt DUSImg.psegsUS Q
                  (MS (mkR (wz GzPutcWalkU.PUTC_68) (wz (SP + -32)) gp tp t0'' t1'' t2'' (wz p) (wz (c mod 2^64)) (wz p)
                           (wz (c mod 2^64)) (wz (gz_size g2)) (wz (blk_addr k1)) (wz t) (wz hv) a6'' a7'' s2 s3 s4 s5 s6
                           s7 s8 s9 s10 s11 t3'' t4'' t5'' t6'')
                      F'' (wz GzPutcWalkU.PUTC_c8) fc'' None mB (seg_rom DUSImg.psegsUS)))
            end.
            { intros mB t hv MUB WMB MIB C136B TR TH THV.
              set (q := blk_addr k1 + hv).
              assert (QR : blk_addr k1 <= q /\ q + 1 <= blk_addr k1 + Z.of_nat (length bs))
                by (unfold q; clear - THV HV0 ROOM2 HSW2 LEN2 Q00 AV0; lia).
              assert (CWB : rw_cells DUSImg.psegsUS mB q [C1 w0]).
              { unfold q. rewrite THV. eapply Frame.rw_cells_transport; [exact CW0 | exact MUB | exact WMB |].
                cbn [Frame.disjoint_from cells_size csize].
                split; [first [clear - QR Sk1 APK1 THV; unfold q in QR; lia | lia] | exact I]. }
              assert (CIB : rw_cells DUSImg.psegsUS mB (p + 144) [C4 (wz (gz_avail_in g2))]).
              { eapply Frame.rw_cells_transport; [exact CI3 | exact MUB | exact WMB |].
                cbn [Frame.disjoint_from cells_size csize]. split; [lia | exact I]. }
              assert (CPB : rw_cells DUSImg.psegsUS mB (p + 16) [C8 (wz (gz_pos g2 mod 2^64))]).
              { rewrite (Z_to_bv_mod64 (gz_pos g2)). eapply Frame.rw_cells_transport; [exact CP3 | exact MUB | exact WMB |].
                cbn [Frame.disjoint_from cells_size csize]. split; [lia | exact I]. }
              assert (PR : 0 <= gz_pos g2 mod 2^64 < 2^63 - 1) by (rewrite Z.mod_small by lia; lia).
              pose proof (Z.mod_pos_bound c (2^64) ltac:(lia)) as CRR.
              assert (FBF : (0 <= gz_avail_in g2 < 2^31 - 1 /\ 0 < blk_addr k1 < 2^64) /\ q = blk_addr k1 + hv
                            /\ q + 1 <= 2^64 /\ (q + 1 <= p \/ p + 248 <= q) /\ hv < gz_size g2).
              { unfold q. clear - THV HV0 ROOM2 SZR Q00 AV0 BK1 BPOS QR APK1 Sk1 HATOP HLO SPR DGE GE0.
                unfold q in QR. repeat split; lia. }
              destruct FBF as ((F1 & F2) & F3 & F4 & F5 & F6).
              apply (GzPutcWalkU.putc_fastB _ p (gz_size g2) (gz_avail_in g2) t (blk_addr k1) (gz_pos g2 mod 2^64)
                       (c mod 2^64) hv q w0 mB).
              all: try exact P0; try exact PB; try exact SZR; try exact TR; try exact TH; try exact MIB; try exact CWB.
              all: try exact CIB; try exact CPB; try exact PR; try exact CRR.
              all: try exact F1; try exact F2; try exact F3; try exact F4; try exact F5; try exact F6.
              intros m4 cb ECB MU4 WM4 MI4 C1q C144' C16'.
              pose proof (G_putc_auxU.cb_val (c mod 2^64) cb CRR ECB) as CBV.
               
              assert (FR4 : rw_cells DUSImg.psegsUS m4 (SP + -32) [CB 8 j; C8 s1; C8 s0; C8 ra]).
              { eapply Frame.rw_cells_transport; [| exact MU4 | exact WM4 |].
                - eapply Frame.rw_cells_transport; [exact FR3 | exact MUB | exact WMB |].
                  cbn [Frame.disjoint_from cells_size csize].
                  split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | lia] | exact I].
                - cbn [Frame.disjoint_from cells_size csize].
                  split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | unfold q; lia] |].
                  split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | lia] |].
                  split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | lia] | exact I]. }
              assert (STK4 : stk DUSImg.psegsUS m4 lo (SP + -32)).
              { apply (Frame.stk_transport_disjoint DUSImg.psegsUS [(q, q + 1); (p + 144, p + 148); (p + 16, p + 24)] mB m4 lo
                         (SP + -32)); [| exact MU4 | exact WM4 |].
                - apply (Frame.stk_transport_disjoint DUSImg.psegsUS [(p + 136, p + 144)] m3 mB lo (SP + -32));
                    [exact STK3 | exact MUB | exact WMB |].
                  cbn [Frame.disjoint_from].
                  split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | lia] | exact I].
                - cbn [Frame.disjoint_from].
                  split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | unfold q; lia] |].
                  split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | lia] |].
                  split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | lia] | exact I]. }
              pose proof (Frame.wmono_trans DUSImg.psegsUS m3 mB m4 WMB WM4) as WM34.
               
              assert (AG4 : forall x : word,
                        ~ (p + 16 <= bv_unsigned x < p + 24) -> ~ (p + 136 <= bv_unsigned x < p + 148) ->
                        ~ (q <= bv_unsigned x < q + 1) -> m4 x = m3 x).
              { intros x H1 H2 H3.
                rewrite (MU4 x); [| cbn [Frame.outside]; split; [exact H3 |]; split; [lia |]; split; [exact H1 | exact I]].
                apply MUB. cbn [Frame.outside]. split; [lia | exact I]. }
               
              assert (HDISJ : forall b' k', In b' (gz_owned g2) -> b' <> b -> LM2 b' = Some k' ->
                        blk_addr k' + blk_size k' <= blk_addr k1 \/ blk_addr k1 + Z.of_nat (length bs) <= blk_addr k').
              { intros b' k' Hb' Hne Hk'.
                destruct (HIN3 b) as (kk & Lkk & Ikk); [apply in_cons; exact (in_owned_in g2 b bs IN2) |].
                rewrite Lk1 in Lkk. injection Lkk as <-.
                destruct (HIN3 b') as (kk' & Lkk' & Ikk'); [apply in_cons; exact Hb' |].
                rewrite Hk' in Lkk'. injection Lkk' as <-.
                assert (ID : blk_id k1 <> blk_id k').
                { intros E. apply Hne. symmetry.
                  exact (HID3 b b' k1 k' ltac:(apply in_cons; exact (in_owned_in g2 b bs IN2)) ltac:(apply in_cons; exact Hb')
                           Lk1 Hk' E). }
                destruct (DISJ st2 (LB ++ LBL2) m3 k1 k' HR3 ltac:(apply in_or_app; right; exact Ikk)
                            ltac:(apply in_or_app; right; exact Ikk') ID) as [D1 | D1]; clear - D1 Sk1; lia. }
              assert (NIB : gz_avail_in g2 <> 0 -> exists q1, gz_next_in g2 = GpBuf q1)
                by (intros HA; exists q0; exact (NQA HA)).
              assert (HBND : forall b' k', In b' (gz_blks g2) -> LM2 b' = Some k' ->
                        0 <= blk_addr k' /\ blk_addr k' + blk_size k' <= 2^64).
              { intros b' k' Hb' Hk'. destruct (HIN3 b' Hb') as (kk & Lkk & Ikk). rewrite Hk' in Lkk. injection Lkk as <-.
                destruct (L2 st2 (LB ++ LBL2) m3 k' HR3) as (B0 & B1 & B2);
                  [apply in_or_app; right; exact Ikk | clear - B0 B1 B2 HATOP HLO SPR DGE GE0; lia]. }
              assert (REP4 : gzrep DUSImg.psegsUS gz_defrep gz_infrep m4 LM2 p (G_putc_model.putc_g' g2 c)).
              { apply (G_in_appendU.gzrep_in_append gz_defrep gz_infrep FDH FIH m3 m4 LM2 p g2 b bs k1 [c mod 256]
                         (G_putc_model.putc_ni g2) (G_putc_model.putc_have g2) REP3 ND3 SZ2 IN2 Lk1 HDISJ NIB eq_refl eq_refl).
                - discriminate.
                - change (G_putc_model.putc_have g2 + 1 <= Z.of_nat (length bs)). clear - ROOM2 HSW2 LEN2; lia.
                - change (gz_avail_in g2 + 1 < 2^32). clear - ROOM2 HV0 Q00 SZR; lia.
                - change (GzWrite_m.zlen [c mod 256]) with 1. exact PB2'.
                - unfold GzWrite_m.byte_list. constructor; [apply Z.mod_pos_bound; lia | constructor].
                - exact HBND.
                - exact WM34.
                - intros a Ha H1 H2 H3. apply AG4.
                  + rewrite wa_unsigned by exact Ha. exact H1.
                  + rewrite wa_unsigned by exact Ha. exact H2.
                  + rewrite wa_unsigned by exact Ha. rewrite <- THV in H3.
                    unfold q. change (GzWrite_m.zlen [c mod 256]) with 1 in H3. lia.
                - unfold c8.
                  replace (wz (SysState.s64 (gz_pos g2 + GzWrite_m.zlen [c mod 256]))) with (wz (gz_pos g2 mod 2^64 + 1));
                    [exact C16' |].
                  apply G_put_kit2U.wz_eqm. rewrite G_put_kit2U.s64_mod. change (GzWrite_m.zlen [c mod 256]) with 1.
                  rewrite Zplus_mod, Z.mod_mod, <- Zplus_mod by lia. reflexivity.
                - eapply Frame.rw_cells_transport; [exact C136B | exact MU4 | exact WM4 |].
                  cbn [Frame.disjoint_from cells_size csize c8].
                  split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | unfold q; lia] |].
                  split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | lia] |].
                  split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | lia] | exact I].
                - change (GzWrite_m.zlen [c mod 256]) with 1. exact C144'.
                - rewrite <- THV. fold q.
                  apply (InitMem.rw_cells_recast DUSImg.psegsUS m4 q [C1 cb] _ C1q).
                  + cbn. split; [reflexivity | exact I].
                  + cbn [cells_bytes cbytes zbytes map app]. rewrite CBV. f_equal. apply G_put_kit2U.z8_eqm.
                    rewrite Z.mod_mod by lia. symmetry. apply G_put_kit2U.mod64_256.
                  + reflexivity. }
              apply (GzPutcWalkU.putc_epi _ SP lo j ra s0 s1 m4); [exact MI4 | exact STK4 | clear - HLO DGE GE0; lia | exact FR4 |].
              intros ST5. apply evt_done. cbv beta. intros OK12. unfold GzPutSUw.gzput_postU. cbv beta iota.
              rewrite LND.
              do 14 eexists. exists F'', fc'', m4, LBL2.
              split; [reflexivity |].
              split.
              {  
                set (Y := fun a => (p + 16 <= a < p + 24) \/ (p + 136 <= a < p + 148) \/ (q <= a < q + 1)).
                assert (YB : forall a, Y a -> GzCallP.gz_in_blks (LB ++ LBL2) a).
                { intros a Ya.
                  destruct HBI3 as (ks & Lks & Aks & Sks).
                  destruct (HIN3 (gz_self g2)) as (kks & Lkks & Ikks); [unfold gz_blks; cbn; left; reflexivity |].
                  rewrite Lks in Lkks. injection Lkks as <-.
                  destruct (HIN3 b) as (kk & Lkk & Ikk); [apply in_cons; exact (in_owned_in g2 b bs IN2) |].
                  rewrite Lk1 in Lkk. injection Lkk as <-.
                  unfold Y in Ya. destruct Ya as [Ya | [Ya | Ya]].
                  - exists ks. split; [apply in_or_app; right; exact Ikks | clear - Ya Aks Sks; lia].
                  - exists ks. split; [apply in_or_app; right; exact Ikks | clear - Ya Aks Sks; lia].
                  - exists k1. split; [apply in_or_app; right; exact Ikk | unfold q in Ya; clear - Ya QR Sk1; lia]. }
                assert (YF : forall a, Y a -> gzfp L p g a \/ ~ GzCallP.gz_in_blks (LB ++ LBL) a).
                { intros a Ya. unfold Y in Ya. destruct Ya as [Ya | [Ya | Ya]].
                  - left. left. lia.
                  - left. left. lia.
                  - apply FRF. right. exists b, k1. split; [apply in_cons; exact (in_owned_in g2 b bs IN2) |].
                    split; [eapply GzStateP.owned_not_self; [exact HAP3 | exact HBI3 | exact (in_owned_in g2 b bs IN2)] |].
                    split; [exact Lk1 | unfold q in Ya; clear - Ya QR Sk1; lia]. }
                pose proof CPF as (CPFd & CPFx & CPFn & CPFi).
                assert (SEG : GzCallP.gz_dpost DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                rauxv_okS (wz SP) tp LB LBL2 (fun a => gzfp L p g a \/ Y a) lo m3 st2 d2 m4 LBL2 B).
                { apply (G_zok_kit.dpost_stores DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                           rauxv_okS RATPS HST L2 RPX AHS L5 HAX (wz SP) tp LB LBL LBL2 (gzfp L p g) (gzfp L p g) Y lo B m
                           st2 d2 m3 m4 HTP).
                  - rewrite USP. clear - HATOP HLO DGE GE0. lia.
                  - pose proof Hdpre0 as (_ & _ & _ & _ & SPB0 & _). exact SPB0.
                  - exact CPFd.
                  - intros x Hx. apply AG4; intros H; apply Hx;
                      (split; [unfold Y | apply YB; unfold Y]; first [left; exact H | right; left; exact H | right; right; exact H]).
                  - exact WM34.
                  - exact MI4.
                  - rewrite USP. exact ST5. }
                eapply G_zok_kit.cpost_trans_fresh.
                all: first [exact L2 | exact TRANS | exact WEAK | exact LIST | exact RRS | exact RCF | exact DISJ
                            | exact NODUP | exact CPF | idtac].
                1: rewrite USP; clear - HATOP HLO DGE GE0; lia.
                1: exact (conj SEG (conj CPFx (conj CPFn CPFi))).
                1: exact YB.
                1: exact YF. }
              split; [exact (G_lkeep2U.lkeep_comp RHEAP lbl_relS bmapS BKEEP NODUP d d1 d2 LBL LBL1 LBL2 LB st1 m2
                               (proj1 LK0) R1n HR2 HLK1 HLK2 OK12 (proj2 LK0) ltac:(clear - AN; lia)) |].
              split; [exact REP4 |].
              split.
              { assert (GB : gz_blks (G_putc_model.putc_g' g2 c) = gz_blks g2).
                { unfold gz_blks, G_putc_model.putc_g'.
                  cbn [gz_self gz_path_blk gz_in gz_out gz_msg gz_strm gz_set_pos gz_set_avail_in gz_set_in gz_set_next_in].
                  rewrite IN2. reflexivity. }
                unfold gz_in_heap. rewrite GB. exact HHEAP3. }
              split.
              - intros _. split; [exact HH3 |]. split.
                + apply (G_putc_auxU.wokw_append g2 (c mod 256) (G_putc_model.putc_ni g2) (G_putc_model.putc_have g2) q0
                           HWOK2 SZ2).
                  * pose proof (Z.mod_pos_bound c 256 ltac:(lia)). lia.
                  * exact NQ0.
                  * exact Q00.
                  * exact HV0.
                  * exact AV0.
                  * exact ROOM2.
                + intros _. exists b, (GzWrite_m.splice bs (G_putc_model.putc_have g2) [c mod 256]), k1.
                  split; [unfold G_putc_model.putc_g'; cbn [gz_in gz_set_pos gz_set_avail_in gz_set_in gz_set_next_in];
                          rewrite IN2; reflexivity |].
                  split; [exact Lk1 |].
                  change (gz_next_in (G_putc_model.putc_g' g2 c)) with (G_putc_model.putc_ni g2).
                  eapply Frame.rw_cells_transport; [exact C136B | exact MU4 | exact WM4 |].
                  cbn [Frame.disjoint_from cells_size csize c8].
                  split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | unfold q; lia] |].
                  split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | lia] |].
                  split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | lia] | exact I].
              - intros HRd. exfalso. change (gz_mode g2 = GZ_READ) in HRd. rewrite HM3 in HRd.
                unfold GZ_WRITE, GZ_READ in HRd. discriminate HRd. }
             
            destruct (gz_avail_in g2 =? 0) eqn:A0.
            ++ apply Z.eqb_eq in A0. rewrite A0 in CI3.
               apply (GzPutcWalkU.putc_fastA0 _ p (gz_size g2) (blk_addr k1)
                        (wz (gz_ptr_val (blk_addr k1) (gz_next_in g2))) m3); [exact P0 | exact PB | exact SZR | dlia |
                        exact MI3 | exact CS3 | exact CI3 | exact C136w | exact C48_1 |].
               intros mB MUB WMB MIB C136B.
               apply (KB mB (blk_addr k1) 0 MUB WMB MIB).
               ** unfold G_putc_model.putc_ni. rewrite A0. cbn [Z.eqb gz_ptr_val]. rewrite Z.add_0_r. exact C136B.
               ** dlia.
               ** rewrite Z.sub_diag. reflexivity.
               ** rewrite HV0, A0. unfold G_putc_model.putc_ni in NQ0. rewrite A0 in NQ0. cbn in NQ0. injection NQ0 as <-.
                  dlia.
            ++ apply Z.eqb_neq in A0.
               assert (NQ1 : gz_next_in g2 = GpBuf q0) by exact (NQA A0).
               rewrite NQ1 in C136w. cbn [gz_ptr_val] in C136w.
               apply (GzPutcWalkU.putc_fastA _ p (gz_size g2) (gz_avail_in g2) (blk_addr k1 + q0) (blk_addr k1) m3);
                 [exact P0 | exact PB | exact SZR | idtac | idtac | idtac | idtac | | exact MI3 | exact CS3 | exact CI3 |
                  exact C136w | exact C48_1 |].
                
               1: first [clear - A0 AV0 HV0 Q00 ROOM2 SZR; lia | dlia].
               1: first [clear - BPOS Q00; lia | dlia].
               1: first [clear - AV0 HV0 Q00 ROOM2 SZR BK1 Sk1 HATOP HLO SPR DGE GE0 ATOP0 HSW2 LEN2; lia | dlia].
               1: first [clear - BK1 Sk1 HATOP HLO SPR DGE GE0 ATOP0; lia | dlia].
               { replace (blk_addr k1 + q0 + gz_avail_in g2 - blk_addr k1) with (q0 + gz_avail_in g2) by ring.
                 rewrite Z.mod_small by (first [clear - AV0 HV0 Q00 ROOM2 SZR; lia | dlia]).
                 first [clear - AV0 HV0 Q00 ROOM2 SZR; lia | dlia]. }
               apply (KB m3 (blk_addr k1 + q0 + gz_avail_in g2) _ (munch_refl _ _) (Frame.wmono_refl DUSImg.psegsUS m3) MI3).
               ** unfold G_putc_model.putc_ni. rewrite (proj2 (Z.eqb_neq _ _) A0), NQ1. exact C136w.
               ** first [clear - AV0 HV0 Q00 ROOM2 SZR BK1 Sk1 HATOP HLO SPR DGE GE0 ATOP0 HSW2 LEN2; lia | dlia].
               ** reflexivity.
               ** replace (blk_addr k1 + q0 + gz_avail_in g2 - blk_addr k1) with (q0 + gz_avail_in g2) by ring.
                  rewrite Z.mod_small by (first [clear - AV0 HV0 Q00 ROOM2 SZR; lia | dlia]).
                  first [clear - HV0; lia | dlia]. }
     
    apply (GzPutcWalkU.putc_pro _ SP lo); [exact HMI | exact HSTK | clear - LOS; lia |].
    intros m1 j MU1 WM1 MI1 ST1 FR1.
    assert (TR1 : forall A cs, p <= A -> A + Z.of_nat (cells_size cs) <= p + 248 -> rw_cells DUSImg.psegsUS m A cs ->
                    rw_cells DUSImg.psegsUS m1 A cs).
    { intros A cs HA1 HA2 RC. eapply Frame.rw_cells_transport; [exact RC | exact MU1 | exact WM1 |].
      cbn [Frame.disjoint_from]. split; [clear - HA2 PAT HATOP LOS; lia | exact I]. }
    assert (CM1 : rw_cells DUSImg.psegsUS m1 (p + 24) [C4 (wz (gz_mode g))])
      by (apply TR1; [lia | cbn [cells_size csize]; lia | exact CM]).
    assert (CE1 : rw_cells DUSImg.psegsUS m1 (p + 120) [C4 (wz (gz_err g))])
      by (apply TR1; [lia | cbn [cells_size csize]; lia | exact CE]).
    assert (CA1 : rw_cells DUSImg.psegsUS m1 (p + 76) [C4 (wz (gz_again g))])
      by (apply TR1; [lia | cbn [cells_size csize]; lia | exact CA]).
    rewrite HM in CM1. unfold GZ_WRITE in CM1.
    destruct (Z.eq_dec (gz_err g) 0) as [E0 | EN].
    - rewrite E0 in CE1.
      apply (GzPutcWalkU.putc_pass0 _ p); [exact P0 | exact PB | exact P8 | exact CM1 | exact CE1 |].
      apply (GzPutcWalkU.putc_pre _ p).
      exact (K18 m1 j MU1 WM1 MI1 ST1 FR1).
    - apply orb_prop in HEA. destruct HEA as [HE0 | HA0].
      { apply Z.eqb_eq in HE0. unfold Z_OK in HE0. contradiction. }
      apply negb_true_iff, Z.eqb_neq in HA0.
      apply (GzPutcWalkU.putc_pass1 _ p (gz_err g) (gz_again g)); [exact P0 | exact PB | exact P8 | lia | exact EN | lia
                                                                 | exact HA0 | exact CM1 | exact CE1 | exact CA1 |].
      apply (GzPutcWalkU.putc_pre _ p).
      exact (K18 m1 j MU1 WM1 MI1 ST1 FR1).
  Qed.
End PutcZero.
