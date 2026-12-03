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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS GzRunFacts GzErrorRun StrError GzPutRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP GzOpenS GzWriteS ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsP GzKeepSeqP GzWriteDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzPutSUw GzOpenSU GzWriteSUc GzHandleSU GzWriteDSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require G_lkeep2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzPutcWalkU G_put_jalU G_gzrep_fieldsU G_put_nrU G_put_postU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require G_put_call3U G_put_kitU G_put_fwU G_putc_auxU G_put_kit2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require G_putc_smodelU G_write_callU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_putc_model G_fold2 G_fp_keep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
Local Notation wz z := (Z_to_bv 64 z).

Section PutcSlow.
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

  Theorem gzputc_slow : forall (ra gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                                  : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p c : Z) (g : gzst)
      (D TICKS lo B SP : Z),
    0 <= SP < 2^64 -> SP < 2 ^ 63 -> 32 + GZERROR_STACK_S <= D -> 32 + GzWriteDSU.GZWRITE_DEPTH_U <= D ->
    GzOpenS.GZERROR_TICKS + GzWriteDS.GZWRITE_TICKS_D <= TICKS ->
    GzPut_m.gz_guard_w g = true -> gz_skip g = 0 ->
    (gz_size g = 0 \/ (gz_avail_in g <> 0 /\ gz_size g <= G_putc_model.putc_have g)) ->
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
    intros until SP. intros SPR S63 DGE DGW TKG HG SK SLOW Ha0 P0 P8 CR PBI LOW Hrep Hheap Hw Hpre.
    assert (A0 : a0 = wz p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned). subst a0.
    pose proof HG as HG0.
    unfold GzPut_m.gz_guard_w in HG. apply andb_prop in HG. destruct HG as (HM & HEA). apply Z.eqb_eq in HM.
    assert (ATOP0 : 0 <= ATOP) by (pose proof (@ATOP_lo rc) as AT; lia).
    assert (TKW0 : 0 <= GzWriteDS.GZWRITE_TICKS_D) by (vm_compute; discriminate).
    assert (TKE : GzOpenS.GZERROR_TICKS <= TICKS) by lia.
    assert (USP : bv_unsigned (wz SP) = SP) by (apply unsigned_lit; lia).
    pose proof Hpre as Hpre0.
    assert (LK0 : lbl_relS (DState.d_blocks d) LBL /\
                  Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d))
      by (destruct Hpre0 as ((_ & R0 & _) & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (IDS & _))); exact (conj R0 IDS)).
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
    pose proof (G_put_kitU.errx_fp L p g HAP HBI) as XINC.
    assert (E4 : (0 <=? GzPutcWalkU.PUTC_54) && (GzPutcWalkU.PUTC_54 <? 2^64) && (GzPutcWalkU.PUTC_54 mod 2 =? 0) = true)
      by (vm_compute; reflexivity).
    apply andb_prop in E4. destruct E4 as (E4 & E4c). apply andb_prop in E4. destruct E4 as (E4a & E4b).
    apply Z.leb_le in E4a. apply Z.ltb_lt in E4b. apply Z.eqb_eq in E4c.
    assert (E4r : 0 <= GzPutcWalkU.PUTC_54 < 2^64) by lia.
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
        by (apply (G_put_fwU.fp_kept m m1 L p g lo (SP + -32) SP MU1 HATOP ltac:(lia) ltac:(lia) ltac:(lia) FPB)).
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
                (G_putc_model.putc_cont (bv_unsigned (wz SP) - 32 + 7) c) 8 8 (gz_blks (gz_error_m g Z_OK None None))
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
      - intros alloc. apply (G_putc_smodelU.putc_cont_slow_runL HWRUN HLFR);
          [apply GzErrorRun.gz_error_m_wokw; exact HWOK | exact SK].
      - intros alloc. apply (G_putc_smodelU.putc_cont_slow_lfr HLFR). exact SK.
      -
        intros alloc d1 st1 ms1 F1 fc1 _ HP AN SC CF.
        rename F into F0, fc into fc0. rename F1 into F, fc1 into fc. cbv beta.
        set (g1 := gz_error_m g Z_OK None alloc) in *.
        destruct HP as (HPE & KEEPC).
        destruct HPE as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2
                         & LBL1 & EMS & HCP & HBK1 & HLK1 & HREP1 & HHEAP1).
        subst ms1.
        apply G_putc_smodelU.putc_slow_split; [exact SK |].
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
        change (gz_skip g1) with (gz_skip g) in CK1. rewrite SK in CK1.
        apply (GzPutcWalkU.putc_mid0 _ p c); [exact P0 | exact PB | exact CK1 |].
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
        match goal with |- evt _ ?Q _ =>
          assert (KE0 : forall (x12 x13 x14 x15 : word),
            evt DUSImg.psegsUS Q
              (MS (mkR (wz GzPutcWalkU.PUTC_54) (wz (SP + -32)) gp tp t0' t1' t2' (wz p) (wz c) (wz p) (wz c) x12 x13 x14
                       x15 a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                  F (wz GzPutcWalkU.PUTC_12c) fc None m2 (seg_rom DUSImg.psegsUS)))
        end.
        { intros x12 x13 x14 x15.
          apply (GzPutcWalkU.putc_slow _ p c SP lo j ra s0 s1 m2); [exact MI2 | exact STK2 | lia | exact FR2 |].
          intros m3 cb ECB MU3 WM3 MI3 ST3 FR3.
          apply G_put_jalU.putc_jal13c. apply evt_done. cbv beta.
          rewrite USP.
          replace (SP + -25) with (SP - 32 + 7) by lia.
          assert (EF4 : bv_unsigned (wz GzPutcWalkU.PUTC_140) mod 2 = 0) by (vm_compute; reflexivity).
          assert (RAE : bv_unsigned ra mod 2 = 0) by (destruct Hpre0 as (_ & (_ & _ & RA & _)); exact RA).
          assert (WS0 : 0 <= GzWriteDSU.GZWRITE_DEPTH_U) by (vm_compute; discriminate).
          assert (XB : forall a, gzfp L p g a -> GzCallP.gz_in_blks (LB ++ LBL) a)
            by (intros a; exact (G_put_kit2U.gzfp_in_blks L p g LB LBL a HBI Hheap)).
          assert (XT : forall i, 0 <= i < 8 -> ~ gzfp L p g (bv_unsigned tp - 48 + i)).
          { rewrite HTP. eapply GzDpostSeqP.gz_tls_off_X; [exact TLSH | exact HR | exact XB]. }
          assert (STF3 : stk DUSImg.psegsUS m3 (SP + -32) SP).
          { pose proof (Frame.stk_of_rw_cells _ _ _ _ FR3) as SF. cbn [cells_size csize] in SF.
            match type of SF with stk _ _ _ ?h => replace h with SP in SF by (cbn; lia) end. exact SF. }
          assert (F2 : @GzCallP.gz_call_post DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                         (wz SP) tp LB LBL (gzfp L p g) lo m st1 d1 m3 LBL1 fc B
                       /\ @GzCallP.gz_call_pre rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS
                            prelro0S (32 + GzWriteDSU.GZWRITE_DEPTH_U) GzWriteDS.GZWRITE_TICKS_D m3 st1 d1 LB LBL1 ra (wz SP)
                            tp fc lo B).
          { eapply (G_fold2.fold2_mid DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                      RATPS prelro0S rclientS HST L2 RPX AHS L5 L6 HAX TRANS WEAK HPR RCLI HTLS D TICKS _ _ m st d LB LBL ra
                      ra (wz SP) (wz (SP + -32)) tp fc0 lo B m1 m2 m3 (gzfp L p g) (GzOpenS.gz_error_x L p g) st1 d1 LBL1
                      fc).
            - exact Hpre0.
            - rewrite USP, U32. lia.
            - intros x Hx _. apply MU1. cbn [Frame.outside]. rewrite USP, U32 in Hx. split; [exact Hx | exact I].
            - exact WM1.
            - exact HCP0.
            - intros x Hx _. apply MU3. cbn [Frame.outside]. rewrite USP, U32 in Hx. split; [exact Hx | exact I].
            - exact WM3.
            - exact MI3.
            - rewrite USP, U32. exact STF3.
            - exact XINC.
            - exact XB.
            - exact XT.
            - lia.
            - exact RAE.
            - exact SC.
            - exact CF.
            - lia.
            - destruct Hpre0 as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & HALT & _)). unfold GzOpenS.GZERROR_TICKS in *. lia. }
          destruct F2 as (CPm & CPn).
          assert (CPw : @GzCallP.gz_call_pre rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS
                          prelro0S GzWriteDSU.GZWRITE_DEPTH_U GzWriteDS.GZWRITE_TICKS_D m3 st1 d1 LB LBL1
                          (wz GzPutcWalkU.PUTC_140) (wz (SP + -32)) tp fc lo B).
          { eapply (GzDpostSeqP.gz_call_pre_push DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep sched_fp rauxv_okS
                      RATPS prelro0S L1 L4 L5 L6 PRF TLSB (32 + GzWriteDSU.GZWRITE_DEPTH_U) GzWriteDS.GZWRITE_TICKS_D
                      GzWriteDSU.GZWRITE_DEPTH_U GzWriteDS.GZWRITE_TICKS_D m3 m3 st1 d1 LB LBL1 ra (wz GzPutcWalkU.PUTC_140)
                      (wz SP) tp fc (SP + -32) lo B CPn).
            all: rewrite ?USP.
            all: try exact WS0; try exact EF4; try exact MI3; try exact ST3.
            all: try (clear - HLO DGE DGW GE0 WS0 SPR; lia).
            - apply munch_refl.
            - apply Frame.wmono_refl. }
          assert (BL1 : GzWrite_m.byte_list [c mod 256]).
          { unfold GzWrite_m.byte_list. constructor; [pose proof (Z.mod_pos_bound c 256 ltac:(lia)); lia | constructor]. }
          match goal with |- implM _ (ZHooksS.zliftS _ _ _ ?M _) _ _ _ =>
            assert (RUNC : GzRunFacts.gz_runL 8 8 ZHooksD.G0 M (gz_blks g1) (fun _ _ => True)) end.
          { eapply (GzRunFacts.gz_runL_weaken (8 + 0) (8 + 0) 8 8); [lia | lia | intros r k H; exact H |].
            eapply (GzRunFacts.gz_runL_bind 8 8 0 0);
              [lia | exact (GzPutRunPf.write_runL HWRUN HLFR g1 _ [c mod 256] 1 HWOK1 ltac:(lia)
                              ltac:(change (GzWrite_m.zlen [c mod 256]) with 1; lia) BL1) |].
            intros [put g3] k _. cbv beta iota. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I]. }
          pose proof CPn as CPn'.
          destruct CPn' as ((_ & R1n & _ & _ & _ & (HSC1 & _) & _) & (_ & _ & _ & _ & _ & _ & _ & _ & HAL01 & HALT1 & _ & HIDS1)).
          assert (SW1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))) by exact (sys_cells_wf _ _ _ _ HSC1).
          assert (INCO : incl (gz_blks g1) (map fst (DState.d_blocks d1))).
          { intros b0 Ib. destruct (proj1 (proj2 HHEAP1) b0 Ib) as (k & Lk & _).
            exact (GzKeepSeqP.lookup_some_in_k _ b0 _ (LOOKUP _ _ b0 k R1n Lk)). }
          apply (G_lkeep2U.lkeep_wrap _ _ 8 8 (gz_blks g1) (fun _ _ => True) d1 st1 _ _ RUNC SW1 (proj1 HHEAP1) INCO
                   (proj2 HIDS1) (proj1 HIDS1) HAL01 ltac:(clear - HALT1; change GzWriteDS.GZWRITE_TICKS_D with 24 in HALT1; lia)).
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
            assert (FPB1 : forall y, gzfp LM1 p g1 y -> 0 <= y < ATOP)
              by (apply (G_put_fwU.fp_below RHEAP gz_defrep gz_infrep L2 st1 (LB ++ LBL1) m2 LM1 p g1 LBL1 HR2
                           (incl_appr LB (incl_refl LBL1)) HREP1 HHEAP1)).
            assert (KEEP3 : forall y, gzfp LM1 p g1 y -> m3 (wa y) = m2 (wa y))
              by (apply (G_put_fwU.fp_kept m2 m3 LM1 p g1 lo (SP + -32) SP MU3 HATOP ltac:(lia) ltac:(lia) ltac:(lia)
                           FPB1)).
            assert (REP3 : gzrep DUSImg.psegsUS gz_defrep gz_infrep m3 LM1 p g1)
              by exact (G_put_fwU.rep_agree gz_defrep gz_infrep FDH FIH m2 m3 LM1 LM1 p g1 HREP1 WM3 (fun _ _ => eq_refl)
                          KEEP3).
            assert (KP3 : magree DUSImg.psegsUS P48 m2 m3).
            { intros a Ha Pa. apply (magree_of_munch DUSImg.psegsUS _ _ _ MU3 WM3 a Ha). cbn [Frame.outside].
              unfold P48 in Pa. split; [clear - Pa PAT HATOP LOS; lia | exact I]. }
            assert (HWI3 : GzCallP.gz_whinv DUSImg.psegsUS m3 LM1 p g1)
              by exact (G_put_postU.whinv_keep gz_defrep gz_infrep m2 m3 LM1 LM1 p g1 g1 HWI1 HREP1 REP3 eq_refl eq_refl
                          eq_refl HWOK1 KP3).
            split; [exact HM |]. split; [exact REP3 |]. split; [exact HH |]. split; [exact HWI3 | exact HHEAP1].
          - exact LOW.
          - change (gz_pos g + gz_skip g + gz_have g + 1 <= GZ_OFF_MAX). exact PBI.
          - exact HWOK1.
          -
            pose proof (G_gzrep_fieldsU.rw_cells_nth1 _ _ _ _ 1 _ FR3 eq_refl) as C1F.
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
            pose proof (G_put_fwU.fp_below RHEAP gz_defrep gz_infrep L2 st1 (LB ++ LBL1) m2 LM1 p g1 LBL1 HR2
                          (incl_appr LB (incl_refl LBL1)) HREP1 HHEAP1 x Fx) as FX.
            first [ clear - Hx FX LOS HATOP; lia | lia ].
          - exact CPw.
          - intros [put g3] _. unfold G_putc_smodelU.putc_wcont.
            apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
          - intros [put g3]. unfold G_putc_smodelU.putc_wcont. apply GzRunFacts.gz_lfr_ret.
          - intros [put g3] d3 st3 ms3 WREL RR WPB HPW AN3 SC3 CF3. cbn [fst] in RR.
            destruct HPW as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6''
                             & F'' & fc'' & m4 & LBL3 & EMS3 & HCP3 & HBK3 & HLK3 & HWH3).
            subst ms3.
            apply G_put_nrU.put_nr_implM with (r := (if put =? 1 then c mod 256 else -1, g3));
              [unfold G_putc_smodelU.putc_wcont; reflexivity |].
            assert (EF4r : 0 <= GzPutcWalkU.PUTC_140 < 2^64) by (vm_compute; split; congruence).
            rewrite (MState.ret_pc_even GzPutcWalkU.PUTC_140 EF4r ltac:(vm_compute; reflexivity)).
            pose proof HCP3 as HCP3'.
            destruct HCP3' as ((MI4 & STK4 & _ & HR4 & _ & RP4 & _ & _ & _ & _) & _).
            rewrite U32 in STK4.
            assert (FPB1 : forall y, gzfp LM1 p g1 y -> 0 <= y < ATOP)
              by (apply (G_put_fwU.fp_below RHEAP gz_defrep gz_infrep L2 st1 (LB ++ LBL1) m2 LM1 p g1 LBL1 HR2
                           (incl_appr LB (incl_refl LBL1)) HREP1 HHEAP1)).
            assert (FR4 : rw_cells DUSImg.psegsUS m4 (SP + -32) [CB 7 (firstn 7 j); C1 cb; C8 s1; C8 s0; C8 ra]).
            { apply (G_put_kitU.frame_keep rpresS sched_fp rclientS L6 RCLI RCAB (LB ++ LBL1)
                       (bv_unsigned (wz (SP + -32))) _ tp m3 m4 (SP + -32) _ SP D lo RP4 FR3).
              all: try (rewrite U32; clear - HLO DGE GE0 SPR; lia).
              all: try (cbn [cells_size csize]; clear - HLO DGE GE0 SPR; lia).
              all: try (clear - HLO HATOP DGE GE0 SPR; lia).
              all: try exact HSYS; try exact HEW.
              all: intros a Xa; pose proof (FPB1 a Xa); lia. }
            assert (STF4 : stk DUSImg.psegsUS m4 (SP + -32) SP).
            { pose proof (Frame.stk_of_rw_cells _ _ _ _ FR4) as SF. cbn [cells_size csize] in SF.
              match type of SF with stk _ _ _ ?h => replace h with SP in SF by (cbn; lia) end. exact SF. }
            assert (X2X : forall a, gzfp LM1 p g1 a -> gzfp L p g a).
            { intros a Fa.
              destruct Hdpre0 as (_ & R0 & _).
              destruct HCP0 as ((_ & _ & _ & _ & R1 & _) & _).
              exact (G_fp_keep.gzfp_keep_err0 RHEAP lbl_relS bmapS LOOKUP NODUP d d1 LB LBL LBL1 st1 m2 p g alloc a R0 R1
                       HR2 Hheap HHEAP1 HLK1 KEEPC Fa). }
            assert (CPF : @GzCallP.gz_call_post DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                            rauxv_okS (wz SP) tp LB LBL (gzfp L p g) lo m st3 d3 m4 LBL3 fc'' B).
            { eapply (G_fold2.fold2_end DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                        RATPS prelro0S HST L2 RPX AHS L5 L6 HAX TRANS WEAK LIST (32 + GzWriteDSU.GZWRITE_DEPTH_U)
                        GzWriteDS.GZWRITE_TICKS_D m m3 st1 d1 LB LBL LBL1 ra (wz SP) (wz (SP + -32)) tp fc lo B
                        (gzfp L p g) (gzfp LM1 p g1) m4 m4 st3 d3 LBL3 fc'' CPm CPn).
              - rewrite USP, U32. lia.
              - exact HCP3.
              - intros x _ _. reflexivity.
              - apply Frame.wmono_refl.
              - exact MI4.
              - rewrite USP, U32. exact STF4.
              - exact X2X. }
            destruct HWH3 as (HM3 & REP4 & HH3 & HWI4 & HHEAP4).
            assert (LND : Z.land c 255 = c mod 256).
            { change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. }
            destruct (Z.eq_dec put 1) as [P1 | PN].
            + subst put. cbn [Z.eqb].
              apply (GzPutcWalkU.putc_sret1 _ c m4); [exact CR |].
              apply (GzPutcWalkU.putc_epiS _ SP lo (firstn 7 j) cb ra s0 s1 m4); [exact MI4 | exact STK4 | exact LOS | exact FR4 |].
              intros ST5. apply evt_done. cbv beta. intros OK13. unfold GzPutSUw.gzput_postU. cbv beta iota.
              rewrite LND.
              do 14 eexists. exists F'', fc'', m4, LBL3.
              split; [reflexivity |].
              split; [exact CPF |].
              split; [exact (G_lkeep2U.lkeep_comp RHEAP lbl_relS bmapS BKEEP NODUP d d1 d3 LBL LBL1 LBL3 LB st1 m2
                               (proj1 LK0) R1n HR2 HLK1 HLK3 OK13 (proj2 LK0) ltac:(clear - AN; lia)) |].
              split; [exact REP4 |].
              split; [exact HHEAP4 |].
              split; [intros _; split; [exact HH3 | exact HWI4] |].
              intros HRd. exfalso. rewrite HM3 in HRd. unfold GZ_WRITE, GZ_READ in HRd. discriminate HRd.
            + assert (PB0 : put =? 1 = false) by (apply Z.eqb_neq; exact PN). rewrite PB0.
              apply (GzPutcWalkU.putc_sretF _ c put m4); [exact CR | lia | exact PN |].
              apply (GzPutcWalkU.putc_epiS _ SP lo (firstn 7 j) cb ra s0 s1 m4); [exact MI4 | exact STK4 | exact LOS | exact FR4 |].
              intros ST5. apply evt_done. cbv beta. intros OK13. unfold GzPutSUw.gzput_postU. cbv beta iota.
              do 14 eexists. exists F'', fc'', m4, LBL3.
              split; [reflexivity |].
              split; [exact CPF |].
              split; [exact (G_lkeep2U.lkeep_comp RHEAP lbl_relS bmapS BKEEP NODUP d d1 d3 LBL LBL1 LBL3 LB st1 m2
                               (proj1 LK0) R1n HR2 HLK1 HLK3 OK13 (proj2 LK0) ltac:(clear - AN; lia)) |].
              split; [exact REP4 |].
              split; [exact HHEAP4 |].
              split; [intros _; split; [exact HH3 | exact HWI4] |].
              intros HRd. exfalso. rewrite HM3 in HRd. unfold GZ_WRITE, GZ_READ in HRd. discriminate HRd. }
        destruct (Z.eq_dec (gz_size g) 0) as [S0 | SZ].
        + change (gz_size g1) with (gz_size g) in CS1. rewrite S0 in CS1.
          apply (GzPutcWalkU.putc_size0 _ p m2); [exact P0 | exact PB | exact CS1 |].
          apply KE0.
        +
          destruct SLOW as [S0 | (AVN & FULL)]; [contradiction |].
          pose proof HWOK as ((HWM & HW1 & HW2 & _ & _ & _ & _ & _ & _ & HWS) & _).
          destruct (HWS SZ) as (HSW & (b & bs & IN & LEN & BL) & NIA & _ & _).
          unfold GzWrite_m.zlen in LEN.
          assert (IN1 : gz_in g1 = Some (b, bs)) by exact IN.
          destruct (G_put_kit2U.in_blk_rep gz_defrep gz_infrep m2 LM1 p g1 b bs HREP1 SZ IN1) as (k1 & Lk1 & Sk1 & C48_1).
          destruct (proj2 HWI1 SZ) as (bw & sw & kw & INw & Lkw & C136w).
          rewrite IN1 in INw. injection INw as <- <-. rewrite Lk1 in Lkw. injection Lkw as <-.
          destruct NIA as [(AZ & _) | (q0 & NQ & Q0 & AP & QS)]; [contradiction |].
          assert (NQ0 : G_putc_model.putc_ni g = GpBuf q0).
          { unfold G_putc_model.putc_ni. rewrite (proj2 (Z.eqb_neq _ _) AVN). exact NQ. }
          assert (HV0 : G_putc_model.putc_have g = q0 + gz_avail_in g)
            by (unfold G_putc_model.putc_have; rewrite NQ0; reflexivity).
          change (gz_next_in g1) with (gz_next_in g) in C136w. rewrite NQ in C136w. cbn [gz_ptr_val] in C136w.
          change (gz_avail_in g1) with (gz_avail_in g) in CI1.
          change (gz_size g1) with (gz_size g) in CS1.
          pose proof HHEAP1 as (ND1 & HIN1 & HID1).
          assert (BK1 : 0 <= blk_addr k1 /\ blk_addr k1 + blk_size k1 <= ATOP).
          { destruct (HIN1 b) as (kk & Lkk & Ikk); [apply in_cons; exact (in_owned_in g1 b bs IN1) |].
            rewrite Lk1 in Lkk. injection Lkk as <-.
            destruct (L2 st1 (LB ++ LBL1) m2 k1 HR2) as (B0 & B1 & B2);
              [apply in_or_app; right; exact Ikk | clear - B0 B1 B2; lia]. }
          assert (BPOS : 0 < blk_addr k1).
          { destruct (HIN1 b) as (kk & Lkk & Ikk); [apply in_cons; exact (in_owned_in g1 b bs IN1) |].
            rewrite Lk1 in Lkk. injection Lkk as <-.
            exact (RPOS st1 (LB ++ LBL1) m2 k1 HR2 ltac:(apply in_or_app; right; exact Ikk)). }
          assert (HVS : q0 + gz_avail_in g = gz_size g) by lia.
          apply (GzPutcWalkU.putc_full _ p (gz_size g) (gz_avail_in g) (blk_addr k1 + q0) (blk_addr k1) m2).
          all: try exact P0; try exact PB; try exact MI2; try exact CS1; try exact CI1; try exact C48_1; try exact C136w.
          all: try (clear - HSW HW1 HW2 AVN AP Q0 QS HVS BK1 BPOS Sk1 LEN HATOP HLO SPR DGE GE0 ATOP0; lia).
          apply KE0. }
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
End PutcSlow.
