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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS GzRunFacts GzErrorRun StrError GzPutRunPf GzPutRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP GzOpenS GzWriteS ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzPutSUw GzOpenSU GzWriteSUc GzWriteDSU GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsP GzKeepSeqP GzWriteDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require G_lkeep2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require strlen_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzPutsWalkU G_put_jalU G_gzrep_fieldsU G_put_nrU G_put_postU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require G_put_call3U G_put_kitU G_put_fwU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_ps_lmodel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require G_write_callU G_write_call0U G_put_kit2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_fold2 G_fp_keep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
Local Notation wz z := (Z_to_bv 64 z).

Section PutPs.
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
  Hypothesis STRLEN : strlen_spec_r2.strlen_spec_r2_stmt.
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
  Hypothesis RCMONO : GzCallP.GZ_RCLIENT_MONO rclientS.
  Hypothesis RCSPLIT : GzCallP.GZ_RCLIENT_SPLIT rclientS.
  Hypothesis HPR : GzCallP.GZ_PRELRO_RPRES AddrUS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis HTLS : GzCallP.GZ_TLS_CLIENT AddrUS.d_fabsent sched_fp RATPS rclientS.
  Hypothesis TLSH : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis RD8 : forall (s0 : PState) (L0 : list block) (m0 : mem) (b0 : block) (x : Z),
    RHEAP s0 L0 m0 -> In b0 L0 -> blk_addr b0 <= x <= blk_addr b0 + blk_size b0 ->
    exists bs, bytes_at DUSImg.psegsUS m0 x bs
               /\ x + Z.of_nat (length bs) = blk_addr b0 + blk_size b0 + (- (blk_addr b0 + blk_size b0)) mod 8.
  Hypothesis BKEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis FDH : GzStateP.GZ_DEFREP_HEAP_FRAME DUSImg.psegsUS gz_defrep.
  Hypothesis FIH : GzStateP.GZ_INFREP_HEAP_FRAME DUSImg.psegsUS gz_infrep.

  Theorem gzputs_len : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                                 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p s : Z) (g : gzst)
      (str : list Z) (D TICKS lo B SP : Z),
    0 <= SP < 2^64 -> 48 + Z.max GZERROR_STACK_S GzWriteDSU.GZWRITE_DEPTH_U <= D ->
    GzOpenS.GZERROR_TICKS + GzWriteDS.GZWRITE_TICKS_D <= TICKS ->
    GzPut_m.gz_guard_w g = true ->
    bv_unsigned a0 = p -> 0 < p -> p mod 8 = 0 -> GzBoundS.gz_lowU g -> bv_unsigned a1 = s -> 0 < s ->
    GzWrite_m.zlen str < 2^31 ->
    gz_pos g + gz_skip g + gz_have g + GzWrite_m.zlen str <= GZ_OFF_MAX ->
    bytes_at DUSImg.psegsUS m s (zbytes (str ++ [0])) ->
    (exists b, In b LB /\ blk_addr b <= s /\ s + Z.of_nat (List.length str) + 1 <= blk_addr b + blk_size b) ->
    Forall (fun c => 0 < c < 256) str ->
    GzPutSUw.gz_arg_keptU sched_fp rclientS (bmapS (DState.d_blocks d) LBL) p g LB (wz SP) tp s
      (Z.of_nat (List.length str) + 1) ->
    s + Z.of_nat (List.length str) < 2 ^ 63 ->
    gzrep DUSImg.psegsUS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
    (gz_mode g = GZ_WRITE -> gz_have g = 0 /\ GzCallP.gz_whinv DUSImg.psegsUS m (bmapS (DState.d_blocks d) LBL) p g) ->
    @GzCallP.gz_call_pre rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d
      LB LBL ra (wz SP) tp fc lo B ->
    implM DUSImg.psegsUS (GzPutSUw.gzputs_zU g s str d) st
      (GzPutSUw.gzput_postU RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
         ra (wz SP) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrUS.f_gzputs) fc None m (seg_rom DUSImg.psegsUS)).
  Proof.
    intros until SP. intros SPR DGM TKG HG Ha0 P0 P8 LOW Ha1 S0 LR PBI HBA HBLK HSTR HAK HS63 Hrep Hheap Hw Hpre.
    assert (A0 : a0 = wz p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (A1 : a1 = wz s) by (rewrite <- Ha1; symmetry; apply Z_to_bv_bv_unsigned).
    subst a0 a1.
    set (len := GzWrite_m.zlen str) in *.
    assert (LEN0 : len = Z.of_nat (List.length str)) by reflexivity.
    assert (LNN : 0 <= len) by (clear - LEN0; lia).
    assert (DGE : 48 + GZERROR_STACK_S <= D) by lia.
    assert (DGW : 48 + GzWriteDSU.GZWRITE_DEPTH_U <= D) by lia.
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
    assert (U48 : bv_unsigned (wz (SP + -48)) = SP + -48) by (apply unsigned_lit; lia).
    assert (LOS : lo <= SP + -48) by (clear - HLO DGE GE0; lia).
    pose proof (G_put_nrU.gzrep_bounds _ _ _ _ _ _ Hrep) as (P0' & PB).
    set (L := bmapS (DState.d_blocks d) LBL) in *.
    pose proof Hrep as Hrep1.
    destruct Hrep1 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                       HBI & _ & _ & _ & _ & _ & _ & _ & _ & _ & HAP).
    destruct (G_gzrep_fieldsU.gzrep_wfields gz_defrep gz_infrep _ _ _ _ Hrep) as (CM & CS & CA & CK & CE & CI & CP & RG).
    unfold gz_ranges, gz_s32 in RG.
    assert (FPB : forall x, gzfp L p g x -> 0 <= x < ATOP)
      by (apply (G_put_fwU.fp_below RHEAP gz_defrep gz_infrep L2 st (LB ++ LBL) m L p g LBL HR
                   (incl_appr LB (incl_refl LBL)) Hrep Hheap)).
    assert (PAT : p + 248 <= ATOP) by (pose proof (FPB (p + 247) ltac:(left; lia)); lia).
    destruct (Hw HM) as (HH & HWI).
    pose proof (proj1 HWI) as HWOK.
    pose proof (G_put_kitU.errx_fp L p g HAP HBI) as XINC.
    destruct HAK as (HSK & HNF).
    unfold GzCallP.gz_str_kept in HSK. rewrite USP in HSK.
    set (NN := Z.of_nat (List.length str) + 1) in *.
    assert (ZLS : Z.of_nat (length (zbytes (str ++ [0]))) = NN).
    { unfold NN, zbytes. rewrite length_map, length_app. cbn [length]. lia. }
    assert (BOUT : forall x, s <= x < s + NN -> SP <= x \/ x < ATOP).
    { intros x Hx. destruct (HSK x Hx) as (RC & _).
      destruct (RCSPLIT _ _ _ RC) as [H1 | [H1 | (k & Ik & Rk)]]; [left; exact H1 | right; exact H1 |].
      right. destruct (L2 st (LB ++ LBL) m k HR (in_or_app LB LBL k (or_introl Ik))) as (B0 & B1 & B2). lia. }
    assert (NZ : ~ In (Z_to_bv 8 0) (zbytes str)).
    { unfold zbytes. intros Hin. apply in_map_iff in Hin. destruct Hin as (c & Ec & Ic).
      rewrite Forall_forall in HSTR. specialize (HSTR c Ic).
      apply (f_equal (@bv_unsigned 8)) in Ec. rewrite !Z_to_bv_unsigned in Ec. unfold bv_wrap in Ec.
      change (bv_modulus 8) with 256 in Ec. rewrite Z.mod_small in Ec by lia. rewrite Z.mod_0_l in Ec by lia. lia. }
    assert (SB : 0 <= s /\ s + NN <= 2^64)
      by (pose proof (bytes_at_bound _ _ _ _ HBA) as SB0; rewrite ZLS in SB0; exact SB0).
    assert (SR : 0 <= s < 2^64) by (unfold NN in SB; lia).
    assert (E5 : (0 <=? GzPutsWalkU.PS_5c) && (GzPutsWalkU.PS_5c <? 2^64) && (GzPutsWalkU.PS_5c mod 2 =? 0) = true)
      by (vm_compute; reflexivity).
    apply andb_prop in E5. destruct E5 as (E5 & E5c). apply andb_prop in E5. destruct E5 as (E5a & E5b).
    apply Z.leb_le in E5a. apply Z.ltb_lt in E5b. apply Z.eqb_eq in E5c.
    assert (E5r : 0 <= GzPutsWalkU.PS_5c < 2^64) by lia.
    unfold GzPutSUw.gzputs_zU. rewrite (G_ps_lmodel.ps_z_len g s str HG0 LR).
    eapply implM_evt; [| intros ms' Hms; exact Hms].
    apply (GzPutsWalkU.ps_pro _ SP lo); [exact HMI | exact HSTK | lia |].
    intros m1 j MU1 WM1 MI1 ST1 FR1.
    assert (TR1 : forall A cs, p <= A -> A + Z.of_nat (cells_size cs) <= p + 248 -> rw_cells DUSImg.psegsUS m A cs ->
                    rw_cells DUSImg.psegsUS m1 A cs).
    { intros A cs HA1 HA2 RC. eapply Frame.rw_cells_transport; [exact RC | exact MU1 | exact WM1 |].
      cbn [Frame.disjoint_from]. split; [lia | exact I]. }
    match goal with |- evt _ ?P _ =>
      assert (K40 : forall (x12 x13 : word),
        evt DUSImg.psegsUS P
          (MS (mkR ra (wz (SP + -48)) gp tp t0 t1 t2 s0 s1 (wz p) (wz s) x12 x13 a4 a5 a6 a7 s2 (wz (-1)) s4 s5 s6 s7 s8 s9
                   s10 s11 t3 t4 t5 t6)
              F (wz GzPutsWalkU.PS_48) fc None m1 (seg_rom DUSImg.psegsUS)))
    end.
    { intros x12 x13.
      apply GzPutsWalkU.ps_pre. apply G_put_jalU.ps_jal58. apply evt_done. cbv beta.
      assert (KEEP1 : forall x, gzfp L p g x -> m1 (wa x) = m (wa x))
        by (apply (G_put_fwU.fp_kept m m1 L p g lo (SP + -48) SP MU1 HATOP ltac:(lia) ltac:(lia) ltac:(lia) FPB)).
      assert (CP0 : @GzCallP.gz_call_pre rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                      GZERROR_STACK_S GzOpenS.GZERROR_TICKS m1 st d LB LBL (wz GzPutsWalkU.PS_5c) (wz (SP + -48)) tp fc
                      lo B).
      { eapply (GzDpostSeqP.gz_call_pre_push DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep sched_fp rauxv_okS
                  RATPS prelro0S L1 L4 L5 L6 PRF TLSB D TICKS GZERROR_STACK_S GzOpenS.GZERROR_TICKS m m1 st d LB LBL ra
                  (wz GzPutsWalkU.PS_5c) (wz SP) tp fc (SP + -48) lo B Hpre0).
        all: rewrite ?USP.
        all: try exact GE0; try exact TKE; try exact MU1; try exact WM1; try exact MI1; try exact ST1.
        all: try (clear - HLO DGE GE0 SPR; lia).
        all: rewrite unsigned_lit by exact E5r; exact E5c. }
      assert (REP1 : gzrep DUSImg.psegsUS gz_defrep gz_infrep m1 L p g)
        by exact (G_put_fwU.rep_agree gz_defrep gz_infrep FDH FIH m m1 L L p g Hrep WM1 (fun _ _ => eq_refl) KEEP1).
      assert (BUF1 : bytes_at DUSImg.psegsUS m1 s (zbytes (str ++ [0]))).
      { apply (G_put_kit2U.bytes_at_magree m m1 s _ HBA). intros a Ha Pa. rewrite ZLS in Pa.
        apply (magree_of_munch DUSImg.psegsUS _ _ _ MU1 WM1 a Ha). cbn [Frame.outside].
        split; [destruct (BOUT a Pa); lia | exact I]. }
      eapply (G_put_call3U.call_err_dD RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS
                bmapS gz_defrep gz_infrep GZERROR_STACK_S HERRD (Z * gzst) (G_ps_lmodel.ps_lcont s str) 8 8
                (gz_blks (gz_error_m g Z_OK None None)) (fun _ _ => True)).
      - lia.
      - split; [exact P0 | exact P8].
      - reflexivity.
      - unfold gz_s32, Z_OK. lia.
      - reflexivity.
      - exact (proj1 (proj2 HWOK)).
      - exact (proj2 (proj2 (proj2 HWOK))).
      - intros sx Hs. discriminate Hs.
      - exact REP1.
      - exact Hheap.
      - exact CP0.
      - intros alloc. destruct (Z.eq_dec len 0) as [LZ | LN].
        + apply G_ps_lmodel.ps_lcont_runL0. destruct str; [reflexivity | clear - LZ LEN0; cbn in LEN0; lia].
        + apply (G_ps_lmodel.ps_lcont_runL HWRUN HLFR).
          * apply GzErrorRun.gz_error_m_wokw. exact HWOK.
          * fold len. lia.
          * unfold GzWrite_m.byte_list. rewrite Forall_forall in HSTR |- *. intros c Ic. specialize (HSTR c Ic). lia.
      - intros alloc. apply (G_ps_lmodel.ps_lcont_lfr HLFR).
      -
        intros alloc d1 st1 ms1 F1 fc1 _ HP AN SC CF.
        rename F into F0, fc into fc0. rename F1 into F, fc1 into fc. cbv beta.
        set (g1 := gz_error_m g Z_OK None alloc) in *.
        destruct HP as (HPE & KEEPC).
        destruct HPE as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2
                         & LBL1 & EMS & HCP & HBK1 & HLK1 & HREP1 & HHEAP1).
        subst ms1.
        unfold G_ps_lmodel.ps_lcont. fold len.
        eapply implM_evt; [| intros ms' Hms; exact Hms].
        rewrite (MState.ret_pc_even GzPutsWalkU.PS_5c E5r E5c).
        pose proof HCP as HCP0.
        destruct HCP as ((MI2 & STK2 & _ & HR2 & _ & RP2 & _ & _ & _ & LK1C) & _).
        rewrite U48 in STK2.
        set (LM1 := bmapS (DState.d_blocks d1) LBL1) in *.
        assert (HWOK1 : GzWriteRun.gz_wokw g1) by (apply GzErrorRun.gz_error_m_wokw; exact HWOK).
        assert (LOW1 : GzBoundS.gz_lowU g1) by (unfold g1, gz_error_m, GzBoundS.gz_lowU in *; cbn; exact LOW).
        assert (FR2 : rw_cells DUSImg.psegsUS m2 (SP + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
        { apply (G_put_kitU.frame_keep rpresS sched_fp rclientS L6 RCLI RCAB (LB ++ LBL)
                   (bv_unsigned (wz (SP + -48))) _ tp m1 m2 (SP + -48) _ SP D lo RP2 FR1).
          all: try (rewrite U48; clear - HLO DGE GE0 SPR; lia).
          all: try (cbn [cells_size csize]; clear - HLO DGE GE0 SPR; lia).
          all: try (clear - HLO HATOP DGE GE0 SPR; lia).
          all: try exact HSYS; try exact HEW.
          all: intros a Xa; pose proof (FPB a (XINC a Xa)); lia. }
        assert (BUF2 : bytes_at DUSImg.psegsUS m2 s (zbytes (str ++ [0]))).
        { apply (G_put_kit2U.bytes_at_magree m1 m2 s _ BUF1). intros a Ha Pa. rewrite ZLS in Pa.
          destruct (HSK a Pa) as (RC & NXS).
          apply (RCLI (LB ++ LBL) (bv_unsigned (wz (SP + -48))) _ m1 m2 a RP2 Ha).
          - apply (RCMONO LB (LB ++ LBL) SP _ a RC); [rewrite U48; lia |].
            intros (k & Ik & Rk). exists k. split; [apply in_or_app; left; exact Ik | exact Rk].
          - intros [X1 | X2]; [exact (HNF a Pa (XINC a X1)) | exact (NXS X2)]. }
        set (P48 := fun a => p + 48 <= a < p + 56 \/ p + 136 <= a < p + 144).
        assert (KP1 : magree DUSImg.psegsUS P48 m m1).
        { intros a Ha Pa. apply (magree_of_munch DUSImg.psegsUS _ _ _ MU1 WM1 a Ha). cbn [Frame.outside].
          unfold P48 in Pa. split; [lia | exact I]. }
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
        assert (X2X : forall a, gzfp LM1 p g1 a -> gzfp L p g a).
        { intros a Fa.
          destruct Hdpre0 as (_ & R0 & _).
          destruct HCP0 as ((_ & _ & _ & _ & R1' & _) & _).
          exact (G_fp_keep.gzfp_keep_err0 RHEAP lbl_relS bmapS LOOKUP NODUP d d1 LB LBL LBL1 st1 m2 p g alloc a R0 R1'
                   HR2 Hheap HHEAP1 HLK1 KEEPC Fa). }
        assert (FPB1 : forall y, gzfp LM1 p g1 y -> 0 <= y < ATOP)
          by (apply (G_put_fwU.fp_below RHEAP gz_defrep gz_infrep L2 st1 (LB ++ LBL1) m2 LM1 p g1 LBL1 HR2
                       (incl_appr LB (incl_refl LBL1)) HREP1 HHEAP1)).
        destruct HBLK as (bk & Ibk & Bk1 & Bk2).
        assert (Ibk1 : In bk (LB ++ LBL1)) by (apply in_or_app; left; exact Ibk).
        destruct (RD8 st1 (LB ++ LBL1) m2 bk (s + Z.of_nat (List.length str) + 1) HR2 Ibk1
                    ltac:(clear - Bk1 Bk2; lia)) as (slack & BYK & LSK).
        assert (HPAD2 : (- (s + Z.of_nat (List.length str) + 1)) mod 8 <= Z.of_nat (List.length slack)).
        { clear - LSK Bk2. Z.div_mod_to_equations. lia. }
        assert (BUF2S : bytes_at DUSImg.psegsUS m2 s (zbytes (str ++ [0]) ++ slack)).
        { apply bytes_at_app. split; [exact BUF2 |]. rewrite ZLS.
          replace (s + NN) with (s + Z.of_nat (List.length str) + 1) by (unfold NN; ring). exact BYK. }
        assert (ZBE : zbytes (str ++ [0]) ++ slack = zbytes str ++ Z_to_bv 8 0 :: slack)
          by (unfold zbytes; rewrite map_app; cbn; rewrite <- app_assoc; reflexivity).
        apply GzPutsWalkU.ps_slen. apply G_put_jalU.ps_jal64.
        eapply evt_cut.
        { eapply STRLEN with (str := zbytes str) (slack := slack);
            [rewrite unsigned_lit by lia; rewrite <- ZBE; exact BUF2S | exact NZ | | exact MI2].
          rewrite unsigned_lit by lia. unfold zbytes. rewrite length_map. exact HPAD2. }
        cbv beta. intros msS PO. unfold strlen_spec_r2.strlen_post_r2 in PO.
        destruct PO as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & m3 & -> & MU3 & WM3 & MI3 & BY3).
        assert (EPr : 0 <= GzPutsWalkU.PS_68 < 2^64) by (vm_compute; split; congruence).
        rewrite (MState.ret_pc_even GzPutsWalkU.PS_68 EPr ltac:(vm_compute; reflexivity)).
        replace (Z.of_nat (length (zbytes str))) with len by (unfold zbytes; rewrite length_map; exact LEN0).
        assert (EQ3 : forall x : word, m3 x = m2 x) by (intros x; apply MU3; cbn [Frame.outside]; exact I).
        assert (FR3 : rw_cells DUSImg.psegsUS m3 (SP + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
        { eapply Frame.rw_cells_transport; [exact FR2 | exact MU3 | exact WM3 | cbn [Frame.disjoint_from]; exact I]. }
        assert (STK3 : stk DUSImg.psegsUS m3 lo (SP + -48)).
        { apply (Frame.stk_transport_disjoint DUSImg.psegsUS [] m2 m3 lo (SP + -48)); [exact STK2 | exact MU3 | exact WM3 |].
          cbn [Frame.disjoint_from]. exact I. }
        assert (REP3 : gzrep DUSImg.psegsUS gz_defrep gz_infrep m3 LM1 p g1)
          by exact (G_put_fwU.rep_agree gz_defrep gz_infrep FDH FIH m2 m3 LM1 LM1 p g1 HREP1 WM3 (fun _ _ => eq_refl)
                      (fun y _ => EQ3 (wa y))).
        assert (KP3 : magree DUSImg.psegsUS P48 m2 m3).
        { intros a Ha Pa. apply (magree_of_munch DUSImg.psegsUS _ _ _ MU3 WM3 a Ha). cbn [Frame.outside]. exact I. }
        assert (HWI3 : GzCallP.gz_whinv DUSImg.psegsUS m3 LM1 p g1)
          by exact (G_put_postU.whinv_keep gz_defrep gz_infrep m2 m3 LM1 LM1 p g1 g1 HWI1 HREP1 REP3 eq_refl eq_refl
                      eq_refl HWOK1 KP3).
        assert (EF7 : bv_unsigned (wz GzPutsWalkU.PS_84) mod 2 = 0) by (vm_compute; reflexivity).
        assert (RAE : bv_unsigned ra mod 2 = 0) by (destruct Hpre0 as (_ & (_ & _ & RA & _)); exact RA).
        assert (WS0 : 0 <= GzWriteDSU.GZWRITE_DEPTH_U) by (vm_compute; discriminate).
        assert (XB : forall a, gzfp L p g a -> GzCallP.gz_in_blks (LB ++ LBL) a)
          by (intros a; exact (G_put_kit2U.gzfp_in_blks L p g LB LBL a HBI Hheap)).
        assert (XT : forall i, 0 <= i < 8 -> ~ gzfp L p g (bv_unsigned tp - 48 + i)).
        { rewrite HTP. eapply GzDpostSeqP.gz_tls_off_X; [exact TLSH | exact HR | exact XB]. }
        assert (STF3 : stk DUSImg.psegsUS m3 (SP + -48) SP).
        { pose proof (Frame.stk_of_rw_cells _ _ _ _ FR3) as SF. cbn [cells_size csize] in SF.
          match type of SF with stk _ _ _ ?h => replace h with SP in SF by (cbn; lia) end. exact SF. }
        assert (F2 : @GzCallP.gz_call_post DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                       (wz SP) tp LB LBL (gzfp L p g) lo m st1 d1 m3 LBL1 fc B
                     /\ @GzCallP.gz_call_pre rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS
                          prelro0S (48 + GzWriteDSU.GZWRITE_DEPTH_U) GzWriteDS.GZWRITE_TICKS_D m3 st1 d1 LB LBL1 ra (wz SP)
                          tp fc lo B).
        { eapply (G_fold2.fold2_mid DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                    RATPS prelro0S rclientS HST L2 RPX AHS L5 L6 HAX TRANS WEAK HPR RCLI HTLS D TICKS _ _ m st d LB LBL ra
                    ra (wz SP) (wz (SP + -48)) tp fc0 lo B m1 m2 m3 (gzfp L p g) (GzOpenS.gz_error_x L p g) st1 d1 LBL1
                    fc).
          - exact Hpre0.
          - rewrite USP, U48. clear - DGE GE0; lia.
          - intros x Hx _. apply MU1. cbn [Frame.outside]. rewrite USP, U48 in Hx. split; [exact Hx | exact I].
          - exact WM1.
          - exact HCP0.
          - intros x _ _. exact (EQ3 x).
          - exact WM3.
          - exact MI3.
          - rewrite USP, U48. exact STF3.
          - exact XINC.
          - exact XB.
          - exact XT.
          - clear - DGW; lia.
          - exact RAE.
          - exact SC.
          - exact CF.
          - clear - AN; lia.
          - destruct Hpre0 as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & HALT & _)).
            clear - HALT AN TKG; unfold GzOpenS.GZERROR_TICKS in *. lia. }
        destruct F2 as (CPm & CPn).
        assert (CPw : @GzCallP.gz_call_pre rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS
                        prelro0S GzWriteDSU.GZWRITE_DEPTH_U GzWriteDS.GZWRITE_TICKS_D m3 st1 d1 LB LBL1
                        (wz GzPutsWalkU.PS_84) (wz (SP + -48)) tp fc lo B).
        { eapply (GzDpostSeqP.gz_call_pre_push DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep sched_fp rauxv_okS
                    RATPS prelro0S L1 L4 L5 L6 PRF TLSB (48 + GzWriteDSU.GZWRITE_DEPTH_U) GzWriteDS.GZWRITE_TICKS_D
                    GzWriteDSU.GZWRITE_DEPTH_U GzWriteDS.GZWRITE_TICKS_D m3 m3 st1 d1 LB LBL1 ra (wz GzPutsWalkU.PS_84)
                    (wz SP) tp fc (SP + -48) lo B CPn).
          all: rewrite ?USP.
          all: try exact WS0; try exact EF7; try exact MI3; try exact STK3.
          all: try (clear - HLO DGE DGW GE0 WS0 SPR; lia).
          - apply munch_refl.
          - apply Frame.wmono_refl. }
        rewrite <- ZBE in BY3. rewrite unsigned_lit in BY3 by lia.
        assert (BYS : bytes_at DUSImg.psegsUS m3 s (zbytes str)).
        { unfold zbytes in BY3. rewrite map_app, <- app_assoc in BY3. apply bytes_at_app in BY3. exact (proj1 BY3). }
        assert (KEPTW : GzCallP.gz_str_kept AddrUS.d_fabsent sched_fp rclientS LB (wz (SP + -48)) tp s len).
        { intros x Hx. assert (HxN : s <= x < s + NN) by (clear - Hx LEN0; unfold NN; lia).
          destruct (HSK x HxN) as (RC & NX). split; [| exact NX]. rewrite U48.
          apply (RCMONO LB LB SP (SP + -48) x RC); [lia | intros H; exact H]. }
        apply (GzPutsWalkU.ps_lenS _ p s len m3); [clear - LNN LR; lia |].
        apply G_put_jalU.ps_jal80. apply evt_done. cbv beta.
        assert (RUNC : GzRunFacts.gz_runL 8 8 ZHooksD.G0 (G_ps_lmodel.ps_lcont s str g1) (gz_blks g1) (fun _ _ => True)).
        { destruct (Z.eq_dec len 0) as [LZ0 | LN0].
          - apply G_ps_lmodel.ps_lcont_runL0. destruct str; [reflexivity | clear - LZ0 LEN0; cbn in LEN0; lia].
          - apply (G_ps_lmodel.ps_lcont_runL HWRUN HLFR); [exact HWOK1 | fold len; clear - LNN LN0 LR; lia |].
            unfold GzWrite_m.byte_list. rewrite Forall_forall in HSTR |- *. intros c Ic. specialize (HSTR c Ic). lia. }
        pose proof CPn as CPn'.
        destruct CPn' as ((_ & R1n & _ & _ & _ & (HSC1 & _) & _) & (_ & _ & _ & _ & _ & _ & _ & _ & HAL01 & HALT1 & _ & HIDS1)).
        assert (SW1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))) by exact (sys_cells_wf _ _ _ _ HSC1).
        assert (INCO : incl (gz_blks g1) (map fst (DState.d_blocks d1))).
        { intros b Ib. destruct (proj1 (proj2 HHEAP1) b Ib) as (k & Lk & _).
          exact (GzKeepSeqP.lookup_some_in_k _ b _ (LOOKUP _ _ b k R1n Lk)). }
        apply (G_lkeep2U.lkeep_wrap _ _ 8 8 (gz_blks g1) (fun _ _ => True) d1 st1 _ _ RUNC SW1 (proj1 HHEAP1) INCO
                 (proj2 HIDS1) (proj1 HIDS1) HAL01 ltac:(clear - HALT1; change GzWriteDS.GZWRITE_TICKS_D with 24 in HALT1; lia)).
        unfold G_ps_lmodel.ps_lcont. fold len.
        destruct (Z.eq_dec len 0) as [LZ | LN].
        +
          assert (SN : str = []) by (clear - LZ LEN0; destruct str; [reflexivity | cbn in LEN0; lia]).
          rewrite LZ.
          eapply (G_write_call0U.call_write_d0 RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                    bmapS gz_defrep gz_infrep HWR (Z * gzst)
                    (fun rg (_ : GH) => let '(put, g2) := rg in
                       ZIface.sret (if negb (0 =? 0) && (put =? 0) then -1 else put, g2)) 0 0 [] (fun _ _ => True)).
          * clear - P0 PB; lia.
          * exact (conj P0 P8).
          * exact SR.
          * exact SN.
          * split; [exact HM |]. split; [exact REP3 |]. split; [exact HH |]. split; [exact HWI3 | exact HHEAP1].
          * change (gz_pos g + gz_skip g + gz_have g + 0 <= GZ_OFF_MAX). clear - PBI LZ; lia.
          * exact CPw.
          * apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
          * apply GzRunFacts.gz_lfr_ret.
          * intros d3 st3 ms3 HPW AN3 SC3 CF3.
            destruct HPW as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5''
                             & t6'' & F'' & fc'' & m4 & LBL3 & EMS3 & HCP3 & HBK3 & HLK3 & HWH3).
            subst ms3.
            apply G_put_nrU.put_nr_implM with (r := (0, g1)); [reflexivity |].
            assert (EFr : 0 <= GzPutsWalkU.PS_84 < 2^64) by (vm_compute; split; congruence).
            rewrite (MState.ret_pc_even GzPutsWalkU.PS_84 EFr ltac:(vm_compute; reflexivity)).
            pose proof HCP3 as HCP3'.
            destruct HCP3' as ((MI4 & STK4 & _ & HR4 & _ & RP4 & _ & _ & _ & _) & _).
            rewrite U48 in STK4.
            assert (FR4 : rw_cells DUSImg.psegsUS m4 (SP + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
            { apply (G_put_kitU.frame_keep rpresS sched_fp rclientS L6 RCLI RCAB (LB ++ LBL1)
                       (bv_unsigned (wz (SP + -48))) _ tp m3 m4 (SP + -48) _ SP D lo RP4 FR3).
              all: try (rewrite U48; clear - HLO DGE GE0 SPR; lia).
              all: try (cbn [cells_size csize]; clear - HLO DGE GE0 SPR; lia).
              all: try (clear - HLO HATOP DGE GE0 SPR; lia).
              all: try exact HSYS; try exact HEW.
              all: intros a Xa; pose proof (FPB1 a Xa); lia. }
            assert (STF4 : stk DUSImg.psegsUS m4 (SP + -48) SP).
            { pose proof (Frame.stk_of_rw_cells _ _ _ _ FR4) as SF. cbn [cells_size csize] in SF.
              match type of SF with stk _ _ _ ?h => replace h with SP in SF by (cbn; lia) end. exact SF. }
            assert (CPF : @GzCallP.gz_call_post DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                            rauxv_okS (wz SP) tp LB LBL (gzfp L p g) lo m st3 d3 m4 LBL3 fc'' B).
            { eapply (G_fold2.fold2_end DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                        RATPS prelro0S HST L2 RPX AHS L5 L6 HAX TRANS WEAK LIST (48 + GzWriteDSU.GZWRITE_DEPTH_U)
                        GzWriteDS.GZWRITE_TICKS_D m m3 st1 d1 LB LBL LBL1 ra (wz SP) (wz (SP + -48)) tp fc lo B
                        (gzfp L p g) (gzfp LM1 p g1) m4 m4 st3 d3 LBL3 fc'' CPm CPn).
              - rewrite USP, U48. lia.
              - exact HCP3.
              - intros x _ _. reflexivity.
              - apply Frame.wmono_refl.
              - exact MI4.
              - rewrite USP, U48. exact STF4.
              - exact X2X. }
            destruct HWH3 as (HM3 & REP4 & HH3 & HWI4 & HHEAP4).
            apply (GzPutsWalkU.ps_wretL0 _ 0 m4); [clear - LR; lia |].
            apply (GzPutsWalkU.ps_epi _ SP lo 0 j ra s0 s1 s2 s3 m4); [clear - LR; lia | exact MI4 | exact STK4 | exact LOS | exact FR4 |].
            intros ST5. apply evt_done. cbv beta. intros OK13. unfold GzPutSUw.gzput_postU. cbv beta iota.
            do 14 eexists. exists F'', fc'', m4, LBL3.
            split; [reflexivity |].
            split; [exact CPF |]. split; [exact (G_lkeep2U.lkeep_comp RHEAP lbl_relS bmapS BKEEP NODUP d d1 d3 LBL LBL1 LBL3 LB st1 m2
                                    (proj1 LK0) R1n HR2 HLK1 HLK3 OK13 (proj2 LK0) ltac:(clear - AN; lia)) |].
            split; [exact REP4 |].
            split; [exact HHEAP4 |].
            split; [intros _; split; [exact HH3 | exact HWI4] |].
            intros HRd. exfalso. rewrite HM3 in HRd. unfold GZ_WRITE, GZ_READ in HRd. discriminate HRd.
        +
          eapply (G_write_callU.call_write_d RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                    bmapS gz_defrep gz_infrep HWR HWRUN HLFR (Z * gzst)
                    (fun rg (_ : GH) => let '(put, g2) := rg in
                       ZIface.sret (if negb (len =? 0) && (put =? 0) then -1 else put, g2)) 0 0 [] (fun _ _ => True)).
          * clear - P0 PB; lia.
          * exact (conj P0 P8).
          * exact SR.
          * clear - LNN LN LR; lia.
          * exact S0.
          * clear - HS63 LEN0; lia.
          * split; [exact HM |]. split; [exact REP3 |]. split; [exact HH |]. split; [exact HWI3 | exact HHEAP1].
          * exact LOW1.
          * change (gz_pos g + gz_skip g + gz_have g + len <= GZ_OFF_MAX). exact PBI.
          * exact HWOK1.
          * exact BYS.
          * clear - LEN0; lia.
          * unfold GzWrite_m.byte_list. rewrite Forall_forall in HSTR |- *. intros c Ic. specialize (HSTR c Ic). lia.
          * exact KEPTW.
          * intros x Hx Fx. assert (HxN : s <= x < s + NN) by (clear - Hx LEN0; unfold NN; lia). exact (HNF x HxN (X2X x Fx)).
          * exact CPw.
          * intros [put g3] _. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
          * intros [put g3]. apply GzRunFacts.gz_lfr_ret.
          * intros [put g3] d3 st3 ms3 WREL RR WPB HPW AN3 SC3 CF3. cbn [fst] in RR.
            destruct HPW as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5''
                             & t6'' & F'' & fc'' & m4 & LBL3 & EMS3 & HCP3 & HBK3 & HLK3 & HWH3).
            subst ms3.
            apply G_put_nrU.put_nr_implM with (r := (if negb (len =? 0) && (put =? 0) then -1 else put, g3));
              [reflexivity |].
            assert (EFr : 0 <= GzPutsWalkU.PS_84 < 2^64) by (vm_compute; split; congruence).
            rewrite (MState.ret_pc_even GzPutsWalkU.PS_84 EFr ltac:(vm_compute; reflexivity)).
            pose proof HCP3 as HCP3'.
            destruct HCP3' as ((MI4 & STK4 & _ & HR4 & _ & RP4 & _ & _ & _ & _) & _).
            rewrite U48 in STK4.
            assert (FR4 : rw_cells DUSImg.psegsUS m4 (SP + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
            { apply (G_put_kitU.frame_keep rpresS sched_fp rclientS L6 RCLI RCAB (LB ++ LBL1)
                       (bv_unsigned (wz (SP + -48))) _ tp m3 m4 (SP + -48) _ SP D lo RP4 FR3).
              all: try (rewrite U48; clear - HLO DGE GE0 SPR; lia).
              all: try (cbn [cells_size csize]; clear - HLO DGE GE0 SPR; lia).
              all: try (clear - HLO HATOP DGE GE0 SPR; lia).
              all: try exact HSYS; try exact HEW.
              all: intros a Xa; pose proof (FPB1 a Xa); lia. }
            assert (STF4 : stk DUSImg.psegsUS m4 (SP + -48) SP).
            { pose proof (Frame.stk_of_rw_cells _ _ _ _ FR4) as SF. cbn [cells_size csize] in SF.
              match type of SF with stk _ _ _ ?h => replace h with SP in SF by (cbn; lia) end. exact SF. }
            assert (CPF : @GzCallP.gz_call_post DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                            rauxv_okS (wz SP) tp LB LBL (gzfp L p g) lo m st3 d3 m4 LBL3 fc'' B).
            { eapply (G_fold2.fold2_end DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                        RATPS prelro0S HST L2 RPX AHS L5 L6 HAX TRANS WEAK LIST (48 + GzWriteDSU.GZWRITE_DEPTH_U)
                        GzWriteDS.GZWRITE_TICKS_D m m3 st1 d1 LB LBL LBL1 ra (wz SP) (wz (SP + -48)) tp fc lo B
                        (gzfp L p g) (gzfp LM1 p g1) m4 m4 st3 d3 LBL3 fc'' CPm CPn).
              - rewrite USP, U48. lia.
              - exact HCP3.
              - intros x _ _. reflexivity.
              - apply Frame.wmono_refl.
              - exact MI4.
              - rewrite USP, U48. exact STF4.
              - exact X2X. }
            destruct HWH3 as (HM3 & REP4 & HH3 & HWI4 & HHEAP4).
            assert (LNB : (len =? 0) = false) by (apply Z.eqb_neq; exact LN).
            rewrite LNB. cbn [negb andb].
            destruct (Z.eq_dec put 0) as [PZ | PNZ].
            -- subst put. cbn [Z.eqb].
               apply (GzPutsWalkU.ps_wretE _ len m4); [clear - LNN LN LR; lia |].
               apply (GzPutsWalkU.ps_epi _ SP lo (-1) j ra s0 s1 s2 s3 m4); [clear - LR; lia | exact MI4 | exact STK4 | exact LOS
                                                                            | exact FR4 |].
               intros ST5. apply evt_done. cbv beta. intros OK13. unfold GzPutSUw.gzput_postU. cbv beta iota.
               do 14 eexists. exists F'', fc'', m4, LBL3.
               split; [reflexivity |].
               split; [exact CPF |]. split; [exact (G_lkeep2U.lkeep_comp RHEAP lbl_relS bmapS BKEEP NODUP d d1 d3 LBL LBL1 LBL3 LB st1 m2
                                    (proj1 LK0) R1n HR2 HLK1 HLK3 OK13 (proj2 LK0) ltac:(clear - AN; lia)) |].
               split; [exact REP4 |].
               split; [exact HHEAP4 |].
               split; [intros _; split; [exact HH3 | exact HWI4] |].
               intros HRd. exfalso. rewrite HM3 in HRd. unfold GZ_WRITE, GZ_READ in HRd. discriminate HRd.
            -- assert (PB0 : (put =? 0) = false) by (apply Z.eqb_neq; exact PNZ). rewrite PB0.
               apply (GzPutsWalkU.ps_wretPN _ len put m4); [clear - LNN LR; lia | clear - RR PNZ LR; lia |].
               apply (GzPutsWalkU.ps_epi _ SP lo put j ra s0 s1 s2 s3 m4); [clear - RR LR; lia | exact MI4 | exact STK4 | exact LOS
                                                                           | exact FR4 |].
               intros ST5. apply evt_done. cbv beta. intros OK13. unfold GzPutSUw.gzput_postU. cbv beta iota.
               do 14 eexists. exists F'', fc'', m4, LBL3.
               split; [reflexivity |].
               split; [exact CPF |]. split; [exact (G_lkeep2U.lkeep_comp RHEAP lbl_relS bmapS BKEEP NODUP d d1 d3 LBL LBL1 LBL3 LB st1 m2
                                    (proj1 LK0) R1n HR2 HLK1 HLK3 OK13 (proj2 LK0) ltac:(clear - AN; lia)) |].
               split; [exact REP4 |].
               split; [exact HHEAP4 |].
               split; [intros _; split; [exact HH3 | exact HWI4] |].
               intros HRd. exfalso. rewrite HM3 in HRd. unfold GZ_WRITE, GZ_READ in HRd. discriminate HRd. }
    rewrite HM in CM. unfold GZ_WRITE in CM.
    assert (CM1 : rw_cells DUSImg.psegsUS m1 (p + 24) [C4 (wz 31153)])
      by (apply TR1; [lia | cbn [cells_size csize]; lia | exact CM]).
    assert (CE1 : rw_cells DUSImg.psegsUS m1 (p + 120) [C4 (wz (gz_err g))])
      by (apply TR1; [lia | cbn [cells_size csize]; lia | exact CE]).
    destruct (Z.eq_dec (gz_err g) 0) as [E0 | EN].
    - rewrite E0 in CE1.
      apply (GzPutsWalkU.ps_pass0 _ p); [exact P0 | exact PB | exact P8 | exact CM1 | exact CE1 | apply K40].
    - apply orb_prop in HEA. destruct HEA as [HE0 | HA0].
      { apply Z.eqb_eq in HE0. unfold Z_OK in HE0. contradiction. }
      apply negb_true_iff, Z.eqb_neq in HA0.
      assert (CA1 : rw_cells DUSImg.psegsUS m1 (p + 76) [C4 (wz (gz_again g))])
        by (apply TR1; [lia | cbn [cells_size csize]; lia | exact CA]).
      apply (GzPutsWalkU.ps_pass1 _ p (gz_err g) (gz_again g)); try assumption; try lia. apply K40.
  Qed.
End PutPs.
