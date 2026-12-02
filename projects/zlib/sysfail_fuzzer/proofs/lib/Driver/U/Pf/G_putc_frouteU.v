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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS GzRunFacts GzErrorRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP GzOpenS ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzPutSUw GzOpenSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzPutcWalkU G_put_jalU G_gzrep_fieldsU G_put_nrU G_put_postU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require G_put_call3U G_put_kitU G_put_fwU G_in_appendU G_putc_auxU G_put_kit2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_putc_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.

Local Ltac dlia := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ].

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
Local Notation wz z := (Z_to_bv 64 z).


Section PutcFast.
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
  Hypothesis HAX : GzCallP.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis RBLK : GzCallP.GZ_RPRES_BLK DUSImg.psegsUS rpresS.
  Hypothesis RCLI : GzCallP.GZ_RPRES_CLIENT DUSImg.psegsUS rpresS rclientS.
  Hypothesis RCAB : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis DISJ : GzCallP.GZ_RHEAP_DISJ RHEAP.
  Hypothesis FDH : GzStateP.GZ_DEFREP_HEAP_FRAME DUSImg.psegsUS gz_defrep.
  Hypothesis FIH : GzStateP.GZ_INFREP_HEAP_FRAME DUSImg.psegsUS gz_infrep.
  Hypothesis RPOS : GzCallP.GZ_RHEAP_POS RHEAP.

  Theorem gzputc_fast : forall (ra gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                                  : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p c : Z) (g : gzst)
      (D TICKS lo B SP : Z),
    0 <= SP < 2^64 -> 32 + GZERROR_STACK_S <= D -> GzOpenS.GZERROR_TICKS <= TICKS ->
    GzPut_m.gz_guard_w g = true -> gz_skip g = 0 -> gz_size g <> 0 -> G_putc_model.putc_have g < gz_size g ->
    bv_unsigned a0 = p -> 0 < p -> p mod 8 = 0 -> -2^31 <= c < 2^31 ->
    gz_pos g + gz_skip g + gz_have g + 1 <= GZ_OFF_MAX ->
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
    intros until SP. intros SPR DGE TKG HG SK SZ ROOM Ha0 P0 P8 CR PBI Hrep Hheap Hw Hpre.
    assert (A0 : a0 = wz p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned). subst a0.
    pose proof HG as HG0.
    unfold GzPut_m.gz_guard_w in HG. apply andb_prop in HG. destruct HG as (HM & HEA). apply Z.eqb_eq in HM.
    assert (ATOP0 : 0 <= ATOP) by (pose proof (@ATOP_lo rc) as AT; lia).
    assert (USP : bv_unsigned (wz SP) = SP) by (apply unsigned_lit; lia).
    pose proof Hpre as Hpre0.
    destruct Hpre as (Hdpre & Hxpre).
    pose proof Hdpre as Hdpre0.
    destruct Hdpre as (HR & _ & _ & _ & _ & (_ & HSTK & HLO & HMI & HSYS & _) & (_ & HEW & _) & _ & HATOP & _).
    destruct Hxpre as (HTP & _).
    rewrite USP in HSTK, HLO, HSYS, HEW.
    assert (U32 : bv_unsigned (wz (SP + -32)) = SP + -32) by (apply unsigned_lit; lia).
    pose proof (G_put_nrU.gzrep_bounds _ _ _ _ _ _ Hrep) as (P0' & PB).
    destruct (G_gzrep_fieldsU.gzrep_wfields gz_defrep gz_infrep _ _ _ _ Hrep) as (CM & CS & CA & CK & CE & CI & CP & RG).
    unfold gz_ranges, gz_s32, gz_u32 in RG.
    assert (PSB : gz_posbound g) by (clear - RG; repeat match type of RG with _ /\ ?R => destruct RG as [_ RG] end; exact RG).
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
    assert (POSR : 0 <= gz_pos g < 2^63 - 1)
      by (destruct PSB as ((SKP0 & PH0) & PSM); unfold GZ_OFF_MAX in *; clear - SKP0 PH0 PSM HH PBI; lia).
    pose proof (G_put_kitU.errx_fp L p g HAP HBI) as XINC.
    pose proof HWOK as ((HWM & HW1 & HW2 & _ & _ & _ & _ & _ & _ & HWS) & _).
    destruct (HWS SZ) as (HSW & (b & bs & IN & LEN & BL) & NIA & _ & _).
    unfold GzWrite_m.zlen in LEN.
    destruct (G_put_kit2U.in_blk_rep gz_defrep gz_infrep m L p g b bs Hrep SZ IN) as (k0 & Lk0 & Sk0 & C48_0).
    assert (NIQ : exists q0, G_putc_model.putc_ni g = GpBuf q0 /\ 0 <= q0
                  /\ (gz_avail_in g <> 0 -> gz_next_in g = GpBuf q0)).
    { unfold G_putc_model.putc_ni. destruct (gz_avail_in g =? 0) eqn:A0.
      - exists 0. split; [reflexivity |]. split; [lia |]. intros H. apply Z.eqb_eq in A0. contradiction.
      - destruct NIA as [(AZ & _) | (q0 & NQ & Q0 & _ & _)]; [apply Z.eqb_neq in A0; contradiction |].
        exists q0. split; [exact NQ |]. split; [exact Q0 | intros _; exact NQ]. }
    destruct NIQ as (q0 & NQ0 & Q00 & NQA).
    assert (HV0 : G_putc_model.putc_have g = q0 + gz_avail_in g)
      by (unfold G_putc_model.putc_have; rewrite NQ0; reflexivity).
    assert (AV0 : 0 <= gz_avail_in g) by lia.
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
        all: try exact GE0; try exact TKG; try exact MU1; try exact WM1; try exact MI1; try exact ST1.
        all: try lia.
        all: rewrite unsigned_lit by exact E4r; exact E4c. }
      assert (REP1 : gzrep DUSImg.psegsUS gz_defrep gz_infrep m1 L p g)
        by exact (G_put_fwU.rep_agree gz_defrep gz_infrep FDH FIH m m1 L L p g Hrep WM1 (fun _ _ => eq_refl) KEEP1).
      eapply (G_put_call3U.call_err_dD RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS
                gz_defrep gz_infrep GZERROR_STACK_S HERRD (Z * gzst) (G_putc_model.putc_cont (bv_unsigned (wz SP) - 32 + 7) c)
                0 0 (gz_blks g) (fun _ _ => True)).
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
      - intros alloc. apply G_putc_model.putc_cont_runL; [exact SK | change (1 < gz_size g); lia | change (gz_u32 (gz_size g)); unfold gz_u32; lia | | exact ROOM].
        change (0 <= G_putc_model.putc_have g). lia.
      - intros alloc. apply G_putc_model.putc_cont_lfr; [exact SK | change (1 < gz_size g); lia | change (gz_u32 (gz_size g)); unfold gz_u32; lia | | exact ROOM].
        change (0 <= G_putc_model.putc_have g). lia.
      -
        intros alloc d1 st1 ms1 F1 fc1 _ HP AN SC CF.
        rename F into F0, fc into fc0. rename F1 into F, fc1 into fc. cbv beta.
        set (g1 := gz_error_m g Z_OK None alloc) in *.
        destruct HP as (HP & _).
        destruct HP as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & LBL1
                        & EMS & HCP & HBK1 & HLK1 & HREP1 & HHEAP1).
        subst ms1.
        apply G_put_nrU.put_nr_implM with (r := (c mod 256, G_putc_model.putc_g' g1 c)).
        { apply G_putc_model.putc_cont_eq; [exact SK | change (1 < gz_size g); lia | change (gz_u32 (gz_size g)); unfold gz_u32; lia | | exact ROOM].
          change (0 <= G_putc_model.putc_have g). lia. }
        rewrite (MState.ret_pc_even GzPutcWalkU.PUTC_54 E4r E4c).
        pose proof HCP as HCP0.
        destruct HCP as ((MI2 & STK2 & _ & HR2 & _ & RP2 & _ & _ & _ & _) & _).
        rewrite U32 in STK2.
        set (LM1 := bmapS (DState.d_blocks d1) LBL1) in *.
        assert (HWOK1 : GzWriteRun.gz_wokw g1) by (apply GzErrorRun.gz_error_m_wokw; exact HWOK).
        assert (IN1 : gz_in g1 = Some (b, bs)) by exact IN.
        pose proof HREP1 as HREP1'.
        destruct HREP1' as (pa1 & ma1 & ia1 & oa1 & nx1 & st01 & jk1 & hw1 & ef1 & rs1 & fn1 & ni1 & no1 & ao1 & pad11 & pad21
                            & zr11 & zr21 & HBI1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & HAP1).
        destruct (G_gzrep_fieldsU.gzrep_wfields gz_defrep gz_infrep _ _ _ _ HREP1)
          as (CM1 & CS1 & CA1 & CK1 & CE1 & CI1 & CP1 & RG1).
        clear RG RG1.
        destruct (G_put_kit2U.in_blk_rep gz_defrep gz_infrep m2 LM1 p g1 b bs HREP1 SZ IN1) as (k1 & Lk1 & Sk1 & C48_1).
        pose proof HHEAP1 as (ND1 & HIN1 & HID1).
        assert (FR2 : rw_cells DUSImg.psegsUS m2 (SP + -32) [CB 8 j; C8 s1; C8 s0; C8 ra]).
        { apply (G_put_kitU.frame_keep rpresS sched_fp rclientS L6 RCLI RCAB (LB ++ LBL)
                   (bv_unsigned (wz (SP + -32))) _ tp m1 m2 (SP + -32) _ SP D lo RP2 FR1).
          all: try (rewrite U32; lia).
          all: try (cbn [cells_size csize]; lia).
          all: try lia.
          all: try exact HSYS; try exact HEW.
          all: intros a Xa; pose proof (FPB a (XINC a Xa)); lia. }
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
        assert (C48m : rw_cells DUSImg.psegsUS m2 (p + 48) [c8 (blk_addr k0)]).
        { eapply rw_cells_magree; [exact KP | exact C48_0 |]. intros a Ha. cbn [cells_size csize c8] in Ha. unfold P48. lia. }
        pose proof (G_put_postU.c8_same m2 (p + 48) _ _ C48m C48_1) as EA.
        assert (BK0 : 0 <= blk_addr k0 /\ blk_addr k0 + blk_size k0 <= ATOP).
        { destruct (HIN1 b) as (kk & Lkk & Ikk); [apply in_cons; exact (in_owned_in g1 b bs IN1) |].
          destruct (L2 st (LB ++ LBL) m k0 HR) as (B0 & B1 & B2); [| lia].
          destruct Hheap as (_ & HIN & _). destruct (HIN b) as (kz & Lkz & Ikz); [apply in_cons; exact (in_owned_in g b bs IN) |].
          rewrite Lk0 in Lkz. injection Lkz as <-. apply in_or_app. right. exact Ikz. }
        assert (BK1 : 0 <= blk_addr k1 /\ blk_addr k1 + blk_size k1 <= ATOP).
        { destruct (HIN1 b) as (kk & Lkk & Ikk); [apply in_cons; exact (in_owned_in g1 b bs IN1) |].
          rewrite Lk1 in Lkk. injection Lkk as <-.
          destruct (L2 st1 (LB ++ LBL1) m2 k1 HR2) as (B0 & B1 & B2);
            [apply in_or_app; right; exact Ikk | clear - B0 B1 B2; lia]. }
        assert (BPOS : 0 < blk_addr k1).
        { destruct (HIN1 b) as (kk & Lkk & Ikk); [apply in_cons; exact (in_owned_in g1 b bs IN1) |].
          rewrite Lk1 in Lkk. injection Lkk as <-.
          exact (RPOS st1 (LB ++ LBL1) m2 k1 HR2 ltac:(apply in_or_app; right; exact Ikk)). }
        assert (IA : blk_addr k0 = blk_addr k1).
        { assert (E2 : bv_unsigned (wz (blk_addr k0)) = bv_unsigned (wz (blk_addr k1))) by (rewrite EA; reflexivity).
          rewrite !unsigned_lit in E2 by lia. exact E2. }
        destruct (proj2 HWI1 SZ) as (bw & sw & kw & INw & Lkw & C136w).
        rewrite IN1 in INw. injection INw as <- <-. rewrite Lk1 in Lkw. injection Lkw as <-.
        assert (SZR : 0 < gz_size g < 2^31) by lia.
        assert (LV : snd (gz_in_live g) = G_putc_model.putc_have g).
        { unfold gz_in_live, G_putc_model.putc_have, G_putc_model.putc_ni.
          destruct (gz_avail_in g =? 0) eqn:A0.
          - apply Z.eqb_eq in A0. rewrite A0. destruct (gz_next_in g); reflexivity.
          - rewrite (NQA (proj1 (Z.eqb_neq _ _) A0)). cbn. reflexivity. }
        destruct (G_putc_auxU.in_byte_cell gz_defrep gz_infrep m2 LM1 p g1 b bs k1 HREP1 SZ IN1 Lk1
                    ltac:(change (snd (gz_in_live g) < Z.of_nat (length bs)); rewrite LV; lia)) as (w0 & CW0).
        change (snd (gz_in_live g1)) with (snd (gz_in_live g)) in CW0. rewrite LV in CW0.
        assert (APK1 : blk_addr k1 + blk_size k1 <= p \/ p + 248 <= blk_addr k1)
          by exact (HAP1 b k1 (in_owned_in g1 b bs IN1) Lk1).
        assert (LND : Z.land (c mod 2^64) 255 = c mod 256).
        { change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2^8) with 256. apply G_put_kit2U.mod64_256. }
        rewrite <- (Z_to_bv_mod64 c).
        match goal with |- evt _ ?Q _ =>
          assert (KB : forall (mB : mem) (t hv : Z),
            Frame.munch [(p + 136, p + 144)] m2 mB -> Frame.wmono DUSImg.psegsUS m2 mB -> mem_inv DUSImg.psegsUS mB ->
            rw_cells DUSImg.psegsUS mB (p + 136) [c8 (gz_ptr_val (blk_addr k1) (G_putc_model.putc_ni g))] ->
            0 <= t < 2^64 -> hv = (t - blk_addr k1) mod 2^32 -> hv = G_putc_model.putc_have g ->
            evt DUSImg.psegsUS Q
              (MS (mkR (wz GzPutcWalkU.PUTC_54) (wz (SP + -32)) gp tp t0' t1' t2' (wz p) (wz (c mod 2^64)) (wz p)
                       (wz (c mod 2^64)) (wz (gz_size g)) (wz (blk_addr k1)) (wz t) (wz hv) a6' a7' s2 s3 s4 s5 s6 s7 s8
                       s9 s10 s11 t3' t4' t5' t6')
                  F (wz GzPutcWalkU.PUTC_c8) fc None mB (seg_rom DUSImg.psegsUS)))
        end.
        { intros mB t hv MUB WMB MIB C136B TR TH THV.
          set (q := blk_addr k1 + hv).
          assert (QR : blk_addr k1 <= q /\ q + 1 <= blk_addr k1 + Z.of_nat (length bs))
            by (unfold q; clear - THV HV0 ROOM HSW LEN Q00 AV0; lia).
          assert (CWB : rw_cells DUSImg.psegsUS mB q [C1 w0]).
          { unfold q. rewrite THV. eapply Frame.rw_cells_transport; [exact CW0 | exact MUB | exact WMB |].
            cbn [Frame.disjoint_from cells_size csize].
            split; [first [clear - QR Sk1 APK1 THV; unfold q in QR; lia | lia] | exact I]. }
          assert (CIB : rw_cells DUSImg.psegsUS mB (p + 144) [C4 (wz (gz_avail_in g))]).
          { eapply Frame.rw_cells_transport; [exact CI1 | exact MUB | exact WMB |].
            cbn [Frame.disjoint_from cells_size csize]. split; [lia | exact I]. }
          assert (CPB : rw_cells DUSImg.psegsUS mB (p + 16) [C8 (wz (gz_pos g mod 2^64))]).
          { rewrite (Z_to_bv_mod64 (gz_pos g)). eapply Frame.rw_cells_transport; [exact CP1 | exact MUB | exact WMB |].
            cbn [Frame.disjoint_from cells_size csize]. split; [lia | exact I]. }
          assert (PR : 0 <= gz_pos g mod 2^64 < 2^63 - 1) by (rewrite Z.mod_small by lia; lia).
          pose proof (Z.mod_pos_bound c (2^64) ltac:(lia)) as CRR.
          assert (FBF : (0 <= gz_avail_in g < 2^31 - 1 /\ 0 < blk_addr k1 < 2^64) /\ q = blk_addr k1 + hv
                        /\ q + 1 <= 2^64 /\ (q + 1 <= p \/ p + 248 <= q) /\ hv < gz_size g).
          { unfold q. clear - THV HV0 ROOM SZR Q00 AV0 BK1 BPOS QR APK1 Sk1 HATOP HLO SPR DGE GE0.
            unfold q in QR. repeat split; lia. }
          destruct FBF as ((F1 & F2) & F3 & F4 & F5 & F6).
          apply (GzPutcWalkU.putc_fastB _ p (gz_size g) (gz_avail_in g) t (blk_addr k1) (gz_pos g mod 2^64) (c mod 2^64)
                   hv q w0 mB).
          all: try exact P0; try exact PB; try exact SZR; try exact TR; try exact TH; try exact MIB; try exact CWB.
          all: try exact CIB; try exact CPB; try exact PR; try exact CRR.
          all: try exact F1; try exact F2; try exact F3; try exact F4; try exact F5; try exact F6.
          intros m3 cb ECB MU3 WM3 MI3 C1q C144' C16'.
          pose proof (G_putc_auxU.cb_val (c mod 2^64) cb CRR ECB) as CBV.
          assert (FR3 : rw_cells DUSImg.psegsUS m3 (SP + -32) [CB 8 j; C8 s1; C8 s0; C8 ra]).
          { eapply Frame.rw_cells_transport; [| exact MU3 | exact WM3 |].
            - eapply Frame.rw_cells_transport; [exact FR2 | exact MUB | exact WMB |].
              cbn [Frame.disjoint_from cells_size csize]. split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | lia] | exact I].
            - cbn [Frame.disjoint_from cells_size csize]. split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | unfold q; lia] |]. split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | lia] |]. split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | lia] | exact I]. }
          assert (STK3 : stk DUSImg.psegsUS m3 lo (SP + -32)).
          { apply (Frame.stk_transport_disjoint DUSImg.psegsUS [(q, q + 1); (p + 144, p + 148); (p + 16, p + 24)] mB m3 lo
                     (SP + -32)); [| exact MU3 | exact WM3 |].
            - apply (Frame.stk_transport_disjoint DUSImg.psegsUS [(p + 136, p + 144)] m2 mB lo (SP + -32));
                [exact STK2 | exact MUB | exact WMB |].
              cbn [Frame.disjoint_from]. split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | lia] | exact I].
            - cbn [Frame.disjoint_from]. split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | unfold q; lia] |]. split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | lia] |]. split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | lia] | exact I]. }
          pose proof (Frame.wmono_trans DUSImg.psegsUS m2 mB m3 WMB WM3) as WM23.
          assert (AG3 : forall x : word,
                    ~ (p + 16 <= bv_unsigned x < p + 24) -> ~ (p + 136 <= bv_unsigned x < p + 148) ->
                    ~ (q <= bv_unsigned x < q + 1) -> m3 x = m2 x).
          { intros x H1 H2 H3. rewrite (MU3 x); [| cbn [Frame.outside]; split; [exact H3 |]; split; [lia |]; split; [exact H1 | exact I]].
            apply MUB. cbn [Frame.outside]. split; [lia | exact I]. }
          assert (HDISJ : forall b' k', In b' (gz_owned g1) -> b' <> b -> LM1 b' = Some k' ->
                    blk_addr k' + blk_size k' <= blk_addr k1 \/ blk_addr k1 + Z.of_nat (length bs) <= blk_addr k').
          { intros b' k' Hb' Hne Hk'.
            destruct (HIN1 b) as (kk & Lkk & Ikk); [apply in_cons; exact (in_owned_in g1 b bs IN1) |].
            rewrite Lk1 in Lkk. injection Lkk as <-.
            destruct (HIN1 b') as (kk' & Lkk' & Ikk'); [apply in_cons; exact Hb' |].
            rewrite Hk' in Lkk'. injection Lkk' as <-.
            assert (ID : blk_id k1 <> blk_id k').
            { intros E. apply Hne. symmetry.
              exact (HID1 b b' k1 k' ltac:(apply in_cons; exact (in_owned_in g1 b bs IN1)) ltac:(apply in_cons; exact Hb')
                       Lk1 Hk' E). }
            destruct (DISJ st1 (LB ++ LBL1) m2 k1 k' HR2 ltac:(apply in_or_app; right; exact Ikk)
                        ltac:(apply in_or_app; right; exact Ikk') ID) as [D1 | D1]; clear - D1 Sk1; lia. }
          assert (NIB : gz_avail_in g1 <> 0 -> exists q1, gz_next_in g1 = GpBuf q1)
            by (intros HA; exists q0; exact (NQA HA)).
          assert (HBND : forall b' k', In b' (gz_blks g1) -> LM1 b' = Some k' ->
                    0 <= blk_addr k' /\ blk_addr k' + blk_size k' <= 2^64).
          { intros b' k' Hb' Hk'. destruct (HIN1 b' Hb') as (kk & Lkk & Ikk). rewrite Hk' in Lkk. injection Lkk as <-.
            destruct (L2 st1 (LB ++ LBL1) m2 k' HR2) as (B0 & B1 & B2);
              [apply in_or_app; right; exact Ikk | clear - B0 B1 B2 HATOP HLO SPR DGE GE0; lia]. }
          assert (REP3 : gzrep DUSImg.psegsUS gz_defrep gz_infrep m3 LM1 p (G_putc_model.putc_g' g1 c)).
          { apply (G_in_appendU.gzrep_in_append gz_defrep gz_infrep FDH FIH m2 m3 LM1 p g1 b bs k1 [c mod 256]
                     (G_putc_model.putc_ni g1) (G_putc_model.putc_have g1) HREP1 ND1 SZ IN1 Lk1 HDISJ NIB eq_refl eq_refl).
            - discriminate.
            - change (G_putc_model.putc_have g + 1 <= Z.of_nat (length bs)). clear - ROOM HSW LEN; lia.
            - change (gz_avail_in g + 1 < 2^32). clear - ROOM HV0 Q00 SZR; lia.
            - change (gz_pos g + gz_skip g + gz_have g + 1 <= GZ_OFF_MAX). exact PBI.
            - unfold GzWrite_m.byte_list. constructor; [apply Z.mod_pos_bound; lia | constructor].
            - exact HBND.
            - exact WM23.
            - intros a Ha H1 H2 H3. apply AG3.
              + rewrite wa_unsigned by exact Ha. exact H1.
              + rewrite wa_unsigned by exact Ha. exact H2.
              + rewrite wa_unsigned by exact Ha.
                change (G_putc_model.putc_have g1) with (G_putc_model.putc_have g) in H3. rewrite <- THV in H3.
                unfold q. change (GzWrite_m.zlen [c mod 256]) with 1 in H3. lia.
            - unfold c8. replace (wz (SysState.s64 (gz_pos g1 + GzWrite_m.zlen [c mod 256]))) with (wz (gz_pos g mod 2^64 + 1));
                [exact C16' |]. apply G_put_kit2U.wz_eqm. rewrite G_put_kit2U.s64_mod. change (GzWrite_m.zlen [c mod 256]) with 1.
                change (gz_pos g1) with (gz_pos g). rewrite Zplus_mod, Z.mod_mod, <- Zplus_mod by lia. reflexivity.
            - eapply Frame.rw_cells_transport; [exact C136B | exact MU3 | exact WM3 |].
              cbn [Frame.disjoint_from cells_size csize c8]. split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | unfold q; lia] |]. split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | lia] |]. split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | lia] | exact I].
            - change (GzWrite_m.zlen [c mod 256]) with 1. exact C144'.
            - change (G_putc_model.putc_have g1) with (G_putc_model.putc_have g). rewrite <- THV. fold q.
              apply (InitMem.rw_cells_recast DUSImg.psegsUS m3 q [C1 cb] _ C1q).
              + cbn. split; [reflexivity | exact I].
              + cbn [cells_bytes cbytes zbytes map app]. rewrite CBV. f_equal. apply G_put_kit2U.z8_eqm. rewrite Z.mod_mod by lia.
                symmetry. apply G_put_kit2U.mod64_256.
              + reflexivity. }
          apply (GzPutcWalkU.putc_epi _ SP lo j ra s0 s1 m3); [exact MI3 | exact STK3 | clear - HLO DGE GE0; lia | exact FR3 |].
          intros ST4. apply evt_done. unfold GzPutSUw.gzput_postU. cbv beta iota.
          rewrite LND.
          do 14 eexists. exists F, fc, m3, LBL1.
          split; [reflexivity |].
          split.
          { eapply (GzDpostSeqP.gz_call_post_seq_w DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                      rauxv_okS RATPS prelro0S HST L2 RPX AHS L5 L6 HAX TRANS WEAK D TICKS m st d LB LBL ra (wz SP)
                      (wz (SP + -32)) tp fc0 fc lo B m1 m2 m3).
            - exact Hpre0.
            - rewrite USP, U32. clear - DGE GE0; lia.
            - intros x Hx _. apply MU1. cbn [Frame.outside]. rewrite USP, U32 in Hx. split; [exact Hx | exact I].
            - exact WM1.
            - exact HCP0.
            - intros x Hx Hnx. rewrite USP, U32 in Hx.
              pose proof (bv_unsigned_in_range 64 x) as XR. unfold bv_modulus in XR. change (2 ^ Z.of_N 64) with (2^64) in XR.
              destruct HBI1 as (ks & Lks & Aks & Sks).
              destruct (HIN1 (gz_self g1)) as (kks & Lkks & Ikks); [unfold gz_blks; cbn; left; reflexivity |].
              rewrite Lks in Lkks. injection Lkks as <-.
              destruct (HIN1 b) as (kk & Lkk & Ikk); [apply in_cons; exact (in_owned_in g1 b bs IN1) |].
              rewrite Lk1 in Lkk. injection Lkk as <-.
              apply AG3.
              + intros H1. apply Hnx. split; [left; clear - H1; lia |]. exists ks.
                split; [apply in_or_app; right; exact Ikks | clear - H1 Aks Sks; lia].
              + intros H2. apply Hnx. split; [left; clear - H2; lia |]. exists ks.
                split; [apply in_or_app; right; exact Ikks | clear - H2 Aks Sks; lia].
              + intros H3. apply Hnx. unfold q in H3, QR. split.
                * right. exists b, k0. split; [apply in_cons; exact (in_owned_in g b bs IN) |].
                  split; [eapply GzStateP.owned_not_self; [exact HAP | exact HBI | exact (in_owned_in g b bs IN)] |].
                  split; [exact Lk0 | clear - H3 IA Sk0 QR; lia].
                * exists k1. split; [apply in_or_app; right; exact Ikk | clear - H3 QR Sk1; lia].
            - exact WM23.
            - exact MI3.
            - rewrite USP, U32.
              exact (proj2 (Frame.stk_split DUSImg.psegsUS m3 lo (SP + -32) SP ST4 ltac:(clear - HLO DGE GE0; lia))).
            - exact XINC. }
          split; [exact HLK1 |].
          split; [exact REP3 |].
          split.
          { assert (GB : gz_blks (G_putc_model.putc_g' g1 c) = gz_blks g1).
            { unfold gz_blks, G_putc_model.putc_g'.
              cbn [gz_self gz_path_blk gz_in gz_out gz_msg gz_strm gz_set_pos gz_set_avail_in gz_set_in gz_set_next_in].
              rewrite IN1. reflexivity. }
            unfold gz_in_heap. rewrite GB. exact HHEAP1. }
          split.
          - intros _. split; [exact HH |]. split.
            + apply (G_putc_auxU.wokw_append g1 (c mod 256) (G_putc_model.putc_ni g1) (G_putc_model.putc_have g1) q0 HWOK1 SZ).
              * pose proof (Z.mod_pos_bound c 256 ltac:(lia)). lia.
              * exact NQ0.
              * exact Q00.
              * exact HV0.
              * exact AV0.
              * exact ROOM.
            + intros _. exists b, (GzWrite_m.splice bs (G_putc_model.putc_have g1) [c mod 256]), k1.
              split; [unfold G_putc_model.putc_g'; cbn [gz_in gz_set_pos gz_set_avail_in gz_set_in gz_set_next_in];
                      rewrite IN1; reflexivity |].
              split; [exact Lk1 |].
              change (gz_next_in (G_putc_model.putc_g' g1 c)) with (G_putc_model.putc_ni g1).
              eapply Frame.rw_cells_transport; [exact C136B | exact MU3 | exact WM3 |].
              cbn [Frame.disjoint_from cells_size csize c8]. split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | unfold q; lia] |]. split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | lia] |]. split; [first [clear - QR Sk1 BK1 PAT HATOP HLO SPR DGE GE0 F3 APK1; lia | lia] | exact I].
          - intros HRd. exfalso. change (gz_mode g = GZ_READ) in HRd. rewrite HM in HRd.
            unfold GZ_WRITE, GZ_READ in HRd. discriminate HRd. }
        change (gz_skip g1) with (gz_skip g) in CK1. rewrite SK in CK1.
        apply (GzPutcWalkU.putc_mid0 _ p (c mod 2^64)); [exact P0 | exact PB | exact CK1 |].
        destruct (gz_avail_in g =? 0) eqn:A0.
        + apply Z.eqb_eq in A0.
          change (gz_avail_in g1) with (gz_avail_in g) in CI1. rewrite A0 in CI1.
          apply (GzPutcWalkU.putc_fastA0 _ p (gz_size g) (blk_addr k1)
                   (wz (gz_ptr_val (blk_addr k1) (gz_next_in g1))) m2); [exact P0 | exact PB | exact SZR | dlia | exact MI2 |
                   exact CS1 | exact CI1 | exact C136w | exact C48_1 |].
          intros mB MUB WMB MIB C136B.
          apply (KB mB (blk_addr k1) 0 MUB WMB MIB).
          * unfold G_putc_model.putc_ni. rewrite A0. cbn [Z.eqb gz_ptr_val]. rewrite Z.add_0_r. exact C136B.
          * dlia.
          * rewrite Z.sub_diag. reflexivity.
          * rewrite HV0, A0. unfold G_putc_model.putc_ni in NQ0. rewrite A0 in NQ0. cbn in NQ0. injection NQ0 as <-. dlia.
        + apply Z.eqb_neq in A0.
          assert (NQ1 : gz_next_in g = GpBuf q0) by exact (NQA A0).
          change (gz_next_in g1) with (gz_next_in g) in C136w. rewrite NQ1 in C136w. cbn [gz_ptr_val] in C136w.
          apply (GzPutcWalkU.putc_fastA _ p (gz_size g) (gz_avail_in g) (blk_addr k1 + q0) (blk_addr k1) m2);
            [exact P0 | exact PB | exact SZR | idtac | idtac | idtac | idtac | | exact MI2 | exact CS1 | exact CI1 | exact C136w |
             exact C48_1 |].
          1: dlia.
          1: dlia.
          1: dlia.
          1: dlia.
          { replace (blk_addr k1 + q0 + gz_avail_in g - blk_addr k1) with (q0 + gz_avail_in g) by lia.
            rewrite Z.mod_small by dlia. dlia. }
          apply (KB m2 (blk_addr k1 + q0 + gz_avail_in g) _ (munch_refl _ _) (Frame.wmono_refl DUSImg.psegsUS m2) MI2).
          * unfold G_putc_model.putc_ni. rewrite (proj2 (Z.eqb_neq _ _) A0), NQ1. exact C136w.
          * dlia.
          * reflexivity.
          * replace (blk_addr k1 + q0 + gz_avail_in g - blk_addr k1) with (q0 + gz_avail_in g) by lia.
            rewrite Z.mod_small by dlia. dlia. }
    assert (LOS : lo <= SP + -32) by (clear - HLO DGE GE0; lia).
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
End PutcFast.
