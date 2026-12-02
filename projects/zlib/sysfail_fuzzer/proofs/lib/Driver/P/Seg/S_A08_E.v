(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP RMallocE TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model PA_zsite PA_lib PA_minv PSpPres PA_stageS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64 P_aflag TakeModelS P_stage.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require P_take_S F_memcpy flag_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require zalloc_siteAS dsl_zalloc_spec_r2 zinl_mallocO_r2 zinl_grantO_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import LibRepPin_r2 HdNew_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A08_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A08_stages.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A08_lib S_A08_R.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A08_NC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Lemma prstep_steps8E : forall d d' : DS, PA_model.prstep d d' -> d_steps d' = d_steps d.
Proof. intros d d' (pc & rng & E & _). subst d'. destruct d; reflexivity. Qed.

 
Lemma take_w_range8E : forall v payload cap, 0 <= cap -> mv_pc v <= mv_frame_end v ->
  0 <= take_w v payload cap /\ u16_pc v payload + take_w v payload cap <= mv_frame_end v /\ take_w v payload cap <= cap.
Proof.
  intros v payload cap Hc LE. pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) LE) as [R B].
  unfold take_w, u16_val, u16_pc in *. pose proof (Z.mod_pos_bound (fst (u16_fun (mv_frame_end v) payload (mv_pc v))) (cap + 1) ltac:(lia)).
  destruct (Z.ltb_spec (snd (u16_fun (mv_frame_end v) payload (mv_pc v))) (mv_frame_end v)); lia.
Qed.

Local Ltac gzt8 := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.

Section S8E.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis FLAG : flag_siteS.P_dsl_flag_S_stmt.
  Hypothesis TAKE : P_take_S.P_dsl_take_S_stmt.
  Hypothesis ZALLOC : forall librep' : mem -> DS -> list Z -> list block -> list block -> Prop,
    zalloc_siteAS.zalloc_siteAS_stmt librep' hp.
  Hypothesis RME : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocE.rmalloc_stmt_e.
  Hypothesis TW : F_printf_iface.towrite_stmt.

  #[local] Abbreviation ZG := zinl_mallocO_r2.zgrant.
  #[local] Abbreviation ZC := zinl_grantO_r2.zgrow_c.

   
  Lemma s8E_tail : s8_N_stmt librep hp ->
    forall (F : actxS) (d dT : DS) (m m4 : mem) (st9 : PState) (cT : vmc) (sv : list word) (LA0 pre : list block) (b : DS)
      (slot : N) (hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z) (text : bool) (time : Z) (os xf : N) (hcrc : bool)
      (hb : block) (p : bptr) (A n : Z) (lt : list Z) (FR : bvmap 5 word) (fc : bv 32)
      (v1 v5 v6 v7 v10 v11 v12 v13 v14 v15 v16 v17 v21 x23 x24 x25 x26 x27 v28 v29 v30 v31 : word),
    sactx_ok F -> arm_room d -> 0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N -> frm0 fc ->
    In hb pre -> blk_size hb = 96 -> rblock_range (blk_addr hb) (blk_size hb) -> ((p, A, 16 + n) : block) <> hb ->
    Z.of_nat (length lt) = n -> 0 <= n <= 256 -> bytes_ok lt ->
    s8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb ((p, A, 16 + n) :: pre) (ZG dT p (16 + n)) st9 m4 (ZC cT A (16 + n)) ->
    s8_struct m4 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0 ->
    rw_cells psegsS m4 (A + 16) [CB (length lt) (map (fun v => Z_to_bv 8 v) lt)] -> mem_inv psegsS m4 ->
    evt psegsS (fun ms' => implM psegsS (HT8.hdr_name8 raw_malloc ps_so set_so_ps slot hnv ds1 z1 hn1 rw text time os xf hcrc
                                          (Some lt) (ZG dT p (16 + n))) st9
                              (arm_postS librep hp F 8%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR v1 (Z_to_bv 64 (ac_sp F - 336)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) v5 v6 v7 (Z_to_bv 64 (ac_sp F + S_V_OFF))
               (Z_to_bv 64 n) v10 v11 v12 v13 v14 v15 v16 v17 (Z_to_bv 64 pv) (Z_to_bv 64 rw) (Z_to_bv 64 (blk_addr hb + 16)) v21
               (Z_to_bv 64 (A + 16)) x23 x24 x25 x26 x27 v28 v29 v30 v31)
           FR (Z_to_bv 64 S_T8_XST) fc None m4 (seg_rom psegsS)).
  Proof using LR_FRAME.
    intros NAME F d dT m m4 st9 cT sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc hb p A n lt FR fc
           v1 v5 v6 v7 v10 v11 v12 v13 v14 v15 v16 v17 v21 x23 x24 x25 x26 x27 v28 v29 v30 v31
           AOK ROOM TR OSR XFR FRM INhb HBS RBH NHB LENn NR FBI K4 STR4 BUF4 MI4.
    set (eb := (p, A, 16 + n) : block) in *.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof RBH as (RH1 & RH2 & RH3 & RH4 & RH5). rewrite HBS in RH3, RH4, RH5.
    pose proof K4 as ((LBL4 & _ & _ & _ & _ & _ & HP4 & _) & _).
    destruct STR4 as (S41 & S42 & S43 & S44).
    change [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4);
            C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]
      with ([C8 (Z_to_bv 64 0)] ++ [C4 (Z_to_bv 64 0)] ++ [C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
            CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]) in S42.
    apply (proj1 (rw_cells_app psegsS _ _ _ _)) in S42 as [S42a S42].
    apply (proj1 (rw_cells_app psegsS _ _ _ _)) in S42 as [S42b S42c].
    cbn [cells_size csize Nat.add] in S42b, S42c.
    replace (blk_addr hb + 40 + Z.of_nat 8) with (blk_addr hb + 16 + 32) in S42b by lia.
    replace (blk_addr hb + 40 + Z.of_nat 8 + Z.of_nat 4) with (blk_addr hb + 52) in S42c by lia.
    replace (blk_addr hb + 40) with (blk_addr hb + 16 + 24) in S42a by lia.
    eapply (t8_xst _ (blk_addr hb + 16) (Z_to_bv 64 0) (Z_to_bv 64 0) m4 FR fc); [lia| lia| exact MI4| exact S42a| exact S42b|].
    intros m5 C5a C5b MU5 WM5 MI5. apply evt_done.
    assert (K5 : s8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb (eb :: pre) (ZG dT p (16 + n)) st9 m5 (ZC cT A (16 + n))).
    { eapply (S_A08_lib.s8K_storeH librep hp LR_FRAME F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb (eb :: pre) _ st9 m4 m5 _ hb
                (blk_addr hb + 16 + 24) (blk_addr hb + 16 + 36));
        [ exact AOK | exact K4 | right; exact INhb | lia | lia | lia | lia | exact MU5 | exact WM5 | exact MI5 ]. }
    assert (XL : xlen8 (Some lt) = n) by (cbv beta iota delta [xlen8 ZIface.zlength Prelim.zlength]; lia).
    assert (STR5 : s8_struct m5 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlen8 (Some lt))
                     (if hcrc then 1 else 0) (A + 16) 0 0).
    { rewrite XL.
      split; [eapply rw_cells_transport; [exact S41| exact MU5| exact WM5| cbn; lia]|].
      split.
      { change [C8 (Z_to_bv 64 (A + 16)); C4 (Z_to_bv 64 n); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
                CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]
          with ([C8 (Z_to_bv 64 (A + 16))] ++ [C4 (Z_to_bv 64 n)] ++ [C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
                CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]).
        apply (proj2 (rw_cells_app psegsS _ _ _ _)). split.
        - replace (blk_addr hb + 40) with (blk_addr hb + 16 + 24) by lia. exact C5a.
        - apply (proj2 (rw_cells_app psegsS _ _ _ _)). split.
          + cbn [cells_size csize Nat.add]. replace (blk_addr hb + 40 + Z.of_nat 8) with (blk_addr hb + 16 + 32) by lia. exact C5b.
          + cbn [cells_size csize Nat.add]. replace (blk_addr hb + 40 + Z.of_nat 8 + Z.of_nat 4) with (blk_addr hb + 52) by lia.
            eapply rw_cells_transport; [exact S42c| exact MU5| exact WM5| cbn; lia]. }
      split; [eapply rw_cells_transport; [exact S43| exact MU5| exact WM5| cbn; lia]|].
      eapply rw_cells_transport; [exact S44| exact MU5| exact WM5| cbn; lia]. }
    assert (HBN5 : hbufO m5 (eb :: pre) (Some lt) eb (A + 16)).
    { eapply (hbuf_store st9 (ac_lb F) (eb :: pre) LA0 LBL4 m4 m5 (Some lt) eb (A + 16) hb (blk_addr hb + 16 + 24) (blk_addr hb + 16 + 36));
        [ exact HP4 | right; exact INhb | intros _; exact NHB | lia | lia | exact MU5 | exact WM5 | ].
      unfold hbufO. split; [left; reflexivity|]. split; [reflexivity|].
      split; [cbn; lia|]. split; [exact BUF4|]. split; [exact FBI| lia]. }
    eapply (NAME F d (ZG dT p (16 + n)) m m5 st9 (ZC cT A (16 + n)) sv LA0 (eb :: pre) b
              slot hnv ds1 z1 hn1 rw pv text time os xf hcrc (Some lt) hb eb (A + 16) FR fc);
      [ exact AOK | exact ROOM | exact K5 | exact STR5 | exact TR | exact OSR | exact XFR | exact HBN5 | intros _; exact NHB | exact FRM ].
  Qed.

   
  Lemma s8E_copy : s8_N_stmt librep hp ->
    forall (F : actxS) (d dT : DS) (m m3 : mem) (st9 : PState) (cT : vmc) (sv : list word) (LA0 pre : list block) (b : DS)
      (slot : N) (hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z) (text : bool) (time : Z) (os xf : N) (hcrc : bool)
      (hb : block) (p : bptr) (A n tp : Z) (lt : list Z) (FR : bvmap 5 word) (fc : bv 32)
      (u0 u1 u2 w1 w2 w3 w4 w5 w6 w7 x22 x23 x24 x25 x26 x27 u3 u4 u5 u6 : word),
    sactx_ok F -> arm_room d -> 0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N -> frm0 fc ->
    In hb pre -> blk_size hb = 96 -> rblock_range (blk_addr hb) (blk_size hb) -> ((p, A, 16 + n) : block) <> hb ->
    rblock_range A (16 + n) -> blk_addr hb + blk_size hb <= A \/ A + (16 + n) <= blk_addr hb ->
    Z.of_nat (length lt) = n -> 0 <= n <= 256 -> bytes_ok lt ->
    (0 < n -> 0 <= tp < 2^64 /\ (tp + n <= A + 16 \/ A + 16 + n <= tp) /\ bytes_at psegsS m3 tp (to_bytes lt)) ->
    s8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb ((p, A, 16 + n) :: pre) (ZG dT p (16 + n)) st9 m3 (ZC cT A (16 + n)) ->
    s8_struct m3 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0 ->
    rw_cells psegsS m3 (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] -> mem_inv psegsS m3 ->
    evt psegsS (fun ms' => implM psegsS (HT8.hdr_name8 raw_malloc ps_so set_so_ps slot hnv ds1 z1 hn1 rw text time os xf hcrc
                                          (Some lt) (ZG dT p (16 + n))) st9
                              (arm_postS librep hp F 8%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR (Z_to_bv 64 S_T8_RET_ZB) (Z_to_bv 64 (ac_sp F - 336)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) u0 u1 u2
               (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 n) (Z_to_bv 64 (A + 16)) w1 w2 w3 w4 w5 w6 w7
               (Z_to_bv 64 pv) (Z_to_bv 64 rw) (Z_to_bv 64 (blk_addr hb + 16)) (Z_to_bv 64 tp) x22 x23 x24 x25 x26 x27 u3 u4 u5 u6)
           FR (Z_to_bv 64 S_T8_RET_ZB) fc None m3 (seg_rom psegsS)).
  Proof using LR_FRAME.
    intros NAME F d dT m m3 st9 cT sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc hb p A n tp lt FR fc
           u0 u1 u2 w1 w2 w3 w4 w5 w6 w7 x22 x23 x24 x25 x26 x27 u3 u4 u5 u6
           AOK ROOM TR OSR XFR FRM INhb HBS RBH NHB RBR APhb LENn NR FBI SRC K3 STR3 BP3 MI3.
    set (eb := (p, A, 16 + n) : block) in *.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof RBR as (RA1 & RA2 & RA3 & RA4 & RA5).
    eapply (t8_zbback _ (A + 16) n m3 FR fc); [lia| lia| | |].
    - intros Q0. exfalso. lia.
    - intros _ N0.
      eapply (s8E_tail NAME F d dT m m3 st9 cT sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc hb p A n lt FR fc);
        [ exact AOK | exact ROOM | exact TR | exact OSR | exact XFR | exact FRM | exact INhb | exact HBS | exact RBH | exact NHB
        | exact LENn | exact NR | exact FBI | exact K3 | exact STR3 | | exact MI3 ].
      assert (LT0 : length lt = 0%nat) by (clear - LENn N0; lia).
      apply length_zero_iff_nil in LT0. rewrite LT0. cbn [length map].
      replace (Z.to_nat n) with 0%nat in BP3 by (clear - N0; lia). cbn [repeat] in BP3. exact BP3.
    - intros _ NN0.
      destruct (SRC ltac:(clear - NN0 NR; lia)) as (TPR & SEP & SRC3).
      assert (QR : 0 <= A + 16 < 2^64) by (clear - RA1 RA4 AL AH NR; lia).
      assert (NR' : 0 <= n < 2^64) by (clear - NR; lia).
      eapply evt_cut.
      { eapply F_memcpy.memcpy_spec with (src := to_bytes lt) (junk := repeat (Z_to_bv 8 0) (Z.to_nat n));
          rewrite ?(unsigned_lit _ QR), ?(unsigned_lit _ NR'), ?(unsigned_lit _ TPR);
          [ exact SRC3 | rewrite PA_fr_lib.to_bytes_length; clear - LENn NR; lia | exact BP3 | exact SEP | exact MI3 ]. }
      cbv beta. intros ms' PO. unfold F_memcpy.memcpy_post in PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m4 & -> & MU4 & WM4 & MI4
                      & DST4 & SRC4).
      rewrite ?(unsigned_lit _ QR), ?(unsigned_lit _ NR') in MU4, DST4.
      rewrite (ret_pc_even S_T8_XST) by (unfold S_T8_XST; cbn; lia).
      assert (K4 : s8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb (eb :: pre) (ZG dT p (16 + n)) st9 m4 (ZC cT A (16 + n))).
      { eapply (S_A08_lib.s8K_storeH librep hp LR_FRAME F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb (eb :: pre) _ st9 m3 m4 _ eb
                  (A + 16) (A + 16 + n));
          [ exact AOK | exact K3 | left; reflexivity | cbn; clear - NR; lia | cbn; clear; lia | clear - NR; lia | cbn; clear; lia
          | exact MU4 | exact WM4 | exact MI4 ]. }
      assert (STR4 : s8_struct m4 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0).
      { eapply s8_struct_keep; [exact HBS| exact STR3|]. intros A0 cs RC H1 H2.
        eapply rw_cells_transport; [exact RC| exact MU4| exact WM4|]. cbn [disjoint_from]. split; [clear - APhb H1 H2; lia| exact I]. }
      assert (BUF4 : rw_cells psegsS m4 (A + 16) [CB (length lt) (map (fun v => Z_to_bv 8 v) lt)]).
      { replace (length lt) with (Z.to_nat n) by (clear - LENn; lia). exact DST4. }
      eapply (s8E_tail NAME F d dT m m4 st9 cT sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc hb p A n lt FR fc);
        [ exact AOK | exact ROOM | exact TR | exact OSR | exact XFR | exact FRM | exact INhb | exact HBS | exact RBH | exact NHB
        | exact LENn | exact NR | exact FBI | exact K4 | exact STR4 | exact BUF4 | exact MI4 ].
  Qed.

  Theorem s8_E_of_N : s8_N_stmt librep hp -> s8_E_stmt librep hp.
  Proof using LR_FRAME FLAG TAKE ZALLOC RME TW.
    intros NAME. unfold s8_E_stmt.
    intros F d dC m mC st cC sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc hb FR fc
           x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AOK ROOM K STR TR OSR XFR FRM.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof PA_fr_lib.S_V_OFF_val as EVO.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof (S_A08_R.s8K_hb8 librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC AOK K)
      as (HB0 & HBT & HBL & HBS & INhb & _ & _).
     
    unfold HT8.hdr_extra8.
    eapply (PA_lib.implMD_run_bind DslPrimD.dsl_flag PA_model.flagD); [intros st0; apply PA_model.dsl_flag_run|]. cbv beta.
     
    apply PA_fr_lib.implM_prefix'. unfold s8_ms.
    eapply (S_A08_R.s8_flag_K librep hp LR_FRAME FLAG F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC);
      [exact AOK| exact K| exact STR|].
    intros m1 y1 y11 y12 y13 y14 K1 STR1.
    rewrite (ret_pc_even S_T8_RET_F3) by (unfold S_T8_RET_F3; cbn; lia).
    set (P := to_bytes (d_prog dC)) in *.
    set (dF := snd (PA_model.flagD dC)) in *. set (c1 := flag_vmc cC P) in *.
     
    pose proof K1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BD1 & _).
    destruct BD1 as ((w0 & j1 & w64 & j2 & j3 & B0 & _) & _).
    assert (C64 : rw_cells psegsS m1 (ac_sp F - 336 + 64) [C8 w64]).
    { change [C8 w0; CB 56 j1; C8 w64; CB 40 j2] with ([C8 w0; CB 56 j1] ++ [C8 w64] ++ [CB 40 j2]) in B0.
      apply (proj1 (rw_cells_app psegsS _ _ _ _)) in B0 as [_ B0]. apply (proj1 (rw_cells_app psegsS _ _ _ _)) in B0 as [B0 _].
      cbn [cells_size csize Nat.add] in B0. change (Z.of_nat 64) with 64 in B0. exact B0. }
    assert (FVR : 0 <= Z.b2z (fst (PA_model.flagD dC)) <= 1) by (destruct (fst (PA_model.flagD dC)); cbn; lia).
     
    eapply (t8_f3back _ (ac_sp F - 336) (Z.b2z (fst (PA_model.flagD dC))) m1 FR fc); [lia| lia| lia| |].
    -  
      intros FZ.
      assert (FF : fst (PA_model.flagD dC) = false)
        by (revert FZ; destruct (fst (PA_model.flagD dC)); cbn; intros FZ; [discriminate| reflexivity]).
      apply evt_done. cbv beta. rewrite FF. cbv beta iota.
      eapply (PA_lib.implMD_run_bind _ (fun d0 : DS => (@None (list Z), d0))); [intros st0; reflexivity|]. cbv beta. cbn [fst snd].
      unfold s8_N_stmt, s8_ms in NAME.
      eapply (NAME F d dF m m1 st c1 sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc None hb hb 0 FR fc);
        [ exact AOK | exact ROOM | exact K1 | exact STR1 | exact TR | exact OSR | exact XFR | reflexivity
        | intros X; exfalso; apply X; reflexivity | exact FRM ].
    -  
      intros FNZ.
      assert (FT : fst (PA_model.flagD dC) = true)
        by (revert FNZ; destruct (fst (PA_model.flagD dC)); cbn; intros FNZ; [reflexivity| exfalso; apply FNZ; reflexivity]).
      apply evt_done. cbv beta. rewrite FT. cbv beta iota.
       
      apply S_A15_lib.implMD_bind_cpsS.
      eapply (PA_lib.implMD_run_bind (DslPrimD.dsl_take DslZlib.Lz 256%N) (A26D.takeD 256%N)); [intros st0; apply A26D.dsl_take_run|].
       
      pose proof K1 as ((LBL1 & V1 & REL1 & WF1 & CH1 & SCR1 & HP1 & CBK1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31
                         & ERR1 & UP1 & UR1 & SYS1 & SB1 & MEMI1 & ST1 & AUX1) & _).
      pose proof (S_A15_lib.u8_pre_ofS hp F dF st m1 c1 (pre ++ LA0) LBL1 AOK V1 REL1 WF1 CH1 HP1 IB11 IB21 IB31)
        as (WFC1 & PRE1 & PPOS1 & PTOP1).
      pose proof REL1 as (E1s & _).
      set (P1 := to_bytes (d_prog dF)) in *.
      pose proof (PA_stageS.take_sim hp (ac_pay F) (ac_cfg F) 256%N dF c1 REL1 WF1 ltac:(cbn; lia)) as (TSB & TSR & TSW & TSK).
      pose proof (PA_stageS.takeD_prstep 256%N dF) as PS.
      pose proof (PA_stageS.takeD_bytes 256%N dF (vw_prog _ WF1)) as FBI.
      set (lt := fst (A26D.takeD 256%N dF)) in *. set (dT := snd (A26D.takeD 256%N dF)) in *.
      assert (PCF1 : d_pc dF <= d_fe dF) by (pose proof (vw_cur _ WF1) as X; lia).
      assert (DIF : dinv dF) by (pose proof K1 as (_ & _ & _ & _ & _ & X & _); exact X).
      assert (MFT : mf 0 dF dT) by (apply PA_model.prstep_mf; [exact PS| exact PCF1]).
      assert (DIT : dinv dT) by (eapply PA_model.prstep_dinv; [exact PS| exact PCF1| exact DIF]).
       
      pose proof PRE1 as (_ & _ & _ & _ & PL1 & PCFEc1 & FEPL1 & _).
      assert (ZPL1 : zlength (d_prog dF) = mv_prog_len c1).
      { unfold P1 in PL1. rewrite PA_fr_lib.to_bytes_length in PL1. unfold zlength. exact PL1. }
      assert (PLO1 : mv_prog c1 + mv_prog_len c1 <= ac_lo F) by (rewrite E1s, <- ZPL1; lia).
      destruct (stk_split _ _ _ (ac_sp F - 336) _ ST1 ltac:(lia)) as [ST1lo ST1hi].
      apply PA_fr_lib.implM_prefix'.
      eapply evt_cut.
      { eapply (TAKE (ac_sp F - 336) (ac_sp F + S_V_OFF) (ac_sp F - 336 + 64) c1 P1 256 (ac_lo F) w64 m1 FR fc);
          [ exact V1 | unfold u8ro; rewrite E1s; exact PAY1 | exact MEMI1 | exact PRE1 | lia | exact C64
          | clear - A16; Z.div_mod_to_equations; lia | left; unfold VSIZE; lia | right; lia | right; lia | exact ST1lo | lia
          | clear - A16; Z.div_mod_to_equations; lia | lia | exact PLO1 ]. }
      cbv beta. intros ms' PO. unfold P_take_S.P_dsl_take_S_post in PO.
      destruct PO as (y1' & y11' & y12' & y13' & y14' & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & OC2).
      rewrite (ret_pc_even S_T8_RET_TK) by (unfold S_T8_RET_TK; cbn; lia).
      set (cT := take_vmc c1 P1 256) in *. set (n := take_w c1 P1 256) in *.
      assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) dT cT) by exact TSR.
      pose proof (take_w_range8E c1 P1 256 ltac:(lia) PCFEc1) as (TW0 & TW1 & TW2). fold n in TW0, TW1, TW2.
      assert (NR : 0 <= n <= 256) by lia.
      assert (ST2F : stk psegsS m2 (ac_lo F) (ac_sp F)).
      { eapply stk_merge; [exact ST2| | lia].
        eapply (S_A15_lib.stk_store_cellS m1 m2 (ac_sp F - 336) (ac_sp F) (ac_sp F - 336 + 64) [C8 (Z_to_bv 64 n)]
                  [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24); (ac_sp F - 336 + 64, ac_sp F - 336 + 64 + 8);
                   (ac_sp F - 336 - 32, ac_sp F - 336)]);
          [ exact ST1hi | lia | cbn; lia | exact MU2 | exact WM2
          | cbn [disjoint_from]; repeat split; try exact I; lia
          | cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; lia | exact OC2 ]. }
      assert (CW2 : S_A08_lib.s8_callW F [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24); (ac_sp F - 336 + 64, ac_sp F - 336 + 64 + 8);
                                          (ac_sp F - 336 - 32, ac_sp F - 336)]).
      { unfold S_A08_lib.s8_callW, VSIZE. constructor; [right; left; cbn; lia|]. constructor; [right; right; left; cbn; lia|].
        constructor; [left; cbn; lia| constructor]. }
      pose proof TSK as (K_pg & K_cf & K_fe & K_h & K_t & K_ar & K_bl & K_sc & K_an & _).
      assert (K2 : s8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dT st m2 cT).
      { eapply (S_A08_lib.s8K_callV librep hp LR_FRAME F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dF dT st m1 m2 c1 cT _
                  AOK K1 MU2 WM2 CW2 MI2 ST2F V2 REL2 TSW);
          [ reflexivity | reflexivity | exact K_ar | exact K_h | exact K_t | exact K_bl | exact K_pg | exact K_cf | exact K_sc | exact K_an
          | exact (prstep_steps8E _ _ PS) | exact DIT | exact MFT ]. }
      assert (STR2 : s8_struct m2 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0)
        by exact (S_A08_lib.s8_struct_callV librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dF st m1 m2 c1 _
                    _ _ _ _ _ _ _ _ _ AOK K1 STR1 MU2 WM2 CW2).
       
      eapply (t8_tkback _ (ac_sp F - 336) n m2 FR fc); [lia| lia| lia| exact OC2| |].
      { intros BIG. exfalso. lia. }
      intros SM. apply evt_done.
       
      pose proof (wf_pc c1 WFC1) as Rpc. unfold zu64 in Rpc.
      pose proof (u16_bounds (mv_frame_end c1) P1 (mv_pc c1) PCFEc1) as [U16R PC1R].
      change (snd (u16_fun (mv_frame_end c1) P1 (mv_pc c1))) with (u16_pc c1 P1) in PC1R.
      unfold P_stage.take_src in TSB. cbn [fst snd] in TSB. change (Z.of_N 256) with 256 in TSB. fold n in TSB.
      assert (LENn : Z.of_nat (length lt) = n).
      { pose proof (f_equal (@length _) TSB) as SL. rewrite PA_fr_lib.to_bytes_length, length_firstn, length_skipn in SL.
        cbv delta [DslBytes.byte] in SL |- *. fold P1 in SL. fold n in SL.
        clear - SL TW0 TW1 FEPL1 PL1 PC1R Rpc. lia. }
      assert (SLICE2 : 0 < n ->
                ac_pay F <= P_take_S.take_ptrS c1 P1 /\ P_take_S.take_ptrS c1 P1 + n <= ac_pay F + zlength (d_prog dF)
                /\ bytes_at psegsS m2 (P_take_S.take_ptrS c1 P1) (to_bytes lt)).
      { intros POS.
        assert (TWE0 : mv_frame_end c1 <= u16_pc c1 P1 -> n = 0)
          by (intros GE; unfold n, take_w; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
        destruct (Z_lt_ge_dec (u16_pc c1 P1) (mv_frame_end c1)) as [LT|GE];
          [| rewrite (TWE0 ltac:(clear - GE; lia)) in POS; clear - POS; lia].
        assert (TPE : P_take_S.take_ptrS c1 P1 = mv_prog c1 + u16_pc c1 P1)
          by (unfold P_take_S.take_ptrS; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
        rewrite TPE, E1s.
        split; [clear - PC1R Rpc; lia|]. split; [rewrite ZPL1; clear - TW1 FEPL1; lia|].
        rewrite TSB. unfold u8ro in PB2.
        pose proof (bytes_at_skipnP m2 (mv_prog c1) P1 (Z.to_nat (u16_pc c1 P1)) PB2) as SK1.
        replace (Z.of_nat (Nat.min (Z.to_nat (u16_pc c1 P1)) (length P1))) with (u16_pc c1 P1) in SK1
          by (clear - PC1R Rpc FEPL1 PL1; lia).
        rewrite E1s in SK1. apply bytes_at_firstnP. exact SK1. }
      unfold DslPrimD.dsl_dup. cbv beta zeta.
      lazymatch goal with |- implM _ ((if ?g then _ else _) _) _ _ _ => replace g with false end.
      2:{ symmetry. change (DslState.DSL_BUF_MAX DslZlib.Lz) with 65536%N. rewrite lengthN_length.
          apply orb_false_iff; split; [apply orb_false_iff; split|]; apply N.ltb_ge; lia. }
      cbv iota.
      replace (lengthN lt + 0)%N with (Z.to_N n) by (rewrite lengthN_length; lia).
      assert (EL : map byte_of lt ++ repeatN 0 0 = lt) by (rewrite (DslPrimD.map_byte_of_id lt FBI); apply app_nil_r).
      rewrite EL.
       
      pose proof K2 as ((LBL2 & V2k & REL2k & WF2 & CH2 & SCR2 & HP2 & CBK2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                         & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2k & AUX2 & GZR2)
                        & PA2 & PH2 & PT2 & PBk2 & DI2 & MF2 & BLK2 & SLT2 & NTH2 & PWSL2 & PVR2 & HNR2 & USED2 & RWR2 & _ & _ & BD2 & PRA2).
      lazymatch type of GZR2 with _ /\ _ => destruct GZR2 as [GZR2 ASTR2] | _ => idtac end.
      destruct (stk_split _ _ _ (ac_sp F - 336) _ ST2k ltac:(lia)) as [ST2lo ST2hi].
      assert (PCT : d_pc dT <= d_fe dT) by (pose proof (vw_cur _ TSW) as X; lia).
       
      eapply implMD_bind.
      { pose proof (ZALLOC (librepPin librep LA0 b) (pin_frame librep LA0 b LR_FRAME) (pin_vm librep LA0 b) (pin_arena librep LA0 b)
                      RME TW) as ZS.
        unfold zalloc_siteAS.zalloc_siteAS_body in ZS.
        eapply (ZS F dT st m2 cT (pre ++ LA0) LBL2 (ac_sp F - 336) n FR fc);
          [ exact AOK | exact V2k | exact REL2k | exact WF2 | exact CH2 | exact SCR2 | exact HP2 | exact CBK2 | exact LR2 | exact AEF2
          | exact SO2 | exact PAY2 | exact CFG2 | exact IB12 | exact IB22 | exact IB32 | exact ERR2 | exact UP2 | exact UR2 | exact SYS2
          | exact SB2 | exact MEMI2 | exact AUX2 | exact ST2lo
          | unfold dsl_zalloc_spec_r2.P_ZALLOC_STACK, RMALLOC_STACK; lia | unfold S_DS_FRAME; lia
          | clear - A16; Z.div_mod_to_equations; lia | lia | exact FRM ]. }
      intros ok d9 st9 ms9 PO. cbv beta. apply implMD_ret. cbv beta. cbn [fst snd].
      unfold zalloc_siteAS.zallocA_postS in PO.
      destruct PO as (u0 & u1 & u2 & w0' & w1' & w2' & w3' & w4' & w5' & w6' & w7' & u3 & u4 & u5 & u6 & m3 & -> & ZCm & CBK3 & SYS3 & SB3
                      & CASE).
      unfold wz in *.
      rewrite (ret_pc_even S_T8_RET_ZB) by (unfold S_T8_RET_ZB; cbn; lia).
      pose proof ZCm as (MI3 & ST3 & ERR3 & AUX3 & SOE & AEF3 & SO3 & PAY3 & CFG3 & UP3 & UR3 & TRC & PR3 & RP3).
      assert (ST3hi : stk psegsS m3 (ac_sp F - 336) (ac_sp F)).
      { eapply stk_of_rpres8; [exact RP3| exact ST2hi| lia|]. intros a Ha. unfold zinl_mallocO_r2.vwin_al. lia. }
      assert (ST3F : stk psegsS m3 (ac_lo F) (ac_sp F)) by (eapply stk_merge; [exact ST3| exact ST3hi| lia]).
      assert (BD3 : s8_bands F m3 sv hnv)
        by (eapply s8_bands_keep; [| exact BD2]; intros A0 cs RC H1 H2; apply TRC; [exact RC| lia| lia]).
      assert (KEEPB3 : forall b0 A0 cs, In b0 pre -> rw_cells psegsS m2 A0 cs -> blk_addr b0 <= A0 ->
                         A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 -> rw_cells psegsS m3 A0 cs).
      { intros b0 A0 cs Hb RC H1 H2.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 (in_pre_heap8 (ac_lb F) pre LA0 LBL2 b0 Hb)) as (Q1 & Q2 & Q3 & Q4 & Q5).
        eapply PSpPres.rpres_rw_cells; [exact RP3| exact RC| |].
        - right. right. exists b0. split; [apply in_pre_heap8; exact Hb| split; [exact H1| exact H2]].
        - intros a Ha Xa. unfold zinl_mallocO_r2.vwin_al in Xa. clear - Ha Xa H2 Q4 ALO ARS AL EVO. lia. }
      assert (STR3 : s8_struct m3 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0).
      { eapply s8_struct_keep; [exact HBS| exact STR2|]. intros A0 cs RC H1 H2. exact (KEEPB3 hb A0 cs INhb RC H1 H2). }
      assert (PRA3 : presS F (winArmS F) m m3).
      { eapply PA_fr_lib.presS_trans; [exact PRA2|]. eapply P_fr_lib.presS_mono; [| exact PR3]. intros a X. left. exact X. }
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 (in_pre_heap8 (ac_lb F) pre LA0 LBL2 hb INhb))
        as (RH1 & RH2 & RH3 & RH4 & RH5).
      destruct ok; cbv iota.
      +  
        destruct CASE as (p & A & Ed9 & Ea0 & RBR & LIVE & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & BP3). subst d9 w0'.
        pose proof RBR as (RA1 & RA2 & RA3 & RA4 & RA5).
        destruct (PA_zsite.zgrant_fields dT p (16 + n)) as (G_ar & G_h & G_t & G_bl & G_pg & G_cf & G_sc & G_an & G_lv & _).
        set (eb := (p, A, 16 + n) : block).
        assert (NIN : ~ In eb pre).
        { intros Hin. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND.
          rewrite map_app in ND. apply NoDup_app_remove_l in ND. cbn [app map] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _].
          apply NI. apply in_map. apply in_or_app. left. apply in_or_app. left. exact Hin. }
        assert (NHB : eb <> hb) by (intros E; apply NIN; rewrite E; exact INhb).
        assert (MF3 : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 0) d (ZG dT p (16 + n)))
          by (eapply mf_trans; [exact MF2| exact (zgrant_mf8 dT p _ PCT)| gzt8; lia| lia]).
        rewrite Z.add_0_r in MF3.
         
        assert (K3 : s8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb (eb :: pre) (ZG dT p (16 + n)) st9 m3
                       (ZC cT A (16 + n))).
        { split.
          { exists LBL2.
            split; [exact V3|]. split; [exact REL3|]. split; [exact WF3|].
            split; [exact CH3|]. split; [exact SCR3|]. split; [exact HP3|]. split; [exact CBK3|].
            split; [exact (pin_arena librep LA0 b m3 _ (pws cT) (pre ++ LA0) LBL2 dT p A (16 + n) G_ar G_h G_t G_bl LR3)|].
            split; [unfold aef_cells in AEF3 |- *; rewrite ?G_cf, ?G_sc, ?G_an; exact AEF3|].
            split; [exact SO3|].
            split; [rewrite G_pg; exact PAY3|]. split; [rewrite G_cf; exact CFG3|].
            split; [exact IB12|]. split; [rewrite G_cf; exact IB22|]. split; [rewrite G_pg; exact IB32|].
            split; [rewrite G_t; exact ERR3|]. split; [exact UP3|]. split; [exact UR3|].
            split; [rewrite G_t; exact SYS3|]. split; [exact SB3|]. split; [exact MI3|]. split; [exact ST3F|].
            split; [exact AUX3|].
            first [ (intros i0 g0 Hi0 Hg0; rewrite G_h in Hg0; exact (GZR2 i0 g0 Hi0 Hg0))
                  | split;
                    [ intros i0 g0 Hi0 Hg0; rewrite G_h in Hg0; exact (GZR2 i0 g0 Hi0 Hg0)
                    | destruct ASTR2 as (saK & CK & AOKK); exists saK; split; [| exact AOKK];
                      eapply PSpPres.rpres_rw_cells; [exact RP3| exact CK| |];
                      replace (Z.of_nat (cells_size [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity);
                      [ unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; right; left; unfold S_SC_ASTR; cbn; lia
                      | intros a Ha Xa; unfold zinl_mallocO_r2.vwin_al in Xa; unfold S_SC_ASTR in Ha; cbn in Ha;
                        clear - Ha Xa ALO ARS AL EVO; lia ] ] ]. }
          split; [rewrite G_ar, PA2; reflexivity|].
          split; [rewrite G_h; exact PH2|]. split; [rewrite G_t; exact PT2|]. split; [rewrite G_bl; exact PBk2|].
          split; [apply PA_zsite.zgrant_dinv; [exact DI2| lia| exact LIVE]|].
          split; [exact MF3|].
          split; [eapply BlkDef.dblk_eqh; [exact BLK2| exact G_h]|].
          split; [exact SLT2|]. split; [rewrite G_h; exact NTH2|]. split; [exact PWSL2|].
          split; [exact PVR2|]. split; [exact HNR2|]. split; [exact USED2|]. split; [exact RWR2|].
          split; [right; exact INhb|]. split; [exact HBS|].
          split; [exact BD3| exact PRA3]. }
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 (in_pre_heap8 (ac_lb F) pre LA0 LBL2 hb INhb)) as RBH.
        assert (APhb : blk_addr hb + blk_size hb <= A \/ A + (16 + n) <= blk_addr hb).
        { pose proof (heap_apart8 st9 _ m3 hb eb HP3
                        ltac:(apply in_or_app; right; apply in_or_app; left; right; apply in_or_app; left; exact INhb)
                        ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity)
                        ltac:(intros E; apply NHB; symmetry; exact E)) as X.
          cbn in X. clear - X. lia. }
        assert (DJB : blk_addr (ac_buf F) + blk_size (ac_buf F) <= A \/ A + (16 + n) <= blk_addr (ac_buf F)).
        { assert (NE : ac_buf F <> eb).
          { intros E. apply (nodup_split8 (ac_lb F) ((eb :: pre ++ LA0) ++ LBL2) eb (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3));
              [rewrite <- E; exact INB| left; reflexivity]. }
          pose proof (heap_apart8 st9 _ m3 (ac_buf F) eb HP3 ltac:(apply in_or_app; left; exact INB)
                        ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity) NE) as X.
          cbn in X. clear - X. lia. }
        assert (SRC : 0 < n -> 0 <= P_take_S.take_ptrS c1 P1 < 2^64
                       /\ (P_take_S.take_ptrS c1 P1 + n <= A + 16 \/ A + 16 + n <= P_take_S.take_ptrS c1 P1)
                       /\ bytes_at psegsS m3 (P_take_S.take_ptrS c1 P1) (to_bytes lt)).
        { intros NPOS. destruct (SLICE2 NPOS) as (SP1 & SP2 & SP3).
          split; [clear - SP1 SP2 PPOS1 PTOP1 AL AH NR; unfold zlength in *; lia|].
          split; [clear - SP1 SP2 IB11 IB21 IB31 DJB; unfold zlength in *; lia|].
          eapply PSpPres.rpres_bytes_at; [exact RP3| exact SP3| |].
          - right; right. exists (ac_buf F). split; [apply in_or_app; left; exact INB|].
            rewrite PA_fr_lib.to_bytes_length. clear - SP1 SP2 IB11 IB21 IB31 LENn. unfold zlength in *. lia.
          - intros a Ha. unfold zinl_mallocO_r2.vwin_al. rewrite PA_fr_lib.to_bytes_length in Ha.
            clear - Ha SP1 SP2 PTOP1 ALO ARS AL LENn EVO. unfold zlength in *. lia. }
        eapply (s8E_copy NAME F d dT m m3 st9 cT sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc hb p A n
                  (P_take_S.take_ptrS c1 P1) lt FR fc);
          [ exact AOK | exact ROOM | exact TR | exact OSR | exact XFR | exact FRM | exact INhb | exact HBS | exact RBH | exact NHB
          | exact RBR | exact APhb | exact LENn | exact NR | exact FBI | exact SRC | exact K3 | exact STR3 | exact BP3 | exact MI3 ].
      +  
        destruct CASE as (Ed9 & Ea0 & V3 & CH3 & SCR3 & HP3 & LR3). subst d9 w0'.
        assert (K3 : s8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dT st9 m3 cT).
        { split.
          { exists LBL2.
            split; [exact V3|]. split; [exact REL2k|]. split; [exact WF2|]. split; [exact CH3|]. split; [exact SCR3|].
            split; [exact HP3|]. split; [exact CBK3|]. split; [exact LR3|]. split; [exact AEF3|]. split; [exact SO3|].
            split; [exact PAY3|]. split; [exact CFG3|]. split; [exact IB12|]. split; [exact IB22|]. split; [exact IB32|].
            split; [exact ERR3|]. split; [exact UP3|]. split; [exact UR3|]. split; [exact SYS3|]. split; [exact SB3|].
            split; [exact MI3|]. split; [exact ST3F|]. split; [exact AUX3|].
            first [ exact GZR2
                  | split;
                    [ exact GZR2
                    | destruct ASTR2 as (saK & CK & AOKK); exists saK; split; [| exact AOKK];
                      eapply PSpPres.rpres_rw_cells; [exact RP3| exact CK| |];
                      replace (Z.of_nat (cells_size [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity);
                      [ unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; right; left; unfold S_SC_ASTR; cbn; lia
                      | intros a Ha Xa; unfold zinl_mallocO_r2.vwin_al in Xa; unfold S_SC_ASTR in Ha; cbn in Ha;
                        clear - Ha Xa ALO ARS AL EVO; lia ] ] ]. }
          split; [exact PA2|]. split; [exact PH2|]. split; [exact PT2|]. split; [exact PBk2|]. split; [exact DI2|]. split; [exact MF2|].
          split; [exact BLK2|]. split; [exact SLT2|]. split; [exact NTH2|]. split; [exact PWSL2|]. split; [exact PVR2|].
          split; [exact HNR2|]. split; [exact USED2|]. split; [exact RWR2|]. split; [exact INhb|]. split; [exact HBS|].
          split; [exact BD3| exact PRA3]. }
        eapply (t8_zbback _ 0 n m3 FR fc); [lia| lia| | intros X; exfalso; apply X; reflexivity| intros X; exfalso; apply X; reflexivity].
        intros _. apply evt_done.
        unfold s8_N_stmt, s8_ms in NAME.
        eapply (NAME F d dT m m3 st9 cT sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc None hb hb 0 FR fc);
          [ exact AOK | exact ROOM | exact K3 | exact STR3 | exact TR | exact OSR | exact XFR | reflexivity
          | intros X; exfalso; apply X; reflexivity | exact FRM ].
  Qed.
End S8E.
