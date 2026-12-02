(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP RMallocE TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_hnO PA_model PA_zsite USpPres A26_sim A26_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm H_u16 H_take H_stage.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U_take_SU U_take_SU_proof F_memcpy.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_flag_spec_r2_proof zalloc_siteA_r2 dsl_zalloc_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_flag_spec_r2.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepPin_r2 HdNew_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A08_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_A08_stages.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A08_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_A08_NC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Lemma flagD_steps8E : forall d : DS, d_steps (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD d)) = d_steps d.
Proof.
  intros d. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flag_refill.
  destruct (d_nbits d =? 0).
  - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep d) as (pc & rng & E & _). destruct (A26D.u8D d) as [bb d1]. cbn [fst snd] in E |- *.
    subst d1. destruct d; reflexivity.
  - destruct d; reflexivity.
Qed.
Lemma prstep_steps8E : forall d d' : DS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d d' -> d_steps d' = d_steps d.
Proof. intros d d' (pc & rng & E & _). subst d'. destruct d; reflexivity. Qed.

 
Lemma take_w_range8E : forall v payload cap, 0 <= cap -> mv_pc v <= mv_frame_end v ->
  0 <= take_w v payload cap /\ u16_pc v payload + take_w v payload cap <= mv_frame_end v /\ take_w v payload cap <= cap.
Proof.
  intros v payload cap Hc LE. pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) LE) as [R B].
  unfold take_w, u16_val, u16_pc in *. pose proof (Z.mod_pos_bound (fst (u16_fun (mv_frame_end v) payload (mv_pc v))) (cap + 1) ltac:(lia)).
  destruct (Z.ltb_spec (snd (u16_fun (mv_frame_end v) payload (mv_pc v))) (mv_frame_end v)); lia.
Qed.

Local Ltac gzt8 := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.

 
Lemma flag_ok8E : forall (hp : option DslZlibS.zobj -> Z -> Prop) (PAY CFG : Z) (d : DS) (c : vmc),
  vm_rel hp PAY CFG d c -> vm_wf d -> flag_ok c.
Proof.
  intros hp PAY CFG d c REL WF.
  assert (EBN : mv_bits c = d_bits d /\ mv_nbits c = d_nbits d).
  { pose proof REL as RR. unfold vm_rel in RR. repeat match type of RR with _ /\ _ /\ _ => destruct RR as [_ RR] end. exact RR. }
  destruct EBN as [EBT ENB]. unfold flag_ok. rewrite EBT, ENB. split; [exact (vw_bits _ WF)| exact (vw_nbits _ WF)].
Qed.

Section SU8E.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis ZALLOC : forall librep' : mem -> DS -> list Z -> list block -> list block -> Prop,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.zalloc_siteA_r2.zalloc_siteA_r2_stmt librep' hp.
  Hypothesis RME : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocE.rmalloc_stmt_e.
  Hypothesis TW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_iface.towrite_stmt.

  #[local] Abbreviation ZG := dsl_zalloc_spec_r2.zgrant.
  #[local] Abbreviation ZC := zalloc_siteA_r2.zgrow_c.

   
  Lemma su8E_tail : su8_N_stmt librep hp ->
    forall (F : actxSU) (d dT : DS) (m m4 : mem) (st9 : PState) (cT : vmc) (sv : list word) (LA0 pre : list block) (b : DS)
      (slot : N) (hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z) (text : bool) (time : Z) (os xf : N) (hcrc : bool)
      (hb : block) (p : bptr) (A n : Z) (lt : list Z) (FR : bvmap 5 word) (fc : bv 32)
      (v1 v5 v6 v7 v9 v10 v11 v12 v13 v14 v15 v16 v17 v21 x23 x24 x25 x26 x27 v28 v29 v30 v31 : word),
    suactx_ok F -> arm_room d -> 0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N -> frm0 fc ->
    In hb pre -> blk_size hb = 96 -> rblock_range (blk_addr hb) (blk_size hb) -> ((p, A, 16 + n) : block) <> hb ->
    Z.of_nat (length lt) = n -> 0 <= n <= 256 -> bytes_ok lt ->
    su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb ((p, A, 16 + n) :: pre) (ZG dT p (16 + n)) st9 m4 (ZC cT A (16 + n)) ->
    su8_struct m4 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0 ->
    rw_cells psegsUS m4 (A + 16) [CB (length lt) (map (fun v => Z_to_bv 8 v) lt)] ->
    rw_cells psegsUS m4 (ac_sp F - 352 + 80) [C8 (Z_to_bv 64 n)] -> mem_inv psegsUS m4 ->
    evt psegsUS (fun ms' => implM psegsUS (HT8.hdr_name8 raw_malloc ps_so set_so_ps slot hnv ds1 z1 hn1 rw text time os xf hcrc
                                            (Some lt) (ZG dT p (16 + n))) st9
                              (arm_postSU librep hp F 8%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR v1 (Z_to_bv 64 (ac_sp F - 352)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) v5 v6 v7 (Z_to_bv 64 (ac_sp F + SU_V_OFF))
               v9 v10 v11 v12 v13 v14 v15 v16 v17 (Z_to_bv 64 rw) (Z_to_bv 64 pv) (Z_to_bv 64 (blk_addr hb + 16)) v21
               (Z_to_bv 64 (A + 16)) x23 x24 x25 x26 x27 v28 v29 v30 v31)
           FR (Z_to_bv 64 SU8_EXDONE) fc None m4 (seg_rom psegsUS)).
  Proof using LR_FRAME.
    intros NAME F d dT m m4 st9 cT sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc hb p A n lt FR fc
           v1 v5 v6 v7 v9 v10 v11 v12 v13 v14 v15 v16 v17 v21 x23 x24 x25 x26 x27 v28 v29 v30 v31
           AOK ROOM TR OSR XFR FRM INhb HBS RBH NHB LENn NR FBI K4 STR4 BUF4 OC4 MI4.
    set (eb := (p, A, 16 + n) : block) in *.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *.
    pose proof RBH as (RH1 & RH2 & RH3 & RH4 & RH5). rewrite HBS in RH3, RH4, RH5.
    pose proof K4 as ((LBL4 & _ & _ & _ & _ & _ & HP4 & _) & _).
    destruct STR4 as (S41 & S42 & S43 & S44).
    change [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4);
            C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]
      with ([C8 (Z_to_bv 64 0)] ++ [C4 (Z_to_bv 64 0)] ++ [C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
            CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]) in S42.
    apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in S42 as [S42a S42].
    apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in S42 as [S42b S42c].
    cbn [cells_size csize Nat.add] in S42b, S42c.
    replace (blk_addr hb + 40 + Z.of_nat 8) with (blk_addr hb + 16 + 32) in S42b by lia.
    replace (blk_addr hb + 40 + Z.of_nat 8 + Z.of_nat 4) with (blk_addr hb + 52) in S42c by lia.
    replace (blk_addr hb + 40) with (blk_addr hb + 16 + 24) in S42a by lia.
    eapply (su8_s14 _ (ac_sp F - 352) (blk_addr hb + 16) n (Z_to_bv 64 0) (Z_to_bv 64 0) m4 FR fc);
      [ lia | lia | lia | lia | lia | clear - RH2; Z.div_mod_to_equations; lia | exact MI4 | exact OC4 | exact S42a | exact S42b | ].
    intros m5 MU5 WM5 MI5 C5a C5b. apply evt_done.
    pose proof (munch_join8 (blk_addr hb + 16 + 24) (blk_addr hb + 16 + 32) (blk_addr hb + 16 + 36) m4 m5 ltac:(lia) MU5) as MU5'.
    assert (K5 : su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb (eb :: pre) (ZG dT p (16 + n)) st9 m5 (ZC cT A (16 + n))).
    { eapply (SU_A08_lib.su8K_storeH librep hp LR_FRAME F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb (eb :: pre) _ st9 m4 m5 _ hb
                (blk_addr hb + 16 + 24) (blk_addr hb + 16 + 36));
        [ exact AOK | exact K4 | right; exact INhb | lia | lia | lia | lia | exact MU5' | exact WM5 | exact MI5 ]. }
    assert (XL : xlen8 (Some lt) = n) by (cbv beta iota delta [xlen8 ZIface.zlength Prelim.zlength]; lia).
    assert (STR5 : su8_struct m5 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlen8 (Some lt))
                     (if hcrc then 1 else 0) (A + 16) 0 0).
    { rewrite XL.
      split; [eapply rw_cells_transport; [exact S41| exact MU5'| exact WM5| cbn; lia]|].
      split.
      { change [C8 (Z_to_bv 64 (A + 16)); C4 (Z_to_bv 64 n); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
                CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]
          with ([C8 (Z_to_bv 64 (A + 16))] ++ [C4 (Z_to_bv 64 n)] ++ [C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
                CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]).
        apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split.
        - replace (blk_addr hb + 40) with (blk_addr hb + 16 + 24) by lia. exact C5a.
        - apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split.
          + cbn [cells_size csize Nat.add]. replace (blk_addr hb + 40 + Z.of_nat 8) with (blk_addr hb + 16 + 32) by lia. exact C5b.
          + cbn [cells_size csize Nat.add]. replace (blk_addr hb + 40 + Z.of_nat 8 + Z.of_nat 4) with (blk_addr hb + 52) by lia.
            eapply rw_cells_transport; [exact S42c| exact MU5'| exact WM5| cbn; lia]. }
      split; [eapply rw_cells_transport; [exact S43| exact MU5'| exact WM5| cbn; lia]|].
      eapply rw_cells_transport; [exact S44| exact MU5'| exact WM5| cbn; lia]. }
    assert (HBN5 : hbufO m5 (eb :: pre) (Some lt) eb (A + 16)).
    { eapply (hbuf_store st9 (ac_lb F) (eb :: pre) LA0 LBL4 m4 m5 (Some lt) eb (A + 16) hb (blk_addr hb + 16 + 24) (blk_addr hb + 16 + 36));
        [ exact HP4 | right; exact INhb | intros _; exact NHB | lia | lia | exact MU5' | exact WM5 | ].
      unfold hbufO. split; [left; reflexivity|]. split; [reflexivity|].
      split; [cbn; lia|]. split; [exact BUF4|]. split; [exact FBI| lia]. }
    eapply (NAME F d (ZG dT p (16 + n)) m m5 st9 (ZC cT A (16 + n)) sv LA0 (eb :: pre) b
              slot hnv ds1 z1 hn1 rw pv text time os xf hcrc (Some lt) hb eb (A + 16) FR fc);
      [ exact AOK | exact ROOM | exact K5 | exact STR5 | exact TR | exact OSR | exact XFR | exact HBN5 | intros _; exact NHB | exact FRM ].
  Qed.

   
  Lemma su8E_copy : su8_N_stmt librep hp ->
    forall (F : actxSU) (d dT : DS) (m m3 : mem) (st9 : PState) (cT : vmc) (sv : list word) (LA0 pre : list block) (b : DS)
      (slot : N) (hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z) (text : bool) (time : Z) (os xf : N) (hcrc : bool)
      (hb : block) (p : bptr) (A n tp : Z) (lt : list Z) (FR : bvmap 5 word) (fc : bv 32)
      (u0 u1 u2 w1 w2 w3 w4 w5 w6 w7 x22 x23 x24 x25 x26 x27 u3 u4 u5 u6 : word),
    suactx_ok F -> arm_room d -> 0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N -> frm0 fc ->
    In hb pre -> blk_size hb = 96 -> rblock_range (blk_addr hb) (blk_size hb) -> ((p, A, 16 + n) : block) <> hb ->
    rblock_range A (16 + n) -> blk_addr hb + blk_size hb <= A \/ A + (16 + n) <= blk_addr hb ->
    Z.of_nat (length lt) = n -> 0 <= n <= 256 -> bytes_ok lt ->
    (0 < n -> 0 <= tp < 2^64 /\ (tp + n <= A + 16 \/ A + 16 + n <= tp) /\ bytes_at psegsUS m3 tp (to_bytes lt)) ->
    su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb ((p, A, 16 + n) :: pre) (ZG dT p (16 + n)) st9 m3 (ZC cT A (16 + n)) ->
    su8_struct m3 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0 ->
    rw_cells psegsUS m3 (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
    rw_cells psegsUS m3 (ac_sp F - 352 + 80) [C8 (Z_to_bv 64 n)] -> mem_inv psegsUS m3 ->
    evt psegsUS (fun ms' => implM psegsUS (HT8.hdr_name8 raw_malloc ps_so set_so_ps slot hnv ds1 z1 hn1 rw text time os xf hcrc
                                            (Some lt) (ZG dT p (16 + n))) st9
                              (arm_postSU librep hp F 8%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR (Z_to_bv 64 SU8_RET_ZA2) (Z_to_bv 64 (ac_sp F - 352)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) u0 u1 u2
               (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 n) (Z_to_bv 64 (A + 16)) w1 w2 w3 w4 w5 w6 w7
               (Z_to_bv 64 rw) (Z_to_bv 64 pv) (Z_to_bv 64 (blk_addr hb + 16)) (Z_to_bv 64 tp) x22 x23 x24 x25 x26 x27 u3 u4 u5 u6)
           FR (Z_to_bv 64 SU8_RET_ZA2) fc None m3 (seg_rom psegsUS)).
  Proof using LR_FRAME.
    intros NAME F d dT m m3 st9 cT sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc hb p A n tp lt FR fc
           u0 u1 u2 w1 w2 w3 w4 w5 w6 w7 x22 x23 x24 x25 x26 x27 u3 u4 u5 u6
           AOK ROOM TR OSR XFR FRM INhb HBS RBH NHB RBR APhb LENn NR FBI SRC K3 STR3 BP3 OC3 MI3.
    set (eb := (p, A, 16 + n) : block) in *.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *.
    pose proof RBR as (RA1 & RA2 & RA3 & RA4 & RA5).
    eapply (su8_s13 _ (A + 16) n m3 FR fc); [lia| lia| | |].
    - intros Q0. exfalso. lia.
    - intros _ N0.
      eapply (su8E_tail NAME F d dT m m3 st9 cT sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc hb p A n lt FR fc);
        [ exact AOK | exact ROOM | exact TR | exact OSR | exact XFR | exact FRM | exact INhb | exact HBS | exact RBH | exact NHB
        | exact LENn | exact NR | exact FBI | exact K3 | exact STR3 | | exact OC3 | exact MI3 ].
      assert (LT0 : length lt = 0%nat) by (clear - LENn N0; lia).
      apply length_zero_iff_nil in LT0. rewrite LT0. cbn [length map].
      replace (Z.to_nat n) with 0%nat in BP3 by (clear - N0; lia). cbn [repeat] in BP3. exact BP3.
    - intros _ NN0.
      destruct (SRC ltac:(clear - NN0 NR; lia)) as (TPR & SEP & SRC3).
      assert (QR : 0 <= A + 16 < 2^64) by (clear - RA1 RA4 AL AH NR; lia).
      assert (NR' : 0 <= n < 2^64) by (clear - NR; lia).
      eapply evt_cut.
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.F_memcpy.memcpy_spec with (src := to_bytes lt) (junk := repeat (Z_to_bv 8 0) (Z.to_nat n));
          rewrite ?(unsigned_lit _ QR), ?(unsigned_lit _ NR'), ?(unsigned_lit _ TPR);
          [ exact SRC3 | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length; clear - LENn NR; lia | exact BP3 | exact SEP | exact MI3 ]. }
      cbv beta. intros ms' PO. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.F_memcpy.memcpy_post in PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m4 & -> & MU4 & WM4 & MI4
                      & DST4 & SRC4).
      rewrite ?(unsigned_lit _ QR), ?(unsigned_lit _ NR') in MU4, DST4.
      rewrite (ret_pc_even SU8_EXDONE) by (unfold SU8_EXDONE; cbn; lia).
      assert (K4 : su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb (eb :: pre) (ZG dT p (16 + n)) st9 m4 (ZC cT A (16 + n))).
      { eapply (SU_A08_lib.su8K_storeH librep hp LR_FRAME F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb (eb :: pre) _ st9 m3 m4 _ eb
                  (A + 16) (A + 16 + n));
          [ exact AOK | exact K3 | left; reflexivity | cbn; clear - NR; lia | cbn; clear; lia | clear - NR; lia | cbn; clear; lia
          | exact MU4 | exact WM4 | exact MI4 ]. }
      assert (STR4 : su8_struct m4 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0).
      { eapply su8_struct_keep; [exact HBS| exact STR3|]. intros A0 cs RC H1 H2.
        eapply rw_cells_transport; [exact RC| exact MU4| exact WM4|]. cbn [disjoint_from]. split; [clear - APhb H1 H2; lia| exact I]. }
      assert (OC4 : rw_cells psegsUS m4 (ac_sp F - 352 + 80) [C8 (Z_to_bv 64 n)]).
      { eapply rw_cells_transport; [exact OC3| exact MU4| exact WM4|]. cbn [disjoint_from cells_size csize].
        split; [clear - RA4 AL ALO ARS NR; lia| exact I]. }
      assert (BUF4 : rw_cells psegsUS m4 (A + 16) [CB (length lt) (map (fun v => Z_to_bv 8 v) lt)]).
      { replace (length lt) with (Z.to_nat n) by (clear - LENn; lia). exact DST4. }
      eapply (su8E_tail NAME F d dT m m4 st9 cT sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc hb p A n lt FR fc);
        [ exact AOK | exact ROOM | exact TR | exact OSR | exact XFR | exact FRM | exact INhb | exact HBS | exact RBH | exact NHB
        | exact LENn | exact NR | exact FBI | exact K4 | exact STR4 | exact BUF4 | exact OC4 | exact MI4 ].
  Qed.

  Theorem su8_E_of_N : su8_N_stmt librep hp -> su8_E_stmt librep hp.
  Proof using LR_FRAME ZALLOC RME TW.
    intros NAME. unfold su8_E_stmt.
    intros F d dC m mC st cC sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc hb FR fc
           x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AOK ROOM K STR TR OSR XFR FRM.
    pose proof K as ((LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZB)
                     & PA & PH & PT & PB & DI & MF & BLK & SLT & NTH & PWSL & PVR & HNR & USED & RWR & INhb & HBS & BD & PRA).
    lazymatch type of GZB with _ /\ _ => destruct GZB as [GZB ASTRm_GZB] | _ => idtac end.    
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.SU_V_OFF_val as EVO.
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *.
    pose proof (SU_A15_lib.u8_pre_ofSU hp F dC st mC cC (pre ++ LA0) LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    set (P := to_bytes (d_prog dC)) in *.
     
    unfold HT8.hdr_extra8.
    eapply (SU_A15_lib.implMD_run_bindSU DslPrimD.dsl_flag OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD); [intros st0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dsl_flag_run|]. cbv beta.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flag_sim hp (ac_pay F) (ac_cfg F) dC cC REL WF) as (FV & FREL & FWF & FKEEP). fold P in FV, FREL.
    pose proof FKEEP as (F_pg & F_cf & F_fe & F_h & F_t & F_ar & F_bl & F_sc & F_an & _).
    assert (FVR : 0 <= flag_val cC P <= 1) by (rewrite <- FV; destruct (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD dC)); cbn; lia).
    destruct (stk_split _ _ _ (ac_sp F - 352) _ ST ltac:(lia)) as [STlo SThi].
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. unfold su8_ms.
    eapply evt_cut.
    { eapply (dsl_flag_spec_r2_proof.dsl_flag_spec_r2 (ac_sp F - 352) (ac_sp F + SU_V_OFF) cC P (ac_lo F) mC FR fc).
      - exact V.
      - unfold u8ro. rewrite E1. exact PAY.
      - exact MEMI.
      - exact PRE.
      - exact (flag_ok8E hp _ _ dC cC REL WF).
      - exact STlo.
      - lia.
      - lia.
      - pose proof PRE as (_ & _ & _ & _ & PL & _). unfold P in PL. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length in PL.
        rewrite E1, <- PL. unfold zlength in PTOP. lia. }
    cbv beta. intros ms' PO. unfold dsl_flag_spec_r2.dsl_flag_post in PO.
    destruct PO as (x1' & x11' & x12' & x13' & m1 & -> & MU1 & WM1 & MI1 & V1 & U1 & ST1).
    rewrite (ret_pc_even SU8_RET_FL3) by (unfold SU8_RET_FL3; cbn; lia).
    set (dF := snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD dC)) in *. set (c1 := flag_vmc cC P) in *.
    assert (PCFE : d_pc dC <= d_fe dC) by (pose proof (vw_cur _ WF) as X; lia).
     
    assert (ST1F : stk psegsUS m1 (ac_lo F) (ac_sp F)).
    { eapply stk_merge; [exact ST1| | lia].
      eapply stk_transport_disjoint; [exact SThi| exact MU1| exact WM1|]. cbn [disjoint_from]. repeat split; try exact I; lia. }
    assert (CW1 : SU_A08_lib.su8_callW F [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24);
                                         (ac_sp F + SU_V_OFF + 576, ac_sp F + SU_V_OFF + 584); (ac_sp F - 352 - 16, ac_sp F - 352)]).
    { unfold SU_A08_lib.su8_callW, VSIZE. constructor; [right; left; cbn; lia|]. constructor; [right; left; cbn; lia|].
      constructor; [left; cbn; lia| constructor]. }
    assert (K1 : su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dF st m1 c1).
    { eapply (SU_A08_lib.su8K_callV librep hp LR_FRAME F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC dF st mC m1 cC c1 _
                AOK K MU1 WM1 CW1 MI1 ST1F V1 FREL FWF);
        [ reflexivity | reflexivity | exact F_ar | exact F_h | exact F_t | exact F_bl | exact F_pg | exact F_cf | exact F_sc | exact F_an
        | apply flagD_steps8E | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD_dinv dC DI) | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD_mf dC PCFE) ]. }
    assert (STR1 : su8_struct m1 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0)
      by exact (SU_A08_lib.su8_struct_callV librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC m1 cC _
                  _ _ _ _ _ _ _ _ _ AOK K STR MU1 WM1 CW1).
     
    pose proof K1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BD1 & _).
    destruct BD1 as ((w0 & j1 & w80 & j2 & j3 & B0 & _) & _).
    assert (C80 : rw_cells psegsUS m1 (ac_sp F - 352 + 80) [C8 w80]).
    { change [C8 w0; CB 72 j1; C8 w80; CB 40 j2] with ([C8 w0; CB 72 j1] ++ [C8 w80] ++ [CB 40 j2]) in B0.
      apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in B0 as [_ B0]. apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in B0 as [B0 _].
      cbn [cells_size csize Nat.add] in B0. change (Z.of_nat 80) with 80 in B0. exact B0. }
     
    eapply (su8_s11 _ (ac_sp F - 352) (flag_val cC P) w80 m1 FR fc);
      [ lia | lia | clear - A16; Z.div_mod_to_equations; lia | lia | exact MI1 | exact C80 | | ].
    -  
      intros FZ.
      assert (FF : fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD dC) = false)
        by (revert FV; destruct (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD dC)); intros FV; [cbn in FV; lia| reflexivity]).
      apply evt_done. rewrite FF. cbv beta iota.
      eapply (SU_A15_lib.implMD_run_bindSU _ (fun d0 : DS => (@None (list Z), d0))); [intros st0; reflexivity|]. cbv beta. cbn [fst snd].
      eapply (NAME F d dF m m1 st c1 sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc None hb hb 0 FR fc);
        [ exact AOK | exact ROOM | exact K1 | exact STR1 | exact TR | exact OSR | exact XFR | reflexivity
        | intros X; exfalso; apply X; reflexivity | exact FRM ].
    -  
      intros FNZ m1s MU1s WM1s MI1s C0.
      assert (FT : fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD dC) = true)
        by (revert FV; destruct (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD dC)); intros FV; [reflexivity| cbn in FV; lia]).
      apply evt_done. rewrite FT. cbv beta iota.
      assert (ST1s : stk psegsUS m1s (ac_lo F) (ac_sp F)).
      { eapply (SU_A15_lib.stk_store_cellSU m1 m1s (ac_lo F) (ac_sp F) (ac_sp F - 352 + 80) [C8 (Z_to_bv 64 0)]
                  [(ac_sp F - 352 + 80, ac_sp F - 352 + 88)]);
          [exact ST1F| lia| cbn; lia| exact MU1s| exact WM1s| cbn; split; [lia| exact I]| cbn; split; [lia| exact I]| exact C0]. }
      assert (V1s : VAT psegsUS m1s (ac_sp F + SU_V_OFF) c1).
      { unfold VAT in *. eapply rw_cells_transport; [exact V1| exact MU1s| exact WM1s| rewrite VmCells.vcells_size; cbn; split; [lia| exact I]]. }
      assert (CW1s : SU_A08_lib.su8_callW F [(ac_sp F - 352 + 80, ac_sp F - 352 + 88)]).
      { unfold SU_A08_lib.su8_callW. constructor; [right; right; left; cbn; lia| constructor]. }
      assert (PCF1 : d_pc dF <= d_fe dF) by (pose proof (vw_cur _ FWF) as X; lia).
      assert (DIF : dinv dF) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD_dinv dC DI).
      assert (K1s : su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dF st m1s c1).
      { eapply (SU_A08_lib.su8K_callV librep hp LR_FRAME F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dF dF st m1 m1s c1 c1 _
                  AOK K1 MU1s WM1s CW1s MI1s ST1s V1s FREL FWF);
          try reflexivity; [exact DIF| exact (mf_refl 0 dF ltac:(lia) PCF1)]. }
      assert (STR1s : su8_struct m1s (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0)
        by exact (SU_A08_lib.su8_struct_callV librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dF st m1 m1s c1 _
                    _ _ _ _ _ _ _ _ _ AOK K1 STR1 MU1s WM1s CW1s).
       
      apply SU_A15_lib.implMD_bind_cpsSU.
      eapply (SU_A15_lib.implMD_run_bindSU (DslPrimD.dsl_take DslZlib.Lz 256%N) (A26D.takeD 256%N)); [intros st0; apply A26D.dsl_take_run|].
      pose proof K1s as ((LBLs & Vs & RELs & WFs & CHs & SCRs & HPs & CBKs & LRs & AEFs & SOs & PAYs & CFGs & IB1s & IB2s & IB3s
                          & ERRs & UPs & URs & SYSs & SBs & MEMIs & STs & AUXs & GZBs) & _).
      lazymatch type of GZBs with _ /\ _ => destruct GZBs as [GZBs ASTRm_GZBs] | _ => idtac end.    
      pose proof (SU_A15_lib.u8_pre_ofSU hp F dF st m1s c1 (pre ++ LA0) LBLs AOK Vs RELs WFs CHs HPs IB1s IB2s IB3s)
        as (WFC1 & PRE1 & PPOS1 & PTOP1).
      pose proof RELs as (E1s & _).
      set (P1 := to_bytes (d_prog dF)) in *.
      pose proof (A26_sim.take_sim hp (ac_pay F) (ac_cfg F) 256%N dF c1 RELs WFs ltac:(cbn; lia)) as (TSB & TSR & TSW & TSK).
      pose proof (A26_model.takeD_prstep 256%N dF) as PS.
      pose proof (A26_model.takeD_bytes 256%N dF (vw_prog _ WFs)) as FBI.
      set (lt := fst (A26D.takeD 256%N dF)) in *. set (dT := snd (A26D.takeD 256%N dF)) in *.
      assert (MFT : mf 0 dF dT) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf; [exact PS| exact PCF1]).
      assert (DIT : dinv dT) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv; [exact PS| exact PCF1| exact DIF]).
       
      pose proof PRE1 as (_ & _ & _ & _ & PL1 & PCFEc1 & FEPL1 & _).
      assert (ZPL1 : zlength (d_prog dF) = mv_prog_len c1).
      { unfold P1 in PL1. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length in PL1. unfold zlength. exact PL1. }
      assert (PLO1 : mv_prog c1 + mv_prog_len c1 <= ac_lo F) by (rewrite E1s, <- ZPL1; lia).
      destruct (stk_split _ _ _ (ac_sp F - 352) _ ST1s ltac:(lia)) as [ST1lo ST1hi].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply evt_cut.
      { eapply (U_take_SU_proof.U_dsl_take_SU_proof (ac_sp F - 352) (ac_sp F + SU_V_OFF) (ac_sp F - 352 + 80) c1 P1 256 (ac_lo F)
                  (Z_to_bv 64 0) m1s FR fc);
          [ exact V1s | unfold u8ro; rewrite E1s; exact PAYs | exact MI1s | exact PRE1 | lia | exact C0
          | clear - A16; Z.div_mod_to_equations; lia | left; lia | right; lia | right; lia | exact ST1lo | lia | lia | exact PLO1 ]. }
      cbv beta. intros ms' PO. unfold U_take_SU.U_dsl_take_SU_post in PO.
      destruct PO as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & OC2).
      rewrite (ret_pc_even SU8_RET_TAKE) by (unfold SU8_RET_TAKE; cbn; lia).
      lazymatch type of V2 with VAT _ _ _ ?c => set (cT := c) in * end.
      lazymatch type of OC2 with rw_cells _ _ _ [C8 (Z_to_bv 64 ?w)] => set (n := w) in * end.
      assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) dT cT) by exact TSR.
      assert (NR : 0 <= n <= 256).
      { unfold n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_take.take_w. cbv zeta.
        match goal with |- context [if ?a <? ?c then _ else _] => destruct (Z.ltb_spec a c) end; [| lia].
        match goal with |- context [?x mod (256 + 1)] => pose proof (Z.mod_pos_bound x (256 + 1) ltac:(lia)) end. lia. }
      assert (ST2F : stk psegsUS m2 (ac_lo F) (ac_sp F)).
      { eapply stk_merge; [exact ST2| | lia].
        eapply (SU_A15_lib.stk_store_cellSU m1s m2 (ac_sp F - 352) (ac_sp F) (ac_sp F - 352 + 80) [C8 (Z_to_bv 64 n)]
                  [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - 352 + 80, ac_sp F - 352 + 80 + 8);
                   (ac_sp F - 352 - 48, ac_sp F - 352)]);
          [ exact ST1hi | lia | cbn; lia | exact MU2 | exact WM2
          | cbn [disjoint_from]; repeat split; try exact I; lia
          | cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; lia | exact OC2 ]. }
      assert (CW2 : SU_A08_lib.su8_callW F [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - 352 + 80, ac_sp F - 352 + 80 + 8);
                                            (ac_sp F - 352 - 48, ac_sp F - 352)]).
      { unfold SU_A08_lib.su8_callW, VSIZE. constructor; [right; left; cbn; lia|]. constructor; [right; right; left; cbn; lia|].
        constructor; [left; cbn; lia| constructor]. }
      pose proof TSK as (K_pg & K_cf & K_fe & K_h & K_t & K_ar & K_bl & K_sc & K_an & _).
      assert (K2 : su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dT st m2 cT).
      { eapply (SU_A08_lib.su8K_callV librep hp LR_FRAME F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dF dT st m1s m2 c1 cT _
                  AOK K1s MU2 WM2 CW2 MI2 ST2F V2 REL2 TSW);
          [ reflexivity | reflexivity | exact K_ar | exact K_h | exact K_t | exact K_bl | exact K_pg | exact K_cf | exact K_sc | exact K_an
          | exact (prstep_steps8E _ _ PS) | exact DIT | exact MFT ]. }
      assert (STR2 : su8_struct m2 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0)
        by exact (SU_A08_lib.su8_struct_callV librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dF st m1s m2 c1 _
                    _ _ _ _ _ _ _ _ _ AOK K1s STR1s MU2 WM2 CW2).
       
      eapply (su8_s12 _ (ac_sp F - 352) n m2 FR fc); [lia| lia| lia| exact OC2| |].
      { intros BIG. exfalso. lia. }
      intros SM. apply evt_done.
       
       
      pose proof (wf_pc c1 WFC1) as Rpc. unfold zu64 in Rpc.
      pose proof (take_w_range8E c1 P1 256 ltac:(lia) PCFEc1) as (TW0 & TW1 & TW2). fold n in TW0, TW1, TW2.
      pose proof (u16_bounds (mv_frame_end c1) P1 (mv_pc c1) PCFEc1) as [U16R PC1R].
      change (snd (u16_fun (mv_frame_end c1) P1 (mv_pc c1))) with (u16_pc c1 P1) in PC1R.
      unfold H_stage.take_src in TSB. cbn [fst snd] in TSB. change (Z.of_N 256) with 256 in TSB. fold n in TSB.
      assert (LENn : Z.of_nat (length lt) = n).
      { pose proof (f_equal (@length _) TSB) as SL. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length, length_firstn, length_skipn in SL.
        cbv delta [DslBytes.byte] in SL |- *. fold P1 in SL. fold n in SL.
        clear - SL TW0 TW1 FEPL1 PL1 PC1R Rpc. lia. }
      assert (SLICE2 : 0 < n ->
                ac_pay F <= U_take_SU.take_ptrSU c1 P1 /\ U_take_SU.take_ptrSU c1 P1 + n <= ac_pay F + zlength (d_prog dF)
                /\ bytes_at psegsUS m2 (U_take_SU.take_ptrSU c1 P1) (to_bytes lt)).
      { intros POS.
        assert (TWE0 : mv_frame_end c1 <= u16_pc c1 P1 -> n = 0)
          by (intros GE; unfold n, take_w; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
        destruct (Z_lt_ge_dec (u16_pc c1 P1) (mv_frame_end c1)) as [LT|GE];
          [| rewrite (TWE0 ltac:(clear - GE; lia)) in POS; clear - POS; lia].
        assert (TPE : U_take_SU.take_ptrSU c1 P1 = mv_prog c1 + u16_pc c1 P1)
          by (unfold U_take_SU.take_ptrSU; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
        rewrite TPE, E1s.
        split; [clear - PC1R Rpc; lia|]. split; [rewrite ZPL1; clear - TW1 FEPL1; lia|].
        rewrite TSB. unfold u8ro in PB2.
        pose proof (bytes_at_skipn m2 (mv_prog c1) P1 (Z.to_nat (u16_pc c1 P1)) PB2) as SK1.
        replace (Z.of_nat (Nat.min (Z.to_nat (u16_pc c1 P1)) (length P1))) with (u16_pc c1 P1) in SK1
          by (clear - PC1R Rpc FEPL1 PL1; lia).
        rewrite E1s in SK1. apply bytes_at_firstn. exact SK1. }
      unfold DslPrimD.dsl_dup. cbv beta zeta.
      lazymatch goal with |- implM _ ((if ?g then _ else _) _) _ _ _ => replace g with false end.
      2:{ symmetry. change (DslState.DSL_BUF_MAX DslZlib.Lz) with 65536%N. rewrite lengthN_length.
          apply orb_false_iff; split; [apply orb_false_iff; split|]; apply N.ltb_ge; lia. }
      cbv iota.
      replace (lengthN lt + 0)%N with (Z.to_N n) by (rewrite lengthN_length; lia).
      assert (EL : map byte_of lt ++ repeatN 0 0 = lt) by (rewrite (DslPrimD.map_byte_of_id lt FBI); apply app_nil_r).
      rewrite EL.
      pose proof K2 as ((LBL2 & V2k & REL2k & WF2 & CH2 & SCR2 & HP2 & CBK2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                         & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2k & AUX2 & GZB2)
                        & PA2 & PH2 & PT2 & PBk2 & DI2 & MF2 & BLK2 & SLT2 & NTH2 & PWSL2 & PVR2 & HNR2 & USED2 & RWR2 & _ & _ & BD2 & PRA2).
      lazymatch type of GZB2 with _ /\ _ => destruct GZB2 as [GZB2 ASTRm_GZB2] | _ => idtac end.    
      destruct (stk_split _ _ _ (ac_sp F - 352) _ ST2k ltac:(lia)) as [ST2lo ST2hi].
      assert (ZST : (dsl_zalloc_spec_r2.ZALLOC_STACK <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ZST.
      assert (PCT : d_pc dT <= d_fe dT) by (pose proof (vw_cur _ TSW) as X; lia).
       
      eapply implMD_bind.
      { pose proof (ZALLOC (librepPin librep LA0 b) (pin_frame librep LA0 b LR_FRAME) (pin_vm librep LA0 b) (pin_arena librep LA0 b)
                      RME TW) as ZS.
        unfold zalloc_siteA_r2.zalloc_siteA_r2_body in ZS.
        eapply (ZS F dT st m2 cT (pre ++ LA0) LBL2 (ac_sp F - 352) n FR fc);
          [ exact AOK | exact V2k | exact REL2k | exact WF2 | exact CH2 | exact SCR2 | exact HP2 | exact CBK2 | exact LR2 | exact AEF2
          | exact SO2 | exact PAY2 | exact CFG2 | exact IB12 | exact IB22 | exact IB32 | exact ERR2 | exact UP2 | exact UR2 | exact SYS2
          | exact SB2 | exact MEMI2 | exact AUX2 | exact ST2lo | lia | unfold SU_DS_FRAME; lia | clear - A16; Z.div_mod_to_equations; lia
          | lia | exact FRM ]. }
      intros ok d9 st9 ms9 PO. cbv beta. apply implMD_ret. cbv beta. cbn [fst snd].
      unfold zalloc_siteA_r2.zallocA_post in PO.
      destruct PO as (u0 & u1 & u2 & w0' & w1' & w2' & w3' & w4' & w5' & w6' & w7' & u3 & u4 & u5 & u6 & m3 & -> & ZC & CBK3 & CASE).
      unfold wz in *.
      rewrite (ret_pc_even SU8_RET_ZA2) by (unfold SU8_RET_ZA2; cbn; lia).
      pose proof ZC as (MI3 & ST3 & ERR3 & AUX3 & SOE & AEF3 & SO3 & PAY3 & CFG3 & UP3 & UR3 & SYS3 & SB3 & TRC & PR3 & RP3).
      assert (ST3hi : stk psegsUS m3 (ac_sp F - 352) (ac_sp F)).
      { eapply stk_of_rpres8; [exact RP3| exact ST2hi| lia|]. intros a Ha. unfold dsl_zalloc_spec_r2.vwin_al. lia. }
      assert (ST3F : stk psegsUS m3 (ac_lo F) (ac_sp F)) by (eapply stk_merge; [exact ST3| exact ST3hi| lia]).
      assert (OC3 : rw_cells psegsUS m3 (ac_sp F - 352 + 80) [C8 (Z_to_bv 64 n)]) by (apply TRC; [exact OC2| lia| cbn; lia]).
      assert (BD3 : su8_bands F m3 sv hnv)
        by (eapply su8_bands_keep; [| exact BD2]; intros A0 cs RC H1 H2; apply TRC; [exact RC| lia| lia]).
      assert (KEEPB3 : forall b0 A0 cs, In b0 pre -> rw_cells psegsUS m2 A0 cs -> blk_addr b0 <= A0 ->
                         A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 -> rw_cells psegsUS m3 A0 cs).
      { intros b0 A0 cs Hb RC H1 H2.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 (in_pre_heap8 (ac_lb F) pre LA0 LBL2 b0 Hb)) as (Q1 & Q2 & Q3 & Q4 & Q5).
        eapply USpPres.rpres_rw_cells; [exact RP3| exact RC| |].
        - right. right. exists b0. split; [apply in_pre_heap8; exact Hb| split; [exact H1| exact H2]].
        - intros a Ha Xa. unfold dsl_zalloc_spec_r2.vwin_al in Xa. clear - Ha Xa H2 Q4 ALO ARS AL EVO. lia. }
      assert (STR3 : su8_struct m3 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0).
      { eapply su8_struct_keep; [exact HBS| exact STR2|]. intros A0 cs RC H1 H2. exact (KEEPB3 hb A0 cs INhb RC H1 H2). }
      assert (PRA3 : presSU F (winArmSU F) m m3).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA2|]. eapply SU_A15_lib.presSU_mono; [| exact PR3]. intros a X. left. exact X. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 (in_pre_heap8 (ac_lb F) pre LA0 LBL2 hb INhb))
        as (RH1 & RH2 & RH3 & RH4 & RH5).
      destruct ok; cbv iota.
      +  
        destruct CASE as (p & A & Ed9 & Ea0 & RBR & LIVE & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & BP3). subst d9 w0'.
        pose proof RBR as (RA1 & RA2 & RA3 & RA4 & RA5).
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_zsite.zgrant_fields dT p (16 + n)) as (G_ar & G_h & G_t & G_bl & G_pg & G_cf & G_sc & G_an & G_lv & _).
        set (eb := (p, A, 16 + n) : block).
        assert (NIN : ~ In eb pre).
        { intros Hin. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND.
          rewrite map_app in ND. apply NoDup_app_remove_l in ND. cbn [app map] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _].
          apply NI. apply in_map. apply in_or_app. left. apply in_or_app. left. exact Hin. }
        assert (NHB : eb <> hb) by (intros E; apply NIN; rewrite E; exact INhb).
        assert (MF3 : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 0) d (dsl_zalloc_spec_r2.zgrant dT p (16 + n)))
          by (eapply mf_trans; [exact MF2| exact (zgrant_mf8 dT p _ PCT)| gzt8; lia| lia]).
        rewrite Z.add_0_r in MF3.
        assert (K3 : su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb (eb :: pre) (dsl_zalloc_spec_r2.zgrant dT p (16 + n)) st9 m3
                       (zalloc_siteA_r2.zgrow_c cT A (16 + n))).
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
            split; [rewrite G_t; exact SYS3|]. split; [exact SB3|]. split; [exact MI3|]. split; [exact ST3F|]. split; [exact AUX3|].
            rewrite G_h, zgrant_steps8.
             
            first [ exact GZB2
                  | split; [ exact GZB2
                           | destruct ASTRm_GZB2 as (saK & CK & AOKK); exists saK; split; [| exact AOKK];
                             assert (ZAK : Z.of_nat (cells_size [CB 40001 saK]) = 40001) by (vm_compute; reflexivity);
                             assert (IAK : SU_SC_ASTR + 40001 <= 2^40) by (clear - CK; unfold SU_SC_ASTR; cbn; lia);
                             eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres_rw_cells; [exact RP3| exact CK| |]; rewrite ZAK;
                             [ clear - CK; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_range, SU_SC_ASTR, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP;
                               right; left; cbn; lia
                             | intros aK HaK XK; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.vwin_al in XK;
                               clear - HaK XK IAK AL ALO ARS; try unfold SU_V_OFF in *; try unfold SU_DS_FRAME in *; try unfold ARM_STACK_SU in *;
                               lia ] ] ]. }
          split; [rewrite G_ar, PA2; reflexivity|].
          split; [rewrite G_h; exact PH2|]. split; [rewrite G_t; exact PT2|]. split; [rewrite G_bl; exact PBk2|].
          split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_zsite.zgrant_dinv; [exact DI2| lia| exact LIVE]|].
          split; [exact MF3|].
          split; [eapply BlkDef.dblk_eqh; [exact BLK2| exact G_h]|].
          split; [exact SLT2|]. split; [rewrite G_h; exact NTH2|]. split; [exact PWSL2|].
          split; [exact PVR2|]. split; [exact HNR2|]. split; [exact USED2|]. split; [exact RWR2|].
          split; [right; exact INhb|]. split; [exact HBS|].
          split; [exact BD3| exact PRA3]. }
         
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 (in_pre_heap8 (ac_lb F) pre LA0 LBL2 hb INhb)) as RBH.
        assert (APhb : blk_addr hb + blk_size hb <= A \/ A + (16 + n) <= blk_addr hb).
        { pose proof (heap_apart8 st9 _ m3 hb eb HP3
                        ltac:(apply in_or_app; right; apply in_or_app; left; right; apply in_or_app; left; exact INhb)
                        ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity)
                        ltac:(intros E; apply NHB; symmetry; exact E)) as X.
          cbn in X. clear - X. lia. }
        assert (DJB : blk_addr (ac_buf F) + blk_size (ac_buf F) <= A \/ A + (16 + n) <= blk_addr (ac_buf F)).
        { assert (NE : ac_buf F <> eb).
          { intros E. apply (nodup_split8 (ac_lb F) ((eb :: pre ++ LA0) ++ LBL2) eb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3));
              [rewrite <- E; exact INB| left; reflexivity]. }
          pose proof (heap_apart8 st9 _ m3 (ac_buf F) eb HP3 ltac:(apply in_or_app; left; exact INB)
                        ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity) NE) as X.
          cbn in X. clear - X. lia. }
        assert (SRC : 0 < n -> 0 <= U_take_SU.take_ptrSU c1 P1 < 2^64
                       /\ (U_take_SU.take_ptrSU c1 P1 + n <= A + 16 \/ A + 16 + n <= U_take_SU.take_ptrSU c1 P1)
                       /\ bytes_at psegsUS m3 (U_take_SU.take_ptrSU c1 P1) (to_bytes lt)).
        { intros NPOS. destruct (SLICE2 NPOS) as (SP1 & SP2 & SP3).
          split; [clear - SP1 SP2 PPOS1 PTOP1 AL AH NR; unfold zlength in *; lia|].
          split; [clear - SP1 SP2 IB1s IB2s IB3s DJB; unfold zlength in *; lia|].
          eapply USpPres.rpres_bytes_at; [exact RP3| exact SP3| |].
          - right; right. exists (ac_buf F). split; [apply in_or_app; left; exact INB|].
            rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length. clear - SP1 SP2 IB1s IB2s IB3s LENn. unfold zlength in *. lia.
          - intros a Ha. unfold dsl_zalloc_spec_r2.vwin_al. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length in Ha.
            clear - Ha SP1 SP2 PTOP1 ALO ARS AL LENn EVO. unfold zlength in *. lia. }
        eapply (su8E_copy NAME F d dT m m3 st9 cT sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc hb p A n
                  (U_take_SU.take_ptrSU c1 P1) lt FR fc);
          [ exact AOK | exact ROOM | exact TR | exact OSR | exact XFR | exact FRM | exact INhb | exact HBS | exact RBH | exact NHB
          | exact RBR | exact APhb | exact LENn | exact NR | exact FBI | exact SRC | exact K3 | exact STR3 | exact BP3 | exact OC3 | exact MI3 ].
      +  
        destruct CASE as (Ed9 & Ea0 & V3 & CH3 & SCR3 & HP3 & LR3). subst d9 w0'.
        assert (K3 : su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dT st9 m3 cT).
        { split.
          { exists LBL2.
            split; [exact V3|]. split; [exact REL2k|]. split; [exact WF2|]. split; [exact CH3|]. split; [exact SCR3|].
            split; [exact HP3|]. split; [exact CBK3|]. split; [exact LR3|]. split; [exact AEF3|]. split; [exact SO3|].
            split; [exact PAY3|]. split; [exact CFG3|]. split; [exact IB12|]. split; [exact IB22|]. split; [exact IB32|].
            split; [exact ERR3|]. split; [exact UP3|]. split; [exact UR3|]. split; [exact SYS3|]. split; [exact SB3|].
            split; [exact MI3|]. split; [exact ST3F|]. split; [exact AUX3|].
             
            first [ exact GZB2
                  | split; [ exact GZB2
                           | destruct ASTRm_GZB2 as (saK & CK & AOKK); exists saK; split; [| exact AOKK];
                             assert (ZAK : Z.of_nat (cells_size [CB 40001 saK]) = 40001) by (vm_compute; reflexivity);
                             assert (IAK : SU_SC_ASTR + 40001 <= 2^40) by (clear - CK; unfold SU_SC_ASTR; cbn; lia);
                             eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres_rw_cells; [exact RP3| exact CK| |]; rewrite ZAK;
                             [ clear - CK; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_range, SU_SC_ASTR, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP;
                               right; left; cbn; lia
                             | intros aK HaK XK; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.vwin_al in XK;
                               clear - HaK XK IAK AL ALO ARS; try unfold SU_V_OFF in *; try unfold SU_DS_FRAME in *; try unfold ARM_STACK_SU in *;
                               lia ] ] ]. }
          split; [exact PA2|]. split; [exact PH2|]. split; [exact PT2|]. split; [exact PBk2|]. split; [exact DI2|]. split; [exact MF2|].
          split; [exact BLK2|]. split; [exact SLT2|]. split; [exact NTH2|]. split; [exact PWSL2|]. split; [exact PVR2|].
          split; [exact HNR2|]. split; [exact USED2|]. split; [exact RWR2|]. split; [exact INhb|]. split; [exact HBS|].
          split; [exact BD3| exact PRA3]. }
        eapply (su8_s13 _ 0 n m3 FR fc); [lia| lia| | intros X; exfalso; apply X; reflexivity| intros X; exfalso; apply X; reflexivity].
        intros _. apply evt_done.
        eapply (NAME F d dT m m3 st9 cT sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc None hb hb 0 FR fc);
          [ exact AOK | exact ROOM | exact K3 | exact STR3 | exact TR | exact OSR | exact XFR | reflexivity
          | intros X; exfalso; apply X; reflexivity | exact FRM ].
  Qed.
End SU8E.
