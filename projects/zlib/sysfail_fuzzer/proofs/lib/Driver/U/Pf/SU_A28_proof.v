(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS SysState SysStateBody.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP TrampSysStmtSU LawTsysSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require towrite_proof_r2 towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_hnO PA_model minvc_sysSU A26_sim A26_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8 H_u16 H_take H_stage.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U_take_SU U_take_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A28_walk.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A28.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require report_siteGPSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
 
 
 
Lemma u8_model28U : forall (d : DS) c, mv_pc c = d_pc d -> mv_frame_end c = d_fe d ->
  Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  U_u8.u8_val c (to_bytes (d_prog d)) = (if d_fe d <=? d_pc d then 0 else znth (d_prog d) (d_pc d)).
Proof.
  intros d c E1 E2 BY P0. unfold U_u8.u8_val. rewrite E1, E2.
  destruct (Z.ltb_spec (d_pc d) (d_fe d)) as [LT|GE].
  - rewrite (proj2 (Z.leb_gt (d_fe d) (d_pc d)) LT). apply PA_fr_lib.zbyte_at_to_bytes; assumption.
  - rewrite (proj2 (Z.leb_le (d_fe d) (d_pc d)) GE). reflexivity.
Qed.
Lemma u8_pc_model28U : forall (d : DS) c, mv_pc c = d_pc d -> mv_frame_end c = d_fe d ->
  U_u8.u8_pc c = (if d_fe d <=? d_pc d then d_pc d else d_pc d + 1).
Proof.
  intros d c E1 E2. unfold U_u8.u8_pc. rewrite E1, E2.
  destruct (Z.ltb_spec (d_pc d) (d_fe d)) as [LT|GE];
    [rewrite (proj2 (Z.leb_gt (d_fe d) (d_pc d)) LT)| rewrite (proj2 (Z.leb_le (d_fe d) (d_pc d)) GE)]; reflexivity.
Qed.
Lemma sd_pc_same28U : forall (d : DS), sd_pc d (d_pc d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Lemma vm_rel_sd_pc28U : forall hp PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
Proof. intros hp PAY CFG d c x R. destruct d. unfold vm_rel in *. cbn in *. tauto. Qed.
Lemma vm_wf_sd_pc28U : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma mf_sd_pc28U : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x R. destruct d. constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.
Lemma vm_rel_t28U : forall hp PAY CFG (d : DS) c t, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_t d t) c.
Proof. intros hp PAY CFG d c t R. destruct d. exact R. Qed.
Lemma vm_wf_t28U : forall (d : DS) t, vm_wf d -> vm_wf (sd_t d t).
Proof. intros d t W. destruct d. destruct W. constructor; cbn in *; assumption. Qed.
Lemma mf_t28U : forall (d : DS) t, d_pc d <= d_fe d -> mf 0 d (sd_t d t).
Proof. intros d t P. destruct d. constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity. Qed.
Lemma zt_errno_same28U : forall (t : DslZlibS.zt) s',
  DslZlibS.zt_set_errno (DslZlibS.zt_set_sys t s') (DslZlibS.zt_errno t) = DslZlibS.zt_set_sys t s'.
Proof. intros t s'. destruct t. reflexivity. Qed.
Lemma prstep_steps28U : forall d d' : DS, PA_model.prstep d d' -> d_steps d' = d_steps d.
Proof. intros d d' (pc & rng & E & _). subst d'. destruct d; reflexivity. Qed.
Lemma cs_mapC8_28U : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.
 
Lemma bytes_at_nil28U : forall m A, 0 <= A <= 2^64 -> bytes_at psegsUS m A [].
Proof.
  intros m A R. cbn. split; [lia|]. split; [cbn [length Z.of_nat]; lia|].
  intros i Hi. exfalso. cbn [length] in Hi. lia.
Qed.
 
Lemma to_bytes_unsigned28U : forall l, Forall (fun b => 0 <= b < 256) l -> map bv_unsigned (to_bytes l) = l.
Proof.
  induction l as [|x l IH]; intros H; [reflexivity|].
  apply Forall_cons_iff in H as [Hx Hl]. unfold to_bytes in *. cbn [map].
  rewrite IH by exact Hl. f_equal.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. apply Z.mod_small. exact Hx.
Qed.
 
Lemma Z_to_le_bytes_of_le28U : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Hb. change (bv_modulus 8) with 256 in Hb.
  pose proof (bytes_le_to_Z_nonneg bs) as N0.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with (2^8).
    apply Z.bits_inj'. intros k Hk. rewrite <- Z.land_ones by lia. rewrite Z.land_spec, Z.lor_spec, Z.shiftl_spec by lia.
    destruct (Z.ltb_spec k 8).
    + rewrite Z.ones_spec_low by lia. rewrite (Z.testbit_neg_r _ (k - 8)) by lia. rewrite orb_false_r, andb_true_r. reflexivity.
    + rewrite (Z.ones_spec_high 8 k) by lia. rewrite andb_false_r.
      rewrite <- (Z.mod_small (bv_unsigned b) (2^8)) by lia. rewrite <- Z.land_ones by lia. rewrite Z.land_spec, (Z.ones_spec_high 8 k) by lia.
      rewrite andb_false_r. reflexivity.
  - replace (Z.shiftr (Z.lor (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)) 8) with (bytes_le_to_Z bs); [exact IH|].
    rewrite Z.shiftr_lor. rewrite Z.shiftr_shiftl_l by lia. rewrite Z.sub_diag, Z.shiftl_0_r.
    rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_small by lia. rewrite Z.lor_0_l. reflexivity.
Qed.
Lemma rw_cells_CB8_C8_28U : forall m A bs, rw_cells psegsUS m A [CB 8 bs] -> rw_cells psegsUS m A [C8 (le_bytes_to_word bs)].
Proof.
  intros m A bs H. pose proof H as [[Hwf _] _]. cbn in Hwf. destruct Hwf as [HL _].
  eapply rw_cells_recast; [exact H| cbn; split; exact I| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. unfold le8, word_to_le_bytes, le_bytes_to_word.
  rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  rewrite Z_to_le_bytes_mod by lia. rewrite <- HL at 1. apply Z_to_le_bytes_of_le28U.
Qed.
 
Lemma take_w_range28U : forall v payload cap, 0 <= cap -> mv_pc v <= mv_frame_end v ->
  0 <= H_take.take_w v payload cap /\ H_u16.u16_pc v payload + H_take.take_w v payload cap <= mv_frame_end v
  /\ H_take.take_w v payload cap <= cap.
Proof.
  intros v payload cap Hc LE. pose proof (H_u16.u16_bounds (mv_frame_end v) payload (mv_pc v) LE) as [R B].
  unfold H_take.take_w, H_u16.u16_val, H_u16.u16_pc in *.
  pose proof (Z.mod_pos_bound (fst (H_u16.u16_fun (mv_frame_end v) payload (mv_pc v))) (cap + 1) ltac:(lia)).
  destruct (Z.ltb_spec (snd (H_u16.u16_fun (mv_frame_end v) payload (mv_pc v))) (mv_frame_end v)); lia.
Qed.

Section Pres28.
  Context {rc : runConstT}.
   
  Lemma presSU_of_munch_out28U : forall F (Wn : Z -> Prop) W (m m' : mem), munch W m m' -> wmono psegsUS m m' ->
    (forall a, 0 <= a < 2^64 -> pclientSU F Wn a -> outside W a) -> presSU F Wn m m'.
  Proof using.
    intros F Wn W m m' MU WM H a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. exact (H a Ha HC).
  Qed.
   
  Lemma presSU_stack28U : forall F st (L : list block) (m m' : mem) W,
    suactx_ok F -> RHEAP st (ac_lb F ++ L) m -> munch W m m' -> wmono psegsUS m m' ->
    Forall (fun iv : Z * Z => (ac_sp F - SU_DS_FRAME <= fst iv /\ forall a, fst iv <= a < snd iv -> winArmSU F a)
                              \/ (ac_lo F <= fst iv /\ snd iv <= ac_sp F - SU_DS_FRAME)) W ->
    presSU F (winArmSU F) m m'.
  Proof using.
    intros F st L m m' W AOK HP MU WM FW.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. unfold ARM_STACK_SU in ALO.
    apply (presSU_of_munch_out28U F _ W m m' MU WM). intros a Ha HC.
    clear MU WM. induction FW as [|[l h] W' Fx FW' IH]; cbn [outside]; [exact I|]. split; [| exact IH].
    unfold pclientSU, GLOBALS_TOP in HC. cbn [fst snd] in Fx.
    destruct HC as [[H1 H2]|[HC|[HC _]]].
    - destruct Fx as [[X1 X2]|[X1 X2]]; [| lia].
      destruct (Z_lt_le_dec a l) as [LT|GE]; [lia|]. destruct (Z_lt_le_dec a h) as [LT2|GE2]; [| lia].
      exfalso. exact (H2 (X2 a ltac:(lia))).
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _).
      destruct Fx as [[X1 _]|[X1 _]]; lia.
    - destruct Fx as [[X1 _]|[X1 _]]; lia.
  Qed.
End Pres28.

Section Arm28SU.
  Context {rc : runConstT}.
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

   
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_TSYS : LawTsysSU.LR_TSYS_lawSU librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis PLAN : TrampSysStmtSU.tramp_sysm_planSU_stmt.             
  Hypothesis REPORT : report_siteGPSU.report_siteGPSU_stmt.
  Hypothesis Z28S : zstepS 28%N = SysArmsS.op_sys_plan ps_so set_so_ps.
  Hypothesis BK28S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 28%N.
  Hypothesis BKK28S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 28%N.

   
  Theorem su28_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 28%N.
  Proof using LR_FRAME LR_TSYS LR_VM LR_ZTINV PLAN REPORT Z28S.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FC FSZ GR XK.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    pose proof PA_fr_lib.SU_V_OFF_val as EVO.
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    assert (ESPD : SPD + 352 = ac_sp F) by (unfold SPD, SU_DS_FRAME; lia).
    assert (ALS' : ac_lo F + 65536 <= SPD) by exact ALS.
    assert (AAB' : ac_sp F + 1184 <= ac_ab F) by exact AAB.
    clear ALS AAB.
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((28 =? 27)%N) with false. change ((28 <=? 28)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    

    lazymatch type of FSZ with
    | _ -> _ /\ _ => rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia))))
    | _ => rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia)))
    end.
    rewrite Z28S. unfold SysArmsS.op_sys_plan.
    rewrite <- SU28_ENTRY_arm. unfold wz in *.
    assert (ND : (SU_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : SPD mod 16 = 0) by (unfold SPD, SU_DS_FRAME; clear - A16; rewrite Zminus_mod, A16; reflexivity).
    assert (PC0 : d_pc d <= d_fe d) by exact RM1.
    destruct (proj1 (MemInvSUc_NL librep hp F d st m c) MC) as (LA & LBL & NL & LR).
    pose proof NL as (V & REL & WF & CH & SCR & HP & CBK0 & HSPLT & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZB).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof (vw_prog _ WF) as WP.
     
    set (b0 := if d_fe d <=? d_pc d then 0 else znth (d_prog d) (d_pc d)).
    set (pc1 := if d_fe d <=? d_pc d then d_pc d else d_pc d + 1).
    set (d1 := sd_pc d pc1).
    assert (B0R : 0 <= b0 < 256).
    { unfold b0. destruct (d_fe d <=? d_pc d); [lia|]. unfold znth. destruct (Z.ltb_spec (d_pc d) 0); [lia|].
      destruct (nth_error (d_prog d) (Z.to_nat (d_pc d))) eqn:EN.
      - rewrite (nth_error_nth _ _ _ EN). exact (proj1 (Forall_forall _ _) WP _ (nth_error_In _ _ EN)).
      - rewrite nth_overflow by (apply nth_error_None; exact EN). lia. }
    match goal with |- implM _ _ _ _ ?MS0 => set (ms0 := MS0) end.
    unfold dsl_choice.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = ((Z.to_N b0 mod 7)%N, d1) /\ s' = st /\ ms' = ms0).
    { eapply implMD_bind with (Q1 := fun r s' ms' => r = (b0, d1) /\ s' = st /\ ms' = ms0).
      - unfold dsl_u8. apply implMD_pure. apply evt_done. split; [| split; reflexivity].
        unfold b0, d1, pc1. destruct (d_fe d <=? d_pc d); [rewrite sd_pc_same28U|]; reflexivity.
      - intros aa d' s' ms' (EA & -> & ->). injection EA as -> ->.
        apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity]. }
    intros aa d' s' ms' (EA & -> & ->). injection EA as -> ->. subst ms0.
    set (kz := Z.of_N (Z.to_N b0 mod 7)).
    assert (KZ : kz = b0 mod 7) by (unfold kz; rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity).
    assert (KZR : 0 <= kz < 7) by (rewrite KZ; apply Z.mod_pos_bound; lia).
     
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as BR.
    unfold rblock_range in BR.
    pose proof (SU_A15_lib.u8_pre_ofSU hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & U8P & PAYP0 & PAYT0).
    apply PA_fr_lib.implM_prefix'.
    apply su28_s0.
    eapply evt_cut.
    { eapply (U_u8.dsl_u8_spec (ac_sp F + SU_V_OFF) c (to_bytes (d_prog d)) m FR fc);
        [exact V| (unfold u8ro; rewrite E1; exact PAY)| exact MEMI| exact U8P]. }
    cbv beta. intros ms' PO. unfold U_u8.dsl_u8_post in PO.
    destruct PO as (z11 & z12 & z13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
    rewrite (ret_pc_even SU28_RET_U8) by (unfold SU28_RET_U8; cbn; lia).
    assert (PCN : 0 <= d_pc d) by (pose proof (wf_pc c WFC) as X; unfold zu64 in X; rewrite <- E3; lia).
    assert (UV : U_u8.u8_val c (to_bytes (d_prog d)) = b0) by (apply u8_model28U; [exact E3| exact E5| exact WP| exact PCN]).
    assert (UPC : U_u8.u8_pc c = pc1) by (apply u8_pc_model28U; [exact E3| exact E5]).
    rewrite UV. rewrite UPC in V1.
    assert (PCB : d_op_off d <= pc1 <= d_fe d) by (pose proof (vw_cur _ WF); unfold pc1; destruct (Z.leb_spec (d_fe d) (d_pc d)); lia).
    assert (STV : stk psegsUS m1 (ac_lo F) (ac_sp F)).
    { eapply (stk_transport_disjoint psegsUS); [exact ST| exact MU1| exact WM1| cbn; split; [lia| exact I]]. }
    set (c1 := set_pc c pc1) in *.
    assert (MC1 : MemInvSUc librep hp F d1 st m1 c1).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d1 st m m1 [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24)] c c1);
        first [ exact AOK| exact MC| exact MU1| exact WM1| exact MI1| exact STV| exact V1
              | (apply vm_rel_sd_pc28U; exact REL) | (apply vm_wf_sd_pc28U; [exact WF| exact PCB])
              | reflexivity | (unfold d1; destruct d; reflexivity)
              | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia) ]. }
    assert (MF1 : mf 0 d d1) by (apply mf_sd_pc28U; unfold pc1; destruct (Z.leb_spec (d_fe d) (d_pc d)); lia).
     
    assert (LOC1 : rw_cells psegsUS m1 SPD [CB 248 loc]).
    { eapply (rw_cells_transport psegsUS); [exact LOC| exact MU1| exact WM1|]. cbn. split; [lia| exact I]. }
    assert (SV1 : rw_cells psegsUS m1 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsUS); [exact SV| exact MU1| exact WM1|].
      cbn [disjoint_from]. rewrite cs_mapC8_28U, LSV. unfold SU_DS_SAVES_OFF. split; [lia| exact I]. }
    pose proof (rw_cells_split_CB psegsUS m1 SPD [] 248 loc [] [128%nat; 8%nat; 112%nat] LOC1 ltac:(reflexivity)) as LS.
    cbn [mk_CB_cells app] in LS.
    lazymatch type of LS with rw_cells _ _ _ (CB _ ?x0 :: CB _ ?x1 :: CB _ ?x2 :: _) =>
      set (j0 := x0) in LS; set (j1 := x1) in LS; set (j2 := x2) in LS end.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) LS) as [LB0 LS']. cbn [cells_size csize Nat.add] in LS'.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) LS') as [LB1 LB2]. cbn [cells_size csize Nat.add] in LB2.
    clear LS LS'.
    change (Z.of_nat 128) with 128 in LB1, LB2. change (Z.of_nat 8) with 8 in LB2.
    replace (SPD + 128 + 8) with (SPD + 136) in LB2 by lia.
    apply rw_cells_CB8_C8_28U in LB1.
     
    assert (SPL : AddrUS.img_hi <= SPD) by (clear - AL ALO ALS'; lia).
    assert (SPH : SPD + 352 <= 2^64) by (clear - ESPD AAB' AB47; lia).
    assert (SP8 : SPD mod 8 = 0) by (clear - SPD16; Z.div_mod_to_equations; lia).
    eapply (su28_s1 _ SPD b0 _ m1 FR fc); [exact SPL| exact SPH| exact SP8| exact B0R| exact MI1| exact LB1|].
    intros m1s MU1s WM1s MI1s C0.
    rewrite <- KZ.
    assert (ST1s : stk psegsUS m1s (ac_lo F) (ac_sp F)).
    { eapply (SU_A15_lib.stk_store_cellSU m1 m1s (ac_lo F) (ac_sp F) (SPD + 128) [C8 (Z_to_bv 64 0)] [(SPD + 128, SPD + 136)]);
        [exact STV| lia| cbn; lia| exact MU1s| exact WM1s| cbn; split; [lia| exact I]| cbn; split; [lia| exact I]| exact C0]. }
    assert (V1s : VAT psegsUS m1s (ac_sp F + SU_V_OFF) c1).
    { unfold VAT in *. eapply rw_cells_transport; [exact V1| exact MU1s| exact WM1s| rewrite VmCells.vcells_size; cbn; split; [lia| exact I]]. }
    assert (MC1s : MemInvSUc librep hp F d1 st m1s c1).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d1 d1 st m1 m1s [(SPD + 128, SPD + 136)] c1 c1);
        first [ exact AOK| exact MC1| exact MU1s| exact WM1s| exact MI1s| exact ST1s| exact V1s
              | (apply vm_rel_sd_pc28U; exact REL) | (apply vm_wf_sd_pc28U; [exact WF| exact PCB])
              | reflexivity
              | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia) ]. }
    assert (LB0s : rw_cells psegsUS m1s SPD [CB 128 j0]).
    { eapply (rw_cells_transport psegsUS); [exact LB0| exact MU1s| exact WM1s|]. cbn. split; [lia| exact I]. }
    assert (LB2s : rw_cells psegsUS m1s (SPD + 136) [CB 112 j2]).
    { eapply (rw_cells_transport psegsUS); [exact LB2| exact MU1s| exact WM1s|]. cbn. split; [lia| exact I]. }
    assert (SV1s : rw_cells psegsUS m1s (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsUS); [exact SV1| exact MU1s| exact WM1s|].
      cbn [disjoint_from]. rewrite cs_mapC8_28U, LSV. unfold SU_DS_SAVES_OFF. split; [lia| exact I]. }
     
    apply evt_done.
    change (Z.to_N SysState.PLAN_MAX) with 256%N.
    eapply (SU_A15_lib.implMD_run_bindSU _ (A26D.takeD 256%N)); [intros st0; apply A26D.dsl_take_run|].
    destruct (proj1 (MemInvSUc_NL librep hp F d1 st m1s c1) MC1s) as (LA1 & LBL1 & NL1 & LR1).
    pose proof NL1 as (V1' & REL1 & WF1 & CH1 & SCR1 & HP1 & CB1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31
                       & ERR1 & UP1 & UR1 & SYS1 & SB1 & MEMI1 & ST1 & AUX1 & GZB1).
    pose proof (SU_A15_lib.u8_pre_ofSU hp F d1 st m1s c1 LA1 LBL1 AOK V1' REL1 WF1 CH1 HP1 IB11 IB21 IB31)
      as (WFC1 & U8P1 & PAYP & PAYT).
    pose proof REL1 as (E1s & _).
    pose proof (A26_sim.take_sim hp (ac_pay F) (ac_cfg F) 256%N d1 c1 REL1 WF1 ltac:(cbn; lia)) as (TSB & TSR & TSW & TSK).
    set (P1 := to_bytes (d_prog d1)) in *.
    pose proof (A26_model.takeD_prstep 256%N d1) as PS.
    pose proof (A26_model.takeD_bytes 256%N d1 (vw_prog _ WF1)) as FBI.
    set (e := fst (A26D.takeD 256%N d1)) in *. set (d2 := snd (A26D.takeD 256%N d1)) in *.
    assert (PC1 : d_pc d1 <= d_fe d1) by exact (PA_model.mf_pcfe _ _ _ MF1).
    assert (MF2 : mf 0 d1 d2) by (apply PA_model.prstep_mf; [exact PS| exact PC1]).
    pose proof U8P1 as (WFc1 & ALc1 & VPc1 & VBc1 & PLc1 & PCFE1 & FEPL1 & PPc1 & SEPc1).
    assert (ZPL1 : zlength (d_prog d1) = mv_prog_len c1).
    { unfold P1 in PLc1. rewrite PA_fr_lib.to_bytes_length in PLc1. unfold zlength. exact PLc1. }
    assert (PLO1 : mv_prog c1 + mv_prog_len c1 <= ac_lo F) by (rewrite E1s, <- ZPL1; clear - PAYT ALO; lia).
    destruct (stk_split psegsUS m1s (ac_lo F) SPD (ac_sp F) ST1s ltac:(lia)) as [ST1lo ST1hi].
     
    apply PA_fr_lib.implM_prefix'.
    eapply evt_cut.
    { first
        [ lazymatch goal with
          | |- evt _ _ (MS (mkR ?x1 _ ?x3 ?x4 ?x5 ?x6 ?x7 ?x8 ?x9 _ _ _ ?x13 ?x14 ?x15 ?x16 ?x17 ?x18 ?x19 ?x20 ?x21 ?x22
                                ?x23 ?x24 ?x25 ?x26 ?x27 ?x28 ?x29 ?x30 ?x31) _ _ _ _ _ _) =>
              eapply (U_take_SU_proof.U_dsl_take_SU_proof SPD (ac_sp F + SU_V_OFF) (SPD + 128) c1 P1 256 (ac_lo F)
                        (Z_to_bv 64 0) m1s FR fc x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                        x23 x24 x25 x26 x27 x28 x29 x30 x31);
                [ exact V1s | unfold u8ro; rewrite E1s; exact PAY1 | exact MI1s | exact U8P1 | clear; lia | exact C0
                | clear - SPD16; Z.div_mod_to_equations; lia | left; clear - ESPD EVO; lia | right; clear; lia
                | right; clear - PLO1 ALS'; lia | exact ST1lo | clear - ALS'; lia | clear - ESPD EVO; lia | exact PLO1 ]
          end
        | eapply (U_take_SU_proof.U_dsl_take_SU_proof SPD (ac_sp F + SU_V_OFF) (SPD + 128) c1 P1 256 (ac_lo F)
                    (Z_to_bv 64 0) m1s FR fc);
            [ exact V1s | unfold u8ro; rewrite E1s; exact PAY1 | exact MI1s | exact U8P1 | lia | exact C0
            | clear - SPD16; Z.div_mod_to_equations; lia | left; lia | right; lia | right; lia | exact ST1lo | lia | lia
            | exact PLO1 ] ]. }
    cbv beta. intros ms' PO. unfold U_take_SU.U_dsl_take_SU_post in PO.
    destruct PO as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & OC2).
    rewrite (ret_pc_even SU28_RET_TAKE) by (unfold SU28_RET_TAKE; cbn; lia).
    set (c2 := H_take.take_vmc c1 P1 256) in *.
    set (w := H_take.take_w c1 P1 256) in *.
    set (pt := U_take_SU.take_ptrSU c1 P1) in *.
    assert (ST2F : stk psegsUS m2 (ac_lo F) (ac_sp F)).
    { eapply stk_merge; [exact ST2| | lia].
      eapply (SU_A15_lib.stk_store_cellSU m1s m2 SPD (ac_sp F) (SPD + 128) [C8 (Z_to_bv 64 w)]
                [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD + 128, SPD + 128 + 8); (SPD - 48, SPD)]);
        [ exact ST1hi | first [ (clear; lia) | lia ] | first [ (cbn [cells_size csize Nat.add]; clear - ESPD; lia) | (cbn; lia) ]
        | exact MU2 | exact WM2
        | cbn [disjoint_from]; repeat split; try exact I; first [ (clear - ESPD EVO; lia) | lia ]
        | cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; first [ (clear - ESPD EVO; lia) | lia ]
        | exact OC2 ]. }
    pose proof TSK as (K_pg & K_cf & K_fe & K_h & K_t & K_ar & K_bl & K_sc & K_an & _).
    assert (MC2 : MemInvSUc librep hp F d2 st m2 c2).
    { first
        [ eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d1 d2 st m1s m2 _ c1 c2);
            [ exact AOK | exact MC1s | exact MU2 | exact WM2
            | unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; clear - ALS' ESPD EVO; lia
            | exact MI2 | exact ST2F | exact V2 | exact TSR | exact TSW | reflexivity | reflexivity
            | first [ exact K_ar | reflexivity ] | first [ exact K_h | reflexivity ] | first [ exact K_t | reflexivity ]
            | first [ exact K_bl | reflexivity ] | first [ exact K_pg | reflexivity ] | first [ exact K_cf | reflexivity ]
            | first [ exact K_sc | reflexivity ] | first [ exact K_an | reflexivity ]
            | first [ exact (Z.eq_le_incl _ _ (eq_sym (prstep_steps28U _ _ PS))) | exact (prstep_steps28U _ _ PS) ] ]
        | eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d1 d2 st m1s m2 _ c1 c2);
            first [ exact AOK | exact MC1s | exact MU2 | exact WM2 | exact MI2 | exact ST2F | exact V2 | exact TSR | exact TSW
                  | reflexivity
                  | exact K_pg | exact K_cf | exact K_h | exact K_t | exact K_ar | exact K_bl | exact K_sc | exact K_an
                  | exact (Z.eq_le_incl _ _ (eq_sym (prstep_steps28U _ _ PS))) | exact (prstep_steps28U _ _ PS)
                  | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; lia) ] ]. }
     
    pose proof (wf_pc c1 WFc1) as RPC1. unfold zu64 in RPC1.
    pose proof (take_w_range28U c1 P1 256 ltac:(lia) PCFE1) as (TW0 & TW1 & TW2). fold w in TW0, TW1, TW2.
    pose proof (H_u16.u16_bounds (mv_frame_end c1) P1 (mv_pc c1) PCFE1) as [U16R PC1R].
    change (snd (H_u16.u16_fun (mv_frame_end c1) P1 (mv_pc c1))) with (H_u16.u16_pc c1 P1) in PC1R.
    unfold H_stage.take_src in TSB. cbn [fst snd] in TSB. change (Z.of_N 256) with 256 in TSB. fold w in TSB.
    assert (LENE : length e = Z.to_nat w).
    { pose proof (f_equal (@length _) TSB) as SL. rewrite PA_fr_lib.to_bytes_length, length_firstn, length_skipn in SL.
      rewrite SL. fold P1. clear - TW0 TW1 FEPL1 PLc1 PC1R RPC1. lia. }
    assert (LW : Z.of_nat (length e) = w) by (rewrite LENE; clear - TW0; lia).
    assert (PTB : 0 < pt < 2^64 /\ (0 < w -> pt = mv_prog c1 + H_u16.u16_pc c1 P1)).
    { unfold pt, U_take_SU.take_ptrSU. cbv zeta.
      destruct (Z.ltb_spec (H_u16.u16_pc c1 P1) (mv_frame_end c1)) as [LT|GE].
      - split; [| intros _; reflexivity]. rewrite E1s. clear - PAYP PAYT PC1R RPC1 LT FEPL1 PLc1 ZPL1 AH AL ALO. unfold zlength in *. lia.
      - split; [unfold U_take_SU.SU_EMPTY_STR; clear; lia|]. intros POS. exfalso.
        assert (w = 0) by (unfold w, H_take.take_w; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity). lia. }
    assert (ENTS : 0 < w -> bytes_at psegsUS m2 pt (to_bytes e)).
    { intros POS. rewrite (proj2 PTB POS), TSB. unfold u8ro in PB2.
      pose proof (H_stage.bytes_at_skipn m2 (mv_prog c1) P1 (Z.to_nat (H_u16.u16_pc c1 P1)) PB2) as SK1.
      replace (Z.of_nat (Nat.min (Z.to_nat (H_u16.u16_pc c1 P1)) (length P1))) with (H_u16.u16_pc c1 P1) in SK1
        by (clear - PC1R RPC1 FEPL1 PLc1; lia).
      apply H_stage.bytes_at_firstn. exact SK1. }
     
    apply evt_done.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd]. cbv beta.
    assert (DT2 : d_t d2 = d_t d) by (rewrite K_t; reflexivity).
    rewrite DT2. rewrite LW.
    set (sy := DslZlibS.zt_sys (d_t d)).
    apply PA_fr_lib.implMD_modify_bind.
    set (sPl := SysState.sysm_plan sy kz e w false).
    set (d3 := sd_t d2 (DslZlibS.zt_set_sys (d_t d) sPl)).
     
    apply PA_fr_lib.implM_prefix'.
    eapply (su28_s2 _ SPD kz pt w m2 FR fc); [exact SPL| exact SPH| exact KZR| exact OC2|].
    destruct (proj1 (MemInvSUc_NL librep hp F d2 st m2 c2) MC2) as (LA2 & LBL2 & NL2 & LR2).
    pose proof NL2 as (V2' & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                       & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2' & AUX2 & GZB2).
    rewrite DT2 in ERR2, SYS2. fold sy in SYS2.
    assert (SPDR : bv_unsigned (Z_to_bv 64 SPD) = SPD) by (apply unsigned_lit; lia).
    assert (TPR : bv_unsigned (Z_to_bv 64 RATP) = RATP) by (apply unsigned_lit; unfold RATP; lia).
    assert (EA : SysStep.errno_addr (Z_to_bv 64 RATP) = RERRNO).
    { unfold SysStep.errno_addr. rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP, RERRNO. reflexivity. }
    destruct (stk_split psegsUS m2 (ac_lo F) SPD (ac_sp F) ST2' ltac:(lia)) as [STL2 STH2].
    assert (PTU : bv_unsigned (Z_to_bv 64 pt) = pt) by (apply unsigned_lit; lia).
    pose proof BR as (R1 & R2 & R3 & R4 & R5).
    assert (APART : 0 < w -> TrampSysStmt.buf_apart AddrUS.d_fabsent 32 pt w (Z_to_bv 64 SPD) (Z_to_bv 64 RATP)).
    { intros POS. right. rewrite SPDR, EA, (proj2 PTB POS), E1s.
      change (d_prog d1) with (d_prog d) in ZPL1, PAYT.
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      clear - R1 R2 R3 R4 R5 IB1 IB2 IB3 PAYT TW1 FEPL1 PLc1 ZPL1 PC1R RPC1 AL ALO ALS'. unfold zlength in *.
      first [lia | (repeat match goal with H : ?T |- _ => idtac "HYP" H T; revert H end;
                    match goal with |- ?G => idtac "GOAL" G end; fail)]. }
    eapply evt_cut.
    { pose proof PLAN as G.
      unfold TrampSysStmtSU.tramp_sysm_planSU_stmt, TrampSysStmt.tramp_sysm_plan_stmt, TrampSysStmt.entry_ms in G.
      eapply (G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sy kz w (ac_lo F) (to_bytes e)).
      - unfold TrampSysStmt.sys_pre. rewrite SPDR, TPR.
        refine (conj SYS2 (conj STL2 (conj _ (conj MEMI2 (conj _ _))))).
        + lia.
        + unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia.
        + unfold RATP. lia.
      - reflexivity.
      - clear - KZR. lia.
      - reflexivity.
      - clear - TW0 TW2. lia.
      - intros _. rewrite PTU. destruct (Z.eq_dec w 0) as [W0|WPOS].
        + assert (E0 : to_bytes e = []) by (apply length_zero_iff_nil; rewrite PA_fr_lib.to_bytes_length, LENE, W0; reflexivity).
          rewrite E0. split; [apply bytes_at_nil28U; clear - PTB; lia|].
          split; [rewrite W0; reflexivity| left; rewrite W0; reflexivity].
        + split; [apply ENTS; clear - TW0 WPOS; lia|].
          replace (SysState.zmin w SysState.PLAN_MAX) with w
            by (unfold SysState.zmin, SysState.PLAN_MAX; destruct (Z.ltb_spec w 256) as [Hw|Hw]; clear - TW2 Hw; lia).
          split; [rewrite PA_fr_lib.to_bytes_length, LENE; reflexivity| apply APART; clear - TW0 WPOS; lia]. }
    cbv beta. intros ms3 (r3 & u5 & u6 & u7 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u28 & u29 & u30 & u31 & m3
                          & -> & MU3 & WM3 & MI3 & STK3 & SYS3).
    rewrite (ret_pc_even SU28_RET_PLAN) by (unfold SU28_RET_PLAN; cbn; lia).
    rewrite SPDR in MU3, STK3. rewrite PTU in SYS3.
    rewrite (to_bytes_unsigned28U e FBI) in SYS3.
    replace (pt =? 0) with false in SYS3 by (symmetry; apply Z.eqb_neq; clear - PTB; lia).
    fold sPl in SYS3.
     
    assert (OUTH : forall a, a < ATOP -> (a < AddrUS.img_lo \/ AddrUS.img_hi <= a) ->
              outside ([(SPD - 32, SPD)] ++ minvc_sysSU.sys_winSU) a).
    { intros a H1 H2. clear - H1 H2 AL ALO ALS'. unfold minvc_sysSU.sys_winSU. cbn [outside app].
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (MUc3 : munch ([(SPD - 32, SPD)] ++ minvc_sysSU.sys_winSU) m2 m3).
    { unfold minvc_sysSU.sys_winSU. cbn [app] in MU3 |- *. refine (munch_weaken _ _ _ _ _ MU3).
      intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (X1 & X2 & X3 & _). split; [exact X1| split; [exact X2| exact I]]. }
    assert (ERR3 : rw_cells psegsUS m3 RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]).
    { eapply (rw_cells_transport psegsUS); [exact ERR2| exact MU3| exact WM3|].
      cbn [disjoint_from app cells_size csize]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      clear - AL ALO ALS'. split; [lia| split; [lia| exact I]]. }
    assert (STH3 : stk psegsUS m3 SPD (ac_sp F)).
    { eapply (stk_transport_disjoint psegsUS); [exact STH2| exact MU3| exact WM3|].
      cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END.
      clear - AL ALO ALS' ESPD. split; [lia| split; [lia| exact I]]. }
    assert (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F)) by exact (stk_merge psegsUS m3 (ac_lo F) SPD (ac_sp F) STK3 STH3 ltac:(lia)).
    assert (V3 : VAT psegsUS m3 (ac_sp F + SU_V_OFF) c2).
    { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V2'| exact MU3| exact WM3|].
      cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END.
      clear - AL ALO ALS' ESPD EVO. split; [lia| split; [lia| exact I]]. }
    assert (LR3 : librep m3 d3 (pws c2) LA2 LBL2).
    {  
      assert (ZER : - 2 ^ 31 <= DslZlibS.zt_errno (d_t d) < 2 ^ 31)
        by (destruct (LR_ZTINV _ _ _ _ _ LR) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZER); exact ZER).
      apply (LR_TSYS m2 m3 d2 d3 (pws c2) LA2 LBL2 sPl (DslZlibS.zt_errno (d_t d)) LR2); try reflexivity; try exact ZER;
        try (unfold d3; cbn [d_t sd_t]; rewrite DT2; symmetry; apply zt_errno_same28U).
      intros a Ha. apply MUc3.
        assert (AR : 0 <= a < ATOP /\ (a < AddrUS.img_lo \/ AddrUS.img_hi <= a) \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
        { destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Hs]]; [left| left| right; exact Hs].
          - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2
                          ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (Q1 & _ & _ & Q4 & Q5).
            clear - Hr Q1 Q4 Q5 AL. lia.
          - apply PA_fr_lib.In_lib_arena in Hb.
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2
                          ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & Q5).
            clear - Hr Q1 Q4 Q5 AL. lia. }
        rewrite wa_unsigned by (unfold PDSL_STATICS in AR; clear - AR AH; lia).
        destruct AR as [[A1 A2]|A3]; [apply OUTH; clear - A1 A2; lia|].
        unfold minvc_sysSU.sys_winSU. cbn [outside app].
        unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, PDSL_STATICS in *.
        clear - A3 AL ALO ALS'. split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (MC3 : MemInvSUc librep hp F d3 st m3 c2).
    { assert (WB3 : PA_fr_lib.wbelow [(SPD - 32, SPD)] (ac_lo F) (ac_sp F + SU_V_OFF + 648))
        by (unfold PA_fr_lib.wbelow; apply Forall_cons; [cbn [fst snd]; clear - ALS' ESPD EVO; lia| apply Forall_nil]).
      assert (ET3 : d_t d3 = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d2) sPl) (DslZlibS.zt_errno (d_t d)))
        by (unfold d3; cbn [d_t sd_t]; rewrite DT2; symmetry; apply zt_errno_same28U).
      first
        [ exact (minvc_sysSU.minvc_sysSU librep hp F d2 d3 st m2 m3 [(SPD - 32, SPD)] c2 c2 LA2 LBL2 sPl
                   (DslZlibS.zt_errno (d_t d)) AOK NL2 MUc3 WM3 WB3 MI3 ST3 SYS3 ERR3 V3
                   (vm_rel_t28U hp _ _ d2 c2 _ REL2) (vm_wf_t28U d2 _ WF2) eq_refl eq_refl eq_refl eq_refl ET3
                   eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl LR3)
        | eapply (minvc_sysSU.minvc_sysSU librep hp F d2 d3 st m2 m3 [(SPD - 32, SPD)] c2 c2 LA2 LBL2 sPl
                    (DslZlibS.zt_errno (d_t d)) AOK);
            first [ (rewrite DT2; exact NL2) | exact NL2 | exact MUc3 | exact WM3 | exact MI3 | exact ST3 | exact SYS3 | exact ERR3
                  | exact V3 | exact LR3
                  | exact (vm_rel_t28U hp _ _ d2 c2 _ REL2) | exact (vm_wf_t28U d2 _ WF2)
                  | reflexivity
                  | exact WB3 | exact ET3 ] ]. }
     
    assert (DJ2 : forall A n, SPD <= A -> A + n <= SPD + 128 \/ SPD + 136 <= A -> A + n <= ac_sp F ->
                   disjoint_from [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD + 128, SPD + 128 + 8);
                                  (SPD - 48, SPD)] A n).
    { intros A n H1 H2 H3. cbn [disjoint_from]. clear - H1 H2 H3 EVO ESPD. repeat split; try exact I; lia. }
    assert (DJ3 : forall A n, SPD <= A -> 0 <= n -> A + n <= ac_sp F ->
                   disjoint_from ([(SPD - 32, SPD); (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent)] ++ []) A n).
    { intros A n H1 H2 H3. cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END.
      clear - H1 H2 H3 AL ALO ALS'. repeat split; try exact I; lia. }
    assert (CSV : Z.of_nat (cells_size (map C8 sv)) = 104) by (rewrite cs_mapC8_28U, LSV; reflexivity).
    assert (LB03 : rw_cells psegsUS m3 SPD [CB 128 j0]).
    { eapply (rw_cells_transport psegsUS); [| exact MU3| exact WM3| apply DJ3; cbn [cells_size csize Nat.add]; lia].
      eapply (rw_cells_transport psegsUS); [exact LB0s| exact MU2| exact WM2| apply DJ2; cbn [cells_size csize Nat.add]; lia]. }
    assert (OC3 : rw_cells psegsUS m3 (SPD + 128) [C8 (Z_to_bv 64 w)]).
    { eapply (rw_cells_transport psegsUS); [exact OC2| exact MU3| exact WM3| apply DJ3; cbn [cells_size csize Nat.add]; lia]. }
    assert (LB23 : rw_cells psegsUS m3 (SPD + 136) [CB 112 j2]).
    { eapply (rw_cells_transport psegsUS); [| exact MU3| exact WM3| apply DJ3; cbn [cells_size csize Nat.add]; lia].
      eapply (rw_cells_transport psegsUS); [exact LB2s| exact MU2| exact WM2| apply DJ2; cbn [cells_size csize Nat.add]; lia]. }
    assert (SV3 : rw_cells psegsUS m3 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsUS); [| exact MU3| exact WM3| apply DJ3; rewrite ?CSV; unfold SU_DS_SAVES_OFF; lia].
      eapply (rw_cells_transport psegsUS); [exact SV1s| exact MU2| exact WM2| apply DJ2; rewrite ?CSV; unfold SU_DS_SAVES_OFF; lia]. }
    set (frame3 := [CB 128 j0; C8 (Z_to_bv 64 w); CB 112 j2] ++ map C8 sv).
    assert (FRM3 : rw_cells psegsUS m3 SPD frame3).
    { unfold frame3. change ([CB 128 j0; C8 (Z_to_bv 64 w); CB 112 j2] ++ map C8 sv)
        with ([CB 128 j0] ++ ([C8 (Z_to_bv 64 w)] ++ ([CB 112 j2] ++ map C8 sv))).
      apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact LB03|]. cbn [cells_size csize Nat.add].
      apply (proj2 (rw_cells_app psegsUS _ _ _ _)). change (Z.of_nat 128) with 128. split; [exact OC3|].
      cbn [cells_size csize Nat.add]. change (Z.of_nat 8) with 8. replace (SPD + 128 + 8) with (SPD + 136) by lia.
      apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact LB23|]. cbn [cells_size csize Nat.add].
      change (Z.of_nat 112) with 112. replace (SPD + 136 + 112) with (SPD + SU_DS_SAVES_OFF) by (unfold SU_DS_SAVES_OFF; lia).
      exact SV3. }
    assert (FRS3 : Z.of_nat (cells_size frame3) = 352).
    { unfold frame3. rewrite cells_size_app, cs_mapC8_28U, LSV. cbn [cells_size csize Nat.add]. reflexivity. }
     
    assert (ZLE : zlength e = w) by (unfold zlength; exact LW).
    eapply (su28_s3 _ SPD w m3 FR fc); [exact SPL| exact SPH| exact OC3|].
    apply evt_done.
    rewrite <- ZLE.
    assert (PC2 : d_pc d2 <= d_fe d2) by exact (PA_model.mf_pcfe _ _ _ MF2).
    assert (MF03 : mf (0 + 0 + 0) d d3)
      by exact (mf_trans (0 + 0) 0 d d2 d3 (mf_trans 0 0 d d1 d2 MF1 MF2 ltac:(lia) ltac:(lia)) (mf_t28U d2 _ PC2) ltac:(lia) ltac:(lia)).
    assert (OBN3 : d_out_bytes d3 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF03) as X; clear - X RM3; lia).
    assert (WL : (length (s"sys_plan") <= 64)%nat) by (apply Nat.leb_le; vm_compute; reflexivity).
    assert (RVK : -2^31 <= kz < 2^31) by (clear - KZR; lia).
    assert (PTW : pt + zlength e < 2^64).
    { rewrite ZLE. destruct (Z.eq_dec w 0) as [W0|WPOS]; [rewrite W0; clear - PTB; lia|].
      rewrite (proj2 PTB ltac:(clear - TW0 WPOS; lia)), E1s.
      clear - TW1 FEPL1 PLc1 ZPL1 PAYT PC1R AH AL ALO. unfold zlength in *. lia. }
    assert (PT0 : 0 < pt) by (clear - PTB; lia).
    assert (U3 : u8ro psegsUS m3 pt (F_fmt_fp_lib.zb e)).
    { unfold u8ro. destruct (Z.eq_dec w 0) as [W0|WPOS].
      - assert (E0 : e = []) by (apply length_zero_iff_nil; rewrite LENE, W0; reflexivity).
        rewrite E0. apply bytes_at_nil28U. clear - PTB; lia.
      - change (F_fmt_fp_lib.zb e) with (to_bytes e).
        eapply bytes_at_transport; [exact (ENTS ltac:(clear - TW0 WPOS; lia))| exact MU3|].
        cbn [disjoint_from app]. rewrite PA_fr_lib.to_bytes_length, LENE, Z2Nat.id by (clear - TW0; lia).
        rewrite (proj2 PTB ltac:(clear - TW0 WPOS; lia)), E1s.
        unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END.
        change (d_prog d1) with (d_prog d) in ZPL1, PAYT.
        clear - R1 R2 R3 R4 R5 IB1 IB2 IB3 PAYT TW1 FEPL1 PLc1 ZPL1 PC1R RPC1 AL ALO ALS'. unfold zlength in *.
        split; [lia| split; [lia| exact I]]. }
    eapply implMD_bind.
    { assert (FRB3 : ac_sp F - SU_DS_FRAME <= SPD + Z.of_nat (cells_size frame3) <= ac_sp F)
        by first [ (rewrite FRS3; unfold SPD, SU_DS_FRAME; clear; lia) | (rewrite FRS3; lia) ].
      assert (SPLE : SPD <= ac_sp F - SU_DS_FRAME) by first [ (unfold SPD; clear; lia) | lia ].
      assert (DEPN : ac_lo F + SU_VNOTE_DEPTH <= SPD) by first [ (clear - ND ALS'; lia) | lia ].
      assert (SST : Pf_iface.str_static SU28_REP_PLAN (s"sys_plan") = true) by (vm_compute; reflexivity).
      first
        [ exact (REPORT librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2
                   F SPD d3 st m3 c2 (s"sys_plan") e SU28_REP_PLAN pt kz frame3
                   _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc
                   AOK MC3 FRM3 FRB3 SPD16 SPLE DEPN SST WL RVK FBI U3 PT0 PTW OBN3 FC)
        | eapply (REPORT librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2
                    F SPD d3 st m3 c2 (s"sys_plan") e SU28_REP_PLAN pt kz frame3);
            first [ exact AOK | exact MC3 | exact FRM3 | exact SPD16 | exact FBI | exact U3 | exact WL | exact RVK | exact PT0
                  | exact PTW | exact OBN3 | exact FC | exact FRB3 | exact SPLE | exact DEPN | exact SST
                  | (rewrite FRS3; lia) | lia ] ]. }
    cbv beta. intros [] d4 st4 ms4 PO4.
    destruct PO4 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR4 & fc4 & m4 & -> & FC4 & Ed4
                     & MC4 & FRM4 & PR4 & MU4 & WM4).
    cbn [snd] in Ed4. subst d4. cbn [snd] in MC4.
    apply implMD_ret.
    rewrite (ret_pc_even SU28_RET_REP) by (unfold SU28_RET_REP; cbn; lia).
    apply su28_s4. apply evt_done.
     
    lazymatch type of MC4 with MemInvSUc _ _ _ (PA_model.vnote_d true ?l4 _) _ _ _ => set (line4 := l4) in * end.
    assert (LL4 : zlength line4 <= 239) by (unfold line4, zlength; rewrite length_firstn; clear; lia).
    assert (PC3 : d_pc d3 <= d_fe d3) by exact (PA_model.mf_pcfe _ _ _ MF03).
    assert (MF4 : mf (0 + 0 + 0 + 1) d (PA_model.vnote_d true line4 d3))
      by exact (mf_trans (0 + 0 + 0) 1 d d3 _ MF03 (PA_model.vnote_d_mf true line4 d3 LL4 PC3) ltac:(lia) ltac:(lia)).
     
    unfold frame3 in FRM4.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_; _; _] _) FRM4) as [BAND4 SV4]. cbn [cells_size csize Nat.add] in SV4.
    replace (SPD + Z.of_nat 248) with (SPD + SU_DS_SAVES_OFF) in SV4 by (unfold SU_DS_SAVES_OFF; lia).
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) BAND4) as [LB04 BAND4']. cbn [cells_size csize Nat.add] in BAND4'.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) BAND4') as [OC4 LB24]. cbn [cells_size csize Nat.add] in LB24.
    change (Z.of_nat 128) with 128 in OC4, LB24. change (Z.of_nat 8) with 8 in LB24.
    destruct (SU_A15_lib.locals_closeSU m4 SPD j0 (Z_to_bv 64 w) j2 LB04 OC4 LB24) as (loc' & LOC4).
     
    assert (PRA1 : presSU F (winArmSU F) m m1).
    { eapply (presSU_stack28U F st (LA ++ LBL) m m1); [exact AOK| exact HP| exact MU1| exact WM1|].
      apply Forall_cons; [| apply Forall_nil]; cbn [fst snd]. left.
      split; [first [ (clear - ALS' ESPD EVO; unfold SPD, SU_DS_FRAME in *; lia) | lia ]|].
      intros a Ha. left. unfold winVSU. first [ (clear - Ha EVO; lia) | lia ]. }
    assert (PRA1s : presSU F (winArmSU F) m1 m1s).
    { pose proof MC1 as (LAx & LBLx & _ & _ & _ & _ & _ & HPx & _).
      eapply (presSU_stack28U F st (LAx ++ LBLx) m1 m1s); [exact AOK| exact HPx| exact MU1s| exact WM1s|].
      apply Forall_cons; [| apply Forall_nil]; cbn [fst snd]. left. split; [first [ (unfold SPD; clear; lia) | lia ]|].
      intros a Ha. right. unfold winDSU, SU_DS_SAVES_OFF. first [ (unfold SPD in Ha; clear - Ha; lia) | lia ]. }
    assert (PRA2 : presSU F (winArmSU F) m1s m2).
    { eapply (presSU_stack28U F st (LA1 ++ LBL1) m1s m2); [exact AOK| exact HP1| exact MU2| exact WM2|].
      apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]]; cbn [fst snd].
      - left. split; [first [ (clear - ALS' ESPD EVO; unfold SPD, SU_DS_FRAME in *; lia) | lia ]|].
        intros a Ha. left. unfold winVSU. first [ (clear - Ha EVO; lia) | lia ].
      - left. split; [first [ (unfold SPD; clear; lia) | lia ]|].
        intros a Ha. right. unfold winDSU, SU_DS_SAVES_OFF. first [ (unfold SPD in Ha; clear - Ha; lia) | lia ].
      - right. first [ (unfold SPD in *; clear - ALS'; split; lia) | (split; lia) ]. }
    assert (PRA3 : presSU F (winArmSU F) m2 m3).
    { apply (presSU_of_munch_out28U F _ _ m2 m3 MU3 WM3). intros a Ha HC.
      unfold pclientSU in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *.
        clear - H1 AL ALO ALS'. repeat split; try exact I; lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 (in_or_app _ _ _ (or_introl Hb))) as (Q1 & _ & _ & Q4 & Q5).
        pose proof (OUTH a ltac:(clear - Hr Q1 Q4 Q5; lia) ltac:(clear - Hr Q1 Q4 Q5; lia)) as X.
        unfold minvc_sysSU.sys_winSU in X. cbn [outside app] in X |- *. destruct X as (X1 & X2 & _).
        split; [exact X1| split; [exact X2| exact I]].
      - cbn [outside app]. unfold PRELRO_LO, GLOBALS_TOP in H1.
        split; [first [ (clear - H1 AL ALO ALS'; lia) | lia ]|]. split; [| exact I].
        intros X. apply H2. unfold plib_wSU. left.
        unfold PLIB_W_LO, PLIB_W_HI, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *. first [ (clear - X H1; lia) | lia ]. }
    assert (PRA : presSU F (winArmSU F) m m4).
    { eapply PA_fr_lib.presSU_trans; [exact PRA1|]. eapply PA_fr_lib.presSU_trans; [exact PRA1s|].
      eapply PA_fr_lib.presSU_trans; [exact PRA2|]. eapply PA_fr_lib.presSU_trans; [exact PRA3|].
      eapply PA_hnO.presSU_weakenO; [| exact PR4]. intros q X; left; exact X. }
    unfold arm_postSU. cbv beta iota.
    do 31 eexists. split; [reflexivity|].
    split; [exact FC4|]. split; [unfold DSL_OK; lia|].
    split; [eexists; exact MC4|].
    split; [exact SV4|]. split; [exact LOC4|]. split; [exact PRA|].
    eapply mf_arm_frame; [exact MF4| first [ (vm_compute; discriminate) | (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) ]].
  Qed.

   
  Theorem SU_A28_proof : SU_A28.SU_A28_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK28S BKK28S LR_FRAME LR_TSYS LR_VM LR_ZTINV PLAN REPORT Z28S.
    unfold SU_A28.SU_A28_stmt.
    eapply arm_stmtSUxB_of0; [exact su28_core | exact BK28S | exact BKK28S].
  Qed.
End Arm28SU.
