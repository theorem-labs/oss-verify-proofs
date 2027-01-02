(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD DslRunD DslRunDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame ArmStmtSU SUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_fr_lib.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_model.           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 U_u32.  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_tr_V.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_V_stmts.  
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
Lemma udigits_aux_lengthU : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_lengthU : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_lengthU 23 (v / 10)). lia.
Qed.
Lemma sdecZ_lengthU : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_lengthU (- v)). pose proof (udecZ_lengthU v). destruct (v <? 0); cbn [length]; lia. Qed.
Lemma hex_aux_lengthU : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma hex16_lengthU : forall v, length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_lengthU. reflexivity. Qed.

 
 
 
Lemma dconstSU_vnote_d : forall K b l (d : DS), dconstSU K d -> dconstSU K (PA_model.vnote_d b l d).
Proof. intros K b l d H. unfold PA_model.vnote_d. destruct (d_terse d); [| destruct (_ <? _)]; unfold dconstSU in *; dvcbn; exact H. Qed.
Lemma vnote_d_n_failSU : forall b l (d : DS), d_n_fail (PA_model.vnote_d b l d) = d_n_fail d.
Proof. intros b l d. unfold PA_model.vnote_d. destruct (d_terse d); [| destruct (_ <? _)]; dvcbn; reflexivity. Qed.

 
 
 
Definition u8DU (d : DS) : Z * DS := if d_fe d <=? d_pc d then (0, d) else (znth (d_prog d) (d_pc d), sd_pc d (d_pc d + 1)).
Definition u16DU (d : DS) : Z * DS := let '(a, d1) := u8DU d in let '(b, d2) := u8DU d1 in (a + 256 * b, d2).
Definition u32DU (d : DS) : Z * DS := let '(a, d1) := u16DU d in let '(b, d2) := u16DU d1 in (a + 65536 * b, d2).
Definition u64DU (d : DS) : Z * DS := let '(lo, d1) := u32DU d in let '(hi, d2) := u32DU d1 in (lo + 4294967296 * hi, d2).

 
Lemma implMD_bind_eval : forall {A B} (m0 : MDP A) (k : A -> MDP B) (d : DS) (a : A) (d' : DS) st Q ms,
  m0 d st = Monad.mret (a, d') st -> implM psegsUS (k a d') st Q ms -> implM psegsUS (bindD m0 k d) st Q ms.
Proof. intros A B m0 k d a d' st Q ms E H. unfold implM, bindD, Monad.mbind in *. rewrite E. cbn [Monad.mret ebind fst snd]. exact H. Qed.

 
Lemma bindD_eval : forall {A B} (m0 : MDP A) (f : A -> MDP B) (d : DS) s (x : A * DS),
  m0 d s = Monad.mret x s -> bindD m0 f d s = f (fst x) (snd x) s.
Proof. intros A B m0 f d s x E. unfold bindD, Monad.mbind. cbv beta. rewrite E. reflexivity. Qed.

Lemma dsl_u8_evalU : forall d s, @dsl_u8 PState bptr DslZlibS.zt DslZlibS.zobj d s = Monad.mret (u8DU d) s.
Proof. intros d s. reflexivity. Qed.
Lemma dsl_u16_evalU : forall d s, @dsl_u16 PState bptr DslZlibS.zt DslZlibS.zobj d s = Monad.mret (u16DU d) s.
Proof.
  intros d s. unfold dsl_u16.
  rewrite (bindD_eval _ _ d s (u8DU d) (dsl_u8_evalU d s)). cbv beta.
  rewrite (bindD_eval _ _ (snd (u8DU d)) s (u8DU (snd (u8DU d))) (dsl_u8_evalU _ s)). cbv beta.
  unfold u16DU. destruct (u8DU d) as [a d1]. cbn [fst snd]. destruct (u8DU d1) as [b d2]. reflexivity.
Qed.
Lemma dsl_u32_evalU : forall d s, @dsl_u32 PState bptr DslZlibS.zt DslZlibS.zobj d s = Monad.mret (u32DU d) s.
Proof.
  intros d s. unfold dsl_u32.
  rewrite (bindD_eval _ _ d s (u16DU d) (dsl_u16_evalU d s)). cbv beta.
  rewrite (bindD_eval _ _ (snd (u16DU d)) s (u16DU (snd (u16DU d))) (dsl_u16_evalU _ s)). cbv beta.
  unfold u32DU. destruct (u16DU d) as [a d1]. cbn [fst snd]. destruct (u16DU d1) as [b d2]. reflexivity.
Qed.
Lemma dsl_u64_evalU : forall d s, @dsl_u64 PState bptr DslZlibS.zt DslZlibS.zobj d s = Monad.mret (u64DU d) s.
Proof.
  intros d s. unfold dsl_u64.
  rewrite (bindD_eval _ _ d s (u32DU d) (dsl_u32_evalU d s)). cbv beta.
  rewrite (bindD_eval _ _ (snd (u32DU d)) s (u32DU (snd (u32DU d))) (dsl_u32_evalU _ s)). cbv beta.
  unfold u64DU. destruct (u32DU d) as [a d1]. cbn [fst snd]. destruct (u32DU d1) as [b d2]. reflexivity.
Qed.

Lemma sd_pc_sd_pcU : forall (d : DS) a b, sd_pc (sd_pc d a) b = sd_pc d b.
Proof. intros d a b. destruct d; reflexivity. Qed.
Lemma d_fe_sd_pcU : forall (d : DS) a, d_fe (sd_pc d a) = d_fe d.  Proof. intros d a; destruct d; reflexivity. Qed.
Lemma d_prog_sd_pcU : forall (d : DS) a, d_prog (sd_pc d a) = d_prog d.  Proof. intros d a; destruct d; reflexivity. Qed.
Lemma d_pc_sd_pcU : forall (d : DS) a, d_pc (sd_pc d a) = a.  Proof. intros d a; destruct d; reflexivity. Qed.

Lemma obyte_pcU : forall fe payload pc, 0 <= pc -> pc <= snd (obyte fe payload pc).
Proof. intros fe payload pc H. unfold obyte. destruct (pc <? fe); cbn; lia. Qed.

 
Lemma u8DU_fun : forall d, Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  u8DU d = (fst (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)), sd_pc d (snd (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)))).
Proof.
  intros d FB PC. unfold u8DU, obyte.
  destruct (Z.leb_spec (d_fe d) (d_pc d)) as [LE|GT].
  - replace (d_pc d <? d_fe d) with false by (symmetry; apply Z.ltb_ge; lia). cbn [fst snd]. f_equal. destruct d; reflexivity.
  - replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; lia). cbn [fst snd]. rewrite zbyte_at_to_bytes by assumption. reflexivity.
Qed.

Lemma u32DU_fun : forall d, Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  u32DU d = (fst (u32_fun (d_fe d) (to_bytes (d_prog d)) (d_pc d)), sd_pc d (snd (u32_fun (d_fe d) (to_bytes (d_prog d)) (d_pc d)))).
Proof.
  intros d FB PC. unfold u32DU, u16DU, u32_fun.
  set (fe := d_fe d). set (pl := to_bytes (d_prog d)).
  rewrite (u8DU_fun d FB PC). fold fe pl.
  pose proof (obyte_pcU fe pl (d_pc d) PC) as P1. destruct (obyte fe pl (d_pc d)) as [a pc1] eqn:E1. cbn [fst snd] in *.
  rewrite (u8DU_fun (sd_pc d pc1)) by (rewrite ?d_prog_sd_pcU, ?d_pc_sd_pcU; first [exact FB| lia]).
  rewrite d_fe_sd_pcU, d_prog_sd_pcU, d_pc_sd_pcU, sd_pc_sd_pcU. fold fe pl.
  pose proof (obyte_pcU fe pl pc1 ltac:(lia)) as P2. destruct (obyte fe pl pc1) as [b pc2] eqn:E2. cbn [fst snd] in *.
  rewrite (u8DU_fun (sd_pc d pc2)) by (rewrite ?d_prog_sd_pcU, ?d_pc_sd_pcU; first [exact FB| lia]).
  rewrite d_fe_sd_pcU, d_prog_sd_pcU, d_pc_sd_pcU, sd_pc_sd_pcU. fold fe pl.
  pose proof (obyte_pcU fe pl pc2 ltac:(lia)) as P3. destruct (obyte fe pl pc2) as [c pc3] eqn:E3. cbn [fst snd] in *.
  rewrite (u8DU_fun (sd_pc d pc3)) by (rewrite ?d_prog_sd_pcU, ?d_pc_sd_pcU; first [exact FB| lia]).
  rewrite d_fe_sd_pcU, d_prog_sd_pcU, d_pc_sd_pcU, sd_pc_sd_pcU. fold fe pl.
  destruct (obyte fe pl pc3) as [e pc4] eqn:E4. cbn [fst snd].
  f_equal. lia.
Qed.

 
Lemma u32DU_in : forall d, Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d -> d_pc d + 4 <= d_fe d ->
  u32DU d = (u32_at4SU (to_bytes (d_prog d)) (d_pc d), sd_pc d (d_pc d + 4)).
Proof. intros d FB PC LE. rewrite (u32DU_fun d FB PC), u32_fun_in4SU by lia. reflexivity. Qed.
Lemma u64DU_in : forall d, Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d -> d_pc d + 8 <= d_fe d ->
  u64DU d = (u32_at4SU (to_bytes (d_prog d)) (d_pc d) + 4294967296 * u32_at4SU (to_bytes (d_prog d)) (d_pc d + 4), sd_pc d (d_pc d + 8)).
Proof.
  intros d FB PC LE. unfold u64DU. rewrite (u32DU_in d FB PC) by lia.
  rewrite (u32DU_in (sd_pc d (d_pc d + 4))) by (rewrite ?d_prog_sd_pcU, ?d_pc_sd_pcU, ?d_fe_sd_pcU; first [exact FB| lia]).
  rewrite d_prog_sd_pcU, d_pc_sd_pcU, sd_pc_sd_pcU. replace (d_pc d + 4 + 4) with (d_pc d + 8) by lia. reflexivity.
Qed.

Section VchkLibSU.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  #[local] Abbreviation MINV := (MemInvSU librep hp).

   
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.

   
  Lemma minv_machineSU : forall F K (d : DS) st m c LA LBL,
    spctx_okSU F K -> dconstSU K d ->
    VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsUS m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    vmc_wf c
    /\ ATOP + 65536 <= ac_sp F /\ AddrUS.img_hi + 65536 <= ac_sp F /\ ac_sp F + SU_TR_FRAME <= 2^47 /\ ac_sp F mod 16 = 0
    /\ ATOP <= ac_lo F /\ ac_lo F + 65536 <= ac_sp F
    /\ 0 < blk_addr (ac_buf F) /\ blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP
    /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
    /\ ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
    /\ blk_addr (ac_buf F) < ac_cfg F /\ ac_cfg F <= ac_pay F.
  Proof using .
    intros F K d st m c LA LBL (AOK & C1 & C2 & C3 & C4 & FB1 & FB2 & KR & KS) (DP & DCF & DR & DT & DSM) V REL WF CH HP.
    pose proof AOK as (A16 & ALO & ASTK & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (arena_head_range st _ m _ _ _ CH HP ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR.
    rewrite <- DP, <- DCF in *.
    split.
    - eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      exact (proj1 (VAT_lengths _ _ _ V)).
    - unfold zlength in *. repeat split; lia.
  Qed.

  

  Lemma minv_advanceSU : forall F K (d : DS) st m m' s sv c pc' W,
    spctx_okSU F K -> sprivSU F s sv m -> dconstSU K d -> MemInvSUc librep hp F d st m c ->
    d_pc d <= pc' <= d_fe d ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) (set_pc c pc') -> munch W m m' -> wmono psegsUS m m' ->
    wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 24) -> disjoint_from W (ac_sp F) SU_V_OFF ->
    mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F) ->
    MINV F (sd_pc d pc') st m' /\ sprivSU F s sv m' /\ presSU F (winSpSU F) m m' /\ dconstSU K (sd_pc d pc') /\ vm_wf (sd_pc d pc').
  Proof using LR_FRAME LR_VM.
    intros F K d st m m' s sv c pc' W SP SPR DC MC PCR V' MU WM WB WD MI' ST'.
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & ALO & ASTK & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & _).
    assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) (sd_pc d pc') (set_pc c pc')).
    { pose proof REL as RL. unfold vm_rel, set_pc in RL |- *. dvcbn_in RL. dvcbn.
      repeat match type of RL with _ /\ _ => destruct RL as [? RL] end. repeat split; try assumption; try reflexivity; try congruence. }
    assert (WF2 : vm_wf (sd_pc d pc')) by (destruct WF; constructor; dvcbn; try assumption; lia).
    assert (WB' : wbelow W (ac_lo F) (ac_sp F + 432 + 648)) by (eapply Forall_impl; [| exact WB]; intros [l h] Hx; cbn in *; lia).
    assert (WBF : wbelow W (ac_lo F) (ac_sp F + 1184)) by (eapply Forall_impl; [| exact WB]; intros [l h] Hx; cbn in *; lia).
    split; [| split; [| split; [| split; [exact DC| exact WF2]]]].
    - exists (set_pc c pc').
      eapply (minvc_step librep hp LR_FRAME LR_VM F d (sd_pc d pc') st m m' W c (set_pc c pc')); try first [exact AOK| exact MC| exact MU| exact WM| exact WB'
               | exact MI'| exact ST'| exact V'| exact REL2| exact WF2]; dvcbn; first [reflexivity | apply Z.le_refl].
    - eapply sprivSU_frame; [exact SPR| exact MU| exact WM| exact WD|].
      eapply wbelow_disjoint; [exact WB| unfold SU_SAVES_OFF, SU_TR_FRAME; lia].
    - eapply (presSU_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| exact WBF].
  Qed.

  

  Lemma chk_finishSU : forall F K s sv rep m0 (ok : bool) (d3 : DS) st3 ms3,
    spctx_okSU F K -> dconstSU K d3 -> chk_midSU librep hp F s sv rep m0 (ok, d3) st3 ms3 ->
    implM psegsUS ((if ok then ret tt else chk_fail) d3) st3 (vpostSU librep hp F s sv rep m0) ms3.
  Proof using LR_FRAME LR_VM.
    intros F K s sv rep m0 ok d3 st3 ms3 SP DC3
      (y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y20 & y25 & y27 & y28 & y29 & y30 & y31 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & NF3).
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & ALO & ASTK & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    cbn [fst snd] in MI3, NF3 |- *. destruct ok.
    - apply implMD_ret. apply evt_done.
      exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y20, y25, y27, y28, y29, y30, y31, FR3, fc3, m3.
      split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3| exact PR3].
    - unfold chk_fail, modify. apply implMD_modify.
      destruct MI3 as (c3 & MC3). pose proof MC3 as (LA3 & LBL3 & V3 & REL3 & WF3 & CH3 & SC3 & HP3 & CB3 & LR3 & AEF3 & SO3 & PAY3 & CFG3
                                                     & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & G233).
      pose proof (minv_machineSU F K d3 st3 m3 c3 LA3 LBL3 SP DC3 V3 REL3 WF3 CH3 HP3) as (WFC3 & S1' & S2' & S3' & _).
      pose proof REL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E19' & _).
      unfold lregsSU, slregsSU, wz, SU_V_OFF, SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *.
      eapply (tr_TfailSU _ (ac_sp F) rep c3 m3 FR3 fc3); [lia| unfold SU_TR_FRAME; lia| exact V3| exact WFC3| exact MEMI3| rewrite E19'; lia|].
      intros m4 V4 MU4 WM4 MI4. apply evt_done.
      assert (WB4 : wbelow [(ac_sp F + 560, ac_sp F + 572)] (ac_lo F) (ac_sp F + 432 + 648)) by (unfold wbelow; repeat constructor; cbn; lia).
      assert (WV4 : wbelow [(ac_sp F + 560, ac_sp F + 572)] (ac_sp F + 560) (ac_sp F + 572)) by (unfold wbelow; repeat constructor; cbn; lia).
      assert (SPR4 : sprivSU F s sv m4).
      { eapply sprivSU_frame; [exact SPR3| exact MU4| exact WM4| |].
        - eapply wbelow_disjoint; [exact WV4| unfold SU_V_OFF; lia].
        - eapply wbelow_disjoint; [exact WV4| unfold SU_SAVES_OFF, SU_TR_FRAME; lia]. }
      exists y1, y5, y6, y7, (Z_to_bv 64 (mv_n_fail c3 + 1)), y11, y12, y13, y14, y15, y16, y17, y20, y25, y27, y28, y29, y30, y31, FR3, fc3, m4.
      split; [reflexivity|]. split; [exact FRM3|].
      split.
      { exists (fail_vmc c3).
        eapply (minvc_step librep hp LR_FRAME LR_VM F d3 _ st3 m3 m4 _ c3 (fail_vmc c3));
          try first [exact AOK| exact MC3| exact MU4| exact WM4| exact WB4| exact MI4| exact V4].
        all: try (dvcbn; reflexivity).
        all: try reflexivity.
        all: try (dvcbn; apply Z.le_refl).
        all: lazymatch goal with
             | |- stk _ _ _ _ => eapply stk_transport_disjoint; [eassumption| eassumption| eassumption| cbn; lia]
             | |- vm_rel _ _ _ _ _ =>
                 pose proof REL3 as RL; unfold vm_rel, fail_vmc in RL |- *; dvcbn_in RL; dvcbn;
                 repeat match type of RL with _ /\ _ => destruct RL as [? RL] end; repeat split; try assumption; try reflexivity; try congruence
             | |- vm_wf _ => destruct WF3; constructor; dvcbn; try assumption; try lia
             end. }
      split; [exact SPR4|]. eapply presSU_trans; [exact PR3|].
      eapply (presSU_of_munch F st3 (LA3 ++ LBL3) m3 m4 [(ac_sp F + 560, ac_sp F + 572)]);
        [exact HP3| lia| exact MU4| exact WM4| unfold wbelow, SU_TR_FRAME; repeat constructor; cbn; lia].
  Qed.
End VchkLibSU.
