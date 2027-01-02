(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface ZApiMisc Deflate DeflateState InflateState.
Import -(notations) ZIface ZApiMisc Deflate DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib StrFun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf Require Import P_A00_line.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import u32_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import
     zlibVersion_seg_r2 zlibCompileFlags_seg_r2 compressBound_seg_r2 strlen_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A00_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import note_siteGS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_minv PA_hnO.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import report_siteGPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_TAIL_REPORT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudDef BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A00.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites.Ops Require Import Op0_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_model.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition u32DS (d : DS) : Z * DS :=
  let '(a, d1) := A26D.u16D d in let '(b, d2) := A26D.u16D d1 in (a + 65536 * b, d2).

Lemma dsl_u32_runS : forall (d : DS) (st : PState),
  (DslPrimD.dsl_u32 : MD PState bptr DslZlibS.zt DslZlibS.zobj Z) d st = mret (u32DS d) st.
Proof.
  intros. unfold DslPrimD.dsl_u32, u32DS. unfold bindD, retD, mbind. rewrite A26D.dsl_u16_run. unfold mret.
  cbn [ITree.ebind ITree.bind fst snd].
  destruct (A26D.u16D d) as [a d1]. cbn [fst snd]. rewrite A26D.dsl_u16_run. unfold mret.
  cbn [ITree.ebind ITree.bind fst snd].
  destruct (A26D.u16D d1) as [b d2]. reflexivity.
Qed.

 
Lemma obyte_u8 : forall v payload, obyte (mv_frame_end v) payload (mv_pc v) = (u8_val v payload, u8_pc v).
Proof. intros v payload. unfold obyte, u8_val, u8_pc. destruct (mv_pc v <? mv_frame_end v); reflexivity. Qed.

Lemma set_pc_pc : forall v x, mv_pc (set_pc v x) = x.
Proof. intros v x. destruct v; reflexivity. Qed.
Lemma set_pc_fe : forall v x, mv_frame_end (set_pc v x) = mv_frame_end v.
Proof. intros v x. destruct v; reflexivity. Qed.
Lemma set_pc_set_pc : forall v x y, set_pc (set_pc v x) y = set_pc v y.
Proof. intros v x y. destruct v; reflexivity. Qed.
Lemma set_pc_same : forall v, set_pc v (mv_pc v) = v.
Proof. intros v. destruct v; reflexivity. Qed.

 
Lemma obyte_at : forall c payload pc,
  obyte (mv_frame_end c) payload pc = (u8_val (set_pc c pc) payload, u8_pc (set_pc c pc)).
Proof.
  intros c payload pc. unfold obyte, u8_val, u8_pc. rewrite set_pc_fe, set_pc_pc. destruct (pc <? mv_frame_end c); reflexivity.
Qed.

 
Lemma u16D_eq : forall d : DS,
  A26D.u16D d = (fst (A26D.u8D d) + 256 * fst (A26D.u8D (snd (A26D.u8D d))), snd (A26D.u8D (snd (A26D.u8D d)))).
Proof.
  intros d. unfold A26D.u16D. destruct (A26D.u8D d) as [a d1]. cbn [fst snd]. destruct (A26D.u8D d1) as [b d2]. reflexivity.
Qed.
Lemma u16_fun_eq : forall fe payload pc,
  u16_fun fe payload pc = (fst (obyte fe payload pc) + 256 * fst (obyte fe payload (snd (obyte fe payload pc))),
                           snd (obyte fe payload (snd (obyte fe payload pc)))).
Proof.
  intros fe payload pc. unfold u16_fun. destruct (obyte fe payload pc) as [a pc1]. cbn [fst snd].
  destruct (obyte fe payload pc1) as [b pc2]. reflexivity.
Qed.
Lemma u32DS_eq : forall d : DS,
  u32DS d = (fst (A26D.u16D d) + 65536 * fst (A26D.u16D (snd (A26D.u16D d))), snd (A26D.u16D (snd (A26D.u16D d)))).
Proof.
  intros d. unfold u32DS. destruct (A26D.u16D d) as [a d1]. cbn [fst snd]. destruct (A26D.u16D d1) as [b d2]. reflexivity.
Qed.
Lemma u32_fun_eq : forall fe payload pc,
  u32_fun fe payload pc = (fst (u16_fun fe payload pc) + 65536 * fst (u16_fun fe payload (snd (u16_fun fe payload pc))),
                           snd (u16_fun fe payload (snd (u16_fun fe payload pc)))).
Proof.
  intros fe payload pc. unfold u32_fun. destruct (u16_fun fe payload pc) as [a pc1]. cbn [fst snd].
  destruct (u16_fun fe payload pc1) as [b pc2]. reflexivity.
Qed.

Lemma set_pc_arena : forall v x, mv_arena (set_pc v x) = mv_arena v.
Proof. intros v x. destruct v; reflexivity. Qed.
Lemma set_pc_h : forall v x, mv_h (set_pc v x) = mv_h v.
Proof. intros v x. destruct v; reflexivity. Qed.

 
Lemma u32_boundsS : forall fe payload pc0, pc0 <= fe ->
  0 <= fst (u32_fun fe payload pc0) < 2^32 /\ pc0 <= snd (u32_fun fe payload pc0) <= fe.
Proof.
  intros fe payload pc0 H0. rewrite u32_fun_eq. cbn [fst snd].
  pose proof (u16_bounds fe payload pc0 H0) as [R1 P1].
  pose proof (u16_bounds fe payload (snd (u16_fun fe payload pc0)) ltac:(lia)) as [R2 P2]. lia.
Qed.

 
Lemma info_line_r2_len : forall slen, 1 <= zlength (info_line_r2 slen) <= 239.
Proof.
  intros slen. pose proof (udecZ_length (compressBound_m slen)) as L2.
  unfold info_line_r2, zlength. rewrite !length_app.
  generalize dependent (udecZ (compressBound_m slen)). intros u L2.
  repeat match goal with
         | |- context [@length Z ?x] =>
             tryif is_var x then fail else (let n := eval vm_compute in (@length Z x) in change (@length Z x) with n)
         end.
  lia.
Qed.

Lemma info_line_r2_bytes : forall slen, Forall (fun ch => 0 <= ch < 256) (info_line_r2 slen).
Proof.
  intros slen. unfold info_line_r2.
  repeat first [apply bytes_ok_app| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil].
  all: vm_compute; repeat (apply Forall_cons; [split; [discriminate| reflexivity]|]); apply Forall_nil.
Qed.

 
Definition zver_slackS : list byte :=
  match image_bytes psegsS (A_ZVERSION + 4) 7 with Some bs => bs | None => [] end.
Lemma zver_romS : forall m, mem_inv psegsS m ->
  bytes_at psegsS m A_ZVERSION (to_bytes zlibVersion_m ++ Z_to_bv 8 0 :: zver_slackS)
  /\ ~ In (Z_to_bv 8 0) (to_bytes zlibVersion_m) /\ length (to_bytes zlibVersion_m) = 3%nat /\ length zver_slackS = 7%nat.
Proof.
  intros m MI. split; [| split; [cbv; intros H; decompose [or] H; try discriminate; contradiction| split; [reflexivity| vm_compute; reflexivity]]].
  apply ro_bytes_at; [exact MI| cbv; discriminate| vm_compute; discriminate| apply ro_bytes_b_sound; vm_compute; reflexivity].
Qed.

 
Lemma rw_cells_nilS : forall m A, 0 <= A <= 2^64 -> rw_cells psegsS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

 
Lemma cells_size_map_C8S : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|x l IH]; cbn [map cells_size]; [reflexivity| cbn; rewrite IH; lia]. Qed.

Lemma cbm_range : forall n, 0 <= compressBound_m n < 2^64.
Proof.
  intros n. unfold compressBound_m, wrap64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  apply Z.mod_pos_bound. lia.
Qed.

Section U32Sim.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variables PAY CFG : Z.
  #[local] Notation REL := (vm_rel hp PAY CFG).

   
  Lemma u16_simS : forall (d : DS) c, REL d c -> vm_wf d ->
    fst (A26D.u16D d) = fst (u16_fun (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c))
    /\ REL (snd (A26D.u16D d)) (set_pc c (snd (u16_fun (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c))))
    /\ vm_wf (snd (A26D.u16D d)) /\ dkeep d (snd (A26D.u16D d)).
  Proof using Type.
    intros d c R WF.
    destruct (u8_sim hp PAY CFG d c R WF) as (V1 & R1 & W1 & K1). pose proof K1 as (K1P & _).
    destruct (u8_sim hp PAY CFG _ _ R1 W1) as (V2 & R2 & W2 & K2).
    rewrite K1P in V2. rewrite set_pc_set_pc in R2.
    rewrite u16D_eq, u16_fun_eq. rewrite !obyte_at. rewrite set_pc_same. cbn [fst snd].
    rewrite V2, V1.
    split; [reflexivity|]. split; [exact R2|]. split; [exact W2|]. eapply dkeep_trans; [exact K1| exact K2].
  Qed.

   
  Lemma u32_simS : forall (d : DS) c, REL d c -> vm_wf d ->
    fst (u32DS d) = fst (u32_fun (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c))
    /\ REL (snd (u32DS d)) (set_pc c (snd (u32_fun (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c))))
    /\ vm_wf (snd (u32DS d)) /\ dkeep d (snd (u32DS d)).
  Proof using Type.
    intros d c R WF.
    destruct (u16_simS d c R WF) as (V1 & R1 & W1 & K1). pose proof K1 as (K1P & _).
    destruct (u16_simS _ _ R1 W1) as (V2 & R2 & W2 & K2).
    rewrite set_pc_fe, set_pc_pc, K1P in V2, R2. rewrite set_pc_set_pc in R2.
    rewrite u32DS_eq, u32_fun_eq. cbn [fst snd].
    rewrite V2, V1.
    split; [reflexivity|]. split; [exact R2|]. split; [exact W2|]. eapply dkeep_trans; [exact K1| exact K2].
  Qed.
End U32Sim.

 
Lemma mf_u8DS : forall d : DS, d_pc d <= d_fe d -> mf 0 d (snd (A26D.u8D d)).
Proof. intros d H. exact (prstep_mf _ _ (u8D_prstep d) H). Qed.
Lemma mf_u16DS : forall d : DS, d_pc d <= d_fe d -> mf 0 d (snd (A26D.u16D d)).
Proof.
  intros d H. rewrite u16D_eq. cbn [snd]. pose proof (mf_u8DS d H) as M1.
  replace 0 with (0 + 0) by reflexivity.
  eapply mf_trans; [exact M1| apply mf_u8DS; exact (mf_pcfe _ _ _ M1)| lia| lia].
Qed.
Lemma mf_u32DS : forall d : DS, d_pc d <= d_fe d -> mf 0 d (snd (u32DS d)).
Proof.
  intros d H. rewrite u32DS_eq. cbn [snd]. pose proof (mf_u16DS d H) as M1.
  replace 0 with (0 + 0) by reflexivity.
  eapply mf_trans; [exact M1| apply mf_u16DS; exact (mf_pcfe _ _ _ M1)| lia| lia].
Qed.



Section Run.
  Context {rc : runConstT}.
  Lemma implMD_run_bind : forall {A B} (f : MD PState bptr DslZlibS.zt DslZlibS.zobj A) (g : DS -> A * DS)
      (k : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
    (forall st0, f d st0 = mret (g d) st0) ->
    implM psegsS (k (fst (g d)) (snd (g d))) st Q ms -> implM psegsS (bindD f k d) st Q ms.
  Proof.
    intros A B f g k d st Q ms RUN H.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = g d /\ s' = st /\ ms' = ms).
    - unfold implM. rewrite RUN. apply impl_ret_ok. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). destruct (g d) as [a0 d0]. inversion E; subst. exact H.
  Qed.

  Lemma implMD_run : forall {A} (f : MD PState bptr DslZlibS.zt DslZlibS.zobj A) (g : DS -> A * DS) (d : DS) st Q ms,
    (forall st0, f d st0 = mret (g d) st0) ->
    evt psegsS (Q (g d) st) ms -> implM psegsS (f d) st Q ms.
  Proof. intros A f g d st Q ms RUN H. unfold implM. rewrite RUN. apply impl_ret_ok. destruct (g d). exact H. Qed.
End Run.



Section Pre.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Lemma opnd_pre_ofS : forall F (d : DS) st m c LA LBL,
    sactx_ok F ->
    VAT psegsS m (ac_sp F + S_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsS m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
    ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    vmc_wf c /\ opnd_pre (ac_sp F + S_V_OFF) c (to_bytes (d_prog d)) /\ 0 < ac_pay F /\ ac_pay F + zlength (d_prog d) <= ATOP.
  Proof using Type.
    intros F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold S_TR_FRAME, ARM_STACK_S, S_V_OFF, S_DS_FRAME in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL. pose proof (vw_cur _ WF) as CUR.
    assert (ZL : 0 <= zlength (d_cfg d) /\ 0 <= zlength (d_prog d)) by (unfold zlength; lia).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (VAT_lengths _ _ _ V)). }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    split; [exact WFC|]. split; [| lia].
    unfold opnd_pre, VSIZE. rewrite E1, E2, E3, E5. unfold zlength in *. rewrite to_bytes_length.
    split; [exact WFC|]. split; [Z.div_mod_to_equations; lia|]. repeat split; try lia.
  Qed.
End Pre.

 
 
 
Section Arm0S.
  Context {rc : runConstT}.
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis Z0S : zstepS 0%N = op_info_r2 (ptr:=bptr) ps_so set_so_ps.
  Hypothesis zlibVersion_seg_r2 : zlibVersion_seg_r2_stmt.
  Hypothesis zlibCompileFlags_seg_r2 : zlibCompileFlags_seg_r2_stmt.
  Hypothesis compressBound_seg_r2 : compressBound_seg_r2_stmt.
  Hypothesis strlen_spec_r2 : strlen_spec_r2_stmt.
  Hypothesis P_dsl_u32_S : P_dsl_u32_S_stmt.
  Hypothesis TW : towrite_stmt.
  Hypothesis note_siteGS : note_siteGS_stmt.
  Hypothesis S_TAIL_REPORT_E1 : S_TAIL_REPORT_E1_stmt librep hp.    

   
  Local Ltac fr_lia := unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF, S_DS_SAVES_OFF, S_VNOTE_DEPTH in *; lia.

  

  Lemma minvc_nilS : forall F (d : DS) st m m' c,
    sactx_ok F -> MemInvSc librep hp F d st m c -> munch [] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
    MemInvSc librep hp F d st m' c /\ presS F (winArmS F) m m'.
  Proof using LR_FRAME LR_VM.
    intros F d st m m' c AOK MC MU WM MI'.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    assert (ST' : stk psegsS m' (ac_lo F) (ac_sp F))
      by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| first [exact I| cbn; exact I| constructor| cbn; lia]]).
    assert (V' : VAT psegsS m' (ac_sp F + S_V_OFF) c)
      by (unfold VAT in *; eapply rw_cells_transport; [exact V| exact MU| exact WM| first [exact I| cbn; exact I| constructor| cbn; lia]]).
    split.
    - eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d st m m' [] c c LA LBL
                V REL WF CH SCR HP BRK LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB AUX GZ AOK IB3);
        [ unfold zlength in *; lia| eapply arena_chain_blocks_of; exact CH| exact MU| exact WM| constructor
        | exact MI'| exact ST'| exact V'| exact REL| exact WF| reflexivity.. ].
    - eapply (presS_arm F st LA LBL m m' [] []); [exact HP| exact AOK| exact MU| exact WM| apply wpres_nil| intros iv []].
  Qed.

  Theorem info_s_core : @arm_stmtS rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 0%N.
  Proof using LR_FRAME LR_VM Z0S zlibVersion_seg_r2 zlibCompileFlags_seg_r2 compressBound_seg_r2 strlen_spec_r2 P_dsl_u32_S TW
    note_siteGS S_TAIL_REPORT_E1.
    unfold arm_stmtS.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MI] DI ROOM NB LSV SVC LOC -> -> FRM FS GRM.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    destruct (opnd_pre_ofS hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 0%N d)
      with (zstepS 0%N d).
    rewrite Z0S. unfold op_info_r2.
     
    eapply (implMD_run_bind DslPrimD.dsl_u32 u32DS); [intros st0; apply dsl_u32_runS|]. cbv beta.
    destruct (u32_simS hp (ac_pay F) (ac_cfg F) d c REL WF) as (UV & REL4 & WF4 & K4).
    rewrite UV.
    set (P := to_bytes (d_prog d)) in *.
    assert (PB : u8ro psegsS m (mv_prog c) P) by (rewrite E1; unfold u8ro; subst P; exact PAY).
    destruct (stk_split psegsS m (ac_lo F) (ac_sp F - S_DS_FRAME) (ac_sp F) ST) as [STD STU].
    { unfold S_DS_FRAME, ARM_STACK_S in *. lia. }
     
    apply implM_prefix'.
    replace (wz (S_ARM_ENTRY 0)) with (wz S_A0_ENTRY) by (f_equal; vm_compute; reflexivity).
    apply (s_a0_h1 zlibVersion_seg_r2 zlibCompileFlags_seg_r2).
     
    eapply evt_cut.
    { eapply P_dsl_u32_S with (lo := ac_lo F);
        [ exact V| exact PB| exact MEMI| exact PRE| exact STD
        | unfold S_DS_FRAME, ARM_STACK_S in *; lia| unfold S_DS_FRAME, S_V_OFF; lia
        | rewrite E1; unfold zlength in *; lia ]. }
    cbv beta. intros ms1 PO1. unfold P_dsl_u32_S_post in PO1.
    destruct PO1 as (y1 & y11 & y12 & y13 & y14 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & ST1).
    set (U := u32_fun (mv_frame_end c) P (mv_pc c)) in *.
    set (c4 := set_pc c (snd U)) in *.
    set (d4 := snd (u32DS d)) in *.
    pose proof K4 as (E4P & E4C & E4F & E4H & E4T & E4A & E4B & E4S & E4N & E4OB & E4OW & E4DG & E4TE).
    pose proof PRE as (_ & _ & _ & _ & PCFE & _).
    destruct (u32_boundsS (mv_frame_end c) P (mv_pc c) PCFE) as (URG & UP4). fold U in URG, UP4.
     
    assert (STm1 : stk psegsS m1 (ac_lo F) (ac_sp F)).
    { assert (STU1 : stk psegsS m1 (ac_sp F - S_DS_FRAME) (ac_sp F))
        by (eapply stk_transport_disjoint; [exact STU| exact MU1| exact WM1| unfold S_DS_FRAME, S_V_OFF; cbn; lia]).
      eapply stk_merge; [exact ST1| exact STU1| unfold S_DS_FRAME, ARM_STACK_S in *; lia]. }
     
    assert (E4ST : d_steps d4 = d_steps d).
    { assert (U8S : forall dd : DS, d_steps (snd (A26D.u8D dd)) = d_steps dd)
        by (intros dd; unfold A26D.u8D; destruct (d_fe dd <=? d_pc dd); reflexivity).
      assert (U16S : forall dd : DS, d_steps (snd (A26D.u16D dd)) = d_steps dd).
      { intros dd. unfold A26D.u16D.
        destruct (A26D.u8D dd) as [u8a u8d1] eqn:U8Q1. cbv beta iota.
        destruct (A26D.u8D u8d1) as [u8b u8d2] eqn:U8Q2. cbv beta iota. cbn [snd].
        pose proof (U8S dd) as U8H1. rewrite U8Q1 in U8H1. cbn [snd] in U8H1.
        pose proof (U8S u8d1) as U8H2. rewrite U8Q2 in U8H2. cbn [snd] in U8H2. congruence. }
      unfold d4, u32DS.
      destruct (A26D.u16D d) as [u16a u16d1] eqn:U16Q1. cbv beta iota.
      destruct (A26D.u16D u16d1) as [u16b u16d2] eqn:U16Q2. cbv beta iota. cbn [snd].
      pose proof (U16S d) as U16H1. rewrite U16Q1 in U16H1. cbn [snd] in U16H1.
      pose proof (U16S u16d1) as U16H2. rewrite U16Q2 in U16H2. cbn [snd] in U16H2. congruence. }
    assert (MC1 : MemInvSc librep hp F d4 st m1 c4).
    { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d4 st m m1 _ c c4 LA LBL
                V REL WF CH SCR HP BRK LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB AUX GZ AOK IB3);
        [ unfold zlength in *; lia
        | eapply arena_chain_blocks_of; exact CH
        | exact MU1| exact WM1
        | repeat constructor; cbn; unfold S_DS_FRAME, S_V_OFF, ARM_STACK_S in *; lia
        | exact MI1| exact STm1| exact V1| exact REL4| exact WF4
        | apply set_pc_arena| apply set_pc_h
        | exact E4A| exact E4H| exact E4T| exact E4B| exact E4P| exact E4C| exact E4S| exact E4N| exact E4ST ]. }
    assert (PR01 : presS F (winArmS F) m m1).
    { eapply (presS_arm F st LA LBL m m1 _ []); [exact HP| exact AOK| exact MU1| exact WM1| | intros iv []].
      apply wpres_cons_V; [unfold S_V_OFF; lia| unfold S_V_OFF; lia|].
      apply wpres_cons_stk; [unfold S_DS_FRAME, ARM_STACK_S in *; lia| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia|].
      apply wpres_nil. }
     
    replace (ret_pc (wz S_A0_RET_U32)) with (wz S_A0_RET_U32)
      by (symmetry; apply ret_pc_even; unfold S_A0_RET_U32; [lia| reflexivity]).
    apply (s_a0_h2 compressBound_seg_r2 _ (fst U)); [lia|].
    apply evt_done.
    replace (Z.land (fst U) 1048575) with (fst U mod 1048576)
      by (change 1048575 with (Z.ones 20); rewrite Z.land_ones by lia; reflexivity).
    assert (FLR : 0 <= zlibCompileFlags_m < 2^32) by (unfold zlibCompileFlags_m; lia).
    pose proof (cbm_range (fst U mod 1048576)) as CBR.
     
    eapply implMD_bind.
    { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F (ac_sp F - S_DS_FRAME) d4 st m1 c4 ZF_info_r2
                (info_line_r2 (fst U mod 1048576))
                [PA_lu zlibCompileFlags_m; PA_lu (compressBound_m (fst U mod 1048576))] S_A0_FMT [] []).
       
      -   exact AOK.
      -   exact MC1.
      -   apply rw_cells_nilS; fr_lia.
      -   cbn; fr_lia.
      -   unfold S_DS_FRAME. rewrite Zminus_mod, A16. reflexivity.
      -   lia.
      -   fr_lia.
      -   cbn [u64s map app]; apply bytes_at_nil; fr_lia.
      -   vm_compute; reflexivity.
      -  
        cbn [Pf_iface.args_static Pf_iface.arg_static app].
        split; [split; [exact FLR| rewrite unsigned_lit by (clear - FLR; lia); reflexivity]|].
        split; [split; [exact CBR| rewrite unsigned_lit by exact CBR; reflexivity]| exact I].
      -   unfold info_line_r2, nl; apply zline_info_r2; [exact FLR| exact CBR].
      -   vm_compute; reflexivity.
      -   apply info_line_r2_len.
      -   apply info_line_r2_bytes.
      -   unfold zlength; cbn [length Z.of_nat]; fr_lia.
      -   rewrite E4OB. pose proof ROOM as (RM1 & RM2 & RM3).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.ARM_OUT_MAX,
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.ARM_NOTES_MAX in RM3. lia.
      -   exact FRM. }
    cbv beta. intros [] d6' st6 ms6 PO6.
    destruct PO6 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FRM6
                     & Ed6 & MC6 & FRc6 & PR6 & MU6 & WM6).
    cbn [snd] in Ed6. subst d6'.
    set (l1 := info_line_r2 (fst U mod 1048576)) in *.
    set (d6 := vnote_d_S true l1 d4) in *.
    match type of MC6 with MemInvSc _ _ _ _ _ _ ?cx => set (c6 := cx) in * end.
    assert (PR16 : presS F (winArmS F) m1 m6)
      by (eapply presS_weakenO; [| exact PR6]; intros a Ha; unfold winArmS; left; exact Ha).
     
    replace (ret_pc (Z_to_bv 64 S_A0_RET_NOTE)) with (Z_to_bv 64 S_A0_RET_NOTE)
      by (symmetry; apply ret_pc_even; unfold S_A0_RET_NOTE; [lia| reflexivity]).
    pose proof MC6 as (LA6 & LBL6 & V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & BRK6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26
                       & IB36 & ERR6 & UP6 & UR6 & SYS6 & SB6 & MEMI6 & ST6 & AUX6 & GZ6).
    destruct (zver_romS m6 MEMI6) as (VSTR & VNONUL & VLEN & SLEN).
    apply implM_prefix'.
    apply (s_a0_h3 strlen_spec_r2 _ A_ZVERSION (to_bytes zlibVersion_m) zver_slackS m6 FR6 fc6);
      [ unfold A_ZVERSION; lia| exact VSTR| exact VNONUL| rewrite VLEN, SLEN; vm_compute; intros Hc; discriminate Hc
      | exact MEMI6|].
    intros m7 z5 z6 z7 z13 z15 z16 z17 z28 z29 z30 z31 MU7 WM7 MI7 BY7.
    destruct (minvc_nilS F d6 st6 m6 m7 c6 AOK MC6 MU7 WM7 MI7) as (MC7 & PR67).
    apply evt_done.
     
    replace (Z_to_bv 64 S_A0_TAIL) with (wz S_TAIL_E1) by (unfold S_A0_TAIL, S_TAIL_E1; f_equal; vm_compute; reflexivity).
    replace (Z_to_bv 64 (Z.of_nat (length (to_bytes zlibVersion_m)))) with (wz (zlength zlibVersion_m))
      by (f_equal; vm_compute; reflexivity).
    assert (MF04 : mf 0 d d4) by (apply mf_u32DS; pose proof ROOM as (RM1 & _ & _); exact RM1).
    assert (LL1 : zlength l1 <= 239) by (subst l1; pose proof (info_line_r2_len (fst U mod 1048576)); lia).
    assert (MF06 : mf 1 d d6).
    { replace 1 with (0 + 1) by reflexivity.
      eapply mf_trans; [exact MF04| apply vnote_d_mf; [exact LL1| exact (mf_pcfe _ _ _ MF04)]| lia| lia]. }
    eapply implMD_bind.
    { eapply (S_TAIL_REPORT_E1 F d6 st6 m7 c6 S_A0_STRV 0 A_ZVERSION (s"  version") zlibVersion_m).
       
      -   exact AOK.
      -   exact MC7.
      -   cbv zeta. unfold S_DS_FRAME. rewrite Zminus_mod, A16. reflexivity.
      -   cbv zeta. fr_lia.
      -   vm_compute; reflexivity.
      -   cbn; lia.
      -   lia.
      -   cbv; repeat first [apply Forall_nil| apply Forall_cons; [split; [discriminate| reflexivity]|]].
      -   unfold u8ro. exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) BY7)).
      -   unfold A_ZVERSION; lia.
      -   unfold A_ZVERSION, zlength; cbn; lia.
      -   pose proof (mf_out_bytes _ _ _ MF06) as Xa. pose proof ROOM as (_ & _ & RM3).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.ARM_OUT_MAX,
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.ARM_NOTES_MAX in RM3. lia.
      -   exact FRM6. }
    cbv beta. intros [] d8' st8 ms8 PO8.
    destruct PO8 as (p0 & p1 & p2 & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & p3 & p4 & p5 & p6 & FR8 & fc8 & m8 & -> & FRM8
                     & Ed8 & MC8 & PR8 & MU8 & WM8).
    cbn [snd] in Ed8. subst d8'.
    set (l2 := firstn 239 (report_line (s"  version") 0 zlibVersion_m)) in *.
    set (d8 := vnote_d_S true l2 d6) in *.
     
    apply implMD_ret. apply evt_done.
    assert (LL2 : zlength l2 <= 239) by (subst l2; unfold zlength; rewrite length_firstn; lia).
    assert (MF08 : mf 2 d d8).
    { replace 2 with (1 + 1) by reflexivity.
      eapply mf_trans; [exact MF06| apply vnote_d_mf; [exact LL2| exact (mf_pcfe _ _ _ MF06)]| lia| lia]. }
    assert (AF8 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.arm_frame d d8).
    { eapply mf_arm_frame; [exact MF08|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.ARM_OUT_MAX,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.ARM_NOTES_MAX. lia. }
    assert (PR78 : presS F (winArmS F) m7 m8)
      by (eapply presS_weakenO; [| exact PR8]; intros a Ha; unfold winArmS; left; exact Ha).
    assert (PR08 : presS F (winArmS F) m m8)
      by (eapply presS_trans; [exact PR01| eapply presS_trans; [exact PR16| eapply presS_trans; [exact PR67| exact PR78]]]).
     
    assert (SVC8 : rw_cells psegsS m8 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_presS_keepO F (winArmS F) m m8); [exact SVC| exact PR08| fr_lia| |].
      - rewrite cells_size_map_C8S, LSV. fr_lia.
      - rewrite cells_size_map_C8S, LSV. intros a Ha X. unfold winArmS, winVS, winDS in X. fr_lia. }
     
    assert (LOC8 : rw_cells psegsS m8 (ac_sp F - S_DS_FRAME) [CB 232 loc]).
    { eapply rw_cells_transport; [| exact MU8| exact WM8| unfold noteW_GS; cbn; fr_lia].
      eapply rw_cells_transport; [| exact MU7| exact WM7| cbn; exact I].
      eapply rw_cells_transport; [| exact MU6| exact WM6| unfold noteW_GS; cbn; fr_lia].
      eapply rw_cells_transport; [exact LOC| exact MU1| exact WM1| cbn; fr_lia]. }
    unfold arm_postS. cbv beta iota.
    do 31 eexists.
    split; [reflexivity|]. split; [exact FRM8|]. split; [unfold DSL_OK; lia|].
    split; [eexists; exact MC8|]. split; [exact SVC8|]. split; [exact LOC8|]. split; [exact PR08| exact AF8].
  Qed.

   
  Hypothesis BK0S : bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 0%N.
  Hypothesis BKK0S : blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 0%N.

   
  Theorem S_A00_proof_lemma : S_A00_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using LR_FRAME LR_VM Z0S zlibVersion_seg_r2 zlibCompileFlags_seg_r2 compressBound_seg_r2 strlen_spec_r2 P_dsl_u32_S TW
    note_siteGS S_TAIL_REPORT_E1 BK0S BKK0S.
    unfold S_A00_stmt.
    apply arm_stmtSxB_of0; [ apply arm_stmtSx_of; exact info_s_core | exact BK0S | exact BKK0S ].
  Qed.
End Arm0S.
