(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface ZApiMisc Deflate DeflateState InflateState.
Import -(notations) ZIface ZApiMisc Deflate DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Pf Require Import P_A00_line.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites.Ops Require Op0_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_hnO PA_model U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib SU_A00.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require zlibVersion_seg_r2 zlibCompileFlags_seg_r2 compressBound_seg_r2
     strlen_spec_r2 note_siteGSU report_siteGPSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A00_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
 
 
Lemma SU0_ENTRY_arm : SU0_ENTRY = SU_ARM_ENTRY 0.
Proof. vm_compute. reflexivity. Qed.
Lemma SU0_EXIT_depi : SU0_EXIT = SU_DEPI.
Proof. vm_compute. reflexivity. Qed.

 
Definition u32DU (d : DS) : Z * DS :=
  let '(a, d1) := A26D.u16D d in let '(b, d2) := A26D.u16D d1 in (a + 65536 * b, d2).

Lemma dsl_u32_runU : forall (d : DS) (st : PState),
  (DslPrimD.dsl_u32 : MD PState bptr DslZlibS.zt DslZlibS.zobj Z) d st = mret (u32DU d) st.
Proof.
  intros. unfold DslPrimD.dsl_u32, u32DU. unfold bindD, retD, mbind. rewrite A26D.dsl_u16_run. unfold mret.
  cbn [ITree.ebind ITree.bind fst snd].
  destruct (A26D.u16D d) as [a d1]. cbn [fst snd]. rewrite A26D.dsl_u16_run. unfold mret.
  cbn [ITree.ebind ITree.bind fst snd].
  destruct (A26D.u16D d1) as [b d2]. reflexivity.
Qed.

Lemma set_pc_pcU : forall v x, mv_pc (set_pc v x) = x.
Proof. intros v x. destruct v; reflexivity. Qed.
Lemma set_pc_feU : forall v x, mv_frame_end (set_pc v x) = mv_frame_end v.
Proof. intros v x. destruct v; reflexivity. Qed.
Lemma set_pc_set_pcU : forall v x y, set_pc (set_pc v x) y = set_pc v y.
Proof. intros v x y. destruct v; reflexivity. Qed.
Lemma set_pc_arenaU : forall v x, mv_arena (set_pc v x) = mv_arena v.
Proof. intros v x. destruct v; reflexivity. Qed.
Lemma set_pc_hU : forall v x, mv_h (set_pc v x) = mv_h v.
Proof. intros v x. destruct v; reflexivity. Qed.
Lemma set_pc_progU : forall v x, mv_prog (set_pc v x) = mv_prog v.
Proof. intros v x. destruct v; reflexivity. Qed.

 
Lemma u32DU_eq : forall d : DS,
  u32DU d = (fst (A26D.u8D d) + 256 * fst (A26D.u8D (snd (A26D.u8D d)))
             + 65536 * (fst (A26D.u8D (snd (A26D.u8D (snd (A26D.u8D d)))))
                        + 256 * fst (A26D.u8D (snd (A26D.u8D (snd (A26D.u8D (snd (A26D.u8D d)))))))),
             snd (A26D.u8D (snd (A26D.u8D (snd (A26D.u8D (snd (A26D.u8D d)))))))).
Proof.
  intros d. unfold u32DU, A26D.u16D.
  destruct (A26D.u8D d) as [a d1]. cbn [fst snd]. destruct (A26D.u8D d1) as [b d2]. cbn [fst snd].
  destruct (A26D.u8D d2) as [c d3]. cbn [fst snd]. destruct (A26D.u8D d3) as [e d4]. cbn [fst snd]. reflexivity.
Qed.

Section U32Sim.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variables PAY CFG : Z.
  #[local] Notation REL := (vm_rel hp PAY CFG).

   
  Lemma u8_stepU : forall (d : DS) c, REL d c -> vm_wf d ->
    fst (A26D.u8D d) = fst (U_u32.obyte (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c))
    /\ REL (snd (A26D.u8D d)) (set_pc c (snd (U_u32.obyte (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c))))
    /\ vm_wf (snd (A26D.u8D d)) /\ PA_model.dkeep d (snd (A26D.u8D d)).
  Proof using hp PAY CFG.
    intros d c R WF.
    destruct (PA_model.u8_sim hp PAY CFG d c R WF) as (V1 & R1 & W1 & K1).
    rewrite (U_u32.u8_val_obyte c (to_bytes (d_prog d))) in V1.
    rewrite (U_u32.u8_pc_obyte c (to_bytes (d_prog d))) in R1.
    split; [exact V1|]. split; [exact R1|]. split; [exact W1| exact K1].
  Qed.

  Lemma u32_simU : forall (d : DS) c, REL d c -> vm_wf d ->
    fst (u32DU d) = U_u32.u32_val c (to_bytes (d_prog d))
    /\ REL (snd (u32DU d)) (set_pc c (U_u32.u32_pc c (to_bytes (d_prog d))))
    /\ vm_wf (snd (u32DU d)) /\ PA_model.dkeep d (snd (u32DU d)).
  Proof using hp PAY CFG.
    intros d c R WF. rewrite u32DU_eq. unfold U_u32.u32_val, U_u32.u32_pc, U_u32.u32_fun.
    set (P := to_bytes (d_prog d)).
    destruct (u8_stepU d c R WF) as (V1 & R1 & W1 & K1).
    set (d1 := snd (A26D.u8D d)) in *.
    assert (P1 : d_prog d1 = d_prog d) by (destruct K1 as [X _]; exact X).
    destruct (u8_stepU d1 _ R1 W1) as (V2 & R2 & W2 & K2).
    rewrite set_pc_feU, set_pc_pcU, P1 in V2, R2. rewrite set_pc_set_pcU in R2.
    set (d2 := snd (A26D.u8D d1)) in *.
    assert (P2 : d_prog d2 = d_prog d) by (destruct K2 as [X _]; congruence).
    destruct (u8_stepU d2 _ R2 W2) as (V3 & R3 & W3 & K3).
    rewrite set_pc_feU, set_pc_pcU, P2 in V3, R3. rewrite set_pc_set_pcU in R3.
    set (d3 := snd (A26D.u8D d2)) in *.
    assert (P3 : d_prog d3 = d_prog d) by (destruct K3 as [X _]; congruence).
    destruct (u8_stepU d3 _ R3 W3) as (V4 & R4 & W4 & K4).
    rewrite set_pc_feU, set_pc_pcU, P3 in V4, R4. rewrite set_pc_set_pcU in R4.
    fold P in V1, R1, V2, R2, V3, R3, V4, R4.
    destruct (U_u32.obyte (mv_frame_end c) P (mv_pc c)) as [a pc1]; cbn [fst snd] in *.
    destruct (U_u32.obyte (mv_frame_end c) P pc1) as [b pc2]; cbn [fst snd] in *.
    destruct (U_u32.obyte (mv_frame_end c) P pc2) as [e pc3]; cbn [fst snd] in *.
    destruct (U_u32.obyte (mv_frame_end c) P pc3) as [g pc4]; cbn [fst snd] in *.
    split; [rewrite V1, V2, V3, V4; lia|].
    split; [exact R4|]. split; [exact W4|].
    eapply PA_model.dkeep_trans; [exact K1| eapply PA_model.dkeep_trans; [exact K2| eapply PA_model.dkeep_trans; [exact K3| exact K4]]].
  Qed.
End U32Sim.

Lemma u32DU_steps : forall d : DS, d_steps (snd (u32DU d)) = d_steps d.
Proof.
  intros d. rewrite u32DU_eq. cbn [snd].
  rewrite !SU_A15_lib.u8D_stepsSU. reflexivity.
Qed.

Lemma mf_u32DU : forall d : DS, d_pc d <= d_fe d -> mf 0 d (snd (u32DU d)).
Proof.
  intros d H. rewrite u32DU_eq. cbn [snd].
  pose proof (PA_model.prstep_mf _ _ (PA_model.u8D_prstep d) H) as M1.
  pose proof (PA_model.prstep_mf _ _ (PA_model.u8D_prstep _) (PA_model.mf_pcfe _ _ _ M1)) as M2.
  pose proof (PA_model.prstep_mf _ _ (PA_model.u8D_prstep _) (PA_model.mf_pcfe _ _ _ M2)) as M3.
  pose proof (PA_model.prstep_mf _ _ (PA_model.u8D_prstep _) (PA_model.mf_pcfe _ _ _ M3)) as M4.
  replace 0 with (0 + (0 + (0 + 0))) by reflexivity.
  eapply mf_trans; [exact M1| eapply mf_trans; [exact M2| eapply mf_trans; [exact M3| exact M4| lia| lia]| lia| lia]| lia| lia].
Qed.

 
Lemma info_line_r2_lenU : forall slen, 1 <= zlength (Op0_r2.info_line_r2 slen) <= 239.
Proof.
  intros slen. pose proof (PA_model.udecZ_length (compressBound_m slen)) as L2.
  unfold Op0_r2.info_line_r2, zlength. rewrite !length_app.
  generalize dependent (udecZ (compressBound_m slen)). intros u L2.
  repeat match goal with
         | |- context [@length Z ?x] =>
             tryif is_var x then fail else (let n := eval vm_compute in (@length Z x) in change (@length Z x) with n)
         end.
  lia.
Qed.
Lemma info_line_r2_bytesU : forall slen, Forall (fun ch => 0 <= ch < 256) (Op0_r2.info_line_r2 slen).
Proof.
  intros slen. unfold Op0_r2.info_line_r2.
  repeat first [apply bytes_ok_app| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil].
  all: vm_compute; repeat (apply Forall_cons; [split; [discriminate| reflexivity]|]); apply Forall_nil.
Qed.

Lemma cbm_rangeU : forall n, 0 <= compressBound_m n < 2^64.
Proof.
  intros n. unfold compressBound_m, wrap64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  apply Z.mod_pos_bound. lia.
Qed.

 
Definition zver_slackU : list byte :=
  match image_bytes psegsUS (zlibVersion_seg_r2.A_ZVERSION + 4) 7 with Some bs => bs | None => [] end.
Lemma zver_romU : forall m, mem_inv psegsUS m ->
  bytes_at psegsUS m zlibVersion_seg_r2.A_ZVERSION (to_bytes zlibVersion_m ++ Z_to_bv 8 0 :: zver_slackU)
  /\ ~ In (Z_to_bv 8 0) (to_bytes zlibVersion_m) /\ length (to_bytes zlibVersion_m) = 3%nat /\ length zver_slackU = 7%nat.
Proof.
  intros m MI. split; [| split; [cbv; intros H; decompose [or] H; try discriminate; contradiction| split; [reflexivity| vm_compute; reflexivity]]].
  apply ro_bytes_at; [exact MI| cbv; discriminate| vm_compute; discriminate| apply ro_bytes_b_sound; vm_compute; reflexivity].
Qed.

Lemma rw_cells_nilU : forall m A, 0 <= A <= 2^64 -> rw_cells psegsUS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
Lemma cs_mapC8_U0 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.
Lemma mod64_mod32_U0 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

Section Pres0.
  Context {rc : runConstT}.
   
  Lemma presSU_store2U0 : forall F st (L : list block) m m' (W : Z -> Prop) l h l2 h2,
    RHEAP st (ac_lb F ++ L) m -> suactx_ok F -> ac_sp F - SU_DS_FRAME <= l -> ATOP <= l2 -> h2 <= ac_sp F - SU_DS_FRAME ->
    munch [(l, h); (l2, h2)] m m' -> wmono psegsUS m m' -> (forall a, l <= a < h -> W a) ->
    presSU F W m m'.
  Proof using Type.
    intros F st L m m' W l h l2 h2 HP AOK SPL L2 H2B MU WM HW a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold ARM_STACK_SU in ALO.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn.
    unfold pclientSU, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
    - split; [intros Hin; exact (H2 (HW a Hin))| split; [lia| exact I]].
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _).
      split; [lia| split; [lia| exact I]].
    - split; [lia| split; [lia| exact I]].
  Qed.
   
  Lemma presSU_nilU0 : forall F (W : Z -> Prop) m m', munch [] m m' -> wmono psegsUS m m' -> presSU F W m m'.
  Proof using Type.
    intros F W m m' MU WM a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn. exact I.
  Qed.
End Pres0.

 
 
 
Section Arm0SU.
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
  Hypothesis Z0S : zstepS 0%N = Op0_r2.op_info_r2 (ptr:=bptr) ps_so set_so_ps.
  Hypothesis zlibVersion_seg_r2 : zlibVersion_seg_r2.zlibVersion_seg_r2_stmt.
  Hypothesis zlibCompileFlags_seg_r2 : zlibCompileFlags_seg_r2.zlibCompileFlags_seg_r2_stmt.
  Hypothesis compressBound_seg_r2 : compressBound_seg_r2.compressBound_seg_r2_stmt.
  Hypothesis strlen_spec_r2 : strlen_spec_r2.strlen_spec_r2_stmt.
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
  Hypothesis REPORT : report_siteGPSU.report_siteGPSU_stmt.
  Hypothesis BK0S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 0%N.
  Hypothesis BKK0S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 0%N.

  Theorem info_SU : arm_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 0%N.
  Proof using LR_FRAME LR_VM Z0S zlibVersion_seg_r2 zlibCompileFlags_seg_r2 compressBound_seg_r2 strlen_spec_r2 TW NOTE REPORT.
    unfold arm_stmtSU.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MI] DI ROOM NB0 LSV SVC LOC -> -> FC FS GZR.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & C6B & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZB).
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    assert (ESPD : SPD + SU_DS_FRAME = ac_sp F) by (subst SPD; lia).
    assert (SPB : 0 <= SPD <= 2^64) by (unfold ARM_STACK_SU, SU_DS_FRAME, SU_TR_FRAME in *; clear - ALO ALS AL ESPD AAB AB47; lia).
    assert (VND : (SU_VNOTE_DEPTH <=? 20592) = true) by (vm_compute; reflexivity). apply Z.leb_le in VND.
    destruct (SU_A15_lib.u8_pre_ofSU hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    set (P := to_bytes (d_prog d)) in *.
    assert (PB : u8ro psegsUS m (mv_prog c) P) by (rewrite E1; unfold u8ro; subst P; exact PAY).
     
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 0%N d) with (zstepS 0%N d).
    rewrite Z0S. unfold Op0_r2.op_info_r2.
    eapply (SU_A15_lib.implMD_run_bindSU DslPrimD.dsl_u32 u32DU); [intros st0; apply dsl_u32_runU|]. cbv beta.
    destruct (u32_simU hp (ac_pay F) (ac_cfg F) d c REL WF) as (UV & REL4 & WF4 & K4).
    fold P in UV, REL4. rewrite UV.
    rewrite <- SU0_ENTRY_arm.
     
    apply PA_fr_lib.implM_prefix'.
    apply (su_a0_h1 zlibVersion_seg_r2 zlibCompileFlags_seg_r2).
    destruct (stk_split psegsUS m (ac_lo F) SPD (ac_sp F) ST) as [STL STH].
    { unfold SU_DS_FRAME, ARM_STACK_SU in *. lia. }
    assert (PLO : mv_prog c + mv_prog_len c <= ac_lo F).
    { pose proof PRE as (_ & _ & _ & _ & PL & _). rewrite E1, <- PL. subst P.
      rewrite PA_fr_lib.to_bytes_length. unfold zlength in PTOP. lia. }
    eapply evt_cut.
    { eapply (U_u32.dsl_u32_spec SPD (ac_sp F + SU_V_OFF) c P (ac_lo F) m);
        [exact V| exact PB| exact MEMI| exact PRE| exact STL| unfold ARM_STACK_SU, SU_DS_FRAME in *; lia
        | unfold SPD, SU_V_OFF, SU_DS_FRAME; lia| exact PLO]. }
    cbv beta. intros ms1 PO1. unfold U_u32.dsl_u32_post in PO1.
    destruct PO1 as (y1 & y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & STL1).
    set (U := U_u32.u32_val c P) in *.
    set (c4 := set_pc c (U_u32.u32_pc c P)) in *.
    set (d4 := snd (u32DU d)) in *.
    pose proof K4 as (E4P & E4C & E4F & E4H & E4T & E4A & E4B & E4S & E4N & E4OB & E4OW & E4DG & E4TE).
    pose proof PRE as (_ & _ & _ & _ & _ & PCFE & _).
    assert (URG : 0 <= U < 2^32).
    { pose proof (U_u32.u32_bounds (mv_frame_end c) P (mv_pc c) PCFE) as (X & _). unfold U, U_u32.u32_val. exact X. }
    assert (ST1 : stk psegsUS m1 (ac_lo F) (ac_sp F)).
    { eapply stk_merge; [exact STL1| eapply stk_transport_disjoint; [exact STH| exact MU1| exact WM1|]| unfold SU_DS_FRAME, ARM_STACK_SU in *; lia].
      cbn. split; [unfold SU_V_OFF, SU_DS_FRAME in *; lia| split; [lia| exact I]]. }
    assert (MC1 : MemInvSUc librep hp F d4 st m1 c4).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d4 st m m1
                [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD - 32, SPD)] c c4);
        try first [ exact AOK | exact MI | exact MU1 | exact WM1 | exact MI1 | exact ST1 | exact V1 | exact REL4 | exact WF4
                  | apply set_pc_arenaU | apply set_pc_hU | exact E4A | exact E4H | exact E4T | exact E4B | exact E4P | exact E4C
                  | exact E4S | exact E4N | apply u32DU_steps | (rewrite u32DU_steps; apply Z.le_refl) ].
      unfold PA_fr_lib.wbelow. repeat constructor; cbn; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
    assert (PR01 : presSU F (winArmSU F) m m1).
    { eapply (presSU_store2U0 F st (LA ++ LBL) m m1 (winArmSU F) (ac_sp F + SU_V_OFF + 16) (ac_sp F + SU_V_OFF + 24) (SPD - 32) SPD);
        [exact HP| exact AOK| unfold SU_DS_FRAME, SU_V_OFF; lia| unfold ARM_STACK_SU, SU_DS_FRAME in *; lia| lia| exact MU1| exact WM1|].
      intros a Ha. left. unfold winVSU, SU_V_OFF in *. lia. }
     
    rewrite (ret_pc_even SU0_RET_U32) by (unfold SU0_RET_U32; vm_compute; first [reflexivity| split; first [reflexivity| discriminate]]).
    apply (su_a0_h2 compressBound_seg_r2 _ U); [exact URG|].
    apply evt_done.
    replace (Z.land U 1048575) with (U mod 1048576)
      by (change 1048575 with (Z.ones 20); rewrite Z.land_ones by lia; reflexivity).
    assert (FLR : 0 <= zlibCompileFlags_m < 2^32) by (unfold zlibCompileFlags_m; lia).
    pose proof (cbm_rangeU (U mod 1048576)) as CBR.
    assert (OB4 : d_out_bytes d4 + 239 < 2^63) by (rewrite E4OB; unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; lia).
     
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM TW F SPD d4 st m1 c4 ZF_info_r2 (Op0_r2.info_line_r2 (U mod 1048576))
                [PA_lu zlibCompileFlags_m; PA_lu (compressBound_m (U mod 1048576))] SU0_FMT [] []);
        [ exact AOK | exact MC1
        | apply rw_cells_nilU; exact SPB
        | cbn [cells_size]; unfold SU_DS_FRAME in *; clear - ESPD; lia
        | unfold SPD, SU_DS_FRAME; clear - A16; lia
        | apply Z.le_refl
        | unfold ARM_STACK_SU in *; clear - ALS VND; lia
        | cbn [u64s map app]; apply bytes_at_nil; exact SPB
        | vm_compute; reflexivity
        | cbn [Pf_iface.args_static Pf_iface.arg_static app];
          split; [split; [exact FLR| rewrite unsigned_lit by (clear - FLR; lia); reflexivity]|];
          split; [split; [exact CBR| rewrite unsigned_lit by exact CBR; reflexivity]| exact I]
        | unfold Op0_r2.info_line_r2, nl; apply zline_info_r2; [exact FLR| exact CBR]
        | vm_compute; reflexivity
        | apply info_line_r2_lenU
        | apply info_line_r2_bytesU
        | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF, SU_DS_FRAME in *; clear - ESPD; lia
        | exact OB4
        | exact FC ]. }
    cbv beta. intros [] d6' st6 ms6 PO6.
    destruct PO6 as (o0 & o1 & o2 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FC6 & Ed6 & MC6
                     & FRc6 & PR6 & MU6 & WM6).
    cbn [snd] in Ed6. subst d6'.
    set (l1 := Op0_r2.info_line_r2 (U mod 1048576)) in *.
    assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply info_line_r2_lenU).
    set (d6 := PA_model.vnote_d true l1 d4) in *.
    match type of MC6 with MemInvSUc _ _ _ _ _ _ ?cx => set (c6 := cx) in * end.
    pose proof MC6 as (LA6 & LBL6 & V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & C6B6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36
                       & ERR6 & UP6 & UR6 & SYS6 & SB6 & MEMI6 & ST6 & AUX6 & GZB6).
     
    rewrite (ret_pc_even SU0_RET_NOTE) by (unfold SU0_RET_NOTE; vm_compute; first [reflexivity| split; first [reflexivity| discriminate]]).
    destruct (zver_romU m6 MEMI6) as (VSTR & VNONUL & VLEN & SLEN).
    apply PA_fr_lib.implM_prefix'.
    apply (su_a0_h3 strlen_spec_r2 _ zlibVersion_seg_r2.A_ZVERSION (to_bytes zlibVersion_m) zver_slackU m6 FR6 fc6);
      [ unfold zlibVersion_seg_r2.A_ZVERSION; cbn; lia| exact VSTR| exact VNONUL| rewrite VLEN, SLEN; vm_compute; intros Hc; discriminate Hc
      | exact MEMI6|].
    intros m7 z5 z6 z7 z15 z16 z17 z28 z29 z30 z31 MU7 WM7 MI7 BY7.
    assert (ST7 : stk psegsUS m7 (ac_lo F) (ac_sp F))
      by (eapply stk_transport_disjoint; [exact ST6| exact MU7| exact WM7| cbn; exact I]).
    assert (V7 : VAT psegsUS m7 (ac_sp F + SU_V_OFF) c6)
      by (unfold VAT in *; eapply rw_cells_transport; [exact V6| exact MU7| exact WM7| cbn; exact I]).
    assert (MC7 : MemInvSUc librep hp F d6 st6 m7 c6).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d6 d6 st6 m6 m7 [] c6 c6);
        first [ exact AOK | exact MC6 | exact MU7 | exact WM7 | exact MI7 | exact ST7 | exact V7 | exact REL6 | exact WF6
              | reflexivity | apply Z.le_refl | constructor ]. }
    assert (PR67 : presSU F (winArmSU F) m6 m7) by (apply presSU_nilU0; [exact MU7| exact WM7]).
    apply evt_done.
     
    replace (Z_to_bv 64 (Z.of_nat (length (to_bytes zlibVersion_m)))) with (Z_to_bv 64 (zlength zlibVersion_m))
      by (f_equal; vm_compute; reflexivity).
    assert (MF04 : mf 0 d d4) by (apply mf_u32DU; exact RM1).
    assert (MF06 : mf (0 + 1) d d6).
    { eapply mf_trans; [exact MF04| apply PA_model.vnote_d_mf; [lia| exact (PA_model.mf_pcfe _ _ _ MF04)]| lia| lia]. }
    assert (OB6 : d_out_bytes d6 + 239 < 2^63).
    { pose proof (mf_out_bytes _ _ _ MF06) as Xa. unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. lia. }
    eapply implMD_bind.
    { eapply (REPORT librep hp LR_FRAME LR_VM TW F SPD d6 st6 m7 c6 (s"  version") zlibVersion_m SU0_STRV
                zlibVersion_seg_r2.A_ZVERSION 0 []);
        [ exact AOK | exact MC7
        | apply rw_cells_nilU; exact SPB
        | cbn [cells_size]; unfold SU_DS_FRAME in *; clear - ESPD; lia
        | unfold SPD, SU_DS_FRAME; clear - A16; lia
        | apply Z.le_refl
        | unfold ARM_STACK_SU in *; clear - ALS VND; lia
        | vm_compute; reflexivity
        | cbn; lia
        | lia
        | cbv; repeat first [apply Forall_nil| apply Forall_cons; [split; [discriminate| reflexivity]|]]
        | unfold u8ro, F_fmt_fp_lib.zb; exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) BY7))
        | unfold zlibVersion_seg_r2.A_ZVERSION; cbn; lia
        | unfold zlibVersion_seg_r2.A_ZVERSION, zlength; cbn; lia
        | exact OB6
        | exact FC6 ]. }
    cbv beta. intros [] d8' st8 ms8 PO8.
    destruct PO8 as (p0 & p1 & p2 & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & p3 & p4 & p5 & p6 & FR8 & fc8 & m8 & -> & FC8 & Ed8 & MC8
                     & FRc8 & PR8 & MU8 & WM8).
    cbn [snd] in Ed8. subst d8'.
    set (l2 := firstn 239 (report_line (s"  version") 0 zlibVersion_m)) in *.
    assert (LL2 : zlength l2 <= 239) by (subst l2; unfold zlength; rewrite length_firstn; lia).
    set (d8 := PA_model.vnote_d true l2 d6) in *.
     
    rewrite (ret_pc_even SU0_RET_REPORT) by (unfold SU0_RET_REPORT; vm_compute; first [reflexivity| split; first [reflexivity| discriminate]]).
    apply implMD_ret.
    apply su_a0_c7.
    rewrite SU0_EXIT_depi.
    apply evt_done.
    assert (MF08 : mf (0 + 1 + 1) d d8).
    { eapply mf_trans; [exact MF06| apply PA_model.vnote_d_mf; [exact LL2| exact (PA_model.mf_pcfe _ _ _ MF06)]| lia| lia]. }
    assert (AF8 : arm_frame d d8) by (eapply mf_arm_frame; [exact MF08| vm_compute; discriminate]).
    assert (PR08 : presSU F (winArmSU F) m m8).
    { eapply PA_fr_lib.presSU_trans; [exact PR01|]. eapply PA_fr_lib.presSU_trans.
      - eapply PA_hnO.presSU_weakenO; [| exact PR6]. intros a Ha. left. exact Ha.
      - eapply PA_fr_lib.presSU_trans; [exact PR67|].
        eapply PA_hnO.presSU_weakenO; [| exact PR8]. intros a Ha. left. exact Ha. }
    assert (CSV : Z.of_nat (cells_size (map C8 sv)) = 104) by (rewrite cs_mapC8_U0, LSV; reflexivity).
    assert (SV8 : rw_cells psegsUS m8 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply (PA_hnO.rw_cells_presSU_keepO F (winArmSU F) m m8); [exact SVC| exact PR08| unfold SU_DS_SAVES_OFF; subst SPD; lia
        | rewrite CSV; unfold SU_DS_SAVES_OFF, SU_DS_FRAME, SU_TR_FRAME in *; lia|].
      intros a Ha X. rewrite CSV in Ha. unfold SPD in Ha.
      unfold winArmSU, winVSU, winDSU, SU_DS_SAVES_OFF, SU_V_OFF, SU_DS_FRAME in *. destruct X as [X|X]; lia. }
    assert (LOC8 : rw_cells psegsUS m8 SPD [CB 248 loc]).
    { eapply rw_cells_transport; [| exact MU8| exact WM8| unfold note_siteGSU.noteW_GSU; cbn;
        unfold SU_V_OFF, ARM_STACK_SU, SU_DS_FRAME in *; clear - ALO ALS AL ESPD; lia].
      eapply rw_cells_transport; [| exact MU7| exact WM7| cbn; exact I].
      eapply rw_cells_transport; [| exact MU6| exact WM6| unfold note_siteGSU.noteW_GSU; cbn;
        unfold SU_V_OFF, ARM_STACK_SU, SU_DS_FRAME in *; clear - ALO ALS AL ESPD; lia].
      eapply rw_cells_transport; [exact LOC| exact MU1| exact WM1| cbn; unfold SU_V_OFF, SU_DS_FRAME in *; lia]. }
    unfold arm_postSU. cbv beta iota.
    do 31 eexists.
    split; [reflexivity|]. split; [exact FC8|]. split; [unfold DSL_OK; lia|].
    split; [eexists; exact MC8|]. split; [exact SV8|]. split; [exact LOC8|]. split; [exact PR08| exact AF8].
  Qed.

   
  Theorem SU_A00_proof : SU_A00.SU_A00_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using LR_FRAME LR_VM Z0S zlibVersion_seg_r2 zlibCompileFlags_seg_r2 compressBound_seg_r2 strlen_spec_r2 TW NOTE REPORT
    BK0S BKK0S.
    unfold SU_A00.SU_A00_stmt.
    apply arm_stmtSUxB_of0; [apply arm_stmtSUx_of; exact info_SU| exact BK0S| exact BKK0S].
  Qed.
End Arm0SU.
