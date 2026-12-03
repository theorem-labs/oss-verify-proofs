(*                     (api r2          PLAIN, pin                     , lps         ): PROOF of row P_A00 = ARM 0 (info) on r2.
   The port of 11-15 D17b/DP/Sp/P_infoO.v (info_O; w2's plain-tactic source) to the r2 vocabulary: the r2 frame (V = SPF + 520),
   the r2 loop registers (s10 = cfg_len, no s10 binder), the r2 pactx_ok (7 conjuncts,            C1), free librep / hp (R1,    ,
   R7), the shared sites as Section hypotheses (R3), and the r2 model of op 0 (R4, sites/ops/Op0_r2.v).
   r2's op 0 (dsl.c fa6ddf48 l.779-787): sl <- dsl_u32 ; note "info flags=%08lx cbound=%lu\n" ; report "  version" ; DSL_OK.
   The machine walk of arm 0's own instructions is D17b/DP/Tr2/Pf/P_A00_walk (a0_h, a0_s6, a0_s8); the r2 line's rendering is
   D17b/DP/Tr2/Pf/P_A00_line (zline_info_r2). SECTION HYPOTHESES, with sources:
     LR_FRAME, LR_VM        arm_machP.lr_frame / lr_vm shapes (   )  <- 11-15 P_infoO.v:128-134 (the four frame laws of librepP)
     TW                     towrite_stmt                              <- 11-15 P_infoO.v:137
     Z0                     zstepD 0 = op_info_r2                     <- 11-15 P_infoO.v:138 (ZArmsGen.op_info), changed by R4
     zlibVersion_seg_r2, zlibCompileFlags_seg_r2, compressBound_seg_r2 <- 11-15 P_zmisc.v:78 / :87 / :113 (proved lemmas, R3 sites)
     strlen_spec_r2         <- 11-15 Pf/F_strlen.v:181 (R3 site, PROVED by       )
     note_siteG_r2          <- 11-15 A_noteGO.v:76 (R3 site)
     report_siteGP_r2       <- 11-15 A_reportGO.v (R3 site)
     tail_rc0_s3_r2         <- 11-15 P_tails_x.v:70 tail_201c (R3 site,       's acct_tailK_r2.v)
     acct_from_tailK_r2     <- 11-15 P_infO_lib.v:243 (R3 site,       's acct_tailK_r2.v)
   The core theorem is arm_stmtP-shaped (     the xB lift is the shared sites/ArmBud_r2.v with BK0 / BKK0). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface ZChecksum ZApiMisc Deflate DeflateState InflateState.
Import -(notations) ZIface ZChecksum ZApiMisc Deflate DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require U_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag PA_model PA_lib PA_fr_lib PA_minv PA_hnO.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD SpinePure ArmKitP BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import
     zlibVersion_seg_r2 zlibCompileFlags_seg_r2 compressBound_seg_r2 strlen_spec_r2 note_siteG_r2 report_siteGP_r2 acct_tailK_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Import Op0_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A00.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_A00_line P_A00_walk.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** the r2 line (image-free)                                           *)
(* ===================================================================== *)
(* ZF_info_r2 and zline_info_r2 (the r2 format and its rendering) are in P_A00_line *)

(** the line's length and bytes: everything but the decimal cbound is a constant (hex8 169 computes), so no hexw lemma is
    needed (11-15 used P_fr_mut2.hexw_length / bytes_ok_hexw, not built on r2) *)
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

Lemma cbm_range : forall n, 0 <= compressBound_m n < 2^64.
Proof.
  intros n. unfold compressBound_m, wrap64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  apply Z.mod_pos_bound. lia.
Qed.

(* ===================================================================== *)
(** ** the model's 32-bit read as a pure function, pointwise (11-15 P_infoO.v:90-115) *)
(* ===================================================================== *)
Definition u32DO (d : DS) : Z * DS :=
  let '(a, d1) := A26D.u16D d in let '(b, d2) := A26D.u16D d1 in (a + 65536 * b, d2).

Lemma dsl_u32_runO : forall (d : DS) (st : PState),
  (DslPrimD.dsl_u32 : MD PState bptr DslZlib.zt DslZlib.zobj Z) d st = mret (u32DO d) st.
Proof.
  intros. unfold DslPrimD.dsl_u32, u32DO. unfold bindD, retD, mbind. rewrite A26D.dsl_u16_run. unfold mret.
  cbn [ITree.ebind ITree.bind fst snd].
  destruct (A26D.u16D d) as [a d1]. cbn [fst snd]. rewrite A26D.dsl_u16_run. unfold mret.
  cbn [ITree.ebind ITree.bind fst snd].
  destruct (A26D.u16D d1) as [b d2]. reflexivity.
Qed.

Lemma u8_stepO : forall (hp : option DslZlib.zobj -> Z -> Prop) (PAY CFG : Z) (d : DS) (c : vmc),
  vm_rel hp PAY CFG d c -> vm_wf d -> d_pc d <= d_fe d -> dinv d ->
  fst (A26D.u8D d) = u8_val c (to_bytes (d_prog d)) /\ vm_rel hp PAY CFG (snd (A26D.u8D d)) (nx c) /\ vm_wf (snd (A26D.u8D d))
  /\ dkeep d (snd (A26D.u8D d)) /\ mf 0 d (snd (A26D.u8D d)) /\ dinv (snd (A26D.u8D d))
  /\ d_pc (snd (A26D.u8D d)) <= d_fe (snd (A26D.u8D d)).
Proof.
  intros hp PAY CFG d c R WF PC DI.
  pose proof (u8_sim hp PAY CFG d c R WF) as (A & B & C & D).
  pose proof (u8D_prstep d) as PS. pose proof (prstep_mf _ _ PS PC) as MF.
  split; [exact A|]. split; [exact B|]. split; [exact C|]. split; [exact D|]. split; [exact MF|].
  split; [exact (prstep_dinv _ _ PS PC DI)| exact (mf_pcfe _ _ _ MF)].
Qed.

(** the model's `sl &        ` from the three pieces the image keeps (11-15 P_infoO_head.v len20O) *)
Lemma len20O : forall b0 b1 b2 b3, 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  Z.land (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) 1048575 = Z.lor (Z.lor (b1 * 256) b0) (b2 mod 16 * 65536).
Proof.
  intros b0 b1 b2 b3 R0 R1 R2 R3.
  rewrite (StrFun.lor_add (b1 * 256) b0 8) by (try lia; clear - R1; Z.div_mod_to_equations; lia).
  assert (RM : 0 <= b2 mod 16 < 16) by (apply Z.mod_pos_bound; lia).
  rewrite (StrFun.lor_add' (b1 * 256 + b0) (b2 mod 16 * 65536) 16)
    by (try lia; clear - RM; Z.div_mod_to_equations; lia).
  change 1048575 with (Z.ones 20). rewrite Z.land_ones by lia.
  clear - R0 R1 R2 R3. Z.div_mod_to_equations. lia.
Qed.

(** the version string "1.4" in the r2 image, with strlen's slack (11-15 P_zmisc.v zver_rom, the r2 bytes) *)
Definition zver_slack : list byte :=
  match image_bytes psegs (A_ZVERSION + 4) 7 with Some bs => bs | None => [] end.
Lemma zver_rom : forall m, mem_inv psegs m ->
  bytes_at psegs m A_ZVERSION (to_bytes zlibVersion_m ++ Z_to_bv 8 0 :: zver_slack)
  /\ ~ In (Z_to_bv 8 0) (to_bytes zlibVersion_m) /\ length (to_bytes zlibVersion_m) = 3%nat /\ length zver_slack = 7%nat.
Proof.
  intros m MI. split; [| split; [cbv; intros H; decompose [or] H; try discriminate; contradiction| split; [reflexivity| vm_compute; reflexivity]]].
  apply ro_bytes_at; [exact MI| cbv; discriminate| vm_compute; discriminate| apply ro_bytes_b_sound; vm_compute; reflexivity].
Qed.

(* the three small pure lemmas of the 11-15 closure with no built r2 twin (   , same names) *)
(** 11-15 D17b/DP/Sp/P_arm_lib.v:76 *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.
(** 11-15 D17b/DP/Sp/P_infO_lib.v:111 *)
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
(* presP_weakenO and rw_cells_presP_keepO:          's r2 edition D17b/DP/Tr2/Sp/PA_hnO (built in      ) *)

Section Arm0R2.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  Hypothesis TW : towrite_stmt.
  Hypothesis Z0 : zstepD 0%N = op_info_r2 (ptr:=bptr) ps_so set_so_ps.
  Hypothesis zlibVersion_seg_r2 : zlibVersion_seg_r2_stmt.
  Hypothesis zlibCompileFlags_seg_r2 : zlibCompileFlags_seg_r2_stmt.
  Hypothesis compressBound_seg_r2 : compressBound_seg_r2_stmt.
  Hypothesis strlen_spec_r2 : strlen_spec_r2_stmt.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.
  Hypothesis tail_rc0_s3_r2 : tail_rc0_s3_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (** a callee that wrote NOTHING (strlen: munch []): the invariant and the window ride through (11-15 P_infoO.v:145) *)
  Lemma minvc_nilO : forall F (d : DS) st m m' c,
    pactx_ok F -> MINVC F d st m c -> munch [] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    MINVC F d st m' c /\ presP F (winVP F) m m'.
  Proof.
    intros F d st m m' c AOK MC MU WM MI'.
    pose proof MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (ST' : stk psegs m' (ac_lo F) (ac_sp F))
      by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| first [exact I| cbn; exact I| constructor| cbn; lia]]).
    assert (BAND' : PCONSTS_any F m')
      by (eapply pconsts_transport; [exact BAND| exact MU| exact WM| first [exact I| cbn; exact I| constructor| cbn; lia]
                                                                  | first [exact I| cbn; exact I| constructor| cbn; lia]]).
    assert (V' : VAT psegs m' (ac_sp F + P_V_OFF) c)
      by (unfold VAT in *; eapply rw_cells_transport; [exact V| exact MU| exact WM| first [exact I| cbn; exact I| constructor| cbn; lia]]).
    split.
    - eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d st m m' [] c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND'| exact MU| exact WM| exact MI'| exact ST'| exact V'| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow; constructor).
      all: unfold zlength in *; lia.
    - eapply (presP_arm F st LA LBL m m' [] []); [exact HP| exact AOK| exact MU| exact WM| apply wpres_nil| intros iv []].
  Qed.

  Theorem info_r2_core : @arm_stmtP rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp 0%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    destruct BAND as (af & rp & PC).
    destruct PSCR as ((scr & SB0) & (hn & SB1) & (hl & SB2) & (loc & SB3)). unfold P_HN_OFF, P_S_OFF, P_LOCALS_OFF in SB1, SB2, SB3.
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 0%N d) with (zstepD 0%N d).
    rewrite Z0. unfold op_info_r2.
    unfold arm_regsP. rewrite <- P_A0_ENTRY_arm. unfold wz in *.
    set (P := to_bytes (d_prog d)) in *.
    (* ---- the model: sl <- dsl_u32, as four byte steps ---- *)
    eapply (implMD_run_bind DslPrimD.dsl_u32 u32DO); [intros st0; apply dsl_u32_runO|].
    unfold u32DO, A26D.u16D.
    destruct (u8_stepO hp (ac_pay F) (ac_cfg F) d c REL WF RM1 DI) as (UB1 & REL1 & WF1 & K1 & MF1 & DI1 & PC1).
    destruct (A26D.u8D d) as [b0 d1] eqn:EU1.
    rewrite ?EU1 in UB1, REL1, WF1, K1, MF1, DI1, PC1.
    cbn [fst snd] in UB1, REL1, WF1, K1, MF1, DI1, PC1 |- *.
    fold P in UB1.
    pose proof K1 as (K1P & _).
    destruct (u8_stepO hp (ac_pay F) (ac_cfg F) d1 (nx c) REL1 WF1 PC1 DI1) as (UB2 & REL2 & WF2 & K2 & MF2 & DI2 & PC2).
    destruct (A26D.u8D d1) as [b1 d2] eqn:EU2.
    rewrite ?EU2 in UB2, REL2, WF2, K2, MF2, DI2, PC2.
    cbn [fst snd] in UB2, REL2, WF2, K2, MF2, DI2, PC2 |- *.
    pose proof K2 as (K2P & _).
    destruct (u8_stepO hp (ac_pay F) (ac_cfg F) d2 (nx (nx c)) REL2 WF2 PC2 DI2) as (UB3 & REL3 & WF3 & K3 & MF3 & DI3 & PC3).
    destruct (A26D.u8D d2) as [b2 d3] eqn:EU3.
    rewrite ?EU3 in UB3, REL3, WF3, K3, MF3, DI3, PC3.
    cbn [fst snd] in UB3, REL3, WF3, K3, MF3, DI3, PC3 |- *.
    pose proof K3 as (K3P & _).
    destruct (u8_stepO hp (ac_pay F) (ac_cfg F) d3 (nx (nx (nx c))) REL3 WF3 PC3 DI3) as (UB4 & REL4 & WF4 & K4 & MF4 & DI4 & PC4).
    destruct (A26D.u8D d3) as [b3 d4] eqn:EU4.
    rewrite ?EU4 in UB4, REL4, WF4, K4, MF4, DI4, PC4.
    cbn [fst snd] in UB4, REL4, WF4, K4, MF4, DI4, PC4 |- *.
    rewrite K1P in UB2. rewrite K2P, K1P in UB3. rewrite K3P, K2P, K1P in UB4.
    fold P in UB2, UB3, UB4.
    pose proof (u8_val_range c P) as BR0. rewrite <- UB1 in BR0.
    pose proof (u8_val_range (nx c) P) as BR1. rewrite <- UB2 in BR1.
    pose proof (u8_val_range (nx (nx c)) P) as BR2. rewrite <- UB3 in BR2.
    pose proof (u8_val_range (nx (nx (nx c))) P) as BR3. rewrite <- UB4 in BR3.
    match goal with |- context [Z.land ?u 1048575] =>
      replace (Z.land u 1048575) with (info_n c P)
        by (unfold info_n; rewrite <- UB1, <- UB2, <- UB3; rewrite <- (len20O b0 b1 b2 b3) by lia; f_equal; lia)
    end.
    assert (MF04 : mf 0 d d4).
    { replace 0 with (0 + 0 + 0 + 0) by reflexivity.
      eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF1| exact MF2| lia| lia]| exact MF3| lia| lia]| exact MF4| lia| lia]. }
    assert (K04 : dkeep d d4)
      by (eapply dkeep_trans; [exact K1| eapply dkeep_trans; [exact K2| eapply dkeep_trans; [exact K3| exact K4]]]).
    pose proof K04 as (E4P & E4C & E4F & E4H & E4T & E4A & E4B & E4S & E4N & E4OB & E4OW & E4DG & E4TE).
    set (c4 := nx (nx (nx (nx c)))) in *.
    assert (EAR4 : mv_arena c4 = mv_arena c) by reflexivity.
    assert (EHV4 : mv_h c4 = mv_h c) by reflexivity.
    assert (OB4 : d_out_bytes d4 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF04) as Xa; clear - Xa RM3; lia).
    pose proof (mf_pcfe _ _ _ MF04) as PC4'.
    pose proof (info_n_range c P) as NR.
    pose proof (cbm_range (info_n c P)) as CBR.
    assert (FLR : 0 <= zlibCompileFlags_m < 2^32) by (unfold zlibCompileFlags_m; lia).
    (* ==== target_run+0x450 .. the note's call, on the machine ==== *)
    assert (PB : u8ro psegs m (mv_prog c) P) by (rewrite E1; unfold u8ro; subst P; exact PAY).
    apply implM_prefix'.
    eapply (a0_h zlibVersion_seg_r2 zlibCompileFlags_seg_r2 compressBound_seg_r2 _ (ac_sp F) c P m FR fc);
      [lia| lia| exact V| exact PB| exact MEMI| exact PRE| rewrite E1, E2; clear - PTOP CE ALO AL; unfold zlength in *; lia|].
    intros m1 V1 PB1 MI1 MU1 WM1. fold c4 in V1.
    apply evt_done.
    (* the invariant at m1: V's cursor moved, nothing else *)
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1)
      by (eapply pconsts_transport; [exists af, rp; exact PC| exact MU1| exact WM1| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).
    assert (MC1 : MINVC F d4 st m1 c4).
    { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d4 st m m1 _ c c4 LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| exact REL4| exact WF4
                  | exact E4A| exact E4H| exact E4T| exact E4B| exact E4P| exact E4C| exact E4S| exact E4N| exact EAR4| exact EHV4].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    assert (PR01 : presP F (winVP F) m m1).
    { eapply (presP_arm F st LA LBL m m1 _ []); [exact HP| exact AOK| exact MU1| exact WM1| | intros iv []].
      apply wpres_cons_V; [unfold P_V_OFF; lia| unfold P_V_OFF; lia|]. apply wpres_nil. }
    (* ==== the note ==== *)
    eapply implMD_bind.
    { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d4 st m1 c4 ZF_info_r2 (info_line_r2 (info_n c P))
                [PA_lu zlibCompileFlags_m; PA_lu (compressBound_m (info_n c P))] P_A0_FMT [] []).
      (* THE NOTE SITE's SIDE GOALS, ONE NAMED BULLET EACH, in the order of note_siteG_r2_body's premises *)
      - (* N1  pactx_ok F *) exact AOK.
      - (* N2  MINVC F d st m c *) exact MC1.
      - (* N3  FRAME: the caller's cells from sp to SPF: none *) apply rw_cells_nil17; lia.
      - (* N4  FRAME-SIZE: sp + |frame| = ac_sp F *) cbn; lia.
      - (* N5  SP-ALIGN: sp mod 16 = 0 *) exact A16.
      - (* N6  SP-LOW: ac_lo F + P_VNOTE_DEPTH_r2 <= sp *) unfold P_VNOTE_DEPTH_r2; lia.
      - (* N7  STW-BYTES: no stack word *) cbn [u64s map app]; apply bytes_at_nil; lia.
      - (* N8  FMT: fmt_static_r2 A fmt = true *) vm_compute; reflexivity.
      - (* N9  ARGS: the six argument registers ++ stw against args *)
        cbn [args_static_r2 arg_static_r2 app].
        split; [split; [exact FLR| rewrite unsigned_lit by (clear - FLR; lia); reflexivity]|].
        split; [split; [exact CBR| rewrite unsigned_lit by exact CBR; reflexivity]| exact I].
      - (* N10 RENDERS: renders fmt args line *)
        unfold info_line_r2, nl; apply zline_info_r2; [exact FLR| exact CBR].
      - (* N11 FP-CALLS *) vm_compute; reflexivity.
      - (* N12 LINE-LEN *) apply info_line_r2_len.
      - (* N13 LINE-BYTES *) apply info_line_r2_bytes.
      - (* N14 STW-TOP: sp + 8 * zlength stw <= ac_sp F + 520 *) unfold zlength; cbn [length Z.of_nat]; lia.
      - (* N15 OUT-ROOM *) exact OB4.
      - (* N16 frm0 fc *) exact FRM. }
    cbv beta. intros [] d6' st6 ms6 PO6.
    destruct PO6 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MC6 & FRc6 & PR6 & MU6 & WM6).
    cbn [snd] in Ed6. subst d6'. cbn [snd] in MC6.
    set (l1 := info_line_r2 (info_n c P)) in *.
    assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply info_line_r2_len).
    change (vnote_d_r2 true l1 d4) with (vnote_d true l1 d4) in *.
    assert (DI6 : dinv (vnote_d true l1 d4)) by (apply vnote_d_dinv; [clear - LL1; lia| exact OB4| exact DI4]).
    assert (MF06 : mf 1 d (vnote_d true l1 d4)).
    { replace 1 with (0 + 1) by reflexivity. eapply mf_trans; [exact MF04| apply vnote_d_mf; [clear - LL1; lia| exact PC4']| lia| lia]. }
    set (d6 := vnote_d true l1 d4) in *.
    match type of MC6 with MemInvPc _ _ _ _ _ _ ?cx => set (c6 := cx) in * end.
    rewrite (ret_pc_even P_A0_RET_NOTE) by (unfold P_A0_RET_NOTE; cbn; lia).
    assert (OB6 : d_out_bytes d6 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF06) as Xa; clear - Xa RM3; lia).
    (* ==== target_run+0x19b4: strlen(version) ; the report ==== *)
    pose proof MC6 as (LA6 & LBL6 & errv6 & V6 & REL6 & WF6 & BAND6 & CH6 & SCR6 & HP6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36 & ERR6 & UP6 & UR6 & MEMI6 & ST6 & AUX6).
    pose proof (zver_rom m6 MEMI6) as (VSTR & VNONUL & VLEN & SLEN).
    apply implM_prefix'.
    eapply (a0_s6 strlen_spec_r2 _ (ac_sp F) A_ZVERSION (to_bytes zlibVersion_m) zver_slack m6 FR6 fc6);
      [unfold A_ZVERSION; lia| exact VSTR| exact VNONUL| rewrite VLEN, SLEN; vm_compute; intros Hc; discriminate Hc| exact MEMI6|].
    intros m7 z5 z6 z7 z15 z16 z17 z28 z29 z30 z31 MU7 WM7 MI7 BY7.
    destruct (minvc_nilO F d6 st6 m6 m7 c6 AOK MC6 MU7 WM7 MI7) as (MC7 & PR67).
    replace (Z.of_nat (length (to_bytes zlibVersion_m))) with (zlength zlibVersion_m) by (vm_compute; reflexivity).
    apply evt_done.
    eapply implMD_bind.
    { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d6 st6 m7 c6 (s"  version") zlibVersion_m
                P_A0_STR_VERSION A_ZVERSION 0 []).
      (* THE REPORT SITE's SIDE GOALS, ONE NAMED BULLET EACH, in the order of report_siteGP_r2_body's premises *)
      - (* R1  pactx_ok F *) exact AOK.
      - (* R2  MINVC F d st m c *) exact MC7.
      - (* R3  FRAME: none *) apply rw_cells_nil17; lia.
      - (* R4  FRAME-SIZE *) cbn; lia.
      - (* R5  SP-ALIGN *) exact A16.
      - (* R6  SP-LOW *) unfold P_VNOTE_DEPTH_r2; lia.
      - (* R7  WHAT-ROW: str_static_r2 W what = true *) vm_compute; reflexivity.
      - (* R8  WHAT-LEN *) cbn; lia.
      - (* R9  RV-RANGE *) lia.
      - (*     P-BYTES *) cbv; repeat first [apply Forall_nil| apply Forall_cons; [split; [discriminate| reflexivity]|]].
      - (*     P-ROM *) exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) BY7)).
      - (*     P-LOW *) unfold A_ZVERSION; lia.
      - (*     P-HIGH *) unfold A_ZVERSION, zlength; cbn; lia.
      - (*     OUT-ROOM *) exact OB6.
      - (*     frm0 fc *) exact FRM6. }
    cbv beta. intros [] d8' st8 ms8 PO8.
    destruct PO8 as (p0 & p1 & p2 & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & p3 & p4 & p5 & p6 & FR8 & fc8 & m8 & -> & FRM8 & Ed8 & MC8 & FRc8 & PR8 & MU8 & WM8).
    cbn [snd] in Ed8. subst d8'. cbn [snd] in MC8.
    set (l2 := firstn 239 (report_line (s"  version") 0 zlibVersion_m)) in *.
    assert (LL2 : zlength l2 <= 239) by (subst l2; unfold zlength; rewrite length_firstn; clear; lia).
    change (vnote_d_r2 true l2 d6) with (vnote_d true l2 d6) in *.
    assert (DI8 : dinv (vnote_d true l2 d6)) by (apply vnote_d_dinv; [exact LL2| exact OB6| exact DI6]).
    assert (MF08 : mf 2 d (vnote_d true l2 d6)).
    { replace 2 with (1 + 1) by reflexivity. eapply mf_trans; [exact MF06| apply vnote_d_mf; [exact LL2| exact (mf_pcfe _ _ _ MF06)]| lia| lia]. }
    set (d8 := vnote_d true l2 d6) in *.
    match type of MC8 with MemInvPc _ _ _ _ _ _ ?cx => set (c8 := cx) in * end.
    rewrite (ret_pc_even P_A0_RET_REP) by (unfold P_A0_RET_REP; cbn; lia).
    (* the window from m to m8: V alone *)
    assert (PR08 : presP F (winVP F) m m8).
    { eapply presP_trans; [exact PR01|]. eapply presP_trans; [exact PR6|]. eapply presP_trans; [exact PR67| exact PR8]. }
    assert (PSCR8 : pscratch F m8).
    { unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF.
      split; [exists scr| split; [exists hn| split; [exists hl| exists loc]]];
        (eapply (rw_cells_presP_keepO F (winVP F) m m8); [eassumption| exact PR08| lia| cbn; lia|];
         intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia). }
    assert (PRA8 : presP F (winArmP F) m m8)
      by (eapply presP_weakenO; [| exact PR08];
          intros a Ha; unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *; right; right; lia).
    assert (AF8 : arm_frame d d8) by (eapply mf_arm_frame; [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    (* ==== ret DSL_OK ; target_run+0x19dc: j +0x1f70 ; the rc 0 digest piece and the accounting ==== *)
    apply implMD_ret. apply evt_done. cbn [fst snd].
    rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
    destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 0%N d d8 m m8 st8 c8 DSL_OK AOK NOK NLE NSK ltac:(unfold DSL_OK; lia) MC8 PSCR8 PRA8 DI8 AF8)
      as (WFC8 & V8' & MEMI8' & SP0 & SPB & PRC8 & TK).
    eapply (a0_s8 _ m8 FR8 fc8).
    eapply (tail_rc0_s3_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c8 FR8 fc8 WFC8 m8 0); [lia| exact V8'| exact MEMI8'|].
    eapply TK. exact FRM8.
  Qed.

  (** the budget lift (   ): the shared sites/ArmBud_r2.v (         , PROVED) at k = 0 *)
  Hypothesis BK0 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 0%N.
  Hypothesis BKK0 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 0%N.

  (** THE ROW'S THEOREM: the fixed statement Tr2/Seg/P_A00.P_A00_stmt at the Section Variables *)
  Theorem P_A00_proof_lemma : P_A00_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold P_A00_stmt.
    apply (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 0%N);
      [apply arm_stmtPx_of; exact info_r2_core| exact BK0| exact BKK0].
  Qed.
End Arm0R2.
