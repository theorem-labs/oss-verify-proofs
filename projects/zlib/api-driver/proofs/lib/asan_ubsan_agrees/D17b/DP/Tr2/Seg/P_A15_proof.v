(*                       segment P_A15 = ARM 15 (inf_reset) of the r2 PLAIN target_run (api r2         , pin            ,
   lps         ), the proof of the fixed statement D17b/DP/Tr2/Seg/P_A15.P_A15_stmt (= Tr2/ArmStmtP.arm_stmtPxB 15).
   Port of the 11-15 arm 15 proof D17b/DP/Sp/P_resetOW.v (reset_O_whole) = P_resetO.v (reset_O, the dispatch) +
   P_resetO0.v (r0_tailO, which = 0) + P_resetO2.v (r2_tailO, the Reset2 path), by symbol plus offset, with
   - the r2 machine walk of the arm's own 107 instructions: P_A15_head / A15_tail (target_run+0x98c .. +0x3ac8);
   - the r2 op model (RULING R4): Z15 : zstepD 15 = sites/ops/Op15_r2.op_inf_reset_r2P (which = choice(2), no ResetKeep);
   - the shared facts as Section hypotheses over the FREE librep / hp (R1,    , R3, R7,    ;                ), each from a
     published file; the budget lift by sites/ArmBud_r2.arm_stmtPxB_of0 (   ).
   Hypotheses (name : statement : 11-15 source):
   - LR_FRAME, LR_VM, LR_KINDS : the arm_machP fields lr_frame, lr_vm, lr_kinds (Tr2/ArmStmtP) : P_resetOW.v l.69-79
     (the srep/trep laws, used through LibRepP.lr_frame_ok, lr_vm_ok, lux_slot_rep);
   - TW : towrite_stmt : P_resetOW.v l.85;
   - want_inf_site_stmtO_r2 : sites/want_inf_site_stmtO_r2 : P_resetOW.v l.90 (WI);
   - inflateReset_siteP_r2 : sites/inflateReset_siteP_r2 : P_resetOW.v l.88 (ZI_RESET0) + P_resetO0.v l.205-404;
   - inflateReset2_siteP_r2 : sites/inflateReset2_siteP_r2 : P_resetOW.v l.89 (ZI_RESET2) + P_resetO2.v l.300-480;
   - LR_INF_HN_SET : sites/LibRepInf_r2 : P_resetO2.v l.516-542; LR_WORDS_APART : sites/LibRepDef_r2 : P_resetO2.v l.493-498;
   - note_siteG_r2 : sites/note_siteG_r2 : A_noteGO.note_siteG (P_resetO0.v l.415, P_resetO2.v l.565, l.637);
   - tail_generic_r2, acct_from_tailK_r2 : sites/acct_tailK_r2 : P_tails.tail_generic, P_infO_lib.acct_from_tailK (P_resetO.v l.112);
   - Z15 : zstepD 15%N = op_inf_reset_r2P : P_resetOW.v l.91 (R4);
   - BK15, BKK15 : bud_keep / blk_keep at 15 (   ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 InflateSync.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface.   (* towrite_stmt *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZHooksD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD.   (* rc_okZ *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef BlkLift BudLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require U_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag PA_fr_lib PA_lib PA_model PA_minv PA_hnO.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import want_inf_site_stmtO_r2 inflateReset_siteP_r2 inflateReset2_siteP_r2
     LibRepInf_r2 LibRepDef_r2 note_siteG_r2 acct_tailK_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A15.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A15_head P_A15_tail P_A15_lib.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the note's line (11-15 P_resetO0.reset_lineR0, l.119-133, restated:    ) *)
Definition reset_lineR0 (which wb rcx : Z) : list Z :=
  s"inf_reset which=" ++ udecZ which ++ s" wb=" ++ sdecZ wb ++ s" rc=" ++ sdecZ rcx ++ nl.
Lemma reset_lineR0_len : forall w b r, 1 <= zlength (reset_lineR0 w b r) <= 239.
Proof.
  intros w b r. unfold reset_lineR0, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (udecZ_length w) as L1. pose proof (sdecZ_length b) as L2. pose proof (sdecZ_length r) as L3. cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (udecZ w). generalize dependent (sdecZ b). generalize dependent (sdecZ r). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma reset_lineR0_bytes : forall w b r, Forall (fun ch => 0 <= ch < 256) (reset_lineR0 w b r).
Proof.
  intros w b r. unfold reset_lineR0, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** the windowBits a mode gives, as a range (the r2 Reset2 path: -15 .. 47) *)
Lemma iwb_of_range : forall k md, 0 <= k < 8 -> -15 <= ZArmsGen.iwb_of (8 + k) md <= 47.
Proof.
  intros k md Hk. unfold ZArmsGen.iwb_of.
  destruct (md =? 0)%N; [lia|]. destruct (md =? 1)%N; [lia|]. destruct (md =? 2)%N; [lia|]. destruct (md =? 3)%N; lia.
Qed.

(** (11-15 P_arm_lib.implMD_bind_cps, restated:    ) *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B)
    (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H'. exact H'. Qed.

Section Arm15.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (**      the arm_machP fields lr_frame, lr_vm, lr_kinds (Tr2/ArmStmtP), word for word *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis TW : towrite_stmt.
  Hypothesis want_inf_site_stmtO_r2 : want_inf_site_stmtO_r2_stmt librep hp.
  Hypothesis inflateReset_siteP_r2 : inflateReset_siteP_r2_stmt librep hp.
  Hypothesis inflateReset2_siteP_r2 : inflateReset2_siteP_r2_stmt librep hp.
  Hypothesis LR_INF_HN_SET : LR_INF_HN_SET_stmt librep.
  Hypothesis LR_WORDS_APART : LR_WORDS_APART_stmt librep.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.
  Hypothesis Z15 : zstepD 15%N = ZArmsGen.op_inf_reset_r2 raw_malloc raw_free ps_so set_so_ps.            
  Hypothesis BK15 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 15%N.
  Hypothesis BKK15 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 15%N.

  (** the arm's post from the entry (d0, m0), as the dispatch's model step leaves it (11-15 P_resetO_stmt.r_postO) *)
  Definition r_post15 (F : actxP) (d0 : DS) (m0 : mem) : Z * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => implM psegs (accountD (Z.of_N 15) (fst r) (snd r)) st' (arm_postP librep hp F 15 d0 m0 (wz (ac_gp F)) (wz RATP)) ms'.

  (** the accounting tail from P_ACCT (s3 = 15, s11 = rc): acct_from_tailK_r2 then tail_generic_r2 *)
  Lemma a15_acct : forall F (d0 d4 : DS) (m0 m4 : mem) st4 (c4 : vmc) (rcv : Z)
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> d_n_ok d0 < d_budget d0 -> d_n_liberr d0 < d_budget d0 -> d_n_skip d0 < d_budget d0 -> 0 <= rcv <= 2 ->
    MINVC F d4 st4 m4 c4 -> pscratch F m4 -> presP F (winArmP F) m0 m4 -> dinv d4 -> arm_frame d0 d4 -> frm0 fc ->
    evt psegs (arm_postP librep hp F 15 d0 m0 (wz (ac_gp F)) (wz RATP) (tt, account_fun (Z.of_N 15) rcv d4) st4)
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
               (Z_to_bv 64 15) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F)) (Z_to_bv 64 (ac_sp F + P_VH_END))
               (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (pk_cfg_len (ac_k F))) (Z_to_bv 64 rcv) x28 x29 x30 x31)
          FR (Z_to_bv 64 P_ACCT) fc None m4 (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK NOK NLE NSK RCB MC PS PR DI AF FRM.
    destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 15%N d0 d4 m0 m4 st4 c4 rcv AOK NOK NLE NSK RCB MC PS PR DI AF)
      as (WFC & V & MEMI & SP0 & SPB & PRM & TK).
    replace (Z_to_bv 64 P_ACCT) with (Z_to_bv 64 P_TAIL_GENERIC) by reflexivity.
    change (mkR x1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
               (Z_to_bv 64 15) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F)) (Z_to_bv 64 (ac_sp F + P_VH_END))
               (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (pk_cfg_len (ac_k F))) (Z_to_bv 64 rcv) x28 x29 x30 x31)
      with (plregs (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
               x15 x16 x17 x18 (Z_to_bv 64 15) (Z_to_bv 64 rcv) x28 x29 x30 x31).
    eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c4 FR fc WFC m4 15 rcv); [lia| exact RCB| exact V| exact PRM| exact MEMI|].
    exact (TK x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 15) (Z_to_bv 64 rcv) x28 x29 x30 x31 FR fc FRM).
  Qed.

  (** back from the note (+0x3a04) to the arm post: a15_post, then the accounting tail *)
  Lemma a15_end : forall F (d0 d6 : DS) (m0 m6 : mem) st6 (c6 : vmc) (rcv : Z)
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> d_n_ok d0 < d_budget d0 -> d_n_liberr d0 < d_budget d0 -> d_n_skip d0 < d_budget d0 -> -2^31 <= rcv < 2^31 ->
    MINVC F d6 st6 m6 c6 -> pscratch F m6 -> presP F (winArmP F) m0 m6 -> dinv d6 -> arm_frame d0 d6 -> frm0 fc ->
    evt psegs (arm_postP librep hp F 15 d0 m0 (wz (ac_gp F)) (wz RATP) (tt, account_fun (Z.of_N 15) (rc_okZ rcv) d6) st6)
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
               (Z_to_bv 64 15) (Z_to_bv 64 rcv) (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F)) (Z_to_bv 64 (ac_sp F + P_VH_END))
               (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (pk_cfg_len (ac_k F))) x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 P_A15_RET_NOTE) fc None m6 (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK NOK NLE NSK RC MC PS PR DI AF FRM.
    eapply a15_post; [exact RC|].
    replace (if rcv =? 0 then 0 else 1) with (rc_okZ rcv) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); reflexivity).
    replace (Z_to_bv 64 (ac_sp F + 712)) with (Z_to_bv 64 (ac_sp F + P_VH_OFF)) by reflexivity.
    eapply a15_acct; try eassumption. unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia.
  Qed.

  (** the scratch bands at the end, from the entry's and the window W15 (11-15 P_infO_lib.pscratch_W17) *)
  Lemma a15_pscratch : forall F (m0 m : mem) (w : word),
    pactx_ok F -> pscratch F m0 -> presP F (W15 F) m0 m -> rw_cells psegs m (ac_sp F + 280) [C8 w] -> pscratch F m.
  Proof.
    intros F m0 m w AOK ((scr & SB0) & (hn & SB1) & (hl & SB2) & (loc & SB3)) PR HN.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold pscratch. unfold P_TR_FRAME, ARM_STACK_P, P_HN_OFF, P_S_OFF, P_LOCALS_OFF in *.
    assert (NW : forall a lo n, ac_sp F + lo <= a < ac_sp F + lo + n -> (lo + n <= 280 \/ 288 <= lo) -> lo + n <= 520 \/ 1168 <= lo -> ~ W15 F a).
    { intros a lo n Ha H1 H2 [X|X]; unfold winVP, P_V_OFF in X; lia. }
    pose proof (rw_cells_split_CB psegs m0 (ac_sp F + 280) [] 240 hl [] [8; 232]%nat SB2 ltac:(reflexivity)) as SBs.
    cbn [mk_CB_cells app] in SBs.
    lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (h0 := a) in SBs; set (h2 := b) in SBs end.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBs) as [_ SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
    split; [| split; [| split]].
    - exists scr. eapply (rw_cells_presP_keepO F (W15 F) m0 m); [exact SB0| exact PR| lia| cbn; lia|].
      intros a Ha. cbn in Ha. apply (NW a 0 80); lia.
    - exists hn. eapply (rw_cells_presP_keepO F (W15 F) m0 m); [exact SB1| exact PR| lia| cbn; lia|].
      intros a Ha. cbn in Ha. apply (NW a 264 8); lia.
    - assert (T2 : rw_cells psegs m (ac_sp F + 280 + 8) [CB 232 h2]).
      { eapply (rw_cells_presP_keepO F (W15 F) m0 m); [exact SH2| exact PR| lia| cbn; lia|].
        intros a Ha. cbn in Ha. apply (NW a 288 232); lia. }
      pose proof (proj2 (rw_cells_app psegs m (ac_sp F + 280) [C8 w] [CB 232 h2])) as J.
      cbn [cells_size csize Nat.add app] in J. change (Z.of_nat 8) with 8 in J.
      pose proof (J (conj HN T2)) as J3.
      pose proof (rw_cells_merge psegs m (ac_sp F + 280) [] [C8 w; CB 232 h2] [] ltac:(rewrite app_nil_r; exact J3)) as J4.
      cbn [cells_size csize Nat.add app] in J4. eexists. exact J4.
    - exists loc. eapply (rw_cells_presP_keepO F (W15 F) m0 m); [exact SB3| exact PR| lia| cbn; lia|].
      intros a Ha. cbn in Ha. apply (NW a 1168 56); lia.
  Qed.

  (** a store of the arm's own walk inside W15 at/above SPF keeps the invariant (minvc_step over a one-interval munch) *)
  Lemma a15_minv_store : forall F (d d' : DS) st m m' (c c' : vmc) l h,
    pactx_ok F -> MINVC F d st m c -> munch [(l, h)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    ac_sp F + 280 <= l -> h <= ac_sp F + P_LOCALS_OFF -> (h <= ac_sp F + P_BAND_OFF \/ ac_sp F + P_PRIME_OFF + 8 <= l) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MINVC F d' st m' c' /\ presP F (fun a => l <= a < h) m m'.
  Proof.
    intros F d d' st m m' c c' l h AOK MC MU WM MI' L1 H1 B1 V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN.
    pose proof MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P, P_LOCALS_OFF, P_BAND_OFF, P_PRIME_OFF in *.
    split.
    - eapply (minvc_step librep hp LR_FRAME LR_VM F d d' st m m' [(l, h)] c c'); try eassumption.
      + eapply pconsts_transport; [exact BAND| exact MU| exact WM| cbn; unfold P_BAND_OFF; lia| cbn; unfold P_PRIME_OFF; lia].
      + unfold wbelow, P_LOCALS_OFF. repeat constructor; cbn; lia.
      + eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia].
    - eapply (presP_storeO F st (LA ++ LBL) m m' _ l h); [exact HP| exact AOK| lia| exact MU| exact WM| intros a Ha; exact Ha].
  Qed.

  (** ===================================================================== *)
  (** THE CORE: arm_stmtP 15 (11-15 P_resetOW.reset_O_whole's statement over the r2 vocabulary)               *)
  (** ===================================================================== *)
  Theorem a15_core : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 15%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    assert (SPR : 0 <= ac_sp F <= 2^64) by lia.
    (* the hn word at m: [SPF+280, +8) of the S band *)
    pose proof PSCR as (_ & _ & (hl & SB2) & _). unfold P_S_OFF in SB2.
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 280) [] 240 hl [] [8; 232]%nat SB2 ltac:(reflexivity)) as SBs.
    cbn [mk_CB_cells app] in SBs.
    lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (h0 := a) in SBs; set (h2 := b) in SBs end.
    pose proof (rw_cells_cb_words m (ac_sp F + 280) [] 1 h0 [CB 232 h2] SBs) as SBw.
    cbn [zcells zjunks app map firstn skipn] in SBw.
    set (w280 := zjunk _) in SBw.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBw) as [N0 _]. clear SBs SBw.
    (* the model: the arm's step, then the accounting *)
    eapply implMD_bind with (Q1 := r_post15 F d m).
    2: { intros r d' s' ms' H. unfold r_post15 in H. cbn [fst snd] in H. exact H. }
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 15%N d) with (zstepD 15%N d).
    rewrite Z15. unfold ZArmsGen.op_inf_reset_r2.
    change (ZArmsGen.want_inf raw_malloc raw_free ps_so set_so_ps) with want_inf_mP.
    unfold arm_regsP. rewrite <- P_A15_ENTRY_arm. unfold wz in *.
    (* ==== +0x98c: hn := 0 ; want_inf(V, &hn) ==== *)
    apply implM_prefix'. eapply (a15_s0 _ (ac_sp F) (Z_to_bv 64 w280) m FR fc); [lia| lia| exact MEMI| exact N0|].
    intros m1 N1 MU1 WM1 MI1. apply evt_done.
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT, P_V_OFF in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; cbn; lia]. }
    destruct (a15_minv_store F d d st m m1 c c (ac_sp F + 280) (ac_sp F + 288)) as [MC1 PR01];
      try first [exact AOK| exact MI| exact MU1| exact WM1| exact MI1| exact V1| exact REL| exact WF| reflexivity| (unfold P_LOCALS_OFF, P_BAND_OFF, P_PRIME_OFF; lia)].
    assert (PR01W : presP F (W15 F) m m1) by (eapply presP_weakenO; [| exact PR01]; intros a Ha; cbv beta in Ha; right; lia).
    clear V REL CH SCR HP LR AEF SO PAY CFG ERR UP UR MEMI ST AUX BAND V1 PR01.
    pose proof MC1 as (LA1 & LBL1 & errv1 & V & REL & WF1 & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1' & IB2' & IB3' & ERR & UP & UR & MEMI & ST & AUX).
    (* ==== w <- want_inf (hn = SPF + 280) ==== *)
    eapply implMD_bind.
    { pose proof want_inf_site_stmtO_r2 as WIs. unfold want_inf_site_stmtO_r2_stmt, P_V_OFF, P_WIHN_OFF, P_WANT_INF, wz in WIs.
      eapply (WIs F d st m1 c LA1 LBL1 errv1 (ac_sp F + 280));
        first [ exact AOK| exact V| exact REL| exact WF1| exact BAND| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG
              | exact IB1'| exact IB2'| exact IB3'| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST| exact DI| exact RM1
              | (unfold ZI_TICKS_P; lia)| lia| (right; split; [reflexivity| eexists; exact N1])| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2. unfold wiA_postO in PO2. cbv beta iota in PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even P_A15_RET_WI) by (unfold P_A15_RET_WI; cbn; lia).
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    pose proof (u8_pre_ofA hp F d2 st2 m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & _ & PTOP2).
    pose proof REL2 as (F1 & F2 & F3 & F4 & F5 & Frest).
    pose proof (mf_prog _ _ _ MF2) as EP2. pose proof (mf_cfg _ _ _ MF2) as EC2.
    set (P := to_bytes (d_prog d)) in *.
    assert (PB2 : u8ro psegs m2 (mv_prog c2) P) by (rewrite F1; unfold u8ro; subst P; rewrite <- EP2; exact PAY2).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    destruct (HNC ltac:(lia)) as (w' & N2 & W'E). clear HNC.
    pose proof (bv_unsigned_in_range 64 w') as W'R. unfold bv_modulus in W'R. change (2 ^ Z.of_N 64) with (2^64) in W'R.
    assert (N2' : rw_cells psegs m2 (ac_sp F + 280) [C8 (Z_to_bv 64 (bv_unsigned w'))]) by (rewrite MState.Z_to_bv_bv_unsigned; exact N2).
    assert (PR12 : presP F (W15 F) m1 m2).
    { eapply presP_weakenO; [| exact PR2]. intros a [X|[_ X]]; [left; exact X| right; lia]. }
    assert (PR02 : presP F (W15 F) m m2) by (eapply presP_trans; [exact PR01W| exact PR12]).
    (* ==== which <- dsl_choice 2 ==== *)
    eapply (implMD_run_bind (DslPrimD.dsl_choice 2) (choiceD 2)); [intros st0; apply dsl_choice_run|].
    pose proof (u8_sim hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as (UB3 & REL3 & WF3 & K3). rewrite EP2 in UB3. fold P in UB3.
    pose proof (u8D_prstep d2) as PS3.
    unfold choiceD. destruct (u8D d2) as [b d3] eqn:EU3. cbn [fst snd N.eqb] in UB3, REL3, WF3, K3, PS3 |- *.
    set (c3 := set_pc c2 (u8_pc c2)) in *.
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    pose proof (prstep_mf _ _ PS3 PC2) as MF3.
    assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF3); pose proof (mf_fe _ _ _ MF3); lia).
    assert (MF03 : mf 1 d d3) by (replace 1 with (1 + 0) by reflexivity; eapply mf_trans; [exact MF2| exact MF3| lia| lia]).
    pose proof (prstep_dinv _ _ PS3 PC2 DI2) as DI3.
    pose proof K3 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & E3OB & E3OW & E3DG & E3TE).
    pose proof (u8_val_range c2 P) as BR. rewrite <- UB3 in BR.
    assert (OB3 : d_out_bytes d3 + 239 * 3 < 2^63) by (rewrite E3OB; pose proof (mf_out_bytes _ _ _ MF2) as OBX; clear -OBX RM3; lia).
    assert (AN3 : d_alloc_n d3 + 2 < 2^31) by (rewrite E3N; pose proof (mf_alloc_n _ _ _ MF2) as ANX; clear -ANX RM2; lia).
    (* ==== +0x99c: back from want_inf: which, NULL, WB_OF hn, the dispatch ==== *)
    apply implM_prefix'.
    eapply (a15_s1 _ (ac_sp F) pv (bv_unsigned w') c2 P m2 FR2 fc2);
      [lia| lia| exact PVR| exact V2| exact PB2| exact MEMI2| subst P; rewrite <- EP2; exact PRE2
      | rewrite F1, F2; clear -PTOP2 CE ALO AL; unfold zlength in *; lia| exact N2'| | |].
    - (* ===== want_inf gave NULL: SKIP (+0x1758 li s11,2 ; j +0x3acc) ===== *)
      intros m4 z10 z11 z12 z13 z14 PV0 V4 PB4 MI4 N4 MU24 WM24.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; clear -X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. unfold r_post15. cbn [fst snd].
      destruct (a15_minv_store F d2 d3 st2 m2 m4 c2 c3 (ac_sp F + P_V_OFF + 16) (ac_sp F + P_V_OFF + 24)) as [MC4 PR24];
        try first [exact AOK| exact MC2| exact MI4| exact REL3| exact WF3| reflexivity| assumption
                  | (unfold P_V_OFF, P_LOCALS_OFF, P_BAND_OFF, P_PRIME_OFF; lia)| (unfold P_V_OFF in *; exact MU24)| (unfold P_V_OFF; exact V4)].
      assert (PR04 : presP F (W15 F) m m4).
      { eapply presP_trans; [exact PR02|]. eapply presP_weakenO; [| exact PR24]. intros a Ha. cbv beta in Ha. left. unfold winVP, P_V_OFF in *. lia. }
      pose proof (a15_pscratch F m m4 _ AOK PSCR PR04 N4) as PSCR4.
      assert (PRA4 : presP F (winArmP F) m m4) by (eapply presP_weakenO; [exact (W15_arm F)| exact PR04]).
      assert (AF4 : arm_frame d d3) by (eapply mf_arm_frame; [exact MF03| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      replace (Z_to_bv 64 2) with (Z_to_bv 64 DSL_SKIP) by reflexivity.
      eapply (a15_acct F d d3 m m4 st2 c3 DSL_SKIP); try eassumption; unfold DSL_SKIP; lia.
    - (* ===== which = 0: inflateReset ===== *)
      intros m4 z8 z11 z12 z13 z14 PNZ W0 V4 PB4 MI4 N4 MU24 WM24.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL). cbv beta iota in W'E. unfold wz in W'E. subst w'. rewrite (unsigned_lit hnv) in * by lia.
      apply evt_done. cbn beta iota zeta.
      assert (EW : (Z.to_N b mod 2)%N = Z.to_N (u8_val c2 P mod 2)) by (rewrite UB3, Z2N.inj_mod by lia; reflexivity).
      rewrite EW, W0. cbn [Z.to_N N.eqb].
      destruct (a15_minv_store F d2 d3 st2 m2 m4 c2 c3 (ac_sp F + P_V_OFF + 16) (ac_sp F + P_V_OFF + 24)) as [MC4 PR24];
        try first [exact AOK| exact MC2| exact MI4| exact REL3| exact WF3| reflexivity| assumption
                  | (unfold P_V_OFF, P_LOCALS_OFF, P_BAND_OFF, P_PRIME_OFF; lia)| (unfold P_V_OFF in *; exact MU24)| (unfold P_V_OFF; exact V4)].
      assert (PR04 : presP F (W15 F) m m4).
      { eapply presP_trans; [exact PR02|]. eapply presP_weakenO; [| exact PR24]. intros a Ha. cbv beta in Ha. left. unfold winVP, P_V_OFF in *. lia. }
      assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by (rewrite E3H; exact NTH).
      assert (PWS3 : nthN slot (pws c3) 0 = pv) by exact PWSL.
      (* ---- inflateReset (the site) ---- *)
      apply implMD_bind_cps.
      eapply implMD_bind.
      { pose proof inflateReset_siteP_r2 as IRs. unfold inflateReset_siteP_r2_stmt, P_INFLATERESET_r2, wz in IRs.
        rewrite <- PWS3.
        eapply (IRs F d3 st2 m4 c3 slot hnv z ist);
          first [exact AOK| exact MC4| exact DI3| exact PC3| (unfold ZI2_TICKS_r2; lia)| exact SLT| exact NTH3| (unfold P_A15_RET_R0; cbn; reflexivity)| exact FRM2]. }
      cbv beta. intros [[ist' z'] rcv] d5h st5 ms5 PO5. cbv beta iota in PO5.
      destruct PO5 as (u0 & u1 & u2 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & u3 & u4 & u5 & u6 & FR5 & fc5 & m5 & -> & FRM5 & RCR & DI5h & MF4h & MC5a & PR45).
      apply implMD_ret. apply evt_done. cbn [fst snd]. cbv beta iota.
      (* ---- the model re-files the slot at n = hnv ---- *)
      unfold ZArmsGen.hstore. apply implMD_modify_bind.
      set (d5a := sd_h d5h (set_nthN slot (d_h d5h) {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := hnv |})) in *.
      assert (DI5a : dinv d5a) by (apply hstore_dinv; [exact DI5h| reflexivity| unfold K_INF; lia| exact HNR]).
      assert (MF04 : mf 3 d d5a).
      { replace 3 with (1 + 2 + 0) by reflexivity. eapply mf_trans; [eapply mf_trans; [exact MF03| exact MF4h| lia| lia]| eapply hstore_mf0; exact MF4h| lia| lia]. }
      assert (N5 : rw_cells psegs m5 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]).
      { eapply (rw_cells_presP_keepO F (winVP F) m4 m5); [exact N4| exact PR45| lia| cbn; lia|].
        intros a Ha X. cbn in Ha. unfold winVP, P_V_OFF in X. lia. }
      assert (PR05 : presP F (W15 F) m m5) by (eapply presP_trans; [exact PR04| eapply presP_weakenO; [exact (winVP_W15 F)| exact PR45]]).
      (* ==== +0x174c: mv s4,a0 ; li s0,0 ; j +0x39e8 ; the note's arguments ==== *)
      rewrite (ret_pc_even P_A15_RET_R0) by (unfold P_A15_RET_R0; cbn; lia).
      apply implM_prefix'.
      eapply (a15_r0back _ (ac_sp F) (Z_to_bv 64 (WB_OF hnv)) (Z_to_bv 64 rcv) m5 FR5 fc5). apply evt_done.
      assert (WBR : -64 <= WB_OF hnv < 192) by (unfold WB_OF, WB_BIAS; change 255 with (Z.ones 8); rewrite Z.land_ones by lia; pose proof (Z.mod_pos_bound hnv (2^8) ltac:(lia)); lia).
      assert (OB5 : d_out_bytes d5a + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF04) as OBH; clear -OBH RM3; lia).
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d5a st5 m5 c3 ZF_inf_reset_which _
                  [PA_u 0; PA_i (WB_OF hnv); PA_i rcv] P_A15_FMT [] []);
          [ exact AOK | exact MC5a | apply rw_cells_nil17; exact SPR | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; clear - SPR; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]
          | unfold nl; apply U_zlines.zline_inf_reset; [clear; lia| clear -WBR; lia| exact RCR]
          | vm_compute; reflexivity
          | apply (reset_lineR0_len 0)
          | apply (reset_lineR0_bytes 0)
          | unfold zlength; cbn [length Z.of_nat]; lia
          | exact OB5
          | exact FRM5 ].
        split; [assert (W00 : 0 <= 0 < 2^32) by lia; li17 W00|]. split; [li17 WBR|]. split; [li17 RCR| exact I]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MC6 & FRc6 & PR6 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
      set (l1 := s"inf_reset which=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply (reset_lineR0_len 0)).
      assert (EV : vnote_d_r2 true l1 d5a = vnote_d true l1 d5a) by reflexivity.
      assert (DI6 : dinv (vnote_d_r2 true l1 d5a)) by (try rewrite EV; apply vnote_d_dinv; [clear - LL1; lia| exact OB5| exact DI5a]).
      assert (MF06 : mf 4 d (vnote_d_r2 true l1 d5a)).
      { replace 4 with (3 + 1) by reflexivity. try rewrite EV.
        eapply mf_trans; [exact MF04| apply vnote_d_mf; [clear -LL1; lia| subst d5a; cbn; pose proof (mf_pc _ _ _ MF4h) as Q1; pose proof (mf_fe _ _ _ MF4h) as Q2; clear - Q1 Q2; lia]| clear; lia| clear; lia]. }
      rewrite (ret_pc_even P_A15_RET_NOTE) by (unfold P_A15_RET_NOTE; cbn; lia).
      assert (N6 : rw_cells psegs m6 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]).
      { eapply (rw_cells_presP_keepO F (winVP F) m5 m6); [exact N5| exact PR6| lia| cbn; lia|].
        intros a Ha X. cbn in Ha. unfold winVP, P_V_OFF in X. lia. }
      assert (PR06 : presP F (W15 F) m m6) by (eapply presP_trans; [exact PR05| eapply presP_weakenO; [exact (winVP_W15 F)| exact PR6]]).
      pose proof (a15_pscratch F m m6 _ AOK PSCR PR06 N6) as PSCR6.
      assert (PRA6 : presP F (winArmP F) m m6) by (eapply presP_weakenO; [exact (W15_arm F)| exact PR06]).
      assert (AF6 : arm_frame d (vnote_d_r2 true l1 d5a)) by (eapply mf_arm_frame; [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      (* ==== ret (rc_okZ rcv), the accounting; +0x3a04 the post ; the accounting tail ==== *)
      apply implMD_ret. apply evt_done. unfold r_post15. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      eapply (a15_end F d (vnote_d_r2 true l1 d5a) m m6 st6); try eassumption.
    - (* ===== which = 1: the Reset2 path ===== *)
      intros m4 z14 PNZ W1 V4 PB4 MI4 N4 MU24 WM24.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL). cbv beta iota in W'E. unfold wz in W'E. subst w'. rewrite (unsigned_lit hnv) in * by lia.
      apply evt_done. cbn beta iota zeta.
      assert (EW : (Z.to_N b mod 2)%N = Z.to_N (u8_val c2 P mod 2)) by (rewrite UB3, Z2N.inj_mod by lia; reflexivity).
      rewrite EW, W1. cbn [Z.to_N N.eqb].
      destruct (a15_minv_store F d2 d3 st2 m2 m4 c2 c3 (ac_sp F + P_V_OFF + 16) (ac_sp F + P_V_OFF + 24)) as [MC4 PR24];
        try first [exact AOK| exact MC2| exact MI4| exact REL3| exact WF3| reflexivity| assumption
                  | (unfold P_V_OFF, P_LOCALS_OFF, P_BAND_OFF, P_PRIME_OFF; lia)| (unfold P_V_OFF in *; exact MU24)| (unfold P_V_OFF; exact V4)].
      assert (PR04 : presP F (W15 F) m m4).
      { eapply presP_trans; [exact PR02|]. eapply presP_weakenO; [| exact PR24]. intros a Ha. cbv beta in Ha. left. unfold winVP, P_V_OFF in *. lia. }
      (* the which byte was there: the cursor moved by one *)
      assert (LT2 : mv_pc c2 < mv_frame_end c2).
      { destruct (Z.ltb_spec (mv_pc c2) (mv_frame_end c2)) as [X|X]; [exact X|].
        exfalso. unfold u8_val in W1. replace (mv_pc c2 <? mv_frame_end c2) with false in W1 by (symmetry; apply Z.ltb_ge; lia). discriminate. }
      assert (UPC2 : u8_pc c2 = mv_pc c2 + 1) by (unfold u8_pc; rewrite (proj2 (Z.ltb_lt _ _) LT2); reflexivity).
      apply implMD_bind_cps.
      (* ==== bs <- dsl_choice 8 ;; md <- dsl_choice 5 ==== *)
      eapply (implMD_run_bind (DslPrimD.dsl_choice 8) (choiceD 8)); [intros st0; apply dsl_choice_run|].
      eapply (implMD_run_bind (DslPrimD.dsl_choice 5) (choiceD 5)); [intros st0; apply dsl_choice_run|].
      pose proof (u8_sim hp (ac_pay F) (ac_cfg F) d3 c3 REL3 WF3) as (UB4 & REL4 & WF4 & K4).
      pose proof (u8_sim hp (ac_pay F) (ac_cfg F) (snd (u8D d3)) (set_pc c3 (u8_pc c3)) REL4 WF4) as (UB5 & REL5 & WF5 & K5).
      pose proof (u8D_prstep d3) as PS4. pose proof (u8D_prstep (snd (u8D d3))) as PS5.
      unfold choiceD. destruct (u8D d3) as [b0 d3a] eqn:EU4. cbn [fst snd N.eqb] in UB4, REL4, WF4, K4, PS4, UB5, REL5, WF5, K5, PS5 |- *.
      destruct (u8D d3a) as [b1 d3b] eqn:EU5. cbn [fst snd N.eqb] in UB5, REL5, WF5, K5, PS5 |- *.
      pose proof K4 as (E4P & E4C & E4F & E4H & E4T & E4A & E4B & E4S & E4N & E4OB & E4OW & E4DG & E4TE).
      pose proof K5 as (E5P & E5C & E5F & E5H & E5T & E5A & E5B & E5S & E5N & E5OB & E5OW & E5DG & E5TE).
      set (c5 := set_pc (set_pc c3 (u8_pc c3)) (u8_pc (set_pc c3 (u8_pc c3)))) in *.
      assert (EP3 : d_prog d3 = d_prog d) by (rewrite E3P; exact EP2).
      rewrite EP3 in UB4. fold P in UB4. rewrite E4P, EP3 in UB5. fold P in UB5.
      pose proof (u8_val_range c3 P) as BR0. pose proof (u8_val_range (set_pc c3 (u8_pc c3)) P) as BR1.
      assert (EWB : ZArmsGen.iwb_of (8 + Z.of_N (Z.to_N b0 mod 8)) (Z.to_N b1 mod 5)%N = wi_wbP c3 P).
      { unfold wi_wbP. rewrite <- UB4, <- UB5. f_equal; [rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity| rewrite Z2N.inj_mod by lia; reflexivity]. }
      rewrite EWB.
      assert (WBR2 : -15 <= wi_wbP c3 P <= 47).
      { unfold wi_wbP. apply iwb_of_range. apply Z.mod_pos_bound. lia. }
      assert (PC3a : d_pc d3a <= d_fe d3a) by (pose proof (mf_pc _ _ _ (prstep_mf _ _ PS4 PC3)); pose proof (mf_fe _ _ _ (prstep_mf _ _ PS4 PC3)); lia).
      pose proof (prstep_mf _ _ PS4 PC3) as MF4a. pose proof (prstep_mf _ _ PS5 PC3a) as MF4b.
      assert (PC3b : d_pc d3b <= d_fe d3b) by (pose proof (mf_pc _ _ _ MF4b); pose proof (mf_fe _ _ _ MF4b); lia).
      assert (MF03b : mf 1 d d3b).
      { replace 1 with (1 + 0 + 0) by reflexivity. eapply mf_trans; [eapply mf_trans; [exact MF03| exact MF4a| lia| lia]| exact MF4b| lia| lia]. }
      pose proof (prstep_dinv _ _ PS5 PC3a (prstep_dinv _ _ PS4 PC3 DI3)) as DI3b.
      (* ==== +0x9d4: s11 := s6 ... ; the two choice bytes ; jal inflateReset2 ==== *)
      apply implM_prefix'.
      replace (Z_to_bv 64 (u8_pc c2)) with (Z_to_bv 64 (mv_pc c3)) by (subst c3; vmcbn; reflexivity).
      replace (Z_to_bv 64 (mv_pc c2)) with (Z_to_bv 64 (mv_pc c3 - 1)) by (subst c3; vmcbn; rewrite UPC2; f_equal; lia).
      replace (Z_to_bv 64 (mv_prog c2)) with (Z_to_bv 64 (mv_prog c3)) by (subst c3; vmcbn; reflexivity).
      replace (Z_to_bv 64 (mv_frame_end c2)) with (Z_to_bv 64 (mv_frame_end c3)) by (subst c3; vmcbn; reflexivity).
      assert (PB4' : u8ro psegs m4 (mv_prog c3) P) by (subst c3; vmcbn; exact PB4).
      assert (PRE3 : u8_pre (ac_sp F + 520) c3 P) by (subst c3; apply u8_pre_next; subst P; rewrite <- EP2; exact PRE2).
      eapply (a15_r2 _ (ac_sp F) pv c3 P m4 FR2 fc2);
        [lia| lia| subst c3; vmcbn; rewrite UPC2; pose proof (wf_pc c2 WFC2) as WPC; unfold zu64 in WPC; lia
        | unfold P_V_OFF in *; exact V4| exact PB4'| exact MI4| exact PRE3|].
      intros m5' y12 y13 y14 V5' PB5' MI5' MU45 WM45. apply evt_done.
      (* the invariant at m5' for d3b over c5 (the two cursor stores) *)
      assert (LB45 : ac_sp F + 280 <= ac_sp F + 520 + 16) by lia.
      assert (HB45 : ac_sp F + 520 + 24 <= ac_sp F + P_LOCALS_OFF) by (unfold P_LOCALS_OFF; lia).
      assert (BB45 : ac_sp F + 520 + 24 <= ac_sp F + P_BAND_OFF \/ ac_sp F + P_PRIME_OFF + 8 <= ac_sp F + 520 + 16) by (right; unfold P_PRIME_OFF; lia).
      destruct (a15_minv_store F d3 d3b st2 m4 m5' c3 c5 (ac_sp F + 520 + 16) (ac_sp F + 520 + 24)
                  AOK MC4 MU45 WM45 MI5' LB45 HB45 BB45 V5' REL5 WF5 eq_refl eq_refl
                  (eq_trans E5A E4A) (eq_trans E5H E4H) (eq_trans E5T E4T) (eq_trans E5B E4B)
                  (eq_trans E5P E4P) (eq_trans E5C E4C) (eq_trans E5S E4S) (eq_trans E5N E4N)) as [MC4b PR45'].
      assert (PR05' : presP F (W15 F) m m5').
      { eapply presP_trans; [exact PR04|]. eapply presP_weakenO; [| exact PR45']. intros a Ha. cbv beta in Ha. left. unfold winVP, P_V_OFF in *. lia. }
      assert (N5' : rw_cells psegs m5' (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]).
      { eapply rw_cells_transport; [exact N4| exact MU45| exact WM45| cbn; lia]. }
      assert (NTH3b : nthN slot (d_h d3b) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by (rewrite E5H, E4H, E3H; exact NTH).
      assert (PWS5 : nthN slot (pws c5) 0 = pv) by exact PWSL.
      (* ---- inflateReset2 (the site) ---- *)
      eapply implMD_bind.
      { pose proof inflateReset2_siteP_r2 as IRs. unfold inflateReset2_siteP_r2_stmt, P_INFLATERESET2_r2, wz in IRs.
        rewrite <- PWS5.
        eapply (IRs F d3b st2 m5' c5 slot hnv z ist (wi_wbP c3 P));
          first [exact AOK| exact MC4b| exact DI3b| exact PC3b| (unfold ZI2_TICKS_R2_r2; rewrite E5N, E4N; lia)| exact SLT| exact NTH3b| lia
                | (unfold P_A15_RET_R2; cbn; reflexivity)| exact FRM2]. }
      cbv beta. intros [[ist' z'] rcv] d5h st5 ms5 PO5. cbv beta iota in PO5.
      destruct PO5 as (u0 & u1 & u2 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & u3 & u4 & u5 & u6 & FR5 & fc5 & m5 & -> & FRM5 & RCR & DI5h & MF4h & MC5a & PR45).
      assert (MF04 : mf 3 d d5h) by (replace 3 with (1 + 2) by reflexivity; eapply mf_trans; [exact MF03b| exact MF4h| lia| lia]).
      assert (N5 : rw_cells psegs m5 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]).
      { eapply (rw_cells_presP_keepO F (winVP F) m5' m5); [exact N5'| exact PR45| lia| cbn; lia|].
        intros a Ha X. cbn in Ha. unfold winVP, P_V_OFF in X. lia. }
      assert (PR05 : presP F (W15 F) m m5) by (eapply presP_trans; [exact PR05'| eapply presP_weakenO; [exact (winVP_W15 F)| exact PR45]]).
      assert (WBR : -64 <= WB_OF hnv < 192) by (unfold WB_OF, WB_BIAS; change 255 with (Z.ones 8); rewrite Z.land_ones by lia; pose proof (Z.mod_pos_bound hnv (2^8) ltac:(lia)); lia).
      rewrite (ret_pc_even P_A15_RET_R2) by (unfold P_A15_RET_R2; cbn; lia).
      destruct (Z.eq_dec rcv Z_OK) as [ROK|RNO].
      + (* ---- rc = Z_OK: the inlined dsl_hset files n := nwb + 64 ---- *)
        rewrite ROK. cbn [Z.eqb]. apply implMD_ret. apply evt_done. cbn [fst snd]. cbv beta iota.
        unfold ZArmsGen.hstore. apply implMD_modify_bind.
        set (e1 := {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := hnv |}) in *.
        set (e2 := {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := wi_wbP c3 P + WB_BIAS |}).
        set (d5a := sd_h d5h (set_nthN slot (d_h d5h) e1)) in *.
        set (d5 := sd_h d5h (set_nthN slot (d_h d5h) e2)).
        apply implM_prefix'.
        eapply (a15_r2back _ (ac_sp F) (wi_wbP c3 P) (Z_to_bv 64 (WB_OF hnv)) 0 m5 FR5 fc5);
          [lia| lia| intros E; exfalso; exact (E eq_refl)| intros _].
        pose proof MC5a as (LA5 & LBL5 & errv5 & V5 & REL5a & WF5a & BAND5 & CH5 & SCR5 & HP5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35 & ERR5 & UP5 & UR5 & MEMI5 & ST5 & AUX5).
        assert (NTH5a : nthN slot (d_h d5a) h_empty = e1).
        { subst d5a. cbn. rewrite set_nthN_set_nth, nthN_nth. apply nth_set_nth_same. rewrite (vw_h_len _ (di_wf _ DI5h)). lia. }
        (* the relation step: no earlier K_INF slot holds the word pv *)
        assert (FIRST : forall j, (j < slot)%N -> h_kind (nthN j (d_h d5a) h_empty) = h_kind e2 -> nthN j (pws c5) 0 <> pv).
        { intros j Hj Ek. rewrite <- PWS5.
          apply (LR_WORDS_APART m5 d5a (pws c5) LA5 LBL5 j slot LR5 ltac:(clear - Hj SLT; lia) SLT ltac:(clear - Hj; lia)).
          - assert (Ij : In (nthN j (d_h d5a) h_empty) (d_h d5a)).
            { rewrite nthN_nth. apply nth_In. rewrite (vw_h_len _ WF5a). lia. }
            destruct (LR_KINDS m5 d5a (pws c5) LA5 LBL5 _ LR5 Ij) as (_ & [KI _] & _).
            subst e2. cbn [h_kind] in Ek. destruct (KI Ek) as (zj & sj & Ej). rewrite Ej. discriminate.
          - rewrite NTH5a. subst e1. discriminate. }
        (* the slot's word is what hp says of its object (vm_rel's hs_rel at the slot) *)
        assert (HPE : hp (h_p e2) pv).
        { pose proof REL5a as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR & _).
          pose proof (hs_rel_nth hp _ _ (N.to_nat slot) h_empty (0, 0, 0) HSR ltac:(rewrite (vw_h_len _ WF5a); lia)) as R.
          rewrite <- nthN_nth, NTH5a in R.
          rewrite <- PWS5, nthN_nth, pws_nthP.
          destruct (nth (N.to_nat slot) (mv_h c5) (0, 0, 0)) as [[k0 p0] n0]. cbn in R |- *. destruct R as (_ & R2 & _).
          subst e1 e2. exact R2. }
        assert (WFC5 : vmc_wf c5) by (exact (proj1 (u8_pre_next _ _ _ (u8_pre_next _ _ _ PRE3)))).
        destruct (hsetP_rel hp (ac_pay F) (ac_cfg F) d5a c5 slot e2 pv (wi_wbP c3 P + 64) REL5a WF5a WFC5 SLT
                    PWS5 ltac:(rewrite NTH5a; reflexivity) FIRST
                    ltac:(subst e2; unfold WB_BIAS; reflexivity) HPE
                    ltac:(lia) ltac:(lia) ltac:(subst e2; cbn; unfold K_INF; lia)) as (EH & REL6 & WFC6 & PWS6).
        change (h_kind e2) with 4 in EH, REL6, WFC6, PWS6.
        (* the inline K_INF copy at +0x3204, to its JOIN *)
        rewrite PWS5. replace (ac_sp F + 728) with (ac_sp F + 520 + 208) by lia.
        eapply (a15_hset _ (ac_sp F + 520) c5 pv (wi_wbP c3 P + 64) m5 FR5 fc5);
          [ unfold P_V_OFF in V5; exact V5 | exact WFC5 | exact MEMI5 | lia | lia | lia | unfold VSIZE; clear -AAB AB47; lia | ].
        intros y11' y12' y13' y14' m6 MU6 WM6 MI6 V6. rewrite EH in V6.
        eapply (a15_hsjoin _ (ac_sp F) (Z_to_bv 64 1) (Z_to_bv 64 (wi_wbP c3 P)) m6 FR5 fc5).
        apply evt_done.
        set (c6 := hset_cP c5 slot 4 pv (wi_wbP c3 P + 64)) in *.
        assert (ED5 : sd_h d5a (set_nthN slot (d_h d5a) e2) = d5).
        { subst d5 d5a. destruct d5h. cbn. rewrite !set_nthN_set_nth, set_nth_set_nth. reflexivity. }
        rewrite ED5 in REL6.
        assert (DI5 : dinv d5) by (subst d5 e2; apply hstore_dinv; [exact DI5h| reflexivity| unfold K_INF; lia| unfold WB_BIAS; lia]).
        assert (LR6 : librep m5 d5 (pws c6) LA5 LBL5).
        { rewrite PWS6. subst d5 e2. replace (sd_h d5h (set_nthN slot (d_h d5h) _)) with (inf_slot_set d5a slot z' ist' (wi_wbP c3 P + WB_BIAS)).
          - eapply LR_INF_HN_SET; [exact LR5| exact SLT| exact NTH5a| unfold WB_BIAS; lia].
          all: unfold inf_slot_set; subst d5a; destruct d5h; cbn; rewrite !set_nthN_set_nth, set_nth_set_nth; reflexivity. }
        assert (ST6 : stk psegs m6 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST5| exact MU6| exact WM6| cbn; lia]).
        assert (BAND6 : PCONSTS_any F m6) by (eapply pconsts_transport; [exact BAND5| exact MU6| exact WM6| cbn; unfold P_BAND_OFF; lia| cbn; unfold P_PRIME_OFF; lia]).
        assert (MC6 : MINVC F d5 st5 m6 c6).
        { eapply (minvc_reframe_h librep hp LR_FRAME F d5a d5 st5 m5 m6 _ c5 c6 LA5 LBL5 errv5);
            try first [ exact V5 | exact REL5a | exact WF5a | exact CH5 | exact SCR5 | exact HP5 | exact LR6 | exact AEF5 | exact SO5 | exact PAY5 | exact CFG5
                      | exact IB15 | exact IB25 | exact IB35 | exact ERR5 | exact UP5 | exact UR5 | exact AUX5 | exact AOK | exact BAND6 | exact MU6 | exact WM6 | exact MI6
                      | exact ST6 | (unfold P_V_OFF; exact V6) | exact REL6 | exact (di_wf _ DI5) ].
          all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
          all: try (subst c6; unfold hset_cP; vmcbn; reflexivity).
          all: subst d5 d5a; reflexivity. }
        assert (N6 : rw_cells psegs m6 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by (eapply rw_cells_transport; [exact N5| exact MU6| exact WM6| cbn; lia]).
        assert (PR56 : presP F (W15 F) m5 m6).
        { eapply (presP_storeO F st5 (LA5 ++ LBL5) m5 m6 (W15 F) (ac_sp F + 520 + 192) (ac_sp F + 520 + 576)); [exact HP5| exact AOK| lia| exact MU6| exact WM6|].
          intros a Ha. left. unfold winVP, P_V_OFF. lia. }
        (* ==== the note ==== *)
        assert (OB6 : d_out_bytes d5 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF04) as OBH; subst d5; cbn; clear -OBH RM3; lia).
        assert (RW' : -2^31 <= wi_wbP c3 P < 2^31) by lia.
        eapply implMD_bind.
        { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d5 st5 m6 c6 ZF_inf_reset_which _
                    [PA_u 1; PA_i (wi_wbP c3 P); PA_i 0] P_A15_FMT [] []).
          - exact AOK.
          - exact MC6.
          - apply rw_cells_nil17; exact SPR.
          - cbn; lia.
          - exact A16.
          - unfold P_VNOTE_DEPTH_r2; lia.
          - cbn [u64s map app]; apply bytes_at_nil; clear - SPR; lia.
          - vm_compute; reflexivity.
          - cbn [args_static_r2 arg_static_r2 app].
            split; [assert (W01 : 0 <= 1 < 2^32) by lia; li17 W01|]. split; [li17 RW'|].
            split; [assert (W0' : -2^31 <= 0 < 2^31) by lia; li17 W0'| exact I].
          - unfold nl; apply (U_zlines.zline_inf_reset 1 (wi_wbP c3 P) 0); [clear; lia| exact RW'| clear; lia].
          - vm_compute; reflexivity.
          - apply (reset_lineR0_len 1).
          - apply (reset_lineR0_bytes 1).
          - unfold zlength; cbn [length Z.of_nat]; lia.
          - exact OB6.
          - exact FRM5. }
        cbv beta. intros [] d6 st6 ms6 PO6.
        destruct PO6 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR6 & fc6 & m7 & -> & FRM6 & Ed6 & MC7 & FRc6 & PR6 & MU7 & WM7).
        cbn [snd] in Ed6. subst d6. cbn [snd] in MC7.
        set (l1 := s"inf_reset which=" ++ _ ++ _) in *.
        assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply (reset_lineR0_len 1)).
        assert (EV : vnote_d_r2 true l1 d5 = vnote_d true l1 d5) by reflexivity.
        assert (DI7 : dinv (vnote_d_r2 true l1 d5)) by (try rewrite EV; apply vnote_d_dinv; [clear - LL1; lia| exact OB6| exact DI5]).
        assert (MF07 : mf 4 d (vnote_d_r2 true l1 d5)).
        { replace 4 with (3 + 0 + 1) by reflexivity. try rewrite EV.
          eapply mf_trans; [eapply mf_trans; [exact MF04| subst d5; eapply hstore_mf0; exact MF4h| lia| lia]
                           | apply vnote_d_mf; [clear -LL1; lia| subst d5; cbn; pose proof (mf_pc _ _ _ MF4h) as Q1; pose proof (mf_fe _ _ _ MF4h) as Q2; clear - Q1 Q2; lia]| clear; lia| clear; lia]. }
        rewrite (ret_pc_even P_A15_RET_NOTE) by (unfold P_A15_RET_NOTE; cbn; lia).
        assert (N7 : rw_cells psegs m7 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]).
        { eapply (rw_cells_presP_keepO F (winVP F) m6 m7); [exact N6| exact PR6| lia| cbn; lia|].
          intros a Ha X. cbn in Ha. unfold winVP, P_V_OFF in X. lia. }
        assert (PR07 : presP F (W15 F) m m7).
        { eapply presP_trans; [exact PR05|]. eapply presP_trans; [exact PR56|]. eapply presP_weakenO; [exact (winVP_W15 F)| exact PR6]. }
        pose proof (a15_pscratch F m m7 _ AOK PSCR PR07 N7) as PSCR7.
        assert (PRA7 : presP F (winArmP F) m m7) by (eapply presP_weakenO; [exact (W15_arm F)| exact PR07]).
        assert (AF7 : arm_frame d (vnote_d_r2 true l1 d5)) by (eapply mf_arm_frame; [exact MF07| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
        apply implMD_ret. apply evt_done. unfold r_post15. cbn [fst snd].
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        replace (rc_okZ Z_OK) with (rc_okZ 0) by reflexivity.
        eapply (a15_end F d (vnote_d_r2 true l1 d5) m m7 st6 _ 0); try eassumption; lia.
      + (* ---- rc <> Z_OK: no hset; wb stays WB_OF hn ---- *)
        replace (rcv =? Z_OK) with false by (symmetry; apply Z.eqb_neq; exact RNO).
        apply implMD_ret. apply evt_done. cbn [fst snd]. cbv beta iota.
        unfold ZArmsGen.hstore. apply implMD_modify_bind.
        set (d5a := sd_h d5h (set_nthN slot (d_h d5h) {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := hnv |})) in *.
        assert (DI5a : dinv d5a) by (apply hstore_dinv; [exact DI5h| reflexivity| unfold K_INF; lia| exact HNR]).
        assert (MF05 : mf 3 d d5a) by (replace 3 with (3 + 0) by reflexivity; eapply mf_trans; [exact MF04| eapply hstore_mf0; exact MF4h| lia| lia]).
        apply implM_prefix'.
        eapply (a15_r2back _ (ac_sp F) (wi_wbP c3 P) (Z_to_bv 64 (WB_OF hnv)) rcv m5 FR5 fc5);
          [lia| lia| intros _| intros E; exfalso; exact (RNO E)].
        apply evt_done.
        assert (OB5 : d_out_bytes d5a + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF05) as OBH; clear -OBH RM3; lia).
        eapply implMD_bind.
        { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d5a st5 m5 c5 ZF_inf_reset_which _
                    [PA_u 1; PA_i (WB_OF hnv); PA_i rcv] P_A15_FMT [] []).
          - exact AOK.
          - exact MC5a.
          - apply rw_cells_nil17; exact SPR.
          - cbn; clear - SPR; lia.
          - exact A16.
          - unfold P_VNOTE_DEPTH_r2; clear - ALO CE AL; lia.
          - cbn [u64s map app]; apply bytes_at_nil; clear - SPR; lia.
          - vm_compute; reflexivity.
          - cbn [args_static_r2 arg_static_r2 app].
            split; [assert (W01 : 0 <= 1 < 2^32) by lia; li17 W01|]. split; [li17 WBR|]. split; [li17 RCR| exact I].
          - unfold nl; apply (U_zlines.zline_inf_reset 1 (WB_OF hnv) rcv); [clear; lia| clear -WBR; lia| exact RCR].
          - vm_compute; reflexivity.
          - apply (reset_lineR0_len 1).
          - apply (reset_lineR0_bytes 1).
          - unfold zlength; cbn [length Z.of_nat]; clear; lia.
          - exact OB5.
          - exact FRM5. }
        cbv beta. intros [] d6 st6 ms6 PO6.
        destruct PO6 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MC6 & FRc6 & PR6 & MU6 & WM6).
        cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
        set (l1 := s"inf_reset which=" ++ _ ++ _) in *.
        assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply (reset_lineR0_len 1)).
        assert (EV : vnote_d_r2 true l1 d5a = vnote_d true l1 d5a) by reflexivity.
        assert (DI6 : dinv (vnote_d_r2 true l1 d5a)) by (try rewrite EV; apply vnote_d_dinv; [clear - LL1; lia| exact OB5| exact DI5a]).
        assert (MF06 : mf 4 d (vnote_d_r2 true l1 d5a)).
        { replace 4 with (3 + 1) by reflexivity. try rewrite EV.
          eapply mf_trans; [exact MF05| apply vnote_d_mf; [clear -LL1; lia| subst d5a; cbn; pose proof (mf_pc _ _ _ MF4h) as Q1; pose proof (mf_fe _ _ _ MF4h) as Q2; clear - Q1 Q2; lia]| clear; lia| clear; lia]. }
        rewrite (ret_pc_even P_A15_RET_NOTE) by (unfold P_A15_RET_NOTE; cbn; lia).
        assert (N6 : rw_cells psegs m6 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]).
        { eapply (rw_cells_presP_keepO F (winVP F) m5 m6); [exact N5| exact PR6| lia| cbn; lia|].
          intros a Ha X. cbn in Ha. unfold winVP, P_V_OFF in X. lia. }
        assert (PR06 : presP F (W15 F) m m6) by (eapply presP_trans; [exact PR05| eapply presP_weakenO; [exact (winVP_W15 F)| exact PR6]]).
        pose proof (a15_pscratch F m m6 _ AOK PSCR PR06 N6) as PSCR6.
        assert (PRA6 : presP F (winArmP F) m m6) by (eapply presP_weakenO; [exact (W15_arm F)| exact PR06]).
        assert (AF6 : arm_frame d (vnote_d_r2 true l1 d5a)) by (eapply mf_arm_frame; [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
        apply implMD_ret. apply evt_done. unfold r_post15. cbn [fst snd].
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        eapply (a15_end F d (vnote_d_r2 true l1 d5a) m m6 st6); try eassumption.
  Qed.

  (** THE SEGMENT: P_A15_stmt = arm_stmtPxB 15, by the shared budget lift (   , sites/ArmBud_r2) *)
  Theorem P_A15_proof : P_A15_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold P_A15_stmt.
    exact (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 15%N
             (arm_stmtPx_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp 15%N a15_core) BK15 BKK15).
  Qed.
End Arm15.
