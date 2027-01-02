(*           (               ),             target_run segment U_A24 = ARM 24 (OP_INF_BACK) on the r2 UBSAN pin (           
           , api r2         , lps         ): the proof of the fixed statement D17b/DU/Tr2/Seg/U_A24.U_A24_stmt
   (= D17b/DU/Tr2/ArmStmtP.arm_stmtPxB 24), module D17b.DU.Tr2.Pf.U_A24_proof.
   ROUTE: the 11-15 plain D17b/DP/Sp/P_ibackO.v (inf_back_O) carried to r2 UBSan (        UBSan section: dsl_step is inlined, the
   UBSan arm has the plain shape); the head (entry .. the stage call) written here over the UBSan walk; the rest ported from
            's compiled r2 plain proof (D17b/DP/Tr2/Pf/P_A24_proof.v) by                     +            , the same steps with the
   r2 UBSan offsets (V @504, z_stream @264, ib_ctx @1152, frame 1312, five pscratch bands), labels and DU contracts.
   Machine walk: D17b.DU.Tr2.Pf.U_A24_walk (target_run+0xb1c .. target_run+0x2944; dsl_u8 composed from the built U_u8.dsl_u8_spec).
       seams (agreed with          , same cuts): U_A24_fail (init failure after MC5), U_A24_tail (after MC8), U_A24_succ (the whole
   success branch, statement from a goal dump,          's method); the core closes each with one exact.
   SECTION HYPOTHESES (              closed Props over the Variables), each with its 11-15 source (D17b/DP/Sp/P_ibackO.v):
     LR_FRAME, LR_FRAME_S, LR_VM, LR_FA_READY (     D17b/DU/Tr2/ArmStmtP.arm_machP fields lr_frame / lr_frame_s / lr_vm /
       lr_fa_ready; 11-15 l.86-98 srep_*_frame, trep_frame, trep_fp through lr_frame_ok / lr_vm_ok l.147-148, lux_fa_ready l.280);
     LR_LBL_REL, LR_WIN_GET, LR_WIN_SET (     sites/du/LibRepWin_r2; 11-15 l.99-101 WIN_GET / WIN_SET / WIN_TFP, l.307, l.476-479,
       l.541, l.700-708);
     dsl_flag_spec_r2 (R3: sites/du/dsl_flag_spec_r2 = 11-15 UBSan D17b/DU/Sp/H_flag.v:65; plain 11-15 inlined the flag);
     stage_siteP_stmt_r2 (R3: sites/du/stage_siteP_stmt_r2; 11-15 STAGE l.142);
     TW : towrite_stmt (   ; 11-15 l.143);
     note_siteG_r2 (R3: sites/du/note_siteG_r2; 11-15 A_noteGO.note_siteG used at l.378, l.730, l.771);
     acct_post_generic_r2 (row P_H1_ACCT: sites/du/acct_post_r2; 11-15 P_infO_lib.acct_from_tailK l.149 + cpfail_s / tail_generic /
       tail_36ac);
     zib_libDP_r2 (R3: sites/du/zib_libDP_r2 = 11-15 UBSan ZiBackStmtDU.zib_libDU ZiBackRepU.brep_infU; plain 11-15 ZIB l.144);
     Z24 : zstepD 24 = ZArmsGen.op_inf_back raw_malloc raw_free ps_so set_so_ps (11-15 l.145; R4 /      op 24 unchanged in r2);
     BK24, BKK24 (     the budget lift through sites/du/ArmBud_r2).
   No R6 premise (arm 24 reloads s3 from SPF+224 = the FNV basis word of band B, not s6); no     premise.
       restatements (same names, 11-15 sources in place): bytes_le_to_Z_of_le, rw_cells_C8_lit_eq (A_stageO.v l.61-91),
   rw_cells_nil17 (P_infO_lib.v l.111), win_cells_sizeP (P_ibackO_aux.v l.168); the three format checks hoisted (   ).
   Every proof is closed with Qed. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 InfBack.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import U_zlines_IB.   (* image-free: the three note lines' renders *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen SpinePure ArmKitP BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_aflag PA_lib PA_model PA_fr_lib PA_minv PA_supd PA_hnO.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require A_closeXP HookU ZiStmtDU ZdStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import stage_consts_r2 stage_siteP_stmt_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require note_siteG_r2 acct_tailK_r2 acct_post_r2 LibRepWin_r2 zib_libDP_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_A24.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U_A24_walk U_A24_lib U_A24_cl.   (* LAST *)
(* as 11-15 P_ibackO.v l.53-72: zify without euclidean division, and lia first without the logical hypotheses *)
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac lia_full := lia.
Local Ltac lia_prune_logic :=
  repeat match goal with
         | H : _ -> _ |- _ => clear H
         | H : _ \/ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : exists _, _ |- _ => clear H
         | H : forall _, _ |- _ => clear H
         end.
(*          's     trim: a first try without the heap-block range families, so most certificates reify a small context *)
Local Ltac clear_rng :=
  repeat match goal with
         | H : context [blk_addr _] |- _ => clear H
         | H : context [blk_size _] |- _ => clear H
         end.
Local Ltac lia_trim := first [ solve [ clear_rng; lia_prune_logic; lia_full ] | solve [ lia_prune_logic; lia_full ] | lia_full ].
Local Ltac lia := lia_trim.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** 11-15 A_stageO.v l.61-91 (= DU/Sp/A_stage.v l.41-48),      a word cell determines its value *)
Lemma bytes_le_to_Z_of_le : forall n z, bytes_le_to_Z (Z_to_le_bytes n z) = z mod 2 ^ (8 * Z.of_nat n).
Proof.
  induction n as [|n IH]; intros z.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. change (8 * Z.of_nat 0) with 0. rewrite Z.pow_0_r, Z.mod_1_r. reflexivity.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. rewrite IH.
    rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
    assert (P : 0 < 2 ^ (8 * Z.of_nat n)) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.mod_pos_bound z 256 ltac:(lia)) as M1.
    pose proof (Z.mod_pos_bound (z ≫ 8) (2 ^ (8 * Z.of_nat n)) P) as M2.
    rewrite lor_shiftl8_add by lia.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
    replace (8 * Z.of_nat (S n)) with (8 + 8 * Z.of_nat n) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
    rewrite Z.rem_mul_r by lia. reflexivity.
Qed.
Lemma rw_cells_C8_lit_eq : forall m A x y, rw_cells psegs m A [C8 (Z_to_bv 64 x)] -> rw_cells psegs m A [C8 (Z_to_bv 64 y)] ->
  0 <= x < 2^64 -> 0 <= y < 2^64 -> x = y.
Proof.
  intros m A x y H1 H2 Rx Ry.
  pose proof (rw_cells_bytes_at _ _ _ _ H1) as (_ & _ & B1). pose proof (rw_cells_bytes_at _ _ _ _ H2) as (_ & _ & B2).
  cbn [cells_bytes cbytes] in B1, B2. rewrite app_nil_r in B1, B2.
  assert (E : le8 (Z_to_bv 64 x) = le8 (Z_to_bv 64 y)).
  { apply nth_error_ext. intros k. destruct (Nat.lt_ge_cases k 8) as [Hk|Hk].
    - rewrite <- (B1 k ltac:(rewrite length_le8; exact Hk)), <- (B2 k ltac:(rewrite length_le8; exact Hk)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 (Z_to_bv 64 x)) k)) by (rewrite length_le8; exact Hk).
      rewrite (proj2 (nth_error_None (le8 (Z_to_bv 64 y)) k)) by (rewrite length_le8; exact Hk). reflexivity. }
  apply (f_equal bytes_le_to_Z) in E. unfold le8, word_to_le_bytes in E. rewrite !bytes_le_to_Z_of_le in E.
  rewrite !unsigned_lit in E by lia. change (8 * Z.of_nat 8) with 64 in E. rewrite !Z.mod_small in E by lia. exact E.
Qed.

(** the three note formats on the r2 UBSan image, checked once (hoisted out of the arm's Qed, RULING    ; as          ) *)
Lemma fmt_ib_init_ok : note_siteG_r2.fmt_static_r2 U_FMT_IB_INIT ZF_inf_back_init_wb = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fmt_ib_wb_ok : note_siteG_r2.fmt_static_r2 U_FMT_IB_WB ZF_inf_back_wb = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fmt_ib_outn_ok : note_siteG_r2.fmt_static_r2 U_FMT_IB_OUTN ZF_outn = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fp_ib_init_ok : forall a b, fp_calls (length ZF_inf_back_init_wb) ZF_inf_back_init_wb [PA_i a; PA_i b] = [].
Proof. intros. vm_compute. reflexivity. Qed.
Lemma fp_ib_wb_ok : forall a b c e f,
  fp_calls (length ZF_inf_back_wb) ZF_inf_back_wb [PA_i a; PA_lu b; PA_i c; PA_i e; PA_i f] = [].
Proof. intros. vm_compute. reflexivity. Qed.
Lemma fp_ib_outn_ok : forall a b c e, fp_calls (length ZF_outn) ZF_outn [PA_lu a; PA_lu b; PA_i c; PA_lu e] = [].
Proof. intros. vm_compute. reflexivity. Qed.

(** 11-15 P_infO_lib.v l.111 (   ; DU Tr2/Sp/P_infO_lib holds it but has no .vo in       after l0p) *)
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

(** the window's cells have WIN_U bytes (11-15 P_ibackO_aux.v l.168) *)
Lemma win_cells_sizeP : forall bs, Z.of_nat (cells_size [CB (Z.to_nat zib_libDP_r2.WIN_U) bs]) = zib_libDP_r2.WIN_U.
Proof. intros bs. cbn [cells_size csize]. rewrite Nat.add_0_r. apply Z2Nat.id. unfold zib_libDP_r2.WIN_U. lia. Qed.

Section Arm24U.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (**      arm_machP-field laws over the free librep (D17b/DU/Tr2/ArmStmtP.arm_machP fields lr_frame, lr_vm) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  (** R3: the dsl_flag site (sites/du/dsl_flag_spec_r2, 11-15 DU/Sp/H_flag.v:65) *)
  Hypothesis dsl_flag_spec_r2 : dsl_flag_spec_stmt_r2.
  (** R3: the stage site (sites/du/stage_siteP_stmt_r2, 11-15 STAGE = A_stageO.stage_siteP_stmt, P_ibackO.v l.142) *)
  Hypothesis stage_siteP_stmt_r2 : stage_siteP_stmt librep hp.
  (** R4: the model op (         's diff: dsl.c fa6ddf48 l.1454-1489 = ZArmsGen.op_inf_back) *)
  Hypothesis Z24 : zstepD 24%N = ZArmsGen.op_inf_back raw_malloc raw_free ps_so set_so_ps.
  (**      the other arm_machP-field laws (fields lr_frame_s, lr_fa_ready) *)
  Hypothesis LR_FRAME_S : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_FA_READY : forall m d ps LA LBL, librep m d ps LA LBL -> rw_cells psegs m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]].
  (**      sites/du/LibRepWin_r2 *)
  Hypothesis LR_LBL_REL : LibRepWin_r2.LR_LBL_REL_stmt librep.
  Hypothesis LR_WIN_GET : LibRepWin_r2.LR_WIN_GET_stmt librep.
  Hypothesis LR_WIN_SET : LibRepWin_r2.LR_WIN_SET_stmt librep.
  (**     / R3 / row P_H1_ACCT / the inflateBack contract *)
  Hypothesis TW : towrite_stmt.
  Hypothesis note_siteG_r2 : note_siteG_r2.note_siteG_r2_stmt.
  Hypothesis acct_post_generic_r2 : acct_post_r2.acct_post_generic_r2_stmt librep hp.
  Hypothesis zib_libDP_r2 : zib_libDP_r2.zib_libDP_r2_stmt.
  (**      the budget lift *)
  Hypothesis BK24 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 24%N.
  Hypothesis BKK24 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 24%N.

  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (** seam 2 (RULING    ; agreed with          , its inf_back_tail): the arm's tail after inflateBackEnd (target_run+0x27bc .. the
      accounting tail target_run+0x2944), its own lemma so each Qed stays small; statement = the core's goal at that point *)
  (** seam 1 (RULING    ; agreed with          ): the init-failure branch after MC5 (target_run+0xbc0, rc != 0: the init note, then
      target_run+0xbe0 .. the accounting tail target_run+0x2944), its own lemma; statement = the core's goal at that point *)
  Lemma U_A24_fail : forall (F : actxP) (d d3 d4 : DS) (st4 : PState) (m m3 m5 : mem) (c3 c1 : vmc) (P : list byte) (wb rc0 : Z)
      (inb : list Z) (A1 A2 A3 A4 : Z) (cj scr sc2 sc3 h2 l1 : list byte)
      (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s2 t3' t4' t5' t6' : word) (FR4 : bvmap 5 word) (fc4 : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    MINVC F d4 st4 m5 c3 -> mem_inv psegs m5 ->
    rw_cells psegs m5 AddrU.d_sc_in [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))] ->
    rw_cells psegs m5 (ac_sp F + 224) [C8 (Z_to_bv 64 P_FNV_BASIS)] ->
    rw_cells psegs m5 (ac_sp F + 264) ZiStmtDU.fresh_zstream_cells' -> rw_cells psegs m5 (ac_sp F + 1152) [CB 48 cj] ->
    (flag_val c1 P = 0 \/ flag_val c1 P = 1) -> -2^31 <= rc0 < 2^31 -> rc0 <> Z_OK -> 8 <= wb <= 15 -> 0 <= zlength inb <= 8192 -> 0 <= A1 + 16 < 2^64 ->
    dinv d4 -> mf 0 d d3 -> mf 1 d3 d4 -> presP F (W24 F) m m3 -> presP F (W24 F) m3 m5 -> frm0 fc4 ->
    d_out_bytes d4 + 239 < 2^63 -> d_pc d4 <= d_fe d4 ->
    rw_cells psegs m (ac_sp F) [CB 48 scr] -> rw_cells psegs m (ac_sp F + 64) [CB 32 sc2] -> rw_cells psegs m (ac_sp F + 144) [CB 8 sc3] ->
    rw_cells psegs m (ac_sp F + 376) [CB 128 h2] -> rw_cells psegs m (ac_sp F + 1200) [CB 8 l1] ->
    implM psegs ((znote ps_so set_so_ps (s"inf_back init wb=" ++ sdecZ wb ++ s" rc=" ++ sdecZ rc0 ++ nl) ;;; ret DSL_LIBERR) d4) st4
      (fun (r : Z * DS) (st' : PState) (ms' : machine_state) =>
         implM psegs (accountD 24 (fst r) (snd r)) st' (arm_postP librep hp F 24%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR (Z_to_bv 64 U_IB_RET_INIT) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0' t1' t2'
               (Z_to_bv 64 (flag_val c1 P)) (Z_to_bv 64 wb) (Z_to_bv 64 rc0) a1' a2' a3' a4' a5' a6' a7' s2 (Z_to_bv 64 (zlength inb))
               (Z_to_bv 64 8) (Z_to_bv 64 24) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS)
               (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 2) (Z_to_bv 64 1) t3' t4' t5' t6')
          FR4 (Z_to_bv 64 U_IB_RET_INIT) fc4 None m5 (seg_rom psegs)).
  Proof.
    intros F d d3 d4 st4 m m3 m5 c3 c1 P wb rc0 inb A1 A2 A3 A4 cj scr sc2 sc3 h2 l1
           t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s2 t3' t4' t5' t6' FR4 fc4
           AOK NOK NLE NSK MC5 MI5 SPC5 HW5 ZF5 CJ5 FVR RCR RNZ WBR INR DIN DI4 MF03 MF34 PR03 PU35 FRM4 OB4 PC4 SB0 SB1 SB2 H2m L1m.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
      (* ==== + 0xbc0, rc != 0: dsl_note(V, "inf_back init wb=%d rc=%d\n") ==== *)
      assert (RNZ' : rc0 <> 0) by exact RNZ.
      apply implM_prefix'.
      eapply (ub_s4 _ (ac_sp F) wb (zlength inb) (flag_val c1 P) rc0 (A1 + 16) (A4 + 16) 0 _ _ (Z_to_bv 64 P_FNV_BASIS) [] (repeat (Z_to_bv 8 0) 56) [] m5 FR4 fc4);
        [ lia | lia | lia | exact FVR | exact RCR | lia | lia | apply repeat_length | exact MI5 | exact SPC5 | exact HW5
        | | intros E; exfalso; exact (RNZ' E) | intros E; exfalso; exact (RNZ' E) | intros E; exfalso; exact (RNZ' E) ].
      intros _. apply evt_done.
      assert (WB' : -2^31 <= wb < 2^31) by lia.
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d4 st4 m5 c3 ZF_inf_back_init_wb _ [PA_i wb; PA_i rc0] U_FMT_IB_INIT [] []);
          [ exact AOK | exact MC5 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold note_siteG_r2.P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | exact fmt_ib_init_ok
          | cbn [note_siteG_r2.args_static_r2 note_siteG_r2.arg_static_r2 app]; split; [li24P WB'|]; split; [li24P RCR| exact I]
          | unfold nl; apply zline_ib_init; [exact WB'| exact RCR]
          | apply fp_ib_init_ok
          | apply ib_init_line_len
          | apply ib_init_line_bytes
          | unfold zlength; cbn [length Z.of_nat]; lia
          | exact OB4
          | exact FRM4 ]. }
      cbv beta. intros [] d7 st7 ms7 PO7.
      destruct PO7 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR7 & fc7 & m7 & -> & FRM7 & Ed7 & MC7 & FRc7 & PR7 & MU7 & WM7).
      cbn [snd] in Ed7. subst d7. cbn [snd] in MC7.
      assert (LL1 : 1 <= zlength (ib_init_line wb rc0) <= 239) by apply ib_init_line_len.
      unfold ib_init_line in LL1.
      rewrite (ret_pc_even U_IB_RET_NOTE0) by (unfold U_IB_RET_NOTE0; first [reflexivity | cbn; lia]).
      match type of MC7 with MemInvPc _ _ _ _ _ _ ?cx => set (c7 := cx) in * end.
      match type of MC7 with MemInvPc _ _ _ ?dx _ _ _ => set (d7 := dx) in * end.
      (* ---- the window from the entry, the five bands at m7 ---- *)
      assert (PR07 : presP F (W24 F) m m7).
      { eapply presP_trans; [exact PR03|]. eapply presP_trans; [exact PU35|]. eapply presP_weakenO; [exact (winVP_W24 F)| exact PR7]. }
      assert (ZF7 : rw_cells psegs m7 (ac_sp F + 264) ZiStmtDU.fresh_zstream_cells').
      { eapply rw_cells_transport; [exact ZF5| exact MU7| exact WM7| unfold note_siteG_r2.noteW_G_r2, ZiStmtDU.fresh_zstream_cells'; cbn; unfold P_V_OFF; lia]. }
      assert (CJ7 : rw_cells psegs m7 (ac_sp F + 1152) [CB 48 cj]).
      { eapply rw_cells_transport; [exact CJ5| exact MU7| exact WM7| unfold note_siteG_r2.noteW_G_r2; cbn; unfold P_V_OFF; lia]. }
      assert (KEEP7 : forall A cs, rw_cells psegs m A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + 1312 ->
                        (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ W24 F a) -> rw_cells psegs m7 A cs).
      { intros A cs RW H1 H2 H3. eapply (rw_cells_presP_keepO F (W24 F) m m7); [exact RW| exact PR07| exact H1| lia| exact H3]. }
      assert (PSCR7 : pscratch F m7).
      { unfold pscratch, P_S_OFF, P_LOCALS_OFF. split; [| split; [| split; [| split]]].
        - exists scr. apply KEEP7; [exact SB0| lia| cbn; lia|]. intros a Ha X. unfold W24, winVP, ibS, P_V_OFF in X. cbn in Ha. lia.
        - exists sc2. apply KEEP7; [exact SB1| lia| cbn; lia|]. intros a Ha X. unfold W24, winVP, ibS, P_V_OFF in X. cbn in Ha. lia.
        - exists sc3. apply KEEP7; [exact SB2| lia| cbn; lia|]. intros a Ha X. unfold W24, winVP, ibS, P_V_OFF in X. cbn in Ha. lia.
        - eapply (band_of2 m7 (ac_sp F + 264) (ac_sp F + 376) ZiStmtDU.fresh_zstream_cells' [CB 128 h2] 240);
            [ exact ZF7
            | apply KEEP7; [exact H2m| lia| cbn; lia|]; intros a Ha X; unfold W24, winVP, ibS, P_V_OFF in X; cbn in Ha; lia
            | unfold ZiStmtDU.fresh_zstream_cells'; cbn; lia | reflexivity ].
        - eapply (band_of2 m7 (ac_sp F + 1152) (ac_sp F + 1200) [CB 48 cj] [CB 8 l1] 56);
            [ exact CJ7
            | apply KEEP7; [exact L1m| lia| cbn; lia|]; intros a Ha X; unfold W24, winVP, ibS, P_V_OFF in X; cbn in Ha; lia
            | cbn; lia | reflexivity ]. }
      assert (PRA7 : presP F (winArmP F) m m7) by (eapply presP_weakenO; [exact (W24_arm F)| exact PR07]).
      assert (DI7 : dinv d7) by (subst d7; apply vnote_d_dinv; [clear -LL1; lia| exact OB4| exact DI4]).
      assert (AF7 : arm_frame d d7).
      { subst d7. eapply (mf_arm_frame 2); [| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
        replace 2 with (0 + 1 + 1) by reflexivity.
        eapply mf_trans; [eapply mf_trans; [exact MF03| exact MF34| lia| lia]| apply vnote_d_mf; [clear -LL1; lia| exact PC4]| lia| lia]. }
      pose proof MC7 as (LA7 & LBL7 & errv7 & _ & _ & _ & BAND7 & _).
      (* ==== ret DSL_LIBERR: + 0xbe0 .. + 0x18b8: s10 := 1, s3 := 224(sp) ; the accounting tail target_run+0x2944 ==== *)
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      eapply (ub_s4f _ (ac_sp F) (Z_to_bv 64 P_FNV_BASIS)); [lia| lia| exact (pconsts_basis F m7 BAND7)|].
      assert (K24 : Z.of_N 24 < 256) by (cbn; lia). assert (RC1 : 0 <= 1 <= 2) by lia.
      exact (acct_post_generic_r2 LR_FRAME LR_VM F 24%N d d7 m m7 st7 c7 1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR7 fc7
               (conj AOK (conj NOK (conj NLE (conj NSK (conj RC1 (conj K24
                 (conj MC7 (conj PSCR7 (conj PRA7 (conj DI7 (conj AF7 FRM7)))))))))))).
  Qed.

  Lemma U_A24_tail : forall (F : actxP) (d d3 d8 : DS) (st8 : PState) (m m8 : mem) (c3 c1 : vmc) (P : list byte)
      (kf : bool) (inb : list Z) (wb : Z) res (A1 : Z) (j1' j2' scr sc2 sc3 h2 l1 : list byte)
      (v0 v1 v2 v3 v4 v5 v6 v11 v12 v13 v14 v15 v16 v17 : word) (FR4 : bvmap 5 word) (fc8 : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    MINVC F d8 st8 m8 c3 -> dinv d8 -> mf 0 d d3 -> mf 1 d3 d8 -> presP F (W24 F) m m8 ->
    rw_cells psegs m8 (ac_sp F + 1152) (zib_libDP_r2.ibctx_cells (A1 + 16) (InfBack.ibr_ins res) (InfBack.ibr_outs res) (Z_to_bv 64 0)) ->
    rw_cells psegs m8 (ac_sp F + 264) (zib_libDP_r2.zstrm_back_cells j1' 0 j2') ->
    zib_libDP_r2.ibout_rng (InfBack.ibr_outs res) -> -2^31 <= InfBack.ibr_rc res < 2^31 -> frm0 fc8 ->
    Z.b2z kf = flag_val c1 P -> 8 <= wb <= 15 -> 0 <= zlength inb <= 8192 ->
    d_pc d8 <= d_fe d8 -> d_out_bytes d8 + 478 < 2^63 ->
    rw_cells psegs m (ac_sp F) [CB 48 scr] -> rw_cells psegs m (ac_sp F + 64) [CB 32 sc2] -> rw_cells psegs m (ac_sp F + 144) [CB 8 sc3] ->
    rw_cells psegs m (ac_sp F + 376) [CB 128 h2] -> rw_cells psegs m (ac_sp F + 1200) [CB 8 l1] ->
    implM psegs
      ((znote ps_so set_so_ps
          (s"inf_back wb=" ++ sdecZ wb ++ s" in=" ++ udecZ (zlength inb) ++ s" pre=" ++ sdecZ (if kf then 1 else 0)
           ++ s" rc=" ++ sdecZ (InfBack.ibr_rc res) ++ s" end=" ++ sdecZ Z_OK ++ nl) ;;;
        znote ps_so set_so_ps
          (s"  outn=" ++ udecZ (ibo_total (InfBack.ibr_outs res)) ++ s" calls=" ++ udecZ (ibo_calls (InfBack.ibr_outs res))
           ++ s" stopped=" ++ sdecZ (ibo_stopped (InfBack.ibr_outs res)) ++ s" h=" ++ hex16 (ibo_h (InfBack.ibr_outs res)) ++ nl) ;;;
        ret (if InfBack.ibr_rc res =? Z_STREAM_END then DSL_OK else DSL_LIBERR)) d8)
      st8
      (fun (r : Z * DS) (st' : PState) (ms' : machine_state) =>
         implM psegs (accountD 24 (fst r) (snd r)) st' (arm_postP librep hp F 24%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR (Z_to_bv 64 U_IB_RET_END) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) v0 v1 v2
               (Z_to_bv 64 (flag_val c1 P)) (Z_to_bv 64 wb) (Z_to_bv 64 Z_OK) v11 v12 v13 v14 v15 v16 v17
               (Z_to_bv 64 (InfBack.ibr_rc res)) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 8) (Z_to_bv 64 24)
               (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END))
               (Z_to_bv 64 2) (Z_to_bv 64 1) v3 v4 v5 v6)
          FR4 (Z_to_bv 64 U_IB_RET_END) fc8 None m8 (seg_rom psegs)).
  Proof.
    intros F d d3 d8 st8 m m8 c3 c1 P kf inb wb res A1 j1' j2' scr sc2 sc3 h2 l1 v0 v1 v2 v3 v4 v5 v6 v11 v12 v13 v14 v15 v16 v17 FR4 fc8
           AOK NOK NLE NSK MC8 DI8 MF03 MF38 PR08 CTX8 ZS8 OUT7 RCR7 FRM8 KFV WBR INR PC8 OB8x SB0 SB1 SB2 H2m L1m.
    assert (OB8 : d_out_bytes d8 + 239 < 2^63) by lia.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    (* ==== + 0x2bd8: dsl_note(V, "inf_back wb=%d in=%lu pre=%d rc=%d end=%d\n") ==== *)
    apply implM_prefix'.
    eapply (ub_s6 _ (ac_sp F) m8 FR4 fc8); [lia| lia|].
    apply evt_done.
    assert (WB' : -2^31 <= wb < 2^31) by lia.
    assert (INB' : 0 <= zlength inb < 2^64) by lia.
    assert (PRE' : -2^31 <= (if kf then 1 else 0) < 2^31) by (destruct kf; lia).
    assert (RZ0 : -2^31 <= Z_OK < 2^31) by (unfold Z_OK; lia).
    eapply implMD_bind.
    { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d8 st8 m8 c3 ZF_inf_back_wb _
                [PA_i wb; PA_lu (zlength inb); PA_i (if kf then 1 else 0); PA_i (InfBack.ibr_rc res); PA_i Z_OK] U_FMT_IB_WB [] []);
        [ exact AOK | exact MC8 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold note_siteG_r2.P_VNOTE_DEPTH_r2; lia
        | cbn [u64s map app]; apply bytes_at_nil; lia
        | exact fmt_ib_wb_ok
        | cbn [note_siteG_r2.args_static_r2 note_siteG_r2.arg_static_r2 app]; split; [li24P WB'|]; split; [lu24P INB'|];
          split; [rewrite <- KFV; destruct kf; (split; [cbn; lia| vm_compute; reflexivity])|];
          split; [li24P RCR7|]; split; [li24P RZ0| exact I]
        | unfold nl; apply zline_ib_wb; [exact WB'| exact INB'| exact PRE'| exact RCR7| exact RZ0]
        | apply fp_ib_wb_ok
        | apply ib_wb_line_len
        | apply ib_wb_line_bytes
        | unfold zlength; cbn [length Z.of_nat]; lia
        | exact OB8
        | exact FRM8 ]. }
    cbv beta. intros [] d9 st9 ms9 PO9.
    destruct PO9 as (o0' & o1' & o2' & w0' & w1' & w2' & w3' & w4' & w5' & w6' & w7' & o3' & o4' & o5' & o6' & FR9 & fc9 & m9 & -> & FRM9 & Ed9 & MC9 & FRc9 & PR89 & MU9 & WM9).
    cbn [snd] in Ed9. subst d9. cbn [snd] in MC9.
    assert (LL1 : 1 <= zlength (ib_wb_line wb (zlength inb) (if kf then 1 else 0) (InfBack.ibr_rc res) Z_OK) <= 239) by apply ib_wb_line_len.
    pose proof (vnote_d_mf true (ib_wb_line wb (zlength inb) (if kf then 1 else 0) (InfBack.ibr_rc res) Z_OK) d8 ltac:(lia) PC8) as MFN1.
    unfold ib_wb_line in LL1, MFN1.
    pose proof (mf_out_bytes _ _ _ MFN1) as OBN1. pose proof (mf_pc _ _ _ MFN1) as PCN1. pose proof (mf_fe _ _ _ MFN1) as FEN1.
    rewrite (ret_pc_even U_IB_RET_NOTE1) by (unfold U_IB_RET_NOTE1; first [reflexivity | cbn; lia]).
    match type of MC9 with MemInvPc _ _ _ _ _ _ ?cx => set (c9 := cx) in * end.
    (* ==== + 0x2bfc: the ctx's counters -> dsl_note(V, "  outn=%lu calls=%lu stopped=%d h=%016llx\n") ==== *)
    assert (CTX9 : rw_cells psegs m9 (ac_sp F + 1152) (zib_libDP_r2.ibctx_cells (A1 + 16) (InfBack.ibr_ins res) (InfBack.ibr_outs res) (Z_to_bv 64 0))).
    { eapply rw_cells_transport; [exact CTX8| exact MU9| exact WM9| unfold note_siteG_r2.noteW_G_r2, zib_libDP_r2.ibctx_cells; cbn; unfold P_V_OFF; lia]. }
    assert (ZS9 : rw_cells psegs m9 (ac_sp F + 264) (zib_libDP_r2.zstrm_back_cells j1' 0 j2')).
    { eapply rw_cells_transport; [exact ZS8| exact MU9| exact WM9| unfold note_siteG_r2.noteW_G_r2, zib_libDP_r2.zstrm_back_cells; cbn; unfold P_V_OFF; lia]. }
    pose proof OUT7 as (OT1 & OT2 & OT3 & OT4).
    assert (STO : -2^31 <= ibo_stopped (InfBack.ibr_outs res) < 2^31) by (clear - OT3; lia).
    apply implM_prefix'.
    eapply (ub_s7 _ (ac_sp F) (A1 + 16) _ _ (ibo_total (InfBack.ibr_outs res)) (ibo_calls (InfBack.ibr_outs res))
              (ibo_stopped (InfBack.ibr_outs res)) (ibo_h (InfBack.ibr_outs res)) (Z_to_bv 64 0) m9 FR9 fc9); [lia| lia| exact STO| exact CTX9|].
    apply evt_done.
    assert (OB9 : d_out_bytes (note_siteG_r2.vnote_d_r2 true (s"inf_back wb=" ++ sdecZ wb ++ s" in=" ++ udecZ (zlength inb) ++ s" pre=" ++ sdecZ (if kf then 1 else 0)
                                             ++ s" rc=" ++ sdecZ (InfBack.ibr_rc res) ++ s" end=" ++ sdecZ Z_OK ++ nl) d8) + 239 < 2^63)
      by (change (note_siteG_r2.vnote_d_r2) with (vnote_d); lia).
    assert (TOT : 0 <= ibo_total (InfBack.ibr_outs res) < 2^64) by (unfold IB_OUT_MAX in OT1; replace zib_libDP_r2.WIN_U with 32768 in OT1 by reflexivity; lia).
    assert (CAL : 0 <= ibo_calls (InfBack.ibr_outs res) < 2^64) by lia.
    assert (HH : 0 <= ibo_h (InfBack.ibr_outs res) < 2^64) by lia.
    eapply implMD_bind.
    { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) _ st9 m9 c9 ZF_outn _
                [PA_lu (ibo_total (InfBack.ibr_outs res)); PA_lu (ibo_calls (InfBack.ibr_outs res)); PA_i (ibo_stopped (InfBack.ibr_outs res));
                 PA_lu (ibo_h (InfBack.ibr_outs res))] U_FMT_IB_OUTN [] []);
        [ exact AOK | exact MC9 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold note_siteG_r2.P_VNOTE_DEPTH_r2; lia
        | cbn [u64s map app]; apply bytes_at_nil; lia
        | exact fmt_ib_outn_ok
        | cbn [note_siteG_r2.args_static_r2 note_siteG_r2.arg_static_r2 app]; split; [lu24P TOT|]; split; [lu24P CAL|]; split; [li24P STO|]; split; [lu24P HH| exact I]
        | unfold nl; apply zline_ib_outn; [exact TOT| exact CAL| exact STO| exact HH]
        | apply fp_ib_outn_ok
        | apply ib_outn_line_len
        | apply ib_outn_line_bytes
        | unfold zlength; cbn [length Z.of_nat]; lia
        | exact OB9
        | exact FRM9 ]. }
    cbv beta. intros [] d10 st10 ms10 PO10.
    destruct PO10 as (p0' & p1' & p2' & r0' & r1' & r2' & r3' & r4' & r5' & r6' & r7' & p3' & p4' & p5' & p6' & FR10 & fc10 & m10 & -> & FRM10 & Ed10 & MC10 & FRc10 & PR910 & MU10 & WM10).
    cbn [snd] in Ed10. subst d10. cbn [snd] in MC10.
    assert (LL2 : 1 <= zlength (ib_outn_line (ibo_total (InfBack.ibr_outs res)) (ibo_calls (InfBack.ibr_outs res)) (ibo_stopped (InfBack.ibr_outs res))
                                   (ibo_h (InfBack.ibr_outs res))) <= 239) by apply ib_outn_line_len.
    unfold ib_outn_line in LL2.
    rewrite (ret_pc_even U_IB_RET_NOTE2) by (unfold U_IB_RET_NOTE2; first [reflexivity | cbn; lia]).
    match type of MC10 with MemInvPc _ _ _ _ _ _ ?cx => set (c10 := cx) in * end.
    match type of MC10 with MemInvPc _ _ _ ?dx _ _ _ => set (d10 := dx) in * end.
    (* ---- the window from the entry, the four bands at m10 ---- *)
    assert (PR010 : presP F (W24 F) m m10).
    { eapply presP_trans; [exact PR08|].
      eapply presP_trans; [eapply presP_weakenO; [exact (winVP_W24 F)| exact PR89]|]. eapply presP_weakenO; [exact (winVP_W24 F)| exact PR910]. }
    assert (CTX10 : rw_cells psegs m10 (ac_sp F + 1152) (zib_libDP_r2.ibctx_cells (A1 + 16) (InfBack.ibr_ins res) (InfBack.ibr_outs res) (Z_to_bv 64 0))).
    { eapply rw_cells_transport; [exact CTX9| exact MU10| exact WM10| unfold note_siteG_r2.noteW_G_r2, zib_libDP_r2.ibctx_cells; cbn; unfold P_V_OFF; lia]. }
    assert (ZS10 : rw_cells psegs m10 (ac_sp F + 264) (zib_libDP_r2.zstrm_back_cells j1' 0 j2')).
    { eapply rw_cells_transport; [exact ZS9| exact MU10| exact WM10| unfold note_siteG_r2.noteW_G_r2, zib_libDP_r2.zstrm_back_cells; cbn; unfold P_V_OFF; lia]. }
    assert (KEEP10 : forall A cs, rw_cells psegs m A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + 1312 ->
                      (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ W24 F a) -> rw_cells psegs m10 A cs).
    { intros A cs RW H1 H2 H3. eapply (rw_cells_presP_keepO F (W24 F) m m10); [exact RW| exact PR010| exact H1| lia| exact H3]. }
    assert (PSCR10 : pscratch F m10).
    { unfold pscratch, P_S_OFF, P_LOCALS_OFF. split; [| split; [| split; [| split]]].
      - exists scr. apply KEEP10; [exact SB0| lia| cbn; lia|]. intros a Ha X. unfold W24, winVP, ibS, P_V_OFF in X. cbn in Ha. lia.
      - exists sc2. apply KEEP10; [exact SB1| lia| cbn; lia|]. intros a Ha X. unfold W24, winVP, ibS, P_V_OFF in X. cbn in Ha. lia.
      - exists sc3. apply KEEP10; [exact SB2| lia| cbn; lia|]. intros a Ha X. unfold W24, winVP, ibS, P_V_OFF in X. cbn in Ha. lia.
      - eapply (band_of2 m10 (ac_sp F + 264) (ac_sp F + 376) (zib_libDP_r2.zstrm_back_cells j1' 0 j2') [CB 128 h2] 240);
          [ exact ZS10
          | apply KEEP10; [exact H2m| lia| cbn; lia|]; intros a Ha X; unfold W24, winVP, ibS, P_V_OFF in X; cbn in Ha; lia
          | unfold zib_libDP_r2.zstrm_back_cells; cbn; lia | reflexivity ].
      - eapply (band_of2 m10 (ac_sp F + 1152) (ac_sp F + 1200) (zib_libDP_r2.ibctx_cells (A1 + 16) (InfBack.ibr_ins res) (InfBack.ibr_outs res) (Z_to_bv 64 0)) [CB 8 l1] 56);
          [ exact CTX10
          | apply KEEP10; [exact L1m| lia| cbn; lia|]; intros a Ha X; unfold W24, winVP, ibS, P_V_OFF in X; cbn in Ha; lia
          | unfold zib_libDP_r2.ibctx_cells; cbn; lia | reflexivity ]. }
    assert (PRA10 : presP F (winArmP F) m m10) by (eapply presP_weakenO; [exact (W24_arm F)| exact PR010]).
    assert (DI10 : dinv d10).
    { subst d10. apply vnote_d_dinv; [clear -LL2; lia| exact OB9| apply vnote_d_dinv; [clear -LL1; lia| exact OB8| exact DI8]]. }
    assert (AF10 : arm_frame d d10).
    { subst d10. eapply (mf_arm_frame 3); [| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
      replace 3 with (0 + 1 + 1 + 1) by reflexivity.
      eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF03| exact MF38| lia| lia]| exact MFN1| lia| lia]
                       | apply vnote_d_mf; [clear -LL2; lia| exact (mf_pcfe _ _ _ MFN1)]| lia| lia]. }
    pose proof MC10 as (_ & _ & _ & _ & _ & _ & BAND10 & _).
    (* ==== ret: + 0x2800 .. + 0x18b8: s10 := (rc != Z_STREAM_END), s3 := 224(sp) ; the accounting tail target_run+0x2944 ==== *)
    unfold Z_STREAM_END, DSL_OK, DSL_LIBERR.
    assert (RCB : 0 <= (if InfBack.ibr_rc res =? 1 then 0 else 1) <= 2) by (destruct (InfBack.ibr_rc res =? 1); lia).
    apply implMD_ret. apply evt_done. cbn [fst snd].
    rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
    eapply (ub_s8 _ (ac_sp F) (InfBack.ibr_rc res) (Z_to_bv 64 P_FNV_BASIS) m10 FR10 fc10); [lia| lia| exact RCR7| exact (pconsts_basis F m10 BAND10)|].
    intros x18'.
    assert (K24 : Z.of_N 24 < 256) by (cbn; lia).
    exact (acct_post_generic_r2 LR_FRAME LR_VM F 24%N d d10 m m10 st10 c10 (if InfBack.ibr_rc res =? 1 then 0 else 1)
             _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR10 fc10
             (conj AOK (conj NOK (conj NLE (conj NSK (conj RCB (conj K24
               (conj MC10 (conj PSCR10 (conj PRA10 (conj DI10 (conj AF10 FRM10)))))))))))).
  Qed.

  (** seam 3 (RULING    ; as          's inf_back_succ): the success branch after inflateBackInit_ returned Z_OK (grant,
      window, inflateBack, inflateBackEnd, then U_A24_tail), its own lemma; statement = the core's local context at that point
      (         's seam method) *)
  Lemma U_A24_succ :
    forall (F : actxP),
    forall (d : DS),
    forall (st : PState),
    forall (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (AOK : pactx_ok F),
    forall (c : vmc),
    forall (MI : MINVC F d st m c),
    forall (scr : list byte),
    forall (SB0 : rw_cells psegs m (ac_sp F) [CB 48 scr]),
    forall (sc2 : list byte),
    forall (SB1 : rw_cells psegs m (ac_sp F + 64) [CB 32 sc2]),
    forall (sc3 : list byte),
    forall (SB2 : rw_cells psegs m (ac_sp F + 144) [CB 8 sc3]),
    forall (hl : list byte),
    forall (SB3 : rw_cells psegs m (ac_sp F + 264) [CB 240 hl]),
    forall (loc : list byte),
    forall (SB4 : rw_cells psegs m (ac_sp F + 1152) [CB 56 loc]),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (NOK : d_n_ok d < d_budget d),
    forall (NLE : d_n_liberr d < d_budget d),
    forall (NSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (FRM : frm0 fc),
    forall (LA LBL : list block),
    forall (errv : word),
    forall (V : VATU m (ac_sp F + P_V_OFF) c),
    forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : vm_wf d),
    forall (BAND : PCONSTS_any F m),
    forall (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA),
    forall (SCR : scratch_ok m d LA),
    forall (HP : RHEAP st (ac_lb F ++ LA ++ LBL) m),
    forall (LR : librep m d (pws c) LA LBL),
    forall (ALLOCINJ : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (SO : stdout_file m (ps_so st)),
    let P : list byte := to_bytes (d_prog d) in
    forall (PAY : bytes_at psegs m (ac_pay F) P),
    forall (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))),
    forall (IB1 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR : rw_cells psegs m RERRNO [C4 errv]),
    forall (UP : stdout_ptr_cells m),
    forall (UR : prelro_cells0 m),
    forall (MEMI : mem_inv psegs m),
    forall (ST : stk psegs m (ac_lo F) (ac_sp F)),
    forall (AUX : rauxv_ok m (ac_ab F)),
    forall (A16 : ac_sp F mod 16 = 0),
    forall (CE : ATOP <= ac_lo F),
    forall (ALO : ac_lo F + 65536 <= ac_sp F),
    forall (AAB : ac_sp F + 1312 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + 64 < 2 ^ 31),
    forall (RM3 : d_out_bytes d + 239 * 64 < 2 ^ 62),
    forall (Q1 : 0 < blk_addr (ac_buf F)),
    forall (Q2 : blk_addr (ac_buf F) mod 16 = 0),
    forall (Q3 : 0 <= blk_size (ac_buf F)),
    forall (Q4 : blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP),
    forall (Q5 : blk_addr (ac_buf F) + blk_size (ac_buf F) <= 65536 ∨ 458752 <= blk_addr (ac_buf F)),
    forall (WFC : vmc_wf c),
    forall (PRE : u8_pre (ac_sp F + P_V_OFF) c P),
    forall (PTOP : ac_pay F + zlength (d_prog d) <= ATOP),
    forall (E1 : mv_prog c = ac_pay F),
    forall (E2 : mv_prog_len c = zlength (d_prog d)),
    forall (E3 : mv_pc c = d_pc d),
    forall (E4 : mv_op_off c = d_op_off d),
    forall (E5 : mv_frame_end c = d_fe d),
    forall (Erest : mv_cfg c = ac_cfg F ∧ mv_cfg_len c = zlength (d_cfg d) ∧ mv_repeats c = d_repeats d ∧ mv_terse c = zb (d_terse d) ∧ mv_step_max c = d_step_max d ∧ mv_budget c = d_budget d ∧ mv_steps c = d_steps d ∧ mv_n_ok c = d_n_ok d ∧ mv_n_liberr c = d_n_liberr d ∧ mv_n_skip c = d_n_skip d ∧ mv_saw_liberr c = zb (d_saw_liberr d) ∧ mv_last_rc c = d_last_rc d ∧ mv_n_chk c = d_n_chk d ∧ mv_n_fail c = d_n_fail d ∧ mv_failed c = zb (d_failed d) ∧ mv_alloc_base c = d_alloc_base d ∧ mv_out_bytes c = d_out_bytes d ∧ mv_out_written c = d_out_written d ∧ mv_digest c = d_digest d ∧ mv_rng c = d_rng d ∧ mv_live c = d_live d ∧ hs_rel hp (d_h d) (mv_h c) ∧ mv_bits c = d_bits d ∧ mv_nbits c = d_nbits d),
    forall (NBC : mv_nbits c = 0),
    let zj : list byte := firstn 112 hl in
    let h2 : list byte := firstn 128 (skipn 112 hl) in
    forall (ZJm : rw_cells psegs m (ac_sp F + 264) [CB 112 zj]),
    forall (H2m : rw_cells psegs m (ac_sp F + 376) [CB 128 h2]),
    let cj : list byte := firstn 48 loc in
    let l1 : list byte := firstn 8 (skipn 48 loc) in
    forall (CJm : rw_cells psegs m (ac_sp F + 1152) [CB 48 cj]),
    forall (L1m : rw_cells psegs m (ac_sp F + 1200) [CB 8 l1]),
    forall (b : Z),
    forall (d1 : DS),
    forall (EU1 : u8D d = (b, d1)),
    forall (UB1 : b = u8_val c P),
    let c1 : vmc := set_pc c (u8_pc c) in
    forall (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 c1),
    forall (WF1 : vm_wf d1),
    forall (K1 : dkeep d d1),
    forall (PS1 : prstep d d1),
    forall (DI1 : dinv d1),
    forall (MF1 : mf 0 d d1),
    forall (BR : 0 <= b < 256),
    forall (K1P : d_prog d1 = d_prog d),
    forall (PC1 : d_pc d1 <= d_fe d1),
    forall (kf : bool),
    forall (d2 : DS),
    forall (EFL : flagD d1 = (kf, d2)),
    forall (KFV : Z.b2z kf = flag_val c1 P),
    let c2 : vmc := flag_vmc c1 P in
    forall (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2),
    forall (WF2 : vm_wf d2),
    forall (K2 : dkeep d1 d2),
    forall (MF2 : mf 0 d1 d2),
    forall (DI2 : dinv d2),
    forall (K02 : dkeep d d2),
    forall (E2P : d_prog d2 = d_prog d),
    forall (E2C : d_cfg d2 = d_cfg d),
    forall (E2F : d_fe d2 = d_fe d),
    forall (E2H : d_h d2 = d_h d),
    forall (E2T : d_t d2 = d_t d),
    forall (E2A : d_arena d2 = d_arena d),
    forall (E2B : d_blocks d2 = d_blocks d),
    forall (E2S : d_sched32 d2 = d_sched32 d),
    forall (E2N : d_alloc_n d2 = d_alloc_n d),
    forall (E2OB : d_out_bytes d2 = d_out_bytes d),
    forall (E2OW : d_out_written d2 = d_out_written d),
    forall (E2DG : d_digest d2 = d_digest d),
    forall (E2TE : d_terse d2 = d_terse d),
    forall (MF02 : mf 0 d d2),
    forall (NBC1 : mv_nbits c1 = 0),
    forall (FV1 : flag_val c1 P = Z.land (u8_val c1 P) 1),
    forall (FC1 : flag_vmc c1 P = set_bits (set_pc c1 (u8_pc c1)) (u8_val c1 P ≫ 1) 7),
    forall (BR1 : 0 <= u8_val c1 P < 256),
    forall (ZIO : zt_in_ok (d_t d) = true),
    forall (ZOO : zt_out_ok (d_t d) = true),
    forall (ZDO : zt_dict_ok (d_t d) = true),
    forall (ZWO : zt_win_ok (d_t d) = true),
    forall (LA0 : list block),
    forall (p1 p2 p3 p4 : bptr),
    forall (A1 A2 A3 A4 : Z),
    forall (jj1 jj2 jj3 : list byte),
    forall (ELA : LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (SPC : rw_cells psegs m AddrU.d_sc_in [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]),
    forall (J1 : rw_cells psegs m (A1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) jj1]),
    forall (J2 : rw_cells psegs m (A2 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) jj2]),
    forall (J3 : rw_cells psegs m (A3 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) jj3]),
    let wb : Z := 8 + Z.of_N (Z.to_N b mod 8) in
    forall (EWB : Z.land (u8_val c P) 7 + 8 = wb),
    forall (WBR : 8 <= wb <= 15),
    forall (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)),
    forall (IN4 : In (p4, A4, 32784) (ac_lb F ++ LA ++ LBL)),
    forall (B11 : 0 < A1),
    forall (B12 : A1 mod 16 = 0),
    forall (B13 : 0 <= 8208),
    forall (B14 : A1 + 8208 <= ATOP),
    forall (B15 : A1 + 8208 <= 65536 ∨ 458752 <= A1),
    forall (B41 : 0 < A4),
    forall (B42 : A4 mod 16 = 0),
    forall (B43 : 0 <= 32784),
    forall (B44 : A4 + 32784 <= ATOP),
    forall (B45 : A4 + 32784 <= 65536 ∨ 458752 <= A4),
    forall (PB : u8ro psegs m (mv_prog c) P),
    forall (PLOc : mv_prog c + mv_prog_len c <= ac_lo F),
    forall (FOK : flag_ok c1),
    forall (FVR : flag_val c1 P = 0 ∨ flag_val c1 P = 1),
    forall (m1 : mem),
    forall (z11 z12 z13 : word),
    forall (V1 : VATU m1 (ac_sp F + 504) (set_pc c (u8_pc c))),
    forall (PB1 : u8ro psegs m1 (mv_prog c) P),
    forall (MI1 : mem_inv psegs m1),
    forall (MU1 : munch [(ac_sp F + 504 + 16, ac_sp F + 504 + 24)] m m1),
    forall (WM1 : wmono psegs m m1),
    forall (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)),
    forall (x1' y11 y12 y13 : word),
    forall (m2 : mem),
    forall (MU2 : munch [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 504 + 576, ac_sp F + 504 + 584); (ac_sp F - 16, ac_sp F)] m1 m2),
    forall (WM2 : wmono psegs m1 m2),
    forall (MI2 : mem_inv psegs m2),
    forall (V2 : VATU m2 (ac_sp F + 504) (flag_vmc c1 P)),
    forall (PB2 : u8ro psegs m2 (mv_prog c1) P),
    forall (ST2 : stk psegs m2 (ac_lo F) (ac_sp F)),
    forall (MU02 : munch [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 504 + 576, ac_sp F + 504 + 584); (ac_sp F - 16, ac_sp F)] m m2),
    forall (WM02 : wmono psegs m m2),
    forall (SPC2 : rw_cells psegs m2 AddrU.d_sc_in [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]),
    forall (PR02 : presP F (W24 F) m m2),
    forall (BAND2 : PCONSTS_any F m2),
    forall (EHV2 : mv_h c2 = mv_h c),
    forall (EAR2 : mv_arena c2 = mv_arena c),
    forall (PWS2 : pws c2 = pws c),
    forall (MC2 : MINVC F d2 st m2 c2),
    forall (ZJ2 : rw_cells psegs m2 (ac_sp F + 264) [CB 112 zj]),
    forall (CJ2 : rw_cells psegs m2 (ac_sp F + 1152) [CB 48 cj]),
    forall (SP21 : rw_cells psegs m2 AddrU.d_sc_in [C8 (Z_to_bv 64 (A1 + 16))]),
    forall (SP24 : rw_cells psegs m2 (AddrU.d_sc_in + 24) [C8 (Z_to_bv 64 (A4 + 16))]),
    forall (inb : list Z),
    forall (d3 : DS),
    forall (q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 : word),
    forall (m3 : mem),
    forall (c3 : vmc),
    forall (MC3 : MINVC F d3 st m3 c3),
    forall (EH3 : mv_h c3 = mv_h c2),
    forall (EA3 : mv_arena c3 = mv_arena c2),
    forall (K23 : dkeep d2 d3),
    forall (MF23 : mf 0 d2 d3),
    forall (DI3 : dinv d3),
    forall (INL : zlength inb <= 8192),
    forall (INB3 : Forall (λ b : Z, 0 <= b < 256) inb),
    forall (BYT3 : bytes_at psegs m3 (A1 + 16) (to_bytes inb)),
    forall (MU23 : munch [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 504 + 168, ac_sp F + 504 + 176); (A1 + 16, A1 + 16 + 8192); (ac_sp F - 96, ac_sp F)] m2 m3),
    forall (WM23 : wmono psegs m2 m3),
    forall (PR23 : presP F (winVP F) m2 m3),
    forall (E3P : d_prog d3 = d_prog d2),
    forall (E3C : d_cfg d3 = d_cfg d2),
    forall (E3F : d_fe d3 = d_fe d2),
    forall (E3H : d_h d3 = d_h d2),
    forall (E3T : d_t d3 = d_t d2),
    forall (E3A : d_arena d3 = d_arena d2),
    forall (E3B : d_blocks d3 = d_blocks d2),
    forall (E3S : d_sched32 d3 = d_sched32 d2),
    forall (E3N : d_alloc_n d3 = d_alloc_n d2),
    forall (E3OB : d_out_bytes d3 = d_out_bytes d2),
    forall (E3OW : d_out_written d3 = d_out_written d2),
    forall (E3DG : d_digest d3 = d_digest d2),
    forall (E3TE : d_terse d3 = d_terse d2),
    forall (INR : 0 <= zlength inb <= 8192),
    forall (LA3 LBL3 : list block),
    forall (errv3 : word),
    forall (V3 : VATU m3 (ac_sp F + P_V_OFF) c3),
    forall (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3),
    forall (WF3 : vm_wf d3),
    forall (BAND3 : PCONSTS_any F m3),
    forall (CH3 : arena_chain psegs m3 (mv_arena c3) (d_arena d3) LA3),
    forall (SCR3 : scratch_ok m3 d3 LA3),
    forall (HP3 : RHEAP st (ac_lb F ++ LA3 ++ LBL3) m3),
    forall (LR3 : librep m3 d3 (pws c3) LA3 LBL3),
    forall (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 d3),
    forall (SO3 : stdout_file m3 (ps_so st)),
    forall (PAY3 : bytes_at psegs m3 (ac_pay F) (to_bytes (d_prog d3))),
    forall (CFG3 : bytes_at psegs m3 (ac_cfg F) (to_bytes (d_cfg d3))),
    forall (IB13 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB23 : ac_cfg F + zlength (d_cfg d3) <= ac_pay F),
    forall (IB33 : ac_pay F + zlength (d_prog d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR3 : rw_cells psegs m3 RERRNO [C4 errv3]),
    forall (UP3 : stdout_ptr_cells m3),
    forall (UR3 : prelro_cells0 m3),
    forall (MEMI3 : mem_inv psegs m3),
    forall (ST3 : stk psegs m3 (ac_lo F) (ac_sp F)),
    forall (AUX3 : rauxv_ok m3 (ac_ab F)),
    forall (SPC3 : rw_cells psegs m3 AddrU.d_sc_in [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]),
    forall (ZJ3 : rw_cells psegs m3 (ac_sp F + 264) [CB 112 zj]),
    forall (CJ3 : rw_cells psegs m3 (ac_sp F + 1152) [CB 48 cj]),
    forall (PR03 : presP F (W24 F) m m3),
    forall (FAR3 : rw_cells psegs m3 (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]]),
    forall (SCH3 : 0 <= d_sched32 d3 < 2 ^ 32),
    forall (AN3 : 0 <= d_alloc_n d3 < 2 ^ 31),
    forall (CF3 : Forall (λ b : Z, 0 <= b < 256) (d_cfg d3)),
    forall (IDS3 : ids_ok (d_blocks d3) (d_alloc_n d3)),
    forall (m4 : mem),
    forall (w5 w6 w7 w15 w16 w17 w28 w29 w30 w31 : word),
    forall (MI4 : mem_inv psegs m4),
    forall (MU34 : munch [(ac_sp F + 264, ac_sp F + 376)] m3 m4),
    forall (WM34 : wmono psegs m3 m4),
    forall (ZF4 : rw_cells psegs m4 (ac_sp F + 264) ub_fresh_cells),
    forall (FA4 : rw_cells psegs m4 U_IB_FA_READY [CB 1 [Z_to_bv 8 1]]),
    forall (SPC4 : rw_cells psegs m4 AddrU.d_sc_in [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]),
    forall (HP4 : RHEAP st ((ac_lb F ++ LA3) ++ LBL3) m4),
    forall (AUX4 : rauxv_ok m4 (ac_ab F)),
    forall (ERR4 : rw_cells psegs m4 RERRNO [C4 errv3]),
    forall (AEF4 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m4 d3),
    forall (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)),
    forall (LBR3 : LibRepP.lbl_rel (d_blocks d3) LBL3),
    forall (ist : inflate_state),
    forall (z1 : zstrm),
    forall (d4 : DS),
    forall (st4 : PState),
    forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    forall (FR4 : bvmap 5 word),
    forall (fc4 : bv 32),
    forall (m5 : mem),
    forall (errv4 : word),
    forall (nb : list (N * (bptr * Z))),
    forall (NL : list block),
    forall (FRM4 : frm0 fc4),
    forall (ED4 : d4 = sd_alloc_n (sd_blocks d3 (nb ++ d_blocks d3)) (d_alloc_n d4)),
    forall (AN4 : d_alloc_n d3 <= d_alloc_n d4 <= d_alloc_n d3 + ZiStmtDU.ZI_TICKS),
    forall (NBI : ∀ b : N, In b (map fst nb) → d_alloc_n d3 <= Z.of_N b < d_alloc_n d4),
    forall (NBND : List.NoDup (map fst nb)),
    forall (LNB : LibRepP.lbl_rel nb NL),
    forall (HP5 : RHEAP st4 ((ac_lb F ++ LA3) ++ NL ++ LBL3) m5),
    forall (SO5 : ps_so st4 = ps_so st),
    forall (AEF5 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m5 d4),
    forall (MI5 : mem_inv psegs m5),
    forall (ST5 : stk psegs m5 (ac_lo F) (ac_sp F)),
    forall (ERR5 : rw_cells psegs m5 RERRNO [C4 errv4]),
    forall (AUX5 : rauxv_ok m5 (ac_ab F)),
    forall (PR45 : rpres ((ac_lb F ++ LA3) ++ LBL3) (ac_sp F) (zib_libDP_r2.zbiX (ac_sp F + 264)) m4 m5),
    forall (RCR : - 2 ^ 31 <= Z_OK < 2 ^ 31),
    forall (PERM4 : Permutation (map fst nb) (inf_blks ist)),
    forall (WS4 : 0 < is_wsize ist <= zib_libDP_r2.WIN_U),
    forall (WN4 : is_wnext ist = 0),
    forall (SN4 : is_sane ist = 1),
    forall (S : Z),
    forall (j1 j2 : list byte),
    forall (GR4 : ZRepU.grant_at (LibRepP.bmap (nb ++ d_blocks d3) (NL ++ LBL3)) (is_self_blk ist) S zib_libDP_r2.ISTATE_SIZE),
    forall (ZS5 : rw_cells psegs m5 (ac_sp F + 264) (zib_libDP_r2.zstrm_back_cells j1 S j2)),
    forall (BR5 : zib_libDP_r2.brep_infU m5 (LibRepP.bmap (nb ++ d_blocks d3) (NL ++ LBL3)) S (A4 + 16) ist),
    forall (V4 : VATU m4 (ac_sp F + 504) c3),
    forall (NZ5 : ∀ a : Z, ac_lo F <= a < 2 ^ 64 → ¬ ac_sp F + 264 <= a < ac_sp F + 376 → ¬ zib_libDP_r2.zbiX (ac_sp F + 264) a),
    forall (V5 : VATU m5 (ac_sp F + 504) c3),
    forall (SPC5 : rw_cells psegs m5 AddrU.d_sc_in [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]),
    forall (CJ5 : rw_cells psegs m5 (ac_sp F + 1152) [CB 48 cj]),
    forall (PR35 : ∀ XL : Z → Prop, rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F) (ibX F XL) m3 m5),
    forall (PU35 : presP F (W24 F) m3 m5),
    forall (BAND5 : PCONSTS_any F m5),
    forall (HW5 : rw_cells psegs m5 (ac_sp F + 224) [C8 (Z_to_bv 64 P_FNV_BASIS)]),
    forall (MF03 : mf (0 + 0) d d3),
    forall (FE03 : d_fe d3 = d_fe d),
    forall (PC03 : d_pc d <= d_pc d3 <= d_fe d),
    forall (OB03 : d_out_bytes d <= d_out_bytes d3 <= d_out_bytes d + 239 * (0 + 0)),
    forall (AB3 : arena_blocks_of d3 LA3),
    implM psegs ((t7 <- tget;; tput (zt_set_win t7 (InfBack.ibr_win (if kf then InfBack.inflateBack_m ib_in ib_out ist (zt_win t7) false inb (true, inb) {| ibo_calls := 0; ibo_total := 0; ibo_stopped := 0; ibo_h := fnv_basis |} (zlength inb) else InfBack.inflateBack_m ib_in ib_out ist (zt_win t7) true [] (false, inb) {| ibo_calls := 0; ibo_total := 0; ibo_stopped := 0; ibo_h := fnv_basis |} (zlength inb))));;; ' (_, rce) <- zliftD raw_malloc raw_free req_fa G0 (λ hk : zhooks zghost, InfBack.inflateBackEnd_m hk (InfBack.ibr_s (if kf then InfBack.inflateBack_m ib_in ib_out ist (zt_win t7) false inb (true, inb) {| ibo_calls := 0; ibo_total := 0; ibo_stopped := 0; ibo_h := fnv_basis |} (zlength inb) else InfBack.inflateBack_m ib_in ib_out ist (zt_win t7) true [] (false, inb) {| ibo_calls := 0; ibo_total := 0; ibo_stopped := 0; ibo_h := fnv_basis |} (zlength inb))) z1);; znote ps_so set_so_ps (s "inf_back wb=" ++ sdecZ wb ++ s " in=" ++ udecZ (zlength inb) ++ s " pre=" ++ sdecZ (if kf then 1 else 0) ++ s " rc=" ++ sdecZ (InfBack.ibr_rc (if kf then InfBack.inflateBack_m ib_in ib_out ist (zt_win t7) false inb (true, inb) {| ibo_calls := 0; ibo_total := 0; ibo_stopped := 0; ibo_h := fnv_basis |} (zlength inb) else InfBack.inflateBack_m ib_in ib_out ist (zt_win t7) true [] (false, inb) {| ibo_calls := 0; ibo_total := 0; ibo_stopped := 0; ibo_h := fnv_basis |} (zlength inb))) ++ s " end=" ++ sdecZ rce ++ nl);;; znote ps_so set_so_ps (s "  outn=" ++ udecZ (ibo_total (InfBack.ibr_outs (if kf then InfBack.inflateBack_m ib_in ib_out ist (zt_win t7) false inb (true, inb) {| ibo_calls := 0; ibo_total := 0; ibo_stopped := 0; ibo_h := fnv_basis |} (zlength inb) else InfBack.inflateBack_m ib_in ib_out ist (zt_win t7) true [] (false, inb) {| ibo_calls := 0; ibo_total := 0; ibo_stopped := 0; ibo_h := fnv_basis |} (zlength inb)))) ++ s " calls=" ++ udecZ (ibo_calls (InfBack.ibr_outs (if kf then InfBack.inflateBack_m ib_in ib_out ist (zt_win t7) false inb (true, inb) {| ibo_calls := 0; ibo_total := 0; ibo_stopped := 0; ibo_h := fnv_basis |} (zlength inb) else InfBack.inflateBack_m ib_in ib_out ist (zt_win t7) true [] (false, inb) {| ibo_calls := 0; ibo_total := 0; ibo_stopped := 0; ibo_h := fnv_basis |} (zlength inb)))) ++ s " stopped=" ++ sdecZ (ibo_stopped (InfBack.ibr_outs (if kf then InfBack.inflateBack_m ib_in ib_out ist (zt_win t7) false inb (true, inb) {| ibo_calls := 0; ibo_total := 0; ibo_stopped := 0; ibo_h := fnv_basis |} (zlength inb) else InfBack.inflateBack_m ib_in ib_out ist (zt_win t7) true [] (false, inb) {| ibo_calls := 0; ibo_total := 0; ibo_stopped := 0; ibo_h := fnv_basis |} (zlength inb)))) ++ s " h=" ++ hex16 (ibo_h (InfBack.ibr_outs (if kf then InfBack.inflateBack_m ib_in ib_out ist (zt_win t7) false inb (true, inb) {| ibo_calls := 0; ibo_total := 0; ibo_stopped := 0; ibo_h := fnv_basis |} (zlength inb) else InfBack.inflateBack_m ib_in ib_out ist (zt_win t7) true [] (false, inb) {| ibo_calls := 0; ibo_total := 0; ibo_stopped := 0; ibo_h := fnv_basis |} (zlength inb)))) ++ nl);;; ret (if InfBack.ibr_rc (if kf then InfBack.inflateBack_m ib_in ib_out ist (zt_win t7) false inb (true, inb) {| ibo_calls := 0; ibo_total := 0; ibo_stopped := 0; ibo_h := fnv_basis |} (zlength inb) else InfBack.inflateBack_m ib_in ib_out ist (zt_win t7) true [] (false, inb) {| ibo_calls := 0; ibo_total := 0; ibo_stopped := 0; ibo_h := fnv_basis |} (zlength inb)) =? Z_STREAM_END then DSL_OK else DSL_LIBERR)) d4) st4 (λ (r : Z * DS) (st' : PState) (ms' : machine_state), implM psegs (accountD 24 r.1 r.2) st' (arm_postP librep hp F 24 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms') (MS (mkR (Z_to_bv 64 U_IB_RET_INIT) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0' t1' t2' (Z_to_bv 64 (flag_val c1 P)) (Z_to_bv 64 wb) (Z_to_bv 64 Z_OK) a1' a2' a3' a4' a5' a6' a7' s2 (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 8) (Z_to_bv 64 24) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 2) (Z_to_bv 64 1) t3' t4' t5' t6') FR4 (Z_to_bv 64 U_IB_RET_INIT) fc4 None m5 (seg_rom psegs)).
  Proof.
    intros F d st ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 FR fc m AOK c MI scr SB0 sc2 SB1 sc3 SB2 hl SB3 loc SB4 DI ROOM NOK NLE NSK NB0 FRM LA LBL errv V REL WF BAND CH SCR HP LR ALLOCINJ SO P PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX A16 CE ALO AAB AB47 INB AL AH RM1 RM2 RM3 Q1 Q2 Q3 Q4 Q5 WFC PRE PTOP E1 E2 E3 E4 E5 Erest NBC zj h2 ZJm H2m cj l1 CJm L1m b d1 EU1 UB1 c1 REL1 WF1 K1 PS1 DI1 MF1 BR K1P PC1 kf d2 EFL KFV c2 REL2 WF2 K2 MF2 DI2 K02 E2P E2C E2F E2H E2T E2A E2B E2S E2N E2OB E2OW E2DG E2TE MF02 NBC1 FV1 FC1 BR1 ZIO ZOO ZDO ZWO LA0 p1 p2 p3 p4 A1 A2 A3 A4 jj1 jj2 jj3 ELA SPC J1 J2 J3 wb EWB WBR IN1 IN4 B11 B12 B13 B14 B15 B41 B42 B43 B44 B45 PB PLOc FOK FVR m1 z11 z12 z13 V1 PB1 MI1 MU1 WM1 ST1 x1' y11 y12 y13 m2 MU2 WM2 MI2 V2 PB2 ST2 MU02 WM02 SPC2 PR02 BAND2 EHV2 EAR2 PWS2 MC2 ZJ2 CJ2 SP21 SP24 inb d3 q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 m3 c3 MC3 EH3 EA3 K23 MF23 DI3 INL INB3 BYT3 MU23 WM23 PR23 E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE INR LA3 LBL3 errv3 V3 REL3 WF3 BAND3 CH3 SCR3 HP3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 MEMI3 ST3 AUX3 SPC3 ZJ3 CJ3 PR03 FAR3 SCH3 AN3 CF3 IDS3 m4 w5 w6 w7 w15 w16 w17 w28 w29 w30 w31 MI4 MU34 WM34 ZF4 FA4 SPC4 HP4 AUX4 ERR4 AEF4 ST4 LBR3 ist z1 d4 st4 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR4 fc4 m5 errv4 nb NL FRM4 ED4 AN4 NBI NBND LNB HP5 SO5 AEF5 MI5 ST5 ERR5 AUX5 PR45 RCR PERM4 WS4 WN4 SN4 S j1 j2 GR4 ZS5 BR5 V4 NZ5 V5 SPC5 CJ5 PR35 PU35 BAND5 HW5 MF03 FE03 PC03 OB03 AB3.
    eapply (implMD_run_bind tget (fun d0 => (d_t d0, d0))); [intros st0; reflexivity|]. cbn [fst snd].
    (* ---- the grant: nb = [(i0, (p0, n0))], NL = [blk0] ---- *)
    pose proof BR5 as (_ & WB5 & _).
    rewrite (zib_libDP_r2.inf_blks_back ist WB5) in PERM4. apply Permutation_sym, Permutation_length_1_inv in PERM4.
    destruct nb as [|[i0 [p0 n0]] [|nb2 nb]]; cbn [map] in PERM4; try discriminate PERM4.
    injection PERM4 as EI0.
    destruct NL as [|blk0 [|bl2 NL]]; cbn [LibRepP.lbl_rel] in LNB; [contradiction| | destruct LNB as (_ & _ & [])].
    destruct LNB as (EP0 & EN0 & _).
    cbn [app map] in ED4, HP5, NBI, NBND, GR4, BR5.
    remember (d_alloc_n d4) as n4 eqn:EN4. subst d4.
    assert (I0F : d_alloc_n d3 <= Z.of_N i0 < n4) by (apply NBI; left; reflexivity).
    set (d4 := sd_alloc_n (sd_blocks d3 ((i0, (p0, n0)) :: d_blocks d3)) n4) in *.
    set (L5 := LibRepP.bmap ((i0, (p0, n0)) :: d_blocks d3) (blk0 :: LBL3)) in *.
    assert (L5I : L5 (is_self_blk ist) = Some blk0) by (subst L5; cbn [LibRepP.bmap]; rewrite <- EI0, N.eqb_refl; reflexivity).
    pose proof GR4 as (blk0' & GB0 & ES0 & SZ0). rewrite L5I in GB0. injection GB0 as <-.
    set (LB5 := (ac_lb F ++ LA3) ++ blk0 :: LBL3) in *.
    assert (IN0 : In blk0 LB5) by (subst LB5; apply in_or_app; right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 IN0) as (R01 & R02 & R03 & R04 & R05).
    assert (L3SUB : forall b, In b (ac_lb F ++ LA3 ++ LBL3) -> In b LB5).
    { intros b0 Hb0. subst LB5. rewrite app_assoc in Hb0. apply in_app_or in Hb0.
      destruct Hb0 as [Hb0|Hb0]; apply in_or_app; [left; exact Hb0| right; right; exact Hb0]. }
    assert (AP0 : forall b, In b (ac_lb F ++ LA3 ++ LBL3) -> blk_addr b + blk_size b <= blk_addr blk0 \/ blk_addr blk0 + blk_size blk0 <= blk_addr b).
    { intros b0 Hb0. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP5) as ND5.
      apply (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP5 (L3SUB b0 Hb0) IN0).
      intros E. subst LB5. rewrite map_app in ND5. cbn [map] in ND5. apply NoDup_remove_2 in ND5.
      apply ND5. rewrite <- E, <- map_app. apply in_map. rewrite <- app_assoc. exact Hb0. }
    (* ---- LA3's scratch blocks are LA's: the statics cells name the same payloads ---- *)
    pose proof SCR3 as (_ & _ & _ & _ & LA03 & q1 & q2 & q3 & q4 & B1' & B2' & B3' & B4' & k1 & k2 & k3 & ELA3 & SC3 & _ & _ & _).
    replace (PDSL_STATICS + 8) with AddrU.d_sc_in in SC3 by (unfold PDSL_STATICS; reflexivity).
    assert (INW3 : In (q4, B4', 32784) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; cbn; repeat first [left; reflexivity | right]).
    assert (INI3 : In (q1, B1', 8208) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; cbn; repeat first [left; reflexivity | right]).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 INW3) as (W31 & W32 & W33 & W34 & W35).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 INI3) as (I31 & I32 & I33 & I34 & I35).
    cbn [blk_addr blk_size fst snd] in W31, W32, W33, W34, W35, I31, I32, I33, I34, I35.
    destruct (rw_cells_4C8P _ _ _ _ _ _ SC3) as [SC31 SC34]. destruct (rw_cells_4C8P _ _ _ _ _ _ SPC3) as [SP31 SP34].
    assert (EB1 : B1' + 16 = A1 + 16) by (eapply rw_cells_C8_lit_eq; [exact SC31| exact SP31| clear - I31 I34 B11 B14 AH; lia| clear - I31 I34 B11 B14 AH; lia]).
    assert (EB4 : B4' + 16 = A4 + 16) by (eapply rw_cells_C8_lit_eq; [exact SC34| exact SP34| clear - W31 W34 B41 B44 AH; lia| clear - W31 W34 B41 B44 AH; lia]).
    assert (EB1' : B1' = A1) by (clear - EB1; lia). assert (EB4' : B4' = A4) by (clear - EB4; lia). subst B1' B4'.
    (* ---- the window: its cells at m3 (LR_WIN_GET), carried to m5 ---- *)
    destruct (LR_WIN_GET m3 d3 (pws c3) LA3 LBL3 LA03 q4 A4 (q3, B3', 32784) (q2, B2', 16400) (q1, A1, 8208) LR3 ELA3) as (WIN3 & WINL4 & WINB4).
    change (Z.of_N SC_WIN) with zib_libDP_r2.WIN_U in WIN3.
    set (WCs := [CB (Z.to_nat zib_libDP_r2.WIN_U) (to_bytes (arr_slice (zt_win (d_t d3)) 0 zib_libDP_r2.WIN_U))]) in *.
    assert (WSZ : Z.of_nat (cells_size WCs) = 32768) by (subst WCs; rewrite win_cells_sizeP; reflexivity).
    pose proof (rw_cells_transport psegs _ _ _ _ _ WIN3 MU34 WM34 ltac:(rewrite WSZ; cbn; lia)) as WIN4.
    assert (WIN5 : rw_cells psegs m5 (A4 + 16) WCs).
    { eapply rpres_rw_cells; [exact PR45| exact WIN4| right; right; exists (q4, A4, 32784); split; [rewrite <- app_assoc; exact INW3| rewrite WSZ; cbn; lia]|].
      intros a Ha Xa. rewrite WSZ in Ha. unfold zib_libDP_r2.zbiX, ZiStmtDU.ziiX, ZiStmtDU.ZSTRM_SIZE', HookU.hook_X, PAEF_BLOCK in Xa.
      clear - Ha Xa B41 B42 B43 B44 B45 CE ALO AL AH. lia. }
    pose proof (bytes_at_transport psegs _ _ _ _ _ BYT3 MU34 ltac:(rewrite to_bytes_length; unfold zlength in *; cbn; lia)) as BYT4.
    assert (BYT5 : bytes_at psegs m5 (A1 + 16) (to_bytes inb)).
    { eapply rpres_bytes_at; [exact PR45| exact BYT4| right; right; exists (q1, A1, 8208); rewrite to_bytes_length; unfold zlength in *; cbn [blk_addr blk_size fst snd];
                                                 split; [rewrite <- app_assoc; exact INI3| lia]|].
      intros a Ha Xa. rewrite to_bytes_length in Ha. unfold zlength in *.
      unfold zib_libDP_r2.zbiX, ZiStmtDU.ziiX, ZiStmtDU.ZSTRM_SIZE', HookU.hook_X, PAEF_BLOCK in Xa.
      clear - Ha Xa B11 B12 B13 B14 B15 CE ALO AL AH INR. lia. }
    (* ---- the model's res: one inflateBack_m call for both prefeed cases ---- *)
    set (oc0 := {| ibo_calls := 0; ibo_total := 0; ibo_stopped := 0; ibo_h := fnv_basis |}) in *.
    set (bytes := if kf then inb else []).
    assert (ERES : (if kf then InfBack.inflateBack_m ib_in ib_out ist (zt_win (d_t d4)) false inb (true, inb) oc0 (zlength inb)
                    else InfBack.inflateBack_m ib_in ib_out ist (zt_win (d_t d4)) true [] (false, inb) oc0 (zlength inb))
                   = InfBack.inflateBack_m ib_in ib_out ist (zt_win (d_t d4)) (negb kf) bytes (kf, inb) oc0 (zib_libDP_r2.ib_in_n bytes (kf, inb))).
    { subst bytes. unfold zib_libDP_r2.ib_in_n. destruct kf; cbn [negb fst snd]; f_equal; unfold zlength in *; cbn [length Z.of_nat]; lia. }
    rewrite ERES.
    set (res := InfBack.inflateBack_m ib_in ib_out ist (zt_win (d_t d4)) (negb kf) bytes (kf, inb) oc0 (zib_libDP_r2.ib_in_n bytes (kf, inb))) in *.
    (* zput (zt_set_win t1 (ibr_win res)) *)
    apply implMD_modify_bind. cbv beta.
    set (d5 := sd_t d4 (zt_set_win (d_t d4) (InfBack.ibr_win res))) in *.
    (* ==== + 0x24a8: s6 := s10, the ctx and the z_stream's next_in / avail_in, then inflateBack ==== *)
    assert (LJ1 : length j1 = 56%nat).
    { pose proof ZS5 as [[WFc _] _]. unfold zib_libDP_r2.zstrm_back_cells in WFc. cbn [cells_wf cell_wf] in WFc. destruct WFc as [X _]. exact X. }
    apply implM_prefix'.
    eapply (ub_s4 _ (ac_sp F) wb (zlength inb) (flag_val c1 P) 0 (A1 + 16) (A4 + 16) S _ _ (Z_to_bv 64 P_FNV_BASIS) cj j1 j2 m5 FR4 fc4);
      [ lia | lia | lia | exact FVR | lia | lia | lia | exact LJ1 | exact MI5 | exact SPC5 | exact HW5
      | intros E; exfalso; exact (E eq_refl) | intros _; exact CJ5 | intros _; exact ZS5 | ].
    intros _ m6 MI6 MU56 WM56 CTX6 ZST6 SPC6 HW6.
    rewrite <- KFV in CTX6, ZST6.
    assert (CTX6' : rw_cells psegs m6 (ac_sp F + 1152) (zib_libDP_r2.ibctx_cells (A1 + 16) (kf, inb) oc0 (Z_to_bv 64 0))) by (destruct kf; exact CTX6).
    assert (ZST6' : rw_cells psegs m6 (ac_sp F + 264)
                      (zib_libDP_r2.zstrm_back_in_cells (if kf then A1 + 16 else 0) (zlength bytes) (firstn 44 (skipn 4 (skipn 8 j1))) S j2))
      by (subst bytes; destruct kf; exact ZST6).
    (* ---- the pieces at m6 (the frame's ctx / z_stream moved) ---- *)
    assert (HP6 : RHEAP st4 LB5 m6).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP5| exact MU56| exact WM56|]. constructor; [left; cbn [fst snd]; lia| constructor; [left; cbn [fst snd]; lia| constructor]]. }
    assert (AUX6 : rauxv_ok m6 (ac_ab F)).
    { eapply rauxv_ok_frame; [exact AUX5| exact MU56| exact WM56|]. unfold RAUXV_CELL. constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor]]. }
    assert (ERR6 : rw_cells psegs m6 RERRNO [C4 errv4]) by (eapply rw_cells_transport; [exact ERR5| exact MU56| exact WM56| unfold RERRNO; cbn; lia]).
    assert (ST6 : stk psegs m6 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST5| exact MU56| exact WM56| cbn; lia]).
    assert (BR6 : zib_libDP_r2.brep_infU m6 L5 S (A4 + 16) ist).
    { apply (proj1 (zib_libDP_r2.zib_laws _ zib_libDP_r2) m5 m6 L5 S (A4 + 16) ist BR5).
      intros a (bq & blkq & Hbq & Hlq & Rq). rewrite (zib_libDP_r2.inf_blks_back ist WB5) in Hbq. destruct Hbq as [<-|[]].
      rewrite L5I in Hlq. injection Hlq as <-. apply (munch_ptP _ _ _ _ MU56); [lia| cbn [outside]; split; [lia| split; [lia| exact I]]]. }
    pose proof (rw_cells_transport psegs _ _ _ _ _ WIN5 MU56 WM56 ltac:(rewrite WSZ; cbn; lia)) as WIN6.
    assert (V6 : VAT psegs m6 (ac_sp F + 504) c3).
    { unfold VAT in *. eapply rw_cells_transport; [exact V5| exact MU56| exact WM56| rewrite vcells_size; unfold VSIZE; cbn; lia]. }
    pose proof (bytes_at_transport psegs _ _ _ _ _ BYT5 MU56 ltac:(rewrite to_bytes_length; unfold zlength in *; cbn; lia)) as BYT6.
    (* the input bytes lie apart from everything inflateBack writes *)
    assert (NZB : forall a, A1 + 16 <= a < A1 + 8208 -> ~ zib_libDP_r2.zbX L5 (ac_sp F + 264) (ac_sp F + 1152) (A4 + 16) ist a).
    { intros a Ha. pose proof (scr_last_sep st (ac_lb F) LA3 LBL3 LA03 m3 _ _ _ _ (q4, A4, 32784) HP3 ELA3 ltac:(apply in_or_app; right; left; reflexivity)) as SW.
      pose proof (AP0 _ INI3) as SI. cbn [blk_addr blk_size fst snd] in SW, SI. unfold zlength in *.
      intros [Xa|[Xa|[Xa|(bq & blkq & Hbq & Hlq & Rq)]]].
      - unfold LibRepP.fp_strm in Xa. change (Z.of_N SIZEOF_z_stream) with 112 in Xa. clear - Ha Xa B11 B12 B13 B14 B15 CE ALO AL AH. lia.
      - unfold zib_libDP_r2.IBC_SIZE in Xa. clear - Ha Xa B11 B12 B13 B14 B15 CE ALO AL AH. lia.
      - replace zib_libDP_r2.WIN_U with 32768 in Xa by reflexivity. clear - Ha Xa SW. lia.
      - rewrite (zib_libDP_r2.inf_blks_back ist WB5) in Hbq. destruct Hbq as [<-|[]]. rewrite L5I in Hlq. injection Hlq as <-. clear - Ha Rq SI. lia. }
    assert (NZIN : forall a, A1 + 16 <= a < A1 + 16 + zlength inb -> ~ zib_libDP_r2.zbX L5 (ac_sp F + 264) (ac_sp F + 1152) (A4 + 16) ist a)
      by (intros a Ha; apply NZB; unfold zlength in *; clear - Ha INR; lia).
    assert (UR6 : ArmStmtP.prelro_cells0 m6).
    { intros a Ha. pose proof Ha as Ha'. unfold PRELRO_LO, PRELRO_HI in Ha'.
      replace (wz a) with (wa a) by reflexivity.
      rewrite (munch_ptP _ _ _ _ MU56) by first [clear - Ha' CE ALO AL AH A16 AAB AB47; lia| cbn [outside]; split; [clear - Ha' CE ALO AL AH A16 AAB AB47; lia| split; [clear - Ha' CE ALO AL AH A16 AAB AB47; lia| exact I]]].
      destruct (PR45 a ltac:(clear - Ha'; lia)) as [E _];
        [ right; left; split; [clear - Ha'; lia|]; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; clear - Ha'; lia
        | intros Xa; unfold zib_libDP_r2.zbiX, ZiStmtDU.ziiX, ZiStmtDU.ZSTRM_SIZE', HookU.hook_X, PAEF_BLOCK in Xa; clear - Ha' Xa CE ALO AL AH; lia |].
      rewrite E. rewrite (munch_ptP _ _ _ _ MU34) by first [clear - Ha' CE ALO AL AH A16 AAB AB47; lia| cbn [outside]; split; [clear - Ha' CE ALO AL AH A16 AAB AB47; lia| exact I]].
      replace (wa a) with (wz a) by reflexivity. exact (UR3 a Ha). }
    (* ==== inflateBack(strm, ib_in, &ctx, ib_out, &ctx) ==== *)
    eapply evt_cut.
    { eapply (zib_libDP_r2.zib_back _ zib_libDP_r2) with (LB := LB5) (L := L5) (lo := ac_lo F) (ab := ac_ab F) (errv := errv4) (S := S) (w := A4 + 16)
        (inp := A1 + 16) (nin := if kf then A1 + 16 else 0) (j1 := firstn 44 (skipn 4 (skipn 8 j1))) (j2 := j2) (pad := Z_to_bv 64 0)
        (ist := ist) (win := zt_win (d_t d4)) (in_null := negb kf) (bytes := bytes) (ic := (kf, inb)) (oc := oc0).
      (* one sentence per premise (RULING      no sentence over 2 s) *)
      - exact BR6.
      - exact GR4.
      - intros bq blkq Hbq Hlq; rewrite (zib_libDP_r2.inf_blks_back ist WB5) in Hbq; destruct Hbq as [<-|[]]; rewrite L5I in Hlq; injection Hlq as <-; exact IN0.
      - exact HP6.
      - exact ERR6.
      - exact AUX6.
      - exact MI6.
      - rewrite unsigned_lit by lia; exact ST6.
      - exact CE.
      - rewrite unsigned_lit by lia; unfold ZiStmtDU.ZI_STACK_U; lia.
      - rewrite unsigned_lit by lia; lia.
      - exact AB47.
      - rewrite unsigned_lit by lia; clear -A16; Z.div_mod_to_equations; lia.
      - reflexivity.
      - unfold U_IB_RET_BACK; rewrite unsigned_lit by lia; reflexivity.
      - exact FRM4.
      - lia.
      - clear -A16; Z.div_mod_to_equations; lia.
      - unfold ZiStmtDU.ZSTRM_SIZE'; lia.
      - rewrite unsigned_lit by lia; lia.
      - unfold ZiStmtDU.ZSTRM_SIZE'; lia.
      - exact ZST6'.
      - subst bytes; destruct kf; cbn [negb]; split; intros HH; first [discriminate HH| lia| reflexivity].
      - intros HH; subst bytes; destruct kf; [discriminate HH| reflexivity].
      - intros HH; destruct kf; [reflexivity| discriminate HH].
      - intros HH; subst bytes; destruct kf; [| discriminate HH]; split; [exact BYT6| unfold zlength in *; lia].
      - subst bytes; destruct kf; unfold zlength in *; cbn [length Z.of_nat]; lia.
      - subst bytes; destruct kf; [exact INB3| constructor].
      - unfold zib_libDP_r2.ib_in_n; subst bytes; destruct kf; cbn [fst snd]; unfold zlength in *; cbn [length Z.of_nat]; lia.
      - cbn [snd]; unfold zlength in *; lia.
      - exact WIN6.
      - lia.
      - replace zib_libDP_r2.WIN_U with 32768 by reflexivity; lia.
      - exists (q4, A4, 32784); split; [apply L3SUB; exact INW3| cbn [blk_addr blk_size fst snd]; replace zib_libDP_r2.WIN_U with 32768 by reflexivity; lia].
      - exact WS4.
      - exact WINL4.
      - exact WINB4.
      - exact WN4.
      - exact SN4.
      - exact CTX6'.
      - lia.
      - clear -A16; Z.div_mod_to_equations; lia.
      - unfold zib_libDP_r2.IBC_SIZE; lia.
      - rewrite unsigned_lit by lia; lia.
      - unfold zib_libDP_r2.IBC_SIZE; lia.
      - unfold zib_libDP_r2.ibctx_ok; cbn [fst snd]; split; [unfold zlength in *; lia|]; split; [exact INB3|]; subst oc0; cbn; unfold IB_OUT_MAX, fnv_basis; lia.
      - cbn [snd]; exact BYT6.
      - lia.
      - cbn [snd]; unfold zlength in *; lia.
      - right; cbn [snd]; unfold zlength in *; clear - I31 I34 CE INR; lia.
      - cbn [snd]; unfold zlength in *; clear - I31 I34 AH INR; lia.
      - intros HH; subst bytes; destruct kf; [| discriminate HH]; split; [right|]; unfold zlength in *; clear - I31 I34 CE AH INR; lia.
      - subst oc0; cbn; lia.
      - unfold ZiStmtDU.ZSTRM_SIZE', zib_libDP_r2.IBC_SIZE; lia.
      - replace zib_libDP_r2.WIN_U with 32768 by reflexivity; unfold ZiStmtDU.ZSTRM_SIZE'; lia.
      - replace zib_libDP_r2.WIN_U with 32768 by reflexivity; unfold zib_libDP_r2.IBC_SIZE; lia.
      - intros a (bq & blkq & Hbq & Hlq & Rq); rewrite (zib_libDP_r2.inf_blks_back ist WB5) in Hbq; destruct Hbq as [<-|[]]; rewrite L5I in Hlq;
          injection Hlq as <-; pose proof (AP0 _ INW3) as APW; cbn [blk_addr blk_size fst snd] in APW; unfold LibRepP.fp_strm;
          change (Z.of_N SIZEOF_z_stream) with 112; replace zib_libDP_r2.WIN_U with 32768 by reflexivity; unfold zib_libDP_r2.IBC_SIZE;
          clear - Rq APW R01 R02 R03 R04 R05 CE ALO AL AH; lia.
      - cbn [snd]; exact NZIN.
      - intros HH; subst bytes; destruct kf; [| discriminate HH]; exact NZIN.
      - intros _; apply NZB; lia.
      - intros HH _; destruct kf; [apply NZB; lia| discriminate HH].
      - exact UR6. }
    cbv beta. intros ms7 PO7.
    change (InfBack.inflateBack_m ib_in ib_out ist (zt_win (d_t d4)) (negb kf) bytes (kf, inb) oc0 (zib_libDP_r2.ib_in_n bytes (kf, inb))) with res in PO7.
    destruct PO7 as (u0 & u1 & u2 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u3 & u4 & u5 & u6 & fc7 & m7 & errv7 & j1' & j2' & -> & FRM7 & RCR7
                     & HP7 & ERR7 & AUX7 & MI7 & ST7 & PR67 & ZS7 & WIN7 & CTX7 & OUT7 & WL7 & WG7).
    rewrite unsigned_lit in ST7, PR67 by lia.
    rewrite (ret_pc_even U_IB_RET_BACK) by (unfold U_IB_RET_BACK; first [reflexivity | cbn; lia]).
    (* ==== + 0x2bcc: inflateBackEnd(strm) ==== *)
    eapply (ub_s5 _ (ac_sp F) m7 FR4 fc7); [lia| lia|].
    apply evt_done.
    (* ---- what inflateBack wrote misses the image and the frame outside the ctx / z_stream ---- *)
    assert (NZIMG : forall a, AddrU.img_lo <= a < AddrU.img_hi -> ~ zib_libDP_r2.zbX L5 (ac_sp F + 264) (ac_sp F + 1152) (A4 + 16) ist a).
    { intros a Ha [Xa|[Xa|[Xa|(bq & blkq & Hbq & Hlq & Rq)]]].
      - unfold LibRepP.fp_strm in Xa. change (Z.of_N SIZEOF_z_stream) with 112 in Xa. clear - Ha Xa B11 B12 B13 B14 B15 CE ALO AL AH. lia.
      - unfold zib_libDP_r2.IBC_SIZE in Xa. clear - Ha Xa B11 B12 B13 B14 B15 CE ALO AL AH. lia.
      - replace zib_libDP_r2.WIN_U with 32768 in Xa by reflexivity. clear - Ha Xa B41 B42 B43 B44 B45 CE ALO AL AH. lia.
      - rewrite (zib_libDP_r2.inf_blks_back ist WB5) in Hbq. destruct Hbq as [<-|[]]. rewrite L5I in Hlq. injection Hlq as <-. clear - Ha Rq R01 R02 R03 R04 R05 CE ALO AL AH. lia. }
    assert (NZSTK : forall a, ac_lo F <= a -> ~ (ac_sp F + 264 <= a < ac_sp F + 376) -> ~ (ac_sp F + 1152 <= a < ac_sp F + 1200) ->
                     ~ zib_libDP_r2.zbX L5 (ac_sp F + 264) (ac_sp F + 1152) (A4 + 16) ist a).
    { intros a Ha NS1 NS2 [Xa|[Xa|[Xa|(bq & blkq & Hbq & Hlq & Rq)]]].
      - unfold LibRepP.fp_strm in Xa. change (Z.of_N SIZEOF_z_stream) with 112 in Xa. lia.
      - unfold zib_libDP_r2.IBC_SIZE in Xa. lia.
      - replace zib_libDP_r2.WIN_U with 32768 in Xa by reflexivity. lia.
      - rewrite (zib_libDP_r2.inf_blks_back ist WB5) in Hbq. destruct Hbq as [<-|[]]. rewrite L5I in Hlq. injection Hlq as <-. lia. }
    assert (AEF7 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m7 d5).
    { destruct AEF5 as (AR & NC & EL & (rest & RL & EXT)). unfold allocinj_cells.
      assert (T : forall A cs, rw_cells psegs m5 A cs -> AddrU.seg2_lo <= A -> A + Z.of_nat (cells_size cs) <= AddrU.img_hi ->
                    (A + Z.of_nat (cells_size cs) <= RLIBC \/ RCTX + 928 <= A) -> (A + Z.of_nat (cells_size cs) <= RERRNO \/ RERRNO + 4 <= A) ->
                    (A + Z.of_nat (cells_size cs) <= RSSP_GUARD \/ RSSP_GUARD + 8 <= A) -> (A + Z.of_nat (cells_size cs) <= RGOT_SSP \/ RGOT_SSP + 8 <= A) ->
                    rw_cells psegs m7 A cs).
      { intros A cs RW H1 H2 H3 H4 H5 H6. pose proof (rw_cells_transport psegs _ _ _ _ _ RW MU56 WM56 ltac:(cbn; clear - H1 H2 H3 H4 H5 H6 CE ALO AL AH A16 AAB AB47; lia)) as RW6.
        eapply rpres_rw_cells; [exact PR67| exact RW6| right; left; repeat split; clear - H1 H2 H3 H4 H5 H6 CE ALO AL AH A16 AAB AB47; lia|].
        intros a Ha. apply NZIMG. clear - Ha H1 H2; lia. }
      split; [apply T; [exact AR| ..]; unfold PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia|].
      split; [apply T; [exact NC| ..]; unfold PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia|].
      split; [apply T; [exact EL| ..]; unfold PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia|].
      exists rest. split; [exact RL|]. apply T; [exact EXT| ..].
      all: cbn [cells_size csize]; rewrite ?Nat.add_0_r; change (Z.of_nat 4096) with 4096; clear - A16.
      all: unfold PAEF_EXT, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia. }
    assert (ESB : is_self_blk (InfBack.ibr_s res) = is_self_blk ist) by reflexivity.
    assert (LBR0 : lb_remove (blk_id blk0) (blk0 :: LBL3) = LBL3).
    { rewrite lb_remove_hitS. apply lb_remove_notinS. intros Hin.
      pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP5) as ND5. subst LB5. rewrite map_app in ND5. cbn [map] in ND5.
      apply NoDup_remove_2 in ND5. apply ND5. apply in_or_app. right. exact Hin. }
    (* ==== e <- zliftD (inflateBackEnd) ==== *)
    eapply implMD_bind.
    { (*      (r49d, 2.160 s u at load 148): the 23 premises, in order, one sentence each (every argument is explicit) *)
      eapply (zib_libDP_r2.zib_end _ zib_libDP_r2) with (LB := ac_lb F ++ LA3) (LBL := blk0 :: LBL3) (lo := ac_lo F) (ab := ac_ab F) (errv := errv7)
        (S := S) (j1 := j1') (j2 := j2') (blk := blk0).
      1: exact HP7.
      1: change (LibRepP.lbl_rel ((i0, (p0, n0)) :: d_blocks d3) (blk0 :: LBL3)); cbn [LibRepP.lbl_rel]; split; [exact EP0| split; [exact EN0| exact LBR3]].
      1: exact AEF7.
      1: exact ERR7.
      1: exact AUX7.
      1: exact MI7.
      1: rewrite unsigned_lit by lia; exact ST7.
      1: exact CE.
      1: rewrite unsigned_lit by lia; unfold ZiStmtDU.ZI_STACK_U; lia.
      1: rewrite unsigned_lit by lia; lia.
      1: exact AB47.
      1: rewrite unsigned_lit by lia; clear -A16; Z.div_mod_to_equations; lia.
      1: reflexivity.
      1: unfold U_IB_RET_END; rewrite unsigned_lit by lia; reflexivity.
      1: exact FRM7.
      1: rewrite ESB; exact L5I.
      1: exact ES0.
      1: exact ZS7.
      1: clear -A16; Z.div_mod_to_equations; lia.
      1: lia.
      1: unfold ZiStmtDU.ZSTRM_SIZE'; lia.
      1: rewrite unsigned_lit by lia; lia.
      1: unfold ZiStmtDU.ZSTRM_SIZE'; lia. }
    cbv beta. intros [z8 rce] d8 st8 ms8 PO8. cbv beta iota in PO8. cbv beta iota.
    destruct PO8 as (v0 & v1 & v2 & v11 & v12 & v13 & v14 & v15 & v16 & v17 & v3 & v4 & v5 & v6 & fc8 & m8 & -> & FRM8 & RCE & ED8 & LBR8
                     & HP8 & SO8 & AEF8 & MI8 & ST8 & ERR8 & AUX8 & ZS8 & PR78).
    rewrite ESB in ED8, LBR8. change (d_blocks d5) with ((i0, (p0, n0)) :: d_blocks d3) in ED8, LBR8.
    cbn [blk_remove] in ED8, LBR8. rewrite <- EI0, N.eqb_refl in ED8, LBR8. subst d8 rce.
    rewrite LBR0 in HP8, PR78. rewrite unsigned_lit in ST8, PR78 by lia.
    set (d8 := sd_blocks d5 (d_blocks d3)) in *.
    rewrite (ret_pc_even U_IB_RET_END) by (unfold U_IB_RET_END; first [reflexivity | cbn; lia]).
    (* ---- the ctx, V and the window at m8 ---- *)
    assert (NS78 : forall a, a < ac_sp F + 264 \/ ac_sp F + 376 <= a -> ~ LibRepP.fp_strm (ac_sp F + 264) a).
    { intros a Ha Xa. unfold LibRepP.fp_strm in Xa. change (Z.of_N SIZEOF_z_stream) with 112 in Xa. lia. }
    pose proof (rpres_rw_cells _ _ _ _ _ _ _ PR78 CTX7 ltac:(left; lia) ltac:(intros a Ha; apply NS78; unfold zib_libDP_r2.ibctx_cells in Ha; cbn in Ha; lia)) as CTX8.
    assert (V8 : VAT psegs m8 (ac_sp F + 504) c3).
    { unfold VAT in *. eapply rpres_rw_cells; [exact PR78| | left; lia| intros a Ha; apply NS78; rewrite vcells_size in Ha; unfold VSIZE in Ha; lia].
      eapply rpres_rw_cells; [exact PR67| exact V6| left; lia| intros a Ha; apply NZSTK; rewrite vcells_size in Ha; unfold VSIZE in Ha; lia]. }
    assert (WIN8 : rw_cells psegs m8 (A4 + 16) [CB (Z.to_nat zib_libDP_r2.WIN_U) (to_bytes (arr_slice (InfBack.ibr_win res) 0 zib_libDP_r2.WIN_U))]).
    { eapply rpres_rw_cells; [exact PR78| exact WIN7| right; right; exists (q4, A4, 32784); split; [rewrite <- app_assoc; exact INW3|]|].
      - rewrite win_cells_sizeP. replace zib_libDP_r2.WIN_U with 32768 by reflexivity. cbn [blk_addr blk_size fst snd]. lia.
      - intros a Ha Xa. rewrite win_cells_sizeP in Ha. replace zib_libDP_r2.WIN_U with 32768 in Ha by reflexivity.
        unfold LibRepP.fp_strm in Xa. change (Z.of_N SIZEOF_z_stream) with 112 in Xa. lia. }
    (* ---- the segment m3 -> m8 over the arm's footprint: the frame's two bands, hook_X, sc_win's payload ---- *)
    set (XW := fun a => A4 + 16 <= a < A4 + 16 + 32768).
    assert (XDOMW : libdom LA3 LBL3 XW).
    { intros a Xa. right. exists (q4, A4, 32784). split; [rewrite ELA3; apply lib_arena_winP| subst XW; cbn [blk_addr blk_size fst snd]; cbv beta in Xa; lia]. }
    assert (PR56 : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F) (ibX F XW) m5 m6).
    { apply (rpres_weaken LB5 (ac_lb F ++ LA3 ++ LBL3) (ac_sp F) (ac_sp F) (ibX F XW) _ m5 m6); [| lia| exact L3SUB| intros a Xa; exact Xa].
      eapply (rpres_of_munch st4 LB5 (ac_sp F) (ac_lo F) _ _ m5 m6); [exact HP5| exact MU56| exact WM56| | exact CE| lia].
      constructor; [left; intros a Ha; right; left; cbn [fst snd] in Ha; lia| constructor; [left; intros a Ha; right; right; cbn [fst snd] in Ha; lia| constructor]]. }
    assert (PR67d : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F) (ibX F XW) m6 m7).
    { apply (rpres_dropP _ _ _ (fun a => blk_addr blk0 <= a < blk_addr blk0 + blk_size blk0)).
      - eapply rpres_weaken; [exact PR67| lia| exact L3SUB|].
        intros a [Xa|[Xa|[Xa|(bq & blkq & Hbq & Hlq & Rq)]]].
        + left. right. left. unfold LibRepP.fp_strm in Xa. change (Z.of_N SIZEOF_z_stream) with 112 in Xa. lia.
        + left. right. right. unfold zib_libDP_r2.IBC_SIZE in Xa. lia.
        + left. left. left. right. subst XW. cbv beta. replace zib_libDP_r2.WIN_U with 32768 in Xa by reflexivity. lia.
        + right. rewrite (zib_libDP_r2.inf_blks_back ist WB5) in Hbq. destruct Hbq as [<-|[]]. rewrite L5I in Hlq. injection Hlq as <-. exact Rq.
      - intros a Da HC. exfalso. destruct HC as [HC|[[HC _]|(b0 & Hb0 & Hr0)]];
          [clear - HC Da R01 R02 R03 R04 R05 CE ALO AL AH; lia
          | clear - HC Da R01 R02 R03 R04 R05 AL AH; lia
          | pose proof (AP0 b0 Hb0) as APb; clear - Hr0 Da APb; lia]. }
    assert (PR78w : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F) (ibX F XW) m7 m8).
    { eapply rpres_weaken; [exact PR78| lia| intros b0 Hb0; rewrite <- app_assoc; exact Hb0|].
      intros a Xa. right. left. unfold LibRepP.fp_strm in Xa. change (Z.of_N SIZEOF_z_stream) with 112 in Xa. lia. }
    assert (PR38 : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F) (ibX F XW) m3 m8).
    { eapply rpres_trans; [exact (PR35 XW)|]. eapply rpres_trans; [exact PR56|]. eapply rpres_trans; [exact PR67d| exact PR78w]. }
    assert (PU38 : presP F (W24 F) m3 m8) by (eapply (presP_ibX F st LA3 LBL3 XW m3 m8); [exact HP3| exact AOK| exact PR38| exact XDOMW]).
    pose proof (pconsts_W24 F m3 m8 AOK BAND3 PU38) as BAND8.
    (* ---- the representation at m8: the new window (LR_WIN_SET), then the D-state's other changes (LR_VM) ---- *)
    assert (LR8 : librep m8 d8 (pws c3) LA3 LBL3).
    { eapply (LR_VM m8 (sd_t d3 (zt_set_win (d_t d3) (InfBack.ibr_win res))) d8); [| reflexivity| reflexivity| reflexivity| reflexivity].
      eapply (LR_WIN_SET st (ac_lb F) m3 m8 d3 (pws c3) LA3 LBL3 LA03 q4 A4 (q3, B3', 32784) (q2, B2', 16400) (q1, A1, 8208) (InfBack.ibr_win res));
        [ exact LR3 | exact HP3 | exact ELA3 | exact AB3 | | exact WIN8 | exact WL7 | exact WG7 ].
      intros a Ha NW. apply (lib_frame_ibX F st LA3 LBL3 XW m3 m8 HP3 AOK PR38 XDOMW a Ha).
      subst XW. cbv beta. change (Z.of_N SC_WIN) with 32768 in NW. exact NW. }
    assert (DI8 : dinv d8).
    { apply dinv_hookw24P; [exact DI3| eapply ids_ok_mono; [exact IDS3| lia]| unfold ZiStmtDU.ZI_TICKS in AN4; rewrite E3N, E2N in AN4; lia]. }
    assert (MF38 : mf 1 d3 d8) by (apply mf_hookt24P; [lia| lia| unfold ZiStmtDU.ZI_TICKS in AN4; lia]).
    assert (MC8 : MINVC F d8 st8 m8 c3).
    { eapply (minvc_close_ibXW librep hp F d3 d8 st st8 m3 m8 XW c3 c3 LA3 LBL3 LBL3 errv7);
        [ exact V3 | exact REL3 | exact WF3 | exact CH3 | exact SCR3 | exact HP3 | exact PAY3 | exact CFG3 | exact IB13 | exact IB23 | exact IB33
        | exact UP3 | exact UR3 | exact SO3 | exact AOK | exact PR38 | exact XDOMW | exact MI8 | exact ST8 | rewrite SO8; exact SO5
        | rewrite app_assoc; exact HP8 | exact AEF8 | exact ERR8 | exact AUX8 | exact LR8 | exact V8 | exact REL3 | exact (di_wf _ DI8)
        | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | exact BAND8 ]. }
    assert (E8 : d_out_bytes d8 = d_out_bytes d3) by reflexivity.
    assert (OB8 : d_out_bytes d8 + 239 < 2^63) by lia.
    assert (PC8 : d_pc d8 <= d_fe d8) by (change (d_pc d3 <= d_fe d3); lia).
    assert (PR08 : presP F (W24 F) m m8) by (eapply presP_trans; [exact PR03| exact PU38]).
    assert (OB8x : d_out_bytes d8 + 478 < 2^63) by lia.
    exact (U_A24_tail F d d3 d8 st8 m m8 c3 c1 P kf inb wb res A1 j1' j2' scr sc2 sc3 h2 l1
             v0 v1 v2 v3 v4 v5 v6 v11 v12 v13 v14 v15 v16 v17 FR4 fc8
             AOK NOK NLE NSK MC8 DI8 MF03 MF38 PR08 CTX8 ZS8 OUT7 RCR7 FRM8 KFV WBR INR PC8 OB8x SB0 SB1 SB2 H2m L1m).
  Qed.

  Theorem U_A24_core : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 24%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    (* ---- open the invariant ---- *)
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (Q1 & Q2 & Q3 & Q4 & Q5).
    destruct PSCR as ((scr & SB0) & (sc2 & SB1) & (sc3 & SB2) & (hl & SB3) & (loc & SB4)). unfold P_S_OFF, P_LOCALS_OFF in SB3, SB4.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & _ & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    assert (NBC : mv_nbits c = 0).
    { pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
      rewrite ENB. exact NB0. }
    (* ---- the frame's bands at m: the z_stream [264,376) | [376,504) ; the ib_ctx [1152,1200) | [1200,1208) ---- *)
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 264) [] 240 hl [] [112; 128]%nat SB3 ltac:(reflexivity)) as SBs.
    cbn [mk_CB_cells app] in SBs.
    lazymatch type of SBs with rw_cells _ _ _ [CB 112 ?xb; CB 128 ?xc] => set (zj := xb) in SBs; set (h2 := xc) in SBs end.
    pose proof (proj1 (rw_cells_app psegs m _ [CB 112 zj] _) SBs) as [ZJm H2m]. cbn [cells_size csize Nat.add] in H2m. change (Z.of_nat 112) with 112 in H2m.
    replace (ac_sp F + 264 + 112) with (ac_sp F + 376) in H2m by lia.
    clear SBs.
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 1152) [] 56 loc [] [48; 8]%nat SB4 ltac:(reflexivity)) as SLs.
    cbn [mk_CB_cells app] in SLs.
    lazymatch type of SLs with rw_cells _ _ _ [CB 48 ?xa; CB 8 ?xb] => set (cj := xa) in SLs; set (l1 := xb) in SLs end.
    pose proof (proj1 (rw_cells_app psegs m _ [CB 48 cj] _) SLs) as [CJm L1m]. cbn [cells_size csize Nat.add] in L1m. change (Z.of_nat 48) with 48 in L1m.
    replace (ac_sp F + 1152 + 48) with (ac_sp F + 1200) in L1m by lia.
    clear SLs.
    (* ---- the model: op_inf_back's head ---- *)
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 24%N d) with (zstepD 24%N d).
    rewrite Z24. unfold ZArmsGen.op_inf_back.
    unfold arm_regsP. rewrite <- U_IB_ENTRY_arm. unfold wz in *. change (Z.of_N 24) with 24.
    set (P := to_bytes (d_prog d)) in *.
    (* wbc <- dsl_choice 8 *)
    eapply (implMD_run_bind (DslPrimD.dsl_choice 8) (choiceD 8)); [intros st0; apply dsl_choice_run|].
    pose proof (u8_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (UB1 & REL1 & WF1 & K1).
    pose proof (u8D_prstep d) as PS1. pose proof (prstep_dinv _ _ PS1 RM1 DI) as DI1. pose proof (prstep_mf _ _ PS1 RM1) as MF1.
    unfold choiceD. destruct (u8D d) as [b d1] eqn:EU1. cbn [fst snd N.eqb] in UB1, REL1, WF1, K1, DI1, MF1, PS1 |- *.
    fold P in UB1.
    set (c1 := set_pc c (u8_pc c)) in *.
    pose proof (u8_val_range c P) as BR. rewrite <- UB1 in BR.
    pose proof K1 as (K1P & _).
    assert (PC1 : d_pc d1 <= d_fe d1) by exact (mf_pcfe _ _ _ MF1).
    (* prefeed <- dsl_flag *)
    eapply (implMD_run_bind DslPrimD.dsl_flag flagD); [intros st0; apply dsl_flag_run|].
    pose proof (flag_sim hp (ac_pay F) (ac_cfg F) d1 c1 REL1 WF1) as (KFV & REL2 & WF2 & K2). rewrite K1P in KFV, REL2. fold P in KFV, REL2.
    pose proof (flagD_mf d1 PC1) as MF2. pose proof (flagD_dinv d1 DI1) as DI2.
    destruct (flagD d1) as [kf d2] eqn:EFL. cbn [fst snd] in KFV, REL2, WF2, K2, MF2, DI2 |- *.
    assert (K02 : dkeep d d2) by (eapply dkeep_trans; [exact K1| exact K2]).
    pose proof K02 as (E2P & E2C & E2F & E2H & E2T & E2A & E2B & E2S & E2N & E2OB & E2OW & E2DG & E2TE).
    assert (MF02 : mf 0 d d2) by (replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact MF1| exact MF2| lia| lia]).
    set (c2 := flag_vmc c1 P) in *.
    assert (NBC1 : mv_nbits c1 = 0) by (subst c1; destruct c; exact NBC).
    destruct (flag1_zero c1 P NBC1) as (FV1 & FC1).
    pose proof (u8_val_range c1 P) as BR1.
    (* t <- zget ; sc_in and sc_win are granted (scratch_ok) *)
    pose proof SCR as (ZIO & ZOO & ZDO & ZWO & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & jj1 & jj2 & jj3 & ELA & SPC & J1 & J2 & J3).
    eapply (implMD_run_bind tget (fun d0 => (d_t d0, d0))); [intros st0; reflexivity|]. cbn [fst snd].
    rewrite E2T, ZIO, ZWO. cbn [andb negb].
    set (wb := 8 + Z.of_N (Z.to_N b mod 8)) in *.
    assert (EWB : Z.land (u8_val c P) 7 + 8 = wb).
    { subst wb. rewrite N2Z.inj_mod, Z2N.id by lia. rewrite <- UB1. change 7 with (Z.ones 3). rewrite Z.land_ones by lia.
      change (2 ^ 3) with 8. change (Z.of_N 8) with 8. lia. }
    assert (WBR : 8 <= wb <= 15) by (subst wb; rewrite N2Z.inj_mod, Z2N.id by lia; cbn; pose proof (Z.mod_pos_bound b 8 ltac:(lia)); lia).
    (* the scratch blocks' ranges *)
    assert (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; repeat first [left; reflexivity | right]).
    assert (IN4 : In (p4, A4, 32784) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; repeat first [left; reflexivity | right]).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1) as (B11 & B12 & B13 & B14 & B15).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN4) as (B41 & B42 & B43 & B44 & B45).
    cbn [blk_addr blk_size fst snd] in B11, B12, B13, B14, B15, B41, B42, B43, B44, B45.
    replace (PDSL_STATICS + 8) with AddrU.d_sc_in in SPC by (unfold PDSL_STATICS; reflexivity).
    assert (PB : u8ro psegs m (mv_prog c) P) by (rewrite E1; unfold u8ro; subst P; exact PAY).
    assert (PLOc : mv_prog c + mv_prog_len c <= ac_lo F) by (rewrite E1, E2; clear - PTOP CE AL; unfold zlength in *; lia).
    assert (FOK : flag_ok c1).
    { pose proof (vw_bits _ WF) as RB0.
      pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
      unfold flag_ok. subst c1. unfold set_pc. cbn [mv_bits mv_nbits]. lia. }
    assert (FVR : flag_val c1 P = 0 \/ flag_val c1 P = 1) by (rewrite FV1; apply land1_01; pose proof (u8_val_range c1 P); lia).
    (* ==== + 0xb1c: dsl_u8 (proved), then dsl_flag's entry ==== *)
    apply implM_prefix'.
    eapply (ub_s1 _ (ac_sp F) c P m FR fc); [lia| lia| exact V| exact PB| exact MEMI| exact PRE|].
    intros m1 z11 z12 z13 V1 PB1 MI1 MU1 WM1.
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    (* ==== dsl_flag: the site du/dsl_flag_spec_r2 ==== *)
    eapply evt_cut.
    { eapply (dsl_flag_spec_r2 (ac_sp F) (ac_sp F + 504) c1 P (ac_lo F) m1 FR fc);
        [ exact V1 | exact PB1 | exact MI1 | exact (u8_pre_next _ c P PRE) | exact FOK | exact ST1 | lia | lia | exact PLOc ]. }
    cbv beta. intros ms2 PO2. unfold dsl_flag_post in PO2.
    destruct PO2 as (x1' & y11 & y12 & y13 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2).
    rewrite (ret_pc_even U_IB_RET_FLAG) by (unfold U_IB_RET_FLAG; first [reflexivity | cbn; lia]).
    assert (MU02 : munch [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 504 + 576, ac_sp F + 504 + 584); (ac_sp F - 16, ac_sp F)] m m2).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]]; unfold sub_fp; cbn [outside]; clear; intros; tauto. }
    assert (WM02 : wmono psegs m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
    assert (SPC2 : rw_cells psegs m2 AddrU.d_sc_in [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]).
    { eapply rw_cells_transport; [exact SPC| exact MU02| exact WM02| cbn; lia]. }
    (* ==== + 0xb30: the NULL tests, wb, stage_bytes's entry ==== *)
    eapply (ub_s2 _ (ac_sp F) (A1 + 16) (A4 + 16) (u8_val c P) (flag_val c1 P) _ _ m2 FR fc);
      [lia| lia| lia| lia| lia| lia| exact SPC2|].
    apply evt_done.
    (* ---- re-package the invariant at m2 (V's cursor and reservoir words moved, dsl_flag's frame below SPF) ---- *)
    assert (PR02 : presP F (W24 F) m m2).
    { eapply (presP_W24_munch F st LA LBL m m2 _ HP AOK MU02 WM02). repeat constructor; cbn [fst snd]; lia. }
    pose proof (pconsts_W24 F m m2 AOK BAND PR02) as BAND2.
    assert (EHV2 : mv_h c2 = mv_h c /\ mv_arena c2 = mv_arena c /\ pws c2 = pws c) by (subst c2 c1; unfold flag_vmc, pws; vmcbn; repeat split; reflexivity).
    destruct EHV2 as (EHV2 & EAR2 & PWS2).
    assert (MC2 : MINVC F d2 st m2 c2).
    { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d2 st m m2 _ c c2 LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND2| exact MU02| exact WM02| exact MI2| exact ST2| exact V2| exact REL2| exact WF2
                  | exact E2A| exact E2H| exact E2T| exact E2B| exact E2P| exact E2C| exact E2S| exact E2N| exact EAR2| exact EHV2].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    (* the z_stream's and the ctx's junk at m2 *)
    assert (ZJ2 : rw_cells psegs m2 (ac_sp F + 264) [CB 112 zj]) by (eapply rw_cells_transport; [exact ZJm| exact MU02| exact WM02| cbn; lia]).
    assert (CJ2 : rw_cells psegs m2 (ac_sp F + 1152) [CB 48 cj]) by (eapply rw_cells_transport; [exact CJm| exact MU02| exact WM02| cbn; lia]).
    (* ==== inb <- stage SC_IN K_ZBUF (the stage site, sp = SPF) ==== *)
    destruct (rw_cells_4C8P _ _ _ _ _ _ SPC2) as [SP21 SP24].
    eapply implMD_bind.
    { eapply (stage_siteP_stmt_r2 F d2 st m2 c2 (ac_sp F) (A1 + 16) 0%nat K_ZBUF FR fc);
        [ exact AOK | exact MC2 | exact DI2 | lia | exact SP21 | lia | right; reflexivity
        | unfold STAGE_DEPTHP; lia | lia | clear - A16; Z.div_mod_to_equations; lia ]. }
    cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_post in PO3. cbv beta iota in PO3.
    destruct PO3 as (q5 & q6 & q7 & q11 & q12 & q13 & q14 & q15 & q16 & q17 & q28 & q29 & q30 & q31 & m3 & c3 & -> & Est3 & MC3 & EH3 & EA3
                     & K23 & MF23 & DI3 & INL & INB3 & BYT3 & MU23 & WM23 & PR23).
    subst st3.
    rewrite (ret_pc_even U_IB_RET_STAGE) by (unfold U_IB_RET_STAGE; first [reflexivity | cbn; lia]).
    change (Z.of_N (scr_cap 0)) with 8192 in INL, MU23.
    unfold STAGE_DEPTHP, P_V_OFF in MU23.
    rewrite EWB.
    pose proof K23 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & E3OB & E3OW & E3DG & E3TE).
    assert (INR : 0 <= zlength inb <= 8192) by (pose proof (zlength_nonneg' inb); cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia).
    (* ---- open the invariant at m3 ---- *)
    pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33
                       & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
    assert (SPC3 : rw_cells psegs m3 AddrU.d_sc_in [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]).
    { eapply rw_cells_transport; [exact SPC2| exact MU23| exact WM23|]. cbn. lia. }
    assert (ZJ3 : rw_cells psegs m3 (ac_sp F + 264) [CB 112 zj]) by (eapply rw_cells_transport; [exact ZJ2| exact MU23| exact WM23| cbn; lia]).
    assert (CJ3 : rw_cells psegs m3 (ac_sp F + 1152) [CB 48 cj]) by (eapply rw_cells_transport; [exact CJ2| exact MU23| exact WM23| cbn; lia]).
    assert (PR03 : presP F (W24 F) m m3) by (eapply presP_trans; [exact PR02| eapply presP_weakenO; [exact (winVP_W24 F)| exact PR23]]).
    pose proof (LR_FA_READY m3 d3 (pws c3) LA3 LBL3 LR3) as FAR3.
    pose proof (vw_sched32 _ WF3) as SCH3. pose proof (vw_alloc_n _ WF3) as AN3. pose proof (vw_cfg _ WF3) as CF3. pose proof (di_ids _ DI3) as IDS3.
    (* ==== + 0xb68: memset, the hooks, inflateBackInit_'s entry ==== *)
    apply implM_prefix'.
    eapply (ub_s3 _ (ac_sp F) wb (zlength inb) (A1 + 16) (A4 + 16) _ _ zj m3 FR fc);
      [lia| lia| lia| lia| exact MEMI3| exact ZJ3| exact FAR3| exact SPC3|].
    intros m4 w5 w6 w7 w15 w16 w17 w28 w29 w30 w31 MI4 MU34 WM34 ZF4 FA4 SPC4.
    apply evt_done.
    (* the invariant's pieces at m4 (only the z_stream moved) *)
    assert (HP4 : RHEAP st ((ac_lb F ++ LA3) ++ LBL3) m4).
    { rewrite <- app_assoc. eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU34| exact WM34|].
      constructor; [left; cbn [fst snd]; lia| constructor]. }
    assert (AUX4 : rauxv_ok m4 (ac_ab F)).
    { eapply rauxv_ok_frame; [exact AUX3| exact MU34| exact WM34|]. unfold RAUXV_CELL. constructor; [cbn [fst snd]; lia| constructor]. }
    assert (ERR4 : rw_cells psegs m4 RERRNO [C4 errv3]) by (eapply rw_cells_transport; [exact ERR3| exact MU34| exact WM34| unfold RERRNO; cbn; lia]).
    assert (AEF4 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m4 d3).
    { destruct AEF3 as (AR & NC & EL & (rest & RL & EXT)). unfold allocinj_cells.
      split; [eapply rw_cells_transport; [exact AR| exact MU34| exact WM34| unfold PAEF_BLOCK; cbn; lia]|].
      split; [eapply rw_cells_transport; [exact NC| exact MU34| exact WM34| unfold PAEF_BLOCK; cbn; lia]|].
      split; [eapply rw_cells_transport; [exact EL| exact MU34| exact WM34| unfold PAEF_BLOCK; cbn; lia]|].
      exists rest. split; [exact RL|].
      (*      (r49b, 2.164 s): the extension's size by vm_compute, so that cbn never meets the unary 4096 *)
      assert (SZX : Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d3)) ++ rest)]) = 4096)
        by (vm_compute; reflexivity).
      eapply rw_cells_transport; [exact EXT| exact MU34| exact WM34|].
      rewrite SZX. unfold PAEF_EXT. cbn. clear - CE ALO AAB AB47 AL AH A16. lia. }
    assert (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST3| exact MU34| exact WM34| cbn; lia]).
    pose proof (LR_LBL_REL m3 d3 (pws c3) LA3 LBL3 LR3) as LBR3.
    (* ==== r <- zliftD (inflateBackInit_) ==== *)
    eapply implMD_bind.
    { eapply (zib_libDP_r2.zib_init _ zib_libDP_r2) with (LB := ac_lb F ++ LA3) (LBL := LBL3) (lo := ac_lo F) (ab := ac_ab F) (errv := errv3);
        [ exact HP4 | exact LBR3 | exact AEF4 | exact ERR4 | exact AUX4 | exact MI4
        | rewrite unsigned_lit by lia; exact ST4 | lia | rewrite unsigned_lit by lia; unfold ZiStmtDU.ZI_STACK_U; lia
        | rewrite unsigned_lit by lia; lia | exact AB47 | rewrite unsigned_lit by lia; clear -A16; Z.div_mod_to_equations; lia
        | reflexivity | unfold U_IB_RET_INIT; rewrite unsigned_lit by lia; reflexivity | exact FRM
        | exact SCH3 | lia | unfold ZiStmtDU.ZI_TICKS; rewrite E3N, E2N; lia | exact CF3 | exact IDS3
        | exact ZF4 | clear -A16; Z.div_mod_to_equations; lia | lia | unfold ZiStmtDU.ZSTRM_SIZE'; lia
        | rewrite unsigned_lit by lia; lia | unfold ZiStmtDU.ZSTRM_SIZE'; lia | lia | exact WBR ]. }
    cbv beta. intros [[os z1] rc0] d4 st4 ms4 PO4. cbv beta iota in PO4. cbv beta iota.
    destruct PO4 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR4 & fc4 & m5 & errv4 & nb & NL
                     & -> & FRM4 & ED4 & AN4 & NBI & NBND & LNB & HP5 & SO5 & AEF5 & MI5 & ST5 & ERR5 & AUX5 & PR45 & RCR & PP4).
    rewrite unsigned_lit in ST5, PR45 by lia.
    rewrite (ret_pc_even U_IB_RET_INIT) by (unfold U_IB_RET_INIT; first [reflexivity | cbn; lia]).
    (* ---- V, the statics cells and the ctx's junk at m4 / m5 ---- *)
    assert (V4 : VAT psegs m4 (ac_sp F + 504) c3).
    { unfold VAT in *. eapply rw_cells_transport; [exact V3| exact MU34| exact WM34| rewrite vcells_size; cbn; lia]. }
    assert (NZ5 : forall a, ac_lo F <= a < 2^64 -> ~ (ac_sp F + 264 <= a < ac_sp F + 376) -> ~ zib_libDP_r2.zbiX (ac_sp F + 264) a).
    { intros a Ha NS Xa. unfold zib_libDP_r2.zbiX, ZiStmtDU.ziiX, ZiStmtDU.ZSTRM_SIZE', HookU.hook_X, PAEF_BLOCK in Xa. clear - Ha NS Xa CE ALO AAB AB47 AL AH A16. lia. }
    assert (V5 : VAT psegs m5 (ac_sp F + 504) c3).
    { unfold VAT in *. eapply rpres_rw_cells; [exact PR45| exact V4| left; lia|]. intros a Ha. apply NZ5; rewrite vcells_size in Ha; unfold VSIZE in Ha; lia. }
    assert (SPC5 : rw_cells psegs m5 AddrU.d_sc_in [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]).
    { eapply rpres_rw_cells; [exact PR45| exact SPC4| right; left; cbn; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia|].
      intros a Ha Xa. cbn in Ha. unfold zib_libDP_r2.zbiX, ZiStmtDU.ziiX, ZiStmtDU.ZSTRM_SIZE', HookU.hook_X, PAEF_BLOCK in Xa. lia. }
    assert (CJ5 : rw_cells psegs m5 (ac_sp F + 1152) [CB 48 cj]).
    { eapply rpres_rw_cells; [exact PR45| | left; lia| intros a Ha; apply NZ5; cbn in Ha; lia].
      eapply rw_cells_transport; [exact CJ3| exact MU34| exact WM34| cbn; lia]. }
    (* the segment m3 -> m5 over the arm's footprint: the z_stream (the frame), the hook's two statics *)
    assert (PR35 : forall XL, rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F) (ibX F XL) m3 m5).
    { intros XL. eapply rpres_trans.
      - eapply (rpres_of_munch st (ac_lb F ++ LA3 ++ LBL3) (ac_sp F) (ac_lo F) _ _ m3 m4); [exact HP3| exact MU34| exact WM34| | exact CE| lia].
        constructor; [left; intros a Ha; right; left; cbn [fst snd] in Ha; lia| constructor].
      - eapply rpres_weaken; [exact PR45| lia| intros b0 Hb0; rewrite <- app_assoc; exact Hb0|].
        intros a Xa. unfold zib_libDP_r2.zbiX, ZiStmtDU.ziiX, ZiStmtDU.ZSTRM_SIZE' in Xa. destruct Xa as [Xa|Xa]; [right; left; lia| left; right; exact Xa]. }
    assert (PU35 : presP F (W24 F) m3 m5).
    { eapply (presP_ibX F st LA3 LBL3 (fun _ => False) m3 m5); [exact HP3| exact AOK| exact (PR35 _)| intros a []]. }
    pose proof (pconsts_W24 F m3 m5 AOK BAND3 PU35) as BAND5.
    pose proof (pconsts_basis F m5 BAND5) as HW5.
    (* the D-state after the call *)
    pose proof (mf_trans _ _ _ _ _ MF02 MF23 ltac:(lia) ltac:(lia)) as MF03.
    pose proof (mf_fe _ _ _ MF03) as FE03. pose proof (mf_pc _ _ _ MF03) as PC03. pose proof (mf_out_bytes _ _ _ MF03) as OB03.
    pose proof (arena_chain_blocks_of _ _ _ _ CH3) as AB3.
    destruct os as [ist|].
    2:{ (* ===================== os = None: inflateBackInit_ failed ===================== *)
      destruct PP4 as (RNZ & -> & -> & ZF5). cbn [app] in ED4, HP5.
      remember (d_alloc_n d4) as n4 eqn:EN4. subst d4.
      assert (DI4 : dinv (sd_alloc_n (sd_blocks d3 (d_blocks d3)) n4)).
      { apply dinv_hook24P; [exact DI3| eapply ids_ok_mono; [exact IDS3| lia]| unfold ZiStmtDU.ZI_TICKS in AN4; rewrite E3N, E2N in AN4; lia]. }
      assert (MF34 : mf 1 d3 (sd_alloc_n (sd_blocks d3 (d_blocks d3)) n4)) by (apply mf_hook24P; [lia| lia| unfold ZiStmtDU.ZI_TICKS in AN4; lia]).
      set (d4 := sd_alloc_n (sd_blocks d3 (d_blocks d3)) n4) in *.
      (* ---- MemInvPc at m5 for d4: the library's frame class is untouched (LR_FRAME_S), the D-state change is invisible (LR_VM) ---- *)
      assert (LR5 : librep m5 d4 (pws c3) LA3 LBL3).
      { eapply (LR_VM m5 d3 d4); [| reflexivity| reflexivity| reflexivity| reflexivity].
        eapply (LR_FRAME_S m3 m5 d3); [exact LR3| | exact AB3].
        intros a Ha. apply (lib_frame_ibX F st LA3 LBL3 (fun _ => False) m3 m5 HP3 AOK (PR35 _)); [intros x []| exact Ha| intros []]. }
      assert (MC5 : MINVC F d4 st4 m5 c3).
      { eapply (minvc_close_ibX librep hp F d3 d4 st st4 m3 m5 (fun _ => False) c3 c3 LA3 LBL3 LBL3 errv4);
          [ exact V3 | exact REL3 | exact WF3 | exact CH3 | exact SCR3 | exact HP3 | exact PAY3 | exact CFG3 | exact IB13 | exact IB23 | exact IB33
          | exact UP3 | exact UR3 | exact SO3 | exact AOK | exact (PR35 _) | intros a [] | exact MI5 | exact ST5 | exact SO5 | rewrite app_assoc; exact HP5
          | exact AEF5 | exact ERR5 | exact AUX5 | exact LR5 | exact V5 | exact REL3 | exact (di_wf _ DI4) | reflexivity
          | reflexivity | reflexivity | reflexivity | reflexivity | exact BAND5 ]. }
      assert (OB4 : d_out_bytes d4 + 239 < 2^63) by (subst d4; cbn; lia).
      assert (PC4 : d_pc d4 <= d_fe d4) by (subst d4; cbn; lia).
      assert (DIN : 0 <= A1 + 16 < 2^64) by lia.
      exact (U_A24_fail F d d3 d4 st4 m m3 m5 c3 c1 P wb rc0 inb A1 A2 A3 A4 cj scr sc2 sc3 h2 l1
               t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s2 t3' t4' t5' t6' FR4 fc4
               AOK NOK NLE NSK MC5 MI5 SPC5 HW5 ZF5 CJ5 FVR RCR RNZ WBR INR DIN DI4 MF03 MF34 PR03 PU35 FRM4 OB4 PC4 SB0 SB1 SB2 H2m L1m). }
    (* ===================== os = Some ist: rc = Z_OK ===================== *)
    destruct PP4 as (RZ & PERM4 & WS4 & WN4 & SN4 & S & j1 & j2 & GR4 & ZS5 & BR5).
    subst rc0. cbn [Z_OK Z.eqb negb].
    exact (U_A24_succ F d st ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 FR fc m AOK c MI scr SB0 sc2 SB1 sc3 SB2 hl SB3 loc SB4 DI ROOM NOK NLE NSK NB0 FRM LA LBL errv V REL WF BAND CH SCR HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX A16 CE ALO AAB AB47 INB AL AH RM1 RM2 RM3 Q1 Q2 Q3 Q4 Q5 WFC PRE PTOP E1 E2 E3 E4 E5 Erest NBC ZJm H2m CJm L1m b d1 EU1 UB1 REL1 WF1 K1 PS1 DI1 MF1 BR K1P PC1 kf d2 EFL KFV REL2 WF2 K2 MF2 DI2 K02 E2P E2C E2F E2H E2T E2A E2B E2S E2N E2OB E2OW E2DG E2TE MF02 NBC1 FV1 FC1 BR1 ZIO ZOO ZDO ZWO LA0 p1 p2 p3 p4 A1 A2 A3 A4 jj1 jj2 jj3 ELA SPC J1 J2 J3 EWB WBR IN1 IN4 B11 B12 B13 B14 B15 B41 B42 B43 B44 B45 PB PLOc FOK FVR m1 z11 z12 z13 V1 PB1 MI1 MU1 WM1 ST1 x1' y11 y12 y13 m2 MU2 WM2 MI2 V2 PB2 ST2 MU02 WM02 SPC2 PR02 BAND2 EHV2 EAR2 PWS2 MC2 ZJ2 CJ2 SP21 SP24 inb d3 q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 m3 c3 MC3 EH3 EA3 K23 MF23 DI3 INL INB3 BYT3 MU23 WM23 PR23 E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE INR LA3 LBL3 errv3 V3 REL3 WF3 BAND3 CH3 SCR3 HP3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 MEMI3 ST3 AUX3 SPC3 ZJ3 CJ3 PR03 FAR3 SCH3 AN3 CF3 IDS3 m4 w5 w6 w7 w15 w16 w17 w28 w29 w30 w31 MI4 MU34 WM34 ZF4 FA4 SPC4 HP4 AUX4 ERR4 AEF4 ST4 LBR3 ist z1 d4 st4 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR4 fc4 m5 errv4 nb NL FRM4 ED4 AN4 NBI NBND LNB HP5 SO5 AEF5 MI5 ST5 ERR5 AUX5 PR45 RCR PERM4 WS4 WN4 SN4 S j1 j2 GR4 ZS5 BR5 V4 NZ5 V5 SPC5 CJ5 PR35 PU35 BAND5 HW5 MF03 FE03 PC03 OB03 AB3).
  Qed.

  (** the fixed statement: the     budget lift of the core (sites/du/ArmBud_r2) *)
  Theorem U_A24_proof : U_A24_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A24_stmt.
    apply (ArmBud_r2.arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 24%N).
    - apply arm_stmtPx_of. exact U_A24_core.
    - exact BK24.
    - exact BKK24.
  Qed.
End Arm24U.
