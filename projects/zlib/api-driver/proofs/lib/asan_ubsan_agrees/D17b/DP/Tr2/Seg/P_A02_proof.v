(*                       target_run segment P_A02 = ARM 2 (uncompress) on the r2 PLAIN pin (api r2         ,            ,
   lps         ): the proof of the fixed statement D17b/DP/Tr2/Seg/P_A02.v (P_A02_stmt = arm_stmtPxB 2).
   Port of the 11-15 proof w2 D17b/DP/Sp/P_uncompressO.v (       ,           ; the graded package's P_uncompressO.v) with the
   same steps: the machine pieces are this seat's r2 walk D17b/DP/Tr2/Seg/P_A02_walk (ou2r_s0 .. ou2r_s5 = the 11-15
   ou2_s0 .. ou2_s5 at the r2 offsets); the r2 frame (V = SPF+520; dlen @SPF+280 opens the line band, slen @SPF+1168 opens
   the locals band, the hn word @SPF+264 is its own band); the r2 tail reads the FNV prime from SPF+272 (prime_cell).
   Section hypotheses (        R1,    , R3, R7,    ,    ;                        ), each with its 11-15 source:
     LR_FRAME, LR_FRAME_S, LR_VM : the arm_machP fields lr_frame, lr_frame_s, lr_vm (   ), replacing srep_def_frame,
       srep_inf_frame, trep_frame, trep_fp (11-15 P_uncompressO.v l.90-96, used only as lr_frame_ok / lr_frame_s_ok / lr_vm_ok,
       l.109-110, l.437);
     TW : towrite_stmt (l.100;    );
     zc_libDP_r2 : zc_libDP (ZC, l.102;                            );
     stage_siteP_stmt_r2 (STAGE, l.104;              ,       );
     keep_siteO_stmt_r2 (KEEP, l.105;                                   );
     note_siteG_r2, report_siteGP_r2 (the 11-15 lemmas A_noteGO.note_siteG / A_reportGO.report_siteGP, l.491, l.569; R3);
     tail_generic_r2, acct_from_tailK_r2 (the 11-15 P_tails.tail_generic and ACCT = P_infO_lib.acct_from_tailK, l.111; R3.5,
                                    );
     Z2 : zstepD 2 = ZArmsGen.op_uncompress raw_malloc raw_free ps_so set_so_ps (l.107; R4: r2 dsl.c l.832-851 = the op);
     BK2, BKK2 : bud_keep / blk_keep at 2 (   ; the lift ArmBud_r2.arm_stmtPxB_of0). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs Printf_zlines12.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D A12D.   (* before Tr2/Sp: PA_model's flagD must win *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.   (* shared, image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A02_walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_infO_lib P_aflag P_u16_u64 PA_fr_lib PA_lib PA_minv PA_model PA_mut
     PA_a26 PA_hnO PA_minvR PA_minvRS.   (* PA_minvRS last: its W17 family is the r2 window *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen SpinePure ArmKitP BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import zc_libDP_r2 keep_siteO_stmt_r2 note_siteG_r2 report_siteGP_r2
     acct_tailK_r2 ArmBud_r2 stage_consts_r2 stage_siteP_stmt_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase P_A02.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** an arena block's two header cells (11-15 P_uncompressO.v l.66-75, verbatim) *)
Lemma arena_chain_cellU {rc : runConstT} : forall m head ar LA b A sz, arena_chain psegs m head ar LA -> In (b, A, sz) LA ->
  exists nx, rw_cells psegs m A [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 sz)].
Proof.
  intros m head ar. revert head. induction ar as [|[b0 t] ar IH]; intros head [|[[b' A'] sz'] LA] b A sz CH Hin; cbn in CH, Hin;
    try contradiction.
  destruct CH as (Eb & Es & Eh & A0 & T & nx & CELLS & CH'). destruct Hin as [E|Hin].
  - injection E as E1 E2 E3. subst. exists nx. exact CELLS.
  - exact (IH nx LA b A sz CH' Hin).
Qed.

(** a D-bind in continuation-passing form (11-15 D17b/DP/Sp/P_arm_lib.v l.76-78, verbatim;      P_arm_lib has no built r2
    twin yet) *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** a little-endian encoding read back (11-15 D17b/DP/Sp/A_stageO.v l.61-74, verbatim;    ) *)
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

(** two literal C8 cells at one address name the same value (11-15 D17b/DP/Sp/A_stageO.v l.77-90, verbatim;    ) *)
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

(** three adjacent byte cells as one (a local helper, RULING       stated over variable sizes so the arm's Qed never checks a
    cbn cast over the concrete 16384-byte sc_out terms) *)
Lemma rw_cells_merge3 : forall m A (a b c : nat) (x y z : list byte),
  rw_cells psegs m A [CB a x; CB b y; CB c z] -> rw_cells psegs m A [CB (a + (b + c)) (x ++ y ++ z)].
Proof.
  intros m A a b c x y z H.
  pose proof (rw_cells_merge psegs m A [] [CB a x; CB b y; CB c z] [] H) as X.
  cbn [cells_size csize cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes app Nat.add] in X.
  rewrite !app_nil_r, !Nat.add_0_r in X. exact X.
Qed.

Section Arm2O.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the arm_machP fields the 11-15 proof used through LibRepP (   ) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_FRAME_S : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).
  (** rl's stdio (__towrite) for the note and the report (   ) *)
  Hypothesis TW : towrite_stmt.
  (** the shared sites (R3) *)
  Hypothesis zc_libDP_r2 : zc_libDP.
  Hypothesis stage_siteP_stmt_r2 : stage_siteP_stmt librep hp.
  Hypothesis keep_siteO_stmt_r2 : keep_siteO_stmt_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.
  (** the arm family has gs's op_uncompress at index 2 (R4: unchanged in r2) *)
  Hypothesis Z2 : zstepD 2%N = ZArmsGen.op_uncompress raw_malloc raw_free ps_so set_so_ps.
  (** the budget lift's two model facts (   ) *)
  Hypothesis BK2 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 2%N.
  Hypothesis BKK2 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 2%N.

  (** a let-bound context name restored inside a generated tail lemma: the premise pair (x : T) (Ex : x = b) becomes the
      local definition x := b again (the tail text unfolds and converts through it) *)
  Ltac relet E nm := match type of E with _ = ?b => subst nm; set (nm := b) in * end.

  (** uncompress_tail: the two = 0 tail of uncompress_O (P_A02_proof.v 44d7f766 l.392-727, from the zc post intro to the branch end) as a
      named lemma (RULING     ; the form of          /              for U_A02: the hypotheses the tail uses, in context order,
      with their context names; a let-bound name is a variable and its equation). Generated by             
                              (        ) from a Show dump; the tail text is verbatim. *)
  Lemma uncompress_tail :
    forall (F : actxP)
      (d : DS)
      (st : PState)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s1 : word)
      (a1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (m : mem)
      (AOK : pactx_ok F)
      (scr : list byte)
      (SB0 : rw_cells psegs m (ac_sp F) [CB 80 scr])
      (h0 : list byte)
      (SH0 : rw_cells psegs m (ac_sp F + 264) [CB 8 h0])
      (hl : list byte)
      (loc : list byte)
      (NOK : d_n_ok d < d_budget d)
      (NLE : d_n_liberr d < d_budget d)
      (NSK : d_n_skip d < d_budget d)
      (NB0 : d_nbits d = 0)
      (P : list byte)
      (EP : P = to_bytes (d_prog d))
      (IB1 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB3 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (A16 : ac_sp F mod 16 = 0)
      (CE : ATOP <= ac_lo F)
      (ALO : ac_lo F + 65536 <= ac_sp F)
      (AAB : ac_sp F + 1328 <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (PKC : pk_cfg (ac_k F) = ac_cfg F)
      (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (PPOS : 0 < ac_pay F)
      (PTOP : ac_pay F + zlength (d_prog d) <= ATOP)
      (RM1 : d_pc d <= d_fe d)
      (RM2 : d_alloc_n d + 64 < 2 ^ 31)
      (RM3 : d_out_bytes d + 239 * 64 < 2 ^ 62)
      (T1 : zt_in_ok (d_t d) = true)
      (T2 : zt_out_ok (d_t d) = true)
      (T3 : zt_dict_ok (d_t d) = true)
      (T4 : zt_win_ok (d_t d) = true)
      (A1 : Z)
      (A2 : Z)
      (B1 : 0 < A1)
      (B2 : A1 mod 16 = 0)
      (B3 : 0 <= 8208)
      (B4 : A1 + 8208 <= ATOP)
      (B5 : A1 + 8208 <= 65536 \/ 446464 <= A1)
      (G1 : 0 < A2)
      (G2 : A2 mod 16 = 0)
      (G3 : 0 <= 16400)
      (G4 : A2 + 16400 <= ATOP)
      (G5 : A2 + 16400 <= 65536 \/ 446464 <= A2)
      (inb : list Z)
      (d3 : DS)
      (m3 : mem)
      (c3 : vmc)
      (MF03 : mf 0 d d3)
      (n : Z)
      (En : n = zlength inb)
      (ILEN : n <= 8192)
      (IBY : Forall (fun b : Z => 0 <= b < 256) inb)
      (MU3 : munch [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24); (ac_sp F + P_V_OFF + 168, ac_sp F + P_V_OFF + 176); (A1 + 16, A1 + 16 + 8192); (ac_sp F - 80, ac_sp F)] m m3)
      (WM3 : wmono psegs m m3)
      (PR03 : presP F (winVP F) m m3)
      (NR : 0 <= n <= 8192)
      (J3P : d_prog d3 = d_prog d)
      (J3C : d_cfg d3 = d_cfg d)
      (J3F : d_fe d3 = d_fe d)
      (J3H : d_h d3 = d_h d)
      (J3T : d_t d3 = d_t d)
      (J3A : d_arena d3 = d_arena d)
      (J3B : d_blocks d3 = d_blocks d)
      (J3S : d_sched32 d3 = d_sched32 d)
      (J3N : d_alloc_n d3 = d_alloc_n d)
      (J3OB : d_out_bytes d3 = d_out_bytes d)
      (J3OW : d_out_written d3 = d_out_written d)
      (J3DG : d_digest d3 = d_digest d)
      (J3TE : d_terse d3 = d_terse d)
      (LA3 : list block)
      (LBL3 : list block)
      (V3 : VAT psegs m3 (ac_sp F + P_V_OFF) c3)
      (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3)
      (WF3 : vm_wf d3)
      (BAND3 : PCONSTS_any F m3)
      (CH3 : arena_chain psegs m3 (mv_arena c3) (d_arena d3) LA3)
      (HP3 : RHEAP st (ac_lb F ++ LA3 ++ LBL3) m3)
      (LR3 : librep m3 d3 (pws c3) LA3 LBL3)
      (SO3 : stdout_file m3 (ps_so st))
      (PAY3 : bytes_at psegs m3 (ac_pay F) (to_bytes (d_prog d3)))
      (CFG3 : bytes_at psegs m3 (ac_cfg F) (to_bytes (d_cfg d3)))
      (IB13 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB23 : ac_cfg F + zlength (d_cfg d3) <= ac_pay F)
      (IB33 : ac_pay F + zlength (d_prog d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (UP3 : stdout_ptr_cells m3)
      (UR3 : prelro_cells0 m3)
      (PTOP3 : ac_pay F + zlength (d_prog d3) <= ATOP)
      (F31 : mv_prog c3 = ac_pay F)
      (F32 : mv_prog_len c3 = zlength (d_prog d3))
      (F33 : mv_pc c3 = d_pc d3)
      (F34 : mv_op_off c3 = d_op_off d3)
      (F35 : mv_frame_end c3 = d_fe d3)
      (F3rest : mv_cfg c3 = ac_cfg F /\ mv_cfg_len c3 = zlength (d_cfg d3) /\ mv_repeats c3 = d_repeats d3 /\ mv_terse c3 = zb (d_terse d3) /\ mv_step_max c3 = d_step_max d3 /\ mv_budget c3 = d_budget d3 /\ mv_steps c3 = d_steps d3 /\ mv_n_ok c3 = d_n_ok d3 /\ mv_n_liberr c3 = d_n_liberr d3 /\ mv_n_skip c3 = d_n_skip d3 /\ mv_saw_liberr c3 = zb (d_saw_liberr d3) /\ mv_last_rc c3 = d_last_rc d3 /\ mv_n_chk c3 = d_n_chk d3 /\ mv_n_fail c3 = d_n_fail d3 /\ mv_failed c3 = zb (d_failed d3) /\ mv_alloc_base c3 = d_alloc_base d3 /\ mv_out_bytes c3 = d_out_bytes d3 /\ mv_out_written c3 = d_out_written d3 /\ mv_digest c3 = d_digest d3 /\ mv_rng c3 = d_rng d3 /\ mv_live c3 = d_live d3 /\ hs_rel hp (d_h d3) (mv_h c3) /\ mv_bits c3 = d_bits d3 /\ mv_nbits c3 = d_nbits d3)
      (PC3 : d_pc d3 <= d_fe d3)
      (d4 : DS)
      (c4 : vmc)
      (Ec4 : c4 = set_pc c3 (u16_pc c3 P))
      (MF34 : mf 0 d3 d4)
      (PC4 : d_pc d4 <= d_fe d4)
      (d5 : DS)
      (KF5 : Z.b2z false = flag_val c4 P)
      (EF5 : flagD d4 = (false, d5))
      (c5 : vmc)
      (Ec5 : c5 = flag_vmc c4 P)
      (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5)
      (WF5 : vm_wf d5)
      (K4P : d_prog d4 = d_prog d3)
      (MF45 : mf 0 d4 d5)
      (DI5 : dinv d5)
      (dl : Z)
      (Edl : dl = u16_val c3 P mod 16385)
      (h2 : list byte)
      (Eh2 : h2 = firstn 232 (skipn 8 hl))
      (SH2 : rw_cells psegs m (ac_sp F + 288) [CB 232 h2])
      (l1 : list byte)
      (El1 : l1 = firstn 48 (skipn 8 loc))
      (SL1 : rw_cells psegs m (ac_sp F + 1168 + 8) [CB 48 l1])
      (T13 : zt_in_ok (d_t d3) = true)
      (T23 : zt_out_ok (d_t d3) = true)
      (T33 : zt_dict_ok (d_t d3) = true)
      (T43 : zt_win_ok (d_t d3) = true)
      (LA03 : list block)
      (p1' : bptr)
      (p2' : bptr)
      (p3' : bptr)
      (p4' : bptr)
      (A3' : Z)
      (A4' : Z)
      (j1' : list byte)
      (j2' : list byte)
      (j3' : list byte)
      (J13 : rw_cells psegs m3 (A1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) j1'])
      (ELA3 : LA3 = LA03 ++ [(p4', A4', 32784); (p3', A3', 32784); (p2', A2, 16400); (p1', A1, 8208)])
      (SCC3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))])
      (J33 : rw_cells psegs m3 (A3' + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) j3'])
      (IN1L3 : In (p1', A1, 8208) (ac_lb F ++ LA3 ++ LBL3))
      (IN2L3 : In (p2', A2, 16400) (ac_lb F ++ LA3 ++ LBL3))
      (B2' : A1 mod 16 = 0)
      (B1' : 0 < A1)
      (B3' : 0 <= 8208)
      (B5' : A1 + 8208 <= 65536 \/ 446464 <= A1)
      (B4' : A1 + 8208 <= ATOP)
      (G2' : A2 mod 16 = 0)
      (G1' : 0 < A2)
      (G3' : 0 <= 16400)
      (G5' : A2 + 16400 <= 65536 \/ 446464 <= A2)
      (G4' : A2 + 16400 <= ATOP)
      (D12 : A2 + 16400 <= A1 \/ A1 + 8208 <= A2)
      (m4 : mem)
      (MU34 : munch [(ac_sp F + 520 + 16, ac_sp F + 520 + 24)] m3 m4)
      (WM34 : wmono psegs m3 m4)
      (UB : 0 <= u16_val c3 P < 65536)
      (W45 : list (Z * Z))
      (EW45 : W45 = [(ac_sp F + 520 + 16, ac_sp F + 520 + 24); (ac_sp F + 520 + 576, ac_sp F + 520 + 584); (ac_sp F + 280, ac_sp F + 288); (ac_sp F + 1168, ac_sp F + 1176)])
      (m5 : mem)
      (FV0 : flag_val c4 P = 0)
      (V5 : VAT psegs m5 (ac_sp F + P_V_OFF) (flag_vmc c4 P))
      (SLW5 : rw_cells psegs m5 (ac_sp F + P_LOCALS_OFF) [C8 (Z_to_bv 64 n)])
      (MU45 : munch [(ac_sp F + 520 + 16, ac_sp F + 520 + 24); (ac_sp F + 520 + 576, ac_sp F + 520 + 584); (ac_sp F + 280, ac_sp F + 288); (ac_sp F + 1168, ac_sp F + 1176)] m4 m5)
      (WM45 : wmono psegs m4 m5)
      (E5P : d_prog d5 = d_prog d3)
      (E5C : d_cfg d5 = d_cfg d3)
      (E5F : d_fe d5 = d_fe d3)
      (E5H : d_h d5 = d_h d3)
      (E5T : d_t d5 = d_t d3)
      (E5A : d_arena d5 = d_arena d3)
      (E5B : d_blocks d5 = d_blocks d3)
      (E5S : d_sched32 d5 = d_sched32 d3)
      (E5N : d_alloc_n d5 = d_alloc_n d3)
      (E5OB : d_out_bytes d5 = d_out_bytes d3)
      (E5OW : d_out_written d5 = d_out_written d3)
      (E5DG : d_digest d5 = d_digest d3)
      (E5TE : d_terse d5 = d_terse d3)
      (DLR : 0 <= dl <= 16384)
      (E16384 : sum_nat [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil)))))))
      (DSThi : rw_cells psegs m5 (A2 + 16 + Z.of_nat (cells_size [CB (Z.to_nat dl) (firstn (Z.to_nat dl) j2')])) [CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))])
      (ALN5 : 0 <= d_alloc_n d5 < 2 ^ 31)
      (rcv : Z)
      (out : list Z)
      (dlen' : Z)
      (slen' : Z)
      (d6 : DS)
      (st6 : PState)
      (ms6 : machine_state)
      (PO : exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (junk' : list byte), ms6 = MS (mkR (Z_to_bv 64 P_UC_RET_UNC) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 n) s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (flag_val c4 P)) (Z_to_bv 64 (Z.of_N 2)) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F)) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (pk_cfg_len (ac_k F))) (Z_to_bv 64 2) t3 t4 t5 t6) FR' (ret_pc (Z_to_bv 64 P_UC_RET_UNC)) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RHEAP st6 (ac_lb F ++ LA3 ++ LBL3) m' /\ ps_so st6 = ps_so st /\ d6 = sd_alloc_n d5 (d_alloc_n d6) /\ d_alloc_n d5 <= d_alloc_n d6 <= d_alloc_n d5 + ZC_TICKS /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d6 /\ mem_inv psegs m' /\ stk psegs m' (ac_lo F) (bv_unsigned (Z_to_bv 64 (ac_sp F))) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' (ac_ab F) /\ zlength out <= dl /\ Forall (fun b : Z => 0 <= b < 256) out /\ rw_cells psegs m' (A2 + 16) [CB (length out) (to_bytes out); CB (Z.to_nat (dl - zlength out)) junk'] /\ rw_cells psegs m' (ac_sp F + 280) [C8 (Z_to_bv 64 dlen')] /\ (0 <> 0 -> rw_cells psegs m' 0 [C8 (Z_to_bv 64 slen')]) /\ rpres (ac_lb F ++ LA3 ++ LBL3) (bv_unsigned (Z_to_bv 64 (ac_sp F))) (zcX (A2 + 16) dl (ac_sp F + 280) 0) m5 m' /\ - 2 ^ 31 <= rcv < 2 ^ 31 /\ (rcv = 0 -> dlen' = zlength out) /\ 0 <= dlen' <= dl /\ 0 <= slen' < 2 ^ 64),
    implM psegs ((znote ps_so set_so_ps (s "uncompress two=" ++ sdecZ 0 ++ s " in=" ++ udecZ n ++ s " used=" ++ udecZ n ++ s " rc=" ++ sdecZ rcv ++ nl);;; (if (rcv =? Z_OK) && (dlen' <=? Z.of_N SC_OUT) then zreport ps_so set_so_ps (s "  out") rcv out;;; keepD raw_malloc raw_free K_RAW out else ret ());;; ret (rc_okZ rcv)) d6) st6 (fun (r : Z * DS) (st' : PState) (ms' : machine_state) => implM psegs (accountD (Z.of_N 2) r.1 r.2) st' (arm_postP librep hp F 2 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms') ms6.
  Proof.
    intros F d st t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m AOK scr SB0 h0 SH0 hl loc NOK NLE NSK NB0 P EP IB1 IB2 IB3 A16 CE ALO AAB AB47 PKC AL AH PPOS PTOP RM1 RM2 RM3 T1 T2 T3 T4 A1 A2 B1 B2 B3 B4 B5 G1 G2 G3 G4 G5 inb d3 m3 c3 MF03 n En ILEN IBY MU3 WM3 PR03 NR J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE LA3 LBL3 V3 REL3 WF3 BAND3 CH3 HP3 LR3 SO3 PAY3 CFG3 IB13 IB23 IB33 UP3 UR3 PTOP3 F31 F32 F33 F34 F35 F3rest PC3 d4 c4 Ec4 MF34 PC4 d5 KF5 EF5 c5 Ec5 REL5 WF5 K4P MF45 DI5 dl Edl h2 Eh2 SH2 l1 El1 SL1 T13 T23 T33 T43 LA03 p1' p2' p3' p4' A3' A4' j1' j2' j3' J13 ELA3 SCC3 J33 IN1L3 IN2L3 B2' B1' B3' B5' B4' G2' G1' G3' G5' G4' D12 m4 MU34 WM34 UB W45 EW45 m5 FV0 V5 SLW5 MU45 WM45 E5P E5C E5F E5H E5T E5A E5B E5S E5N E5OB E5OW E5DG E5TE DLR E16384 DSThi ALN5 rcv out dlen' slen' d6 st6 ms6 PO.
    relet EP P. relet En n. relet Ec4 c4. relet Ec5 c5. relet Edl dl. relet Eh2 h2. relet El1 l1. relet EW45 W45.
        destruct PO as (w0 & w1 & w2 & y1 & y2 & y3 & y4 & y5' & y6' & y7' & w3 & w4 & w5 & w6 & FR6 & fc6 & m6 & errv6 & junk6 & -> & FC6 & HP6 & SO6 & ED6 & TK6 & AEF6 & MI6 & ST6 & ERR6 & AUX6
                        & OL & OB & DST6 & DLC6 & SLC6 & PR6 & RCR & EDL6 & DLR6 & SLR).
        rewrite ?unsigned_lit in ST6, PR6 by (clear - CE AL ALO AAB AB47; lia).
        (* ---- the D-state after the call: the tick counter only ---- *)
        pose proof (sd_alloc_n_same d5 (d_alloc_n d6)) as X6. rewrite <- ED6 in X6.
        destruct X6 as (E6ar & E6h & E6t & E6bl & E6pg & E6cf & E6pc & E6fe & E6ob & E6te & E6ow & E6sc & E6lv & _).
        assert (W6 : vm_wf d6) by (rewrite ED6; apply sd_alloc_n_wf; [exact WF5| rewrite E5N, J3N in TK6; unfold ZC_TICKS in TK6; clear - TK6 ALN5 RM2 E5N J3N; lia]).
        assert (R6 : vm_rel hp (ac_pay F) (ac_cfg F) d6 c5) by (rewrite ED6; apply sd_alloc_n_rel; exact REL5).
        assert (DI6 : dinv d6) by (rewrite ED6; apply tick_dinv; [exact DI5| rewrite E5N, J3N in TK6; unfold ZC_TICKS in TK6; clear - TK6 ALN5 RM2 E5N J3N; lia]).
        assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (mf_pc _ _ _ MF45); pose proof (mf_fe _ _ _ MF45); lia).
        assert (MF6 : mf 5 d d6).
        { replace 5 with (0 + 0 + 0 + 5) by reflexivity.
          eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF03| exact MF34| lia| lia]| exact MF45| lia| lia]|
                            rewrite ED6; apply tick_mf; [exact PC5| unfold ZC_TICKS in TK6; clear - TK6; lia| lia]| lia| lia]. }
        assert (EAR5 : mv_arena c5 = mv_arena c3 /\ mv_h c5 = mv_h c3) by (subst c5 c4; unfold flag_vmc; vmcbn; split; reflexivity).
        destruct EAR5 as [EAR5 EHV5].
        (* ---- the footprint from m3: the head's munch, then the call's preservation ---- *)
        assert (MU35 : munch W45 m3 m5).
        { eapply munch_trans; [eapply munch_weaken; [| exact MU34]| exact MU45]. unfold sub_fp, W45. cbn [outside]. intros; lia. }
        assert (WM35 : wmono psegs m3 m5) by (eapply wmono_trans; [exact WM34| exact WM45]).
        set (S2 := [(A2 + 16, A2 + 16400)]).
        assert (TL2 : In (p2', A2, 16400) (scr_tail LA3)).
        { (unfold scr_tail; rewrite ELA3, length_app; cbn [length]; replace (length LA03 + 4 - 3)%nat with (length LA03 + 1)%nat by (clear - LA03; lia);
          rewrite skipn_app, skipn_all2 by (clear - LA03; lia); replace (length LA03 + 1 - length LA03)%nat with 1%nat by (clear - LA03; lia); inlst). }
        assert (SI2 : scr_ivs LA3 S2) by (intros iv [<-|[]]; exists (p2', A2, 16400); split; [exact TL2| cbn; lia]).
        assert (PR36 : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F + P_SAVES_OFF) (armXS (ac_lo F) (ac_sp F) S2) m3 m6).
        { eapply rpres_trans.
          - eapply (rpres_frameS st _ (ac_lo F) (ac_sp F) S2 W45 m3 m5 HP3 MU35 WM35); [| exact CE| clear - CE AL; lia].
            subst W45. unfold P_SAVES_OFF. repeat constructor; cbn; lia.
          - eapply rpres_weaken; [exact PR6| unfold P_SAVES_OFF; lia| intros b Hb; exact Hb|].
            unfold zcX, armXS, armX, S2, P_SAVES_OFF. intros a [X|[X|[[X0 X]|X]]].
            + left. right. left. exists (A2 + 16, A2 + 16400). split; [left; reflexivity| cbn; clear - X DLR; lia].
            + right. clear - X ALO; lia.
            + exfalso. exact (X0 eq_refl).
            + left. right. right. exact X. }
        (* ---- the facts at m6 (the call's writes: sc_out's first dl bytes, the dlen word, the tick counter) ---- *)
        Ltac zcx_out := unfold zcX, PAEF_BLOCK; intros aZ HaZ HXZ; destruct HXZ as [HXZ|[HXZ|[[HXZ0 HXZ]|HXZ]]];
          [ | | exfalso; exact (HXZ0 eq_refl) | ].
        assert (V6 : VAT psegs m6 (ac_sp F + P_V_OFF) c5).
        { unfold VAT in *. eapply rpres_rw_cells; [exact PR6| exact V5| left; unfold P_V_OFF; clear - ALO; lia|].
          rewrite vcells_size. unfold P_V_OFF, VSIZE.
          zcx_out; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia. }
        assert (SCC6 : rw_cells psegs m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]).
        { unfold PDSL_STATICS in *.
          assert (SCC5 : rw_cells psegs m5 (AddrP.d_dsl_alloc_armed + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]).
          { eapply rw_cells_transport; [exact SCC3| exact MU35| exact WM35| subst W45; cbn; clear - CE AL ALO AH; lia]. }
          eapply rpres_rw_cells; [exact PR6| exact SCC5| right; left; cbn; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia|].
          cbn. zcx_out; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia. }
        assert (J16 : rw_cells psegs m6 (A1 + 16) [CB 8192 j1']).
        { assert (J15 : rw_cells psegs m5 (A1 + 16) [CB 8192 j1']).
          { eapply rw_cells_transport; [exact J13| exact MU35| exact WM35| rewrite cs8192O; subst W45; cbn; clear - B1 B4 CE AL ALO AH; lia]. }
          eapply rpres_rw_cells; [exact PR6| exact J15| right; right; exists (p1', A1, 8208); split; [exact IN1L3| rewrite cs8192O; cbn; lia]|].
          rewrite cs8192O. zcx_out; clear - HaZ HXZ D12 B1 B2 B3 B4 B5 G1 G4 CE AL ALO AH DLR; lia. }
        assert (DSThi6 : rw_cells psegs m6 (A2 + 16 + Z.of_nat (cells_size [CB (Z.to_nat dl) (firstn (Z.to_nat dl) j2')]))
                           [CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))]).
        { eapply rpres_rw_cells; [exact PR6| exact DSThi| right; right; exists (p2', A2, 16400); split; [exact IN2L3| cbn; clear - DLR; lia]|].
          cbn [cells_size csize Nat.add]. zcx_out; clear - HaZ HXZ DLR G1 G4 G5 CE AL ALO AH; lia. }
        assert (J36 : rw_cells psegs m6 (A3' + 16) [CB 32768 j3']).
        { assert (IN3L3 : In (p3', A3', 32784) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; inlst).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN3L3) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
          pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND.
          assert (NE32 : blk_id (p3', A3', 32784) <> blk_id (p2', A2, 16400)).
          { rewrite ELA3 in ND. replace (LA03 ++ [(p4', A4', 32784); (p3', A3', 32784); (p2', A2, 16400); (p1', A1, 8208)]) with ((LA03 ++ [(p4', A4', 32784); (p3', A3', 32784)]) ++ [(p2', A2, 16400); (p1', A1, 8208)]) in ND by (rewrite <- app_assoc; reflexivity).
            rewrite !map_app in ND. pose proof (nodup_mid _ _ _ _ ND) as ND2. rewrite <- !map_app in ND2.
            exact (nodup_map_split blk_id _ _ _ _ ND2 ltac:(apply in_or_app; right; right; left; reflexivity) (or_introl eq_refl)). }
          pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP3 IN3L3 IN2L3 NE32) as D23. cbn in D23.
          assert (J35 : rw_cells psegs m5 (A3' + 16) [CB 32768 j3']).
          { eapply rw_cells_transport; [exact J33| exact MU35| exact WM35| rewrite cs32768U; subst W45; cbn; clear - Y1 Y4 CE AL ALO AH; lia]. }
          eapply rpres_rw_cells; [exact PR6| exact J35| right; right; exists (p3', A3', 32784); split; [exact IN3L3| rewrite cs32768U; cbn; lia]|].
          rewrite cs32768U. zcx_out; clear - HaZ HXZ D23 DLR Y1 Y4 Y5 G1 G4 CE AL ALO AH; lia. }
        assert (SCR6 : scratch_ok m6 d6 LA3).
        { unfold scratch_ok. rewrite E6t, E5T. split; [exact T13|]. split; [exact T23|]. split; [exact T33|]. split; [exact T43|].
          exists LA03, p1', p2', p3', p4', A1, A2, A3', A4', j1', (to_bytes out ++ junk6 ++ firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2')), j3'.
          split; [exact ELA3|]. split; [exact SCC6|]. split; [exact J16|].
          split; [| exact J36].
          cbn [cells_size csize Nat.add] in DSThi6. rewrite Nat.add_0_r in DSThi6.
          assert (DST6' : rw_cells psegs m6 (A2 + 16) ([] ++ [CB (length out) (to_bytes out); CB (Z.to_nat (dl - zlength out)) junk6;
                                                              CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))] ++ [])).
          { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_; _] _)). split; [exact DST6|]. cbn [cells_size csize Nat.add].
            replace (A2 + 16 + Z.of_nat (length out + (Z.to_nat (dl - zlength out) + 0))) with (A2 + 16 + Z.of_nat (Z.to_nat dl)) by (zlen; clear - OL OB DLR; lia).
            exact DSThi6. }
          cbn [app] in DST6'.
          pose proof (rw_cells_merge3 m6 (A2 + 16) _ _ _ _ _ _ DST6') as X.
          assert (E16384' : (length out + (Z.to_nat (dl - zlength out) + (Z.to_nat 16384 - Z.to_nat dl)))%nat = 16384%nat)
            by (transitivity (Z.to_nat 16384); [clear - OL OB DLR; zlen; lia| vm_compute; reflexivity]).
          rewrite E16384' in X. exact X. }
        assert (BAND6 : PCONSTS_any F m6).
        { (* r2: the constant band is two cells, band A (184 bytes @SPF+P_BAND_OFF) and the FNV prime (@SPF+P_PRIME_OFF) *)
          pose proof (pconsts_transport F m3 m5 W45 BAND3 MU35 WM35 ltac:(subst W45; unfold P_BAND_OFF; cbn; lia)
                        ltac:(subst W45; unfold P_PRIME_OFF; cbn; lia)) as (af5 & rp5 & PCA5 & PCB5).
          exists af5, rp5. unfold PCONSTS in *. split.
          - eapply rpres_rw_cells; [exact PR6| exact PCA5| left; unfold P_BAND_OFF; clear - ALO; lia|].
            rewrite const_cells_size. zcx_out; cbn in HaZ; unfold P_BAND_OFF in HaZ; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia.
          - eapply rpres_rw_cells; [exact PR6| exact PCB5| left; unfold P_PRIME_OFF; clear - ALO; lia|].
            zcx_out; cbn in HaZ; unfold P_PRIME_OFF in HaZ; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia. }
        assert (MC6 : MINVC F d6 st6 m6 c5).
        { eapply (minvc_close_libS librep hp LR_FRAME_S LR_VM
                    F d3 d6 st st6 m3 m6 S2 c3 c5 LA3 LBL3 errv6 (ac_sp F + P_SAVES_OFF));
            first [ exact V3 | exact REL3 | exact WF3 | exact CH3 | exact HP3 | exact LR3 | exact PAY3 | exact CFG3 | exact IB13 | exact IB23 | exact IB33
                  | exact UP3 | exact UR3 | exact SO3 | exact AOK | exact PR36 | exact SI2 | exact MI6 | exact ST6 | exact SO6 | exact HP6 | exact AEF6
                  | exact ERR6 | exact AUX6 | exact SCR6 | exact V6 | exact R6 | exact W6 | exact EAR5 | exact EHV5 | exact BAND6
                  | (rewrite E6ar; exact E5A) | (rewrite E6h; exact E5H) | (rewrite E6t; exact E5T) | (rewrite E6bl; exact E5B)
                  | (rewrite E6pg; exact E5P) | (rewrite E6cf; exact E5C) ]. }
        (* ---- the window from m to m6: the stage (V), the head's bands, the call ---- *)
        assert (PR3W : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F) (armXW F S2) m3 m6).
        { eapply rpres_trans.
          - eapply (rpres_of_munch st _ (ac_sp F) (ac_lo F) _ W45 m3 m5 HP3 MU35 WM35); [| exact CE| clear - CE AL; lia].
            subst W45. unfold armXW.
            unfold armX, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF.
            apply Forall_cons; [left; cbn; intros aZ HaZ; left; left; right; clear - HaZ; lia|].
            apply Forall_cons; [left; cbn; intros aZ HaZ; left; left; right; clear - HaZ; lia|].
            apply Forall_cons; [left; cbn; intros aZ HaZ; right; right; left; clear - HaZ; lia|].
            apply Forall_cons; [left; cbn; intros aZ HaZ; right; right; right; clear - HaZ; lia|].
            apply Forall_nil.
          - eapply rpres_weaken; [exact PR6| lia| intros b Hb; exact Hb|].
            unfold zcX, armXW, armX, S2. intros a [X|[X|[[X0 X]|X]]].
            + left. right. left. exists (A2 + 16, A2 + 16400). split; [left; reflexivity| cbn; clear - X DLR; lia].
            + right. right. left. unfold P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF in *; clear - X; lia.
            + exfalso. exact (X0 eq_refl).
            + left. right. right. exact X. }
        assert (PR06 : presP F (W2u F) m m6).
        { eapply presP_trans; [eapply presP_weakenO; [exact (winVP_W2u F)| exact PR03]|].
          exact (presP_armXW F st LA3 LBL3 m3 m6 S2 HP3 AOK PR3W SI2). }
        (* the hn + S band pieces, the slen word and the rest of the locals, sc_out's statics cell, at m6 *)
        assert (SH06 : rw_cells psegs m6 (ac_sp F + 264) [CB 8 h0]).
        { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_out; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
          eapply rw_cells_transport; [| exact MU35| exact WM35| subst W45; cbn; lia].
          eapply rw_cells_transport; [exact SH0| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]. }
        assert (SH26 : rw_cells psegs m6 (ac_sp F + 288) [CB 232 h2]).
        { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_out; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
          eapply rw_cells_transport; [| exact MU35| exact WM35| subst W45; cbn; lia].
          eapply rw_cells_transport; [exact SH2| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]. }
        assert (SL16 : rw_cells psegs m6 (ac_sp F + 1168 + 8) [CB 48 l1]).
        { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_out; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
          eapply rw_cells_transport; [| exact MU35| exact WM35| subst W45; cbn; lia].
          eapply rw_cells_transport; [exact SL1| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]. }
        replace (ac_sp F + 1168 + 8) with (ac_sp F + 1176) in SL16 by lia.
        assert (SLW6 : rw_cells psegs m6 (ac_sp F + 1168) [C8 (Z_to_bv 64 n)]).
        { eapply rpres_rw_cells; [exact PR6| exact SLW5| left; clear - ALO; lia| cbn; zcx_out; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia]. }
        assert (SOU6 : rw_cells psegs m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
        { pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC6) as [_ X]. cbn [cells_size csize Nat.add] in X.
          pose proof (proj1 (rw_cells_app psegs _ _ [_] _) X) as [Y _]. cbn [cells_size csize Nat.add] in Y.
          replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in Y by lia. exact Y. }
        (* ==== +0x2f48: back from uncompress: the note's arguments; the note ==== *)
        rewrite (ret_pc_even P_UC_RET_UNC) by (unfold P_UC_RET_UNC; cbn; lia).
        apply implM_prefix'.
        eapply (ou2r_s2u _ (ac_sp F) (Z_to_bv 64 n) (Z_to_bv 64 (flag_val c4 P)) (Z_to_bv 64 rcv) m6 FR6 fc6).
        apply evt_done.
        rewrite FV0.
        assert (OB6 : d_out_bytes d6 + 239 * 2 < 2^63) by (rewrite E6ob, E5OB, J3OB; clear - RM3; lia).
        assert (NR64 : 0 <= n < 2^64) by lia.
        assert (R00 : -2^31 <= 0 < 2^31) by lia.
        unfold P_UC_FMT.
        eapply implMD_bind.
        { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d6 st6 m6 c5 ZF_uncompress_two _ [PA_i 0; PA_lu n; PA_lu n; PA_i rcv] AddrP.a_target_run_65 [] []).
            - exact AOK.
            - exact MC6.
            - apply rw_cells_nil17; lia.
            - cbn; lia.
            - exact A16.
            - unfold P_VNOTE_DEPTH_r2; lia.
            - cbn [u64s map app]; apply bytes_at_nil; clear -ALO CE AL AAB AB47; lia.
            - vm_compute; reflexivity.
            - cbn [args_static_r2 arg_static_r2 app]; split; [li17 R00|]; split; [luU NR64|]; split; [luU NR64|]; split; [li17 RCR| exact I].
            - unfold nl; apply zline_uncompress; lia.
            - vm_compute; reflexivity.
            - line_len.
            - line_bytes.
            - unfold zlength; cbn [length Z.of_nat]; lia.
            - clear - OB6; lia.
            - exact FC6. }
        cbv beta. intros [] d7 st7 ms7 PO7.
        destruct PO7 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR7 & fc7 & m7 & -> & FRM7 & Ed7 & MC7 & FRc7 & PR7 & MU7 & WM7).
        cbn [snd] in Ed7. subst d7. cbn [snd] in MC7. change (vnote_d_r2 true) with (vnote_d true) in *.
        set (ln1 := s"uncompress two=" ++ _ ++ _) in *.
        assert (LL1 : 1 <= zlength ln1 <= 239) by (subst ln1; line_len).
        pose proof (vnote_d_pcfeO true ln1 d6) as (P7 & F7 & O7).
        assert (DI7 : dinv (vnote_d true ln1 d6)) by (apply vnote_d_dinv; [clear - LL1; lia| clear - OB6; lia| exact DI6]).
        assert (MF7 : mf 6 d (vnote_d true ln1 d6)).
        { replace 6 with (5 + 1) by reflexivity. eapply mf_trans; [exact MF6| apply vnote_d_mf; [clear - LL1; lia| rewrite E6pc, E6fe; exact PC5]| lia| lia]. }
        set (d7 := vnote_d true ln1 d6) in *.
        assert (PR07 : presP F (W2u F) m m7) by (eapply presP_trans; [exact PR06| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR7]]).
        rewrite (ret_pc_even P_UC_RET_NOTE) by (unfold P_UC_RET_NOTE; cbn; lia).
        (* the note writes below SPF, in V and in stdout: the arm's own cells at m7 *)
        assert (DL7 : rw_cells psegs m7 (ac_sp F + 280) [C8 (Z_to_bv 64 dlen')]).
        { eapply rw_cells_transport; [exact DLC6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SH07 : rw_cells psegs m7 (ac_sp F + 264) [CB 8 h0]).
        { eapply rw_cells_transport; [exact SH06| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SH27 : rw_cells psegs m7 (ac_sp F + 288) [CB 232 h2]).
        { eapply rw_cells_transport; [exact SH26| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SL17 : rw_cells psegs m7 (ac_sp F + 1176) [CB 48 l1]).
        { eapply rw_cells_transport; [exact SL16| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SLW7 : rw_cells psegs m7 (ac_sp F + 1168) [C8 (Z_to_bv 64 n)]).
        { eapply rw_cells_transport; [exact SLW6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SOU7 : rw_cells psegs m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
        { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SOU6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (OUTB6 : bytes_at psegs m6 (A2 + 16) (to_bytes out)).
        { pose proof (rw_cells_bytes_at _ _ _ _ DST6) as X. cbn [cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes] in X.
          apply (proj1 (bytes_at_app _ _ _ _ _)) in X. destruct X as [X _]. exact X. }
        assert (OUTB7 : bytes_at psegs m7 (A2 + 16) (to_bytes out)).
        { eapply bytes_at_transport; [exact OUTB6| exact MU7|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF.
          clear - G1 G4 G5 CE AL ALO OL OB DLR. lia. }
        pose proof MC7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI7 & ST7 & _).
        assert (OB7 : d_out_bytes d7 + 239 < 2^63) by (subst d7; rewrite O7; clear - OB6 LL1; lia).
        assert (DLR' : 0 <= dlen' < 2^31) by (clear - DLR6 DLR; lia).
        (* ==== +0x2f80: rc != 0 or dlen' > 16384: the snez at +0x2fbc | else the report ==== *)
        apply implM_prefix'. unfold wz.
        eapply (ou2r_s3 _ (ac_sp F) rcv dlen' (A2 + 16) m7 FR7 fc7);
          [lia| lia| exact RCR| exact DLR'| clear - G1 G4 AH; lia| exact MEMI7| exact DL7| exact SOU7| |].
        * (* ===== no report: DSL_LIBERR (rc != 0) or DSL_OK with an over-long output ===== *)
          intros NRZ.
          destruct ((rcv =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
          { exfalso. apply andb_prop in CND. destruct CND as [CN1 CN2]. apply Z.eqb_eq in CN1. apply Z.leb_le in CN2.
            apply NRZ. split; [exact CN1| change (Z.of_N SC_OUT) with 16384 in CN2; exact CN2]. }
          apply evt_done. apply implMD_ret_bind17. apply implMD_ret. apply evt_done. cbn [fst snd].
          destruct (hn_band_of_partsU F m7 (Z_to_bv 64 dlen') h2 DL7 ltac:(replace (ac_sp F + P_S_OFF + 8) with (ac_sp F + 288) by (unfold P_S_OFF; lia); exact SH27)) as [hl7 HN7].
          destruct (loc_band_of_partsU F m7 (Z_to_bv 64 n) l1 SLW7 ltac:(replace (ac_sp F + P_LOCALS_OFF + 8) with (ac_sp F + 1176) by (unfold P_LOCALS_OFF; lia); exact SL17)) as [loc7 LC7].
          pose proof (pscratch_W2u F m m7 scr AOK SB0 PR07 (ex_intro _ h0 SH07) (ex_intro _ hl7 HN7) (ex_intro _ loc7 LC7)) as PSCR7.
          assert (PRA7 : presP F (winArmP F) m m7) by (eapply presP_weakenO; [exact (W2u_arm F)| exact PR07]).
          assert (AF7 : arm_frame d d7) by (eapply mf_arm_frame; [exact MF7| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
          assert (RCB : 0 <= rc_okZ rcv <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
          rewrite accountD_eq. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify. apply implMD_modify.
          destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 2%N d d7 m m7 st7 _ (rc_okZ rcv) AOK NOK NLE NSK RCB MC7 PSCR7 PRA7 DI7 AF7)
            as (WFC7 & V7' & MEMI7' & SP0 & SPB & PRM7 & TK).
          eapply (ou2r_s5 _ rcv m7 FR7 fc7); [exact RCR|].
          eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) _ FR7 fc7 WFC7 m7 2 (rc_okZ rcv)); [lia| exact RCB| exact V7'| exact PRM7| exact MEMI7'|].
          eapply TK. exact FRM7.
        * (* ===== rc = Z_OK, dlen' <= 16384: report "  out", keep(K_RAW, sc_out, dlen'), DSL_OK ===== *)
          intros R0 DLE. subst rcv.
          destruct ((0 =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
          2:{ exfalso. unfold Z_OK in CND. rewrite Z.eqb_refl in CND. cbn [andb] in CND. apply Z.leb_gt in CND.
              change (Z.of_N SC_OUT) with 16384 in CND. clear - CND DLE. lia. }
          apply evt_done. unfold P_UC_OUT.
          apply implMD_bind_assoc17.
          specialize (EDL6 eq_refl). subst dlen'.
          assert (OLR : 0 <= zlength out <= 16384) by lia.
          eapply implMD_bind.
          { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d7 st7 m7 _ (s"  out") out AddrP.a_target_run_54 (A2 + 16) 0 []).
              - exact AOK.
              - exact MC7.
              - apply rw_cells_nil17; lia.
              - cbn; lia.
              - exact A16.
              - unfold P_VNOTE_DEPTH_r2; lia.
              - vm_compute; reflexivity.
              - cbn; lia.
              - lia.
              - exact OB.
              - exact OUTB7.
              - clear - G1; lia.
              - clear - G1 G4 G5 AH OLR; zlen; lia.
              - exact OB7.
              - exact FRM7. }
          cbv beta. intros [] d8 st8 ms8 PO8.
          destruct PO8 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR8 & fc8 & m8 & -> & FRM8 & Ed8 & MC8 & FRc8 & PR8 & MU8 & WM8).
          cbn [snd] in Ed8. subst d8. cbn [snd] in MC8. change (vnote_d_r2 true) with (vnote_d true) in *.
          rewrite (ret_pc_even P_UC_RET_REP) by (unfold P_UC_RET_REP; cbn; lia).
          set (ln2 := firstn 239 (report_line (s"  out") 0 out)) in *.
          assert (LL2 : zlength ln2 <= 239) by (subst ln2; zlen; rewrite length_firstn; clear; lia).
          set (d8 := vnote_d true ln2 d7) in *.
          pose proof (vnote_d_pcfeO true ln2 d7) as (P8 & F8 & O8). fold d8 in P8, F8, O8.
          assert (DI8 : dinv d8) by (subst d8; apply vnote_d_dinv; [exact LL2| exact OB7| exact DI7]).
          assert (MF78 : mf 1 d7 d8) by (subst d8; apply vnote_d_mf; [exact LL2| subst d7; rewrite P7, F7, E6pc, E6fe; exact PC5]).
          assert (PR08 : presP F (W2u F) m m8) by (eapply presP_trans; [exact PR07| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR8]]).
          assert (DL8 : rw_cells psegs m8 (ac_sp F + 280) [C8 (Z_to_bv 64 (zlength out))]).
          { eapply rw_cells_transport; [exact DL7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SH08 : rw_cells psegs m8 (ac_sp F + 264) [CB 8 h0]).
          { eapply rw_cells_transport; [exact SH07| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SH28 : rw_cells psegs m8 (ac_sp F + 288) [CB 232 h2]).
          { eapply rw_cells_transport; [exact SH27| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SL18 : rw_cells psegs m8 (ac_sp F + 1176) [CB 48 l1]).
          { eapply rw_cells_transport; [exact SL17| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SLW8 : rw_cells psegs m8 (ac_sp F + 1168) [C8 (Z_to_bv 64 n)]).
          { eapply rw_cells_transport; [exact SLW7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SOU8 : rw_cells psegs m8 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
          { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SOU7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (OUTB8 : bytes_at psegs m8 (A2 + 16) (to_bytes out)).
          { eapply bytes_at_transport; [exact OUTB7| exact MU8|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF.
            clear - G1 G4 G5 CE AL ALO OLR. lia. }
          pose proof MC8 as (LA8 & LBL8 & errv8 & V8 & REL8 & WF8 & BAND8 & CH8 & SCR8 & HP8 & LR8 & AEF8 & SO8 & PAY8 & CFG8 & IB18 & IB28 & IB38 & ERR8 & UP8 & UR8 & MEMI8 & ST8 & AUX8).
          (* ==== +0x2fa8: keep(V, K_RAW, sc_out, dlen') ==== *)
          apply implM_prefix'. unfold wz.
          eapply (ou2r_s4 _ (ac_sp F) (zlength out) (A2 + 16) m8 FR8 fc8); [lia| lia| exact DLR'| clear - G1 G4 AH; lia| exact MEMI8| exact DL8| exact SOU8|].
          apply evt_done. unfold P_UC_RET_KEEP.
          (* sc_out's block at m8 *)
          pose proof SCR8 as (_ & _ & _ & _ & LA0'' & pp1 & pp2 & pp3 & pp4 & A1'' & A2'' & A3'' & A4'' & _ & _ & _ & ELA8 & SCC8 & _ & _ & _).
          pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC8) as [_ SCC8r]. cbn [cells_size csize Nat.add] in SCC8r.
          pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC8r) as [SO8' _].
          replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO8' by lia.
          assert (IN2L8 : In (pp2, A2'', 16400) (ac_lb F ++ LA8 ++ LBL8)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA8; apply in_or_app; right; inlst).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP8 IN2L8) as (X1 & X2 & X3 & X4 & X5). cbn in X1, X2, X3, X4, X5.
          assert (EA2 : A2'' = A2).
          { pose proof (rw_cells_C8_eqO _ _ _ _ SOU8 SO8') as E. apply (f_equal bv_unsigned) in E.
            rewrite !unsigned_lit in E by (clear - X1 X4 G1 G4 AH; lia). clear - E; lia. }
          subst A2''. clear X5.
          change (Z_to_bv 64 1) with (Z_to_bv 64 K_RAW).
          eapply implMD_bind.
          { eapply (keep_siteO_stmt_r2 F d8 st8 m8 _ LA8 LBL8 errv8 K_RAW out (A2 + 16) (pp2, A2, 16400));
              [ exact AOK | exact V8 | exact REL8 | exact WF8 | exact BAND8 | exact CH8 | exact SCR8 | exact HP8 | exact LR8 | exact AEF8 | exact SO8 | exact PAY8 | exact CFG8
              | exact IB18 | exact IB28 | exact IB38 | exact ERR8 | exact UP8 | exact UR8 | exact MEMI8 | exact AUX8 | exact ST8 | exact DI8
              | subst d8 d7; rewrite P8, F8, P7, F7, E6pc, E6fe; exact PC5
              | left; reflexivity | exact OB | clear - OLR; lia | exact OUTB8
              | apply in_or_app; right; apply in_or_app; left; rewrite ELA8; apply in_or_app; right; inlst
              | cbn [blk_addr fst snd]; lia
              | cbn [blk_addr blk_size fst snd]; clear - OLR; zlen; lia
              | vm_compute; reflexivity
              | exact FRM8 ]. }
          cbv beta. intros [] d9 st9 ms9 PO9.
          destruct PO9 as (ra9 & u0'' & u1'' & u2'' & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3'' & u4'' & u5'' & u6'' & FR9 & fc9 & m9 & c9 & -> & FRM9 & MC9 & PR9 & DI9 & MF9 & _).
          cbn [snd] in MC9, DI9, MF9.
          apply implMD_ret. apply evt_done. cbn [fst snd].
          assert (PR09 : presP F (W2u F) m m9) by (eapply presP_trans; [exact PR08| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR9]]).
          destruct (hn_band_of_partsU F m8 (Z_to_bv 64 (zlength out)) h2 DL8 ltac:(replace (ac_sp F + P_S_OFF + 8) with (ac_sp F + 288) by (unfold P_S_OFF; lia); exact SH28)) as [hl8 HN8].
          destruct (loc_band_of_partsU F m8 (Z_to_bv 64 n) l1 SLW8 ltac:(replace (ac_sp F + P_LOCALS_OFF + 8) with (ac_sp F + 1176) by (unfold P_LOCALS_OFF; lia); exact SL18)) as [loc8 LC8].
          assert (HN9 : rw_cells psegs m9 (ac_sp F + 280) [CB 240 hl8]).
          { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact HN8| exact PR9| lia| cbn; lia|].
            intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
          assert (SH09 : rw_cells psegs m9 (ac_sp F + 264) [CB 8 h0]).
          { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact SH08| exact PR9| lia| cbn; lia|].
            intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
          assert (LC9 : rw_cells psegs m9 (ac_sp F + 1168) [CB 56 loc8]).
          { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact LC8| exact PR9| lia| cbn; lia|].
            intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
          pose proof (pscratch_W2u F m m9 scr AOK SB0 PR09 (ex_intro _ h0 SH09) (ex_intro _ hl8 HN9) (ex_intro _ loc8 LC9)) as PSCR9.
          assert (PRA9 : presP F (winArmP F) m m9) by (eapply presP_weakenO; [exact (W2u_arm F)| exact PR09]).
          assert (MF79 : mf 1 d7 d9) by (replace 1 with (1 + 0) by reflexivity; eapply mf_trans; [exact MF78| exact MF9| lia| lia]).
          assert (MF09 : mf 7 d d9) by (replace 7 with (6 + 1) by reflexivity; eapply mf_trans; [exact MF7| exact MF79| lia| lia]).
          assert (AF9 : arm_frame d d9) by (eapply mf_arm_frame; [exact MF09| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
          assert (RCB0 : 0 <= rc_okZ 0 <= 2) by (unfold rc_okZ, Z_OK, DSL_OK; cbn; lia).
          rewrite accountD_eq. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify. apply implMD_modify.
          destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 2%N d d9 m m9 st9 c9 (rc_okZ 0) AOK NOK NLE NSK RCB0 MC9 PSCR9 PRA9 DI9 AF9)
            as (WFC9 & V9' & MEMI9' & SP0 & SPB & PRM9 & TK).
          rewrite (ret_pc_even P_UC_RET_KEEP) by (unfold P_UC_RET_KEEP; cbn; lia).
          eapply (ou2r_s5 _ 0 m9 FR9 fc9); [lia|].
          eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c9 FR9 fc9 WFC9 m9 2 (rc_okZ 0)); [lia| exact RCB0| exact V9'| exact PRM9| exact MEMI9'|].
          eapply TK. exact FRM9.
  Qed.


  (** uncompress2_tail: the two = 1 tail of uncompress_O (P_A02_proof.v 44d7f766 l.771-1106, from the zc post intro to the branch end) as a
      named lemma (RULING     ; the form of          /              for U_A02: the hypotheses the tail uses, in context order,
      with their context names; a let-bound name is a variable and its equation). Generated by             
                              (        ) from a Show dump; the tail text is verbatim. *)
  Lemma uncompress2_tail :
    forall (F : actxP)
      (d : DS)
      (st : PState)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s1 : word)
      (a1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (m : mem)
      (AOK : pactx_ok F)
      (scr : list byte)
      (SB0 : rw_cells psegs m (ac_sp F) [CB 80 scr])
      (h0 : list byte)
      (SH0 : rw_cells psegs m (ac_sp F + 264) [CB 8 h0])
      (hl : list byte)
      (loc : list byte)
      (NOK : d_n_ok d < d_budget d)
      (NLE : d_n_liberr d < d_budget d)
      (NSK : d_n_skip d < d_budget d)
      (NB0 : d_nbits d = 0)
      (P : list byte)
      (EP : P = to_bytes (d_prog d))
      (IB1 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB3 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (A16 : ac_sp F mod 16 = 0)
      (CE : ATOP <= ac_lo F)
      (ALO : ac_lo F + 65536 <= ac_sp F)
      (AAB : ac_sp F + 1328 <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (PKC : pk_cfg (ac_k F) = ac_cfg F)
      (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (PPOS : 0 < ac_pay F)
      (PTOP : ac_pay F + zlength (d_prog d) <= ATOP)
      (RM1 : d_pc d <= d_fe d)
      (RM2 : d_alloc_n d + 64 < 2 ^ 31)
      (RM3 : d_out_bytes d + 239 * 64 < 2 ^ 62)
      (T1 : zt_in_ok (d_t d) = true)
      (T2 : zt_out_ok (d_t d) = true)
      (T3 : zt_dict_ok (d_t d) = true)
      (T4 : zt_win_ok (d_t d) = true)
      (A1 : Z)
      (A2 : Z)
      (B1 : 0 < A1)
      (B2 : A1 mod 16 = 0)
      (B3 : 0 <= 8208)
      (B4 : A1 + 8208 <= ATOP)
      (B5 : A1 + 8208 <= 65536 \/ 446464 <= A1)
      (G1 : 0 < A2)
      (G2 : A2 mod 16 = 0)
      (G3 : 0 <= 16400)
      (G4 : A2 + 16400 <= ATOP)
      (G5 : A2 + 16400 <= 65536 \/ 446464 <= A2)
      (inb : list Z)
      (d3 : DS)
      (m3 : mem)
      (c3 : vmc)
      (MF03 : mf 0 d d3)
      (n : Z)
      (En : n = zlength inb)
      (ILEN : n <= 8192)
      (IBY : Forall (fun b : Z => 0 <= b < 256) inb)
      (MU3 : munch [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24); (ac_sp F + P_V_OFF + 168, ac_sp F + P_V_OFF + 176); (A1 + 16, A1 + 16 + 8192); (ac_sp F - 80, ac_sp F)] m m3)
      (WM3 : wmono psegs m m3)
      (PR03 : presP F (winVP F) m m3)
      (NR : 0 <= n <= 8192)
      (J3P : d_prog d3 = d_prog d)
      (J3C : d_cfg d3 = d_cfg d)
      (J3F : d_fe d3 = d_fe d)
      (J3H : d_h d3 = d_h d)
      (J3T : d_t d3 = d_t d)
      (J3A : d_arena d3 = d_arena d)
      (J3B : d_blocks d3 = d_blocks d)
      (J3S : d_sched32 d3 = d_sched32 d)
      (J3N : d_alloc_n d3 = d_alloc_n d)
      (J3OB : d_out_bytes d3 = d_out_bytes d)
      (J3OW : d_out_written d3 = d_out_written d)
      (J3DG : d_digest d3 = d_digest d)
      (J3TE : d_terse d3 = d_terse d)
      (LA3 : list block)
      (LBL3 : list block)
      (V3 : VAT psegs m3 (ac_sp F + P_V_OFF) c3)
      (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3)
      (WF3 : vm_wf d3)
      (BAND3 : PCONSTS_any F m3)
      (CH3 : arena_chain psegs m3 (mv_arena c3) (d_arena d3) LA3)
      (HP3 : RHEAP st (ac_lb F ++ LA3 ++ LBL3) m3)
      (LR3 : librep m3 d3 (pws c3) LA3 LBL3)
      (SO3 : stdout_file m3 (ps_so st))
      (PAY3 : bytes_at psegs m3 (ac_pay F) (to_bytes (d_prog d3)))
      (CFG3 : bytes_at psegs m3 (ac_cfg F) (to_bytes (d_cfg d3)))
      (IB13 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB23 : ac_cfg F + zlength (d_cfg d3) <= ac_pay F)
      (IB33 : ac_pay F + zlength (d_prog d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (UP3 : stdout_ptr_cells m3)
      (UR3 : prelro_cells0 m3)
      (PTOP3 : ac_pay F + zlength (d_prog d3) <= ATOP)
      (F31 : mv_prog c3 = ac_pay F)
      (F32 : mv_prog_len c3 = zlength (d_prog d3))
      (F33 : mv_pc c3 = d_pc d3)
      (F34 : mv_op_off c3 = d_op_off d3)
      (F35 : mv_frame_end c3 = d_fe d3)
      (F3rest : mv_cfg c3 = ac_cfg F /\ mv_cfg_len c3 = zlength (d_cfg d3) /\ mv_repeats c3 = d_repeats d3 /\ mv_terse c3 = zb (d_terse d3) /\ mv_step_max c3 = d_step_max d3 /\ mv_budget c3 = d_budget d3 /\ mv_steps c3 = d_steps d3 /\ mv_n_ok c3 = d_n_ok d3 /\ mv_n_liberr c3 = d_n_liberr d3 /\ mv_n_skip c3 = d_n_skip d3 /\ mv_saw_liberr c3 = zb (d_saw_liberr d3) /\ mv_last_rc c3 = d_last_rc d3 /\ mv_n_chk c3 = d_n_chk d3 /\ mv_n_fail c3 = d_n_fail d3 /\ mv_failed c3 = zb (d_failed d3) /\ mv_alloc_base c3 = d_alloc_base d3 /\ mv_out_bytes c3 = d_out_bytes d3 /\ mv_out_written c3 = d_out_written d3 /\ mv_digest c3 = d_digest d3 /\ mv_rng c3 = d_rng d3 /\ mv_live c3 = d_live d3 /\ hs_rel hp (d_h d3) (mv_h c3) /\ mv_bits c3 = d_bits d3 /\ mv_nbits c3 = d_nbits d3)
      (PC3 : d_pc d3 <= d_fe d3)
      (d4 : DS)
      (c4 : vmc)
      (Ec4 : c4 = set_pc c3 (u16_pc c3 P))
      (MF34 : mf 0 d3 d4)
      (PC4 : d_pc d4 <= d_fe d4)
      (d5 : DS)
      (KF5 : Z.b2z true = flag_val c4 P)
      (EF5 : flagD d4 = (true, d5))
      (c5 : vmc)
      (Ec5 : c5 = flag_vmc c4 P)
      (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5)
      (WF5 : vm_wf d5)
      (K4P : d_prog d4 = d_prog d3)
      (MF45 : mf 0 d4 d5)
      (DI5 : dinv d5)
      (dl : Z)
      (Edl : dl = u16_val c3 P mod 16385)
      (h2 : list byte)
      (Eh2 : h2 = firstn 232 (skipn 8 hl))
      (SH2 : rw_cells psegs m (ac_sp F + 288) [CB 232 h2])
      (l1 : list byte)
      (El1 : l1 = firstn 48 (skipn 8 loc))
      (SL1 : rw_cells psegs m (ac_sp F + 1168 + 8) [CB 48 l1])
      (T13 : zt_in_ok (d_t d3) = true)
      (T23 : zt_out_ok (d_t d3) = true)
      (T33 : zt_dict_ok (d_t d3) = true)
      (T43 : zt_win_ok (d_t d3) = true)
      (LA03 : list block)
      (p1' : bptr)
      (p2' : bptr)
      (p3' : bptr)
      (p4' : bptr)
      (A3' : Z)
      (A4' : Z)
      (j1' : list byte)
      (j2' : list byte)
      (j3' : list byte)
      (J13 : rw_cells psegs m3 (A1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) j1'])
      (ELA3 : LA3 = LA03 ++ [(p4', A4', 32784); (p3', A3', 32784); (p2', A2, 16400); (p1', A1, 8208)])
      (SCC3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))])
      (J33 : rw_cells psegs m3 (A3' + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) j3'])
      (IN1L3 : In (p1', A1, 8208) (ac_lb F ++ LA3 ++ LBL3))
      (IN2L3 : In (p2', A2, 16400) (ac_lb F ++ LA3 ++ LBL3))
      (B2' : A1 mod 16 = 0)
      (B1' : 0 < A1)
      (B3' : 0 <= 8208)
      (B5' : A1 + 8208 <= 65536 \/ 446464 <= A1)
      (B4' : A1 + 8208 <= ATOP)
      (G2' : A2 mod 16 = 0)
      (G1' : 0 < A2)
      (G3' : 0 <= 16400)
      (G5' : A2 + 16400 <= 65536 \/ 446464 <= A2)
      (G4' : A2 + 16400 <= ATOP)
      (D12 : A2 + 16400 <= A1 \/ A1 + 8208 <= A2)
      (m4 : mem)
      (MU34 : munch [(ac_sp F + 520 + 16, ac_sp F + 520 + 24)] m3 m4)
      (WM34 : wmono psegs m3 m4)
      (UB : 0 <= u16_val c3 P < 65536)
      (W45 : list (Z * Z))
      (EW45 : W45 = [(ac_sp F + 520 + 16, ac_sp F + 520 + 24); (ac_sp F + 520 + 576, ac_sp F + 520 + 584); (ac_sp F + 280, ac_sp F + 288); (ac_sp F + 1168, ac_sp F + 1176)])
      (m5 : mem)
      (FV1 : flag_val c4 P = 1)
      (V5 : VAT psegs m5 (ac_sp F + P_V_OFF) (flag_vmc c4 P))
      (MU45 : munch [(ac_sp F + 520 + 16, ac_sp F + 520 + 24); (ac_sp F + 520 + 576, ac_sp F + 520 + 584); (ac_sp F + 280, ac_sp F + 288); (ac_sp F + 1168, ac_sp F + 1176)] m4 m5)
      (WM45 : wmono psegs m4 m5)
      (E5P : d_prog d5 = d_prog d3)
      (E5C : d_cfg d5 = d_cfg d3)
      (E5F : d_fe d5 = d_fe d3)
      (E5H : d_h d5 = d_h d3)
      (E5T : d_t d5 = d_t d3)
      (E5A : d_arena d5 = d_arena d3)
      (E5B : d_blocks d5 = d_blocks d3)
      (E5S : d_sched32 d5 = d_sched32 d3)
      (E5N : d_alloc_n d5 = d_alloc_n d3)
      (E5OB : d_out_bytes d5 = d_out_bytes d3)
      (E5OW : d_out_written d5 = d_out_written d3)
      (E5DG : d_digest d5 = d_digest d3)
      (E5TE : d_terse d5 = d_terse d3)
      (DLR : 0 <= dl <= 16384)
      (E16384 : sum_nat [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil)))))))
      (DSThi : rw_cells psegs m5 (A2 + 16 + Z.of_nat (cells_size [CB (Z.to_nat dl) (firstn (Z.to_nat dl) j2')])) [CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))])
      (ALN5 : 0 <= d_alloc_n d5 < 2 ^ 31)
      (rcv : Z)
      (out : list Z)
      (dlen' : Z)
      (slen' : Z)
      (d6 : DS)
      (st6 : PState)
      (ms6 : machine_state)
      (PO : exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (junk' : list byte), ms6 = MS (mkR (Z_to_bv 64 P_UC_RET_UNC2) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 n) s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (flag_val c4 P)) (Z_to_bv 64 (Z.of_N 2)) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F)) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (pk_cfg_len (ac_k F))) (Z_to_bv 64 2) t3 t4 t5 t6) FR' (ret_pc (Z_to_bv 64 P_UC_RET_UNC2)) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RHEAP st6 (ac_lb F ++ LA3 ++ LBL3) m' /\ ps_so st6 = ps_so st /\ d6 = sd_alloc_n d5 (d_alloc_n d6) /\ d_alloc_n d5 <= d_alloc_n d6 <= d_alloc_n d5 + ZC_TICKS /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d6 /\ mem_inv psegs m' /\ stk psegs m' (ac_lo F) (bv_unsigned (Z_to_bv 64 (ac_sp F))) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' (ac_ab F) /\ zlength out <= dl /\ Forall (fun b : Z => 0 <= b < 256) out /\ rw_cells psegs m' (A2 + 16) [CB (length out) (to_bytes out); CB (Z.to_nat (dl - zlength out)) junk'] /\ rw_cells psegs m' (ac_sp F + 280) [C8 (Z_to_bv 64 dlen')] /\ (ac_sp F + 1168 <> 0 -> rw_cells psegs m' (ac_sp F + 1168) [C8 (Z_to_bv 64 slen')]) /\ rpres (ac_lb F ++ LA3 ++ LBL3) (bv_unsigned (Z_to_bv 64 (ac_sp F))) (zcX (A2 + 16) dl (ac_sp F + 280) (ac_sp F + 1168)) m5 m' /\ - 2 ^ 31 <= rcv < 2 ^ 31 /\ (rcv = 0 -> dlen' = zlength out) /\ 0 <= dlen' <= dl /\ 0 <= slen' < 2 ^ 64),
    implM psegs ((znote ps_so set_so_ps (s "uncompress two=" ++ sdecZ 1 ++ s " in=" ++ udecZ n ++ s " used=" ++ udecZ slen' ++ s " rc=" ++ sdecZ rcv ++ nl);;; (if (rcv =? Z_OK) && (dlen' <=? Z.of_N SC_OUT) then zreport ps_so set_so_ps (s "  out") rcv out;;; keepD raw_malloc raw_free K_RAW out else ret ());;; ret (rc_okZ rcv)) d6) st6 (fun (r : Z * DS) (st' : PState) (ms' : machine_state) => implM psegs (accountD (Z.of_N 2) r.1 r.2) st' (arm_postP librep hp F 2 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms') ms6.
  Proof.
    intros F d st t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m AOK scr SB0 h0 SH0 hl loc NOK NLE NSK NB0 P EP IB1 IB2 IB3 A16 CE ALO AAB AB47 PKC AL AH PPOS PTOP RM1 RM2 RM3 T1 T2 T3 T4 A1 A2 B1 B2 B3 B4 B5 G1 G2 G3 G4 G5 inb d3 m3 c3 MF03 n En ILEN IBY MU3 WM3 PR03 NR J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE LA3 LBL3 V3 REL3 WF3 BAND3 CH3 HP3 LR3 SO3 PAY3 CFG3 IB13 IB23 IB33 UP3 UR3 PTOP3 F31 F32 F33 F34 F35 F3rest PC3 d4 c4 Ec4 MF34 PC4 d5 KF5 EF5 c5 Ec5 REL5 WF5 K4P MF45 DI5 dl Edl h2 Eh2 SH2 l1 El1 SL1 T13 T23 T33 T43 LA03 p1' p2' p3' p4' A3' A4' j1' j2' j3' J13 ELA3 SCC3 J33 IN1L3 IN2L3 B2' B1' B3' B5' B4' G2' G1' G3' G5' G4' D12 m4 MU34 WM34 UB W45 EW45 m5 FV1 V5 MU45 WM45 E5P E5C E5F E5H E5T E5A E5B E5S E5N E5OB E5OW E5DG E5TE DLR E16384 DSThi ALN5 rcv out dlen' slen' d6 st6 ms6 PO.
    relet EP P. relet En n. relet Ec4 c4. relet Ec5 c5. relet Edl dl. relet Eh2 h2. relet El1 l1. relet EW45 W45.
        destruct PO as (w0 & w1 & w2 & y1 & y2 & y3 & y4 & y5' & y6' & y7' & w3 & w4 & w5 & w6 & FR6 & fc6 & m6 & errv6 & junk6 & -> & FC6 & HP6 & SO6 & ED6 & TK6 & AEF6 & MI6 & ST6 & ERR6 & AUX6
                        & OL & OB & DST6 & DLC6 & SLC6 & PR6 & RCR & EDL6 & DLR6 & SLR).
        rewrite ?unsigned_lit in ST6, PR6 by (clear - CE AL ALO AAB AB47; lia).
        specialize (SLC6 ltac:(clear - CE AL ALO AH; lia)).
        (* ---- the D-state after the call: the tick counter only ---- *)
        pose proof (sd_alloc_n_same d5 (d_alloc_n d6)) as X6. rewrite <- ED6 in X6.
        destruct X6 as (E6ar & E6h & E6t & E6bl & E6pg & E6cf & E6pc & E6fe & E6ob & E6te & E6ow & E6sc & E6lv & _).
        assert (W6 : vm_wf d6) by (rewrite ED6; apply sd_alloc_n_wf; [exact WF5| rewrite E5N, J3N in TK6; unfold ZC_TICKS in TK6; clear - TK6 ALN5 RM2 E5N J3N; lia]).
        assert (R6 : vm_rel hp (ac_pay F) (ac_cfg F) d6 c5) by (rewrite ED6; apply sd_alloc_n_rel; exact REL5).
        assert (DI6 : dinv d6) by (rewrite ED6; apply tick_dinv; [exact DI5| rewrite E5N, J3N in TK6; unfold ZC_TICKS in TK6; clear - TK6 ALN5 RM2 E5N J3N; lia]).
        assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (mf_pc _ _ _ MF45); pose proof (mf_fe _ _ _ MF45); lia).
        assert (MF6 : mf 5 d d6).
        { replace 5 with (0 + 0 + 0 + 5) by reflexivity.
          eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF03| exact MF34| lia| lia]| exact MF45| lia| lia]|
                            rewrite ED6; apply tick_mf; [exact PC5| unfold ZC_TICKS in TK6; clear - TK6; lia| lia]| lia| lia]. }
        assert (EAR5 : mv_arena c5 = mv_arena c3 /\ mv_h c5 = mv_h c3) by (subst c5 c4; unfold flag_vmc; vmcbn; split; reflexivity).
        destruct EAR5 as [EAR5 EHV5].
        (* ---- the footprint from m3: the head's munch, then the call's preservation ---- *)
        assert (MU35 : munch W45 m3 m5).
        { eapply munch_trans; [eapply munch_weaken; [| exact MU34]| exact MU45]. unfold sub_fp, W45. cbn [outside]. intros; lia. }
        assert (WM35 : wmono psegs m3 m5) by (eapply wmono_trans; [exact WM34| exact WM45]).
        set (S2 := [(A2 + 16, A2 + 16400)]).
        assert (TL2 : In (p2', A2, 16400) (scr_tail LA3)).
        { (unfold scr_tail; rewrite ELA3, length_app; cbn [length]; replace (length LA03 + 4 - 3)%nat with (length LA03 + 1)%nat by (clear - LA03; lia);
          rewrite skipn_app, skipn_all2 by (clear - LA03; lia); replace (length LA03 + 1 - length LA03)%nat with 1%nat by (clear - LA03; lia); inlst). }
        assert (SI2 : scr_ivs LA3 S2) by (intros iv [<-|[]]; exists (p2', A2, 16400); split; [exact TL2| cbn; lia]).
        assert (PR36 : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F + P_SAVES_OFF) (armXS (ac_lo F) (ac_sp F) S2) m3 m6).
        { eapply rpres_trans.
          - eapply (rpres_frameS st _ (ac_lo F) (ac_sp F) S2 W45 m3 m5 HP3 MU35 WM35); [| exact CE| clear - CE AL; lia].
            subst W45. unfold P_SAVES_OFF. repeat constructor; cbn; lia.
          - eapply rpres_weaken; [exact PR6| unfold P_SAVES_OFF; lia| intros b Hb; exact Hb|].
            unfold zcX, armXS, armX, S2, P_SAVES_OFF. intros a [X|[X|[[X0 X]|X]]].
            + left. right. left. exists (A2 + 16, A2 + 16400). split; [left; reflexivity| cbn; clear - X DLR; lia].
            + right. clear - X ALO; lia.
            + right. clear - X ALO; lia.
            + left. right. right. exact X. }
        (* ---- the facts at m6 (the call's writes: sc_out's first dl bytes, the dlen word, the tick counter) ---- *)
        Ltac zcx_out2 := unfold zcX, PAEF_BLOCK; intros aZ HaZ HXZ; destruct HXZ as [HXZ|[HXZ|[[HXZ0 HXZ]|HXZ]]].
        assert (V6 : VAT psegs m6 (ac_sp F + P_V_OFF) c5).
        { unfold VAT in *. eapply rpres_rw_cells; [exact PR6| exact V5| left; unfold P_V_OFF; clear - ALO; lia|].
          rewrite vcells_size. unfold P_V_OFF, VSIZE.
          zcx_out2; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia. }
        assert (SCC6 : rw_cells psegs m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]).
        { unfold PDSL_STATICS in *.
          assert (SCC5 : rw_cells psegs m5 (AddrP.d_dsl_alloc_armed + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]).
          { eapply rw_cells_transport; [exact SCC3| exact MU35| exact WM35| subst W45; cbn; clear - CE AL ALO AH; lia]. }
          eapply rpres_rw_cells; [exact PR6| exact SCC5| right; left; cbn; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia|].
          cbn. zcx_out2; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia. }
        assert (J16 : rw_cells psegs m6 (A1 + 16) [CB 8192 j1']).
        { assert (J15 : rw_cells psegs m5 (A1 + 16) [CB 8192 j1']).
          { eapply rw_cells_transport; [exact J13| exact MU35| exact WM35| rewrite cs8192O; subst W45; cbn; clear - B1 B4 CE AL ALO AH; lia]. }
          eapply rpres_rw_cells; [exact PR6| exact J15| right; right; exists (p1', A1, 8208); split; [exact IN1L3| rewrite cs8192O; cbn; lia]|].
          rewrite cs8192O. zcx_out2; clear - HaZ HXZ D12 B1 B2 B3 B4 B5 G1 G4 CE AL ALO AH DLR; lia. }
        assert (DSThi6 : rw_cells psegs m6 (A2 + 16 + Z.of_nat (cells_size [CB (Z.to_nat dl) (firstn (Z.to_nat dl) j2')]))
                           [CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))]).
        { eapply rpres_rw_cells; [exact PR6| exact DSThi| right; right; exists (p2', A2, 16400); split; [exact IN2L3| cbn; clear - DLR; lia]|].
          cbn [cells_size csize Nat.add]. zcx_out2; clear - HaZ HXZ DLR G1 G4 G5 CE AL ALO AH; lia. }
        assert (J36 : rw_cells psegs m6 (A3' + 16) [CB 32768 j3']).
        { assert (IN3L3 : In (p3', A3', 32784) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; inlst).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN3L3) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
          pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND.
          assert (NE32 : blk_id (p3', A3', 32784) <> blk_id (p2', A2, 16400)).
          { rewrite ELA3 in ND. replace (LA03 ++ [(p4', A4', 32784); (p3', A3', 32784); (p2', A2, 16400); (p1', A1, 8208)]) with ((LA03 ++ [(p4', A4', 32784); (p3', A3', 32784)]) ++ [(p2', A2, 16400); (p1', A1, 8208)]) in ND by (rewrite <- app_assoc; reflexivity).
            rewrite !map_app in ND. pose proof (nodup_mid _ _ _ _ ND) as ND2. rewrite <- !map_app in ND2.
            exact (nodup_map_split blk_id _ _ _ _ ND2 ltac:(apply in_or_app; right; right; left; reflexivity) (or_introl eq_refl)). }
          pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP3 IN3L3 IN2L3 NE32) as D23. cbn in D23.
          assert (J35 : rw_cells psegs m5 (A3' + 16) [CB 32768 j3']).
          { eapply rw_cells_transport; [exact J33| exact MU35| exact WM35| rewrite cs32768U; subst W45; cbn; clear - Y1 Y4 CE AL ALO AH; lia]. }
          eapply rpres_rw_cells; [exact PR6| exact J35| right; right; exists (p3', A3', 32784); split; [exact IN3L3| rewrite cs32768U; cbn; lia]|].
          rewrite cs32768U. zcx_out2; clear - HaZ HXZ D23 DLR Y1 Y4 Y5 G1 G4 CE AL ALO AH; lia. }
        assert (SCR6 : scratch_ok m6 d6 LA3).
        { unfold scratch_ok. rewrite E6t, E5T. split; [exact T13|]. split; [exact T23|]. split; [exact T33|]. split; [exact T43|].
          exists LA03, p1', p2', p3', p4', A1, A2, A3', A4', j1', (to_bytes out ++ junk6 ++ firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2')), j3'.
          split; [exact ELA3|]. split; [exact SCC6|]. split; [exact J16|].
          split; [| exact J36].
          cbn [cells_size csize Nat.add] in DSThi6. rewrite Nat.add_0_r in DSThi6.
          assert (DST6' : rw_cells psegs m6 (A2 + 16) ([] ++ [CB (length out) (to_bytes out); CB (Z.to_nat (dl - zlength out)) junk6;
                                                              CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))] ++ [])).
          { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_; _] _)). split; [exact DST6|]. cbn [cells_size csize Nat.add].
            replace (A2 + 16 + Z.of_nat (length out + (Z.to_nat (dl - zlength out) + 0))) with (A2 + 16 + Z.of_nat (Z.to_nat dl)) by (zlen; clear - OL OB DLR; lia).
            exact DSThi6. }
          cbn [app] in DST6'.
          pose proof (rw_cells_merge3 m6 (A2 + 16) _ _ _ _ _ _ DST6') as X.
          assert (E16384' : (length out + (Z.to_nat (dl - zlength out) + (Z.to_nat 16384 - Z.to_nat dl)))%nat = 16384%nat)
            by (transitivity (Z.to_nat 16384); [clear - OL OB DLR; zlen; lia| vm_compute; reflexivity]).
          rewrite E16384' in X. exact X. }
        assert (BAND6 : PCONSTS_any F m6).
        { (* r2: the constant band is two cells, band A (184 bytes @SPF+P_BAND_OFF) and the FNV prime (@SPF+P_PRIME_OFF) *)
          pose proof (pconsts_transport F m3 m5 W45 BAND3 MU35 WM35 ltac:(subst W45; unfold P_BAND_OFF; cbn; lia)
                        ltac:(subst W45; unfold P_PRIME_OFF; cbn; lia)) as (af5 & rp5 & PCA5 & PCB5).
          exists af5, rp5. unfold PCONSTS in *. split.
          - eapply rpres_rw_cells; [exact PR6| exact PCA5| left; unfold P_BAND_OFF; clear - ALO; lia|].
            rewrite const_cells_size. zcx_out2; cbn in HaZ; unfold P_BAND_OFF in HaZ; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia.
          - eapply rpres_rw_cells; [exact PR6| exact PCB5| left; unfold P_PRIME_OFF; clear - ALO; lia|].
            zcx_out2; cbn in HaZ; unfold P_PRIME_OFF in HaZ; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia. }
        assert (MC6 : MINVC F d6 st6 m6 c5).
        { eapply (minvc_close_libS librep hp LR_FRAME_S LR_VM
                    F d3 d6 st st6 m3 m6 S2 c3 c5 LA3 LBL3 errv6 (ac_sp F + P_SAVES_OFF));
            first [ exact V3 | exact REL3 | exact WF3 | exact CH3 | exact HP3 | exact LR3 | exact PAY3 | exact CFG3 | exact IB13 | exact IB23 | exact IB33
                  | exact UP3 | exact UR3 | exact SO3 | exact AOK | exact PR36 | exact SI2 | exact MI6 | exact ST6 | exact SO6 | exact HP6 | exact AEF6
                  | exact ERR6 | exact AUX6 | exact SCR6 | exact V6 | exact R6 | exact W6 | exact EAR5 | exact EHV5 | exact BAND6
                  | (rewrite E6ar; exact E5A) | (rewrite E6h; exact E5H) | (rewrite E6t; exact E5T) | (rewrite E6bl; exact E5B)
                  | (rewrite E6pg; exact E5P) | (rewrite E6cf; exact E5C) ]. }
        (* ---- the window from m to m6: the stage (V), the head's bands, the call ---- *)
        assert (PR3W : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F) (armXW F S2) m3 m6).
        { eapply rpres_trans.
          - eapply (rpres_of_munch st _ (ac_sp F) (ac_lo F) _ W45 m3 m5 HP3 MU35 WM35); [| exact CE| clear - CE AL; lia].
            subst W45. unfold armXW.
            unfold armX, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF.
            apply Forall_cons; [left; cbn; intros aZ HaZ; left; left; right; clear - HaZ; lia|].
            apply Forall_cons; [left; cbn; intros aZ HaZ; left; left; right; clear - HaZ; lia|].
            apply Forall_cons; [left; cbn; intros aZ HaZ; right; right; left; clear - HaZ; lia|].
            apply Forall_cons; [left; cbn; intros aZ HaZ; right; right; right; clear - HaZ; lia|].
            apply Forall_nil.
          - eapply rpres_weaken; [exact PR6| lia| intros b Hb; exact Hb|].
            unfold zcX, armXW, armX, S2. intros a [X|[X|[[X0 X]|X]]].
            + left. right. left. exists (A2 + 16, A2 + 16400). split; [left; reflexivity| cbn; clear - X DLR; lia].
            + right. right. left. unfold P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF in *; clear - X; lia.
            + right. right. right. unfold P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF in *; clear - X; lia.
            + left. right. right. exact X. }
        assert (PR06 : presP F (W2u F) m m6).
        { eapply presP_trans; [eapply presP_weakenO; [exact (winVP_W2u F)| exact PR03]|].
          exact (presP_armXW F st LA3 LBL3 m3 m6 S2 HP3 AOK PR3W SI2). }
        (* the hn + S band pieces, the slen word and the rest of the locals, sc_out's statics cell, at m6 *)
        assert (SH06 : rw_cells psegs m6 (ac_sp F + 264) [CB 8 h0]).
        { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_out2; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
          eapply rw_cells_transport; [| exact MU35| exact WM35| subst W45; cbn; lia].
          eapply rw_cells_transport; [exact SH0| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]. }
        assert (SH26 : rw_cells psegs m6 (ac_sp F + 288) [CB 232 h2]).
        { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_out2; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
          eapply rw_cells_transport; [| exact MU35| exact WM35| subst W45; cbn; lia].
          eapply rw_cells_transport; [exact SH2| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]. }
        assert (SL16 : rw_cells psegs m6 (ac_sp F + 1168 + 8) [CB 48 l1]).
        { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_out2; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
          eapply rw_cells_transport; [| exact MU35| exact WM35| subst W45; cbn; lia].
          eapply rw_cells_transport; [exact SL1| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]. }
        replace (ac_sp F + 1168 + 8) with (ac_sp F + 1176) in SL16 by lia.
        pose proof SLC6 as SLW6.
        assert (SOU6 : rw_cells psegs m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
        { pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC6) as [_ X]. cbn [cells_size csize Nat.add] in X.
          pose proof (proj1 (rw_cells_app psegs _ _ [_] _) X) as [Y _]. cbn [cells_size csize Nat.add] in Y.
          replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in Y by lia. exact Y. }
        (* ==== +0x2f5c: back from uncompress2: the note's arguments (used = slen', read back from SPF+1184); the note ==== *)
        rewrite (ret_pc_even P_UC_RET_UNC2) by (unfold P_UC_RET_UNC2; cbn; lia).
        apply implM_prefix'.
        eapply (ou2r_s2u2 _ (ac_sp F) slen' (Z_to_bv 64 n) (Z_to_bv 64 (flag_val c4 P)) (Z_to_bv 64 rcv) m6 FR6 fc6);
          [clear - CE AL ALO AH; lia| clear - AAB AB47; lia| exact SLR| exact MI6| exact SLW6|].
        apply evt_done.
        rewrite FV1.
        assert (OB6 : d_out_bytes d6 + 239 * 2 < 2^63) by (rewrite E6ob, E5OB, J3OB; clear - RM3; lia).
        assert (NR64 : 0 <= n < 2^64) by lia.
        assert (R00 : -2^31 <= 1 < 2^31) by lia.
        unfold P_UC_FMT.
        eapply implMD_bind.
        { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d6 st6 m6 c5 ZF_uncompress_two _ [PA_i 1; PA_lu n; PA_lu slen'; PA_i rcv] AddrP.a_target_run_65 [] []).
            - exact AOK.
            - exact MC6.
            - apply rw_cells_nil17; lia.
            - cbn; lia.
            - exact A16.
            - unfold P_VNOTE_DEPTH_r2; lia.
            - cbn [u64s map app]; apply bytes_at_nil; clear -ALO CE AL AAB AB47; lia.
            - vm_compute; reflexivity.
            - cbn [args_static_r2 arg_static_r2 app]; split; [li17 R00|]; split; [luU NR64|]; split; [luU SLR|]; split; [li17 RCR| exact I].
            - unfold nl; apply zline_uncompress; lia.
            - vm_compute; reflexivity.
            - line_len.
            - line_bytes.
            - unfold zlength; cbn [length Z.of_nat]; lia.
            - clear - OB6; lia.
            - exact FC6. }
        cbv beta. intros [] d7 st7 ms7 PO7.
        destruct PO7 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR7 & fc7 & m7 & -> & FRM7 & Ed7 & MC7 & FRc7 & PR7 & MU7 & WM7).
        cbn [snd] in Ed7. subst d7. cbn [snd] in MC7. change (vnote_d_r2 true) with (vnote_d true) in *.
        set (ln1 := s"uncompress two=" ++ _ ++ _) in *.
        assert (LL1 : 1 <= zlength ln1 <= 239) by (subst ln1; line_len).
        pose proof (vnote_d_pcfeO true ln1 d6) as (P7 & F7 & O7).
        assert (DI7 : dinv (vnote_d true ln1 d6)) by (apply vnote_d_dinv; [clear - LL1; lia| clear - OB6; lia| exact DI6]).
        assert (MF7 : mf 6 d (vnote_d true ln1 d6)).
        { replace 6 with (5 + 1) by reflexivity. eapply mf_trans; [exact MF6| apply vnote_d_mf; [clear - LL1; lia| rewrite E6pc, E6fe; exact PC5]| lia| lia]. }
        set (d7 := vnote_d true ln1 d6) in *.
        assert (PR07 : presP F (W2u F) m m7) by (eapply presP_trans; [exact PR06| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR7]]).
        rewrite (ret_pc_even P_UC_RET_NOTE) by (unfold P_UC_RET_NOTE; cbn; lia).
        (* the note writes below SPF, in V and in stdout: the arm's own cells at m7 *)
        assert (DL7 : rw_cells psegs m7 (ac_sp F + 280) [C8 (Z_to_bv 64 dlen')]).
        { eapply rw_cells_transport; [exact DLC6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SH07 : rw_cells psegs m7 (ac_sp F + 264) [CB 8 h0]).
        { eapply rw_cells_transport; [exact SH06| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SH27 : rw_cells psegs m7 (ac_sp F + 288) [CB 232 h2]).
        { eapply rw_cells_transport; [exact SH26| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SL17 : rw_cells psegs m7 (ac_sp F + 1176) [CB 48 l1]).
        { eapply rw_cells_transport; [exact SL16| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SLW7 : rw_cells psegs m7 (ac_sp F + 1168) [C8 (Z_to_bv 64 slen')]).
        { eapply rw_cells_transport; [exact SLW6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SOU7 : rw_cells psegs m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
        { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SOU6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (OUTB6 : bytes_at psegs m6 (A2 + 16) (to_bytes out)).
        { pose proof (rw_cells_bytes_at _ _ _ _ DST6) as X. cbn [cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes] in X.
          apply (proj1 (bytes_at_app _ _ _ _ _)) in X. destruct X as [X _]. exact X. }
        assert (OUTB7 : bytes_at psegs m7 (A2 + 16) (to_bytes out)).
        { eapply bytes_at_transport; [exact OUTB6| exact MU7|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF.
          clear - G1 G4 G5 CE AL ALO OL OB DLR. lia. }
        pose proof MC7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI7 & ST7 & _).
        assert (OB7 : d_out_bytes d7 + 239 < 2^63) by (subst d7; rewrite O7; clear - OB6 LL1; lia).
        assert (DLR' : 0 <= dlen' < 2^31) by (clear - DLR6 DLR; lia).
        (* ==== +0x2f80: rc != 0 or dlen' > 16384: the snez at +0x2fbc | else the report ==== *)
        apply implM_prefix'. unfold wz.
        eapply (ou2r_s3 _ (ac_sp F) rcv dlen' (A2 + 16) m7 FR7 fc7);
          [lia| lia| exact RCR| exact DLR'| clear - G1 G4 AH; lia| exact MEMI7| exact DL7| exact SOU7| |].
        * (* ===== no report: DSL_LIBERR (rc != 0) or DSL_OK with an over-long output ===== *)
          intros NRZ.
          destruct ((rcv =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
          { exfalso. apply andb_prop in CND. destruct CND as [CN1 CN2]. apply Z.eqb_eq in CN1. apply Z.leb_le in CN2.
            apply NRZ. split; [exact CN1| change (Z.of_N SC_OUT) with 16384 in CN2; exact CN2]. }
          apply evt_done. apply implMD_ret_bind17. apply implMD_ret. apply evt_done. cbn [fst snd].
          destruct (hn_band_of_partsU F m7 (Z_to_bv 64 dlen') h2 DL7 ltac:(replace (ac_sp F + P_S_OFF + 8) with (ac_sp F + 288) by (unfold P_S_OFF; lia); exact SH27)) as [hl7 HN7].
          destruct (loc_band_of_partsU F m7 (Z_to_bv 64 slen') l1 SLW7 ltac:(replace (ac_sp F + P_LOCALS_OFF + 8) with (ac_sp F + 1176) by (unfold P_LOCALS_OFF; lia); exact SL17)) as [loc7 LC7].
          pose proof (pscratch_W2u F m m7 scr AOK SB0 PR07 (ex_intro _ h0 SH07) (ex_intro _ hl7 HN7) (ex_intro _ loc7 LC7)) as PSCR7.
          assert (PRA7 : presP F (winArmP F) m m7) by (eapply presP_weakenO; [exact (W2u_arm F)| exact PR07]).
          assert (AF7 : arm_frame d d7) by (eapply mf_arm_frame; [exact MF7| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
          assert (RCB : 0 <= rc_okZ rcv <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
          rewrite accountD_eq. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify. apply implMD_modify.
          destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 2%N d d7 m m7 st7 _ (rc_okZ rcv) AOK NOK NLE NSK RCB MC7 PSCR7 PRA7 DI7 AF7)
            as (WFC7 & V7' & MEMI7' & SP0 & SPB & PRM7 & TK).
          eapply (ou2r_s5 _ rcv m7 FR7 fc7); [exact RCR|].
          eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) _ FR7 fc7 WFC7 m7 2 (rc_okZ rcv)); [lia| exact RCB| exact V7'| exact PRM7| exact MEMI7'|].
          eapply TK. exact FRM7.
        * (* ===== rc = Z_OK, dlen' <= 16384: report "  out", keep(K_RAW, sc_out, dlen'), DSL_OK ===== *)
          intros R0 DLE. subst rcv.
          destruct ((0 =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
          2:{ exfalso. unfold Z_OK in CND. rewrite Z.eqb_refl in CND. cbn [andb] in CND. apply Z.leb_gt in CND.
              change (Z.of_N SC_OUT) with 16384 in CND. clear - CND DLE. lia. }
          apply evt_done. unfold P_UC_OUT.
          apply implMD_bind_assoc17.
          specialize (EDL6 eq_refl). subst dlen'.
          assert (OLR : 0 <= zlength out <= 16384) by lia.
          eapply implMD_bind.
          { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d7 st7 m7 _ (s"  out") out AddrP.a_target_run_54 (A2 + 16) 0 []).
              - exact AOK.
              - exact MC7.
              - apply rw_cells_nil17; lia.
              - cbn; lia.
              - exact A16.
              - unfold P_VNOTE_DEPTH_r2; lia.
              - vm_compute; reflexivity.
              - cbn; lia.
              - lia.
              - exact OB.
              - exact OUTB7.
              - clear - G1; lia.
              - clear - G1 G4 G5 AH OLR; zlen; lia.
              - exact OB7.
              - exact FRM7. }
          cbv beta. intros [] d8 st8 ms8 PO8.
          destruct PO8 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR8 & fc8 & m8 & -> & FRM8 & Ed8 & MC8 & FRc8 & PR8 & MU8 & WM8).
          cbn [snd] in Ed8. subst d8. cbn [snd] in MC8. change (vnote_d_r2 true) with (vnote_d true) in *.
          rewrite (ret_pc_even P_UC_RET_REP) by (unfold P_UC_RET_REP; cbn; lia).
          set (ln2 := firstn 239 (report_line (s"  out") 0 out)) in *.
          assert (LL2 : zlength ln2 <= 239) by (subst ln2; zlen; rewrite length_firstn; clear; lia).
          set (d8 := vnote_d true ln2 d7) in *.
          pose proof (vnote_d_pcfeO true ln2 d7) as (P8 & F8 & O8). fold d8 in P8, F8, O8.
          assert (DI8 : dinv d8) by (subst d8; apply vnote_d_dinv; [exact LL2| exact OB7| exact DI7]).
          assert (MF78 : mf 1 d7 d8) by (subst d8; apply vnote_d_mf; [exact LL2| subst d7; rewrite P7, F7, E6pc, E6fe; exact PC5]).
          assert (PR08 : presP F (W2u F) m m8) by (eapply presP_trans; [exact PR07| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR8]]).
          assert (DL8 : rw_cells psegs m8 (ac_sp F + 280) [C8 (Z_to_bv 64 (zlength out))]).
          { eapply rw_cells_transport; [exact DL7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SH08 : rw_cells psegs m8 (ac_sp F + 264) [CB 8 h0]).
          { eapply rw_cells_transport; [exact SH07| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SH28 : rw_cells psegs m8 (ac_sp F + 288) [CB 232 h2]).
          { eapply rw_cells_transport; [exact SH27| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SL18 : rw_cells psegs m8 (ac_sp F + 1176) [CB 48 l1]).
          { eapply rw_cells_transport; [exact SL17| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SLW8 : rw_cells psegs m8 (ac_sp F + 1168) [C8 (Z_to_bv 64 slen')]).
          { eapply rw_cells_transport; [exact SLW7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SOU8 : rw_cells psegs m8 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
          { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SOU7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (OUTB8 : bytes_at psegs m8 (A2 + 16) (to_bytes out)).
          { eapply bytes_at_transport; [exact OUTB7| exact MU8|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF.
            clear - G1 G4 G5 CE AL ALO OLR. lia. }
          pose proof MC8 as (LA8 & LBL8 & errv8 & V8 & REL8 & WF8 & BAND8 & CH8 & SCR8 & HP8 & LR8 & AEF8 & SO8 & PAY8 & CFG8 & IB18 & IB28 & IB38 & ERR8 & UP8 & UR8 & MEMI8 & ST8 & AUX8).
          (* ==== +0x2fa8: keep(V, K_RAW, sc_out, dlen') ==== *)
          apply implM_prefix'. unfold wz.
          eapply (ou2r_s4 _ (ac_sp F) (zlength out) (A2 + 16) m8 FR8 fc8); [lia| lia| exact DLR'| clear - G1 G4 AH; lia| exact MEMI8| exact DL8| exact SOU8|].
          apply evt_done. unfold P_UC_RET_KEEP.
          (* sc_out's block at m8 *)
          pose proof SCR8 as (_ & _ & _ & _ & LA0'' & pp1 & pp2 & pp3 & pp4 & A1'' & A2'' & A3'' & A4'' & _ & _ & _ & ELA8 & SCC8 & _ & _ & _).
          pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC8) as [_ SCC8r]. cbn [cells_size csize Nat.add] in SCC8r.
          pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC8r) as [SO8' _].
          replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO8' by lia.
          assert (IN2L8 : In (pp2, A2'', 16400) (ac_lb F ++ LA8 ++ LBL8)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA8; apply in_or_app; right; inlst).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP8 IN2L8) as (X1 & X2 & X3 & X4 & X5). cbn in X1, X2, X3, X4, X5.
          assert (EA2 : A2'' = A2).
          { pose proof (rw_cells_C8_eqO _ _ _ _ SOU8 SO8') as E. apply (f_equal bv_unsigned) in E.
            rewrite !unsigned_lit in E by (clear - X1 X4 G1 G4 AH; lia). clear - E; lia. }
          subst A2''. clear X5.
          change (Z_to_bv 64 1) with (Z_to_bv 64 K_RAW).
          eapply implMD_bind.
          { eapply (keep_siteO_stmt_r2 F d8 st8 m8 _ LA8 LBL8 errv8 K_RAW out (A2 + 16) (pp2, A2, 16400));
              [ exact AOK | exact V8 | exact REL8 | exact WF8 | exact BAND8 | exact CH8 | exact SCR8 | exact HP8 | exact LR8 | exact AEF8 | exact SO8 | exact PAY8 | exact CFG8
              | exact IB18 | exact IB28 | exact IB38 | exact ERR8 | exact UP8 | exact UR8 | exact MEMI8 | exact AUX8 | exact ST8 | exact DI8
              | subst d8 d7; rewrite P8, F8, P7, F7, E6pc, E6fe; exact PC5
              | left; reflexivity | exact OB | clear - OLR; lia | exact OUTB8
              | apply in_or_app; right; apply in_or_app; left; rewrite ELA8; apply in_or_app; right; inlst
              | cbn [blk_addr fst snd]; lia
              | cbn [blk_addr blk_size fst snd]; clear - OLR; zlen; lia
              | vm_compute; reflexivity
              | exact FRM8 ]. }
          cbv beta. intros [] d9 st9 ms9 PO9.
          destruct PO9 as (ra9 & u0'' & u1'' & u2'' & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3'' & u4'' & u5'' & u6'' & FR9 & fc9 & m9 & c9 & -> & FRM9 & MC9 & PR9 & DI9 & MF9 & _).
          cbn [snd] in MC9, DI9, MF9.
          apply implMD_ret. apply evt_done. cbn [fst snd].
          assert (PR09 : presP F (W2u F) m m9) by (eapply presP_trans; [exact PR08| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR9]]).
          destruct (hn_band_of_partsU F m8 (Z_to_bv 64 (zlength out)) h2 DL8 ltac:(replace (ac_sp F + P_S_OFF + 8) with (ac_sp F + 288) by (unfold P_S_OFF; lia); exact SH28)) as [hl8 HN8].
          destruct (loc_band_of_partsU F m8 (Z_to_bv 64 slen') l1 SLW8 ltac:(replace (ac_sp F + P_LOCALS_OFF + 8) with (ac_sp F + 1176) by (unfold P_LOCALS_OFF; lia); exact SL18)) as [loc8 LC8].
          assert (HN9 : rw_cells psegs m9 (ac_sp F + 280) [CB 240 hl8]).
          { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact HN8| exact PR9| lia| cbn; lia|].
            intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
          assert (SH09 : rw_cells psegs m9 (ac_sp F + 264) [CB 8 h0]).
          { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact SH08| exact PR9| lia| cbn; lia|].
            intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
          assert (LC9 : rw_cells psegs m9 (ac_sp F + 1168) [CB 56 loc8]).
          { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact LC8| exact PR9| lia| cbn; lia|].
            intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
          pose proof (pscratch_W2u F m m9 scr AOK SB0 PR09 (ex_intro _ h0 SH09) (ex_intro _ hl8 HN9) (ex_intro _ loc8 LC9)) as PSCR9.
          assert (PRA9 : presP F (winArmP F) m m9) by (eapply presP_weakenO; [exact (W2u_arm F)| exact PR09]).
          assert (MF79 : mf 1 d7 d9) by (replace 1 with (1 + 0) by reflexivity; eapply mf_trans; [exact MF78| exact MF9| lia| lia]).
          assert (MF09 : mf 7 d d9) by (replace 7 with (6 + 1) by reflexivity; eapply mf_trans; [exact MF7| exact MF79| lia| lia]).
          assert (AF9 : arm_frame d d9) by (eapply mf_arm_frame; [exact MF09| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
          assert (RCB0 : 0 <= rc_okZ 0 <= 2) by (unfold rc_okZ, Z_OK, DSL_OK; cbn; lia).
          rewrite accountD_eq. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify. apply implMD_modify.
          destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 2%N d d9 m m9 st9 c9 (rc_okZ 0) AOK NOK NLE NSK RCB0 MC9 PSCR9 PRA9 DI9 AF9)
            as (WFC9 & V9' & MEMI9' & SP0 & SPB & PRM9 & TK).
          rewrite (ret_pc_even P_UC_RET_KEEP) by (unfold P_UC_RET_KEEP; cbn; lia).
          eapply (ou2r_s5 _ 0 m9 FR9 fc9); [lia|].
          eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c9 FR9 fc9 WFC9 m9 2 (rc_okZ 0)); [lia| exact RCB0| exact V9'| exact PRM9| exact MEMI9'|].
          eapply TK. exact FRM9.
  Qed.


  Theorem uncompress_O : @arm_stmtP rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp 2%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    (* ---- open the invariant and the scratch bands ---- *)
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    destruct PSCR as ((scr & SB0) & (h0 & SH0) & (hl & SB1) & (loc & SB2)). unfold P_HN_OFF, P_S_OFF, P_LOCALS_OFF in SH0, SB1, SB2.
    (* the scratch blocks: sc_in (A1), sc_out (A2) *)
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; inlst).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; inlst).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (B1 & B2 & B3 & B4 & B5). cbn in B1, B2, B3, B4, B5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2L) as (G1 & G2 & G3 & G4 & G5). cbn in G1, G2, G3, G4, G5.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC) as [SI0 SCCr]. cbn [cells_size csize Nat.add] in SCCr.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCCr) as [SO0 _]. cbn [cells_size csize Nat.add] in SO0.
    replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO0 by lia.
    clear SCCr.
    (* ---- the model: split off the accounting; the arm's own step is op_uncompress ---- *)
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 2%N d) with (zstepD 2%N d).
    rewrite Z2. unfold ZArmsGen.op_uncompress.
    unfold arm_regsP. rewrite <- P_UC_ENTRY_arm. unfold wz in *.
    (* ==== t <- zget: both scratch buffers present ==== *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_fr_lib.implMD_pure_bind.
    cbn [fst snd]. rewrite T1, T2. cbn [negb andb].
    (* ==== +0x92c: the two NULL tests (never taken: sc_in / sc_out point into the arena), stage_bytes's call ==== *)
    apply implM_prefix'.
    eapply (ou2r_s0 _ (ac_sp F) (A1 + 16) (A2 + 16) m FR fc);
      [lia| lia| clear - B1 B4 AH; lia| clear - G1 G4 AH; lia| exact MEMI| exact SI0| exact SO0| | |].
    - intros Z0. exfalso. clear - Z0 B1. lia.
    - intros _ Z0. exfalso. clear - Z0 G1. lia.
    - intros _ _. apply evt_done.
      (* ==== inb <- stage SC_IN K_ZBUF (the r2 stage site stage_siteP_stmt_r2, sp = SPF) ==== *)
      eapply implMD_bind.
      { eapply (stage_siteP_stmt_r2 F d st m c (ac_sp F) (A1 + 16) 0%nat K_ZBUF FR fc);
          [ exact AOK | exact MI | exact DI | lia
          | replace (PDSL_STATICS + 8 + 8 * Z.of_nat 0) with (PDSL_STATICS + 8) by lia; exact SI0
          | clear - B1 B4 AH; lia | right; reflexivity
          | unfold STAGE_DEPTHP; clear - ALO; lia | lia
          | clear - A16; Z.div_mod_to_equations; lia ]. }
      cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_post in PO3. cbv beta iota in PO3.
      destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m3 & c3 & -> & -> & MC3 & EH3 & EA3 & K03 & MF03 & DI3
                       & ILEN & IBY & SRCB3 & MU3 & WM3 & PR03).
      rewrite (ret_pc_even P_UC_RET_STAGE) by (unfold P_UC_RET_STAGE; cbn; lia).
      change (Z.of_N (scr_cap 0)) with 8192 in ILEN, MU3.
      unfold STAGE_DEPTHP in MU3.
      set (n := zlength inb) in *.
      assert (NR : 0 <= n <= 8192) by (subst n; pose proof (zlength_nonneg' inb); zlen; lia).
      pose proof K03 as (J3P & J3C & J3F & J3H & J3T & J3A & J3B & J3S & J3N & J3OB & J3OW & J3DG & J3TE).
      (* ---- re-open at m3 ---- *)
      pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
      pose proof (u8_pre_ofA hp F d3 st m3 c3 LA3 LBL3 AOK V3 REL3 WF3 CH3 HP3 IB13 IB23 IB33) as (WFC3 & PRE3 & _ & PTOP3).
      pose proof REL3 as (F31 & F32 & F33 & F34 & F35 & F3rest).
      set (P := to_bytes (d_prog d)) in *.
      assert (PB3 : u8ro psegs m3 (mv_prog c3) P).
      { rewrite F31. unfold u8ro. subst P. rewrite <- J3P. exact PAY3. }
      assert (PRE3' : u8_pre (ac_sp F + 520) c3 P) by (subst P; rewrite <- J3P; exact PRE3).
      assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF03); pose proof (mf_fe _ _ _ MF03); lia).
      assert (FOK3 : flag_ok c3).
      { pose proof REL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
        pose proof (vw_bits _ WF3) as RB. pose proof (vw_nbits _ WF3) as RNB. unfold flag_ok. rewrite EB, ENB. lia. }
      (* ==== dl <- dsl_bounded Lz SC_OUT ;; two <- dsl_flag (the model) ==== *)
      eapply (implMD_run_bind _ (boundedD SC_OUT)); [intros st0; apply dsl_bounded_run|]. cbv beta zeta.
      pose proof (bounded_sim hp (ac_pay F) (ac_cfg F) SC_OUT d3 c3 REL3 WF3) as (BB & REL4 & WF4 & K34).
      rewrite J3P in BB, REL4. fold P in BB, REL4.
      destruct (boundedD SC_OUT d3) as [dlN d4] eqn:EB4. cbn [fst snd] in BB, REL4, WF4, K34 |- *.
      set (c4 := set_pc c3 (u16_pc c3 P)) in *.
      pose proof (boundedD_prstep SC_OUT d3) as PS4. rewrite EB4 in PS4. cbn [snd] in PS4.
      pose proof (prstep_mf _ _ PS4 PC3) as MF34.
      assert (PC4 : d_pc d4 <= d_fe d4) by (pose proof (mf_pc _ _ _ MF34); pose proof (mf_fe _ _ _ MF34); lia).
      pose proof (prstep_dinv _ _ PS4 PC3 DI3) as DI4.
      eapply (implMD_run_bind OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_model.flagD);
        [intros st0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_model.dsl_flag_run|].
      pose proof (flag_sim hp (ac_pay F) (ac_cfg F) d4 c4 REL4 WF4) as (KF5 & REL5 & WF5 & K45).
      pose proof K34 as (K4P & _). rewrite K4P, J3P in KF5, REL5. fold P in KF5, REL5.
      pose proof (flagD_mf d4 PC4) as MF45. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_model.flagD_dinv d4 DI4) as DI5.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_model.flagD d4) as [two d5] eqn:EF5. cbn [fst snd] in KF5, REL5, WF5, K45, MF45, DI5 |- *.
      set (c5 := flag_vmc c4 P) in *.
      assert (EDL : Z.of_N dlN = u16_val c3 P mod 16385) by (rewrite BB; unfold bounded_val, cap_clamp; reflexivity).
      assert (FOK4 : flag_ok c4) by (subst c4; unfold flag_ok in *; vmcbn; exact FOK3).
      pose proof (u16_pre_next (ac_sp F + 520) c3 P PRE3') as PRE4. fold c4 in PRE4.
      (* r2: the dlen word SPF+280 opens the line band [SPF+280, SPF+520), the slen word SPF+1168 opens the locals band; the hn
         word SPF+264 is its own band (SH0, h0), untouched by arm 2; all carried from m *)
      pose proof (rw_cells_split_CB psegs m (ac_sp F + 280) [] 240 hl [] [8; 232]%nat SB1 ltac:(reflexivity)) as SBs.
      cbn [mk_CB_cells app] in SBs.
      lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?b :: CB 232 ?cc :: _) => set (h1 := b) in SBs; set (h2 := cc) in SBs end.
      pose proof (rw_cells_cb_words m (ac_sp F + 280) [] 1 h1 [CB 232 h2] SBs) as SBw.
      cbn [zcells zjunks app map firstn skipn] in SBw. clear SBs.
      set (w296 := zjunk _) in SBw.
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBw) as [DLW SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
      replace (ac_sp F + 280 + 8) with (ac_sp F + 288) in SH2 by lia.
      clear SBw.
      pose proof (rw_cells_split_CB psegs m (ac_sp F + 1168) [] 56 loc [] [8; 48]%nat SB2 ltac:(reflexivity)) as SLs.
      cbn [mk_CB_cells app] in SLs.
      lazymatch type of SLs with rw_cells _ _ _ (CB 8 ?a :: CB 48 ?b :: _) => set (l0 := a) in SLs; set (l1 := b) in SLs end.
      pose proof (rw_cells_cb_words m (ac_sp F + 1168) [] 1 l0 [CB 48 l1] SLs) as SLw.
      cbn [zcells zjunks app map firstn skipn] in SLw. clear SLs.
      set (w1184 := zjunk _) in SLw.
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SLw) as [SLW SL1]. cbn [cells_size csize Nat.add] in SL1. change (Z.of_nat 8) with 8 in SL1.
      clear SLw.
      assert (DLW3 : rw_cells psegs m3 (ac_sp F + 280) [C8 (Z_to_bv 64 w296)]).
      { eapply rw_cells_transport; [exact DLW| exact MU3| exact WM3|]. unfold P_V_OFF. cbn. clear - B1 B4 CE ALO AL AH. lia. }
      assert (SLW3 : rw_cells psegs m3 (ac_sp F + 1168) [C8 (Z_to_bv 64 w1184)]).
      { eapply rw_cells_transport; [exact SLW| exact MU3| exact WM3|]. unfold P_V_OFF. cbn. clear - B1 B4 CE ALO AL AH. lia. }
      assert (SIN3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [exact SI0| exact MU3| exact WM3|]. unfold P_V_OFF, PDSL_STATICS. cbn. clear - B1 B2 B3 B4 B5 CE ALO AL AH. lia. }
      assert (SOU3 : rw_cells psegs m3 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply rw_cells_transport; [exact SO0| exact MU3| exact WM3|]. unfold P_V_OFF, PDSL_STATICS. cbn. clear - B1 B2 B3 B4 B5 CE ALO AL AH. lia. }
      (* the scratch blocks as m3's invariant names them: the same sc_in / sc_out payloads (the statics' cells) *)
      pose proof SCR3 as (T13 & T23 & T33 & T43 & LA03 & p1' & p2' & p3' & p4' & A1' & A2' & A3' & A4' & j1' & j2' & j3' & ELA3 & SCC3 & J13 & J23 & J33).
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC3) as [SI3' SCC3r]. cbn [cells_size csize Nat.add] in SCC3r.
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC3r) as [SO3' _]. cbn [cells_size csize Nat.add] in SO3'.
      replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO3' by lia. clear SCC3r.
      assert (IN1L3 : In (p1', A1', 8208) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; inlst).
      assert (IN2L3 : In (p2', A2', 16400) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; inlst).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN1L3) as (B1' & B2' & B3' & B4' & B5'). cbn in B1', B2', B3', B4', B5'.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN2L3) as (G1' & G2' & G3' & G4' & G5'). cbn in G1', G2', G3', G4', G5'.
      assert (A1E : A1' = A1).
      { pose proof (rw_cells_C8_lit_eq _ _ _ _ SIN3 SI3' ltac:(clear - B1 B4 AH; lia) ltac:(clear - B1' B4' AH; lia)) as EA. lia. }
      assert (A2E : A2' = A2).
      { pose proof (rw_cells_C8_lit_eq _ _ _ _ SOU3 SO3' ltac:(clear - G1 G4 AH; lia) ltac:(clear - G1' G4' AH; lia)) as EA. lia. }
      subst A1' A2'. clear SI3' SO3'.
      pose proof (scr_last_sep st (ac_lb F) LA3 LBL3 LA03 m3 _ _ _ _ _ HP3 ELA3 ltac:(apply in_or_app; right; right; right; left; reflexivity)) as D12. cbn in D12.
      (* ==== +0x958: the u16 inline ==== *)
      apply implM_prefix'. unfold wz.
      eapply (ou2r_s1 _ (ac_sp F) n c3 P m3 FR fc);
        [lia| lia| lia| unfold P_V_OFF in V3; exact V3| exact PB3| exact MEMI3| exact PRE3'
        | rewrite F31, F32; clear - PTOP3 CE ALO AL; unfold zlength in *; lia |].
      intros m4 z11' z12' z13' EZ11 EZ12 V4 PB4 MI4 MU34 WM34. subst z11' z12'. fold c4 in V4.
      assert (DLW4 : rw_cells psegs m4 (ac_sp F + 280) [C8 (Z_to_bv 64 w296)]) by (eapply rw_cells_transport; [exact DLW3| exact MU34| exact WM34| cbn; lia]).
      assert (SLW4 : rw_cells psegs m4 (ac_sp F + 1168) [C8 (Z_to_bv 64 w1184)]) by (eapply rw_cells_transport; [exact SLW3| exact MU34| exact WM34| cbn; lia]).
      assert (SIN4 : rw_cells psegs m4 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [exact SIN3| exact MU34| exact WM34|]. unfold PDSL_STATICS. cbn. clear - CE ALO AL AH. lia. }
      assert (SOU4 : rw_cells psegs m4 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply rw_cells_transport; [exact SOU3| exact MU34| exact WM34|]. unfold PDSL_STATICS. cbn. clear - CE ALO AL AH. lia. }
      pose proof (u16_bounds (mv_frame_end c3) P (mv_pc c3) ltac:(destruct PRE3' as (_ & _ & _ & _ & _ & X & _); exact X)) as [UB _].
      fold (u16_val c3 P) in UB.
      (* ---- the facts the library call needs, at any m5 the head's last segment leaves (its stores: V's cursor, bits and
              nbits words, the dlen and slen words) ---- *)
      assert (IN1 : In (p1', A1, 8208) LA3) by (rewrite ELA3; apply in_or_app; right; inlst).
      assert (PAD0 : bytes_at psegs m3 (A1 + 16 - 4) (to_bytes [0; 0; 0; 0])).
      { destruct (arena_chain_cellU _ _ _ _ _ _ _ CH3 IN1) as (nx & CC).
        pose proof (proj1 (rw_cells_app psegs m3 A1 [C8 (Z_to_bv 64 nx)] [C8 (Z_to_bv 64 8208)]) CC) as [_ CS2].
        change (Z.of_nat (cells_size [C8 (Z_to_bv 64 nx)])) with 8 in CS2.
        pose proof (rw_cells_bytes_at _ _ _ _ CS2) as ZB2.
        replace (cells_bytes [C8 (Z_to_bv 64 8208)]) with (to_bytes [16; 32; 0; 0] ++ to_bytes [0; 0; 0; 0]) in ZB2
          by (vm_compute; repeat first [apply bv_eq; vm_compute; reflexivity | f_equal]).
        apply bytes_at_app in ZB2. destruct ZB2 as [_ ZB2].
        replace (A1 + 8 + Z.of_nat (length (to_bytes [16; 32; 0; 0]))) with (A1 + 16 - 4) in ZB2 by (cbn; clear; lia).
        exact ZB2. }
      set (W45 := [(ac_sp F + 520 + 16, ac_sp F + 520 + 24); (ac_sp F + 520 + 576, ac_sp F + 520 + 584); (ac_sp F + 280, ac_sp F + 288);
                   (ac_sp F + 1168, ac_sp F + 1176)]).
      assert (SI0' : scr_ivs LA3 []) by (intros iv []).
      assert (M5F : forall m5, munch W45 m4 m5 -> wmono psegs m4 m5 ->
                 RHEAP st (ac_lb F ++ LA3 ++ LBL3) m5 /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m5 d3 /\ rw_cells psegs m5 RERRNO [C4 errv3]
                 /\ rauxv_ok m5 (ac_ab F) /\ stk psegs m5 (ac_lo F) (ac_sp F) /\ prelro_cells0 m5
                 /\ bytes_at psegs m5 (A1 + 16) (to_bytes inb) /\ bytes_at psegs m5 (A1 + 16 - 4) (to_bytes [0; 0; 0; 0])
                 /\ rw_cells psegs m5 (A2 + 16) [CB 16384 j2']).
      { intros m5 MU45 WM45.
        assert (MU35 : munch W45 m3 m5).
        { eapply munch_trans; [eapply munch_weaken; [| exact MU34]| exact MU45]. unfold sub_fp, W45. cbn [outside]. intros; lia. }
        assert (WM35 : wmono psegs m3 m5) by (eapply wmono_trans; [exact WM34| exact WM45]).
        assert (WA35 : warm W45 (ac_lo F) (ac_sp F + 1224) []).
        { subst W45. apply warm_cons_stk; [lia| lia|]. apply warm_cons_stk; [lia| lia|]. apply warm_cons_stk; [lia| lia|].
          apply warm_cons_stk; [lia| lia|]. apply warm_nil. }
        split; [exact (RHEAP_frame_arm W45 (ac_lo F) (ac_sp F + 1224) [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35)|].
        split; [exact (aef_cells_frame_arm W45 (ac_lo F) (ac_sp F + 1224) [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35 d3 AEF3)|].
        split; [exact (errno_frame_arm W45 (ac_lo F) (ac_sp F + 1224) [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35 errv3 ERR3)|].
        split; [exact (rauxv_ok_frame_arm W45 (ac_lo F) (ac_sp F + 1224) [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35 (ac_ab F) ltac:(lia) AUX3)|].
        split; [eapply stk_transport_disjoint; [exact ST3| exact MU35| exact WM35| subst W45; cbn; lia]|].
        split; [exact (prelro_cells0_frame_arm W45 (ac_lo F) (ac_sp F + 1224) [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 UR3)|].
        split; [eapply bytes_at_transport; [exact SRCB3| exact MU35|]; subst W45; rewrite to_bytes_length; cbn; zlen;
                repeat split; try exact I; clear - B1 B4 CE ALO AL AH ILEN; lia|].
        split.
        { eapply bytes_at_transport; [exact PAD0| exact MU35|]. subst W45; cbn; repeat split; try exact I; clear - B1 B4 CE ALO AL AH; lia. }
        eapply rw_cells_transport; [exact J23| exact MU35| exact WM35| rewrite cs16384O; subst W45; cbn; clear - G1 G4 CE ALO AL AH; lia]. }
      (* ==== +0x2168: the mod, dlen and slen stored, the flag, the call's arguments ==== *)
      eapply (ou2r_s1b _ (ac_sp F) (u16_val c3 P) n (A1 + 16) (A2 + 16) c4 P (Z_to_bv 64 w296) (Z_to_bv 64 w1184) m4 FR fc);
        [ lia | lia | exact UB | lia | clear - B1 B4 AH; lia | clear - G1 G4 AH; lia
        | exact V4 | subst c4; vmcbn; exact PB4 | exact MI4 | exact PRE4
        | subst c4; vmcbn; rewrite F31, F32; clear - PTOP3 CE ALO AL; unfold zlength in *; lia
        | exact FOK4 | exact DLW4 | exact SLW4 | exact SIN4 | exact SOU4 | | ].
      + (* ===== two = 0: uncompress(sc_out, &dlen, sc_in, n) ===== *)
        intros m5 z14' FV0 V5 PB5 MI5 DLW5 SLW5 MU45 WM45.
        destruct (M5F m5 MU45 WM45) as (HP5 & AEF5 & ERR5 & AUX5 & ST5 & UR5 & SRC5 & PAD5 & DST5).
        assert (TW0 : two = false) by (rewrite FV0 in KF5; destruct two; [cbv [Z.b2z] in KF5; discriminate KF5| reflexivity]).
        subst two. cbv beta iota.
        apply evt_done.
        rewrite EDL.
        assert (K35 : dkeep d3 d5) by (eapply dkeep_trans; [exact K34| exact K45]).
        pose proof K35 as (E5P & E5C & E5F & E5H & E5T & E5A & E5B & E5S & E5N & E5OB & E5OW & E5DG & E5TE).
        assert (AEF5' : aef_cells psegs PAEF_BLOCK PAEF_EXT m5 d5) by (unfold aef_cells in *; rewrite E5C, E5S, E5N; exact AEF5).
        set (dl := u16_val c3 P mod 16385) in *.
        assert (DLR : 0 <= dl <= 16384) by (subst dl; pose proof (Z.mod_pos_bound (u16_val c3 P) 16385 ltac:(lia)); lia).
        (* the destination: sc_out's first dl bytes *)
        assert (E16384 : sum_nat [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] = 16384%nat)
          by (cbn [sum_nat]; transitivity (Z.to_nat 16384); [clear - DLR; lia| vm_compute; reflexivity]).
        pose proof (rw_cells_split_CB psegs m5 (A2 + 16) [] 16384 j2' [] [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] DST5 E16384) as DSTs.
        cbn [mk_CB_cells app] in DSTs.
        pose proof (proj1 (rw_cells_app psegs _ _ [_] _) DSTs) as [DSTlo DSThi]. clear DSTs.
        pose proof (vw_alloc_n _ WF5) as ALN5.
        (* ==== uncompress (M2's statement, callee level, sp = SPF) ==== *)
        eapply implMD_bind.
        { eapply ((zc_uncompress zc_libDP_r2) d5 st (ac_lb F ++ LA3 ++ LBL3) m5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc (ac_lo F) (ac_ab F)
                    (A2 + 16) (ac_sp F + 280) (A1 + 16) dl inb (firstn (Z.to_nat dl) j2') errv3);
            rewrite ?unsigned_lit by (clear - CE AL ALO AAB AB47; lia);
            first [ exact UR5 | exact PAD5 | exact HP5 | exact AEF5' | exact ERR5 | exact AUX5 | exact MI5 | exact ST5 | exact CE | exact FRM | exact SRC5 | exact IBY
                  | exact DSTlo | exact DLW5 | exact (vw_sched32 _ WF5) | exact (vw_cfg _ WF5) | reflexivity | idtac ].
          all: try (unfold ZC_STACK_P; clear - ALO; lia).
          all: try (clear - AAB AB47; lia).
          all: try (clear - A16; Z.div_mod_to_equations; lia).
          all: try (rewrite E5N, J3N; unfold ZC_TICKS; clear - ALN5 E5N J3N RM2; lia).
          all: try (clear - NR; lia). all: try (clear - B1; lia). all: try (clear - DLR; lia). all: try (clear - G1; lia).
          all: try (right; right; exists (p1', A1, 8208); split; [exact IN1L3| cbn; clear - NR; lia]).
          all: try (right; right; exists (p2', A2, 16400); split; [exact IN2L3| cbn; clear - DLR; lia]).
          all: try (left; clear; lia).
          all: try (clear - ALO CE AL; lia).
          all: try (clear - D12 NR DLR; lia).
          all: try (right; clear - G4 CE AL ALO DLR; lia). all: try (right; clear - B4 CE ALO NR; lia).
          all: try (destruct G5 as [G5x|G5x]; [left| right]; clear - G5x DLR; lia).
          all: try (clear - G4 DLR CE AL ALO AAB; lia).
          all: try (clear - B4 NR CE AL ALO AAB; lia).
          all: try (destruct B5 as [B5x|B5x]; [left| right]; clear - B5x NR; lia).
          all: fail "zside". }
        cbv beta. intros [[[rcv out] dlen'] slen'] d6 st6 ms6 PO. cbv beta iota in PO. unfold zc_postu in PO.
        exact (uncompress_tail F d st t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m AOK scr SB0 h0 SH0 hl loc NOK NLE NSK NB0 P eq_refl IB1 IB2 IB3 A16 CE ALO AAB AB47 PKC AL AH PPOS PTOP RM1 RM2 RM3 T1 T2 T3 T4 A1 A2 B1 B2 B3 B4 B5 G1 G2 G3 G4 G5 inb d3 m3 c3 MF03 n eq_refl ILEN IBY MU3 WM3 PR03 NR J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE LA3 LBL3 V3 REL3 WF3 BAND3 CH3 HP3 LR3 SO3 PAY3 CFG3 IB13 IB23 IB33 UP3 UR3 PTOP3 F31 F32 F33 F34 F35 F3rest PC3 d4 c4 eq_refl MF34 PC4 d5 KF5 EF5 c5 eq_refl REL5 WF5 K4P MF45 DI5 dl eq_refl h2 eq_refl SH2 l1 eq_refl SL1 T13 T23 T33 T43 LA03 p1' p2' p3' p4' A3' A4' j1' j2' j3' J13 ELA3 SCC3 J33 IN1L3 IN2L3 B2' B1' B3' B5' B4' G2' G1' G3' G5' G4' D12 m4 MU34 WM34 UB W45 eq_refl m5 FV0 V5 SLW5 MU45 WM45 E5P E5C E5F E5H E5T E5A E5B E5S E5N E5OB E5OW E5DG E5TE DLR E16384 DSThi ALN5 rcv out dlen' slen' d6 st6 ms6 PO).
      + (* ===== two = 1: uncompress2(sc_out, &dlen, sc_in, &slen) ===== *)
        intros m5 z14' FV1 V5 PB5 MI5 DLW5 SLW5 MU45 WM45.
        destruct (M5F m5 MU45 WM45) as (HP5 & AEF5 & ERR5 & AUX5 & ST5 & UR5 & SRC5 & PAD5 & DST5).
        assert (TW1 : two = true) by (rewrite FV1 in KF5; destruct two; [reflexivity| cbv [Z.b2z] in KF5; discriminate KF5]).
        subst two. cbv beta iota.
        apply evt_done.
        rewrite EDL.
        assert (K35 : dkeep d3 d5) by (eapply dkeep_trans; [exact K34| exact K45]).
        pose proof K35 as (E5P & E5C & E5F & E5H & E5T & E5A & E5B & E5S & E5N & E5OB & E5OW & E5DG & E5TE).
        assert (AEF5' : aef_cells psegs PAEF_BLOCK PAEF_EXT m5 d5) by (unfold aef_cells in *; rewrite E5C, E5S, E5N; exact AEF5).
        set (dl := u16_val c3 P mod 16385) in *.
        assert (DLR : 0 <= dl <= 16384) by (subst dl; pose proof (Z.mod_pos_bound (u16_val c3 P) 16385 ltac:(lia)); lia).
        (* the destination: sc_out's first dl bytes *)
        assert (E16384 : sum_nat [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] = 16384%nat)
          by (cbn [sum_nat]; transitivity (Z.to_nat 16384); [clear - DLR; lia| vm_compute; reflexivity]).
        pose proof (rw_cells_split_CB psegs m5 (A2 + 16) [] 16384 j2' [] [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] DST5 E16384) as DSTs.
        cbn [mk_CB_cells app] in DSTs.
        pose proof (proj1 (rw_cells_app psegs _ _ [_] _) DSTs) as [DSTlo DSThi]. clear DSTs.
        pose proof (vw_alloc_n _ WF5) as ALN5.
        (* ==== uncompress2 (M2's statement, callee level, sp = SPF; &slen = SPF+1184, the locals band's first word) ==== *)
        eapply implMD_bind.
        { eapply ((zc_uncompress2 zc_libDP_r2) d5 st (ac_lb F ++ LA3 ++ LBL3) m5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc (ac_lo F) (ac_ab F)
                    (A2 + 16) (ac_sp F + 280) (A1 + 16) (ac_sp F + 1168) dl inb (firstn (Z.to_nat dl) j2') errv3);
            rewrite ?unsigned_lit by (clear - CE AL ALO AAB AB47; lia);
            first [ exact UR5 | exact PAD5 | exact HP5 | exact AEF5' | exact ERR5 | exact AUX5 | exact MI5 | exact ST5 | exact CE | exact FRM | exact SRC5 | exact IBY
                  | exact DSTlo | exact DLW5 | exact SLW5 | exact (vw_sched32 _ WF5) | exact (vw_cfg _ WF5) | reflexivity | idtac ].
          all: try (unfold ZC_STACK_P; clear - ALO; lia).
          all: try (clear - AAB AB47; lia).
          all: try (clear - A16; Z.div_mod_to_equations; lia).
          all: try (rewrite E5N, J3N; unfold ZC_TICKS; clear - ALN5 E5N J3N RM2; lia).
          all: try (clear - NR; lia). all: try (clear - B1; lia). all: try (clear - DLR; lia). all: try (clear - G1; lia).
          all: try (right; right; exists (p1', A1, 8208); split; [exact IN1L3| cbn; clear - NR; lia]).
          all: try (right; right; exists (p2', A2, 16400); split; [exact IN2L3| cbn; clear - DLR; lia]).
          all: try (left; clear; lia).
          all: try (clear - ALO CE AL; lia).
          all: try (clear - D12 NR DLR; lia).
          all: try (right; clear - G4 CE AL ALO DLR; lia). all: try (right; clear - B4 CE ALO NR; lia).
          all: try (destruct G5 as [G5x|G5x]; [left| right]; clear - G5x DLR; lia).
          all: try (clear - G4 DLR CE AL ALO AAB; lia).
          all: try (clear - B4 NR CE AL ALO AAB; lia).
          all: try (destruct B5 as [B5x|B5x]; [left| right]; clear - B5x NR; lia).
          all: fail "zside". }
        cbv beta. intros [[[rcv out] dlen'] slen'] d6 st6 ms6 PO. cbv beta iota in PO. unfold zc_postu in PO.
        exact (uncompress2_tail F d st t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m AOK scr SB0 h0 SH0 hl loc NOK NLE NSK NB0 P eq_refl IB1 IB2 IB3 A16 CE ALO AAB AB47 PKC AL AH PPOS PTOP RM1 RM2 RM3 T1 T2 T3 T4 A1 A2 B1 B2 B3 B4 B5 G1 G2 G3 G4 G5 inb d3 m3 c3 MF03 n eq_refl ILEN IBY MU3 WM3 PR03 NR J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE LA3 LBL3 V3 REL3 WF3 BAND3 CH3 HP3 LR3 SO3 PAY3 CFG3 IB13 IB23 IB33 UP3 UR3 PTOP3 F31 F32 F33 F34 F35 F3rest PC3 d4 c4 eq_refl MF34 PC4 d5 KF5 EF5 c5 eq_refl REL5 WF5 K4P MF45 DI5 dl eq_refl h2 eq_refl SH2 l1 eq_refl SL1 T13 T23 T33 T43 LA03 p1' p2' p3' p4' A3' A4' j1' j2' j3' J13 ELA3 SCC3 J33 IN1L3 IN2L3 B2' B1' B3' B5' B4' G2' G1' G3' G5' G4' D12 m4 MU34 WM34 UB W45 eq_refl m5 FV1 V5 MU45 WM45 E5P E5C E5F E5H E5T E5A E5B E5S E5N E5OB E5OW E5DG E5TE DLR E16384 DSThi ALN5 rcv out dlen' slen' d6 st6 ms6 PO).
  Qed.

  (** the x form, then the xB form (     ArmBud_r2's generic lift) *)
  Theorem uncompress_Ox : arm_stmtPx zstepD zkill_def zkill_inf zser_def zser_inf librep hp 2%N.
  Proof. exact (arm_stmtPx_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp 2%N uncompress_O). Qed.

  Theorem P_A02_proof : P_A02_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof. exact (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 2%N uncompress_Ox BK2 BKK2). Qed.
End Arm2O.
