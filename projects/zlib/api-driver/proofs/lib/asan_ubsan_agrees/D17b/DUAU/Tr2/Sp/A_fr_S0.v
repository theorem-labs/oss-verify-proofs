(*                           (                 ): D17b/DUAU/Tr2/Sp/A_fr_S0.v = THE AU PROOF of ASpFrags.frag_S0_stmtA (     
   D17b/DUAU/Tr2/ASpFrags,                     ), the summary S0 at target_run+0x3ba4 .. +0x3d40. NEW TEXT: the 11-15 A_fr_S0
   exists only in replay form. The cut mirrors              's replay-free ASan proof (DUAU relabel of its text         ,
                       "s0_fwq, implMDA_liftPA, two bullets"): summaryD unfolded to the fwrite of the summary line
   (DslRunD.summaryD: arena = live = 0, then emit_raw (summary_lineD rep d)); the machine walk Tr2/Sp/A_tr_S0 (A_tr_S0_ms
   memset + unpoison, A_tr_S0_snp snprintf + the 239 clip + stdout's GOT, A_tr_S0_ps poison back) around the fwrite contract
   D6A/CalleeFw6a.fwrite_run6a read as implMDA (A_s0kit.implMDA_of_implAM / implMDA_liftPA); V's arena / live cells and the
   line's shadow by A_s0kit; the spine strings by A_s0kit.penvA_astr; the line by Printf_lines.line_summary; the transports
   across the summary's window by Tr2/Sp/A_s0win (BaseA_munch_S0, sprivA_munch_S0, AHEAP_frame_S0, presFA_S0).
   AU changes against the ASan text, forced by the AU frame (way B, ASpFrags.spctx_okA: ac_s1 F = ac_sp F, the real frame
   [ac_sp F, SPE)) and the AU vocabulary (ASpInv c72e506e, ASpFrame 58220c28, ArmStmtA r5):
   - the callees' stack is [ac_lo F, ac_sp F) (memset's 4096 bytes right below sp); the real frame and its shadow are
     sprivA's, carried by A_s0win.sprivA_munch_S0; no frame-shadow piece of the window;
   - the three words S0 reads from the frame are the slots ta_line (s1 + 376), ta_varena (s1 + 400), ta_rep (s1 + 432)
     of ASpFrame's slot run 4 (slots_s0AU), fixed by slots_ctxA (ta_line, ta_varena) and by the premise ta_rep s = rep;
     S0 writes no slot, so s' = s;
   - __asan_memset is the AU site sites/au/memsetA_spec_r2 (Section Hypothesis MSET, R3);
   - the register file is r2's (A_tr_J.lregs0; s3 = SHB pinned, s2 s4 s6 s9 kept).
   Section hypotheses: the callee contracts MSET / SNPN / FWR (R3), and GS_FRAME / ACI_FILE / ACI_BUF / GS_SHO, the heap
   interface's laws (as A_s0win / A_nsite take them).
         every lia runs over a cleared context (`clear - ..`); vm_rel is opened only for snprintf's arguments (s0_aargsA);
   the input block's two disjunctions are folded in s0_bufA. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem
  Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a RtCellsA ImplA ImplAKit FrameOccA Callee6a CalleeF6a
  CalleeSnp6a CalleeFw6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DriverD DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require KitFacts DslZlibDA DState DslMonad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpKitB A_tr_J.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA A_s0kit A_snpkit A_tr_S0 ShadowKitA A_s0win.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require memsetA_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrags.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation mkABlockA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock.
Local Notation ABHeapA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap.
Local Notation ABFakeA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake.
Local Notation fk_fsizeA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize.
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation MDA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj).

(** S0's whole window: memset's (A_tr_S0.s0ms_ws: V.arena / V.live, memset's stack window right below sp and its shadow,
    the line's shadow), the callees' stack below sp (snprintf, fwrite), the line, stdout's FILE and buffer (fwrite) *)
Definition s0_ws (F : actxA) : list (Z * Z) :=
  A_tr_S0.s0ms_ws (V_A F) (ac_sp F) (ac_fr F)
  ++ [(ac_lo F, ac_sp F); (ac_fr F + A_TR_LINE, ac_fr F + A_TR_LINE + 240); (RSTDOUT, RSTDOUT + 232);
      (RSTDOUT_BUF, RSTDOUT_BUF + 1024)].

(** the summary line's conversion arguments (Printf_lines.line_summary's list, the name "zlib") *)
Definition s0_argsA (rep : Z) (d : DS) : list Printf_model.parg :=
  [Printf_model.PA_s (DslBytes.s "zlib"%string); Printf_model.PA_u rep; Printf_model.PA_lu (d_steps d);
   Printf_model.PA_lu (d_n_ok d); Printf_model.PA_lu (d_n_liberr d); Printf_model.PA_lu (d_n_skip d);
   Printf_model.PA_lu (d_n_chk d); Printf_model.PA_lu (d_n_fail d); Printf_model.PA_lu (d_out_bytes d);
   Printf_model.PA_lu (d_digest d)].

(** the length facts of the kit's renderers (             's ASan text, after the 11-15 UBSan D17b/DP/Sp/P_fr_note.v) *)
Lemma udigits_aux_lengthA : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_lengthA : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_lengthA 23 (v / 10)). lia.
Qed.
Lemma hex_aux_lengthA : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma hex16_lengthA : forall v, length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_lengthA. reflexivity. Qed.

(** the reduction whitelists (             's ASan text, after the 11-15 UBSan D17b/DP/Tr2/Pf/P_fr_lib.v), image-free *)
Local Ltac dvcbn :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
       app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
       set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd].
Local Ltac dvcbn_in H :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
       app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
       set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd] in H.

(** the summary's counters fit their conversions *)
Lemma s0_boundsA : forall (d : DS), vm_wf d ->
  0 <= d_steps d < 2^64 /\ 0 <= d_n_ok d < 2^64 /\ 0 <= d_n_liberr d < 2^64 /\ 0 <= d_n_skip d < 2^64 /\
  0 <= d_n_chk d < 2^64 /\ 0 <= d_n_fail d < 2^64 /\ 0 <= d_out_bytes d < 2^64 /\ 0 <= d_digest d < 2^64.
Proof.
  intros d WF. pose proof (vw_steps _ WF) as A1. pose proof (vw_budget _ WF) as A2. pose proof (vw_step_max _ WF) as A3.
  pose proof (vw_n_ok _ WF) as A4. pose proof (vw_n_liberr _ WF) as A5. pose proof (vw_n_skip _ WF) as A6. pose proof (vw_n_chk _ WF) as A7.
  pose proof (vw_n_fail _ WF) as A8. pose proof (vw_out_bytes _ WF) as A9. pose proof (vw_digest _ WF) as A10. clear WF.
  repeat split; lia.
Qed.

(** a window list's outside splits at an append *)
Lemma outside_appS : forall W1 W2 x, outside (W1 ++ W2) x -> outside W1 x /\ outside W2 x.
Proof.
  induction W1 as [|[l h] W1 IH]; intros W2 x H; cbn [app outside] in *.
  - split; [exact I| exact H].
  - destruct H as [H1 H2]. destruct (IH W2 x H2) as [A B]. split; [split; [exact H1| exact A]| exact B].
Qed.

Lemma sub_fp_msS : forall F, sub_fp (A_tr_S0.s0ms_ws (V_A F) (ac_sp F) (ac_fr F)) (s0_ws F).
Proof. intros F x H. exact (proj1 (outside_appS _ _ _ H)). Qed.
Lemma sub_fp_snpS : forall F, sub_fp [(ac_lo F, ac_sp F); (ac_fr F + A_TR_LINE, ac_fr F + A_TR_LINE + 240)] (s0_ws F).
Proof. intros F x H. destruct (outside_appS _ _ _ H) as [_ H2]. cbn [outside] in H2 |- *. tauto. Qed.
Lemma sub_fp_fwS : forall F, sub_fp [(ac_lo F, ac_sp F); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] (s0_ws F).
Proof. intros F x H. destruct (outside_appS _ _ _ H) as [_ H2]. cbn [outside] in H2 |- *. tauto. Qed.
Lemma sub_fp_psS : forall F, sub_fp [(shadow_of (ac_fr F) + 158, shadow_of (ac_fr F) + 188)] (s0_ws F).
Proof. intros F x H. destruct (outside_appS _ _ _ H) as [H1 _]. unfold A_tr_S0.s0ms_ws in H1. cbn [outside] in H1 |- *. tauto. Qed.

(** the windows of the parts are A_s0win.win_S0 windows *)
Lemma win_snpS : forall F, A_s0win.win_S0 F [(ac_lo F, ac_sp F); (ac_fr F + A_TR_LINE, ac_fr F + A_TR_LINE + 240)].
Proof.
  intros F. unfold A_s0win.win_S0. repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
  - right; left. lia.
  - right; right; right; left. unfold A_TR_LINE. lia.
Qed.
Lemma win_fwS : forall F, A_s0win.win_S0 F [(ac_lo F, ac_sp F); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)].
Proof.
  intros F. unfold A_s0win.win_S0. repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
  - right; left. lia.
  - right; right; right; right; right; left. lia.
  - right; right; right; right; right; right. lia.
Qed.
Lemma win_psS : forall F, A_s0win.win_S0 F [(shadow_of (ac_fr F) + 158, shadow_of (ac_fr F) + 188)].
Proof.
  intros F. unfold A_s0win.win_S0. apply Forall_cons; [| apply Forall_nil]. cbn [fst snd].
  right; right; right; right; left. lia.
Qed.

Section SlotsS0.
  Context {rc : runConstT}.

  #[local] Ltac slcbn H := cbn [wcells slotsA_run4 firstn skipn map cells_size csize Nat.add Z.of_nat
                                 Pos.of_succ_nat Pos.succ] in H.

  (** the slots S0 reads: the line (376), &V.arena (400), rep (432), all in slot run 4 (s1 + 368) *)
  Lemma slots_s0AU : forall F s m, slots_cellsA F s m ->
    rw_cells psegs m (ac_s1 F + 376) [C8 (Z_to_bv 64 (ta_line s))]
    /\ rw_cells psegs m (ac_s1 F + 400) [C8 (Z_to_bv 64 (ta_varena s))]
    /\ rw_cells psegs m (ac_s1 F + 432) [C8 (Z_to_bv 64 (ta_rep s))].
  Proof.
    intros F s m (_ & _ & _ & R4). unfold A_SLOT_RUN4 in R4. split; [| split].
    - pose proof (rw_cells_takeB _ _ _ 1 (rw_cells_skipB _ _ _ 1 R4)) as H1. slcbn H1.
      replace (ac_s1 F + 368 + 8) with (ac_s1 F + 376) in H1 by lia. exact H1.
    - pose proof (rw_cells_takeB _ _ _ 1 (rw_cells_skipB _ _ _ 4 R4)) as H1. slcbn H1.
      replace (ac_s1 F + 368 + 32) with (ac_s1 F + 400) in H1 by lia. exact H1.
    - pose proof (rw_cells_takeB _ _ _ 1 (rw_cells_skipB _ _ _ 8 R4)) as H1. slcbn H1.
      replace (ac_s1 F + 368 + 64) with (ac_s1 F + 432) in H1 by lia. exact H1.
  Qed.

  (** what the context fixes of those slots *)
  Lemma slots_ctx_s0AU : forall F s, slots_ctxA F s -> ta_line s = ac_fr F + A_TR_LINE /\ ta_varena s = V_A F + 176.
  Proof. intros F s H. unfold slots_ctxA in H. cbv zeta in H. decompose [and] H. split; assumption. Qed.
End SlotsS0.

Section S0Win.
  Context {rc : runConstT}.

  #[local] Ltac layS L := pose proof L as (LF32 & LF0 & LFL & LAL & LLS & LSA & LA47 & LS32 & LFA & LESP);
    pose proof (@ATOP_lo rc); pose proof (@ATOP_hi rc); unfold ARM_STACK_A in LLS.

  Lemma s0_ws_winS : forall F, A_s0win.lay_S0 F -> A_s0win.win_S0 F (s0_ws F).
  Proof.
    intros F L. layS L.
    unfold A_s0win.win_S0, s0_ws, A_tr_S0.s0ms_ws. cbn [app].
    repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
    - left. unfold V_A, A_V_OFF, A_V_SIZE. lia.
    - right; left. lia.
    - right; right; left. rewrite nshz_val by lia. rewrite !shadow_of_div. split; Z.div_mod_to_equations; lia.
    - right; right; right; right; left. lia.
    - right; left. lia.
    - right; right; right; left. unfold A_TR_LINE. lia.
    - right; right; right; right; right; left. lia.
    - right; right; right; right; right; right. lia.
  Qed.

  Lemma win_msS : forall F, A_s0win.lay_S0 F -> A_s0win.win_S0 F (A_tr_S0.s0ms_ws (V_A F) (ac_sp F) (ac_fr F)).
  Proof. intros F L. pose proof (s0_ws_winS F L) as W. unfold s0_ws in W. apply Forall_app in W. exact (proj1 W). Qed.

  (** disjointness from memset's window: ranges at or above the slot base, in the image, in V below the arena field,
      the line; the stack's shadow below memset's window *)
  #[local] Ltac djms L := layS L; unfold A_tr_S0.s0ms_ws, V_A, A_V_OFF, A_TR_LINE in *; cbn [disjoint_from];
    rewrite ?nshz_val by lia; rewrite ?shadow_of_div; unfold SHB, HIGHMEM_LO in *; repeat split; Z.div_mod_to_equations; lia.

  Lemma dj_ms_upS : forall F A k, A_s0win.lay_S0 F -> ac_s1 F <= A -> 0 <= k ->
    disjoint_from (A_tr_S0.s0ms_ws (V_A F) (ac_sp F) (ac_fr F)) A k.
  Proof. intros F A k L H1 H2. djms L. Qed.
  Lemma dj_ms_imgS : forall F A k, A_s0win.lay_S0 F -> 0 <= k -> A + k <= AddrAU.img_hi ->
    disjoint_from (A_tr_S0.s0ms_ws (V_A F) (ac_sp F) (ac_fr F)) A k.
  Proof. intros F A k L H1 H2. djms L. Qed.
  Lemma dj_ms_vloS : forall F A k, A_s0win.lay_S0 F -> V_A F <= A -> 0 <= k -> A + k <= V_A F + 176 ->
    disjoint_from (A_tr_S0.s0ms_ws (V_A F) (ac_sp F) (ac_fr F)) A k.
  Proof. intros F A k L H1 H2 H3. djms L. Qed.
  Lemma dj_ms_lineS : forall F, A_s0win.lay_S0 F ->
    disjoint_from (A_tr_S0.s0ms_ws (V_A F) (ac_sp F) (ac_fr F)) (ac_fr F + A_TR_LINE) 240.
  Proof. intros F L. djms L. Qed.
  Lemma dj_ms_stkshS : forall F, A_s0win.lay_S0 F ->
    disjoint_from (A_tr_S0.s0ms_ws (V_A F) (ac_sp F) (ac_fr F))
      (shadow_of (ac_sp F - ARM_STACK_A)) (Z.of_nat (nshz (ac_sp F - ARM_STACK_A) (ARM_STACK_A - 4096))).
  Proof. intros F L. unfold ARM_STACK_A. djms L. Qed.

  (** disjointness from the callees' windows (snprintf: the stack below sp and the line; fwrite: the stack below sp,
      stdout's FILE and buffer; the poison: the line's shadow) *)
  #[local] Ltac djc L := layS L; unfold V_A, A_V_OFF, A_TR_LINE in *; cbn [disjoint_from];
    rewrite ?nshz_val by lia; rewrite ?shadow_of_div; unfold SHB, HIGHMEM_LO in *; repeat split; Z.div_mod_to_equations; lia.

  Lemma dj_snp_upS : forall F A k, A_s0win.lay_S0 F -> ac_s1 F <= A ->
    disjoint_from [(ac_lo F, ac_sp F); (ac_fr F + A_TR_LINE, ac_fr F + A_TR_LINE + 240)] A k.
  Proof. intros F A k L H1. djc L. Qed.
  Lemma dj_snp_imgS : forall F A k, A_s0win.lay_S0 F -> A + k <= AddrAU.img_hi ->
    disjoint_from [(ac_lo F, ac_sp F); (ac_fr F + A_TR_LINE, ac_fr F + A_TR_LINE + 240)] A k.
  Proof. intros F A k L H1. djc L. Qed.
  Lemma dj_snp_bandS : forall F A k, A_s0win.lay_S0 F -> SHB <= A -> A + k <= HIGHMEM_LO ->
    disjoint_from [(ac_lo F, ac_sp F); (ac_fr F + A_TR_LINE, ac_fr F + A_TR_LINE + 240)] A k.
  Proof. intros F A k L H1 H2. djc L. Qed.
  Lemma dj_snp_vS : forall F A k, A_s0win.lay_S0 F -> V_A F <= A -> A + k <= V_A F + A_V_SIZE ->
    disjoint_from [(ac_lo F, ac_sp F); (ac_fr F + A_TR_LINE, ac_fr F + A_TR_LINE + 240)] A k.
  Proof. intros F A k L H1 H2. unfold A_V_SIZE in *. djc L. Qed.
  Lemma dj_fw_upS : forall F A k, A_s0win.lay_S0 F -> ac_s1 F <= A ->
    disjoint_from [(ac_lo F, ac_sp F); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] A k.
  Proof. intros F A k L H1. djc L. Qed.
  Lemma dj_fw_bandS : forall F A k, A_s0win.lay_S0 F -> SHB <= A -> A + k <= HIGHMEM_LO ->
    disjoint_from [(ac_lo F, ac_sp F); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] A k.
  Proof. intros F A k L H1 H2. djc L. Qed.
  Lemma dj_fw_frS : forall F A k, A_s0win.lay_S0 F -> ac_fr F <= A -> A + k <= ac_fr F + 2048 ->
    disjoint_from [(ac_lo F, ac_sp F); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] A k.
  Proof. intros F A k L H1 H2. djc L. Qed.
  Lemma dj_ps_frS : forall F A k, A_s0win.lay_S0 F -> ac_fr F <= A -> A + k <= ac_fr F + 2048 ->
    disjoint_from [(shadow_of (ac_fr F) + 158, shadow_of (ac_fr F) + 188)] A k.
  Proof. intros F A k L H1 H2. djc L. Qed.
  Lemma dj_ps_imgS : forall F A k, A_s0win.lay_S0 F -> A + k <= AddrAU.img_hi ->
    disjoint_from [(shadow_of (ac_fr F) + 158, shadow_of (ac_fr F) + 188)] A k.
  Proof. intros F A k L H1. djc L. Qed.
  Lemma dj_ps_stkshS : forall F, A_s0win.lay_S0 F ->
    disjoint_from [(shadow_of (ac_fr F) + 158, shadow_of (ac_fr F) + 188)]
      (shadow_of (ac_sp F - ARM_STACK_A)) (Z.of_nat (nshz (ac_sp F - ARM_STACK_A) ARM_STACK_A)).
  Proof. intros F L. unfold ARM_STACK_A. djc L. Qed.

  (** the stack's zero shadow over ARM_STACK_A across the callees' windows (they write no shadow) *)
  Lemma szk_snpS : forall F (m m' : mem), A_s0win.lay_S0 F -> stk_shz0 psegs m (ac_sp F) ARM_STACK_A ->
    munch [(ac_lo F, ac_sp F); (ac_fr F + A_TR_LINE, ac_fr F + A_TR_LINE + 240)] m m' -> stk_shz0 psegs m' (ac_sp F) ARM_STACK_A.
  Proof.
    intros F m m' L Z0 MU. unfold stk_shz0 in *. eapply shz0_munchA; [exact Z0| exact MU|].
    pose proof L as (_ & _ & _ & LAL & LLS & LSA & LA47 & _). pose proof (@ATOP_lo rc). unfold ARM_STACK_A in *.
    apply dj_snp_bandS; [exact L| |]; rewrite ?nshz_val by lia; rewrite shadow_of_div; unfold SHB, HIGHMEM_LO;
      Z.div_mod_to_equations; lia.
  Qed.
  Lemma szk_fwS : forall F (m m' : mem), A_s0win.lay_S0 F -> stk_shz0 psegs m (ac_sp F) ARM_STACK_A ->
    munch [(ac_lo F, ac_sp F); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m' ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A.
  Proof.
    intros F m m' L Z0 MU. unfold stk_shz0 in *. eapply shz0_munchA; [exact Z0| exact MU|].
    pose proof L as (_ & _ & _ & LAL & LLS & LSA & LA47 & _). pose proof (@ATOP_lo rc). unfold ARM_STACK_A in *.
    apply dj_fw_bandS; [exact L| |]; rewrite ?nshz_val by lia; rewrite shadow_of_div; unfold SHB, HIGHMEM_LO;
      Z.div_mod_to_equations; lia.
  Qed.
  Lemma szk_psS : forall F (m m' : mem), A_s0win.lay_S0 F -> stk_shz0 psegs m (ac_sp F) ARM_STACK_A ->
    munch [(shadow_of (ac_fr F) + 158, shadow_of (ac_fr F) + 188)] m m' -> stk_shz0 psegs m' (ac_sp F) ARM_STACK_A.
  Proof.
    intros F m m' L Z0 MU. unfold stk_shz0 in *. eapply shz0_munchA; [exact Z0| exact MU|]. exact (dj_ps_stkshS F L).
  Qed.

  (** the whole window: a data range apart from its data pieces and outside the shadow band; a shadow range apart from
      its two shadow pieces *)
  Lemma dj_ws_dataS : forall F A k, A_s0win.lay_S0 F -> 0 <= k ->
    (A + k <= V_A F + 176 \/ V_A F + 192 <= A) -> (A + k <= ac_lo F \/ ac_sp F <= A) ->
    (A + k <= SHB \/ HIGHMEM_LO <= A) -> (A + k <= ac_fr F + 1264 \/ ac_fr F + 1504 <= A) ->
    (A + k <= RSTDOUT \/ RSTDOUT + 232 <= A) -> (A + k <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= A) ->
    disjoint_from (s0_ws F) A k.
  Proof.
    intros F A k L K0 H1 H2 H3 H4 H5 H6. layS L.
    unfold s0_ws, A_tr_S0.s0ms_ws, V_A, A_V_OFF, A_TR_LINE in *. cbn [app disjoint_from].
    rewrite ?nshz_val by lia. rewrite ?shadow_of_div. unfold SHB, HIGHMEM_LO in *. repeat split; Z.div_mod_to_equations; lia.
  Qed.
  Lemma dj_ws_shS : forall F A k, A_s0win.lay_S0 F -> 0 <= k -> SHB <= A -> A + k <= HIGHMEM_LO ->
    (A + k <= shadow_of (ac_sp F - 4096) \/ shadow_of (ac_sp F) <= A) ->
    (A + k <= shadow_of (ac_fr F) + 158 \/ shadow_of (ac_fr F) + 188 <= A) ->
    disjoint_from (s0_ws F) A k.
  Proof.
    intros F A k L K0 H1 H2 H3 H4. layS L.
    unfold s0_ws, A_tr_S0.s0ms_ws, V_A, A_V_OFF, A_TR_LINE in *. cbn [app disjoint_from].
    rewrite ?nshz_val by lia. rewrite ?shadow_of_div in *. unfold SHB, HIGHMEM_LO in *. repeat split; Z.div_mod_to_equations; lia.
  Qed.
End S0Win.

Section FrS0.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MDA Z.
  Variable zkill_def : zstrm -> deflate_state -> MDA unit.
  Variable zkill_inf : zstrm -> inflate_state -> MDA unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  (** the callee contracts (R3: the AU memset site; the D6A run statements) *)
  Hypothesis MSET : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.memsetA_spec_r2.memsetA_spec_r2_stmt.
  Hypothesis SNPN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.snprintf_run6a.
  Hypothesis FWR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFw6a.fwrite_run6a psa_so set_so_psa.
  (** the heap interface's laws (as A_s0win / A_nsite take them) *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis GS_SHO : forall L RNG st LB m, AHEAPa L RNG st LB m -> u8ro psegs m (shadow_of AddrAU.d_stdout) [Z_to_bv 8 0].
  #[local] Abbreviation TGT := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).

  (** a D-state modify, then the rest (A_zallocA's implMDA_modify_ret, with a continuation) *)
  Lemma implMDA_modify_bindS : forall {B} RNG (f : DS -> DS) (k : unit -> MDA B) (d : DS) s Q ms,
    ImplA.implMDA RNG (k tt (f d)) s Q ms -> ImplA.implMDA RNG (bindD (DslPrimD.modify f) k d) s Q ms.
  Proof.
    intros B RNG f k d s Q ms H. unfold bindD, DslPrimD.modify, modifyD.
    eapply (ImplAKit.implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, f d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.

  (** BaseA reads prog / cfg / sched32 / alloc_n of the D-state only *)
  Lemma BaseA_d_eqA : forall F (d d' : DS) st m,
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    BaseA glob_shzA F d st m -> BaseA glob_shzA F d' st m.
  Proof.
    intros F d d' st m E1 E2 E3 E4 (errv & AEF & H). exists errv. unfold aef_cells in *. rewrite E1, E2, E3, E4.
    split; [exact AEF| exact H].
  Qed.

  (** what the fwrite leaves (implMDA_liftPA's first post): the run at fwrite's return target_run+0x3cc4 with s2 s4 s6
      s9 kept and s3 = SHB, the window, stdout's FILE at the new state, V.arena / V.live zero, the line's shadow
      unpoisoned, a line, the stack's zero shadow; the heap state kept *)
  Definition s0_fwq (F : actxA) (SPE : Z) (x18 x20 x22 x25 : word) (m : mem) (st : PStateA) (RNG : footprint)
      : unit -> PStateA -> footprint -> machine_state -> Prop :=
    fun _ s' RNG' ms' => RNG' = RNG /\ psa_m s' = psa_m st /\
      exists (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (Ft : bvmap 5 word) (fc' : bv 32) (m' : mem),
        ms' = MS (lregs0 (ac_sp F) (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) (Z_to_bv 64 A_tr_S0.A_TR_FWR)
                    y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 x18 (Z_to_bv 64 SHB) x20 x22 x25 y28 y29 y30 y31)
                 Ft (Z_to_bv 64 A_tr_S0.A_TR_FWR) fc' None m' (seg_rom psegs)
        /\ frm0 fc' /\ munch (s0_ws F) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ stdout_file m' (psa_so s')
        /\ rw_cells psegs m' (V_A F + 176) [CB 16 (repeat (Z_to_bv 8 0) 16)]
        /\ rw_cells psegs m' (shadow_of (ac_fr F) + 141) (A_tr_S0.shl_cells 0)
        /\ (exists line, rw_cells psegs m' (ac_fr F + A_TR_LINE) [CB 240 line])
        /\ stk_shz0 psegs m' (ac_sp F) ARM_STACK_A.

  (** the input block's place (A_s0win.BaseA_munch_S0's last two premises), as ONE folded fact: its two disjunctions stay
      out of every lia over the fragment's context (    ) *)
  Definition s0_bufA (F : actxA) : Prop :=
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= ab3_addr (ac_buf F)
      /\ ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= ab3_addr (ac_buf F) /\ ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP))
    /\ (ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ac_fr F \/ ac_fr F + 2048 <= ab3_addr (ac_buf F)).

  (** snprintf's arguments: the name (PenvA's second spine string), rep, the eight counters (V's cells = the D-state's) *)
  Lemma s0_aargsA : forall RNG (m : mem) (d : DS) (c : vmc) rep,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_rng RNG ->
    0 <= rep < 2^32 -> 0 <= d_steps d < 2^64 -> 0 <= d_n_ok d < 2^64 -> 0 <= d_n_liberr d < 2^64 -> 0 <= d_n_skip d < 2^64 ->
    0 <= d_n_chk d < 2^64 -> 0 <= d_n_fail d < 2^64 -> 0 <= d_out_bytes d < 2^64 -> 0 <= d_digest d < 2^64 ->
    mv_steps c = d_steps d -> mv_n_ok c = d_n_ok d -> mv_n_liberr c = d_n_liberr d -> mv_n_skip c = d_n_skip d ->
    mv_n_chk c = d_n_chk d -> mv_n_fail c = d_n_fail d -> mv_out_bytes c = d_out_bytes d -> mv_digest c = d_digest d ->
    A_snpkit.SN.aargs_ok RNG m
      ([Z_to_bv 64 AddrAU.d_dsl____str__2; Z_to_bv 64 rep; Z_to_bv 64 (mv_steps c); Z_to_bv 64 (mv_n_ok c);
        Z_to_bv 64 (mv_n_liberr c)]
       ++ [Z_to_bv 64 (mv_n_skip c); Z_to_bv 64 (mv_n_chk c); Z_to_bv 64 (mv_n_fail c); Z_to_bv 64 (mv_out_bytes c);
           Z_to_bv 64 (mv_digest c)])
      (s0_argsA rep d).
  Proof.
    intros RNG m d c rep PM PR R0 B1 B2 B3 B4 B5 B6 B7 B8 E1 E2 E3 E4 E5 E6 E7 E8.
    unfold s0_argsA. cbn [A_snpkit.SN.aargs_ok A_snpkit.SN.aarg_ok app].
    rewrite E1, E2, E3, E4, E5, E6, E7, E8.
    rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit by lia.
    split.
    { change (DslBytes.s "zlib"%string) with [122; 108; 105; 98].
      apply (A_s0kit.penvA_astr RNG m _ _ PM PR).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.A_SPINE_STRS. right; left; reflexivity. }
    split; [split; [lia| apply Z.mod_small; lia]|].
    repeat split; lia.
  Qed.


  Lemma frag_S0_proofA : frag_S0_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf hp AI glob_shzA.
  Proof.
    unfold frag_S0_stmtA.
    intros F K SPE RNG d st m s sv rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x25 x28 x29 x30 x31 FR fc
      SP FP FRE SPR SLI DC DI REPB ERP FRM.
    destruct FRE as (c & V & REL & WF & ARB & HP & ST0 & SHZV & BASE & VHU).
    pose proof BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERRC & SOP & MEMI & STK & AUXV & RTC & SSZ & SSW
                        & GSZ & GSS & SHWD & PENV).
    (* the context: ASpFrags.spctx_okA (AU way B: ac_s1 F = ac_sp F = tr_s1 SPE), ArmStmtA.actx_okA, fpA *)
    pose proof SP as (AOK & FK5 & ES1 & ESP & SPE16 & LOS & SP0 & SAB & BUF1 & BUF2 & BUF3 & BSZ & BM8 & FB1 & FB2 & KR & SMX).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & _).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
    change (fk_fsizeA A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (SPA : 1024 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; clear - LOS ALO AL; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    assert (VF : 0 <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F /\ V_A F + 648 <= ac_lo F)
      by (clear - FKF ALO AL AH; unfold V_A, A_V_OFF in *; lia).
    assert (SP64 : 0 <= ac_sp F < 2^64) by (clear - ALO AL ALS AAB AB47; unfold ARM_STACK_A in *; lia).
    assert (TOP2 : ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)).
    { clear - SP0 ES1 ESP TS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top, page_round_up_Z.
      rewrite <- SP0. Z.div_mod_to_equations. lia. }
    assert (RS1 : ExecF.rng RNG (ac_s1 F) 440).
    { eapply ExecF.rng_sub'; [exact FP1| clear - ES1 ALS TOP2; unfold ARM_STACK_A in *; lia]. }
    (* the spine-private cells: the slots, the fake frame's line and its shadow run *)
    pose proof SPR as (P1 & (j1 & P2) & P3 & PS & P5 & FK & Z1 & Z2 & SW).
    pose proof FK as (K1 & (j2 & K2) & (line0 & LINE0) & (j3 & K4) & K5 & K6 & K7).
    destruct (slots_s0AU _ _ _ P1) as (SL376 & SL400 & SL432).
    pose proof SLI as (SCX & _).
    destruct (slots_ctx_s0AU _ _ SCX) as (TLN & TVA).
    rewrite TLN in SL376. rewrite TVA in SL400. rewrite ERP in SL432.
    destruct (A_s0kit.VAT_split_s0 _ _ _ V) as (VLO & VAR & VHI).
    (* the layout A_s0win's transports take, and the input block's place (one folded fact:     ) *)
    assert (LY : A_s0win.lay_S0 F).
    { first [solve [clear - FR32 FKF VF ALO ALS AAB AB47 A32 ES1 AH AL; unfold A_s0win.lay_S0, ARM_STACK_A, SHB, HIGHMEM_LO in *;
                    repeat split; lia]]. }
    pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F [] [] m (ac_buf F) ltac:(unfold LBa; rewrite !app_nil_r; exact HP)
                  ltac:(apply in_or_app; left; exact INB)) as (BK & _ & BB).
    assert (BBF : s0_bufA F).
    { split.
      - first [solve [clear - BK; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
                        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
                        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, HIGHMEM_LO in *; lia]].
      - assert (INH : In (to_ablock (ac_buf F)) (map to_ablock (ac_lb F) ++ ac_fk F))
          by (apply in_or_app; left; apply in_map; exact INB).
        assert (NEB : to_ablock (ac_buf F) <> mkABlockA (ABFakeA A_TR_FKC) (ac_fr F) (fk_fsizeA A_TR_FKC))
          by (unfold to_ablock; discriminate).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INH
                      (in_or_app _ _ _ (or_intror FK5)) NEB) as DJ.
        unfold to_ablock in DJ.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ.
        change (fk_fsizeA A_TR_FKC) with 2048 in DJ. unfold ab3_addr, ab3_size. clear - DJ. lia. }
    clear BK.
    (* the model: arena / live cleared, the state read, the line emitted *)
    unfold summaryD. apply implMDA_modify_bindS. apply A_zallocA.implMDA_getD. unfold emit_raw. apply implMDA_modify_bindS.
    unfold emitD, liftP.
    set (d2 := sd_live (sd_arena d []) 0).
    set (bs := summary_lineD TGT rep d2).
    pose proof (ASpKitB.penvA_rng_of_fpA F RNG FP) as PENR.
    (* the fwrite of the line inside the machine run, then the poison-back walk to target_run+0x3d40 *)
    eapply (A_s0kit.implMDA_liftPA RNG (stdout_fwritex psa_so set_so_psa bs) (sd_out d2 (bs :: d_out d2)) st
              (s0_fwq F SPE x18 x20 x22 x25 m st RNG)).
    - apply A_zallocA.implMDA_prefix.
      change (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 SHB) x20 x22 x25 x28 x29 x30 x31)
        with (lregs0 (ac_sp F) (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
                x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 SHB) x20 x22 x25 x28 x29 x30 x31).
      change (Z_to_bv 64 A_TR_SUM) with (Z_to_bv 64 A_tr_S0.A_TR_SUM1).
      eapply (A_tr_S0.A_tr_S0_ms MSET RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)).
      (* STAGE 3: memset's premises, in A_tr_S0_ms's order (every lia over a cleared context:     ) *)
      (* 1 SP <= S1 *) 1: first [solve [clear - ES1; lia]].
      (* 2 *) 1: first [solve [clear - ES1 AAB AB47; lia]].
      (* 3 *) 1: first [exact RS1].
      (* 4 the slot ta_varena *) 1: first [exact SL400].
      (* 5 *) 1: first [exact VIM].
      (* 6 *) 1: first [solve [clear - VAB AAB AB47; unfold A_V_SIZE in *; lia]].
      (* 7 V.arena / V.live *) 1: first [exact VAR].
      (* 8 their shadow is zero *)
      1: first [solve [apply shz0_shz; [clear - VIM; lia| lia|]; eapply ShadowKitA.shz0_sub; [| | | | | exact SHZV];
                       clear - VIM VF ALS AAB AB47; unfold A_V_SIZE, ARM_STACK_A in *; lia]].
      (* 9 their 64-aligned shadow window is writable: V's hull (vhull_okA) *)
      1: first [solve [destruct VHU as (VSW & _); unfold Callee6a.asan_win;
                 split; [clear - RV; unfold amem_rng, A_V_SIZE, SHB, HIGHMEM_LO in *; lia|]; split; [lia|];
                 exists (vhullA_lo (V_A F)), (vhullA_hi (V_A F)); unfold vhullA_lo, vhullA_hi;
                 split; [rewrite Z.mul_comm; apply Z_mod_mult|]; split; [rewrite Z.mul_comm; apply Z_mod_mult|];
                 split; [clear - VIM; Z.div_mod_to_equations; lia|]; split; [clear - VIM; unfold VSIZE; Z.div_mod_to_equations; lia|];
                 change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs; exact VSW]].
      (* 10, 11 the fake frame's shadow lies above the image, below 2^47 *)
      1: first [solve [rewrite A_minvA.shadow_of_div; clear - VF ALS AAB AB47 VIM; unfold SHB, ARM_STACK_A in *; Z.div_mod_to_equations; lia]].
      1: first [solve [rewrite A_minvA.shadow_of_div; clear - VF ALS AAB AB47 VIM; unfold SHB, ARM_STACK_A in *; Z.div_mod_to_equations; lia]].
      (* 12 *) 1: first [solve [eapply ExecF.rng_sub; [exact FP9| clear - FP9; lia| clear - FP9; lia]]].
      (* 13 the shadow run of the fake frame from +141 (ASpInv.fkprivA's last conjunct = shl_cells 0xf8) *)
      1: first [exact K7| (unfold A_tr_S0.shl_cells; exact K7)].
      (* 14 .. 16 the three disjointness conditions *)
      1: first [solve [left; rewrite !A_minvA.shadow_of_div; clear - VF ALS; unfold SHB, ARM_STACK_A in *; Z.div_mod_to_equations; lia]].
      1: first [solve [left; rewrite A_minvA.shadow_of_div; clear - VF ALS ALO AL AAB AB47;
                       unfold SHB, HIGHMEM_LO, ARM_STACK_A in *; Z.div_mod_to_equations; lia]].
      (* 16: V is in low memory (below SHB: V lies under the shadow) or high memory (above HIGHMEM_LO: the shadow lies under V) *)
      1: first [solve [clear - RV VIM; unfold amem_rng in RV; destruct RV as [[R1 R2]|[R1 R2]]; [right| left];
                       rewrite A_minvA.shadow_of_div; unfold V_A, A_V_OFF, A_V_SIZE, SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia]].
      (* 17 V lies below memset's stack window *) 1: first [solve [clear - VF ALS; unfold ARM_STACK_A in *; lia]].
      (* 18 the fake frame's shadow lies below the slots *)
      1: first [solve [rewrite A_minvA.shadow_of_div; clear - VF ALS ALO AL AAB AB47 ES1;
                       unfold SHB, HIGHMEM_LO, ARM_STACK_A in *; Z.div_mod_to_equations; lia]].
      (* 19 *) 1: first [exact RTC].
      (* 20 *) 1: first [exact MEMI].
      (* 21 *) 1: first [solve [clear - ALO AL ALS; unfold HIGHMEM_LO, ARM_STACK_A in *; lia]].
      (* 22 *) 1: first [solve [clear - AAB AB47; lia]].
      (* 23 the stack window's shadow is zero (BaseA's stk_shz0 over the arm stack) *)
      1: first [solve [unfold stk_shz0 in SSZ |- *; eapply ShadowKitA.shz0_sub; [| | | | | exact SSZ];
                       clear - ALS ALO AL AAB AB47; unfold ARM_STACK_A in *; lia]].
      (* 24 *) 1: first [solve [eapply (A_zallocA.stk_mapped _ (ac_lo F) (ac_sp F)); [exact STK| | |];
                                clear - ALS ALO AL AAB AB47; unfold ARM_STACK_A in *; lia]].
      (* 25 *) 1: first [exact FP3].
      (* 26 *) 1: first [solve [eapply ExecF.rng_sub; [exact FP1| |]; clear - ALS TOP; unfold ARM_STACK_A in *; lia]].
      (* 27 *) 1: first [solve [eapply ExecF.rng_sub; [exact FP6| |]; clear - FP6; unfold A_V_SIZE; lia]].
      (* 28 the 64-aligned shadow window of V.arena / V.live lies in the fake frame's shadow (fpA's last clause) *)
      1: first [solve [pose proof FP9 as FP9'; rewrite A_minvA.shadow_of_div in FP9';
                 unfold CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF;
                 rewrite !Z.shiftr_div_pow2 by (clear - FP9'; lia); change (2 ^ 3) with 8;
                 eapply ExecF.rng_sub; [exact FP9'| |]; clear - FR32 VIM; unfold V_A, A_V_OFF, SHB in *; Z.div_mod_to_equations; lia]].
      (* 29 the continuation at target_run+0x3c2c: STAGE 4, the snprintf part *)
      intros m1 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 VZ1 SHL1 MU1 WM1 MI1 SSZ1.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.ms_bb 0) with (Z_to_bv 8 0) in VZ1.
      (* the line: Printf_lines.line_summary over the eight counters *)
      pose proof (s0_boundsA d WF) as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8).
      assert (N0 : 0 <= rep < 2^32) by (clear - REPB KR; lia).
      destruct (Printf_lines.line_summary (DslBytes.s "zlib"%string) rep (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d)
                  (d_n_chk d) (d_n_fail d) (d_out_bytes d) (d_digest d) ltac:(vm_compute; discriminate) N0 N1 N2 N3 N4 N5 N6 N7 N8)
        as (ps & PP & CAT).
      rewrite <- CAT in PP. set (o := concat ps) in *.
      assert (LNZ : 1 <= zlength o < 2^31).
      { first [solve [rewrite CAT; pose proof (udecZ_lengthA rep) as U0; pose proof (udecZ_lengthA (d_steps d)) as U1;
                      pose proof (udecZ_lengthA (d_n_ok d)) as U2; pose proof (udecZ_lengthA (d_n_liberr d)) as U3;
                      pose proof (udecZ_lengthA (d_n_skip d)) as U4; pose proof (udecZ_lengthA (d_n_chk d)) as U5;
                      pose proof (udecZ_lengthA (d_n_fail d)) as U6; pose proof (udecZ_lengthA (d_out_bytes d)) as U7;
                      pose proof (hex16_lengthA (d_digest d)) as U8; unfold zlength; rewrite !length_app; cbn [length DslBytes.s];
                      clear - U0 U1 U2 U3 U4 U5 U6 U7 U8; lia]]. }
      assert (BYc : Forall (fun c => 0 <= c < 256) o).
      { first [solve [rewrite CAT; repeat first [apply KitFacts.bytes_ok_app| apply KitFacts.bytes_ok_s| apply KitFacts.bytes_ok_udecZ
                                               | apply KitFacts.bytes_ok_hex16| apply KitFacts.bytes_ok_cons; [clear - CAT; lia|]
                                               | apply KitFacts.bytes_ok_nil]]]. }
      assert (SLD : bs = firstn 239 o).
      { first [solve [unfold bs, summary_lineD; rewrite KitFacts.ltakeN_firstn; rewrite CAT; reflexivity]]. }
      assert (FKL : firstn (Z.to_nat (Z.min (zlength o) 239)) o = firstn 239 o).
      { destruct (Z.le_gt_cases (zlength o) 239) as [LE|GT].
        - rewrite Z.min_l by (clear - LE; lia). rewrite firstn_all2 by (clear - LE; unfold zlength in *; lia). symmetry.
          apply firstn_all2. clear - LE; unfold zlength in *; lia.
        - rewrite Z.min_r by (clear - GT; lia). reflexivity. }
      assert (BSE : bs = firstn (Z.to_nat (Z.min (zlength o) 239)) o) by (rewrite FKL; exact SLD).
      assert (LBS : zlength bs = Z.min (zlength o) 239)
        by (rewrite BSE; clear - LNZ; unfold zlength in *; rewrite length_firstn; lia).
      assert (BYb : Forall (fun c => 0 <= c < 256) bs) by (rewrite SLD; apply KitFacts.bytes_ok_firstn; exact BYc).
      assert (EF : removelast Printf_fmts.FMT_summary ++ [0] = Printf_fmts.FMT_summary) by (vm_compute; reflexivity).
      clear FKL SLD.
      (* the stack's zero shadow over ARM_STACK_A at m1: memset's 4096 right below sp, the rest kept *)
      assert (SZ1 : stk_shz0 psegs m1 (ac_sp F) ARM_STACK_A).
      { first [solve [eapply (A_s0win.stk_shz0_joinS _ m m1 (ac_sp F) 4096);
                        [| | | | | exact SSZ| exact MU1| exact (dj_ms_stkshS F LY)| exact SSZ1];
                      clear - ALS ALO AL AAB AB47 A32; unfold ARM_STACK_A in *; Z.div_mod_to_equations; lia]]. }
      assert (SO1 : stdout_file m1 (psa_so st)).
      { first [solve [eapply stdout_file_munchA; [exact SO| exact MU1| apply dj_ms_imgS; [exact LY| clear - LY; lia| clear - LY; lia]..]]]. }
      assert (BA1 : BaseA glob_shzA F d st m1).
      { first [solve [exact (A_s0win.BaseA_munch_S0 AI glob_shzA GS_FRAME F d st st m m1 _ BASE MU1 WM1 MI1 (win_msS F LY) LY SZ1 SO1
                               IB3 BB (proj1 BBF) (proj2 BBF))]]. }
      assert (HP1 : AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F) ++ ac_fk F) m1).
      { first [solve [exact (A_s0win.AHEAP_frame_S0 AI F (ac_L F) RNG (psa_m st) m m1 _ HP MU1 WM1 (win_msS F LY) LY FK5 ACI_FILE ACI_BUF)]]. }
      pose proof BA1 as (errv1 & _ & _ & _ & _ & _ & _ & _ & _ & SOP1 & _ & STK1 & _ & _ & _ & SSW1 & _ & _ & _ & PENV1).
      pose proof PENV1 as (ASH1 & (cn1 & SSP1) & RCL1 & STRS1).
      (* V's first 25 cells and the line, kept by memset's window *)
      assert (VLO1 : rw_cells psegs m1 (V_A F) (firstn 25 (vcells_lo c))).
      { first [solve [eapply rw_cells_transport; [exact VLO| exact MU1| exact WM1|];
                      apply dj_ms_vloS; [exact LY| clear - LY; lia| clear - LY; lia|
                                         cbn [cells_size csize firstn vcells_lo Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; clear - LY; lia]]]. }
      assert (LN1 : rw_cells psegs m1 (ac_fr F + A_TR_LINE) [CB 240 line0]).
      { first [solve [eapply rw_cells_transport; [exact LINE0| exact MU1| exact WM1| exact (dj_ms_lineS F LY)]]]. }
      destruct (A_s0kit.vlo_fields_s0 _ _ _ VLO1) as (C80 & C88 & C96 & C104 & C120 & C128 & C144 & C160).
      (* the slots ta_line (376) and ta_rep (432), kept by memset's window *)
      assert (W376 : rw_cells psegs m1 (ac_s1 F + 376) [C8 (Z_to_bv 64 (ac_fr F + A_TR_LINE))]).
      { first [solve [eapply rw_cells_transport; [exact SL376| exact MU1| exact WM1| apply dj_ms_upS; [exact LY| clear - LY; lia| clear - LY; lia]]]]. }
      assert (W432 : rw_cells psegs m1 (ac_s1 F + 432) [C8 (Z_to_bv 64 rep)]).
      { first [solve [eapply rw_cells_transport; [exact SL432| exact MU1| exact WM1| apply dj_ms_upS; [exact LY| clear - LY; lia| clear - LY; lia]]]]. }
      pose proof LY as (LF32 & LF0 & LFL & LAL & LLS & LSA & LA47 & LS32 & LFA & LESP).
      assert (AWD1 : Callee6a.asan_win m1 (ac_fr F + A_TR_LINE) 240).
      { first [solve [apply (A_s0kit.line_win_s0 m1 (ac_fr F) (A_tr_S0.shl_cells 0)); [exact LF32| unfold amem_rng; exact LFA| reflexivity| exact SHL1]]]. }
      eapply (A_tr_S0.A_tr_S0_snp SNPN RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) (ac_lo F) (ac_fr F + A_TR_LINE) rep
                (Z_to_bv 64 (mv_steps c)) (Z_to_bv 64 (mv_n_ok c)) (Z_to_bv 64 (mv_n_liberr c)) (Z_to_bv 64 (mv_n_skip c))
                (Z_to_bv 64 (mv_n_chk c)) (Z_to_bv 64 (mv_n_fail c)) (Z_to_bv 64 (mv_out_bytes c)) (Z_to_bv 64 (mv_digest c))
                line0 (removelast Printf_fmts.FMT_summary) o (s0_argsA rep d) ps cn1).
      (* the snprintf premises (A_tr_S0_snp's order) *)
      (* 1 *) 1: first [solve [clear - ALO AL; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH; lia]].
      (* 2 *) 1: first [solve [clear - ALS; unfold A_snpkit.SN.SNP6A_STK, A_snpkit.SN.VSN6A_STK, ARM_STACK_A in *; lia]].
      (* 3 *) 1: first [solve [clear - ES1; lia]].
      (* 4 *) 1: first [solve [clear - ES1 AAB AB47; lia]].
      (* 5 the callees' stack [ac_lo F, sp) (BaseA's stk) *) 1: first [exact STK1].
      (* 6 snprintf's stack window's shadow is zero *)
      1: first [solve [unfold stk_shz0 in SZ1 |- *; eapply ShadowKitA.shz0_sub; [| | | | | exact SZ1];
                       clear - ALS ALO AL AAB AB47; unfold A_snpkit.SN.SNP6A_STK, A_snpkit.SN.VSN6A_STK, ARM_STACK_A in *; lia]].
      (* 7 its 64-aligned shadow window is writable (BaseA's stk_shw) *)
      1: first [solve [
           unfold Callee6a.asan_win; unfold stk_shw in SSW1;
           split; [clear - ALS ALO AL AAB AB47; unfold amem_rng, HIGHMEM_LO, A_snpkit.SN.SNP6A_STK, A_snpkit.SN.VSN6A_STK, ARM_STACK_A in *; lia|];
           split; [clear - A32; unfold A_snpkit.SN.SNP6A_STK, A_snpkit.SN.VSN6A_STK; lia|];
           exists (64 * ((ac_sp F - 48 - A_snpkit.SN.SNP6A_STK) / 64)), (64 * ((ac_sp F - 48 + 63) / 64));
           split; [rewrite Z.mul_comm; apply Z_mod_mult|]; split; [rewrite Z.mul_comm; apply Z_mod_mult|];
           split; [clear - A32; unfold A_snpkit.SN.SNP6A_STK, A_snpkit.SN.VSN6A_STK; Z.div_mod_to_equations; lia|];
           split; [clear - A32; unfold A_snpkit.SN.SNP6A_STK, A_snpkit.SN.VSN6A_STK; Z.div_mod_to_equations; lia|];
           change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs;
           eapply ShadowKitA.shw_sub; [| | | | | exact SSW1];
           clear - ALS ALO AL AAB AB47 A32; unfold A_snpkit.SN.SNP6A_STK, A_snpkit.SN.VSN6A_STK, ARM_STACK_A in *;
           Z.div_mod_to_equations; lia]].
      (* 8, 9 the slots 376 / 432 *) 1: first [exact W376]. 1: first [exact W432].
      (* 10 .. 17 the counters *)
      1: first [exact C80]. 1: first [exact C88]. 1: first [exact C96].
      1: first [exact C104]. 1: first [exact C120]. 1: first [exact C128].
      1: first [exact C144]. 1: first [exact C160].
      (* 18 *) 1: first [solve [clear - LF0; unfold A_TR_LINE; lia]].
      (* 19 *) 1: first [exact LN1].
      (* 20 the line's shadow is zero (A_s0kit.line_shz_s0) *)
      1: first [solve [apply (A_s0kit.line_shz_s0 m1 (ac_fr F)); [clear - LF0; lia| clear - LF32; Z.div_mod_to_equations; lia
                                                              | clear - LFA; unfold SHB, HIGHMEM_LO in *; lia| exact SHL1]]].
      (* 21 *) 1: first [exact AWD1].
      (* 22, 23 *)
      1: first [solve [left; clear - LFL; unfold A_TR_LINE; lia]].
      1: first [solve [left; clear - LFL LLS LESP; unfold A_TR_LINE, ARM_STACK_A in *; lia]].
      (* 24 the format: PenvA's first spine string *)
      1: first [solve [apply (A_s0kit.penvA_astr RNG m1 _ _ PENV1 PENR); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.A_SPINE_STRS;
                       left; reflexivity]].
      (* 25 *) 1: first [solve [rewrite EF; vm_compute; reflexivity]].
      (* 26 *) 1: first [exact (A_s0kit.pfx_of_penv RNG m1 PENV1 PENR)].
      (* 27 *) 1: first [solve [rewrite EF; exact PP]].
      (* 28 *) 1: first [reflexivity].
      (* 29 *) 1: first [exact LNZ].
      (* 30 *) 1: first [solve [rewrite EF; vm_compute; reflexivity]].
      (* 31 the arguments (s0_aargsA; vm_rel: V's counters are the D-state's) *)
      1: first [solve [pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16
                                          & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & _);
                       exact (s0_aargsA RNG m1 d c rep PENV1 PENR N0 N1 N2 N3 N4 N5 N6 N7 N8 E12 E13 E14 E15 E18 E19 E22 E24)]].
      (* 32, 33 stdout's GOT slot and the stdout const (BaseA's astdout_ptr_cells) *)
      1: first [exact (proj1 SOP1)]. 1: first [exact (proj2 SOP1)].
      (* 34 stdout's shadow byte (GS_SHO at the heap) *) 1: first [exact (GS_SHO _ _ _ _ _ HP1)].
      (* 35 *) 1: first [exact SSP1].
      (* 36 *) 1: first [exact MI1].
      (* 37 *) 1: first [exact ASH1].
      (* 38 *) 1: first [exact FRM].
      (* 39 .. 46 the footprint *)
      1: first [solve [eapply ExecF.rng_sub; [exact FP1| |]; clear - TOP; lia]].
      1: first [exact RS1].
      1: first [solve [eapply ExecF.rng_sub; [exact FP6| |]; clear - FP6; unfold A_V_SIZE; lia]].
      1: first [exact FP3].
      1: first [solve [eapply ExecF.rng_sub; [exact FP8| |]; clear - FP8; unfold A_TR_LINE; lia]].
      1: first [solve [pose proof FP9 as FP9'; rewrite A_minvA.shadow_of_div in FP9';
                       unfold CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
                         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF;
                       rewrite !Z.shiftr_div_pow2 by (clear - FP9'; lia); change (2 ^ 3) with 8;
                       eapply ExecF.rng_sub; [exact FP9'| |]; clear - LF32 LF0; unfold A_TR_LINE, SHB in *; Z.div_mod_to_equations; lia]].
      1: first [solve [pose proof FP2 as FP2'; rewrite !A_minvA.shadow_of_div in FP2';
                       unfold CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
                         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF;
                       rewrite !Z.shiftr_div_pow2 by (clear - FP2'; lia);
                       change (2 ^ 3) with 8;
                       eapply ExecF.rng_sub; [exact FP2'| |];
                       clear - ALS ALO AL AAB AB47 A32 TOP; unfold A_snpkit.SN.SNP6A_STK, A_snpkit.SN.VSN6A_STK, SHB, ARM_STACK_A in *;
                       Z.div_mod_to_equations; lia]].
      1: first [solve [eapply ExecF.rng_sub; [exact FP4| |]; rewrite !A_minvA.shadow_of_div; clear - FRM; unfold SHB;
                       Z.div_mod_to_equations; lia]].
      (* 47 the continuation at fwrite's entry: the fwrite contract (implMDA) *)
      intros m2 Ft fc2 junk2 z5 z6 z7 z14 z15 z16 z17 z28 z29 z30 z31 LN2 MU2 WM2 MI2 ST2 SSP2 FRM2.
      assert (SO2 : stdout_file m2 (psa_so st)).
      { first [solve [eapply stdout_file_munchA; [exact SO1| exact MU2| apply dj_snp_imgS; [exact LY| clear - LY; lia]..]]]. }
      assert (SZ2 : stk_shz0 psegs m2 (ac_sp F) ARM_STACK_A) by (exact (szk_snpS F m1 m2 LY SZ1 MU2)).
      assert (BA2 : BaseA glob_shzA F d st m2).
      { first [solve [exact (A_s0win.BaseA_munch_S0 AI glob_shzA GS_FRAME F d st st m1 m2 _ BA1 MU2 WM2 MI2 (win_snpS F) LY SZ2 SO2
                               IB3 BB (proj1 BBF) (proj2 BBF))]]. }
      pose proof BA2 as (errv2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PENV2).
      pose proof PENV2 as (ASH2 & _ & RCL2 & _).
      assert (SHL2 : rw_cells psegs m2 (shadow_of (ac_fr F) + 141) (A_tr_S0.shl_cells 0)).
      { first [solve [eapply rw_cells_transport; [exact SHL1| exact MU2| exact WM2|]; apply dj_snp_bandS; [exact LY| |];
                      unfold A_tr_S0.shl_cells; cbn [cells_size csize map repeat app Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
                      rewrite A_minvA.shadow_of_div; clear - LF0 LFA; unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia]]. }
      assert (BAT2 : bytes_at psegs m2 (ac_fr F + A_TR_LINE) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.F_fmt_fp_lib.zb bs)).
      { first [solve [pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ LN2) as BL;
                      cbn [cells_bytes cbytes] in BL; rewrite BSE; exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) BL))]]. }
      assert (SZD2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz psegs m2 (ac_fr F + A_TR_LINE) (zlength bs)).
      { first [solve [apply shz0_shz; [clear - LF0; unfold A_TR_LINE; lia| clear - LBS LNZ; lia|];
                      eapply ShadowKitA.shz0_sub; [| | | | | exact (A_s0kit.line_shz0_s0 m2 (ac_fr F) ltac:(clear - LF0; lia)
                        ltac:(clear - LF32; Z.div_mod_to_equations; lia) ltac:(clear - LFA; unfold SHB, HIGHMEM_LO in *; lia) SHL2)];
                      clear - LF0 LFA LBS LNZ; unfold A_TR_LINE, SHB, HIGHMEM_LO in *; lia]]. }
      apply ExecF.evtF_done.
      eapply ImplAKit.implMDA_mono.
      { eapply A_s0kit.implMDA_keepsA.
        - apply A_s0kit.implMDA_of_implAM.
          eapply (FWR (fun s0 so => eq_refl) (fun s0 so so' => eq_refl) RNG).
          (* 1 *) 1: first [exact SO2].
          (* 2 *) 1: first [exact BAT2].
          (* 3 *) 1: first [exact BYb].
          (* 4 *) 1: first [solve [rewrite LBS; clear - LNZ; lia]].
          (* 5 .. 8 *) 1: first [reflexivity]. 1: first [reflexivity].
          1: first [solve [rewrite LBS; reflexivity]]. 1: first [reflexivity].
          (* 9 *) 1: first [solve [rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit by exact SP64; exact ST2]].
          (* 10 *) 1: first [solve [rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit by exact SP64;
                                    clear - ALS; unfold CalleeFw6a.FW_STK, ARM_STACK_A in *; lia]].
          (* 11 *) 1: first [solve [clear - ALO AL; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH; lia]].
          (* 12 *) 1: first [solve [rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit by exact SP64;
                                    clear - ES1 AAB AB47; lia]].
          (* 13 .. 15 *) 1: first [exact SSP2]. 1: first [exact MI2]. 1: first [exact ASH2].
          (* 16 .. 18 *)
          1: first [solve [left; rewrite LBS; clear - LFL LNZ; unfold A_TR_LINE; lia]].
          1: first [solve [right; clear - LF0; unfold A_TR_LINE; lia]].
          1: first [solve [right; clear - LF0; unfold A_TR_LINE; lia]].
          (* 19 *) 1: first [exact SZD2].
          (* 20 *) 1: first [solve [eapply A_s0kit.asan_win_shrink; [exact AWD1| rewrite LBS; clear - LNZ; lia| exact WM2]]].
          (* 21 *) 1: first [exact RCL2].
          (* 22 *) 1: first [solve [rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit by exact SP64;
                                    eapply ExecF.rng_sub; [exact FP1| |]; clear - ALS TOP; lia]].
          (* 23 *) 1: first [exact FP3].
          (* 24 *) 1: first [solve [eapply ExecF.rng_sub; [exact FP8| |]; rewrite ?LBS; clear - LNZ; unfold A_TR_LINE; lia]].
          (* 25 *) 1: first [solve [pose proof FP9 as FP9'; rewrite A_minvA.shadow_of_div in FP9'; rewrite LBS;
                       unfold CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
                         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF;
                       rewrite !Z.shiftr_div_pow2 by (clear - LNZ; lia); change (2 ^ 3) with 8;
                       eapply ExecF.rng_sub; [exact FP9'| |]; clear - LF32 LF0 LNZ; unfold A_TR_LINE, SHB in *; Z.div_mod_to_equations; lia]].
          (* 26 *) 1: first [exact (proj1 PENR)].
        - apply (A_s0kit.stdout_fwritex_kA psa_m (fun v s => eq_refl)). }
      (* fwrite's post as s0_fwq *)
      cbv beta. intros [] s3 RNG3 ms3 ((-> & PO) & HK).
      destruct PO as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m3 & -> & MU3 & WM3 & MI3 & ST3 & SO3 & SSP3).
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit in MU3, ST3 by exact SP64.
      unfold s0_fwq. split; [reflexivity|]. split; [exact HK|].
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even A_tr_S0.A_TR_FWR)
        by (clear - FRM2; unfold A_tr_S0.A_TR_FWR; lia).
      exists t0, t1, t2, (Z_to_bv 64 (zlength bs)), a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, Ft, fc2, m3.
      split; [reflexivity|]. split; [exact FRM2|].
      split.
      { first [solve [eapply munch_trans; [eapply munch_trans; [eapply munch_weaken; [apply sub_fp_msS| exact MU1]
                                                            | eapply munch_weaken; [apply sub_fp_snpS| exact MU2]]
                                        | eapply munch_weaken; [apply sub_fp_fwS| exact MU3]]]]. }
      split; [first [solve [eapply wmono_trans; [exact WM1| eapply wmono_trans; [exact WM2| exact WM3]]]]|].
      split; [exact MI3|]. split; [exact SO3|].
      split.
      { first [solve [eapply rw_cells_transport; [| exact MU3| exact WM3|];
                      [eapply rw_cells_transport; [exact VZ1| exact MU2| exact WM2|
                        apply dj_snp_vS; [exact LY| clear - LY; lia| cbn; clear - LY; unfold A_V_SIZE; lia]]
                      | apply dj_fw_frS; [exact LY| clear - LY; unfold V_A, A_V_OFF; lia| cbn; clear - LY; unfold V_A, A_V_OFF; lia]]]]. }
      split.
      { first [solve [eapply rw_cells_transport; [exact SHL2| exact MU3| exact WM3|]; apply dj_fw_bandS; [exact LY| |];
                      unfold A_tr_S0.shl_cells; cbn [cells_size csize map repeat app Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
                      rewrite A_minvA.shadow_of_div; clear - LF0 LFA; unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia]]. }
      split.
      { first [solve [
          lazymatch type of LN2 with rw_cells _ _ _ ?lc =>
            assert (LNm : rw_cells psegs m2 (ac_fr F + A_TR_LINE) ([] ++ CB (cells_size lc) (cells_bytes lc) :: []))
              by (apply rw_cells_merge; cbn [app]; rewrite ?app_nil_r; exact LN2);
            replace (cells_size lc) with 240%nat in LNm by (cbn -[Z.to_nat Z.sub]; clear - LNZ; lia)
          end;
          cbn [app] in LNm; eexists; eapply rw_cells_transport; [exact LNm| exact MU3| exact WM3|];
          apply dj_fw_frS; [exact LY| clear - LY; unfold A_TR_LINE; lia| cbn; clear - LY; unfold A_TR_LINE; lia]]]. }
      first [exact (szk_fwS F m2 m3 LY SZ2 MU3)].
    - (* fwrite's return target_run+0x3cc4: the poison back (A_tr_S0_ps), then the post *)
      intros [] s3 RNG3 ms3 HQ. unfold s0_fwq in HQ.
      destruct HQ as (-> & HK & u5 & u6 & u7 & u10 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u28 & u29 & u30 & u31 & Ft & fc3 & m3
                      & -> & FRM3 & MU3 & WM3 & MI3 & SO3 & VZ3 & SHL3 & (line3 & LN3) & SZ3).
      pose proof LY as (LF32 & LF0 & LFL & LAL & LLS & LSA & LA47 & LS32 & LFA & LESP).
      eapply (A_tr_S0.A_tr_S0_ps RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)).
      1: first [exact SHL3].
      1: first [solve [eapply ExecF.rng_sub; [exact FP9| clear - FP9; lia| clear - FP9; lia]]].
      1: first [exact MI3].
      intros m4 v10 SHL4 MU4 WM4 MI4.
      apply ExecF.evtF_done.
      (* the whole window from m to m4 *)
      assert (MUT : munch (s0_ws F) m m4) by (eapply munch_trans; [exact MU3| eapply munch_weaken; [apply sub_fp_psS| exact MU4]]).
      assert (WMT : wmono psegs m m4) by (eapply wmono_trans; [exact WM3| exact WM4]).
      pose proof (s0_ws_winS F LY) as WT.
      assert (SZ4 : stk_shz0 psegs m4 (ac_sp F) ARM_STACK_A) by (exact (szk_psS F m3 m4 LY SZ3 MU4)).
      assert (SO4 : stdout_file m4 (psa_so s3)).
      { first [solve [eapply stdout_file_munchA; [exact SO3| exact MU4| apply dj_ps_imgS; [exact LY| clear - LY; lia]..]]]. }
      split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl|].
      do 19 eexists. exists s.
      split; [first [reflexivity]|].
      split; [exact FRM3|].
      split.
      { (* SummedA at the new D-state: FreedA over V's record with arena = live = 0 *)
        split; [| split; [first [reflexivity]| first [reflexivity]]].
        exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_arena c 0 0).
        split.
        { first [solve [apply A_s0kit.VAT_join_s0;
            [ eapply rw_cells_munchD; [exact VLO| exact MUT|]; apply dj_ws_dataS; [exact LY| clear - LY; lia| | | | | |];
              cbn [cells_size csize firstn vcells_lo Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
              clear - LFL LF0 LFA LAL LLS LSA LA47 LESP; unfold V_A, A_V_OFF, SHB, HIGHMEM_LO in *; lia
            | eapply rw_cells_transport; [exact VZ3| exact MU4| exact WM4|];
              apply dj_ps_frS; [exact LY| clear - LY; unfold V_A, A_V_OFF; lia| cbn; clear - LY; unfold V_A, A_V_OFF; lia]
            | eapply rw_cells_munchD; [exact VHI| exact MUT|]; apply dj_ws_dataS; [exact LY| clear - LY; lia| | | | | |];
              cbn [cells_size csize vcells_hi Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
              clear - LFL LF0 LFA LAL LLS LSA LA47 LESP; unfold V_A, A_V_OFF, SHB, HIGHMEM_LO in *; lia]]]. }
        split.
        { first [solve [subst d2; pose proof REL as RL; unfold vm_rel in RL |- *; dvcbn_in RL; dvcbn;
            repeat match type of RL with _ /\ _ => destruct RL as [? RL] end; repeat split; try assumption; try reflexivity]]. }
        split.
        { first [solve [subst d2; destruct WF; constructor; dvcbn; first [assumption | (clear - FRM; lia)]]]. }
        split; [first [solve [cbn [mv_arena OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_arena]; clear - FRM; lia]]|].
        split.
        { first [solve [rewrite HK; exact (A_s0win.AHEAP_frame_S0 AI F (ac_L F) RNG (psa_m st) m m4 _ HP MUT WMT WT LY FK5 ACI_FILE ACI_BUF)]]. }
        split.
        { (* dsl.c's statics (image cells) are apart from the whole window *)
          destruct ST0 as ((armed & AR & A1) & A2 & A3 & A4 & A5 & A6 & A7).
          refine (conj (ex_intro _ armed (conj AR _)) (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
          all: eapply rw_cells_munchD; [eassumption| exact MUT|].
          all: apply dj_ws_dataS; [exact LY| clear - LY; lia| | | | | |].
          all: cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
          all: first [solve [clear - LFL LF0 LFA LAL LLS LSA LA47 LESP AL; unfold V_A, A_V_OFF, SHB, HIGHMEM_LO, ARM_STACK_A in *; lia]]. }
        split.
        { first [solve [eapply shz0_munchA; [exact SHZV| exact MUT|]; apply dj_ws_shS; [exact LY| clear - LY; lia| | | |];
            rewrite ?nshz_val by (clear - LF0; unfold V_A, A_V_OFF, A_V_SIZE; lia); rewrite ?A_minvA.shadow_of_div;
            clear - LF32 LFL LF0 LFA LAL LLS LSA LA47 LESP AL;
            unfold V_A, A_V_OFF, A_V_SIZE, SHB, HIGHMEM_LO, ARM_STACK_A in *; Z.div_mod_to_equations; lia]]. }
        split.
        { first [solve [apply (BaseA_d_eqA F d); [reflexivity| reflexivity| reflexivity| reflexivity|];
            exact (A_s0win.BaseA_munch_S0 AI glob_shzA GS_FRAME F d st s3 m m4 _ BASE MUT WMT MI4 WT LY SZ4 SO4 IB3 BB
                     (proj1 BBF) (proj2 BBF))]]. }
        first [solve [eapply A_minvA.vhull_okA_mono; [exact VHU| exact WMT| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl]]]. }
      split.
      { (* sprivA across the whole window (S0 writes no slot: s' = s) *)
        first [solve [eapply (A_s0win.sprivA_munch_S0 F SPE s sv m m4 _ SPR MUT WMT WT LY);
            [ clear - ESP TS; rewrite <- ESP in TS; unfold A_TR_REAL; lia
            | clear - SAB AB47; lia
            | exists line3; eapply rw_cells_transport; [exact LN3| exact MU4| exact WM4|];
              apply dj_ps_frS; [exact LY| clear - LY; unfold A_TR_LINE; lia| cbn; clear - LY; unfold A_TR_LINE; lia]
            | unfold A_tr_S0.shl_cells in SHL4; exact SHL4]]]. }
      split; [exact SLI|].
      split; [exact ERP|].
      split.
      { first [solve [exact (A_s0win.presFA_S0 AI F SPE m m4 _ RNG (psa_m st) HP MUT WMT WT LY FK5 FKA)]]. }
      intros af H. exact H.
  Qed.
End FrS0.
