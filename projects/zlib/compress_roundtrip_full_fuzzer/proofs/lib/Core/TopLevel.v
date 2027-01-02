(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/compress_roundtrip_full_fuzzer/proofs/lib/ubsan_halts/TopLevel.v, SHA-256
   315383aefc692e4d51cc6d862bd84c6710b0afb33a1d06155ba9d678499ca7fd; one text for this file and
   projects/zlib/compress_roundtrip_full_fuzzer/proofs/lib/asan_agrees/TopLevel.v, SHA-256
   044b483cf424a0f8c357a88a92668716aaeda31974b0d277c74ec8444e11231c,
   projects/zlib/compress_roundtrip_full_fuzzer/proofs/lib/asan_ubsan_agrees/TopLevel.v, SHA-256
   41f80cb3c57b7d869d2833a177f34f0e47eece3d2633914c47e4db2584912add,
   projects/zlib/compress_roundtrip_full_fuzzer/proofs/lib/plain_halts/TopLevel.v, SHA-256
   3978ce5a44f62697dea5ca4fb2427ea01795fe0c231aa7e8b09dbdf1e4f8138d,
   projects/zlib/compress_roundtrip_full_fuzzer/proofs/lib/ubsan_agrees/TopLevel.v, SHA-256
   4e0bccf2f5c06749cc829c3c7b961d69b8a92e3bb6039df7f9a458f3eafea050; it loads the files of this library and names them
   by path *)
(* the shared part (everything above the image lines) restated at rocq-linux-process-semantics .
   At a run reads every step against [run_segments segs inp sp mbase = segs ++ vdso_segments ...]
   (Run.v l.328) and starts from [with_vdso (vdso_run_init (ed_vdso draw)) (init_model ...)] (Run.v l.1435).
   Shape (B), the        of: every tree stays over the image's list [segs]; the TRANSFER section
   carries a tree over [segs] to the run's list.  It needs no premise on the run: the vDSO pair is never executable
   ([vdso_nonexec], perms "r--"), the run's list puts [segs] FIRST, so a fetch, load or store that the image answers
   gets the same answer over [segs ++ V] ([step_app]), and every vDSO arm of [sstep_cfg] needs
   [mi_account_step ... = MachineUnmodeled] (Run.v l.2256), which no step of a tree is.  The transfer lemmas follow
   the simdjson       (projects/simdjson/fuzz_parser/proofs/lib/
   TopLevel.v l.195-480); [at_node_lift] is written for this tree's eleven nodes.
             (          ,                   ): the hub has thirteen nodes (NFstat, NGetcwd lifted as NRead); minv_init
   takes valid_image; run_of_tree takes no_pick (the round-trip         ITreeFO, gzio's Pick). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Vdso Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem DecodeC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Frame ubsan_halts.Lib.Exec ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes
  ubsan_halts.Lib.RegsEquiv ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITreeFO
  Core.Lib.RegsEquivFO.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.FO.FOCore.
Import ListNotations.
Open Scope bv_scope.

Definition prog_tree (R : Type) : Type := ProcInput -> ExecEntry -> itree node R.

(* port727: 's launch takes (segs pc ph sp mbase draw inp) (Lib/RegsEquiv init_ms).  The argument list of
   [ms0] is unchanged. *)
Definition ms0 (segs : list Segment) (pc : N) (ph : PhdrInfo)
    (en : ExecEntry) (inp : ProcInput) : machine_state :=
  init_ms segs pc ph (en_sp en) (en_mmap_base en) (en_draw en) inp.

(* port727: the run's initial model as [Run.init_config] builds it: the entry's vDSO draw is installed by
   [with_vdso].  The argument list of [mo0] is unchanged. *)
Definition mo0 (segs : list Segment) (lim : Z) (en : ExecEntry) (inp : ProcInput) : Model :=
  with_vdso (vdso_run_init (ed_vdso (en_draw en)))
    (init_model (segments_reserved segs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp).

Lemma init_config_eq : forall segs pc ph lim en inp,
  init_config segs pc ph (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) lim inp
  = mkCfg (init_machine_state segs pc ph (en_sp en) (en_mmap_base en) (en_draw en) inp) (mo0 segs lim en inp).
Proof. reflexivity. Qed.

Lemma mo0_alloc_top : forall segs lim en inp,
  alloc_top (m_vmmaps (mo0 segs lim en inp)) = (bv_unsigned (en_sp en) - stack_max_size)%Z.
Proof. reflexivity. Qed.

Lemma mo0_alloc_top_ceiling : forall segs pc ph lim en inp,
  in_va_size inp = Sv48 ->
  valid_entry (mkImage segs pc ph) en inp ->
  alloc_top (m_vmmaps (mo0 segs lim en inp)) = @alloc_ceiling (ceiling_of_sp (bv_unsigned (en_sp en))).
Proof.
  intros segs pc ph lim en inp Hsv48 Hve. rewrite (valid_entry_sv48 _ _ _ Hsv48) in Hve.
  destruct en as [sp brk mb rnd]. destruct Hve as (Hsp & _ & _ & _). destruct Hsp as (H1 & H2 & H3).
  rewrite mo0_alloc_top. cbn [en_sp]. unfold sp_window_lo, sp_window_hi, stack_max_size in *.
  rewrite ceiling_of_sp_eq; [reflexivity| lia | exact H3].
Qed.

Lemma mo0_not_halted : forall segs lim en inp, m_halted (mo0 segs lim en inp) = None.
Proof. reflexivity. Qed.

(* port727: [with_vdso] rebuilds the VM subsystem's vDSO field only; [minv] does not read it. *)
Lemma minv_with_vdso : forall v m, minv m -> minv (with_vdso v m).
Proof. intros v m H. unfold minv in *. exact H. Qed.

(* port727: [minv] carries the launch fact [m_channel_reader = true],
   which [Run.valid_input] pins ([Run.valid_input_channel_reader]). *)
Lemma mo0_minv : forall segs lim en inp, in_channel_reader inp = true -> valid_image inp -> minv (mo0 segs lim en inp).
Proof. intros segs lim en inp Hrdr Hvi. unfold mo0. apply minv_with_vdso, minv_init; assumption. Qed.

(* port727: the same launch fact from [Run.valid_input_either] (the consumers that quantify over it). *)
Lemma valid_input_either_channel_reader : forall inp, valid_input_either inp -> in_channel_reader inp = true.
Proof.
  intros inp H. red in H.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  assumption.
Qed.

Lemma ms0_svc : forall segs pc ph en inp, ms_svc_pending (ms0 segs pc ph en inp) = None.
Proof. reflexivity. Qed.

Definition tree_ok {R : Type} (segs : list Segment) (pc : N) (ph : PhdrInfo) (lim : Z)
    (t : prog_tree R) (Q : R -> machine_state -> Prop) : Prop :=
  forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input inp ->
    impl segs (at_node segs) (t inp en) Q (ms0 segs pc ph en inp)
    /\ leaves_unreachable_m nstep (t inp en) (mo0 segs lim en inp)
    /\ tsafe nstep nsafe (t inp en) (mo0 segs lim en inp).

Definition tree_traces {R : Type} (t : itree node R) (mo : Model) : list event -> Prop :=
  fun tr => exists full, ttrace nstep nexit t mo full /\ is_prefix tr full.

Definition trees_equiv {RS RT : Type} (segsS : list Segment) (pcS : N) (phS : PhdrInfo)
    (segsT : list Segment) (pcT : N) (phT : PhdrInfo) (tS : prog_tree RS) (tT : prog_tree RT) : Prop :=
  forall enS enT inp,
    valid_entry (mkImage segsS pcS phS) enS inp ->
    valid_entry (mkImage segsT pcT phT) enT inp ->
    valid_input inp ->
    trace_equiv (tree_traces (tS inp enS) (mo0 segsS source_alloc_limit enS inp))
                (tree_traces (tT inp enT) (mo0 segsT target_alloc_limit enT inp)).

(* ------------------------------------------------------------------------- *)
(* port727: THE TRANSFER (shape (B)).  A step that succeeds over [segs]      *)
(* succeeds over [segs ++ tail] with the same result when [tail] is never    *)
(* executable; the ROM field, which no step reads, is carried along.         *)
(* ------------------------------------------------------------------------- *)

Lemma fs_app_some : forall segs tail a n s,
  find_segment segs a n = Some s -> find_segment (segs ++ tail) a n = Some s.
Proof.
  induction segs as [|s0 r IH]; intros tail a n s; [intro H; discriminate H|].
  cbn [find_segment app].
  match goal with |- context [if ?c then _ else _] => destruct c end; [auto| apply IH].
Qed.

Lemma fs_app_none : forall segs tail a n,
  find_segment segs a n = None -> find_segment (segs ++ tail) a n = find_segment tail a n.
Proof.
  induction segs as [|s0 r IH]; intros tail a n; [intros _; reflexivity|].
  cbn [find_segment app].
  match goal with |- context [if ?c then _ else _] => destruct c end; [intro H; discriminate H| apply IH].
Qed.

Lemma fs_in : forall l a n s, find_segment l a n = Some s -> In s l.
Proof.
  induction l as [|s0 r IH]; intros a n s; [intro H; discriminate H|].
  cbn [find_segment].
  match goal with |- context [if ?c then _ else _] => destruct c end.
  - intro H. injection H as <-. left. reflexivity.
  - intro H. right. exact (IH _ _ _ H).
Qed.

Lemma mr_app : forall segs tail a n x,
  memory_read segs a n = Some x -> memory_read (segs ++ tail) a n = Some x.
Proof.
  intros segs tail a n x. unfold memory_read.
  destruct (find_segment segs (bv_unsigned a) (Z.of_N n)) as [s|] eqn:E; [|intro H; discriminate H].
  rewrite (fs_app_some segs tail _ _ _ E). auto.
Qed.

Lemma ov_read_app : forall segs tail n m a bs,
  ov_read_bytes segs m a n = Some bs -> ov_read_bytes (segs ++ tail) m a n = Some bs.
Proof.
  intros segs tail n. induction n as [|n IH]; intros m a bs; cbn [ov_read_bytes]; [auto|].
  destruct (m a) as [b|].
  - destruct (ov_read_bytes segs m (a + 1) n) as [rest|] eqn:E1; [|intro H; discriminate H].
    rewrite (IH _ _ _ E1). auto.
  - destruct (memory_read segs a 1) as [[|b l]|] eqn:Emr; [intro H; discriminate H| |intro H; discriminate H].
    rewrite (mr_app segs tail _ _ _ Emr).
    destruct (ov_read_bytes segs m (a + 1) n) as [rest|] eqn:E1; [|intro H; discriminate H].
    rewrite (IH _ _ _ E1). auto.
Qed.

Lemma wview_app : forall segs tail m a b,
  wview segs m a = Some b -> wview (segs ++ tail) m a = Some b.
Proof.
  intros segs tail m a b. unfold wview. destruct (m a); [auto|].
  destruct (find_segment segs (bv_unsigned a) 1) as [s|] eqn:E; [|intro H; discriminate H].
  rewrite (fs_app_some segs tail _ _ _ E). auto.
Qed.

Lemma store_ok_app : forall segs tail m n a,
  store_ok segs m a n = true -> store_ok (segs ++ tail) m a n = true.
Proof.
  intros segs tail m n. induction n as [|n IH]; intros a; cbn [store_ok]; [auto|].
  destruct (wview segs m a) as [b|] eqn:E; [|intro H; discriminate H].
  rewrite (wview_app segs tail m a b E). apply IH.
Qed.

Lemma interp_app : forall segs tail t m r,
  interp_eff_accesses segs t m = MachineOk r -> interp_eff_accesses (segs ++ tail) t m = MachineOk r.
Proof.
  intros segs tail t. induction t as [c|c|c|c|c|c|n a k IH|n a v k IH]; intros m r; cbn [interp_eff_accesses];
    try (intro H; discriminate H); try (intro H; exact H).
  - destruct (ov_read_bytes segs m a (width_bytes n)) as [bs|] eqn:E.
    + rewrite (ov_read_app segs tail _ _ _ _ E).
      lazymatch goal with |- context [interp_eff_accesses segs ?t0 ?m0] =>
        destruct (interp_eff_accesses segs t0 m0) as [rep| |] eqn:E2 end;
        [|intro H; discriminate H|intro H; discriminate H].
      rewrite (IH _ _ _ E2). auto.
    + destruct (range_meets_vvar segs a (width_bytes n)); intro H; discriminate H.
  - destruct (store_ok segs m a (width_bytes n)) eqn:E; [|intro H; discriminate H].
    rewrite (store_ok_app segs tail _ _ _ E).
    lazymatch goal with |- context [interp_eff_accesses segs ?t0 ?m0] =>
      destruct (interp_eff_accesses segs t0 m0) as [rep| |] eqn:E2 end;
      [|intro H; discriminate H|intro H; discriminate H].
    rewrite (IH _ _ E2). auto.
Qed.

Lemma decode_app : forall segs tail st w r,
  decode_exec_accesses segs st w = MachineOk r -> decode_exec_accesses (segs ++ tail) st w = MachineOk r.
Proof.
  intros segs tail st w r. unfold decode_exec_accesses.
  destruct (is_ecall w); [auto|].
  destruct (decode_any w) as [[i isz]|]; [|auto].
  lazymatch goal with |- context [interp_eff_accesses segs ?t0 ?m0] =>
    destruct (interp_eff_accesses segs t0 m0) as [rep| |] eqn:E end;
    [|intro H; discriminate H|intro H; discriminate H].
  rewrite (interp_app segs tail _ _ _ E). auto.
Qed.

Lemma fetch_failure_not_ok : forall segs m a st, fetch_failure segs m a <> MachineOk st.
Proof.
  intros segs m a st. unfold fetch_failure. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; discriminate.
Qed.

Section NonExecTail.
  Variables (segs tail : list Segment).
  Hypothesis NX : Forall (fun s => seg_executable s = false) tail.

  Lemma code_read_app : forall a n, code_read (segs ++ tail) a n = code_read segs a n.
  Proof.
    intros a n. unfold code_read.
    destruct (find_segment segs (bv_unsigned a) (Z.of_N n)) as [s|] eqn:E.
    - rewrite (fs_app_some segs tail _ _ _ E). reflexivity.
    - rewrite (fs_app_none segs tail _ _ E).
      destruct (find_segment tail (bv_unsigned a) (Z.of_N n)) as [s|] eqn:E2; [|reflexivity].
      apply fs_in in E2. rewrite Forall_forall in NX. rewrite (NX s E2). reflexivity.
  Qed.

  Lemma code_read_ov_app : forall m a n, code_read_ov (segs ++ tail) m a n = code_read_ov segs m a n.
  Proof.
    intros m a n. unfold code_read_ov.
    destruct (find_segment segs (bv_unsigned a) (Z.of_N n)) as [s|] eqn:E.
    - rewrite (fs_app_some segs tail _ _ _ E). reflexivity.
    - rewrite (fs_app_none segs tail _ _ E).
      destruct (find_segment tail (bv_unsigned a) (Z.of_N n)) as [s|] eqn:E2; [|reflexivity].
      apply fs_in in E2. rewrite Forall_forall in NX. rewrite (NX s E2). reflexivity.
  Qed.

  Lemma fetch_word_app : forall a, fetch_word (segs ++ tail) a = fetch_word segs a.
  Proof. intros a. unfold fetch_word. rewrite code_read_app. reflexivity. Qed.

  Lemma fetch_word_ov_app : forall m a, fetch_word_ov (segs ++ tail) m a = fetch_word_ov segs m a.
  Proof. intros m a. unfold fetch_word_ov. rewrite code_read_ov_app. reflexivity. Qed.

  Lemma fetch_half_any_app : forall m a, fetch_half_any (segs ++ tail) m a = fetch_half_any segs m a.
  Proof. intros m a. unfold fetch_half_any, fetch_half, fetch_half_ov. rewrite code_read_app, code_read_ov_app. reflexivity. Qed.

  Lemma fetch_tail_any_app : forall m a, fetch_tail_any (segs ++ tail) m a = fetch_tail_any segs m a.
  Proof. intros m a. unfold fetch_tail_any. rewrite !fetch_half_any_app. reflexivity. Qed.

  Lemma step_app : forall st st',
    RiscvSemantics.step segs st = MachineOk st' -> RiscvSemantics.step (segs ++ tail) st = MachineOk st'.
  Proof using segs tail NX.
    intros st st'. unfold RiscvSemantics.step, step_accesses.
    rewrite fetch_word_app, fetch_word_ov_app, fetch_tail_any_app.
    destruct (fetch_word segs (ms_pc st)) as [w|].
    { destruct (decode_exec_accesses segs st w) as [rep| |] eqn:E; cbn [drop_access_report]; intro H; try discriminate H.
      rewrite (decode_app segs tail _ _ _ E). exact H. }
    destruct (fetch_word_ov segs (ms_mem st) (ms_pc st)) as [w|].
    { destruct (decode_exec_accesses segs st w) as [rep| |] eqn:E; cbn [drop_access_report]; intro H; try discriminate H.
      rewrite (decode_app segs tail _ _ _ E). exact H. }
    destruct (fetch_tail_any segs (ms_mem st) (ms_pc st)) as [w|].
    { destruct (decode_exec_accesses segs st w) as [rep| |] eqn:E; cbn [drop_access_report]; intro H; try discriminate H.
      rewrite (decode_app segs tail _ _ _ E). exact H. }
    destruct (fetch_failure segs (ms_mem st) (ms_pc st)) eqn:FF; cbn [drop_access_report]; intro H; try discriminate H.
    exfalso. exact (fetch_failure_not_ok _ _ _ _ FF).
  Qed.
End NonExecTail.

(* A machine state with its ROM replaced. *)
Definition set_rom (r : word -> option byte) (ms : machine_state) : machine_state :=
  {| ms_regs := ms_regs ms; ms_fregs := ms_fregs ms; ms_pc_val := ms_pc_val ms;
     ms_svc_pending := ms_svc_pending ms; ms_resv := ms_resv ms; ms_fcsr := ms_fcsr ms;
     ms_mem := ms_mem ms; ms_rom := r |}.

Lemma dec_set_rom : forall sg r st w st',
  drop_access_report (decode_exec_accesses sg st w) = MachineOk st' ->
  drop_access_report (decode_exec_accesses sg (set_rom r st) w) = MachineOk (set_rom r st').
Proof.
  intros sg r st w st'. unfold decode_exec_accesses.
  cbn [set_rom ms_regs ms_fregs ms_pc_val ms_fcsr ms_resv ms_mem ms_rom ms_svc_pending].
  destruct (is_ecall w).
  - cbn [drop_access_report access_value]. intro H. injection H as <-. reflexivity.
  - destruct (decode_any w) as [[i isz]|]; [|destruct (is_defined_illegal w); cbn [drop_access_report]; intro H; discriminate H].
    lazymatch goal with |- context [interp_eff_accesses sg ?t0 ?m0] =>
      destruct (interp_eff_accesses sg t0 m0) as [rep| |] end;
      [| cbn [drop_access_report]; intro H; discriminate H | cbn [drop_access_report]; intro H; discriminate H].
    destruct (access_value _ rep) as [c m']. cbn [drop_access_report access_value].
    intro H. injection H as <-. reflexivity.
Qed.

Lemma step_set_rom : forall sg r st st',
  RiscvSemantics.step sg st = MachineOk st' -> RiscvSemantics.step sg (set_rom r st) = MachineOk (set_rom r st').
Proof.
  intros sg r st st'. unfold RiscvSemantics.step, step_accesses.
  change (ms_pc (set_rom r st)) with (ms_pc st). change (ms_mem (set_rom r st)) with (ms_mem st).
  destruct (fetch_word sg (ms_pc st)) as [w|]; [apply dec_set_rom|].
  destruct (fetch_word_ov sg (ms_mem st) (ms_pc st)) as [w|]; [apply dec_set_rom|].
  destruct (fetch_tail_any sg (ms_mem st) (ms_pc st)) as [w|]; [apply dec_set_rom|].
  destruct (fetch_failure sg (ms_mem st) (ms_pc st)) eqn:FF; cbn [drop_access_report]; intro H; try discriminate H.
  exfalso. exact (fetch_failure_not_ok _ _ _ _ FF).
Qed.

Lemma mstep_lift : forall segs tail r ms ms',
  Forall (fun s => seg_executable s = false) tail ->
  mstep segs ms ms' -> mstep (segs ++ tail) (set_rom r ms) (set_rom r ms').
Proof.
  intros segs tail r ms ms' NX [Hs H]. split; [exact Hs|].
  apply step_set_rom. exact (step_app segs tail NX _ _ H).
Qed.

Lemma evt_lift : forall segs tail r (P : machine_state -> Prop) ms,
  Forall (fun s => seg_executable s = false) tail ->
  evt segs P ms -> evt (segs ++ tail) (fun ms' => exists msp, ms' = set_rom r msp /\ P msp) (set_rom r ms).
Proof.
  intros segs tail r P ms NX (ms1 & Hm & HP). exists (set_rom r ms1). split; [|exists ms1; split; [reflexivity| exact HP]].
  clear HP. induction Hm as [m0|m0 m2 m3 H1 H2 IH].
  - apply msteps_refl.
  - eapply msteps_cons; [exact (mstep_lift segs tail r _ _ NX H1)| exact IH].
Qed.

(* Lib/Mem is loaded (through Lib/Exec) but not imported here: its names are written qualified. *)
Lemma mrd_app : forall segs tail m a b, Mem.mrd segs m a = Some b -> Mem.mrd (segs ++ tail) m a = Some b.
Proof.
  intros segs tail m a b. unfold Mem.mrd, seg_rom. destruct (m a); [auto|].
  destruct (memory_read segs a 1) as [[|b0 l]|] eqn:E; [intro H; discriminate H| |intro H; discriminate H].
  rewrite (mr_app segs tail _ _ _ E). auto.
Qed.

Lemma bytes_at_app_tail : forall segs tail m a bs, Mem.bytes_at segs m a bs -> Mem.bytes_at (segs ++ tail) m a bs.
Proof.
  intros segs tail m a bs (H1 & H2 & H3). split; [exact H1|]. split; [exact H2|].
  intros i Hi. specialize (H3 i Hi). destruct (nth_error bs i) as [b|] eqn:E.
  - apply mrd_app. exact H3.
  - apply nth_error_None in E. lia.
Qed.

Lemma wr_at_app_tail : forall segs tail m a n, Mem.wr_at segs m a n -> Mem.wr_at (segs ++ tail) m a n.
Proof.
  intros segs tail m a n (H1 & H2 & H3). split; [exact H1|]. split; [exact H2|].
  intros i Hi Hw. apply (H3 i Hi).
  destruct (wview segs m (Mem.wa (a + i))) as [b|] eqn:E; [|reflexivity].
  rewrite (wview_app segs tail _ _ _ E) in Hw. discriminate Hw.
Qed.

(* The node facts over [segs] hold over [segs ++ tail] at the state whose ROM is the run list's: only NWritev,
   NOpen (the ROM and the bytes they read) and NRead (the writable range) mention the list. *)
Lemma at_node_lift : forall segs tail n ms,
  at_node segs n ms -> at_node (segs ++ tail) n (set_rom (seg_rom (segs ++ tail)) ms).
Proof.
  intros segs tail n ms H.
  (* the eight nodes that do not mention the list: their facts read the registers and the pending call only *)
  (*            21 nodes; NOpenF, NWriteF and NUnlinkat read the list (the ROM and the bytes they name) *)
  destruct n; cbn [at_node] in H |- *;
    [idtac | idtac | idtac | exact H | exact H | exact H | exact H | exact H | exact H | exact H | exact H | idtac | idtac | exact H | exact H | idtac | exact H | exact H | exact H | idtac | idtac | idtac].
  { (* NWritev *)
    destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & _ & H8 & iovs & H9 & H10).
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|].
    split; [exact H6|]. split; [reflexivity|]. split; [exact H8|].
    exists iovs. split; [apply bytes_at_app_tail; exact H9|].
    clear -H10. induction H10 as [|iov bs l1 l2 HP HF IH]; [constructor|].
    constructor; [|exact IH].
    destruct HP as (A & B & C). split; [exact A|]. split; [exact B|]. apply bytes_at_app_tail. exact C. }
  { (* NOpen *)
    destruct H as (H1 & H2 & H3 & H4 & _ & H6 & H7).
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [reflexivity|].
    split; [apply bytes_at_app_tail; exact H6| exact H7]. }
  { (* NRead *)
    destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|].
    split; [exact H6|]. split; [exact H7|]. apply wr_at_app_tail. exact H8. }
  { (* NOpenF *)
    destruct H as (H1 & H2 & H3 & H4 & _ & H6).
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [reflexivity|].
    apply bytes_at_app_tail; exact H6. }
  { (* NWriteF *)
    destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & _ & buf & H8 & H9 & H10 & H11).
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|].
    split; [exact H6|]. split; [reflexivity|]. exists buf. split; [exact H8|]. split; [exact H9|].
    split; [exact H10|]. apply bytes_at_app_tail; exact H11. }
  { (* NUnlinkat *)
    destruct H as (H1 & H2 & H3 & H4 & _ & H6).
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [reflexivity|].
    apply bytes_at_app_tail; exact H6. }
  { (* NFstat *)
    destruct H as (H1 & H2 & H3 & H4 & H5 & H6).
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|].
    apply wr_at_app_tail. exact H6. }
  { (* NGetcwd *)
    destruct H as (H1 & H2 & H3 & H4 & H5 & H6).
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|].
    apply wr_at_app_tail. exact H6. }
  { (* NOpenR (          h6a): as NOpen *)
    destruct H as (H1 & H2 & H3 & H4 & _ & H6 & H7).
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [reflexivity|].
    split; [apply bytes_at_app_tail; exact H6| exact H7]. }
Qed.

Lemma nret_set_rom : forall r ms rsp, nret (set_rom r ms) rsp = set_rom r (nret ms rsp).
Proof. reflexivity. Qed.

(* THE TRANSFER LEMMA: a tree over [segs] is a tree over [segs ++ tail] from the state whose ROM is the run list's,
   with its postcondition read through the same ROM swap. *)
Lemma impl_lift : forall segs tail {R} (t : itree node R) (Q : R -> machine_state -> Prop) ms,
  Forall (fun s => seg_executable s = false) tail ->
  impl segs (at_node segs) t Q ms ->
  impl (segs ++ tail) (at_node (segs ++ tail)) t
       (fun r ms' => exists msp, ms' = set_rom (seg_rom (segs ++ tail)) msp /\ Q r msp)
       (set_rom (seg_rom (segs ++ tail)) ms).
Proof.
  intros segs tail R t. induction t as [r|n k IH|k IH]; intros Q ms NX H; cbn [impl] in H |- *.
  - exact (evt_lift segs tail _ _ ms NX H).
  - eapply evt_mono; [exact (evt_lift segs tail (seg_rom (segs ++ tail)) _ ms NX H)|].
    intros ms' (msp & -> & Hat & Hk). split; [apply at_node_lift; exact Hat|].
    intros rsp. rewrite nret_set_rom. apply IH; [exact NX| apply Hk].
  - (* gzio's Pick: the machine does not step; the refinement names its bytes *)
    destruct H as [bs H]. exists bs. apply IH; [exact NX| exact H].
Qed.

(* The vDSO pair is read-only ("r--", Run.v l.290) and is no reservation of the binary. *)
Local Transparent vdso_segments.

Lemma vdso_nonexec : forall kb (sp mbase : word),
  Forall (fun s => seg_executable s = false) (vdso_segments kb sp mbase).
Proof.
  intros kb sp mbase. unfold vdso_segments. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c end; repeat constructor.
Qed.

Lemma run_segments_reserved : forall segs inp (sp mbase : word),
  segments_reserved (run_segments segs inp sp mbase) = segments_reserved segs.
Proof.
  (* [Run.segments_reserved]'s filter is stdpp's (over [Is_true]), so the stdpp lemma is named *)
  intros segs inp sp mbase. unfold segments_reserved, run_segments.
  rewrite list_basics.list.filter_app.
  match goal with |- context [?F (vdso_segments ?kb ?s ?m)] =>
    replace (F (vdso_segments kb s m)) with (@nil Segment)
      by (unfold vdso_segments; cbv zeta; match goal with |- context [if ?c then _ else _] => destruct c end;
          reflexivity)
  end.
  rewrite app_nil_r. reflexivity.
Qed.

Global Opaque vdso_segments.

Lemma set_rom_ms0 : forall segs tail pc ph en inp,
  set_rom (seg_rom (segs ++ tail)) (ms0 segs pc ph en inp)
  = init_ms (segs ++ tail) pc ph (en_sp en) (en_mmap_base en) (en_draw en) inp.
Proof. reflexivity. Qed.

(* port727: the run's initial configuration over the run's list: the same model [mo0]. *)
Lemma init_config_run_eq : forall segs pc ph lim en inp,
  init_config (run_segments segs inp (en_sp en) (en_mmap_base en)) pc ph (en_sp en) (en_brk en) (en_mmap_base en)
              (en_draw en) lim inp
  = mkCfg (init_machine_state (run_segments segs inp (en_sp en) (en_mmap_base en)) pc ph (en_sp en) (en_mmap_base en)
                              (en_draw en) inp)
          (mo0 segs lim en inp).
Proof.
  intros segs pc ph lim en inp. unfold init_config, mo0.
  rewrite run_segments_reserved. reflexivity.
Qed.

(* port727: the run reads the run's list [segs ++ vdso_segments ...]; the model is [mo0]. *)
Lemma run_eq : forall segs pc ph lim en inp,
  run (mkImage segs pc ph) lim en inp =
  let vsegs := segs ++ vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en) in
  let c0 := mkCfg (init_machine_state vsegs pc ph (en_sp en) (en_mmap_base en) (en_draw en) inp) (mo0 segs lim en inp) in
  {| bh_traces := obs_trace vsegs c0;
     bh_errors := reaches_error vsegs c0;
     bh_all_errors := all_traces_error vsegs c0;
     bh_unmodeled := reaches_unmodeled vsegs c0 |}.
Proof.
  intros segs pc ph lim [sp brk mb rnd] inp. cbn [run en_sp en_mmap_base en_draw en_brk].
  unfold mo0. cbn [en_sp en_mmap_base en_draw en_brk].
  rewrite <- (run_segments_reserved segs inp sp mb). reflexivity.
Qed.

Lemma run_scfg_eq : forall cfg segs pc ph lim en inp,
  run_scfg cfg (mkImage segs pc ph) lim en inp =
  let vsegs := segs ++ vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en) in
  let c0 := mkCfg (init_machine_state vsegs pc ph (en_sp en) (en_mmap_base en) (en_draw en) inp) (mo0 segs lim en inp) in
  {| bh_traces := obs_trace_cfg vsegs cfg c0;
     bh_errors := reaches_error_cfg vsegs cfg c0;
     bh_all_errors := all_traces_error_cfg vsegs cfg c0;
     bh_unmodeled := reaches_unmodeled_cfg vsegs cfg c0 |}.
Proof.
  intros cfg segs pc ph lim [sp brk mb rnd] inp. cbn [run_scfg en_sp en_mmap_base en_draw en_brk].
  unfold mo0. cbn [en_sp en_mmap_base en_draw en_brk].
  rewrite <- (run_segments_reserved segs inp sp mb). reflexivity.
Qed.

(** Since the forced-only port the node relation is sound for the FILTERED run at the zlib re-issue's
    configuration ([Nodes.nodes_sound_fo]), so a tree describes [run_scfg alloc_forced_cfg].
    port727: the tree over [segs] is carried to the run's list by [impl_lift]; [nodes_sound_fo] holds for every
    list.  New premise: the launch's channel reader ([mo0_minv]). *)
Lemma run_of_tree : forall {R : Type} segs pc ph lim (t : itree node R) (Q : R -> machine_state -> Prop) en inp,
  in_channel_reader inp = true -> valid_image inp ->
  no_pick t ->
  impl segs (at_node segs) t Q (ms0 segs pc ph en inp) ->
  leaves_unreachable_m nstep t (mo0 segs lim en inp) ->
  tsafe nstep nsafe t (mo0 segs lim en inp) ->
  trace_equiv (bh_traces (run_scfg alloc_forced_cfg (mkImage segs pc ph) lim en inp)) (tree_traces t (mo0 segs lim en inp))
  /\ ~ bh_errors (run_scfg alloc_forced_cfg (mkImage segs pc ph) lim en inp)
  /\ ~ bh_unmodeled (run_scfg alloc_forced_cfg (mkImage segs pc ph) lim en inp).
Proof.
  intros R segs pc ph lim t Q en inp Hrdr Hvi Hnp Himpl Hleaves Hsafe.
  pose proof (mo0_minv segs lim en inp Hrdr Hvi) as Hminv.
  rewrite run_scfg_eq. cbv zeta. cbn [bh_traces bh_errors bh_unmodeled].
  set (V := vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en)).
  destruct (init_behaviour_eqv_cfg (segs ++ V) alloc_forced_cfg pc ph (en_sp en) (en_mmap_base en) (en_draw en) inp
              (mo0 segs lim en inp))
    as (Htr & Herr & _ & Hunm).
  pose proof (impl_lift segs V t Q (ms0 segs pc ph en inp) (vdso_nonexec _ _ _) Himpl) as Himpl'.
  rewrite set_rom_ms0 in Himpl'.
  pose proof (nodes_sound_fo (segs ++ V)) as NS.
  split; [| split].
  - intros tr. rewrite (Htr tr). unfold tree_traces.
    apply (impl_run_traces2_cfg alloc_forced_cfg node (segs ++ V) (at_node (segs ++ V)) nstep nexit minv nsafe NS t _ _ _ Hnp
             Himpl' Hleaves (mo0_not_halted _ _ _ _) Hminv Hsafe).
  - rewrite Herr.
    apply (impl_run_safe2_cfg alloc_forced_cfg node (segs ++ V) (at_node (segs ++ V)) nstep nexit minv nsafe NS t _ _ _
             Himpl' Hleaves (mo0_not_halted _ _ _ _) Hminv Hsafe).
  - rewrite Hunm.
    apply (impl_run_modeled2_cfg alloc_forced_cfg node (segs ++ V) (at_node (segs ++ V)) nstep nexit minv nsafe NS t _ _ _
             Himpl' Hleaves (mo0_not_halted _ _ _ _) Hminv Hsafe).
Qed.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
