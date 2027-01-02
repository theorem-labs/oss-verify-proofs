(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/EquivShared.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67: its definition diag_short (lines 448-452), here diag_small with its
   bound written as a number; the rest of this file is new; lia's entry points first run ZArithSel's hypothesis
   selection (Local redefinitions after its Requires). *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/Driver.v (lines 104-130: the body of
   main_model after read_all, here BODY over any allocator),
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/EquivProg.v (lines 134-135:
   zlength_app'), projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/PropExec.v (lines
   467-468: u8_range) and projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/ModelInv.v (lines
   187-188: zlength_skipn_le), all at theorem-labs/oss-verify-proofs@07c9dc0b0c67; the other definitions and lemmas are
   new; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof
   using lines that clear unused section variables on 24 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 2 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; comments that gave a merged file's path give its new place; lines that got too long are broken; a new
   comment says what the modules hold; the proofs are the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PAPieces.v,
   sha256 40663ce202083281e11b94eee00edd7d80872bbc5ff35c7d606e38c8fa8fba64;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PAMain.v,
   sha256 95d385bc703c4c2a8847c2776047ab8cd4824b6d345e77d81e12e2c47c24822b. *)
(* 2 modules, each named after the file that it was; other files name them AllocatorLemma_PAMainAndPAPieces.<module>.
   What they hold:
   - definitions, statements and proofs about the program over any allocator that meets the allocator laws: PAPieces,
     PAMain. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation Strings.String Strings.Ascii.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.Fs LinuxProcessSem.State LinuxProcessSem.Run LinuxProcessSem.Sys.Fs.Namei.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require ITree Nodes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim Monad Stdio
  ProgramModel Driver ProgA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require PATot OTraces OModel AllocatorLemma_PASemAndPALaws.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.

Module PAPieces.
(** * PAPieces: the pieces of the ASan-allocator lemma, as statements

    THE SPLIT.  [PALaws.progA_model_stmt] is proved from four statements
    here:
    - [stdio_stmt] (module PAStdio of AllocatorLemma_PARead.v): the driver's output functions, over
      any state with a stdout lens: a diagnostic writes its bytes to fd 2;
      the first [printf("%d\n", 0)] writes "0\n" to fd 1 (the line buffer
      turns off after the first write's TIOCGWINSZ fails); later ones only
      buffer; the exit flush writes the buffer.  No allocator in it.
    - [read_loop_stmt] (module PALoop of AllocatorLemma_PARead.v): the read loop of [Driver.read_all]
      on an open regular file, over any allocator with [AllocLaws]: the
      reads, the regrowth, the 64 MiB refusal.  It may use [stdio_stmt].
    - [read_open_stmt] (module PARead of AllocatorLemma_PARead.v): the rest of [Driver.read_all]: the
      open and its five cases, the first buffer, the directory ".", the
      close.  From [read_loop_stmt] it gives [read_all_stmt]: the outcomes
      are a diagnostic and [RdExit], or [RdDone] with the file's bytes and
      one live block.
    - [compose_stmt] (module PAMain): [main_model] and [exit_model] around
      them: the argument check, the header, [target_run] (the payload
      block, the calls, their lines, the free), the exit, and the trace
      sets against [OModel.model].
    Then [progA_model_stmt] is [compose_stmt] applied to [stdio_stmt] and
    to [read_open_stmt] applied to [read_loop_stmt].
    Each piece is both directions: [msound] (every path of the program is
    one of the outcomes) and [mreach] (an outcome is reached by a path).

    No axiom, no parameter, no unfinished proof. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio
  ProgramModel.Harness ProgramModel.Adapter Driver ProgA.
Import PATot OTraces OModel AllocatorLemma_PASemAndPALaws.PASem AllocatorLemma_PASemAndPALaws.PALaws.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** ** One outcome, both directions *)

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Section Exact.
Context {St : Type}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable Phi : node -> Model -> Prop.

(** Every path that returns ends at [(a, s', mo')] with trace [tr], no
    path exits, and one path does reach it. *)
Definition mexact {R} (c : Monad.M St R) (s : St) (mo : Model) (a : R) (s' : St) (mo' : Model) (tr : list event) : Prop :=
  msound step Phi c s mo (fun a1 s1 mo1 tr1 => a1 = a /\ s1 = s' /\ mo1 = mo' /\ tr1 = tr) (fun _ => False)
  /\ mreach step c s mo a s' mo' tr.
End Exact.

(** ** Piece 1: the output functions *)

(** The stdout state after the first line: line buffering off, [p] waiting. *)
Definition so_buffered (p : list Z) : stdout_st := mkStdout true p false false.

(** A diagnostic's argument fits the bounds [valid_argv] gives. *)
Definition diag_small (d : diag_msg) : Prop :=
  match d with
  | DUsage a | DCannotOpen a | DReadError a => zlength a <= 131071
  | _ => True
  end.

Section StdioStmt.
Context {St : Type}.
Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable Phi : node -> Model -> Prop.

Definition stdio_hyps : Prop :=
  (forall v s, get_so (set_so v s) = v)
  /\ (forall v w s, set_so v (set_so w s) = set_so v s)
  /\ (forall s, set_so (get_so s) s = s)
  /\ (forall n mo r mo' e, drv_node n -> (step n mo r mo' e <-> nstep n mo r mo' e)).

Definition stdio_facts : Prop :=
  (forall d (s : St) mo, diag_small d ->
     mexact step Phi (s_diag d) s mo tt s mo (W 2 (to_bytes (diag_bytes d))))
  /\ (forall s mo, get_so s = stdout_init ->
     mexact step Phi (s_emit get_so set_so 0) s mo tt (set_so (so_buffered []) s) mo (W 1 (to_bytes [48; 10])))
  /\ (forall p s mo, get_so s = so_buffered p -> zlength p <= 1022 ->
     mexact step Phi (s_emit get_so set_so 0) s mo tt (set_so (so_buffered (p ++ [48; 10])) s) mo [])
  /\ (forall s mo, get_so s = stdout_init ->
     mexact step Phi (stdout_exit_flush get_so set_so) s mo tt s mo [])
  /\ (forall p s mo, get_so s = so_buffered p -> zlength p <= 1024 ->
     mexact step Phi (stdout_exit_flush get_so set_so) s mo tt (set_so (so_buffered []) s) mo (W 1 (to_bytes p))).
End StdioStmt.

Definition stdio_stmt : Prop :=
  forall St get_so set_so step Phi,
    @stdio_hyps St get_so set_so step -> @stdio_facts St get_so set_so step Phi.

(** ** Piece 2: reading the input file *)

(** The file [main] reads at [path], when the open can reach it. *)
Definition path_file (path : list byte) (fs : Fs.Fs) : option (list byte) :=
  if (4096 <=? length path)%nat then None
  else if list_byte_eqb path [] then None
  else if list_byte_eqb path dot_path then None
  else fs_lookup fs path.

(** The diagnostics [read_all] may end with: the open refused (always
    possible), a read of the directory ".", a file of 64 MiB or more. *)
Definition rd_exit_msg (path : list byte) (fs : Fs.Fs) (msg : list byte) : Prop :=
  msg = msg_cannot_open path
  \/ (list_byte_eqb path dot_path = true /\ msg = msg_read_error path)
  \/ (exists data, path_file path fs = Some data /\ OModel.MAX_INPUT <= Z.of_nat (length data) /\ msg = msg_refused).

(** The contents [read_all] may end with: the whole file, below 64 MiB. *)
Definition rd_done (path : list byte) (fs : Fs.Fs) (content : list Z) : Prop :=
  exists data, path_file path fs = Some data /\ Z.of_nat (length data) < OModel.MAX_INPUT
               /\ content = map bv_unsigned data.

Section ReadStmt.
Variable A : AAlloc.
Variable step2 : node -> Model -> resp -> Model -> list event -> Prop.
Variable Phi2 : node -> Model -> Prop.
Variable K : AllocLaws A step2 Phi2.

Definition rd_post (path : list byte) (s : ASt A) (mo : Model)
    (r : rd_result (ptr:=aptr A)) (s' : ASt A) (mo' : Model) (tr : list event) : Prop :=
  a_so A s' = a_so A s /\ m_fs mo' = m_fs mo /\ fds012 (m_fds mo') /\
  match r with
  | RdExit => exists msg, rd_exit_msg path (m_fs mo) msg /\ tr = W 2 msg
  | RdDone buf content =>
      tr = [] /\ rd_done path (m_fs mo) content
      /\ exists cap, AI K [(buf, cap)] s' mo' /\ al_cost K s' <= CKq (al_QOV K) 10
  end.

Definition read_all_facts : Prop :=
  forall rs (path : list byte) s mo,
    Z.of_nat (length path) <= 131071 -> Fs.path_eqb path Namei.dotdot_path = false ->
    AI K [] s mo -> fds_ok (m_fds mo) -> al_cost K s <= 0 ->
    let c := read_all (ioA A) (amalloc A) (afree A) rs (map bv_unsigned path) in
    msound step2 Phi2 c s mo (rd_post path s mo) (fun _ => False)
    /\ (tglob step2 Phi2 (c s) mo ->
        (forall msg, rd_exit_msg path (m_fs mo) msg ->
           exists s' mo', mreach step2 c s mo RdExit s' mo' (W 2 msg) /\ rd_post path s mo RdExit s' mo' (W 2 msg))
        /\ (forall content, rd_done path (m_fs mo) content ->
           exists buf s' mo', mreach step2 c s mo (RdDone buf content) s' mo' []
                              /\ rd_post path s mo (RdDone buf content) s' mo' [])).
End ReadStmt.

Definition read_all_stmt : Prop :=
  stdio_stmt -> forall A step2 Phi2 (K : AllocLaws A step2 Phi2), read_all_facts A step2 Phi2 K.

(** ** Piece 2a: the read loop on an open regular file *)

Section LoopStmt.
Variable A : AAlloc.
Variable step2 : node -> Model -> resp -> Model -> list event -> Prop.
Variable Phi2 : node -> Model -> Prop.
Variable K : AllocLaws A step2 Phi2.

(** The loop's one outcome on a file of bytes [data]: the 64 MiB refusal,
    or the whole file in one live block.  The descriptor stays open. *)
Definition rl_post (fd : Z) (data : list byte) (s : ASt A) (mo : Model)
    (r : rd_result (ptr:=aptr A)) (s' : ASt A) (mo' : Model) (tr : list event) : Prop :=
  a_so A s' = a_so A s /\ m_fs mo' = m_fs mo /\ fds012 (m_fds mo')
  /\ fd_lookup (m_fds mo') (Z_to_bv 64 fd) <> None /\
  match r with
  | RdExit => OModel.MAX_INPUT <= Z.of_nat (length data) /\ tr = W 2 msg_refused
  | RdDone buf content =>
      Z.of_nat (length data) < OModel.MAX_INPUT /\ tr = [] /\ content = map bv_unsigned data
      /\ exists cap, AI K [(buf, cap)] s' mo' /\ al_cost K s' <= CKq (al_QOV K) 10
  end.

Definition read_loop_facts : Prop :=
  forall rs fd (path : list byte) data buf s mo,
    fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFile path (Z_to_bv 64 0)) ->
    fs_lookup (m_fs mo) path = Some data ->
    AI K [(buf, 65536)] s mo -> fds012 (m_fds mo) -> al_cost K s <= CKq (al_QOV K) 0 ->
    let c := mloop READ_FUEL (read_loop_body (ioA A) (amalloc A) (afree A) rs fd (map bv_unsigned path))
                   (mkRd buf 65536 []) in
    msound step2 Phi2 c s mo (rl_post fd data s mo) (fun _ => False)
    /\ (tglob step2 Phi2 (c s) mo ->
        exists r s' mo' tr, mreach step2 c s mo r s' mo' tr /\ rl_post fd data s mo r s' mo' tr).
End LoopStmt.

Definition read_loop_stmt : Prop :=
  stdio_stmt -> forall A step2 Phi2 (K : AllocLaws A step2 Phi2), read_loop_facts A step2 Phi2 K.

Definition read_open_stmt : Prop := read_loop_stmt -> read_all_stmt.

(** ** The composition *)

Definition compose_stmt : Prop := stdio_stmt -> read_all_stmt -> progA_model_stmt.

Lemma progA_model_of_pieces :
  compose_stmt -> stdio_stmt -> read_open_stmt -> read_loop_stmt -> progA_model_stmt.
Proof. intros C S O L. exact (C S (O L)). Qed.
End PAPieces.

Module PAMain.
(** * PAMain: the composition of the ASan-allocator lemma

    [compose_stmt]: from the output functions ([stdio_stmt]) and the input
    reading ([read_all_stmt]), the driver over any allocator with
    [AllocLaws] has the one model's traces at [o_forced].

    THE MODEL SIDE.  [model o_forced argv fs] is the prefix closure of a set
    of complete traces, [XM argv fs] ([model_pc]): a message on fd 2 and
    exit 2 ([FD]), or the lines on fd 1 and exit 0 ([FS]).

    THE PROGRAM SIDE.  [PASem.ptr_of_exits]: the program's traces are the
    prefix closure of its exit traces, once every path that returns is
    ruled out and every trace of [XM] is an exit trace.  [mspec] carries
    both directions through the binds.

    No axiom, no parameter, no unfinished proof. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation
  Stdlib.Strings.String Stdlib.Strings.Ascii.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio
  ProgramModel.Harness ProgramModel.Adapter Driver ProgA.
Import PATot OTraces OModel AllocatorLemma_PASemAndPALaws.PASem AllocatorLemma_PASemAndPALaws.PALaws PAPieces.
Import ListNotations.
Import ITree.Exc.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Open Scope Z_scope.

(** ** The model's complete traces *)

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Definition FD (msg : list byte) (fs : Fs.Fs) : list event := W 2 msg ++ [ExitEv (exit_code 2) fs].
Definition FS (calls : nat) (fs : Fs.Fs) : list event := W 1 (rc_lines calls) ++ [ExitEv (exit_code 0) fs].

(** The header of a file below 64 MiB: a message, or the number of calls. *)
Definition body_out (data : list byte) : list byte + nat :=
  if (length data <? 6)%nat then inl msg_short
  else
    let b0 := bv_unsigned (nth 0 data (Z_to_bv 8 0)) in
    let b1 := bv_unsigned (nth 1 data (Z_to_bv 8 0)) in
    let b2 := bv_unsigned (nth 2 data (Z_to_bv 8 0)) in
    let config_len := Z.to_nat ((b0 + 256 * b1) mod 32768) in
    if (length data <? 6 + config_len)%nat then inl msg_overrun
    else inr (match config_len with O => 1%nat | _ => S (Z.to_nat (b2 mod 4)) end).

Definition die_msg (argv : list (list byte)) (fs : Fs.Fs) (msg : list byte) : Prop :=
  match argv with
  | [_; path] =>
      rd_exit_msg path fs msg
      \/ exists data, path_file path fs = Some data /\ Z.of_nat (length data) < OModel.MAX_INPUT
                      /\ body_out data = inl msg
  | _ => msg = msg_usage (hd [] argv)
  end.

Definition ok_calls (argv : list (list byte)) (fs : Fs.Fs) (calls : nat) : Prop :=
  match argv with
  | [_; path] =>
      exists data, path_file path fs = Some data /\ Z.of_nat (length data) < OModel.MAX_INPUT
                   /\ body_out data = inr calls
  | _ => False
  end.

Definition XM (argv : list (list byte)) (fs : Fs.Fs) : list event -> Prop :=
  fun tr => (exists msg, die_msg argv fs msg /\ tr = FD msg fs)
            \/ (exists calls, ok_calls argv fs calls /\ tr = FS calls fs).

Lemma t_die_pc : forall msg fs, t_eq (t_die msg fs) (pclose (fun tr => tr = FD msg fs)).
Proof.
  intros msg fs. unfold t_die.
  eapply t_eq_trans; [apply t_emit_cong, pclose_exit|].
  eapply t_eq_trans; [apply pclose_emit; eexists; reflexivity|].
  apply pclose_ext. intros tr. unfold FD. split; [intros (x & -> & ->); reflexivity | intros ->; eexists; split; reflexivity].
Qed.

Definition t_succ (calls : nat) (fs : Fs.Fs) : TSet := t_emit (W 1 (rc_lines calls)) (t_exit (exit_code 0) fs).

Lemma t_succ_pc : forall calls fs, t_eq (t_succ calls fs) (pclose (fun tr => tr = FS calls fs)).
Proof.
  intros calls fs. unfold t_succ.
  eapply t_eq_trans; [apply t_emit_cong, pclose_exit|].
  eapply t_eq_trans; [apply pclose_emit; eexists; reflexivity|].
  apply pclose_ext. intros tr. unfold FS. split; [intros (x & -> & ->); reflexivity | intros ->; eexists; split; reflexivity].
Qed.

Lemma t_body_fo : forall data fs, Z.of_nat (length data) < OModel.MAX_INPUT ->
  t_body o_forced data fs = match body_out data with inl msg => t_die msg fs | inr calls => t_succ calls fs end.
Proof.
  intros data fs H. unfold t_body, body_out. cbv zeta.
  replace (OModel.MAX_INPUT <=? Z.of_nat (length data)) with false by (symmetry; apply Z.leb_gt; exact H).
  destruct (length data <? 6)%nat; [reflexivity|].
  match goal with |- context [if (length data <? ?n)%nat then _ else _] => destruct (length data <? n)%nat end;
    [reflexivity|].
  unfold t_target_run. match goal with |- context [match ?x with O => _ | S _ => _ end] =>
    lazymatch x with (_ - _)%nat => destruct x end end; reflexivity.
Qed.

Lemma existsb_false : forall {T} (l : list T), existsb (fun _ => false) l = false.
Proof. intros T l. induction l as [|x l IH]; [reflexivity|]. exact IH. Qed.

Lemma list_byte_eqb_dot_len : forall p, list_byte_eqb p dot_path = true -> length p = 1%nat.
Proof.
  intros [|c [|c' p]] H; [discriminate| reflexivity|].
  cbn in H. rewrite andb_false_r in H. discriminate.
Qed.

Lemma list_byte_eqb_nil : forall p, list_byte_eqb p [] = true -> p = [].
Proof. intros [|c p] H; [reflexivity| discriminate]. Qed.

Lemma XM_cannot_only : forall a path fs, path_file path fs = None -> list_byte_eqb path dot_path = false ->
  forall tr, tr = FD (msg_cannot_open path) fs <-> XM [a; path] fs tr.
Proof.
  intros a path fs Hp Hd tr. unfold XM, die_msg, ok_calls, rd_exit_msg. rewrite Hp, Hd. split.
  - intros ->. left. exists (msg_cannot_open path). split; [left; left; reflexivity| reflexivity].
  - intros [(msg & [[-> | [[[=] _] | (d & [=] & _)]] | (d & [=] & _)] & ->) | (c & (d & [=] & _) & _)].
    reflexivity.
Qed.

Lemma XM_dot : forall a path fs, path_file path fs = None -> list_byte_eqb path dot_path = true ->
  forall tr, (tr = FD (msg_cannot_open path) fs \/ tr = FD (msg_read_error path) fs) <-> XM [a; path] fs tr.
Proof.
  intros a path fs Hp Hd tr. unfold XM, die_msg, ok_calls, rd_exit_msg. rewrite Hp, Hd. split.
  - intros [->| ->]; left.
    + exists (msg_cannot_open path). split; [left; left; reflexivity| reflexivity].
    + exists (msg_read_error path). split; [left; right; left; split; reflexivity| reflexivity].
  - intros [(msg & [[-> | [[_ ->] | (d & [=] & _)]] | (d & [=] & _)] & ->) | (c & (d & [=] & _) & _)]; auto.
Qed.

Lemma XM_big : forall a path fs data, path_file path fs = Some data -> list_byte_eqb path dot_path = false ->
  OModel.MAX_INPUT <= Z.of_nat (length data) ->
  forall tr, (tr = FD (msg_cannot_open path) fs \/ tr = FD msg_refused fs) <-> XM [a; path] fs tr.
Proof.
  intros a path fs data Hp Hd Hb tr. unfold XM, die_msg, ok_calls, rd_exit_msg. rewrite Hp, Hd. split.
  - intros [->| ->]; left.
    + exists (msg_cannot_open path). split; [left; left; reflexivity| reflexivity].
    + exists msg_refused. split; [left; right; right; exists data; auto| reflexivity].
  - intros [(msg & [[-> | [[[=] _] | (d & [=<-] & _ & ->)]] | (d & [=<-] & Hs & _)] & ->) | (c & (d & [=<-] & Hs & _) & _)];
      auto; lia.
Qed.

Lemma XM_file : forall a path fs data, path_file path fs = Some data -> list_byte_eqb path dot_path = false ->
  Z.of_nat (length data) < OModel.MAX_INPUT ->
  forall tr, (tr = FD (msg_cannot_open path) fs
              \/ match body_out data with inl msg => tr = FD msg fs | inr calls => tr = FS calls fs end)
             <-> XM [a; path] fs tr.
Proof.
  intros a path fs data Hp Hd Hs tr. unfold XM, die_msg, ok_calls, rd_exit_msg. rewrite Hp, Hd. split.
  - intros [->|H].
    + left. exists (msg_cannot_open path). split; [left; left; reflexivity| reflexivity].
    + destruct (body_out data) as [msg|calls] eqn:E.
      * left. exists msg. split; [|exact H]. right. exists data. auto.
      * right. exists calls. split; [|exact H]. exists data. auto.
  - intros [(msg & [[-> | [[[=] _] | (d & [=<-] & Hb & _)]] | (d & [=<-] & _ & E)] & ->) | (c & (d & [=<-] & _ & E) & ->)].
    + left. reflexivity.
    + lia.
    + right. rewrite E. reflexivity.
    + right. rewrite E. reflexivity.
Qed.

Lemma XM_usage : forall argv fs, (match argv with [_; _] => False | _ => True end) ->
  forall tr, tr = FD (msg_usage (hd [] argv)) fs <-> XM argv fs tr.
Proof.
  intros argv fs Ha tr. unfold XM, die_msg, ok_calls.
  destruct argv as [|a [|path [|b rest]]]; try contradiction;
    (split; [intros ->; left; eexists; split; reflexivity
            | intros [(msg & -> & ->) | (c & [] & _)]; reflexivity]).
Qed.

Theorem model_pc : forall argv fs, t_eq (model o_forced argv fs) (pclose (XM argv fs)).
Proof.
  intros argv fs. unfold model, t_main.
  destruct argv as [|a [|path [|b rest]]];
    try (eapply t_eq_trans; [apply t_die_pc| apply pclose_ext; apply XM_usage; exact I]).
  assert (Halt : forall msg T P, t_eq T (pclose P) ->
            t_eq (t_alt2 (t_die msg fs) T) (pclose (fun tr => tr = FD msg fs \/ P tr))).
  { intros msg T P H. eapply t_eq_trans; [apply t_alt2_cong; [apply t_die_pc| exact H]| apply pclose_alt2]. }
  destruct (4096 <=? length path)%nat eqn:E1.
  { eapply t_eq_trans; [apply t_die_pc| apply pclose_ext; apply XM_cannot_only].
    - unfold path_file. rewrite E1. reflexivity.
    - destruct (list_byte_eqb path dot_path) eqn:E; [|reflexivity].
      apply list_byte_eqb_dot_len in E. apply Nat.leb_le in E1. lia. }
  destruct (list_byte_eqb path []) eqn:E2.
  { apply list_byte_eqb_nil in E2. subst path.
    eapply t_eq_trans; [apply t_die_pc| apply pclose_ext; apply XM_cannot_only]; reflexivity. }
  destruct (list_byte_eqb path dot_path) eqn:E3.
  { assert (Hp : path_file path fs = None) by (unfold path_file; rewrite E1, E2, E3; reflexivity).
    eapply t_eq_trans; [apply (Halt _ _ (fun tr => tr = FD (msg_read_error path) fs)); apply t_die_pc|].
    apply pclose_ext. apply XM_dot; assumption. }
  destruct (fs_lookup fs path) as [data|] eqn:E4.
  2:{ eapply t_eq_trans; [apply t_die_pc| apply pclose_ext; apply XM_cannot_only]; [|exact E3].
      unfold path_file. rewrite E1, E2, E3. exact E4. }
  assert (Hp : path_file path fs = Some data) by (unfold path_file; rewrite E1, E2, E3; exact E4).
  unfold t_read_all, t_allocs. cbn [refusable o_forced]. rewrite existsb_false.
  destruct (Z_le_gt_dec OModel.MAX_INPUT (Z.of_nat (length data))) as [Hb|Hs].
  - unfold t_body. replace (OModel.MAX_INPUT <=? Z.of_nat (length data)) with true by (symmetry; apply Z.leb_le; exact Hb).
    eapply t_eq_trans; [apply (Halt _ _ (fun tr => tr = FD msg_refused fs)); apply t_die_pc|].
    apply pclose_ext. apply (XM_big a path fs data); assumption.
  - rewrite t_body_fo by lia.
    eapply t_eq_trans;
      [apply (Halt _ _ (fun tr => match body_out data with inl msg => tr = FD msg fs | inr calls => tr = FS calls fs end))|].
    + destruct (body_out data); [apply t_die_pc| apply t_succ_pc].
    + apply pclose_ext. apply XM_file; [assumption| assumption| lia].
Qed.

(** ** Both directions through a bind *)

Section Spec.
Context {St : Type}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable Phi : node -> Model -> Prop.

(** Every path that returns meets [Q], no path exits, and one path that
    returns, if the program is safe, meets [Q]. *)
Definition mspec {R} (c : Monad.M St R) (s : St) (mo : Model) (Q : R -> St -> Model -> list event -> Prop) : Prop :=
  msound step Phi c s mo Q (fun _ => False)
  /\ (tglob step Phi (c s) mo -> exists a s' mo' tr, mreach step c s mo a s' mo' tr /\ Q a s' mo' tr).

Lemma mspec_ret : forall {R} (a : R) s mo Q, Q a s mo [] -> mspec (mret a) s mo Q.
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]).
  intros R a s mo Q H. split; [apply msound_ret; exact H|].
  intros _. exists a, s, mo, []. split; [apply mreach_ret| exact H].
Qed.

Lemma mspec_conseq : forall {R} (c : Monad.M St R) s mo Q Q',
  mspec c s mo Q -> (forall a s' mo' tr, Q a s' mo' tr -> Q' a s' mo' tr) -> mspec c s mo Q'.
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]).
  intros R c s mo Q Q' [H1 H2] HQ. split.
  - eapply msound_conseq; [exact H1| exact HQ| auto].
  - intros G. destruct (H2 G) as (a & s' & mo' & tr & R1 & HQ1). exists a, s', mo', tr. auto.
Qed.

Lemma mspec_bind : forall {R1 R2} (m : Monad.M St R1) (k : R1 -> Monad.M St R2) s mo Q1 Q,
  mspec m s mo Q1 ->
  (forall a s1 mo1 tr1, Q1 a s1 mo1 tr1 -> mreach step m s mo a s1 mo1 tr1 ->
     mspec (k a) s1 mo1 (fun b s2 mo2 tr2 => Q b s2 mo2 (tr1 ++ tr2))) ->
  mspec (mbind m k) s mo Q.
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]).
  intros R1 R2 m k s mo Q1 Q [S1 C1] Hk. split.
  - eapply msound_bind; [exact S1| | auto].
    intros a s1 mo1 tr1 HQ HR. exact (proj1 (Hk a s1 mo1 tr1 HQ HR)).
  - intros G. destruct (C1 (tglob_bind_first step Phi m k s mo G)) as (a & s1 & mo1 & tr1 & R1' & HQ1).
    destruct (proj2 (Hk a s1 mo1 tr1 HQ1 R1') (tglob_bind_reach step Phi m k s mo a s1 mo1 tr1 G R1'))
      as (b & s2 & mo2 & tr2 & R2' & HQ2).
    exists b, s2, mo2, (tr1 ++ tr2). split; [eapply mreach_bind; eassumption| exact HQ2].
Qed.

Lemma mspec_exact : forall {R} (c : Monad.M St R) s mo a s' mo' tr Q,
  mexact step Phi c s mo a s' mo' tr -> Q a s' mo' tr -> mspec c s mo Q.
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]).
  intros R c s mo a s' mo' tr Q [H1 H2] HQ. split.
  - eapply msound_conseq; [exact H1| | auto]. intros a1 s1 mo1 tr1 (-> & -> & -> & ->). exact HQ.
  - intros _. exists a, s', mo', tr. auto.
Qed.

Lemma mexact_ret : forall {R} (a : R) (s : St) mo, mexact step Phi (mret a) s mo a s mo [].
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]).
  intros R a s mo. split; [apply msound_ret; auto| apply mreach_ret].
Qed.

Lemma mexact_bind : forall {R1 R2} (m : Monad.M St R1) (k : R1 -> Monad.M St R2) s mo a s1 mo1 tr1 b s2 mo2 tr2,
  mexact step Phi m s mo a s1 mo1 tr1 -> mexact step Phi (k a) s1 mo1 b s2 mo2 tr2 ->
  mexact step Phi (mbind m k) s mo b s2 mo2 (tr1 ++ tr2).
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]).
  intros R1 R2 m k s mo a s1 mo1 tr1 b s2 mo2 tr2 [S1 R1'] [S2 R2']. split.
  - eapply msound_bind; [exact S1| | intros ? []].
    intros a' s1' mo1' tr1' (-> & -> & -> & ->) _.
    eapply msound_conseq; [exact S2| | intros ? []].
    intros b' s2' mo2' tr2' (-> & -> & -> & ->). auto.
  - eapply mreach_bind; eassumption.
Qed.

Lemma mexact_eq : forall {R} (c : Monad.M St R) s mo a s' mo' tr a2 s2 tr2,
  mexact step Phi c s mo a s' mo' tr -> a = a2 -> s' = s2 -> tr = tr2 -> mexact step Phi c s mo a2 s2 mo' tr2.
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]). intros R c s mo a s' mo' tr a2 s2 tr2 H <- <- <-.
  exact H. Qed.
End Spec.

(** ** Lines, bytes and header arithmetic *)

(** [k] lines "0\n". *)
Definition rep (k : nat) : list Z := concat (repeat [48; 10] k).

Lemma zlength_app' : forall {T} (a b : list T), zlength (a ++ b) = zlength a + zlength b.
Proof. intros T a b. unfold zlength. rewrite length_app. lia. Qed.

Lemma zlength_rep : forall k, zlength (rep k) = 2 * Z.of_nat k.
Proof.
  induction k as [|k IH]; [reflexivity|].
  change (rep (S k)) with ([48; 10] ++ rep k). rewrite zlength_app', IH. change (zlength [48; 10]) with 2. rewrite Nat2Z.inj_succ. lia.
Qed.

Lemma to_bytes_rep : forall k, to_bytes (rep k) = rc_lines k.
Proof.
  induction k as [|k IH]; [reflexivity|].
  change (rep (S k)) with ([48; 10] ++ rep k). rewrite to_bytes_app, IH. reflexivity.
Qed.

Lemma W_app : forall ch a b, W ch (a ++ b) = W ch a ++ W ch b.
Proof. intros ch a b. unfold W. apply map_app. Qed.

Lemma lines_ok : forall calls, (1 <= calls)%nat ->
  W 1 (to_bytes [48; 10]) ++ W 1 (to_bytes (rep (pred calls))) = W 1 (rc_lines calls).
Proof.
  intros [|k] H; [lia|]. cbn [pred]. rewrite <- W_app, <- to_bytes_app. rewrite <- to_bytes_rep. reflexivity.
Qed.

Lemma exit_code_and : forall c, (c = 0 \/ c = 2) ->
  bv_and (Z_to_bv 64 c) (Z_to_bv 64 255) = exit_code c.
Proof. intros c [-> | ->]; apply bv_eq; vm_compute; reflexivity. Qed.

Lemma znth_u8 : forall (data : list byte) i, 0 <= i ->
  znth (map bv_unsigned data) i = bv_unsigned (nth (Z.to_nat i) data (Z_to_bv 8 0)).
Proof.
  intros data i Hi. unfold znth. replace (i <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  change 0 with (bv_unsigned (Z_to_bv 8 0)) at 1. apply map_nth.
Qed.

Lemma u8_range : forall (b : byte), 0 <= bv_unsigned b < 256.
Proof. intros b. pose proof (bv_unsigned_in_range 8 b) as H. exact H. Qed.

Lemma body_out_calls : forall data calls, body_out data = inr calls -> (1 <= calls <= 4)%nat.
Proof.
  intros data calls H. unfold body_out in H. cbv zeta in H.
  destruct (length data <? 6)%nat; [discriminate|].
  match type of H with context [if (length data <? ?n)%nat then _ else _] => destruct (length data <? n)%nat end;
    [discriminate|].
  injection H as <-.
  match goal with |- context [match ?x with O => _ | S _ => _ end] => destruct x end; [lia|].
  pose proof (Z.mod_pos_bound (bv_unsigned (nth 2 data (Z_to_bv 8 0))) 4 ltac:(lia)). lia.
Qed.

Lemma land_mod : forall a n, 0 <= n -> Z.land a (Z.ones n) = a mod 2 ^ n.
Proof. intros a n Hn. apply Z.land_ones. exact Hn. Qed.

Lemma zlength_skipn_le : forall {T} n (l : list T), zlength (skipn n l) <= zlength l.
Proof. intros T n l. unfold zlength. rewrite length_skipn. lia. Qed.

Lemma zlength_u8 : forall (data : list byte), zlength (map bv_unsigned data) = Z.of_nat (length data).
Proof. intros data. unfold zlength. rewrite length_map. reflexivity. Qed.

Lemma CKq_10 : forall q, CKq q 10 = 134152192 + q * 11.
Proof. intros q. unfold CKq. change (Z.of_nat 10) with 10. change (2 ^ (10 + 1)) with 2048. lia. Qed.

Lemma die_msg_not2 : forall argv fs msg, (match argv with [_; _] => False | _ => True end) ->
  die_msg argv fs msg <-> msg = msg_usage (hd [] argv).
Proof. intros argv fs msg H. destruct argv as [|a [|p [|b r]]]; try contradiction; reflexivity. Qed.

Lemma ok_calls_not2 : forall argv fs calls, (match argv with [_; _] => False | _ => True end) ->
  ~ ok_calls argv fs calls.
Proof. intros argv fs calls H. destruct argv as [|a [|p [|b r]]]; try contradiction; intros []. Qed.

(** ** The driver over an allocator with the laws *)

Section Comp.
Variable SS : stdio_stmt.
Variable A : AAlloc.
Variable step2 : node -> Model -> resp -> Model -> list event -> Prop.
Variable Phi2 : node -> Model -> Prop.
Variable K : AllocLaws A step2 Phi2.

Local Notation St := (ASt A).
Local Notation get := (a_so A).
Local Notation set := (a_set_so A).

Lemma K_hyps : stdio_hyps get set step2.
Proof using A step2 Phi2 K. ltac2:(PinC.pin_clear [@A; @step2; @Phi2; @K]).
  exact (conj (@al_get_set A step2 Phi2 K) (conj (@al_set_set A step2 Phi2 K)
          (conj (@al_set_get A step2 Phi2 K) (@al_io A step2 Phi2 K)))).
Qed.

Lemma S_diag : forall d (s : St) mo, diag_small d ->
  mexact step2 Phi2 (s_diag d) s mo tt s mo (W 2 (to_bytes (diag_bytes d))).
Proof using SS A step2 Phi2 K. ltac2:(PinC.pin_clear [@SS; @A; @step2; @Phi2; @K; @St]). exact (proj1 (SS St get set
  step2 Phi2 K_hyps)). Qed.

Lemma S_emit1 : forall (s : St) mo, get s = stdout_init ->
  mexact step2 Phi2 (s_emit get set 0) s mo tt (set (so_buffered []) s) mo (W 1 (to_bytes [48; 10])).
Proof using SS A step2 Phi2 K. ltac2:(PinC.pin_clear [@SS; @A; @step2; @Phi2; @K; @St]). exact (proj1 (proj2 (SS St get
  set step2 Phi2 K_hyps))). Qed.

Lemma S_emit2 : forall p (s : St) mo, get s = so_buffered p -> zlength p <= 1022 ->
  mexact step2 Phi2 (s_emit get set 0) s mo tt (set (so_buffered (p ++ [48; 10])) s) mo [].
Proof using SS A step2 Phi2 K. ltac2:(PinC.pin_clear [@SS; @A; @step2; @Phi2; @K; @St]). exact (proj1 (proj2 (proj2 (SS
  St get set step2 Phi2 K_hyps)))). Qed.

Lemma S_flush0 : forall (s : St) mo, get s = stdout_init ->
  mexact step2 Phi2 (stdout_exit_flush get set) s mo tt s mo [].
Proof using SS A step2 Phi2 K. ltac2:(PinC.pin_clear [@SS; @A; @step2; @Phi2; @K; @St]). exact (proj1 (proj2 (proj2
  (proj2 (SS St get set step2 Phi2 K_hyps))))). Qed.

Lemma S_flush1 : forall p (s : St) mo, get s = so_buffered p -> zlength p <= 1024 ->
  mexact step2 Phi2 (stdout_exit_flush get set) s mo tt (set (so_buffered []) s) mo (W 1 (to_bytes p)).
Proof using SS A step2 Phi2 K. ltac2:(PinC.pin_clear [@SS; @A; @step2; @Phi2; @K; @St]). exact (proj2 (proj2 (proj2
  (proj2 (SS St get set step2 Phi2 K_hyps))))). Qed.

Lemma mspec_malloc : forall Y n (s : St) mo (Q : option (aptr A) -> St -> Model -> list event -> Prop),
  AI K Y s mo -> (length Y <= 1)%nat -> 0 <= n <= REQMAX -> al_cost K s + n + al_QOV K <= al_CMAX K ->
  (forall q s' mo', AI K ((q, n) :: Y) s' mo' -> get s' = get s -> m_fds mo' = m_fds mo -> m_fs mo' = m_fs mo ->
     al_cost K s' <= al_cost K s + n + al_QOV K -> Q (Some q) s' mo' []) ->
  mspec step2 Phi2 (amalloc A n) s mo Q.
Proof using A step2 Phi2 K. ltac2:(PinC.pin_clear [@A; @step2; @Phi2; @K]).
  intros Y n s mo Q HA HY Hn Hc HQ. split.
  - apply (msound_malloc A step2 Phi2 K Y n s mo Q); try assumption.
    intros q s' mo' H1 H2 H3 H4 H5 _. apply HQ; assumption.
  - intros G. destruct (mreach_malloc A step2 Phi2 K Y n s mo HA HY Hn Hc G)
      as (q & s' & mo' & R & H1 & H2 & H3 & H4 & H5).
    exists (Some q), s', mo', []. split; [exact R| apply HQ; assumption].
Qed.

Lemma mspec_free : forall Y q n (s : St) mo (Q : unit -> St -> Model -> list event -> Prop),
  AI K ((q, n) :: Y) s mo -> al_cost K s <= al_CMAX K ->
  (forall s' mo', AI K Y s' mo' -> get s' = get s -> m_fds mo' = m_fds mo -> m_fs mo' = m_fs mo ->
     al_cost K s' <= al_cost K s -> Q tt s' mo' []) ->
  mspec step2 Phi2 (afree A q) s mo Q.
Proof using A step2 Phi2 K. ltac2:(PinC.pin_clear [@A; @step2; @Phi2; @K]).
  intros Y q n s mo Q HA Hc HQ. split.
  - apply (msound_free A step2 Phi2 K Y q n s mo Q); try assumption.
    intros s' mo' H1 H2 H3 H4 H5 _. apply HQ; assumption.
  - intros G. destruct (mreach_free A step2 Phi2 K Y q n s mo HA Hc G)
      as (s' & mo' & R & H1 & H2 & H3 & H4 & H5).
    exists tt, s', mo', []. split; [exact R| apply HQ; assumption].
Qed.

(** *** The calls of the harness and their lines *)

Lemma run_calls_buf : forall k payload p (s : St) mo, get s = so_buffered p -> zlength p + 2 * Z.of_nat k <= 1024 ->
  mexact step2 Phi2 (run_calls (fuzz_oneA A) (io_emit (ioA A)) k payload 0) s mo 0
    (set (so_buffered (p ++ rep k)) s) mo [].
Proof using SS A step2 Phi2 K. ltac2:(PinC.pin_clear [@SS; @A; @step2; @Phi2; @K]).
  induction k as [|k IH]; intros payload p s mo Hs Hl.
  - cbn [run_calls]. change (rep 0) with (@nil Z). rewrite app_nil_r, <- Hs, (@al_set_get A step2 Phi2 K).
    apply mexact_ret.
  - cbn [run_calls].
    assert (Hp : zlength p <= 1022) by lia.
    eapply mexact_eq.
    + eapply mexact_bind; [apply mexact_ret|].
      eapply mexact_bind; [exact (S_emit2 p s mo Hs Hp)|].
      apply (IH payload (p ++ [48; 10])).
      * apply (@al_get_set A step2 Phi2 K).
      * rewrite zlength_app'. change (zlength [48; 10]) with 2. lia.
    + reflexivity.
    + rewrite (@al_set_set A step2 Phi2 K). change (rep (S k)) with ([48; 10] ++ rep k).
      rewrite <- app_assoc. reflexivity.
    + reflexivity.
Qed.

Lemma run_calls_first : forall k payload (s : St) mo, get s = stdout_init -> (k <= 3)%nat ->
  mexact step2 Phi2 (run_calls (fuzz_oneA A) (io_emit (ioA A)) (S k) payload 0) s mo 0
    (set (so_buffered (rep k)) s) mo (W 1 (to_bytes [48; 10])).
Proof using SS A step2 Phi2 K. ltac2:(PinC.pin_clear [@SS; @A; @step2; @Phi2; @K]).
  intros k payload s mo Hs Hk. cbn [run_calls].
  eapply mexact_eq.
  - eapply mexact_bind; [apply mexact_ret|].
    eapply mexact_bind; [exact (S_emit1 s mo Hs)|].
    apply (run_calls_buf k payload []).
    + apply (@al_get_set A step2 Phi2 K).
    + change (zlength (@nil Z)) with 0. lia.
  - reflexivity.
  - rewrite (@al_set_set A step2 Phi2 K). reflexivity.
  - rewrite app_nil_r. reflexivity.
Qed.

Lemma target_run_spec : forall cfg payload buf cap (s : St) mo,
  AI K [(buf, cap)] s mo -> get s = stdout_init ->
  al_cost K s + zlength payload + al_QOV K <= al_CMAX K -> zlength payload <= REQMAX ->
  mspec step2 Phi2 (runA A cfg payload) s mo
    (fun r s' mo' tr => r = 0 /\ AI K [(buf, cap)] s' mo' /\ get s' = so_buffered (rep (Z.to_nat (Z.land cfg 3)))
       /\ m_fs mo' = m_fs mo /\ al_cost K s' <= al_cost K s + zlength payload + al_QOV K
       /\ tr = W 1 (to_bytes [48; 10])).
Proof using SS A step2 Phi2 K. ltac2:(PinC.pin_clear [@SS; @A; @step2; @Phi2; @K]).
  intros cfg payload buf cap s mo HA Hs Hc Hn.
  pose proof (@al_QOV0 A step2 Phi2 K) as HQ0.
  assert (Hz : 0 <= zlength payload) by (unfold zlength; lia).
  assert (Hm : 0 <= Z.land cfg 3 < 4).
  { change 3 with (Z.ones 2). rewrite land_mod by lia. apply Z.mod_pos_bound. lia. }
  assert (Hk : (Z.to_nat (Z.land cfg 3) <= 3)%nat) by lia.
  assert (Hcalls : Z.to_nat (1 + Z.land cfg 3) = S (Z.to_nat (Z.land cfg 3))) by lia.
  unfold runA, target_run. cbv zeta.
  eapply mspec_bind with
    (Q1 := fun a s1 mo1 tr1 => tr1 = [] /\ get s1 = stdout_init /\ m_fs mo1 = m_fs mo
       /\ al_cost K s1 <= al_cost K s + zlength payload + al_QOV K
       /\ match a with
          | None => False
          | Some None => AI K [(buf, cap)] s1 mo1
          | Some (Some q) => AI K [(q, zlength payload); (buf, cap)] s1 mo1
          end).
  - destruct (zlength payload =? 0) eqn:E0.
    + apply mspec_ret. repeat split; auto. lia.
    + apply Z.eqb_neq in E0.
      eapply mspec_bind.
      * apply (mspec_malloc [(buf, cap)] (zlength payload) s mo
                 (fun r s' mo' tr => tr = [] /\ get s' = stdout_init /\ m_fs mo' = m_fs mo
                    /\ al_cost K s' <= al_cost K s + zlength payload + al_QOV K
                    /\ exists q, r = Some q /\ AI K [(q, zlength payload); (buf, cap)] s' mo'));
          [exact HA| cbn; lia| lia| lia|].
        intros q s' mo' H1 H2 H3 H4 H5. repeat split; [congruence| exact H4| exact H5|]. exists q. auto.
      * intros r s1 mo1 tr1 (-> & H2 & H3 & H4 & q & -> & H5) _. apply mspec_ret. auto.
  - intros a s1 mo1 tr1 (-> & Hs1 & Hfs1 & Hc1 & Ha) _.
    destruct a as [[q|]|]; [| | contradiction]; rewrite Hcalls.
    + eapply mspec_bind with
        (Q1 := fun b s2 mo2 tr2 => b = 0 /\ s2 = set (so_buffered (rep (Z.to_nat (Z.land cfg 3)))) s1
                                   /\ mo2 = mo1 /\ tr2 = W 1 (to_bytes [48; 10])).
      { eapply mspec_exact; [exact (run_calls_first _ payload s1 mo1 Hs1 Hk)| auto]. }
      intros b s2 mo2 tr2 (-> & -> & -> & ->) _.
      eapply mspec_bind.
      * apply (mspec_free [(buf, cap)] q (zlength payload) (set (so_buffered (rep (Z.to_nat (Z.land cfg 3)))) s1) mo1
                 (fun _ s3 mo3 tr3 => tr3 = [] /\ AI K [(buf, cap)] s3 mo3
                    /\ get s3 = so_buffered (rep (Z.to_nat (Z.land cfg 3))) /\ m_fs mo3 = m_fs mo1
                    /\ al_cost K s3 <= al_cost K s1)).
        -- apply (@al_AI_so A step2 Phi2 K). exact Ha.
        -- rewrite (@al_cost_so A step2 Phi2 K). lia.
        -- intros s3 mo3 H1 H2 H3 H4 H5. rewrite (@al_cost_so A step2 Phi2 K) in H5.
           rewrite (@al_get_set A step2 Phi2 K) in H2. auto.
      * intros [] s3 mo3 tr3 (-> & H1 & H2 & H3 & H4) _. apply mspec_ret.
        repeat split; auto; first [congruence| lia| (rewrite !app_nil_r; reflexivity)].
    + eapply mspec_bind with
        (Q1 := fun b s2 mo2 tr2 => b = 0 /\ s2 = set (so_buffered (rep (Z.to_nat (Z.land cfg 3)))) s1
                                   /\ mo2 = mo1 /\ tr2 = W 1 (to_bytes [48; 10])).
      { eapply mspec_exact; [exact (run_calls_first _ payload s1 mo1 Hs1 Hk)| auto]. }
      intros b s2 mo2 tr2 (-> & -> & -> & ->) _.
      eapply mspec_bind with (Q1 := fun u s3 mo3 tr3 => s3 = set (so_buffered (rep (Z.to_nat (Z.land cfg 3)))) s1
                                                       /\ mo3 = mo1 /\ tr3 = []).
      { apply mspec_ret. auto. }
      intros [] s3 mo3 tr3 (-> & -> & ->) _. apply mspec_ret.
      repeat split;
        first [ apply (@al_AI_so A step2 Phi2 K); exact Ha
              | apply (@al_get_set A step2 Phi2 K)
              | congruence
              | (rewrite (@al_cost_so A step2 Phi2 K); lia)
              | (rewrite !app_nil_r; reflexivity) ].
Qed.

(** *** The header and the run, after the file is read *)

Local Open Scope mspec_scope.

(** [Driver.main_model]'s branch for [RdDone buf content], word for word. *)
Definition BODY (buf : aptr A) (content : list Z) : Monad.M St Z :=
  let len := zlength content in
  if len <? HDR_MIN then io_diag (ioA A) DShortHdr ;;; afree A buf ;;; mret 2
  else
    let cfg_word := le16 content in
    let count_allocs := Z.testbit cfg_word 15 in
    let config_len := Z.land cfg_word 0x7fff in
    if len <? HDR_MIN + config_len then io_diag (ioA A) DCfgOverrun ;;; afree A buf ;;; mret 2
    else
      let bitmap := le32 (skipn (Z.to_nat (2 + config_len)) content) in
      let payload := skipn (Z.to_nat (6 + config_len)) content in
      let cfg := if 0 <? config_len then znth content 2 else 0 in
      alloc_initA A bitmap ;;;
      status <- runA A cfg payload ;;
      status' <- (if count_allocs then
                    n <- alloc_countA A ;; mret (if n <? COUNT_MAX then n else COUNT_MAX)
                  else mret status) ;;
      afree A buf ;;;
      mret status'.

Lemma diag_free_2 : forall d msg buf cap (s : St) mo,
  diag_small d -> to_bytes (diag_bytes d) = msg ->
  AI K [(buf, cap)] s mo -> al_cost K s <= al_CMAX K -> get s = stdout_init ->
  mspec step2 Phi2 (io_diag (ioA A) d ;;; afree A buf ;;; mret 2) s mo
    (fun code s' mo' tr => m_fs mo' = m_fs mo /\ code = 2 /\ get s' = stdout_init /\ tr = W 2 msg).
Proof using SS A step2 Phi2 K. ltac2:(PinC.pin_clear [@SS; @A; @step2; @Phi2; @K]).
  intros d msg buf cap s mo Hd Hm HA Hc Hs.
  eapply mspec_bind with (Q1 := fun u s1 mo1 tr1 => s1 = s /\ mo1 = mo /\ tr1 = W 2 msg).
  { eapply mspec_exact; [exact (S_diag d s mo Hd)| rewrite Hm; auto]. }
  intros [] s1 mo1 tr1 (-> & -> & ->) _.
  eapply mspec_bind.
  { apply (mspec_free [] buf cap s mo (fun _ s2 mo2 tr2 => tr2 = [] /\ get s2 = get s /\ m_fs mo2 = m_fs mo));
      [exact HA| exact Hc|]. auto. }
  intros [] s2 mo2 tr2 (-> & H1 & H2) _. apply mspec_ret.
  repeat split; auto; [congruence| rewrite !app_nil_r; reflexivity].
Qed.

Lemma body_spec : forall buf cap (data : list byte) (s : St) mo,
  AI K [(buf, cap)] s mo -> get s = stdout_init -> al_cost K s <= CKq (al_QOV K) 10 ->
  Z.of_nat (length data) < OModel.MAX_INPUT ->
  mspec step2 Phi2 (BODY buf (map bv_unsigned data)) s mo
    (fun code s' mo' tr => m_fs mo' = m_fs mo /\
       match body_out data with
       | inl msg => code = 2 /\ get s' = stdout_init /\ tr = W 2 msg
       | inr calls => code = 0 /\ get s' = so_buffered (rep (pred calls)) /\ tr = W 1 (to_bytes [48; 10])
       end).
Proof using SS A step2 Phi2 K. ltac2:(PinC.pin_clear [@SS; @A; @step2; @Phi2; @K]).
  intros buf cap data s mo HA Hs Hc Hlen.
  pose proof (@al_room A step2 Phi2 K) as Hroom. pose proof (@al_QOV0 A step2 Phi2 K) as HQ0.
  rewrite CKq_10 in Hc, Hroom.
  assert (HcM : al_cost K s <= al_CMAX K) by (unfold OModel.MAX_INPUT in *; lia).
  unfold BODY, body_out. cbv zeta. rewrite zlength_u8.
  set (b0 := bv_unsigned (nth 0 data (Z_to_bv 8 0))).
  set (b1 := bv_unsigned (nth 1 data (Z_to_bv 8 0))).
  set (b2 := bv_unsigned (nth 2 data (Z_to_bv 8 0))).
  assert (Hb0 : 0 <= b0 < 256) by apply u8_range.
  assert (Hb1 : 0 <= b1 < 256) by apply u8_range.
  assert (Hb2 : 0 <= b2 < 256) by apply u8_range.
  destruct (Nat.ltb_spec (length data) 6) as [Hsh|Hsh].
  { replace (Z.of_nat (length data) <? HDR_MIN) with true by (symmetry; apply Z.ltb_lt; unfold HDR_MIN; lia).
    eapply mspec_conseq; [apply (diag_free_2 DShortHdr msg_short buf cap s mo I diag_short HA HcM Hs)|].
    intros code s' mo' tr (H1 & H2 & H3 & H4). auto. }
  replace (Z.of_nat (length data) <? HDR_MIN) with false by (symmetry; apply Z.ltb_ge; unfold HDR_MIN; lia).
  assert (Hw : le16 (map bv_unsigned data) = b0 + 256 * b1).
  { unfold le16. rewrite (znth_u8 data 0), (znth_u8 data 1) by lia.
    change (Z.to_nat 0) with 0%nat. change (Z.to_nat 1) with 1%nat.
    change (bv_unsigned (nth 0 data (Z_to_bv 8 0))) with b0.
    change (bv_unsigned (nth 1 data (Z_to_bv 8 0))) with b1. ring. }
  rewrite Hw.
  assert (Hcl : Z.land (b0 + 256 * b1) 0x7fff = (b0 + 256 * b1) mod 32768).
  { change 0x7fff with (Z.ones 15). rewrite land_mod by lia. reflexivity. }
  rewrite Hcl.
  set (cl := (b0 + 256 * b1) mod 32768) in *.
  assert (Hclr : 0 <= cl < 32768) by (apply Z.mod_pos_bound; lia).
  destruct (Nat.ltb_spec (length data) (6 + Z.to_nat cl)) as [Hov|Hov].
  { replace (Z.of_nat (length data) <? HDR_MIN + cl) with true by (symmetry; apply Z.ltb_lt; unfold HDR_MIN; lia).
    eapply mspec_conseq; [apply (diag_free_2 DCfgOverrun msg_overrun buf cap s mo I diag_overrun HA HcM Hs)|].
    intros code s' mo' tr (H1 & H2 & H3 & H4). auto. }
  replace (Z.of_nat (length data) <? HDR_MIN + cl) with false by (symmetry; apply Z.ltb_ge; unfold HDR_MIN; lia).
  set (payload := skipn (Z.to_nat (6 + cl)) (map bv_unsigned data)).
  assert (Hpl : 0 <= zlength payload <= Z.of_nat (length data)).
  { split; [unfold zlength; lia|]. rewrite <- zlength_u8. apply zlength_skipn_le. }
  set (cfg := if 0 <? cl then znth (map bv_unsigned data) 2 else 0).
  assert (Hcfg : Z.to_nat (Z.land cfg 3) = pred (match Z.to_nat cl with O => 1%nat | S _ => S (Z.to_nat (b2 mod 4)) end)).
  { change 3 with (Z.ones 2). rewrite land_mod by lia. change (2 ^ 2) with 4. subst cfg.
    destruct (Z.ltb_spec 0 cl) as [Hp|Hp].
    - rewrite (znth_u8 data 2) by lia. change (Z.to_nat 2) with 2%nat. fold b2.
      destruct (Z.to_nat cl) eqn:E; [lia| reflexivity].
    - replace cl with 0 by lia. reflexivity. }
  eapply mspec_bind with (Q1 := fun u s1 mo1 tr1 => s1 = s /\ mo1 = mo /\ tr1 = []).
  { apply mspec_ret. auto. }
  intros [] s1 mo1 tr1 (-> & -> & ->) _.
  eapply mspec_bind.
  { apply (target_run_spec cfg payload buf cap s mo HA Hs); unfold REQMAX, OModel.MAX_INPUT in *; lia. }
  intros r s2 mo2 tr2 (-> & HA2 & Hs2 & Hfs2 & Hc2 & ->) _.
  eapply mspec_bind with (Q1 := fun st s3 mo3 tr3 => st = 0 /\ s3 = s2 /\ mo3 = mo2 /\ tr3 = []).
  { destruct (Z.testbit (b0 + 256 * b1) 15).
    - eapply mspec_bind with (Q1 := fun n s3 mo3 tr3 => n = 0 /\ s3 = s2 /\ mo3 = mo2 /\ tr3 = []).
      + apply mspec_ret. auto.
      + intros n s3 mo3 tr3 (-> & -> & -> & ->) _. apply mspec_ret. auto.
    - apply mspec_ret. auto. }
  intros st s3 mo3 tr3 (-> & -> & -> & ->) _.
  eapply mspec_bind.
  { apply (mspec_free [] buf cap s2 mo2 (fun _ s4 mo4 tr4 => tr4 = [] /\ get s4 = get s2 /\ m_fs mo4 = m_fs mo2));
      [exact HA2| unfold OModel.MAX_INPUT in *; lia|]. auto. }
  intros [] s4 mo4 tr4 (-> & Hs4 & Hfs4) _. apply mspec_ret.
  split; [congruence|]. split; [reflexivity|]. split.
  - rewrite Hs4, Hs2, Hcfg. reflexivity.
  - rewrite !app_nil_r, app_nil_l. reflexivity.
Qed.

(** *** [main] *)

Definition main_post (argv : list (list byte)) (fs : Fs.Fs) (code : Z) (s : St) (mo : Model) (tr : list event) : Prop :=
  m_fs mo = fs /\
  ((code = 2 /\ get s = stdout_init /\ exists msg, die_msg argv fs msg /\ tr = W 2 msg)
   \/ (code = 0 /\ exists calls, ok_calls argv fs calls /\ (1 <= calls <= 4)%nat
                                /\ get s = so_buffered (rep (pred calls)) /\ tr = W 1 (to_bytes [48; 10]))).

Variable RS : read_all_stmt.

Lemma main_ok : forall rs argv (s0 : St) mo0,
  valid_argv argv -> AI K [] s0 mo0 -> get s0 = stdout_init -> fds_ok (m_fds mo0) -> al_cost K s0 <= 0 ->
  let c := main_model (ioA A) (amalloc A) (afree A) rs (alloc_initA A) (runA A) (alloc_countA A) (pa_argv argv) in
  msound step2 Phi2 c s0 mo0 (main_post argv (m_fs mo0)) (fun _ => False)
  /\ (tglob step2 Phi2 (c s0) mo0 ->
      (forall msg, die_msg argv (m_fs mo0) msg ->
         exists s mo, mreach step2 c s0 mo0 2 s mo (W 2 msg) /\ main_post argv (m_fs mo0) 2 s mo (W 2 msg))
      /\ (forall calls, ok_calls argv (m_fs mo0) calls ->
         exists s mo, mreach step2 c s0 mo0 0 s mo (W 1 (to_bytes [48; 10]))
                      /\ main_post argv (m_fs mo0) 0 s mo (W 1 (to_bytes [48; 10])))).
Proof using SS A step2 Phi2 K RS. ltac2:(PinC.pin_clear [@SS; @A; @step2; @Phi2; @K; @RS]).
  intros rs argv s0 mo0 Hva HA Hs Hfds Hc c. subst c. unfold main_model.
  assert (H2 : forall a path, argv = [a; path] -> Z.of_nat (length (pa_argv argv)) =? 2 = true)
    by (intros a path ->; reflexivity).
  destruct (match argv with [_; _] => true | _ => false end) eqn:Eshape.
  2:{ (* the argument count is not 2 *)
    assert (Hn2 : match argv with [_; _] => False | _ => True end)
      by (destruct argv as [|a [|p [|b r]]]; try discriminate; exact I).
    replace (negb (Z.of_nat (length (pa_argv argv)) =? 2)) with true.
    2:{ destruct argv as [|a [|p [|b r]]]; try contradiction; try reflexivity.
        unfold pa_argv. cbn [map length]. symmetry. apply negb_true_iff, Z.eqb_neq. lia. }
    assert (Hu : nth 0 (pa_argv argv) [] = map bv_unsigned (hd [] argv))
      by (destruct argv; reflexivity).
    assert (Hsm : diag_small (DUsage (nth 0 (pa_argv argv) []))).
    { rewrite Hu. cbn [diag_small]. rewrite zlength_u8. destruct Hva as (_ & _ & Hl & _).
      destruct argv as [|a r]; [cbn; lia|]. inversion Hl; subst; assumption. }
    assert (MS : mspec step2 Phi2 (io_diag (ioA A) (DUsage (nth 0 (pa_argv argv) [])) ;;; mret 2) s0 mo0
                   (fun code s mo tr => code = 2 /\ s = s0 /\ mo = mo0 /\ tr = W 2 (msg_usage (hd [] argv)))).
    { eapply mspec_bind with (Q1 := fun u s1 mo1 tr1 => s1 = s0 /\ mo1 = mo0 /\ tr1 = W 2 (msg_usage (hd [] argv))).
      - eapply mspec_exact; [exact (S_diag _ s0 mo0 Hsm)|]. rewrite Hu, diag_usage. auto.
      - intros [] s1 mo1 tr1 (-> & -> & ->) _. apply mspec_ret. rewrite app_nil_r. auto. }
    destruct MS as [MS1 MS2]. split.
    - eapply msound_conseq; [exact MS1| | auto].
      intros code s mo tr (-> & -> & -> & ->). split; [reflexivity|]. left. split; [reflexivity|].
      split; [exact Hs|]. exists (msg_usage (hd [] argv)). split; [apply die_msg_not2; auto| reflexivity].
    - intros G. destruct (MS2 G) as (code & s & mo & tr & R & -> & -> & -> & ->). split.
      + intros msg Hm. apply die_msg_not2 in Hm; [subst msg| exact Hn2].
        exists s0, mo0. split; [exact R|]. split; [reflexivity|]. left. split; [reflexivity|].
        split; [exact Hs|]. exists (msg_usage (hd [] argv)). split; [apply die_msg_not2; auto| reflexivity].
      + intros calls Hk. exfalso. exact (ok_calls_not2 _ _ _ Hn2 Hk). }
  destruct argv as [|a [|path [|b r]]]; try discriminate. clear Eshape H2.
  change (negb (Z.of_nat (length (pa_argv [a; path])) =? 2)) with false. cbv iota.
  change (nth 1 (pa_argv [a; path]) []) with (map bv_unsigned path).
  destruct Hva as (_ & _ & Hl & _ & Htl).
  assert (Hlen : Z.of_nat (length path) <= 131071)
    by (inversion Hl as [|? ? _ Hl']; inversion Hl' as [|? ? Hp _]; exact Hp).
  assert (Hdd : Fs.path_eqb path Namei.dotdot_path = false) by (cbn [tl] in Htl; inversion Htl; tauto).
  destruct (RS SS A step2 Phi2 K rs path s0 mo0 Hlen Hdd HA Hfds Hc) as [RS1 RS2].
  split.
  - eapply msound_bind; [exact RS1| | intros ? []].
    intros r s1 mo1 tr1 (Hs1 & Hfs1 & Hfds1 & Hr) _. destruct r as [|buf content].
    + apply msound_ret. destruct Hr as (msg & Hm & ->). rewrite app_nil_r.
      split; [exact Hfs1|]. left. split; [reflexivity|]. split; [congruence|]. exists msg. split; [left; exact Hm| reflexivity].
    + destruct Hr as (-> & (data & Hpf & Hlt & ->) & cap & HA1 & Hc1).
      destruct (body_spec buf cap data s1 mo1 HA1 ltac:(congruence) Hc1 Hlt) as [B1 _].
      eapply msound_conseq; [exact B1| | auto].
      intros code s2 mo2 tr2 (Hfs2 & Hb). cbn [app]. split; [congruence|].
      destruct (body_out data) as [msg|calls] eqn:Ebo; destruct Hb as (-> & Hs2 & ->).
      * left. split; [reflexivity|]. split; [exact Hs2|]. exists msg. split; [right; exists data; auto| reflexivity].
      * right. split; [reflexivity|]. exists calls. split; [exists data; auto|].
        split; [exact (body_out_calls _ _ Ebo)|]. auto.
  - intros G. pose proof (tglob_bind_first step2 Phi2 _ _ _ _ G) as GR.
    destruct (RS2 GR) as [RC1 RC2].
    assert (Hdone : forall data, path_file path (m_fs mo0) = Some data -> Z.of_nat (length data) < OModel.MAX_INPUT ->
              exists code s2 mo2 tr2,
                mreach step2 (main_model (ioA A) (amalloc A) (afree A) rs (alloc_initA A) (runA A) (alloc_countA A)
                                (pa_argv [a; path])) s0 mo0 code s2 mo2 tr2
                /\ m_fs mo2 = m_fs mo0
                /\ match body_out data with
                   | inl msg => code = 2 /\ get s2 = stdout_init /\ tr2 = W 2 msg
                   | inr calls => code = 0 /\ get s2 = so_buffered (rep (pred calls)) /\ tr2 = W 1 (to_bytes [48; 10])
                   end).
    { intros data Hpf Hlt.
      destruct (RC2 (map bv_unsigned data) (ex_intro _ data (conj Hpf (conj Hlt eq_refl))))
        as (buf & s1 & mo1 & R1 & Hs1 & Hfs1 & _ & _ & (data' & Hpf' & _ & Hd') & cap & HA1 & Hc1).
      pose proof (tglob_bind_reach step2 Phi2 _ _ _ _ _ _ _ _ G R1) as G1.
      destruct (proj2 (body_spec buf cap data s1 mo1 HA1 ltac:(congruence) Hc1 Hlt) G1)
        as (code & s2 & mo2 & tr2 & R2 & Hfs2 & Hb).
      exists code, s2, mo2, tr2. split; [|split; [congruence| exact Hb]].
      change tr2 with ([] ++ tr2). eapply mreach_bind; [exact R1| exact R2]. }
    split.
    + intros msg [Hre | (data & Hpf & Hlt & Hbo)].
      * destruct (RC1 msg Hre) as (s1 & mo1 & R1 & Hs1 & Hfs1 & _ & _).
        exists s1, mo1. split.
        -- rewrite <- (app_nil_r (W 2 msg)). eapply mreach_bind; [exact R1| apply mreach_ret].
        -- split; [exact Hfs1|]. left. split; [reflexivity|]. split; [congruence|].
           exists msg. split; [left; exact Hre| reflexivity].
      * destruct (Hdone data Hpf Hlt) as (code & s2 & mo2 & tr2 & R & Hfs2 & Hb).
        rewrite Hbo in Hb. destruct Hb as (-> & Hs2 & ->).
        exists s2, mo2. split; [exact R|]. split; [exact Hfs2|]. left. split; [reflexivity|].
        split; [exact Hs2|]. exists msg. split; [right; exists data; auto| reflexivity].
    + intros calls (data & Hpf & Hlt & Hbo).
      destruct (Hdone data Hpf Hlt) as (code & s2 & mo2 & tr2 & R & Hfs2 & Hb).
      rewrite Hbo in Hb. destruct Hb as (-> & Hs2 & ->).
      exists s2, mo2. split; [exact R|]. split; [exact Hfs2|]. right. split; [reflexivity|].
      exists calls. split; [exists data; auto|]. split; [exact (body_out_calls _ _ Hbo)|]. auto.
Qed.

(** *** The exit *)

Lemma exit_gen : forall code (s : St) mo s1 tr1, (code = 0 \/ code = 2) ->
  mexact step2 Phi2 (stdout_exit_flush get set) s mo tt s1 mo tr1 ->
  msound step2 Phi2 (exit_model (ioA A) code) s mo (fun _ _ _ _ => False)
    (fun tr => tr = tr1 ++ [ExitEv (exit_code code) (m_fs mo)])
  /\ mexit step2 (exit_model (ioA A) code) s mo (tr1 ++ [ExitEv (exit_code code) (m_fs mo)]).
Proof using A step2 Phi2 K. ltac2:(PinC.pin_clear [@A; @step2; @Phi2; @K]).
  intros code s mo s1 tr1 Hc [F1 F2]. unfold exit_model. split.
  - eapply msound_bind; [exact F1| | intros ? []].
    intros [] s2 mo2 tr2 (_ & -> & -> & ->) _. apply msound_sys.
    + intros rsp mo' evs H. apply (proj1 (@al_io A step2 Phi2 K (NExit code) mo rsp mo' evs I)) in H. destruct H.
    + intros c' mo' [-> ->]. rewrite m_fs_with_halted, exit_code_and by exact Hc. reflexivity.
  - eapply mexit_bind_r; [exact F2|].
    rewrite <- (exit_code_and code Hc).
    change (m_fs mo) with (m_fs (with_halted (bv_and (Z_to_bv 64 code) (Z_to_bv 64 255)) mo)).
    apply mexit_sys. split; reflexivity.
Qed.

(** *** The whole program *)

Theorem progA_ok : forall rs inp (s0 : St) mo0,
  valid_argv (in_argv inp) -> AStart A step2 Phi2 K rs inp s0 mo0 ->
  t_eq (ptr step2 (progA_tree A s0 rs (pa_argv (in_argv inp))) mo0)
       (model o_forced (in_argv inp) (in_fs inp)).
Proof using SS A step2 Phi2 K RS. ltac2:(PinC.pin_clear [@SS; @A; @step2; @Phi2; @K; @RS]).
  intros rs inp s0 mo0 Hva (HA & Hs & Hfds & Hfs & Hc & G).
  set (argv := in_argv inp) in *. rewrite <- Hfs.
  eapply t_eq_trans; [| apply t_eq_sym, model_pc].
  unfold progA_tree in G |- *.
  pose proof (tglob_ebind_l step2 Phi2 _ _ _ G) as G0.
  destruct (main_ok rs argv s0 mo0 Hva HA Hs Hfds Hc) as [M1 M2].
  apply (ptr_of_exits step2 Phi2 (progA_main A rs (pa_argv argv)) s0 mo0 (XM argv (m_fs mo0)) G0).
  - unfold progA_main. eapply msound_bind; [exact M1| | intros ? []].
    intros code s1 mo1 tr1 (Hfs1 & Hp) _.
    destruct Hp as [(-> & Hs1 & msg & Hdm & ->) | (-> & calls & Hok & Hcb & Hs1 & ->)].
    + eapply msound_conseq;
        [exact (proj1 (exit_gen 2 s1 mo1 s1 [] (or_intror eq_refl) (S_flush0 s1 mo1 Hs1)))| auto|].
      intros tr ->. left. exists msg. split; [exact Hdm|]. unfold FD. rewrite Hfs1. reflexivity.
    + assert (Hp : zlength (rep (pred calls)) <= 1024) by (rewrite zlength_rep; lia).
      eapply msound_conseq;
        [exact (proj1 (exit_gen 0 s1 mo1 _ _ (or_introl eq_refl) (S_flush1 _ s1 mo1 Hs1 Hp)))| auto|].
      intros tr ->. right. exists calls. split; [exact Hok|]. unfold FS. rewrite Hfs1, app_assoc, lines_ok by lia.
      reflexivity.
  - pose proof (M2 (tglob_bind_first step2 Phi2 _ _ _ _ G0)) as [C1 C2].
    unfold progA_main. intros tr [(msg & Hdm & ->) | (calls & Hok & ->)].
    + destruct (C1 msg Hdm) as (s1 & mo1 & R1 & Hfs1 & Hp).
      destruct Hp as [(_ & Hs1 & _) | ([=] & _)].
      unfold FD. rewrite <- Hfs1.
      eapply mexit_bind_r; [exact R1|].
      exact (proj2 (exit_gen 2 s1 mo1 s1 [] (or_intror eq_refl) (S_flush0 s1 mo1 Hs1))).
    + destruct (C2 calls Hok) as (s1 & mo1 & R1 & Hfs1 & Hp).
      destruct Hp as [([=] & _) | (_ & calls' & Hok' & Hcb & Hs1 & _)].
      assert (Ec : calls' = calls).
      { destruct argv as [|a [|path [|b r]]]; try contradiction.
        destruct Hok as (d & Hpf & _ & Hb). destruct Hok' as (d' & Hpf' & _ & Hb').
        rewrite Hpf in Hpf'. injection Hpf' as <-. rewrite Hb in Hb'. injection Hb' as ->. reflexivity. }
      subst calls'.
      assert (Hp : zlength (rep (pred calls)) <= 1024) by (rewrite zlength_rep; lia).
      unfold FS. rewrite <- Hfs1, <- (lines_ok calls) by lia. rewrite <- app_assoc.
      eapply mexit_bind_r; [exact R1|].
      exact (proj2 (exit_gen 0 s1 mo1 _ _ (or_introl eq_refl) (S_flush1 _ s1 mo1 Hs1 Hp))).
Qed.

(** No path of the driver returns ([progA_ok]'s first premise of
    [ptr_of_exits], on its own). *)
Theorem progA_nopath : forall rs inp (s0 : St) mo0,
  valid_argv (in_argv inp) -> AStart A step2 Phi2 K rs inp s0 mo0 ->
  forall tr r mo', ~ tpath step2 (progA_tree A s0 rs (pa_argv (in_argv inp))) mo0 tr r mo'.
Proof using SS A step2 Phi2 K RS. ltac2:(PinC.pin_clear [@SS; @A; @step2; @Phi2; @K; @RS]).
  intros rs inp s0 mo0 Hva (HA & Hs & Hfds & Hfs & Hc & G) tr r mo' HP0.
  set (argv := in_argv inp) in *.
  unfold progA_tree in G, HP0.
  pose proof (tglob_ebind_l step2 Phi2 _ _ _ G) as G0.
  destruct (main_ok rs argv s0 mo0 Hva HA Hs Hfds Hc) as [M1 _].
  assert (MS : msound step2 Phi2 (progA_main A rs (pa_argv argv)) s0 mo0 (fun _ _ _ _ => False) (XM argv (m_fs mo0))).
  { unfold progA_main. eapply msound_bind; [exact M1| | intros ? []].
    intros code s1 mo1 tr1 (Hfs1 & Hp) _.
    destruct Hp as [(-> & Hs1 & msg & Hdm & ->) | (-> & calls & Hok & Hcb & Hs1 & ->)].
    + eapply msound_conseq;
        [exact (proj1 (exit_gen 2 s1 mo1 s1 [] (or_intror eq_refl) (S_flush0 s1 mo1 Hs1)))| auto|].
      intros tr' ->. left. exists msg. split; [exact Hdm|]. unfold FD. rewrite Hfs1. reflexivity.
    + assert (Hp : zlength (rep (pred calls)) <= 1024) by (rewrite zlength_rep; lia).
      eapply msound_conseq;
        [exact (proj1 (exit_gen 0 s1 mo1 _ _ (or_introl eq_refl) (S_flush1 _ s1 mo1 Hs1 Hp)))| auto|].
      intros tr' ->. right. exists calls. split; [exact Hok|]. unfold FS. rewrite Hfs1, app_assoc, lines_ok by lia.
      reflexivity. }
  destruct (MS G0) as [S1 _].
  apply tpath_ebind in HP0 as [[HP0 _] | (tr1 & [[] ?] & _)].
  destruct (S1 _ _ _ HP0) as (a & s' & _ & []).
Qed.

End Comp.

(** ** The composition *)

Theorem compose_ok : compose_stmt.
Proof.
  intros SS RS A step2 Phi2 K rs inp s0 mo0 Hva HS.
  exact (progA_ok SS A step2 Phi2 K RS rs inp s0 mo0 Hva HS).
Qed.

Theorem nopath_compose : stdio_stmt -> read_all_stmt -> progA_nopath_stmt.
Proof.
  intros SS RS A step2 Phi2 K rs inp s0 mo0 Hva HS.
  exact (progA_nopath SS A step2 Phi2 K RS rs inp s0 mo0 Hva HS).
Qed.
End PAMain.
