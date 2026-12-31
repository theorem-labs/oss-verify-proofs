(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: in this library, its Require sentences load AS/CatSim.v, AS/ExitSim.v and
   AS/SimInv.v in place of CatSim.v, ExitSim.v and SimInv.v, which are deleted; each AS/ file differs from the deleted
   file of the same name only in a comment and, for CatSim and ExitSim, in loading the AS/ files of this group; lia's
   entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof using lines
   that clear unused section variables on 40 section lemmas; a duplicate definition deleted (one copy is kept in
   asan_agrees_alloc_forced_only/AS/DrainSim.v). *)
(* Modified by Theorem Labs, 2026-12: in this library, its Require sentences load AS/CatSim.v and AS/ExitSim.v in place
   of CatSim.v and ExitSim.v, which are deleted; each AS/ file differs from the deleted file of the same name only in a
   comment and, for CatSim and ExitSim, in loading the AS/ files of this group; lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 29 section lemmas; a duplicate tactic deleted (one copy is kept in
   asan_agrees_alloc_forced_only/Common/PropExec.v); 5 duplicate tactics that no file uses deleted (one copy of each
   stays in asan_agrees_alloc_forced_only/AS/StepTac.v); 2 references to a deleted copy re-pointed (v_jalr to
   jalr_tgt). *)
(* Modified by Theorem Labs, 2026-12: 2 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; a qualified name
   that could also mean another module has more of its path in front; comments that gave a merged file's path give its
   new place; 'this file' in comments is 'this module' now; lines that got too long are broken; 15 comments are reworded
   in the modules DrainSim (4), StepTac (11); a new comment says what the modules hold; the proofs are the sources' own;
   the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/DrainSim.v,
   sha256 b566f91e7be4369d78a232b40c409ec222d30450326eb8d1b6542044b6f5fce5;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/StepTac.v,
   sha256 5e4b4e32d01d16d8644a968a77eebff748b97985a69bbcd946571f15bb4ae5ba. *)
(* 2 modules, each named after the file that it was; other files name them WalkBasicsAndTraceLemmas_StepTac.<module>.
   What they hold:
   - lemmas and tactics that take steps of the machine: StepTac;
   - lemmas about runs, their system calls and their traces: DrainSim. *)
From Stdlib Require NArith.NArith ZArith.ZArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require EquivalenceDefinition.Equivalence EquivalenceDefinition.OmniEquivalence
  LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType LinuxProcessSem.StackLayout
  LinuxProcessSem.Fs LinuxProcessSem.State LinuxProcessSem.Monad LinuxProcessSem.Specs LinuxProcessSem.Run
  LinuxProcessSem.OmniRun LinuxProcessSem.Checks.Sys.Fs.ReadWrite Riscv.Prelude Riscv.Instr Riscv.Decode
  Riscv.DecodeC.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require AsanTraceLemmas_Writes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require PropExec
  WalkBasicsAndTraceLemmas_SeqExec StreamExec WallSim StreamSim TraceLemmas_MmapAndAllocSim.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.

Module DrainSim.
(** * DrainSim — drain-then-emit read-loop simulation.

    TRUST BOUNDARY: image-INDEPENDENT proof library, written against the
    star-based [LinuxProcessSem.Run] trace semantics.

    Shape covered: binaries that read ALL of stdin to EOF in [cnt]-byte
    chunks (a parameter, like StreamSim's), folding the delivered bytes through
    an abstract step function
    [f : A -> byte -> option A] (with [None] = "abort immediately with
    exit code [ec]", no output), and at EOF emit [out aF] (a loop of write
    syscalls: each may take any nonempty prefix of what is left)
    followed by exit 0; [out aF = []] means no write at all.

    The per-binary obligation is a loop-head predicate [LH : A ->
    machine_state -> Prop] together with a proof that every [LH a] state
    runs deterministically to a read-pending ecall ([to_rd a]) whose
    - EOF continuation reaches the finishing phase [to_out (out a)]
      (the write loop for [out a], then exit 0 — or directly exit 0 when
      [out a] is empty), and whose
    - every-block continuation, for a delivered block [bs], reaches a
      new loop head [LH a'] when [procs f a bs = Some a'], or an
      exit-[ec] ecall when [procs f a bs = None].

    This module turns that per-iteration fact into the full trace
    characterization ([drain_obs_iff] against [drain_from cnt f out ec a0]),
    the no-error fact ([drain_no_error]), and the pair equivalence
    ([drain_strong_equiv]).  Reuses [StreamSim]'s model/read
    toolbox ([M_loop], [wseg_ok], [read0_*], [sstep_read_inv]) and
    [ExitSim]/[CatSim]'s exit/write machinery.

    Conventions, following StreamSim:

    - bytes are [byte = bv 8], channel ids/counts/exit codes are
      [word = bv 64]; [f : A -> byte -> option A], [out : A -> list byte],
      [ec : word] with [(bv_unsigned ec < 256)%Z], [cnt : word] with
      [(0 < bv_unsigned cnt <= rw_bytes_max)%Z];
    - the pending syscall numbers are Z-characterized: [ReadPend]/[WrFin]
      carry a quantified [x8] with [bv_unsigned x8 = 63%Z] (resp. [64%Z]);
    - a delivered block has 2 bounds, [Z] comparisons over
      [Z.of_nat (length bs)] (the byte-range clause is typed away);
    - the read return value is [len_word bs]; channels/exit codes are
      spelled [Z_to_bv 64 0] / [Z_to_bv 64 1]. *)

Import Stdlib.NArith.NArith Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence
  LinuxProcessSemantics.EquivalenceDefinition.OmniEquivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.LinuxProcessSem.OmniRun.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs.ReadWrite.
Import AsanTraceLemmas_Writes.SimInv AsanTraceLemmas_Writes.ExitSim. Import
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec. Import
  AsanTraceLemmas_Writes.CatSim. Import WalkBasicsAndTraceLemmas_SeqExec.CatExec
  WalkBasicsAndTraceLemmas_SeqExec.SeqExec
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StreamExec
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.WallSim
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StreamSim.

Import ListNotations.
Open Scope bv_scope.

(* Sb-store-for-any-byte-value machinery ([step_sb256] /                     *)
(* [N_to_le_bytes_1_small]) lives in [SeqExec] (reused directly, since       *)
(* this module already imports it).                                          *)

(* ========================================================================= *)
(* Abstract byte-stream processing.                                           *)
(* ========================================================================= *)

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_noncert).
Section Proc.
Context {A : Type}.
Variable f : A -> byte -> option A.

Fixpoint procs (a : A) (bs : list byte) : option A :=
  match bs with
  | [] => Some a
  | b :: rest => match f a b with Some a' => procs a' rest | None => None end
  end.

Lemma procs_app : forall bs1 bs2 a,
  procs a (bs1 ++ bs2) =
  match procs a bs1 with Some a' => procs a' bs2 | None => None end.
Proof using A f. ltac2:(PinC.pin_clear [@A; @f]).
  induction bs1 as [|b bs1 IH]; intros bs2 a; [reflexivity|].
  cbn [procs app]. destruct (f a b); [apply IH | reflexivity].
Qed.
End Proc.

(* ========================================================================= *)
(* The abstract trace set.                                                    *)
(* ========================================================================= *)

(** All read events of a list of blocks, in order, delivered on channel
    [rch].  The write-side twin is [CatSim.wevents_ch]. *)
Definition reads_ch (rch : word) (blocks : list (list byte)) : list event :=
  flat_map (fun bs => map (ReadEv rch) bs) blocks.

Lemma reads_ch_cons : forall rch bs blocks,
  reads_ch rch (bs :: blocks) = map (ReadEv rch) bs ++ reads_ch rch blocks.
Proof. reflexivity. Qed.

(** All read events of a list of blocks, in order.  Channel 0 is the only
    one a read can name: [ReadWrite.read_spec] answers -EBADF on every
    other. *)
Definition reads (blocks : list (list byte)) : list event :=
  reads_ch (Z_to_bv 64 0) blocks.

Lemma reads_cons : forall bs blocks,
  reads (bs :: blocks) = map (ReadEv (Z_to_bv 64 0)) bs ++ reads blocks.
Proof. exact (reads_ch_cons (Z_to_bv 64 0)). Qed.

Section Traces.
Context {A : Type}.
Variable cnt : word.
Variable f : A -> byte -> option A.
Variable out : A -> list byte.
Variable ec : word.

(** What the run emits after its last read block: the loop only finishes
    when the INPUT RUNS OUT, so the write-out and exit 0 appear exactly
    in the chunkings that consumed the whole stream.  While input
    remains, the trace so far is just a prefix of a longer run. *)
Definition out_tail (s : InputStream) (a : A) (fs : Fs.Fs) : list event :=
  match s with
  | IEof => map (WriteEv (Z_to_bv 64 1)) (out a) ++ [ExitEv (Z_to_bv 64 0) fs]
  | ICons _ _ => []
  end.

(** Traces admissible from abstract state [a] on the remaining input
    [s], with reads delivered on channel [rch]: either the blocks read so
    far all process fine (and, if they exhausted the input, the run
    finishes with the write-out of the final state and exit 0), or the
    last delivered block aborts processing and the run finishes with exit
    [ec] (no output).  WHICH bytes each block holds is fixed by [s] —
    [StreamSim.chunks] — so only the read CHUNKING is nondeterministic.

    [rch] is a parameter of the TRACE ALGEBRA only; it does not widen
    what a program may read. *)
Definition drain_from_ch (rch : word) (a : A) (fs : Fs.Fs) (s : InputStream)
    (tr : list event) : Prop :=
  (exists blocks s' a',
     chunks cnt s blocks s' /\
     procs f a (concat blocks) = Some a' /\
     is_prefix tr (reads_ch rch blocks ++ out_tail s' a' fs))
  \/ (exists blocks bs s' a',
     chunks cnt s (blocks ++ [bs]) s' /\
     procs f a (concat blocks) = Some a' /\
     procs f a' bs = None /\
     is_prefix tr (reads_ch rch (blocks ++ [bs]) ++ [ExitEv ec fs])).

(** The same, reading channel 0 — the only channel a read can name:
    [ReadWrite.read_spec] answers -EBADF on the rest directly, and
    [ReadWrite.readv_spec] does so through [ReadWrite.readable_fd].  This is the
    form the realization lemmas below ([star_drain_only],
    [drain_obs_iff]) are stated with. *)
Definition drain_from (a : A) (fs : Fs.Fs) (s : InputStream)
    (tr : list event) : Prop :=
  drain_from_ch (Z_to_bv 64 0) a fs s tr.

Lemma drain_from_ch_prefix : forall rch a fs s tr tr',
  drain_from_ch rch a fs s tr -> is_prefix tr' tr -> drain_from_ch rch a fs s tr'.
Proof using A cnt f out ec. ltac2:(PinC.pin_clear [@A; @cnt; @f; @out; @ec]).
  intros rch a fs s tr tr' [ (blocks & s' & a' & HC & Hp & Hpref)
                           | (blocks & bs & s' & a' & HC & Hp & Hn & Hpref) ] Hp'.
  - left. exists blocks, s', a'.
    split; [exact HC | split; [exact Hp | eapply is_prefix_trans; eauto]].
  - right. exists blocks, bs, s', a'.
    split; [exact HC | split; [exact Hp |
    split; [exact Hn | eapply is_prefix_trans; eauto]]].
Qed.

Lemma drain_from_prefix : forall a fs s tr tr',
  drain_from a fs s tr -> is_prefix tr' tr -> drain_from a fs s tr'.
Proof using A cnt f out ec. ltac2:(PinC.pin_clear [@A; @cnt; @f; @out; @ec]). exact (drain_from_ch_prefix (Z_to_bv 64
  0)). Qed.

Lemma drain_from_ch_nil : forall rch a fs s, drain_from_ch rch a fs s [].
Proof using A cnt f out ec. ltac2:(PinC.pin_clear [@A; @cnt; @f; @out; @ec]).
  intros rch a fs s. left. exists [], s, a.
  split; [constructor | split; [reflexivity | apply is_prefix_nil]].
Qed.

Lemma drain_from_nil : forall a fs s, drain_from a fs s [].
Proof using A cnt f out ec. ltac2:(PinC.pin_clear [@A; @cnt; @f; @out; @ec]). exact (drain_from_ch_nil (Z_to_bv 64 0)).
  Qed.

(** At end of input: the finishing phase. *)
Lemma drain_from_ch_out : forall rch a fs tr,
  is_prefix tr (map (WriteEv (Z_to_bv 64 1)) (out a) ++ [ExitEv (Z_to_bv 64 0) fs]) ->
  drain_from_ch rch a fs IEof tr.
Proof using A cnt f out ec. ltac2:(PinC.pin_clear [@A; @cnt; @f; @out; @ec]).
  intros rch a fs tr Hp. left. exists [], IEof, a.
  split; [constructor | split; [reflexivity | exact Hp]].
Qed.

Lemma drain_from_out : forall a fs tr,
  is_prefix tr (map (WriteEv (Z_to_bv 64 1)) (out a) ++ [ExitEv (Z_to_bv 64 0) fs]) ->
  drain_from a fs IEof tr.
Proof using A cnt f out ec. ltac2:(PinC.pin_clear [@A; @cnt; @f; @out; @ec]). exact (drain_from_ch_out (Z_to_bv 64 0)).
  Qed.

Lemma drain_from_ch_block : forall rch a a1 fs s bs tr,
  (1 <= Z.of_nat (length bs))%Z -> (Z.of_nat (length bs) <= bv_unsigned cnt)%Z ->
  fst (stream_take s (length bs)) = bs ->
  procs f a bs = Some a1 ->
  drain_from_ch rch a1 fs (snd (stream_take s (length bs))) tr ->
  drain_from_ch rch a fs s (map (ReadEv rch) bs ++ tr).
Proof using A cnt f out ec. ltac2:(PinC.pin_clear [@A; @cnt; @f; @out; @ec]).
  intros rch a a1 fs s bs tr Hlo Hhi Hpre Hs
    [ (blocks & s' & a' & HC & Hp & Hpref)
    | (blocks & bsE & s' & a' & HC & Hp & Hn & Hpref) ].
  - left. exists (bs :: blocks), s', a'.
    split; [eapply chunks_cons; eassumption |].
    split; [cbn [concat]; rewrite procs_app, Hs; exact Hp |].
    rewrite reads_ch_cons, <- app_assoc.
    apply is_prefix_app_mono. exact Hpref.
  - right. exists (bs :: blocks), bsE, s', a'.
    split; [change ((bs :: blocks) ++ [bsE]) with (bs :: (blocks ++ [bsE]));
            eapply chunks_cons; eassumption |].
    split; [cbn [concat]; rewrite procs_app, Hs; exact Hp |].
    split; [exact Hn |].
    change ((bs :: blocks) ++ [bsE]) with (bs :: (blocks ++ [bsE])).
    rewrite reads_ch_cons, <- app_assoc.
    apply is_prefix_app_mono. exact Hpref.
Qed.

Lemma drain_from_block : forall a a1 fs s bs tr,
  (1 <= Z.of_nat (length bs))%Z -> (Z.of_nat (length bs) <= bv_unsigned cnt)%Z ->
  fst (stream_take s (length bs)) = bs ->
  procs f a bs = Some a1 ->
  drain_from a1 fs (snd (stream_take s (length bs))) tr ->
  drain_from a fs s (map (ReadEv (Z_to_bv 64 0)) bs ++ tr).
Proof using A cnt f out ec. ltac2:(PinC.pin_clear [@A; @cnt; @f; @out; @ec]). exact (drain_from_ch_block (Z_to_bv 64
  0)). Qed.

Lemma drain_from_ch_err : forall rch a fs s bs tr,
  (1 <= Z.of_nat (length bs))%Z -> (Z.of_nat (length bs) <= bv_unsigned cnt)%Z ->
  fst (stream_take s (length bs)) = bs ->
  procs f a bs = None ->
  is_prefix tr [ExitEv ec fs] ->
  drain_from_ch rch a fs s (map (ReadEv rch) bs ++ tr).
Proof using A cnt f out ec. ltac2:(PinC.pin_clear [@A; @cnt; @f; @out; @ec]).
  intros rch a fs s bs tr Hlo Hhi Hpre Hn Hp. right.
  exists [], bs, (snd (stream_take s (length bs))), a.
  split; [cbn [app]; eapply chunks_cons;
          try eassumption; constructor |].
  split; [reflexivity |].
  split; [exact Hn |].
  cbn [app]. unfold reads_ch. cbn [flat_map]. rewrite app_nil_r.
  apply is_prefix_app_mono. exact Hp.
Qed.

Lemma drain_from_err : forall a fs s bs tr,
  (1 <= Z.of_nat (length bs))%Z -> (Z.of_nat (length bs) <= bv_unsigned cnt)%Z ->
  fst (stream_take s (length bs)) = bs ->
  procs f a bs = None ->
  is_prefix tr [ExitEv ec fs] ->
  drain_from a fs s (map (ReadEv (Z_to_bv 64 0)) bs ++ tr).
Proof using A cnt f out ec. ltac2:(PinC.pin_clear [@A; @cnt; @f; @out; @ec]). exact (drain_from_ch_err (Z_to_bv 64 0)).
  Qed.

End Traces.

(* ========================================================================= *)
(* Model plumbing.                                                            *)
(* ========================================================================= *)

Lemma fd1chan_with_stdin : forall s m, fd1chan m -> fd1chan (with_stdin s m).
Proof. intros s m H. exact H. Qed.

Lemma m_fds_with_stdin : forall s m, m_fds (with_stdin s m) = m_fds m.
Proof. reflexivity. Qed.

(* ========================================================================= *)
(* The generic drain-loop theory.                                             *)
(* ========================================================================= *)

Section Drain.
Context {A : Type}.
Variable segs : list Segment.
Variable cnt : word.
Hypothesis Hcnt : (0 < bv_unsigned cnt <= rw_bytes_max)%Z.
Variable f : A -> byte -> option A.
Variable out : A -> list byte.
Variable ec : word.
Hypothesis Hec : (bv_unsigned ec < 256)%Z.
Variable LH : A -> machine_state -> Prop.

(** The state runs (deterministically) to some [LH a] loop-head state. *)
Definition lh_next (a : A) (ms : machine_state) : Prop :=
  exists ms', msteps segs ms ms' /\ LH a ms'.

(** A write-pending ecall state that delivers exactly [bs] to stdout and
    then reaches exit 0.  Delivery is a [WallSim.to_wall] put-style RETRY
    LOOP, not a single ecall: each write may return any nonempty prefix of
    what is left, so the return is NOT pinned to a2 and [bs] may take one
    syscall or many.  The nonemptiness side condition is the loop's own
    ([to_wall] never delivers zero bytes). *)
Definition WrFin (bs : list byte) (ms : machine_state) : Prop :=
  (1 <= length bs)%nat /\
  to_wall segs (Z_to_bv 64 1) ms bs (to_exit segs (Z_to_bv 64 0)).

(** The finishing phase: emit [bs] (empty = no write) then exit 0. *)
Inductive to_out : list byte -> machine_state -> Prop :=
| tout_exit : forall ms, to_exit segs (Z_to_bv 64 0) ms -> to_out [] ms
| tout_wr : forall bs ms, WrFin bs ms -> to_out bs ms
| tout_step : forall bs ms ms',
    ms_svc_pending ms = None ->
    RiscvSemantics.step segs ms = MachineOk ms' ->
    to_out bs ms' -> to_out bs ms.

(** A read-pending ecall state (fd 0, count [cnt], buffer a1 writable) at
    abstract state [a], together with both continuations. *)
Definition ReadPend (a : A) (ms : machine_state) : Prop :=
  exists buf x8,
  ms_svc_pending ms = Some x8 /\
  bv_unsigned x8 = 63%Z /\
  ms_gpr ms 0 = Z_to_bv 64 0 /\
  ms_gpr ms 1 = buf /\
  ms_gpr ms 2 = cnt /\
  (exists w, read_bytes_map (ms_writable_byte segs ms) buf cnt
             = Some w) /\
  (* the destination range passes [access_ok]: [vfs_read] tests
     [buf + cnt <= TASK_SIZE] before it looks at the input, and being
     mapped is not that — [read_bytes_map] walks the range in word
     arithmetic, which wraps at 2^64.  Like [buf_modeled (out a)] below,
     this is carried on the states the binary actually reaches, and a
     binary's read buffer is far under [State.TASK_SIZE]. *)
  access_okb buf (bv_unsigned cnt) = true /\
  to_out (out a) (advance_past_svc (set_gpr0 ms (Z_to_bv 64 0))) /\
  (* the finishing phase's first write offers all of [out a], so it has to be
     inside the transfer size the model judges ([Uaccess.rw_bytes_max]).
     Carried here, on the states the binary actually reaches, rather than
     as a claim about [out] at every abstract state — the per-binary
     proof discharges it exactly where its own length caps are known. *)
  buf_modeled (out a) /\
  (forall bs,
     (1 <= Z.of_nat (length bs))%Z -> (Z.of_nat (length bs) <= bv_unsigned cnt)%Z ->
     match procs f a bs with
     | Some a' => lh_next a'
         (advance_past_svc (apply_effect ms
            (mkEffect (len_word bs) [(buf, bs)] [])))
     | None => to_exit segs ec
         (advance_past_svc (apply_effect ms
            (mkEffect (len_word bs) [(buf, bs)] [])))
     end).

(** Straight line of instructions to a read-pending state. *)
Inductive to_rd : A -> machine_state -> Prop :=
| trd_here : forall a ms, ReadPend a ms -> to_rd a ms
| trd_step : forall a ms ms',
    ms_svc_pending ms = None ->
    RiscvSemantics.step segs ms = MachineOk ms' ->
    to_rd a ms' -> to_rd a ms.

Lemma msteps_to_rd : forall a ms ms',
  msteps segs ms ms' -> to_rd a ms' -> to_rd a ms.
Proof using A segs cnt f out ec LH. ltac2:(PinC.pin_clear [@A; @segs; @cnt; @f; @out; @ec; @LH]).
  intros a ms ms' H; induction H; [auto|].
  intro Hrd. eapply trd_step; eauto.
Qed.

Lemma msteps_to_out : forall bs ms ms',
  msteps segs ms ms' -> to_out bs ms' -> to_out bs ms.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros bs ms ms' H; induction H; [auto|].
  intro Ho. eapply tout_step; eauto.
Qed.

(** A finishing phase IS a write-all tail derivation down to the exit
    line (the [to_out] instruction prefix becomes [twt_step]s). *)
Lemma to_out_wall_tail : forall bs ms,
  to_out bs ms ->
  to_wall_tail segs (Z_to_bv 64 1) ms bs (to_exit segs (Z_to_bv 64 0)).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros bs ms H;
    induction H as [ms Hte | bs ms HWF | bs ms ms' Hsvc Hstep Ho IH].
  - apply twt_done. exact Hte.
  - destruct HWF as [Hnb Hwl]. apply twt_more; assumption.
  - eapply twt_step; eauto.
Qed.

(** The single per-binary hypothesis: every loop head runs to a read. *)
Variable H_LH : forall a ms, LH a ms -> to_rd a ms.

Lemma lh_next_to_rd : forall a ms, lh_next a ms -> to_rd a ms.
Proof using A segs cnt f out ec LH H_LH. ltac2:(PinC.pin_clear [@A; @segs; @cnt; @f; @out; @ec; @LH; @H_LH]).
  intros a ms (ms' & Hm & HL). eapply msteps_to_rd; [exact Hm | apply H_LH, HL].
Qed.

(* ------------------------------------------------------------------------- *)
(* Straight lines are event-free star runs.                                   *)
(* ------------------------------------------------------------------------- *)

Lemma to_rd_star : forall a ms model,
  m_halted model = None -> m_vm_lazy model = [] -> to_rd a ms ->
  exists msR, ReadPend a msR /\
    star segs (mkCfg ms model) [] (mkCfg msR model).
Proof using A segs cnt f out ec LH. ltac2:(PinC.pin_clear [@A; @segs; @cnt; @f; @out; @ec; @LH]).
  intros a ms model Hh Hlazy Hrd.
  induction Hrd as [a ms HRP | a ms ms' Hsvc Hstep Hrd IH].
  - exists ms. split; [exact HRP | apply star_refl].
  - destruct IH as (msR & HRP & Hstar).
    exists msR. split; [exact HRP|].
    change ([] : list event) with (([] : list event) ++ []).
    eapply star_step; [apply (sstep_instr segs ms model ms' model) | exact Hstar];
      try assumption.
    rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
Qed.

Lemma msteps_star : forall ms ms' model,
  m_halted model = None -> m_vm_lazy model = [] -> msteps segs ms ms' ->
  star segs (mkCfg ms model) [] (mkCfg ms' model).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' model Hh Hlazy H. induction H as [ms | ms ms1 ms2 Hsvc Hstep H IH].
  - apply star_refl.
  - change ([] : list event) with (([] : list event) ++ []).
    eapply star_step; [apply (sstep_instr segs ms model ms1 model) | exact IH];
      try assumption.
    rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The finishing phase: admissibility and exhaustiveness.                     *)
(* ------------------------------------------------------------------------- *)

Lemma to_out_star_admits : forall bs ms model,
  fd1chan model -> m_halted model = None -> m_vm_lazy model = [] ->
  to_out bs ms -> buf_modeled bs ->
  exists c, star segs (mkCfg ms model)
              (map (WriteEv (Z_to_bv 64 1)) bs ++ [ExitEv (Z_to_bv 64 0) (m_fs model)]) c.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros bs ms model Hfd1 Hh Hlazy Ho Hbm. revert Hbm.
  induction Ho as [ms Hte | bs ms HWF | bs ms ms' Hsvc Hstep Ho IH]; intro Hbm.
  - cbn [map app].
    destruct (to_exit_star_admits segs (Z_to_bv 64 0) ms model Hh Hlazy Hte) as [c Hstar].
    exists c. rewrite band0_255 in Hstar. exact Hstar.
  - destruct HWF as (Hnb & Hwl).
    eapply (to_wall_star_admits segs (Z_to_bv 64 1) (Z_to_bv 64 1) fd32_1
              ms bs _ Hwl Hbm model);
      [exact Hh | exact Hlazy | apply fd1chan_fdchan; exact Hfd1 |].
    intros ms' Hex.
    destruct (to_exit_star_admits segs (Z_to_bv 64 0) ms' model Hh Hlazy Hex)
      as [c Hstar].
    exists c. rewrite band0_255 in Hstar. exact Hstar.
  - destruct (IH Hbm) as [c Hstar]. exists c.
    replace (map (WriteEv (Z_to_bv 64 1)) bs ++ [ExitEv (Z_to_bv 64 0) (m_fs model)])
      with ([] ++ (map (WriteEv (Z_to_bv 64 1)) bs ++ [ExitEv (Z_to_bv 64 0) (m_fs model)]))
      by reflexivity.
    eapply star_step; [apply (sstep_instr segs ms model ms' model) | exact Hstar];
      try assumption.
    rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
Qed.

Lemma to_out_star_only : forall bs ms model,
  fd1chan model -> m_halted model = None -> m_vm_lazy model = [] ->
  to_out bs ms -> buf_modeled bs ->
  forall tr c, star segs (mkCfg ms model) tr c ->
  is_prefix tr (map (WriteEv (Z_to_bv 64 1)) bs ++ [ExitEv (Z_to_bv 64 0) (m_fs model)]).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros bs ms model Hfd1 Hh Hlazy Ho Hbm. revert Hbm.
  induction Ho as [ms Hte | bs ms HWF | bs ms ms' Hsvc Hstep Ho IH];
    intros Hbm tr c Hstar.
  - cbn [map app].
    destruct (to_exit_star_only segs (Z_to_bv 64 0) ms model Hh Hlazy Hte tr c Hstar)
      as [-> | ->].
    + apply is_prefix_nil.
    + rewrite band0_255. apply is_prefix_refl.
  - destruct HWF as (Hnb & Hwl).
    eapply (to_wall_star_only segs (Z_to_bv 64 1) (Z_to_bv 64 1) fd32_1
              ms bs _ Hwl Hbm model);
      [exact Hh | exact Hlazy | apply fd1chan_fdchan; exact Hfd1 | | exact Hstar].
    intros ms' tr' c' Hex Hstar'.
    destruct (to_exit_star_only segs (Z_to_bv 64 0) ms' model Hh Hlazy Hex tr' c' Hstar')
      as [-> | ->].
    + apply is_prefix_nil.
    + rewrite band0_255. apply is_prefix_refl.
  - inversion Hstar as [|c1 evs c2 tr2 c3 Hss Hstar2]; subst; [apply is_prefix_nil|].
    destruct (sstep_instr_inv segs ms model ms' evs (SNext c2)
                Hlazy Hsvc Hstep Hss) as [Hevs Hc2].
    subst evs. inversion Hc2; subst c2. cbn [app].
    exact (IH Hbm tr2 _ Hstar2).
Qed.

(* ------------------------------------------------------------------------- *)
(* Channel-read spec facts at count [cnt]: thin corollaries of StreamSim's    *)
(* [cnt]-parameterized read0_* family, instantiated at the                    *)
(* section's [cnt]/[Hcnt] instead of re-proving the whole family              *)
(* (StreamSim's own loop applies the same lemmas at its section's [cnt]).      *)
(* ------------------------------------------------------------------------- *)

Lemma read0_check_eof_cnt : forall ms x8 model w,
  bv_unsigned x8 = 63%Z ->
  fd_lookup (m_fds model) (Z_to_bv 64 0) = Some (FdChannel (Z_to_bv 64 0)) ->
  m_stdin model = IEof ->
  ms_gpr ms 0 = Z_to_bv 64 0 -> ms_gpr ms 2 = cnt ->
  read_bytes_map (ms_writable_byte segs ms) (ms_gpr ms 1) cnt = Some w ->
  (* the range passes [access_ok]: [vfs_read] tests it before the fd's
     content is consulted *)
  access_okb (ms_gpr ms 1) (bv_unsigned cnt) = true ->
  check_read (sys_input segs ms x8)
    (fd32 (ms_gpr ms 0)) (ms_gpr ms 1) (ms_gpr ms 2)
    (mkEffect (Z_to_bv 64 0) [] []) model
    = CheckOk model [].
Proof using segs cnt Hcnt. ltac2:(PinC.pin_clear [@segs; @cnt; @Hcnt]). apply (StreamSim.read0_check_eof cnt Hcnt). Qed.

Lemma read0_ok_eof_cnt : forall ms x8 model w,
  bv_unsigned x8 = 63%Z ->
  fd_lookup (m_fds model) (Z_to_bv 64 0) = Some (FdChannel (Z_to_bv 64 0)) ->
  m_stdin model = IEof ->
  ms_gpr ms 0 = Z_to_bv 64 0 -> ms_gpr ms 2 = cnt ->
  read_bytes_map (ms_writable_byte segs ms) (ms_gpr ms 1) cnt = Some w ->
  (* the range passes [access_ok]: [vfs_read] tests it before the fd's
     content is consulted *)
  access_okb (ms_gpr ms 1) (bv_unsigned cnt) = true ->
  syscall_spec (sys_input segs ms x8) model
    (Ok (mkEffect (Z_to_bv 64 0) [] []) model []).
Proof using segs cnt Hcnt. ltac2:(PinC.pin_clear [@segs; @cnt; @Hcnt]). apply (StreamSim.read0_ok_eof cnt Hcnt). Qed.

Lemma read0_check_bytes_cnt : forall ms x8 model w bs,
  bv_unsigned x8 = 63%Z ->
  fd_lookup (m_fds model) (Z_to_bv 64 0) = Some (FdChannel (Z_to_bv 64 0)) ->
  ms_gpr ms 0 = Z_to_bv 64 0 -> ms_gpr ms 2 = cnt ->
  read_bytes_map (ms_writable_byte segs ms) (ms_gpr ms 1) cnt = Some w ->
  access_okb (ms_gpr ms 1) (bv_unsigned cnt) = true ->
  (1 <= Z.of_nat (length bs))%Z -> (Z.of_nat (length bs) <= bv_unsigned cnt)%Z ->
  fst (stream_take (m_stdin model) (length bs)) = bs ->
  check_read (sys_input segs ms x8)
    (fd32 (ms_gpr ms 0)) (ms_gpr ms 1) (ms_gpr ms 2)
    (mkEffect (len_word bs) [(ms_gpr ms 1, bs)] []) model
    = CheckOk (with_stdin (snd (stream_take (m_stdin model) (length bs))) model)
              (map (ReadEv (Z_to_bv 64 0)) bs).
Proof using segs cnt Hcnt. ltac2:(PinC.pin_clear [@segs; @cnt; @Hcnt]). apply (StreamSim.read0_check_bytes cnt Hcnt).
  Qed.

Lemma read0_ok_bytes_cnt : forall ms x8 model w bs,
  bv_unsigned x8 = 63%Z ->
  fd_lookup (m_fds model) (Z_to_bv 64 0) = Some (FdChannel (Z_to_bv 64 0)) ->
  ms_gpr ms 0 = Z_to_bv 64 0 -> ms_gpr ms 2 = cnt ->
  read_bytes_map (ms_writable_byte segs ms) (ms_gpr ms 1) cnt = Some w ->
  access_okb (ms_gpr ms 1) (bv_unsigned cnt) = true ->
  (1 <= Z.of_nat (length bs))%Z -> (Z.of_nat (length bs) <= bv_unsigned cnt)%Z ->
  fst (stream_take (m_stdin model) (length bs)) = bs ->
  syscall_spec (sys_input segs ms x8) model
    (Ok (mkEffect (len_word bs) [(ms_gpr ms 1, bs)] [])
        (with_stdin (snd (stream_take (m_stdin model) (length bs))) model)
        (map (ReadEv (Z_to_bv 64 0)) bs)).
Proof using segs cnt Hcnt. ltac2:(PinC.pin_clear [@segs; @cnt; @Hcnt]). apply (StreamSim.read0_ok_bytes cnt Hcnt). Qed.

Lemma read0_ok_inv_cnt : forall ms x8 model buf w eff model' evs,
  bv_unsigned x8 = 63%Z ->
  fd_lookup (m_fds model) (Z_to_bv 64 0) = Some (FdChannel (Z_to_bv 64 0)) ->
  ms_gpr ms 0 = Z_to_bv 64 0 -> ms_gpr ms 1 = buf -> ms_gpr ms 2 = cnt ->
  read_bytes_map (ms_writable_byte segs ms) buf cnt = Some w ->
  (* the range passes [access_ok]: [vfs_read] tests it before the fd's
     content is consulted *)
  access_okb buf (bv_unsigned cnt) = true ->
  syscall_spec (sys_input segs ms x8) model (Ok eff model' evs) ->
  (m_stdin model = IEof /\ eff = mkEffect (Z_to_bv 64 0) [] [] /\
   model' = model /\ evs = [])
  \/ (exists bs,
        (1 <= Z.of_nat (length bs))%Z /\ (Z.of_nat (length bs) <= bv_unsigned cnt)%Z /\
        fst (stream_take (m_stdin model) (length bs)) = bs /\
        eff = mkEffect (len_word bs) [(buf, bs)] [] /\
        model' = with_stdin (snd (stream_take (m_stdin model) (length bs))) model /\
        evs = map (ReadEv (Z_to_bv 64 0)) bs).
Proof using segs cnt Hcnt. ltac2:(PinC.pin_clear [@segs; @cnt; @Hcnt]). apply (StreamSim.read0_ok_inv cnt Hcnt). Qed.

Lemma read0_no_err_cnt : forall ms x8 model w,
  bv_unsigned x8 = 63%Z ->
  fd_lookup (m_fds model) (Z_to_bv 64 0) = Some (FdChannel (Z_to_bv 64 0)) ->
  ms_gpr ms 0 = Z_to_bv 64 0 -> ms_gpr ms 2 = cnt ->
  read_bytes_map (ms_writable_byte segs ms) (ms_gpr ms 1) cnt = Some w ->
  (* the range passes [access_ok]: [vfs_read] tests it before the fd's
     content is consulted *)
  access_okb (ms_gpr ms 1) (bv_unsigned cnt) = true ->
  ~ syscall_spec (sys_input segs ms x8) model Unmodeled.
Proof using segs cnt Hcnt. ltac2:(PinC.pin_clear [@segs; @cnt; @Hcnt]). apply (StreamSim.read0_no_unmodeled cnt Hcnt).
  Qed.

Lemma sstep_read_inv_cnt : forall ms model buf x8 w evs st,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  fd_lookup (m_fds model) (Z_to_bv 64 0) = Some (FdChannel (Z_to_bv 64 0)) ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 63%Z ->
  ms_gpr ms 0 = Z_to_bv 64 0 -> ms_gpr ms 1 = buf -> ms_gpr ms 2 = cnt ->
  read_bytes_map (ms_writable_byte segs ms) buf cnt = Some w ->
  (* the range passes [access_ok]: [vfs_read] tests it before the fd's
     content is consulted *)
  access_okb buf (bv_unsigned cnt) = true ->
  sstep segs (mkCfg ms model) evs st ->
  (m_stdin model = IEof /\ evs = [] /\
   st = SNext (mkCfg (advance_past_svc (set_gpr0 ms (Z_to_bv 64 0))) model))
  \/ (exists bs,
        (1 <= Z.of_nat (length bs))%Z /\ (Z.of_nat (length bs) <= bv_unsigned cnt)%Z /\
        fst (stream_take (m_stdin model) (length bs)) = bs /\
        evs = map (ReadEv (Z_to_bv 64 0)) bs /\
        st = SNext (mkCfg
               (advance_past_svc (apply_effect ms
                  (mkEffect (len_word bs) [(buf, bs)] [])))
               (with_stdin (snd (stream_take (m_stdin model) (length bs)))
                           model))).
Proof using segs cnt Hcnt. ltac2:(PinC.pin_clear [@segs; @cnt; @Hcnt]). apply (StreamSim.sstep_read_inv cnt Hcnt). Qed.

(* ------------------------------------------------------------------------- *)
(* Admissibility: every drain trace is realized.                              *)
(* ------------------------------------------------------------------------- *)

(** One loop iteration: deliver block [bs] off the front of the model's
    input, run the per-binary continuation, and land at the successor
    state with the shortened input. *)
Lemma drain_read_step : forall bs ms model buf x8 w,
  M_loop model ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 63%Z ->
  ms_gpr ms 0 = Z_to_bv 64 0 -> ms_gpr ms 1 = buf ->
  ms_gpr ms 2 = cnt ->
  read_bytes_map (ms_writable_byte segs ms) buf cnt = Some w ->
  access_okb buf (bv_unsigned cnt) = true ->
  (1 <= Z.of_nat (length bs))%Z -> (Z.of_nat (length bs) <= bv_unsigned cnt)%Z ->
  fst (stream_take (m_stdin model) (length bs)) = bs ->
  sstep segs (mkCfg ms model) (map (ReadEv (Z_to_bv 64 0)) bs)
    (SNext (mkCfg (advance_past_svc (apply_effect ms
                     (mkEffect (len_word bs) [(buf, bs)] [])))
                  (with_stdin (snd (stream_take (m_stdin model) (length bs)))
                              model))).
Proof using segs cnt Hcnt. ltac2:(PinC.pin_clear [@segs; @cnt; @Hcnt]).
  intros bs ms model buf x8 w HM Hsvc Hno Hg0 Hg1 Hg2 Hw Haok Hlo Hhi Hpre.
  pose proof HM as (Hfd0 & Hfd1 & Hh & Hlazy).
  apply (sstep_syscall segs ms model x8
           (mkEffect (len_word bs) [(buf, bs)] [])
           (with_stdin (snd (stream_take (m_stdin model) (length bs))) model)
           (with_stdin (snd (stream_take (m_stdin model) (length bs))) model)
           (map (ReadEv (Z_to_bv 64 0)) bs));
    [exact Hh | exact Hsvc | | exact Hh |].
  - rewrite <- Hg1. rewrite <- Hg1 in Hw, Haok.
    apply read0_ok_bytes_cnt with (w := w); assumption.
  - rewrite (materialize_model_accesses_no_lazy _ _).
    + reflexivity.
    + rewrite m_vm_lazy_with_stdin. exact Hlazy.
Qed.

Lemma drain_star_admits_ok : forall s blocks s',
  chunks cnt s blocks s' ->
  forall a a' ms model,
  M_loop model -> m_stdin model = s -> to_rd a ms ->
  procs f a (concat blocks) = Some a' ->
  exists c, star segs (mkCfg ms model)
              (reads blocks ++ out_tail out s' a' (m_fs model)) c.
Proof using A segs cnt Hcnt f out ec LH H_LH. ltac2:(PinC.pin_clear [@A; @segs; @cnt; @Hcnt; @f; @out; @ec; @LH;
  @H_LH]).
  intros s blocks s' HC.
  induction HC as [s | s bs blocks s'' Hlo Hhi Hpre HC IH];
    intros a a' ms model HM Hst Hrd Hp;
    pose proof HM as (Hfd0 & Hfd1 & Hh & Hlazy).
  - cbn [concat procs] in Hp. injection Hp as <-.
    unfold reads, reads_ch. cbn [flat_map app].
    destruct s as [|b0 s0] eqn:Hs.
    + (* the input has run out: EOF read, then the finishing phase *)
      destruct (to_rd_star a ms model Hh Hlazy Hrd) as (msR & (buf & x8 & HRP) & Hstar0).
      destruct HRP as (Hsvc & Hno & Hg0 & Hg1 & Hg2 & (w & Hw) & Haok & Hout & Hobm & _).
      assert (HssE : sstep segs (mkCfg msR model) []
                (SNext (mkCfg (advance_past_svc (set_gpr0 msR (Z_to_bv 64 0)))
                              model))).
      { rewrite <- (apply_effect_no_write msR (Z_to_bv 64 0)).
        apply (sstep_syscall segs msR model x8 (mkEffect (Z_to_bv 64 0) [] [])
                 model model []);
          [exact Hh | exact Hsvc | | exact Hh |].
        - rewrite <- Hg1 in Hw, Haok.
          exact (read0_ok_eof_cnt msR x8 model w Hno Hfd0 Hst Hg0 Hg2 Hw
                   Haok).
        - rewrite (materialize_model_accesses_no_lazy model _ Hlazy). reflexivity. }
      destruct (to_out_star_admits (out a) _ model Hfd1 Hh Hlazy Hout Hobm) as [c Hstar2].
      exists c. cbn [out_tail].
      replace (map (WriteEv (Z_to_bv 64 1)) (out a)
                 ++ [ExitEv (Z_to_bv 64 0) (m_fs model)])
        with (([] : list event)
                ++ ([] ++ (map (WriteEv (Z_to_bv 64 1)) (out a)
                             ++ [ExitEv (Z_to_bv 64 0) (m_fs model)])))
        by reflexivity.
      eapply star_trans; [exact Hstar0|].
      eapply star_step; [exact HssE | exact Hstar2].
    + (* input remains: nothing more is emitted along this chunking *)
      cbn [out_tail app]. exists (mkCfg ms model). apply star_refl.
  - (* one more block *)
    cbn [concat] in Hp. rewrite procs_app in Hp.
    destruct (procs f a bs) as [a1|] eqn:Hp1; [|discriminate].
    destruct (to_rd_star a ms model Hh Hlazy Hrd) as (msR & (buf & x8 & HRP) & Hstar0).
    destruct HRP as (Hsvc & Hno & Hg0 & Hg1 & Hg2 & (w & Hw) & Haok & Hout & Hobm & Hbytes).
    pose proof (Hbytes bs Hlo Hhi) as Hcont.
    rewrite Hp1 in Hcont.
    set (advB := advance_past_svc (apply_effect msR
                   (mkEffect (len_word bs) [(buf, bs)] []))) in *.
    set (model' := with_stdin (snd (stream_take s (length bs))) model).
    assert (HM' : M_loop model')
      by (unfold model'; rewrite <- Hst; apply M_loop_take; exact HM).
    assert (Hst' : m_stdin model' = snd (stream_take s (length bs)))
      by reflexivity.
    assert (HssR : sstep segs (mkCfg msR model) (map (ReadEv (Z_to_bv 64 0)) bs)
              (SNext (mkCfg advB model'))).
    { unfold advB, model'. rewrite <- Hst.
      eapply (drain_read_step bs msR model buf x8 w HM Hsvc Hno Hg0 Hg1 Hg2 Hw Haok
                Hlo Hhi); rewrite Hst; exact Hpre. }
    destruct Hcont as (msL & Hms & HLa1).
    pose proof (msteps_to_rd a1 _ _ Hms (H_LH _ _ HLa1)) as Hrd1.
    destruct (IH a1 a' advB model' HM' Hst' Hrd1 Hp) as [c Hstar3].
    exists c.
    change (m_fs model') with (m_fs model) in Hstar3.
    rewrite reads_cons, <- app_assoc.
    replace (map (ReadEv (Z_to_bv 64 0)) bs
               ++ reads blocks ++ out_tail out s'' a' (m_fs model))
      with (([] : list event)
              ++ (map (ReadEv (Z_to_bv 64 0)) bs
                    ++ (reads blocks ++ out_tail out s'' a' (m_fs model))))
      by reflexivity.
    eapply star_trans; [exact Hstar0|].
    eapply star_step; [exact HssR | exact Hstar3].
Qed.

Lemma drain_star_admits_err : forall s blocks s1,
  chunks cnt s blocks s1 ->
  forall a a' bsE ms model,
  M_loop model -> m_stdin model = s -> to_rd a ms ->
  procs f a (concat blocks) = Some a' ->
  (1 <= Z.of_nat (length bsE))%Z -> (Z.of_nat (length bsE) <= bv_unsigned cnt)%Z ->
  fst (stream_take s1 (length bsE)) = bsE ->
  procs f a' bsE = None ->
  exists c, star segs (mkCfg ms model)
              (reads (blocks ++ [bsE]) ++ [ExitEv ec (m_fs model)]) c.
Proof using A segs cnt Hcnt f out ec Hec LH H_LH. ltac2:(PinC.pin_clear [@A; @segs; @cnt; @Hcnt; @f; @out; @ec; @Hec;
  @LH; @H_LH]).
  intros s blocks s1 HC.
  induction HC as [s | s bs blocks s'' Hlo Hhi Hpre HC IH];
    intros a a' bsE ms model HM Hst Hrd Hp HloE HhiE HpreE Hn;
    pose proof HM as (Hfd0 & Hfd1 & Hh & Hlazy).
  - cbn [concat procs] in Hp. injection Hp as <-.
    destruct (to_rd_star a ms model Hh Hlazy Hrd) as (msR & (buf & x8 & HRP) & Hstar0).
    destruct HRP as (Hsvc & Hno & Hg0 & Hg1 & Hg2 & (w & Hw) & Haok & Hout & Hobm & Hbytes).
    pose proof (Hbytes bsE HloE HhiE) as Hcont.
    rewrite Hn in Hcont.
    set (advB := advance_past_svc (apply_effect msR
                   (mkEffect (len_word bsE) [(buf, bsE)] []))) in *.
    set (model' := with_stdin (snd (stream_take s (length bsE))) model).
    assert (Hh' : m_halted model' = None) by exact Hh.
    assert (Hlazy' : m_vm_lazy model' = [])
      by (unfold model'; rewrite m_vm_lazy_with_stdin; exact Hlazy).
    assert (HssR : sstep segs (mkCfg msR model) (map (ReadEv (Z_to_bv 64 0)) bsE)
              (SNext (mkCfg advB model'))).
    { unfold advB, model'. rewrite <- Hst.
      eapply (drain_read_step bsE msR model buf x8 w HM Hsvc Hno Hg0 Hg1 Hg2 Hw Haok
                HloE HhiE); rewrite Hst; exact HpreE. }
    destruct (to_exit_star_admits segs ec advB model' Hh' Hlazy' Hcont) as [c Hstar2].
    rewrite land_255_small in Hstar2 by exact Hec.
    change (m_fs model') with (m_fs model) in Hstar2.
    exists c.
    cbn [app]. unfold reads, reads_ch. cbn [flat_map]. rewrite app_nil_r.
    replace (map (ReadEv (Z_to_bv 64 0)) bsE ++ [ExitEv ec (m_fs model)])
      with (([] : list event)
              ++ (map (ReadEv (Z_to_bv 64 0)) bsE ++ [ExitEv ec (m_fs model)]))
      by reflexivity.
    eapply star_trans; [exact Hstar0|].
    eapply star_step; [exact HssR | exact Hstar2].
  - cbn [concat] in Hp. rewrite procs_app in Hp.
    destruct (procs f a bs) as [a1|] eqn:Hp1; [|discriminate].
    destruct (to_rd_star a ms model Hh Hlazy Hrd) as (msR & (buf & x8 & HRP) & Hstar0).
    destruct HRP as (Hsvc & Hno & Hg0 & Hg1 & Hg2 & (w & Hw) & Haok & Hout & Hobm & Hbytes).
    pose proof (Hbytes bs Hlo Hhi) as Hcont.
    rewrite Hp1 in Hcont.
    set (advB := advance_past_svc (apply_effect msR
                   (mkEffect (len_word bs) [(buf, bs)] []))) in *.
    set (model' := with_stdin (snd (stream_take s (length bs))) model).
    assert (HM' : M_loop model')
      by (unfold model'; rewrite <- Hst; apply M_loop_take; exact HM).
    assert (Hst' : m_stdin model' = snd (stream_take s (length bs)))
      by reflexivity.
    assert (HssR : sstep segs (mkCfg msR model) (map (ReadEv (Z_to_bv 64 0)) bs)
              (SNext (mkCfg advB model'))).
    { unfold advB, model'. rewrite <- Hst.
      eapply (drain_read_step bs msR model buf x8 w HM Hsvc Hno Hg0 Hg1 Hg2 Hw Haok
                Hlo Hhi); rewrite Hst; exact Hpre. }
    destruct Hcont as (msL & Hms & HLa1).
    pose proof (msteps_to_rd a1 _ _ Hms (H_LH _ _ HLa1)) as Hrd1.
    destruct (IH a1 a' bsE advB model' HM' Hst' Hrd1 Hp HloE HhiE HpreE Hn)
      as [c Hstar3].
    exists c.
    change (m_fs model') with (m_fs model) in Hstar3.
    change ((bs :: blocks) ++ [bsE]) with (bs :: (blocks ++ [bsE])).
    rewrite reads_cons, <- app_assoc.
    replace (map (ReadEv (Z_to_bv 64 0)) bs
               ++ reads (blocks ++ [bsE]) ++ [ExitEv ec (m_fs model)])
      with (([] : list event)
              ++ (map (ReadEv (Z_to_bv 64 0)) bs
                    ++ (reads (blocks ++ [bsE]) ++ [ExitEv ec (m_fs model)])))
      by reflexivity.
    eapply star_trans; [exact Hstar0|].
    eapply star_step; [exact HssR | exact Hstar3].
Qed.

(* ------------------------------------------------------------------------- *)
(* Exhaustiveness: every run trace is a drain trace.                          *)
(* ------------------------------------------------------------------------- *)

Lemma star_drain_only : forall c0 tr c', star segs c0 tr c' ->
  forall a ms model, c0 = mkCfg ms model -> M_loop model -> to_rd a ms ->
  drain_from cnt f out ec a (m_fs model) (m_stdin model) tr.
Proof using A segs cnt Hcnt f out ec Hec LH H_LH. ltac2:(PinC.pin_clear [@A; @segs; @cnt; @Hcnt; @f; @out; @ec; @Hec;
  @LH; @H_LH]).
  intros c0 tr c' Hstar.
  induction Hstar as [c | c1 evs c2 tr2 c3 Hss Hstar IH];
    intros a ms model Heq HM Hrd; subst.
  - apply drain_from_nil.
  - pose proof HM as (Hfd0 & Hfd1 & Hh & Hlazy).
    destruct Hrd as [a ms (buf & x8 & HRP) | a ms ms' Hsvc Hstep Hrd'].
    + (* at the read ecall *)
      destruct HRP as (Hsvc & Hno & Hg0 & Hg1 & Hg2 & (w & Hw) & Haok & Hout & Hobm & Hbytes).
      destruct (sstep_read_inv_cnt ms model buf x8 w evs (SNext c2)
                  Hh Hlazy Hfd0 Hsvc Hno Hg0 Hg1 Hg2 Hw Haok Hss)
        as [(Hs & Hevs & Hc2) | (bs & Hlo & Hhi & Hpre & Hevs & Hc2)];
        inversion Hc2; subst.
      * (* end of input: the rest is the finishing phase *)
        pose proof (to_out_star_only (out a) _ model Hfd1 Hh Hlazy Hout Hobm
                      tr2 c3 Hstar) as Hpref.
        cbn [app]. rewrite Hs. apply drain_from_out. exact Hpref.
      * (* bytes *)
        pose proof (Hbytes bs Hlo Hhi) as Hcont.
        destruct (procs f a bs) as [a1|] eqn:Hp1.
        -- destruct Hcont as (msL & Hms & HLa1).
           pose proof (msteps_to_rd a1 _ _ Hms (H_LH _ _ HLa1)) as Hrd1.
           apply drain_from_block with (a1 := a1);
             [exact Hlo | exact Hhi | exact Hpre | exact Hp1 |].
           exact (IH a1 _ _ eq_refl (M_loop_take (length bs) model HM) Hrd1).
        -- apply drain_from_err;
             [exact Hlo | exact Hhi | exact Hpre | exact Hp1 |].
           destruct (to_exit_star_only segs ec _
                       (with_stdin (snd (stream_take (m_stdin model) (length bs)))
                                   model) Hh ltac:(rewrite m_vm_lazy_with_stdin; exact Hlazy)
                       Hcont tr2 c3 Hstar)
             as [-> | ->].
           ++ apply is_prefix_nil.
           ++ change (m_fs (with_stdin
                              (snd (stream_take (m_stdin model) (length bs)))
                              model)) with (m_fs model).
              rewrite land_255_small by exact Hec. apply is_prefix_refl.
    + (* an ordinary instruction *)
      destruct (sstep_instr_inv segs ms model ms' evs (SNext c2)
                  Hlazy Hsvc Hstep Hss) as [Hevs Hc2].
      subst evs. inversion Hc2; subst c2. cbn [app].
      exact (IH a _ model eq_refl HM Hrd').
Qed.

(* ------------------------------------------------------------------------- *)
(* No error: the phase invariant.                                             *)
(* ------------------------------------------------------------------------- *)

Definition dinv (c : config) : Prop :=
  (M_loop (cfg_model c) /\ exists a, to_rd a (cfg_ms c))
  \/ (fd1chan (cfg_model c) /\ m_halted (cfg_model c) = None /\
      m_vm_lazy (cfg_model c) = [] /\
      exists rest, buf_modeled rest /\
        to_wall_tail segs (Z_to_bv 64 1) (cfg_ms c) rest
          (to_exit segs (Z_to_bv 64 0)))
  \/ on_path segs (Z_to_bv 64 0) c
  \/ on_path segs ec c.

Lemma wall_out_dinv_step : forall rest ms model evs ms' model',
  fd1chan model -> m_halted model = None -> m_vm_lazy model = [] ->
  buf_modeled rest ->
  to_wall_tail segs (Z_to_bv 64 1) ms rest (to_exit segs (Z_to_bv 64 0)) ->
  sstep segs (mkCfg ms model) evs (SNext (mkCfg ms' model')) ->
  dinv (mkCfg ms' model').
Proof using A segs cnt f out ec LH. ltac2:(PinC.pin_clear [@A; @segs; @cnt; @f; @out; @ec; @LH]).
  intros rest ms model evs ms' model' Hfd1 Hh Hlazy Hbm Ht Hss.
  assert (Hfdc : fdchan (Z_to_bv 64 1) (Z_to_bv 64 1) model)
    by (apply fd1chan_fdchan; exact Hfd1).
  revert Hbm.
  inversion Ht as [msD kD HkD | msM restM kM HnbM Hwl
                  | msS msS' restS kS HsvcS HstepS Ht']; subst; intro Hbm.
  - (* twt_done: on the exit line *)
    right. right. left.
    apply (on_path_step segs (Z_to_bv 64 0) (mkCfg ms model) evs); [|exact Hss].
    left. repeat split; assumption.
  - (* twt_more: at the write ecall *)
    destruct (sstep_to_wall_inv segs (Z_to_bv 64 1) (Z_to_bv 64 1) fd32_1
                ms rest _ model evs (SNext (mkCfg ms' model'))
                Hh Hlazy Hfdc Hbm Hwl Hss) as (n & Hn1 & Hn2 & _ & Hc2 & Ht2).
    inversion Hc2; subst.
    right. left. cbn. split; [exact Hfd1 | repeat split; try assumption].
    exists (skipn n rest).
    split; [apply buf_modeled_skipn; exact Hbm | exact Ht2].
  - (* twt_step *)
    destruct (sstep_instr_inv segs ms model msS' evs (SNext (mkCfg ms' model'))
                Hlazy HsvcS HstepS Hss) as [_ Hc2].
    inversion Hc2; subst.
    right. left. cbn. split; [exact Hfd1 | repeat split; try assumption].
    exists rest. split; [exact Hbm | exact Ht'].
Qed.
Lemma dinv_step : forall c evs c',
  dinv c -> sstep segs c evs (SNext c') -> dinv c'.
Proof using A segs cnt Hcnt f out ec LH H_LH. ltac2:(PinC.pin_clear [@A; @segs; @cnt; @Hcnt; @f; @out; @ec; @LH;
  @H_LH]).
  intros [ms model] evs [ms' model'] Hinv Hss.
  destruct Hinv as
    [[HM (a & Hrd)] | [[Hfd1 [Hh [Hlazy (rest & Hbm & Ht)]]] | [Hop | Hop]]];
    cbn [cfg_ms cfg_model] in *.
  - pose proof HM as (Hfd0 & Hfd1 & Hh & Hlazy).
    destruct Hrd as [a ms (buf & x8 & HRP) | a ms ms1 Hsvc Hstep Hrd'].
    + destruct HRP as (Hsvc & Hno & Hg0 & Hg1 & Hg2 & (w & Hw) & Haok & Hout & Hobm & Hbytes).
      destruct (sstep_read_inv_cnt ms model buf x8 w evs
                  (SNext (mkCfg ms' model'))
                  Hh Hlazy Hfd0 Hsvc Hno Hg0 Hg1 Hg2 Hw Haok Hss)
        as [(Hs & Hevs & Hc2) | (bs & Hlo & Hhi & Hpre & Hevs & Hc2)];
        inversion Hc2; subst.
      * right. left. cbn. split; [exact Hfd1 | repeat split; try assumption].
        exists (out a).
        split; [exact Hobm | exact (to_out_wall_tail _ _ Hout)].
      * pose proof (Hbytes bs Hlo Hhi) as Hcont.
        destruct (procs f a bs) as [a1|] eqn:Hp1.
        -- destruct Hcont as (msL & Hms & HLa1).
           left. cbn. split; [apply M_loop_take; exact HM|].
           exists a1. exact (msteps_to_rd a1 _ _ Hms (H_LH _ _ HLa1)).
        -- right. right. right. left. cbn. split; [exact Hh|].
           split; [exact Hlazy | exact Hcont].
    + destruct (sstep_instr_inv segs ms model ms1 evs
                  (SNext (mkCfg ms' model')) Hlazy Hsvc Hstep Hss) as [_ Hc2].
      inversion Hc2; subst.
      left. cbn. split; [exact HM |]. exists a. exact Hrd'.
  - exact (wall_out_dinv_step rest ms model evs ms' model' Hfd1 Hh Hlazy Hbm Ht Hss).
  - right. right. left. eapply on_path_step; eauto.
  - right. right. right. eapply on_path_step; eauto.
Qed.

Lemma dinv_no_error : forall c evs, dinv c -> ~ sstep segs c evs SError.
Proof using A segs cnt Hcnt f out ec LH. ltac2:(PinC.pin_clear [@A; @segs; @cnt; @Hcnt; @f; @out; @ec; @LH]).
  intros [ms model] evs Hinv Hss.
  destruct Hinv as
    [[HM (a & Hrd)] | [[Hfd1 [Hh [Hlazy (rest & Hbm & Ht)]]] | [Hop | Hop]]];
    cbn [cfg_ms cfg_model] in *.
  - pose proof HM as (Hfd0 & Hfd1 & Hh & Hlazy).
    destruct Hrd as [a ms (buf & x8 & HRP) | a ms ms1 Hsvc Hstep Hrd'].
    + destruct HRP as (Hsvc & Hno & Hg0 & Hg1 & Hg2 & (w & Hw) & Haok & Hout & Hobm & Hbytes).
      destruct (sstep_read_inv_cnt ms model buf x8 w evs SError
                  Hh Hlazy Hfd0 Hsvc Hno Hg0 Hg1 Hg2 Hw Haok Hss)
        as [(_ & _ & Hc2) | (bs & _ & _ & _ & _ & Hc2)]; discriminate.
    + destruct (sstep_instr_inv segs ms model ms1 evs SError
                  Hlazy Hsvc Hstep Hss) as [_ Hc2]. discriminate.
  - assert (Hfdc : fdchan (Z_to_bv 64 1) (Z_to_bv 64 1) model)
      by (apply fd1chan_fdchan; exact Hfd1).
    inversion Ht as [msD kD HkD | msM restM kM HnbM Hwl
                    | msS msS' restS kS HsvcS HstepS Ht']; subst.
    + eapply (on_path_no_error segs (Z_to_bv 64 0) (mkCfg ms model));
        [left; repeat split; assumption | exact Hss].
    + exact (to_wall_no_error_sstep segs (Z_to_bv 64 1) (Z_to_bv 64 1) fd32_1
               ms rest _ model evs Hh Hlazy Hfdc Hbm Hwl Hss).
    + destruct (sstep_instr_inv segs ms model msS' evs SError
                  Hlazy HsvcS HstepS Hss) as [_ Hc2]. discriminate.
  - eapply on_path_no_error; eauto.
  - eapply on_path_no_error; eauto.
Qed.

Lemma star_dinv : forall c tr c', dinv c -> star segs c tr c' -> dinv c'.
Proof using A segs cnt Hcnt f out ec LH H_LH. ltac2:(PinC.pin_clear [@A; @segs; @cnt; @Hcnt; @f; @out; @ec; @LH;
  @H_LH]). exact (star_inv segs dinv dinv_step). Qed.

Lemma to_rd_no_error : forall a ms model,
  M_loop model -> to_rd a ms -> ~ reaches_error segs (mkCfg ms model).
Proof using A segs cnt Hcnt f out ec LH H_LH. ltac2:(PinC.pin_clear [@A; @segs; @cnt; @Hcnt; @f; @out; @ec; @LH;
  @H_LH]).
  intros a ms model HM Hrd.
  apply (inv_no_reaches_error segs dinv dinv_step dinv_no_error).
  left; cbn; eauto.
Qed.

(* ------------------------------------------------------------------------- *)
(* Whole-run packaging from the initial state.                                *)
(* ------------------------------------------------------------------------- *)

(** The whole-run lemmas below are about a launch with a reader on the
    far end of fd 1: [StreamSim.M_loop] carries [CatSim.fd1chan], because
    a write whose reader has gone KILLS the process. *)
Lemma drain_obs_iff : forall pc ph sp brk0 mb rnd lim inp a0,
  to_rd a0 (init_machine_state segs pc ph sp mb rnd inp) ->
  in_channel_reader inp = true ->
  forall tr, obs_trace segs (init_config segs pc ph sp brk0 mb rnd lim inp) tr
             <-> drain_from cnt f out ec a0 (in_fs inp) (in_stdin inp) tr.
Proof using A segs cnt Hcnt f out ec Hec LH H_LH. ltac2:(PinC.pin_clear [@A; @segs; @cnt; @Hcnt; @f; @out; @ec; @Hec;
  @LH; @H_LH]).
  intros pc ph sp brk0 mb rnd lim inp a0 Hrd Hrdr tr.
  set (fs0 := in_fs inp) in *; set (stdin0 := in_stdin inp) in *.
  unfold init_config.
  set (ms0 := init_machine_state segs pc ph sp mb rnd inp) in *.
  pose proof (init_M_loop (segments_reserved segs) brk0 mb sp lim inp Hrdr) as HM0'.
  set (model0 := with_vdso (Vdso.vdso_run_init (ed_vdso rnd))
                   (init_model (segments_reserved segs) brk0 mb sp lim inp)) in *.
  assert (HM0 : StreamSim.M_loop model0) by exact HM0'.
  assert (Hst0 : m_stdin model0 = stdin0) by reflexivity.
  assert (Hfs0 : m_fs model0 = fs0) by reflexivity.
  split.
  - intros (tr' & c & Hstar & Hp).
    pose proof (star_drain_only _ _ _ Hstar a0 ms0 model0 eq_refl HM0 Hrd) as Hd.
    rewrite Hst0, Hfs0 in Hd.
    eapply drain_from_prefix; eauto.
  - intros [ (blocks & s' & a' & HC & Hp & Hpref)
           | (blocks & bsE & s' & a' & HC & Hp & Hn & Hpref) ].
    + destruct (drain_star_admits_ok _ blocks s' HC a0 a' ms0 model0
                  HM0 Hst0 Hrd Hp) as [c Hstar].
      rewrite Hfs0 in Hstar.
      eexists; exists c; split; [exact Hstar | exact Hpref].
    + destruct (chunks_split _ blocks [bsE] _ _ HC) as (s1 & HC1 & HC2).
      destruct (chunks_single_inv _ _ _ _ HC2) as (HloE & HhiE & HpreE & _).
      destruct (drain_star_admits_err _ blocks s1 HC1 a0 a' bsE ms0 model0
                  HM0 Hst0 Hrd Hp HloE HhiE HpreE Hn) as [c Hstar].
      rewrite Hfs0 in Hstar.
      eexists; exists c; split; [exact Hstar | exact Hpref].
Qed.

Lemma drain_no_error : forall pc ph sp brk0 mb rnd lim inp a0,
  to_rd a0 (init_machine_state segs pc ph sp mb rnd inp) ->
  in_channel_reader inp = true ->
  ~ reaches_error segs (init_config segs pc ph sp brk0 mb rnd lim inp).
Proof using A segs cnt Hcnt f out ec LH H_LH. ltac2:(PinC.pin_clear [@A; @segs; @cnt; @Hcnt; @f; @out; @ec; @LH;
  @H_LH]).
  intros pc ph sp brk0 mb rnd lim inp a0 Hrd Hrdr.
  apply (to_rd_no_error a0); [apply init_M_loop; exact Hrdr | exact Hrd].
Qed.

(* ------------------------------------------------------------------------- *)
(* The omni reading: as for [StreamSim], the loop invariant is a proof of    *)
(* [OmniRun.coexec … never_errors] by coinduction, and the trace             *)
(* characterisation is the prefix judgment.                                  *)
(* ------------------------------------------------------------------------- *)

Lemma to_rd_coexec : forall a ms model,
  M_loop model -> to_rd a ms -> OmniRun.coexec segs (mkCfg ms model) never_errors.
Proof using A segs cnt Hcnt f out ec LH H_LH. ltac2:(PinC.pin_clear [@A; @segs; @cnt; @Hcnt; @f; @out; @ec; @LH;
  @H_LH]).
  intros a ms model HM Hrd.
  apply (inv_coexec segs dinv dinv_step dinv_no_error).
  left; cbn. split; [exact HM | exists a; exact Hrd].
Qed.

(** Stated at the CONFIGURATION, for the reason
    [StreamSim.stream_omni_corun] gives: [omni_corun] reads
    [Run.run_segments] while this section has one segment list. *)
Lemma drain_omni_corun : forall pc ph sp brk0 mb rnd lim inp a0,
  to_rd a0 (init_machine_state segs pc ph sp mb rnd inp) ->
  in_channel_reader inp = true ->
  OmniRun.coexec segs (init_config segs pc ph sp brk0 mb rnd lim inp) never_errors.
Proof using A segs cnt Hcnt f out ec LH H_LH. ltac2:(PinC.pin_clear [@A; @segs; @cnt; @Hcnt; @f; @out; @ec; @LH;
  @H_LH]).
  intros pc ph sp brk0 mb rnd lim inp a0 Hrd Hrdr. unfold init_config.
  set (model0 := with_vdso (Vdso.vdso_run_init (ed_vdso rnd))
                   (init_model (segments_reserved segs) brk0 mb sp lim inp)) in *.
  assert (HM0 : StreamSim.M_loop model0)
    by exact (init_M_loop (segments_reserved segs) brk0 mb sp lim inp Hrdr).
  apply (to_rd_coexec a0); [exact HM0 | exact Hrd].
Qed.

Lemma drain_omni_cosafe : forall pc ph sp brk0 mb rnd lim inp a0,
  to_rd a0 (init_machine_state segs pc ph sp mb rnd inp) ->
  in_channel_reader inp = true ->
  OmniRun.cosafe segs (init_config segs pc ph sp brk0 mb rnd lim inp)
    (drain_from cnt f out ec a0 (in_fs inp) (in_stdin inp)).
Proof using A segs cnt Hcnt f out ec Hec LH H_LH. ltac2:(PinC.pin_clear [@A; @segs; @cnt; @Hcnt; @f; @out; @ec; @Hec;
  @LH; @H_LH]).
  intros pc ph sp brk0 mb rnd lim inp a0 Hrd Hrdr.
  apply cosafe_obs_iff.
  - (* prefix-closed, through the trace-set characterisation itself *)
    intros t t' Ht Hp.
    apply (drain_obs_iff pc ph sp brk0 mb rnd lim inp a0 Hrd Hrdr).
    eapply obs_trace_prefix_closed; [| exact Hp].
    apply (drain_obs_iff pc ph sp brk0 mb rnd lim inp a0 Hrd Hrdr). exact Ht.
  - intros tr Hobs. apply (drain_obs_iff pc ph sp brk0 mb rnd lim inp a0 Hrd Hrdr). exact Hobs.
Qed.

End Drain.

(* ========================================================================= *)
(* Pair equivalence: [drain_from cnt f out ec a0 fs0 stdin0] does not mention *)
(* the binary, so two binaries that both satisfy it are observably equivalent *)
(* — ON THE SAME INPUT STREAM, which is what the theorem shape quantifies     *)
(* over.  Both binaries must read at the SAME chunk count [cnt] (the trace    *)
(* set fixes the admissible chunkings).                                       *)
(* ========================================================================= *)

(** The omni equivalence of two drain loops on the same input stream, at
    the two role budgets, on a launch with a reader on stdout. *)
Lemma drain_omni_strong_equiv :
  forall (A : Type) (cnt : word) (f : A -> byte -> option A)
         (out : A -> list byte) (ec : word) (a0 : A)
         source_segs rLH rpc rph rsp rbrk rmb rrnd target_segs aLH apc aph asp abrk amb arnd inp,
  (bv_unsigned ec < 256)%Z ->
  (0 < bv_unsigned cnt <= rw_bytes_max)%Z ->
  (forall a ms, rLH a ms -> to_rd (run_segments source_segs inp rsp rmb) cnt f out ec rLH a ms) ->
  (forall a ms, aLH a ms -> to_rd (run_segments target_segs inp asp amb) cnt f out ec aLH a ms) ->
  to_rd (run_segments source_segs inp rsp rmb) cnt f out ec rLH a0
    (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp) ->
  to_rd (run_segments target_segs inp asp amb) cnt f out ec aLH a0
    (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp) ->
  in_channel_reader inp = true ->
  omni_strong_equiv (mkImage source_segs rpc rph) (mkImage target_segs apc aph)
                    (mkEntry rsp rbrk rmb rrnd) (mkEntry asp abrk amb arnd) inp.
Proof.
  intros A cnt f out ec a0 source_segs rLH rpc rph rsp rbrk rmb rrnd target_segs aLH apc aph asp abrk amb arnd
         inp Hec Hcnt HrLH HaLH Hr Ha Hrdr.
  split.
  { cbn [img_segments].
    eapply coexec_conseq;
      [exact (drain_omni_corun (run_segments source_segs inp rsp rmb) cnt Hcnt f out ec rLH HrLH
                rpc rph rsp rbrk rmb rrnd source_alloc_limit inp a0 Hr Hrdr) | apply never_errors_covered]. }
  right. split.
  - apply trace_equiv_iff_omni. intro tr. cbn.
    rewrite (drain_obs_iff (run_segments source_segs inp rsp rmb) cnt Hcnt f out ec Hec rLH HrLH
               rpc rph rsp rbrk rmb rrnd source_alloc_limit inp a0 Hr Hrdr tr).
    rewrite (drain_obs_iff (run_segments target_segs inp asp amb) cnt Hcnt f out ec Hec aLH HaLH
               apc aph asp abrk amb arnd target_alloc_limit inp a0 Ha Hrdr tr).
    reflexivity.
  - exact (drain_omni_corun (run_segments target_segs inp asp amb) cnt Hcnt f out ec aLH HaLH
             apc aph asp abrk amb arnd target_alloc_limit inp a0 Ha Hrdr).
Qed.

Lemma drain_strong_equiv :
  forall (A : Type) (cnt : word) (f : A -> byte -> option A)
         (out : A -> list byte) (ec : word) (a0 : A)
         source_segs rLH rpc rph rsp rbrk rmb rrnd rlim target_segs aLH apc aph asp abrk amb arnd alim inp,
  (bv_unsigned ec < 256)%Z ->
  (0 < bv_unsigned cnt <= rw_bytes_max)%Z ->
  (forall a ms, rLH a ms -> to_rd (run_segments source_segs inp rsp rmb) cnt f out ec rLH a ms) ->
  (forall a ms, aLH a ms -> to_rd (run_segments target_segs inp asp amb) cnt f out ec aLH a ms) ->
  to_rd (run_segments source_segs inp rsp rmb) cnt f out ec rLH a0
    (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp) ->
  to_rd (run_segments target_segs inp asp amb) cnt f out ec aLH a0
    (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp) ->
  in_channel_reader inp = true ->
  Equivalence.modeled (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
  /\ Equivalence.equiv (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
                       (run (mkImage target_segs apc aph) alim (mkEntry asp abrk amb arnd) inp).
Proof.
  intros A cnt f out ec a0 source_segs rLH rpc rph rsp rbrk rmb rrnd rlim target_segs aLH apc aph asp abrk amb arnd alim
         inp Hec Hcnt HrLH HaLH Hr Ha Hrdr.
  split.
  { apply no_error_run_modeled.
    apply (drain_no_error (run_segments source_segs inp rsp rmb) cnt Hcnt f out ec rLH HrLH
             rpc rph rsp rbrk rmb rrnd rlim inp a0 Hr Hrdr). }
  right. split.
  - intro tr. cbn.
    rewrite (drain_obs_iff (run_segments source_segs inp rsp rmb) cnt Hcnt f out ec Hec rLH HrLH
               rpc rph rsp rbrk rmb rrnd rlim inp a0 Hr Hrdr tr).
    rewrite (drain_obs_iff (run_segments target_segs inp asp amb) cnt Hcnt f out ec Hec aLH HaLH
               apc aph asp abrk amb arnd alim inp a0 Ha Hrdr tr).
    reflexivity.
  - cbn.
    apply (drain_no_error (run_segments target_segs inp asp amb) cnt Hcnt f out ec aLH HaLH
             apc aph asp abrk amb arnd alim inp a0 Ha Hrdr).
Qed.
End DrainSim.

Module StepTac.
(** * StepTac — shared step-chaining tactics

    Covers the full set of chain relations ([msteps]/[to_wexit]/[twm]/
    [tmw]/[StreamSim.to_wr]/[StreamSim.to_rd]/[to_exit]/
    [DrainSim.to_out]/[DrainSim.to_rd]).  Each tactic is a SUPERSET of
    the per-example variants: each only fires on a goal whose head
    matches one of its [lazymatch]/[first] arms, and each step is
    pinned down by the caller-supplied fetch/decode lemma ([F]/[D]),
    so extra arms that don't apply just fail over silently.

    Value-normalization note: the canonical computed-value form is
    [Z_to_bv 64 z] with [z] a plain-Z expression.  [sp_norm] therefore
    rewrites nested [v_addi] chains over an abstract in-window sp into
    that form; the [u_Z2bv] helper collapses [bv_unsigned (Z_to_bv 64 z)]
    for the in-range side conditions.

    Shared additions (so examples need no local copies):
    - safe vm layer: [check_closed_term] (is this term closed, as the
      vm sees it? it unfolds the context's definitions with
      [Common.PropExec]'s [expand_ctx_defs]) and [vm_eval] (the guarded
      [eval vm_compute] every value-position vm reduction here uses);
    - closing tactics: [bveq], [vm_refl_bv];
    - closed-redex literal normalizers: [wlit_closed] (argument form)
      and [wlits_closed] (sweep) — replace a CLOSED word redex with its
      vm-computed [Z_to_bv 64 z] literal (the fix for the
      [rewrite v_addi_0_*] fault-address trap);
    - shared lemmas: [byte_nz_u], [u_zext8], [zext8_byte],
      [byte_neq_lit_u], [c_eq_zext_lit_false], [u_ntw], [word_add_nat],
      [word_add_nat_0], [word_add_nat_1], [word_add_nat_m1],
      [v_add_comm], [v_add_wrap], [v_sub_0_neg], [u_neg_small],
      [v_addi_neg_S], [bsb_bound], [range_avoids_two].
      (The [x + nat_to_word 0 = x] bridge is named [word_add_nat_0]
      here, NOT [word_add_0_r] — AllocSim exports a different
      [word_add_0_r], stated at [Z_to_bv 64 0].)
    [step_simpl] additionally rewrites [?skipn_O]; [norm_pc] no-ops
    when the machine-state position contains an evar (the
    norm_pc-before-eexists trap) — evar-free invocations are
    unaffected.

    Every vm reduction of a caller-supplied term in this module is
    guarded: value-position reductions go through
    [vm_eval], goal-position closers ([bveq]) through
    [check_closed_term] — because on an OPEN bv
    term [vm_compute] does not fail, it allocates until the machine
    dies, and [timeout] does not reliably stop it.  See
    [check_closed_term]'s docstring.

    Instruction coverage: [stepi]/[stepi_search]
    dispatch every OpImm / ShiftImm / Op / OpImm32 / ShiftImm32 /
    Op32 / Mul / Mul32 shape with a step lemma ([divu]/[remu] leave
    their divisor-nonzero premise as an extra goal when
    [assumption]/[lia] cannot close it); [stepiv] dispatches the
    [SeqExec.step_*_at] family the same way; [stepj] also handles a
    LINKING [jal]; [stepjr] handles [jalr] (ret and register calls).  Smoke
    tests at the end of linux-process-semantics' theories/Common/StepTac.v
    (not of this module) pin one concrete encoding per dispatch arm. *)

Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import AsanTraceLemmas_Writes.ExitSim. Import
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. Import AsanTraceLemmas_Writes.CatSim. Import
    WalkBasicsAndTraceLemmas_SeqExec.SeqExec
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StreamExec
  TraceLemmas_MmapAndAllocSim.MmapSim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.WallSim
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StreamSim
  WalkBasicsAndTraceLemmas_StepTac.DrainSim.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.

Import ListNotations.
Open Scope bv_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_noncert).
Section WithFP1.
Context {fx : FPState}.

(* ######################################################################### *)
(* Chain-relation entry ([chain_step]) and pc literal normalization          *)
(* ######################################################################### *)

(** One step into whichever chain relation the current goal targets.
    Superset of every per-example [chain_step]/[step_intro]: [msteps]
    (plain instruction stream), [to_wexit] (write-then-exit, CatSim),
    [twm]/[tmw] (single mmap, MmapSim), [StreamSim.to_wr]/[StreamSim.to_rd]
    (unbounded stream loop), [DrainSim.to_out]/[DrainSim.to_rd] (drain-loop),
    [to_exit] (exit-only, ExitSim). *)
End WithFP1.
Ltac chain_step :=
  first [ eapply mst_step
        | eapply tw_step
        | eapply twm_step
        | eapply TraceLemmas_MmapAndAllocSim.MmapSim.twmt_step
        | eapply tmw_step
        | eapply StreamSim.twr_step
        | eapply StreamSim.trd_step
        | eapply WallSim.twt_step
        | eapply WallSim.twe_step
        | eapply WalkBasicsAndTraceLemmas_StepTac.DrainSim.tout_step
        | eapply WalkBasicsAndTraceLemmas_StepTac.DrainSim.trd_step
        | eapply te_step ].

Section WithFP2.
Context {fx : FPState}.

(** Backward-compatible alias: several examples name this entry point
    [step_intro] instead of [chain_step]. *)
End WithFP2.
Ltac step_intro := chain_step.

Section WithFP3.
Context {fx : FPState}.

(* ######################################################################### *)
(* Safe vm_compute                                                          *)
(* ######################################################################### *)

(** Expand every let-bound context definition ([set]-introduced)
    mentioned in [p] to its body, recursively.  Closedness must be
    judged on the term the vm would actually reduce, and [vm_compute]
    unfolds context definitions — so a [set]-bound variable is as
    closed as its body. *)
End WithFP3.

Section WithFP4.
Context {fx : FPState}.

(** Succeeds iff [p] is CLOSED as far as the vm is concerned: after
    expanding [set]-bound definitions it mentions no context variable
    and no evar.  This is the guard that makes [vm_compute] safe:
    pointed at an OPEN bv term, [vm_compute] does not get stuck and
    fail, it allocates until the machine dies — and [timeout] does NOT
    reliably stop it (the vm runs as C code that OCaml's signal
    delivery often fails to preempt; measured both ways on the same
    box, same term).  So the term must be proved closed BEFORE the vm
    ever sees it.

    It does not use the stdpp-style [exfalso; clear; pose p] probe,
    which (a) rebuilds the proof state on every call, and (b) fails on
    CLOSED terms whenever an evar in the goal depends on the context
    ([clear] refuses) — the normal state of a chain proof
    mid-[eexists], so that probe cannot guard the per-step paths.
    This implementation only pattern-matches the
    context, so it has neither failure mode. *)
End WithFP4.
Ltac check_closed_term p :=
  let p' := expand_ctx_defs p in
  tryif has_evar p' then
    fail 0 "check_closed_term:" p "contains an evar"
  else tryif match goal with
             | H : _ |- _ => lazymatch p' with context [H] => idtac end
             end
  then fail 0 "check_closed_term:" p "mentions a context variable"
  else idtac.

Section WithFP5.
Context {fx : FPState}.

(** The safe [eval vm_compute in t]: identical result, but [t] is
    checked closed first, so the vm can neither diverge on a symbolic
    bv term nor meet an evar.  Usable in value position wherever
    [eval vm_compute in] is; on an open term it fails fast instead,
    which a caller's [try]/[match]-backtracking absorbs.  Every
    value-position vm reduction of a caller-supplied term in this module
    goes through this — keep it that way. *)
End WithFP5.
Ltac vm_eval t :=
  let _ := match goal with _ => check_closed_term t end in
  eval vm_compute in t.

Section WithFP6.
Context {fx : FPState}.

(** Build the numeral-notation literal ([@BV 64 z I]-shaped) equal to a
    CLOSED word term [p] (fails fast when [p] is open).  Note the two
    normal forms of a computed word are NOT interconvertible:
    [Z_to_bv 64 z] carries the opaque [Z_to_bv_obligation_1] wf proof
    while a numeral literal carries the (vm-cast) [I] — so a chained
    machine state can only match a fetch lemma's literal pc up to a
    PROPOSITIONAL rewrite, never [change]. *)
End WithFP6.
Ltac word_lit p :=
  let u := vm_eval (bv_unsigned p) in
  constr:(@BV 64 u ltac:(vm_compute; exact I)).

Section WithFP7.
Context {fx : FPState}.

(** Body shared by [wlit]/[wlits]: replace redex [p] with its literal
    form.  [word_lit] fails fast on an open [p], so the [by] script
    only ever sees a closed equation. *)
End WithFP7.
Ltac wlit_replace p :=
  let l := word_lit p in
  replace p with l by (apply bv_eq; vm_compute; reflexivity).

Section WithFP8.
Context {fx : FPState}.

(** Rewrite a closed word subterm of the goal to its literal form
    (no-op when it already is one, or when [p] is open). *)
End WithFP8.
Ltac wlit p :=
  try (lazymatch p with
       | @BV _ _ _ => idtac
       | _ => wlit_replace p
       end).

Section WithFP9.
Context {fx : FPState}.

(** Normalize every closed computed-value redex in the goal to its
    literal form.  Open, sp-symbolic redexes fail [word_lit]'s
    closedness guard and are skipped — they are [sp_norm]'s job. *)
End WithFP9.
Ltac wlits :=
  repeat match goal with
  | |- context [v_addi ?a ?b] => wlit_replace (v_addi a b)
  | |- context [btgt ?a ?b] => wlit_replace (btgt a b)
  | |- context [jalr_tgt ?a ?b] => wlit_replace (jalr_tgt a b)
  | |- context [v_auipc ?a ?b] => wlit_replace (v_auipc a b)
  end.

Section WithFP10.
Context {fx : FPState}.

(** Normalize the next-pc at the head of whichever chain relation the
    goal exposes to its literal form (so the next step's fetch-lemma
    literal matches by conversion).  Superset of every per-example
    [norm_pc]: tries every goal-head/arity combination across the
    examples (the two [to_rd] arities are
    [StreamSim.to_rd segs LH cnt ms] vs
    [DrainSim.to_rd segs cnt f out ec LH a ms] — same name, different
    section variables, hence qualified here to disambiguate). *)
(** Evar guard for [norm_pc]: when the machine-state position of the
    chain goal contains an evar (e.g. [norm_pc] called before the
    [eexists]/instantiation that pins the state), touching it with
    [replace] lets later unification blow up — so [norm_pc] must no-op
    instead. *)
End WithFP10.
Ltac norm_pc_state st :=
  tryif has_evar st then idtac
  else lazymatch st with
       | mkst _ ?p _ _ => wlit p
       | _ => idtac
       end.
Ltac norm_pc :=
  try lazymatch goal with
  | |- msteps _ ?st _ => norm_pc_state st
  | |- to_wexit _ ?st _ _ => norm_pc_state st
  | |- twm _ ?st _ _ _ => norm_pc_state st
  | |- TraceLemmas_MmapAndAllocSim.MmapSim.twm_pend _ ?st _ _ _ _ => norm_pc_state st
  | |- TraceLemmas_MmapAndAllocSim.MmapSim.twm_tail _ ?st _ _ _ _ => norm_pc_state st
  | |- tmw _ ?st _ _ _ _ _ => norm_pc_state st
  | |- StreamSim.to_wr _ _ _ ?st => norm_pc_state st
  | |- StreamSim.to_rd _ _ _ ?st => norm_pc_state st
  | |- WallSim.to_wall _ _ ?st _ _ => norm_pc_state st
  | |- WallSim.to_wall_tail _ _ ?st _ _ => norm_pc_state st
  | |- WallSim.to_wallexit _ _ _ _ ?st => norm_pc_state st
  | |- to_exit _ _ ?st => norm_pc_state st
  | |- WalkBasicsAndTraceLemmas_StepTac.DrainSim.to_out _ _ ?st => norm_pc_state st
  | |- WalkBasicsAndTraceLemmas_StepTac.DrainSim.to_rd _ _ _ _ _ _ _ ?st => norm_pc_state st
  end.

Section WithFP12.
Context {fx : FPState}.

(* ######################################################################### *)
(* Single-instruction steps                                                  *)
(* ######################################################################### *)

(** Post-step simplification of decode-literal register guards
    ([if bv_eqb rd 0 ...] with rd a numeral) before pc normalization. *)
(** [cbn] cannot reduce these guards — [bv_unsigned] is a simpl-never
    projection over a vm-cast literal — so the boolean is vm-computed
    and the [if] collapsed by [change] (plain conversion). *)
End WithFP12.
Ltac reduce_bv_eqb_ifs :=
  repeat match goal with
  | |- context [if bv_eqb ?a ?b then ?x else ?y] =>
      lazymatch a with
      | @BV _ _ _ =>
          lazymatch b with
          | @BV _ _ _ =>
              let v := eval vm_compute in (bv_eqb a b) in
              lazymatch v with
              | true => change (if bv_eqb a b then x else y) with x
              | false => change (if bv_eqb a b then x else y) with y
              end
          end
      end
  end.

Section WithFP13.
Context {fx : FPState}.

(** [rewrite ?skipn_O]: several loop proofs hit a leftover [skipn 0]
    redex after a chunk step; the [?] form only fires when the redex
    exists, so it does not change other invocations. *)
End WithFP13.
Ltac step_simpl := reduce_bv_eqb_ifs; rewrite ?skipn_O; norm_pc.

Section WithFP14.
Context {fx : FPState}.

(** The instruction alternation of [stepi], tried in order.  Kept as a
    separate tactic so [stepi] can use it as the fallback behind the
    decode-shape dispatch below. *)
End WithFP14.
Ltac stepi_search F D :=
  first
    [ exact (step_addi _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_add _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_sub _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_slli _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_auipc _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_lui _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_addiw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_andi _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_sltiu _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_xori _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (Common.PropExec.step_srli _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_mul _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_ori _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_subw _ _ _ _ _ _ _ _ _ F eq_refl D)
    (* slti/srai, the register-register
       ALU ops, the remaining 32-bit ops, and the (premise-free)
       M-extension ops.  divu/remu carry a divisor-nonzero premise, so
       they live in [stepi]'s dispatch only. *)
    | exact (step_slti _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_srai _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_and _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_or _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_xor _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_sll _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_srl _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_sra _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_slt _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_sltu _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_addw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_sllw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_srlw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_sraw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_slliw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_srliw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_sraiw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_mulh _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_mulhsu _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_mulhu _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_div _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_rem _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_mulw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_divw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_divuw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_remw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | exact (step_remuw _ _ _ _ _ _ _ _ _ F eq_refl D) ].

Section WithFP15.
Context {fx : FPState}.

(** One non-branching ALU step inside a chain. Superset of every
    per-example instruction alternation.

    PERFORMANCE: the alternation is DISPATCHED on the decode lemma's
    shape rather than searched.  Every [exact] attempt elaborates its
    whole conclusion — which mentions the full machine state and memory
    image — before it can fail on the [decode_any] premise, so a wrong
    alternative is nearly as expensive as the right one.  Picking the
    single applicable lemma from [type of D] turns up to 14 attempts
    into one (an [Auipc] step, 5th in a searched list, costs ~4 s).
    Shapes not listed here fall through to [stepi_search], so the
    tactic remains a superset of the alternation. *)
(** Coverage note: the dispatch covers every OpImm /
    ShiftImm / Op / OpImm32 / ShiftImm32 / Op32 / Mul / Mul32 shape
    with a step lemma.  The [divu]/[remu] arms are the one exception
    to "closes the step goal": RISC-V defines division by zero, but
    their value shapes ([v_divu]/[v_remu]) do not, so those lemmas
    carry a divisor-nonzero premise.  The arm tries [assumption]/[lia]
    on it and otherwise LEAVES it as an extra goal (ordered before the
    continuation of the chain). *)
End WithFP15.
Ltac stepi F D :=
  chain_step;
  [ reflexivity
  | lazymatch type of D with
    | decode_any _ = Some (OpImm ALU_ADD _ _ _, _) =>
        exact (step_addi _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (OpImm ALU_AND _ _ _, _) =>
        exact (step_andi _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (OpImm ALU_OR _ _ _, _) =>
        exact (step_ori _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (OpImm ALU_XOR _ _ _, _) =>
        exact (step_xori _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (OpImm ALU_SLT _ _ _, _) =>
        exact (step_slti _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (OpImm ALU_SLTU _ _ _, _) =>
        exact (step_sltiu _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Op ALU_ADD _ _ _, _) =>
        exact (step_add _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Op ALU_SUB _ _ _, _) =>
        exact (step_sub _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Op ALU_AND _ _ _, _) =>
        exact (step_and _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Op ALU_OR _ _ _, _) =>
        exact (step_or _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Op ALU_XOR _ _ _, _) =>
        exact (step_xor _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Op ALU_SLL _ _ _, _) =>
        exact (step_sll _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Op ALU_SRL _ _ _, _) =>
        exact (step_srl _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Op ALU_SRA _ _ _, _) =>
        exact (step_sra _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Op ALU_SLT _ _ _, _) =>
        exact (step_slt _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Op ALU_SLTU _ _ _, _) =>
        exact (step_sltu _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Op32 ALU_ADD _ _ _, _) =>
        exact (step_addw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Op32 ALU_SUB _ _ _, _) =>
        exact (step_subw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Op32 ALU_SLL _ _ _, _) =>
        exact (step_sllw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Op32 ALU_SRL _ _ _, _) =>
        exact (step_srlw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Op32 ALU_SRA _ _ _, _) =>
        exact (step_sraw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (OpImm32 _ _ _, _) =>
        exact (step_addiw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (ShiftImm ALU_SLL _ _ _, _) =>
        exact (step_slli _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (ShiftImm ALU_SRL _ _ _, _) =>
        exact (Common.PropExec.step_srli _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (ShiftImm ALU_SRA _ _ _, _) =>
        exact (step_srai _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (ShiftImm32 ALU_SLL _ _ _, _) =>
        exact (step_slliw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (ShiftImm32 ALU_SRL _ _ _, _) =>
        exact (step_srliw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (ShiftImm32 ALU_SRA _ _ _, _) =>
        exact (step_sraiw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Auipc _ _, _) =>
        exact (step_auipc _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Lui _ _, _) =>
        exact (step_lui _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Mul M_MUL _ _ _, _) =>
        exact (step_mul _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Mul M_MULH _ _ _, _) =>
        exact (step_mulh _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Mul M_MULHSU _ _ _, _) =>
        exact (step_mulhsu _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Mul M_MULHU _ _ _, _) =>
        exact (step_mulhu _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Mul M_DIV _ _ _, _) =>
        exact (step_div _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Mul M_REM _ _ _, _) =>
        exact (step_rem _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Mul M_DIVU _ _ _, _) =>
        eapply step_divu;
        [ exact F | reflexivity | exact D | try first [ assumption | lia ] ]
    | decode_any _ = Some (Mul M_REMU _ _ _, _) =>
        eapply step_remu;
        [ exact F | reflexivity | exact D | try first [ assumption | lia ] ]
    | decode_any _ = Some (Mul32 M_MUL _ _ _, _) =>
        exact (step_mulw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Mul32 M_DIV _ _ _, _) =>
        exact (step_divw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Mul32 M_DIVU _ _ _, _) =>
        exact (step_divuw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Mul32 M_REM _ _ _, _) =>
        exact (step_remw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | decode_any _ = Some (Mul32 M_REMU _ _ _, _) =>
        exact (step_remuw _ _ _ _ _ _ _ _ _ F eq_refl D)
    | _ => stepi_search F D
    end
  | step_simpl ].

Section WithFP16.
Context {fx : FPState}.

(** One ALU step with the written value pre-normalized, proof
    obligation left to the caller-supplied [tac].  (The value parameter
    is named [vv] to avoid capturing the lemmas' [v] binder.)
    DISPATCHED (like [stepi]) across the whole [SeqExec.step_*_at]
    family, which all share the same premise shape.  The fallback uses
    [step_addi_at] for shapes without an [_at] lemma. *)
End WithFP16.
Ltac stepiv F D vv tac :=
  chain_step;
  [ reflexivity
  | lazymatch type of D with
    | decode_any _ = Some (OpImm ALU_ADD _ _ _, _) =>
        eapply step_addi_at with (v := vv)
    | decode_any _ = Some (OpImm ALU_AND _ _ _, _) =>
        eapply step_andi_at with (v := vv)
    | decode_any _ = Some (OpImm ALU_OR _ _ _, _) =>
        eapply step_ori_at with (v := vv)
    | decode_any _ = Some (OpImm ALU_XOR _ _ _, _) =>
        eapply step_xori_at with (v := vv)
    | decode_any _ = Some (OpImm ALU_SLTU _ _ _, _) =>
        eapply step_sltiu_at with (v := vv)
    | decode_any _ = Some (ShiftImm ALU_SLL _ _ _, _) =>
        eapply step_slli_at with (v := vv)
    | decode_any _ = Some (ShiftImm ALU_SRL _ _ _, _) =>
        eapply step_srli_at with (v := vv)
    | decode_any _ = Some (ShiftImm ALU_SRA _ _ _, _) =>
        eapply step_srai_at with (v := vv)
    | decode_any _ = Some (Op ALU_ADD _ _ _, _) =>
        eapply step_add_at with (v := vv)
    | decode_any _ = Some (Op ALU_SUB _ _ _, _) =>
        eapply step_sub_at with (v := vv)
    | decode_any _ = Some (OpImm32 _ _ _, _) =>
        eapply step_addiw_at with (v := vv)
    | decode_any _ = Some (Mul M_MUL _ _ _, _) =>
        eapply step_mul_at with (v := vv)
    | decode_any _ = Some (Lui _ _, _) =>
        eapply step_lui_at with (v := vv)
    | decode_any _ = Some (Auipc _ _, _) =>
        eapply step_auipc_at with (v := vv)
    | _ => eapply step_addi_at with (v := vv)
    end;
    [ exact F | reflexivity | exact D | reflexivity | tac ]
  | step_simpl ].

Section WithFP17.
Context {fx : FPState}.

(** [addiw] step with the written value pre-normalized ([step_addiw_at]). *)
End WithFP17.

Section WithFP18.
Context {fx : FPState}.

(** Unconditional jump ([jal]).  The [x0] (no-link) form uses
    [step_jal_x0]; a LINKING [jal] (rd <> x0, the call idiom)
    falls through to [SeqExec.step_jal_link], whose
    [if bv_eqb rd 0] writeback guard [step_simpl] collapses. *)
End WithFP18.
Ltac stepj F D :=
  chain_step;
  [ reflexivity
  | first [ exact (step_jal_x0 _ _ _ _ _ _ _ F eq_refl D)
          | exact (step_jal_link _ _ _ _ _ _ _ _ F eq_refl D) ]
  | step_simpl ].

Section WithFP19.
Context {fx : FPState}.

(** Indirect jump ([jalr]), target named by the caller (it is a
    register value, so unlike a [jal] target it is not computable from
    the decode lemma alone): [tac] proves [getr regs rs1 = tgt].
    Dispatches between the [x0] (ret / tail-jump) and linking (call
    through a function pointer) forms.  NOTE: [norm_pc] vm-computes the
    next pc, so [tgt] must be a CLOSED word — resolve the register to a
    literal first (the same discipline as every fetch pc). *)
End WithFP19.
Ltac stepjr F D tv tac :=
  chain_step;
  [ reflexivity
  | first [ eapply step_jalr_x0 with (tgt := tv);
            [ exact F | reflexivity | exact D | tac ]
          | eapply step_jalr_link with (tgt := tv);
            [ exact F | reflexivity | exact D | reflexivity | tac ] ]
  | step_simpl ].

Section WithFP20.
Context {fx : FPState}.

(* ######################################################################### *)
(* sp-arithmetic normalization                                               *)
(* ######################################################################### *)

(** [bv_unsigned (Z_to_bv 64 z)] collapses to [z] when in range —
    the glue that lets nested [v_addi] rewrites feed their own side
    conditions to [lia]. *)
Lemma u_Z2bv : forall z, (0 <= z)%Z -> (z < 2^64)%Z ->
  bv_unsigned (Z_to_bv 64 z) = z.
Proof using . ltac2:(PinC.pin_clear []).
  intros z Hlo Hhi. rewrite Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. apply Z.mod_small. split; [exact Hlo|].
  exact Hhi.
Qed.

(** Literal-immediate corollaries of [SeqExec.v_addi_m], one per small
    negative-immediate constant used across the examples ([rewrite]
    needs the LHS stated with a literal [-k]).  Conclusions are in the
    [Z_to_bv 64 (...)] canonical form. *)
Lemma v_addi_m1 : forall x, (1 <= bv_unsigned x)%Z ->
  v_addi x (-1) = Z_to_bv 64 (bv_unsigned x - 1).
Proof using . ltac2:(PinC.pin_clear []). intros x H1. apply (v_addi_m x 1); lia. Qed.

Lemma v_addi_m16 : forall x, (16 <= bv_unsigned x)%Z ->
  v_addi x (-16) = Z_to_bv 64 (bv_unsigned x - 16).
Proof using . ltac2:(PinC.pin_clear []). intros x H16. apply (v_addi_m x 16); lia. Qed.

Lemma v_addi_m32 : forall x, (32 <= bv_unsigned x)%Z ->
  v_addi x (-32) = Z_to_bv 64 (bv_unsigned x - 32).
Proof using . ltac2:(PinC.pin_clear []). intros x H32. apply (v_addi_m x 32); lia. Qed.

Lemma v_addi_m48 : forall x, (48 <= bv_unsigned x)%Z ->
  v_addi x (-48) = Z_to_bv 64 (bv_unsigned x - 48).
Proof using . ltac2:(PinC.pin_clear []). intros x H48. apply (v_addi_m x 48); lia. Qed.

Lemma v_addi_m64 : forall x, (64 <= bv_unsigned x)%Z ->
  v_addi x (-64) = Z_to_bv 64 (bv_unsigned x - 64).
Proof using . ltac2:(PinC.pin_clear []). intros x H64. apply (v_addi_m x 64); lia. Qed.

Lemma v_addi_m80 : forall x, (80 <= bv_unsigned x)%Z ->
  v_addi x (-80) = Z_to_bv 64 (bv_unsigned x - 80).
Proof using . ltac2:(PinC.pin_clear []). intros x H80. apply (v_addi_m x 80); lia. Qed.

(** Non-negative immediate, term-level form of [PropExec.v_addi_nneg]. *)
Lemma v_addi_nneg_t : forall x imm, (0 <= imm)%Z ->
  (bv_unsigned x + imm < 2^64)%Z ->
  v_addi x imm = Z_to_bv 64 (bv_unsigned x + imm).
Proof using . ltac2:(PinC.pin_clear []). intros x imm _ _. reflexivity. Qed.

(** Collapse the [bv_unsigned (Z_to_bv 64 _)] projections a rewrite
    chain leaves behind (side conditions from window bounds via lia). *)
End WithFP20.
Ltac u_norm := repeat rewrite u_Z2bv by lia.

Section WithFP21.
Context {fx : FPState}.

(** Reduce [bv_signed]/[bv_unsigned] of encoded-immediate LITERALS to Z
    numerals (by conversion), so the [v_addi_m*] rewrites below see the
    literal [-k] and [lia] sees numerals. *)
End WithFP21.
Ltac imm_norm :=
  repeat match goal with
  | |- context [bv_signed ?b] =>
      lazymatch b with
      | @BV _ _ _ =>
          let v := eval vm_compute in (bv_signed b) in
          change (bv_signed b) with v
      end
  | |- context [bv_unsigned ?b] =>
      lazymatch b with
      | @BV _ _ _ =>
          let v := eval vm_compute in (bv_unsigned b) in
          change (bv_unsigned b) with v
      end
  end.

Section WithFP22.
Context {fx : FPState}.

(** Normalize nested [v_addi] expressions over an abstract in-window sp,
    innermost occurrence first (the window bounds must be in context for
    the [lia] side conditions). *)
End WithFP22.
Ltac sp_norm :=
  imm_norm;
  repeat (match goal with
  | |- context [v_addi ?x ?i] =>
      lazymatch x with
      | context [v_addi _ _] => fail
      | _ => first [ rewrite (v_addi_m80 x) by (u_norm; lia)
                   | rewrite (v_addi_m64 x) by (u_norm; lia)
                   | rewrite (v_addi_m48 x) by (u_norm; lia)
                   | rewrite (v_addi_m32 x) by (u_norm; lia)
                   | rewrite (v_addi_m16 x) by (u_norm; lia)
                   | rewrite (v_addi_m1 x) by (u_norm; lia)
                   | rewrite (v_addi_nneg_t x i) by (u_norm; lia) ]
      end
  end; u_norm; cbn [Z.to_N]).

Section WithFP23.
Context {fx : FPState}.

(** Same as [stepiv], but with the value-obligation proof script baked in. *)
End WithFP23.

Section WithFP24.
Context {fx : FPState}.

(* ######################################################################### *)
(* Consolidated closing tactics                                             *)
(* ######################################################################### *)

(** Close a word/byte equation by unsigned comparison (the
    `replace ... by bveq` closer used across the examples).

    Triage by [check_closed_term], because [vm_compute] on an OPEN bv
    term — the usual cause being a register projection that was never
    resolved, so a value still reads [getr (regupd ... regs ...) r]
    with [regs] abstract — does not get stuck and fail, it allocates
    until the machine dies.  There is no Rocq-level error to read
    afterwards ("Fatal error: allocation failure during minor GC", if
    anything), and because the tactic is usually buried in a
    [replace ... by bveq] the call site is invisible in the crash; one
    such call can make an entire example file uncompilable and take
    the machine down with it.  (The guard is usable on this per-step
    path because it does not use a [clear]-based implementation, which
    fails on closed terms in evar-laden contexts; see its docstring.)

    - CLOSED goal: [vm_compute; reflexivity], with no time limit.  (The
      30 s of the failure message are from linux-process-semantics' own
      [bveq], which runs it under [timeout 30] as a backstop for the
      runaway-large case.)  Note [timeout] alone is NOT a
      sufficient guard — OCaml's signal delivery often fails to preempt
      the running vm, so an unguarded open goal can sail straight past
      it.
    - evar: fail outright (the norm_pc-before-eexists trap; both the vm
      and unification-based closers misbehave on it).
    - open, evar-free: close by kernel conversion only, never the vm —
      see the inline comment. *)
End WithFP24.
Ltac bveq :=
  apply bv_eq;
  lazymatch goal with
  | |- ?g =>
      tryif check_closed_term g then
        first
          [ (vm_compute; reflexivity)
          | fail 1 "bveq: vm_compute did not close this closed goal in "
                   "30s — it is runaway-large; reduce it first." ]
      else tryif has_evar g then
        fail 1 "bveq: the goal contains an evar — vm_compute must not "
               "see it; instantiate the machine state (eexists / "
               "chain_step) before normalizing."
      else
        (* Open but evar-free.  The vm must not run — on an open bv
           term it allocates until the machine dies.  Kernel conversion
           decides the SAME relation ([vm_compute] is only a strategy)
           but gets STUCK on a variable instead of allocating, so plain
           [reflexivity] is the safe closer for the stuck-but-
           convertible class this position sees (e.g. an
           [alloc_fd (m_fds (init_model ... inp))] projection whose
           value never forces the abstract [inp]). *)
        first
          [ reflexivity
          | fail 1 "bveq: the goal is OPEN (it mentions a context "
                   "variable) and kernel conversion did not close it — "
                   "resolve the register and memory projections first "
                   "(getr_resolve, regupd_resolve) and try again." ]
  end.

Section WithFP25.
Context {fx : FPState}.

(* The smoke tests of [bveq] are in linux-process-semantics'
   theories/Common/StepTac.v, not here: a closed equation still closes, and
   an unresolved projection fails — via the closedness guard, before the vm
   ever runs — rather than being accepted. *)

(* Smoke tests for the closedness guard itself (there too, not here): closed
   terms pass — including [set]-bound variables with closed bodies,
   which the vm unfolds, and closed terms probed while the goal holds
   an evar (the shape a [clear]-based guard fails on) —
   while context variables, open [set] bodies, and evars all fail
   fast.  No test exercises an actual open vm run: that is the
   machine-killing divergence the guard exists to prevent. *)

(* The literal normalizers skip open redexes instead of feeding them
   to the vm: [wlit] no-ops on one, and [wlits] still rewrites the
   closed redex sitting next to it. *)

(** The [stepw] address/value discharge scripts — the examples'
    standard store-obligation pattern (resolve the register
    projections, [sp_norm], then [reflexivity]/[f_equal; lia]/[bveq];
    the [bveq] fallback is closedness-guarded, so an OPEN obligation
    fails fast instead of reaching the vm). *)
End WithFP25.
Ltac stepw_addr :=
  getr_resolve; regupd_resolve; sp_norm;
  first [ reflexivity | f_equal; lia | bveq ].
Ltac stepw_val :=
  getr_resolve; regupd_resolve; cbv beta; reduce_bv_eqb_ifs;
  first [ reflexivity | sp_norm; first [ reflexivity | f_equal; lia ] | bveq ].

(** [stepw_addr] for the put-style retry loops, whose spill addresses
    reach the obligation as [v_addi] of a register the chain has already
    pinned by an equation in the context: rewrite by those equations and
    fold the immediate away before running the [stepw_addr] script.
    Every name here is generic, so this belongs beside its weaker
    sibling rather than copied into each proof that needs it. *)
Ltac stepw_addr_hyps :=
  getr_resolve; regupd_resolve;
  repeat match goal with
  | H : Sem.reg_get ?R ?r = _ |- context [Sem.reg_get ?R ?r] => rewrite H
  end;
  imm_norm; rewrite ?v_addi_0;
  sp_norm;
  first [ reflexivity | f_equal; lia | bveq ].

Section WithFP27.
Context {fx : FPState}.

(** One machine STORE inside a chain, dispatched on the decoded width
    ([sd]/[sw]/[sh]/[sb] -> [step_sd_at]/[step_sw_at]/[step_sh_at]/
    [MmapSim.step_sb_at]) — the store analogue of [stepiv].  [aa]/[vv]
    are the pre-normalized store address and value ([sb] additionally
    pre-normalizes the stored byte to [Z_to_bv 8 (bv_unsigned vv)]);
    the address and value obligations get [stepw_addr]/[stepw_val]
    baked in; the [store_ok] obligation goes to the caller-supplied
    [oktac] ([StoreOk.solve_store_ok] cannot be named here — StoreOk
    imports this module). *)
End WithFP27.

(** The put-style retry loops' spill and reload: one [sd]/[ld] at an
    address the caller pre-normalizes, discharged through
    [stepw_addr_hyps].  [stepsd]'s [store_ok] obligation goes to the
    caller-supplied [oktac] for the same reason [stepw]'s does — StoreOk
    imports this module, so its solver cannot be named here — while
    [stepld] needs no such argument, taking only the caller's [readtac]
    for the [rdn] side condition. *)
Ltac stepsd F D aexp vexp vtac oktac :=
  step_intro;
  [ reflexivity
  | eapply step_sd_at with (a := aexp) (v := vexp);
    [ exact F | reflexivity | exact D | stepw_addr_hyps | vtac | oktac ]
  | step_simpl ].

Ltac stepld F D aexp vexp readtac :=
  step_intro;
  [ reflexivity
  | eapply step_ld with (bs := word_to_le_bytes 8 vexp) (v := vexp);
    [ exact F | reflexivity | exact D
    | match goal with |- rdn _ _ ?ad _ = _ =>
        replace ad with aexp by stepw_addr_hyps
      end; readtac
    | exact (bytes_le_to_Z_8 _) ]
  | step_simpl ].

Section WithFP28.
Context {fx : FPState}.

(** Prove the current (decidable) goal by a VM-checked cast of
    [eq_refl] via [bool_decide] — cheaper than [vm_compute;
    reflexivity], which normalizes the goal twice, and the only form
    that closes bv equations under vm (plain [vm_compute; reflexivity]
    gets stuck on the opaque [Z_to_bv] wf proofs).  The fetch/decode lemmas of
    linux-process-semantics' example proofs use the same tactic under the name
    [vm_refl]. *)
End WithFP28.
Ltac vm_refl_bv :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

Section WithFP29.
Context {fx : FPState}.

(** Replace a CLOSED word-valued redex [p] (e.g. the fault address
    [v_addi (Z_to_bv 64 0) (bv_signed imm)]) with its vm-computed
    [Z_to_bv 64 z] literal.  This is the robust replacement for the
    fragile [rewrite v_addi_0_*] pattern: a [rewrite] cannot match a
    closed redex whose reduction needs conversion on a [bv_signed]
    literal (no pattern variable triggers it), while [replace ... by
    bveq] always can.  State per-image ROM facts (e.g. [*_none]
    unmapped-address facts) at the same [Z_to_bv 64 z] spelling so
    they apply directly afterwards.  Fails fast when [p] is open
    (the explicit [check_closed_term] call runs in tactic position, so
    a direct caller gets its error message rather than [vm_eval]'s
    failure surfacing as a match failure). *)
End WithFP29.
Ltac wlit_closed p :=
  check_closed_term p;
  let u := vm_eval (bv_unsigned p) in
  replace p with (Z_to_bv 64 u) by bveq.

Section WithFP30.
Context {fx : FPState}.

(** Sweep form of [wlit_closed]: normalize every CLOSED
    [v_addi]/[v_add]/[v_sub] redex in the goal to its [Z_to_bv 64 z]
    literal (open redexes are skipped; point [wlit_closed] at other
    shapes by hand).  Note this produces the [Z_to_bv] spelling, not
    the numeral-literal one [wlits] produces — use it for value/ROM
    positions, [wlits]/[norm_pc] for pc positions. *)
End WithFP30.
Ltac wlits_closed :=
  repeat match goal with
  | |- context [v_addi ?a ?b] => wlit_closed (v_addi a b)
  | |- context [v_add ?a ?b] => wlit_closed (v_add a b)
  | |- context [v_sub ?a ?b] => wlit_closed (v_sub a b)
  end.

Section WithFP32.
Context {fx : FPState}.

(** Wrapper for the [erewrite rdn_ext] call-site pattern: rewrites the
    (first) [rdn segs mem a k] in the goal to an evar memory,
    discharges the no-overflow side condition by [imm_norm; u_norm;
    lia], and pre-normalizes the pointwise premise so [lia] sees
    literal addresses ([intros x Hx; revert Hx; imm_norm; u_norm;
    intros Hx]).  Leaves two goals: (1) the rewritten main goal (close
    it with the ROM fact, instantiating the evar), then (2) the
    normalized pointwise premise [m1 x = ?m2 x] under the literal
    bounds hypothesis. *)
End WithFP32.

Section WithFP33.
Context {fx : FPState}.

(* ######################################################################### *)
(* Consolidated shared lemmas                                                *)
(* ######################################################################### *)

(** A byte disequality against literal zero transfers to the [Z] level. *)
Lemma byte_nz_u : forall b : byte, b <> Z_to_bv 8 0 -> (bv_unsigned b <> 0)%Z.
Proof using . ltac2:(PinC.pin_clear []).
  intros b Hb Hc. apply Hb. apply bv_eq. rewrite Hc. reflexivity.
Qed.

(** [bv_unsigned] of a byte zero-extended into a word. *)
Lemma u_zext8 : forall b : byte,
  bv_unsigned (Z_to_bv 64 (bv_unsigned b)) = bv_unsigned b.
Proof using . ltac2:(PinC.pin_clear []).
  intro b. apply u_Z2bv; pose proof (u8_range b); lia.
Qed.

(** Truncating the zero-extended byte back to 8 bits recovers it. *)
Lemma zext8_byte : forall b : byte,
  Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (bv_unsigned b))) = b.
Proof using . ltac2:(PinC.pin_clear []).
  intro b. apply bv_eq.
  rewrite Z_to_bv_unsigned, u_zext8.
  apply bv_wrap_small. pose proof (u8_range b).
  change (bv_modulus 8) with 256%Z. lia.
Qed.

(** A byte-literal disequality transfers to the [Z] level. *)
Lemma byte_neq_lit_u : forall (b : byte) (z : Z), (0 <= z < 256)%Z ->
  b <> Z_to_bv 8 z -> (bv_unsigned b <> z)%Z.
Proof using . ltac2:(PinC.pin_clear []).
  intros b z Hz Hb Hc. apply Hb. apply bv_eq.
  rewrite Hc, Z_to_bv_unsigned. unfold bv_wrap.
  rewrite Z.mod_small; [reflexivity |].
  change (bv_modulus 8) with 256%Z. lia.
Qed.

(** Two-register byte dispatch compares the zero-extended loaded byte
    against a zero-extended literal: reflect a byte-literal
    disequality into the [c_eq ... = false] the branch step needs. *)
Lemma c_eq_zext_lit_false : forall (b : byte) (z : Z), (0 <= z < 256)%Z ->
  b <> Z_to_bv 8 z ->
  c_eq (Z_to_bv 64 (bv_unsigned b)) (Z_to_bv 64 z) = false.
Proof using . ltac2:(PinC.pin_clear []).
  intros b z Hz Hb. unfold c_eq, bv_eqb. apply Z.eqb_neq.
  rewrite u_zext8, u_Z2bv by lia.
  exact (byte_neq_lit_u b z Hz Hb).
Qed.

(** [bv_unsigned] of an in-range [nat_to_word]. *)
Lemma u_ntw : forall n : nat, (Z.of_nat n < 2^64)%Z ->
  bv_unsigned (nat_to_word n) = Z.of_nat n.
Proof using . ltac2:(PinC.pin_clear []). intros n Hn. unfold nat_to_word. apply u_Z2bv; lia. Qed.

(** The wrapping word/nat offset add in the canonical [Z_to_bv] form
    (hypothesis-free: both sides wrap identically). *)
Lemma word_add_nat : forall (a : word) (n : nat),
  a + nat_to_word n = Z_to_bv 64 (bv_unsigned a + Z.of_nat n).
Proof using . ltac2:(PinC.pin_clear []).
  intros a n. apply bv_eq. unfold nat_to_word.
  rewrite bv_add_unsigned, !Z_to_bv_unsigned, bv_wrap_add_idemp_r.
  reflexivity.
Qed.

(** The wrapping add of [nat_to_word 0] is the identity
    (hypothesis-free).  NOTE: named [word_add_nat_0], not
    [word_add_0_r] — AllocSim exports a different [word_add_0_r]
    stated at [Z_to_bv 64 0]. *)
Lemma word_add_nat_0 : forall x : word, x + nat_to_word 0 = x.
Proof using . ltac2:(PinC.pin_clear []).
  intro x. apply bv_eq. rewrite word_add_nat.
  rewrite u_Z2bv by (pose proof (u64_range x); lia). lia.
Qed.

(** Loop-index steps over a symbolic base (both sides wrap). *)
Lemma word_add_nat_1 : forall (a : word) (m : nat),
  v_addi (a + nat_to_word m) 1 = a + nat_to_word (S m).
Proof using . ltac2:(PinC.pin_clear []).
  intros a m. rewrite !word_add_nat. unfold v_addi. apply bv_eq.
  rewrite !Z_to_bv_unsigned, !bv_wrap64_mod.
  rewrite Zplus_mod_idemp_l. f_equal. lia.
Qed.

Lemma word_add_nat_m1 : forall (a : word) (m : nat),
  v_addi (a + nat_to_word (S m)) (-1) = a + nat_to_word m.
Proof using . ltac2:(PinC.pin_clear []).
  intros a m. rewrite !word_add_nat. unfold v_addi. apply bv_eq.
  rewrite !Z_to_bv_unsigned, !bv_wrap64_mod.
  rewrite Zplus_mod_idemp_l. f_equal. lia.
Qed.

(** [v_add] is commutative up to the wrap. *)
Lemma v_add_comm : forall x y : word, v_add x y = y + x.
Proof using . ltac2:(PinC.pin_clear []).
  intros x y. apply bv_eq.
  change (v_add x y) with (x + y).
  rewrite !bv_add_unsigned. f_equal. lia.
Qed.

(** A wrapping [v_add], with the wrapped value made explicit. *)
Lemma v_add_wrap : forall x y : word,
  (2^64 <= bv_unsigned x + bv_unsigned y)%Z ->
  v_add x y = Z_to_bv 64 (bv_unsigned x + bv_unsigned y - 2^64).
Proof using . ltac2:(PinC.pin_clear []).
  intros x y Hw. unfold v_add. apply bv_eq.
  rewrite !Z_to_bv_unsigned, !bv_wrap64_mod.
  rewrite <- (Z.mod_add (bv_unsigned x + bv_unsigned y - 2^64) 1 (2^64)) by lia.
  f_equal. lia.
Qed.

(** [sub x0, y]: two's-complement negation in the canonical form. *)
Lemma v_sub_0_neg : forall y : word,
  v_sub (Z_to_bv 64 0) y = Z_to_bv 64 (- bv_unsigned y).
Proof using . ltac2:(PinC.pin_clear []).
  intro y. unfold v_sub.
  change (bv_unsigned (Z_to_bv 64 0)) with 0%Z.
  f_equal.
Qed.

(** Unsigned value of a small negation. *)
Lemma u_neg_small : forall z : Z, (0 < z)%Z -> (z <= 2^64)%Z ->
  bv_unsigned (Z_to_bv 64 (- z)) = (2^64 - z)%Z.
Proof using . ltac2:(PinC.pin_clear []).
  intros z Hz0 Hz. rewrite Z_to_bv_unsigned, bv_wrap64_mod.
  replace (- z)%Z with ((2^64 - z) + (-1) * 2^64)%Z by lia.
  rewrite Z.mod_add by lia.
  apply Z.mod_small. lia.
Qed.

(** Incrementing a negative down-counter. *)
Lemma v_addi_neg_S : forall d : nat,
  v_addi (Z_to_bv 64 (- Z.of_nat (S d))) 1 = Z_to_bv 64 (- Z.of_nat d).
Proof using . ltac2:(PinC.pin_clear []).
  intro d. unfold v_addi. apply bv_eq.
  rewrite !Z_to_bv_unsigned, !bv_wrap64_mod.
  rewrite Zplus_mod_idemp_l. f_equal. lia.
Qed.

(** C, the distance [create_elf_tables] (fs/binfmt_elf.c, Linux
    v6.18.46) puts between the entry stack pointer
    and the top of AT_RANDOM, is the pointer vector plus at most 512
    fixed bytes: 29 auxv pairs at most (464), the three NULL/argc slots
    (24), [STACK_ALLOC]'s 16 and [STACK_ROUND]'s odd-item 8. *)
Lemma block_head_size_le : forall rseq argv envp,
  (Z.of_nat (block_head_size rseq argv envp)
   <= 8 * Z.of_nat (length argv) + 8 * Z.of_nat (length envp) + 512)%Z.
Proof using . ltac2:(PinC.pin_clear []).
  intros rseq argv envp.
  unfold block_head_size, block_items, auxv_size, auxv_count.
  pose proof (Nat.mod_upper_bound
                (length argv + length envp + 3) 2 ltac:(lia)).
  destruct rseq; lia.
Qed.

(** The entry stack pointer is below the stack VMA's end:
    [create_elf_tables] only ever subtracts from [bprm->p], which
    already sits [8 + L] below the end. *)
Lemma launch_sp_le_top : forall inp (top sp : word),
  valid_launch_sp top inp sp ->
  (bv_unsigned sp <= bv_unsigned top)%Z.
Proof using . ltac2:(PinC.pin_clear []).
  intros inp top sp [_ [_ Hhi]].
  unfold launch_sp_hi, align_down16 in Hhi.
  pose proof (Nat2Z.is_nonneg
    (launch_string_bytes (in_argv inp) (in_envp inp) (in_execfn inp))).
  pose proof (Nat2Z.is_nonneg
    (block_head_size (kb_rseq (in_kernel inp)) (in_argv inp) (in_envp inp))).
  pose proof (Z.mod_pos_bound
    (bv_unsigned top - 8
     - Z.of_nat (launch_string_bytes (in_argv inp) (in_envp inp)
                                     (in_execfn inp))) 16 ltac:(lia)).
  lia.
Qed.

(** How far below the stack VMA's end the entry stack pointer can sit.
    [Run.launch_sp_lo] is [align_down16 (top - 8 - L - 4095) - C], and
    [align_down16] drops at most 15, so the distance is at most
    [L + C + 4118].  [Run.valid_launch] caps [L + 8 * (argc + envc)] at
    [Run.e2big_limit] (2 MiB) and [block_head_size_le] caps [C] at
    [8 * (argc + envc) + 512], so the sum is at most 2101782 whatever
    the input. *)
Lemma launch_top_minus_sp : forall inp (top sp : word),
  valid_launch inp ->
  valid_launch_sp top inp sp ->
  (bv_unsigned top - bv_unsigned sp <= 2101782)%Z.
Proof using . ltac2:(PinC.pin_clear []).
  intros inp top sp [_ Hb] [_ [Hlo _]].
  unfold launch_bytes, e2big_limit in Hb.
  unfold launch_sp_lo, align_down16 in Hlo.
  pose proof (block_head_size_le (kb_rseq (in_kernel inp))
                (in_argv inp) (in_envp inp)).
  pose proof (Z.mod_pos_bound
    (bv_unsigned top - 8
     - Z.of_nat (launch_string_bytes (in_argv inp) (in_envp inp)
                                     (in_execfn inp))
     - 4095) 16 ltac:(lia)).
  lia.
Qed.

(** Upper bound on the initial stack image (feeds every read lemma's
    no-overflow side condition).

    Derived from the LAUNCH rather than computed: the image is exactly the block
    between [sp] and the stack VMA's end
    ([PropExec.length_entry_stack_image_launch]), and
    [launch_top_minus_sp] bounds that distance. *)
Lemma bsb_bound : forall v inp mbase ph entry (sp brk : word) draw,
  valid_launch inp ->
  entry_launch_ok_va v (mkEntry sp brk mbase draw) inp ->
  (Z.of_nat (length (entry_stack_image inp mbase ph entry sp draw))
   <= 2101782)%Z.
Proof using . ltac2:(PinC.pin_clear []).
  intros v inp mbase ph entry sp brk draw Hvl Hlau.
  rewrite (length_entry_stack_image_launch v inp mbase ph entry sp brk draw
             Hlau).
  destruct Hlau as (_ & Hsp & _).
  exact (launch_top_minus_sp inp (ed_top draw) sp Hvl Hsp).
Qed.

(** A store range at/above the ends of both segments of a two-segment
    image passes the read-only-avoidance check (per-image
    [*_avoids_ro] facts specialize the two [Z.ltb] hypotheses). *)
Lemma range_avoids_two : forall (s0 s1 : Segment) (a n : Z),
  Z.ltb a (Z.of_N (seg_base s0) + Z.of_N (seg_size s0)) = false ->
  Z.ltb a (Z.of_N (seg_base s1) + Z.of_N (seg_size s1)) = false ->
  range_avoids_ro_segs [s0; s1] a n = true.
Proof using . ltac2:(PinC.pin_clear []).
  intros s0 s1 a n H0 H1. unfold range_avoids_ro_segs. cbn [forallb].
  rewrite H0, H1. rewrite !andb_false_r. cbn [negb]. rewrite !orb_true_r.
  reflexivity.
Qed.

(** ** Avoiding the read-only segments, for any number of segments

    [range_avoids_two] above is fixed at two segments.  Each example
    proves the same fact about its own image, and the hand-rolled proof
    names every segment explicitly — so it has to be edited by hand
    whenever the segment COUNT changes (for example, gcc can give
    .eh_frame a LOAD segment of its own, which takes an image from three
    segments to four).

    [range_avoids_ro_above] states it once, keyed off a single bound:
    if every read-only segment ends at or below [data_base], then any
    range starting at or above [data_base] avoids all of them —
    whatever the segment count.  The premise is closed by [vm_compute]
    on a concrete image, so the per-example lemma becomes one line:

      Lemma source_avoids_ro : forall a n, (0x13000 <= bv_unsigned a)%Z ->
        range_avoids_ro_segs source_segs (bv_unsigned a) n = true.
      Proof.
        intros a n Ha.
        apply range_avoids_ro_above with (data_base := 0x13000%Z);
          [vm_compute; reflexivity | exact Ha].
      Qed.

    Note the range's LENGTH is irrelevant, as it is for
    [range_avoids_two]: a range that starts above every read-only
    segment cannot re-enter one by being long, because the segments lie
    below it. *)
Definition ro_segs_below (segs : list Segment) (data_base : Z) : bool :=
  forallb (fun seg =>
             seg_writable seg
             || Z.leb (Z.of_N (seg_base seg) + Z.of_N (seg_size seg)) data_base)
          segs.

Lemma range_avoids_ro_above : forall (segs : list Segment) (data_base addr n : Z),
  ro_segs_below segs data_base = true ->
  (data_base <= addr)%Z ->
  range_avoids_ro_segs segs addr n = true.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs data_base addr n Hbelow Haddr.
  unfold ro_segs_below in Hbelow. unfold range_avoids_ro_segs.
  rewrite forallb_forall in *. intros seg Hin.
  specialize (Hbelow seg Hin).
  destruct (seg_writable seg) eqn:W; cbn [orb] in *; [reflexivity|].
  apply Z.leb_le in Hbelow.
  apply negb_true_iff. apply andb_false_iff. right.
  apply Z.ltb_ge. lia.
Qed.

(* ######################################################################### *)
(* Smoke tests: the dispatch arms actually fire                              *)
(* ######################################################################### *)

(** These tests are in section DispatchSmoke of linux-process-semantics'
    theories/Common/StepTac.v, not here: the section below keeps only the
    comments that name each test's instruction.
    Each test drives [stepi]/[stepiv]/[stepw]/[stepj]/[stepjr] over ONE
    concrete instruction encoding.  [segs]/[regs]/[mem] stay abstract;
    the fetch fact is a hypothesis; the decode fact is proved by vm on
    the encoding — so a test fails if the encoding, the dispatch arm,
    the lemma's argument count, or the post-step normalization is
    wrong.  The pc is a closed literal ([norm_pc] vm-computes it: an
    OPEN pc would be the open-bv trap).  All tests [Abort]: the point
    is that the tactic runs, not the statement. *)

Section DispatchSmoke.
  Variable segs : list Segment.
  Variable regs : bvmap 5 word.
  Variable mem rom : word -> option byte.

  (* slti a0,a0,1 *)

  (* srai a0,a0,1 *)

  (* and a0,a0,a1 *)

  (* or a0,a0,a1 *)

  (* xor a0,a0,a1 *)

  (* sll a0,a0,a1 *)

  (* srl a0,a0,a1 *)

  (* sra a0,a0,a1 *)

  (* slt a0,a0,a1 *)

  (* sltu a0,a0,a1 *)

  (* addw a0,a0,a1 *)

  (* sllw a0,a0,a1 *)

  (* srlw a0,a0,a1 *)

  (* sraw a0,a0,a1 *)

  (* addiw a0,a0,1 — regression test: if this arm's [exact] misses
     an argument slot, [stepi] FAILS on every OpImm32 decode (the
     failure happens inside the selected [lazymatch] arm, which does
     not fall through to [stepi_search]). *)

  (* slliw a0,a0,1 *)

  (* srliw a0,a0,1 *)

  (* sraiw a0,a0,1 *)

  (* mulh a0,a0,a1 *)

  (* mulhsu a0,a0,a1 *)

  (* mulhu a0,a0,a1 *)

  (* div a0,a0,a1 *)

  (* rem a0,a0,a1 *)

  (* mulw a0,a0,a1 *)

  (* divw a0,a0,a1 *)

  (* divuw a0,a0,a1 *)

  (* remw a0,a0,a1 *)

  (* remuw a0,a0,a1 *)

  (* divu a0,a0,a1 — the nonzero-divisor premise is picked up from the
     context by the arm's [assumption]. *)

  (* remu a0,a0,a1 *)

  (* [stepiv] dispatch: slli a0,a0,1 ([step_slli_at]). *)

  (* [stepiv] dispatch: andi a0,a0,1 ([step_andi_at]). *)

  (* [stepw]: sd a0,0(sp) *)

  (* [stepw]: sw a0,0(sp) *)

  (* [stepw]: sh a0,0(sp) *)

  (* [stepw]: sb a0,0(sp) *)

  (* [stepj]: jal x0,+8 (the no-link form). *)

  (* [stepj]: jal ra,+8 (the LINKING form). *)

  (* [stepjr]: jalr x0,0(ra) — ret, target from a resolved register. *)

  (* [stepjr]: jalr ra,0(a0) — a linking call through a register. *)

End DispatchSmoke.
End WithFP33.
End StepTac.
