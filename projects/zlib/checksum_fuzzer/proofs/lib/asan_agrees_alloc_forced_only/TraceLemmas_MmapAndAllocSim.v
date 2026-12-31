(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: in this library, its Require sentences load AS/CatSim.v, AS/ExitSim.v and
   AS/SimInv.v in place of CatSim.v, ExitSim.v and SimInv.v, which are deleted; each AS/ file differs from the deleted
   file of the same name only in a comment and, for CatSim and ExitSim, in loading the AS/ files of this group; lia's
   entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof using lines
   that clear unused section variables on 81 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: in this library, its Require sentences load AS/CatSim.v, AS/ExitSim.v and
   AS/SimInv.v in place of CatSim.v, ExitSim.v and SimInv.v, which are deleted; each AS/ file differs from the deleted
   file of the same name only in a comment and, for CatSim and ExitSim, in loading the AS/ files of this group; lia's
   entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof using lines
   that clear unused section variables on 75 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 1 Local redefinition of a tactic from Stdlib's Lia, so its
   proofs run the same tactic body as before. *)
(* Modified by Theorem Labs, 2026-12: 2 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name that could also mean another module has more of its path in front; comments that
   gave a merged file's path give its new place; 'this file' in comments is 'this module' now; lines that got too long
   are broken; 17 comments are reworded in the modules AllocSim (6), MmapSim (11); 4 comments are removed in the module
   AllocSim; a new comment says what the modules hold; the proofs are the sources' own; the sources, in the order of the
   modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AllocSim.v,
   sha256 0e9558cba6196597054a1e47d97cbfa2bcbf224e58b0a07b2989e0af149dc67d;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/MmapSim.v,
   sha256 1b4c9c59e509a0a8bca5e9211558c9dae51efd159f7f528fa291b5f0d632d47a. *)
(* 2 modules, each named after the file that it was; other files name them TraceLemmas_MmapAndAllocSim.<module>. What
   they hold:
   - lemmas about runs, their system calls and their traces: AllocSim, MmapSim. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Logic.FunctionalExtensionality.
From LinuxProcessSemantics Require EquivalenceDefinition.Equivalence EquivalenceDefinition.OmniEquivalence
  LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType LinuxProcessSem.StackLayout
  LinuxProcessSem.Fs LinuxProcessSem.State LinuxProcessSem.Monad LinuxProcessSem.Specs LinuxProcessSem.Run
  LinuxProcessSem.OmniRun LinuxProcessSem.Checks.Sys.Mm.Mmap LinuxProcessSem.Checks.Placement Riscv.Prelude
  Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require AsanTraceLemmas_Writes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require PropExec
  WalkBasicsAndTraceLemmas_SeqExec WallSim StreamSim.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require FOCore.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require MmapComplete.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.FO.P04 Require Mmap Mprotect.

Module AllocSim.
(** * AllocSim — union-of-resolutions glue for brk-allocating binaries.

    TRUST BOUNDARY: shared proof library, not the trusted specification.
    Image-INDEPENDENT.

    Outcomes are [(list (list byte) * word)] pairs (buffers of [bv 8]
    bytes, exit code a [word = bv 64]); break values, requests and
    growth amounts are [word]s; all no-wrap bookkeeping (allocation
    ceiling, wraparound detection, interval bounds) is in [Z] over
    [bv_unsigned].  Following the CatSim conventions the brk syscall
    number is Z-characterized: the [tou_brk] node (and every brk
    decoding lemma) carries a pending number [x8] with
    [bv_unsigned x8 = 214%Z].

    A binary that allocates its output buffer with [brk] does not have a
    single deterministic trace: the environment resolves each brk call
    (Mmap.brk_spec), so the observable behavior is a UNION over
    resolutions of (write buffers, exit code) outcomes.  This module
    provides:

    - [to_outcomes segs ms model U]: from machine state [ms] and model
      [model], the reachable set of (bufs, code) outcomes is EXACTLY [U].
      Leaves are [WallSim.to_wallexit] retry loops, which re-offer what a
      short write left behind until the whole buffer is out, so a leaf
      still pins one [(bufs, code)] outcome; interior nodes are brk
      syscalls branching over every admissible resolution.
    - the trace characterization ([alloc_obs_iff]): [obs_trace] is
      exactly the prefixes of [wevents bufs ++ [ExitEv code (in_fs inp)]] for
      outcomes in [U]; plus no-error ([alloc_no_error_run]).  The retry
      loop puts the whole buffer out, so this module quantifies over
      outcomes alone — the per-delivery choices ([CatSim.wpick]) are
      already discharged inside [to_wallexit] and appear nowhere here.
    - the [Equivalence.equiv]-level glue ([alloc_strong_equiv]): two
      binaries with the SAME outcome set are observably equivalent.
    - brk-spec decoding helpers ([brk_ok_iff], [tou_brk_r]) so per-binary
      proofs work with the resolved break value [r] directly, and the
      [apply_zeros]/[zmem] memory theory for the zero-backed grant. *)

Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import Stdlib.Logic.FunctionalExtensionality.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence
  LinuxProcessSemantics.EquivalenceDefinition.OmniEquivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.LinuxProcessSem.OmniRun.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Mm.Mmap.
Import AsanTraceLemmas_Writes.SimInv AsanTraceLemmas_Writes.ExitSim. Import
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec. Import
  AsanTraceLemmas_Writes.CatSim. Import WalkBasicsAndTraceLemmas_SeqExec.CatExec
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.WallSim.

Import ListNotations.
Open Scope bv_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_noncert).
Section WithFP1.
Context {fx : FPState}.

(* ========================================================================= *)
(* Local word-algebra helpers.                                               *)
(* ========================================================================= *)

(** Unsigned value of a non-wrapping [bv] sum. *)
Lemma u_add_small : forall a b : word,
  (bv_unsigned a + bv_unsigned b < 2 ^ 64)%Z ->
  bv_unsigned (a + b) = (bv_unsigned a + bv_unsigned b)%Z.
Proof using . ltac2:(PinC.pin_clear []).
  intros a b H. rewrite bv_add_unsigned, bv_wrap64_mod. apply Z.mod_small.
  pose proof (u64_range a). pose proof (u64_range b). lia.
Qed.

Lemma word_add_0_r : forall a : word, a + Z_to_bv 64 0 = a.
Proof using . ltac2:(PinC.pin_clear []).
  intro a. apply bv_eq.
  rewrite bv_add_unsigned.
  change (bv_unsigned (Z_to_bv 64 0)) with 0%Z.
  rewrite Z.add_0_r, bv_wrap64_mod. apply Z.mod_small. apply u64_range.
Qed.

(** [r + t - r = t] in the additive group of [bv 64] (no side conditions). *)
Lemma word_add_sub_cancel : forall r t : word, r + t - r = t.
Proof using . ltac2:(PinC.pin_clear []).
  intros r t. apply bv_eq.
  rewrite bv_sub_unsigned, bv_add_unsigned, !bv_wrap64_mod.
  rewrite Zminus_mod_idemp_l.
  replace (bv_unsigned r + bv_unsigned t - bv_unsigned r)%Z
    with (bv_unsigned t) by lia.
  apply Z.mod_small. apply u64_range.
Qed.

Lemma word_neq0_unsigned : forall r : word,
  r <> Z_to_bv 64 0 -> (bv_unsigned r <> 0)%Z.
Proof using . ltac2:(PinC.pin_clear []).
  intros r Hne Hu. apply Hne. apply bv_eq. rewrite Hu. reflexivity.
Qed.

(** Address-walk step for [wbytes_app] ([nat_to_word] offset form). *)
Lemma word_add_nat_S : forall (a : word) k,
  (a + 1) + nat_to_word k = a + nat_to_word (S k).
Proof using . ltac2:(PinC.pin_clear []).
  intros a k. apply bv_eq. unfold nat_to_word.
  rewrite !bv_add_unsigned, !Z_to_bv_unsigned, !bv_wrap64_mod.
  change (bv_unsigned (1 : word)) with 1%Z.
  rewrite Zplus_mod_idemp_l, !Zplus_mod_idemp_r.
  f_equal. lia.
Qed.

(* ========================================================================= *)
(* apply_zeros / zmem: the zero-backed grant as a functional overlay.        *)
(* ========================================================================= *)

(** The zero-fill of a single granted range [b, b+l).  Coverage is checked
    in [Z] over unsigned values, mirroring [Run.zeros_cover] (grant ranges
    never wrap). *)
Definition zmem (mem : word -> option byte) (b l : word) : word -> option byte :=
  fun a => if Z.leb (bv_unsigned b) (bv_unsigned a)
              && Z.ltb (bv_unsigned a) (bv_unsigned b + bv_unsigned l)
           then Some (Z_to_bv 8 0) else mem a.

Lemma apply_zeros_nil : forall mem, apply_zeros mem [] = mem.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

Lemma apply_zeros_one : forall mem b l,
  apply_zeros mem [(b, l)] = zmem mem b l.
Proof using . ltac2:(PinC.pin_clear []).
  intros mem b l. apply functional_extensionality. intro a.
  unfold apply_zeros, zeros_cover, zmem. cbn [existsb fst snd].
  rewrite orb_false_r. reflexivity.
Qed.

Lemma zmem_out : forall mem b l a,
  (bv_unsigned a < bv_unsigned b \/ bv_unsigned b + bv_unsigned l <= bv_unsigned a)%Z ->
  zmem mem b l a = mem a.
Proof using . ltac2:(PinC.pin_clear []).
  intros mem b l a Hd. unfold zmem.
  destruct Hd as [Hd | Hd].
  - assert (E : (bv_unsigned b <=? bv_unsigned a)%Z = false) by (apply Z.leb_gt; lia).
    rewrite E. reflexivity.
  - assert (E : (bv_unsigned a <? bv_unsigned b + bv_unsigned l)%Z = false)
      by (apply Z.ltb_ge; lia).
    rewrite E, andb_false_r. reflexivity.
Qed.

(** No-overflow hypothesis (inherited from [rdn_ext]); trivial at
    call sites — the read window sits far below 2^64. *)
Lemma rdn_zmem_out : forall segs mem b l (a : word) n,
  (bv_unsigned a + Z.of_nat n <= 2 ^ 64)%Z ->
  (bv_unsigned a + Z.of_nat n <= bv_unsigned b
   \/ bv_unsigned b + bv_unsigned l <= bv_unsigned a)%Z ->
  rdn segs (zmem mem b l) a n = rdn segs mem a n.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs mem b l a n Hnw Hd. apply rdn_ext; [exact Hnw|].
  intros x Hx. apply zmem_out. lia.
Qed.

Lemma rdn_zmem_in1 : forall segs mem b l (a : word),
  (bv_unsigned b <= bv_unsigned a < bv_unsigned b + bv_unsigned l)%Z ->
  rdn segs (zmem mem b l) a 1 = Some [Z_to_bv 8 0].
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs mem b l a [Hlo Hhi]. cbn [rdn]. unfold zmem.
  rewrite (proj2 (Z.leb_le _ _) Hlo), (proj2 (Z.ltb_lt _ _) Hhi).
  reflexivity.
Qed.

(** wbytes over a split list — lets a store loop accumulate one flat
    [wbytes] over the granted region. *)
Lemma wbytes_app : forall {bs1 bs2 : list byte} m (a : word),
  wbytes m a (bs1 ++ bs2) = wbytes (wbytes m a bs1) (a + nat_to_word (length bs1)) bs2.
Proof using . ltac2:(PinC.pin_clear []).
  induction bs1 as [|b bs1 IH]; intros bs2 m a.
  - cbn [app wbytes length].
    replace (a + nat_to_word 0) with a; [reflexivity|].
    symmetry. exact (word_add_0_r a).
  - cbn [app wbytes length].
    rewrite IH, word_add_nat_S. reflexivity.
Qed.

(* ========================================================================= *)
(* Model plumbing for a brk transition.                                      *)
(* ========================================================================= *)

Lemma with_vmmaps_fds : forall h m, m_fds (with_vmmaps h m) = m_fds m.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma with_vmmaps_fs : forall h m, m_fs (with_vmmaps h m) = m_fs m.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma with_vmmaps_halted : forall h m, m_halted (with_vmmaps h m) = m_halted m.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma with_vmmaps_vm : forall h m, m_vmmaps (with_vmmaps h m) = h.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma with_vmmaps_lazy : forall h m,
  m_vm_lazy (with_vmmaps h m) = m_vm_lazy m.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

Lemma fd1chan_with_vmmaps : forall h m, fd1chan m -> fd1chan (with_vmmaps h m).
Proof using . ltac2:(PinC.pin_clear []). intros h m H. unfold fd1chan in *. exact H. Qed.

(** VM lifecycle cleanup rewrites only the sparse-backing ledgers, so it
    carries the fd table across unchanged. *)
Lemma fd1chan_forget_vm_ranges : forall ranges m,
  fd1chan m -> fd1chan (forget_vm_ranges ranges m).
Proof using . ltac2:(PinC.pin_clear []).
  induction ranges as [|[a n] ranges IH]; intros m H; cbn [forget_vm_ranges].
  - exact H.
  - apply IH. unfold fd1chan, vm_forget_range, with_vm_backing in *.
    cbn [m_fds m_fd] in *. exact H.
Qed.

(** advance-past-svc of a brk effect applied at the raw ecall record. *)
Lemma adv_brk : forall regs pc x8 mem rom r zs,
  advance_past_svc (apply_effect
    {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc; ms_svc_pending := Some x8;
       ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := rom |} (mkEffect r [] zs))
  = mkst (regupd regs 10 r) (v_addi pc 4) (apply_zeros mem zs) rom.
Proof using fx. ltac2:(PinC.pin_clear [@fx]).
  intros regs pc x8 mem rom r zs.
  unfold apply_effect, advance_past_svc, RiscvSemantics.set_reg, ms_pc.
  rewrite bv_eqb_neq by (intro Hc; apply bv_eq in Hc; cbv in Hc; discriminate).
  cbv beta iota zeta.
  cbn [ms_regs ms_pc_val ms_svc_pending ms_resv ms_mem ms_rom
       eff_ret eff_writes eff_zeros apply_writes].
  unfold mkst, regupd.
  rewrite b_npc4. reflexivity.
Qed.

(* ========================================================================= *)
(* brk syscall-spec decoding, through the verified checker.                  *)
(* ========================================================================= *)

Lemma in_sysno_sys_input214 : forall segs ms x8,
  in_sysno (sys_input segs ms x8) = x8.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

Lemma in_arg0_sys_input214 : forall segs ms x8,
  in_arg (sys_input segs ms x8) 0 = ms_gpr ms 0.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

(** Which arm answers this number, on the SPEC side.  [syscall_spec] is
    [dispatch spec_table], so fixing the number settles the table lookup by
    conversion and the dispatcher disappears -- the same one-line argument
    [Checks.Sys.DispatchCompute] makes for [check_syscall], made here
    instead so that this module needs only the brk checker rather than the
    module that re-exports every arm's. *)
Lemma syscall_spec_brk : forall segs ms x8 model o,
  bv_unsigned x8 = 214%Z ->
  (syscall_spec (sys_input segs ms x8) model o
   <-> brk_spec (ms_gpr ms 0) (sys_input segs ms x8) model o).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms x8 model o Hno. unfold syscall_spec, dispatch.
  rewrite in_sysno_sys_input214, Hno. reflexivity.
Qed.

(** The allocator examples have no lazy mappings or materialized sparse
    pages.  Package a VM ledger with that empty backing state for the pure
    outcome algebra below. *)
Definition vm_model (h : VmMaps) : Model :=
  mkModel [] h IEof [] None None None.

Definition brk_grow_ok (h : VmMaps) (req r : word) : bool :=
  LinuxProcessSem.Sys.Mm.Mmap.brk_grow_ok (vm_model h) req r.

(** The admissibility condition used by the pure allocator outcome algebra. *)
Definition brk_r_ok (h : VmMaps) (req r : word) : Prop :=
  LinuxProcessSem.Sys.Mm.Mmap.brk_r_ok (vm_model h) req r = true.

(** The corresponding condition at a live syscall state, whose backing
    ledger is part of the decision. *)
Definition brk_resolution_ok (m : Model) (req r : word) : Prop :=
  LinuxProcessSem.Sys.Mm.Mmap.brk_r_ok m req r = true.

(** The model after adopting resolution [r]. *)
Definition brk_model (req r : word) (m : Model) : Model :=
  with_brk_next m req r.

(** ... and so [brk] as a whole does: it retags the break, rewrites the
    VM ledger and forgets the backing of what it unmapped.  Stated at
    [brk_model] rather than at its [with_vmmaps] core so that a proof
    stepping over a brk node does not have to know how [with_brk_next] is
    layered. *)
Lemma fd1chan_brk_model : forall req r m,
  fd1chan m -> fd1chan (brk_model req r m).
Proof using . ltac2:(PinC.pin_clear []).
  intros req r m H. unfold brk_model, with_brk_next. cbv zeta.
  apply fd1chan_forget_vm_ranges, fd1chan_with_vmmaps, H.
Qed.

Lemma check_brk_ok_inv : forall req eff m m' evs,
  check_brk req eff m = CheckOk m' evs ->
  eff = mkEffectU (eff_ret eff) []
          (brk_zeros req (eff_ret eff) (vm_brk (m_vmmaps m)))
          (brk_unmaps (eff_ret eff) (vm_brk (m_vmmaps m))) [] []
  /\ evs = []
  /\ brk_resolution_ok m req (eff_ret eff)
  /\ m' = brk_model req (eff_ret eff) m.
Proof using . ltac2:(PinC.pin_clear []).
  intros req [r ws zs us cs copyins] m m' evs H.
  unfold check_brk in H.
  destruct ws as [|? ?]; [|discriminate].
  destruct cs as [|? ?]; [|discriminate].
  destruct copyins as [|? ?]; [|discriminate].
  destruct (LinuxProcessSem.Sys.Mm.Mmap.brk_r_ok m req r) eqn:HR; [|cbn [andb] in H; discriminate].
  destruct (listNN_eqb zs (brk_zeros req r (vm_brk (m_vmmaps m)))) eqn:HZ;
    [|cbn [andb] in H; discriminate].
  destruct (listNN_eqb us (brk_unmaps r (vm_brk (m_vmmaps m)))) eqn:HU;
    [|cbn [andb] in H; discriminate].
  cbn [andb] in H.
  apply listNN_eqb_eq in HZ. subst zs.
  apply listNN_eqb_eq in HU. subst us.
  inversion H; clear H; subst.
  cbn [eff_ret]. unfold brk_resolution_ok, brk_model.
  repeat split; try reflexivity. exact HR.
Qed.

Lemma check_brk_ok_intro : forall req r m,
  brk_resolution_ok m req r ->
  check_brk req (mkEffectU r [] (brk_zeros req r (vm_brk (m_vmmaps m)))
                              (brk_unmaps r (vm_brk (m_vmmaps m))) [] []) m
  = CheckOk (brk_model req r m) [].
Proof using . ltac2:(PinC.pin_clear []).
  intros req r m HR. unfold brk_resolution_ok in HR.
  unfold check_brk. rewrite HR.
  rewrite (proj2 (listNN_eqb_eq _ _) eq_refl).
  rewrite (proj2 (listNN_eqb_eq _ _) eq_refl).
  unfold brk_model. reflexivity.
Qed.

(** Admissible outcomes of a brk syscall, in terms of the resolved [r]. *)
Lemma brk_ok_iff : forall segs ms x8 model eff model' evs,
  bv_unsigned x8 = 214%Z ->
  (syscall_spec (sys_input segs ms x8) model (Ok eff model' evs) <->
   (eff = mkEffectU (eff_ret eff) []
            (brk_zeros (ms_gpr ms 0) (eff_ret eff) (vm_brk (m_vmmaps model)))
            (brk_unmaps (eff_ret eff) (vm_brk (m_vmmaps model))) [] []
    /\ evs = []
    /\ brk_resolution_ok model (ms_gpr ms 0) (eff_ret eff)
    /\ model' = brk_model (ms_gpr ms 0) (eff_ret eff) model)).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms x8 model eff model' evs Hno. split.
  - intro H. apply (proj1 (syscall_spec_brk _ _ _ _ _ Hno)) in H.
    apply check_brk_complete_ok in H.
    apply check_brk_ok_inv in H. exact H.
  - intros (Heff & -> & Hok & ->).
    apply (proj2 (syscall_spec_brk _ _ _ _ _ Hno)). apply check_brk_sound_ok.
    rewrite Heff at 1. cbn [eff_ret].
    apply check_brk_ok_intro. exact Hok.
Qed.

Lemma brk_ok_intro : forall segs ms x8 model r,
  bv_unsigned x8 = 214%Z ->
  brk_resolution_ok model (ms_gpr ms 0) r ->
  syscall_spec (sys_input segs ms x8) model
    (Ok (mkEffectU r [] (brk_zeros (ms_gpr ms 0) r (vm_brk (m_vmmaps model)))
                        (brk_unmaps r (vm_brk (m_vmmaps model))) [] [])
        (brk_model (ms_gpr ms 0) r model) []).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms x8 model r Hno Hok.
  apply (brk_ok_iff segs ms x8 model _ _ _ Hno). cbn [eff_ret]. auto.
Qed.

(** brk never takes the error transition. *)
Lemma brk_no_unmodeled : forall segs ms x8 model,
  bv_unsigned x8 = 214%Z ->
  ~ syscall_spec (sys_input segs ms x8) model Unmodeled.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms x8 model Hno H.
  apply (proj1 (syscall_spec_brk _ _ _ _ _ Hno)) in H.
  apply (check_brk_complete_unmodeled _ _ _ (mkEffect (Z_to_bv 64 0) [] [])) in H.
  unfold check_brk in H.
  destruct (LinuxProcessSem.Sys.Mm.Mmap.brk_r_ok model (ms_gpr ms 0) (Z_to_bv 64 0)
            && listNN_eqb []
                 (brk_zeros (ms_gpr ms 0) (Z_to_bv 64 0) (vm_brk (m_vmmaps model)))
            && listNN_eqb []
                 (brk_unmaps (Z_to_bv 64 0) (vm_brk (m_vmmaps model))));
    discriminate.
Qed.

(** brk is receptive: some resolution is always admissible.
    KEEPING the current break ([r = vm_brk h]) is admitted by every path
    (query/invalid returns it; shrink and grow both have the failure
    branch that keeps it). *)
Lemma brk_receptive : forall segs ms x8 model,
  bv_unsigned x8 = 214%Z ->
  exists eff model',
    syscall_spec (sys_input segs ms x8) model (Ok eff model' []).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms x8 model Hno.
  pose (r := vm_brk (m_vmmaps model)).
  exists (mkEffectU r [] (brk_zeros (ms_gpr ms 0) r (vm_brk (m_vmmaps model)))
                        (brk_unmaps r (vm_brk (m_vmmaps model))) [] []),
         (brk_model (ms_gpr ms 0) r model).
  apply brk_ok_intro; [exact Hno|].
  unfold brk_resolution_ok, LinuxProcessSem.Sys.Mm.Mmap.brk_r_ok, r. cbv zeta.
  destruct (w_is0 (ms_gpr ms 0)
            || Z.ltb (bv_unsigned (ms_gpr ms 0))
                     (bv_unsigned (min_brk (m_vmmaps model)))).
  - apply bv_eqb_refl.
  - destruct (Z.ltb (bv_unsigned (ms_gpr ms 0))
                    (bv_unsigned (vm_brk (m_vmmaps model)))).
    + rewrite bv_eqb_refl, orb_true_r. reflexivity.
    + rewrite bv_eqb_refl, orb_true_r, andb_true_l.
      unfold brk_grow_ok, LinuxProcessSem.Sys.Mm.Mmap.brk_grow_ok.
      now rewrite Z.ltb_irrefl, andb_false_r.
Qed.

(** brk grow of req<>0 from an established nonzero break to r > old:
    the visible zero-fill is exactly the shared page-rounded range helper. *)
Lemma brk_zeros_grow : forall req r old,
  req <> Z_to_bv 64 0 ->
  (0 < bv_unsigned old)%Z -> (bv_unsigned old < bv_unsigned r)%Z ->
  brk_zeros req r old =
    brk_page_range (page_round_up_Z (bv_unsigned old))
                   (page_round_up_Z (bv_unsigned r)).
Proof using . ltac2:(PinC.pin_clear []).
  intros req r old Hreq Hold Hlt. unfold brk_zeros, brk_is_grow.
  assert (E1 : w_is0 req = false)
    by (unfold w_is0; apply bv_eqb_neq; exact Hreq).
  assert (E2 : (0 <? bv_unsigned old)%Z = true) by (apply Z.ltb_lt; lia).
  assert (E3 : (bv_unsigned old <? bv_unsigned r)%Z = true) by (apply Z.ltb_lt; lia).
  rewrite E1, E2, E3. reflexivity.
Qed.

(** The ledger records the SAME page-rounded range the zero-fill names:
    [Mmap.brk_grants] and [Mmap.brk_zeros] are one term, so a grow adds
    exactly the pages it installs and a grow inside one page adds
    nothing. *)
Lemma brk_grants_grow : forall req r old,
  req <> Z_to_bv 64 0 ->
  (0 < bv_unsigned old)%Z -> (bv_unsigned old < bv_unsigned r)%Z ->
  brk_grants req r old =
    brk_page_range (page_round_up_Z (bv_unsigned old))
                   (page_round_up_Z (bv_unsigned r)).
Proof using . ltac2:(PinC.pin_clear []).
  intros req r old Hreq Hold Hlt. unfold brk_grants, brk_is_grow.
  assert (E1 : w_is0 req = false)
    by (unfold w_is0; apply bv_eqb_neq; exact Hreq).
  assert (E2 : (0 <? bv_unsigned old)%Z = true) by (apply Z.ltb_lt; lia).
  assert (E3 : (bv_unsigned old <? bv_unsigned r)%Z = true) by (apply Z.ltb_lt; lia).
  rewrite E1, E2, E3. reflexivity.
Qed.

(** …and that is the same term as the zero-fill, with no hypotheses. *)
Lemma brk_grants_is_brk_zeros : forall req r old,
  brk_grants req r old = brk_zeros req r old.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

Lemma brk_zeros_query : forall r old, brk_zeros (Z_to_bv 64 0) r old = [].
Proof using . ltac2:(PinC.pin_clear []).
  intros r old. unfold brk_zeros, brk_is_grow, w_is0.
  rewrite bv_eqb_refl. reflexivity.
Qed.

Lemma brk_grants_query : forall r old, brk_grants (Z_to_bv 64 0) r old = [].
Proof using . ltac2:(PinC.pin_clear []).
  intros r old. unfold brk_grants, brk_is_grow, w_is0.
  rewrite bv_eqb_refl. reflexivity.
Qed.

Lemma brk_zeros_keep : forall req old, brk_zeros req old old = [].
Proof using . ltac2:(PinC.pin_clear []).
  intros req old. unfold brk_zeros, brk_is_grow.
  rewrite Z.ltb_irrefl, !andb_false_r. reflexivity.
Qed.

Lemma brk_grants_keep : forall req old, brk_grants req old old = [].
Proof using . ltac2:(PinC.pin_clear []).
  intros req old. unfold brk_grants, brk_is_grow.
  rewrite Z.ltb_irrefl, !andb_false_r. reflexivity.
Qed.

(** brk KEEPS the break: nothing is freed. *)
Lemma brk_unmaps_keep : forall old, brk_unmaps old old = [].
Proof using . ltac2:(PinC.pin_clear []).
  intros old. unfold brk_unmaps. cbv zeta.
  destruct (0 <? bv_unsigned old)%Z eqn:E; [|reflexivity].
  unfold brk_page_range. rewrite Z.ltb_irrefl. reflexivity.
Qed.

(** The QUERY resolution frees nothing — the same [r = vm_brk h] premise
    [brk_model_query] takes, so a query node discharges both from it. *)
Lemma brk_unmaps_query : forall h r,
  r = vm_brk h -> brk_unmaps r (vm_brk h) = [].
Proof using . ltac2:(PinC.pin_clear []). intros h r ->. apply brk_unmaps_keep. Qed.

(** Any resolution that does not LOWER the break frees nothing: page
    rounding is monotone, so the freed interval is empty.  This covers
    the query/invalid path ([r = old]) and both grow resolutions. *)
Lemma brk_unmaps_grow : forall r old,
  (bv_unsigned old <= bv_unsigned r)%Z -> brk_unmaps r old = [].
Proof using . ltac2:(PinC.pin_clear []).
  intros r old H. unfold brk_unmaps. cbv zeta.
  destruct (0 <? bv_unsigned old)%Z eqn:E0; [|reflexivity].
  assert (E : (page_round_up_Z (bv_unsigned r)
               <? page_round_up_Z (bv_unsigned old))%Z = false)
    by (apply Z.ltb_ge, page_round_up_Z_mono, H).
  unfold brk_page_range. rewrite E. reflexivity.
Qed.

(** Unfolding [brk_grow_ok] on an actual grow. *)
Lemma brk_grow_ok_grow : forall h req r,
  req <> Z_to_bv 64 0 ->
  (0 < bv_unsigned (vm_brk h))%Z -> (bv_unsigned (vm_brk h) < bv_unsigned r)%Z ->
  brk_grow_ok h req r
  = ((if (page_round_up_Z (bv_unsigned (vm_brk h))
          <? page_round_up_Z (bv_unsigned r))%Z
      then (page_round_up_Z (bv_unsigned r) <=? alloc_top h)%Z
           && region_free (vm_reserved h ++ vm_maps h)
                (Z_to_bv 64 (page_round_up_Z (bv_unsigned (vm_brk h))))
                (Z_to_bv 64 (page_round_up_Z (bv_unsigned r) + page_size
                             - page_round_up_Z (bv_unsigned (vm_brk h))))
      else true)
     && (vm_backed_bytes h + brk_grow_bytes h r <=? vm_limit h)%Z)%bool.
Proof using . ltac2:(PinC.pin_clear []).
  intros h req r Hreq H0 Hlt.
  assert (Hmaps : m_vmmaps (vm_model h) = h) by reflexivity.
  assert (Hbacked : vm_backing_used (vm_model h) = vm_backed_bytes h).
  { unfold vm_backing_used, vm_model.
    cbv [mkModel m_vmmaps m_vm m_vm_lazy m_vm_materialized
         vmst_lazy vmst_materialized].
    change ((live_bytes (vm_backed_maps h) + 0)%Z =
            live_bytes (vm_backed_maps h)).
    apply Z.add_0_r. }
  unfold brk_grow_ok, LinuxProcessSem.Sys.Mm.Mmap.brk_grow_ok, LinuxProcessSem.Sys.Mm.Mmap.brk_budget_ok.
  rewrite Hmaps, Hbacked.
  assert (E2 : (0 <? bv_unsigned (vm_brk h))%Z = true) by (apply Z.ltb_lt; lia).
  assert (E3 : (bv_unsigned (vm_brk h) <? bv_unsigned r)%Z = true)
    by (apply Z.ltb_lt; lia).
  rewrite E2, E3. reflexivity.
Qed.

Lemma brk_grow_ok_keep : forall h req,
  brk_grow_ok h req (vm_brk h) = true.
Proof using . ltac2:(PinC.pin_clear []).
  intros h req. unfold brk_grow_ok, LinuxProcessSem.Sys.Mm.Mmap.brk_grow_ok.
  cbv [vm_model mkModel m_vmmaps m_vm vm_backing_used m_vm_lazy
       m_vm_materialized vmst_lazy vmst_materialized].
  cbn [vmst_maps vm_backed_bytes maps_subtract_all].
  rewrite Z.ltb_irrefl, andb_false_r. reflexivity.
Qed.

(** Elementary page-rounding facts used by the allocator examples. *)
Lemma page_round_up_Z_aligned : forall z,
  (0 <= z)%Z -> (z mod page_size = 0)%Z -> page_round_up_Z z = z.
Proof using . ltac2:(PinC.pin_clear []).
  intros z Hz Hmod. unfold page_round_up_Z, page_size in *.
  pose proof (Z.div_mod z 4096 ltac:(lia)) as Hdiv.
  replace (z + 4096 - 1)%Z with
    (4095 + (z / 4096) * 4096)%Z by lia.
  rewrite Z.div_add by lia.
  rewrite Z.div_small by lia. lia.
Qed.

Lemma page_round_up_Z_bounds : forall z,
  (0 <= z)%Z ->
  (z <= page_round_up_Z z <= z + page_size - 1)%Z.
Proof using . ltac2:(PinC.pin_clear []).
  intros z Hz. unfold page_round_up_Z, page_size.
  pose proof (Z.div_mod (z + 4096 - 1) 4096 ltac:(lia)) as Hdiv.
  pose proof (Z.mod_pos_bound (z + 4096 - 1) 4096 ltac:(lia)) as Hmod.
  lia.
Qed.

(** Eight-byte chunk rounding is contained in page rounding. *)
Lemma round8_le_page_round : forall z,
  (0 <= z)%Z ->
  ((((z + 7) / 8) * 8) <= page_round_up_Z z)%Z.
Proof using . ltac2:(PinC.pin_clear []).
  intros z Hz. unfold page_round_up_Z.
  pose proof (Z.div_mod (z + 7) 8 ltac:(lia)) as H8.
  pose proof (Z.mod_pos_bound (z + 7) 8 ltac:(lia)) as H8mod.
  pose proof (Z.div_mod (z + 4096 - 1) 4096 ltac:(lia)) as Hp.
  pose proof (Z.mod_pos_bound (z + 4096 - 1) 4096 ltac:(lia)) as Hpmod.
  assert (H8ceil :
    (z <= ((z + 7) / 8) * 8 <= z + 7)%Z) by lia.
  assert (Hpceil :
    (z <= ((z + 4096 - 1) / 4096) * 4096)%Z) by lia.
  set (q8 := ((z + 7) / 8)%Z) in *.
  set (qp := ((z + 4096 - 1) / 4096)%Z) in *.
  assert (Hq : (q8 <= 512 * qp)%Z) by lia.
  change (q8 * 8 <= qp * 4096)%Z.
  lia.
Qed.

Lemma round8_le_page_grant : forall old n,
  (0 <= old)%Z -> (0 <= n)%Z ->
  (old mod page_size = 0)%Z ->
  ((((n + 7) / 8) * 8) <= page_round_up_Z (old + n) - old)%Z.
Proof using . ltac2:(PinC.pin_clear []).
  intros old n Hold Hn Hmod.
  unfold page_round_up_Z, page_size in *.
  pose proof (Z.div_mod old 4096 ltac:(lia)) as Holddiv.
  replace (old + n + 4096 - 1)%Z with
    ((n + 4096 - 1) + (old / 4096) * 4096)%Z by lia.
  rewrite Z.div_add by lia.
  pose proof (round8_le_page_round n Hn).
  unfold page_round_up_Z in *. lia.
Qed.

(** A prefix of a free interval with the same base is free. *)
Lemma region_free_prefix : forall maps b small big,
  (bv_unsigned small <= bv_unsigned big)%Z ->
  region_free maps b big = true -> region_free maps b small = true.
Proof using . ltac2:(PinC.pin_clear []).
  induction maps as [|[a sz] maps IH]; intros b small big Hle Hfree;
    [reflexivity|].
  cbn [region_free] in Hfree |- *.
  apply andb_true_iff in Hfree as [Hhead Htail].
  apply andb_true_iff. split; [|eapply IH; eassumption].
  apply negb_true_iff in Hhead. apply negb_true_iff.
  unfold iv_overlap in Hhead |- *.
  apply andb_false_iff in Hhead. apply andb_false_iff.
  destruct Hhead as [Hhead|Hhead]; [left|right];
    apply Z.ltb_ge in Hhead; apply Z.ltb_ge; lia.
Qed.

(** On a page-aligned established break, every genuine grow crosses into a
    nonempty physical page interval.  This is the convenient proof-facing
    spelling of [brk_grow_ok]: physical ceiling/disjointness, logical budget. *)
Lemma brk_grow_ok_aligned_grow : forall h req r,
  req <> Z_to_bv 64 0 ->
  (0 < bv_unsigned (vm_brk h))%Z ->
  (bv_unsigned (vm_brk h) < bv_unsigned r)%Z ->
  (bv_unsigned (vm_brk h) mod page_size = 0)%Z ->
  brk_grow_ok h req r
  = (((page_round_up_Z (bv_unsigned r) <=? alloc_top h)%Z
      && region_free (vm_reserved h ++ vm_maps h) (vm_brk h)
           (Z_to_bv 64 (page_round_up_Z (bv_unsigned r) + page_size
                        - bv_unsigned (vm_brk h))))
     && (vm_backed_bytes h + brk_grow_bytes h r <=? vm_limit h)%Z)%bool.
Proof using . ltac2:(PinC.pin_clear []).
  intros h req r Hreq Hpos Hlt Halign.
  rewrite brk_grow_ok_grow by assumption.
  rewrite (page_round_up_Z_aligned (bv_unsigned (vm_brk h))) by lia.
  assert (Hround : (bv_unsigned (vm_brk h)
                    < page_round_up_Z (bv_unsigned r))%Z).
  { pose proof (page_round_up_Z_bounds (bv_unsigned r) ltac:(lia)). lia. }
  rewrite (proj2 (Z.ltb_lt _ _) Hround).
  replace (Z_to_bv 64 (bv_unsigned (vm_brk h))) with (vm_brk h).
  - reflexivity.
  - symmetry. apply Z_to_bv_bv_unsigned.
Qed.

Lemma brk_zeros_aligned_grow : forall req r old,
  req <> Z_to_bv 64 0 ->
  (0 < bv_unsigned old)%Z -> (bv_unsigned old < bv_unsigned r)%Z ->
  (bv_unsigned old mod page_size = 0)%Z ->
  brk_zeros req r old =
    [(old, Z_to_bv 64 (page_round_up_Z (bv_unsigned r) - bv_unsigned old))].
Proof using . ltac2:(PinC.pin_clear []).
  intros req r old Hreq Hpos Hlt Halign.
  rewrite brk_zeros_grow by assumption.
  rewrite (page_round_up_Z_aligned (bv_unsigned old)) by lia.
  unfold brk_page_range.
  assert (Hround : (bv_unsigned old < page_round_up_Z (bv_unsigned r))%Z).
  { pose proof (page_round_up_Z_bounds (bv_unsigned r) ltac:(lia)). lia. }
  rewrite (proj2 (Z.ltb_lt _ _) Hround).
  rewrite Z_to_bv_bv_unsigned. reflexivity.
Qed.

(** Everything a caller needs about the page-rounded grant a successful grow
    from [r] to [r + w] hands back, given only the two facts the brk spec
    leaves on the table: that the new break fits under the run's grant top,
    and that the granted pages and the one page above them are free (the
    range [Mmap.brk_grow_ok] tests).  [g] is the grant the caller has
    already named; the results say it holds the requested [w] bytes, that both
    the grant and the request stay under the ceiling, and that the requested
    prefix and the grant itself are free — the two prefixes of the gate's
    range a run lemma asks for.

    [top] exists because each caller spells the new break differently (a word
    sum, or a nat length plus one).  Passing the caller's own spelling through
    means the ceiling bound comes back already in the form the caller's
    success lemma asks for, with no rewrite in between.

    [ceil] is the run's [State.alloc_top], passed in with its own
    bound ([State.alloc_top_page_lt]: a page above it is still below
    2^64, which is what the gate's one-page lookahead needs) so this
    module need not know which ledger it came from. *)
Lemma brk_aligned_grant_ok :
  forall (res : list (word * word)) (r w g : word) (top ceil : Z),
  bv_unsigned (r + w) = (bv_unsigned r + bv_unsigned w)%Z ->
  bv_unsigned (r + w) = top ->
  g = Z_to_bv 64 (page_round_up_Z (bv_unsigned (r + w)) - bv_unsigned r) ->
  (ceil + page_size < 2 ^ 64)%Z ->
  (page_round_up_Z (bv_unsigned (r + w)) <= ceil)%Z ->
  region_free res r
    (Z_to_bv 64 (page_round_up_Z (bv_unsigned (r + w)) + page_size
                 - bv_unsigned r)) = true ->
     bv_unsigned g = (page_round_up_Z (bv_unsigned (r + w)) - bv_unsigned r)%Z
  /\ (bv_unsigned w <= bv_unsigned g)%Z
  /\ (bv_unsigned r + bv_unsigned g <= ceil)%Z
  /\ (top <= ceil)%Z
  /\ region_free res r w = true
  /\ region_free res r g = true.
Proof using . ltac2:(PinC.pin_clear []).
  intros res r w g top ceil Hnowrap Htop Hg Hacp Hceil Hfree.
  pose proof (u64_range r). pose proof (u64_range w).
  pose proof (page_round_up_Z_bounds (bv_unsigned (r + w))
                (proj1 (u64_range (r + w)))).
  assert (Hps : (0 < page_size)%Z) by (vm_compute; reflexivity).
  (* [StepTac.u_Z2bv] is downstream of this module, so reprove it here. *)
  assert (Hu : forall z, (0 <= z)%Z -> (z < 2 ^ 64)%Z ->
                 bv_unsigned (Z_to_bv 64 z) = z).
  { intros z Hlo Hhi. rewrite Z_to_bv_unsigned.
    unfold bv_wrap, bv_modulus. apply Z.mod_small.
    split; [exact Hlo | exact Hhi]. }
  assert (HgU : bv_unsigned g
                = (page_round_up_Z (bv_unsigned (r + w)) - bv_unsigned r)%Z)
    by (subst g; apply Hu; lia).
  repeat split; rewrite ?HgU; try lia.
  (* the gate tests one page more than the grant, so both the request and
     the grant are prefixes of the range [Hfree] covers *)
  - apply (region_free_prefix res r w
             (Z_to_bv 64 (page_round_up_Z (bv_unsigned (r + w)) + page_size
                          - bv_unsigned r)));
      [rewrite Hu by lia; lia | exact Hfree].
  - apply (region_free_prefix res r g
             (Z_to_bv 64 (page_round_up_Z (bv_unsigned (r + w)) + page_size
                          - bv_unsigned r)));
      [rewrite HgU, Hu by lia; lia | exact Hfree].
Qed.

(* ========================================================================= *)
(* Two-node brk resolution-set algebra: a binary that queries the break      *)
(* (req = 0), then grows it by [t] bytes (req = brk + t), taking the         *)
(* failure exit ([([], 4)]) on either an unusable query resolution or a      *)
(* refused/wrapping grow, and the success buffers [bufs] otherwise.  Only    *)
(* the growth amount [t] and the success buffers [bufs] differ per binary.   *)
(* [t = 0] is handled explicitly (re-requesting the current break can never  *)
(* fail), so every binary can use this algebra whether or not its growth     *)
(* amount is provably positive.                                              *)
(*                                                                           *)
(* [t] is a [word]; the "wrap" arm of [T1] and the no-wrap bound of          *)
(* [growable] are stated in [Z] over [bv_unsigned r + bv_unsigned t].        *)
(* ========================================================================= *)

(** Can the break grow from [r] by [t] bytes, against reservation list
    [reserved], grant top [top] (the run's [State.alloc_top]) and
    allocation budget [lim] ([State.vm_limit] of a fresh ledger: no live
    grants yet, so the [t] added bytes must fit the whole budget)?  The
    free region is the installed pages plus the one above them, as in
    [Mmap.brk_grow_ok].  [t = 0] (re-requesting the current break) is
    trivially growable regardless of the top/free-region/budget check. *)
Definition growable (reserved : list (word * word)) (lim top : Z) (t r : word)
    : Prop :=
  r <> Z_to_bv 64 0 /\ (bv_unsigned r + bv_unsigned t < 2 ^ 64)%Z /\
  (t = Z_to_bv 64 0 \/
   (((if (page_round_up_Z (bv_unsigned r)
          <? page_round_up_Z (bv_unsigned r + bv_unsigned t))%Z
      then (page_round_up_Z (bv_unsigned r + bv_unsigned t)
            <=? top)%Z
           && region_free reserved
                (Z_to_bv 64 (page_round_up_Z (bv_unsigned r)))
                (Z_to_bv 64 (page_round_up_Z
                               (bv_unsigned r + bv_unsigned t)
                              + page_size - page_round_up_Z (bv_unsigned r)))
      else true)
     && (Z.max 0 (page_round_up_Z (bv_unsigned r + bv_unsigned t)
                  - page_round_up_Z (bv_unsigned r)) <=? lim)%Z)%bool = true)).

(** Branch outcome set after the FIRST brk resolved to [r].  The exit-4
    element is present iff a failing continuation exists: [r = 0],
    address wraparound, or ([t <> 0] and the kernel may keep the old
    break at the second brk). *)
Definition T1 (reserved : list (word * word)) (lim top : Z) (t : word)
    (bufs : list (list byte))
    (r : word) : (list (list byte) * word) -> Prop :=
  fun o => (o = ([], Z_to_bv 64 4)
            /\ (r = Z_to_bv 64 0
                \/ (2 ^ 64 <= bv_unsigned r + bv_unsigned t)%Z
                \/ t <> Z_to_bv 64 0))
        \/ (growable reserved lim top t r /\ o = (bufs, Z_to_bv 64 0)).

(** Branch outcome set after the SECOND brk resolved to [r2]. *)
Definition T2 (want : word) (bufs : list (list byte)) (r2 : word)
    : (list (list byte) * word) -> Prop :=
  fun o => (r2 = want /\ o = (bufs, Z_to_bv 64 0))
        \/ (r2 <> want /\ o = ([], Z_to_bv 64 4)).

(** [brk_r_ok] at the FIRST query (req = 0) on an UNESTABLISHED break
    with [brk(0)] (musl/glibc [sbrk(0)]) — which is DETERMINISTIC: the
    kernel reports the break, established at [execve] (the quantified
    ASLR base [Run.mi_init_brk]). *)
Lemma brk_r_ok_query_iff : forall h r,
  brk_r_ok h (Z_to_bv 64 0) r <-> r = vm_brk h.
Proof using . ltac2:(PinC.pin_clear []).
  intros h r. unfold brk_r_ok, LinuxProcessSem.Sys.Mm.Mmap.brk_r_ok.
  cbv [vm_model mkModel m_vmmaps m_vm]. cbv zeta.
  unfold w_is0. rewrite bv_eqb_refl. cbn [orb].
  apply bv_eqb_eq.
Qed.

(** [reserved_top] bounds every reservation from above — the shape the
    ASLR-base bound [Run.valid_brk] hands a [region_free_above]-style
    argument. *)
Lemma reserved_top_above : forall reserved (r : Z),
  (reserved_top reserved <= r)%Z ->
  Forall (fun p : word * word =>
            (bv_unsigned (fst p) + bv_unsigned (snd p) <= r)%Z) reserved.
Proof using . ltac2:(PinC.pin_clear []).
  induction reserved as [|[a sz] l IH]; intros r Hr; cbn [reserved_top] in *.
  - constructor.
  - constructor; [cbn [fst snd]; lia | apply IH; lia].
Qed.

(** A region at or above the image top is free of every reservation. *)
Lemma region_free_above_top : forall reserved (lo n : word),
  (reserved_top reserved <= bv_unsigned lo)%Z ->
  region_free reserved lo n = true.
Proof using . ltac2:(PinC.pin_clear []).
  induction reserved as [|[a sz] l IH]; intros lo n Hr;
    cbn [reserved_top] in *; [reflexivity|].
  cbn [region_free]. unfold iv_overlap.
  assert (E : (bv_unsigned lo <? bv_unsigned a + bv_unsigned sz)%Z = false)
    by (apply Z.ltb_ge; lia).
  rewrite E. cbn [andb negb]. apply IH. lia.
Qed.

(** A region entirely above every reservation is free. *)
Lemma region_free_above : forall (l : list (word * word)) (lo n : word),
  Forall (fun p => (bv_unsigned (fst p) + bv_unsigned (snd p)
                    <= bv_unsigned lo)%Z) l ->
  region_free l lo n = true.
Proof using . ltac2:(PinC.pin_clear []).
  induction l as [|[a sz] l IH]; intros lo n Hf; [reflexivity|].
  inversion Hf as [|? ? Ha Hl]; subst. cbn [fst snd] in Ha.
  cbn [region_free]. unfold iv_overlap.
  assert (E : (bv_unsigned lo <? bv_unsigned a + bv_unsigned sz)%Z = false)
    by (apply Z.ltb_ge; lia).
  rewrite E. cbn [andb negb]. apply IH. exact Hl.
Qed.

(** A region entirely below every reservation is free. *)
Lemma region_free_below : forall (l : list (word * word)) (lo n : word),
  Forall (fun p => (bv_unsigned lo + bv_unsigned n
                    <= bv_unsigned (fst p))%Z) l ->
  region_free l lo n = true.
Proof using . ltac2:(PinC.pin_clear []).
  induction l as [|[a sz] l IH]; intros lo n Hf; [reflexivity|].
  inversion Hf as [|? ? Ha Hl]; subst. cbn [fst snd] in Ha.
  cbn [region_free]. unfold iv_overlap.
  assert (E : (bv_unsigned a <? bv_unsigned lo + bv_unsigned n)%Z = false)
    by (apply Z.ltb_ge; lia).
  rewrite E, andb_false_r. cbn [negb andb]. apply IH. exact Hl.
Qed.

(** The ceiling and free-region test of [growable]'s second disjunct,
    beside a budget test on the RAW growth [t <= lim], for the shape every
    example grow site has: a page-aligned established break [r] sitting
    above every reservation, grown by a positive [t] that fits under both
    the physical ceiling and the budget.  The budget conjunct here is not
    [growable]'s: [growable] tests the page-rounded growth
    [Z.max 0 (page_round_up_Z (r + t) - page_round_up_Z r) <= lim], so
    this lemma does not discharge [growable]; [growable_aligned_grow_rounded]
    below does.  On a page-aligned [r] the rounded interval starts at [r]
    itself, so the whole free-region check reduces to
    [region_free_above_top].  All five hypotheses are what a grow site
    already holds — alignment and the reservation-top bound from its
    initial-state facts, the rest from its own arithmetic on [t].  The
    ceiling bound is stated on [r + t + page_size - 1], the largest value
    the rounding can reach, so a site never has to reason about
    [page_round_up_Z] itself. *)
Lemma growable_aligned_grow : forall reserved lim top (t r : word),
  (bv_unsigned r mod page_size = 0)%Z ->
  (reserved_top reserved <= bv_unsigned r)%Z ->
  (0 < bv_unsigned t)%Z ->
  (bv_unsigned r + bv_unsigned t + page_size - 1 <= top)%Z ->
  (bv_unsigned t <= lim)%Z ->
  ((if (page_round_up_Z (bv_unsigned r)
        <? page_round_up_Z (bv_unsigned r + bv_unsigned t))%Z
    then (page_round_up_Z (bv_unsigned r + bv_unsigned t)
          <=? top)%Z
         && region_free reserved
              (Z_to_bv 64 (page_round_up_Z (bv_unsigned r)))
              (Z_to_bv 64 (page_round_up_Z
                             (bv_unsigned r + bv_unsigned t)
                            + page_size - page_round_up_Z (bv_unsigned r)))
    else true)
   && (bv_unsigned t <=? lim)%Z)%bool = true.
Proof using . ltac2:(PinC.pin_clear []).
  intros reserved lim top t r Halign Htop Hpos Hceil Hlim.
  pose proof (proj1 (u64_range r)) as Hr0.
  rewrite (page_round_up_Z_aligned (bv_unsigned r)); [|lia|exact Halign].
  assert (Hru := page_round_up_Z_bounds
    (bv_unsigned r + bv_unsigned t) ltac:(lia)).
  assert (Hltpage :
    (bv_unsigned r < page_round_up_Z (bv_unsigned r + bv_unsigned t))%Z)
    by lia.
  rewrite (proj2 (Z.ltb_lt _ _) Hltpage).
  apply andb_true_iff. split; [apply andb_true_iff; split|].
  - apply Z.leb_le. lia.
  - rewrite Z_to_bv_bv_unsigned. apply region_free_above_top. exact Htop.
  - apply Z.leb_le. exact Hlim.
Qed.

(** The page-rounded disjunct of [growable], exactly as [growable] states
    it, for the same grow-site shape as [growable_aligned_grow]: the
    budget hypothesis is [growable]'s own page-rounded test. *)
Lemma growable_aligned_grow_rounded : forall reserved lim top (t r : word),
  (bv_unsigned r mod page_size = 0)%Z ->
  (reserved_top reserved <= bv_unsigned r)%Z ->
  (0 < bv_unsigned t)%Z ->
  (bv_unsigned r + bv_unsigned t + page_size - 1 <= top)%Z ->
  (Z.max 0 (page_round_up_Z (bv_unsigned r + bv_unsigned t)
            - page_round_up_Z (bv_unsigned r)) <= lim)%Z ->
  ((if (page_round_up_Z (bv_unsigned r)
        <? page_round_up_Z (bv_unsigned r + bv_unsigned t))%Z
    then (page_round_up_Z (bv_unsigned r + bv_unsigned t)
          <=? top)%Z
         && region_free reserved
              (Z_to_bv 64 (page_round_up_Z (bv_unsigned r)))
              (Z_to_bv 64 (page_round_up_Z
                             (bv_unsigned r + bv_unsigned t)
                            + page_size - page_round_up_Z (bv_unsigned r)))
    else true)
   && (Z.max 0 (page_round_up_Z (bv_unsigned r + bv_unsigned t)
                - page_round_up_Z (bv_unsigned r)) <=? lim)%Z)%bool = true.
Proof using . ltac2:(PinC.pin_clear []).
  intros reserved lim top t r Halign Htop Hpos Hceil Hlim.
  apply andb_true_iff. split.
  - pose proof (growable_aligned_grow reserved
                  (bv_unsigned t) top t r Halign Htop Hpos Hceil
                  (Z.le_refl _)) as Hg.
    apply andb_true_iff in Hg as [Hg _]. exact Hg.
  - apply Z.leb_le. exact Hlim.
Qed.

Lemma brk_aslr_max_val : brk_aslr_max = 1073741824%Z.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

(** The model after a brk(0) QUERY is unchanged modulo re-tagging the
    break: the resolution is the current break, nothing is granted or
    freed.  (Normalizes the stuck [brk_maps_next] guard once the
    resolution is known to BE the break.) *)
Lemma brk_model_next_query : forall h r,
  r = vm_brk h ->
  brk_model_next h (Z_to_bv 64 0) r
  = mkVmMapsFull (vm_reserved h) (vm_maps h) (vm_noaccess h)
      (vm_start_brk h) r (vm_limit h) (vm_mmap_base h) (vm_init_sp h).
Proof using . ltac2:(PinC.pin_clear []).
  intros h r ->. unfold brk_model_next, brk_maps_next.
  rewrite Z.ltb_irrefl, andb_false_r.
  rewrite brk_grants_query, brk_unmaps_keep. reflexivity.
Qed.

Lemma brk_model_query : forall r m,
  r = vm_brk (m_vmmaps m) ->
  brk_model (Z_to_bv 64 0) r m
  = with_vmmaps
      (mkVmMapsFull (vm_reserved (m_vmmaps m)) (vm_maps (m_vmmaps m))
        (vm_noaccess (m_vmmaps m)) (vm_start_brk (m_vmmaps m)) r
        (vm_limit (m_vmmaps m)) (vm_mmap_base (m_vmmaps m))
        (vm_init_sp (m_vmmaps m))) m.
Proof using . ltac2:(PinC.pin_clear []).
  intros r m ->. unfold brk_model, with_brk_next. cbv zeta.
  rewrite brk_unmaps_keep. cbn [forget_vm_ranges].
  rewrite brk_model_next_query by reflexivity. reflexivity.
Qed.

(** The GROW-node decode: on an established break [r] with heap base
    ([vm_start_brk]) [s], [brk(req)] with [req >= s] (not below Linux's
    [min_brk] = [start_brk]), [req >= r], and [req > 0] resolves to [req]
    (grow) or [r] (kept), gated by [brk_grow_ok] — the query/invalid and
    shrink guards are all excluded. *)
Lemma brk_r_ok_grow_iff : forall reserved lim s r maps noaccess mb sp req r2,
  (0 < bv_unsigned req)%Z ->
  (bv_unsigned s <= bv_unsigned req)%Z ->
  (bv_unsigned r <= bv_unsigned req)%Z ->
  (brk_r_ok (mkVmMapsFull reserved maps noaccess s r lim mb sp) req r2 <->
   (r2 = req \/ r2 = r)
   /\ brk_grow_ok (mkVmMapsFull reserved maps noaccess s r lim mb sp) req r2 = true).
Proof using . ltac2:(PinC.pin_clear []).
  intros reserved lim s r maps noaccess mb sp req r2 Hpos Hs Hreq.
  unfold brk_r_ok, LinuxProcessSem.Sys.Mm.Mmap.brk_r_ok.
  cbv [vm_model mkModel m_vmmaps m_vm]. cbv zeta.
  assert (E0 : w_is0 req = false).
  { unfold w_is0, bv_eqb.
    change (bv_unsigned (Z_to_bv 64 0)) with 0%Z.
    apply Z.eqb_neq. lia. }
  rewrite E0.
  assert (Hmin : (bv_unsigned req <?
                   bv_unsigned (min_brk (mkVmMapsFull reserved maps noaccess s r lim mb sp)))%Z
                 = false).
  { apply Z.ltb_ge. unfold min_brk. cbn [vm_start_brk]. lia. }
  cbn [vmst_maps]. rewrite Hmin. cbn [orb vm_brk].
  rewrite (proj2 (Z.ltb_ge (bv_unsigned req) (bv_unsigned r)) ltac:(lia)).
  rewrite andb_true_iff, orb_true_iff, !bv_eqb_eq. tauto.
Qed.

(** The ledger is spelled with a free [sp] (and a base nothing reads)
    because [brk_grow_ok] compares against [State.alloc_top] of the
    ledger it is handed: the [top] the set algebra was stated at has to
    be THAT ledger's, [bv_unsigned sp - stack_max_size]. *)
Lemma T1_iff_T2 : forall reserved lim s (mb sp : word) t bufs r,
  r <> Z_to_bv 64 0 -> (bv_unsigned s <= bv_unsigned r)%Z ->
  (bv_unsigned r + bv_unsigned t < 2 ^ 64)%Z ->
  forall o, T1 reserved lim (bv_unsigned sp - stack_max_size) t bufs r o <->
    (exists r2, brk_r_ok (mkVmMapsFull reserved [] [] s r lim mb sp) (r + t) r2
                /\ T2 (r + t) bufs r2 o).
Proof using . ltac2:(PinC.pin_clear []).
  intros reserved lim s mb sp t bufs r Hr0 Hs Hnw o.
  pose proof (u64_range r) as Hur. pose proof (u64_range t) as Hut.
  pose proof (word_neq0_unsigned r Hr0) as Hur0.
  assert (Huadd : bv_unsigned (r + t) = (bv_unsigned r + bv_unsigned t)%Z)
    by (apply u_add_small; exact Hnw).
  assert (Hwant0 : r + t <> Z_to_bv 64 0).
  { intro He. apply (f_equal bv_unsigned) in He.
    rewrite Huadd in He.
    change (bv_unsigned (Z_to_bv 64 0)) with 0%Z in He. lia. }
  assert (Bridge : forall r2,
             brk_r_ok (mkVmMapsFull reserved [] [] s r lim mb sp) (r + t) r2 <->
             (r2 = r + t \/ r2 = r)
             /\ brk_grow_ok (mkVmMapsFull reserved [] [] s r lim mb sp) (r + t) r2
                = true)
    by (intro r2; apply brk_r_ok_grow_iff with (maps := []) (noaccess := []); lia).
  split.
  - intros [[-> Hcase] | [Hg ->]].
    + (* exit 4: failure resolution r2 = r, which exists iff t <> 0 *)
      assert (Ht0 : t <> Z_to_bv 64 0)
        by (destruct Hcase as [Hc | [Hc | Hc]]; [congruence | lia | exact Hc]).
      pose proof (word_neq0_unsigned t Ht0) as Hut0.
      exists r. split.
      * apply Bridge. split; [right; reflexivity|].
        exact (brk_grow_ok_keep (mkVmMapsFull reserved [] [] s r lim mb sp) (r + t)).
      * right. split; [| reflexivity].
        intro He. apply (f_equal bv_unsigned) in He.
        rewrite Huadd in He. lia.
    + (* success: r2 = want *)
      destruct Hg as (_ & _ & Hb).
      exists (r + t). split.
      * apply Bridge. split; [left; reflexivity|].
        destruct (Z.eq_dec (bv_unsigned t) 0) as [Hz | Hz].
        { assert (Ht0 : t = Z_to_bv 64 0)
            by (apply bv_eq; rewrite Hz; reflexivity).
          rewrite Ht0, word_add_0_r.
          exact (brk_grow_ok_keep (mkVmMapsFull reserved [] [] s r lim mb sp) r). }
        destruct Hb as [Hb | Hb];
          [exfalso; apply Hz; rewrite Hb; reflexivity |].
        rewrite brk_grow_ok_grow;
          cbn [vm_brk vm_reserved vm_maps vm_limit vm_live_bytes live_bytes];
          [| exact Hwant0 | lia | lia].
        unfold brk_grow_bytes. cbn [vm_brk].
        rewrite app_nil_r, Huadd, Z.add_0_l.
        exact Hb.
      * left. split; reflexivity.
  - intros (r2 & Hrok & Hb).
    apply Bridge in Hrok. destruct Hrok as (Hcase & Hgrow).
    destruct Hb as [[-> ->] | [Hne ->]].
    + (* success resolution *)
      right. split; [| reflexivity].
      split; [exact Hr0 | split; [exact Hnw |]].
      destruct (Z.eq_dec (bv_unsigned t) 0) as [Hz | Hz];
        [left; apply bv_eq; rewrite Hz; reflexivity | right].
      rewrite brk_grow_ok_grow in Hgrow;
        cbn [vm_brk vm_reserved vm_maps vm_limit vm_live_bytes live_bytes] in *;
        [| exact Hwant0 | lia | lia].
      unfold brk_grow_bytes in Hgrow. cbn [vm_brk] in Hgrow.
      rewrite app_nil_r, Huadd, Z.add_0_l in Hgrow.
      exact Hgrow.
    + (* failure resolution: r2 = r, and t <> 0 or r2 = want *)
      left. split; [reflexivity |].
      right. right.
      intro Ht0. subst t.
      rewrite word_add_0_r in Hne, Hcase.
      destruct Hcase as [Hc | Hc]; exact (Hne Hc).
Qed.

Lemma T2_fail_iff : forall want bufs r2,
  r2 <> want -> forall o, T2 want bufs r2 o <-> o = ([], Z_to_bv 64 4).
Proof using . ltac2:(PinC.pin_clear []).
  intros want bufs r2 Hne o. unfold T2. tauto.
Qed.

Lemma T2_succ_iff : forall want bufs o,
  T2 want bufs want o <-> o = (bufs, Z_to_bv 64 0).
Proof using . ltac2:(PinC.pin_clear []).
  intros want bufs o. unfold T2. tauto.
Qed.

(* ========================================================================= *)
(* to_outcomes: the exact outcome set of a brk-branching run.                *)
(* ========================================================================= *)

Section WithSegs.
Variable segs : list Segment.

Inductive to_outcomes : machine_state -> Model -> ((list (list byte) * word) -> Prop) -> Prop :=
| tou_wexit : forall ms model bufs code (U : (list (list byte) * word) -> Prop),
    fd1chan model ->
    to_wallexit segs (Z_to_bv 64 1) bufs code ms ->
    bufs_modeled bufs ->
    (forall o, U o <-> o = (bufs, code)) ->
    to_outcomes ms model U
| tou_step : forall ms ms' model U,
    ms_svc_pending ms = None ->
    RiscvSemantics.step segs ms = MachineOk ms' ->
    to_outcomes ms' model U ->
    to_outcomes ms model U
| tou_brk : forall ms model x8
    (T : SyscallEffect -> Model -> (list (list byte) * word) -> Prop)
    (U : (list (list byte) * word) -> Prop),
    ms_svc_pending ms = Some x8 ->
    bv_unsigned x8 = 214%Z ->
    (forall eff model' evs,
       syscall_spec (sys_input segs ms x8) model (Ok eff model' evs) ->
       to_outcomes (advance_past_svc (apply_effect ms eff)) model' (T eff model')) ->
    (forall o, U o <->
       (exists eff model' evs,
          syscall_spec (sys_input segs ms x8) model (Ok eff model' evs)
          /\ T eff model' o)) ->
    to_outcomes ms model U.

(** Prepend a deterministic instruction run. *)
Lemma tou_msteps : forall ms ms' model U,
  msteps segs ms ms' -> to_outcomes ms' model U -> to_outcomes ms model U.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' model U H; induction H; [auto|].
  intro Ht. eapply tou_step; eauto.
Qed.

(** Forgetting VM ranges preserves the non-VM state and cannot introduce
    sparse mappings. *)
Lemma forget_vm_ranges_frame : forall ranges model,
  m_halted (forget_vm_ranges ranges model) = m_halted model /\
  m_fs (forget_vm_ranges ranges model) = m_fs model /\
  m_fds (forget_vm_ranges ranges model) = m_fds model /\
  (m_vm_lazy model = [] -> m_vm_lazy (forget_vm_ranges ranges model) = []).
Proof using . ltac2:(PinC.pin_clear []).
  induction ranges as [|[a n] ranges IH]; intros model; cbn [forget_vm_ranges].
  - auto.
  - specialize (IH (vm_forget_range (bv_unsigned a)
      (bv_unsigned a + bv_unsigned n) model)).
    destruct IH as (Hhalt & Hfs & Hfds & Hlazy).
    unfold vm_forget_range, with_vm_backing in Hhalt, Hfs, Hfds, Hlazy.
    cbn [m_halted m_fs m_fds m_vm_lazy] in Hhalt, Hfs, Hfds, Hlazy.
    repeat split; try assumption.
    intro Hempty. apply Hlazy. rewrite Hempty. reflexivity.
Qed.

(** brk transitions keep the model running and the fs/fds untouched.  Starting
    from an eager-only model, lifecycle cleanup also leaves no lazy mappings. *)
Lemma brk_step_shape : forall ms x8 model eff model' evs,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  bv_unsigned x8 = 214%Z ->
  syscall_spec (sys_input segs ms x8) model (Ok eff model' evs) ->
  evs = [] /\ m_halted model' = None /\ m_fs model' = m_fs model
  /\ m_fds model' = m_fds model
  /\ m_vm_lazy model' = m_vm_lazy model.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms x8 model eff model' evs Hh Hlazy Hno Hs.
  apply (brk_ok_iff segs ms x8 model eff model' evs Hno) in Hs.
  destruct Hs as (_ & -> & _ & ->).
  unfold brk_model, with_brk_next. cbv zeta.
  destruct (forget_vm_ranges_frame
    (brk_unmaps (eff_ret eff) (vm_brk (m_vmmaps model)))
    (with_vmmaps
      (brk_model_next (m_vmmaps model) (ms_gpr ms 0) (eff_ret eff)) model))
    as (Hhalt & Hfs & Hfds & Hlazy').
  repeat split.
  - rewrite Hhalt. unfold with_vmmaps. cbn [m_halted]. exact Hh.
  - rewrite Hfs. unfold with_vmmaps. reflexivity.
  - rewrite Hfds. unfold with_vmmaps. reflexivity.
  - rewrite Hlazy. apply Hlazy'.
    unfold with_vmmaps. cbn [m_vm_lazy]. exact Hlazy.
Qed.

(** One-step inversion at a brk ecall. *)
Lemma sstep_brk_inv : forall ms model x8 evs st,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 214%Z ->
  sstep segs (mkCfg ms model) evs st ->
  exists eff model',
    syscall_spec (sys_input segs ms x8) model (Ok eff model' []) /\
    evs = [] /\
    st = SNext (mkCfg (advance_past_svc (apply_effect ms eff)) model').
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 evs st Hh Hlazy Hsvc Hno Hss.
  inversion Hss; subst; try congruence.
  - (* sstep_syscall *)
    assert (Hx : x0 = x8) by congruence; subst x0.
    destruct (brk_step_shape ms x8 model eff model' evs Hh Hlazy Hno H3)
      as (He & _ & _ & _ & Hlazy').
    subst evs.
    rewrite (materialize_model_accesses_no_lazy _ _
      (eq_trans Hlazy' Hlazy)) in H7.
    inversion H7; subst model''.
    exists eff, model'; auto.
  - (* sstep_syscall_materialization_fault: no lazy range can fault *)
    exfalso.
    match goal with
    | Hspec : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      Hmat : materialize_model_accesses ?model' _ = None |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (brk_step_shape ms x8 model eff model' evs0 Hh Hlazy Hno Hspec)
        as (He & _ & _ & _ & Hlazy'); subst evs0;
      rewrite (materialize_model_accesses_no_lazy _ _ (eq_trans Hlazy' Hlazy)) in Hmat;
      discriminate
    end.
  - (* sstep_exit: brk cannot halt the model *)
    exfalso.
    match goal with
    | Hsvc' : ms_svc_pending ms = Some ?x,
      Hspec : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      Hhalt : m_halted ?model' = Some ?code |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (brk_step_shape ms x8 model eff model' evs0 Hh Hlazy Hno Hspec) as (_ & Hm & _ & _);
      congruence
    end.
  - (* sstep_killed: brk cannot kill it either *)
    exfalso.
    match goal with
    | Hsvc' : ms_svc_pending ms = Some ?x,
      Hspec : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      Hkill : m_killed ?model' = Some ?sig |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (brk_step_shape ms x8 model eff model' evs0 Hh Hlazy Hno Hspec) as (_ & Hm & _ & _);
      assert (Hhn : m_halted model' = None) by congruence;
      rewrite (m_killed_of_m_halted_none _ Hhn) in Hkill; discriminate
    end.
  - (* sstep_syscall_unmodeled *)
    exfalso.
    match goal with
    | Hsvc' : ms_svc_pending ms = Some ?x,
      Hspec : syscall_spec (sys_input segs ms ?x) model Unmodeled |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      exact (brk_no_unmodeled segs ms x8 model Hno Hspec)
    end.
Qed.

(* ------------------------------------------------------------------------- *)
(* Trace characterization.                                                    *)
(* ------------------------------------------------------------------------- *)

Definition outcome_trace (fs : Fs.Fs) (o : list (list byte) * word) : list event :=
  wevents (fst o) ++ [ExitEv (snd o) fs].

(** The omni reading of a brk-branching run: every execution ends by
    halting with one of the outcomes, having emitted exactly that
    outcome's trace.  One induction over [to_outcomes]; the leaves are
    [WallSim.to_wallexit_exec], the brk node's successors are exactly the
    admissible resolutions ([sstep_brk_inv]). *)
Definition outcomes_post (fs : Fs.Fs) (U : (list (list byte) * word) -> Prop) : post :=
  fun tr o => exists out, U out /\ tr = outcome_trace fs out /\ exits_with (snd out) tr o.

Lemma to_outcomes_exec : forall ms model U,
  to_outcomes ms model U ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  OmniRun.exec segs (mkCfg ms model) (outcomes_post (m_fs model) U).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model U Hto.
  induction Hto as
    [ ms model bufs code U Hfd Hte Hbm HU
    | ms ms' model U Hsvc Hstep Hto IH
    | ms model x8 T U Hsvc Hno Hcont IH HU ];
    intros Hh Hlazy.
  - (* tou_wexit *)
    eapply exec_conseq;
      [exact (to_wallexit_exec segs (Z_to_bv 64 1) (Z_to_bv 64 1) fd32_1 bufs code ms model
                Hh Hlazy (fd1chan_fdchan model Hfd) Hbm Hte) |].
    intros tr o (Heq & Hx). exists (bufs, code).
    split; [apply HU; reflexivity |].
    split; [unfold outcome_trace; cbn [fst snd]; rewrite <- wevents_ch_fd1; exact Heq |].
    cbn [snd]. exact Hx.
  - (* tou_step *)
    apply (exec_step_only segs _ _ [] (mkCfg ms' model)).
    + apply (sstep_instr segs ms model ms' model); [exact Hh | exact Hsvc |].
      rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
    + intros evs st Hss. exact (sstep_instr_inv segs ms model ms' evs st Hlazy Hsvc Hstep Hss).
    + eapply exec_conseq; [exact (IH Hh Hlazy) |]. intros tr o H. cbn [app]. exact H.
  - (* tou_brk: every admissible resolution is a successor *)
    apply exec_step; [exact Hh | | |].
    + destruct (brk_receptive segs ms x8 model Hno) as (eff & model' & Hspec).
      destruct (brk_step_shape ms x8 model eff model' [] Hh Hlazy Hno Hspec)
        as (_ & Hh' & _ & _ & Hlazy').
      eexists; eexists.
      apply (sstep_syscall segs ms model x8 eff model' model' []); try assumption.
      rewrite (materialize_model_accesses_no_lazy _ _ (eq_trans Hlazy' Hlazy)). reflexivity.
    + intros evs Hss.
      destruct (sstep_brk_inv ms model x8 evs SError Hh Hlazy Hsvc Hno Hss)
        as (eff & model' & _ & _ & Habs). discriminate Habs.
    + intros evs c' Hss.
      destruct (sstep_brk_inv ms model x8 evs (SNext c') Hh Hlazy Hsvc Hno Hss)
        as (eff & model' & Hspec & -> & Hc'). injection Hc' as ->.
      destruct (brk_step_shape ms x8 model eff model' [] Hh Hlazy Hno Hspec)
        as (_ & Hh' & Hfs & _ & Hlazy').
      eapply exec_conseq; [exact (IH eff model' [] Hspec Hh' (eq_trans Hlazy' Hlazy)) |].
      intros tr o (out & Hout & Heq & Hx). exists out.
      split; [apply HU; exists eff, model', []; split; [exact Hspec | exact Hout] |].
      split; [| exact Hx].
      cbn [app]. unfold outcome_trace in Heq |- *. rewrite Hfs in Heq. exact Heq.
Qed.

(** Bites: the judgment names the outcome, so a different reading of the
    same run is refuted — no exit code outside the outcome set, and no
    silence. *)
Lemma to_outcomes_no_other_exit : forall ms model U,
  to_outcomes ms model U -> m_halted model = None -> m_vm_lazy model = [] ->
  forall code', (forall o, U o -> snd o <> code') ->
  ~ OmniRun.exec segs (mkCfg ms model) (exits_with code').
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model U Hto Hh Hlazy code' Hne Hex.
  destruct (exec_realizes _ _ _ (to_outcomes_exec ms model U Hto Hh Hlazy))
    as (tr & [c' | c'] & Hm & (out & Hout & _ & Hx)); [| destruct Hx].
  pose proof (exec_sound _ _ _ Hex _ _ Hm) as Hx'.
  cbn [exits_with] in Hx, Hx'. destruct Hx as (Hx & _). destruct Hx' as (Hx' & _).
  rewrite Hx in Hx'. injection Hx' as Hx'.
  exact (Hne out Hout Hx').
Qed.

Lemma to_outcomes_not_silent : forall ms model U,
  to_outcomes ms model U -> m_halted model = None -> m_vm_lazy model = [] ->
  ~ cosafe segs (mkCfg ms model) (fun tr => tr = []).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model U Hto Hh Hlazy Hc.
  destruct (exec_realizes _ _ _ (to_outcomes_exec ms model U Hto Hh Hlazy))
    as (tr & [c' | c'] & Hm & (out & _ & Heq & Hx)); [| destruct Hx].
  destruct (mexec_halt_star _ _ _ _ Hm c' eq_refl) as (Hstar & _).
  pose proof (cosafe_star _ _ _ _ _ Hc Hstar) as Hnil.
  subst tr. unfold outcome_trace in Hnil.
  destruct (wevents (fst out)); discriminate Hnil.
Qed.

Lemma to_outcomes_star_only : forall ms model U,
  to_outcomes ms model U ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  forall tr c, star segs (mkCfg ms model) tr c ->
    exists o, U o /\ is_prefix tr (outcome_trace (m_fs model) o).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model U Hto Hh Hlazy tr c Hstar.
  destruct (exec_realizes _ _ _ (exec_star _ _ _ _ _ (to_outcomes_exec ms model U Hto Hh Hlazy) Hstar))
    as (tr' & o & _ & (out & Hout & Heq & _)).
  exists out. split; [exact Hout |]. rewrite <- Heq. apply is_prefix_app.
Qed.

Lemma to_outcomes_star_admits : forall ms model U,
  to_outcomes ms model U ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  forall o, U o ->
    exists c, star segs (mkCfg ms model) (outcome_trace (m_fs model) o) c.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model U Hto.
  induction Hto as
    [ ms model bufs code U Hfd Hte Hbm HU
    | ms ms' model U Hsvc Hstep Hto IH
    | ms model x8 T U Hsvc Hno Hcont IH HU ];
    intros Hh Hlazy o Ho.
  - (* tou_wexit *)
    apply HU in Ho. subst o.
    unfold outcome_trace; cbn [fst snd].
    rewrite <- wevents_ch_fd1.
    eapply (to_wallexit_star_admits segs (Z_to_bv 64 1) (Z_to_bv 64 1) fd32_1);
      [exact Hh | exact Hlazy | exact (fd1chan_fdchan model Hfd)
      | exact Hbm | exact Hte].
  - (* tou_step *)
    destruct (IH Hh Hlazy o Ho) as [c Hstar].
    exists c.
    replace (outcome_trace (m_fs model) o)
      with ([] ++ outcome_trace (m_fs model) o) by reflexivity.
    eapply star_step; [|exact Hstar].
    apply (sstep_instr segs ms model ms' model); [assumption | assumption |].
    rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
  - (* tou_brk *)
    apply HU in Ho.
    destruct Ho as (eff & model' & evs & Hspec & Ht).
    destruct (brk_step_shape ms x8 model eff model' evs Hh Hlazy Hno Hspec)
      as (Hevs & Hh' & Hfs & _ & Hlazy'). subst evs.
    destruct (IH eff model' [] Hspec Hh' (eq_trans Hlazy' Hlazy) o Ht)
      as [c Hstar].
    exists c.
    replace (outcome_trace (m_fs model) o)
      with ([] ++ outcome_trace (m_fs model') o)
      by (unfold outcome_trace; rewrite Hfs; reflexivity).
    eapply star_step; [|exact Hstar].
    apply (sstep_syscall segs ms model x8 eff model' model' []);
      try assumption.
    rewrite (materialize_model_accesses_no_lazy _ _
      (eq_trans Hlazy' Hlazy)).
    reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* No-error characterization.                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma to_outcomes_no_error : forall ms model U,
  to_outcomes ms model U ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ~ reaches_error segs (mkCfg ms model).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model U Hto Hh Hlazy. apply exec_no_error.
  eapply exec_conseq; [exact (to_outcomes_exec ms model U Hto Hh Hlazy) |].
  intros tr o (out & _ & _ & Hx). exact (exits_with_never_errors _ _ _ Hx).
Qed.

(* ------------------------------------------------------------------------- *)
(* Ergonomic brk node: everything in terms of the resolved break value r.     *)
(* ------------------------------------------------------------------------- *)

(** [tou_brk] specialized to a continuation family indexed by the
    resolved break [r].  Per-binary proofs use this: they receive the
    admissibility facts on [r], the post state written with
    [apply_zeros], and the updated model, and must return the branch
    outcome set [T' r]. *)
Lemma tou_brk_r : forall ms model x8 (T' : word -> (list (list byte) * word) -> Prop) U,
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 214%Z ->
  (forall r,
     brk_resolution_ok model (ms_gpr ms 0) r ->
     to_outcomes
       (advance_past_svc (apply_effect ms
          (mkEffectU r [] (brk_zeros (ms_gpr ms 0) r (vm_brk (m_vmmaps model)))
                          (brk_unmaps r (vm_brk (m_vmmaps model))) [] [])))
       (brk_model (ms_gpr ms 0) r model)
       (T' r)) ->
  (forall o, U o <->
     (exists r, brk_resolution_ok model (ms_gpr ms 0) r /\ T' r o)) ->
  to_outcomes ms model U.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 T' U Hsvc Hno Hcont HU.
  apply (tou_brk ms model x8 (fun eff _ => T' (eff_ret eff)) U);
    [exact Hsvc | exact Hno | |].
  - intros eff model' evs Hspec.
    apply (brk_ok_iff segs ms x8 model eff model' evs Hno) in Hspec.
    destruct Hspec as (Heff & _ & Hok & ->).
    pose proof (Hcont (eff_ret eff) Hok) as H.
    rewrite <- Heff in H. exact H.
  - intro o. rewrite HU. split.
    + intros (r & Hok & Ht).
      exists (mkEffectU r [] (brk_zeros (ms_gpr ms 0) r (vm_brk (m_vmmaps model)))
                            (brk_unmaps r (vm_brk (m_vmmaps model))) [] []),
             (brk_model (ms_gpr ms 0) r model), [].
      split; [apply brk_ok_intro; [exact Hno | exact Hok] | exact Ht].
    + intros (eff & model' & evs & Hspec & Ht).
      apply (brk_ok_iff segs ms x8 model eff model' evs Hno) in Hspec.
      destruct Hspec as (_ & _ & Hok & _).
      exists (eff_ret eff). auto.
Qed.

(** Singleton leaf, ergonomic form. *)
Lemma tou_wexit_eq : forall ms model bufs code,
  fd1chan model ->
  to_wallexit segs (Z_to_bv 64 1) bufs code ms ->
  bufs_modeled bufs ->
  to_outcomes ms model (fun o => o = (bufs, code)).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model bufs code Hfd Hte Hbm.
  apply (tou_wexit ms model bufs code); [exact Hfd | exact Hte | exact Hbm | tauto].
Qed.

(** Rewire the outcome set along an extensional equivalence. *)
Lemma tou_equiv : forall ms model U V,
  to_outcomes ms model U ->
  (forall o, V o <-> U o) ->
  to_outcomes ms model V.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model U V Hto; revert V.
  induction Hto as
    [ ms model bufs code U Hfd Hte Hbm HU
    | ms ms' model U Hsvc Hstep Hto IH
    | ms model x8 T U Hsvc Hno Hcont IH HU ];
    intros V HV.
  - apply (tou_wexit ms model bufs code); [exact Hfd | exact Hte | exact Hbm |].
    intro o. rewrite (HV o). apply HU.
  - eapply tou_step; [exact Hsvc | exact Hstep | apply IH; exact HV].
  - apply (tou_brk ms model x8 T V); [exact Hsvc | exact Hno | |].
    + intros eff model' evs Hspec. exact (Hcont eff model' evs Hspec).
    + intro o. rewrite (HV o). apply HU.
Qed.

End WithSegs.

(* ========================================================================= *)
(* Run-level packaging and the equivalence glue.                             *)
(* ========================================================================= *)

(** The run-level omni judgment of a brk-branching run. *)
Lemma alloc_omni_run : forall segs pc ph sp brk0 mb rnd lim inp U,
  to_outcomes (run_segments segs inp sp mb)
              (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp)
              (with_vdso (Vdso.vdso_run_init (ed_vdso rnd))
                 (init_model (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp lim inp)) U ->
  omni_run (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) inp (outcomes_post (in_fs inp) U).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs pc ph sp brk0 mb rnd lim inp U Hto.
  cbn [omni_run]. unfold init_config.
  exact (to_outcomes_exec (run_segments segs inp sp mb) _ _ U Hto eq_refl eq_refl).
Qed.

Lemma alloc_obs_iff : forall segs pc ph sp brk0 mb rnd lim inp U,
  to_outcomes (run_segments segs inp sp mb)
              (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp)
              (with_vdso (Vdso.vdso_run_init (ed_vdso rnd))
                 (init_model (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp lim inp)) U ->
  forall tr, obs_trace (run_segments segs inp sp mb)
               (init_config (run_segments segs inp sp mb) pc ph sp brk0 mb rnd lim inp) tr
    <-> exists o, U o /\ is_prefix tr (outcome_trace (in_fs inp) o).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs pc ph sp brk0 mb rnd lim inp U Hto tr.
  unfold init_config.
  set (ms := init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp) in *.
  set (m0 := with_vdso (Vdso.vdso_run_init (ed_vdso rnd))
               (init_model (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp lim inp)) in *.
  assert (Hh : m_halted m0 = None) by reflexivity.
  assert (Hlazy : m_vm_lazy m0 = []) by reflexivity.
  assert (Hfs : m_fs m0 = in_fs inp) by reflexivity.
  split.
  - intros (tr' & c & Hstar & Hp).
    destruct (to_outcomes_star_only (run_segments segs inp sp mb) ms _ U Hto Hh Hlazy tr' c Hstar)
      as (o & Ho & Hp').
    exists o. split; [exact Ho|].
    rewrite Hfs in Hp'. eapply is_prefix_trans; eauto.
  - intros (o & Ho & Hp).
    destruct (to_outcomes_star_admits (run_segments segs inp sp mb) ms _ U Hto Hh Hlazy o Ho) as [c Hstar].
    rewrite Hfs in Hstar.
    exists (outcome_trace (in_fs inp) o), c. split; assumption.
Qed.

Lemma alloc_no_error_run : forall segs pc ph sp brk0 mb rnd lim inp U,
  to_outcomes (run_segments segs inp sp mb)
              (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp)
              (with_vdso (Vdso.vdso_run_init (ed_vdso rnd))
                 (init_model (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp lim inp)) U ->
  ~ reaches_error (run_segments segs inp sp mb)
      (init_config (run_segments segs inp sp mb) pc ph sp brk0 mb rnd lim inp).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs pc ph sp brk0 mb rnd lim inp U Hto. apply exec_no_error.
  eapply exec_conseq; [exact (alloc_omni_run segs pc ph sp brk0 mb rnd lim inp U Hto) |].
  intros tr o (out & _ & _ & Hx). exact (exits_with_never_errors _ _ _ Hx).
Qed.

(** The omni equivalence for two brk-allocating binaries with the SAME
    outcome set [U], at the two role budgets. *)
Lemma alloc_omni_strong_equiv :
  forall source_segs rpc rph rsp rbrk rmb rrnd target_segs apc aph asp abrk amb arnd U inp,
  to_outcomes (run_segments source_segs inp rsp rmb)
    (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
    (with_vdso (Vdso.vdso_run_init (ed_vdso rrnd))
       (init_model (segments_reserved (run_segments source_segs inp rsp rmb)) rbrk rmb rsp source_alloc_limit inp)) U ->
  to_outcomes (run_segments target_segs inp asp amb)
    (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
    (with_vdso (Vdso.vdso_run_init (ed_vdso arnd))
       (init_model (segments_reserved (run_segments target_segs inp asp amb)) abrk amb asp target_alloc_limit inp)) U ->
  omni_strong_equiv (mkImage source_segs rpc rph) (mkImage target_segs apc aph)
                    (mkEntry rsp rbrk rmb rrnd) (mkEntry asp abrk amb arnd) inp.
Proof using . ltac2:(PinC.pin_clear []).
  intros source_segs rpc rph rsp rbrk rmb rrnd target_segs apc aph asp abrk amb arnd U inp
    Hsource Htarget.
  split.
  { cbn [img_segments].
    eapply coexec_conseq;
      [apply exec_coexec;
       exact (alloc_omni_run source_segs rpc rph rsp rbrk rmb rrnd source_alloc_limit inp U Hsource) |].
    intros tr o (out & _ & _ & Hx).
    exact (never_errors_covered _ _ _ (exits_with_never_errors _ _ _ Hx)). }
  right. split.
  - apply trace_equiv_iff_omni. intro tr. cbn.
    rewrite (alloc_obs_iff source_segs rpc rph rsp rbrk rmb rrnd source_alloc_limit inp U Hsource tr).
    rewrite (alloc_obs_iff target_segs apc aph asp abrk amb arnd target_alloc_limit inp U Htarget tr).
    reflexivity.
  - apply bh_errors_iff. cbn.
    apply (alloc_no_error_run target_segs apc aph asp abrk amb arnd target_alloc_limit inp U Htarget).
Qed.

(** The [Equivalence]-level equivalence for two brk-allocating binaries
    with the SAME outcome set [U] (each run at ITS quantified break
    base — [U] must be base-independent, which [Run.valid_brk]'s bounds
    give the examples). *)
Lemma alloc_strong_equiv :
  forall source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim
         U inp,
  to_outcomes (run_segments source_segs inp rsp rmb)
    (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
    (with_vdso (Vdso.vdso_run_init (ed_vdso rrnd))
       (init_model (segments_reserved (run_segments source_segs inp rsp rmb)) rbrk rmb rsp rlim inp)) U ->
  to_outcomes (run_segments target_segs inp asp amb)
    (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
    (with_vdso (Vdso.vdso_run_init (ed_vdso arnd))
       (init_model (segments_reserved (run_segments target_segs inp asp amb)) abrk amb asp alim inp)) U ->
  Equivalence.modeled (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
  /\ Equivalence.equiv (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
                       (run (mkImage target_segs apc aph) alim (mkEntry asp abrk amb arnd) inp).
Proof using . ltac2:(PinC.pin_clear []).
  intros source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim
    U inp Hsource Htarget.
  split.
  { apply no_error_run_modeled.
    apply (alloc_no_error_run source_segs rpc rph rsp rbrk rmb rrnd rlim inp U Hsource). }
  right. split.
  - intro tr. cbn.
    rewrite (alloc_obs_iff source_segs rpc rph rsp rbrk rmb rrnd rlim inp U Hsource tr).
    rewrite (alloc_obs_iff target_segs apc aph asp abrk amb arnd alim inp U Htarget tr).
    reflexivity.
  - cbn. apply (alloc_no_error_run target_segs apc aph asp abrk amb arnd alim inp U Htarget).
Qed.
End WithFP1.
End AllocSim.

Module MmapSim.
(** * MmapSim — reusable trace-semantics infrastructure for binaries
      that perform ONE anonymous mmap whose two resolutions (any-errno
      failure / nondeterministically-placed zero-filled grant) lead to two
      deterministic tails: a "failure" tail (writes [bf], exits [cf]) and a
      "success" tail (writes [bs], exits [cs], possibly munmapping the grant
      on the way).

    TRUST BOUNDARY: image-INDEPENDENT proof library (like CatSim).
    Generic over the loaded segments [segs].

    Buffers are [list byte] with [byte = bv 8]; addresses, lengths,
    errnos-as-returns and exit codes are [word = bv 64].  Following the
    ExitSim/CatSim/AllocSim conventions:

    - every syscall-number test is Z-characterized: the pending number
      [x8] satisfies [bv_unsigned x8 = 64/215/222%Z] (write / munmap /
      mmap) instead of pinning a [bv] literal spelling;
    - all no-wrap bookkeeping (page rounding, the allocation-ceiling
      bound, interval disjointness, error-range checks) is in [Z] over
      [bv_unsigned]: [grant_ok] takes the ROUNDED length as a [Z]
      ([page_round_up_Z (bv_unsigned len)]), and only the stored length
      re-enters [word] via the local [page_round_up : word -> word]
      (= [Z_to_bv 64] of the [Z] round-up, matching [Mmap.mmap_spec]);
    - exit codes are masked with [bv_and _ (Z_to_bv 64 255)]; machine
      records carry the [ms_resv := None] field; post-ecall pcs are
      [v_addi pc 4].

    Structure:

    - [twm]: to_wexit extended with a [munmap] rule (for the MODELED
      munmap shape — page-aligned addr, nonzero len, page-rounding
      exactly a recorded mapping ([munmap_args_ok]) — munmap has two
      kinds of outcome, both without events: return 0, drop the mapping
      and unmap the range, or fail with an errno of [munmap_errnos] and
      change nothing; the rule asks for the same buffers and exit code
      after each) and threading the model state (munmap changes [vm_maps]
      but preserves the fd table, the file system and haltedness).
    - [tmw]: a deterministic prefix of instruction steps reaching an mmap
      ecall of the ONE modeled register shape ([mmap_args_ok]), whose
      two families of resolutions each land in a [twm] derivation — the
      SAME [(bf, cf)] for every errno in [mmap_errnos], the SAME
      [(bs, cs)] for every admissible grant address — plus a witness that
      at least one admissible grant address exists.
    - The omni reading: [twm_exec_mut] and [tmw_exec] are ONE judgment
      each ([OmniRun.exec]), from which the trace characterization — the
      observable prefix set of such a run is exactly the prefixes of the
      two candidate traces ([wevents bf ++ ExitEv cf] and
      [wevents bs ++ ExitEv cs]) — and the absence of the explicit error
      transition both follow.
    - [mmap_strong_equiv_te]: two such binaries with the same [(bf, cf)]
      and [(bs, cs)] are observably equivalent; [mmap_omni_strong_equiv_te]
      is the same in the shape of [OmniEquivalence.omni_strong_equiv].

    Also: generic per-instruction step lemmas the mmap examples need
    beyond PropExec and SeqExec (byte stores of arbitrary byte
    values), the [zfill] memory overlay a successful grant produces, the
    [unfill] overlay a munmap leaves behind (the unmapped range reads as
    UNMAPPED, so a later access faults; [Run.apply_effect] uses the same
    [eff_unmaps] ledger for a moved or shrinking mremap), and arithmetic
    helpers ([wbytes_snoc], [v_srli_div], [grant_ok] unpacking). *)

Import Stdlib.NArith.NArith Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import Stdlib.Logic.FunctionalExtensionality.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence
  LinuxProcessSemantics.EquivalenceDefinition.OmniEquivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.LinuxProcessSem.OmniRun.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Mm.Mmap.
Import AsanTraceLemmas_Writes.SimInv AsanTraceLemmas_Writes.ExitSim. Import
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec. Import
  AsanTraceLemmas_Writes.CatSim. Import WalkBasicsAndTraceLemmas_SeqExec.CatExec
  WalkBasicsAndTraceLemmas_SeqExec.SeqExec
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StreamSim
  TraceLemmas_MmapAndAllocSim.AllocSim.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import FOCore.
Import MmapComplete.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.FO.P04.Mmap
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.FO.P04.Mprotect.
Import ListNotations.
Local Ltac Lia.nia ::= nia_of_propexec.
Open Scope bv_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_noncert).
Section WithFP1.
Context {fx : FPState}.

(* ================================================================= *)
(* Extra per-instruction step lemmas                                 *)
(* ================================================================= *)

(* v_srli/step_srli live in PropExec (identical shapes). *)

(** Unsigned-shift-right is division, at the [bv_unsigned] level
    ([x]'s type gives [x < 2^64]; the guard stays [Z]). *)
Lemma v_srli_div : forall (x : word) (sh : Z), (0 <= sh < 64)%Z ->
  bv_unsigned (v_srli x sh) = (bv_unsigned x / 2 ^ sh)%Z.
Proof using . ltac2:(PinC.pin_clear []).
  intros x sh Hsh. unfold v_srli.
  rewrite Z_to_bv_unsigned, bv_wrap64_mod.
  rewrite Z.shiftr_div_pow2 by lia.
  pose proof (u64_range x) as Hx.
  assert (Hp : (0 < 2 ^ sh)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (Hle : (bv_unsigned x / 2 ^ sh <= bv_unsigned x)%Z)
    by (apply Z.div_le_upper_bound; nia).
  assert (H0 : (0 <= bv_unsigned x / 2 ^ sh)%Z) by (apply Z.div_pos; lia).
  apply Z.mod_small. lia.
Qed.

(** Byte store of an ARBITRARY register value.  The stored byte list of
    [Sb] is [word_to_le_bytes 1 v] with no value hypotheses, so this is
    [SeqExec.step_sb] with the stored byte spelled as the canonical
    low-byte [Z_to_bv 8 (bv_unsigned v)] (i.e. [N.land v 255]). *)
Lemma step_sb_any : forall segs regs pc mem rom w (rs1 rs2 : reg) (imm : bv 12),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Store SZ1 rs1 rs2 imm, 4%Z) ->
  RiscvSemantics.store_ok segs mem
    (v_addi (getr regs rs1) (bv_signed imm)) 1%nat = true ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs (v_addi pc 4)
    (wbytes mem (v_addi (getr regs rs1) (bv_signed imm))
            [Z_to_bv 8 (bv_unsigned (getr regs rs2))]) rom).
Proof using fx. ltac2:(PinC.pin_clear [@fx; @segs]).
  intros segs regs pc mem rom w rs1 rs2 imm Hfetch Hecall Hdecode Hok.
  rewrite <- N_to_le_bytes_1_small.
  apply (step_sb segs regs pc mem rom w rs1 rs2 imm); assumption.
Qed.

(** [step_sb_any] with address, value and stored byte pre-normalized.
    ([v]'s type gives [v < 2^64]; the stored-byte hypothesis is over the
    [byte]-level low byte.) *)
Lemma step_sb_at : forall segs regs pc mem rom w (rs1 rs2 : reg) (imm : bv 12)
                          (a v : word) (b : byte),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Store SZ1 rs1 rs2 imm, 4%Z) ->
  v_addi (getr regs rs1) (bv_signed imm) = a ->
  getr regs rs2 = v ->
  Z_to_bv 8 (bv_unsigned v) = b ->
  RiscvSemantics.store_ok segs mem a 1%nat = true ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs (v_addi pc 4) (wbytes mem a [b]) rom).
Proof using fx. ltac2:(PinC.pin_clear [@fx; @segs]).
  intros segs regs pc mem rom w rs1 rs2 imm a v b Hf He Hd Ha Hv Hb Hok.
  rewrite (step_sb_any segs regs pc mem rom w rs1 rs2 imm Hf He Hd).
  - rewrite Ha, Hv, Hb. reflexivity.
  - rewrite Ha. exact Hok.
Qed.

(* Sign lemmas for the [bltz]/[bgtz] branches around a syscall return
   ([c_lts_neg_0]/[c_lts_pos_0]) and the [errno_ret] bounds
   ([errno_ret_range]) live in [PropExec], next to [c_lts_small]. *)

(* ================================================================= *)
(* wbytes: append a byte at the end of an accumulated store run       *)
(* ================================================================= *)

Lemma wbytes_snoc : forall (bs : list byte) (m : word -> option byte)
                           (a : word) (b : byte),
  wbytes m a (bs ++ [b]) = wbytes (wbytes m a bs) (a + nat_to_word (length bs)) [b].
Proof using . ltac2:(PinC.pin_clear []).
  induction bs as [|x bs IH]; intros m a b.
  - cbn [app wbytes length]. rewrite word_add_0. reflexivity.
  - cbn [app wbytes length].
    rewrite IH. f_equal.
    rewrite word1_nat, nat_to_word_add_merge. reflexivity.
Qed.

(* ================================================================= *)
(* The zero-filled grant overlay                                     *)
(* ================================================================= *)

(** The zero-filled grant overlay is the SAME operation as
    [AllocSim.zmem] up to argument order ([zfill a n m = zmem m a n]);
    it is kept here as a thin alias so mmap-side proofs read naturally
    ([zfill addr len mem]).  Coverage is checked in [Z] over unsigned
    values, mirroring [Run.zeros_cover] (grant ranges never wrap). *)
Definition zfill (a n : word) (m : word -> option byte) : word -> option byte :=
  zmem m a n.

Lemma zfill_out : forall a n m (x : word),
  (bv_unsigned x < bv_unsigned a \/ bv_unsigned a + bv_unsigned n <= bv_unsigned x)%Z ->
  zfill a n m x = m x.
Proof using . ltac2:(PinC.pin_clear []). intros a n m x Hx. exact (zmem_out m a n x Hx). Qed.

(** No-overflow hypothesis (inherited from the Bv [rdn_ext]); trivial at call
    sites — the read window sits far below 2^64. *)
Lemma rdn_zfill_out : forall segs a n m (x : word) k,
  (bv_unsigned x + Z.of_nat k <= 2 ^ 64)%Z ->
  (bv_unsigned x + Z.of_nat k <= bv_unsigned a
   \/ bv_unsigned a + bv_unsigned n <= bv_unsigned x)%Z ->
  rdn segs (zfill a n m) x k = rdn segs m x k.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs a n m x k Hnw Hd. exact (rdn_zmem_out segs m a n x k Hnw Hd).
Qed.

(* ================================================================= *)
(* Model transformers for mmap / munmap                              *)
(* ================================================================= *)

(** The post-state of [munmap_spec]'s exact arm: the range cut out of
    both ledgers ([Mmap.mmap_fixed_destroyed_next]) and its sparse
    backing forgotten. *)
Definition munmap_model (addr n : word) (m : Model) : Model :=
  with_mmap_destroyed addr n (mmap_fixed_destroyed_next (m_vmmaps m) addr n) m.

(** A cut that one entry exactly fills, on a ledger whose every other
    entry misses it, removes that entry and nothing else: the form a
    proof that tracks its ledger entry by entry can read [munmap_model]'s
    [vm_maps] in. *)
Lemma iv_subtract_outside : forall (b s : word) lo hi,
  (0 < bv_unsigned s)%Z -> (lo < hi)%Z ->
  (bv_unsigned b + bv_unsigned s <= lo \/ hi <= bv_unsigned b)%Z ->
  iv_subtract b s lo hi = [(b, s)].
Proof using . ltac2:(PinC.pin_clear []).
  intros b s lo hi Hs Hlh Hd. unfold iv_subtract. cbv zeta.
  destruct Hd as [Hd|Hd].
  - rewrite (proj2 (Z.ltb_lt (bv_unsigned b) lo)) by lia.
    rewrite (proj2 (Z.ltb_ge hi (bv_unsigned b + bv_unsigned s))) by lia.
    rewrite Z.min_l by lia. rewrite Z_to_bv_bv_unsigned. reflexivity.
  - rewrite (proj2 (Z.ltb_ge (bv_unsigned b) lo)) by lia.
    rewrite (proj2 (Z.ltb_lt hi (bv_unsigned b + bv_unsigned s))) by lia.
    rewrite Z.max_l by lia.
    replace (bv_unsigned b + bv_unsigned s - bv_unsigned b)%Z
      with (bv_unsigned s) by lia.
    rewrite !Z_to_bv_bv_unsigned. reflexivity.
Qed.

Lemma maps_subtract_exact : forall l (a n : word),
  (0 < bv_unsigned n)%Z ->
  (forall b s, In (b, s) l -> (0 < bv_unsigned s)%Z) ->
  (forall b s, In (b, s) l -> b = a -> s = n) ->
  (forall b s, In (b, s) l -> b <> a ->
     (bv_unsigned b + bv_unsigned s <= bv_unsigned a
      \/ bv_unsigned a + bv_unsigned n <= bv_unsigned b)%Z) ->
  maps_subtract l (bv_unsigned a) (bv_unsigned a + bv_unsigned n)
  = map_remove l a.
Proof using . ltac2:(PinC.pin_clear []).
  induction l as [|[b s] r IH]; intros a n Hn Hpos Hu Hd; [reflexivity|].
  assert (IHr : maps_subtract r (bv_unsigned a) (bv_unsigned a + bv_unsigned n)
                = map_remove r a).
  { apply IH; [exact Hn
              | intros b' s' H; apply (Hpos b' s'); right; exact H
              | intros b' s' H; apply (Hu b' s'); right; exact H
              | intros b' s' H; apply (Hd b' s'); right; exact H]. }
  cbn [maps_subtract]. rewrite IHr.
  unfold map_remove. cbn [List.filter fst]. fold (map_remove r a).
  destruct (bv_eqb b a) eqn:E; cbn [negb].
  - apply bv_eqb_eq in E. subst b.
    rewrite (Hu a s (or_introl eq_refl) eq_refl).
    unfold iv_subtract. cbv zeta.
    rewrite (proj2 (Z.ltb_ge _ _) (Z.le_refl (bv_unsigned a))).
    rewrite (proj2 (Z.ltb_ge _ _) (Z.le_refl (bv_unsigned a + bv_unsigned n))).
    reflexivity.
  - assert (Hne : b <> a) by (intros ->; rewrite bv_eqb_refl in E; discriminate).
    rewrite (iv_subtract_outside b s); [reflexivity | | lia |].
    + exact (Hpos b s (or_introl eq_refl)).
    + exact (Hd b s (or_introl eq_refl) Hne).
Qed.

Definition mmap_model (a n : word) (m : Model) : Model :=
  with_vmmaps (mkVmMapsFull (vm_reserved (m_vmmaps m))
               ((a, n) :: vm_maps (m_vmmaps m))
               (vm_noaccess (m_vmmaps m))
               (vm_start_brk (m_vmmaps m))
               (vm_brk (m_vmmaps m))
               (vm_limit (m_vmmaps m))
               (vm_mmap_base (m_vmmaps m))
               (vm_init_sp (m_vmmaps m))) m.

(** The rounded grant length as a [word] — the value that lands in the
    effect's zero list and the model's [vm_maps] entry.  The bound
    checks always use the un-wrapped [Z] round-up
    [page_round_up_Z (bv_unsigned len)] (a length within a page of 2^64
    must FAIL the ceiling check, not wrap to a small number). *)
Definition page_round_up (len : word) : word :=
  Z_to_bv 64 (page_round_up_Z (bv_unsigned len)).

(** May the kernel grant [a, a+n)?  [n] is the ROUNDED length in [Z] and
    [hint] is the caller's addr argument (a0); matches [Mmap.mmap_spec]'s
    choose / [check_mmap]'s condition, including the allocation-budget
    conjunct ([State.vm_limit]).

    [hint] IS LIVE.  The spec does not admit every free page-aligned
    address: [Mmap.linux_place] names the ONE address Linux v6.18.46
    gives for this ledger, this kernel build and this hint, and
    [Checks.Placement.linux_place_is] is its decision procedure.  That
    is the first conjunct, and it is what [check_mmap] tests.

    THE NEXT FOUR CONJUNCTS are consequences of the first
    ([Placement.linux_place_is_admissible]) rather than independent
    tests; the last one, the budget, is not.  Every consumer that
    destructs [grant_ok] reads them, so they are stated here rather
    than derived at each use. *)
Definition grant_ok (hint : word) (m : Model) (a : word) (n : Z) : bool :=
  linux_place_is (m_vmmaps m) (kb_thp (m_kernel m)) hint n a
  && (bv_unsigned a mod page_size =? 0)%Z && (0 <? bv_unsigned a)%Z
  && (bv_unsigned a + n <=? alloc_top (m_vmmaps m))%Z
  && region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) a (Z_to_bv 64 n)
  && (vm_backing_used m + n <=? vm_limit (m_vmmaps m))%Z.

(** BUILDING a grant: the placement test and the budget are all a
    caller has to show; the other four conjuncts follow.  A proof that
    has to produce an execution gets the address itself from
    [Placement.linux_place_b] and this lemma. *)
Lemma grant_ok_intro : forall hint m a n,
  (0 < n)%Z -> (n mod page_size = 0)%Z ->
  linux_place_is (m_vmmaps m) (kb_thp (m_kernel m)) hint n a = true ->
  (vm_backing_used m + n <= vm_limit (m_vmmaps m))%Z ->
  grant_ok hint m a n = true.
Proof using . ltac2:(PinC.pin_clear []).
  intros hint m a n Hn Hnal Hpl Hbud.
  destruct (linux_place_is_admissible _ _ _ _ _ Hn Hnal Hpl)
    as (Hal & Hpos & Htop & Hfree).
  unfold grant_ok. rewrite Hpl, Hfree.
  rewrite (proj2 (Z.eqb_eq _ _) Hal), (proj2 (Z.ltb_lt _ _) Hpos),
    (proj2 (Z.leb_le _ _) Htop), (proj2 (Z.leb_le _ _) Hbud).
  reflexivity.
Qed.

Lemma munmap_model_halted : forall addr n m, m_halted (munmap_model addr n m) = m_halted m.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma munmap_model_fs : forall addr n m, m_fs (munmap_model addr n m) = m_fs m.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma munmap_model_fd1chan : forall addr n m, fd1chan m -> fd1chan (munmap_model addr n m).
Proof using . ltac2:(PinC.pin_clear []). intros addr n m H. exact H. Qed.
Lemma munmap_model_no_lazy : forall addr n m,
  m_vm_lazy m = [] -> m_vm_lazy (munmap_model addr n m) = [].
Proof using . ltac2:(PinC.pin_clear []).
  intros addr n m Hlazy. unfold munmap_model, with_mmap_destroyed,
    vm_forget_range, with_vm_backing, with_vmmaps.
  cbn [m_vm_lazy]. rewrite Hlazy. reflexivity.
Qed.
Lemma mmap_model_halted : forall a n m, m_halted (mmap_model a n m) = m_halted m.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma mmap_model_fs : forall a n m, m_fs (mmap_model a n m) = m_fs m.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma mmap_model_fd1chan : forall a n m, fd1chan m -> fd1chan (mmap_model a n m).
Proof using . ltac2:(PinC.pin_clear []). intros a n m H. exact H. Qed.
Lemma mmap_model_lazy : forall a n m,
  m_vm_lazy (mmap_model a n m) = m_vm_lazy m.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

(** Unpack [grant_ok] ([Z]-level facts). *)
Lemma grant_ok_unpack : forall hint m a n,
  grant_ok hint m a n = true ->
  (bv_unsigned a mod page_size = 0)%Z /\ (0 < bv_unsigned a)%Z /\
  (bv_unsigned a + n <= alloc_top (m_vmmaps m))%Z /\
  region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) a (Z_to_bv 64 n) = true /\
  (vm_backing_used m + n <= vm_limit (m_vmmaps m))%Z.
Proof using . ltac2:(PinC.pin_clear []).
  intros hint m a n H. unfold grant_ok in H.
  rewrite !andb_true_iff in H.
  destruct H as [[[[[_ H1] H2] H3] H4] H5].
  apply Z.eqb_eq in H1. apply Z.ltb_lt in H2. apply Z.leb_le in H3.
  apply Z.leb_le in H5.
  auto 7.
Qed.

(** The conjunct that the next four follow from: the address is the one
    Linux gives. *)
Lemma grant_ok_place : forall hint m a n,
  grant_ok hint m a n = true ->
  linux_place_is (m_vmmaps m) (kb_thp (m_kernel m)) hint n a = true.
Proof using . ltac2:(PinC.pin_clear []).
  intros hint m a n H. unfold grant_ok in H.
  rewrite !andb_true_iff in H. tauto.
Qed.

Lemma region_free_cons : forall (b s : word) r (lo n : word),
  region_free ((b, s) :: r) lo n = true ->
  (bv_unsigned lo + bv_unsigned n <= bv_unsigned b
   \/ bv_unsigned b + bv_unsigned s <= bv_unsigned lo)%Z
  /\ region_free r lo n = true.
Proof using . ltac2:(PinC.pin_clear []).
  intros b s r lo n H. cbn [region_free] in H.
  apply andb_true_iff in H. destruct H as [H1 H2].
  split; [|exact H2].
  apply negb_true_iff in H1. unfold iv_overlap in H1.
  apply andb_false_iff in H1.
  destruct H1 as [H1 | H1]; [right | left]; apply Z.ltb_ge in H1; lia.
Qed.

(** Numeric restatements of the per-role allocation budgets
    ([State.source_alloc_limit]/[State.target_alloc_limit]) — [lia]
    treats the constants as opaque atoms, so proofs consuming budget
    bounds rewrite these first. *)
Lemma source_alloc_limit_val : source_alloc_limit = 0x400000000%Z.
Proof using . ltac2:(PinC.pin_clear []). vm_compute. reflexivity. Qed.
Lemma target_alloc_limit_val : target_alloc_limit = 0x8000000000%Z.
Proof using . ltac2:(PinC.pin_clear []). vm_compute. reflexivity. Qed.

(* ================================================================= *)
(* Syscall-input decode facts                                        *)
(* ================================================================= *)

(* in_sysno_sys_input lives in ExitSim; in_arg1_sys_input in StreamSim. *)

Lemma in_arg3_sys_input : forall segs ms x8,
  in_arg (sys_input segs ms x8) 3 = ms_gpr ms 3.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

Lemma in_arg4_sys_input : forall segs ms x8,
  in_arg (sys_input segs ms x8) 4 = ms_gpr ms 4.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

Lemma in_arg5_sys_input : forall segs ms x8,
  in_arg (sys_input segs ms x8) 5 = ms_gpr ms 5.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

(** The register shape of the ONE mmap call the model covers (see
    [Mmap.mmap_modeled_b]): len (a1) nonzero, prot (a2) =
    PROT_READ|PROT_WRITE, flags (a3) = MAP_PRIVATE|MAP_ANONYMOUS,
    offset (a5) = 0.  a0 — the placement hint — is unconstrained
    (without MAP_FIXED the kernel is free to ignore it), and so is
    fd (a4), which the shape does not read; the conjunct pinning it to
    -1 stays because it is the register state a musl grant really
    presents. *)
Definition mmap_args_ok (ms : machine_state) : Prop :=
  ms_gpr ms 1 <> Z_to_bv 64 0 /\ ms_gpr ms 2 = Z_to_bv 64 3
  /\ ms_gpr ms 3 = Z_to_bv 64 34 /\ ms_gpr ms 4 = Z_to_bv 64 (-1)
  /\ ms_gpr ms 5 = Z_to_bv 64 0.

(** Under [mmap_args_ok] the two fail-closed gates of [check_mmap] /
    [mmap_spec] are open. *)
Lemma mmap_args_ok_gates : forall ms,
  mmap_args_ok ms ->
  mmap_off_aligned_b (ms_gpr ms 5) = true /\
  mmap_anon_b (ms_gpr ms 3) = true /\
  w_is0 (ms_gpr ms 1) = false /\
  mmap_modeled_b (ms_gpr ms 2) (ms_gpr ms 3) (ms_gpr ms 5)
  = true.
Proof using . ltac2:(PinC.pin_clear []).
  intros ms (H1 & H2 & H3 & H4 & H5).
  split; [unfold mmap_off_aligned_b; rewrite H5; reflexivity|].
  split; [unfold mmap_anon_b; rewrite H3; reflexivity|].
  split; [unfold w_is0; apply bv_eqb_neq; exact H1|].
  unfold mmap_modeled_b. rewrite H2, H3, H5. reflexivity.
Qed.

(* ================================================================= *)
(* munmap: the two admissible outcomes (for the modeled shape)       *)
(* ================================================================= *)

(** The munmap register/ledger shape that [twm] takes: a
    page-aligned addr (a0) and nonzero len (a1) whose page-rounding
    exactly matches a recorded mapping — the shape a well-behaved
    program that munmaps exactly what it mmapped produces.  The range
    conjunct bounds the SUM [addr + n] by [State.TASK_SIZE], matching
    [Mmap.munmap_spec]'s gate: Linux answers -EINVAL past it before it
    looks at any mapping, and every grant the model makes sits far
    below it. *)
Definition munmap_args_ok (ms : machine_state) (model : Model) : Prop :=
  (bv_unsigned (ms_gpr ms 0) mod page_size = 0)%Z /\
  ms_gpr ms 1 <> Z_to_bv 64 0 /\
  (bv_unsigned (ms_gpr ms 0) + page_round_up_Z (bv_unsigned (ms_gpr ms 1)) <= TASK_SIZE)%Z /\
  map_has (vm_maps (m_vmmaps model)) (ms_gpr ms 0)
    (page_round_up (ms_gpr ms 1)) = true.

(** The effect of a munmap that succeeds: return 0 and unmap the range. *)
Definition munmap_eff (ms : machine_state) : SyscallEffect :=
  mkEffectU (Z_to_bv 64 0) [] [] [(ms_gpr ms 0, page_round_up (ms_gpr ms 1))] [] [].

(** Which arm answers this number, on the SPEC side.  [syscall_spec] is
    [dispatch spec_table], so fixing the number settles the table lookup by
    conversion and the dispatcher disappears.  This is the same one-line
    argument [Checks.Sys.DispatchCompute] makes for [check_syscall], made
    here instead: stating it against the spec rather than the checker is
    what lets this module import the mmap checker alone rather than the
    module that re-exports every arm's. *)
Lemma syscall_spec_munmap : forall segs ms x8 model o,
  bv_unsigned x8 = 215%Z ->
  (syscall_spec (sys_input segs ms x8) model o
   <-> munmap_spec (ms_gpr ms 0) (ms_gpr ms 1) (sys_input segs ms x8) model o).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms x8 model o Hno.
  unfold syscall_spec, dispatch.
  rewrite in_sysno_sys_input, Hno. reflexivity.
Qed.

(** Under [munmap_args_ok] the checker collapses to the exact arm's two
    accepted answers: the -ENOMEM that changes nothing, and the cut. *)
Lemma munmap_check_modeled : forall ms model eff,
  munmap_args_ok ms model ->
  check_munmap (ms_gpr ms 0) (ms_gpr ms 1) eff model
  = match eff with
    | mkEffectU r [] [] us [] [] =>
        if errno_ret_in munmap_errnos r
        then match us with
             | [] => CheckOk model []
             | _ => CheckReject
             end
        else if w_is0 r
                && listNN_eqb us [(ms_gpr ms 0, page_round_up (ms_gpr ms 1))]
        then CheckOk (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model) []
        else CheckReject
    | _ => CheckReject
    end.
Proof using . ltac2:(PinC.pin_clear []).
  intros ms model eff (Hal & Hlen & Hnw & Hhas).
  unfold check_munmap.
  rewrite (proj2 (Z.eqb_eq _ _) Hal).
  unfold w_is0 at 1. rewrite (bv_eqb_neq _ _ Hlen).
  cbn [negb orb]. cbv zeta.
  rewrite (proj2 (Z.ltb_ge _ _) Hnw). cbv beta iota.
  unfold page_round_up in Hhas. rewrite Hhas. reflexivity.
Qed.

Lemma munmap_ok : forall segs ms x8 model,
  bv_unsigned x8 = 215%Z ->
  munmap_args_ok ms model ->
  syscall_spec (sys_input segs ms x8) model
    (Ok (munmap_eff ms)
        (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model) []).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms x8 model Hno Ha.
  apply (proj2 (syscall_spec_munmap _ _ _ _ _ Hno)). apply check_munmap_sound_ok.
  rewrite (munmap_check_modeled ms model _ Ha).
  unfold munmap_eff, w_is0.
  replace (errno_ret_in munmap_errnos (Z_to_bv 64 0)) with false by reflexivity.
  cbv beta iota. rewrite bv_eqb_refl.
  rewrite (proj2 (listNN_eqb_eq _ _) eq_refl). reflexivity.
Qed.

(** The refusal the same arm admits beside the cut: nothing changes.
    Linux answers it when [vma_iter_clear_gfp] (mm/vma.c, Linux
    v6.18.46) cannot get a maple-tree node, and re-attaches the VMAs it
    detached, so the mapping keeps its pages. *)
Lemma munmap_fail_ok : forall segs ms x8 model e,
  bv_unsigned x8 = 215%Z ->
  munmap_args_ok ms model ->
  In e munmap_errnos ->
  syscall_spec (sys_input segs ms x8) model
    (Ok (mkEffect (errno_ret e) [] []) model []).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms x8 model e Hno Ha HIn.
  apply (proj2 (syscall_spec_munmap _ _ _ _ _ Hno)). apply check_munmap_sound_ok.
  rewrite (munmap_check_modeled ms model _ Ha).
  rewrite errno_ret_in_intro by assumption. reflexivity.
Qed.

Lemma ENOMEM_in_munmap_errnos : In ENOMEM munmap_errnos.
Proof using . ltac2:(PinC.pin_clear []). left. reflexivity. Qed.

(** The two answers are the only ones: the cut, or a refusal from
    [munmap_errnos] that changes nothing. *)
Lemma munmap_ok_inv : forall segs ms x8 model eff model' evs,
  bv_unsigned x8 = 215%Z ->
  munmap_args_ok ms model ->
  syscall_spec (sys_input segs ms x8) model (Ok eff model' evs) ->
  evs = [] /\
  ((exists e, In e munmap_errnos /\
     eff = mkEffect (errno_ret e) [] [] /\ model' = model)
   \/ (eff = munmap_eff ms /\
       model' = munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model)).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms x8 model eff model' evs Hno Ha Hspec.
  apply (proj1 (syscall_spec_munmap _ _ _ _ _ Hno)) in Hspec.
  apply check_munmap_complete_ok in Hspec.
  rewrite (munmap_check_modeled ms model eff Ha) in Hspec.
  destruct eff as [r ws zs us cs copyins]; destruct ws as [|? ?];
    [destruct zs as [|? ?]|]; try discriminate.
  destruct cs as [|? ?]; [destruct copyins as [|? ?]|]; try discriminate.
  destruct (errno_ret_in munmap_errnos r) eqn:He.
  - destruct us as [|? ?]; [|discriminate].
    inversion Hspec; clear Hspec; subst.
    apply errno_ret_in_true in He. destruct He as (e & HIn & ->).
    split; [reflexivity|]. left. exists e. auto.
  - destruct (w_is0 r
              && listNN_eqb us [(ms_gpr ms 0, page_round_up (ms_gpr ms 1))])
      eqn:HC; [|discriminate].
    inversion Hspec; clear Hspec; subst.
    apply andb_true_iff in HC as [Hr Hus].
    unfold w_is0 in Hr. apply bv_eqb_eq in Hr; subst r.
    apply listNN_eqb_eq in Hus; subst us.
    split; [reflexivity|]. right. unfold munmap_eff. auto.
Qed.

Lemma munmap_no_unmodeled : forall segs ms x8 model,
  bv_unsigned x8 = 215%Z ->
  munmap_args_ok ms model ->
  ~ syscall_spec (sys_input segs ms x8) model Unmodeled.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms x8 model Hno Ha Hspec.
  apply (proj1 (syscall_spec_munmap _ _ _ _ _ Hno)) in Hspec.
  apply (check_munmap_complete_unmodeled _ _ _ _ (mkEffect (Z_to_bv 64 0) [] []))
    in Hspec.
  rewrite (munmap_check_modeled ms model _ Ha) in Hspec.
  replace (errno_ret_in munmap_errnos (Z_to_bv 64 0)) with false in Hspec
    by reflexivity.
  cbv beta iota in Hspec.
  destruct (w_is0 (Z_to_bv 64 0)
            && listNN_eqb [] [(ms_gpr ms 0, page_round_up (ms_gpr ms 1))]);
    discriminate.
Qed.

(* ================================================================= *)
(* mmap: the two families of admissible outcomes                     *)
(* ================================================================= *)

(** The mmap half of [syscall_spec_munmap], same argument. *)
Lemma syscall_spec_mmap : forall segs ms x8 model o,
  bv_unsigned x8 = 222%Z ->
  (syscall_spec (sys_input segs ms x8) model o
   <-> mmap_spec (ms_gpr ms 0) (ms_gpr ms 1) (ms_gpr ms 2) (ms_gpr ms 3)
         (ms_gpr ms 4) (ms_gpr ms 5) (sys_input segs ms x8) model o).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms x8 model o Hno.
  unfold syscall_spec, dispatch.
  rewrite in_sysno_sys_input, Hno. reflexivity.
Qed.

Lemma ENOMEM_in_mmap_errnos : In ENOMEM mmap_errnos.
Proof using . ltac2:(PinC.pin_clear []). left. reflexivity. Qed.

Lemma mmap_errno_range : forall e,
  In e mmap_errnos -> (1 <= e)%Z /\ (e <= 4095)%Z.
Proof using . ltac2:(PinC.pin_clear []). intros e HIn. exact (errnos_ok_range mmap_errnos e eq_refl HIn). Qed.

Lemma mmap_fail_ok : forall segs ms x8 model e,
  bv_unsigned x8 = 222%Z -> mmap_args_ok ms -> In e mmap_errnos ->
  place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
    (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false ->
  syscall_spec (sys_input segs ms x8) model
    (Ok (mkEffect (errno_ret e) [] []) model []).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms x8 model e Hno Ha HIn Hdecl.
  destruct (mmap_args_ok_gates ms Ha) as [Hoff [Hanon [Hl Hmb]]].
  apply (proj2 (syscall_spec_mmap _ _ _ _ _ Hno)). apply check_mmap_sound_ok.
  unfold check_mmap. cbv beta.
  rewrite Hoff, Hanon, Hl, Hmb. cbn [negb]. cbv beta iota zeta.
  rewrite Hdecl.
  rewrite errno_ret_in_intro by assumption. reflexivity.
Qed.

(** The [0 <= n] hypothesis: call sites discharge it with
    [page_round_up_Z_nonneg]. *)
Lemma grant_not_errno : forall hint model a n,
  (0 <= n)%Z -> grant_ok hint model a n = true ->
  errno_ret_in mmap_errnos a = false.
Proof using . ltac2:(PinC.pin_clear []).
  intros hint model a n Hn Hg.
  destruct (grant_ok_unpack _ _ _ _ Hg) as (_ & _ & Hce & _).
  apply errno_ret_in_below; [reflexivity|].
  alloc_top_bounds. unfold two_pow_64 in *. lia.
Qed.

Lemma mmap_succ_ok : forall segs ms x8 model a,
  bv_unsigned x8 = 222%Z ->
  mmap_args_ok ms ->
  place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
    (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false ->
  grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true ->
  syscall_spec (sys_input segs ms x8) model
    (Ok (mkEffect a [] [(a, page_round_up (ms_gpr ms 1))])
        (mmap_model a (page_round_up (ms_gpr ms 1)) model) []).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms x8 model a Hno Ha Hdecl Hg.
  destruct (mmap_args_ok_gates ms Ha) as [Hoff [Hanon [Hl Hmb]]].
  destruct Ha as (_ & _ & Hflags & _ & _).
  apply (proj2 (syscall_spec_mmap _ _ _ _ _ Hno)). apply check_mmap_sound_ok.
  unfold check_mmap. cbv beta.
  rewrite Hoff, Hanon, Hl, Hmb. cbn [negb]. cbv beta iota zeta.
  rewrite Hdecl.
  rewrite (grant_not_errno (ms_gpr ms 0) model a
             (page_round_up_Z (bv_unsigned (ms_gpr ms 1))));
    [ | apply page_round_up_Z_nonneg; pose proof (u64_range (ms_gpr ms 1)); lia
      | exact Hg ].
  unfold grant_ok in Hg. rewrite !andb_true_iff in Hg.
  destruct Hg as [[[[[Hp H1] H2] H3] H4] H5].
  rewrite Hflags.
  assert (Hnr : mmap_noreserve_b (Z_to_bv 64 34) = false)
    by (vm_compute; reflexivity).
  unfold mmap_noreserve_backed_ok, with_mmap_backing. rewrite Hnr.
  rewrite Hp, H5.
  unfold page_round_up. cbn [listNN_eqb]. rewrite !bv_eqb_refl.
  reflexivity.
Qed.

Lemma mmap_ok_inv : forall segs ms x8 model eff model' evs,
  bv_unsigned x8 = 222%Z ->
  mmap_args_ok ms ->
  syscall_spec (sys_input segs ms x8) model (Ok eff model' evs) ->
  evs = [] /\
  ((exists e, In e mmap_errnos /\ eff = mkEffect (errno_ret e) [] []
      /\ model' = model) \/
   (exists a, grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true
      /\ eff = mkEffect a [] [(a, page_round_up (ms_gpr ms 1))]
      /\ model' = mmap_model a (page_round_up (ms_gpr ms 1)) model)).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms x8 model eff model' evs Hno Ha Hspec.
  destruct (mmap_args_ok_gates ms Ha) as [Hoff [Hanon [Hl Hmb]]].
  destruct Ha as (_ & _ & Hflags & _ & _).
  apply (proj1 (syscall_spec_mmap _ _ _ _ _ Hno)) in Hspec.
  apply check_mmap_complete_ok in Hspec.
  unfold check_mmap in Hspec. cbv beta in Hspec.
  rewrite Hoff, Hanon, Hl, Hmb in Hspec. cbn [negb] in Hspec.
  destruct (place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
              (page_round_up_Z (bv_unsigned (ms_gpr ms 1)))) eqn:Hdecl;
    [discriminate|].
  rewrite Hflags in Hspec.
  assert (Hnr : mmap_noreserve_b (Z_to_bv 64 34) = false)
    by (vm_compute; reflexivity).
  unfold mmap_noreserve_backed_ok, with_mmap_backing in Hspec.
  rewrite Hnr in Hspec.
  destruct eff as [r ws zs us cs copyins].
  cbv beta iota zeta in Hspec.
  destruct ws as [|w ws]; [|discriminate].
  destruct us as [|u us]; [|discriminate].
  destruct cs as [|c cs]; [|discriminate].
  destruct copyins as [|copyin copyins]; [|discriminate].
  destruct (errno_ret_in mmap_errnos r) eqn:Herr; rewrite ?Herr in Hspec;
    cbv beta iota in Hspec.
  - destruct zs as [|z zs]; [|discriminate].
    inversion Hspec; subst.
    split; [reflexivity|]. left.
    apply errno_ret_in_true in Herr. destruct Herr as (e & HIn & ->).
    exists e. auto.
  - destruct (linux_place_is (m_vmmaps model) (kb_thp (m_kernel model))
                (ms_gpr ms 0) (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) r
              && (vm_backing_used model
                  + page_round_up_Z (bv_unsigned (ms_gpr ms 1))
                  <=? vm_limit (m_vmmaps model))%Z) eqn:Hcond;
      rewrite ?Hcond in Hspec.
    2:{ rewrite andb_false_l in Hspec. discriminate. }
    destruct (listNN_eqb zs
                [(r, Z_to_bv 64 (page_round_up_Z (bv_unsigned (ms_gpr ms 1))))]) eqn:Hzs;
      rewrite ?Hzs in Hspec.
    2:{ rewrite andb_false_r in Hspec. discriminate. }
    cbn [andb] in Hspec.
    apply listNN_eqb_eq in Hzs. subst zs.
    inversion Hspec; subst.
    split; [reflexivity|]. right.
    exists r. split; [|split].
    + apply andb_true_iff in Hcond as [Hpl Hbud].
      apply (grant_ok_intro _ _ _ _ (proj1 (mmap_grant_len_ok _ Hl))
               (proj2 (mmap_grant_len_ok _ Hl)) Hpl).
      now apply Z.leb_le.
    + unfold page_round_up. reflexivity.
    + reflexivity.
Qed.

Lemma mmap_no_unmodeled : forall segs ms x8 model,
  bv_unsigned x8 = 222%Z ->
  mmap_args_ok ms ->
  place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
    (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false ->
  ~ syscall_spec (sys_input segs ms x8) model Unmodeled.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms x8 model Hno Ha Hdecl Hspec.
  destruct (mmap_args_ok_gates ms Ha) as [Hoff [Hanon [Hl Hmb]]].
  apply (proj1 (syscall_spec_mmap _ _ _ _ _ Hno)) in Hspec.
  apply (check_mmap_complete_unmodeled _ _ _ _ _ _ _ _ (mkEffect (Z_to_bv 64 0) [] []))
    in Hspec.
  unfold check_mmap in Hspec. cbv beta in Hspec.
  rewrite Hoff, Hanon, Hl, Hmb in Hspec. cbn [negb] in Hspec.
  rewrite Hdecl in Hspec.
  cbv beta iota zeta in Hspec.
  assert (E : errno_ret_in mmap_errnos (Z_to_bv 64 0) = false) by reflexivity.
  rewrite E in Hspec. cbv beta iota in Hspec.
  match type of Hspec with (if ?b then _ else _) = _ => destruct b end;
    discriminate.
Qed.

(* ================================================================= *)
(* Post-syscall state collapses                                      *)
(* ================================================================= *)

(** A successful grant's post-state: a0 := a, the granted page range
    reads as zeros, PC advances past the ecall. *)
Lemma adv_mmap_grant : forall regs pc sv mem rom a n,
  advance_past_svc (apply_effect
    {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc; ms_svc_pending := sv;
       ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := rom |}
    (mkEffect a [] [(a, n)]))
  = mkst (regupd regs 10 a) (v_addi pc 4) (zfill a n mem) rom.
Proof using fx. ltac2:(PinC.pin_clear [@fx]).
  intros regs pc sv mem rom a n.
  assert (Hm : apply_zeros (apply_unmaps mem []) [(a, n)] = zfill a n mem).
  { cbn [apply_unmaps]. unfold zfill. exact (apply_zeros_one mem a n). }
  unfold apply_effect, advance_past_svc, RiscvSemantics.set_reg, ms_pc.
  rewrite bv_eqb_neq by (intro Hc; apply bv_eq in Hc; cbv in Hc; discriminate).
  cbv beta iota zeta.
  cbn [ms_regs ms_pc_val ms_svc_pending ms_resv ms_mem ms_rom
       eff_ret eff_writes eff_zeros eff_unmaps eff_copies
       apply_writes apply_copies].
  unfold mkst, regupd.
  rewrite b_npc4, Hm. reflexivity.
Qed.

(* ================================================================= *)
(* The unmapped-range overlay (munmap)                               *)
(* ================================================================= *)

(** After [munmap(a, n)] the covered range is UNMAPPED: every address
    in [a, a+n) reads [None] (a later access faults), everything else
    is untouched.  Coverage is checked in [Z] over unsigned values,
    like [zfill] (recorded mapping ranges never wrap). *)
Definition unfill (a n : word) (m : word -> option byte) : word -> option byte :=
  fun x => if Z.leb (bv_unsigned a) (bv_unsigned x)
              && Z.ltb (bv_unsigned x) (bv_unsigned a + bv_unsigned n)
           then None else m x.

Lemma unfill_out : forall a n m (x : word),
  (bv_unsigned x < bv_unsigned a \/ bv_unsigned a + bv_unsigned n <= bv_unsigned x)%Z ->
  unfill a n m x = m x.
Proof using . ltac2:(PinC.pin_clear []).
  intros a n m x Hx. unfold unfill.
  destruct Hx as [Hx | Hx].
  - rewrite (proj2 (Z.leb_gt (bv_unsigned a) (bv_unsigned x))) by lia. reflexivity.
  - rewrite (proj2 (Z.ltb_ge (bv_unsigned x) (bv_unsigned a + bv_unsigned n))) by lia.
    rewrite andb_false_r. reflexivity.
Qed.

Lemma rdn_unfill_out : forall segs a n m (x : word) k,
  (bv_unsigned x + Z.of_nat k <= 2 ^ 64)%Z ->
  (bv_unsigned x + Z.of_nat k <= bv_unsigned a
   \/ bv_unsigned a + bv_unsigned n <= bv_unsigned x)%Z ->
  rdn segs (unfill a n m) x k = rdn segs m x k.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs a n m x k Hnw Hd. apply rdn_ext; [exact Hnw|].
  intros y Hy. apply unfill_out. lia.
Qed.

(** A munmap effect's post-state: a0 := 0, the unmapped range reads as
    unmapped, PC advances past the ecall. *)
Lemma adv_munmap : forall regs pc sv mem rom a n,
  advance_past_svc (apply_effect
    {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc; ms_svc_pending := sv;
       ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := rom |}
    (mkEffectU (Z_to_bv 64 0) [] [] [(a, n)] [] []))
  = mkst (regupd regs 10 (Z_to_bv 64 0)) (v_addi pc 4) (unfill a n mem) rom.
Proof using fx. ltac2:(PinC.pin_clear [@fx]).
  intros regs pc sv mem rom a n.
  assert (Hm : apply_writes (apply_zeros (apply_unmaps mem [(a, n)]) []) []
               = unfill a n mem).
  { cbn [apply_writes apply_zeros].
    apply functional_extensionality. intro x.
    unfold apply_unmaps, zeros_cover, unfill. cbn [existsb fst snd].
    rewrite orb_false_r. reflexivity. }
  unfold apply_effect, advance_past_svc, RiscvSemantics.set_reg, ms_pc.
  rewrite bv_eqb_neq by (intro Hc; apply bv_eq in Hc; cbv in Hc; discriminate).
  cbv beta iota zeta.
  cbn [ms_regs ms_pc_val ms_svc_pending ms_resv ms_mem ms_rom
       eff_ret eff_writes eff_zeros eff_unmaps eff_copies apply_copies].
  unfold mkst, regupd.
  rewrite b_npc4, Hm. reflexivity.
Qed.

(* ================================================================= *)
(* twm: writes/munmap/exit straight line, model threaded             *)
(* ================================================================= *)

Section WithSegs.
Variable segs : list Segment.

Inductive twm : machine_state -> Model -> list (list byte) -> word -> Prop :=
| twm_exit : forall ms model x8,
    ms_svc_pending ms = Some x8 ->
    is_exit_no x8 ->
    twm ms model [] (bv_and (ms_gpr ms 0) (Z_to_bv 64 255))
| twm_write : forall ms model buf bufs code,
    (1 <= length buf)%nat ->
    twm_pend ms model buf bufs code ->
    twm ms model (buf :: bufs) code
| twm_munmap : forall ms model x8 bufs code,
    ms_svc_pending ms = Some x8 ->
    bv_unsigned x8 = 215%Z ->
    munmap_args_ok ms model ->
    (forall e, In e munmap_errnos ->
       twm (advance_past_svc (set_gpr0 ms (errno_ret e))) model bufs code) ->
    twm (advance_past_svc (apply_effect ms (munmap_eff ms)))
        (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model) bufs code ->
    twm ms model bufs code
| twm_step : forall ms ms' model bufs code,
    ms_svc_pending ms = None ->
    RiscvSemantics.step segs ms = MachineOk ms' ->
    twm ms' model bufs code ->
    twm ms model bufs code
(** The put-style retry loop realizing one buffer: a write-pending state
    offering the remainder [rest]; the environment delivers any nonempty
    prefix, the loop reissues on the rest.  The trace contribution of the
    whole node is exactly the FULL buffer (WallSim's [to_wall] shape,
    inlined here because the continuation is the mutual [twm]). *)
with twm_pend : machine_state -> Model -> list byte -> list (list byte) -> word -> Prop :=
| twmp_write : forall ms model x8 rest bufs code,
    ms_svc_pending ms = Some x8 ->
    bv_unsigned x8 = 64%Z ->
    ms_gpr ms 0 = Z_to_bv 64 1 ->
    ms_read_bytes ms (ms_gpr ms 1) (ms_gpr ms 2) = Some rest ->
    (* the range [vfs_write]'s [access_ok] accepts; see [CatSim.write1_check_n] *)
    access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
    (1 <= length rest)%nat ->
    (forall n, (1 <= n)%nat -> (n <= length rest)%nat ->
       twm_tail (advance_past_svc (set_gpr0 ms (len_word (firstn n rest)))) model
         (skipn n rest) bufs code) ->
    twm_pend ms model rest bufs code
with twm_tail : machine_state -> Model -> list byte -> list (list byte) -> word -> Prop :=
| twmt_done : forall ms model bufs code,
    twm ms model bufs code ->
    twm_tail ms model [] bufs code
| twmt_more : forall ms model rest bufs code,
    (1 <= length rest)%nat ->
    twm_pend ms model rest bufs code ->
    twm_tail ms model rest bufs code
| twmt_step : forall ms ms' model rest bufs code,
    ms_svc_pending ms = None ->
    RiscvSemantics.step segs ms = MachineOk ms' ->
    twm_tail ms' model rest bufs code ->
    twm_tail ms model rest bufs code.

Scheme twm_min := Minimality for twm Sort Prop
  with twm_pend_min := Minimality for twm_pend Sort Prop
  with twm_tail_min := Minimality for twm_tail Sort Prop.
Combined Scheme twm_mutind from twm_min, twm_pend_min, twm_tail_min.

Lemma msteps_twm : forall ms ms' model bufs code,
  msteps segs ms ms' -> twm ms' model bufs code -> twm ms model bufs code.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' model bufs code H; induction H; [auto|].
  intro Hw. eapply twm_step; eauto.
Qed.

Lemma msteps_twm_tail : forall ms ms' model rest bufs code,
  msteps segs ms ms' -> twm_tail ms' model rest bufs code ->
  twm_tail ms model rest bufs code.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' model rest bufs code H; induction H; [auto|].
  intro Hw. eapply twmt_step; eauto.
Qed.

(* ----------------------------------------------------------------- *)
(* Ergonomic raw-ecall-record constructors                           *)
(* ----------------------------------------------------------------- *)

(** A write at the raw ecall post-state.  The environment may deliver
    any nonempty prefix, so the continuation is the caller's put-loop
    obligation: per delivered length [n], a [twm_tail] of the remainder
    [skipn n buf]. *)
Lemma twm_write_ret : forall regs pc mem rom model buf bufs code,
  bv_unsigned (getr regs 17) = 64%Z ->
  reg_get regs 10 = Z_to_bv 64 1 ->
  ms_read_bytes {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
                   ms_svc_pending := Some (getr regs 17); ms_resv := None; ms_fcsr := fp_csr;
                   ms_mem := mem; ms_rom := rom |}
    (reg_get regs 11) (reg_get regs 12) = Some buf ->
  access_okb (reg_get regs 11) (bv_unsigned (reg_get regs 12)) = true ->
  (1 <= length buf)%nat ->
  (forall n, (1 <= n)%nat -> (n <= length buf)%nat ->
     twm_tail (mkst (regupd regs 10 (len_word (firstn n buf))) (v_addi pc 4) mem rom)
       model (skipn n buf) bufs code) ->
  twm {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
         ms_svc_pending := Some (getr regs 17); ms_resv := None; ms_fcsr := fp_csr;
         ms_mem := mem; ms_rom := rom |}
      model (buf :: bufs) code.
Proof using fx segs. ltac2:(PinC.pin_clear [@fx; @segs]).
  intros regs pc mem rom model buf bufs code H17 H10 Hr Hok Hnb Hcont.
  assert (E10 : Z_to_bv 5 (10 + Z.of_nat 0) = (10 : reg)) by (apply bv_eq; reflexivity).
  assert (E11 : Z_to_bv 5 (10 + Z.of_nat 1) = (11 : reg)) by (apply bv_eq; reflexivity).
  assert (E12 : Z_to_bv 5 (10 + Z.of_nat 2) = (12 : reg)) by (apply bv_eq; reflexivity).
  apply twm_write; [exact Hnb|].
  eapply twmp_write.
  - cbn [ms_svc_pending]. reflexivity.
  - exact H17.
  - unfold ms_gpr. cbn [ms_regs]. rewrite E10. exact H10.
  - unfold ms_gpr. cbn [ms_regs]. rewrite E11, E12. exact Hr.
  - unfold ms_gpr. cbn [ms_regs]. rewrite E11, E12. exact Hok.
  - exact Hnb.
  - intros n Hn1 Hn2. rewrite adv_set. exact (Hcont n Hn1 Hn2).
Qed.

(** The reissued write at the raw ecall post-state, INSIDE a retry
    loop: the wall-tail counterpart of [twm_write_ret]. *)
Lemma twm_tail_write_rec : forall regs pc mem rom model rest bufs code,
  bv_unsigned (getr regs 17) = 64%Z ->
  reg_get regs 10 = Z_to_bv 64 1 ->
  ms_read_bytes {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
                   ms_svc_pending := Some (getr regs 17); ms_resv := None; ms_fcsr := fp_csr;
                   ms_mem := mem; ms_rom := rom |}
    (reg_get regs 11) (reg_get regs 12) = Some rest ->
  access_okb (reg_get regs 11) (bv_unsigned (reg_get regs 12)) = true ->
  (1 <= length rest)%nat ->
  (forall n, (1 <= n)%nat -> (n <= length rest)%nat ->
     twm_tail (mkst (regupd regs 10 (len_word (firstn n rest))) (v_addi pc 4) mem rom)
       model (skipn n rest) bufs code) ->
  twm_tail {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
              ms_svc_pending := Some (getr regs 17); ms_resv := None; ms_fcsr := fp_csr;
              ms_mem := mem; ms_rom := rom |}
    model rest bufs code.
Proof using fx segs. ltac2:(PinC.pin_clear [@fx; @segs]).
  intros regs pc mem rom model rest bufs code H17 H10 Hr Hok Hnb Hcont.
  assert (E10 : Z_to_bv 5 (10 + Z.of_nat 0) = (10 : reg)) by (apply bv_eq; reflexivity).
  assert (E11 : Z_to_bv 5 (10 + Z.of_nat 1) = (11 : reg)) by (apply bv_eq; reflexivity).
  assert (E12 : Z_to_bv 5 (10 + Z.of_nat 2) = (12 : reg)) by (apply bv_eq; reflexivity).
  apply twmt_more; [exact Hnb|].
  eapply twmp_write.
  - cbn [ms_svc_pending]. reflexivity.
  - exact H17.
  - unfold ms_gpr. cbn [ms_regs]. rewrite E10. exact H10.
  - unfold ms_gpr. cbn [ms_regs]. rewrite E11, E12. exact Hr.
  - unfold ms_gpr. cbn [ms_regs]. rewrite E11, E12. exact Hok.
  - exact Hnb.
  - intros n Hn1 Hn2. rewrite adv_set. exact (Hcont n Hn1 Hn2).
Qed.

(** A munmap at the raw ecall post-state: a0 := 0, mapping dropped,
    the unmapped range now reads as unmapped.  [a]/[nlen] name the
    addr/len register values so call sites can pre-normalize them. *)
Lemma twm_munmap_rec : forall regs pc mem rom model bufs code (a nlen : word),
  bv_unsigned (getr regs 17) = 215%Z ->
  reg_get regs 10 = a ->
  reg_get regs 11 = nlen ->
  (bv_unsigned a mod page_size = 0)%Z ->
  nlen <> Z_to_bv 64 0 ->
  (bv_unsigned a + page_round_up_Z (bv_unsigned nlen) <= TASK_SIZE)%Z ->
  map_has (vm_maps (m_vmmaps model)) a (page_round_up nlen) = true ->
  (forall e, In e munmap_errnos ->
     twm (mkst (regupd regs 10 (errno_ret e)) (v_addi pc 4) mem rom)
         model bufs code) ->
  twm (mkst (regupd regs 10 (Z_to_bv 64 0)) (v_addi pc 4)
            (unfill a (page_round_up nlen) mem) rom)
      (munmap_model a (page_round_up nlen) model) bufs code ->
  twm {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
         ms_svc_pending := Some (getr regs 17); ms_resv := None; ms_fcsr := fp_csr;
         ms_mem := mem; ms_rom := rom |}
      model bufs code.
Proof using fx segs. ltac2:(PinC.pin_clear [@fx; @segs]).
  intros regs pc mem rom model bufs code a nlen H17 Ha Hn Hal Hlen Hnw Hhas Hfail Hcont.
  assert (E10 : Z_to_bv 5 (10 + Z.of_nat 0) = (10 : reg)) by (apply bv_eq; reflexivity).
  assert (E11 : Z_to_bv 5 (10 + Z.of_nat 1) = (11 : reg)) by (apply bv_eq; reflexivity).
  eapply twm_munmap.
  - cbn [ms_svc_pending]. reflexivity.
  - exact H17.
  - unfold munmap_args_ok, ms_gpr. cbn [ms_regs].
    rewrite E10, E11, Ha, Hn. auto.
  - intros e He. rewrite adv_set. exact (Hfail e He).
  - unfold munmap_eff, ms_gpr. cbn [ms_regs].
    rewrite E10, E11, Ha, Hn.
    rewrite adv_munmap. exact Hcont.
Qed.

(** Exit with an arbitrary small code at the raw ecall post-state. *)
Lemma twm_exit_coden : forall regs pc mem rom model (c : word),
  bv_unsigned (getr regs 17) = 93%Z ->
  reg_get regs 10 = c -> (bv_unsigned c < 256)%Z ->
  twm {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
         ms_svc_pending := Some (getr regs 17); ms_resv := None; ms_fcsr := fp_csr;
         ms_mem := mem; ms_rom := rom |}
      model [] c.
Proof using fx segs. ltac2:(PinC.pin_clear [@fx; @segs]).
  intros regs pc mem rom model c H17 H10 Hc.
  assert (E10 : Z_to_bv 5 (10 + Z.of_nat 0) = (10 : reg)) by (apply bv_eq; reflexivity).
  assert (Hg : bv_and (ms_gpr {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
                                 ms_svc_pending := Some (getr regs 17); ms_resv := None; ms_fcsr := fp_csr;
                                 ms_mem := mem; ms_rom := rom |} 0)
                      (Z_to_bv 64 255) = c).
  { unfold ms_gpr. cbn [ms_regs]. rewrite E10, H10.
    apply land_255_small. exact Hc. }
  rewrite <- Hg.
  eapply twm_exit.
  - cbn [ms_svc_pending]. reflexivity.
  - left. exact H17.
Qed.

(* ----------------------------------------------------------------- *)
(* One-step inversion for a munmap config.                           *)
(* ----------------------------------------------------------------- *)

Lemma sstep_munmap_inv : forall ms model x8 evs st,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 215%Z ->
  munmap_args_ok ms model ->
  sstep segs (mkCfg ms model) evs st ->
  evs = [] /\
  ((exists e, In e munmap_errnos /\
      st = SNext (mkCfg (advance_past_svc (set_gpr0 ms (errno_ret e))) model)) \/
   st = SNext (mkCfg (advance_past_svc (apply_effect ms (munmap_eff ms)))
                     (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model))).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 evs st Hh Hlazy Hsvc Hno Hargs Hss.
  inversion Hss; subst; try congruence.
  - (* sstep_syscall *)
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0) |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (munmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3)
        as (Hevs & Hcase);
      subst evs0
    end.
    split; [reflexivity|].
    destruct Hcase as [(e & HIn & -> & ->) | (-> & ->)].
    + left. exists e.
      match goal with
      | Hmat : materialize_model_accesses model _ = Some _ |- _ =>
        rewrite (materialize_model_accesses_no_lazy _ _ Hlazy) in Hmat;
        inversion Hmat; subst
      end.
      split; [assumption |].
      rewrite apply_effect_no_write. reflexivity.
    + right.
      match goal with
      | Hmat : materialize_model_accesses
          (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model) _ = Some _ |- _ =>
        rewrite (materialize_model_accesses_no_lazy _ _
          (munmap_model_no_lazy _ _ _ Hlazy)) in Hmat;
        inversion Hmat; subst
      end.
      reflexivity.
  - (* sstep_syscall_materialization_fault: no lazy range can fault *)
    exfalso.
    match goal with
    | H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      Hmat : materialize_model_accesses ?model' _ = None |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (munmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3)
        as (_ & Hcase);
      destruct Hcase as [(? & ? & -> & ->) | (-> & ->)];
      [ rewrite (materialize_model_accesses_no_lazy _ _ Hlazy) in Hmat
      | rewrite (materialize_model_accesses_no_lazy _ _
          (munmap_model_no_lazy _ _ _ Hlazy)) in Hmat ];
      discriminate
    end.
  - (* sstep_exit : munmap leaves haltedness unchanged *)
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      H6 : m_halted ?model' = Some ?code |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (munmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3)
        as (_ & Hcase);
      destruct Hcase as [(? & ? & _ & ->) | (_ & ->)];
      [ rewrite Hh in H6
      | rewrite munmap_model_halted, Hh in H6 ];
      discriminate
    end.
  - (* sstep_killed : munmap leaves it unkilled for the same reason *)
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      H6 : m_killed ?model' = Some ?sig |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (munmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3)
        as (_ & Hcase);
      destruct Hcase as [(? & ? & _ & ->) | (_ & ->)];
      [ rewrite (m_killed_of_m_halted_none _ Hh) in H6
      | rewrite m_killed_of_m_halted_none in H6;
        [| rewrite munmap_model_halted; exact Hh] ];
      discriminate
    end.
  - (* sstep_syscall_unmodeled *)
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model Unmodeled |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      exact (munmap_no_unmodeled segs ms x8 model Hno Hargs H3)
    end.
Qed.

(* ----------------------------------------------------------------- *)
(* Trace characterization of [twm].                                  *)
(* ----------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The omni reading of [twm]: one mutual induction gives the exact trace,    *)
(* termination and error-freedom for every chunking of every wall node.      *)
(* ------------------------------------------------------------------------- *)

Definition twm_post (bufs : list (list byte)) (code : word) (fs : Fs.Fs) : post :=
  fun tr o => tr = wevents bufs ++ [ExitEv code fs] /\ exits_with code tr o.

Definition twm_rest_post (rest : list byte) (bufs : list (list byte)) (code : word)
    (fs : Fs.Fs) : post :=
  fun tr o => tr = map (WriteEv (Z_to_bv 64 1)) rest ++ wevents bufs ++ [ExitEv code fs]
              /\ exits_with code tr o.

Lemma twm_exec_mut :
  (forall ms model bufs code, twm ms model bufs code ->
     bufs_modeled bufs ->
     m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
     OmniRun.exec segs (mkCfg ms model) (twm_post bufs code (m_fs model)))
  /\ (forall ms model rest bufs code, twm_pend ms model rest bufs code ->
     buf_modeled rest -> bufs_modeled bufs ->
     m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
     OmniRun.exec segs (mkCfg ms model) (twm_rest_post rest bufs code (m_fs model)))
  /\ (forall ms model rest bufs code, twm_tail ms model rest bufs code ->
     buf_modeled rest -> bufs_modeled bufs ->
     m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
     OmniRun.exec segs (mkCfg ms model) (twm_rest_post rest bufs code (m_fs model))).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  apply (twm_mutind
    (fun ms model bufs code =>
       bufs_modeled bufs ->
       m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
       OmniRun.exec segs (mkCfg ms model) (twm_post bufs code (m_fs model)))
    (fun ms model rest bufs code =>
       buf_modeled rest -> bufs_modeled bufs ->
       m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
       OmniRun.exec segs (mkCfg ms model) (twm_rest_post rest bufs code (m_fs model)))
    (fun ms model rest bufs code =>
       buf_modeled rest -> bufs_modeled bufs ->
       m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
       OmniRun.exec segs (mkCfg ms model) (twm_rest_post rest bufs code (m_fs model)))).
  - (* twm_exit *)
    intros ms model x8 Hsvc Hx8 Hbm Hh Hlazy Hfd.
    apply (exec_step_only segs _ _
             [ExitEv (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) (m_fs model)]
             (mkCfg ms (with_halted (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) model))).
    + replace [ExitEv (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) (m_fs model)]
        with ([] ++ [ExitEv (bv_and (ms_gpr ms 0) (Z_to_bv 64 255))
                       (m_fs (with_halted (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) model))])
        by (cbn; reflexivity).
      apply (sstep_exit segs ms model x8 (mkEffect (Z_to_bv 64 0) [] [])
               (with_halted (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) model) []
               (bv_and (ms_gpr ms 0) (Z_to_bv 64 255))).
      * exact Hh.
      * exact Hsvc.
      * apply (exit_dispatch_ok (sys_input segs ms x8) model).
        rewrite in_sysno_sys_input. exact Hx8.
      * cbn. reflexivity.
      * apply m_killed_with_halted.
    + intros evs st Hss. exact (sstep_exit_inv segs ms model x8 evs st Hh Hsvc Hx8 Hss).
    + apply exec_halt.
      * cbn. rewrite m_halted_with_halted. discriminate.
      * unfold twm_post. cbn beta. rewrite app_nil_r. cbn [wevents app]. split; [reflexivity |].
        cbn [exits_with cfg_model]. split;
          [ rewrite m_halted_with_halted; reflexivity
          | apply m_killed_with_halted ].
  - (* twm_write: the wall node contributes the full buffer *)
    intros ms model buf bufs code Hnb Hp IH Hbm Hh Hlazy Hfd.
    apply Forall_cons_iff in Hbm as [Hb Hbs].
    eapply exec_conseq; [exact (IH Hb Hbs Hh Hlazy Hfd) |].
    intros tr o (Heq & Hx). split; [| exact Hx].
    rewrite Heq. cbn [wevents]. rewrite <- app_assoc. reflexivity.
  - (* twm_munmap: the refusal and the cut *)
    intros ms model x8 bufs code Hsvc Hno Hargs Hfail IHfail Hcut IH Hbm Hh Hlazy Hfd.
    assert (Hh' : m_halted
                    (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model) = None)
      by (rewrite munmap_model_halted; exact Hh).
    assert (Hfd' : fd1chan
                     (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model))
      by (apply munmap_model_fd1chan; exact Hfd).
    apply exec_step; [exact Hh | | |].
    + eexists; eexists.
      apply (sstep_syscall segs ms model x8 (munmap_eff ms)
               (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model)
               (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model) []).
      * exact Hh.
      * exact Hsvc.
      * apply munmap_ok; [exact Hno | exact Hargs].
      * exact Hh'.
      * apply materialize_model_accesses_no_lazy.
        exact (munmap_model_no_lazy _ _ _ Hlazy).
    + intros evs Hss.
      destruct (sstep_munmap_inv ms model x8 evs SError Hh Hlazy Hsvc Hno Hargs Hss)
        as (_ & [(e & _ & Habs) | Habs]); discriminate Habs.
    + intros evs c' Hss.
      destruct (sstep_munmap_inv ms model x8 evs (SNext c') Hh Hlazy Hsvc Hno Hargs Hss)
        as (-> & [(e & He & Hc) | Hc]); injection Hc as ->.
      * eapply exec_conseq; [exact (IHfail e He Hbm Hh Hlazy Hfd) |].
        intros tr o (Heq & Hx). split; [| exact Hx].
        cbn [app]. exact Heq.
      * eapply exec_conseq;
          [exact (IH Hbm Hh' (munmap_model_no_lazy _ _ _ Hlazy) Hfd') |].
        intros tr o (Heq & Hx). split; [| exact Hx].
        cbn [app]. rewrite Heq, munmap_model_fs. reflexivity.
  - (* twm_step *)
    intros ms ms' model bufs code Hsvc Hstep Hte IH Hbm Hh Hlazy Hfd.
    apply (exec_step_only segs _ _ [] (mkCfg ms' model)).
    + apply (sstep_instr segs ms model ms' model); [exact Hh | exact Hsvc |].
      rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
    + intros evs st Hss. exact (sstep_instr_inv segs ms model ms' evs st Hlazy Hsvc Hstep Hss).
    + eapply exec_conseq; [exact (IH Hbm Hh Hlazy Hfd) |]. intros tr o H. cbn [app]. exact H.
  - (* twmp_write: every delivered length is a successor *)
    intros ms model x8 rest bufs code Hsvc Hno Hg Hr Hok Hnb Hcont IH Hbr Hbm Hh Hlazy Hfd.
    apply exec_step; [exact Hh | | |].
    + eexists; eexists.
      apply (sstep_syscall segs ms model x8
               (with_copyins [(ms_gpr ms 1, length rest)]
                  (mkEffect (len_word (firstn (length rest) rest)) [] [])) model model
               (map (WriteEv (Z_to_bv 64 1)) (firstn (length rest) rest))).
      * exact Hh.
      * exact Hsvc.
      * apply write1_ok_n; try assumption. apply Nat.le_refl.
      * exact Hh.
      * apply materialize_model_accesses_no_lazy. exact Hlazy.
    + intros evs Hss.
      destruct (sstep_write_inv segs ms model x8 rest evs SError
                  Hh Hlazy Hfd Hsvc Hno Hg Hr Hok Hbr Hnb Hss) as (n & _ & _ & _ & Habs).
      discriminate Habs.
    + intros evs c' Hss.
      destruct (sstep_write_inv segs ms model x8 rest evs (SNext c')
                  Hh Hlazy Hfd Hsvc Hno Hg Hr Hok Hbr Hnb Hss) as (n & Hn1 & Hn2 & -> & Hc').
      injection Hc' as ->.
      eapply exec_conseq;
        [exact (IH n Hn1 Hn2 (buf_modeled_skipn n rest Hbr) Hbm Hh Hlazy Hfd) |].
      intros tr o (Heq & Hx). split; [| exact Hx].
      rewrite Heq. rewrite <- (firstn_skipn n rest) at 3.
      rewrite map_app, <- !app_assoc. reflexivity.
  - (* twmt_done *)
    intros ms model bufs code Hte IH Hbr Hbm Hh Hlazy Hfd.
    eapply exec_conseq; [exact (IH Hbm Hh Hlazy Hfd) |].
    intros tr o (Heq & Hx). split; [| exact Hx]. cbn [map app]. exact Heq.
  - (* twmt_more *)
    intros ms model rest bufs code Hnb Hp IH Hbr Hbm Hh Hlazy Hfd.
    exact (IH Hbr Hbm Hh Hlazy Hfd).
  - (* twmt_step *)
    intros ms ms' model rest bufs code Hsvc Hstep Ht IH Hbr Hbm Hh Hlazy Hfd.
    apply (exec_step_only segs _ _ [] (mkCfg ms' model)).
    + apply (sstep_instr segs ms model ms' model); [exact Hh | exact Hsvc |].
      rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
    + intros evs st Hss. exact (sstep_instr_inv segs ms model ms' evs st Hlazy Hsvc Hstep Hss).
    + eapply exec_conseq; [exact (IH Hbr Hbm Hh Hlazy Hfd) |]. intros tr o H. cbn [app]. exact H.
Qed.

Lemma twm_exec : forall ms model bufs code,
  twm ms model bufs code ->
  bufs_modeled bufs ->
  m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
  OmniRun.exec segs (mkCfg ms model) (twm_post bufs code (m_fs model)).
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros ms model bufs code Hte. exact (proj1 twm_exec_mut ms model bufs
  code Hte). Qed.

Lemma twm_star_admits : forall ms model bufs code,
  twm ms model bufs code ->
  bufs_modeled bufs ->
  m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
  exists c, star segs (mkCfg ms model) (wevents bufs ++ [ExitEv code (m_fs model)]) c.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model bufs code Hte Hbm Hh Hlazy Hfd.
  destruct (exec_realizes _ _ _ (twm_exec ms model bufs code Hte Hbm Hh Hlazy Hfd))
    as (tr & [c' | c'] & Hm & Heq & Hx); [| destruct Hx].
  subst tr. destruct (mexec_halt_star _ _ _ _ Hm c' eq_refl) as (Hstar & _).
  exists c'. exact Hstar.
Qed.

Lemma twm_star_only : forall ms model bufs code,
  twm ms model bufs code ->
  bufs_modeled bufs ->
  m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
  forall tr c, star segs (mkCfg ms model) tr c ->
    is_prefix tr (wevents bufs ++ [ExitEv code (m_fs model)]).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model bufs code Hte Hbm Hh Hlazy Hfd tr c Hstar.
  destruct (exec_realizes _ _ _
              (exec_star _ _ _ _ _ (twm_exec ms model bufs code Hte Hbm Hh Hlazy Hfd) Hstar))
    as (tr' & o & _ & Heq & _).
  rewrite <- Heq. apply is_prefix_app.
Qed.

(* ================================================================= *)
(* tmw: deterministic prefix, then the branching mmap                *)
(* ================================================================= *)

Inductive tmw : machine_state -> Model -> list (list byte) -> word
                -> list (list byte) -> word -> Prop :=
| tmw_mmap : forall ms model x8 bf cf bs cs,
    ms_svc_pending ms = Some x8 ->
    bv_unsigned x8 = 222%Z ->
    mmap_args_ok ms ->
    place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
      (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false ->
    (forall e, In e mmap_errnos ->
       twm (advance_past_svc (set_gpr0 ms (errno_ret e))) model bf cf) ->
    (forall a, grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true ->
       twm (advance_past_svc (apply_effect ms (mkEffect a [] [(a, page_round_up (ms_gpr ms 1))])))
           (mmap_model a (page_round_up (ms_gpr ms 1)) model) bs cs) ->
    (exists a, grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true) ->
    tmw ms model bf cf bs cs
| tmw_step : forall ms ms' model bf cf bs cs,
    ms_svc_pending ms = None ->
    RiscvSemantics.step segs ms = MachineOk ms' ->
    tmw ms' model bf cf bs cs ->
    tmw ms model bf cf bs cs.

Lemma msteps_tmw : forall ms ms' model bf cf bs cs,
  msteps segs ms ms' -> tmw ms' model bf cf bs cs -> tmw ms model bf cf bs cs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' model bf cf bs cs H; induction H; [auto|].
  intro Hw. eapply tmw_step; eauto.
Qed.

(** Raw-ecall-record constructor for the mmap node: the register file
    and memory are exposed, and the two continuations are collapsed to
    [mkst] form ([adv_set] / [adv_mmap_grant]). *)
Lemma tmw_mmap_rec : forall regs pc mem rom model bf cf bs cs,
  bv_unsigned (getr regs 17) = 222%Z ->
  reg_get regs 11 <> Z_to_bv 64 0 ->
  reg_get regs 12 = Z_to_bv 64 3 ->
  reg_get regs 13 = Z_to_bv 64 34 ->
  reg_get regs 14 = Z_to_bv 64 (-1) ->
  reg_get regs 15 = Z_to_bv 64 0 ->
  place_declined_b (m_kernel model) (m_vmmaps model) (reg_get regs 10)
    (page_round_up_Z (bv_unsigned (reg_get regs 11))) = false ->
  (forall e, In e mmap_errnos ->
     twm (mkst (regupd regs 10 (errno_ret e)) (v_addi pc 4) mem rom) model bf cf) ->
  (forall a, grant_ok (reg_get regs 10) model a (page_round_up_Z (bv_unsigned (reg_get regs 11))) = true ->
     twm (mkst (regupd regs 10 a) (v_addi pc 4)
               (zfill a (page_round_up (reg_get regs 11)) mem) rom)
         (mmap_model a (page_round_up (reg_get regs 11)) model) bs cs) ->
  (exists a, grant_ok (reg_get regs 10) model a (page_round_up_Z (bv_unsigned (reg_get regs 11))) = true) ->
  tmw {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
         ms_svc_pending := Some (getr regs 17); ms_resv := None; ms_fcsr := fp_csr;
         ms_mem := mem; ms_rom := rom |}
      model bf cf bs cs.
Proof using fx segs. ltac2:(PinC.pin_clear [@fx; @segs]).
  intros regs pc mem rom model bf cf bs cs H17 H11 H12 H13 H14 H15
    Hdecl Hfail Hsucc Hex.
  assert (E11 : Z_to_bv 5 (10 + Z.of_nat 1) = (11 : reg)) by (apply bv_eq; reflexivity).
  assert (E12 : Z_to_bv 5 (10 + Z.of_nat 2) = (12 : reg)) by (apply bv_eq; reflexivity).
  assert (E13 : Z_to_bv 5 (10 + Z.of_nat 3) = (13 : reg)) by (apply bv_eq; reflexivity).
  assert (E14 : Z_to_bv 5 (10 + Z.of_nat 4) = (14 : reg)) by (apply bv_eq; reflexivity).
  assert (E15 : Z_to_bv 5 (10 + Z.of_nat 5) = (15 : reg)) by (apply bv_eq; reflexivity).
  eapply tmw_mmap.
  - cbn [ms_svc_pending]. reflexivity.
  - exact H17.
  - unfold mmap_args_ok, ms_gpr. cbn [ms_regs].
    rewrite E11, E12, E13, E14, E15.
    auto.
  - unfold ms_gpr. cbn [ms_regs]. rewrite E11. exact Hdecl.
  - intros e HIn. rewrite adv_set. apply Hfail; assumption.
  - intros a Hg. rewrite adv_mmap_grant.
    unfold ms_gpr in *. cbn [ms_regs] in *. rewrite E11 in *.
    apply Hsucc. exact Hg.
  - unfold ms_gpr. cbn [ms_regs]. rewrite E11. exact Hex.
Qed.

(* ----------------------------------------------------------------- *)
(* One-step inversion for the mmap config.                           *)
(* ----------------------------------------------------------------- *)

Lemma sstep_mmap_inv : forall ms model x8 evs st,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 222%Z ->
  mmap_args_ok ms ->
  place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
    (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false ->
  sstep segs (mkCfg ms model) evs st ->
  evs = [] /\
  ((exists e, In e mmap_errnos /\
      st = SNext (mkCfg (advance_past_svc (set_gpr0 ms (errno_ret e))) model)) \/
   (exists a, grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true /\
      st = SNext (mkCfg (advance_past_svc (apply_effect ms (mkEffect a [] [(a, page_round_up (ms_gpr ms 1))])))
                        (mmap_model a (page_round_up (ms_gpr ms 1)) model)))).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 evs st Hh Hlazy Hsvc Hno Hargs Hdecl Hss.
  inversion Hss; subst; try congruence.
  - (* sstep_syscall *)
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0) |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (mmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3) as (Hevs & Hcase);
      subst evs0
    end.
    split; [reflexivity|].
    destruct Hcase as [(e & HIn & -> & ->) | (a & Hg & -> & ->)].
    + left. exists e.
      match goal with
      | Hmat : materialize_model_accesses model _ = Some _ |- _ =>
        rewrite (materialize_model_accesses_no_lazy _ _ Hlazy) in Hmat;
        inversion Hmat; subst
      end.
      split; [assumption |].
      rewrite apply_effect_no_write. reflexivity.
    + match goal with
      | Hmat : materialize_model_accesses (mmap_model a _ model) _ = Some _ |- _ =>
        rewrite (materialize_model_accesses_no_lazy _ _
          (eq_trans (mmap_model_lazy _ _ _) Hlazy)) in Hmat;
        inversion Hmat; subst
      end.
      right. exists a. auto.
  - (* sstep_syscall_materialization_fault: no lazy range can fault *)
    exfalso.
    match goal with
    | H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      Hmat : materialize_model_accesses ?model' _ = None |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (mmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3)
        as (_ & Hcase);
      destruct Hcase as [(? & ? & ? & Hm) | (? & ? & ? & Hm)]; subst model';
      [ rewrite (materialize_model_accesses_no_lazy _ _ Hlazy) in Hmat
      | rewrite (materialize_model_accesses_no_lazy _ _
          (eq_trans (mmap_model_lazy _ _ _) Hlazy)) in Hmat ];
      discriminate
    end.
  - (* sstep_exit *)
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      H6 : m_halted ?model' = Some ?code |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (mmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3) as (_ & Hcase);
      destruct Hcase as [(? & ? & ? & Hm) | (? & ? & ? & Hm)]; subst model';
      [ rewrite Hh in H6; discriminate
      | rewrite mmap_model_halted, Hh in H6; discriminate ]
    end.
  - (* sstep_killed: the same two shapes, through
       [State.m_killed_of_m_halted_none] *)
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      H6 : m_killed ?model' = Some ?sig |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (mmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3) as (_ & Hcase);
      destruct Hcase as [(e & _ & _ & Hm) | (a & _ & _ & Hm)]; subst model';
      [ rewrite (m_killed_of_m_halted_none _ Hh) in H6; discriminate
      | assert (Hhn : m_halted
                        (mmap_model a (page_round_up (ms_gpr ms 1)) model) = None)
          by (rewrite mmap_model_halted; exact Hh);
        rewrite (m_killed_of_m_halted_none _ Hhn) in H6; discriminate ]
    end.
  - (* sstep_syscall_unmodeled *)
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model Unmodeled |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      exact (mmap_no_unmodeled segs ms x8 model Hno Hargs Hdecl H3)
    end.
Qed.

(* ----------------------------------------------------------------- *)
(* Trace characterization of [tmw].                                  *)
(* ----------------------------------------------------------------- *)

(** The omni reading of [tmw]: every execution takes one of the two
    branches at the mmap node and then runs its [twm] straight line. *)
Definition tmw_post (bf : list (list byte)) (cf : word) (bs : list (list byte)) (cs : word)
    (fs : Fs.Fs) : post :=
  fun tr o => (tr = wevents bf ++ [ExitEv cf fs] /\ exits_with cf tr o)
              \/ (tr = wevents bs ++ [ExitEv cs fs] /\ exits_with cs tr o).

Lemma tmw_exec : forall ms model bf cf bs cs,
  tmw ms model bf cf bs cs ->
  bufs_modeled bf -> bufs_modeled bs ->
  m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
  OmniRun.exec segs (mkCfg ms model) (tmw_post bf cf bs cs (m_fs model)).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model bf cf bs cs Hte.
  induction Hte as
    [ms model x8 bf cf bs cs Hsvc Hno Hargs Hdecl Hfail Hsucc Hex
    | ms ms' model bf cf bs cs Hsvc Hstep Hte IH];
    intros Hbf Hbs Hh Hlazy Hfd.
  - (* tmw_mmap: the errno branches and the grants are exactly the successors *)
    apply exec_step; [exact Hh | | |].
    + eexists; eexists.
      apply (sstep_syscall segs ms model x8 (mkEffect (errno_ret ENOMEM) [] []) model model []).
      * exact Hh.
      * exact Hsvc.
      * apply mmap_fail_ok; [exact Hno | exact Hargs | apply ENOMEM_in_mmap_errnos | exact Hdecl].
      * exact Hh.
      * apply materialize_model_accesses_no_lazy. exact Hlazy.
    + intros evs Hss.
      destruct (sstep_mmap_inv ms model x8 evs SError Hh Hlazy Hsvc Hno Hargs Hdecl Hss)
        as (_ & [(e & _ & Habs) | (a & _ & Habs)]); discriminate Habs.
    + intros evs c' Hss.
      destruct (sstep_mmap_inv ms model x8 evs (SNext c') Hh Hlazy Hsvc Hno Hargs Hdecl Hss)
        as (-> & [(e & He & Hc') | (a & Hg & Hc')]); injection Hc' as ->.
      * (* failure: the first straight line *)
        eapply exec_conseq; [exact (twm_exec _ _ _ _ (Hfail e He) Hbf Hh Hlazy Hfd) |].
        intros tr o (Heq & Hx). left. split; [cbn [app]; exact Heq | exact Hx].
      * (* success: the second, at the mapped model *)
        set (n := page_round_up (ms_gpr ms 1)) in *.
        assert (Hh' : m_halted (mmap_model a n model) = None)
          by (rewrite mmap_model_halted; exact Hh).
        assert (Hfd' : fd1chan (mmap_model a n model))
          by (apply mmap_model_fd1chan; exact Hfd).
        eapply exec_conseq;
          [exact (twm_exec _ _ _ _ (Hsucc a Hg) Hbs Hh'
                    (eq_trans (mmap_model_lazy _ _ _) Hlazy) Hfd') |].
        intros tr o (Heq & Hx). right. split; [| exact Hx].
        cbn [app]. rewrite Heq, mmap_model_fs. reflexivity.
  - (* tmw_step *)
    apply (exec_step_only segs _ _ [] (mkCfg ms' model)).
    + apply (sstep_instr segs ms model ms' model); [exact Hh | exact Hsvc |].
      rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
    + intros evs st Hss. exact (sstep_instr_inv segs ms model ms' evs st Hlazy Hsvc Hstep Hss).
    + eapply exec_conseq; [exact (IH Hbf Hbs Hh Hlazy Hfd) |]. intros tr o H. cbn [app]. exact H.
Qed.

Lemma tmw_star_admits_fail : forall ms model bf cf bs cs,
  tmw ms model bf cf bs cs ->
  bufs_modeled bf ->
  m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
  exists c, star segs (mkCfg ms model) (wevents bf ++ [ExitEv cf (m_fs model)]) c.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model bf cf bs cs Hte.
  induction Hte as
    [ms model x8 bf cf bs cs Hsvc Hno Hargs Hdecl Hfail Hsucc Hex
    | ms ms' model bf cf bs cs Hsvc Hstep Hte IH]; intros Hbm Hh Hlazy Hfd.
  - destruct (twm_star_admits _ _ _ _ (Hfail ENOMEM ENOMEM_in_mmap_errnos)
                Hbm Hh Hlazy Hfd) as [c Hstar].
    rewrite <- apply_effect_no_write in Hstar.
    exists c.
    replace (wevents bf ++ [ExitEv cf (m_fs model)])
      with ([] ++ (wevents bf ++ [ExitEv cf (m_fs model)])) by reflexivity.
    eapply star_step; [| exact Hstar].
    apply (sstep_syscall segs ms model x8 (mkEffect (errno_ret ENOMEM) [] [])
             model model []).
    + exact Hh.
    + exact Hsvc.
    + apply mmap_fail_ok; [exact Hno | exact Hargs | apply ENOMEM_in_mmap_errnos | exact Hdecl].
    + exact Hh.
    + apply materialize_model_accesses_no_lazy. exact Hlazy.
  - destruct (IH Hbm Hh Hlazy Hfd) as [c Hstar].
    exists c.
    replace (wevents bf ++ [ExitEv cf (m_fs model)])
      with ([] ++ (wevents bf ++ [ExitEv cf (m_fs model)])) by reflexivity.
    eapply star_step; [| exact Hstar].
    apply (sstep_instr segs ms model ms' model); [assumption | assumption |].
    rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
Qed.

Lemma tmw_star_admits_succ : forall ms model bf cf bs cs,
  tmw ms model bf cf bs cs ->
  bufs_modeled bs ->
  m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
  exists c, star segs (mkCfg ms model) (wevents bs ++ [ExitEv cs (m_fs model)]) c.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model bf cf bs cs Hte.
  induction Hte as
    [ms model x8 bf cf bs cs Hsvc Hno Hargs Hdecl Hfail Hsucc Hex
    | ms ms' model bf cf bs cs Hsvc Hstep Hte IH]; intros Hbm Hh Hlazy Hfd.
  - destruct Hex as [a Hg].
    set (n := page_round_up (ms_gpr ms 1)) in *.
    assert (Hh' : m_halted (mmap_model a n model) = None)
      by (rewrite mmap_model_halted; exact Hh).
    assert (Hfd' : fd1chan (mmap_model a n model))
      by (apply mmap_model_fd1chan; exact Hfd).
    destruct (twm_star_admits _ _ _ _ (Hsucc a Hg) Hbm Hh'
                (eq_trans (mmap_model_lazy _ _ _) Hlazy) Hfd') as [c Hstar].
    rewrite mmap_model_fs in Hstar.
    exists c.
    replace (wevents bs ++ [ExitEv cs (m_fs model)])
      with ([] ++ (wevents bs ++ [ExitEv cs (m_fs model)])) by reflexivity.
    eapply star_step; [| exact Hstar].
    apply (sstep_syscall segs ms model x8 (mkEffect a [] [(a, n)])
             (mmap_model a n model) (mmap_model a n model) []).
    + exact Hh.
    + exact Hsvc.
    + apply mmap_succ_ok; [exact Hno | exact Hargs | exact Hdecl | exact Hg].
    + exact Hh'.
    + apply materialize_model_accesses_no_lazy.
      exact (eq_trans (mmap_model_lazy _ _ _) Hlazy).
  - destruct (IH Hbm Hh Hlazy Hfd) as [c Hstar].
    exists c.
    replace (wevents bs ++ [ExitEv cs (m_fs model)])
      with ([] ++ (wevents bs ++ [ExitEv cs (m_fs model)])) by reflexivity.
    eapply star_step; [| exact Hstar].
    apply (sstep_instr segs ms model ms' model); [assumption | assumption |].
    rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
Qed.

(** The two candidate traces. *)
Definition two_traces (bf : list (list byte)) (cf : word)
    (bs : list (list byte)) (cs : word)
    (fs : Fs.Fs) (tr : list event) : Prop :=
  is_prefix tr (wevents bf ++ [ExitEv cf fs]) \/
  is_prefix tr (wevents bs ++ [ExitEv cs fs]).

Lemma tmw_star_only : forall ms model bf cf bs cs,
  tmw ms model bf cf bs cs ->
  bufs_modeled bf -> bufs_modeled bs ->
  m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
  forall tr c, star segs (mkCfg ms model) tr c ->
    two_traces bf cf bs cs (m_fs model) tr.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model bf cf bs cs Hte Hbf Hbs Hh Hlazy Hfd tr c Hstar.
  destruct (exec_realizes _ _ _
              (exec_star _ _ _ _ _ (tmw_exec ms model bf cf bs cs Hte Hbf Hbs Hh Hlazy Hfd) Hstar))
    as (tr' & o & _ & [(Heq & _) | (Heq & _)]); [left | right];
    rewrite <- Heq; apply is_prefix_app.
Qed.

(* ----------------------------------------------------------------- *)
(* No-error characterization.                                        *)
(* ----------------------------------------------------------------- *)

(** No-error: a corollary of [tmw_exec]. *)
Lemma tmw_no_error : forall ms model bf cf bs cs,
  m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
  tmw ms model bf cf bs cs ->
  bufs_modeled bf -> bufs_modeled bs ->
  ~ reaches_error segs (mkCfg ms model).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model bf cf bs cs Hh Hlazy Hfd Hte Hbf Hbs. apply exec_no_error.
  eapply exec_conseq; [exact (tmw_exec ms model bf cf bs cs Hte Hbf Hbs Hh Hlazy Hfd) |].
  intros tr o [(_ & Hx) | (_ & Hx)]; exact (exits_with_never_errors _ _ _ Hx).
Qed.

(** Bites: the judgments name the outcome, so the other readings of the
    same runs are refuted — neither shape errors, [twm] exits with no
    other code, and neither branch of [tmw] alone is the whole run
    (whenever the two traces are not prefixes of one another). *)
Lemma twm_exec_not_errors : forall ms model bufs code,
  twm ms model bufs code ->
  bufs_modeled bufs ->
  m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
  ~ OmniRun.exec segs (mkCfg ms model) OmniRun.errors.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model bufs code Hte Hbm Hh Hlazy Hfd Hex.
  destruct (exec_realizes _ _ _ Hex) as (tr & o & Hm & Herr).
  destruct (exec_sound _ _ _ (twm_exec ms model bufs code Hte Hbm Hh Hlazy Hfd) _ _ Hm)
    as (_ & Hx).
  exact (exits_with_never_errors _ _ _ Hx Herr).
Qed.

Lemma twm_exec_code_unique : forall ms model bufs code,
  twm ms model bufs code ->
  bufs_modeled bufs ->
  m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
  forall code', OmniRun.exec segs (mkCfg ms model) (exits_with code') -> code' = code.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model bufs code Hte Hbm Hh Hlazy Hfd code' Hex.
  destruct (exec_realizes _ _ _ (twm_exec ms model bufs code Hte Hbm Hh Hlazy Hfd))
    as (tr & [c' | c'] & Hm & _ & Hx); [| destruct Hx].
  pose proof (exec_sound _ _ _ Hex _ _ Hm) as Hx'.
  cbn [exits_with] in Hx, Hx'. destruct Hx as (Hx & _). destruct Hx' as (Hx' & _).
  rewrite Hx in Hx'. injection Hx' as ->. reflexivity.
Qed.

Lemma tmw_exec_not_errors : forall ms model bf cf bs cs,
  tmw ms model bf cf bs cs ->
  bufs_modeled bf -> bufs_modeled bs ->
  m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
  ~ OmniRun.exec segs (mkCfg ms model) OmniRun.errors.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model bf cf bs cs Hte Hbf Hbs Hh Hlazy Hfd Hex.
  destruct (exec_realizes _ _ _ Hex) as (tr & o & Hm & Herr).
  destruct (exec_sound _ _ _ (tmw_exec ms model bf cf bs cs Hte Hbf Hbs Hh Hlazy Hfd) _ _ Hm)
    as [(_ & Hx) | (_ & Hx)]; exact (exits_with_never_errors _ _ _ Hx Herr).
Qed.

(* The single-trace reading of the failure tail is refuted whenever the
   success trace is not a prefix of it: the success branch is realised. *)
Lemma tmw_exec_not_fail_only : forall ms model bf cf bs cs,
  tmw ms model bf cf bs cs ->
  bufs_modeled bs ->
  m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
  ~ is_prefix (wevents bs ++ [ExitEv cs (m_fs model)]) (wevents bf ++ [ExitEv cf (m_fs model)]) ->
  ~ OmniRun.exec segs (mkCfg ms model) (twm_post bf cf (m_fs model)).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model bf cf bs cs Hte Hbs Hh Hlazy Hfd Hnp Hex.
  destruct (tmw_star_admits_succ ms model bf cf bs cs Hte Hbs Hh Hlazy Hfd) as (c & Hstar).
  destruct (exec_realizes _ _ _ (exec_star _ _ _ _ _ Hex Hstar)) as (tr' & o & _ & Heq & _).
  apply Hnp. rewrite <- Heq. apply is_prefix_app.
Qed.

Lemma tmw_exec_not_succ_only : forall ms model bf cf bs cs,
  tmw ms model bf cf bs cs ->
  bufs_modeled bf ->
  m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
  ~ is_prefix (wevents bf ++ [ExitEv cf (m_fs model)]) (wevents bs ++ [ExitEv cs (m_fs model)]) ->
  ~ OmniRun.exec segs (mkCfg ms model) (twm_post bs cs (m_fs model)).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model bf cf bs cs Hte Hbf Hh Hlazy Hfd Hnp Hex.
  destruct (tmw_star_admits_fail ms model bf cf bs cs Hte Hbf Hh Hlazy Hfd) as (c & Hstar).
  destruct (exec_realizes _ _ _ (exec_star _ _ _ _ _ Hex Hstar)) as (tr' & o & _ & Heq & _).
  apply Hnp. rewrite <- Heq. apply is_prefix_app.
Qed.

End WithSegs.

(* ================================================================= *)
(* Run-level packaging and the equivalence glue                      *)
(* ================================================================= *)

Lemma two_traces_prefix_closed : forall bf cf bs cs fs tr tr',
  two_traces bf cf bs cs fs tr -> is_prefix tr' tr -> two_traces bf cf bs cs fs tr'.
Proof using . ltac2:(PinC.pin_clear []).
  intros bf cf bs cs fs tr tr' [H | H] Hp;
    [left | right]; eapply is_prefix_trans; eauto.
Qed.

(** The run-level lemmas below are about a launch with a reader on the
    far end of fd 1 ([CatSim.fd1chan]): a reader-gone write KILLS the
    process, so the write nodes these derivations take do not describe
    that launch. *)
Lemma mmap_obs_iff_te : forall segs pc ph sp brk0 mb rnd lim inp bf cf bs cs,
  tmw segs (init_machine_state segs pc ph sp mb rnd inp)
      (with_vdso (Vdso.vdso_run_init (ed_vdso rnd))
         (init_model (segments_reserved segs) brk0 mb sp lim inp)) bf cf bs cs ->
  bufs_modeled bf -> bufs_modeled bs ->
  in_channel_reader inp = true ->
  forall tr, obs_trace segs (init_config segs pc ph sp brk0 mb rnd lim inp) tr
             <-> two_traces bf cf bs cs (in_fs inp) tr.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs pc ph sp brk0 mb rnd lim inp bf cf bs cs Hte Hbf Hbs Hr tr.
  unfold init_config in *.
  set (ms := init_machine_state segs pc ph sp mb rnd inp) in *.
  set (m0 := with_vdso (Vdso.vdso_run_init (ed_vdso rnd))
               (init_model (segments_reserved segs) brk0 mb sp lim inp)) in *.
  assert (Hh : m_halted m0 = None) by reflexivity.
  assert (Hlazy : m_vm_lazy m0 = []) by reflexivity.
  assert (Hfd : fd1chan m0)
    by exact (init_model_fd1chan (segments_reserved segs) brk0 mb sp lim inp Hr).
  assert (Hfs : m_fs m0 = in_fs inp) by reflexivity.
  split.
  - intros (tr' & c & Hstar & Hp).
    pose proof (tmw_star_only segs ms _ bf cf bs cs Hte Hbf Hbs Hh Hlazy Hfd
                  tr' c Hstar) as H2.
    rewrite Hfs in H2.
    eapply two_traces_prefix_closed; eauto.
  - intros [Hp | Hp].
    + destruct (tmw_star_admits_fail segs ms _ bf cf bs cs Hte Hbf Hh Hlazy Hfd)
        as [c Hstar].
      rewrite Hfs in Hstar.
      exists (wevents bf ++ [ExitEv cf (in_fs inp)]), c. split; assumption.
    + destruct (tmw_star_admits_succ segs ms _ bf cf bs cs Hte Hbs Hh Hlazy Hfd)
        as [c Hstar].
      rewrite Hfs in Hstar.
      exists (wevents bs ++ [ExitEv cs (in_fs inp)]), c. split; assumption.
Qed.

Lemma mmap_no_error_run_te : forall segs pc ph sp brk0 mb rnd lim inp bf cf bs cs,
  tmw segs (init_machine_state segs pc ph sp mb rnd inp)
      (with_vdso (Vdso.vdso_run_init (ed_vdso rnd))
         (init_model (segments_reserved segs) brk0 mb sp lim inp)) bf cf bs cs ->
  bufs_modeled bf -> bufs_modeled bs ->
  in_channel_reader inp = true ->
  ~ reaches_error segs (init_config segs pc ph sp brk0 mb rnd lim inp).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs pc ph sp brk0 mb rnd lim inp bf cf bs cs Hte Hbf Hbs Hr.
  unfold init_config.
  apply (tmw_no_error segs _
           (with_vdso (Vdso.vdso_run_init (ed_vdso rnd))
              (init_model (segments_reserved segs) brk0 mb sp lim inp)) bf cf bs cs);
    [reflexivity | reflexivity
    | exact (init_model_fd1chan (segments_reserved segs) brk0 mb sp lim inp Hr)
    | exact Hte | exact Hbf | exact Hbs].
Qed.

(** The [Equivalence]-level equivalence for two one-mmap binaries whose
    failure tails and success tails agree. *)
(** The run-level omni judgment and equivalence of a fail-or-succeed
    mmap run, at the two role budgets. *)
Lemma mmap_omni_run_te : forall segs pc ph sp brk0 mb rnd lim inp bf cf bs cs,
  tmw (run_segments segs inp sp mb)
      (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp)
      (with_vdso (Vdso.vdso_run_init (ed_vdso rnd))
         (init_model (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp lim inp)) bf cf bs cs ->
  bufs_modeled bf -> bufs_modeled bs ->
  in_channel_reader inp = true ->
  omni_run (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) inp (tmw_post bf cf bs cs (in_fs inp)).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs pc ph sp brk0 mb rnd lim inp bf cf bs cs Hte Hbf Hbs Hr.
  cbn [omni_run]. unfold init_config.
  exact (tmw_exec (run_segments segs inp sp mb) _ _ bf cf bs cs Hte Hbf Hbs eq_refl eq_refl
           (init_model_fd1chan (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp lim inp
              Hr)).
Qed.

Lemma mmap_omni_strong_equiv_te :
  forall source_segs rpc rph rsp rbrk rmb rrnd target_segs apc aph asp abrk amb arnd bf cf bs cs inp,
  tmw (run_segments source_segs inp rsp rmb)
      (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
      (with_vdso (Vdso.vdso_run_init (ed_vdso rrnd))
         (init_model (segments_reserved (run_segments source_segs inp rsp rmb)) rbrk rmb rsp
            source_alloc_limit inp)) bf cf bs cs ->
  tmw (run_segments target_segs inp asp amb)
      (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
      (with_vdso (Vdso.vdso_run_init (ed_vdso arnd))
         (init_model (segments_reserved (run_segments target_segs inp asp amb)) abrk amb asp
            target_alloc_limit inp)) bf cf bs cs ->
  bufs_modeled bf -> bufs_modeled bs ->
  in_channel_reader inp = true ->
  omni_strong_equiv (mkImage source_segs rpc rph) (mkImage target_segs apc aph)
                    (mkEntry rsp rbrk rmb rrnd) (mkEntry asp abrk amb arnd) inp.
Proof using . ltac2:(PinC.pin_clear []).
  intros source_segs rpc rph rsp rbrk rmb rrnd target_segs apc aph asp abrk amb arnd bf cf bs cs inp
    Hsource Htarget Hbf Hbs Hr.
  split.
  { cbn [img_segments].
    eapply coexec_conseq;
      [apply exec_coexec;
       exact (mmap_omni_run_te source_segs rpc rph rsp rbrk rmb rrnd source_alloc_limit inp bf cf bs cs
                Hsource Hbf Hbs Hr) |].
    intros tr o [(_ & Hx) | (_ & Hx)];
      exact (never_errors_covered _ _ _ (exits_with_never_errors _ _ _ Hx)). }
  right. split.
  - apply trace_equiv_iff_omni. intro tr. cbn.
    rewrite (mmap_obs_iff_te (run_segments source_segs inp rsp rmb) rpc rph rsp rbrk rmb rrnd
               source_alloc_limit inp bf cf bs cs
               Hsource Hbf Hbs Hr tr).
    rewrite (mmap_obs_iff_te (run_segments target_segs inp asp amb) apc aph asp abrk amb arnd
               target_alloc_limit inp bf cf bs cs
               Htarget Hbf Hbs Hr tr).
    reflexivity.
  - apply bh_errors_iff. cbn.
    apply (mmap_no_error_run_te (run_segments target_segs inp asp amb) apc aph asp abrk amb arnd
             target_alloc_limit inp bf cf bs cs
             Htarget Hbf Hbs Hr).
Qed.

Lemma mmap_strong_equiv_te :
  forall source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim bf cf bs cs inp,
  tmw (run_segments source_segs inp rsp rmb)
      (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
      (with_vdso (Vdso.vdso_run_init (ed_vdso rrnd))
         (init_model (segments_reserved (run_segments source_segs inp rsp rmb)) rbrk rmb rsp
            rlim inp)) bf cf bs cs ->
  tmw (run_segments target_segs inp asp amb)
      (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
      (with_vdso (Vdso.vdso_run_init (ed_vdso arnd))
         (init_model (segments_reserved (run_segments target_segs inp asp amb)) abrk amb asp
            alim inp)) bf cf bs cs ->
  bufs_modeled bf -> bufs_modeled bs ->
  in_channel_reader inp = true ->
  Equivalence.modeled (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
  /\ Equivalence.equiv (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
                       (run (mkImage target_segs apc aph) alim (mkEntry asp abrk amb arnd) inp).
Proof using . ltac2:(PinC.pin_clear []).
  intros source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim bf cf bs cs inp
    Hsource Htarget Hbf Hbs Hr.
  split.
  { apply no_error_run_modeled.
    apply (mmap_no_error_run_te (run_segments source_segs inp rsp rmb) rpc rph rsp rbrk rmb rrnd
             rlim inp bf cf bs cs
             Hsource Hbf Hbs Hr). }
  right. split.
  - intro tr. cbn.
    rewrite (mmap_obs_iff_te (run_segments source_segs inp rsp rmb) rpc rph rsp rbrk rmb rrnd
               rlim inp bf cf bs cs
               Hsource Hbf Hbs Hr tr).
    rewrite (mmap_obs_iff_te (run_segments target_segs inp asp amb) apc aph asp abrk amb arnd
               alim inp bf cf bs cs
               Htarget Hbf Hbs Hr tr).
    reflexivity.
  - cbn. apply (mmap_no_error_run_te (run_segments target_segs inp asp amb) apc aph asp abrk amb
                  arnd alim inp bf cf bs cs
                  Htarget Hbf Hbs Hr).
Qed.
End WithFP1.

(* When mmap may refuse, and what follows from a refusal and from a grant: mmap_refusable, mmap_errnos_when_ok,
   mmap_errnos_when_incl, grant_not_errno_all, mmap_grant_not_refusal, mmap_errno_refusal, mmap_family_off,
   mmap_refusable_no_grant, mmap_errno_not_spurious. *)
Definition mmap_refusable (ms : machine_state) (model : Model) : bool :=
  mmap_grant_refusable (ms_gpr ms 3) model (page_round_up_Z (bv_unsigned (ms_gpr ms 1))).

Lemma mmap_errnos_when_ok : forall b, errnos_ok (mmap_errnos_when b) = true.
Proof. destruct b; reflexivity. Qed.

Lemma mmap_errnos_when_incl : forall b e, In e (mmap_errnos_when b) -> In e mmap_errnos.
Proof. intros [|] e H; [exact H | destruct H]. Qed.

Lemma grant_not_errno_all : forall hint model a n,
  (0 <= n)%Z -> grant_ok hint model a n = true ->
  errno_ret_in mmap_errnos a = false.
Proof.
  intros hint model a n Hn Hg.
  destruct (grant_ok_unpack _ _ _ _ Hg) as (_ & _ & Hce & _).
  apply errno_ret_in_below; [reflexivity|].
  alloc_top_bounds. unfold two_pow_64 in *. lia.
Qed.

Lemma mmap_grant_not_refusal : forall segs ms model x8 a,
  bv_unsigned x8 = 222%Z ->
  grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true ->
  refusal_b (sys_input segs ms x8) model a = false.
Proof.
  intros segs ms model x8 a Hno Hg. unfold refusal_b. rewrite in_sysno_sys_input, Hno. cbn -[mmap_errnos].
  change (errno_ret_in mmap_errnos a = false).
  apply (grant_not_errno_all (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1)))); [|exact Hg].
  apply page_round_up_Z_nonneg; pose proof (u64_range (ms_gpr ms 1)); lia.
Qed.

Lemma mmap_errno_refusal : forall segs ms model x8 e,
  bv_unsigned x8 = 222%Z -> In e mmap_errnos ->
  refusal_b (sys_input segs ms x8) model (errno_ret e) = true.
Proof.
  intros segs ms model x8 e Hno He. unfold refusal_b. rewrite in_sysno_sys_input, Hno. cbn -[mmap_errnos].
  change (errno_ret_in mmap_errnos (errno_ret e) = true). apply errno_ret_in_intro. exact He.
Qed.

Lemma mmap_family_off : forall segs ms x8,
  bv_unsigned x8 = 222%Z -> injected_family_off alloc_forced_cfg (sys_input segs ms x8) = true.
Proof. intros segs ms x8 Hno. unfold injected_family_off. rewrite in_sysno_sys_input, Hno. reflexivity. Qed.

Lemma mmap_refusable_no_grant : forall ms model a,
  mmap_args_ok ms -> mmap_refusable ms model = true ->
  grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false.
Proof.
  intros ms model a Ha Hr. destruct (grant_ok _ _ _ _) eqn:Hg; [|reflexivity]. exfalso.
  pose proof Ha as (_ & _ & Hflags & _ & _).
  destruct (grant_ok_unpack _ _ _ _ Hg) as (H1 & H2 & H3 & H4 & H5).
  unfold mmap_refusable, mmap_grant_refusable in Hr. rewrite Hflags in Hr.
  unfold mmap_noreserve_backed_ok in Hr.
  assert (Hnr : mmap_noreserve_b (Z_to_bv 64 34) = false) by (vm_compute; reflexivity).
  rewrite Hnr, (proj2 (Z.leb_le _ _) H5) in Hr.
  rewrite (vm_gap_available_complete (m_vmmaps model) _ a) in Hr; [discriminate Hr| | assumption..].
  apply page_round_up_Z_nonneg; pose proof (u64_range (ms_gpr ms 1)); lia.
Qed.

Lemma mmap_errno_not_spurious : forall segs ms model x8 e,
  bv_unsigned x8 = 222%Z -> mmap_args_ok ms -> mmap_refusable ms model = true ->
  ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) model (mkEffect (errno_ret e) [] []).
Proof.
  intros segs ms model x8 e Hno Ha Hr (_ & _ & (eff' & m' & evs' & Hspec' & Hnr')).
  destruct (mmap_ok_inv segs ms x8 model eff' m' evs' Hno Ha Hspec') as (_ & [(e' & He' & -> & _) | (a & Hg & -> & _)]).
  - cbn [eff_ret] in Hnr'. rewrite (mmap_errno_refusal segs ms model x8 e' Hno He') in Hnr'. discriminate Hnr'.
  - rewrite (mmap_refusable_no_grant ms model a Ha Hr) in Hg. discriminate Hg.
Qed.

(** A filtered errno answer needs the model to be refusable. *)
End MmapSim.
