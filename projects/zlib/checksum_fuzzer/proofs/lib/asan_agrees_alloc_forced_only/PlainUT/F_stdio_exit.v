(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_stdio_exit.v (lines 1-20 and 35-180),
   at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 1 section lemma;
   stdio_exit_proof proved by zshared/P5se2.v's stdio_exit_walk (the code of __stdio_exit, __ofl_lock and __lock read by
   code_okb checks) in place of its own walk; the unused lemma bv_eqb_refl and Ltacs if_refl and if_lit removed; the
   Require of F_stdout_write removed, as another of its Requires already loads it (the Import of F_stdout_write kept).
   *)
(* Modified by Theorem Labs, 2026-12: 2 Local redefinitions of tactics from Stdlib's Zify, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require and Import lines load Link/W_Ubsan_1a.v in the place of the removed
   PlainUT files that it replaces. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is removed. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import MonadX.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio Prog.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require Import F_syscalls StdioFiles Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require F_stdio_write.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require W_Ubsan_1a.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.F_stdio_write
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.F_stdout_write
  W_Ubsan_1a.F_fwritex_stdout.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0 Require Import PImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require MachineStepsAndNumberGoals
  Mem.
Import MachineStepsAndNumberGoals.Step Mem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ITreeA StepF ExecF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import CodeAt SymPlain P5lock P5se2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).

Lemma impl_post_evt' : forall {R} (t : itree node R) (Q Q' : R -> machine_state -> Prop) ms,
  impl psegs (at_node psegs) t Q ms -> (forall r ms', Q r ms' -> evt psegs (Q' r) ms') ->
  impl psegs (at_node psegs) t Q' ms.
Proof.
  induction t as [r|n k IH]; intros Q Q' ms H HQ; cbn in *.
  - eapply evt_cut; [exact H|]. intros ms' H'. apply HQ. exact H'.
  - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. eapply IH; eauto.
Qed.
Lemma implM_post_evt' : forall {St A} (c : M St A) s Q Q' ms,
  implM psegs c s Q ms -> (forall a s' ms', Q a s' ms' -> evt psegs (Q' a s') ms') ->
  implM psegs c s Q' ms.
Proof.
  intros St A c s Q Q' ms H HQ. unfold implM in *. eapply impl_post_evt'; [exact H|].
  intros [|[a s']] ms' H'; cbn in *; [apply evt_done; exact I| apply HQ; exact H'].
Qed.

Section StdioExit.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis get_set : forall s so, get_so (set_so so s) = so.
  Hypothesis set_set : forall s so so', set_so so' (set_so so s) = set_so so' s.
  Hypothesis set_get : forall s, set_so (get_so s) s = s.

  Theorem stdio_exit_proof : stdio_exit_spec_stmt get_so set_so.
  Proof using St get_so set_so get_set set_set set_get. ltac2:(PinC.pin_clear [@St; @get_so; @set_so; @get_set;
    @set_set; @set_get]).
    assert (C0 : code_ok psegs Symbols.Ubsan.s___stdio_exit (__stdio_exit_items Symbols.Ubsan.s___ofl_lock
      Symbols.Ubsan.s___stdin_used Symbols.Ubsan.s___lockfile Symbols.Ubsan.s___stdout_used
      Symbols.Ubsan.s___stderr_used))
      by (apply code_okb_sound; vm_compute; reflexivity).
    assert (C1 : code_ok psegs Symbols.Ubsan.s___ofl_lock (__ofl_lock_items Symbols.Ubsan.s_ofl_lock
      Symbols.Ubsan.s___lock))
      by (apply code_okb_sound; vm_compute; reflexivity).
    assert (C2 : code_ok psegs Symbols.Ubsan.s___lock (__lock_items Symbols.Ubsan.s___libc_p3))
      by (apply code_okb_sound; vm_compute; reflexivity).
    assert (C3 : code_ok psegs (Symbols.Ubsan.s___lock + 504) __lock_ret_items)
      by (apply code_okb_sound; vm_compute; reflexivity).
  unfold stdio_exit_spec_stmt. intros until tm1. intros ST LIBC OFL SIN SOU SEU SOF SEF GOT GUARD MI -> LO GLO SP47.
  destruct SOF as (flags & mode & tail & bufbytes & FC & FL72 & BUF & BUFP & BUFL & INACT).
  destruct SEF as (eflags & emode & ee & ewend & etail & EFC).
  pose proof (stdio_exit_walk get_so set_so psegs (atnP (at_node psegs)) fstP allF 0x10000 Symbols.Ubsan.Seg.top
    Symbols.Ubsan.s___stdio_exit Symbols.Ubsan.s___ofl_lock Symbols.Ubsan.s___lock Symbols.Ubsan.s___lockfile
    Symbols.Ubsan.s___stdin_used Symbols.Ubsan.s___stdout_used Symbols.Ubsan.s___stderr_used Symbols.Ubsan.s_ofl_lock
    Symbols.Ubsan.s___libc_p3 wfn_of lbf_of so_after RSTDOUT RSTDOUT_BUF RSTDERR Symbols.Ubsan.s___stdio_close
    Symbols.Ubsan.s___stdio_seek got_ssp ssp_guard GLOBALS_TOP Symbols.Ubsan.Sec.e_bss
    (proj1 C0) (proj2 C0) (proj1 C1) (proj2 C1) (proj1 C2) (proj2 C2)
    (proj1 C3) (proj2 C3) ltac:(vm_compute; reflexivity)) as W.
  match type of W with ?H -> _ => assert (ZHW : H) end.
  { clear W. intros ra' sp' gp' tp' t0' t1' t2' s0' s1' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' s9'
      s10' s11' t3' t4' t5' t6' F' fc' m' st flags' mode' tail' lo' canary Kw ACT FC' FL64 BUFB' BUFL' E0 E1 E2 ST' LO'
      GLO' GOT' GRD' MI' RS R0 SP' KW.
    rewrite (ret_pc_even (wfn_of (get_so st))) by (unfold wfn_of; destruct (so_first (get_so st)); cbn; lia).
    eapply implF_epost_mono.
    { apply (impl_implF_eq_e psegs (at_node psegs) _
               (fun p => stdout_writefn_post get_so set_so ra' sp' gp' tp' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9'
                           s10' s11' F' fc' flags' mode' tail' (zlength (@nil Z)) lo' canary m' st (fst p) (snd p))).
      exact (stdout_writefn_spec get_so set_so get_set set_set ra' sp' gp' tp' t0' t1' t2' s0' s1' a0' a1' a2' a3' a4'
               a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' t3' t4' t5' t6' F' fc' m' st flags' mode' tail' []
               0 lo' canary ACT FC' FL64 BUFB' BUFL' (bytes_at_nil psegs m' 0 ltac:(lia)) E0 E1 E2 ST' LO' GLO'
               (conj GOT' GRD') MI' ltac:(lia) ltac:(unfold zlength; simpl; lia) SP' ltac:(unfold zlength; simpl; lia)
               (or_introl eq_refl)). }
    intros [u st'] R' ms' [ER PO]. split; [exact ER|]. cbn [fst snd] in PO |- *.
    destruct PO as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6''
                    & m'' & -> & MU & WM & MI'' & ST'' & FC'' & [GOT'' GRD''] & ->).
    destruct u. apply KW; assumption. }
  specialize (W ZHW). clear ZHW.
  unfold implM. apply (implF_impl_e psegs (at_node psegs) _
    (fun p ms' => stdio_exit_post set_so ra sp gp (Z_to_bv 64 RTP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo
                    guard m s (fst p) (snd p) ms')).
  eapply (@implF_epost_mono _ _ _ _ _ _ _ (fun p R' ms' => R' = allF /\ stdio_exit_post set_so ra sp gp
                                  (Z_to_bv 64 RTP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo guard m s (fst p)
                                  (snd p) ms') _ _).
  2:{ intros a R' ms' [_ H]. exact H. }
  apply (W ra sp gp (Z_to_bv 64 RTP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m lo s guard 0 flags mode tail bufbytes _ _ _ _ _ _ ST
           LIBC OFL SIN (or_introl eq_refl) SOU SEU FC FL72 BUF BUFP BUFL INACT EFC).
  - exists eflags, emode, (Z_to_bv 64 0xffffffff), 0, Symbols.Ubsan.s___stdio_close, ewend, ee, 0,
      Symbols.Ubsan.s___stdio_write, Symbols.Ubsan.s___stdio_seek, RSTDERR_BUF, 0, 2, etail.
    reflexivity.
  - exact GOT.
  - exact GUARD.
  - exact MI.
  - exact LO.
  - exact GLO.
  - apply rng_allF; unfold GLOBALS_TOP in GLO; lia.
  - apply rng_allF; lia.
  - apply rng_allF; lia.
  - exact SP47.
  - intros E0 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU WM MI' ST' FC' BUF' EFC' GOT' GUARD'.
    unfold stdio_exit_post.
    exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', (get_so s), m'.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact ST'|].
    split; [rewrite set_get; reflexivity|].
    split; [exists flags, mode, tail, bufbytes; split; [exact FC'|]; split; [exact FL72|]; split; [exact BUF'|];
            split; [exact BUFP|]; split; [exact BUFL|exact INACT]|].
    split; [exact E0|].
    split; [exists eflags, emode, ee, ewend, etail; exact EFC'|].
    split; [exact GOT' | exact GUARD'].
  - intros NE t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU WM MI' ST' FC' BUF' EFC' GOT' GUARD'.
    unfold stdio_exit_post.
    exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', (so_after (get_so s)), m'.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact ST'|].
    split; [reflexivity|].
    split.
    { exists flags, mode, tail, bufbytes. split; [exact FC'|]. split; [exact FL72|]. split; [exact BUF'|].
      split; [reflexivity|]. split; [unfold zlength; cbn; lia|]. intros X; discriminate X. }
    split; [reflexivity|].
    split; [exists eflags, emode, ee, ewend, etail; exact EFC'|].
    split; [exact GOT' | exact GUARD'].
  Qed.
End StdioExit.

Theorem stdio_exit_proof_ps : stdio_exit_spec_stmt ps_so set_so_ps.
Proof.
  apply stdio_exit_proof.
  - intros s so. reflexivity.
  - intros s so so'. reflexivity.
  - intros [mm b f so]. reflexivity.
Qed.
