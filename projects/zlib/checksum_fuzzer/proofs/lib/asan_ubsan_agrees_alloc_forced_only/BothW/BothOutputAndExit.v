(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); Proof using lines that clear unused section variables on 19 section
   lemmas; its Require lines now load Link/W_AsanUbsan_P8.v (module W_AsanUbsan_P8.F_stdout_write) in the place of the
   file that held that text before; addresses that Symbols.AsanUbsan names are written as those names. *)
(* Modified by Theorem Labs, 2026-12: 21 Local redefinitions of tactics from Stdlib's Zify, PreOmega and
   Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the walk of __fwritex for stdout is made once up to the test of the length, and
   the case split on a newline in the data comes just before that test; before, the part up to the test was walked
   twice; 1 comment is new. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 3
   section lemmas; its Require lines now load Link/W_AsanUbsan_P8.v (module W_AsanUbsan_P8.F_stdout_write) in the place
   of the file that held that text before; addresses that Symbols.AsanUbsan names are written as those names. *)
(* Modified by Theorem Labs, 2026-12: 18 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and LibA/StepF.v, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 6
   section lemmas; addresses that Symbols.v names written as those names. *)
(* Modified by Theorem Labs, 2026-12: its redefinition of BothW.F_module_dtor.hstep made Local; a
   name for the body it gives BothW.F_module_dtor.hstep; 18 Local redefinitions of tactics from
   Stdlib's Zify and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v
   and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; removed the Require of RtCells, which it does not use; lia's
   entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise;
   Proof using lines that clear unused section variables on 19 section lemmas; the definition AAEF_ARGC removed (no
   text uses it); 3 definitions and lemmas that only the ck/ copies used moved to ck/C8.v. *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 4 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; a qualified name
   that could also mean another module has more of its path in front; lines that got too long are broken; 4 comments are
   removed in the modules F_fwritex_stdout (1), F_stdio_exit (1), F_module_dtor (1), ADriver_iface (1); a new comment
   says what the modules hold; the proofs are the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/F_fwritex_stdout.v,
   sha256 779e1910699c3547c1f33e2b150bc4ae19bdc463480fdfe043a0bdd5887aea07;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/F_stdio_exit.v,
   sha256 6df44dc26f664e1bc93ecafdf1685c902bfea9d02856da055fbea05f96a19aa4;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/F_module_dtor.v,
   sha256 83c77b71b3d189e8ec0f3e200a6bbfdacb200514c3ec2fc1c1b533ffd5cf186f;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ADriver_iface.v,
   sha256 8571b2fbe95223dd7ff8ec3fddf58655459b6700cf01cdb11e690b0193c01218. *)
(* 4 modules, each named after the file that it was; other files name them BothOutputAndExit.<module>. What they
   hold:
   - musl's stream functions in the ASan+UBSan build: F_fwritex_stdout, F_stdio_exit;
   - the exit path of the ASan+UBSan build: F_module_dtor;
   - statements about functions of the ASan+UBSan build, with the definitions that they use: ADriver_iface. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool NArith.NArith.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu
  LinuxProcessSem.StackLayout LinuxProcessSem.Specs.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim Stdio Monad Prog
  Driver STree ProgramModel AsanCtrl AsanEmbed ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require RunDraw SFModel
  F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel Symbols.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require ITree Nodes Decode SysStep
  Tac Image MachineStepsAndNumberGoals Arr FP.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require F_syscalls
  BothStatementsAndOutput F_stdio_write BothMemoryFunctionsAndOutput StdioFiles Stdio_kit BImg MonadF RtCells BothExit
  F_memset AProto BothStatementsAndWalkKit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require W_AsanUbsan_P8.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Shadow SysStepF ITreeA StepF
  StrwF ExecF.

Module F_fwritex_stdout.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import Prelim Stdio.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Section CANSEC1. Context {rc : runConstT}.
Lemma combine_app1 {A B} : forall (l1 : list A) (l2 : list B) a b,
  length l1 = length l2 -> combine (l1 ++ [a]) (l2 ++ [b]) = combine l1 l2 ++ [(a, b)].
Proof using . ltac2:(PinC.pin_clear []).
  induction l1 as [|x l1 IH]; intros [|y l2] a b L; cbn in *; try discriminate; [reflexivity|].
  rewrite IH by lia. reflexivity.
Qed.

Lemma after_last_nl_snoc : forall s c,
  after_last_nl (s ++ [c]) = if c =? 10 then zlength s + 1 else after_last_nl s.
Proof using . ltac2:(PinC.pin_clear []).
  intros s c. unfold after_last_nl. rewrite length_app. cbn [length]. rewrite Nat.add_1_r, seq_S, map_app. cbn [map].
  rewrite combine_app1 by (rewrite length_map, length_seq; reflexivity).
  rewrite fold_left_app. cbn [fold_left fst snd]. unfold zlength. rewrite Nat.add_0_l. destruct (c =? 10); reflexivity.
Qed.

Lemma after_last_nl_nil : after_last_nl [] = 0.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

Lemma after_last_nl_app_nonl : forall s t, ~ In 10 t -> after_last_nl (s ++ t) = after_last_nl s.
Proof using . ltac2:(PinC.pin_clear []).
  intros s t. induction t as [|c t IH] using rev_ind; intros NI.
  - rewrite app_nil_r. reflexivity.
  - rewrite app_assoc, after_last_nl_snoc. rewrite in_app_iff in NI. cbn in NI.
    destruct (Z.eqb_spec c 10); [exfalso; apply NI; right; left; lia|]. apply IH. intros H; apply NI; left; exact H.
Qed.

Lemma after_last_nl_found : forall s t, ~ In 10 t -> after_last_nl (s ++ 10 :: t) = zlength s + 1.
Proof using . ltac2:(PinC.pin_clear []).
  intros s t NI. change (s ++ 10 :: t) with (s ++ [10] ++ t). rewrite app_assoc, after_last_nl_app_nonl by exact NI.
  rewrite after_last_nl_snoc. rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma after_last_nl_range : forall s, 0 <= after_last_nl s <= zlength s.
Proof using . ltac2:(PinC.pin_clear []).
  induction s as [|c s IH] using rev_ind. { rewrite after_last_nl_nil. unfold zlength. cbn. lia. }
  rewrite after_last_nl_snoc. unfold zlength in *. rewrite length_app. cbn [length]. destruct (c =? 10); lia.
Qed.

End CANSEC1.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep.
Import SFModel.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.
Import F_fmt_fp_lib.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls
  BothStatementsAndOutput.F_printf_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.F_stdio_write
  BothMemoryFunctionsAndOutput.F_fwritex_gen.
Import W_AsanUbsan_P8.F_stdout_write.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.StdioFiles
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Stdio_kit.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Stdio_kit.
Import BImg.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.MonadF
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.RtCells.
Import Shadow SysStepF.
Import ITree.Exc.
Local Ltac is_concrete_map R ::= is_concrete_map_of_tac R.
Local Ltac map_cbv_get ::= map_cbv_get_of_tac.
Local Ltac map_cbv_set ::= map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= mem_after_store_opt_of_tac.
Local Ltac solve_load ::= solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::= step_core_of_stepfast segs R F pc fc rv
  m ro.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= zstep_of_stepfast.
Local Ltac zs_idioms ::= zs_idioms_sf.
Local Ltac zs_idioms_in H ::= zs_idioms_sf_in H.
Local Ltac zs_wrap e ::= zs_wrap_land e.
Local Ltac zs_wrap_in e H ::= zs_wrap_land_in e H.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= zstep_of_stepf.
Local Ltac Lia.lia ::= lia_tuned.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= lazymatch goal with |- acc_in _ (wa ?e, ?n) => change (wa e) with (Z_to_bv 64 e : word); solve_acc1 end.

Section CANSEC2. Context {rc : runConstT}.
Lemma zb_app : forall a b, zb (a ++ b) = zb a ++ zb b.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold zb. apply map_app. Qed.
Lemma zb_length : forall a, length (zb a) = length a.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold zb. apply length_map. Qed.
Lemma zb_to_bytes : forall l, zb l = to_bytes l.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma zb_firstn : forall n l, zb (firstn n l) = firstn n (zb l).
Proof using . ltac2:(PinC.pin_clear []). intros. unfold zb. rewrite firstn_map. reflexivity. Qed.
Lemma zb_skipn : forall n l, zb (skipn n l) = skipn n (zb l).
Proof using . ltac2:(PinC.pin_clear []). intros. unfold zb. rewrite skipn_map. reflexivity. Qed.

Lemma split_at_znth : forall (cs : list Z) i, 0 <= i < zlength cs ->
  cs = firstn (Z.to_nat i) cs ++ znth cs i :: skipn (Z.to_nat (i + 1)) cs.
Proof using . ltac2:(PinC.pin_clear []).
  intros cs i Hi. unfold zlength in Hi.
  rewrite <- (firstn_skipn (Z.to_nat i) cs) at 1. f_equal.
  replace (Z.to_nat (i + 1)) with (1 + Z.to_nat i)%nat by lia. rewrite <- skipn_skipn.
  unfold znth. destruct (Z.ltb_spec i 0); [lia|].
  rewrite <- (Nat.add_0_r (Z.to_nat i)) at 2. rewrite <- (nth_skipn _ cs 0 0%Z).
  destruct (skipn (Z.to_nat i) cs) as [|c rest] eqn:E.
  - exfalso. apply (f_equal (@length Z)) in E. rewrite length_skipn in E. cbn in E. lia.
  - reflexivity.
Qed.

Section Scan.
  Variables (RNG : footprint) (ra sp gp tp t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem).
  Variables (wpos S l : Z) (bs : list Z).
  Variable POST : machine_state -> Prop.
  Hypothesis SRC : bytes_at bsegs m S (zb bs).
  Hypothesis LEN : zlength bs = l.
  Hypothesis BYT : Forall (fun c => 0 <= c < 256) bs.
  Hypothesis L1 : 1 <= l.
  Hypothesis LHI : l < 2^62.
  Hypothesis RS : rng RNG S l.

  Definition scan_st (k : Z) (a3 : word) : machine_state :=
    MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x8f11c) fc None m (seg_rom bsegs).
  Hypothesis NF : forall a3,
    after_last_nl bs = 0 ->
    evtF bsegs RNG POST (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - l)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 l) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x8f134) fc None m (seg_rom bsegs)).
  Hypothesis FD : forall k a3,
    0 <= k < l -> after_last_nl bs = l - k ->
    evtF bsegs RNG POST (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x8f158) fc None m (seg_rom bsegs)).

  Lemma scan_loop : forall (n : nat) k a3,
    Z.of_nat n = l - k -> 0 <= k < l ->
    ~ In 10 (skipn (Z.to_nat (l - k)) bs) ->
    evtF bsegs RNG POST (scan_st k a3).
  Proof using RNG ra sp gp tp t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m wpos S l bs POST SRC LEN BYT
    L1 LHI RS NF FD. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2; @a4; @a5; @a6; @a7; @s6; @s7; @s8;
    @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc; @m; @wpos; @S; @l; @bs; @POST; @SRC; @LEN; @BYT; @L1; @LHI; @RS; @NF;
    @FD]).
    induction n as [|n IH]; intros k a3 Hn Hk NI; [lia|].
    unfold scan_st.
    pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite zb_length in BS. unfold zlength in LEN.
    assert (RD : ov_read_bytes bsegs m (wa (S + (l - 1 - k))) 1 = Some [Z_to_bv 8 (znth bs (l - 1 - k))]).
    { rewrite (bytes_at_read bsegs m S (zb bs) (l - 1 - k) 1 SRC) by (rewrite ?zb_length; lia).
      f_equal. unfold zb. rewrite skipn_map, firstn_map. unfold znth.
      destruct (Z.ltb_spec (l - 1 - k) 0); [lia|].
      destruct (skipn (Z.to_nat (l - 1 - k)) bs) as [|c rest] eqn:E.
      - exfalso. apply (f_equal (@length Z)) in E. rewrite length_skipn in E. cbn in E. lia.
      - cbn [firstn map]. f_equal. f_equal. rewrite <- (Nat.add_0_r (Z.to_nat (l - 1 - k))), <- (nth_skipn _ bs 0 0%Z), E. reflexivity. }
    pose proof (proj1 (List.Forall_forall _ _) BYT) as BYT'.
    assert (CR : 0 <= znth bs (l - 1 - k) < 256).
    { unfold znth. destruct (Z.ltb_spec (l - 1 - k) 0); [lia|]. apply BYT'. apply nth_In. lia. }
    pose proof (split_at_znth bs (l - 1 - k) ltac:(unfold zlength; lia)) as SPL.
    replace (l - 1 - k + 1) with (l - k) in SPL by lia.
    step.
    replace (Z_to_bv 64 (S + l + (-1 - k)) : word) with (wa (S + (l - 1 - k))) by (unfold wa; f_equal; lia).
    step.
    unfold zxb. rewrite (unsigned_lit8 _ CR).
    step. if_cases Hnl; zify_cond Hnl.
    - apply FD; [lia|].
      rewrite Hnl in SPL. rewrite SPL at 1. rewrite after_last_nl_found by exact NI.
      unfold zlength. rewrite length_firstn. lia.
    - step. step. step.
      if_cases Hend; zify_cond Hend.
      +
        replace (Z_to_bv 64 (-1 - k + -1) : word) with (Z_to_bv 64 (-1 - (k + 1)) : word) by (f_equal; lia).
        apply (IH (k + 1)).
        { clear - Hn. lia. }
        { clear - Hk Hend. lia. }
        { replace (Z.to_nat (l - (k + 1))) with (Z.to_nat (l - 1 - k)) by (clear - Hk; lia).
          rewrite SPL at 1. rewrite skipn_app. rewrite skipn_firstn_comm, Nat.sub_diag, firstn_O, length_firstn.
          replace (Z.to_nat (l - 1 - k) - Nat.min (Z.to_nat (l - 1 - k)) (length bs))%nat with 0%nat by (clear - Hk LEN; lia).
          cbn [skipn app]. intros [H|H]; [clear - H Hnl; lia| exact (NI H)]. }
      +
        replace (Z_to_bv 64 (-1 - k + -1) : word) with (Z_to_bv 64 (-1 - l) : word) by (f_equal; clear - Hend; lia).
        replace (Z_to_bv 64 (k + 1) : word) with (Z_to_bv 64 l : word) by (f_equal; exact Hend).
        apply NF.
        rewrite <- (app_nil_l bs). rewrite after_last_nl_app_nonl; [reflexivity|].
        rewrite SPL at 1. replace (Z.to_nat (l - 1 - k)) with 0%nat by (clear - Hend Hk; lia). cbn [firstn app].
        intros [H|H]; [clear - H Hnl; lia | exact (NI H)].
  Qed.
End Scan.

Lemma zbv_sub_wrap : forall e k, Z_to_bv 64 (bv_unsigned (Z_to_bv 64 e) - k) = Z_to_bv 64 (e - k).
Proof using . ltac2:(PinC.pin_clear []).
  intros e k. apply MachineStepsAndNumberGoals.ZBridge.Z_to_bv_eqm. rewrite unsigned_lit_wrap. rewrite
    Zminus_mod_idemp_l. reflexivity.
Qed.

Lemma CB_prefix_bytes_at : forall m A n (bb : list byte) (p : list byte),
  rw_cells bsegs m A [CB n bb] -> firstn (length p) bb = p -> bytes_at bsegs m A p.
Proof using . ltac2:(PinC.pin_clear [@m]).
  intros m A n bb p H E.
  pose proof (rw_cells_bytes_at _ _ _ _ H) as B. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  rewrite <- E. rewrite <- (firstn_skipn (length p) bb) in B.
  exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) B)).
Qed.


Lemma ashsafe_stdout : forall wpos l, 0x5f51a0 <= wpos -> 0 <= l ->
  ashsafe [(Symbols.AsanUbsan.s___stdout_FILE + 40, Symbols.AsanUbsan.s___stdout_FILE + 48); (wpos, wpos + l)].
Proof using . ltac2:(PinC.pin_clear [@wpos; @l]). intros wpos l H1 H2. unfold ashsafe; cbn [disjoint_from]. repeat
  split; lia. Qed.
Lemma appW_stdout : forall wpos l, wpos + l <= 0x5f55a0 ->
  appW [(Symbols.AsanUbsan.s___stdout_FILE + 40, Symbols.AsanUbsan.s___stdout_FILE + 48); (wpos, wpos + l)].
Proof using . ltac2:(PinC.pin_clear [@wpos; @l]). intros wpos l H. apply appW_cons; [left; cbn; unfold KLOW; lia|].
  apply appW_cons; [left; cbn; unfold KLOW; lia|]. apply appW_nil. Qed.
Lemma RBstdout_facts : r_lo RBstdout = 0x5f51a0 /\ r_hi RBstdout = 0x5f55a0 /\ r_rlo RBstdout = 0x5f5180 /\ r_rhi RBstdout = 0x5f55c0.
Proof using . ltac2:(PinC.pin_clear []). repeat split; reflexivity. Qed.

Theorem fwritex_stdout_proof : fwritex_stdout_stmt.
Proof using . ltac2:(PinC.pin_clear [@SRC; @BYT; @bs; @S; @m; @RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2; @wpos; @a4; @a5;
  @a6; @a7; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc]).
  unfold fwritex_stdout_stmt, out_stmt. intros St get_so set_so GS SS. intros until canary.
  intros SINK SRC BYT BSL -> -> ST LO GLO SPHI TOP SSP MI SEPF SEPB SEPS1 SEPS2 SEPS3.
  intros KH ENV RS1 IN1 RB1 INB RSTK RIMG RSRC RFP RBUF RSH1 RSH2 S47.
  pose proof (rclean_shclean _ _ RS1) as SH1. pose proof (rclean_lt _ _ RS1) as LT1. unfold inreg in IN1. destruct IN1 as [IN1a IN1b].
  pose proof (rclean_shclean _ _ RB1) as SH2. pose proof RBstdout_facts as (ER1 & ER2 & ER3 & ER4).
  rewrite ER1, ER2, ER3, ER4 in SH2. unfold rrng in RSH1, RSH2. rewrite ER3, ER4 in RSH2. clear INB.
  destruct SINK as (ACT & flags & mode & tail & bufbytes & FC & FL104 & BUF & BUFP & BUFL).
  unfold OUT_DEPTH, GLOBALS_TOP, STDOUT_BUFSIZ in *.
  change bsegs with bsegs in *.
  pose proof SSP as SSP0.
  destruct SSP as [GOT GUARD]. change bsegs with bsegs in GOT, GUARD. unfold got_ssp, ssp_guard in GOT, GUARD.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite zb_length in BS.
  assert (LSB : length (zb bs) = length bs) by apply zb_length.
  pose proof (bv_unsigned_in_range 64 a0) as RA0. unfold bv_modulus in RA0.
  remember (get_so st) as so eqn:ESO.
  set (buf := so_buf so) in *.
  assert (LZ : 0 <= zlength buf) by (unfold zlength; lia).
  assert (LS : 0 <= zlength bs) by (unfold zlength; lia).
  pose proof (rw_cells_bound _ _ _ _ BUF) as BB. cbn [cells_size csize Nat.add] in BB.
  assert (LBB : length bufbytes = 1024%nat) by (destruct BUF as [[WF _] _]; cbn in WF; exact (proj1 WF)).
  assert (LTB : length (to_bytes buf) = length buf) by (unfold to_bytes; apply length_map).
  set (S := bv_unsigned a0) in *.
  assert (EA0 : a0 = Z_to_bv 64 S) by (subst S; symmetry; apply Z_to_bv_bv_unsigned).
  assert (FL64 : Z.land (bv_unsigned flags) 64 = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.eq_dec i 6) as [->|NE].
    - pose proof (f_equal (fun z => Z.testbit z 6) FL104) as T. cbn beta in T. rewrite Z.land_spec, Z.bits_0 in T.
      change (Z.testbit 64 6) with true in T |- *. change (Z.testbit 104 6) with true in T. exact T.
    - change 64 with (2^6). rewrite Z.pow2_bits_eqb by lia.
      destruct (Z.eqb_spec 6 i); [lia|]. apply Bool.andb_false_r. }
  assert (BUFB : bytes_at bsegs m RSTDOUT_BUF (to_bytes buf)).
  { eapply CB_prefix_bytes_at; [exact BUF|]. rewrite LTB. exact BUFP. }
  unfold zlength in *. unfold file_cells in FC.
  unfold stdout_fwritex, stdout_towrite.
  apply (implAM_updso get_so set_so). rewrite <- ESO, ACT.
  apply (implAM_rdso get_so). rewrite GS.
  set (st1 := set_so so st).
  assert (ESO1 : get_so st1 = so) by (unfold st1; apply GS).
  change (so_buf so) with buf. unfold STDOUT_BUFSIZ. cbv beta. unfold zlength.
  destruct (1024 - Z.of_nat (length buf) <? Z.of_nat (length bs)) eqn:CMP.
  -
    pose proof (proj1 (Z.ltb_lt _ _) CMP) as CMP'.
    eapply implAM_evt.
    { eapply (fwx_nofit RNG) with (lo := lo); [exact FC | exact EA0 | reflexivity | reflexivity | lia | lia | lia | lia
        | destruct (so_first so); lia | destruct (so_first so); reflexivity | exact ST | lia | lia | exact MI | lia | exact RSTK | exact RFP]. }
    cbv beta. intros ms1 PO.
    destruct PO as (t0' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & MU1 & WM1 & MI1 & ST1).
    transport_after_call bsegs m m1 MU1 WM1.
    replace (Z_to_bv 64 (if so_first so then Symbols.AsanUbsan.s___stdout_write
      else Symbols.AsanUbsan.s___stdio_write) : word) with (Z_to_bv 64 (wfn_of (get_so st1)) : word)
      by (rewrite ESO1; reflexivity).
    eapply implAM_mono.
    { eapply (stdout_writefn_spec get_so set_so GS SS RNG) with (lo := lo) (S := S) (flags := flags) (mode := mode) (tail := tail) (canary := canary);
        [ rewrite ESO1; exact ACT
        | unfold stdout_cells, wfn_of, lbf_of, file_cells; rewrite ESO1; exact FC
        | exact FL64
        | rewrite ESO1; exact BUFB
        | rewrite ESO1; unfold zlength; exact BUFL
        | rewrite <- zb_to_bytes; exact SRC
        | reflexivity | reflexivity | reflexivity
        | exact ST1 | unfold STDOUT_WRITE_DEPTH; lia | unfold GLOBALS_TOP in *; lia
        | split; [exact GOT | exact GUARD] | exact MI1
        | lia | unfold zlength; lia
        | right; unfold zlength; split; lia
        | solve_rng | exact RSRC | exact RIMG
        | exact SPHI | clear - S47 LSB; unfold zlength in *; lia ]. }
    cbv beta. intros [] st' ms' PO.
    destruct PO as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
    unfold STDOUT_WRITE_DEPTH in MU2.
    rewrite ESO1 in FC2 |- *.
    pose proof (rw_cells_transport bsegs _ m1 m2 _ _ BUF MU2 WM2 ltac:(cbn; lia)) as BUF2.
    pose proof (bytes_at_transport bsegs _ m1 m2 _ _ SRC MU2 ltac:(cbn; rewrite LSB; lia)) as SRC2.
    unfold out_post, SR. do 16 eexists. split; [reflexivity|].
    split. { apply (munch_trans _ m m1 m2).
             - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia.
             - eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
    split; [eapply wmono_trans; [exact WM1 | exact WM2] |]. split; [exact MI2|]. split; [exact ST2|].
    split.
    {
      unfold SINK_stdout. rewrite GS. split; [reflexivity|].
      exists flags, mode, tail, bufbytes.
      split; [unfold stdout_cells, wfn_of, lbf_of in FC2; cbn [so_after so_buf so_first so_lbf_nl] in FC2; exact FC2|].
      split; [exact FL104|]. split; [exact BUF2|]. split; [reflexivity|]. unfold zlength; cbn; lia. }
    split; [exact SSP2 | exact SRC2].
  - pose proof (proj1 (Z.ltb_ge _ _) CMP) as CMP'.
    pose proof BUF as BUF0.
    apply (rw_cells_split_CB bsegs _ _ [] 1024 bufbytes [] [length buf; 1024 - length buf]%nat) in BUF; [| cbn; lia].
    cbn [mk_CB_cells app] in BUF. rewrite BUFP in BUF.
    apply (proj1 (rw_cells_app bsegs _ _ [_] _)) in BUF. destruct BUF as [BUFa BUFb].
    cbn [cells_size csize Nat.add] in BUFb. rewrite Nat.add_0_r in BUFb. rewrite firstn_all2 in BUFb by (rewrite length_skipn; lia).
    destruct (so_lbf_nl so) eqn:LBF.
    2: {
      apply implAM_upd. cbv beta. rewrite ESO1. unfold st1. rewrite SS.
      eapply evtF_mono.
      { eapply (fwx_fit_plain RNG ra sp gp tp t0 t1 t2 s0 s1 a0) with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (S := S)
          (Fp := RSTDOUT) (wend := RSTDOUT_BUF + 1024) (wpos := RSTDOUT_BUF + Z.of_nat (length buf)) (junk := skipn (length buf) bufbytes) (SLO1 := r_lo rs) (SHI1 := r_hi rs) (RLO1 := r_rlo rs) (RHI1 := r_rhi rs) (SLO2 := 0x5f51a0) (SHI2 := 0x5f55a0) (RLO2 := 0x5f5180) (RHI2 := 0x5f55c0);
          [ exact FC | exact BUFb | lia | exact SRC | rewrite LSB; reflexivity | exact EA0 | reflexivity | reflexivity | try lia .. ];
          first [ exact ST | exact MI | exact KH | exact ENV | exact SH1 | exact SH2 | exact RSTK | exact RIMG | exact RSRC | exact RFP | exact RBUF | exact RSH1 | exact RSH2
        | apply ashsafe_stdout; lia | apply appW_stdout; lia | solve_rng | lia ]. }
      cbv beta. intros ms' PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
      unfold out_post, SR. do 16 eexists.
      split. { reflexivity. }
      split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
      split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
      assert (GOT2 : rw_cells bsegs m2 632160 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s___stack_chk_guard)]).
      { eapply (rw_cells_transport bsegs _ m m2); [exact GOT | exact MU2 | exact WM2 | cbn; lia]. }
      assert (GUARD2 : rw_cells bsegs m2 Symbols.AsanUbsan.s___stack_chk_guard [C8 canary]).
      { eapply (rw_cells_transport bsegs _ m m2); [exact GUARD | exact MU2 | exact WM2 | cbn; lia]. }
      assert (BUFa2 : rw_cells bsegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
      { eapply (rw_cells_transport bsegs _ m m2); [exact BUFa | exact MU2 | exact WM2 | cbn; lia]. }
      split.
      {
        unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
        exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
        split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
        split; [exact FL104|].
        split.
        { assert (J : rw_cells bsegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
          { cbn [app]. apply (proj2 (rw_cells_app bsegs _ _ [_] _)); split; [exact BUFa2|].
            cbn [cells_size csize]. rewrite Nat.add_0_r. exact DST2. }
          apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
          rewrite LSB in J |- *.
          replace (length buf + (length bs + (1024 - length buf - length bs + 0)))%nat with 1024%nat in J by lia. exact J. }
        split.
        { change (so_buf so) with buf. rewrite length_app, app_assoc, firstn_app, length_app, LTB, LSB, Nat.sub_diag, firstn_O, app_nil_r.
          rewrite firstn_all2 by (rewrite length_app, LTB, LSB; lia). unfold to_bytes, zb. rewrite map_app. reflexivity. }
        change (so_buf so) with buf. unfold zlength. rewrite length_app. lia. }
      split; [split; [exact GOT2 | exact GUARD2] | exact SRC2]. }


    pose proof (after_last_nl_range bs) as IR. unfold zlength in IR.
    pose proof BUFa as BUFam. change (rw_cells bsegs m RSTDOUT_BUF [CB (length buf) (to_bytes buf)]) with (boxed (rw_cells bsegs m RSTDOUT_BUF [CB (length buf) (to_bytes buf)])) in BUFam.
    (* The walk up to the test of the length is the same with and without a newline in the data: it comes first. *)
    eapply implAM_evt. 2:{ intros ms' H; exact H. } cbv beta.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDOUT + 40, RSTDOUT + 48);
      (RSTDOUT_BUF + Z.of_nat (length buf), RSTDOUT_BUF + Z.of_nat (length buf) + Z.of_nat (length bs))] m) as MU.
    pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MUs.
    pose proof (wmono_refl bsegs m) as WM.
    rewrite EA0.
    carve_frame 64%nat ST.
    do 13 step.
    if_cases Hw; zify_cond Hw. 1:{ exfalso. clear - Hw. lia. }
    do 3 step.
    if_cases Hr; zify_cond Hr. 2:{ exfalso. rewrite land_W64, Z.mod_small in Hr by lia. clear - Hr CMP'. lia. }
    do 3 step.
    if_cases Hl; zify_cond Hl.
    1:{ exfalso. clear - Hl. replace (bv_unsigned (sx32 (Z_to_bv 64 10))) with 10 in Hl by reflexivity. lia. }
    step.
    apply evtF_done.
    destruct (0 <? after_last_nl bs) eqn:CI.
    2: {
      clear MUs.
      pose proof (proj1 (Z.ltb_ge _ _) CI) as CI'.
      apply implAM_retb. apply implAM_upd. cbv beta. rewrite ESO1. unfold st1. rewrite SS.
      replace (after_last_nl bs) with 0 by (clear - CI' IR; lia). change (skipn (Z.to_nat 0) bs) with bs.
      if_cases Hz; zify_cond Hz.
      1:{
        eapply evtF_mono.
        { eapply (fwx_tail RNG) with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (i := 0) (m0 := m) (SLO1 := r_lo rs) (SHI1 := r_hi rs) (RLO1 := r_rlo rs) (RHI1 := r_rhi rs) (SLO2 := 0x5f51a0) (SHI2 := 0x5f55a0) (RLO2 := 0x5f5180) (RHI2 := 0x5f55c0);
            [ exact FR | exact FC | exact BUFb | clear - LSB CMP'; lia | exact SRC | rewrite LSB; reflexivity | exact ST
            | clear - LO GLO; lia | clear - SPHI; lia | exact MU | exact WM | exact MI
            | try (cbn in RA0; clear - RA0 Hz LSB CMP' BUFL LZ LS SEPF SEPB SEPS1 SEPS2 SEPS3 BS GLO LO SPHI KH IN1a IN1b LT1; lia) .. ];
          first [ exact ST | exact MI | exact KH | exact ENV | exact SH1 | exact SH2 | exact RSTK | exact RIMG | exact RSRC | exact RFP | exact RBUF | exact RSH1 | exact RSH2
        | apply ashsafe_stdout; lia | apply appW_stdout; lia | solve_rng | lia ]. }
        cbv beta. intros ms' PO.
        destruct PO as (t0' & t1' & t2' & a1' & a2' & a3'' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
        unfold out_post, SR. do 16 eexists.
        split. { reflexivity. }
        split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
        split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
        destruct SSP0 as [GOTm GUARDm]. change bsegs with bsegs in GOTm, GUARDm. unfold got_ssp, ssp_guard in GOTm, GUARDm.
        assert (GOT2 : rw_cells bsegs m2 632160 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s___stack_chk_guard)]).
        { eapply (rw_cells_transport bsegs _ m m2); [exact GOTm | exact MU2 | exact WM2 | cbn; lia]. }
        assert (GUARD2 : rw_cells bsegs m2 Symbols.AsanUbsan.s___stack_chk_guard [C8 canary]).
        { eapply (rw_cells_transport bsegs _ m m2); [exact GUARDm | exact MU2 | exact WM2 | cbn; lia]. }
        assert (BUFa2 : rw_cells bsegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
        { unfold boxed in BUFam. eapply (rw_cells_transport bsegs _ m m2); [exact BUFam | exact MU2 | exact WM2 | cbn; lia]. }
        split.
        {
          unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
          exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
          split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
          split; [exact FL104|].
          split.
          { assert (J : rw_cells bsegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
            { cbn [app]. apply (proj2 (rw_cells_app bsegs _ _ [_] _)); split; [exact BUFa2|].
              cbn [cells_size csize]. rewrite Nat.add_0_r. exact DST2. }
            apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
            rewrite LSB in J |- *.
            replace (length buf + (length bs + (1024 - length buf - length bs + 0)))%nat with 1024%nat in J by lia. exact J. }
          split.
          { change (so_buf so) with buf. rewrite length_app, app_assoc, firstn_app, length_app, LTB, LSB, Nat.sub_diag, firstn_O, app_nil_r.
            rewrite firstn_all2 by (rewrite length_app, LTB, LSB; lia). unfold to_bytes, zb. rewrite map_app. reflexivity. }
          change (so_buf so) with buf. unfold zlength. rewrite length_app. clear - CMP' LZ Hz. lia. }
        split; [split; [exact GOT2 | exact GUARD2] | exact SRC2]. }
      do 4 step.
      replace (Z_to_bv 64 (-1) : word) with (Z_to_bv 64 (-1 - 0) : word) by reflexivity.
      eapply (scan_loop RNG _ sp) with (bs := bs) (n := length bs);
        [ exact SRC | reflexivity | exact BYT | clear - Hz LS; lia | clear - BSL; lia | first [exact RSRC | unfold zlength in *; exact RSRC | solve_rng] | | | clear - Hz; lia | clear - Hz LS; lia | ].
      3:{ rewrite Z.sub_0_r, Nat2Z.id, skipn_all. intros H; exact H. }
      2:{ intros k a3x Hk Hanl. exfalso. clear - Hk Hanl CI'. lia. }
      cbv beta. intros a3x _.
      step. step.
      eapply evtF_mono.
      { eapply (fwx_tail RNG) with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (i := 0) (m0 := m) (SLO1 := r_lo rs) (SHI1 := r_hi rs) (RLO1 := r_rlo rs) (RHI1 := r_rhi rs) (SLO2 := 0x5f51a0) (SHI2 := 0x5f55a0) (RLO2 := 0x5f5180) (RHI2 := 0x5f55c0);
          [ exact FR | exact FC | exact BUFb | clear - LSB CMP'; lia | exact SRC | rewrite LSB; reflexivity | exact ST
          | clear - LO GLO; lia | clear - SPHI; lia | exact MU | exact WM | exact MI
          | try (cbn in RA0; clear - RA0 Hz LSB CMP' BUFL LZ LS SEPF SEPB SEPS1 SEPS2 SEPS3 BS GLO LO SPHI KH IN1a IN1b LT1; lia) .. ];
        first [ exact ST | exact MI | exact KH | exact ENV | exact SH1 | exact SH2 | exact RSTK | exact RIMG | exact RSRC | exact RFP | exact RBUF | exact RSH1 | exact RSH2
        | apply ashsafe_stdout; lia | apply appW_stdout; lia | solve_rng | lia ]. }
      cbv beta. intros ms' PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3'' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
      unfold out_post, SR. do 16 eexists.
      split. { reflexivity. }
      split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
      split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
      destruct SSP0 as [GOTm GUARDm]. change bsegs with bsegs in GOTm, GUARDm. unfold got_ssp, ssp_guard in GOTm, GUARDm.
      assert (GOT2 : rw_cells bsegs m2 632160 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s___stack_chk_guard)]).
      { eapply (rw_cells_transport bsegs _ m m2); [exact GOTm | exact MU2 | exact WM2 | cbn; lia]. }
      assert (GUARD2 : rw_cells bsegs m2 Symbols.AsanUbsan.s___stack_chk_guard [C8 canary]).
      { eapply (rw_cells_transport bsegs _ m m2); [exact GUARDm | exact MU2 | exact WM2 | cbn; lia]. }
      assert (BUFa2 : rw_cells bsegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
      { unfold boxed in BUFam. eapply (rw_cells_transport bsegs _ m m2); [exact BUFam | exact MU2 | exact WM2 | cbn; lia]. }
      split.
      {
        unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
        exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
        split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
        split; [exact FL104|].
        split.
        { assert (J : rw_cells bsegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
          { cbn [app]. apply (proj2 (rw_cells_app bsegs _ _ [_] _)); split; [exact BUFa2|].
            cbn [cells_size csize]. rewrite Nat.add_0_r. exact DST2. }
          apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
          rewrite LSB in J |- *.
          replace (length buf + (length bs + (1024 - length buf - length bs + 0)))%nat with 1024%nat in J by lia. exact J. }
        split.
        { change (so_buf so) with buf. rewrite length_app, app_assoc, firstn_app, length_app, LTB, LSB, Nat.sub_diag, firstn_O, app_nil_r.
          rewrite firstn_all2 by (rewrite length_app, LTB, LSB; lia). unfold to_bytes, zb. rewrite map_app. reflexivity. }
        change (so_buf so) with buf. unfold zlength. rewrite length_app. clear - CMP' LZ. lia. }
      split; [split; [exact GOT2 | exact GUARD2] | exact SRC2]. }
    pose proof (proj1 (Z.ltb_lt _ _) CI) as CI'.
    set (i := after_last_nl bs) in *. clear MU. rename MUs into MU.
    eapply implAM_evt with (P := fun ms1 => exists (k : Z) (a3x : word),
        0 <= k < Z.of_nat (length bs) /\ i = Z.of_nat (length bs) - k /\
        ms1 = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 (Z.of_nat (length bs))) (Z_to_bv 64 (RSTDOUT_BUF + Z.of_nat (length buf)))
                (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3x a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + Z.of_nat (length bs)))
                s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x8f158) fc None m0 (seg_rom bsegs)).
    {
      if_cases Hz; zify_cond Hz.
      1:{ exfalso. clear - Hz CI' IR. lia. }
      do 4 step.
      replace (Z_to_bv 64 (-1) : word) with (Z_to_bv 64 (-1 - 0) : word) by reflexivity.
      eapply (scan_loop RNG _ sp) with (bs := bs) (n := length bs);
        [ exact SRC | reflexivity | exact BYT | clear - Hz LS; lia | clear - BSL; lia | first [exact RSRC | unfold zlength in *; exact RSRC | solve_rng] | | | clear - Hz; lia | clear - Hz LS; lia | ].
      3:{ rewrite Z.sub_0_r, Nat2Z.id, skipn_all. intros H; exact H. }
      1:{ intros a3x Hanl. exfalso. clear - Hanl CI'. subst i. lia. }
      cbv beta. intros k a3x Hk Hanl.
      apply evtF_done. exists k, a3x. split; [exact Hk|]. split; [subst i; exact Hanl|]. reflexivity. }
    intros ms1 (k & a3x & Hk & Hik & ->).
    rename m0 into m1, FR into FR1, MU into MU1, WM into WM1, MI into MI1, ST into ST1.
    lazymatch type of FR1 with rw_cells _ _ _ (CB 8 ?j :: _) => set (j8 := j) in * end. clearbody j8.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; clear - RSP LO GLO; lia).
    eapply implAM_evt. 2:{ intros ms' H; exact H. } cbv beta.
    do 5 step. step.
    rewrite ?zbv_sub_wrap. rewrite ?(unsigned_lit k) by (clear - Hk BSL; lia).
    try rewrite (Z.add_opp_r (Z.of_nat (length bs)) k).
    assert (LFI : zlength (firstn (Z.to_nat i) bs) = Z.of_nat (length bs) - k).
    { unfold zlength. rewrite length_firstn. clear - Hk Hik IR. lia. }
    rewrite <- LFI.
    rewrite (ret_pc_even _) by (destruct (so_first so); cbn; lia).
    replace (Z_to_bv 64 (if so_first so then Symbols.AsanUbsan.s___stdout_write
      else Symbols.AsanUbsan.s___stdio_write) : word) with (Z_to_bv 64 (wfn_of (get_so st1)) : word)
      by (rewrite ESO1; reflexivity).
    assert (SRCa : bytes_at bsegs m1 S (to_bytes (firstn (Z.to_nat i) bs))).
    { rewrite <- (firstn_skipn (Z.to_nat i) bs), zb_app in SRC. exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) SRC)). }
    apply evtF_done.
    eapply implAM_bind.
    { eapply (stdout_writefn_spec get_so set_so GS SS RNG) with (lo := lo) (S := S) (flags := flags) (mode := mode) (tail := tail) (canary := canary);
        [ rewrite ESO1; exact ACT
        | unfold stdout_cells, wfn_of, lbf_of, file_cells; rewrite ESO1, LBF; exact FC
        | exact FL64
        | rewrite ESO1; exact BUFB
        | rewrite ESO1; unfold zlength; exact BUFL
        | exact SRCa
        | reflexivity | reflexivity | reflexivity
        | rewrite ESP; exact ST1 | rewrite ESP; unfold STDOUT_WRITE_DEPTH; clear - LO; lia | unfold GLOBALS_TOP in *; exact GLO
        | split; [exact GOT | exact GUARD] | exact MI1
        | cbn in RA0; clear - RA0; lia | clear - LFI BS Hk; lia
        | right; rewrite ESP; clear - LFI Hk SEPS1 SEPS2; split; lia
        | rewrite ESP; solve_rng
        | eapply rng_sub; [exact RSRC| clear - BS; lia| rewrite ?LFI; unfold zlength; rewrite ?length_firstn; clear - Hk Hik IR BS; lia]
        | exact RIMG
        | rewrite ESP; clear - SPHI RSP; lia | clear - LFI BS Hk S47; unfold zlength in *; lia ]. }
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
    unfold STDOUT_WRITE_DEPTH in MU2.
    rewrite ESP in MU2, ST2. rewrite ESO1 in FC2 |- *.
    apply implAM_upd. cbv beta. rewrite GS. unfold st1. rewrite !SS. cbn [so_active so_buf so_lbf_nl so_first so_after].
    assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -64) [CB 8 j8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply (rw_cells_transport bsegs _ m1 m2); [exact FR1 | exact MU2 | exact WM2 | cbn; clear - LO GLO RSP; lia]. }
    assert (BUF2 : rw_cells bsegs m2 RSTDOUT_BUF [CB 1024 bufbytes]).
    { eapply (rw_cells_transport bsegs _ m1 m2); [exact BUF0 | exact MU2 | exact WM2 | cbn; clear - GLO LO; lia]. }
    assert (SRC2 : bytes_at bsegs m2 S (zb bs)).
    { eapply (bytes_at_transport bsegs _ m1 m2); [exact SRC | exact MU2 | cbn; rewrite LSB; clear - SEPS1 SEPS2 GLO LO; lia]. }
    clear FR1 BUF0 SRC SRCa BUFa BUFb BUFB FC GOT GUARD.
    unfold stdout_cells, file_cells, wfn_of, lbf_of in FC2. cbn [so_active so_buf so_lbf_nl so_first so_after zlength length Z.of_nat] in FC2.
    rewrite Z.add_0_r, LBF in FC2.
    rewrite (ret_pc_even 586096) by (cbn; lia).
    step. if_cases Hn; zify_cond Hn. 1:{ exfalso. clear - Hn. lia. }
    step. step. step.
    rewrite ?zbv_sub_wrap. rewrite ?(unsigned_lit k) by (clear - Hk BSL; lia).
    try rewrite (Z.add_opp_r (S + Z.of_nat (length bs)) k).
    set (S2 := (S + Z.of_nat (length bs) - k) mod 2^64).
    replace (Z_to_bv 64 (S + Z.of_nat (length bs) - k) : word) with (Z_to_bv 64 S2 : word) by (subst S2; apply
      MachineStepsAndNumberGoals.ZBridge.Z_to_bv_mod64).
    assert (HS2 : 0 <= S2 < 2^64) by (subst S2; apply Z.mod_pos_bound; reflexivity).
    assert (HS2c : S2 = S + Z.of_nat (length bs) - k \/ (S2 = 0 /\ k = 0 /\ S + Z.of_nat (length bs) = 2^64)).
    { subst S2. cbn in RA0. destruct (Z.eq_dec (S + Z.of_nat (length bs) - k) (2^64)) as [E|E].
      - right. rewrite E. rewrite Z_mod_same_full. clear - E Hk BS RA0. lia.
      - left. rewrite Z.mod_small; [clear; lia|]. clear - BS Hk E RA0. lia. }
    assert (SRCk : bytes_at bsegs m2 S2 (zb (skipn (Z.to_nat i) bs))).
    { destruct (Z.eq_dec k 0) as [K0|K0].
      - replace (skipn (Z.to_nat i) bs) with (@nil Z) by (symmetry; apply skipn_all2; clear - Hik K0 IR; lia).
        apply bytes_at_nil. clear - HS2; lia.
      - destruct HS2c as [E|[_ [E _]]]; [| exfalso; exact (K0 E)]. rewrite E.
        pose proof SRC2 as X. rewrite <- (firstn_skipn (Z.to_nat i) bs), zb_app in X.
        apply (proj1 (bytes_at_app _ _ _ _ _)) in X. destruct X as [_ X]. rewrite zb_length, length_firstn in X.
        replace (S + Z.of_nat (length bs) - k) with (S + Z.of_nat (Nat.min (Z.to_nat i) (length bs))) by (clear - Hik Hk IR; lia). exact X. }
    assert (HS2e : S2 = S + Z.of_nat (length bs) - k).
    { destruct HS2c as [E|(_ & _ & E)]; [exact E|]. exfalso.
      pose proof (shclean_app_blk _ _ _ _ _ SH1) as AB. unfold app_blk, KLOW, KHIGH, KEND in AB. clear - AB E IN1a IN1b. lia. }
    xport_env ENV MU1 WM1 as ENV1. xport_env ENV1 MU2 WM2 as ENV2.
    xport_reg RS1 MU1 WM1 as RS1a. xport_reg RS1a MU2 WM2 as RS1b. pose proof (rclean_shclean _ _ RS1b) as SH1b.
    xport_reg RB1 MU1 WM1 as RB1a. xport_reg RB1a MU2 WM2 as RB1b. pose proof (rclean_shclean _ _ RB1b) as SH2b. rewrite ER1, ER2, ER3, ER4 in SH2b.
    eapply evtF_mono.
    { eapply (fwx_tail RNG) with (lo := lo) (cap := 1024%nat) (src := zb (skipn (Z.to_nat i) bs)) (m0 := m2) (S := S2) (SLO1 := r_lo rs) (SHI1 := r_hi rs) (RLO1 := r_rlo rs) (RHI1 := r_rhi rs) (SLO2 := 0x5f51a0) (SHI2 := 0x5f55a0) (RLO2 := 0x5f5180) (RHI2 := 0x5f55c0);
        [ exact FR2 | exact FC2 | exact BUF2
        | rewrite zb_length, length_skipn; clear - CMP' LZ; lia
        | exact SRCk
        | rewrite zb_length, length_skipn; clear - Hik Hk IR; lia
        | exact ST2
        | clear - LO GLO; lia | clear - SPHI; lia | apply munch_refl | apply wmono_refl | exact MI2
        | try (cbn in RA0; clear - RA0 HS2 HS2c LFI Hik Hk IR LSB CMP' BUFL LZ LS SEPF SEPB SEPS1 SEPS2 SEPS3 BS GLO LO SPHI KH IN1a IN1b LT1; lia) .. ];
        first [ exact ST2 | exact MI2 | exact KH | exact ENV2 | exact SH1b | exact SH2b | exact RSTK | exact RIMG | exact RFP | exact RBUF | exact RSH1 | exact RSH2
              | apply ashsafe_stdout; lia | apply appW_stdout; lia
              | rewrite HS2e; solve_rng | solve_rng | rewrite HS2e; clear - IN1a IN1b Hk Hik IR BS LT1; lia | lia ]. }
    cbv beta. intros ms' PO.
    destruct PO as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m3 & -> & MU3 & WM3 & MI3 & ST3 & FC3 & DST3 & SRC3).
    unfold out_post, SR. do 16 eexists.
    split. { reflexivity. }
    split. { apply (munch_trans _ m m1 m3).
             - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia.
             - apply (munch_trans _ m1 m2 m3).
               + eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia.
               + eapply munch_weaken; [| exact MU3]. unfold sub_fp; cbn [outside]; intros; lia. }
    split. { eapply wmono_trans; [exact WM1 | eapply wmono_trans; [exact WM2 | exact WM3]]. }
    split; [exact MI3|]. split; [exact ST3|].
    assert (SRC3f : bytes_at bsegs m3 S (zb bs)).
    { eapply (bytes_at_transport bsegs _ m2 m3); [exact SRC2 | exact MU3 | cbn; rewrite LSB; clear - SEPS1 SEPS2 SEPS3 GLO LO Hk CMP'; lia]. }
    destruct SSP2 as [GOT2 GUARD2]. change bsegs with bsegs in GOT2, GUARD2. unfold got_ssp, ssp_guard in GOT2, GUARD2.
    assert (GOT3 : rw_cells bsegs m3 632160 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s___stack_chk_guard)]).
    { eapply (rw_cells_transport bsegs _ m2 m3); [exact GOT2 | exact MU3 | exact WM3 | cbn; clear - GLO LO Hk; lia]. }
    assert (GUARD3 : rw_cells bsegs m3 Symbols.AsanUbsan.s___stack_chk_guard [C8 canary]).
    { eapply (rw_cells_transport bsegs _ m2 m3); [exact GUARD2 | exact MU3 | exact WM3 | cbn; clear - GLO LO Hk; lia]. }
    split.
    { unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first app]. split; [reflexivity|].
      exists flags, mode, tail, (zb (skipn (Z.to_nat i) bs) ++ skipn (length (zb (skipn (Z.to_nat i) bs))) bufbytes).
      split. { unfold zlength, file_cells. rewrite length_skipn, LBF.
               replace (6246816 + Z.of_nat (length bs - Z.to_nat i)) with (6246816 + k) by (clear - Hik Hk IR; lia). exact FC3. }
      split; [exact FL104|].
      split.
      { assert (J : rw_cells bsegs m3 RSTDOUT_BUF ([] ++ [CB (length (zb (skipn (Z.to_nat i) bs))) (zb (skipn (Z.to_nat i) bs)); CB (1024 - length (zb (skipn (Z.to_nat i) bs)))%nat (skipn (length (zb (skipn (Z.to_nat i) bs))) bufbytes)] ++ [])) by exact DST3.
        apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
        replace (length (zb (skipn (Z.to_nat i) bs)) + (1024 - length (zb (skipn (Z.to_nat i) bs)) + 0))%nat with 1024%nat in J
          by (rewrite zb_length, length_skipn; clear - Hik Hk IR CMP' LZ; lia).
        exact J. }
      split. { rewrite <- (zb_length (skipn (Z.to_nat i) bs)), firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. reflexivity. }
      unfold zlength. rewrite length_skipn. clear - CMP' LZ Hik IR Hk; lia. }
    split; [split; [exact GOT3 | exact GUARD3] | exact SRC3f].
Qed.
End CANSEC2.
End F_fwritex_stdout.

Module F_stdio_exit.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep.
Import SFModel.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio Prog.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.StdioFiles
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Stdio_kit.
Import F_fmt_fp_lib.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.F_stdio_write.
Import W_AsanUbsan_P8.F_stdout_write.
Import BothOutputAndExit.F_fwritex_stdout.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.MonadF BothExit.AExit.
Import ITreeA StepF.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac is_concrete_map R ::= is_concrete_map_of_tac R.
Local Ltac map_cbv_get ::= map_cbv_get_of_tac.
Local Ltac map_cbv_set ::= map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= mem_after_store_opt_of_tac.
Local Ltac solve_load ::= solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::= step_core_of_stepfast segs R F pc fc rv
  m ro.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= zstep_of_stepfast.
Local Ltac zs_idioms ::= zs_idioms_sf.
Local Ltac zs_idioms_in H ::= zs_idioms_sf_in H.
Local Ltac zs_wrap e ::= zs_wrap_land e.
Local Ltac zs_wrap_in e H ::= zs_wrap_land_in e H.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1. Context {rc : runConstT}.
Lemma bv_eqb_refl : forall {n} (x : bv n), bv_eqb x x = true.
Proof using . ltac2:(PinC.pin_clear []). intros n x. unfold bv_eqb. apply Z.eqb_refl. Qed.

End CANSEC1.
Ltac if_refl :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if bv_eqb ?x ?x then _ else _) _ _ _ _) => rewrite (bv_eqb_refl x); cbv iota
  end.

Ltac if_lit :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in change c with v; cbv iota
  end.

Ltac raise_high :=
  repeat match goal with H : rw_cells bsegs _ ?A _ |- _ =>
    lazymatch A with Zpos _ => idtac | _ => fail end;
    lazymatch eval vm_compute in (0x5e7000 <=? A)%Z with true => idtac | false => fail end;
    move H at bottom;
    lazymatch type of H with ?T => change T with (sf_hide T) in H end
  end; sf_unhide.
Ltac hstep := raise_high; step.

Section CANSEC2. Context {rc : runConstT}.
Section StdioExit.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis get_set : forall s so, get_so (set_so so s) = so.
  Hypothesis set_set : forall s so so', set_so so' (set_so so s) = set_so so' s.
  Hypothesis set_get : forall s, set_so (get_so s) s = s.

  Theorem stdio_exit_proof : stdio_exit_spec_stmt2 get_so set_so.
  Proof using St get_so set_so get_set set_set set_get. ltac2:(PinC.pin_clear [@St; @get_so; @set_so; @get_set;
    @set_set; @set_get]).
    unfold stdio_exit_spec_stmt2. intros until tm1. intros ST LIBC OFL SIN SINF SOUT SERR SOF SEF GOT GUARD MI -> LO GLO RSTK RIMG RG0 SP47.
    unfold GLOBALS_TOP, got_ssp, ssp_guard, RSTDIN, stdin_cells in *.
    destruct SOF as (flags & mode & tail & bufbytes & FC & FL72 & BUF & BUFP & BUFL & INACT).
    destruct SEF as (eflags & emode & ee & ewend & etail & EFC).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    remember (get_so s) as so eqn:ESO.
    pose proof (munch_refl [(bv_unsigned sp - 160, bv_unsigned sp); (RSTDOUT, 0x9e060); (RSTDOUT_BUF, 0x5f55a0)]%Z m) as MU.
    pose proof (wmono_refl bsegs m) as WM.
    assert (FL64 : Z.land (bv_unsigned flags) 64 = 0).
    { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
      destruct (Z.eq_dec i 6) as [->|NE].
      - pose proof (f_equal (fun z => Z.testbit z 6) FL72) as T. cbn beta in T. rewrite Z.land_spec, Z.bits_0 in T.
        change (Z.testbit 64 6) with true in T |- *. change (Z.testbit 72 6) with true in T. exact T.
      - change 64 with (2^6). rewrite Z.pow2_bits_eqb by lia.
        destruct (Z.eqb_spec 6 i); [lia|]. apply Bool.andb_false_r. }
    assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; clear - RSP LO GLO; lia).
    assert (LTB : length (to_bytes (so_buf so)) = length (so_buf so)) by (unfold to_bytes; apply length_map).
    unfold file_cells in FC, EFC.
    unfold stdout_exit_flush. apply (implAM_rdso get_so). rewrite <- ESO.
    eapply implAM_evt. 2:{ intros ms' H; exact H. } cbv beta.
    carve_frame 16%nat ST.
    do 4 hstep.
    carve_frame 16%nat ST.
    hstep. hstep. fix_lit_store. do 5 hstep.
    do 3 hstep. change (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0 : word). if_true.
    hstep.
    do 5 hstep.
    release_frame FR0 ST (bv_unsigned sp + -16).
    hstep. hstep. if_false.
    hstep. hstep. hstep. if_false.
    hstep. hstep. if_lit.
    hstep. hstep. hstep. if_lit.
    hstep. hstep. hstep. if_lit.
    hstep. hstep. hstep. if_false.
    hstep. hstep. if_lit.
    hstep. hstep.
    destruct (0 <? zlength (so_buf so)) eqn:CF.
    -
      pose proof (proj1 (Z.ltb_lt _ _) CF) as CF'.
      assert (ACT : so_active so = true).
      { destruct (so_active so) eqn:E; [reflexivity|]. exfalso. rewrite (INACT eq_refl) in CF'. unfold zlength in CF'. cbn in CF'. clear - CF'. lia. }
      rewrite ACT in FC |- *.
      hstep. if_cases Hq; zify_cond Hq. 1:{ exfalso. unfold zlength in *. clear - Hq CF'. lia. }
      do 4 hstep. hstep.
      rewrite (ret_pc_even _) by (destruct (so_first so); cbn; lia).
      replace (Z_to_bv 64 (if so_first so then Symbols.AsanUbsan.s___stdout_write
        else Symbols.AsanUbsan.s___stdio_write) : word) with (Z_to_bv 64 (wfn_of (get_so s)) : word)
        by (rewrite <- ESO; reflexivity).
      apply evtF_done.
      eapply implAM_post_evt'.
      { eapply (stdout_writefn_spec get_so set_so get_set set_set) with (lo := lo) (S := 0) (s := []) (flags := flags) (mode := mode) (tail := tail) (canary := guard);
          [ rewrite <- ESO; exact ACT
          | unfold stdout_cells, wfn_of, lbf_of, file_cells; rewrite <- ESO; exact FC
          | exact FL64
          | rewrite <- ESO; eapply CB_prefix_bytes_at; [exact BUF| rewrite LTB; exact BUFP]
          | rewrite <- ESO; exact BUFL
          | apply bytes_at_nil; clear; lia
          | reflexivity | reflexivity | reflexivity
          | rewrite ESP; exact ST | rewrite ESP; unfold STDOUT_WRITE_DEPTH; clear - LO; lia | exact GLO
          | split; [exact GOT | exact GUARD] | exact MI
          | clear; lia | unfold zlength; cbn; clear; lia
          | left; reflexivity
          | rewrite ESP; eapply rng_sub'; [exact RSTK | clear - LO RSP; lia] | apply (rng0_use _ _ RG0); clear; lia | exact RIMG
          | rewrite ESP; clear - SP47; lia | unfold zlength; cbn; clear; lia ]. }
      cbv beta. intros [] st2 ms2 PO2.
      destruct PO2 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
      rewrite ESP in MU2, ST2. unfold STDOUT_WRITE_DEPTH in MU2. rewrite <- ESO in FC2 |- *.
      rewrite (ret_pc_even 585620) by (cbn; lia).
      transport_after_call bsegs m1 m2 MU2 WM2.
      unfold stdout_cells, file_cells in FC2.
      hstep. hstep. hstep. if_lit.
      hstep. hstep. hstep. if_lit.
      hstep. hstep. if_lit.
      hstep. hstep. hstep. if_refl.
      hstep. hstep. hstep. if_lit.
      hstep. hstep. hstep. hstep.
      release_frame FR ST2 (bv_unsigned sp).
      apply evtF_done. unfold stdio_exit_post.
      do 15 eexists. exists (so_after so). eexists.
      split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI2|]. split; [exact ST2|].
      split; [reflexivity|].
      split.
      { unfold stdout_file. exists flags, mode, tail, bufbytes.
        unfold stdout_cells, wfn_of, lbf_of in FC2 |- *. cbn [so_active so_buf so_first so_lbf_nl so_after] in FC2 |- *.
        split; [exact FC2|]. split; [exact FL72|]. split; [exact BUF|]. split; [reflexivity|].
        split; [unfold zlength; cbn; clear; lia|]. intros X; discriminate X. }
      split; [reflexivity|].
      split; [exists eflags, emode, ee, ewend, etail; exact EFC|].
      destruct SSP2 as [GOT2 GUARD2]. split; [exact GOT2 | exact GUARD2].
    -
      pose proof (proj1 (Z.ltb_ge _ _) CF) as CF'.
      assert (E0 : so_buf so = []).
      { destruct (so_buf so); [reflexivity|]. exfalso. unfold zlength in CF'. cbn [length] in CF'. clear - CF'. lia. }
      rewrite E0 in *. unfold zlength. cbn [length Z.of_nat]. rewrite Z.add_0_r.
      unfold zlength in FC. cbn [length Z.of_nat] in FC. rewrite Z.add_0_r in FC.
      hstep. if_refl.
      hstep. hstep. hstep. if_lit.
      hstep. hstep. hstep. if_lit.
      hstep. hstep. if_lit.
      hstep. hstep. hstep. if_refl.
      hstep. hstep. hstep. if_lit.
      hstep. hstep. hstep. hstep.
      release_frame FR ST (bv_unsigned sp).
      apply evtF_done. apply implAM_ret. apply evtF_done. unfold stdio_exit_post.
      do 15 eexists. exists so. eexists.
      split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST|].
      split; [rewrite ESO, set_get; reflexivity|].
      split.
      { unfold stdout_file. exists flags, mode, tail, bufbytes. rewrite E0. unfold zlength. cbn [length Z.of_nat]. rewrite Z.add_0_r.
        split; [exact FC|]. split; [exact FL72|]. split; [exact BUF|]. split; [reflexivity|].
        split; [clear; lia|]. intros _; reflexivity. }
      split; [exact E0|].
      split; [exists eflags, emode, ee, ewend, etail; exact EFC|].
      split; [exact GOT | exact GUARD].
  Qed.
End StdioExit.

Theorem stdio_exit_proof_ps : stdio_exit_spec_stmt2 ps_so set_so_ps.
Proof using . ltac2:(PinC.pin_clear []).
  apply stdio_exit_proof.
  - intros s so. reflexivity.
  - intros s so so'. reflexivity.
  - intros [mm b f so]. reflexivity.
Qed.
End CANSEC2.
End F_stdio_exit.

Module F_module_dtor.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio Driver.
Import Shadow ITreeA.
Import F_fmt_fp_lib.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.StdioFiles
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Stdio_kit
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.MonadF
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.F_memset BothExit.AExit
  BothOutputAndExit.F_stdio_exit BothExit.AF_atexit.
Import StrwF SysStepF.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac is_concrete_map R ::= is_concrete_map_of_tac R.
Local Ltac map_cbv_get ::= map_cbv_get_of_tac.
Local Ltac map_cbv_set ::= map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= mem_after_store_opt_of_tac.
Local Ltac solve_load ::= solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::= step_core_of_stepfast segs R F pc fc rv
  m ro.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= zstep_of_stepfast.
Local Ltac zs_idioms ::= SFModel.zs_idioms_sf.
Local Ltac zs_idioms_in H ::= SFModel.zs_idioms_sf_in H.
Local Ltac zs_wrap e ::= zs_wrap_land e.
Local Ltac zs_wrap_in e H ::= zs_wrap_land_in e H.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ITree.Exc.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Notation mem := (word -> option byte).

Section CANSEC1. Context {rc : runConstT}.
Definition SHOFF : Z := 0x7fff8000.
Definition shd (a : Z) : Z := SHOFF + Z.shiftr a 3.
Definition shn (l : Z) : Z := Z.shiftr l 3.

End CANSEC1.
Ltac sort_lits :=
  repeat (match goal with H : rw_cells bsegs _ (Zpos ?p) _ |- _ =>
            tryif (match goal with H' : rw_cells bsegs _ (Zpos ?p') _ |- _ =>
                     lazymatch eval vm_compute in (Z.ltb (Zpos p') (Zpos p)) with true => idtac | false => fail end end)
            then fail
            else (move H at bottom; lazymatch type of H with ?T => change T with (sf_hide T) in H end)
          end); sf_unhide.
Ltac hstep := sort_lits; zstep; fix_lit_store.
Ltac astep := hstep; try (first [if_true | if_false]).
Ltac at_pc p := lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?q) _ _ _ _) => constr_eq q p end.
Ltac steps_to p := repeat (tryif at_pc p then fail else astep).

Section CANSEC2. Context {rc : runConstT}.
Lemma unsigned_lit8 : forall z, 0 <= z < 256 -> bv_unsigned (Z_to_bv 8 z) = z.
Proof using . ltac2:(PinC.pin_clear []). intros. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus. cbn.
  lia. Qed.

Definition mdtor_rt (m : mem) : Prop :=
     rw_cells bsegs m 0x998b8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN11__sanitizer14PageSizeCachedE)]
  /\ rw_cells bsegs m 0x998c8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE);
    C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE);
    C8 (Z_to_bv 64 Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address);
                                C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN6__asan10kMidMemBegE);
                                  C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN6__asan10kMidMemEndE);
                                  C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN6__asan11kHighMemEndE)]
  /\ rw_cells bsegs m 0x998f8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN14__interception11real_memsetE)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception11real_memcpyE
    [C8 (Z_to_bv 64 Symbols.AsanUbsan.s_memcpy); C8 (Z_to_bv 64 Symbols.AsanUbsan.s_memset)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asanL17can_poison_memoryE [C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p78
    [C8 (Z_to_bv 64 18446744073709551615)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p18 [C4 (Z_to_bv 64 1)].

Definition rt_clear (iv : Z * Z) : Prop :=
  let (lo, hi) := iv in
  lo <= hi /\
  (hi <= 0x998b8 \/ (0x99900 <= lo /\ hi <= Symbols.AsanUbsan.s__ZN14__interception11real_memcpyE) \/
    (Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE <= lo /\ hi <=
    Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p18) \/
    (0x9f314 <= lo /\ hi <= Symbols.AsanUbsan.s__ZN6__asanL17can_poison_memoryE)
   \/ (0xa135d <= lo /\ hi <= Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address) \/
     (Symbols.AsanUbsan.s___asan_option_detect_stack_use_after_return <= lo /\ hi <=
     Symbols.AsanUbsan.s__ZN6__asanL11asan_initedE) \/
     (Symbols.AsanUbsan.Sec.s_bss_p439a <= lo /\ hi <= Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p78)
     \/ Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p80 <= lo).

Lemma mdtor_rt_frame : forall m m' W,
  mdtor_rt m -> munch W m m' -> wmono bsegs m m' ->
  Forall rt_clear W -> mdtor_rt m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros m m' W PC MU WM HW.
  assert (D : forall A n, 0 <= n ->
             ((0x998b8 <= A /\ A + n <= 0x99900) \/
               (Symbols.AsanUbsan.s__ZN14__interception11real_memcpyE <= A /\ A + n <=
               0x9b740) \/
               (Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p18 <= A /\ A + n <= 0x9f314)
              \/ (Symbols.AsanUbsan.s__ZN6__asanL17can_poison_memoryE <= A /\ A + n <= 0xa135d) \/
                (Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address <= A /\ A + n <=
                0xa1b00) \/
                (Symbols.AsanUbsan.s__ZN6__asanL11asan_initedE <= A /\ A + n <= 0xa27da)
              \/ (Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p78 <= A /\ A + n <=
                0x1336a8)) -> disjoint_from W A n).
  { intros A n Hn HA. clear MU. induction HW as [|[lo hi] W H1 H2 IH]; cbn in *; [exact I|]. split; [lia| exact IH]. }
  unfold mdtor_rt in *.
  destruct PC as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  repeat match goal with |- _ /\ _ => split end; (eapply rw_cells_transport; [eassumption | exact MU | exact WM | apply D; cbn; lia]).
Qed.

Definition poison_low_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (sb sl lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (sb, sb + sl)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp)
    /\ rw_cells bsegs m' sb [CB (Z.to_nat sl) (repeat (Z_to_bv 8 0) (Z.to_nat sl))].

Lemma poison_low_spec : forall RNG (sb sl : Z) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (addr size lo : Z) (junk : list byte),
  stk bsegs m lo (bv_unsigned sp) -> KHIGH <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv bsegs m ->
  mdtor_rt m ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 0 ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 < size -> 0x10000 <= addr -> addr + size <= 0x5f7000 -> shn size < 0x10000 ->
  sb = shd addr -> sl = shn size ->
  rw_cells bsegs m sb [CB (Z.to_nat sl) junk] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG sb sl ->
  evtF bsegs RNG (poison_low_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc sb sl lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.AsanUbsan.s__ZN6__asan12PoisonShadowEmmh) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear []).
  intros until junk. intros ST KH LO MI RT -> -> -> AL SL SZ LOW HIE SMALL -> -> DST RIMG RSTK RSH.
  unfold KHIGH in KH. pose proof RT as RT'. destruct RT' as (PGC & GOT & GOT80 & REAL & SHB & INI & CANP & THR & RGL).
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (shd addr, shd addr + shn size)]%Z m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (SHR : 0x7fffa000 <= shd addr /\ shd addr + shn size <= 0x800cd000 /\ 0 < shn size).
  { unfold shd, shn, SHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia. }
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  carve_frame 64%nat ST.
  do 8 hstep.
  hstep. if_true.
  zstep. hstep. if_cases K1; zify_cond K1.
  { exfalso. apply K1. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2^3) with 8. exact AL. }
  do 3 hstep.
  do 4 zstep.
  match goal with |- context [Z.land ?x 2147450879] => let v := eval vm_compute in (Z.land x 2147450879) in change (Z.land x 2147450879) with v end.
  hstep. if_cases K2; zify_cond K2. 2:{ exfalso. lia. }
  zstep. hstep. if_cases K8; zify_cond K8.
  { exfalso. apply K8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2^3) with 8. exact SL. }
  do 2 zstep.
  hstep. if_cases K9; zify_cond K9. 2:{ exfalso. lia. }
  do 3 hstep.
  hstep. if_cases K10; zify_cond K10; [exfalso; lia|].
  do 5 zstep.
  assert (E1 : Z.land (Z.shiftr (addr + size + -8) 3 + 1) 18446744073709551615 - Z.shiftr addr 3 = shn size).
  { unfold shn. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. change 18446744073709551615 with (Z.ones 64).
    rewrite Z.land_ones by lia. change (2 ^ 64) with 18446744073709551616. Z.div_mod_to_equations. lia. }
  rewrite E1. clear E1. change (2147450880 + Z.shiftr addr 3) with (shd addr).
  hstep. if_false.
  do 3 hstep.
  hstep. if_cases KT; zify_cond KT.
  2:{ exfalso. lia. }
  do 3 hstep. do 8 hstep.
  hstep.
  eapply evtF_mono.
  { eapply memset_spec; [ rewrite !unsigned_lit by lia; exact DST | exact MI | rewrite !unsigned_lit by lia; exact RSH ]. }
  intros ms' PO. unfold memset_post in PO. unfold poison_low_post. destruct_exs PO.
  destruct PO as (-> & MU2 & WM2 & MI2 & DST2).
  rewrite !unsigned_lit in MU2, DST2 by lia. change (0 mod 256) with 0 in DST2.
  do 16 eexists. split; [reflexivity|].
  split. { eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU2]. intros xq Hxq. cbn in Hxq |- *. tauto. }
  split. { eapply wmono_trans; [exact WM| exact WM2]. }
  split. { exact MI2. }
  split. 2: exact DST2.
  pose proof (rw_cells_transport bsegs _ _ _ _ _ FR MU2 WM2 ltac:(cbn [disjoint_from cells_size csize]; lia)) as FR'.
  pose proof (stk_transport_disjoint bsegs _ _ _ _ _ ST MU2 WM2 ltac:(cbn [disjoint_from]; lia)) as ST'.
  eapply stk_release in FR'; [| exact ST' | lia]. cbn [cells_size csize Nat.add] in FR'.
  match type of FR' with stk _ _ _ ?hi => replace hi with (bv_unsigned sp) in FR' by lia end. exact FR'.
Qed.

Definition unreg_one_post (spv d sb sl se : Z) (gp tp s5 s6 s8 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR (Z_to_bv 64 0x401cc) (Z_to_bv 64 spv) gp tp t0 t1 t2 s0
      (Z_to_bv 64 Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE) a0 a1 a2 a3 a4 a5 a6 a7
                  (Z_to_bv 64 2) (Z_to_bv 64 0x1b1ca) (Z_to_bv 64 d) s5 s6
                    (Z_to_bv 64 Symbols.AsanUbsan.s__ZN14__interception11real_memsetE) s8
                    (Z_to_bv 64 Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE)
                  (Z_to_bv 64 Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address) s11 t3 t4 t5 t6)
             F (Z_to_bv 64 0x401cc) fc None m' (seg_rom bsegs)
    /\ munch [(sb, se)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ rw_cells bsegs m' sb [CB (Z.to_nat sl) (repeat (Z_to_bv 8 0) (Z.to_nat sl))].

Lemma unreg_one_spec : forall RNG (sb sl se : Z) (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s8 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m : mem) (spv d beg swr : Z) (gsz gnm gmd gdy glc godr : word) (junk : list byte),
  mem_inv bsegs m -> mdtor_rt m ->
  rw_cells bsegs m d [C8 (Z_to_bv 64 beg); C8 gsz; C8 (Z_to_bv 64 swr); C8 gnm; C8 gmd; C8 gdy; C8 glc; C8 godr] ->
  rw_cells bsegs m (d + 16) [C1 (Z_to_bv 8 (swr mod 256))] ->
  beg mod 8 = 0 -> swr mod 8 = 0 -> 0 < swr < 65536 -> 0x10000 <= beg -> beg + swr <= 0x5f7000 ->
  0x10000 <= d -> d + 64 <= 0x5f7000 -> 0 <= spv < 2^64 ->
  sb = shd beg -> sl = shn swr -> se = sb + sl ->
  rw_cells bsegs m sb [CB (Z.to_nat sl) junk] ->
  rng_aimg RNG -> rng RNG sb sl ->
  evtF bsegs RNG (unreg_one_post spv d sb sl se gp tp s5 s6 s8 s11 F fc m)
    (MS (mkR ra (Z_to_bv 64 spv) gp tp t0 t1 t2 s0
      (Z_to_bv 64 Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 2) (Z_to_bv 64 0x1b1ca) (Z_to_bv 64 d) s5 s6
               (Z_to_bv 64 Symbols.AsanUbsan.s__ZN14__interception11real_memsetE) s8
               (Z_to_bv 64 Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE)
             (Z_to_bv 64 Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address) s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x401e4) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear []).
  intros until junk. intros MI RT D DB AL SL SWR LOW HIE DLO DHI SPV -> -> -> DST RIMG RSH.
  pose proof RT as RT'. destruct RT' as (PGC & GOT & GOT80 & REAL & SHB & INI & CANP & THR & RGL).
  pose proof (munch_refl [(shd beg, shd beg + shn swr)]%Z m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (SHR : 0x7fffa000 <= shd beg /\ shd beg + shn swr <= 0x800cd000 /\ 0 < shn swr < 8192).
  { unfold shd, shn, SHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia. }
  do 7 hstep.
  hstep. if_false.
  hstep.
  replace (sx32 (Z_to_bv 64 1)) with (Z_to_bv 64 1 : word) by (vm_compute; reflexivity).
  hstep. if_true.
  hstep. if_false.
  do 2 hstep. do 4 zstep.
  match goal with |- context [Z.land ?x 2147450879] => let v := eval vm_compute in (Z.land x 2147450879) in change (Z.land x 2147450879) with v end.
  hstep. if_cases K2; zify_cond K2. 2:{ exfalso. lia. }
  zstep. hstep. if_cases K3; zify_cond K3.
  { exfalso. apply K3. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2^3) with 8. exact AL. }
  hstep. zstep. rewrite (unsigned_lit8 (swr mod 256)) by (apply Z.mod_pos_bound; lia). hstep. if_cases K4; zify_cond K4.
  { exfalso. apply K4. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2^3) with 8. clear -SL. Z.div_mod_to_equations. lia. }
  do 6 hstep. hstep. if_false.
  do 3 hstep. do 5 zstep. hstep. do 3 zstep.
  assert (E1 : Z.land (2147450880 + Z.shiftr (beg + swr + -8) 3 + 1) 18446744073709551615 - Z.land (2147450880 + Z.shiftr beg 3) 18446744073709551615
               = shn swr).
  { unfold shn. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. change 18446744073709551615 with (Z.ones 64).
    rewrite !Z.land_ones by lia. change (2 ^ 64) with 18446744073709551616. Z.div_mod_to_equations. lia. }
  rewrite E1. clear E1. change (2147450880 + Z.shiftr beg 3) with (shd beg).
  hstep. if_cases KT; zify_cond KT. 2:{ exfalso. lia. }
  do 3 hstep.
  eapply evtF_mono.
  { eapply memset_spec; [ rewrite !unsigned_lit by lia; exact DST | exact MI | rewrite !unsigned_lit by lia; exact RSH ]. }
  intros ms' PO. unfold memset_post in PO. unfold unreg_one_post. destruct_exs PO.
  destruct PO as (-> & MU2 & WM2 & MI2 & DST2).
  rewrite !unsigned_lit in MU2, DST2 by lia. change (0 mod 256) with 0 in DST2.
  cbn [ret_pc reg_get].
  replace (ret_pc (Z_to_bv 64 0x401cc)) with (Z_to_bv 64 0x401cc : word) by (symmetry; apply ret_pc_even; [lia|reflexivity]).
  do 17 eexists. split; [reflexivity|].
  split. { eapply munch_trans; [exact MU|]. exact MU2. }
  split. { eapply wmono_trans; [exact WM| exact WM2]. }
  split. { exact MI2. }
  exact DST2.
Qed.

Definition gdesc (m : mem) (d beg sz swr nm md odr : Z) : Prop :=
     rw_cells bsegs m d [C8 (Z_to_bv 64 beg); C8 (Z_to_bv 64 sz); C8 (Z_to_bv 64 swr); C8 (Z_to_bv 64 nm); C8 (Z_to_bv 64 md);
                         C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 odr)]
  /\ rw_cells bsegs m (d + 16) [C1 (Z_to_bv 8 (swr mod 256))].

Definition mdtor_pre (m : mem) : Prop :=
     mdtor_rt m
  /\ rw_cells bsegs m 0x9a550 [C8 (Z_to_bv 64 Symbols.AsanUbsan.Sec.s_asan_globals);
    C8 (Z_to_bv 64 0x9e440)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s____asan_globals_registered [C8 (Z_to_bv 64 1)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.Sec.s_bss_pf70 [C8 (Z_to_bv 64 0)]
  /\ gdesc m Symbols.AsanUbsan.Sec.s_asan_globals Symbols.AsanUbsan.Sec.s_rodata_p10a40 0xd 0x20
    Symbols.AsanUbsan.Sec.s_rodata_pbccf Symbols.AsanUbsan.Sec.s_rodata_p109fb (2^64 - 1)
  /\ gdesc m 0x9e1c0 Symbols.AsanUbsan.Sec.s_rodata_p10a60 0x17 0x40 0x1f793
    Symbols.AsanUbsan.Sec.s_rodata_p109fb (2^64 - 1)
  /\ gdesc m 0x9e200 Symbols.AsanUbsan.Sec.s_rodata_p10aa0 0xd 0x20 Symbols.AsanUbsan.Sec.s_rodata_pe41a
    Symbols.AsanUbsan.Sec.s_rodata_p109fb (2^64 - 1)
  /\ gdesc m 0x9e240 Symbols.AsanUbsan.Sec.s_rodata_p10ac0 0x49 0x80 Symbols.AsanUbsan.Sec.s_rodata_p1018f
    Symbols.AsanUbsan.Sec.s_rodata_p109fb (2^64 - 1)
  /\ gdesc m 0x9e280 Symbols.AsanUbsan.Sec.s_rodata_p10b40 0x45 0x80 Symbols.AsanUbsan.Sec.s_rodata_p448e
    Symbols.AsanUbsan.Sec.s_rodata_p109fb (2^64 - 1)
  /\ gdesc m 0x9e2c0 Symbols.AsanUbsan.Sec.s_rodata_p10bc0 0x47 0x80 0x136f4
    Symbols.AsanUbsan.Sec.s_rodata_p109fb (2^64 - 1)
  /\ gdesc m 0x9e300 Symbols.AsanUbsan.Sec.s_rodata_p10c40 0x11 0x40 Symbols.AsanUbsan.Sec.s_rodata_pcc73
    Symbols.AsanUbsan.Sec.s_rodata_p109fb (2^64 - 1)
  /\ gdesc m Symbols.AsanUbsan.Sec.s_asan_globals_p1c0 Symbols.AsanUbsan.Sec.s_rodata_p10c80 0x55 0x80
    Symbols.AsanUbsan.Sec.s_rodata_p844c Symbols.AsanUbsan.Sec.s_rodata_p109fb (2^64 - 1)
  /\ gdesc m Symbols.AsanUbsan.Sec.s_asan_globals_p200 Symbols.AsanUbsan.s_crc_table 0x400 0x500
    Symbols.AsanUbsan.Sec.s_rodata_p552c Symbols.AsanUbsan.Sec.s_rodata_p126a0 (2^64 - 1)
  /\ gdesc m Symbols.AsanUbsan.Sec.s_asan_globals_p240 Symbols.AsanUbsan.s_crc_braid_table 0x1000 0x1400
    Symbols.AsanUbsan.Sec.s_rodata_p8453 Symbols.AsanUbsan.Sec.s_rodata_p126a0 (2^64 - 1)
  /\ gdesc m Symbols.AsanUbsan.Sec.s_asan_globals_p280 Symbols.AsanUbsan.Sec.s_rodata_p12600 0x80 0xa0
    Symbols.AsanUbsan.Sec.s_rodata_p5bd3 Symbols.AsanUbsan.Sec.s_rodata_p126a0 (2^64 - 1)
  /\ (exists j, rw_cells bsegs m 0x7fffc1a4 [CB 4 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc1a8 [CB 8 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc1b0 [CB 4 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc1b4 [CB 16 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc1c4 [CB 16 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc1d4 [CB 16 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc1e4 [CB 8 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc1ec [CB 16 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc1fc [CB 160 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc29c [CB 640 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc51c [CB 20 j])
  /\ (exists j, rw_cells bsegs m 0x8000bc30 [CB 88 j]).

Local Ltac tr_one MU WM D H :=
  lazymatch type of H with
  | _ /\ _ => let Ha := fresh "Ha" in let Hb := fresh "Hb" in destruct H as [Ha Hb]; split; [tr_one MU WM D Ha | tr_one MU WM D Hb]
  | exists _, _ => let j := fresh "j" in let Hj := fresh "Hj" in destruct H as [j Hj]; exists j; tr_one MU WM D Hj
  | _ => eapply rw_cells_transport; [exact H | exact MU | exact WM | apply D; cbn; lia]
  end.

Lemma mdtor_pre_frame : forall sp m m',
  mdtor_pre m -> KHIGH <= sp - 48 - MDTOR_DEPTH -> munch (AEXIT_W1 sp) m m' -> wmono bsegs m m' -> mdtor_pre m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros sp m m' P KH MU WM. unfold KHIGH, MDTOR_DEPTH in KH.
  assert (D : forall A n, 0 <= n -> A + n <= 0x800141a0 -> 0x5f4d04 <= A \/
    (0x9e491 <= A /\ A + n <= Symbols.AsanUbsan.s_finished_atexit) \/ A + n <=
    Symbols.AsanUbsan.s___do_fini___finalized ->
              disjoint_from (AEXIT_W1 sp) A n).
  { intros A n Hn HA HO. unfold AEXIT_W1, MDTOR_DEPTH. cbn. lia. }
  unfold mdtor_pre, gdesc in *.
  destruct P as (RT & P).
  assert (RT' : mdtor_rt m').
  { eapply mdtor_rt_frame; [exact RT | exact MU | exact WM | ]. unfold AEXIT_W1, MDTOR_DEPTH.
    repeat (apply Forall_cons; [cbn; lia|]). apply Forall_nil. }
  refine (conj RT' _). clear RT RT'.
  tr_one MU WM D P.
Qed.

End CANSEC2.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Ltac hstep_of_f_module_dtor_2 := zstep; fix_lit_store.
Local Ltac hstep ::= hstep_of_f_module_dtor_2.
Ltac rt_split := unfold mdtor_rt; repeat match goal with |- _ /\ _ => split end; hyp_by_addr.
Ltac lit_nat := repeat match goal with H : rw_cells _ _ _ [CB (Z.to_nat (Zpos ?p)) _] |- _ =>
                  let v := eval vm_compute in (Z.to_nat (Zpos p)) in change (Z.to_nat (Zpos p)) with v in H; move H at top end.
Ltac lit_addr := repeat match goal with H : rw_cells _ _ (Zpos ?a + Zpos ?b) _ |- _ =>
                  let v := eval vm_compute in (Zpos a + Zpos b) in change (Zpos a + Zpos b) with v in H end.
Ltac lit_rng := repeat match goal with H : rng _ _ (Zpos ?a - Zpos ?b) |- _ =>
                  let v := eval vm_compute in (Zpos a - Zpos b) in change (Zpos a - Zpos b) with v in H end.
Ltac side RIMG RSTK KH :=
  lazymatch goal with
  | |- evtF _ _ _ _ => idtac
  | |- rng _ _ _ => first [ assumption | eapply rng_sub'; [exact RSTK | lia] ]
  | |- rng_aimg _ => exact RIMG
  | |- rw_cells _ _ (?a + ?b) _ => let v := eval vm_compute in (a + b) in change (a + b) with v; hyp_by_addr
  | |- rw_cells _ _ _ _ => hyp_by_addr
  | |- mdtor_rt _ => rt_split
  | |- mem_inv _ _ => hyp_by_addr
  | |- stk _ _ _ _ => hyp_by_addr
  | |- @eq _ _ _ => reflexivity
  | |- Z.lt (shn _) _ => vm_compute; reflexivity
  | |- _ => first [exact KH | lia]
  end.

Local Ltac clear_at a := try (match goal with H : rw_cells _ _ a _ |- _ => clear H end).
Definition parked (P : Prop) : Prop := P.
Local Ltac park H := lazymatch type of H with ?T => change T with (parked T) in H end.
Local Ltac unpark H MU WM DISJ :=
  unfold parked in H;
  lazymatch type of H with
  | rw_cells ?segs ?m0 ?a ?cs =>
      lazymatch type of MU with
      | munch ?W m0 ?m1 => apply (rw_cells_transport segs W m0 m1 a cs) in H; [ | exact MU | exact WM | apply DISJ; cbn; lia ]
      end
  end.
Section CANSEC3. Context {rc : runConstT}.
Theorem module_dtor_proof : module_dtor_stmt mdtor_pre.
Proof using . ltac2:(PinC.pin_clear []).
  unfold module_dtor_stmt. intros until lo. intros HPRE ST LO KH MI RSTK RIMG RW.
  pose proof KH as KH'. unfold KHIGH in KH'. unfold MDTOR_DEPTH in LO.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof HPRE as P. unfold mdtor_pre, gdesc in P.
  destruct P as (RT & GSS & FLG & MTX & (D0 & B0) & (D1 & B1) & (D2 & B2) & (D3 & B3) & (D4 & B4) & (D5 & B5) & (D6 & B6) & (D7 & B7) & (D8 & B8) & (D9 & B9) & (D10 & B10) & [j0 S0] & [j1 S1] & [j2 S2] & [j3 S3] & [j4 S4] & [j5 S5] & [j6 S6] & [j7 S7] & [j8 S8] & [j9 S9] & [j10 S10] & [j11 S11]).
  lit_addr.
  change (2^64 - 1) with 18446744073709551615 in D0, D1, D2, D3, D4, D5, D6, D7, D8, D9, D10.
  park D0; park B0. park D1; park B1. park D2; park B2. park D3; park B3. park D4; park B4. park D5; park B5. park D6; park B6. park D7; park B7. park D8; park B8. park D9; park B9. park D10; park B10.
  pose proof RT as RT'. destruct RT' as (PGC & GOT & GOT80 & REAL & SHB & INI & CANP & THR & RGL).
  unfold MDTOR_W in RW.
  repeat lazymatch type of RW with Forall _ (_ :: _) =>
    let H := fresh "RW" in pose proof (Forall_inv RW) as H; cbn [fst snd] in H; apply Forall_inv_tail in RW end.
  lit_rng.
  pose proof (munch_refl [(bv_unsigned sp - 1024, bv_unsigned sp);
    (Symbols.AsanUbsan.s____asan_globals_registered, 0x9e448);
    (Symbols.AsanUbsan.Sec.s_bss_pf70, 0x9f3b8); (0x7fffc1a4, 0x7fffc1fc);
    (0x7fffc1fc, 0x7fffc530); (0x8000bc30, 0x8000bc88)]%Z m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (DISJ : forall A n, 0 <= n -> Symbols.AsanUbsan.Sec.s_asan_globals <= A -> A + n <=
    0x9e440 -> disjoint_from
    [(bv_unsigned sp - 1024, bv_unsigned sp);
    (Symbols.AsanUbsan.s____asan_globals_registered, 0x9e448);
    (Symbols.AsanUbsan.Sec.s_bss_pf70, 0x9f3b8); (0x7fffc1a4, 0x7fffc1fc);
    (0x7fffc1fc, 0x7fffc530); (0x8000bc30, 0x8000bc88)]%Z A n).
  { intros A n Hn HA HB. cbn [disjoint_from fst snd]. repeat split; lia. }
  assert (RSF : rng RNG (bv_unsigned sp + -272) 272) by (eapply rng_sub'; [exact RSTK | lia]). move RIMG at bottom.
  sort_lits. move S0 at top. move S1 at top. move S2 at top. move S3 at top. move S4 at top. move S5 at top. move S6 at top. move S7 at top. move S8 at top. move S9 at top. move S10 at top. move S11 at top.
  carve_frame 16%nat ST.
  do 9 hstep.
  carve_frame 16%nat ST.
  do 3 hstep. astep. hstep. hstep. astep. do 2 hstep. astep. do 4 hstep.
  carve_frame 176%nat ST.
  do 14 hstep.
  do 5 hstep.
  replace (sx32 (Z_to_bv 64 1)) with (Z_to_bv 64 1 : word) by (vm_compute; reflexivity).
  astep.
  steps_to 0x400d0%Z.
  amo_step. astep. amo_step. astep. astep.
  move MTX after RGL.
  hstep. hstep. astep.
  steps_to 0x401e4%Z.
  unpark D0 MU WM DISJ; unpark B0 MU WM DISJ. move D0 after REAL. move B0 after D0.
  assert (RX : rng RNG 0x7fffc1a4 4) by (apply (rng_sub' _ _ _ _ _ RW2); lia).
  call (unreg_one_spec RNG 0x7fffc1a4 4 0x7fffc1a8). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc1a4.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at Symbols.AsanUbsan.Sec.s_asan_globals%Z; clear_at 0x9e190.
  unpark D1 MU WM DISJ; unpark B1 MU WM DISJ. move D1 after REAL. move B1 after D1.
  assert (RX : rng RNG 0x7fffc1a8 8) by (apply (rng_sub' _ _ _ _ _ RW2); lia).
  call (unreg_one_spec RNG 0x7fffc1a8 8 0x7fffc1b0). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc1a8.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0x9e1c0; clear_at 0x9e1d0.
  unpark D2 MU WM DISJ; unpark B2 MU WM DISJ. move D2 after REAL. move B2 after D2.
  assert (RX : rng RNG 0x7fffc1b0 4) by (apply (rng_sub' _ _ _ _ _ RW2); lia).
  call (unreg_one_spec RNG 0x7fffc1b0 4 0x7fffc1b4). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc1b0.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0x9e200; clear_at 0x9e210.
  unpark D3 MU WM DISJ; unpark B3 MU WM DISJ. move D3 after REAL. move B3 after D3.
  assert (RX : rng RNG 0x7fffc1b4 16) by (apply (rng_sub' _ _ _ _ _ RW2); lia).
  call (unreg_one_spec RNG 0x7fffc1b4 16 0x7fffc1c4). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc1b4.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0x9e240; clear_at 0x9e250.
  unpark D4 MU WM DISJ; unpark B4 MU WM DISJ. move D4 after REAL. move B4 after D4.
  assert (RX : rng RNG 0x7fffc1c4 16) by (apply (rng_sub' _ _ _ _ _ RW2); lia).
  call (unreg_one_spec RNG 0x7fffc1c4 16 0x7fffc1d4). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc1c4.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0x9e280; clear_at 0x9e290.
  unpark D5 MU WM DISJ; unpark B5 MU WM DISJ. move D5 after REAL. move B5 after D5.
  assert (RX : rng RNG 0x7fffc1d4 16) by (apply (rng_sub' _ _ _ _ _ RW2); lia).
  call (unreg_one_spec RNG 0x7fffc1d4 16 0x7fffc1e4). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc1d4.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0x9e2c0; clear_at 0x9e2d0.
  unpark D6 MU WM DISJ; unpark B6 MU WM DISJ. move D6 after REAL. move B6 after D6.
  assert (RX : rng RNG 0x7fffc1e4 8) by (apply (rng_sub' _ _ _ _ _ RW2); lia).
  call (unreg_one_spec RNG 0x7fffc1e4 8 0x7fffc1ec). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc1e4.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0x9e300; clear_at 0x9e310.
  unpark D7 MU WM DISJ; unpark B7 MU WM DISJ. move D7 after REAL. move B7 after D7.
  assert (RX : rng RNG 0x7fffc1ec 16) by (apply (rng_sub' _ _ _ _ _ RW2); lia).
  call (unreg_one_spec RNG 0x7fffc1ec 16 0x7fffc1fc). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc1ec.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at Symbols.AsanUbsan.Sec.s_asan_globals_p1c0%Z;
    clear_at 0x9e350.
  unpark D8 MU WM DISJ; unpark B8 MU WM DISJ. move D8 after REAL. move B8 after D8.
  assert (RX : rng RNG 0x7fffc1fc 160) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc1fc 160 0x7fffc29c). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc1fc.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at Symbols.AsanUbsan.Sec.s_asan_globals_p200%Z;
    clear_at 0x9e390.
  unpark D9 MU WM DISJ; unpark B9 MU WM DISJ. move D9 after REAL. move B9 after D9.
  assert (RX : rng RNG 0x7fffc29c 640) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc29c 640 0x7fffc51c). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc29c.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at Symbols.AsanUbsan.Sec.s_asan_globals_p240%Z;
    clear_at 0x9e3d0.
  unpark D10 MU WM DISJ; unpark B10 MU WM DISJ. move D10 after REAL. move B10 after D10.
  assert (RX : rng RNG 0x7fffc51c 20) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc51c 20 0x7fffc530). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc51c.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at Symbols.AsanUbsan.Sec.s_asan_globals_p280%Z;
    clear_at 0x9e410.
  steps_to 0x40400%Z. hstep.
  move RW4 at bottom.
  call_sp (poison_low_spec RNG 0x8000bc30 88). all: side RIMG RSTK KH. clear RW4.
  lit_nat.
  steps_to 0x40440%Z.
  amo_step. astep. amo_step. astep. astep.
  astep.
  steps_to 0x40698%Z.
  match goal with H : rw_cells _ _ (bv_unsigned sp + -208) _, S : stk _ _ lo _ |- _ => release_frame H S (bv_unsigned sp + -32) end.
  hstep. hstep. hstep. hstep.
  match goal with H : rw_cells _ _ (bv_unsigned sp + -32) _, S : stk _ _ lo _ |- _ => release_frame H S (bv_unsigned sp + -16) end.
  hstep. hstep. hstep.
  match goal with H : rw_cells _ _ (bv_unsigned sp + -16) _, S : stk _ _ lo _ |- _ => release_frame H S (bv_unsigned sp) end.
  hstep.
  unfold module_dtor_post. sys_finish.
Qed.

Section Closed.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis get_set : forall s so, get_so (set_so so s) = so.
  Hypothesis set_set : forall s so so', set_so so' (set_so so s) = set_so so' s.
  Hypothesis set_get : forall s, set_so (get_so s) s = s.

  Definition aexit_spec_closed (FOE : funcs_on_exit_specA_stmt) :=
    aexit_spec get_so set_so mdtor_pre module_dtor_proof mdtor_pre_frame FOE
               (BothOutputAndExit.F_stdio_exit.stdio_exit_proof get_so set_so get_set set_set set_get).
End Closed.
End CANSEC3.
End F_module_dtor.

Module ADriver_iface.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode Arr FP.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad STree Stdio Driver
  ProgramModel.Adapter AsanCtrl AsanEmbed ProgA AsanProgDeps.
Import ExecF ITreeA SysStepF Shadow.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.AProto
  BothStatementsAndWalkKit.AMalloc_iface BothStatementsAndWalkKit.AUri_kit BothStatementsAndWalkKit.AHarness_iface.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.StdioFiles
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Stdio_kit
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.MonadF BothExit.AExit
  BothOutputAndExit.F_module_dtor.
Export BothExit.AF_atexit.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1. Context {rc : runConstT}.
Definition AMAIN_PC : Z := 0x7fffc.
Definition ASTAGE2_RET : Z := 0x88cf4.
Definition AEXIT_PC : Z := 0x893f4.
Definition ATARGET_ALLOC_INIT : Z := 0x802c0.
Definition ATARGET_ALLOC_COUNT : Z := 0x802c4.
Definition ATARGET_RUN : Z := 0x802cc.
Definition AEMIT_PRINTF : Z := 0x80454.
Definition AFUZZ_INIT : Z := 0.
Definition AGOT_FUZZ_INIT : Z := 0x9a540.
Definition AINIT_FLAG : Z := 0x5d4150.
Definition AGOT_STDERRP : Z := 0x9a538.
Definition ASTDERRP : Z := 0x997d0.

Definition ASTAGE : Z := 0x5c4150.
Definition astage_len_sig : { n : nat | Z.of_nat n = 65536 }.
Proof. exists (Z.to_nat 65536). apply Z2Nat.id. apply Z.leb_le. reflexivity. Qed.
Definition ASTAGE_LEN : nat := proj1_sig astage_len_sig.
Lemma ASTAGE_LEN_Z : Z.of_nat ASTAGE_LEN = 65536.
Proof using . ltac2:(PinC.pin_clear []). exact (proj2_sig astage_len_sig). Qed.
Definition RSTG : region := mkRegion 0x5c4150 0x5d4150 0x5c4140 0x5d4180.
Definition ASTG (m : amem) : Prop := exists sj, rw_cells bsegs m ASTAGE [CB ASTAGE_LEN sj].

Definition ATARGET_RUN_STACK : Z := 80 + AHARNESS_STACK.

Definition RFMT : region := mkRegion 0x10000 0x20cc0 0x10000 0x20cc0.
Definition rodata_sh0 (m : amem) : Prop :=
  shadow_bytes m (shad 0x10000) (shad 0x20cc0) (fun _ => 0) /\ wr_at bsegs m (shad 0x10000) (shad 0x20cc0 - shad 0x10000).

Lemma rodata_sh0_rclean : forall m, rodata_sh0 m -> rclean m RFMT.
Proof using . ltac2:(PinC.pin_clear []).
  intros m [SB WR]. unfold rclean, RFMT, shclean; cbn [r_lo r_hi r_rlo r_rhi]. split; [|lia].
  split; [| split; [unfold hull64, KEND; lia| split; [exact WR| unfold app_blk, KLOW; lia]]].
  destruct SB as (_ & _ & SB). split; [lia|]. split; [lia|].
  intros G Hlt Hlo Hhi. exists (Z_to_bv 8 0). split.
  - apply SB. rewrite !shad_div. change ASHOFF with 0x7fff8000. lia.
  - left. reflexivity.
Qed.

Lemma rodata_sh0_fmt : forall m A n, rodata_sh0 m -> 0x10000 + 64 <= A -> 0 <= n -> A + n + 64 <= 0x20cc0 ->
  shadow_bytes m (shad (A - 64)) (shad (A + n + 64)) (fun _ => 0).
Proof using . ltac2:(PinC.pin_clear []).
  intros m A n [SB _] H1 H2 H3. eapply shadow_bytes_sub; [exact SB | |]; apply shad_mono; lia.
Qed.

Lemma rodata_sh0_frame : forall W m m', rodata_sh0 m -> munch W m m' -> wmono bsegs m m' -> appW W -> rodata_sh0 m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros W m m' [SB WR] MU WM AW. split.
  - eapply shadow_bytes_munch; [exact SB | exact MU |].
    pose proof (appW_shadow_disjoint W 0x10000 0x20cc0 AW ltac:(lia) ltac:(unfold KEND; lia)) as D. exact D.
  - eapply wr_at_transport; [exact WR | exact WM].
Qed.

Definition drv_img_ranges : list (Z * Z) :=
  [(0x10000, 0x20cc0);
   (0x5d4150, 0x5d4170);
   (RSTDERR, RSTDERR + 232); (RSTDOUT, RSTDOUT + 232); (0x9df70, 0x9df78); (0x9e060, 0x9e068); (0x9e150, 0x9e158);
   (0x5f5180, 0x5f55d0);
   (0x5d49e8, 0x5d49f0); (0x5f4ad0, 0x5f4ad8); (0x5f4ae0, 0x5f4d00); (0x5f4d00, 0x5f4d08);
   (0x5f4d20, 0x5f4d30);
   (0x9e180, 0x9e448); (0x9e490, 0x9e491); (0x9b5d0, 0x9b5d8);
   (0x1339a0, 0x1339a1); (0x9f310, 0x9f314); (0x9f3b0, 0x9f3b8);
   (0x20d20, 0x20fe0); (0x20fe0, 0x228e0); (0x228e0, 0x22980);
   (0x9e068, 0x9e0f8);
   (0x5c4140, 0x5d4180)]%Z.


Definition aat_exit (code : Z) (s : APS) (RNG : footprint) (ms : machine_state) : Prop :=
  exists (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : amem) (lo t : Z) (cdt thr sec : byte) (tm1 dso guard : word),
    ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AEXIT_PC) fc None m (seg_rom bsegs)
    /\ mdtor_pre m
    /\ stk bsegs m lo (bv_unsigned sp)
    /\ rw_cells bsegs m 0x5d49e8 [C4 (Z_to_bv 64 t)]
    /\ rw_cells bsegs m 0x5f4d00 [C4 (Z_to_bv 64 0)]
    /\ rw_cells bsegs m 0x5f4d20 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1]
    /\ atx_exit m
    /\ rw_cells bsegs m 0x1339a0 [C1 (Z_to_bv 8 0)]
    /\ rw_cells bsegs m 0x9a590 [C8 (Z_to_bv 64 0x99370); C8 (Z_to_bv 64 0x99360)]
    /\ rw_cells bsegs m 0x99360 [C8 (Z_to_bv 64 0x80860); C8 (Z_to_bv 64 0x318b0)]
    /\ rw_cells bsegs m 0x9e490 [C1 (Z_to_bv 8 0)]
    /\ rw_cells bsegs m 0x998a8 [C8 (Z_to_bv 64 0x892d8); C8 (Z_to_bv 64 0)]
    /\ rw_cells bsegs m 0x9b5d0 [C8 dso]
    /\ rw_cells bsegs m 0x5f5188 [C8 (Z_to_bv 64 0)] /\ rw_cells bsegs m 0x9e150 [C8 (Z_to_bv 64 RSTDIN)] /\ rw_cells bsegs m RSTDIN stdin_cells
    /\ rw_cells bsegs m 0x9e060 [C8 (Z_to_bv 64 RSTDOUT)] /\ rw_cells bsegs m 0x9df70 [C8 (Z_to_bv 64 RSTDERR)]
    /\ stdout_file m (aps_so s) /\ stderr_file m
    /\ rw_cells bsegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells bsegs m ssp_guard [C8 guard]
    /\ mem_inv bsegs m
    /\ tp = Z_to_bv 64 RTP /\ a0 = Z_to_bv 64 code
    /\ 0 < t < 4194304 /\ lo <= bv_unsigned sp - 48 - MDTOR_DEPTH /\ KHIGH <= lo
    /\ rng RNG lo (bv_unsigned sp - lo) /\ rng_aimg RNG /\ Forall (fun iv => rng RNG (fst iv) (snd iv - fst iv)) MDTOR_W /\ rng0 RNG
    /\ bv_unsigned sp < 2^47.

Lemma aps_get_set' : forall (s : APS) so, aps_so (aset_so so s) = so. Proof using . ltac2:(PinC.pin_clear []).
  reflexivity. Qed.
Lemma aps_set_set' : forall (s : APS) so so', aset_so so' (aset_so so s) = aset_so so' s. Proof using .
  ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma aps_set_get' : forall (s : APS), aset_so (aps_so s) s = s. Proof using . ltac2:(PinC.pin_clear []). intros [a b];
  reflexivity. Qed.





Section DrvStmts.
  Variable AI : AMallocIface.
  Notation CI := (aci AI).


  Definition dmalloc_post (L : alayout) (RNG : footprint)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (st : astate) (LB : list ablock) (n lo : Z) (m : amem)
      (r : astate * option AsanCtrl.aptr) (RNG' : footprint) : machine_state -> Prop :=
    fun ms' => fp_le RNG RNG' /\ exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom bsegs)
      /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
      /\ aheap_pres CI LB (bv_unsigned sp) m m' /\ astk_shadow_pres (bv_unsigned sp) m m'
      /\ match snd r with
         | None => False
         | Some p => exists A junk,
             a0 = Z_to_bv 64 A /\ ablock_range A n
             /\ AHEAP AI L RNG' (fst r) (HB p A n :: LB) m'
             /\ rw_cells bsegs m' A [CB (Z.to_nat n) junk]
             /\ rng RNG' A n /\ rng RNG' (shad A) (shlen (n + 7))
             /\ (is_primary n = false -> A = AsanCtrl.aptr_addr (fst r) p)
         end.

  Definition dmalloc_stmt : Prop :=
    forall (L : alayout) (RNG : footprint)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (LB : list ablock) (n lo : Z) (RESV : list (Z * Z)),
      AHEAP AI L RNG st LB m -> mem_inv bsegs m ->
      stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AMALLOC_STACK ->
      tp = Z_to_bv 64 ATP -> a0 = Z_to_bv 64 n -> 1 <= n <= AREQMAX ->
      bv_unsigned s0 <= bv_unsigned sp -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AMALLOC_PC -> bv_unsigned sp mod 16 = 0 ->
      In [AMALLOC_PC; bv_unsigned ra] (al_U L) -> In [AMALLOC_PC] (al_U L) ->
      rng RNG lo (al_top L - lo) ->
      bv_unsigned sp < 2^47 -> rng RNG lo (bv_unsigned sp - lo) ->
      aresv_ok L RESV ->
      implS bsegs RNG (aembed ATOP (AsanCtrl.amalloc ATOP RESV st n))
            (epostF (dmalloc_post L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB n lo m))
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 AMALLOC_SYM) fc None m (seg_rom bsegs)).

  Definition dfree_post (L : alayout) (RNG : footprint)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (st : astate) (LB : list ablock) (p : AsanCtrl.aptr) (lo : Z) (m : amem)
      (r : astate) (RNG' : footprint) : machine_state -> Prop :=
    fun ms' => fp_le RNG RNG' /\ exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom bsegs)
      /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
      /\ aheap_pres CI (lb_remove p LB) (bv_unsigned sp) m m' /\ astk_shadow_pres (bv_unsigned sp) m m'
      /\ AHEAP AI L RNG' r (lb_remove p LB) m'.

  Definition dfree_stmt : Prop :=
    forall (L : alayout) (RNG : footprint)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (LB : list ablock) (p : AsanCtrl.aptr) (A n lo : Z),
      AHEAP AI L RNG st LB m -> In (HB p A n) LB -> mem_inv bsegs m ->
      stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AFREE_STACK ->
      tp = Z_to_bv 64 ATP -> a0 = Z_to_bv 64 A ->
      bv_unsigned s0 <= bv_unsigned sp -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AFREE_PC -> bv_unsigned sp mod 16 = 0 ->
      In [AFREE_PC; bv_unsigned ra] (al_U L) -> In [AFREE_PC] (al_U L) ->
      rng RNG lo (al_top L - lo) ->
      bv_unsigned sp < 2^47 -> rng RNG lo (bv_unsigned sp - lo) ->
      implS bsegs RNG (aembed ATOP (AsanCtrl.afree st (Some p)))
            (epostF (dfree_post L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB p lo m))
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 AFREE_SYM) fc None m (seg_rom bsegs)).

  Definition dfree_null_post (L : alayout) (RNG : footprint)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (st : astate) (LB : list ablock) (lo : Z) (m : amem) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom bsegs)
      /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
      /\ aheap_pres CI LB (bv_unsigned sp) m m' /\ astk_shadow_pres (bv_unsigned sp) m m'
      /\ AHEAP AI L RNG st LB m'.

  Definition dfree_null_stmt : Prop :=
    forall (L : alayout) (RNG : footprint)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (LB : list ablock) (lo : Z),
      AHEAP AI L RNG st LB m -> mem_inv bsegs m ->
      stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AFREE_STACK ->
      tp = Z_to_bv 64 ATP -> a0 = Z_to_bv 64 0 ->
      bv_unsigned s0 <= bv_unsigned sp -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AFREE_PC -> bv_unsigned sp mod 16 = 0 ->
      In [AFREE_PC; bv_unsigned ra] (al_U L) -> In [AFREE_PC] (al_U L) ->
      rng RNG lo (al_top L - lo) ->
      bv_unsigned sp < 2^47 -> rng RNG lo (bv_unsigned sp - lo) ->
      evtF bsegs RNG (dfree_null_post L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB lo m)
           (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 AFREE_SYM) fc None m (seg_rom bsegs)).

  Definition ashenv_law : Prop := forall L RNG st LB m, AHEAP AI L RNG st LB m -> ashenv m.

  Lemma ashenv_law_holds : ashenv_law.
  Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI]).
    intros L RNG st LB m AH. pose proof (AI_rtcells AI _ _ _ _ _ AH) as RT. unfold artcells in RT. decompose [and] RT.
    unfold ashenv. repeat match goal with |- _ /\ _ => split end; assumption.
  Qed.

  Lemma dmalloc_M : dmalloc_stmt -> forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : amem) (s : APS) (LB : list ablock) (n lo : Z),
    AHEAP AI L RNG (aps_m s) LB m -> mem_inv bsegs m ->
    stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AMALLOC_STACK ->
    tp = Z_to_bv 64 ATP -> a0 = Z_to_bv 64 n -> 1 <= n <= AREQMAX ->
    bv_unsigned s0 <= bv_unsigned sp -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AMALLOC_PC -> bv_unsigned sp mod 16 = 0 ->
    In [AMALLOC_PC; bv_unsigned ra] (al_U L) -> In [AMALLOC_PC] (al_U L) ->
    rng RNG lo (al_top L - lo) ->
    bv_unsigned sp < 2^47 -> rng RNG lo (bv_unsigned sp - lo) ->
    aps_ok L s ->
    implMA RNG (amalloc_M n) s
      (fun r s' RNG' ms' => aps_rest s' = aps_rest s
         /\ dmalloc_post L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (aps_m s) LB n lo m (aps_m s', r) RNG' ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AMALLOC_SYM) fc None m (seg_rom bsegs)).
  Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI]).
    intros DM. intros. lazymatch goal with H : aps_ok _ _ |- _ => destruct H as [HRV HAT] end.
    apply implMA_amalloc; [exact HAT|]. eapply implF_epost_mono; [eapply DM; eauto|].
    cbv beta. intros [st' r] RNG' ms' PO. split; [reflexivity| exact PO].
  Qed.

  Lemma dfree_M : dfree_stmt -> forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : amem) (s : APS) (LB : list ablock) (p : AsanCtrl.aptr) (A n lo : Z),
    AHEAP AI L RNG (aps_m s) LB m -> In (HB p A n) LB -> mem_inv bsegs m ->
    stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AFREE_STACK ->
    tp = Z_to_bv 64 ATP -> a0 = Z_to_bv 64 A ->
    bv_unsigned s0 <= bv_unsigned sp -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AFREE_PC -> bv_unsigned sp mod 16 = 0 ->
    In [AFREE_PC; bv_unsigned ra] (al_U L) -> In [AFREE_PC] (al_U L) ->
    rng RNG lo (al_top L - lo) ->
    bv_unsigned sp < 2^47 -> rng RNG lo (bv_unsigned sp - lo) ->
    aps_ok L s ->
    implMA RNG (afree_M p) s
      (fun _ s' RNG' ms' => aps_rest s' = aps_rest s
         /\ dfree_post L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (aps_m s) LB p lo m (aps_m s') RNG' ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AFREE_SYM) fc None m (seg_rom bsegs)).
  Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI]).
    intros DF. intros. lazymatch goal with H : aps_ok _ _ |- _ => destruct H as [HRV HAT] end.
    apply implMA_afree; [exact HAT|]. eapply implF_epost_mono; [eapply DF; eauto|].
    cbv beta. intros st' RNG' ms' PO. split; [reflexivity| exact PO].
  Qed.

  Lemma aunw_drv : forall m L RNG lo PC (sp s0 ra : word),
    bv_unsigned s0 <= bv_unsigned sp -> bv_unsigned sp < 2^47 ->
    In [PC; bv_unsigned ra] (al_U L) -> In [PC] (al_U L) -> rng RNG lo (al_top L - lo) ->
    aunw m L RNG lo PC sp s0 ra [].
  Proof using . ltac2:(PinC.pin_clear []).
    intros m L RNG lo PC sp s0 ra Hs0 Hsp U2 U1 R. unfold aunw.
    destruct (Z.lt_ge_cases (bv_unsigned sp + 16) (al_top L)) as [LT|GE].
    - left. split; [exact LT|]. split; [apply uc_stop; lia|]. split; [cbn; lia|]. split; [exact U2| exact R].
    - right. split; [lia|]. split; [exact Hsp| exact U1].
  Qed.

  Lemma astk_shadow_pres_of_aheap_pres : forall LB (sp : Z) m m',
    aheap_pres CI LB sp m m' -> sp <= 2^47 -> astk_shadow_pres sp m m'.
  Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI]).
    intros LB sp m m' HP Hsp a Ha. unfold shad, AsanEmbed.ASHOFF in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia. change (2^3) with 8 in Ha.
    destruct (HP a) as [E _]; [lia| | exact E].
    right. right. right. exists (8 * (a - 2147450880)). split.
    - left. atop_facts. pose proof ATOP_al16. Z.div_mod_to_equations. lia.
    - unfold shad, AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. pose proof ATOP_al16. Z.div_mod_to_equations. lia.
  Qed.

  Theorem dmalloc_of_AI : dmalloc_stmt.
  Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI]).
    unfold dmalloc_stmt. intros until RESV. intros AH MI ST BOT LO TP A0 N S0 RA RA' SP16 U2 U1 RT SP47 RS ROK.
    eapply implF_epost_mono.
    - eapply (AI_malloc AI) with (tr := []); try eassumption.
      + apply aunw_drv; assumption.
      + lia.
    - cbv beta. intros [st' r] RNG' ms' (LE & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MI' & ST' & HP & RR).
      split; [exact LE|]. exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [reflexivity|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact HP|].
      split; [eapply astk_shadow_pres_of_aheap_pres; [exact HP| lia]| exact RR].
  Qed.

  Theorem dfree_of_AI : dfree_stmt.
  Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI]).
    unfold dfree_stmt. intros until lo. intros AH IN MI ST BOT LO TP A0 S0 RA RA' SP16 U2 U1 RT SP47 RS.
    eapply implF_epost_mono.
    - eapply (AI_free AI) with (tr := []); try eassumption.
      + apply aunw_drv; assumption.
      + lia.
    - cbv beta. intros st' RNG' ms' (LE & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MI' & ST' & HP & AH').
      split; [exact LE|]. exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [reflexivity|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact HP|].
      split; [eapply astk_shadow_pres_of_aheap_pres; [exact HP| lia]| exact AH'].
  Qed.

  Theorem dfree_null_of_AI : dfree_null_stmt.
  Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI]).
    unfold dfree_null_stmt. intros until lo. intros AH MI ST BOT LO TP A0 S0 RA RA' SP16 U2 U1 RT SP47 RS.
    eapply evtF_mono.
    - eapply (AI_free_null AI) with (tr := []); try eassumption.
      + apply aunw_drv; assumption.
      + lia.
    - cbv beta. intros ms' (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MI' & ST' & HP & AH').
      exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [reflexivity|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact HP|].
      split; [eapply astk_shadow_pres_of_aheap_pres; [exact HP| lia]| exact AH'].
  Qed.
End DrvStmts.

Section TargetRun.
  Variable AI : AMallocIface.
  Notation CI := (aci AI).

  Definition atrun_cells0 (m : amem) : Prop :=
    rw_cells bsegs m AINIT_FLAG [C1 (Z_to_bv 8 0)]
    /\ rw_cells bsegs m AAEF_INCB [C1 (Z_to_bv 8 0)]
    /\ atx_cells1w m
    /\ (exists cdt thr sec tm1, rw_cells bsegs m ALIBC [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1]).

  Definition atrun_ivs : list (Z * Z) :=
    [(RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024); (AINIT_FLAG, AINIT_FLAG + 5); (AATX, AATX + AATX_N)].

  Fixpoint rin_ivs (ivs : list (Z * Z)) (a : Z) : Prop :=
    match ivs with [] => False | (lo, hi) :: ivs' => (lo <= a < hi) \/ rin_ivs ivs' a end.

  Definition adrv_pres (LB : list ablock) (SP : Z) (m m' : amem) : Prop :=
    forall a, 0 <= a < 2^64 -> (aclient_addr CI LB SP a \/ (shad ATOP <= a < shad SP)) -> ~ rin_ivs atrun_ivs a ->
      m' (wa a) = m (wa a) /\ (wview bsegs m (wa a) <> None -> wview bsegs m' (wa a) <> None).


  Lemma adrv_pres_trans : forall LB SP m1 m2 m3, adrv_pres LB SP m1 m2 -> adrv_pres LB SP m2 m3 -> adrv_pres LB SP m1 m3.
  Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI]).
    intros LB SP m1 m2 m3 H1 H2 a Ha Hc Hx. destruct (H1 a Ha Hc Hx) as [E1 W1]. destruct (H2 a Ha Hc Hx) as [E2 W2].
    split; [congruence| auto].
  Qed.

  Definition atarget_run_postA (L : alayout) (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (s : APS) (LB : list ablock) (lo : Z) (canary : word) (m : amem)
      (r : Z) (s' : APS) (RNG' : footprint) : machine_state -> Prop :=
    fun ms' => fp_le RNG RNG' /\ exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (F' : bvmap 5 word) (fc' : bv 32) (m' : amem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom bsegs)
      /\ 0 <= r <= 78
      /\ mem_inv bsegs m' /\ frm0 fc' /\ stk bsegs m' lo (bv_unsigned sp)
      /\ adrv_pres LB (bv_unsigned sp) m m'
      /\ AHEAP AI L RNG' (aps_m s') LB m'
      /\ stdout_file m' (aps_so s')
      /\ ssp_cells m' canary
      /\ aps_ok L s'
      /\ atx_cellsR m'.

  Variable rng_fs : alayout -> footprint -> Prop.

  Definition atarget_run_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (rstk : region)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : amem)
           (s : APS) (LB : list ablock) (p : AsanCtrl.aptr) (A cap Lc : Z) (content : list Z) (lo : Z) (canary : word),
      AHEAP AI L RNG (aps_m s) LB m -> In (HB p A cap) LB -> (forall b, In b LB -> exists p' A' n', b = HB p' A' n') ->
      bytes_at bsegs m A (map (Z_to_bv 8) content) -> Forall (fun c => 0 <= c < 256) content ->
      zlength content <= cap -> cap <= 2^26 -> 0 <= Lc -> 6 + Lc <= zlength content ->
      atrun_cells0 m -> harness_invA m ->
      stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - ATARGET_RUN_STACK ->
      bv_unsigned sp + 128 = al_sp0 L -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp < 2^47 ->
      mem_inv bsegs m -> frm0 fc ->
      stdout_file m (aps_so s) -> ssp_cells m canary ->
      aps_ok L s ->
      rclean m rstk -> r_lo rstk <= lo -> bv_unsigned sp <= r_hi rstk -> ATOP <= r_rlo rstk -> rodata_sh0 m -> rclean m RBstdout ->
      tp = Z_to_bv 64 ATP ->
      a0 = Z_to_bv 64 (A + 2) -> a1 = Z_to_bv 64 Lc -> a2 = Z_to_bv 64 (A + 6 + Lc) -> a3 = Z_to_bv 64 (zlength content - 6 - Lc) ->
      HU L -> In [AMALLOC_PC; 0x80330] (al_U L) -> In [AFREE_PC; 0x803c4] (al_U L) -> In [AMALLOC_PC] (al_U L) -> In [AFREE_PC] (al_U L) ->
      rng RNG lo (bv_unsigned sp + 128 - lo) -> rng RNG lo (al_top L - lo) -> rng_aimg RNG -> rng_aimg_sh RNG -> rng_fs L RNG ->
      rrng RNG rstk -> rrng RNG RFMT -> rrng RNG RBstdout ->
      implMA RNG (runA AAllocAsan (if 0 <? Lc then znth content 2 else 0) (skipn (Z.to_nat (6 + Lc)) content)) s
             (atarget_run_postA L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB lo canary m)
             (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 ATARGET_RUN) fc None m (seg_rom bsegs)).
End TargetRun.
End CANSEC1.
End ADriver_iface.
