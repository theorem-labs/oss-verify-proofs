(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_printf_core_common.v (release lines
   73-98, 100-101, 105-127, 129-161, 164-165, 167-173, 175-193, 195-239, 241-252, 254-283, 285-286, 288-297, 301-334,
   337-346, 348-349, 351-365, 375-427, 429-449, 451-456, 458-466, 468-479, 540-542, 544, 546, 548-568, 570-574, 576-586,
   588-589, 591-594, 596-602, 632-635, 648-659, 661-681, 683-712, 714-721, 723-747, 749-756, 758-765, 771-772, 780-797,
   814-833, 835-860, 923-964, 966-1003, 1005-1011, 1013-1050, 1052-1085, 1087-1093, 1131-1144, 1146-1164, 1166-1183,
   1185-1202, 1204-1221, 1223-1240, 1242-1261, 1263-1277, 1279-1298, 1301-1314, 1316-1333, 1335-1361, 1363-1366,
   1368-1392, 1394-1396, 1398-1411, 1439-1449, 1451-1461, 1463-1473, 1475-1485, 1487-1497, 1499-1510, 1512-1538,
   1540-1565, 1567-1587, 1589-1614, 1616-1640, 1642-1670, 1672-1694, 1696-1715, 1717-1742, 1744-1777, 1779-1805,
   1807-1813, 1815-1827, 1829-1841, 1843-1860);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/: CkATables.v (release lines 19-21, 23-27,
   32-44, 46-52, 56-60, 62-81, 83-87, 96-101, 103-117, 119-124, 134-141, 143-144, 146-147), CkAShadow.v (release lines
   20-23, 25, 31-36, 41-45, 47-49, 51-59, 62-63, 65-69, 76-77, 79-87, 89-101, 109-111, 115-122, 124-135, 137-140,
   144-154, 158-159, 162-165, 174-177, 179-189, 191-204, 206, 208-215, 217-223, 225-229, 236-240, 249-254; addresses
   written as Symbols names); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/:
   AHarness_closed.v (release lines 22-23, 25-70);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/: AdlA_wrap.v (release lines 20-28,
   30-37), CrcAMirror.v (release lines 139-140, 180-183, 236-243), CrcA_comb.v (release lines 18-44, 46-60, 78-79,
   81-82, 91-95, 98-101, 104-373; addresses written as Symbols names), CrcA_cop.v (release lines 151-161, with a new
   proof at 152-161: exact of the walk in zshared/P7.v), CrcA_gen.v (release lines 19-46, 48-49, 77-80, 83-84, 86-265;
   addresses written as Symbols names); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/:
   PrimaryShadow0.v (release lines 14-36, 39, 41-86);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: AKit2.v (release lines 17-21),
   F_adrain.v (release lines 25-37, 39-113; 1 name not in the release), F_aenqueue.v (release lines 24-25, 28-44,
   46-161, 163-174, 176-224; 1 name not in the release), F_aenqueueR.v (release lines 24-25, 28-39, 41-91, 93-109,
   111-221; 1 name not in the release; addresses written as Symbols names), F_afree_s.v (release lines 19-46; addresses
   written as Symbols names), F_aintal.v (release lines 134-144, 146-254; internal_allocator_spec proved from the walk
   of internal_allocator in zshared/P1.v, with the walk of internal_memset there for its call; the section IMemset,
   imemset_spec and imemset_post removed; addresses written as Symbols names), F_afree_iseg.v (release lines 20-37,
   39-110, 112-139), F_amalloc_iseg.v (release lines 19-32, 34-77, 79-89, 91-110, 112-144), F_aput.v (release lines
   21-31, 33-66; addresses written as Symbols names), F_aqchunk.v (release lines 28-38, 40-127; addresses written as
   Symbols names), F_aalloc2.v (release lines 17-25, 73); in the 21 modules made from release files, these sentences
   that the release texts do not have: 52 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that
   first run the hypothesis selection of ZArithSel (a Require of ZArithSel in 19 of the 21 modules); 3 Local
   redefinitions that set lia, zify_internal_to_euclidean_division_equations and zify_pre_hook to bodies that the
   standard library gives them; 99 Local redefinitions that set the tactic hooks is_concrete_map, map_cbv_get,
   map_cbv_set, mem_after_store, mem_after_store_opt, step_core, transport_after_call, transport_chunks, zs_idioms,
   zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed with _default) in the Defaults_
   modules of ck/C7_1.v; 36 other Local redefinitions, of acc_facts, solve_load, transport_chunks,
   zify_convert_to_euclidean_division_equations_flag, zify_pre_extra and zstep, each with the body that a release file
   gives that tactic (21 of them with names in the body written with a longer module path in front, for example BND_ok
   as C7_2.I_fwrite.BND_ok); Proof using lines on 131 lemmas, 123 of them followed by ltac2:(PinC.pin_clear [...]),
   which clears from the proof's context the section variables that its list does not name, but not one that the goal
   depends on, nor a section Let whose hypotheses all stay; in 1 sentence besides the Local redefinitions, names written
   with a longer module path in front (F_pop_arg.pop_arg_lo as C7_2.F_pop_arg.pop_arg_lo and F_pop_arg.pop_arg_hi as
   C7_2.F_pop_arg.pop_arg_hi); in those modules, besides the Requires of ZArithSel, 117 Require, Import and Export
   sentences that the release texts do not have (41 Import sentences of modules of the merged ck/ files (for example
   Import C7_2.Stdio_kit C7_2.Stdio_kitI); 57 release sentences with some of their names only; 4 Requires of
   lib/Symbols.v; 1 Import by full module path (Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AsanS); 14
   others (for example From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.CkA Require Import
   CkATables)), in place of 45 of theirs; in the 21 modules made from release files, against the release texts, leaving
   out changes only of white space or of these kinds (Require, Import and Export sentences; numbers written as Symbols
   names; names written with a longer module path; Proof using lines; pin_clear steps; Local redefinitions of tactics;
   and Section CANSEC, Context and End CANSEC lines): 24 new or changed proofs, in the modules AdlA_wrap, CrcA_cop,
   F_adrain, F_aenqueue, F_aenqueueR, F_afree_s, F_aintal, F_aput and F_aqchunk; 12 new or changed lemma statements, in
   the modules F_adrain, F_aenqueue, F_aenqueueR, F_afree_s, F_aintal, F_aput and F_aqchunk; 6 other new or changed
   sentences, in the modules F_adrain, F_aenqueue and F_aenqueueR; besides the cited lines, the modules with cited lines
   copy word for word these lines of the same release files (each release line counted once): 157 lines of Require and
   Import sentences; 93 lines of Section, Variable, Variables, Hypothesis, Context and End sentences; 19 lines of Unset
   sentences; 22 lines of Open Scope sentences; 354 lines of Ltac definitions, Ltac redefinitions and Tactic Notations;
   and 5 lines of Notations; outside the cited lines, the modules with cited lines hold 14 release lines whose only
   change is white space (line breaks or indentation), and 2 whose only change, apart from white space, is that numbers
   are written as Symbols names. *)
(* Modified by Theorem Labs, 2026-12: its redefinition of addr_diff (in the module AKit2) made
   Local; a name for the body it gives addr_diff; 39 Local redefinitions of tactics from Stdlib's
   Zify, PreOmega and Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v,
   Lib/ZifyLit.v and LibA/StepF.v, so its proofs run the same tactic bodies as before; 18 of them
   are in the modules made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   5 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C7_3.v, SHA-256
   b8db700b1bdbb4da1356111cc840fa1a9acbae84a2a6e6a571a2ce0c38a532c6; items without data of ck/C7_3.v; names of files
   that are joined now. *)
(* Modified by Theorem Labs, 2026-12: one lemma that nothing uses left out; loads and names of other files brought up to
   date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/C7_3_general.v,
   SHA-256 ae6d614d4ab1e1c8fd976e4c9f5ab009d465fc47f4580f592f5c13f5a705fbbf; with the module paths of this target. *)
(* 3 modules: definitions, lemmas and tactics that hold no data of the program, from C7_3 (F_printf_core_common,
   CkAShadow, AKit2). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From Ltac2 Require Ltac2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr
  MachineSteps_MStateAndPropExec MemAnd3More Cells RegsEquivAnd2More LiaTuning MachineStepsAndNumberGoals Tac ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothChecksumStatementsAndImage_general
  C8_1_general.

Module F_printf_core_common.
Set Warnings "-require-in-module".
Import STRW_memsetAndRunDraw.RunDraw Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia
  Stdlib.Bool.Bool LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Arr Prelim Cells StepFAndExecF.ExecF RegsEquivAnd2More.Frame
    MachineStepsAndNumberGoals.Step
  MemAnd3More.Mem asan_agrees_alloc_forced_only.Lib.Tac.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Open Scope bv_scope.
Ltac zl_general := unfold zlength in *; cbn [length] in *; lia.
Section Sfx.
Variable fmt : list Z.
Definition sfx (k : Z) : list Z := skipn (Z.to_nat k) fmt.
End Sfx.
Import ATypes.
Section PrintfCore.
Variables (Fp B BS : Z) (RB : region).
Variables (RNG : footprint) (rstk rfmt : region).
Variables (ra : word) (q : Z) (gp tp : word) (s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e : word)
            (F : bvmap 5 word) (fc0 : bv 32) (m0 : word -> option byte)
            (lo : Z) (canary : word) (A : Z) (fmt : list Z) (AP VA : Z) (slots : list word) (nla nlt : word).
Definition ctx_all : unit :=
    let _ := (RB, RNG, rstk, rfmt, ra, q, gp, tp, s0e, s1e, s2e, s3e, s4e, s5e, s6e, s7e, s8e, s9e, s10e, s11e, F, fc0, m0,
              lo, canary, A, fmt, AP, VA, slots, nla, nlt) in tt.
Definition W : list (Z * Z) := [(lo, q); (AP, AP + 8); (Fp, Fp + 232); (B, B + BS)]%Z.
Definition Fok (Ft : bvmap 5 word) : Prop := forall k : reg, bv_unsigned k <> 10%Z -> reg_get Ft k = reg_get F k.
Lemma Fok_refl : Fok F. Proof using F. intros k _. reflexivity. Qed.
Definition hi_cells : list cell :=
    [C8 canary; C8 s11e; C8 s10e; C8 s9e; C8 s8e; C8 s7e; C8 s6e; C8 s5e; C8 s4e; C8 s3e; C8 s2e; C8 s1e; C8 s0e; C8 ra].
End PrintfCore.
Ltac transport_chunks_of_F_printf_core_common St Fp B BS SINK SFR sink_store segs m a bs :=
    repeat match goal with
    | H : bytes_at segs m ?A2 ?bs2 |- _ =>
        first [ apply (bytes_at_write_other segs m a bs A2 bs2) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_write segs m A2 n2 (wa a) bs) in H
    | H : rw_cells segs m ?A2 ?cs2 |- _ =>
        first [ apply (rw_cells_frame segs m A2 cs2 a bs) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : ro_cells segs m ?A2 ?cs2 |- _ =>
        first [ apply (ro_cells_frame segs m A2 cs2 a bs) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : u8arr segs m ?A2 ?xs |- _ =>
        first [ apply (u8arr_frame segs m A2 xs a bs) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : u8ro segs m ?A2 ?xs |- _ =>
        first [ apply (u8ro_frame segs m A2 xs a bs) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : SINK m ?st |- _ =>
        first [ apply (sink_store m st a bs) in H; [ | lia | simpl_sizes; slia | simpl_sizes; slia | simpl_sizes; slia ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from store):" H; clear H ]
    end.
Ltac transport_after_call_of_F_printf_core_common St Fp B BS SINK SFR sink_call segs m m' MU WM :=
    let W := lazymatch type of MU with munch ?W _ _ => W end in
    repeat match goal with
    | H : bytes_at segs m ?A2 ?bs2 |- _ =>
        first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
    | H : rw_cells segs m ?A2 ?cs2 |- _ =>
        first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : ro_cells segs m ?A2 ?cs2 |- _ =>
        first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : u8arr segs m ?A2 ?xs |- _ =>
        first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : u8ro segs m ?A2 ?xs |- _ =>
        first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : SINK m ?st |- _ =>
        first [ eapply (sink_call W m m' st) in H;
                [ | exact MU | exact WM
                | repeat (apply Forall_cons; [ cbn [fst snd]; slia | ]); apply Forall_nil
                | repeat (apply Forall_cons; [ cbn [fst snd]; slia | ]); apply Forall_nil ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : stk segs m ?loq ?hiq |- _ =>
        first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; slia ]
              | clear H ]
    | H : munch ?Wq ?mq m |- _ =>
        first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ unfold sub_fp; cbn [outside]; intros; slia | exact MU ] ]
              | fail 100 "callee footprint not inside caller footprint" ]
    | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
    end.
End F_printf_core_common.

Module CkAShadow.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude
  asan_agrees_alloc_forced_only.Lib.LiaTuning.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel BothChecksumStatementsAndImage_general.CkBShadow.
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra
  ::= idtac.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma zb_length : forall a, length (zb a) = length a.
Proof. intros. unfold zb. apply length_map. Qed.
Lemma skipn_nth_S : forall (l : list Z) k, (k < length l)%nat -> skipn k l = nth k l 0 :: skipn (S k) l.
Proof.
  induction l as [|x l IH]; intros k Hk; cbn in Hk; [lia|].
  destruct k as [|k]; [reflexivity|]. cbn [skipn nth]. apply IH. lia.
Qed.
End CkAShadow.

Module AKit2.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Cells RegsEquivAnd2More.Frame MachineStepsAndNumberGoals.Step
  MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Arr C8_1_general.AKit.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Lemma le1_sym : forall z, le1 (Z_to_bv 64 z) = [Z_to_bv 8 z].
Proof using . ltac2:(PinC.pin_clear []).
  intros z. unfold le1. rewrite unsigned_lit_wrap. cbn. f_equal. apply Z_to_bv8_mod.
  apply Z.mod_mod_divide. exists (2^56). reflexivity.
Qed.
Ltac xport_with asegs H MUx WMx tac :=
  lazymatch type of MUx with munch ?W ?m0 ?m =>
  lazymatch type of H with
  | rw_cells _ m0 ?A ?cs =>
    apply (rw_cells_transport asegs W m0 m A cs) in H;
    [ | exact MUx | exact WMx | cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ fst snd length]; tac ]
  | u64arr _ m0 ?A ?xs =>
    apply (u64arr_transport asegs W m0 m A xs) in H;
    [ | exact MUx | exact WMx | cbn [disjoint_from fst snd]; rewrite ?upd_length; tac ]
  | u32arr _ m0 ?A ?xs =>
    apply (u32arr_transport asegs W m0 m A xs) in H;
    [ | exact MUx | exact WMx | cbn [disjoint_from fst snd]; rewrite ?upd_length; tac ]
  | stk _ m0 ?lo ?hi =>
    apply (stk_transport_disjoint asegs W m0 m lo hi) in H; [ | exact MUx | exact WMx | cbn [disjoint_from fst snd]; tac ]
  end end.
Ltac carry_with asegs H MUx WMx tac := unbox H; xport_with asegs H MUx WMx tac.
Ltac addr_diff_guard k :=
  lazymatch eval vm_compute in ((0 <=? k) && (k <=? 4096))%Z with true => k end.
Ltac addr_diff_of_c7_3 E A :=
  lazymatch E with
  | Z.add ?X ?c1 =>
      lazymatch A with
      | Z.add X ?c2 => let c1 := zlit c1 in let c2 := zlit c2 in let k := eval vm_compute in (c1 - c2)%Z in addr_diff_guard k
      | X => let k := zlit c1 in addr_diff_guard k
      | _ => let e := zlit E in let a := zlit A in let k := eval vm_compute in (e - a)%Z in addr_diff_guard k
      end
  | _ =>
      lazymatch A with
      | Z.add E ?c2 => let c2 := zlit c2 in let k := eval vm_compute in (- c2)%Z in addr_diff_guard k
      | E => constr:(0%Z)
      | _ => let e := zlit E in let a := zlit A in let k := eval vm_compute in (e - a)%Z in addr_diff_guard k
      end
  end.
End AKit2.
