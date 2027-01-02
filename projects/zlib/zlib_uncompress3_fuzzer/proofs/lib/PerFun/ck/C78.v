(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/: AdlAGlue.v (release lines 13-14, 16-22,
   25-32, 34-43, 45-54, 59-60, 63-64, 66-67, 69-70, 72-73, 75-79, 81-84, 86-87, 90-96, 98-104, 129-130, 132-134,
   136-137, 139-140, 142-143, 145-170, 172-176, 179-180, 182-186, 188, 190-191, 193-198, 200-201, 203-205, 207-213,
   215-216, 218-219, 221-223, 225-235, 237-242, 244-248), CrcAGlue.v (release lines 14-15, 17-18, 23-24, 26-27, 29-30,
   32-33, 43-44, 52-56, 58-59, 61-68, 70-74, 84-91, 93-94, 97-103, 105-108, 110-116, 118-124, 189-198, 206-215, 217-226,
   281, 283-284, 286-287, 308-312, 424-425, 427-437, 439-444, 450-458, 460-461, 463-464, 466-471), CrcAMirror.v (release
   lines 13, 15-22, 24, 26-32, 34-35, 37-39, 41-48, 51-54, 56-60, 62-67, 69-79, 81-85, 88-95, 97-106, 108-121, 123-124,
   126-127, 129-137, 142-143, 145-146, 148-149, 151-152, 154-161, 163, 165-166, 168-169, 172, 174-175, 177, 179,
   185-186, 188-189, 191-196, 198-202, 204-214, 216-217, 219-223, 226-229, 231-234, 245-246, 248-249, 251-262, 269-270,
   272-273, 275-276, 278-279, 281-282, 284-286, 289-296, 298-312), CrcATac.v (release lines 44-47), FuzzAGlue.v (release
   lines 11-12, 14-16, 18-19, 21-22, 24-27, 29-30, 32-33, 35-41, 43-51, 53-54, 56-62, 64-65, 67-68, 70-71, 73-76, 78-81,
   83-88); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/: WStr.v (release lines 49-55,
   57-65, 67-75, 77-81); projects/zlib/checksum_fuzzer/proofs/lib/zshared/: MemchrPShared.v (not in the release; that
   file was made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_memchr.v (lines
   16-333) at theorem-labs/oss-verify-proofs@07c9dc0b0c67; this module leaves out 12 sentences of MemchrPShared.v
   (memchr_zimg and memchr_c_w and their proofs) and 2 of its Require or Import sentences), IsnPShared.v, sha256
   b96cedc99dc8391f8b5f10d04fb9be849e8107fc61f0ef1ad1f678e1adba3d67 (not in the release; in iprem, unland, BND_ok, LE,
   LC, SBND_ok, SE, SC, SJ and strnlen_i_body, a goal of numerals alone is closed by a boolean computation, zg5, not
   lia, as in that version; that file was made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: I_strnlen.v (lines 17-620) and
   RtCells.v (lines 21-23, 25-27) at theorem-labs/oss-verify-proofs@07c9dc0b0c67; this module leaves out 1 Require or
   Import sentence of IsnPShared.v), PopPShared.v, sha256
   9c920dfd1b64bf1cfec921f22868f8b8fffbb35dff926c19d06e15a594c7803f (not in the release; that file was made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_apopulate.v (lines 20-1152), ARep.v
   (lines 63-66, 228-229), F_apoison.v (lines 20-28, 42-49, 133-145), F_ammap.v (lines 26-44, 91-108), F_aensure.v
   (lines 71-79, 81-82, 103-122, 127-157), ARepFrame.v (lines 163-164, 177-178, 191-192, 203-205, 258-259, 446-447,
   455), ARepKit.v (lines 81-82) and F_aalloc3.v (lines 25-43) at theorem-labs/oss-verify-proofs@07c9dc0b0c67; this
   module has, more than PopPShared.v, 4 Local redefinitions that set the tactic hooks zs_idioms, zs_idioms_in, zs_wrap
   and zs_wrap_in back to their release bodies, copied (renamed with _default) in the Defaults_ modules of ck/C78.v;
   this module has 4 Require or Import sentences in place of 2 of PopPShared.v's); in a module SymLia, a copy of
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/SymLia.v, sha256
   dc3408c8f9cef8c1ae10fc953cdd917ead885f77dbca163f98430cd4a99fc7ab (not in the release; that file holds LiaTuning's
   relevance pruning zify_prune_relevant without its guard, so that section hypotheses are pruned as local ones are, and
   was made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/LiaTuning.v (lines 471-490:
   rv4_ids, with its guard false and its result split into local and section hypotheses, as zs_ids; line 492: rv_prune0,
   as zs_prune, which clears the section hypotheses that it selects too, and only the local ones when clearing them all
   fails; line 493: zify_prune_relevant, as zify_prune_relevant_s) at theorem-labs/oss-verify-proofs@07c9dc0b0c67; apart
   from leaving out SymLia.v's licence and Modified-by comments (its lines 1-7), this module differs from SymLia.v in
   two lines: its Set Default Proof Mode line has #[global], as LiaTuning.v line 9 has, where SymLia.v has #[export],
   and its first comment line calls it SymLia, not SymLia.v); the modules Defaults_Step and Defaults_ZBridge hold copies
   of the release bodies of tactic hooks, each renamed with _default, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/Step.v (lines 251-257, 620-635, 637-661,
   663-667, 768-790) and projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/ZBridge.v (lines
   313-328), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; each of these modules also has a Require of ZArithSel and a
   Require Import of the file it copies from; in the 6 modules made from release files, these sentences that the release
   texts do not have: 8 Local redefinitions of lia, lia3 and tlia that first run the hypothesis selection of ZArithSel
   (a Require of ZArithSel in all 6 modules); 12 Local redefinitions that set lia,
   zify_internal_to_euclidean_division_equations and zify_pre_hook to bodies that the standard library gives them; 7
   Local redefinitions that set the tactic hooks is_concrete_map, map_cbv_get, map_cbv_set, mem_after_store,
   mem_after_store_opt, step_core and transport_chunks back to their release bodies, copied (renamed with _default) in
   the Defaults_ modules of ck/C78.v; 2 other Local redefinitions, of solve_load and zstep, each with the body that a
   release file gives that tactic, but with names in each body written with a longer module path in front (for example
   solve_load_base as OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.solve_load_base);
   in those modules, besides the Requires of ZArithSel, 2 Require, Import and Export sentences that the release texts do
   not have (2 Import sentences of modules of the merged ck/ files (for example Import C78.CrcAGlue)), in place of 2 of
   theirs; besides the cited lines, the modules with cited lines copy word for word these lines of the same release
   files (each release line counted once): 69 lines of Require and Import sentences; 10 lines of Set and Unset
   sentences; 11 lines of Open Scope sentences; and 31 lines of Ltac definitions and Ltac redefinitions; outside the
   cited lines, the modules with cited lines hold 14 release lines whose only change is white space (line breaks or
   indentation). *)
(* Modified by Theorem Labs, 2026-12: 21 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its proofs run the
   same tactic bodies as before; 1 of them is in each of the modules MemchrPShared, IsnPShared and
   PopPShared; 1 of them is in a module made from release files (the release text does not have it); the
   module MemchrPShared leaves out 13 of the 14 Local redefinitions that this change adds to
   zshared/MemchrPShared.v (this file has the same 13 at its top level, before that module). *)
(* Modified by Theorem Labs, 2026-12: loads ck/CellLia.v; the disjointness goals of pop_map_spec use lia_d1 of that
   file, which first gives lia at most one "or" hypothesis, after its d1_flat has split the "and" hypotheses. *)
(* Modified by Theorem Labs, 2026-12: the local redefinition of Step.slia runs its body directly, without gdisp, as the
   body does more than lia; the module SymLia, its Import and the local redefinition of zify_prune_relevant that used it
   are removed, as no lia runs them now; 2 comments are removed. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are
   broken. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C78.v, SHA-256
   421ccacc85a2fee66c10334d9805fb367fb471cd4d49eb43edfdde4708f2242e; the end of the image is a variable or a field, not
   a number; addresses of read-only data became variables that each build's file fills; without its lists of instruction
   words, which have a file of their own; one more argument where a lemma over the image's end is used; a name that
   holds an address says this target's symbol and offset; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date; tactics called by another name; one tactic under another name. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C78.v, SHA-256
   69341fb728757dc91193bb7e16b4a2ae3c78dedd0ca3217b0aa7e8338fc800a9; with the module paths of this target. *)
Set Warnings "-require-in-module".

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ImgTop.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general
  BothRuntimeState_general2And3More C78_general C78_general2 C78_general3And7More C8_1_general C8_Iface_general
  KitCore_general KitCore_general2 KitCore_general3 P5t_general SFModel_generalAndF_memset_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl_data.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Bytes_data.
Module Defaults_Step.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec MemAnd3More Cells.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MemAnd3More.Exec.

Export MemAnd3More.FP MachineStepsAndNumberGoals.ZBridge.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Import MachineStepsAndNumberGoals.Step.
Ltac is_concrete_map_default R := lazymatch R with TNode _ _ _ => idtac | TEmpty => idtac end.
Ltac map_cbv_get_default :=
  let g := lazymatch goal with |- ?g => g end in
  let g' := eval cbv beta iota delta [tget] in g in set_concl g'.
Ltac map_cbv_set_default :=
  let g := lazymatch goal with |- ?g => g end in
  let g' := eval cbv beta iota delta [tset] in g in set_concl g'.
Ltac mem_after_store_default :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F ?pc ?fc ?rv (write_to_mem ?m (wa (?A + Z.of_nat ?kn)) ?bs) ?ro) =>
    let c' := cell_of_bytes bs in
    lazymatch goal with
    | H : rw_cells segs m A ?cs |- _ =>
        let c := eval_cell_at cs kn in
        lazymatch c with Some ?c0 =>
          try lazymatch goal with
          | HI : mem_inv segs m |- _ =>
              apply (mem_inv_store_cbytes segs m (wa (A + Z.of_nat kn)) c') in HI;
              [ | exact I | apply (rw_cells_store_ok segs m A cs kn c0 _ H); [cells_cbv; reflexivity | reflexivity] ]
          end;
          change bs with (cbytes c');
          let H' := fresh "CH" in
          pose proof (rw_cells_write segs m A cs kn c0 c' H ltac:(cells_cbv; reflexivity) ltac:(reflexivity) I) as H';
          clear H;
          cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.sub] in H';
          transport_chunks segs m (A + Z.of_nat kn)%Z (cbytes c');
          let m' := fresh "m" in
          remember (write_to_mem m (wa (A + Z.of_nat kn)) (cbytes c')) as m' eqn:Heqm;
          clear Heqm; try clear m; try rename H' into H
        end
    end
  end.
Ltac mem_after_store_opt_default :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ _) _) => mem_after_store
  | _ => idtac
  end.
Ltac step_core_default segs R F pc fc rv m ro :=
  let fw := eval vm_compute in (fetch_word segs (Z_to_bv 64 pc)) in
  lazymatch fw with
  | Some ?w =>
    let ec := eval vm_compute in (is_ecall w) in
    lazymatch ec with
    | false =>
      let d := eval vm_compute in (decode_any w) in
      lazymatch d with
      | Some (?i, ?sz) =>
        eapply (evt_step_gen segs _ R F (Z_to_bv 64 pc) fc rv m ro w i sz);
        [ vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; reflexivity
        | exec_pre i;
          exec_cbv; simp_is_x0; simp_regs; vnorm_for i;
          try solve_load; try solve_store;
          reflexivity
        | simp_regs; vnorm_for i; mem_after_store_opt; post_step i ]
      | None => fail "undecodable instruction at" pc
      end
    | true => fail "ecall at" pc
    end
  | None => fail "no instruction at" pc
  end.
End Defaults_Step.

Module Defaults_ZBridge.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.

Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Import MachineStepsAndNumberGoals.ZBridge.
Ltac zs_wrap_default e := rewrite (unsigned_lit_wrap e).
Ltac zs_wrap_in_default e H := rewrite (unsigned_lit_wrap e) in H.
End Defaults_ZBridge.
From Stdlib Require ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.cks Require CkTables CkModel
  CkMathAdler
  CkWalk.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
Module AdlAGlue.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathAdler CkWalk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= Zify.zify; xlia Stdlib.micromega.Lia.zchecker.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= Z.to_euclidean_division_equations.
Local Ltac Zify.zify_pre_hook ::= idtac.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Lemma lo16_mach : forall a, a mod 65536 = lo16 a.
Proof. intros a. symmetry. apply lo16_mod. Qed.
Lemma hi16_mach : forall a, 0 <= a -> bv_swrap 32 (bv_wrap 32 a ≫ 16) = hi16 a.
Proof.
  intros a Ha. rewrite hi16_div_mod. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 16) with 65536.
  Z.div_mod_to_equations. lia.
Qed.
Lemma land_negflag : forall (c : bool) K, 0 <= K < 2^64 ->
  Z.land ((0 - Z.b2z c) mod 18446744073709551616) K = (if c then K else 0).
Proof.
  intros [|] K HK; cbn [Z.b2z].
  - change ((0 - 1) mod 18446744073709551616) with (Z.ones 64). rewrite Z.land_comm, Z.land_ones by lia.
    apply Z.mod_small. lia.
  - reflexivity.
Qed.
Lemma csub_mach : forall x, 0 <= x < 2^63 ->
  Z_to_bv 64 (x + Z.land ((0 - Z.b2z (65520 <? x)) mod 18446744073709551616) 18446744073709486095) = Z_to_bv 64 (csub x).
Proof.
  intros x Hx. rewrite land_negflag by lia. rewrite csub_sltu.
  destruct (65520 <? x).
  - apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
    replace (x + 18446744073709486095) with (x - 65521 + 1 * 18446744073709551616) by lia.
    rewrite Z.mod_add by lia. reflexivity.
  - rewrite Z.add_0_r, Z.sub_0_r. reflexivity.
Qed.
Lemma csub16_mach : forall s, 0 <= s < 2^40 ->
  Z_to_bv 64 (s ≪ 16 + Z.land ((0 - Z.b2z (65520 <? s)) mod 18446744073709551616) 18446744069415567360) = Z_to_bv 64 (csub s * 2^16).
Proof.
  intros s Hs. rewrite land_negflag by lia. rewrite Z.shiftl_mul_pow2 by lia. rewrite csub_sltu_shift16.
  destruct (65520 <? s).
  - apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
    replace (s * 2^16 + 18446744069415567360) with (s * 2^16 - 65521 * 2^16 + 1 * 18446744073709551616) by lia.
    rewrite Z.mod_add by lia. reflexivity.
  - rewrite Z.add_0_r, Z.sub_0_r. reflexivity.
Qed.
Lemma csub_le : forall x, 0 <= x -> 0 <= csub x <= x.
Proof. intros x Hx. unfold csub, BASE. destruct (Z.leb_spec 65521 x); lia. Qed.
Definition amag_t (x : Z) : Z := x * AMAGIC / 2^64.
Definition amag_q (x : Z) : Z := Z.shiftr (Z.shiftr (x - amag_t x) 1 + amag_t x) 15.
Lemma amag_t_mach : forall x, 0 <= x -> (x * 4223091239536077) ≫ 64 = amag_t x.
Proof. intros x Hx. unfold amag_t, AMAGIC. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.
Lemma amag_q_div : forall x, 0 <= x < 2^64 -> amag_q x = x / BASE.
Proof. intros x Hx. unfold amag_q, amag_t. apply adler_magic_div. lia. Qed.
Lemma amag_t_range : forall x, 0 <= x < 2^64 -> 0 <= amag_t x <= x.
Proof. intros x Hx. unfold amag_t. apply adler_magic_t_le. lia. Qed.
Lemma amag_v_range : forall x, 0 <= x < 2^64 -> 0 <= Z.shiftr (x - amag_t x) 1 + amag_t x <= x.
Proof.
  intros x Hx. pose proof (amag_t_range x Hx). rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
  Z.div_mod_to_equations. lia.
Qed.
Lemma amag_q_range : forall x, 0 <= x < 2^64 -> 0 <= amag_q x <= x /\ 0 <= amag_q x * 65521 <= x.
Proof.
  intros x Hx. rewrite amag_q_div by exact Hx. unfold BASE. Z.div_mod_to_equations. lia.
Qed.
Lemma amag_mod : forall x, 0 <= x < 2^64 -> x - amag_q x * 65521 = x mod BASE.
Proof. intros x Hx. rewrite amag_q_div by exact Hx. apply mod_BASE_sub. Qed.
Lemma adler_len1_exit : forall adler x, 0 <= x < 256 ->
  let a1 := csub (lo16 adler + x) in
  Z.lor (csub (a1 + hi16 adler) * 2^16) a1 = adler32_z_model adler [x].
Proof.
  intros adler x Hx. cbv zeta. rewrite <- (adler_len1_path adler x Hx). cbv zeta.
  rewrite <- !csub_sltu. rewrite <- csub_sltu_shift16. reflexivity.
Qed.
Lemma adler_short_exit : forall adler bs, Zlen bs <> 1 -> Zlen bs < 16 ->
  let ab := adler_fold (lo16 adler, hi16 adler) bs in
  Z.lor ((snd ab mod BASE) * 2 ^ 16) (csub (fst ab)) = adler32_z_model adler bs.
Proof.
  intros adler bs H1 H16. cbv zeta. rewrite <- adler_short_path by assumption.
  rewrite csub_sltu, mod_BASE_sub. reflexivity.
Qed.
Import C78_general.AdlAGlue.
Lemma adl_resm_eq : forall res a1 b1 a2 b2 l, a2 = a1 -> b2 = b1 ->
  res = adl_resm (adler_fold (a1, b1) l) -> res = adl_resm (adler_fold (a2, b2) l).
Proof. intros res a1 b1 a2 b2 l -> ->. exact (fun H => H). Qed.
Lemma shl16_small : forall x, 0 <= x < 2^40 -> (x ≪ 16) mod 18446744073709551616 = x * 65536.
Proof. intros x Hx. rewrite Z.shiftl_mul_pow2 by lia. change (2^16) with 65536. apply Z.mod_small. lia. Qed.
Lemma shiftr3_add16 : forall x, Z.shiftr (x + 16) 3 = Z.shiftr x 3 + 2.
Proof. intros x. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia. Qed.
Lemma skipn16 : forall (l : list Z) k, (k + 16 <= length l)%nat ->
  skipn k l = nth k l 0 :: nth (k+1) l 0 :: nth (k+2) l 0 :: nth (k+3) l 0 :: nth (k+4) l 0 :: nth (k+5) l 0 :: nth (k+6) l 0 :: nth (k+7) l 0
           :: nth (k+8) l 0 :: nth (k+9) l 0 :: nth (k+10) l 0 :: nth (k+11) l 0 :: nth (k+12) l 0 :: nth (k+13) l 0 :: nth (k+14) l 0 :: nth (k+15) l 0
           :: skipn (k + 16) l.
Proof.
  assert (S1 : forall (l : list Z) k, (k < length l)%nat -> skipn k l = nth k l 0 :: skipn (S k) l).
  { induction l as [|x l IH]; intros k Hk; cbn in Hk; [lia|]. destruct k as [|k]; [reflexivity|]. cbn [skipn nth]. apply IH. lia. }
  intros l k Hk.
  rewrite (S1 l k) by lia. f_equal.
  replace (S k) with (k + 1)%nat by lia. rewrite (S1 l (k + 1)%nat) by lia. f_equal.
  replace (S (k + 1)) with (k + 2)%nat by lia. rewrite (S1 l (k + 2)%nat) by lia. f_equal.
  replace (S (k + 2)) with (k + 3)%nat by lia. rewrite (S1 l (k + 3)%nat) by lia. f_equal.
  replace (S (k + 3)) with (k + 4)%nat by lia. rewrite (S1 l (k + 4)%nat) by lia. f_equal.
  replace (S (k + 4)) with (k + 5)%nat by lia. rewrite (S1 l (k + 5)%nat) by lia. f_equal.
  replace (S (k + 5)) with (k + 6)%nat by lia. rewrite (S1 l (k + 6)%nat) by lia. f_equal.
  replace (S (k + 6)) with (k + 7)%nat by lia. rewrite (S1 l (k + 7)%nat) by lia. f_equal.
  replace (S (k + 7)) with (k + 8)%nat by lia. rewrite (S1 l (k + 8)%nat) by lia. f_equal.
  replace (S (k + 8)) with (k + 9)%nat by lia. rewrite (S1 l (k + 9)%nat) by lia. f_equal.
  replace (S (k + 9)) with (k + 10)%nat by lia. rewrite (S1 l (k + 10)%nat) by lia. f_equal.
  replace (S (k + 10)) with (k + 11)%nat by lia. rewrite (S1 l (k + 11)%nat) by lia. f_equal.
  replace (S (k + 11)) with (k + 12)%nat by lia. rewrite (S1 l (k + 12)%nat) by lia. f_equal.
  replace (S (k + 12)) with (k + 13)%nat by lia. rewrite (S1 l (k + 13)%nat) by lia. f_equal.
  replace (S (k + 13)) with (k + 14)%nat by lia. rewrite (S1 l (k + 14)%nat) by lia. f_equal.
  replace (S (k + 14)) with (k + 15)%nat by lia. rewrite (S1 l (k + 15)%nat) by lia. f_equal.
  f_equal. lia.
Qed.
Lemma adler_fold_16 : forall sa sb b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 l,
  adler_fold (sa, sb) (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: l)
  = adler_fold (sa + b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12 + b13 + b14 + b15,
                sb + (sa + b0) + (sa + b0 + b1) + (sa + b0 + b1 + b2) + (sa + b0 + b1 + b2 + b3) + (sa + b0 + b1 + b2 + b3 + b4) + (sa + b0 + b1 + b2 + b3 + b4 + b5) + (sa + b0 + b1 + b2 + b3 + b4 + b5 + b6) + (sa + b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7) + (sa + b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8) + (sa + b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9) + (sa + b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10) + (sa + b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11) + (sa + b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12) + (sa + b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12 + b13) + (sa + b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12 + b13 + b14) + (sa + b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12 + b13 + b14 + b15)) l.
Proof. intros. reflexivity. Qed.
Lemma adl_resm_eq0 : forall res a1 b1 a2 b2, a2 = a1 -> b2 = b1 -> res = adl_resm (a1, b1) -> res = adl_resm (a2, b2).
Proof. intros res a1 b1 a2 b2 -> ->. exact (fun H => H). Qed.
Definition adl_blocks_res (k : nat) (ab : Z * Z) (l : list Z) : Z :=
  match skipn (k * Z.to_nat NMAX) l with
  | [] => adl_resc (adler_blocks k ab l)
  | rest => adl_resm (adler_fold (adler_blocks k ab l) rest)
  end.
Definition adl_red (ab : Z * Z) : Z * Z := (fst ab mod 65521, snd ab mod 65521).
Definition adl_inner_res (k : nat) (r : Z) (ab : Z * Z) (l : list Z) : Z :=
  adl_blocks_res k (adl_red (adler_fold ab (firstn (Z.to_nat r) l))) (skipn (Z.to_nat r) l).
Lemma adl_blocks_res_S : forall k ab l, adl_blocks_res (S k) ab l = adl_inner_res k NMAX ab l.
Proof.
  intros k ab l. unfold adl_inner_res, adl_blocks_res, adl_red. rewrite adler_blocks_S_front. cbv zeta.
  change BASE with 65521. generalize (Z.to_nat NMAX). intros N.
  rewrite skipn_skipn. replace (k * N + N)%nat with (S k * N)%nat by lia. reflexivity.
Qed.
Lemma adl_inner_res_0 : forall k ab l, adl_inner_res k 0 ab l = adl_blocks_res k (adl_red ab) l.
Proof. intros. reflexivity. Qed.
Lemma adl_blocks_res_red_eq : forall res k a1 b1 a2 b2 l, a2 = a1 -> b2 = b1 ->
  res = adl_blocks_res k (adl_red (a1, b1)) l -> res = adl_blocks_res k (adl_red (a2, b2)) l.
Proof. intros res k a1 b1 a2 b2 l -> ->. exact (fun H => H). Qed.
Lemma adl_inner_res_16 : forall k r sa sb b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 l, 0 <= r ->
  adl_inner_res k (r + 16) (sa, sb) (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: l)
  = adl_inner_res k r (sa + b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12 + b13 + b14 + b15,
                       sb + (sa + b0) + (sa + b0 + b1) + (sa + b0 + b1 + b2) + (sa + b0 + b1 + b2 + b3) + (sa + b0 + b1 + b2 + b3 + b4) + (sa + b0 + b1 + b2 + b3 + b4 + b5) + (sa + b0 + b1 + b2 + b3 + b4 + b5 + b6) + (sa + b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7) + (sa + b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8) + (sa + b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9) + (sa + b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10) + (sa + b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11) + (sa + b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12) + (sa + b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12 + b13) + (sa + b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12 + b13 + b14) + (sa + b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12 + b13 + b14 + b15)) l.
Proof.
  intros. unfold adl_inner_res. replace (Z.to_nat (r + 16)) with (16 + Z.to_nat r)%nat by lia. reflexivity.
Qed.
Lemma adl_blocks_res_0_nil : forall ab, adl_blocks_res 0 ab [] = adl_resc ab.
Proof. intros. reflexivity. Qed.
Lemma adl_blocks_res_0_cons : forall ab l, l <> [] -> adl_blocks_res 0 ab l = adl_resm (adler_fold ab l).
Proof. intros ab [|x l] H; [congruence| reflexivity]. Qed.
Lemma adl_inner_res_eq : forall res k r a1 b1 a2 b2 l, a2 = a1 -> b2 = b1 ->
  res = adl_inner_res k r (a1, b1) l -> res = adl_inner_res k r (a2, b2) l.
Proof. intros res k r a1 b1 a2 b2 l -> ->. exact (fun H => H). Qed.
Lemma adl_model_blocks : forall adler bs, 16 <= Zlen bs ->
  adler32_z_model adler bs = adl_blocks_res (Z.to_nat (Zlen bs / NMAX)) (lo16 adler, hi16 adler) bs.
Proof.
  intros adler bs H16. rewrite (adler_long_path adler bs H16). cbv zeta. unfold adl_blocks_res.
  assert (N0 : 0 <= Zlen bs / NMAX) by (apply Z.div_pos; unfold NMAX, Zlen in *; lia).
  replace (Z.to_nat (NMAX * (Zlen bs / NMAX))) with (Z.to_nat (Zlen bs / NMAX) * Z.to_nat NMAX)%nat
    by (rewrite <- Z2Nat.inj_mul by (unfold NMAX; lia); f_equal; lia).
  destruct (skipn (Z.to_nat (Zlen bs / NMAX) * Z.to_nat NMAX) bs) as [|x r].
  - unfold adl_resc. reflexivity.
  - cbv zeta. rewrite !mod_BASE_sub. unfold adl_resm, BASE. reflexivity.
Qed.
Lemma cnt347 : forall q, 0 <= q < 347 -> bv_swrap 32 ((q - 347) mod 18446744073709551616 + 1) = q + 1 - 347.
Proof.
  intros q Hq. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.
Lemma sub5552_mach : forall x, Z_to_bv 64 (x + 18446744073709546064) = Z_to_bv 64 (x - 5552).
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
  replace (x + 18446744073709546064) with (x - 5552 + 1 * 18446744073709551616) by lia. apply Z.mod_add. lia.
Qed.
End AdlAGlue.
From Stdlib Require NArith.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.cks Require ChecksumModel
  CkMathCrc.
Module CrcAGlue.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.cks Require CkTables CkModel
  CkMathCrc.
Import CkTables CkModel ChecksumModel.CkXt ChecksumModel.CkMultmodp CkMathCrc.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= Zify.zify; xlia Stdlib.micromega.Lia.zchecker.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= Z.to_euclidean_division_equations.
Local Ltac Zify.zify_pre_hook ::= idtac.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
End CrcAGlue.
Module CrcAMirror.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.cks Require CkTables CkModel
  CkMathCrc
  CkWalk.
Import CkTables CkModel ChecksumModel.CkXt ChecksumModel.CkMultmodp CkMathCrc CkWalk.
Import C78.CrcAGlue.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= Zify.zify; xlia Stdlib.micromega.Lia.zchecker.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= Z.to_euclidean_division_equations.
Local Ltac Zify.zify_pre_hook ::= idtac.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
End CrcAMirror.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
From LinuxProcessSemantics.LinuxProcessSem Require RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  StepFAndExecF.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Module CrcATac.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr.
Import Arr MemAnd3More.Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import StepFAndExecF.StepF.
Import C78.CrcAGlue.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac zify_lts K :=
  unfold bv_lts in K; rewrite ?land7_mod in K;
  rewrite !signed_lit_small64 in K by (Z.div_mod_to_equations; lia);
  zify_bool K.
Ltac ck_join n okpc :=
  lazymatch goal with
  | |- evtF ?segs ?RNG ?Q (MS ?R ?F _ ?fc ?rv ?m ?ro) =>
      let p := eval vm_compute in (bv_key (Z_to_bv 5 n)) in
      let H := fresh "CONT" in
      enough (H : forall y : word, evtF segs RNG Q (MS (tset p y R) F (Z_to_bv 64 okpc) fc rv m ro));
      [ | let y := fresh "y" in intros y;
          let g := lazymatch goal with |- ?g => g end in
          let g' := eval cbv beta iota delta [tset mkR] in g in change g' ]
  end.
Ltac ck_done n :=
  lazymatch goal with
  | CONT : forall y : word, evtF _ _ _ _ |- _ =>
      let v := reg_val n in exact (CONT v)
  end.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
End CrcATac.
Module FuzzAGlue.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathCrc CkMathAdler CkWalk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= Zify.zify; xlia Stdlib.micromega.Lia.zchecker.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= Z.to_euclidean_division_equations.
Local Ltac Zify.zify_pre_hook ::= idtac.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
End FuzzAGlue.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require StrFun.
Module WStr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells Arr.
Import MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells MachineStepsAndNumberGoals.Step Arr
  MemAnd3More.Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::=
  C78.Defaults_Step.is_concrete_map_default R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::=
  C78.Defaults_Step.map_cbv_get_default.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::=
  C78.Defaults_Step.map_cbv_set_default.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::=
  C78.Defaults_Step.mem_after_store_default.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::=
  C78.Defaults_Step.mem_after_store_opt_default.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::=
  MachineStepsAndNumberGoals.Step.solve_load_base.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv
  m ro ::= C78.Defaults_Step.step_core_default segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= C8_Iface_general.Defaults_Step.transport_chunks_default segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::=
  MachineStepsAndNumberGoals.Step.step;
  MachineStepsAndNumberGoals.ZBridge.zsimp.
Local Ltac Lia.lia ::= BothRuntimeState_general.ALayout.lia_of_ALayout.
End WStr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More SymStepAndSymAcc
  SharedWalkSteps SymAmoAddAnd5More SymPlainAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require Export C78Code.
Module MemchrPShared.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Import Bytes_data.Bytes.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
Import STRW_memsetAndRunDraw.RunDraw.

Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt SymStepAndSymAcc.SymStep
  SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymAmoAddAnd5More.SymPort SymPlainAnd3More.SymData SymStepAndSymAcc.SymAcc SymAmoAddAnd5More.SymStore.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Export C78Code.
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepFAndExecF.StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepFAndExecF.StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Import C78_general.MemchrPShared.
Section ZPORT.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variable za : Z.
Variable d_88 : Z.
Variable d_96 : Z.
Hypothesis ZCA : code_at segs za (fill za (memchr_items d_88 d_96)).
Hypothesis ZOK : items_okb za 0 (memchr_items d_88 d_96) = true.
Hypothesis ZRO_d_88 : ro_bytes_b segs d_88 (cbytes (C8 (Z_to_bv 64 0x101010101010100%Z))) = true.
Hypothesis ZRG_d_88 : (img_lo <= d_88 /\ d_88 + 0x1000 <= img_hi)%Z.
Hypothesis ZRO_d_96 : ro_bytes_b segs d_96 (cbytes (C8 (Z_to_bv 64 0x8080808080808080%Z))) = true.
Hypothesis ZRG_d_96 : (img_lo <= d_96 /\ d_96 + 0x1000 <= img_hi)%Z.
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za, d_88, d_96, ZCA, ZOK, ZRO_d_88, ZRG_d_88,
  ZRO_d_96, ZRG_d_96, ZIMG) as ZU; clear ZU.
Local Ltac zstep ::= pcnorm; sym_ro d_88 0x101010101010100%Z ZRO_d_88; sym_ro d_96 0x8080808080808080%Z ZRO_d_96; sstep8 ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments memchr_items : simpl never.
Section CANSEC1.
Context {rc : runConstT}.
Local Abbreviation le_val_xor_bcast := (C78_general.MemchrPShared.le_val_xor_bcast img_lo img_hi d_88 d_96 ZRG_d_88
  ZRG_d_96 ZIMG).
Definition memchr_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 a1 a2 : word) (buf : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1
                 (Z_to_bv 64 (memchr_res (bv_unsigned a0) (bv_unsigned a1 mod 256) (bv_unsigned a2) buf))
                 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [] m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ bytes_at segs m' (bv_unsigned a0) buf.
Section Proofs.
  Variables (RNG : footprint) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (buf : list byte).
  Hypothesis MI : mem_inv segs m.
  Hypothesis BUF : bytes_at segs m (bv_unsigned a0) buf.
  Hypothesis OK : memchr_ok (bv_unsigned a0) (bv_unsigned a1 mod 256) (bv_unsigned a2) buf.
  Hypothesis RB : rng RNG (bv_unsigned a0) (Z.of_nat (length buf)).
  Hypothesis RIMG : rng RNG img_lo (img_hi - img_lo).
  Let MU : munch [] m m := munch_refl [] m.
  Let WM : wmono segs m m := wmono_refl segs m.
  Notation A := (bv_unsigned a0).
  Notation n := (bv_unsigned a2).
  Notation c := ((bv_unsigned a1) mod 256)%Z.
  Notation POST := (memchr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 buf m).
  Notation ST pc x5 x10 x12 x13 x14 x15 x16 x17 :=
    (MS (mkR ra sp gp tp x5 t1 t2 s0 s1 x10 (Z_to_bv 64 c) x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None m (seg_rom segs)).
  Notation CMAGIC := 72340172838076672%Z.
  Notation HIGHS := 9259542123273814144%Z.
  Notation ONES := 72340172838076673%Z.
  Local Abbreviation NOB := (C78_general.MemchrPShared_2.NOB a1 buf).
  Local Abbreviation A_bound := (C78_general.MemchrPShared_2.A_bound segs a0 a1 a2 m buf BUF).
  Local Abbreviation NOB_0 := (C78_general.MemchrPShared_2.NOB_0 a1 buf).
  Local Abbreviation NOB_S := (C78_general.MemchrPShared_2.NOB_S a1 buf).
  Local Abbreviation readable := (C78_general.MemchrPShared_2.readable a0 a1 a2 buf OK).
  Local Abbreviation readable8 := (C78_general.MemchrPShared_2.readable8 a0 a1 a2 buf OK).
  Local Abbreviation res_found := (C78_general.MemchrPShared_2.res_found a0 a1 a2 buf).
  Local Abbreviation res_none := (C78_general.MemchrPShared_2.res_none a0 a1 a2 buf).
  Lemma memchr_tail : forall (k : nat) (i : Z) (x5 x12 x14 x15 x16 x17 : word),
    Z.to_nat (n - i) = k -> (0 <= i < n)%Z -> NOB i ->
    evtF segs RNG POST (ST (za + 0xa0) x5 (Z_to_bv 64 (A + i)) x12 (Z_to_bv 64 (n - i)) x14 x15 x16 x17).
  Proof using segs img_lo img_hi za d_88 d_96 ZCA ZOK ZRO_d_88 ZRG_d_88 ZRO_d_96 ZRG_d_96 ZIMG RNG ra sp gp tp t1 t2 s0
    s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m buf MI BUF OK RB RIMG. ltac2:(PinC.pin_clear [@segs;
    @img_lo; @img_hi; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96; @ZRG_d_96; @ZIMG; @RNG; @ra; @sp;
    @gp; @tp; @t1; @t2; @s0; @s1; @a0; @a1; @a2; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6;
    @F; @fc; @m; @buf; @MI; @BUF; @OK; @RB; @RIMG]).
    induction k as [|k IH]; intros i x5 x12 x14 x15 x16 x17 Hk Hi HN; pose proof A_bound as AB; [lia|].
    destruct (readable i Hi HN) as [b Hn]. pose proof (nth_error_lt _ _ _ Hn).
    pose proof (u8ro_read segs m A buf i b _ BUF Hn ltac:(lia) eq_refl) as RD.
    zstep. zstep. if_cases K; zify_cond K.
    - zstep. rewrite <- (res_found i b Hi HN Hn K). finish.
    - zstep. zstep. zstep. if_cases K0; zify_cond K0.
      + replace (n - i + -1)%Z with (n - (i + 1))%Z by lia. replace (A + i + 1)%Z with (A + (i + 1))%Z by lia.
        apply (IH (i + 1)%Z); try lia. eapply NOB_S; eauto; lia.
      + zstep. zstep. rewrite <- res_none at 1. { finish. }
        replace n with (i + 1)%Z by lia. eapply NOB_S; eauto; lia.
  Qed.
  Lemma memchr_tail_entry : forall (i : Z) (x5 x13 x14 x15 x16 x17 : word),
    (0 <= i <= n)%Z -> NOB i ->
    evtF segs RNG POST (ST (za + 0x98) x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14 x15 x16 x17).
  Proof using segs img_lo img_hi za d_88 d_96 ZCA ZOK ZRO_d_88 ZRG_d_88 ZRO_d_96 ZRG_d_96 ZIMG RNG ra sp gp tp t1 t2 s0
    s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m buf MI BUF OK RB RIMG. ltac2:(PinC.pin_clear [@segs;
    @img_lo; @img_hi; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96; @ZRG_d_96; @ZIMG; @RNG; @ra; @sp;
    @gp; @tp; @t1; @t2; @s0; @s1; @a0; @a1; @a2; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6;
    @F; @fc; @m; @buf; @MI; @BUF; @OK; @RB; @RIMG]).
    intros i x5 x13 x14 x15 x16 x17 Hi HN; pose proof A_bound as AB.
    zstep. zstep. if_cases K; zify_cond K.
    - zstep. zstep. rewrite <- res_none at 1. { finish. } replace n with i by lia. exact HN.
    - apply (memchr_tail (Z.to_nat (n - i)) i); lia || assumption.
  Qed.
  Lemma memchr_words : forall (k : nat) (i : Z) (x5 x17 : word),
    Z.to_nat (n - i) = k -> (0 <= i)%Z -> (i + 8 <= n)%Z -> ((A + i) mod 8 = 0)%Z -> NOB i ->
    evtF segs RNG POST (ST (za + 0x74) x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) (Z_to_bv 64 CMAGIC) (Z_to_bv 64 HIGHS)
                       (Z_to_bv 64 (c * ONES)) (Z_to_bv 64 7) x17).
  Proof using segs img_lo img_hi za d_88 d_96 ZCA ZOK ZRO_d_88 ZRG_d_88 ZRO_d_96 ZRG_d_96 ZIMG RNG ra sp gp tp t1 t2 s0
    s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m buf MI BUF OK RB RIMG. ltac2:(PinC.pin_clear [@segs;
    @img_lo; @img_hi; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96; @ZRG_d_96; @ZIMG; @RNG; @ra; @sp;
    @gp; @tp; @t1; @t2; @s0; @s1; @a0; @a1; @a2; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6;
    @F; @fc; @m; @buf; @MI; @BUF; @OK; @RB; @RIMG]).
    induction k as [k IH] using lt_wf_ind; intros i x5 x17 Hk Hi Hi8 Hal HN; pose proof A_bound as AB.
    pose proof (readable8 i Hi Hi8 Hal HN) as HW.
    pose proof (bytes_at_read segs m A buf i 8 BUF ltac:(lia) HW) as RD.
    set (chunk := firstn 8 (skipn (Z.to_nat i) buf)) in RD.
    assert (CL : length chunk = 8%nat). { subst chunk. rewrite firstn_length, skipn_length. lia. }
    pose proof (le_val_range _ (bytes_ok_map chunk)) as WR. rewrite length_map, CL in WR.
    change (256 ^ Z.of_nat 8)%Z with (2^64)%Z in WR.
    pose proof (le_val_range _ (bytes_ok_xor _ c (bytes_ok_map chunk) ltac:(lia))) as XR. rewrite !length_map, CL in XR.
    change (256 ^ Z.of_nat 8)%Z with (2^64)%Z in XR.
    do 6 zstep.
    rewrite (load8_le_val chunk CL).
    replace (Z.lxor (le_val (map bv_unsigned chunk)) (c * ONES)) with (le_val (map (fun b => Z.lxor b c) (map bv_unsigned chunk))).
    2:{ change ONES with ONES64b. rewrite <- ones_8, <- CL, <- (length_map bv_unsigned). symmetry. apply le_val_xor_bcast; [apply bytes_ok_map| lia]. }
    if_cases K; zify_cond K.
    -
      clear K. destruct (readable i ltac:(lia) HN) as [b Hn].
      pose proof (u8ro_read segs m A buf i b _ BUF Hn ltac:(lia) eq_refl) as RD1.
      zstep. zstep. zstep. if_cases Kb; zify_cond Kb.
      + zstep. zstep. zstep. if_cases Kz; zify_cond Kz; [|exfalso; lia].
        replace (n - i + -1)%Z with (n - (i + 1))%Z by lia. replace (A + i + 1)%Z with (A + (i + 1))%Z by lia.
        apply (memchr_tail (Z.to_nat (n - (i + 1))) (i + 1)); try lia. eapply NOB_S; eauto; lia.
      + zstep. zstep. rewrite <- (res_found i b ltac:(lia) HN Hn Kb). finish.
    - apply (haszero64_clang _ (bytes_ok_xor _ c (bytes_ok_map chunk) ltac:(lia)) ltac:(rewrite !length_map; exact CL)) in K.
      rewrite In0_xor in K.
      assert (HN8 : NOB (i + 8)).
      { intros j b Hj Hn. destruct (Nat.lt_ge_cases j (Z.to_nat i)) as [Hlt|Hge]. { exact (HN _ _ Hlt Hn). }
        intros Hb. apply K. rewrite <- Hb. apply in_map. subst chunk.
        apply nth_error_In with (n := (j - Z.to_nat i)%nat).
        rewrite nth_error_firstn. replace (Nat.ltb _ _) with true by (symmetry; apply Nat.ltb_lt; lia).
        rewrite nth_error_skipn, <- Hn. f_equal. lia. }
      zstep. zstep. zstep. if_cases K8; zify_cond K8.
      + replace (A + i + 8)%Z with (A + (i + 8))%Z by lia. replace (n - i + -8)%Z with (n - (i + 8))%Z by lia.
        apply (IH (Z.to_nat (n - (i + 8)))); try lia; try exact HN8. all: Z.div_mod_to_equations; lia.
      + replace (A + i + 8)%Z with (A + (i + 8))%Z by lia. replace (n - i + -8)%Z with (n - (i + 8))%Z by lia.
        apply (memchr_tail_entry (i + 8)); try lia; exact HN8.
  Qed.
  Lemma memchr_mid : forall (i : Z) (x5 x13 x14 x15 x16 x17 : word),
    (0 <= i <= n)%Z -> NOB i -> ((bv_unsigned x14 = 0)%Z <-> i = n) -> (i = n \/ (A + i) mod 8 = 0)%Z ->
    evtF segs RNG POST (ST (za + 0x44) x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14 x15 x16 x17).
  Proof using segs img_lo img_hi za d_88 d_96 ZCA ZOK ZRO_d_88 ZRG_d_88 ZRO_d_96 ZRG_d_96 ZIMG RNG ra sp gp tp t1 t2 s0
    s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m buf MI BUF OK RB RIMG. ltac2:(PinC.pin_clear [@segs;
    @img_lo; @img_hi; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96; @ZRG_d_96; @ZIMG; @RNG; @ra; @sp;
    @gp; @tp; @t1; @t2; @s0; @s1; @a0; @a1; @a2; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6;
    @F; @fc; @m; @buf; @MI; @BUF; @OK; @RB; @RIMG]).
    intros i x5 x13 x14 x15 x16 x17 Hi HN H14 Hal; pose proof A_bound as AB.
    zstep. if_cases K; zify_cond K.
    - apply H14 in K. subst i. zstep. zstep. rewrite <- res_none at 1; [finish| exact HN].
    - assert (Hin : (i < n)%Z). { destruct (Z.eq_dec i n) as [E|]; [|lia]. exfalso. apply K. apply H14. exact E. }
      destruct Hal as [|Hal]; [lia|].
      destruct (readable i ltac:(lia) HN) as [b Hn].
      pose proof (u8ro_read segs m A buf i b _ BUF Hn ltac:(lia) eq_refl) as RD.
      zstep. zstep. if_cases Kb; zify_cond Kb.
      + apply memchr_tail_entry; [lia| exact HN].
      + zstep. zstep. if_cases K8; zify_cond K8.
        * apply memchr_tail_entry; [lia| exact HN].
        * do 7 zstep.
          apply (memchr_words (Z.to_nat (n - i)) i); try lia. exact HN.
  Qed.
  Local Abbreviation b2z_word_zero_iff := (C78_general.MemchrPShared_2.b2z_word_zero_iff a1).
  Lemma memchr_head : forall (k : nat) (i : Z) (x5 x13 x14 x17 : word),
    Z.to_nat (n - i) = k -> (0 <= i < n)%Z -> NOB i -> ((A + i) mod 8 <> 0)%Z ->
    evtF segs RNG POST (ST (za + 0x1c) x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14 (Z_to_bv 64 (A + i + 1)) (Z_to_bv 64 1) x17).
  Proof using segs img_lo img_hi za d_88 d_96 ZCA ZOK ZRO_d_88 ZRG_d_88 ZRO_d_96 ZRG_d_96 ZIMG RNG ra sp gp tp t1 t2 s0
    s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m buf MI BUF OK RB RIMG. ltac2:(PinC.pin_clear [@segs;
    @img_lo; @img_hi; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96; @ZRG_d_96; @ZIMG; @RNG; @ra; @sp;
    @gp; @tp; @t1; @t2; @s0; @s1; @a0; @a1; @a2; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6;
    @F; @fc; @m; @buf; @MI; @BUF; @OK; @RB; @RIMG]).
    induction k as [|k IH]; intros i x5 x13 x14 x17 Hk Hi HN Hal; pose proof A_bound as AB; [lia|].
    destruct (readable i Hi HN) as [b Hn]. pose proof (nth_error_lt _ _ _ Hn).
    pose proof (u8ro_read segs m A buf i b _ BUF Hn ltac:(lia) eq_refl) as RD.
    zstep. zstep. zstep. if_cases Kb; zify_cond Kb.
    - apply (memchr_tail (Z.to_nat (n - i)) i); try lia. exact HN.
    - pose proof (NOB_S i b ltac:(lia) HN Hn Kb) as HN1.
      zstep. zstep. zstep. zstep. zstep. if_cases Kal; zify_cond Kal.
      + replace (A + i + 1)%Z with (A + (i + 1))%Z by lia. replace (n - i + -1)%Z with (n - (i + 1))%Z by lia.
        apply (memchr_mid (i + 1)); try lia; try exact HN1.
        * rewrite b2z_word_zero_iff, Z.ltb_ge. lia.
        * right. revert Kal. zb_masks. intros Kal. Z.div_mod_to_equations; lia.
      + zstep. zstep. if_cases K1; zify_cond K1.
        * replace (A + i + 2)%Z with (A + (i + 1) + 1)%Z by lia.
          replace (A + i + 1)%Z with (A + (i + 1))%Z by lia. replace (n - i + -1)%Z with (n - (i + 1))%Z by lia.
          apply (IH (i + 1)%Z); try lia; try exact HN1. revert Kal. zb_masks. intros Kal. Z.div_mod_to_equations; lia.
        * replace (A + i + 1)%Z with (A + (i + 1))%Z by lia. replace (n - i + -1)%Z with (n - (i + 1))%Z by lia.
          apply (memchr_mid (i + 1)); try lia; try exact HN1. rewrite b2z_word_zero_iff, Z.ltb_ge. lia.
  Qed.
  Lemma memchr_body :
    evtF segs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
  Proof using segs img_lo img_hi za d_88 d_96 ZCA ZOK ZRO_d_88 ZRG_d_88 ZRO_d_96 ZRG_d_96 ZIMG RNG ra sp gp tp t0 t1 t2
    s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m buf MI BUF OK RB RIMG.
    ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96;
    @ZRG_d_96; @ZIMG; @RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2; @s0; @s1; @a0; @a1; @a2; @a3; @a4; @a5; @a6; @a7; @s2;
    @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc; @m; @buf; @MI; @BUF; @OK; @RB; @RIMG]).
    pose proof A_bound as AB. pose proof (zr_word a1) as R1. unfold inr64 in R1.
    zstep. replace (Z.land (bv_unsigned a1) 255) with c.
    2:{ change 255%Z with (2^8 - 1)%Z. rewrite zb_land_mask by lia. reflexivity. }
    zstep. zstep. zstep. if_cases Kal; zify_cond Kal.
    -
      eapply evtF_eq.
      2:{ apply (memchr_mid 0 t0 (Z_to_bv 64 (Z.land A 7)) (Z_to_bv 64 (Z.b2z (0 <? n)%Z)) a5 a6 a7); try lia.
          - apply NOB_0. - rewrite b2z_word_zero_iff, Z.ltb_ge. lia.
          - right. revert Kal. zb_masks. intros Kal. rewrite Z.add_0_r. exact Kal. }
      unfold mkR. rewrite Z_to_bv_plus0, Z.sub_0_r, Z_to_bv_bv_unsigned. reflexivity.
    - zstep. if_cases K0; zify_cond K0.
      +
        eapply evtF_eq.
        2:{ apply (memchr_mid 0 t0 (Z_to_bv 64 (Z.land A 7)) (Z_to_bv 64 (Z.b2z (0 <? n)%Z)) a5 a6 a7); try lia.
            - apply NOB_0. - rewrite b2z_word_zero_iff, Z.ltb_ge. lia. }
        unfold mkR. rewrite Z_to_bv_plus0, Z.sub_0_r, Z_to_bv_bv_unsigned. reflexivity.
      + zstep. zstep.
        eapply evtF_eq.
        2:{ apply (memchr_head (Z.to_nat n) 0 t0 (Z_to_bv 64 (Z.land A 7)) (Z_to_bv 64 (Z.b2z (0 <? n)%Z)) a7); try lia.
            - apply NOB_0. - revert Kal. zb_masks. intros Kal. rewrite Z.add_0_r. exact Kal. }
        unfold mkR. rewrite Z_to_bv_plus0, Z.sub_0_r, Z_to_bv_bv_unsigned, Z.add_0_r. reflexivity.
  Qed.
End Proofs.
Lemma memchr_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (buf : list byte),
  bytes_at segs m (bv_unsigned a0) buf ->
  memchr_ok (bv_unsigned a0) (bv_unsigned a1 mod 256) (bv_unsigned a2) buf ->
  mem_inv segs m ->
  rng RNG (bv_unsigned a0) (Z.of_nat (length buf)) ->
  rng RNG img_lo (img_hi - img_lo) ->
  evtF segs RNG (memchr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 buf m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi za d_88 d_96 ZCA ZOK ZRO_d_88 ZRG_d_88 ZRO_d_96 ZRG_d_96 ZIMG. ltac2:(PinC.pin_clear
  [@segs; @img_lo; @img_hi; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96; @ZRG_d_96; @ZIMG; @buf;
  @BUF; @OK; @MI; @RB; @RIMG; @m]). zport_use. intros until buf. intros BUF OK MI RB RIMG. apply memchr_body;
  assumption. Qed.
End CANSEC1.
End ZPORT.
End MemchrPShared.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require KitCore
  AFreeModelAnd4More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require SymAmo.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require
  NodesAAndSysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require AGen.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore SymRet SymZc SymShadowAnd2More
  MizPSharedAnd2More M2sPShared ImsPSharedAndRipPShared UnwQShared.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf_in H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land_in e H.
Module IsnPShared.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import MachineStepsAndNumberGoals.ZBridge.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require KitCore.
Import AsanW.KitCore.AImg.
Import AFreeModelAnd4More.ShadowTac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require SFModel.
Import P5t_general.P5pc_2 KitCore_general3.I_printf_lib AsanW.KitCore.I_printf_lib.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require SymAmo.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt SymStepAndSymAcc.SymStep
  SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymAmoAddAnd5More.SymPort SymAmo SymAmoAddAnd5More.SymAmoAdd SymAmoAddAnd5More.SymStep1.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require AGen.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore.
Import zshared.KitCore.ZAKitQ zshared.KitCore.ZAKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require SymRet SymZc.
Import SymPlainAnd3More.SymData SymPlainAnd3More.SymCall SymRet SymZc OffsetPairAnd3More.SymZb SymStepAndSymAcc.SymAcc
  SymAmoAddAnd5More.SymStore SymShadowAnd2More.SymShadow.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require M2sPShared.


From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require UnwQShared.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide)
  ltac:(WalkAndLiaTier0U.LiaTier0U.tlia_u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
(* A goal with no evar and no variable is closed by a boolean computation over its numerals (Z.leb, Z.ltb, Z.eqb),
   not by lia; any other goal goes to lia. *)
Local Ltac zg5_go :=
  lazymatch goal with
  | |- _ /\ _ => split; zg5_go
  | |- (_ <= _)%Z => apply (proj1 (Z.leb_le _ _)); reflexivity
  | |- (_ < _)%Z => apply (proj1 (Z.ltb_lt _ _)); reflexivity
  | |- ~ (@eq Z _ _) => apply (proj1 (Z.eqb_neq _ _)); reflexivity
  end.
Local Ltac zg5 :=
  lazymatch goal with |- ?g =>
    tryif (assert_fails (idtac; has_evar g); assert_fails (idtac; match g with context [?x] => is_var x end))
    then zg5_go else lia
  end.

Export C78Code.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepFAndExecF.StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepFAndExecF.StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Import C78_general2.IsnPShared C78_general2.IsnPShared_2.
Section ZPORT. Context {ZT : imgTopT}.
Variable segs : list Segment.
Variable za_mi : Z.
Variable za_si : Z.
Variable za_inited : Z.
Variable za_strnlen : Z.
Variable za_mth : Z.
Variable s__ZN6__asan18TryAsanInitFromRtlEv_mi : Z.
Variable d_64_mi : Z.
Variable s__ZN11__sanitizer15internal_memchrEPKvim_mi : Z.
Variable c_340_mi : Z.
Variable d_348_mi : Z.
Variable s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi : Z.
Variable s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi : Z.
Variable s___asan_region_is_poisoned_mi : Z.
Variable d_512_mi : Z.
Variable s__ZN6__asan23IsInterceptorSuppressedEPKc_mi : Z.
Variable c_536_mi : Z.
Variable c_632_mi : Z.
Variable d_664_mi : Z.
Variable s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi : Z.
Variable d_460_si : Z.
Variable d_604_si : Z.
Variable d_0_inited : Z.
Variable s_memchr : Z.
Variable s__ZN6__asan28asan_flags_dont_use_directlyE : Z.
Variable s___asan_shadow_memory_dynamic_address : Z.
Variable s__ZN11__sanitizer21common_flags_dont_useE : Z.
Variable c_128_tri : Z.
Variable c_228_rip : Z.
Variable s__ZN11__sanitizer11mem_is_zeroEPKcm_rip : Z.
Variable d_772_rip : Z.
Variable d_776_rip : Z.
Variable s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip : Z.
Variable d_284_m2s_rip : Z.
Variable d_ones_mch : Z.
Variable d_highs_mch : Z.
Variable d_msg_rip : Z.
Variable d_msg_m2s : Z.
Variable d_file_miz : Z.
Variable d_msg_miz : Z.
Variable d_64_si : Z.
Hypothesis ZCA_mi : code_at segs za_mi (fill za_mi (__interceptor_memchr_items za_inited s__ZN6__asan18TryAsanInitFromRtlEv_mi d_64_mi (d_348_mi + 0x10) s__ZN11__sanitizer15internal_memchrEPKvim_mi c_340_mi d_348_mi s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi s___asan_region_is_poisoned_mi d_512_mi s__ZN6__asan23IsInterceptorSuppressedEPKc_mi c_536_mi c_632_mi d_664_mi s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi)).
Hypothesis ZOK_mi : items_okb za_mi 0 (__interceptor_memchr_items za_inited s__ZN6__asan18TryAsanInitFromRtlEv_mi d_64_mi (d_348_mi + 0x10) s__ZN11__sanitizer15internal_memchrEPKvim_mi c_340_mi d_348_mi s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi s___asan_region_is_poisoned_mi d_512_mi s__ZN6__asan23IsInterceptorSuppressedEPKc_mi c_536_mi c_632_mi d_664_mi s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi) = true.
Hypothesis ZCA_si : code_at segs za_si (fill za_si (__interceptor_strnlen_items s__ZN6__asan18TryAsanInitFromRtlEv_mi
  d_64_si d_348_mi (d_348_mi + 0x10) c_340_mi s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi
  s___asan_region_is_poisoned_mi d_460_si s__ZN6__asan23IsInterceptorSuppressedEPKc_mi c_536_mi c_632_mi d_604_si
  s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi)).
Hypothesis ZOK_si : items_okb za_si 0 (__interceptor_strnlen_items s__ZN6__asan18TryAsanInitFromRtlEv_mi d_64_si
  d_348_mi (d_348_mi + 0x10) c_340_mi s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi
  s___asan_region_is_poisoned_mi d_460_si s__ZN6__asan23IsInterceptorSuppressedEPKc_mi c_536_mi c_632_mi d_604_si
  s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi) = true.
Hypothesis ZCA_inited : code_at segs za_inited (fill za_inited
  (P3CodeAnd17More.UnwQSharedCode._ZN6__asan10AsanInitedEv_items
  d_0_inited)).
Hypothesis ZOK_inited : items_okb za_inited 0 (P3CodeAnd17More.UnwQSharedCode._ZN6__asan10AsanInitedEv_items d_0_inited)
  = true.
Hypothesis ZCA_strnlen : code_at segs za_strnlen (fill za_strnlen (strnlen_items za_mth)).
Hypothesis ZOK_strnlen : items_okb za_strnlen 0 (strnlen_items za_mth) = true.
Hypothesis ZCA_mth : code_at segs za_mth (fill za_mth (memchr_thunk_items za_mi)).
Hypothesis ZOK_mth : items_okb za_mth 0 (memchr_thunk_items za_mi) = true.
Hypothesis ZNI : forall s1 s2 : Z, (img_top <= s1)%Z -> no_image segs s1 s2.
Hypothesis ZRG_d_64_mi : (0x10000 <= d_64_mi /\ d_64_mi + 0x1000 <= img_top)%Z.
Hypothesis ZRG_d_64_si : (0x10000 <= d_64_si /\ d_64_si + 0x1000 <= img_top)%Z.
Hypothesis ZRG_d_348_mi : (0x10000 <= d_348_mi /\ d_348_mi + 0x1000 <= img_top)%Z.
Hypothesis ZRO_d_664_mi : ro_bytes_b segs d_664_mi (cbytes (C8 (Z_to_bv 64 0xaaaaaaaaaaaaaaaa%Z))) = true.
Hypothesis ZRG_d_664_mi : (0x10000 <= d_664_mi /\ d_664_mi + 0x1000 <= img_top)%Z.
Hypothesis ZRO_d_604_si : ro_bytes_b segs d_604_si (cbytes (C8 (Z_to_bv 64 0xaaaaaaaaaaaaaaaa%Z))) = true.
Hypothesis ZRG_d_604_si : (0x10000 <= d_604_si /\ d_604_si + 0x1000 <= img_top)%Z.
Hypothesis ZRG_d_0_inited : (0x10000 <= d_0_inited /\ d_0_inited + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s_memchr : (0x10000 <= s_memchr /\ s_memchr + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE : (0x10000 <= s__ZN6__asan28asan_flags_dont_use_directlyE /\
  s__ZN6__asan28asan_flags_dont_use_directlyE + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s___asan_shadow_memory_dynamic_address : (0x10000 <= s___asan_shadow_memory_dynamic_address /\
  s___asan_shadow_memory_dynamic_address + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s__ZN11__sanitizer21common_flags_dont_useE : (0x10000 <= s__ZN11__sanitizer21common_flags_dont_useE /\
  s__ZN11__sanitizer21common_flags_dont_useE + 0x1000 <= img_top)%Z.
Hypothesis ZCA_memchr : code_at segs s_memchr (fill s_memchr (C78Code.memchr_items d_ones_mch d_highs_mch)).
Hypothesis ZOK_memchr : items_okb s_memchr 0 (C78Code.memchr_items d_ones_mch d_highs_mch) = true.
Hypothesis ZB_memchr : zbundle ((ro_bytes_b segs d_ones_mch (cbytes (C8 (Z_to_bv 64 0x101010101010100%Z))) = true) /\
  ((0x10000 <= d_ones_mch /\ d_ones_mch + 0x1000 <= img_top)%Z) /\ (ro_bytes_b segs d_highs_mch (cbytes (C8 (Z_to_bv 64
  0x8080808080808080%Z))) = true) /\ ((0x10000 <= d_highs_mch /\ d_highs_mch + 0x1000 <= img_top)%Z)).
Hypothesis ZCA_tri : code_at segs s__ZN6__asan18TryAsanInitFromRtlEv_mi (fill s__ZN6__asan18TryAsanInitFromRtlEv_mi
  (P3CodeAnd17More.TriPSharedCode._ZN6__asan18TryAsanInitFromRtlEv_items d_0_inited c_128_tri)).
Hypothesis ZOK_tri : items_okb s__ZN6__asan18TryAsanInitFromRtlEv_mi 0
  (P3CodeAnd17More.TriPSharedCode._ZN6__asan18TryAsanInitFromRtlEv_items d_0_inited c_128_tri) = true.
Hypothesis ZCA_rip : code_at segs s___asan_region_is_poisoned_mi (fill s___asan_region_is_poisoned_mi
  (P3CodeAnd17More.RipPSharedCode.__asan_region_is_poisoned_items (d_348_mi + 0x10) (d_348_mi + 0x18) (d_348_mi + 0x20)
    (d_348_mi +
  0x28) c_228_rip s__ZN11__sanitizer11mem_is_zeroEPKcm_rip (d_348_mi + 0x8) d_772_rip d_776_rip
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip d_msg_rip)).
Hypothesis ZOK_rip : items_okb s___asan_region_is_poisoned_mi 0
  (P3CodeAnd17More.RipPSharedCode.__asan_region_is_poisoned_items
  (d_348_mi + 0x10) (d_348_mi + 0x18) (d_348_mi + 0x20) (d_348_mi + 0x28) c_228_rip
  s__ZN11__sanitizer11mem_is_zeroEPKcm_rip (d_348_mi + 0x8) d_772_rip d_776_rip
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip d_msg_rip) = true.
Hypothesis ZB_rip : zbundle (((0x10000 <= (d_0_inited + 0x8) /\ (d_0_inited + 0x8) + 0x1000 <= img_top)%Z) /\ (code_at
  segs c_228_rip (fill c_228_rip (P3CodeAnd17More.M2sPSharedCode.m2s_items (d_348_mi + 0x10) (d_348_mi + 0x18) (d_348_mi
    + 0x20)
  (d_348_mi + 0x28) (d_348_mi + 0x8) d_284_m2s_rip d_msg_m2s s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip))) /\
  (items_okb c_228_rip 0 (P3CodeAnd17More.M2sPSharedCode.m2s_items (d_348_mi + 0x10) (d_348_mi + 0x18) (d_348_mi + 0x20)
    (d_348_mi +
  0x28) (d_348_mi + 0x8) d_284_m2s_rip d_msg_m2s s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip) = true) /\ (code_at segs
  s__ZN11__sanitizer11mem_is_zeroEPKcm_rip (fill s__ZN11__sanitizer11mem_is_zeroEPKcm_rip
  (P3CodeAnd17More.MizPSharedCode._ZN11__sanitizer11mem_is_zeroEPKcm_items d_file_miz d_msg_miz
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip))) /\ (items_okb s__ZN11__sanitizer11mem_is_zeroEPKcm_rip 0
  (P3CodeAnd17More.MizPSharedCode._ZN11__sanitizer11mem_is_zeroEPKcm_items d_file_miz d_msg_miz
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip) = true)).
Definition zc_memchr := @MemchrPShared.memchr_spec segs _ _ s_memchr d_ones_mch d_highs_mch ZCA_memchr ZOK_memchr (proj1
  ZB_memchr) (proj1 (proj2 ZB_memchr)) (proj1 (proj2 (proj2 ZB_memchr))) (proj2 (proj2 (proj2 ZB_memchr))) ltac:(lia).
Definition zc_tri := @MizPSharedAnd2More.TriPShared.tryinit_spec segs _ _ s__ZN6__asan18TryAsanInitFromRtlEv_mi
  d_0_inited c_128_tri
  ZCA_tri ZOK_tri ZRG_d_0_inited ltac:(lia).
Definition zc_inited := @UnwQShared.asan_inited_spec _ segs za_inited d_0_inited ZCA_inited ZOK_inited ZRG_d_0_inited.
Definition zc_rip := ltac:(let H := fresh "H" in pose proof (@ImsPSharedAndRipPShared.RipPShared.rip_spec segs _ _
  s___asan_region_is_poisoned_mi c_228_rip s__ZN11__sanitizer11mem_is_zeroEPKcm_rip d_772_rip d_776_rip
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip d_msg_rip d_348_mi s__ZN6__asan28asan_flags_dont_use_directlyE
    s___asan_shadow_memory_dynamic_address (d_0_inited + 0x8) s__ZN11__sanitizer21common_flags_dont_useE
  d_284_m2s_rip _ _ _ ZCA_rip ZOK_rip ZRG_d_348_mi ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE
    ZRG_s___asan_shadow_memory_dynamic_address (proj1 ZB_rip) ZRG_s__ZN11__sanitizer21common_flags_dont_useE (proj1
    (proj2
  ZB_rip)) (proj1 (proj2 (proj2 ZB_rip))) (proj1 (proj2 (proj2 (proj2 ZB_rip)))) (proj2 (proj2 (proj2 (proj2 ZB_rip))))
  ltac:(lia)) as H; zc_norm H; exact H).
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za_mi, za_si, za_inited, za_strnlen, za_mth,
  s__ZN6__asan18TryAsanInitFromRtlEv_mi, d_64_mi, s__ZN11__sanitizer15internal_memchrEPKvim_mi, c_340_mi, d_348_mi,
  s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi,
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi,
  s___asan_region_is_poisoned_mi, d_512_mi, s__ZN6__asan23IsInterceptorSuppressedEPKc_mi, c_536_mi, c_632_mi, d_664_mi,
  s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi, d_460_si, d_604_si, d_0_inited, s_memchr,
    s__ZN6__asan28asan_flags_dont_use_directlyE, s___asan_shadow_memory_dynamic_address,
    s__ZN11__sanitizer21common_flags_dont_useE,
  c_128_tri, c_228_rip, s__ZN11__sanitizer11mem_is_zeroEPKcm_rip, d_772_rip, d_776_rip,
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip, d_284_m2s_rip, d_ones_mch, d_highs_mch, d_msg_rip, d_msg_m2s,
  d_file_miz, d_msg_miz, d_64_si, ZCA_mi, ZOK_mi, ZCA_si, ZOK_si, ZCA_inited, ZOK_inited, ZCA_strnlen, ZOK_strnlen,
  ZCA_mth, ZOK_mth, ZNI, ZRG_d_64_mi, ZRG_d_64_si, ZRG_d_348_mi, ZRO_d_664_mi, ZRG_d_664_mi, ZRO_d_604_si, ZRG_d_604_si,
  ZRG_d_0_inited, ZRG_s_memchr, ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE,
    ZRG_s___asan_shadow_memory_dynamic_address, ZRG_s__ZN11__sanitizer21common_flags_dont_useE, ZCA_memchr, ZOK_memchr,
    ZB_memchr, ZCA_tri,
  ZOK_tri, ZCA_rip, ZOK_rip, ZB_rip) as ZU; clear ZU.
Local Ltac zstep ::= mpc; pcnorm; with_code ltac:(fun CA OK => first [ sstep8c CA OK | sym_ro d_664_mi 0xaaaaaaaaaaaaaaaa%Z ZRO_d_664_mi; sym_ro d_604_si 0xaaaaaaaaaaaaaaaa%Z ZRO_d_604_si; sstep8c CA OK ]).
Local Ltac StrwF.cur_mem_addr ::= with_code ltac:(fun CA OK => sym_cur_mem_addr CA).
Local Ltac StepFAndExecF.StepF.step ::= mpc; pcnorm; with_code ltac:(fun CA OK => pcnorm; first [ sstep8_1 CA OK |
  sym_ro d_664_mi 0xaaaaaaaaaaaaaaaa%Z ZRO_d_664_mi; sym_ro d_604_si 0xaaaaaaaaaaaaaaaa%Z ZRO_d_604_si; sstep8_1 CA OK
  ]).
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments __interceptor_memchr_items : simpl never.
Local Arguments __interceptor_strnlen_items : simpl never.
Local Arguments P3CodeAnd17More.UnwQSharedCode._ZN6__asan10AsanInitedEv_items : simpl never.
Local Arguments strnlen_items : simpl never.
Local Arguments memchr_thunk_items : simpl never.
Local Arguments C78Code.memchr_items : simpl never.
Local Arguments P3CodeAnd17More.TriPSharedCode._ZN6__asan18TryAsanInitFromRtlEv_items : simpl never.
Local Arguments P3CodeAnd17More.RipPSharedCode.__asan_region_is_poisoned_items : simpl never.
Local Arguments P3CodeAnd17More.M2sPSharedCode.m2s_items : simpl never.
Local Arguments P3CodeAnd17More.MizPSharedCode._ZN11__sanitizer11mem_is_zeroEPKcm_items : simpl never.
Local Notation rt_got m :=
  (rw_cells segs m d_348_mi [C8 (Z_to_bv 64 s__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64
    s__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 s___asan_shadow_memory_dynamic_address);
                              C8 (Z_to_bv 64 (d_0_inited + 0x10)); C8 (Z_to_bv 64 (d_0_inited + 0x18)); C8 (Z_to_bv 64 (d_0_inited + 0x8))]).
Local Notation rt_shbase m := (rw_cells segs m s___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)]).
Local Notation rt_inited m := (rw_cells segs m d_0_inited [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]).
Local Notation rt_layout m := (rw_cells segs m (d_0_inited + 0x8) [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac acc_hint ::= first [ acc_zrg | acc_hint_shadow2 ].
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.
Local Ltac solve_load ::= C8_1_general.F_adepot1.solve_load_of_F_adepot1.
Local Ltac solve_store ::= solve_store_guarded.
Ltac iprem :=
  lazymatch goal with
  | |- evtF _ _ _ _ => idtac
  | |- mem_inv _ _ => first [assumption | eassumption]
  | |- context [bv_unsigned (Z_to_bv 64 _)] => rewrite !unsigned_lit by zg5; iprem
  | |- stk _ _ _ _ => first [assumption | eassumption]
  | |- rw_cells _ _ _ _ => rewrite ?Z_to_bv_bv_unsigned; first [assumption | eassumption]
  | |- shadow_bytes _ _ _ _ => first [assumption | eassumption]
  | |- bytes_at _ _ _ _ => first [assumption | eassumption]
  | |- unpoisoned _ _ _ => first [assumption | eassumption]
  | |- memchr_ok _ _ _ _ => first [assumption | eassumption]
  | |- wr_at _ _ _ _ => first [assumption | eassumption]
  | |- app_blk _ _ => first [assumption | eassumption]
  | |- Forall _ _ => first [assumption | eassumption]
  | |- _ = Z_to_bv 64 _ => first [reflexivity | assumption | symmetry; assumption]
  | |- rng _ _ _ => first [ assumption | match goal with H : rng _ _ _ |- _ => eapply rng_sub'; [exact H | unfold KHIGH, sf_hide in *; lia] end ]
  | |- _ => unfold KHIGH, sf_hide in *; first [assumption | lia]
  end.
Ltac unland K :=
  change 18446744073709551615%Z with (Z.ones 64) in K; rewrite ?Z.land_ones in K by zg5;
  change (2 ^ 64)%Z with 18446744073709551616%Z in K.
Notation rt_real_memchr m := (rw_cells segs m d_64_mi [C8 (Z_to_bv 64 s_memchr)]).
Notation rt_real_strnlen m := (rw_cells segs m d_64_si [C8 (Z_to_bv 64 (za_strnlen + 0x0))]).
Section CANSEC1.
Context {rc : runConstT}.
Definition memchr_i_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (S cc n : Z) (buf : list byte) (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (memchr_res S cc n buf)) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 2208, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp) /\ bytes_at segs m' S buf.
Section MEMCHR.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) (buf : list byte) (RLO RHI : Z).
  Notation S := (bv_unsigned a0).
  Notation cc := (bv_unsigned a1 mod 256)%Z.
  Notation n := (bv_unsigned a2).
  Notation N := (hitlen cc n buf).
  Hypothesis MI : mem_inv segs m.
  Hypothesis ST : stk segs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2208)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis INI : rt_inited m.
  Hypothesis LAY : rt_layout m.
  Hypothesis RMC : rt_real_memchr m.
  Hypothesis BUF : bytes_at segs m S buf.
  Hypothesis OK : memchr_ok S cc n buf.
  Hypothesis SEPB : (S + Z.of_nat (length buf) <= lo \/ bv_unsigned sp <= S)%Z.
  Hypothesis SPOS : (0 < S)%Z.
  Hypothesis APP : app_blk S (S + N).
  Hypothesis UNP : unpoisoned m S (S + N).
  Hypothesis NSZ : (N <= 2^40)%Z.
  Hypothesis R1 : (RLO <= S /\ S + N <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO /\ RHI <= KEND)%Z.
  Hypothesis WR1 : wr_at segs m (shad RLO) (shad RHI - shad RLO).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RB : rng RNG S (Z.of_nat (length buf)).
  Hypothesis RSH1 : rng RNG (shad RLO) (shad RHI - shad RLO).
  Notation POST := (memchr_i_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc S cc n buf lo m).
  Notation RES := (memchr_res S cc n buf).
  Definition INV (mc : word -> option byte) : Prop :=
    rw_cells segs mc (bv_unsigned sp + -56) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk segs mc lo (bv_unsigned sp + -2128) /\ stk segs mc (bv_unsigned sp + -2128) (bv_unsigned sp + -56)
    /\ munch [(bv_unsigned sp + -2208, bv_unsigned sp)]%Z m mc /\ wmono segs m mc /\ mem_inv segs mc
    /\ rt_got mc /\ rt_shbase mc /\ rt_layout mc
    /\ unpoisoned mc S (S + N) /\ wr_at segs mc (shad RLO) (shad RHI - shad RLO) /\ bytes_at segs mc S buf.
  Definition BND : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2208 /\ KHIGH <= lo /\ bv_unsigned sp < 2^64 /\ 0 <= N /\ N <= 2^40 /\ 0 <= n < 2^64
     /\ 0 <= S /\ S + N + 8 <= KEND
     /\ 2147450880 <= shad RLO /\ shad RLO <= shad S /\ shad (S + N - 1) + 1 <= shad RHI /\ shad RHI <= KHIGH
     /\ 0 <= Z.shiftr S 3 < 2^44 /\ -1 <= Z.shiftr (S + N + -1) 3 < 2^44
     /\ shad RLO mod 8 = 0 /\ shad RHI mod 8 = 0
     /\ RLO <= S /\ S + N <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0)%Z.
  Local Abbreviation hitlen_range := (C78_general2.IsnPShared.hitlen_range a0 a1 a2 buf RLO RHI R1).
  Lemma BND_ok : BND.
  Proof using segs sp a0 a1 a2 m lo buf RLO RHI ST LO KLO SPOS APP NSZ R1. ltac2:(PinC.pin_clear [@segs; @sp; @a0; @a1;
    @a2; @m; @lo; @buf; @RLO; @RHI; @ST; @LO; @KLO;
  @SPOS; @APP; @NSZ; @R1; @za_mi; @za_si; @za_inited; @za_strnlen; @za_mth; @s__ZN6__asan18TryAsanInitFromRtlEv_mi;
  @d_64_mi; @s__ZN11__sanitizer15internal_memchrEPKvim_mi; @c_340_mi; @d_348_mi;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi;
  @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi;
  @s___asan_region_is_poisoned_mi; @d_512_mi; @s__ZN6__asan23IsInterceptorSuppressedEPKc_mi; @c_536_mi; @c_632_mi;
  @d_664_mi; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi; @d_460_si; @d_604_si; @d_0_inited; @s_memchr;
    @s__ZN6__asan28asan_flags_dont_use_directlyE;
  @s___asan_shadow_memory_dynamic_address; @s__ZN11__sanitizer21common_flags_dont_useE; @c_128_tri; @c_228_rip;
    @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA_mi; @ZOK_mi; @ZCA_si; @ZOK_si; @ZCA_inited;
  @ZOK_inited; @ZCA_strnlen; @ZOK_strnlen; @ZCA_mth; @ZOK_mth; @ZRO_d_664_mi; @ZRO_d_604_si; @ZCA_memchr;
  @ZOK_memchr; @ZCA_tri; @ZOK_tri; @ZCA_rip; @ZOK_rip; @OK; @MI; @SEPB; @GOT; @SHB; @INI; @LAY; @UNP; @WR1; @RMC;
  @BUF; @RNG; @RSTK; @RSL; @ISL]).
    unfold BND. destruct ST as (L0 & _). destruct APP as [LES AS]. unfold KLOW, KHIGH, KEND in *.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in SPR.
    pose proof (bv_unsigned_in_range 64 a2) as NR. unfold bv_modulus in NR. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in NR.
    pose proof hitlen_range as HR.
    rewrite !shad_div, !Z.shiftr_div_pow2 by zg5. unfold ASHOFF.
    Z.div_mod_to_equations. lia.
  Qed.
  Ltac acc_facts B ::= pose proof BND_ok as B; unfold BND, KHIGH, KEND in B.
  Definition BL : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2208 /\ 17594333495296 <= lo /\ bv_unsigned sp < 2^64 /\ 0 <= N <= n /\ N <= 2^40 /\ n < 2^64
     /\ 0 <= S /\ S + N + 8 <= 2^47
     /\ 0 <= Z.shiftr S 3 < 2^44 /\ -1 <= Z.shiftr (S + N + -1) 3 < 2^44
     /\ 2147450880 <= shad RLO /\ shad RLO <= shad S /\ shad (S + N - 1) + 1 <= shad RHI /\ shad RHI <= 17594333495296)%Z.
  Lemma BL_ok : BL. Proof using segs sp a0 a1 a2 m lo buf RLO RHI ST LO KLO SPOS APP NSZ R1. ltac2:(PinC.pin_clear
    [@segs; @sp; @a0; @a1; @a2; @m; @lo; @buf; @RLO; @RHI; @ST; @LO; @KLO; @SPOS; @APP; @NSZ; @R1; @za_mi; @za_si;
    @za_inited; @za_strnlen; @za_mth; @s__ZN6__asan18TryAsanInitFromRtlEv_mi; @d_64_mi;
    @s__ZN11__sanitizer15internal_memchrEPKvim_mi; @c_340_mi; @d_348_mi;
    @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi;
    @s___asan_region_is_poisoned_mi; @d_512_mi; @s__ZN6__asan23IsInterceptorSuppressedEPKc_mi; @c_536_mi; @c_632_mi;
    @d_664_mi; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi; @d_460_si; @d_604_si; @d_0_inited; @s_memchr;
      @s__ZN6__asan28asan_flags_dont_use_directlyE;
    @s___asan_shadow_memory_dynamic_address; @s__ZN11__sanitizer21common_flags_dont_useE; @c_128_tri; @c_228_rip;
      @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA_mi; @ZOK_mi; @ZCA_si; @ZOK_si; @ZCA_inited;
    @ZOK_inited; @ZCA_strnlen; @ZOK_strnlen; @ZCA_mth; @ZOK_mth; @ZNI; @ZRG_d_64_mi; @ZRG_d_64_si; @ZRG_d_348_mi;
      @ZRO_d_664_mi;
    @ZRG_d_664_mi; @ZRO_d_604_si; @ZRG_d_604_si; @ZRG_d_0_inited; @ZRG_s_memchr;
      @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s___asan_shadow_memory_dynamic_address;
    @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_memchr; @ZOK_memchr; @ZB_memchr; @ZCA_tri; @ZOK_tri; @ZCA_rip;
      @ZOK_rip; @ZB_rip; @OK; @MI;
    @SEPB; @GOT; @SHB; @INI; @LAY; @UNP; @WR1; @RMC; @BUF; @RNG; @RSTK; @RSL; @ISL]). pose proof BND_ok as B. unfold
    BND, KHIGH, KEND in B. pose proof hitlen_range. unfold BL. lia. Qed.
  Ltac hide_all :=
    change (?P) with (sf_hide P) in R1; change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO;
    change (?P) with (sf_hide P) in MI; change (?P) with (sf_hide P) in ST; change (?P) with (sf_hide P) in SEPB;
    change (?P) with (sf_hide P) in GOT; change (?P) with (sf_hide P) in SHB; change (?P) with (sf_hide P) in INI;
    change (?P) with (sf_hide P) in LAY; change (?P) with (sf_hide P) in UNP; change (?P) with (sf_hide P) in WR1;
    change (?P) with (sf_hide P) in RMC; change (?P) with (sf_hide P) in BUF; change (?P) with (sf_hide P) in OK.
  Ltac prep IV :=
    pose proof IV as IV0; inv_open IV;
    let B := fresh "BL" in pose proof BL_ok as B; unfold BL in B;
    assert (RSTK' : rng RNG (bv_unsigned sp + -2208) 2208) by (eapply rng_sub'; [exact RSTK| lia]);
    hide_all.
  Lemma inv_of : forall mc,
    rw_cells segs mc (bv_unsigned sp + -56) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk segs mc lo (bv_unsigned sp + -2128) -> stk segs mc (bv_unsigned sp + -2128) (bv_unsigned sp + -56) ->
    munch [(bv_unsigned sp + -2208, bv_unsigned sp)]%Z m mc -> wmono segs m mc -> mem_inv segs mc ->
    rt_got mc -> rt_shbase mc -> rt_layout mc -> INV mc.
  Proof using segs d_348_mi d_0_inited s__ZN6__asan28asan_flags_dont_use_directlyE
    s___asan_shadow_memory_dynamic_address s__ZN11__sanitizer21common_flags_dont_useE ra sp s0 s1 a0 a1 a2 s2 s3 s4 s5 m
    lo buf RLO RHI ST LO
    KLO BUF SEPB SPOS APP UNP NSZ R1 WR1. ltac2:(PinC.pin_clear [@segs; @d_348_mi; @d_0_inited;
      @s__ZN6__asan28asan_flags_dont_use_directlyE; @s___asan_shadow_memory_dynamic_address;
      @s__ZN11__sanitizer21common_flags_dont_useE; @ra; @sp;
  @s0; @s1; @a0; @a1; @a2; @s2; @s3; @s4; @s5; @m; @lo; @buf; @RLO; @RHI; @ST; @LO; @KLO; @BUF; @SEPB; @SPOS; @APP;
  @UNP; @NSZ; @R1; @WR1; @za_mi; @za_si; @za_inited; @za_strnlen; @za_mth; @s__ZN6__asan18TryAsanInitFromRtlEv_mi;
  @d_64_mi; @s__ZN11__sanitizer15internal_memchrEPKvim_mi; @c_340_mi;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi;
  @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi;
  @s___asan_region_is_poisoned_mi; @d_512_mi; @s__ZN6__asan23IsInterceptorSuppressedEPKc_mi; @c_536_mi; @c_632_mi;
  @d_664_mi; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi; @d_460_si; @d_604_si; @s_memchr; @c_128_tri; @c_228_rip;
  @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA_mi; @ZOK_mi; @ZCA_si; @ZOK_si; @ZCA_inited;
  @ZOK_inited; @ZCA_strnlen; @ZOK_strnlen; @ZCA_mth; @ZOK_mth; @ZRO_d_664_mi; @ZRO_d_604_si; @ZCA_memchr;
  @ZOK_memchr; @ZCA_tri; @ZOK_tri; @ZCA_rip; @ZOK_rip; @OK; @MI; @GOT; @SHB; @INI; @LAY; @RMC; @RNG; @RSTK; @RSL;
  @ISL]).
    intros mc FR1 ST1 STM1 MU1 WM1 MI1 G1 G2 G3. pose proof BND_ok as B. unfold BND, KHIGH, KEND in B.
    repeat (split; [assumption|]).
    assert (SS : (shad (S + N - 1) + 1 <= 17594333495296)%Z) by (rewrite shad_div; unfold ASHOFF; Z.div_mod_to_equations; lia).
    split. { eapply unpoisoned_munch; [exact UNP | exact MU1 |]. cbn [disjoint_from]. lia. }
    split. { eapply wr_at_transport; eassumption. }
    eapply bytes_at_transport; [exact BUF | exact MU1 |]. cbn [disjoint_from]. lia.
  Qed.
  Definition mregs (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x28 x29 x30 x31 : word) :=
    mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2128)) gp tp x5 x6 x7 sp x9 x10 x11 x12 x13 x14 x15 x16 x17
        a0 a1 x20 x21 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31.
  Lemma LX : forall mc x1 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31, INV mc ->
    evtF segs RNG POST (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2128)) gp tp x5 x6 x7 sp x9 (Z_to_bv 64 RES) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
                            F (Z_to_bv 64 (za_mi + 0xbc)) fc None mc (seg_rom segs)).
  Proof using segs za_mi za_inited s__ZN6__asan18TryAsanInitFromRtlEv_mi d_64_mi
    s__ZN11__sanitizer15internal_memchrEPKvim_mi c_340_mi d_348_mi
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi
    s___asan_region_is_poisoned_mi d_512_mi s__ZN6__asan23IsInterceptorSuppressedEPKc_mi c_536_mi c_632_mi d_664_mi
    s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi d_0_inited s__ZN6__asan28asan_flags_dont_use_directlyE
      s___asan_shadow_memory_dynamic_address s__ZN11__sanitizer21common_flags_dont_useE ZCA_mi ZOK_mi RNG ra sp gp tp s0
      s1
    a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo buf RLO RHI ST LO KLO SPOS APP NSZ R1 RSTK. ltac2:(PinC.pin_clear
    [@segs; @za_mi; @za_inited; @s__ZN6__asan18TryAsanInitFromRtlEv_mi; @d_64_mi;
    @s__ZN11__sanitizer15internal_memchrEPKvim_mi; @c_340_mi; @d_348_mi;
    @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi;
    @s___asan_region_is_poisoned_mi; @d_512_mi; @s__ZN6__asan23IsInterceptorSuppressedEPKc_mi; @c_536_mi; @c_632_mi;
    @d_664_mi; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi; @d_0_inited; @s__ZN6__asan28asan_flags_dont_use_directlyE;
      @s___asan_shadow_memory_dynamic_address; @s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_mi;
    @ZOK_mi; @RNG; @ra; @sp; @gp; @tp; @s0; @s1; @a0; @a1; @a2; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F;
    @fc; @m; @lo; @buf; @RLO; @RHI; @ST; @LO; @KLO; @SPOS; @APP; @NSZ; @R1; @RSTK; @za_si; @za_strnlen; @za_mth;
    @d_460_si; @d_604_si; @s_memchr; @c_128_tri; @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip;
    @d_776_rip; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA_si; @ZOK_si; @ZCA_inited;
    @ZOK_inited; @ZCA_strnlen; @ZOK_strnlen; @ZCA_mth; @ZOK_mth; @ZNI; @ZRG_d_64_mi; @ZRG_d_64_si; @ZRG_d_348_mi;
      @ZRO_d_664_mi;
    @ZRG_d_664_mi; @ZRO_d_604_si; @ZRG_d_604_si; @ZRG_d_0_inited; @ZRG_s_memchr;
      @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s___asan_shadow_memory_dynamic_address;
    @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_memchr; @ZOK_memchr; @ZB_memchr; @ZCA_tri; @ZOK_tri; @ZCA_rip;
      @ZOK_rip; @ZB_rip; @OK; @MI;
    @SEPB; @GOT; @SHB; @INI; @LAY; @UNP; @WR1; @RMC; @BUF; @RSL; @ISL]).
    intros until x31. intros IV. prep IV.
    do 10 zstep.
    pose proof (stk_merge _ _ _ _ _ ST1 STM1 ltac:(lia)) as SK.
    pose proof (stk_release _ _ _ _ _ SK FR1 ltac:(lia)) as SK2. cbn [cells_size csize Nat.add] in SK2.
    replace (bv_unsigned sp + -56 + Z.of_nat 56)%Z with (bv_unsigned sp) in SK2 by lia.
    apply evtF_done. unfold memchr_i_post.
    replace (bv_unsigned sp - 2208)%Z with (bv_unsigned sp + -2208)%Z by lia.
    do 15 eexists. split; [reflexivity|]. repeat match goal with |- _ /\ _ => split end; assumption.
  Qed.
  Lemma LL : forall mc (k : nat) (c : Z) x1 x5 x6 x7 x14 x15 x16 x17 x21 x28 x29 x30 x31,
    INV mc -> (1 <= N <= 64)%Z -> Z.to_nat (shad (S + N - 1) - c) = k -> (shad S <= c < shad (S + N - 1))%Z ->
    evtF segs RNG POST (MS (mregs x1 x5 x6 x7 (Z_to_bv 64 N) (Z_to_bv 64 RES) (Z_to_bv 64 c) (Z_to_bv 64 (2147450880 + Z.shiftr (S + N + -1) 3)) (Z_to_bv 64 0) x14 x15 x16 x17
                                   (Z_to_bv 64 (bv_unsigned sp + -2128)) x21 x28 x29 x30 x31)
                            F (Z_to_bv 64 (za_mi + 0x1cc)) fc None mc (seg_rom segs)).
  Proof using segs za_mi za_inited s__ZN6__asan18TryAsanInitFromRtlEv_mi d_64_mi
    s__ZN11__sanitizer15internal_memchrEPKvim_mi c_340_mi d_348_mi
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi
    s___asan_region_is_poisoned_mi d_512_mi s__ZN6__asan23IsInterceptorSuppressedEPKc_mi c_536_mi c_632_mi d_664_mi
    s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi d_0_inited s__ZN6__asan28asan_flags_dont_use_directlyE
      s___asan_shadow_memory_dynamic_address s__ZN11__sanitizer21common_flags_dont_useE ZCA_mi ZOK_mi RNG ra sp gp tp s0
      s1
    a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo buf RLO RHI ST LO KLO SPOS APP NSZ R1 RSTK RSH1.
    ltac2:(PinC.pin_clear [@segs; @za_mi; @za_inited; @s__ZN6__asan18TryAsanInitFromRtlEv_mi;
  @d_64_mi; @s__ZN11__sanitizer15internal_memchrEPKvim_mi; @c_340_mi; @d_348_mi;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi;
  @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi;
  @s___asan_region_is_poisoned_mi; @d_512_mi; @s__ZN6__asan23IsInterceptorSuppressedEPKc_mi; @c_536_mi; @c_632_mi;
  @d_664_mi; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi; @d_0_inited; @s__ZN6__asan28asan_flags_dont_use_directlyE;
    @s___asan_shadow_memory_dynamic_address; @s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_mi;
  @ZOK_mi; @RNG; @ra; @sp; @gp; @tp; @s0; @s1; @a0; @a1; @a2; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11;
  @F; @fc; @m; @lo; @buf; @RLO; @RHI; @ST; @LO; @KLO; @SPOS; @APP; @NSZ; @R1; @RSTK; @RSH1; @za_si; @za_strnlen;
  @za_mth; @d_460_si; @d_604_si; @s_memchr; @c_128_tri; @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip;
  @d_772_rip; @d_776_rip; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA_si; @ZOK_si;
  @ZCA_inited; @ZOK_inited; @ZCA_strnlen; @ZOK_strnlen; @ZCA_mth; @ZOK_mth; @ZRO_d_664_mi; @ZRO_d_604_si;
  @ZCA_memchr; @ZOK_memchr; @ZCA_tri; @ZOK_tri; @ZCA_rip; @ZOK_rip; @OK; @MI; @SEPB; @GOT; @SHB; @INI; @LAY; @UNP;
  @WR1; @RMC; @BUF; @RSL; @ISL]).
    intros until x31. intros IV N1 Hk Hc. unfold mregs. prep IV.
    revert c x14 Hk Hc. induction k as [|k IH]; intros c x14 Hk Hc; [exfalso; lia|].
    assert (SL : (shad (S + N - 1) = 2147450880 + Z.shiftr (S + N + -1) 3)%Z) by (unfold shad, ASHOFF; f_equal; f_equal; lia).
    pose proof (unpoisoned_full_rd segs mc S (S + N) c UNP1 ltac:(lia)
                  ltac:(rewrite !shad_div in Hc; unfold ASHOFF in *; Z.div_mod_to_equations; lia)) as RDc.
    zstep. cbv beta. zsimp. zstep. zstep. fold_lits. zstep. if_cases K1; zify_cond K1.
    - apply IH; lia.
    - zstep. zstep. if_cases K'; zify_cond K'. 2:{ exfalso. clear - K'. cbv in K'. lia. }
      eapply LX; eassumption.
  Qed.
  Lemma LE : forall mc x1 x5 x6 x7 x14 x15 x16 x17 x21 x28 x29 x30 x31, INV mc -> (1 <= N <= 64)%Z ->
    evtF segs RNG POST (MS (mregs x1 x5 x6 x7 (Z_to_bv 64 N) (Z_to_bv 64 RES) (Z_to_bv 64 (2147450880 + Z.shiftr S 3)) (Z_to_bv 64 (2147450880 + Z.shiftr (S + N + -1) 3))
                                   (Z_to_bv 64 (S + N + -1)) x14 x15 x16 x17 (Z_to_bv 64 (bv_unsigned sp + -2128)) x21 x28 x29 x30 x31)
                            F (Z_to_bv 64 (za_mi + 0x1b0)) fc None mc (seg_rom segs)).
  Proof using segs za_mi za_inited s__ZN6__asan18TryAsanInitFromRtlEv_mi d_64_mi
    s__ZN11__sanitizer15internal_memchrEPKvim_mi c_340_mi d_348_mi
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi
    s___asan_region_is_poisoned_mi d_512_mi s__ZN6__asan23IsInterceptorSuppressedEPKc_mi c_536_mi c_632_mi d_664_mi
    s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi d_0_inited s__ZN6__asan28asan_flags_dont_use_directlyE
      s___asan_shadow_memory_dynamic_address s__ZN11__sanitizer21common_flags_dont_useE ZCA_mi ZOK_mi RNG ra sp gp tp s0
      s1
    a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo buf RLO RHI ST LO KLO SPOS APP NSZ R1 RSTK RSH1.
    ltac2:(PinC.pin_clear [@segs; @za_mi; @za_inited; @s__ZN6__asan18TryAsanInitFromRtlEv_mi;
  @d_64_mi; @s__ZN11__sanitizer15internal_memchrEPKvim_mi; @c_340_mi; @d_348_mi;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi;
  @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi;
  @s___asan_region_is_poisoned_mi; @d_512_mi; @s__ZN6__asan23IsInterceptorSuppressedEPKc_mi; @c_536_mi; @c_632_mi;
  @d_664_mi; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi; @d_0_inited; @s__ZN6__asan28asan_flags_dont_use_directlyE;
    @s___asan_shadow_memory_dynamic_address; @s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_mi;
  @ZOK_mi; @RNG; @ra; @sp; @gp; @tp; @s0; @s1; @a0; @a1; @a2; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11;
  @F; @fc; @m; @lo; @buf; @RLO; @RHI; @ST; @LO; @KLO; @SPOS; @APP; @NSZ; @R1; @RSTK; @RSH1; @za_si; @za_strnlen;
  @za_mth; @d_460_si; @d_604_si; @s_memchr; @c_128_tri; @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip;
  @d_772_rip; @d_776_rip; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA_si; @ZOK_si;
  @ZCA_inited; @ZOK_inited; @ZCA_strnlen; @ZOK_strnlen; @ZCA_mth; @ZOK_mth; @ZRO_d_664_mi; @ZRO_d_604_si;
  @ZCA_memchr; @ZOK_memchr; @ZCA_tri; @ZOK_tri; @ZCA_rip; @ZOK_rip; @OK; @MI; @SEPB; @GOT; @SHB; @INI; @LAY; @UNP;
  @WR1; @RMC; @BUF; @RSL; @ISL]).
    intros until x31. intros IV N1. unfold mregs. prep IV.
    destruct (unpoisoned_check_rd segs mc S (S + N) (S + N + -1) 1 UNP1 ltac:(lia) ltac:(lia) ltac:(zg5)
      ltac:(Z.div_mod_to_equations; lia)) as (b2 & RD2 & CK2).
    unfold shad, ASHOFF in RD2. pose proof (sval_range b2) as SR2.
    zstep. rewrite sxb_sval. do 5 zstep.
    rewrite land7_mod. rewrite (aip_zero ((S + N + -1) mod 8) (sval b2)) by (Z.div_mod_to_equations; lia).
    zstep. if_cases K6; zify_cond K6.
    - zstep. zstep. if_cases K7; zify_cond K7. 2:{ exfalso. clear - K7. cbv in K7. lia. }
      eapply LX; eassumption.
    - eapply (LL mc); [exact IV0 | exact N1 | reflexivity |].
      unfold shad, ASHOFF in K6 |- *. rewrite !Z.shiftr_div_pow2 in K6 |- * by zg5. change (2^3)%Z with 8%Z in K6 |- *.
      Z.div_mod_to_equations; lia.
  Qed.
  Lemma LC : forall mc x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31, INV mc ->
    x9 = Z_to_bv 64 N -> x10 = Z_to_bv 64 RES ->
    evtF segs RNG POST (MS (mregs x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (bv_unsigned sp + -2128)) x21 x28 x29 x30 x31)
                            F (Z_to_bv 64 (za_mi + 0x74)) fc None mc (seg_rom segs)).
  Proof using segs za_mi za_inited s__ZN6__asan18TryAsanInitFromRtlEv_mi d_64_mi
    s__ZN11__sanitizer15internal_memchrEPKvim_mi c_340_mi d_348_mi
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi
    s___asan_region_is_poisoned_mi d_512_mi s__ZN6__asan23IsInterceptorSuppressedEPKc_mi c_536_mi c_632_mi d_664_mi
    s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi d_0_inited s__ZN6__asan28asan_flags_dont_use_directlyE
      s___asan_shadow_memory_dynamic_address s__ZN11__sanitizer21common_flags_dont_useE c_228_rip
    s__ZN11__sanitizer11mem_is_zeroEPKcm_rip d_772_rip d_776_rip s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip
    d_284_m2s_rip ZCA_mi ZOK_mi ZNI ZRG_d_348_mi ZRG_d_0_inited ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE
      ZRG_s___asan_shadow_memory_dynamic_address ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZCA_rip ZOK_rip
    ZB_rip RNG ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo buf RLO RHI ST LO KLO BUF SEPB SPOS
    APP UNP NSZ R1 WR1 RI RSTK RSH1. ltac2:(PinC.pin_clear [@segs; @za_mi; @za_inited;
    @s__ZN6__asan18TryAsanInitFromRtlEv_mi; @d_64_mi; @s__ZN11__sanitizer15internal_memchrEPKvim_mi; @c_340_mi;
    @d_348_mi; @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi;
    @s___asan_region_is_poisoned_mi; @d_512_mi; @s__ZN6__asan23IsInterceptorSuppressedEPKc_mi; @c_536_mi; @c_632_mi;
    @d_664_mi; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi; @d_0_inited; @s__ZN6__asan28asan_flags_dont_use_directlyE;
      @s___asan_shadow_memory_dynamic_address; @s__ZN11__sanitizer21common_flags_dont_useE; @c_228_rip;
    @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip;
    @d_284_m2s_rip; @ZCA_mi; @ZOK_mi; @ZNI; @ZRG_d_348_mi; @ZRG_d_0_inited;
      @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s___asan_shadow_memory_dynamic_address;
      @ZRG_s__ZN11__sanitizer21common_flags_dont_useE;
    @ZCA_rip; @ZOK_rip; @ZB_rip; @RNG; @ra; @sp; @gp; @tp; @s0; @s1; @a0; @a1; @a2; @s2; @s3; @s4; @s5; @s6; @s7; @s8;
    @s9; @s10; @s11; @F; @fc; @m; @lo; @buf; @RLO; @RHI; @ST; @LO; @KLO; @BUF; @SEPB; @SPOS; @APP; @UNP; @NSZ; @R1;
    @WR1; @RI; @RSTK; @RSH1; @za_si; @za_strnlen; @za_mth; @d_460_si; @d_604_si; @s_memchr; @c_128_tri; @ZCA_si;
      @ZOK_si;
    @ZCA_inited; @ZOK_inited; @ZCA_strnlen; @ZOK_strnlen; @ZCA_mth; @ZOK_mth; @ZRG_d_64_mi; @ZRG_d_64_si; @ZRO_d_664_mi;
    @ZRG_d_664_mi; @ZRO_d_604_si; @ZRG_d_604_si; @ZRG_s_memchr; @ZCA_memchr; @ZOK_memchr; @ZB_memchr; @ZCA_tri;
      @ZOK_tri;
    @OK; @MI; @GOT; @SHB; @INI; @LAY; @RMC; @RSL; @ISL]).
    intros until x31. intros IV -> ->. unfold mregs. prep IV.
    zstep. zstep. zstep. if_cases K2; zify_cond K2.
    -
      zstep. if_cases K3; zify_cond K3.
      2:{ zstep. eapply LX; eassumption. }
      assert (N1 : (64 < N)%Z) by (unland K2; clear - K2 K3 BL0; Z.div_mod_to_equations; lia).
      zstep. zstep. zstep. zstep.
      unfold sf_hide in LO.
      call_entry ZCA_rip; call_sp zc_rip;
        [ exact MI1 | exact ST1 | lia | unfold KHIGH; lia | exact GOT1 | exact SHB1 | exact LAY1
        | zsimp; exact APP | zsimp; exact UNP1
        | zsimp; pose proof BND_ok as B9; unfold BND in B9; lia
        | eapply rng_sub'; [exact RSTK | lia] | ].
      zstep. zstep. zstep. if_cases K4; zify_cond K4. 2:{ exfalso. clear -K4. cbv in K4. lia. }
      eapply LX. eapply inv_of; eassumption.
    -
      assert (N1 : (1 <= N <= 64)%Z) by (unland K2; clear - K2 BL0; Z.div_mod_to_equations; lia).
      do 11 zstep.
      change 18446744073709551608%Z with (2^64 - 2^3)%Z. rewrite !land_align_down by zg5. zsimp.
      unfold sf_hide in R1.
      destruct (shadow_probe8 segs mc RLO RHI S WR11 ltac:(apply ZNI; pose proof BND_ok as B9; unfold BND in B9; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R1; lia)) as [w1 P1].
      destruct (shadow_probe8 segs mc RLO RHI (S + N + -1) WR11 ltac:(apply ZNI; pose proof BND_ok as B9; unfold BND in B9; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R1; lia)) as [w2 P2].
      unfold ASHOFF in P1, P2.
      do 4 zstep. if_cases K5; zify_cond K5.
      + eapply LE; eassumption.
      + eapply LX; eassumption.
  Qed.
  Lemma memchr_i_body :
    evtF segs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (Z_to_bv 64 (za_mi + 0x0)) fc None m (seg_rom segs)).
  Proof using segs za_mi za_inited s__ZN6__asan18TryAsanInitFromRtlEv_mi d_64_mi
    s__ZN11__sanitizer15internal_memchrEPKvim_mi c_340_mi d_348_mi
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi
    s___asan_region_is_poisoned_mi d_512_mi s__ZN6__asan23IsInterceptorSuppressedEPKc_mi c_536_mi c_632_mi d_664_mi
    s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi d_0_inited s_memchr s__ZN6__asan28asan_flags_dont_use_directlyE
      s___asan_shadow_memory_dynamic_address s__ZN11__sanitizer21common_flags_dont_useE c_128_tri c_228_rip
    s__ZN11__sanitizer11mem_is_zeroEPKcm_rip d_772_rip d_776_rip s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip
    d_284_m2s_rip ZCA_mi ZOK_mi ZCA_inited ZOK_inited ZNI ZRG_d_64_mi ZRG_d_64_si ZRG_d_348_mi ZRG_d_0_inited
      ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE
    ZRG_s___asan_shadow_memory_dynamic_address ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZCA_memchr ZOK_memchr
      ZB_memchr ZCA_tri ZOK_tri ZCA_rip ZOK_rip ZB_rip RNG ra sp gp tp t0
    t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo buf RLO RHI MI ST LO KLO
    GOT SHB INI LAY RMC BUF OK SEPB SPOS APP UNP NSZ R1 WR1 RI RSTK RB RSH1. ltac2:(PinC.pin_clear [@segs; @za_mi;
    @za_inited; @s__ZN6__asan18TryAsanInitFromRtlEv_mi; @d_64_mi; @s__ZN11__sanitizer15internal_memchrEPKvim_mi;
    @c_340_mi; @d_348_mi; @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi;
    @s___asan_region_is_poisoned_mi; @d_512_mi; @s__ZN6__asan23IsInterceptorSuppressedEPKc_mi; @c_536_mi; @c_632_mi;
    @d_664_mi; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi; @d_0_inited; @s_memchr;
      @s__ZN6__asan28asan_flags_dont_use_directlyE; @s___asan_shadow_memory_dynamic_address;
      @s__ZN11__sanitizer21common_flags_dont_useE;
    @c_128_tri; @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA_mi; @ZOK_mi; @ZCA_inited; @ZOK_inited; @ZNI;
    @ZRG_d_64_mi; @ZRG_d_64_si; @ZRG_d_348_mi; @ZRG_d_0_inited; @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE;
      @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_memchr;
      @ZOK_memchr;
    @ZB_memchr; @ZCA_tri; @ZOK_tri; @ZCA_rip; @ZOK_rip; @ZB_rip; @RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2; @s0; @s1; @a0;
    @a1; @a2; @a3; @a4; @a5; @a6; @a7; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc;
    @m; @lo; @buf; @RLO; @RHI; @MI; @ST; @LO; @KLO; @GOT; @SHB; @INI; @LAY; @RMC; @BUF; @OK; @SEPB; @SPOS; @APP; @UNP;
    @NSZ; @R1; @WR1; @RI; @RSTK; @RB; @RSH1; @za_si; @za_strnlen; @za_mth; @d_460_si; @d_604_si; @ZCA_si; @ZOK_si;
    @ZCA_strnlen; @ZOK_strnlen; @ZCA_mth; @ZOK_mth; @ZRO_d_664_mi; @ZRG_d_664_mi; @ZRO_d_604_si; @ZRG_d_604_si;
    @ZRG_s_memchr; @RSL; @ISL]).
    pose proof (munch_refl [(bv_unsigned sp + -2208, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
    pose proof BL_ok as BL0. unfold BL in BL0.
    assert (RSTK' : rng RNG (bv_unsigned sp + -2208) 2208) by (eapply rng_sub'; [exact RSTK| lia]).
    pose proof MI as MIc. pose proof ST as ST0. pose proof GOT as GOTc. pose proof SHB as SHBc. pose proof INI as INIc.
    pose proof LAY as LAYc. pose proof RMC as RMCc.
    assert (BUFc : bytes_at segs m S buf) by exact BUF.
    hide_all.
    carve_frame 56%nat ST0.
    destruct (stk_split _ _ lo (bv_unsigned sp + -2128) _ ST0 ltac:(lia)) as [ST1 STM]. clear ST0.
    do 13 zstep.
    zstep. pose proof INIc as INI0. AFreeModelAnd4More.KitCells.rw_split INI0 1%nat INI1 INI2. clear INI2.
    call_entry ZCA_inited; eapply evtF_cut;
      [ eapply zc_inited; first [ exact INI1 | assumption ] | intros ms' PO; cbv beta in PO; subst ms' ].
    clear INI1.
    zstep. if_cases K0; zify_cond K0. { exfalso. clear -K0. cbv in K0. lia. } clear K0.
    zstep. call_entry ZCA_tri; call_sp zc_tri. all: iprem.
    do 6 zstep. zstep.
    unfold sf_hide in OK.
    call_entry ZCA_memchr; call zc_memchr. all: iprem.
    zstep. if_cases K1; zify_cond K1. { exfalso. clear -K1. cbv in K1. lia. } clear K1.
    pose proof hitlen_range as HR.
    destruct (find_byte cc (firstn (Z.to_nat n) buf)) as [j|] eqn:FB.
    -
      assert (ER : RES = (S + Z.of_nat j)%Z) by (unfold memchr_res; rewrite FB; reflexivity).
      assert (EN : N = (Z.of_nat j + 1)%Z) by (unfold hitlen; rewrite FB; reflexivity).
      rewrite ER. zstep. if_cases K2; zify_cond K2. 2:{ exfalso. clear -K2 BL0 HR EN SPOS. lia. } clear K2.
      do 5 zstep. rewrite zb_lxor_ones by lia. zstep. if_cases K3; zify_cond K3. 2:{ exfalso. clear -K3 BL0 HR EN. lia. } clear K3.
      eapply LC; [eapply inv_of; eassumption | f_equal; lia | rewrite ER; reflexivity].
    -
      assert (ER : RES = 0%Z) by (unfold memchr_res; rewrite FB; reflexivity).
      assert (EN : N = n) by (unfold hitlen; rewrite FB; reflexivity).
      rewrite ER. zstep. if_cases K2; zify_cond K2. { exfalso. clear -K2. cbv in K2. lia. } clear K2.
      zstep. rewrite zb_lxor_ones by lia. zstep. zstep. zstep. if_cases K3; zify_cond K3. { exfalso. clear -K3 BL0 HR EN. lia. } clear K3.
      eapply LC; [eapply inv_of; eassumption | rewrite EN; symmetry; apply Z_to_bv_bv_unsigned | rewrite ER; reflexivity].
  Qed.
End MEMCHR.
Lemma memchr_i_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (buf : list byte) (RLO RHI : Z),
  let S := bv_unsigned a0 in let cc := (bv_unsigned a1 mod 256)%Z in let n := bv_unsigned a2 in let N := hitlen cc n buf in
  mem_inv segs m -> stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2208)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_shbase m -> rt_inited m -> rt_layout m -> rt_real_memchr m ->
  bytes_at segs m S buf -> memchr_ok S cc n buf ->
  (S + Z.of_nat (length buf) <= lo \/ bv_unsigned sp <= S)%Z -> (0 < S)%Z ->
  app_blk S (S + N) -> unpoisoned m S (S + N) -> (N <= 2^40)%Z ->
  (RLO <= S /\ S + N <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO /\ RHI <= KEND)%Z ->
  wr_at segs m (shad RLO) (shad RHI - shad RLO) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG S (Z.of_nat (length buf)) -> rng RNG (shad RLO) (shad RHI - shad RLO) ->
  evtF segs RNG (memchr_i_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc S cc n buf lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za_mi + 0x0)) fc None m (seg_rom segs)).
Proof using segs za_mi za_si za_inited za_strnlen za_mth s__ZN6__asan18TryAsanInitFromRtlEv_mi d_64_mi
  s__ZN11__sanitizer15internal_memchrEPKvim_mi c_340_mi d_348_mi
  s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi
  s___asan_region_is_poisoned_mi d_512_mi s__ZN6__asan23IsInterceptorSuppressedEPKc_mi c_536_mi c_632_mi d_664_mi
  s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi d_460_si d_604_si d_0_inited s_memchr
    s__ZN6__asan28asan_flags_dont_use_directlyE s___asan_shadow_memory_dynamic_address
    s__ZN11__sanitizer21common_flags_dont_useE c_128_tri
  c_228_rip s__ZN11__sanitizer11mem_is_zeroEPKcm_rip d_772_rip d_776_rip s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip
  d_284_m2s_rip ZCA_mi ZOK_mi ZCA_si ZOK_si ZCA_inited ZOK_inited ZCA_strnlen ZOK_strnlen ZCA_mth ZOK_mth ZNI
  ZRG_d_64_mi ZRG_d_64_si ZRG_d_348_mi ZRO_d_664_mi ZRG_d_664_mi ZRO_d_604_si ZRG_d_604_si ZRG_d_0_inited ZRG_s_memchr
    ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE
  ZRG_s___asan_shadow_memory_dynamic_address ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZCA_memchr ZOK_memchr
    ZB_memchr ZCA_tri ZOK_tri ZCA_rip ZOK_rip ZB_rip. ltac2:(PinC.pin_clear
  [@segs; @za_mi; @za_si; @za_inited; @za_strnlen; @za_mth; @s__ZN6__asan18TryAsanInitFromRtlEv_mi; @d_64_mi;
  @s__ZN11__sanitizer15internal_memchrEPKvim_mi; @c_340_mi; @d_348_mi;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi;
  @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi;
  @s___asan_region_is_poisoned_mi; @d_512_mi; @s__ZN6__asan23IsInterceptorSuppressedEPKc_mi; @c_536_mi; @c_632_mi;
  @d_664_mi; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi; @d_460_si; @d_604_si; @d_0_inited; @s_memchr;
    @s__ZN6__asan28asan_flags_dont_use_directlyE;
  @s___asan_shadow_memory_dynamic_address; @s__ZN11__sanitizer21common_flags_dont_useE; @c_128_tri; @c_228_rip;
    @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA_mi; @ZOK_mi; @ZCA_si; @ZOK_si; @ZCA_inited;
  @ZOK_inited; @ZCA_strnlen; @ZOK_strnlen; @ZCA_mth; @ZOK_mth; @ZNI; @ZRG_d_64_mi; @ZRG_d_64_si; @ZRG_d_348_mi;
    @ZRO_d_664_mi;
  @ZRG_d_664_mi; @ZRO_d_604_si; @ZRG_d_604_si; @ZRG_d_0_inited; @ZRG_s_memchr;
    @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s___asan_shadow_memory_dynamic_address;
    @ZRG_s__ZN11__sanitizer21common_flags_dont_useE;
  @ZCA_memchr; @ZOK_memchr; @ZB_memchr; @ZCA_tri; @ZOK_tri; @ZCA_rip; @ZOK_rip; @ZB_rip; @m; @OK; @R1; @LO; @KLO; @MI;
  @ST; @SEPB; @GOT; @SHB; @INI; @LAY; @UNP; @WR1; @RMC; @BUF; @RNG; @sp; @RSTK; @RSL; @ISL]). zport_use. intros. eapply
  memchr_i_body; eassumption. Qed.
End CANSEC1.
Notation rt_isl m := (rw_cells segs m (s__ZN11__sanitizer21common_flags_dont_useE + 0xf8) [C8 (Z_to_bv 64
  72340172838076673)]).
Section CANSEC2.
Context {rc : runConstT}.
Definition strnlen_i_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (S n : Z) (buf : list byte) (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (strnlen_res n buf)) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 4384, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp) /\ bytes_at segs m' S buf.
Section STRNLEN.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) (buf : list byte) (RLO RHI : Z).
  Notation S := (bv_unsigned a0).
  Notation n := (bv_unsigned a1).
  Notation N := (hitlen 0 n buf).
  Notation L0 := (strnlen_res n buf).
  Hypothesis MI : mem_inv segs m.
  Hypothesis ST : stk segs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 4384)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis INI : rt_inited m.
  Hypothesis LAY : rt_layout m.
  Hypothesis RMC : rt_real_memchr m.
  Hypothesis RSL : rt_real_strnlen m.
  Hypothesis ISL : rt_isl m.
  Hypothesis BUF : bytes_at segs m S buf.
  Hypothesis OK : memchr_ok S 0 n buf.
  Hypothesis SEPB : (S + Z.of_nat (length buf) <= lo \/ bv_unsigned sp <= S)%Z.
  Hypothesis SPOS : (0 < S)%Z.
  Hypothesis APP : app_blk S (S + N).
  Hypothesis UNP : unpoisoned m S (S + N).
  Hypothesis NSZ : (N <= 2^40)%Z.
  Hypothesis R1 : (RLO <= S /\ S + N <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO /\ RHI <= KEND)%Z.
  Hypothesis WR1 : wr_at segs m (shad RLO) (shad RHI - shad RLO).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RB : rng RNG S (Z.of_nat (length buf)).
  Hypothesis RSH1 : rng RNG (shad RLO) (shad RHI - shad RLO).
  Notation POST := (strnlen_i_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc S n buf lo m).
  Notation SAVES := [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
  Definition SINV (mc : word -> option byte) : Prop :=
    rw_cells segs mc (bv_unsigned sp + -64) SAVES
    /\ stk segs mc lo (bv_unsigned sp + -2144) /\ stk segs mc (bv_unsigned sp + -2144) (bv_unsigned sp + -64)
    /\ munch [(bv_unsigned sp + -4384, bv_unsigned sp)]%Z m mc /\ wmono segs m mc /\ mem_inv segs mc
    /\ rt_got mc /\ rt_shbase mc /\ rt_layout mc
    /\ unpoisoned mc S (S + N) /\ wr_at segs mc (shad RLO) (shad RHI - shad RLO) /\ bytes_at segs mc S buf.
  Local Abbreviation hitlen_range2 := (C78_general2.IsnPShared_2.hitlen_range2 a0 a1 buf RLO RHI R1).
  Definition SBND : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 4384 /\ KHIGH <= lo /\ bv_unsigned sp < 2^64 /\ 0 <= N /\ N <= 2^40 /\ 0 <= n < 2^64
     /\ 0 <= S /\ S + N + 8 <= KEND
     /\ 2147450880 <= shad RLO /\ shad RLO <= shad S /\ shad (S + N - 1) + 1 <= shad RHI /\ shad RHI <= KHIGH
     /\ 0 <= Z.shiftr S 3 < 2^44 /\ -1 <= Z.shiftr (S + N + -1) 3 < 2^44
     /\ shad RLO mod 8 = 0 /\ shad RHI mod 8 = 0
     /\ RLO <= S /\ S + N <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0)%Z.
  Lemma SBND_ok : SBND.
  Proof using segs sp a0 a1 m lo buf RLO RHI ST LO KLO SPOS APP NSZ R1. ltac2:(PinC.pin_clear [@segs; @sp; @a0; @a1; @m;
    @lo; @buf; @RLO; @RHI; @ST; @LO; @KLO; @SPOS;
  @APP; @NSZ; @R1; @za_mi; @za_si; @za_inited; @za_strnlen; @za_mth; @s__ZN6__asan18TryAsanInitFromRtlEv_mi;
  @d_64_mi; @s__ZN11__sanitizer15internal_memchrEPKvim_mi; @c_340_mi; @d_348_mi;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi;
  @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi;
  @s___asan_region_is_poisoned_mi; @d_512_mi; @s__ZN6__asan23IsInterceptorSuppressedEPKc_mi; @c_536_mi; @c_632_mi;
  @d_664_mi; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi; @d_460_si; @d_604_si; @d_0_inited; @s_memchr;
    @s__ZN6__asan28asan_flags_dont_use_directlyE;
  @s___asan_shadow_memory_dynamic_address; @s__ZN11__sanitizer21common_flags_dont_useE; @c_128_tri; @c_228_rip;
    @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA_mi; @ZOK_mi; @ZCA_si; @ZOK_si; @ZCA_inited;
  @ZOK_inited; @ZCA_strnlen; @ZOK_strnlen; @ZCA_mth; @ZOK_mth; @ZRO_d_664_mi; @ZRO_d_604_si; @ZCA_memchr;
  @ZOK_memchr; @ZCA_tri; @ZOK_tri; @ZCA_rip; @ZOK_rip; @OK; @MI; @SEPB; @GOT; @SHB; @INI; @LAY; @UNP; @WR1; @RMC;
  @BUF; @RNG; @RSTK; @RSL; @ISL]).
    unfold SBND. destruct ST as (LOW & _). destruct APP as [LES AS]. unfold KLOW, KHIGH, KEND in *.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in SPR.
    pose proof (bv_unsigned_in_range 64 a1) as NR. unfold bv_modulus in NR. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in NR.
    pose proof hitlen_range2 as HR.
    rewrite !shad_div, !Z.shiftr_div_pow2 by zg5. unfold ASHOFF.
    Z.div_mod_to_equations. lia.
  Qed.
  Ltac acc_facts B ::= pose proof SBND_ok as B; unfold SBND, KHIGH, KEND in B.
  Definition SBL : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 4384 /\ 17594333495296 <= lo /\ bv_unsigned sp < 2^64 /\ 0 <= N <= n /\ N <= 2^40 /\ n < 2^64
     /\ 0 <= S /\ S + N + 8 <= 2^47
     /\ 0 <= Z.shiftr S 3 < 2^44 /\ -1 <= Z.shiftr (S + N + -1) 3 < 2^44
     /\ 2147450880 <= shad RLO /\ shad RLO <= shad S /\ shad (S + N - 1) + 1 <= shad RHI /\ shad RHI <= 17594333495296)%Z.
  Lemma SBL_ok : SBL. Proof using segs sp a0 a1 m lo buf RLO RHI ST LO KLO SPOS APP NSZ R1. ltac2:(PinC.pin_clear
    [@segs; @sp; @a0; @a1; @m; @lo; @buf; @RLO; @RHI; @ST; @LO; @KLO; @SPOS; @APP; @NSZ; @R1; @za_mi; @za_si;
    @za_inited; @za_strnlen; @za_mth; @s__ZN6__asan18TryAsanInitFromRtlEv_mi; @d_64_mi;
    @s__ZN11__sanitizer15internal_memchrEPKvim_mi; @c_340_mi; @d_348_mi;
    @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi;
    @s___asan_region_is_poisoned_mi; @d_512_mi; @s__ZN6__asan23IsInterceptorSuppressedEPKc_mi; @c_536_mi; @c_632_mi;
    @d_664_mi; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi; @d_460_si; @d_604_si; @d_0_inited; @s_memchr;
      @s__ZN6__asan28asan_flags_dont_use_directlyE;
    @s___asan_shadow_memory_dynamic_address; @s__ZN11__sanitizer21common_flags_dont_useE; @c_128_tri; @c_228_rip;
      @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA_mi; @ZOK_mi; @ZCA_si; @ZOK_si; @ZCA_inited;
    @ZOK_inited; @ZCA_strnlen; @ZOK_strnlen; @ZCA_mth; @ZOK_mth; @ZNI; @ZRG_d_64_mi; @ZRG_d_64_si; @ZRG_d_348_mi;
      @ZRO_d_664_mi;
    @ZRG_d_664_mi; @ZRO_d_604_si; @ZRG_d_604_si; @ZRG_d_0_inited; @ZRG_s_memchr;
      @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s___asan_shadow_memory_dynamic_address;
    @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_memchr; @ZOK_memchr; @ZB_memchr; @ZCA_tri; @ZOK_tri; @ZCA_rip;
      @ZOK_rip; @ZB_rip; @OK; @MI;
    @SEPB; @GOT; @SHB; @INI; @LAY; @UNP; @WR1; @RMC; @BUF; @RNG; @RSTK; @RSL; @ISL]). pose proof SBND_ok as B. unfold
    SBND, KHIGH, KEND in B. pose proof hitlen_range2. unfold SBL. lia. Qed.
  Ltac shide_all :=
    change (?P) with (sf_hide P) in R1; change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO;
    change (?P) with (sf_hide P) in MI; change (?P) with (sf_hide P) in ST; change (?P) with (sf_hide P) in SEPB;
    change (?P) with (sf_hide P) in GOT; change (?P) with (sf_hide P) in SHB; change (?P) with (sf_hide P) in INI;
    change (?P) with (sf_hide P) in LAY; change (?P) with (sf_hide P) in UNP; change (?P) with (sf_hide P) in WR1;
    change (?P) with (sf_hide P) in RMC; change (?P) with (sf_hide P) in RSL; change (?P) with (sf_hide P) in ISL;
    change (?P) with (sf_hide P) in BUF; change (?P) with (sf_hide P) in OK.
  Ltac sprep IV :=
    pose proof IV as IV0; sinv_open IV;
    let B := fresh "BL" in pose proof SBL_ok as B; unfold SBL in B;
    assert (RSTK' : rng RNG (bv_unsigned sp + -4384) 4384) by (eapply rng_sub'; [exact RSTK| lia]);
    shide_all.
  Lemma sinv_of : forall mc,
    rw_cells segs mc (bv_unsigned sp + -64) SAVES ->
    stk segs mc lo (bv_unsigned sp + -2144) -> stk segs mc (bv_unsigned sp + -2144) (bv_unsigned sp + -64) ->
    munch [(bv_unsigned sp + -4384, bv_unsigned sp)]%Z m mc -> wmono segs m mc -> mem_inv segs mc ->
    rt_got mc -> rt_shbase mc -> rt_layout mc -> SINV mc.
  Proof using segs d_348_mi d_0_inited s__ZN6__asan28asan_flags_dont_use_directlyE
    s___asan_shadow_memory_dynamic_address s__ZN11__sanitizer21common_flags_dont_useE ra sp s0 s1 a0 a1 s2 s3 s4 s5 s6 m
    lo buf RLO RHI ST LO
    KLO BUF SEPB SPOS APP UNP NSZ R1 WR1. ltac2:(PinC.pin_clear [@segs; @d_348_mi; @d_0_inited;
      @s__ZN6__asan28asan_flags_dont_use_directlyE; @s___asan_shadow_memory_dynamic_address;
      @s__ZN11__sanitizer21common_flags_dont_useE; @ra; @sp;
  @s0; @s1; @a0; @a1; @s2; @s3; @s4; @s5; @s6; @m; @lo; @buf; @RLO; @RHI; @ST; @LO; @KLO; @BUF; @SEPB; @SPOS; @APP;
  @UNP; @NSZ; @R1; @WR1; @za_mi; @za_si; @za_inited; @za_strnlen; @za_mth; @s__ZN6__asan18TryAsanInitFromRtlEv_mi;
  @d_64_mi; @s__ZN11__sanitizer15internal_memchrEPKvim_mi; @c_340_mi;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi;
  @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi;
  @s___asan_region_is_poisoned_mi; @d_512_mi; @s__ZN6__asan23IsInterceptorSuppressedEPKc_mi; @c_536_mi; @c_632_mi;
  @d_664_mi; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi; @d_460_si; @d_604_si; @s_memchr; @c_128_tri; @c_228_rip;
  @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA_mi; @ZOK_mi; @ZCA_si; @ZOK_si; @ZCA_inited;
  @ZOK_inited; @ZCA_strnlen; @ZOK_strnlen; @ZCA_mth; @ZOK_mth; @ZRO_d_664_mi; @ZRO_d_604_si; @ZCA_memchr;
  @ZOK_memchr; @ZCA_tri; @ZOK_tri; @ZCA_rip; @ZOK_rip; @OK; @MI; @GOT; @SHB; @INI; @LAY; @RMC; @RNG; @RSTK; @RSL;
  @ISL]).
    intros mc FR1 ST1 STM1 MU1 WM1 MI1 G1 G2 G3. pose proof SBND_ok as B. unfold SBND, KHIGH, KEND in B.
    repeat (split; [assumption|]).
    assert (SS : (shad (S + N - 1) + 1 <= 17594333495296)%Z) by (rewrite shad_div; unfold ASHOFF; Z.div_mod_to_equations; lia).
    split. { eapply unpoisoned_munch; [exact UNP | exact MU1 |]. cbn [disjoint_from]. lia. }
    split. { eapply wr_at_transport; eassumption. }
    eapply bytes_at_transport; [exact BUF | exact MU1 |]. cbn [disjoint_from]. lia.
  Qed.
  Definition sregs (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x22 x28 x29 x30 x31 : word) :=
    mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2144)) gp tp x5 x6 x7 sp x9 x10 x11 x12 x13 x14 x15 x16 x17
        a0 a1 (Z_to_bv 64 (bv_unsigned sp + -2136)) (Z_to_bv 64 s__ZN11__sanitizer21common_flags_dont_useE) x22 s7 s8 s9
          s10 s11 x28 x29 x30 x31.
  Lemma SX : forall mc x1 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x28 x29 x30 x31, SINV mc ->
    evtF segs RNG POST (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2144)) gp tp x5 x6 x7 sp x9 (Z_to_bv 64 L0) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 s7 s8 s9 s10 s11 x28 x29 x30 x31)
                            F (Z_to_bv 64 (za_si + 0xc4)) fc None mc (seg_rom segs)).
  Proof using segs za_si s__ZN6__asan18TryAsanInitFromRtlEv_mi d_64_mi c_340_mi d_348_mi
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi
    s___asan_region_is_poisoned_mi s__ZN6__asan23IsInterceptorSuppressedEPKc_mi c_536_mi c_632_mi
    s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi d_460_si d_604_si d_0_inited
      s__ZN6__asan28asan_flags_dont_use_directlyE s___asan_shadow_memory_dynamic_address
      s__ZN11__sanitizer21common_flags_dont_useE ZCA_si ZOK_si RNG
    ra sp gp tp s0 s1 a0 a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo buf RLO RHI ST LO KLO SPOS APP NSZ R1 RSTK.
    ltac2:(PinC.pin_clear [@segs; @za_si; @s__ZN6__asan18TryAsanInitFromRtlEv_mi; @d_64_mi;
  @c_340_mi; @d_348_mi; @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi;
  @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi;
  @s___asan_region_is_poisoned_mi; @s__ZN6__asan23IsInterceptorSuppressedEPKc_mi; @c_536_mi; @c_632_mi;
  @s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi; @d_460_si; @d_604_si; @d_0_inited;
    @s__ZN6__asan28asan_flags_dont_use_directlyE; @s___asan_shadow_memory_dynamic_address;
    @s__ZN11__sanitizer21common_flags_dont_useE;
  @ZCA_si; @ZOK_si; @RNG; @ra; @sp; @gp; @tp; @s0; @s1; @a0; @a1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10;
  @s11; @F; @fc; @m; @lo; @buf; @RLO; @RHI; @ST; @LO; @KLO; @SPOS; @APP; @NSZ; @R1; @RSTK; @za_mi; @za_inited;
  @za_strnlen; @za_mth; @s__ZN11__sanitizer15internal_memchrEPKvim_mi; @d_512_mi; @d_664_mi; @s_memchr; @c_128_tri;
  @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA_mi; @ZOK_mi; @ZCA_inited; @ZOK_inited;
  @ZCA_strnlen; @ZOK_strnlen; @ZCA_mth; @ZOK_mth; @ZRO_d_664_mi; @ZRO_d_604_si; @ZCA_memchr; @ZOK_memchr; @ZCA_tri;
  @ZOK_tri; @ZCA_rip; @ZOK_rip; @OK; @MI; @SEPB; @GOT; @SHB; @INI; @LAY; @UNP; @WR1; @RMC; @BUF; @RSL; @ISL]).
    intros until x31. intros IV. sprep IV.
    do 11 zstep.
    pose proof (stk_merge _ _ _ _ _ ST1 STM1 ltac:(lia)) as SK.
    pose proof (stk_release _ _ _ _ _ SK FR1 ltac:(lia)) as SK2. cbn [cells_size csize Nat.add] in SK2.
    replace (bv_unsigned sp + -64 + Z.of_nat 64)%Z with (bv_unsigned sp) in SK2 by lia.
    apply evtF_done. unfold strnlen_i_post.
    replace (bv_unsigned sp - 4384)%Z with (bv_unsigned sp + -4384)%Z by lia.
    do 15 eexists. split; [reflexivity|]. repeat match goal with |- _ /\ _ => split end; assumption.
  Qed.
  Lemma SL : forall mc (k : nat) (c : Z) x1 x5 x6 x7 x14 x15 x16 x17 x22 x28 x29 x30 x31,
    SINV mc -> (1 <= N <= 64)%Z -> Z.to_nat (shad (S + N - 1) - c) = k -> (shad S <= c < shad (S + N - 1))%Z ->
    evtF segs RNG POST (MS (sregs x1 x5 x6 x7 (Z_to_bv 64 N) (Z_to_bv 64 L0) (Z_to_bv 64 c) (Z_to_bv 64 (2147450880 + Z.shiftr (S + N + -1) 3)) (Z_to_bv 64 0) x14 x15 x16 x17
                                   x22 x28 x29 x30 x31)
                            F (Z_to_bv 64 (za_si + 0x198)) fc None mc (seg_rom segs)).
  Proof using segs za_si s__ZN6__asan18TryAsanInitFromRtlEv_mi d_64_mi c_340_mi d_348_mi
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi
    s___asan_region_is_poisoned_mi s__ZN6__asan23IsInterceptorSuppressedEPKc_mi c_536_mi c_632_mi
    s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi d_460_si d_604_si d_0_inited
      s__ZN6__asan28asan_flags_dont_use_directlyE s___asan_shadow_memory_dynamic_address
      s__ZN11__sanitizer21common_flags_dont_useE ZCA_si ZOK_si RNG
    ra sp gp tp s0 s1 a0 a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo buf RLO RHI ST LO KLO SPOS APP NSZ R1 RSTK RSH1.
    ltac2:(PinC.pin_clear [@segs; @za_si; @s__ZN6__asan18TryAsanInitFromRtlEv_mi; @d_64_mi;
  @c_340_mi; @d_348_mi; @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi;
  @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi;
  @s___asan_region_is_poisoned_mi; @s__ZN6__asan23IsInterceptorSuppressedEPKc_mi; @c_536_mi; @c_632_mi;
  @s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi; @d_460_si; @d_604_si; @d_0_inited;
    @s__ZN6__asan28asan_flags_dont_use_directlyE; @s___asan_shadow_memory_dynamic_address;
    @s__ZN11__sanitizer21common_flags_dont_useE;
  @ZCA_si; @ZOK_si; @RNG; @ra; @sp; @gp; @tp; @s0; @s1; @a0; @a1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10;
  @s11; @F; @fc; @m; @lo; @buf; @RLO; @RHI; @ST; @LO; @KLO; @SPOS; @APP; @NSZ; @R1; @RSTK; @RSH1; @za_mi;
  @za_inited; @za_strnlen; @za_mth; @s__ZN11__sanitizer15internal_memchrEPKvim_mi; @d_512_mi; @d_664_mi; @s_memchr;
  @c_128_tri; @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA_mi; @ZOK_mi; @ZCA_inited; @ZOK_inited;
  @ZCA_strnlen; @ZOK_strnlen; @ZCA_mth; @ZOK_mth; @ZRO_d_664_mi; @ZRO_d_604_si; @ZCA_memchr; @ZOK_memchr; @ZCA_tri;
  @ZOK_tri; @ZCA_rip; @ZOK_rip; @OK; @MI; @SEPB; @GOT; @SHB; @INI; @LAY; @UNP; @WR1; @RMC; @BUF; @RSL; @ISL]).
    intros until x31. intros IV N1 Hk Hc. unfold sregs. sprep IV.
    revert c x14 Hk Hc. induction k as [|k IH]; intros c x14 Hk Hc; [exfalso; lia|].
    assert (SLE : (shad (S + N - 1) = 2147450880 + Z.shiftr (S + N + -1) 3)%Z) by (unfold shad, ASHOFF; f_equal; f_equal; lia).
    pose proof (unpoisoned_full_rd segs mc S (S + N) c UNP1 ltac:(lia)
                  ltac:(rewrite !shad_div in Hc; unfold ASHOFF in *; Z.div_mod_to_equations; lia)) as RDc.
    zstep. cbv beta. zsimp. zstep. zstep. fold_lits. zstep. if_cases K1; zify_cond K1.
    - apply IH; lia.
    - zstep. zstep. if_cases K'; zify_cond K'. 2:{ exfalso. clear - K'. cbv in K'. lia. }
      eapply SX; eassumption.
  Qed.
  Lemma SE : forall mc x1 x5 x6 x7 x14 x15 x16 x17 x22 x28 x29 x30 x31, SINV mc -> (1 <= N <= 64)%Z ->
    evtF segs RNG POST (MS (sregs x1 x5 x6 x7 (Z_to_bv 64 N) (Z_to_bv 64 L0) (Z_to_bv 64 (2147450880 + Z.shiftr S 3)) (Z_to_bv 64 (2147450880 + Z.shiftr (S + N + -1) 3))
                                   (Z_to_bv 64 (S + N + -1)) x14 x15 x16 x17 x22 x28 x29 x30 x31)
                            F (Z_to_bv 64 (za_si + 0x17c)) fc None mc (seg_rom segs)).
  Proof using segs za_si s__ZN6__asan18TryAsanInitFromRtlEv_mi d_64_mi c_340_mi d_348_mi
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi
    s___asan_region_is_poisoned_mi s__ZN6__asan23IsInterceptorSuppressedEPKc_mi c_536_mi c_632_mi
    s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi d_460_si d_604_si d_0_inited
      s__ZN6__asan28asan_flags_dont_use_directlyE s___asan_shadow_memory_dynamic_address
      s__ZN11__sanitizer21common_flags_dont_useE ZCA_si ZOK_si RNG
    ra sp gp tp s0 s1 a0 a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo buf RLO RHI ST LO KLO SPOS APP NSZ R1 RSTK RSH1.
    ltac2:(PinC.pin_clear [@segs; @za_si; @s__ZN6__asan18TryAsanInitFromRtlEv_mi; @d_64_mi;
  @c_340_mi; @d_348_mi; @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi;
  @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi;
  @s___asan_region_is_poisoned_mi; @s__ZN6__asan23IsInterceptorSuppressedEPKc_mi; @c_536_mi; @c_632_mi;
  @s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi; @d_460_si; @d_604_si; @d_0_inited;
    @s__ZN6__asan28asan_flags_dont_use_directlyE; @s___asan_shadow_memory_dynamic_address;
    @s__ZN11__sanitizer21common_flags_dont_useE;
  @ZCA_si; @ZOK_si; @RNG; @ra; @sp; @gp; @tp; @s0; @s1; @a0; @a1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10;
  @s11; @F; @fc; @m; @lo; @buf; @RLO; @RHI; @ST; @LO; @KLO; @SPOS; @APP; @NSZ; @R1; @RSTK; @RSH1; @za_mi;
  @za_inited; @za_strnlen; @za_mth; @s__ZN11__sanitizer15internal_memchrEPKvim_mi; @d_512_mi; @d_664_mi; @s_memchr;
  @c_128_tri; @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA_mi; @ZOK_mi; @ZCA_inited; @ZOK_inited;
  @ZCA_strnlen; @ZOK_strnlen; @ZCA_mth; @ZOK_mth; @ZRO_d_664_mi; @ZRO_d_604_si; @ZCA_memchr; @ZOK_memchr; @ZCA_tri;
  @ZOK_tri; @ZCA_rip; @ZOK_rip; @OK; @MI; @SEPB; @GOT; @SHB; @INI; @LAY; @UNP; @WR1; @RMC; @BUF; @RSL; @ISL]).
    intros until x31. intros IV N1. unfold sregs. sprep IV.
    destruct (unpoisoned_check_rd segs mc S (S + N) (S + N + -1) 1 UNP1 ltac:(lia) ltac:(lia) ltac:(zg5)
      ltac:(Z.div_mod_to_equations; lia)) as (b2 & RD2 & CK2).
    unfold shad, ASHOFF in RD2. pose proof (sval_range b2) as SR2.
    zstep. rewrite sxb_sval. do 5 zstep.
    rewrite land7_mod. rewrite (aip_zero ((S + N + -1) mod 8) (sval b2)) by (Z.div_mod_to_equations; lia).
    zstep. if_cases K6; zify_cond K6.
    - zstep. zstep. if_cases K7; zify_cond K7. 2:{ exfalso. clear - K7. cbv in K7. lia. }
      eapply SX; eassumption.
    - eapply (SL mc); [exact IV0 | exact N1 | reflexivity |].
      unfold shad, ASHOFF in K6 |- *. rewrite !Z.shiftr_div_pow2 in K6 |- * by zg5. change (2^3)%Z with 8%Z in K6 |- *.
      Z.div_mod_to_equations; lia.
  Qed.
  Lemma SC : forall mc x1 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x22 x28 x29 x30 x31, SINV mc -> x9 = Z_to_bv 64 N ->
    evtF segs RNG POST (MS (sregs x1 x5 x6 x7 x9 (Z_to_bv 64 L0) x11 x12 x13 x14 x15 x16 x17 x22 x28 x29 x30 x31)
                            F (Z_to_bv 64 (za_si + 0x7c)) fc None mc (seg_rom segs)).
  Proof using segs za_si s__ZN6__asan18TryAsanInitFromRtlEv_mi d_64_mi c_340_mi d_348_mi
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi
    s___asan_region_is_poisoned_mi s__ZN6__asan23IsInterceptorSuppressedEPKc_mi c_536_mi c_632_mi
    s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi d_460_si d_604_si d_0_inited
      s__ZN6__asan28asan_flags_dont_use_directlyE s___asan_shadow_memory_dynamic_address
      s__ZN11__sanitizer21common_flags_dont_useE c_228_rip
    s__ZN11__sanitizer11mem_is_zeroEPKcm_rip d_772_rip d_776_rip s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip
    d_284_m2s_rip ZCA_si ZOK_si ZNI ZRG_d_348_mi ZRG_d_0_inited ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE
      ZRG_s___asan_shadow_memory_dynamic_address ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZCA_rip ZOK_rip
    ZB_rip RNG ra sp gp tp s0 s1 a0 a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo buf RLO RHI ST LO KLO BUF SEPB SPOS APP
    UNP NSZ R1 WR1 RI RSTK RSH1. ltac2:(PinC.pin_clear [@segs; @za_si; @s__ZN6__asan18TryAsanInitFromRtlEv_mi; @d_64_mi;
    @c_340_mi; @d_348_mi; @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi;
    @s___asan_region_is_poisoned_mi; @s__ZN6__asan23IsInterceptorSuppressedEPKc_mi; @c_536_mi; @c_632_mi;
    @s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi; @d_460_si; @d_604_si; @d_0_inited;
      @s__ZN6__asan28asan_flags_dont_use_directlyE; @s___asan_shadow_memory_dynamic_address;
      @s__ZN11__sanitizer21common_flags_dont_useE;
    @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA_si; @ZOK_si; @ZNI; @ZRG_d_348_mi;
    @ZRG_d_0_inited; @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s___asan_shadow_memory_dynamic_address;
      @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_rip; @ZOK_rip; @ZB_rip; @RNG; @ra; @sp; @gp; @tp;
    @s0; @s1; @a0; @a1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @buf; @RLO; @RHI; @ST;
    @LO; @KLO; @BUF; @SEPB; @SPOS; @APP; @UNP; @NSZ; @R1; @WR1; @RI; @RSTK; @RSH1; @za_mi; @za_inited; @za_strnlen;
    @za_mth; @s__ZN11__sanitizer15internal_memchrEPKvim_mi; @d_512_mi; @d_664_mi; @s_memchr; @c_128_tri; @ZCA_mi;
    @ZOK_mi; @ZCA_inited; @ZOK_inited; @ZCA_strnlen; @ZOK_strnlen; @ZCA_mth; @ZOK_mth; @ZRG_d_64_mi; @ZRG_d_64_si;
      @ZRO_d_664_mi;
    @ZRG_d_664_mi; @ZRO_d_604_si; @ZRG_d_604_si; @ZRG_s_memchr; @ZCA_memchr; @ZOK_memchr; @ZB_memchr; @ZCA_tri;
      @ZOK_tri;
    @OK; @MI; @GOT; @SHB; @INI; @LAY; @RMC; @RSL; @ISL]).
    intros until x31. intros IV ->. unfold sregs. sprep IV.
    zstep. zstep. zstep. if_cases K2; zify_cond K2.
    -
      zstep. if_cases K3; zify_cond K3.
      2:{ zstep. eapply SX; eassumption. }
      assert (N1 : (64 < N)%Z) by (unland K2; clear - K2 K3 BL0; Z.div_mod_to_equations; lia).
      zstep. zstep. zstep. zstep.
      unfold sf_hide in LO.
      call_entry ZCA_rip; call_sp zc_rip;
        [ exact MI1 | exact ST1 | lia | unfold KHIGH; lia | exact GOT1 | exact SHB1 | exact LAY1
        | zsimp; exact APP | zsimp; exact UNP1
        | zsimp; pose proof SBND_ok as B9; unfold SBND in B9; lia
        | eapply rng_sub'; [exact RSTK | lia] | ].
      zstep. zstep. zstep. if_cases K4; zify_cond K4. 2:{ exfalso. clear -K4. cbv in K4. lia. }
      eapply SX. eapply sinv_of; eassumption.
    -
      assert (N1 : (1 <= N <= 64)%Z) by (unland K2; clear - K2 BL0; Z.div_mod_to_equations; lia).
      do 11 zstep.
      change 18446744073709551608%Z with (2^64 - 2^3)%Z. rewrite !land_align_down by zg5. zsimp.
      unfold sf_hide in R1.
      destruct (shadow_probe8 segs mc RLO RHI S WR11 ltac:(apply ZNI; pose proof SBND_ok as B9; unfold SBND in B9; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R1; lia)) as [w1 P1].
      destruct (shadow_probe8 segs mc RLO RHI (S + N + -1) WR11 ltac:(apply ZNI; pose proof SBND_ok as B9; unfold SBND in B9; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R1; lia)) as [w2 P2].
      unfold ASHOFF in P1, P2.
      do 4 zstep. if_cases K5; zify_cond K5.
      + eapply SE; eassumption.
      + eapply SX; eassumption.
  Qed.
  Local Abbreviation L0_range := (C78_general2.IsnPShared_3.L0_range a0 a1 buf RLO RHI SPOS R1).
  Lemma SJ : forall mc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31, SINV mc -> (L0 + 1 < 2^64)%Z -> x10 = Z_to_bv 64 L0 ->
    evtF segs RNG POST (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2144)) gp tp x5 x6 x7 sp (Z_to_bv 64 1) x10 x11 x12 x13 x14 x15 x16 x17
                                 a0 a1 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
                            F (Z_to_bv 64 (za_si + 0x50)) fc None mc (seg_rom segs)).
  Proof using segs za_si s__ZN6__asan18TryAsanInitFromRtlEv_mi d_64_mi c_340_mi d_348_mi
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi
    s___asan_region_is_poisoned_mi s__ZN6__asan23IsInterceptorSuppressedEPKc_mi c_536_mi c_632_mi
    s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi d_460_si d_604_si d_0_inited
      s__ZN6__asan28asan_flags_dont_use_directlyE s___asan_shadow_memory_dynamic_address
      s__ZN11__sanitizer21common_flags_dont_useE c_228_rip
    s__ZN11__sanitizer11mem_is_zeroEPKcm_rip d_772_rip d_776_rip s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip
    d_284_m2s_rip ZCA_si ZOK_si ZNI ZRG_d_348_mi ZRG_d_0_inited ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE
      ZRG_s___asan_shadow_memory_dynamic_address ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZCA_rip ZOK_rip
    ZB_rip RNG ra sp gp tp s0 s1 a0 a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo buf RLO RHI ST LO KLO ISL BUF SEPB SPOS
    APP UNP NSZ R1 WR1 RI RSTK RSH1. ltac2:(PinC.pin_clear [@segs; @za_si; @s__ZN6__asan18TryAsanInitFromRtlEv_mi;
    @d_64_mi; @c_340_mi; @d_348_mi; @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi;
    @s___asan_region_is_poisoned_mi; @s__ZN6__asan23IsInterceptorSuppressedEPKc_mi; @c_536_mi; @c_632_mi;
    @s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi; @d_460_si; @d_604_si; @d_0_inited;
      @s__ZN6__asan28asan_flags_dont_use_directlyE; @s___asan_shadow_memory_dynamic_address;
      @s__ZN11__sanitizer21common_flags_dont_useE;
    @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA_si; @ZOK_si; @ZNI; @ZRG_d_348_mi;
    @ZRG_d_0_inited; @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s___asan_shadow_memory_dynamic_address;
      @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_rip; @ZOK_rip; @ZB_rip; @RNG; @ra; @sp; @gp; @tp;
    @s0; @s1; @a0; @a1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @buf; @RLO; @RHI; @ST;
    @LO; @KLO; @ISL; @BUF; @SEPB; @SPOS; @APP; @UNP; @NSZ; @R1; @WR1; @RI; @RSTK; @RSH1; @za_mi; @za_inited;
    @za_strnlen; @za_mth; @s__ZN11__sanitizer15internal_memchrEPKvim_mi; @d_512_mi; @d_664_mi; @s_memchr; @c_128_tri;
    @ZCA_mi; @ZOK_mi; @ZCA_inited; @ZOK_inited; @ZCA_strnlen; @ZOK_strnlen; @ZCA_mth; @ZOK_mth; @ZRG_d_64_mi;
      @ZRG_d_64_si;
    @ZRO_d_664_mi; @ZRG_d_664_mi; @ZRO_d_604_si; @ZRG_d_604_si; @ZRG_s_memchr; @ZCA_memchr; @ZOK_memchr; @ZB_memchr;
    @ZCA_tri; @ZOK_tri; @OK; @MI; @GOT; @SHB; @INI; @LAY; @RMC; @RSL]).
    intros until x31. intros IV L1 ->. pose proof L0_range as [LR HS]. sprep IV.
    assert (ISL1 : rw_cells segs mc (s__ZN11__sanitizer21common_flags_dont_useE + 0xf8) [CB 3 (repeat (Z_to_bv 8 1) 3);
      C1 (Z_to_bv 8 1); CB 4 (repeat (Z_to_bv 8 1) 4)]).
    { unfold sf_hide in ISL. pose proof ISL as ISL'.
      eapply rw_cells_transport in ISL'; [| exact MU1 | exact WM1 | cbn [disjoint_from cells_size csize Nat.add]; lia].
      recell_general ISL' 0%nat 1%nat [CB 3 (repeat (Z_to_bv 8 1) 3); C1 (Z_to_bv 8 1); CB 4 (repeat (Z_to_bv 8 1) 4)].
        exact ISL'. }
    zstep. if_cases K0; zify_cond K0. { exfalso. clear -K0. cbv in K0. lia. } clear K0.
    zstep. zstep. zstep. cbv beta. rewrite unsigned_lit8 by zg5. zstep. if_cases K1; zify_cond K1. { exfalso. clear
      -K1. cbv in K1. lia. } clear K1.
    zstep. zstep. if_cases K2; zify_cond K2.
    -
      zstep. zstep. rewrite zb_lxor_ones by lia. zstep. zstep. zstep. if_cases K3; zify_cond K3. 2:{ exfalso. clear -K3 BL0 LR HS K2. lia. }
      assert (EN : N = n) by (clear -HS K2 LR; lia).
      eapply SC; [exact IV0 |]. rewrite EN. symmetry. apply Z_to_bv_bv_unsigned.
    -
      zstep. rewrite zb_lxor_ones by lia. zstep. zstep. zstep. if_cases K3; zify_cond K3. { exfalso. clear -K3 BL0 LR HS K2. lia. }
      eapply SC; [exact IV0 |]. f_equal. lia.
  Qed.
  Lemma strnlen_i_body :
    evtF segs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (Z_to_bv 64 (za_si + 0x0)) fc None m (seg_rom segs)).
  Proof using segs za_mi za_si za_inited za_strnlen za_mth s__ZN6__asan18TryAsanInitFromRtlEv_mi d_64_mi
    s__ZN11__sanitizer15internal_memchrEPKvim_mi c_340_mi d_348_mi
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi
    s___asan_region_is_poisoned_mi d_512_mi s__ZN6__asan23IsInterceptorSuppressedEPKc_mi c_536_mi c_632_mi d_664_mi
    s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi d_460_si d_604_si d_0_inited s_memchr
      s__ZN6__asan28asan_flags_dont_use_directlyE s___asan_shadow_memory_dynamic_address
      s__ZN11__sanitizer21common_flags_dont_useE c_128_tri
    c_228_rip s__ZN11__sanitizer11mem_is_zeroEPKcm_rip d_772_rip d_776_rip s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip
    d_284_m2s_rip ZCA_mi ZOK_mi ZCA_si ZOK_si ZCA_inited ZOK_inited ZCA_strnlen ZOK_strnlen ZCA_mth ZOK_mth ZNI
    ZRG_d_64_mi ZRG_d_64_si ZRG_d_348_mi ZRO_d_664_mi ZRG_d_664_mi ZRO_d_604_si ZRG_d_604_si ZRG_d_0_inited ZRG_s_memchr
      ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE
    ZRG_s___asan_shadow_memory_dynamic_address ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZCA_memchr ZOK_memchr
      ZB_memchr ZCA_tri ZOK_tri ZCA_rip ZOK_rip ZB_rip RNG ra sp gp tp t0
    t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo buf RLO RHI MI ST LO KLO
    GOT SHB INI LAY RMC RSL ISL BUF OK SEPB SPOS APP UNP NSZ R1 WR1 RI RSTK RB RSH1. ltac2:(PinC.pin_clear [@segs;
    @za_mi; @za_si; @za_inited; @za_strnlen; @za_mth; @s__ZN6__asan18TryAsanInitFromRtlEv_mi; @d_64_mi;
    @s__ZN11__sanitizer15internal_memchrEPKvim_mi; @c_340_mi; @d_348_mi;
    @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi;
    @s___asan_region_is_poisoned_mi; @d_512_mi; @s__ZN6__asan23IsInterceptorSuppressedEPKc_mi; @c_536_mi; @c_632_mi;
    @d_664_mi; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi; @d_460_si; @d_604_si; @d_0_inited; @s_memchr;
      @s__ZN6__asan28asan_flags_dont_use_directlyE;
    @s___asan_shadow_memory_dynamic_address; @s__ZN11__sanitizer21common_flags_dont_useE; @c_128_tri; @c_228_rip;
      @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA_mi; @ZOK_mi; @ZCA_si; @ZOK_si; @ZCA_inited;
    @ZOK_inited; @ZCA_strnlen; @ZOK_strnlen; @ZCA_mth; @ZOK_mth; @ZNI; @ZRG_d_64_mi; @ZRG_d_64_si; @ZRG_d_348_mi;
      @ZRO_d_664_mi;
    @ZRG_d_664_mi; @ZRO_d_604_si; @ZRG_d_604_si; @ZRG_d_0_inited; @ZRG_s_memchr;
      @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s___asan_shadow_memory_dynamic_address;
    @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_memchr; @ZOK_memchr; @ZB_memchr; @ZCA_tri; @ZOK_tri; @ZCA_rip;
      @ZOK_rip; @ZB_rip; @RNG; @ra;
    @sp; @gp; @tp; @t0; @t1; @t2; @s0; @s1; @a0; @a1; @a2; @a3; @a4; @a5; @a6; @a7; @s2; @s3; @s4; @s5; @s6; @s7; @s8;
    @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc; @m; @lo; @buf; @RLO; @RHI; @MI; @ST; @LO; @KLO; @GOT; @SHB; @INI;
    @LAY; @RMC; @RSL; @ISL; @BUF; @OK; @SEPB; @SPOS; @APP; @UNP; @NSZ; @R1; @WR1; @RI; @RSTK; @RB; @RSH1]).
    pose proof (munch_refl [(bv_unsigned sp + -4384, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
    pose proof SBL_ok as BL0. unfold SBL in BL0. pose proof L0_range as [LR HS].
    pose proof (bytes_at_bound _ _ _ _ BUF) as BB.
    assert (RSTK' : rng RNG (bv_unsigned sp + -4384) 4384) by (eapply rng_sub'; [exact RSTK| lia]).
    pose proof MI as MIc. pose proof ST as ST0. pose proof GOT as GOTc. pose proof SHB as SHBc. pose proof INI as INIc.
    pose proof LAY as LAYc. pose proof RMC as RMCc. pose proof RSL as RSLc.
    pose proof APP as APPc. pose proof WR1 as WR1c. pose proof R1 as R1c.
    assert (BUFc : bytes_at segs m S buf) by exact BUF. assert (OKc : memchr_ok S 0 n buf) by exact OK.
    shide_all.
    carve_frame 64%nat ST0.
    destruct (stk_split _ _ lo (bv_unsigned sp + -2144) _ ST0 ltac:(lia)) as [ST1 STM]. clear ST0.
    do 13 zstep. zstep.
    call_entry ZCA_tri; call_sp zc_tri. all: iprem.
    do 5 zstep. zstep.
    match goal with H : stk segs _ lo (bv_unsigned sp + -2144) |- _ => carve_frame 32%nat H end.
    do 8 zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) => lazymatch goal with MU1 : munch _ m m1 |- _ =>
      assert (UNP1 : unpoisoned m1 S (S + N)) by (unfold sf_hide in UNP; eapply unpoisoned_munch; [exact UNP | exact MU1 |]; cbn [disjoint_from]; clear -BL0; lia)
    end end.
    call_entry ZCA_mi; call_sp memchr_i_spec. all: iprem.
    rewrite ?unsigned_lit in * by zg5. change ((0 mod 256)%Z) with 0%Z in *.
    try rename POST into RTI9.
    assert (TAIL : forall mc x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 jk,
      rw_cells segs mc (bv_unsigned sp + -2176) [CB 8 jk; C8 (Z_to_bv 64 1); C8 sp; C8 (Z_to_bv 64 (za_si + 0x50))] ->
      rw_cells segs mc (bv_unsigned sp + -64) SAVES ->
      stk segs mc lo (bv_unsigned sp + -2176) -> stk segs mc (bv_unsigned sp + -2144) (bv_unsigned sp + -64) ->
      munch [(bv_unsigned sp + -4384, bv_unsigned sp)]%Z m mc -> wmono segs m mc -> mem_inv segs mc ->
      rt_got mc -> rt_shbase mc -> rt_layout mc ->
      evtF segs RNG POST (MS (mkR (Z_to_bv 64 (za_strnlen + 0x24)) (Z_to_bv 64 (bv_unsigned sp + -2176)) gp tp x5 x6 x7 a1 a0
                                   (Z_to_bv 64 (memchr_res S 0 n buf)) x11 x12 x13 x14 x15 x16 x17
                                   a0 a1 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
                              F (Z_to_bv 64 (za_strnlen + 0x24)) fc None mc (seg_rom segs))).
    { intros until jk. intros FRS FR9 ST2 STM9 MU9 WM9 MI9 G1 G2 G3.
      assert (IV : SINV mc).
      { pose proof (stk_release _ _ _ _ _ ST2 FRS ltac:(lia)) as ST3. cbn [cells_size csize Nat.add] in ST3.
        replace (bv_unsigned sp + -2176 + Z.of_nat 32)%Z with (bv_unsigned sp + -2144)%Z in ST3 by lia.
        eapply sinv_of; eassumption. }
      destruct (find_byte 0 (firstn (Z.to_nat n) buf)) as [j|] eqn:FB.
      - assert (ER : memchr_res S 0 n buf = (S + Z.of_nat j)%Z) by (unfold memchr_res; rewrite FB; reflexivity).
        assert (EL : L0 = Z.of_nat j) by (unfold strnlen_res; rewrite FB; reflexivity).
        pose proof (find_byte_Some _ _ _ FB) as [FJ _]. rewrite firstn_length in FJ.
        rewrite ER. zstep. if_cases K1; zify_cond K1. { exfalso. unland K1. clear -K1 BL0 LR HS EL SPOS FJ. Z.div_mod_to_equations; lia. } clear K1.
        do 6 zstep. zstep.
        ret_norm; eapply SJ; [exact IV | lia | f_equal; lia].
      - assert (ER : memchr_res S 0 n buf = 0%Z) by (unfold memchr_res; rewrite FB; reflexivity).
        assert (EL : L0 = n) by (unfold strnlen_res; rewrite FB; reflexivity).
        unfold sf_hide in OK. pose proof OK as OK'. unfold memchr_ok in OK'. rewrite FB in OK'.
        rewrite ER. zstep. if_cases K1; zify_cond K1. 2:{ exfalso. clear -K1. cbv in K1. lia. } clear K1.
        do 5 zstep. zstep.
        ret_norm; eapply SJ; [exact IV | lia | rewrite EL; symmetry; apply Z_to_bv_bv_unsigned]. }
    try ret_norm; eapply TAIL; eassumption.
  Qed.
End STRNLEN.
Lemma strnlen_i_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (buf : list byte) (RLO RHI : Z),
  let S := bv_unsigned a0 in let n := bv_unsigned a1 in let N := hitlen 0 n buf in
  mem_inv segs m -> stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 4384)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_shbase m -> rt_inited m -> rt_layout m -> rt_real_memchr m -> rt_real_strnlen m -> rt_isl m ->
  bytes_at segs m S buf -> memchr_ok S 0 n buf ->
  (S + Z.of_nat (length buf) <= lo \/ bv_unsigned sp <= S)%Z -> (0 < S)%Z ->
  app_blk S (S + N) -> unpoisoned m S (S + N) -> (N <= 2^40)%Z ->
  (RLO <= S /\ S + N <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO /\ RHI <= KEND)%Z ->
  wr_at segs m (shad RLO) (shad RHI - shad RLO) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG S (Z.of_nat (length buf)) -> rng RNG (shad RLO) (shad RHI - shad RLO) ->
  evtF segs RNG (strnlen_i_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc S n buf lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za_si + 0x0)) fc None m (seg_rom segs)).
Proof using segs za_mi za_si za_inited za_strnlen za_mth s__ZN6__asan18TryAsanInitFromRtlEv_mi d_64_mi
  s__ZN11__sanitizer15internal_memchrEPKvim_mi c_340_mi d_348_mi
  s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi
  s___asan_region_is_poisoned_mi d_512_mi s__ZN6__asan23IsInterceptorSuppressedEPKc_mi c_536_mi c_632_mi d_664_mi
  s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi d_460_si d_604_si d_0_inited s_memchr
    s__ZN6__asan28asan_flags_dont_use_directlyE s___asan_shadow_memory_dynamic_address
    s__ZN11__sanitizer21common_flags_dont_useE c_128_tri
  c_228_rip s__ZN11__sanitizer11mem_is_zeroEPKcm_rip d_772_rip d_776_rip s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip
  d_284_m2s_rip ZCA_mi ZOK_mi ZCA_si ZOK_si ZCA_inited ZOK_inited ZCA_strnlen ZOK_strnlen ZCA_mth ZOK_mth ZNI
  ZRG_d_64_mi ZRG_d_64_si ZRG_d_348_mi ZRO_d_664_mi ZRG_d_664_mi ZRO_d_604_si ZRG_d_604_si ZRG_d_0_inited ZRG_s_memchr
    ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE
  ZRG_s___asan_shadow_memory_dynamic_address ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZCA_memchr ZOK_memchr
    ZB_memchr ZCA_tri ZOK_tri ZCA_rip ZOK_rip ZB_rip. ltac2:(PinC.pin_clear
  [@segs; @za_mi; @za_si; @za_inited; @za_strnlen; @za_mth; @s__ZN6__asan18TryAsanInitFromRtlEv_mi; @d_64_mi;
  @s__ZN11__sanitizer15internal_memchrEPKvim_mi; @c_340_mi; @d_348_mi;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi;
  @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi;
  @s___asan_region_is_poisoned_mi; @d_512_mi; @s__ZN6__asan23IsInterceptorSuppressedEPKc_mi; @c_536_mi; @c_632_mi;
  @d_664_mi; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi; @d_460_si; @d_604_si; @d_0_inited; @s_memchr;
    @s__ZN6__asan28asan_flags_dont_use_directlyE;
  @s___asan_shadow_memory_dynamic_address; @s__ZN11__sanitizer21common_flags_dont_useE; @c_128_tri; @c_228_rip;
    @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA_mi; @ZOK_mi; @ZCA_si; @ZOK_si; @ZCA_inited;
  @ZOK_inited; @ZCA_strnlen; @ZOK_strnlen; @ZCA_mth; @ZOK_mth; @ZNI; @ZRG_d_64_mi; @ZRG_d_64_si; @ZRG_d_348_mi;
    @ZRO_d_664_mi;
  @ZRG_d_664_mi; @ZRO_d_604_si; @ZRG_d_604_si; @ZRG_d_0_inited; @ZRG_s_memchr;
    @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s___asan_shadow_memory_dynamic_address;
    @ZRG_s__ZN11__sanitizer21common_flags_dont_useE;
  @ZCA_memchr; @ZOK_memchr; @ZB_memchr; @ZCA_tri; @ZOK_tri; @ZCA_rip; @ZOK_rip; @ZB_rip; @m; @OK; @R1; @LO; @KLO; @MI;
  @ST; @SEPB; @GOT; @SHB; @INI; @LAY; @UNP; @WR1; @RMC; @BUF; @RNG; @sp; @RSTK; @RSL; @ISL]). zport_use. intros. eapply
  strnlen_i_body; eassumption. Qed.
End CANSEC2.
End ZPORT.
End IsnPShared.
From stdpp Require gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Specs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  RegsEquivAnd2More Tac
  ITree Nodes Decode SysStepAndMonadX.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  Stdio_pureAndMM_syscalls.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require STree AsanCtrl
  AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require SymZh SymAmoOff SymRet2 SymClr.
Module PopPShared.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells Arr Tac
  ITree
  Nodes Decode.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MemAnd3More.Exec
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  Arr OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
  SysStepAndMonadX.SysStep.
Import Stdio_pureAndMM_syscalls.MM_syscalls.
Import C78_general.WStr C78.WStr.
Import NodesAAndSysStepF.SysStepF.
Import AsanCtrl_data.AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require KitCore.
Import AsanW.KitCore.AImg KitCore_general.AProto AsanW.KitCore.AProto.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require AGen.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require Import ATypes.
Import KitCore_general.ABase
  AsanW.KitCore.ABase C8_1_general.AKit
  KitCore_general.AKit
  AsanW.KitCore.AKit KitCore_general2.AKit2
  AsanW.KitCore.AKit2 BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep
  KitCore_general2.ARep
  AsanW.KitCore.ARep KitCore_general.ARepFrame
  AsanW.KitCore.ARepFrame
  C8_1_general.ARefill_iface AsanW.KitCore.ARefill_iface.

Import AsanW.KitCore.F_ammap AsanW.KitCore.F_aensure.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require SymAmo.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt SymStepAndSymAcc.SymStep
  SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymAmoAddAnd5More.SymPort SymAmo SymAmoAddAnd5More.SymAmoAdd SymAmoAddAnd5More.SymStep1.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore.
Import zshared.KitCore.ZAKitQ zshared.KitCore.ZAKit zshared.KitCore.WalkLtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require SymZh SymAmoOff SymRet SymRet2 SymClr.
Import SymZh SymAmoOff SymRet SymRet2 SymPlainAnd3More.SymTab SymStepAndSymAcc.SymAcc SymAmoAddAnd5More.SymStore
  SymShadowAnd2More.SymStore2 SymClr.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require Import CellLia.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C78.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C78.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Export C78Code.
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepFAndExecF.StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepFAndExecF.StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym2 segs m a bs n Hn Ha Hl.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= transport_chunks_sym2 segs m a bs.
Local Ltac SymAmo.amo_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply rng_sub'; [exact H | lia] end ].
Import C78_general3And7More.C7_4_general3.F_afree_front C78_general3And7More.C78_general3.PopPShared.
Section ZPORT. Context {ZT : imgTopT}.
Local Ltac SymClr.zrg_prune ::=
  repeat match goal with
  | H : (65536 <= ?X /\ ?X + ?R <= img_top)%Z |- _ =>
      first [constr_eq R 4096%Z | constr_eq R 2048%Z];
      assert_fails (idtac; match goal with
                    | |- context [X] => idtac
                    | H' : context [X] |- _ => assert_fails (constr_eq H' H)
                    end);
      clear H
  end.
Variable segs : list Segment.
Variable za : Z.
Variable d_264 : Z.
Variable s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc : Z.
Variable s__ZN6__asan12PoisonShadowEmmh : Z.
Variable s__ZN6__asan21GetCurrentThreadStatsEv : Z.
Variable s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm : Z.
Variable s__ZN11__sanitizer17MonotonicNanoTimeEv : Z.
Variable d_664 : Z.
Variable d_668 : Z.
Variable s__ZN11__sanitizer11CheckFailedEPKciS1_yy : Z.
Variable d_692 : Z.
Variable d_732 : Z.
Variable s__ZN11__sanitizer6PrintfEPKcz : Z.
Variable d_780 : Z.
Variable d_848 : Z.
Variable s_memcpy : Z.
Variable s_memset : Z.
Variable s_got_p40 : Z.
Variable s__ZN14__interception11real_memcpyE : Z.
Variable AINSTANCE : Z.
Variable s__ZN6__asan28asan_flags_dont_use_directlyE : Z.
Variable s__ZN6__asanL17can_poison_memoryE : Z.
Variable s___asan_shadow_memory_dynamic_address : Z.
Variable s__ZN6__asan11kHighMemEndE : Z.
Variable s__ZN11__sanitizer14PageSizeCachedE : Z.
Variable s__ZN11__sanitizer21common_flags_dont_useE : Z.
Variable ATP88 : Z.
Variable ATSD : Z.
Hypothesis ZCA : code_at segs za (fill za (_ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm_items d_264 s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc s__ZN6__asan12PoisonShadowEmmh s__ZN6__asan21GetCurrentThreadStatsEv s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm s__ZN11__sanitizer17MonotonicNanoTimeEv d_664 d_668 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_692 (s_got_p40 + 0x58) d_732 s__ZN11__sanitizer6PrintfEPKcz d_780 d_848)).
Hypothesis ZOK : items_okb za 0 (_ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm_items d_264 s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc s__ZN6__asan12PoisonShadowEmmh s__ZN6__asan21GetCurrentThreadStatsEv s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm s__ZN11__sanitizer17MonotonicNanoTimeEv d_664 d_668 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_692 (s_got_p40 + 0x58) d_732 s__ZN11__sanitizer6PrintfEPKcz d_780 d_848) = true.
Hypothesis ZRG_d_264 : (0x10000 <= d_264 /\ d_264 + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s_memcpy : (0x10000 <= s_memcpy /\ s_memcpy + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s_memset : (0x10000 <= s_memset /\ s_memset + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s_got_p40 : (0x10000 <= s_got_p40 /\ s_got_p40 + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s__ZN14__interception11real_memcpyE : (0x10000 <= s__ZN14__interception11real_memcpyE /\
  s__ZN14__interception11real_memcpyE + 0x1000 <= img_top)%Z.
Hypothesis ZRG_AINSTANCE : (0x10000 <= AINSTANCE /\ AINSTANCE + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE : (0x10000 <= s__ZN6__asan28asan_flags_dont_use_directlyE /\
  s__ZN6__asan28asan_flags_dont_use_directlyE + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s__ZN6__asanL17can_poison_memoryE : (0x10000 <= s__ZN6__asanL17can_poison_memoryE /\
  s__ZN6__asanL17can_poison_memoryE + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s___asan_shadow_memory_dynamic_address : (0x10000 <= s___asan_shadow_memory_dynamic_address /\
  s___asan_shadow_memory_dynamic_address + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s__ZN6__asan11kHighMemEndE : (0x10000 <= s__ZN6__asan11kHighMemEndE /\ s__ZN6__asan11kHighMemEndE +
  0x1000 <= img_top)%Z.
Hypothesis ZRG_s__ZN11__sanitizer14PageSizeCachedE : (0x10000 <= s__ZN11__sanitizer14PageSizeCachedE /\
  s__ZN11__sanitizer14PageSizeCachedE + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s__ZN11__sanitizer21common_flags_dont_useE : (0x10000 <= s__ZN11__sanitizer21common_flags_dont_useE /\
  s__ZN11__sanitizer21common_flags_dont_useE + 0x1000 <= img_top)%Z.
Hypothesis ZRG_ATP88 : (0x10000 <= ATP88 /\ ATP88 + 0x1000 <= img_top)%Z.
Hypothesis ZRG_ATSD : (0x10000 <= ATSD /\ ATSD + 0x800 <= img_top)%Z.
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za, d_264, s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc, s__ZN6__asan12PoisonShadowEmmh, s__ZN6__asan21GetCurrentThreadStatsEv, s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm, s__ZN11__sanitizer17MonotonicNanoTimeEv, d_664, d_668, s__ZN11__sanitizer11CheckFailedEPKciS1_yy, d_692, d_732, s__ZN11__sanitizer6PrintfEPKcz, d_780, d_848, s_memcpy, s_memset, s_got_p40, s__ZN14__interception11real_memcpyE, AINSTANCE, s__ZN6__asan28asan_flags_dont_use_directlyE, s__ZN6__asanL17can_poison_memoryE, s___asan_shadow_memory_dynamic_address, s__ZN6__asan11kHighMemEndE, s__ZN11__sanitizer14PageSizeCachedE, s__ZN11__sanitizer21common_flags_dont_useE, ATP88, ATSD, ZCA, ZOK, ZRG_d_264, ZRG_s_memcpy, ZRG_s_memset, ZRG_s_got_p40, ZRG_s__ZN14__interception11real_memcpyE, ZRG_AINSTANCE, ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE, ZRG_s__ZN6__asanL17can_poison_memoryE, ZRG_s___asan_shadow_memory_dynamic_address, ZRG_s__ZN6__asan11kHighMemEndE, ZRG_s__ZN11__sanitizer14PageSizeCachedE, ZRG_s__ZN11__sanitizer21common_flags_dont_useE, ZRG_ATP88, ZRG_ATSD) as ZU; clear ZU.
Local Ltac zstep ::= pcnorm; first [ sstep8c ZCA ZOK | zswap; sstep8c ZCA ZOK ].
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments _ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm_items : simpl never.
Local Ltac StepFAndExecF.StepF.step ::= pcnorm; first [ sstep8_1 ZCA ZOK | zswap; sstep8_1 ZCA ZOK ].
Local Ltac if_lit ::= C78_general3And7More.C78_general3.PopPShared.if_lit_of_PopPShared.
Local Ltac amo_stepA AMO ::= land_align; pcnorm; let HF := fresh "HF" in sfetchq ZCA ZOK HF; first [ sstep_amoadd HF | sstep_lr HF | sstep_sc HF ]; zsimp; pcnorm.
Local Ltac SymAmo.amo_cell segs m s k_ret ::= amo_cell2 segs m s k_ret.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Stdlib.micromega.Lia.lia ::= C8_1_general.F_aunwind2.lia_of_F_aunwind2.
Local Ltac acc_hint ::= C78_general3And7More.C78_general3.PopPShared.acc_hint_of_PopPShared.
Local Ltac MachineStepsAndNumberGoals.Step.slia ::= first [
  exact I | lazymatch goal with |- context [shad _] => idtac | |- ~ _ /\ _ => idtac end; band_keep; lia | lia | split;
  [lia|exact I] ].
Local Ltac transport_after_call segs m m' MU WM ::=
  C78_general3And7More.C78_general3.PopPShared.transport_after_call_of_PopPShared segs m
  m' MU WM.
Local Ltac band_lin :=
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.
Local Ltac aload ST8 i AEXPR :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let RD := fresh "RD" in
    pose proof (u64arr_read segs mm A ws i (nth (Z.to_nat i) ws w0) (wa AEXPR) ST8
                  ltac:(apply nth_error_nth'; rewrite ?upd_length; lia) ltac:(lia) ltac:(f_equal; lia)) as RD;
    step; clear RD
  end.
Local Ltac astore ST8 i :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let SOK := fresh "SOK" in
    pose proof (u64arr_store_ok segs mm A ws i (wa (A + 8 * i)) ST8 ltac:(rewrite ?upd_length; lia) eq_refl) as SOK;
    step;
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ (wa ?E) (le8 ?v)) _) =>
      let S2 := fresh "STATS" in
      pose proof (u64arr_write segs mm A ws i v ST8 ltac:(rewrite ?upd_length; lia)) as S2;
      replace (A + 8 * i)%Z with E in S2 by lia;
      clear ST8; store_done; try clear SOK; rename S2 into ST8
    end
  end.
Section CANSEC1.
Context {rc : runConstT}.
Definition populate_entry := (za + 0x0).
End CANSEC1.
Notation POPULATE_STACK := 512 (only parsing).
Section CANSEC2.
Context {rc : runConstT}.
Definition junk_at (m : amem) (A len : Z) : Prop :=
  exists bs, rw_cells segs m A [CB (Z.to_nat len) bs].
Definition fill_at (m : amem) (A len v : Z) : Prop :=
  rw_cells segs m A [CB (Z.to_nat len) (repeat (Z_to_bv 8 v) (Z.to_nat len))].
Definition azero (m : amem) (A n : Z) : Prop :=
  (forall i, 0 <= i < n -> m (wa (A + i)) = Some (Z_to_bv 8 0)) /\ wr_at segs m A n.
Definition poison_cells (m : amem) : Prop :=
     rw_cells segs m (s_got_p40 + 0x10) [C8 (Z_to_bv 64 s__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64
       s__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 s___asan_shadow_memory_dynamic_address);
                               C8 (Z_to_bv 64 (s__ZN6__asan11kHighMemEndE + 0x8)); C8 (Z_to_bv 64
                                 (s__ZN6__asan11kHighMemEndE + 0x10)); C8 (Z_to_bv 64 s__ZN6__asan11kHighMemEndE)]
  /\ rw_cells segs m (s_got_p40 + 0x40) [C8 (Z_to_bv 64 (s__ZN14__interception11real_memcpyE + 0x8))]
  /\ rw_cells segs m s__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 s_memcpy); C8 (Z_to_bv 64 s_memset)]
  /\ rw_cells segs m s___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)]
  /\ rw_cells segs m s__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
  /\ rw_cells segs m s__ZN6__asanL17can_poison_memoryE [C1 (Z_to_bv 8 1)]
  /\ rw_cells segs m (s__ZN11__sanitizer21common_flags_dont_useE + 0x78) [C8 (Z_to_bv 64 18446744073709551615)].
Definition poison_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (addr size v lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (shad addr, shad addr + shlen size)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (shad addr) [CB (Z.to_nat (shlen size)) (repeat (Z_to_bv 8 v) (Z.to_nat (shlen size)))].
Definition rmap_cells (m : amem) : Prop :=
     rw_cells segs m s_got_p40 [C8 (Z_to_bv 64 s__ZN11__sanitizer14PageSizeCachedE)]
  /\ rw_cells segs m s__ZN11__sanitizer14PageSizeCachedE [C8 (Z_to_bv 64 4096)]
  /\ rw_cells segs m (s_got_p40 + 0x10) [C8 (Z_to_bv 64 s__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64
    s__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 s___asan_shadow_memory_dynamic_address);
                               C8 (Z_to_bv 64 (s__ZN6__asan11kHighMemEndE + 0x8)); C8 (Z_to_bv 64
                                 (s__ZN6__asan11kHighMemEndE + 0x10)); C8 (Z_to_bv 64 s__ZN6__asan11kHighMemEndE)]
  /\ rw_cells segs m (s__ZN11__sanitizer21common_flags_dont_useE + 0x104) [C1 (Z_to_bv 8 0)]
  /\ rw_cells segs m (s__ZN11__sanitizer21common_flags_dont_useE + 0x90) [C8 (Z_to_bv 64 0)].
Definition rmap_post (RNG : footprint) (sp : word) (addr size lo : Z) (m : amem) (RNG' : footprint) (m' : amem) : Prop :=
     fp_le RNG RNG'
  /\ addr + size <= ATOP
  /\ munch [(bv_unsigned sp - RMAP_STACK, bv_unsigned sp); (addr, addr + size)]%Z m m' /\ wmono segs m m'
  /\ mem_inv segs m'
  /\ stk segs m' lo (bv_unsigned sp)
  /\ rw_cells segs m' addr [CB (Z.to_nat size) (repeat (Z_to_bv 8 0) (Z.to_nat size))]
  /\ rng RNG' addr size /\ rng RNG' (shad addr) (shlen size)
  /\ fp_bw RNG'
  /\ rmap_cells m'.
Definition m3_cells (L : alayout) (m : amem) : Prop :=
     poison_cells m /\ rmap_cells m
  /\ rw_cells segs m (s__ZN6__asanL17can_poison_memoryE + 0x4) [C1 (Z_to_bv 8 1)] /\ rw_cells segs m
    (s__ZN6__asanL17can_poison_memoryE + 0x8) [C4 (Z_to_bv 64 0)]
  /\ rw_cells segs m ATP88 [C8 (Z_to_bv 64 ATSD)] /\ rw_cells segs m ATSD [C8 (Z_to_bv 64 (al_ctx L))]
  /\ rw_cells segs m (al_ctx L + 152) [C8 (Z_to_bv 64 (al_t L))]
  /\ rw_cells segs m (AINSTANCE + 0x20) [C8 (Z_to_bv 64 (al_space_beg L))]
  /\ rw_cells segs m (AINSTANCE + 0x28) [C4 (Z_to_bv 64 4294967295)]
  /\ rw_cells segs m (AINSTANCE + 0x30) [C8 (Z_to_bv 64 (al_space_beg L + K_SPACE_SIZE))]
  /\ rw_cells segs m (AINSTANCE + 0x38) [C1 (Z_to_bv 8 0)].
Definition ensure_ret (L : alayout) (RNG : footprint) (sp : word) (st : astate) (c nf lo : Z) (sj : list word) (m : amem)
    (st2 : astate) (RNG' : footprint) (m' : amem) : Prop :=
  let r := get_cls st c in let FA := afreearr L c in let mfa := c_mapped_free_array r in
  fp_le RNG RNG' /\
  exists new sj',
     (   (4 * nf <= mfa /\ new = mfa /\ st2 = st /\ RNG' = RNG)
      \/ (mfa < 4 * nf /\ new = rup (4 * nf) K_FREEARR_MAP /\ st2 = put_cls c (cls_set_mapped_free_array new r) st
          /\ rw_cells segs m' (FA + mfa) [CB (Z.to_nat (new - mfa)) (repeat (Z_to_bv 8 0) (Z.to_nat (new - mfa)))]
          /\ fill_at m' (shad (FA + mfa)) (shlen (new - mfa)) 0xfa
          /\ rng RNG' (FA + mfa) (new - mfa) /\ rng RNG' (shad (FA + mfa)) (shlen (new - mfa)) /\ fp_bw RNG'))
  /\ 4 * nf <= new <= K_FREEARR_MAX /\ mfa <= new /\ new mod K_FREEARR_MAP = 0
  /\ munch [(bv_unsigned sp - ENSURE_STACK, bv_unsigned sp); (FA + mfa, FA + new); (shad (FA + mfa), shad (FA + mfa) + shlen (new - mfa));
            (al_t L + 2800, al_t L + 3168); (aregion_info L c + 24, aregion_info L c + 32)]%Z m m'
  /\ wmono segs m m' /\ mem_inv segs m' /\ stk segs m' lo (bv_unsigned sp)
  /\ rw_cells segs m' (aregion_info L c + 16)
       [C8 (Z_to_bv 64 (c_num_freed r)); C8 (Z_to_bv 64 new); C8 (Z_to_bv 64 (c_allocated_user r)); C8 (Z_to_bv 64 0);
        C8 (Z_to_bv 64 (c_mapped_user r)); C8 (Z_to_bv 64 0)]
  /\ u64arr segs m' (al_t L + 2800) sj' /\ length sj' = 46%nat
  /\ azero m' (shad (FA + new)) (shlen (K_FREEARR_MAX - new))
  /\ m3_cells L m'.
Hypothesis ZHB : zhb (zhyp 0 (forall m A n k, azero m A n -> 0 <= k <= n ->
  rw_cells segs m A [CB (Z.to_nat k) (repeat (Z_to_bv 8 0) (Z.to_nat k))]) /\ zhyp 1 (forall (W : list (Z * Z)) (m m' : amem), forall A n, azero m A n -> munch W m m' -> wmono segs m m' ->
  (0 < n -> disjoint_from W A n) -> azero m' A n) /\ zhyp 2 (forall m A n k, azero m A n -> 0 <= k <= n -> azero m (A + k) (n - k)) /\ zhyp 3 (forall m A n1 bs1 n2 bs2,
  rw_cells segs m A [CB n1 bs1] -> rw_cells segs m (A + Z.of_nat n1) [CB n2 bs2] ->
  rw_cells segs m A [CB (n1 + n2) (bs1 ++ bs2)]) /\ zhyp 4 (forall W m m' A cs, rw_cells segs m A cs -> munch W m m' -> wmono segs m m' ->
  disjoint_from W A (Z.of_nat (cells_size cs)) -> rw_cells segs m' A cs) /\ zhyp 5 (forall W m m' A n v, fill_at m A n v -> munch W m m' -> wmono segs m m' ->
  (0 < n -> disjoint_from W A n) -> fill_at m' A n v) /\ zhyp 6 (forall W m m' A n, junk_at m A n -> munch W m m' -> wmono segs m m' ->
  (0 < n -> disjoint_from W A n) -> junk_at m' A n) /\ zhyp 7 (forall m A a b, junk_at m A (a + b) -> 0 <= a -> 0 <= b ->
  junk_at m A a /\ junk_at m (A + a) b) /\ zhyp 8 (forall L m m' W, m3_cells L m -> munch W m m' -> wmono segs m m' ->
  Forall (fun iv => (AIMG_HI <= fst iv \/ snd iv <= AIMG_LO) /\ (snd iv <= al_ctx L + 152 \/ al_ctx L + 160 <= fst iv)) W -> m3_cells L m') /\ zhyp 9 (forall RNG {R} (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (L : alayout) (st : astate) (c nf lo : Z) (sj : list word),
  let r := get_cls st c in let RI := aregion_info L c in let FA := afreearr L c in let mfa := c_mapped_free_array r in
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - ENSURE_STACK ->
  mem_inv segs m -> tp = Z_to_bv 64 (ATP88 + 0x58) ->
  a0 = Z_to_bv 64 AINSTANCE -> a1 = Z_to_bv 64 RI -> a2 = Z_to_bv 64 (aregion L c) -> a3 = Z_to_bv 64 nf ->
  m3_cells L m ->
  rw_cells segs m (RI + 16)
     [C8 (Z_to_bv 64 (c_num_freed r)); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 (c_allocated_user r)); C8 (Z_to_bv 64 0);
      C8 (Z_to_bv 64 (c_mapped_user r)); C8 (Z_to_bv 64 0)] ->
  u64arr segs m (al_t L + 2800) sj -> length sj = 46%nat ->
  azero m (shad (FA + mfa)) (shlen (K_FREEARR_MAX - mfa)) ->
  a_space_beg st = al_space_beg L -> 1 <= c < K_NUM_CLASSES ->
  0 <= mfa <= K_FREEARR_MAX -> mfa mod K_FREEARR_MAP = 0 -> 0 <= nf -> 4 * nf <= K_FREEARR_MAX ->
  0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP -> al_space_beg L mod K_ALIGN = 0 ->
  sclr (al_ctx L) 65536 -> al_ctx L + 4096 <= ATOP -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP ->
  (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L) ->
  (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L) ->
  (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG (al_t L) 4096 -> rng RNG RI 128 ->
  AIMG_HI <= al_ctx L ->
  iclr (al_t L) 4096 ->
  (forall st2 RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      ensure_ret L RNG sp st c nf lo sj m st2 RNG' m' ->
      implS segs RNG' (aembed ATOP (k st2 true)) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom segs))) ->
  implS segs RNG (aembed ATOP (ensure_free_array st c nf k)) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm) fc None m (seg_rom segs))) /\ zhyp 10 (forall RNG {R} (K : Z -> itree node (exc R)) (Q : R -> footprint -> machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size lo : Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - RMAP_STACK ->
  mem_inv segs m ->
  a1 = Z_to_bv 64 addr -> a2 = Z_to_bv 64 size -> 0x10000 <= bv_unsigned a3 < 2^47 ->
  addr mod 4096 = 0 -> size mod 4096 = 0 -> 0 < size -> AIMG_HI <= addr -> addr + size < 2^63 ->
  rmap_cells m ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  (forall a RNG' ms', a <> addr -> 0 < a -> a + size <= ATOP -> implS segs RNG' (K a) (epostF Q) ms') ->
  (forall RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      rmap_post RNG sp addr size lo m RNG' m' ->
      implS segs RNG' (K addr) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 addr) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom segs))) ->
  implS segs RNG (ebind (enode (NMmap addr size 3 50) (adec_mmap ATOP size 3)) K) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc) fc None m (seg_rom segs))) /\ zhyp 11 (forall RNG (ctx t lo : Z) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 32 ->
  mem_inv segs m ->
  tp = Z_to_bv 64 (ATP88 + 0x58) ->
  rw_cells segs m (s__ZN6__asanL17can_poison_memoryE + 0x4) [C1 (Z_to_bv 8 1)] ->
  rw_cells segs m (s__ZN6__asanL17can_poison_memoryE + 0x8) [C4 (Z_to_bv 64 0)] ->
  rw_cells segs m ATP88 [C8 (Z_to_bv 64 ATSD)] ->
  rw_cells segs m ATSD [C8 (Z_to_bv 64 ctx)] ->
  rw_cells segs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
  0 < ctx -> ctx + 4096 <= ATOP -> iclr t 4096 -> t + 4096 <= ATOP ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG ctx 4096 ->
  evtF segs RNG (fun ms' => exists a1' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (t + 2800)) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN6__asan21GetCurrentThreadStatsEv) fc None m (seg_rom segs))) /\ zhyp 12 (forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size v lo : Z) (junk : list byte),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  poison_cells m ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 v ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 < size -> ablk addr (addr + size) -> addr + size <= 2^47 ->
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) ->
  rw_cells segs m (shad addr) [CB (Z.to_nat (shlen size)) junk] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) (shlen size) ->
  evtF segs RNG (poison_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc addr size v lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN6__asan12PoisonShadowEmmh) fc None m (seg_rom segs)))).
Definition ZH_azero_cb : forall m A n k, azero m A n -> 0 <= k <= n ->
  rw_cells segs m A [CB (Z.to_nat k) (repeat (Z_to_bv 8 0) (Z.to_nat k))] := proj1 (ZHB).
Definition ZH_azero_frame : forall (W : list (Z * Z)) (m m' : amem), forall A n, azero m A n -> munch W m m' -> wmono segs m m' ->
  (0 < n -> disjoint_from W A n) -> azero m' A n := proj1 (proj2 (ZHB)).
Definition ZH_azero_split : forall m A n k, azero m A n -> 0 <= k <= n -> azero m (A + k) (n - k) := proj1 (proj2 (proj2 (ZHB))).
Definition ZH_cb_app : forall m A n1 bs1 n2 bs2,
  rw_cells segs m A [CB n1 bs1] -> rw_cells segs m (A + Z.of_nat n1) [CB n2 bs2] ->
  rw_cells segs m A [CB (n1 + n2) (bs1 ++ bs2)] := proj1 (proj2 (proj2 (proj2 (ZHB)))).
Definition ZH_cells_frame : forall W m m' A cs, rw_cells segs m A cs -> munch W m m' -> wmono segs m m' ->
  disjoint_from W A (Z.of_nat (cells_size cs)) -> rw_cells segs m' A cs := proj1 (proj2 (proj2 (proj2 (proj2 (ZHB))))).
Definition ZH_fill_frame : forall W m m' A n v, fill_at m A n v -> munch W m m' -> wmono segs m m' ->
  (0 < n -> disjoint_from W A n) -> fill_at m' A n v := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (ZHB)))))).
Definition ZH_junk_frame : forall W m m' A n, junk_at m A n -> munch W m m' -> wmono segs m m' ->
  (0 < n -> disjoint_from W A n) -> junk_at m' A n := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (ZHB))))))).
Definition ZH_junk_split : forall m A a b, junk_at m A (a + b) -> 0 <= a -> 0 <= b ->
  junk_at m A a /\ junk_at m (A + a) b := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (ZHB)))))))).
Definition ZH_m3_cells_frame : forall L m m' W, m3_cells L m -> munch W m m' -> wmono segs m m' ->
  Forall (fun iv => (AIMG_HI <= fst iv \/ snd iv <= AIMG_LO) /\ (snd iv <= al_ctx L + 152 \/ al_ctx L + 160 <= fst iv)) W -> m3_cells L m' := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (ZHB))))))))).
Definition ZH_ensure_spec : forall RNG {R} (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (L : alayout) (st : astate) (c nf lo : Z) (sj : list word),
  let r := get_cls st c in let RI := aregion_info L c in let FA := afreearr L c in let mfa := c_mapped_free_array r in
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - ENSURE_STACK ->
  mem_inv segs m -> tp = Z_to_bv 64 (ATP88 + 0x58) ->
  a0 = Z_to_bv 64 AINSTANCE -> a1 = Z_to_bv 64 RI -> a2 = Z_to_bv 64 (aregion L c) -> a3 = Z_to_bv 64 nf ->
  m3_cells L m ->
  rw_cells segs m (RI + 16)
     [C8 (Z_to_bv 64 (c_num_freed r)); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 (c_allocated_user r)); C8 (Z_to_bv 64 0);
      C8 (Z_to_bv 64 (c_mapped_user r)); C8 (Z_to_bv 64 0)] ->
  u64arr segs m (al_t L + 2800) sj -> length sj = 46%nat ->
  azero m (shad (FA + mfa)) (shlen (K_FREEARR_MAX - mfa)) ->
  a_space_beg st = al_space_beg L -> 1 <= c < K_NUM_CLASSES ->
  0 <= mfa <= K_FREEARR_MAX -> mfa mod K_FREEARR_MAP = 0 -> 0 <= nf -> 4 * nf <= K_FREEARR_MAX ->
  0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP -> al_space_beg L mod K_ALIGN = 0 ->
  sclr (al_ctx L) 65536 -> al_ctx L + 4096 <= ATOP -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP ->
  (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L) ->
  (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L) ->
  (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG (al_t L) 4096 -> rng RNG RI 128 ->
  AIMG_HI <= al_ctx L ->
  iclr (al_t L) 4096 ->
  (forall st2 RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      ensure_ret L RNG sp st c nf lo sj m st2 RNG' m' ->
      implS segs RNG' (aembed ATOP (k st2 true)) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom segs))) ->
  implS segs RNG (aembed ATOP (ensure_free_array st c nf k)) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm) fc None m (seg_rom segs)) := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (ZHB)))))))))).
Definition ZH_rmap_spec : forall RNG {R} (K : Z -> itree node (exc R)) (Q : R -> footprint -> machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size lo : Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - RMAP_STACK ->
  mem_inv segs m ->
  a1 = Z_to_bv 64 addr -> a2 = Z_to_bv 64 size -> 0x10000 <= bv_unsigned a3 < 2^47 ->
  addr mod 4096 = 0 -> size mod 4096 = 0 -> 0 < size -> AIMG_HI <= addr -> addr + size < 2^63 ->
  rmap_cells m ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  (forall a RNG' ms', a <> addr -> 0 < a -> a + size <= ATOP -> implS segs RNG' (K a) (epostF Q) ms') ->
  (forall RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      rmap_post RNG sp addr size lo m RNG' m' ->
      implS segs RNG' (K addr) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 addr) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom segs))) ->
  implS segs RNG (ebind (enode (NMmap addr size 3 50) (adec_mmap ATOP size 3)) K) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc) fc None m (seg_rom segs)) := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (ZHB))))))))))).
Definition ZH_thread_stats_spec : forall RNG (ctx t lo : Z) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 32 ->
  mem_inv segs m ->
  tp = Z_to_bv 64 (ATP88 + 0x58) ->
  rw_cells segs m (s__ZN6__asanL17can_poison_memoryE + 0x4) [C1 (Z_to_bv 8 1)] ->
  rw_cells segs m (s__ZN6__asanL17can_poison_memoryE + 0x8) [C4 (Z_to_bv 64 0)] ->
  rw_cells segs m ATP88 [C8 (Z_to_bv 64 ATSD)] ->
  rw_cells segs m ATSD [C8 (Z_to_bv 64 ctx)] ->
  rw_cells segs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
  0 < ctx -> ctx + 4096 <= ATOP -> iclr t 4096 -> t + 4096 <= ATOP ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG ctx 4096 ->
  evtF segs RNG (fun ms' => exists a1' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (t + 2800)) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN6__asan21GetCurrentThreadStatsEv) fc None m (seg_rom segs)) := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (ZHB)))))))))))).
Definition ZH_poison_shadow_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size v lo : Z) (junk : list byte),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  poison_cells m ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 v ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 < size -> ablk addr (addr + size) -> addr + size <= 2^47 ->
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) ->
  rw_cells segs m (shad addr) [CB (Z.to_nat (shlen size)) junk] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) (shlen size) ->
  evtF segs RNG (poison_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc addr size v lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN6__asan12PoisonShadowEmmh) fc None m (seg_rom segs)) := proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (ZHB)))))))))))).
Local Abbreviation size_of_class_pos := (C78_general3And7More.C78_general3.PopPShared.size_of_class_pos (rc:=rc)).
Lemma size_formula : forall c, 17 <= c <= 30 ->
  Z_to_bv 64 (Z.land ((Z.shiftr (bv_signed (Z_to_bv 64 (Z.shiftl c 63))) 63) mod 18446744073709551616)
                     (Z.shiftr ((Z.shiftl 512 ((Z.shiftr (c + -16) 1) mod 64)) mod 18446744073709551616) 1)
              + Z.shiftl 512 ((Z.shiftr (c + -16) 1) mod 64)) = Z_to_bv 64 (size_of_class c).
Proof using rc. ltac2:(PinC.pin_clear [@rc; @c; @segs; @m; @za; @d_264;
  @s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv;
  @s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm;
  @s__ZN11__sanitizer17MonotonicNanoTimeEv; @d_664; @d_668; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_692;
  @d_732; @s__ZN11__sanitizer6PrintfEPKcz; @d_780; @d_848; @s_memcpy; @s_memset; @s_got_p40;
    @s__ZN14__interception11real_memcpyE; @AINSTANCE;
  @s__ZN6__asan28asan_flags_dont_use_directlyE; @s__ZN6__asanL17can_poison_memoryE;
    @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE; @s__ZN11__sanitizer14PageSizeCachedE;
    @s__ZN11__sanitizer21common_flags_dont_useE; @ATP88; @ATSD; @ZCA; @ZOK; @v; @K; @lo; @m'; @W]).
  intros c Hc.
  assert (E : c = 17 \/ c = 18 \/ c = 19 \/ c = 20 \/ c = 21 \/ c = 22 \/ c = 23 \/ c = 24 \/ c = 25 \/ c = 26 \/ c = 27 \/ c = 28 \/ c = 29 \/ c = 30) by lia.
  repeat (destruct E as [->|E]; [apply f_equal; vm_compute; reflexivity|]). subst. apply f_equal. vm_compute. reflexivity.
Qed.
Lemma m_divu_lit : forall x y, 0 <= x < 2^64 -> 0 < y < 2^64 ->
  mul_div M_DIVU (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x / y).
Proof using rc. ltac2:(PinC.pin_clear [@rc; @segs; @m; @za; @d_264;
  @s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv;
  @s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm;
  @s__ZN11__sanitizer17MonotonicNanoTimeEv; @d_664; @d_668; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_692;
  @d_732; @s__ZN11__sanitizer6PrintfEPKcz; @d_780; @d_848; @s_memcpy; @s_memset; @s_got_p40;
    @s__ZN14__interception11real_memcpyE; @AINSTANCE;
  @s__ZN6__asan28asan_flags_dont_use_directlyE; @s__ZN6__asanL17can_poison_memoryE;
    @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE; @s__ZN11__sanitizer14PageSizeCachedE;
    @s__ZN11__sanitizer21common_flags_dont_useE; @ATP88; @ATSD; @ZCA; @ZOK; @c; @v; @K; @lo; @m'; @W]).
  intros x y Hx Hy. unfold mul_div. rewrite (unsigned_lit y) by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  apply bv_eq. rewrite bv_divu_unsigned, !unsigned_lit; [reflexivity| |lia|lia].
  Z.div_mod_to_equations. nia.
Qed.
Lemma u32arr_nil : forall m A, 0 <= A -> A <= 2^64 -> u32arr segs m A [].
Proof using segs rc. ltac2:(PinC.pin_clear [@segs; @rc; @m; @za; @d_264;
  @s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv;
  @s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm;
  @s__ZN11__sanitizer17MonotonicNanoTimeEv; @d_664; @d_668; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_692;
  @d_732; @s__ZN11__sanitizer6PrintfEPKcz; @d_780; @d_848; @s_memcpy; @s_memset; @s_got_p40;
    @s__ZN14__interception11real_memcpyE; @AINSTANCE;
  @s__ZN6__asan28asan_flags_dont_use_directlyE; @s__ZN6__asanL17can_poison_memoryE;
    @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE; @s__ZN11__sanitizer14PageSizeCachedE;
    @s__ZN11__sanitizer21common_flags_dont_useE; @ATP88; @ATSD; @ZCA; @ZOK; @c; @v; @K; @lo; @m'; @W]).
  intros m A H0 H1. split.
  - split; [exact H0|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. exfalso. lia.
  - split; [exact H0|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. exfalso. lia.
Qed.
Local Abbreviation snoc_inv := (C78_general3And7More.C78_general3.PopPShared.snoc_inv (rc:=rc)).
Lemma fill_loop_spec : forall RNG (d : nat) (i ncnt A au S : Z) (jk : list word)
    ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) fc (m : amem),
  d = Z.to_nat (ncnt - i) ->
  0 <= i < ncnt -> length jk = Z.to_nat (ncnt - i) ->
  u32arr segs m A (jk ++ fvals au S (Z.to_nat i)) ->
  mem_inv segs m ->
  0 <= au -> 0 < S -> au + ncnt * S < 2^47 -> 0 <= A -> A + 4 * ncnt < 2^47 ->
  (forall k, 0 <= k < ncnt -> rng RNG (A + 4 * k) 4) ->
  evtF segs RNG (fun ms' => exists a4' a5' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 ncnt) (Z_to_bv 64 (A + 4 * ncnt)) (Z_to_bv 64 (au + ncnt * S)) a3 a4' a5' a6 a7
                    s2 (Z_to_bv 64 ncnt) s4 (Z_to_bv 64 S) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x1dc)) fc None m' (seg_rom segs)
      /\ munch [(A, A + 4 * ncnt)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ u32arr segs m' A (fvals au S (Z.to_nat ncnt)))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 i) (Z_to_bv 64 (A + 4 * ncnt)) (Z_to_bv 64 (au + i * S)) a3 a4 a5 a6 a7
             s2 (Z_to_bv 64 ncnt) s4 (Z_to_bv 64 S) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x1bc)) fc None m (seg_rom segs)).
Proof using segs za d_264 s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc s__ZN6__asan12PoisonShadowEmmh
  s__ZN6__asan21GetCurrentThreadStatsEv
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm
  s__ZN11__sanitizer17MonotonicNanoTimeEv d_664 d_668 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_692 d_732
  s__ZN11__sanitizer6PrintfEPKcz d_780 d_848 s_memcpy s_memset s_got_p40 s__ZN14__interception11real_memcpyE AINSTANCE
    s__ZN6__asan28asan_flags_dont_use_directlyE s__ZN6__asanL17can_poison_memoryE s___asan_shadow_memory_dynamic_address
    s__ZN6__asan11kHighMemEndE
  s__ZN11__sanitizer14PageSizeCachedE s__ZN11__sanitizer21common_flags_dont_useE ATP88 ATSD ZCA ZOK ZRG_d_264
    ZRG_s_memcpy ZRG_s_memset ZRG_s_got_p40 ZRG_s__ZN14__interception11real_memcpyE ZRG_AINSTANCE
  ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE ZRG_s__ZN6__asanL17can_poison_memoryE
    ZRG_s___asan_shadow_memory_dynamic_address ZRG_s__ZN6__asan11kHighMemEndE ZRG_s__ZN11__sanitizer14PageSizeCachedE
    ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZRG_ATP88 ZRG_ATSD rc. ltac2:(PinC.pin_clear
  [@segs; @za; @d_264; @s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv;
  @s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm;
  @s__ZN11__sanitizer17MonotonicNanoTimeEv; @d_664; @d_668; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_692; @d_732;
  @s__ZN11__sanitizer6PrintfEPKcz; @d_780; @d_848; @s_memcpy; @s_memset; @s_got_p40;
    @s__ZN14__interception11real_memcpyE; @AINSTANCE; @s__ZN6__asan28asan_flags_dont_use_directlyE;
  @s__ZN6__asanL17can_poison_memoryE; @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE;
    @s__ZN11__sanitizer14PageSizeCachedE; @s__ZN11__sanitizer21common_flags_dont_useE; @ATP88; @ATSD; @ZCA; @ZOK;
    @ZRG_d_264; @ZRG_s_memcpy; @ZRG_s_memset;
  @ZRG_s_got_p40; @ZRG_s__ZN14__interception11real_memcpyE; @ZRG_AINSTANCE;
    @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s__ZN6__asanL17can_poison_memoryE;
    @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN6__asan11kHighMemEndE;
    @ZRG_s__ZN11__sanitizer14PageSizeCachedE;
  @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZRG_ATP88; @ZRG_ATSD; @rc; @m; @v; @K; @m'; @c; @lo; @W]).
  intros RNG d. induction d as [|d IH]; intros until m; intros HD I LJK AR MI AU SP AUB A0 AB RA; [lia|].
  destruct (snoc_inv jk (Z.to_nat (ncnt - i - 1)) ltac:(rewrite LJK; lia)) as (jk' & x & -> & LJK').
  pose proof (munch_refl [(A, A + 4 * ncnt)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
  zstep. zstep. zstep. zstep. zstep.
  setreg 15 (Z_to_bv 64 (A + 4 * (ncnt - 1 - i)))
    ltac:(apply Z_to_bv_eqm; rewrite zb_lxor_ones by lia; rewrite Z.shiftl_mul_pow2 by lia; zrg_clear ltac:(clear -I A0 AB); Z.div_mod_to_equations; lia).
  assert (LL : length ((jk' ++ [x]) ++ fvals au S (Z.to_nat i)) = Z.to_nat ncnt) by (rewrite !length_app, fvals_length, LJK'; cbn; lia).
  pose proof (u32arr_store_ok segs m A _ (ncnt - 1 - i) (wa (A + 4 * (ncnt - 1 - i))) AR ltac:(rewrite LL; lia) eq_refl) as SOK.
  pose proof (RA (ncnt - 1 - i) ltac:(lia)) as RA1.
  step. clear RA1.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ ?a (le4 ?v)) _) =>
    let E := lazymatch a with wa ?E => E | Z_to_bv _ ?E => E end in
    pose proof (u32arr_write segs m A _ (ncnt - 1 - i) v AR ltac:(rewrite LL; lia)) as AR2;
    replace (A + 4 * (ncnt - 1 - i))%Z with E in AR2 by lia
  end.
  replace (upd ((jk' ++ [x]) ++ fvals au S (Z.to_nat i)) (Z.to_nat (ncnt - 1 - i)) (Z_to_bv 64 (Z.shiftr (au + i * S) 4)))
     with (jk' ++ fvals au S (Z.to_nat (i + 1))) in AR2.
  2:{ rewrite <- app_assoc. rewrite upd_firstn_skipn by (rewrite app_assoc, LL; lia).
      replace (Z.to_nat (ncnt - 1 - i)) with (length jk') by lia.
      rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
      replace (Datatypes.S (length jk')) with (length (jk' ++ [x])) by (rewrite length_app; cbn; lia).
      rewrite app_assoc, skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app].
      replace (Z.to_nat (i + 1)) with (Datatypes.S (Z.to_nat i)) by lia. rewrite fvals_S.
      f_equal. f_equal. f_equal. f_equal. f_equal. lia. }
  clear AR. store_done. try clear SOK.
  zstep. setreg 12 (Z_to_bv 64 (au + (i + 1) * S)) ltac:(f_equal; lia).
  step. if_cases K; zify_cond K.
  -
    try rewrite Z.mod_small in K by lia.
    eapply evtF_mono.
    { eapply (IH (i + 1) ncnt A au S jk'); try eassumption; try lia. }
    cbv beta. intros ms' (a4' & a5' & m' & -> & MU2 & WM2 & MI2 & AR3).
    exists a4', a5', m'. split; [reflexivity|].
    split; [eapply munch_trans; [exact MU| exact MU2]|]. split; [eapply wmono_trans; [exact WM| exact WM2]|].
    split; [exact MI2| exact AR3].
  -
    try rewrite Z.mod_small in K by lia. assert (EI : i + 1 = ncnt) by lia.
    apply evtF_done. rewrite EI in AR2 |- *. eexists _, _, _. split; [cbv delta [mkR]; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    destruct jk' as [|y jk'']; [| exfalso; cbn in LJK'; lia]. cbn [app] in AR2. exact AR2.
Qed.
Lemma populate_unfold : forall {R} st c req (k : astate -> bool -> AM R),
  populate_free_array st c req k =
   (let size := size_of_class c in let r := get_cls st c in
    let total_user := c_allocated_user r + req * size in
    if total_user <=? c_mapped_user r then pop_after c k st else
    let ums := rup (total_user - c_mapped_user r) K_USER_MAP in
    if K_FREEARR_OFF <? c_mapped_user r + ums then aundef_ (UCheck 705) (k st false)
    else if UWIN <? c_mapped_user r + ums + 64 then aundef_ (UCheck 706) (k st false)
    else let beg := region_beg st c + c_mapped_user r in
    ev (AMmap beg ums PROT_RW F_FIXED) (fun a =>
      if negb (fixed_answer_ok beg a) then aundef_ UBadAnswer (k st false)
      else if is_err a then k st false
      else pop_after c k (put_cls c (cls_set_mapped_user (c_mapped_user r + ums) r) st))).
Proof using . ltac2:(PinC.pin_clear [@segs; @m; @za; @d_264;
  @s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv;
  @s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm;
  @s__ZN11__sanitizer17MonotonicNanoTimeEv; @d_664; @d_668; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_692;
  @d_732; @s__ZN11__sanitizer6PrintfEPKcz; @d_780; @d_848; @s_memcpy; @s_memset; @s_got_p40;
    @s__ZN14__interception11real_memcpyE; @AINSTANCE;
  @s__ZN6__asan28asan_flags_dont_use_directlyE; @s__ZN6__asanL17can_poison_memoryE;
    @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE; @s__ZN11__sanitizer14PageSizeCachedE;
    @s__ZN11__sanitizer21common_flags_dont_useE; @ATP88; @ATSD; @ZCA; @ZOK; @c; @v; @K; @lo; @m'; @W]).
    intros. reflexivity. Qed.
Definition tail_ret (L : alayout) (RNG : footprint) (sp : word) (st st1 : astate) (c lo : Z) (m1 : amem)
    (st2 : astate) (RNG' : footprint) (m' : amem) : Prop :=
  let r1 := get_cls st1 c in let S := size_of_class c in
  let FA := afreearr L c in let RI := aregion_info L c in
  let mu1 := c_mapped_user r1 in let au := c_allocated_user r1 in let nf := c_num_freed r1 in let mfa := c_mapped_free_array r1 in
  let ncnt := (mu1 - au) / S in
  fp_le RNG RNG' /\
  exists mfa' sj',
     (   (4 * (nf + ncnt) <= mfa /\ mfa' = mfa /\ RNG' = RNG)
      \/ (mfa < 4 * (nf + ncnt) /\ mfa' = rup (4 * (nf + ncnt)) K_FREEARR_MAP
          /\ fill_at m' (shad (FA + mfa)) (shlen (mfa' - mfa)) 0xfa
          /\ rng RNG' (FA + mfa) (mfa' - mfa) /\ rng RNG' (shad (FA + mfa)) (shlen (mfa' - mfa)) /\ fp_bw RNG'))
  /\ 4 * (nf + ncnt) <= mfa' <= K_FREEARR_MAX /\ mfa <= mfa' /\ mfa' mod K_FREEARR_MAP = 0
  /\ u32arr segs m' (FA + 4 * nf) (fvals au S (Z.to_nat ncnt))
  /\ junk_at m' (FA + 4 * (nf + ncnt)) (mfa' - 4 * (nf + ncnt))
  /\ st2 = put_cls c (mkAClass mu1 (au + ncnt * S) (nf + ncnt) mfa' (c_count r1)) st
  /\ munch [(bv_unsigned sp - POPULATE_STACK, bv_unsigned sp);
            (FA + 4 * nf, FA + mfa'); (shad (FA + mfa), shad (FA + mfa) + shlen (mfa' - mfa));
            (al_t L + 2800, al_t L + 3168); (RI + 16, RI + 56); (RI + 68, RI + 69)]%Z m1 m'
  /\ wmono segs m1 m' /\ mem_inv segs m' /\ stk segs m' lo (bv_unsigned sp)
  /\ rw_cells segs m' (RI + 16)
       [C8 (Z_to_bv 64 (nf + ncnt)); C8 (Z_to_bv 64 mfa'); C8 (Z_to_bv 64 (au + ncnt * S)); C8 (Z_to_bv 64 0);
        C8 (Z_to_bv 64 mu1); C8 (Z_to_bv 64 0)]
  /\ rw_cells segs m' (RI + 68) [C1 (Z_to_bv 8 0)]
  /\ u64arr segs m' (al_t L + 2800) sj' /\ length sj' = 46%nat
  /\ azero m' (shad (FA + mfa')) (shlen (K_FREEARR_MAX - mfa'))
  /\ m3_cells L m'.
Lemma pop_tail_spec : forall RNG {R} (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (rav sp gp tp t0 t1 t2 s0v s1v a6 a7 s2v s3v s4v s5v s6v s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (rax s1x s3x s6x a1x a2x a4x a5x : word)
    (F : bvmap 5 word) fc (m1 : amem) (L : alayout) (st st1 : astate) (c lo : Z) (sj : list word) (fj : list byte),
  let r1 := get_cls st1 c in let S := size_of_class c in
  let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
  let mu1 := c_mapped_user r1 in let au := c_allocated_user r1 in let nf := c_num_freed r1 in let mfa := c_mapped_free_array r1 in
  stk segs m1 lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - POPULATE_STACK ->
  mem_inv segs m1 -> tp = Z_to_bv 64 (ATP88 + 0x58) ->
  rw_cells segs m1 (bv_unsigned sp + -64) [C8 s6v; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  m3_cells L m1 ->
  rw_cells segs m1 (RI + 16)
     [C8 (Z_to_bv 64 nf); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 au); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu1); C8 (Z_to_bv 64 0)] ->
  rw_cells segs m1 (RI + 68) [C1 (Z_to_bv 8 0)] ->
  u64arr segs m1 (al_t L + 2800) sj -> length sj = 46%nat ->
  rw_cells segs m1 (FA + 4 * nf) [CB (Z.to_nat (mfa - 4 * nf)) fj] ->
  azero m1 (shad (FA + mfa)) (shlen (K_FREEARR_MAX - mfa)) ->
  (forall r', put_cls c r' st1 = put_cls c r' st) -> a_space_beg st1 = al_space_beg L ->
  1 <= c < K_NUM_CLASSES ->
  0 <= au <= mu1 -> mu1 <= K_FREEARR_OFF -> au mod S = 0 ->
  0 <= nf -> nf <= au / S -> 4 * nf <= mfa <= K_FREEARR_MAX -> mfa mod K_FREEARR_MAP = 0 ->
  0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP -> al_space_beg L mod K_ALIGN = 0 ->
  sclr (al_ctx L) 65536 -> al_ctx L + 4096 <= ATOP -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP ->
  (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L) ->
  (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L) ->
  (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG (al_t L) 4096 -> rng RNG RI 128 ->
  rng RNG (FA + 4 * nf) (mfa - 4 * nf) ->
  AIMG_HI <= al_ctx L ->
  iclr (al_t L) 4096 ->
  (forall st2 RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      tail_ret L RNG sp st st1 c lo m1 st2 RNG' m' ->
      implS segs RNG' (aembed ATOP (k st2 true)) (epostF Q)
            (MS (mkR rav sp gp tp t0' t1' t2' s0v s1v (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2v s3v s4v s5v s6v s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc rav) fc None m' (seg_rom segs))) ->
  evtF segs RNG (fun ms' => implS segs RNG (aembed ATOP (pop_after c k st1)) (epostF Q) ms')
    (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RI) s1x (Z_to_bv 64 AINSTANCE) a1x a2x (Z_to_bv 64 au) a4x a5x a6 a7
             (Z_to_bv 64 RB) s3x (Z_to_bv 64 mu1) (Z_to_bv 64 S) s6x s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x174)) fc None m1 (seg_rom segs)).
Proof using segs za d_264 s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc s__ZN6__asan12PoisonShadowEmmh
  s__ZN6__asan21GetCurrentThreadStatsEv
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm
  s__ZN11__sanitizer17MonotonicNanoTimeEv d_664 d_668 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_692 d_732
  s__ZN11__sanitizer6PrintfEPKcz d_780 d_848 s_memcpy s_memset s_got_p40 s__ZN14__interception11real_memcpyE AINSTANCE
    s__ZN6__asan28asan_flags_dont_use_directlyE s__ZN6__asanL17can_poison_memoryE s___asan_shadow_memory_dynamic_address
    s__ZN6__asan11kHighMemEndE
  s__ZN11__sanitizer14PageSizeCachedE s__ZN11__sanitizer21common_flags_dont_useE ATP88 ATSD ZCA ZOK ZRG_d_264
    ZRG_s_memcpy ZRG_s_memset ZRG_s_got_p40 ZRG_s__ZN14__interception11real_memcpyE ZRG_AINSTANCE
  ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE ZRG_s__ZN6__asanL17can_poison_memoryE
    ZRG_s___asan_shadow_memory_dynamic_address ZRG_s__ZN6__asan11kHighMemEndE ZRG_s__ZN11__sanitizer14PageSizeCachedE
    ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZRG_ATP88 ZRG_ATSD rc ZHB.
  ltac2:(PinC.pin_clear [@segs; @za; @d_264; @s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc;
  @s__ZN6__asan12PoisonShadowEmmh; @s__ZN6__asan21GetCurrentThreadStatsEv;
  @s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm;
  @s__ZN11__sanitizer17MonotonicNanoTimeEv; @d_664; @d_668; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_692; @d_732;
  @s__ZN11__sanitizer6PrintfEPKcz; @d_780; @d_848; @s_memcpy; @s_memset; @s_got_p40;
    @s__ZN14__interception11real_memcpyE; @AINSTANCE; @s__ZN6__asan28asan_flags_dont_use_directlyE;
  @s__ZN6__asanL17can_poison_memoryE; @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE;
    @s__ZN11__sanitizer14PageSizeCachedE; @s__ZN11__sanitizer21common_flags_dont_useE; @ATP88; @ATSD; @ZCA; @ZOK;
    @ZRG_d_264; @ZRG_s_memcpy; @ZRG_s_memset;
  @ZRG_s_got_p40; @ZRG_s__ZN14__interception11real_memcpyE; @ZRG_AINSTANCE;
    @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s__ZN6__asanL17can_poison_memoryE;
    @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN6__asan11kHighMemEndE;
    @ZRG_s__ZN11__sanitizer14PageSizeCachedE;
  @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZRG_ATP88; @ZRG_ATSD; @rc; @ZHB; @c; @nf; @L; @lo; @F; @st; @m; @v;
    @K; @m'; @W]).
  intros until fj. cbv zeta.
  intros ST CEIL LO MI TP FR MC REG EXH STATS LSJ FJ AZF PUTEQ SBE HC MU MUX AUM NF NFA MFA MFAM
         SP1 SP2 SP3 CX0 CX1 T0 T1 TCX SCX TSP RIMG RSTK RCTX RT RRI RFJ CXI TIC KONT. band_lin.
  box TCX. box SCX. box TSP.
  pose proof MC as MC0. destruct MC0 as (PC & RC & TI & TK & T88 & TSD & CT & ISB & IREL & ISE & IPRE).
  unfold AIMG_HI, K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in *.
  change (2^37) with 137438953472 in *.
  word_range sp SPR.
  pose proof (size_of_class_pos c ltac:(unfold K_NUM_CLASSES; exact HC)) as [SZ SZ32].
  set (S := size_of_class c) in *.
  set (mu1 := c_mapped_user (get_cls st1 c)) in *. set (au := c_allocated_user (get_cls st1 c)) in *.
  set (nf := c_num_freed (get_cls st1 c)) in *. set (mfa := c_mapped_free_array (get_cls st1 c)) in *.
  assert (RIE : aregion_info L c = al_space_beg L + 137438953472 + c * 128) by (unfold aregion_info, K_SPACE_SIZE, ARI_STRIDE; change (2^37) with 137438953472; reflexivity).
  assert (RBE : aregion L c = al_space_beg L + c * 4294967296) by (unfold aregion, K_REGION; change (2^32) with 4294967296; reflexivity).
  assert (FAE : afreearr L c = al_space_beg L + c * 4294967296 + 3758096384) by (unfold afreearr, aregion, K_REGION, K_FREEARR_OFF; change (2^32) with 4294967296; reflexivity).
  rewrite RIE in REG, EXH, RRI |- *. rewrite RBE. rewrite FAE in FJ, AZF, RFJ.
  set (ncnt := (mu1 - au) / S).
  assert (NC : 0 <= ncnt /\ ncnt * S <= mu1 - au /\ S * nf <= au /\ 4 * (nf + ncnt) <= 469762048).
  { subst ncnt. zrg_clear ltac:(clear -MU MUX SZ NF NFA AUM). Z.div_mod_to_equations. nia. }
  destruct NC as (NC0 & NC1 & NC2 & NC3).
  pose proof (munch_refl [(bv_unsigned sp - POPULATE_STACK, bv_unsigned sp)]%Z m1) as MUN.
  pose proof (wmono_refl segs m1) as WM.
  step.
  zstep.
  step.
  setreg 19 (Z_to_bv 64 ncnt) ltac:(subst ncnt; symmetry; apply m_divu_lit; zrg_clear ltac:(clear -MU MUX SZ); lia).
  zstep. step. step. step.
  step.
  apply evtF_done. unfold pop_after. cbv zeta. fold S. fold mu1 au nf. fold ncnt.
  name_sp sp (-64).
  eapply ZH_ensure_spec with (lo := lo) (L := L).
  all: try lazymatch goal with
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- AIMG_HI <= al_ctx _ => assumption
       | |- stk _ _ _ _ => rewrite Hsp; eassumption
       | |- ATOP <= _ => atop_facts; exact CEIL
       | |- _ <= bv_unsigned _ - _ => rewrite Hsp; zrg_clear ltac:(clear -LO); lia
       | |- mem_inv _ _ => assumption
       | |- m3_cells _ _ => exact MC
       | |- rw_cells _ _ (aregion_info _ _ + 16) _ => rewrite RIE; exact REG
       | |- u64arr _ _ _ _ => exact STATS
       | |- length _ = _ => exact LSJ
       | |- azero _ _ _ => rewrite FAE; exact AZF
       | |- rng_aimg _ => exact RIMG
       | |- rng _ _ (bv_unsigned _ - _) => rewrite Hsp; solve_rng
       | |- rng _ (aregion_info _ _) _ => rewrite RIE; exact RRI
       | |- rng _ _ _ => first [assumption | solve_rng]
       | |- @eq word _ _ => first [reflexivity | exact TP | rewrite ?RIE, ?RBE; reflexivity]
       | |- a_space_beg _ = _ => exact SBE
       | |- boxed _ => assumption
       | |- _ \/ _ => first [ub TCX; exact Y | ub SCX; exact Y | ub TSP; exact Y]
       end.
  all: try (unfold K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN; change (2^37) with 137438953472;
            clear KONT; fold mfa; lia).
  intros st2 RNG' m2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' ER.
  unfold ensure_ret, K_FREEARR_MAX, K_FREEARR_MAP in ER. cbv zeta in ER. fold mfa nf au mu1 in ER. rewrite FAE, RIE in ER.
  destruct ER as (FPLE & new & sj' & DISJ & NEWB & NEWM & NEWMOD & MU2 & WM2 & MI2 & ST2 & REG2 & STATS2 & LSJ2 & AZ2 & MC2).
  box DISJ. unname_sp.
  apply (rng_fp_le _ _ _ _ FPLE) in RIMG. apply (rng_fp_le _ _ _ _ FPLE) in RSTK. apply (rng_fp_le _ _ _ _ FPLE) in RCTX.
  apply (rng_fp_le _ _ _ _ FPLE) in RT. apply (rng_fp_le _ _ _ _ FPLE) in RRI. apply (rng_fp_le _ _ _ _ FPLE) in RFJ.
  assert (SHF : 0x2008fff7000 <= shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa)
                /\ shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa) + shlen (new - mfa) <= 0x10007fff8000).
  { rewrite shad_div, shlen_div. unfold ASHOFF. zrg_clear ltac:(clear -SP1 SP2 HC MFA NF NEWB NEWM). Z.div_mod_to_equations. lia. }
  destruct SHF as [SHF1 SHF2].
  xport FR MU2 WM2 ltac:(zrg_clear ltac:(clear -SPR CEIL LO SHF1 SHF2 SP1 SP2 HC MFA NF NEWB NEWM T0 T1); lia).
  xport EXH MU2 WM2 ltac:(ub TSP; zrg_clear ltac:(clear -SPR CEIL LO SHF1 SHF2 SP1 SP2 HC MFA NF NEWB NEWM T0 T1 Y); lia).
  xport FJ MU2 WM2 ltac:(ub TSP; zrg_clear ltac:(clear -SPR CEIL LO SHF1 SHF2 SP1 SP2 HC MFA NF NEWB NEWM T0 T1 Y); lia).
  clear ST MI STATS LSJ REG AZF.
  pose proof MC2 as MC0. destruct MC0 as (PC2 & RC2 & TI2 & TK2 & T882 & TSD2 & CT2 & ISB2 & IREL2 & ISE2 & IPRE2). idtac.
  clear TI TK T88 TSD CT ISB IREL ISE IPRE PC RC.
  assert (FALL : junk_at m2 (al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf) (4 * ncnt + (new - 4 * nf - 4 * ncnt))).
  { replace (4 * ncnt + (new - 4 * nf - 4 * ncnt)) with (new - 4 * nf) by (clear; lia).
    with_box DISJ ltac:(destruct DX as [(LE & Enew & _ & _)|(LT & Enew & _ & ZNEW & _)];
      [ exists fj; rewrite Enew; exact FJ
      | eexists;
        replace (al_space_beg L + c * 4294967296 + 3758096384 + mfa)
           with (al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf + Z.of_nat (Z.to_nat (mfa - 4 * nf))) in ZNEW by (zrg_clear ltac:(clear -MFA NF); lia);
        pose proof (ZH_cb_app m2 _ _ _ _ _ FJ ZNEW) as CA;
        replace (Z.to_nat (mfa - 4 * nf) + Z.to_nat (new - mfa))%nat with (Z.to_nat (new - 4 * nf)) in CA by (zrg_clear ltac:(clear -MFA NF NEWM); lia);
        exact CA ]). }
  destruct (ZH_junk_split m2 _ _ _ FALL ltac:(zrg_clear ltac:(clear -NC0); lia) ltac:(zrg_clear ltac:(clear -NEWB); lia)) as [[bsw FW] JR]. clear FALL.
  pose proof (u8arr_of_rw_cells segs m2 _ _ _ FW) as U8.
  assert (LBS : length bsw = (4 * Z.to_nat ncnt)%nat).
  { destruct FW as [[WF _] _]. cbn in WF. zrg_clear ltac:(clear -WF NC0). lia. }
  destruct (u32arr_of_u8arr segs m2 _ bsw (Z.to_nat ncnt) U8 LBS) as (ws & LWS & _ & AR). clear U8 FW LBS bsw.
  cbn [negb]. 
  ret_norm2.
  iprefix.
  step. if_lit.
  step.
  lazymatch goal with |- evtF _ _ ?P _ =>
  assert (FIN : forall m3 (s1y a0y a1y a2y a4y a5y : word),
    munch [(al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf, al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf + 4 * ncnt)]%Z m2 m3 ->
    wmono segs m2 m3 -> mem_inv segs m3 ->
    u32arr segs m3 (al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf) (fvals au S (Z.to_nat ncnt)) ->
    evtF segs RNG' P
      (MS (mkR (Z_to_bv 64 (za + 0x194)) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2'
               (Z_to_bv 64 (al_space_beg L + 137438953472 + c * 128)) s1y a0y a1y a2y (Z_to_bv 64 au) a4y a5y a6' a7'
               (Z_to_bv 64 (al_space_beg L + c * 4294967296)) (Z_to_bv 64 ncnt) (Z_to_bv 64 (mu1 - au)) (Z_to_bv 64 S)
               s6x s7 s8 s9 s10 s11 t3' t4' t5' t6') F (Z_to_bv 64 (za + 0x1dc)) fc None m3 (seg_rom segs)))
  end.
  { intros m3 s1y a0y a1y a2y a4y a5y MU3x WM3 MI3 AR3.
    xport FR MU3x WM3 ltac:(zrg_clear ltac:(clear -SPR CEIL LO SP1 SP2 HC MFA NF NEWB NEWM NC0); lia).
    xport EXH MU3x WM3 ltac:(zrg_clear ltac:(clear -SPR CEIL LO SP1 SP2 HC MFA NF NEWB NEWM NC0); lia).
    xport REG2 MU3x WM3 ltac:(zrg_clear ltac:(clear -SPR CEIL LO SP1 SP2 HC MFA NF NEWB NEWM NC0); lia).
    xport STATS2 MU3x WM3 ltac:(rewrite LSJ2; ub TSP; zrg_clear ltac:(clear -SPR CEIL LO SP1 SP2 HC MFA NF NEWB NEWM NC0 T0 T1 Y); lia).
    pose proof (stk_transport_disjoint segs _ m2 m3 _ _ ST2 MU3x WM3 ltac:(cbn [disjoint_from]; zrg_clear ltac:(clear -SPR CEIL LO SP1 SP2 HC MFA NF NEWB NEWM NC0); lia)) as ST3.
    clear ST2.
    assert (MU3 : munch [(al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf, al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf + 4 * ncnt);
                         (al_space_beg L + 137438953472 + c * 128 + 16, al_space_beg L + 137438953472 + c * 128 + 56);
                         (al_space_beg L + 137438953472 + c * 128 + 68, al_space_beg L + 137438953472 + c * 128 + 69)]%Z m2 m3).
    { eapply munch_weaken; [| exact MU3x]. unfold sub_fp; cbn [outside]; zrg_clear ltac:(clear -NEWB NC0); intros x Hx; lia. }
    clear MU3x.
    step.
    zstep.
    step.
    zstep. zstep.
    snapshot [(al_space_beg L + 137438953472 + c * 128 + 16, al_space_beg L + 137438953472 + c * 128 + 56);
              (al_space_beg L + 137438953472 + c * 128 + 68, al_space_beg L + 137438953472 + c * 128 + 69)]%Z MUf WMf.
    box STATS2. box AR3.
    step. step.
    step. if_cases K3; zify_cond K3. { exfalso. zrg_clear ltac:(clear -K3 NC1 NC0 MU MUX SZ). rewrite ?unsigned_lit in K3 by lia. lia. }
    step. step. step. if_lit.
    step.
    step. step.
    do 10 step.
    carry STATS2 MUf WMf ltac:(rewrite LSJ2; ub TSP; zrg_clear ltac:(clear -SPR CEIL LO SP1 SP2 HC T0 T1 Y); lia).
    carry AR3 MUf WMf ltac:(rewrite fvals_length; zrg_clear ltac:(clear -SPR CEIL LO SP1 SP2 HC MFA NF NEWB NEWM NC0); lia).
    lazymatch goal with FRM : rw_cells segs ?mm (bv_unsigned sp + -64) _, STK : stk segs _ lo _ |- _ => release_frame FRM STK (bv_unsigned sp) end.
    rename MU3 into MU24. clear MUf. rename WM3 into WM24. clear WMf.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m4 _) =>
    assert (MU14 : munch [(bv_unsigned sp - POPULATE_STACK, bv_unsigned sp);
            (al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf, al_space_beg L + c * 4294967296 + 3758096384 + new);
            (shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa), shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa) + shlen (new - mfa));
            (al_t L + 2800, al_t L + 3168);
            (al_space_beg L + 137438953472 + c * 128 + 16, al_space_beg L + 137438953472 + c * 128 + 56);
            (al_space_beg L + 137438953472 + c * 128 + 68, al_space_beg L + 137438953472 + c * 128 + 69)]%Z m1 m4);
    [ eapply munch_trans; [eapply munch_weaken; [| exact MU2] | eapply munch_weaken; [| exact MU24]]; unfold sub_fp; cbn [outside]; zrg_clear ltac:(clear -NEWB NC0 MFA NF); intros x Hx; lia |]
    end.
    pose proof (wmono_trans _ _ _ _ WM2 WM24) as WM14.
    assert (W24OK : Forall (fun iv => (AIMG_HI <= fst iv \/ snd iv <= AIMG_LO) /\ (snd iv <= al_ctx L + 152 \/ al_ctx L + 160 <= fst iv))
       [(al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf, al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf + 4 * ncnt);
        (al_space_beg L + 137438953472 + c * 128 + 16, al_space_beg L + 137438953472 + c * 128 + 56);
        (al_space_beg L + 137438953472 + c * 128 + 68, al_space_beg L + 137438953472 + c * 128 + 69)]%Z).
    { ub SCX. unfold AIMG_HI, AIMG_LO. do 3 (apply Forall_cons; [cbn [fst snd]; zrg_clear ltac:(clear -CEIL LO CX0 CX1 SP1 SP2 HC MFA NF NEWB NC0 Y); lia |]). apply Forall_nil. }
    assert (ST2EQ : put_cls c (cls_set_allocated_user (c_allocated_user (get_cls st2 c) + ncnt * S) (cls_set_num_freed (nf + ncnt) (get_cls st2 c))) st2
                    = put_cls c (mkAClass mu1 (au + ncnt * S) (nf + ncnt) new (c_count (get_cls st1 c))) st).
    { with_box DISJ ltac:(destruct DX as [(LE & Enew & Est2 & _)|(LT & Enew & Est2 & _)]; rewrite Est2;
        [ rewrite PUTEQ, aclass_eta1, Enew; reflexivity
        | rewrite get_cls_put_cls_eq, put_cls_put_cls, PUTEQ, aclass_eta2; reflexivity ]). }
    apply evtF_done. rewrite ST2EQ. eapply KONT.
    unfold tail_ret, K_FREEARR_MAX, K_FREEARR_MAP. cbv zeta. fold S mu1 au nf mfa. fold ncnt. rewrite FAE, RIE.
    split; [exact FPLE|]. exists new, sj'.
    split. { with_box DISJ ltac:(destruct DX as [(LE & Enew & _ & Erng)|(LT & Enew & _ & _ & FILL & GR1 & GR2 & BW)];
             [ left; split; [exact LE| split; [exact Enew| exact Erng]]
             | right; split; [exact LT|]; split; [exact Enew|]; split; [| split; [exact GR1| split; [exact GR2| exact BW]]];
               eapply ZH_fill_frame; [exact FILL | exact MU24 | exact WM24 |];
               intros _; cbn [disjoint_from]; zrg_clear ltac:(clear -SHF1 SHF2 SP1 SP2 HC NF MFA); lia ]). }
    split; [exact NEWB|]. split; [exact NEWM|]. split; [exact NEWMOD|].
    split; [exact AR3|].
    split. { replace (al_space_beg L + c * 4294967296 + 3758096384 + 4 * (nf + ncnt)) with (al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf + 4 * ncnt) by (clear; lia).
             replace (new - 4 * (nf + ncnt)) with (new - 4 * nf - 4 * ncnt) by (clear; lia).
             eapply ZH_junk_frame; [exact JR | exact MU24 | exact WM24 |]. intros _; cbn [disjoint_from]; zrg_clear ltac:(clear -SP1 SP2 HC NF MFA NEWB NC0); lia. }
    split; [reflexivity|].
    split; [exact MU14|]. split; [exact WM14|]. split; [assumption|]. split; [assumption|].
    split; [assumption|]. split; [assumption|]. split; [exact STATS2|]. split; [exact LSJ2|].
    split. { eapply ZH_azero_frame; [exact AZ2 | exact MU24 | exact WM24 |]. intros _; cbn [disjoint_from].
             assert (SHT : 0x2008fff7000 <= shad (al_space_beg L + c * 4294967296 + 3758096384 + new)
                        /\ shad (al_space_beg L + c * 4294967296 + 3758096384 + new) + shlen (536870912 - new) <= 0x10007fff8000).
             { rewrite shad_div, shlen_div. unfold ASHOFF. zrg_clear ltac:(clear -SP1 SP2 HC MFA NF NEWB NEWM). Z.div_mod_to_equations. lia. }
             zrg_clear ltac:(clear -SHT SP1 SP2 HC NF MFA). lia. }
    eapply ZH_m3_cells_frame; [exact MC2 | exact MU24 | exact WM24 | exact W24OK]. }
  step. if_cases K2; zify_cond K2.
  { assert (NC00 : ncnt = 0) by (subst ncnt; rewrite ?unsigned_lit in K2 by (zrg_clear ltac:(clear -MU MUX SZ); lia); apply Z.div_small; zrg_clear ltac:(clear -K2 MU); lia).
    rewrite NC00 in FIN |- *.
    eapply FIN; [ | apply wmono_refl | exact MI2 |].
    - replace (al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf + 4 * 0) with (al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf) by (clear; lia). apply munch_refl.
    - apply u32arr_nil; zrg_clear ltac:(clear -SP1 SP2 HC NF MFA); lia. }
  assert (NCP : 0 < ncnt) by (subst ncnt; rewrite ?unsigned_lit in K2 by (zrg_clear ltac:(clear -MU MUX SZ); lia); apply Z.div_str_pos; zrg_clear ltac:(clear -K2 SZ); lia).
  step. step. zstep. zstep. zstep. zstep. step.
  setreg 11 (Z_to_bv 64 (al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf + 4 * ncnt)) ltac:(apply Z_to_bv_eqm; rewrite ?Z.shiftl_mul_pow2 by lia; zrg_clear ltac:(clear -NC0 NF); Z.div_mod_to_equations; lia).
  setreg 12 (Z_to_bv 64 (au + 0 * S)) ltac:(f_equal; clear; lia).
  eapply evtF_cut.
  { eapply (fill_loop_spec RNG' _ 0 ncnt _ au S ws); try reflexivity.
    - zrg_clear ltac:(clear -NCP); lia.
    - rewrite LWS; clear; lia.
    - cbn [Z.to_nat fvals seq map rev]. rewrite app_nil_r. exact AR.
    - exact MI2.
    - zrg_clear ltac:(clear -MU); lia.
    - zrg_clear ltac:(clear -SZ); lia.
    - zrg_clear ltac:(clear -NC1 MU MUX SP1 SP2 HC); lia.
    - zrg_clear ltac:(clear -SP1 NF HC); lia.
    - zrg_clear ltac:(clear -SP1 SP2 HC NF NEWB NC0); lia.
    - intros kk Hkk. assert (M4 : exists q, mfa = 4 * q) by (exists (mfa / 4); zrg_clear ltac:(clear -MFAM); Z.div_mod_to_equations; lia). destruct M4 as [q Hq].
      with_box DISJ ltac:(destruct DX as [(LE & Enew & _ & _)|(LT & Enew & _ & _ & _ & GR1 & _)];
        [ eapply rng_sub'; [exact RFJ|]; zrg_clear ltac:(clear -Hkk LE MFA NF NC0); lia
        | destruct (Z_lt_le_dec (4 * nf + 4 * kk + 3) mfa) as [LO4|HI4];
          [ eapply rng_sub'; [exact RFJ|]; zrg_clear ltac:(clear -Hkk LO4 MFA NF NC0); lia
          | eapply rng_sub'; [exact GR1|]; zrg_clear ltac:(clear -Hkk HI4 MFA NF NC0 NEWB Hq); lia ] ]). }
  cbv beta. intros ms' (a4y & a5y & m3 & -> & MU3 & WM3 & MI3 & AR3).
  replace (Z_to_bv 64 (au + 0 * S)) with (Z_to_bv 64 au : word) by (f_equal; clear; lia).
  eapply FIN; [exact MU3 | exact WM3 | exact MI3 | exact AR3].
Qed.
Definition populate_ret (L : alayout) (RNG : footprint) (sp : word) (st : astate) (c req lo : Z) (sj : list word) (m : amem)
    (st2 : astate) (RNG' : footprint) (m' : amem) : Prop :=
  let r := get_cls st c in let S := size_of_class c in
  let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  fp_le RNG RNG' /\
  exists mu' mfa' ncnt sj' (stm' : word),
     (   (au + req * S <= mu /\ mu' = mu)
      \/ ((mu < au + req * S /\ mu' + 64 <= UWIN) /\ mu' = mu + rup (au + req * S - mu) K_USER_MAP
          /\ rw_cells segs m' (RB + mu) [CB (Z.to_nat (mu' - mu)) (repeat (Z_to_bv 8 0) (Z.to_nat (mu' - mu)))]
          /\ fill_at m' (shad (RB + mu)) (shlen (mu' - mu)) 0xfa
          /\ rng RNG' (RB + mu) (mu' - mu) /\ rng RNG' (shad (RB + mu)) (shlen (mu' - mu)) /\ fp_bw RNG'))
  /\ mu <= mu' <= K_FREEARR_OFF /\ mu' mod K_USER_MAP = 0
  /\ ncnt = (mu' - au) / S /\ 0 <= ncnt
  /\ (   (4 * (nf + ncnt) <= mfa /\ mfa' = mfa)
      \/ (mfa < 4 * (nf + ncnt) /\ mfa' = rup (4 * (nf + ncnt)) K_FREEARR_MAP
          /\ fill_at m' (shad (FA + mfa)) (shlen (mfa' - mfa)) 0xfa
          /\ rng RNG' (FA + mfa) (mfa' - mfa) /\ rng RNG' (shad (FA + mfa)) (shlen (mfa' - mfa)) /\ fp_bw RNG'))
  /\ 4 * (nf + ncnt) <= mfa' <= K_FREEARR_MAX /\ mfa <= mfa' /\ mfa' mod K_FREEARR_MAP = 0
  /\ u32arr segs m' (FA + 4 * nf) (fvals au S (Z.to_nat ncnt))
  /\ junk_at m' (FA + 4 * (nf + ncnt)) (mfa' - 4 * (nf + ncnt))
  /\ st2 = put_cls c (mkAClass mu' (au + ncnt * S) (nf + ncnt) mfa' (c_count r)) st
  /\ munch [(bv_unsigned sp - POPULATE_STACK, bv_unsigned sp);
            (RB + mu, RB + mu'); (shad (RB + mu), shad (RB + mu) + shlen (mu' - mu));
            (FA + 4 * nf, FA + mfa'); (shad (FA + mfa), shad (FA + mfa) + shlen (mfa' - mfa));
            (al_t L + 2792, al_t L + 2800); (al_t L + 2800, al_t L + 3168);
            (RI + 16, RI + 56); (RI + 68, RI + 69)]%Z m m'
  /\ wmono segs m m' /\ mem_inv segs m' /\ stk segs m' lo (bv_unsigned sp)
  /\ rw_cells segs m' (RI + 16)
       [C8 (Z_to_bv 64 (nf + ncnt)); C8 (Z_to_bv 64 mfa'); C8 (Z_to_bv 64 (au + ncnt * S)); C8 (Z_to_bv 64 0);
        C8 (Z_to_bv 64 mu'); C8 (Z_to_bv 64 0)]
  /\ rw_cells segs m' (RI + 68) [C1 (Z_to_bv 8 0)]
  /\ u64arr segs m' (al_t L + 2800) sj' /\ length sj' = 46%nat
  /\ rw_cells segs m' (al_t L + 2792) [C8 stm']
  /\ azero m' (shad (RB + mu')) (shlen (K_FREEARR_OFF - mu'))
  /\ azero m' (shad (FA + mfa')) (shlen (K_FREEARR_MAX - mfa'))
  /\ m3_cells L m'.
Lemma pop_map_spec : forall RNG {R} (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (rav sp gp tp t0 t1 t2 s0v s1v a6 a7 s2v s3v s4v s5v s6v s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (rax a1x a2x a3x a4x a5x s6x : word)
    (F : bvmap 5 word) fc (m1 : amem) (L : alayout) (st : astate) (c req lo : Z) (sj : list word) (stm : word) (fj : list byte),
  let r := get_cls st c in let S := size_of_class c in
  let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  stk segs m1 lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - POPULATE_STACK ->
  mem_inv segs m1 -> tp = Z_to_bv 64 (ATP88 + 0x58) ->
  rw_cells segs m1 (bv_unsigned sp + -64) [C8 s6v; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  m3_cells L m1 ->
  rw_cells segs m1 (RI + 16)
     [C8 (Z_to_bv 64 nf); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 au); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu); C8 (Z_to_bv 64 0)] ->
  rw_cells segs m1 (RI + 68) [C1 (Z_to_bv 8 0)] ->
  u64arr segs m1 (al_t L + 2800) sj -> length sj = 46%nat ->
  rw_cells segs m1 (al_t L + 2792) [C8 stm] ->
  rw_cells segs m1 (FA + 4 * nf) [CB (Z.to_nat (mfa - 4 * nf)) fj] ->
  azero m1 (shad (RB + mu)) (shlen (K_FREEARR_OFF - mu)) ->
  azero m1 (shad (FA + mfa)) (shlen (K_FREEARR_MAX - mfa)) ->
  a_space_beg st = al_space_beg L -> 1 <= c < K_NUM_CLASSES ->
  0 <= au <= mu -> mu <= K_FREEARR_OFF -> mu mod K_USER_MAP = 0 -> au mod S = 0 ->
  0 <= nf -> nf <= au / S -> 4 * nf <= mfa <= K_FREEARR_MAX -> mfa mod K_FREEARR_MAP = 0 ->
  0 <= req < 2^31 -> mu < au + req * S ->
  0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP -> al_space_beg L mod K_ALIGN = 0 ->
  sclr (al_ctx L) 65536 -> al_ctx L + 4096 <= ATOP -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP -> al_t L mod 4096 = 0 ->
  (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L) ->
  (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L) ->
  (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG (al_t L) 4096 -> rng RNG RI 128 ->
  rng RNG (FA + 4 * nf) (mfa - 4 * nf) ->
  AIMG_HI <= al_ctx L ->
  iclr (al_t L) 4096 ->
  (forall st2 RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      populate_ret L RNG sp st c req lo sj m1 st2 RNG' m' ->
      implS segs RNG' (aembed ATOP (k st2 true)) (epostF Q)
            (MS (mkR rav sp gp tp t0' t1' t2' s0v s1v (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2v s3v s4v s5v s6v s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc rav) fc None m' (seg_rom segs))) ->
  evtF segs RNG (fun ms' => implS segs RNG (aembed ATOP (populate_free_array st c req k)) (epostF Q) ms')
    (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RI) (Z_to_bv 64 (al_t L + 2768)) (Z_to_bv 64 AINSTANCE)
             a1x a2x a3x a4x a5x a6 a7
             (Z_to_bv 64 RB) (Z_to_bv 64 (au + req * S)) (Z_to_bv 64 mu) (Z_to_bv 64 S) s6x s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0xa0)) fc None m1 (seg_rom segs)).
Proof using segs za d_264 s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc s__ZN6__asan12PoisonShadowEmmh
  s__ZN6__asan21GetCurrentThreadStatsEv
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm
  s__ZN11__sanitizer17MonotonicNanoTimeEv d_664 d_668 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_692 d_732
  s__ZN11__sanitizer6PrintfEPKcz d_780 d_848 s_memcpy s_memset s_got_p40 s__ZN14__interception11real_memcpyE AINSTANCE
    s__ZN6__asan28asan_flags_dont_use_directlyE s__ZN6__asanL17can_poison_memoryE s___asan_shadow_memory_dynamic_address
    s__ZN6__asan11kHighMemEndE
  s__ZN11__sanitizer14PageSizeCachedE s__ZN11__sanitizer21common_flags_dont_useE ATP88 ATSD ZCA ZOK ZRG_d_264
    ZRG_s_memcpy ZRG_s_memset ZRG_s_got_p40 ZRG_s__ZN14__interception11real_memcpyE ZRG_AINSTANCE
  ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE ZRG_s__ZN6__asanL17can_poison_memoryE
    ZRG_s___asan_shadow_memory_dynamic_address ZRG_s__ZN6__asan11kHighMemEndE ZRG_s__ZN11__sanitizer14PageSizeCachedE
    ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZRG_ATP88 ZRG_ATSD rc ZHB.
  ltac2:(PinC.pin_clear [@segs; @za; @d_264; @s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc;
  @s__ZN6__asan12PoisonShadowEmmh; @s__ZN6__asan21GetCurrentThreadStatsEv;
  @s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm;
  @s__ZN11__sanitizer17MonotonicNanoTimeEv; @d_664; @d_668; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_692; @d_732;
  @s__ZN11__sanitizer6PrintfEPKcz; @d_780; @d_848; @s_memcpy; @s_memset; @s_got_p40;
    @s__ZN14__interception11real_memcpyE; @AINSTANCE; @s__ZN6__asan28asan_flags_dont_use_directlyE;
  @s__ZN6__asanL17can_poison_memoryE; @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE;
    @s__ZN11__sanitizer14PageSizeCachedE; @s__ZN11__sanitizer21common_flags_dont_useE; @ATP88; @ATSD; @ZCA; @ZOK;
    @ZRG_d_264; @ZRG_s_memcpy; @ZRG_s_memset;
  @ZRG_s_got_p40; @ZRG_s__ZN14__interception11real_memcpyE; @ZRG_AINSTANCE;
    @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s__ZN6__asanL17can_poison_memoryE;
    @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN6__asan11kHighMemEndE;
    @ZRG_s__ZN11__sanitizer14PageSizeCachedE;
  @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZRG_ATP88; @ZRG_ATSD; @rc; @ZHB; @c; @st; @nf; @L; @F; @addr; @size;
    @lo; @m; @v; @K; @m'; @W]).
  intros until fj. cbv zeta.
  intros ST CEIL LO MI TP FR MC REG EXH STATS LSJ STM FJ AZU AZF SBE HC MU MUX MUM AUM NF NFA MFA MFAM REQ LT
         SP1 SP2 SP3 CX0 CX1 T0 T1 TAL TCX SCX TSP RIMG RSTK RCTX RT RRI RFJ CXI TIC KONT. band_lin.
  pose proof T0 as TB. unfold sclr, KLS in TB.
  box TCX. box SCX. box TSP.
  pose proof MC as MC0. destruct MC0 as (PC & RC & TI & TK & T88 & TSD & CT & ISB & IREL & ISE & IPRE).
  unfold AIMG_HI, K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in *.
  change (2^37) with 137438953472 in *.
  word_range sp SPR.
  pose proof (size_of_class_pos c ltac:(unfold K_NUM_CLASSES; exact HC)) as [SZ SZ32].
  set (S := size_of_class c) in *.
  set (mu := c_mapped_user (get_cls st c)) in *. set (au := c_allocated_user (get_cls st c)) in *.
  set (nf := c_num_freed (get_cls st c)) in *. set (mfa := c_mapped_free_array (get_cls st c)) in *.
  assert (RIE : aregion_info L c = al_space_beg L + 137438953472 + c * 128) by (unfold aregion_info, K_SPACE_SIZE, ARI_STRIDE; change (2^37) with 137438953472; reflexivity).
  assert (RBE : aregion L c = al_space_beg L + c * 4294967296) by (unfold aregion, K_REGION; change (2^32) with 4294967296; reflexivity).
  assert (FAE : afreearr L c = al_space_beg L + c * 4294967296 + 3758096384) by (unfold afreearr, aregion, K_REGION, K_FREEARR_OFF; change (2^32) with 4294967296; reflexivity).
  rewrite RIE in REG, EXH, RRI |- *. rewrite RBE in AZU |- *. rewrite FAE in FJ, AZF, RFJ.
  set (total := au + req * S) in *.
  assert (TOT : mu < total < 2^48) by (subst total; zrg_clear ltac:(clear -LT MU MUX REQ SZ); nia).
  pose proof (rup18_facts (total - mu) ltac:(zrg_clear ltac:(clear -TOT); lia)) as (RU1 & RU2 & RU3).
  set (ums := rup (total - mu) 262144) in *.
  pose proof (munch_refl [(bv_unsigned sp - POPULATE_STACK, bv_unsigned sp)]%Z m1) as MUN.
  pose proof (wmono_refl segs m1) as WM.
  lazymatch goal with |- evtF _ _ ?P _ =>
  assert (JOIN : forall a1z : word,
    evtF segs RNG P
      (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 (al_space_beg L + 137438953472 + c * 128))
               (Z_to_bv 64 (al_t L + 2768)) (Z_to_bv 64 AINSTANCE) a1z a2x a3x a4x a5x a6 a7
               (Z_to_bv 64 (al_space_beg L + c * 4294967296)) (Z_to_bv 64 total) (Z_to_bv 64 mu) (Z_to_bv 64 S) s6x s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (za + 0xa4)) fc None m1 (seg_rom segs)))
  end.
  2:{ step. if_cases KZ; zify_cond KZ.
      - step. step. if_lit.
        step. step.
        rewrite ?unsigned_lit in KZ by (zrg_clear ltac:(clear -MU MUX); lia). rewrite <- KZ. apply JOIN.
      - apply JOIN. }
  intros a1z.
  zstep. zstep. zstep. zstep. zstep.
  step.
  zstep.
  setreg 19 (Z_to_bv 64 ums)
    ltac:(f_equal; rewrite zb_lxor_ones by (zrg_clear ltac:(clear -MU MUX); lia);
          pose proof (Z.mod_pos_bound (total + (18446744073709551615 - mu)) 18446744073709551616 ltac:(clear; lia)) as B;
          rewrite land_align2p18 by exact B; subst ums; unfold rup; zrg_clear ltac:(clear -TOT MU B); Z.div_mod_to_equations; lia).
  step. zstep. zstep. zstep. zstep.
  step. if_cases KX; zify_cond KX.
  {
    apply evtF_done. rewrite populate_unfold. cbv zeta. unfold K_FREEARR_OFF, K_USER_MAP. fold S mu au. fold total. fold ums.
    replace (total <=? mu) with false by (symmetry; apply Z.leb_gt; zrg_clear ltac:(clear -TOT); lia).
    replace (3758096384 <? mu + ums) with true by (symmetry; apply Z.ltb_lt; rewrite ?unsigned_lit in KX by (zrg_clear ltac:(clear -MU MUX RU1 TOT); lia); zrg_clear ltac:(clear -KX MU RU1 TOT); lia).
    cbv beta iota. rewrite aembed_aundef_. apply implF_ret_unr. }
  assert (KX' : mu + ums <= 3758096384) by (rewrite ?unsigned_lit in KX by (zrg_clear ltac:(clear -MU MUX RU1 TOT); lia); zrg_clear ltac:(clear -KX MU RU1 TOT); lia). clear KX.
  lstep.
  zstep.
  setreg 20 (Z_to_bv 64 (al_space_beg L + c * 4294967296 + mu)) ltac:(f_equal; clear; lia).
  step. if_lit.
  step. zstep. step. step. step.
  step.
  apply evtF_done. rewrite populate_unfold. cbv zeta. unfold K_FREEARR_OFF, K_USER_MAP. fold S mu au. fold total. fold ums.
  replace (total <=? mu) with false by (symmetry; apply Z.leb_gt; zrg_clear ltac:(clear -TOT); lia).
  replace (3758096384 <? mu + ums) with false by (symmetry; apply Z.ltb_ge; exact KX').
  cbv beta iota.
  destruct (UWIN <? mu + ums + 64) eqn:KW; [rewrite aembed_aundef_; apply implF_ret_unr|]. apply Z.ltb_ge in KW.
  unfold ev. rewrite aembed_vis. cbn [aev_tree]. unfold PROT_RW, F_FIXED.
  unfold region_beg, K_REGION. change (2^32) with 4294967296. rewrite SBE.
  set (BEG := al_space_beg L + c * 4294967296 + mu) in *.
  assert (BEGF : BEG mod 4096 = 0 /\ 0x10007fff8000 <= BEG /\ BEG + ums <= al_space_beg L + c * 4294967296 + 3758096384 /\ ums mod 4096 = 0 /\ 0 < ums /\ BEG mod 8 = 0).
  { subst BEG. zrg_clear ltac:(clear -SP1 SP3 HC MU MUM KX' RU1 RU2 TOT). Z.div_mod_to_equations. lia. }
  destruct BEGF as (BG1 & BG2 & BG3 & BG4 & BG5 & BG8).
  name_sp sp (-64).
  eapply ZH_rmap_spec with (addr := BEG) (size := ums) (lo := lo).
  all: try lazymatch goal with
       | |- stk _ _ _ _ => rewrite Hsp; eassumption
       | |- ATOP <= _ => atop_facts; exact CEIL
       | |- _ <= bv_unsigned _ - _ => rewrite Hsp; zrg_clear ltac:(clear -LO); lia
       | |- mem_inv _ _ => assumption
       | |- rmap_cells _ => exact RC
       | |- rng_aimg _ => exact RIMG
       | |- rng _ _ (bv_unsigned _ - _) => rewrite Hsp; solve_rng
       | |- rng _ _ _ => solve_rng
       | |- @eq word _ _ => reflexivity
       | |- _ mod 4096 = 0 => assumption
       | |- 0 < _ => exact BG5
       end.
  all: try (unfold AIMG_HI; zrg_clear ltac:(clear -BG1 BG2 BG3 BG4 BG5 SP2 CEIL LO HC); rewrite ?unsigned_lit by lia; lia).
  {
    intros a RNG' ms' NE P1 P2. unfold fixed_answer_ok, is_err, TWO64.
    replace (2 ^ 64 - 4096 <? a) with false by (symmetry; apply Z.ltb_ge; zrg_clear ltac:(clear -P2 BG5); atop_facts; lia).
    replace (a =? BEG) with false by (symmetry; apply Z.eqb_neq; exact NE). cbn [negb orb]. rewrite aembed_aundef_. apply implF_ret_unr. }
  intros RNG' m2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' RP.
  destruct RP as (FPLE & _ & MU2 & WM2 & MI2 & ST2 & ZNEW & GR1 & GR2 & BW1 & RC2). unname_sp.
  apply (rng_fp_le _ _ _ _ FPLE) in RIMG. apply (rng_fp_le _ _ _ _ FPLE) in RSTK. apply (rng_fp_le _ _ _ _ FPLE) in RCTX.
  apply (rng_fp_le _ _ _ _ FPLE) in RT. apply (rng_fp_le _ _ _ _ FPLE) in RRI. apply (rng_fp_le _ _ _ _ FPLE) in RFJ.
  assert (SHB : 0x2008fff7000 <= shad BEG /\ shad BEG + shlen ums <= 0x10007fff8000 /\ 0 < shlen ums
                /\ shad BEG + shlen ums = shad (BEG + ums) /\ shad (BEG + ums) + shlen (3758096384 - (mu + ums)) <= 0x10007fff8000
                /\ shad BEG + shlen (3758096384 - mu) <= 0x10007fff8000).
  { rewrite !shad_div, !shlen_div. unfold ASHOFF. subst BEG. zrg_clear ltac:(clear -BG1 BG2 BG3 BG4 BG5 SP1 SP2 HC MU KX'). Z.div_mod_to_equations. lia. }
  destruct SHB as (SHB1 & SHB2 & SHB3 & SHB4 & SHB5 & SHB6).
  xport FR MU2 WM2 ltac:(zrg_clear ltac:(clear -SPR CEIL LO BG2 BG3 SP2 HC); lia).
  xport REG MU2 WM2 ltac:(zrg_clear ltac:(clear -SPR CEIL LO BG2 BG3 SP2 HC); lia).
  xport EXH MU2 WM2 ltac:(zrg_clear ltac:(clear -SPR CEIL LO BG2 BG3 SP2 HC); lia).
  xport STATS MU2 WM2 ltac:(rewrite LSJ; ub TSP; zrg_clear ltac:(clear -SPR CEIL LO BG2 BG3 SP2 HC T0 T1 MU Y TIC TB); subst BEG; lia).
  xport STM MU2 WM2 ltac:(ub TSP; zrg_clear ltac:(clear -SPR CEIL LO BG2 BG3 SP2 HC T0 T1 MU Y TIC TB); subst BEG; lia).
  xport FJ MU2 WM2 ltac:(zrg_clear ltac:(clear -SPR CEIL LO BG2 BG3 SP2 HC MFA NF); subst BEG; lia).
  assert (AZU2 : azero m2 (shad BEG) (shlen (3758096384 - mu))).
  { eapply ZH_azero_frame; [exact AZU | exact MU2 | exact WM2 |]. intros _; cbn [disjoint_from].
    zrg_clear ltac:(clear -SPR CEIL LO SHB6 BG2). lia. }
  assert (AZF2 : azero m2 (shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa)) (shlen (536870912 - mfa))).
  { eapply ZH_azero_frame; [exact AZF | exact MU2 | exact WM2 |]. intros _; cbn [disjoint_from].
    rewrite !shad_div, !shlen_div in *. unfold ASHOFF in *. zrg_clear ltac:(clear -SPR CEIL LO BG2 BG3 BG5 SP1 SP2 HC MFA NF). subst BEG. Z.div_mod_to_equations. lia. }
  clear ST MI.
  assert (MUW : munch [(bv_unsigned sp - POPULATE_STACK, bv_unsigned sp); (BEG, BEG + ums); (shad BEG, shad BEG + shlen ums);
                       (al_t L + 2792, al_t L + 2800); (al_t L + 2800, al_t L + 3168);
                       (al_space_beg L + 137438953472 + c * 128 + 16, al_space_beg L + 137438953472 + c * 128 + 56)]%Z m1 m2).
  { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; clear; intros x Hx; lia. }
  clear MU2 MUN.
  assert (WOK : Forall (fun iv => (AIMG_HI <= fst iv \/ snd iv <= AIMG_LO) /\ (snd iv <= al_ctx L + 152 \/ al_ctx L + 160 <= fst iv))
                [(bv_unsigned sp - POPULATE_STACK, bv_unsigned sp); (BEG, BEG + ums); (shad BEG, shad BEG + shlen ums);
                 (al_t L + 2792, al_t L + 2800); (al_t L + 2800, al_t L + 3168);
                 (al_space_beg L + 137438953472 + c * 128 + 16, al_space_beg L + 137438953472 + c * 128 + 56)]%Z).
  { ub SCX. ub TCX. unfold AIMG_HI, AIMG_LO.
    do 6 (apply Forall_cons; [cbn [fst snd]; zrg_clear ltac:(clear -SPR CEIL LO CX0 CX1 T0 T1 TIC SP1 SP2 HC MU BG2 BG3 SHB1 SHB2 SHB3 Y Y0 CXI TB); with_band CX0 ltac:(lia) |]). apply Forall_nil. }
  assert (MC2 : m3_cells L m2) by (eapply ZH_m3_cells_frame; [exact MC | exact MUW | exact WM2 | exact WOK]).
  clear TI TK T88 TSD CT ISB IREL ISE IPRE PC RC.
  pose proof MC2 as MC0. destruct MC0 as (PC & RC & TI & TK & T88 & TSD & CT & ISB & IREL & ISE & IPRE). idtac.
  unfold fixed_answer_ok, is_err, TWO64. rewrite Z.eqb_refl.
  replace (2 ^ 64 - 4096 <? BEG) with false by (symmetry; apply Z.ltb_ge; zrg_clear ltac:(clear -BG3 BG5 SP2 HC); lia). cbn [negb orb].
  ret_norm2.
  iprefix.
  step. if_cases K1; zify_cond K1. { exfalso. zrg_clear ltac:(clear -K1 BG2 BG3 SP2 HC). rewrite ?unsigned_lit in K1 by lia. lia. }
  step. step. if_cases K2; zify_cond K2. { exfalso. zrg_clear ltac:(clear -K2). lia. }
  step. step. step.
  pose proof (ZH_azero_cb m2 _ _ (shlen ums) AZU2 ltac:(rewrite !shlen_div; zrg_clear ltac:(clear -MU KX' RU1 TOT); Z.div_mod_to_equations; lia)) as SHCB.
  step. with_band CX0 ltac:(with_band T0 ltac:(call_sp (ZH_poison_shadow_spec RNG' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BEG ums 250 lo))).
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- poison_cells _ => exact PC
       | |- @eq word _ _ => reflexivity
       | |- rw_cells _ _ (shad _) _ => exact SHCB
       | |- rng _ (shad _) _ => exact GR2
       | |- rng _ _ _ => solve_rng
       end.
  all: try (atop_facts; zrg_clear ltac:(clear -BG1 BG2 BG3 BG4 BG5 BG8 SP2 CEIL LO HC); rewrite ?shlen_div; first [lia | Z.div_mod_to_equations; lia]).
  all: try (unfold ablk; right; unfold K_SPACE_SIZE in *; zrg_clear ltac:(clear -BG2 BG3 SP1 SP2 SP3 HC); lia).
  all: match goal with |- evtF _ _ _ _ => idtac | |- ?G => idtac "REM-POISON" G end.
  step. with_band T0 ltac:(call_sp (ZH_thread_stats_spec RNG' (al_ctx L) (al_t L) lo)).
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- @eq word _ _ => first [reflexivity | exact TP]
       | |- rw_cells _ _ _ _ => assumption
       | |- rng _ _ _ => solve_rng
       end.
  all: try (unfold AIMG_HI; zrg_clear ltac:(clear -CEIL LO CX0 CX1 T0 T1 CXI TIC TB); lia).
  aload STATS 9 (al_t L + 2800 + 72). aload STATS 10 (al_t L + 2800 + 80).
  zstep. zstep.
  snapshot [(al_t L + 2800, al_t L + 3168)]%Z MUs WMs.
  box CT. box REG. box ZNEW. box POST. box FR. box EXH. box STM. box FJ.
  astore STATS 9. astore STATS 10.
  carry CT MUs WMs ltac:(ub TCX; zrg_clear ltac:(clear -CX0 CX1 T0 T1 Y TIC CXI TB); lia).
  carry REG MUs WMs ltac:(ub TSP; zrg_clear ltac:(clear -HC T0 T1 SP1 SP2 Y TIC TB); lia).
  carry ZNEW MUs WMs ltac:(ub TSP; zrg_clear ltac:(clear -HC T0 T1 SP1 SP2 MU BG2 BG3 BG5 Y TIC TB); subst BEG; lia).
  carry POST MUs WMs ltac:(zrg_clear ltac:(clear -SHB1 SHB2 SHB3 T0 T1 TIC TB); with_band T0 lia).
  carry FR MUs WMs ltac:(zrg_clear ltac:(clear -SPR CEIL LO T0 T1 TIC TB); lia).
  carry EXH MUs WMs ltac:(ub TSP; zrg_clear ltac:(clear -HC T0 T1 SP1 SP2 Y TIC TB); lia).
  carry STM MUs WMs ltac:(clear; lia).
  carry FJ MUs WMs ltac:(ub TSP; zrg_clear ltac:(clear -HC T0 T1 SP1 SP2 MFA NF Y TIC TB); lia).
  clear MUs WMs.
  step. zstep.
  setreg 9 (Z_to_bv 64 (al_t L + 2792)) ltac:(f_equal; clear; lia).
  assert (AMO : amo_aligned AD (Z_to_bv 64 (al_t L + 2792)) = true) by (apply amo_alignedD_intro; [zrg_clear ltac:(clear -T0 T1 TIC TB); lia| zrg_clear ltac:(clear -TAL); Z.div_mod_to_equations; lia]).
  snapshot [(al_t L + 2792, al_t L + 2800)]%Z MUa WMa.
  box CT. box REG. box ZNEW. box POST. box FR. box EXH. box FJ. box STATS.
  amo_stepA AMO.
  carry CT MUa WMa ltac:(ub TCX; zrg_clear ltac:(clear -CX0 CX1 T0 T1 Y TIC CXI TB); lia).
  carry REG MUa WMa ltac:(ub TSP; zrg_clear ltac:(clear -HC T0 T1 SP1 SP2 Y TIC TB); lia).
  carry ZNEW MUa WMa ltac:(ub TSP; zrg_clear ltac:(clear -HC T0 T1 SP1 SP2 MU BG2 BG3 BG5 Y TIC TB); subst BEG; lia).
  carry POST MUa WMa ltac:(zrg_clear ltac:(clear -SHB1 SHB2 SHB3 T0 T1 TIC TB); with_band T0 lia).
  carry FR MUa WMa ltac:(zrg_clear ltac:(clear -SPR CEIL LO T0 T1 TIC TB); lia).
  carry EXH MUa WMa ltac:(ub TSP; zrg_clear ltac:(clear -HC T0 T1 SP1 SP2 Y TIC TB); lia).
  carry FJ MUa WMa ltac:(ub TSP; zrg_clear ltac:(clear -HC T0 T1 SP1 SP2 MFA NF Y TIC TB); lia).
  carry STATS MUa WMa ltac:(rewrite ?upd_length, LSJ; clear; lia).
  clear MUa WMa.
  step. step. zstep.
  snapshot [(al_space_beg L + 137438953472 + c * 128 + 16, al_space_beg L + 137438953472 + c * 128 + 56)]%Z MUr WMr.
  box CT. box ZNEW. box POST. box FR. box STM. box FJ. box STATS.
  step.
  carry CT MUr WMr ltac:(ub SCX; zrg_clear ltac:(clear -HC CX0 CX1 SP1 SP2 Y CXI); lia).
  carry ZNEW MUr WMr ltac:(zrg_clear ltac:(clear -HC SP1 SP2 MU BG2 BG3 BG5); subst BEG; lia).
  carry POST MUr WMr ltac:(zrg_clear ltac:(clear -SHB1 SHB2 SHB3 SP1 SP2 HC); lia).
  carry FR MUr WMr ltac:(zrg_clear ltac:(clear -SPR CEIL LO SP1 SP2 HC); lia).
  carry STM MUr WMr ltac:(ub TSP; zrg_clear ltac:(clear -HC T0 T1 SP1 SP2 Y TIC TB); lia).
  carry FJ MUr WMr ltac:(zrg_clear ltac:(clear -HC SP1 SP2 MFA NF); lia).
  carry STATS MUr WMr ltac:(rewrite ?upd_length, LSJ; ub TSP; zrg_clear ltac:(clear -HC T0 T1 SP1 SP2 Y TIC TB); lia).
  clear MUr WMr.
  set (st1 := put_cls c (cls_set_mapped_user (mu + ums) (get_cls st c)) st) in *.
  assert (GC : get_cls st1 c = cls_set_mapped_user (mu + ums) (get_cls st c)) by (apply get_cls_put_cls_eq).
  replace (Z_to_bv 64 (mu + ums)) with (Z_to_bv 64 (c_mapped_user (get_cls st1 c)) : word) by (rewrite GC; reflexivity).
  replace (Z_to_bv 64 au) with (Z_to_bv 64 (c_allocated_user (get_cls st1 c)) : word) by (rewrite GC; reflexivity).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (ZH_m3_cells_frame L m1 mm _ MC MUW WM2 WOK) as MC3 end.
  eapply pop_tail_spec with (lo := lo).
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption
       | |- implS _ _ _ _ _ => idtac
       | |- stk _ _ _ _ => eassumption
       | |- ATOP <= _ => atop_facts; exact CEIL
       | |- _ <= bv_unsigned _ - _ => zrg_clear ltac:(clear -LO); lia
       | |- mem_inv _ _ => assumption
       | |- m3_cells _ _ => exact MC3
       | |- rw_cells _ _ (bv_unsigned _ + _) _ => exact FR
       | |- rw_cells _ _ (aregion_info _ _ + 16) _ => rewrite RIE; by_GC GC; exact REG
       | |- rw_cells _ _ (aregion_info _ _ + 68) _ => rewrite RIE; exact EXH
       | |- rw_cells _ _ (afreearr _ _ + _) _ => rewrite FAE; by_GC GC; exact FJ
       | |- u64arr _ _ _ _ => exact STATS
       | |- length _ = _ => rewrite ?upd_length; exact LSJ
       | |- azero _ _ _ => rewrite FAE; by_GC GC; unfold K_FREEARR_MAX; eapply ZH_azero_frame; [exact AZF | exact MUW | exact WM2 |];
                            intros _; cbn [disjoint_from]; rewrite !shad_div, !shlen_div in *; unfold ASHOFF in *;
                            zrg_clear ltac:(clear -SPR CEIL LO BG2 BG3 BG5 SP1 SP2 HC MFA NF T0 TB MU TIC); subst BEG; Z.div_mod_to_equations; lia
       | |- (forall r', put_cls _ r' _ = put_cls _ r' _) => intros r'; apply put_cls_put_cls
       | |- a_space_beg _ = _ => exact SBE
       | |- rng_aimg _ => exact RIMG
       | |- rng _ _ (bv_unsigned _ - _) => exact RSTK
       | |- rng _ (aregion_info _ _) _ => rewrite RIE; exact RRI
       | |- rng _ (afreearr _ _ + _) _ => rewrite FAE; by_GC GC; exact RFJ
       | |- rng _ _ _ => solve_rng
       | |- @eq word _ _ => first [reflexivity | exact TP]
       | |- _ \/ _ => first [unboxed TCX | unboxed SCX | unboxed TSP]
       end.
  all: try (by_GC GC; unfold K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN; change (2^37) with 137438953472;
            clear KONT; fold S mu au nf mfa; first [assumption | zrg_clear ltac:(clear -MU MUX KX' RU1 TOT AUM NF NFA MFA MFAM HC SP1 SP2 SP3 CX0 CX1 T0 T1 TAL TIC CXI TB); lia]).
  intros st2 RNG'' m'' t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' TR.
  eapply KONT.
  unfold tail_ret in TR. rewrite GC in TR. cbn [c_mapped_user c_allocated_user c_num_freed c_mapped_free_array c_count cls_set_mapped_user] in TR.
  fold mu au nf mfa in TR. fold S in TR. rewrite FAE, RIE in TR. unfold K_FREEARR_MAX, K_FREEARR_MAP in TR.
  destruct TR as (FPLE2 & mfa' & sj'' & FDISJ & NEWB & NEWM & NEWMOD & AR & JR & ST2EQ & MUT & WMT & MIT & STT & REGT & EXHT & STATST & LSJT & AZT & MCT).
  box FDISJ.
  unfold populate_ret, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP. cbv zeta. fold S mu au nf mfa. rewrite FAE, RIE, RBE. fold total. fold ums. fold BEG.
  split; [eapply fp_le_trans; [exact FPLE | exact FPLE2]|].
  lazymatch type of STM with rw_cells _ _ _ [C8 ?w] => exists (mu + ums), mfa', ((mu + ums - au) / S), sj'', w end.
  replace (mu + ums - mu) with ums by (clear; lia).
  replace (al_space_beg L + c * 4294967296 + (mu + ums)) with (BEG + ums) by (subst BEG; clear; lia).
  assert (DJU : forall lo' hi', (hi' <= BEG \/ BEG + ums <= lo') -> (hi' <= shad BEG \/ shad BEG + shlen ums <= lo') ->
                 (hi' <= al_t L + 2792 \/ al_t L + 2800 <= lo') -> True) by (intros; exact I).
  assert (BW2 : fp_bw RNG'').
  { with_box FDISJ ltac:(destruct DX as [(_ & _ & Erng)|(_ & _ & _ & _ & _ & BWx)]; [rewrite Erng; exact BW1| exact BWx]). }
  split. { right. split; [split; [exact LT| exact KW]|]. split; [reflexivity|].
           split; [| split; [| split; [eapply rng_fp_le; [exact FPLE2| exact GR1] | split; [eapply rng_fp_le; [exact FPLE2| exact GR2]| exact BW2]]]].
           - eapply ZH_cells_frame; [exact ZNEW | exact MUT | exact WMT |].
             cbn [disjoint_from cells_size csize Nat.add]. rewrite ?Z2Nat.id by (zrg_clear ltac:(clear -BG5); lia).
             ub TSP. zrg_clear ltac:(clear -SPR CEIL LO BG2 BG3 BG5 SP1 SP2 HC MU MFA NF NEWB NEWM T0 T1 SHB1 SHB2 Y TIC TB). rewrite !shad_div, !shlen_div in *. unfold ASHOFF in *. subst BEG.
             Z.div_mod_to_equations. d1_flat. repeat split; lia_d1.
           - eapply ZH_fill_frame; [exact POST | exact MUT | exact WMT |]. intros _. cbn [disjoint_from].
             ub TSP. zrg_clear ltac:(clear -SPR CEIL LO BG2 BG3 BG5 SP1 SP2 HC MU MFA NF NEWB NEWM T0 T1 SHB1 SHB2 SHB3 Y TIC TB). rewrite !shad_div, !shlen_div in *. unfold ASHOFF in *. subst BEG.
             Z.div_mod_to_equations. d1_flat. repeat split; lia_d1. }
  split; [zrg_clear ltac:(clear -KX' BG5); lia|]. split; [zrg_clear ltac:(clear -MUM RU2); Z.div_mod_to_equations; lia|].
  split; [reflexivity|]. split; [apply Z.div_pos; zrg_clear ltac:(clear -MU BG5 SZ); lia|].
  split; [with_box FDISJ ltac:(destruct DX as [(LE & Emfa & _)|RR]; [left; split; [exact LE| exact Emfa] | right; exact RR])|]. split; [exact NEWB|]. split; [exact NEWM|]. split; [exact NEWMOD|].
  split; [exact AR|]. split; [exact JR|]. split; [exact ST2EQ|].
  split. { eapply munch_trans; [eapply munch_weaken; [| exact MUW] | eapply munch_weaken; [| exact MUT]]; unfold sub_fp; cbn [outside]; subst BEG;
           zrg_clear ltac:(clear -NEWB NEWM MFA NF BG5); intros x Hx; lia. }
  split; [eapply wmono_trans; [exact WM2 | exact WMT]|]. split; [exact MIT|]. split; [exact STT|].
  split; [exact REGT|]. split; [exact EXHT|]. split; [exact STATST|]. split; [exact LSJT|].
  split. { eapply ZH_cells_frame; [exact STM | exact MUT | exact WMT |]. cbn [disjoint_from cells_size csize Nat.add].
           ub TSP. zrg_clear ltac:(clear -SPR CEIL LO SP1 SP2 HC MFA NF NEWB NEWM T0 T1 Y TIC TB). rewrite !shad_div, !shlen_div in *. unfold ASHOFF in *. Z.div_mod_to_equations. lia. }
  split. {
           pose proof (ZH_azero_split m1 _ _ (shlen ums) AZU ltac:(rewrite !shlen_div; zrg_clear ltac:(clear -KX' BG5 MU); Z.div_mod_to_equations; lia)) as AZT'.
           rewrite SHB4 in AZT'.
           replace (shlen (3758096384 - mu) - shlen ums) with (shlen (3758096384 - (mu + ums))) in AZT'
             by (rewrite !shlen_div; zrg_clear ltac:(clear -MUM RU2 BG4); Z.div_mod_to_equations; lia).
           eapply ZH_azero_frame; [eapply ZH_azero_frame; [exact AZT' | exact MUW | exact WM2 |] | exact MUT | exact WMT |];
             intros _; cbn [disjoint_from]; ub TSP; zrg_clear ltac:(clear -SPR CEIL LO BG2 BG3 BG5 SP1 SP2 HC MU MFA NF NEWB NEWM T0 T1 SHB1 SHB2 SHB3 SHB4 SHB5 KX' Y TIC TB);
             rewrite !shad_div, !shlen_div in *; unfold ASHOFF in *; subst BEG; Z.div_mod_to_equations; d1_flat;
               repeat split; lia_d1. }
  split; [exact AZT | exact MCT].
Qed.
Lemma populate_ret_pre : forall L RNG sp st c req lo sj m m1 st2 RNG' m',
  munch [(bv_unsigned sp - POPULATE_STACK, bv_unsigned sp)]%Z m m1 -> wmono segs m m1 ->
  populate_ret L RNG sp st c req lo sj m1 st2 RNG' m' -> populate_ret L RNG sp st c req lo sj m st2 RNG' m'.
Proof using segs s_memcpy s_memset s_got_p40 s__ZN14__interception11real_memcpyE AINSTANCE
  s__ZN6__asan28asan_flags_dont_use_directlyE s__ZN6__asanL17can_poison_memoryE s___asan_shadow_memory_dynamic_address
  s__ZN6__asan11kHighMemEndE s__ZN11__sanitizer14PageSizeCachedE s__ZN11__sanitizer21common_flags_dont_useE ATP88 ATSD.
  ltac2:(PinC.pin_clear [@segs; @s_memcpy; @s_memset; @s_got_p40; @s__ZN14__interception11real_memcpyE; @AINSTANCE;
    @s__ZN6__asan28asan_flags_dont_use_directlyE;
  @s__ZN6__asanL17can_poison_memoryE; @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE;
    @s__ZN11__sanitizer14PageSizeCachedE; @s__ZN11__sanitizer21common_flags_dont_useE; @ATP88; @ATSD; @m'; @m; @za;
    @d_264;
  @s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv;
  @s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm;
  @s__ZN11__sanitizer17MonotonicNanoTimeEv; @d_664; @d_668; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_692;
  @d_732; @s__ZN11__sanitizer6PrintfEPKcz; @d_780; @d_848; @ZCA; @ZOK; @c; @v; @K; @lo; @W]).
  intros until m'. intros MU0 WM0 PR. unfold populate_ret in *. cbv zeta in PR. cbv zeta.
  destruct PR as (FP & mu' & mfa' & ncnt & sj' & stm' & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & MU & WM & REST).
  split; [exact FP|]. exists mu', mfa', ncnt, sj', stm'.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|]. split; [exact H6|].
  split; [exact H7|]. split; [exact H8|]. split; [exact H9|]. split; [exact H10|]. split; [exact H11|]. split; [exact H12|].
  split. { eapply munch_trans; [eapply munch_weaken; [| exact MU0] | exact MU]. unfold sub_fp; cbn [outside]; clear; intros x Hx; lia. }
  split; [eapply wmono_trans; [exact WM0 | exact WM]|]. exact REST.
Qed.
Lemma tail_to_populate : forall L RNG (sp : word) st c req lo sj m1 (stm : word) st2 RNG' m',
  let r := get_cls st c in let S := size_of_class c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  au + req * S <= mu -> 0 <= au <= mu -> mu <= K_FREEARR_OFF -> mu mod K_USER_MAP = 0 -> 0 < S ->
  0 <= nf -> 4 * nf <= mfa -> 1 <= c < K_NUM_CLASSES ->
  ATOP <= lo -> lo <= bv_unsigned sp - POPULATE_STACK ->
  0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP -> al_space_beg L mod K_ALIGN = 0 ->
  sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP ->
  (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
  rw_cells segs m1 (al_t L + 2792) [C8 stm] ->
  azero m1 (shad (aregion L c + mu)) (shlen (K_FREEARR_OFF - mu)) ->
  iclr (al_t L) 4096 ->
  tail_ret L RNG sp st st c lo m1 st2 RNG' m' -> populate_ret L RNG sp st c req lo sj m1 st2 RNG' m'.
Proof using segs d_264 s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc s__ZN6__asan12PoisonShadowEmmh
  s__ZN6__asan21GetCurrentThreadStatsEv
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm
  s_memcpy s_memset s_got_p40 s__ZN14__interception11real_memcpyE AINSTANCE s__ZN6__asan28asan_flags_dont_use_directlyE
    s__ZN6__asanL17can_poison_memoryE s___asan_shadow_memory_dynamic_address s__ZN6__asan11kHighMemEndE
    s__ZN11__sanitizer14PageSizeCachedE s__ZN11__sanitizer21common_flags_dont_useE ATP88 ATSD ZRG_d_264
  ZRG_s_memcpy ZRG_s_memset ZRG_s_got_p40 ZRG_s__ZN14__interception11real_memcpyE ZRG_AINSTANCE
    ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE ZRG_s__ZN6__asanL17can_poison_memoryE
    ZRG_s___asan_shadow_memory_dynamic_address ZRG_s__ZN6__asan11kHighMemEndE
  ZRG_s__ZN11__sanitizer14PageSizeCachedE ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZRG_ATP88 ZRG_ATSD rc ZHB.
    ltac2:(PinC.pin_clear [@segs; @d_264;
  @s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv;
  @s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm;
  @s_memcpy; @s_memset; @s_got_p40; @s__ZN14__interception11real_memcpyE; @AINSTANCE;
    @s__ZN6__asan28asan_flags_dont_use_directlyE; @s__ZN6__asanL17can_poison_memoryE;
    @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE; @s__ZN11__sanitizer14PageSizeCachedE;
    @s__ZN11__sanitizer21common_flags_dont_useE;
  @ATP88; @ATSD; @ZRG_d_264; @ZRG_s_memcpy; @ZRG_s_memset; @ZRG_s_got_p40; @ZRG_s__ZN14__interception11real_memcpyE;
    @ZRG_AINSTANCE; @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE;
  @ZRG_s__ZN6__asanL17can_poison_memoryE; @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN6__asan11kHighMemEndE;
    @ZRG_s__ZN11__sanitizer14PageSizeCachedE; @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZRG_ATP88; @ZRG_ATSD;
    @rc; @ZHB; @m'; @L; @c;
  @st; @nf; @m; @za; @s__ZN11__sanitizer17MonotonicNanoTimeEv; @d_664; @d_668;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_692; @d_732; @s__ZN11__sanitizer6PrintfEPKcz; @d_780; @d_848; @ZCA;
  @ZOK; @v; @K; @lo; @W]).
  intros until m'. cbv zeta. intros LE MU MUX MUM SZ NF MFA HC CEIL LO SP1 SP2 SP3 T0 T1 TSP STM AZU TIC TR. band_lin.
  pose proof T0 as TB. unfold sclr, KLS in TB.
  unfold K_NUM_CLASSES, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in *. change (2^37) with 137438953472 in *.
  assert (RBE : aregion L c = al_space_beg L + c * 4294967296) by (unfold aregion, K_REGION; change (2^32) with 4294967296; reflexivity).
  assert (FAE : afreearr L c = al_space_beg L + c * 4294967296 + 3758096384) by (unfold afreearr, aregion, K_REGION, K_FREEARR_OFF; change (2^32) with 4294967296; reflexivity).
  assert (RIE : aregion_info L c = al_space_beg L + 137438953472 + c * 128) by (unfold aregion_info, K_SPACE_SIZE, ARI_STRIDE; change (2^37) with 137438953472; reflexivity).
  unfold tail_ret, K_FREEARR_MAX, K_FREEARR_MAP in TR. cbv zeta in TR. rewrite FAE, RIE in TR.
  destruct TR as (FP & mfa' & sj' & FDISJ & NEWB & NEWM & NEWMOD & AR & JR & ST2EQ & MUT & WMT & MIT & STT & REGT & EXHT & STATST & LSJT & AZT & MCT).
  unfold populate_ret, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP. cbv zeta. rewrite FAE, RBE, RIE. rewrite RBE in AZU.
  set (mu := c_mapped_user (get_cls st c)) in *. set (au := c_allocated_user (get_cls st c)) in *.
  set (nf := c_num_freed (get_cls st c)) in *. set (mfa := c_mapped_free_array (get_cls st c)) in *. set (S := size_of_class c) in *.
  assert (SHF : shad (al_space_beg L + c * 4294967296 + mu) + shlen (3758096384 - mu) <= shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa)
                /\ shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa) + shlen (mfa' - mfa) <= 0x10007fff8000
                /\ shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa) <= 0x10007fff8000
                /\ 0x2008fff7000 <= shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa)).
  { rewrite !shad_div, !shlen_div. unfold ASHOFF. zrg_clear ltac:(clear -MU MUX MUM NF MFA NEWB NEWM HC SP1 SP2 SP3). Z.div_mod_to_equations. lia. }
  destruct SHF as (SHF1 & SHF2 & SHF3 & SHF4).
  split; [exact FP|]. exists mu, mfa', ((mu - au) / S), sj', stm.
  split; [left; split; [exact LE| reflexivity]|].
  split; [zrg_clear ltac:(clear -MU MUX); lia|]. split; [exact MUM|]. split; [reflexivity|]. split; [apply Z.div_pos; zrg_clear ltac:(clear -MU SZ); lia|].
  split; [destruct FDISJ as [(LE2 & Emfa & _)|RR]; [left; split; [exact LE2| exact Emfa] | right; exact RR]|].
  split; [exact NEWB|]. split; [exact NEWM|]. split; [exact NEWMOD|].
  split; [exact AR|]. split; [exact JR|]. split; [exact ST2EQ|].
  split. { eapply munch_weaken; [| exact MUT]. unfold sub_fp; cbn [outside]; clear; intros x Hx; lia. }
  split; [exact WMT|]. split; [exact MIT|]. split; [exact STT|]. split; [exact REGT|]. split; [exact EXHT|]. split; [exact STATST|]. split; [exact LSJT|].
  split. { eapply ZH_cells_frame; [exact STM | exact MUT | exact WMT |]. cbn [disjoint_from cells_size csize Nat.add].
           zrg_clear ltac:(clear -CEIL LO SP1 SP2 HC NF MFA NEWB NEWM T0 T1 TSP SHF2 SHF4 TIC TB). pose proof (bv_unsigned_in_range 64 sp). lia. }
  split. { eapply ZH_azero_frame; [exact AZU | exact MUT | exact WMT |]. intros _. cbn [disjoint_from].
           assert (SLO : 0x2008fff7000 <= shad (al_space_beg L + c * 4294967296 + mu)) by (rewrite shad_div; unfold ASHOFF; zrg_clear ltac:(clear -SP1 HC MU); Z.div_mod_to_equations; lia).
           zrg_clear ltac:(clear -CEIL LO SP1 SP2 HC NF MFA NEWB NEWM T0 T1 TSP SHF1 SHF2 SHF3 SLO MU TIC TB). pose proof (bv_unsigned_in_range 64 sp). lia. }
  split; [exact AZT | exact MCT].
Qed.
Lemma populate_spec : forall RNG {R} (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (L : alayout) (st : astate) (c req lo : Z) (sj : list word) (stm : word) (fj : list byte),
  let r := get_cls st c in let S := size_of_class c in
  let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - POPULATE_STACK ->
  mem_inv segs m -> tp = Z_to_bv 64 (ATP88 + 0x58) ->
  a0 = Z_to_bv 64 AINSTANCE -> a1 = Z_to_bv 64 (al_t L + 2768) -> a2 = Z_to_bv 64 c -> a3 = Z_to_bv 64 RI -> a4 = Z_to_bv 64 req ->
  m3_cells L m ->
  rw_cells segs m (RI + 16)
     [C8 (Z_to_bv 64 nf); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 au); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu); C8 (Z_to_bv 64 0)] ->
  rw_cells segs m (RI + 68) [C1 (Z_to_bv 8 0)] ->
  u64arr segs m (al_t L + 2800) sj -> length sj = 46%nat ->
  rw_cells segs m (al_t L + 2792) [C8 stm] ->
  rw_cells segs m (FA + 4 * nf) [CB (Z.to_nat (mfa - 4 * nf)) fj] ->
  azero m (shad (RB + mu)) (shlen (K_FREEARR_OFF - mu)) ->
  azero m (shad (FA + mfa)) (shlen (K_FREEARR_MAX - mfa)) ->
  a_space_beg st = al_space_beg L -> 1 <= c < K_NUM_CLASSES ->
  0 <= au <= mu -> mu <= K_FREEARR_OFF -> mu mod K_USER_MAP = 0 -> au mod S = 0 ->
  0 <= nf -> nf <= au / S -> 4 * nf <= mfa <= K_FREEARR_MAX -> mfa mod K_FREEARR_MAP = 0 ->
  0 <= req < 2^31 ->
  0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP -> al_space_beg L mod K_ALIGN = 0 ->
  sclr (al_ctx L) 65536 -> al_ctx L + 4096 <= ATOP -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP -> al_t L mod 4096 = 0 ->
  (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L) ->
  (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L) ->
  (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG (al_t L) 4096 -> rng RNG RI 128 ->
  rng RNG (FA + 4 * nf) (mfa - 4 * nf) ->
  AIMG_HI <= al_ctx L ->
  iclr (al_t L) 4096 ->
  (forall st2 RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      populate_ret L RNG sp st c req lo sj m st2 RNG' m' ->
      implS segs RNG' (aembed ATOP (k st2 true)) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom segs))) ->
  implS segs RNG (aembed ATOP (populate_free_array st c req k)) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 populate_entry) fc None m (seg_rom segs)).
Proof using segs za d_264 s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc s__ZN6__asan12PoisonShadowEmmh
  s__ZN6__asan21GetCurrentThreadStatsEv
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm
  s__ZN11__sanitizer17MonotonicNanoTimeEv d_664 d_668 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_692 d_732
  s__ZN11__sanitizer6PrintfEPKcz d_780 d_848 s_memcpy s_memset s_got_p40 s__ZN14__interception11real_memcpyE AINSTANCE
    s__ZN6__asan28asan_flags_dont_use_directlyE s__ZN6__asanL17can_poison_memoryE s___asan_shadow_memory_dynamic_address
    s__ZN6__asan11kHighMemEndE
  s__ZN11__sanitizer14PageSizeCachedE s__ZN11__sanitizer21common_flags_dont_useE ATP88 ATSD ZCA ZOK ZRG_d_264
    ZRG_s_memcpy ZRG_s_memset ZRG_s_got_p40 ZRG_s__ZN14__interception11real_memcpyE ZRG_AINSTANCE
  ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE ZRG_s__ZN6__asanL17can_poison_memoryE
    ZRG_s___asan_shadow_memory_dynamic_address ZRG_s__ZN6__asan11kHighMemEndE ZRG_s__ZN11__sanitizer14PageSizeCachedE
    ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZRG_ATP88 ZRG_ATSD rc ZHB.
  ltac2:(PinC.pin_clear [@segs; @za; @d_264; @s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc;
  @s__ZN6__asan12PoisonShadowEmmh; @s__ZN6__asan21GetCurrentThreadStatsEv;
  @s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm;
  @s__ZN11__sanitizer17MonotonicNanoTimeEv; @d_664; @d_668; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_692; @d_732;
  @s__ZN11__sanitizer6PrintfEPKcz; @d_780; @d_848; @s_memcpy; @s_memset; @s_got_p40;
    @s__ZN14__interception11real_memcpyE; @AINSTANCE; @s__ZN6__asan28asan_flags_dont_use_directlyE;
  @s__ZN6__asanL17can_poison_memoryE; @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE;
    @s__ZN11__sanitizer14PageSizeCachedE; @s__ZN11__sanitizer21common_flags_dont_useE; @ATP88; @ATSD; @ZCA; @ZOK;
    @ZRG_d_264; @ZRG_s_memcpy; @ZRG_s_memset;
  @ZRG_s_got_p40; @ZRG_s__ZN14__interception11real_memcpyE; @ZRG_AINSTANCE;
    @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s__ZN6__asanL17can_poison_memoryE;
    @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN6__asan11kHighMemEndE;
    @ZRG_s__ZN11__sanitizer14PageSizeCachedE;
  @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZRG_ATP88; @ZRG_ATSD; @rc; @ZHB; @c; @st; @nf; @L; @m; @F; @lo; @v;
    @K; @m'; @W]). zport_use.
  intros until fj. cbv zeta.
  intros ST CEIL LO MI TP -> -> -> -> -> MC REG EXH STATS LSJ STM FJ AZU AZF SBE HC MU MUX MUM AUM NF NFA MFA MFAM REQ
         SP1 SP2 SP3 CX0 CX1 T0 T1 TAL TCX SCX TSP RIMG RSTK RCTX RT RRI RFJ CXI TIC KONT. band_lin.
  pose proof T0 as TB. unfold sclr, KLS in TB.
  box TCX. box SCX. box TSP.
  pose proof MC as MC0. destruct MC0 as (PC & RC & TI & TK & T88 & TSD & CT & ISB & IREL & ISE & IPRE).
  unfold AIMG_HI, K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN, populate_entry in *.
  change (2^37) with 137438953472 in *.
  word_range sp SPR.
  pose proof (size_of_class_pos c ltac:(unfold K_NUM_CLASSES; exact HC)) as [SZ SZ32].
  set (S := size_of_class c) in *.
  set (mu := c_mapped_user (get_cls st c)) in *. set (au := c_allocated_user (get_cls st c)) in *.
  set (nf := c_num_freed (get_cls st c)) in *. set (mfa := c_mapped_free_array (get_cls st c)) in *.
  assert (RIE : aregion_info L c = al_space_beg L + 137438953472 + c * 128) by (unfold aregion_info, K_SPACE_SIZE, ARI_STRIDE; change (2^37) with 137438953472; reflexivity).
  assert (RBE : aregion L c = al_space_beg L + c * 4294967296) by (unfold aregion, K_REGION; change (2^32) with 4294967296; reflexivity).
  assert (FAE : afreearr L c = al_space_beg L + c * 4294967296 + 3758096384) by (unfold afreearr, aregion, K_REGION, K_FREEARR_OFF; change (2^32) with 4294967296; reflexivity).
  pose proof (munch_refl [(bv_unsigned sp - POPULATE_STACK, bv_unsigned sp)]%Z m) as MUN.
  pose proof (wmono_refl segs m) as WM.
  set (total := au + req * S).
  assert (TOTB : 0 <= total < 2^48) by (subst total; zrg_clear ltac:(clear -MU MUX REQ SZ); nia).
  iprefix.
  carve_frame 64%nat ST.
  do 9 step.
  step. step.
  rewrite RIE in REG, EXH, RRI |- *. rewrite RBE in AZU. rewrite FAE in FJ, AZF, RFJ.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
    assert (AZU1 : azero m1 (shad (al_space_beg L + c * 4294967296 + mu)) (shlen (3758096384 - mu)));
    [ eapply ZH_azero_frame; [exact AZU | exact MUN | exact WM |]; intros _; cbn [disjoint_from];
      rewrite shad_div, shlen_div; unfold ASHOFF; zrg_clear ltac:(clear -SPR CEIL LO SP1 SP2 HC MU MUX); Z.div_mod_to_equations; lia |];
    assert (AZF1 : azero m1 (shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa)) (shlen (536870912 - mfa)));
    [ eapply ZH_azero_frame; [exact AZF | exact MUN | exact WM |]; intros _; cbn [disjoint_from];
      rewrite shad_div, shlen_div; unfold ASHOFF; zrg_clear ltac:(clear -SPR CEIL LO SP1 SP2 HC MFA NF); Z.div_mod_to_equations; lia |]
  end.
  clear AZU AZF.
  lazymatch goal with |- evtF _ _ ?P (MS _ _ _ _ _ ?m1 _) =>
  assert (MAPK : forall a1x a2x a3x a4x a5x a6x : word, mu < total ->
    evtF segs RNG P
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 (al_space_beg L + 137438953472 + c * 128))
               (Z_to_bv 64 (al_t L + 2768)) (Z_to_bv 64 AINSTANCE) a1x a2x a3x a4x a5x a6x a7
               (Z_to_bv 64 (al_space_beg L + c * 4294967296)) (Z_to_bv 64 total) (Z_to_bv 64 mu) (Z_to_bv 64 S) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (za + 0xa0)) fc None m1 (seg_rom segs)));
  [ intros a1x a2x a3x a4x a5x a6x KM;
    eapply pop_map_spec with (lo := lo) (L := L) (st := st);
    try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption
       | |- implS _ _ _ _ _ => idtac
       | |- stk _ _ _ _ => eassumption
       | |- ATOP <= _ => atop_facts; exact CEIL
       | |- mem_inv _ _ => assumption
       | |- m3_cells _ _ => eapply ZH_m3_cells_frame; [exact MC | exact MUN | exact WM | apply Forall_cons; [cbn [fst snd]; zrg_clear ltac:(clear -CEIL LO CX1 CXI); unfold AIMG_HI; lia | apply Forall_nil]]
       | |- rw_cells _ _ (bv_unsigned _ + _) _ => exact FR
       | |- rw_cells _ _ (aregion_info _ _ + 16) _ => rewrite RIE; exact REG
       | |- rw_cells _ _ (aregion_info _ _ + 68) _ => rewrite RIE; exact EXH
       | |- rw_cells _ _ (afreearr _ _ + _) _ => rewrite FAE; exact FJ
       | |- rw_cells _ _ (al_t _ + 2792) _ => exact STM
       | |- u64arr _ _ _ _ => exact STATS
       | |- length _ = _ => exact LSJ
       | |- azero _ (shad (aregion _ _ + _)) _ => rewrite RBE; exact AZU1
       | |- azero _ (shad (afreearr _ _ + _)) _ => rewrite FAE; exact AZF1
       | |- a_space_beg _ = _ => exact SBE
       | |- rng_aimg _ => exact RIMG
       | |- rng _ _ (bv_unsigned _ - _) => exact RSTK
       | |- rng _ (aregion_info _ _) _ => rewrite RIE; exact RRI
       | |- rng _ (afreearr _ _ + _) _ => rewrite FAE; exact RFJ
       | |- rng _ _ _ => solve_rng
       | |- @eq word _ _ => first [reflexivity | exact TP]
       | |- _ \/ _ => first [unboxed TCX | unboxed SCX | unboxed TSP]
       | |- forall st2, _ => intros * PR; eapply KONT; eapply populate_ret_pre; [exact MUN | exact WM | exact PR]
       end;
    unfold K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN; change (2^37) with 137438953472;
    clear KONT; first [assumption | zrg_clear ltac:(clear -MU MUX MUM AUM NF NFA MFA MFAM REQ KM LO HC SP1 SP2 SP3 CX0 CX1 T0 T1 TAL TIC CXI TB); lia]
  | ]
  end.
  lazymatch goal with |- evtF _ _ ?P (MS _ _ _ _ _ ?m1 _) =>
  assert (TAILK : forall s1x s3x a1x a2x a4x a5x a6x : word, total <= mu ->
    evtF segs RNG P
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 (al_space_beg L + 137438953472 + c * 128))
               s1x (Z_to_bv 64 AINSTANCE) a1x a2x (Z_to_bv 64 au) a4x a5x a6x a7
               (Z_to_bv 64 (al_space_beg L + c * 4294967296)) s3x (Z_to_bv 64 mu) (Z_to_bv 64 S) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (za + 0x174)) fc None m1 (seg_rom segs)));
  [ intros s1x s3x a1x a2x a4x a5x a6x KM;
    eapply evtF_mono;
    [ eapply pop_tail_spec with (lo := lo) (L := L) (st := st) (st1 := st);
      try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption
       | |- implS _ _ _ _ _ => idtac
       | |- stk _ _ _ _ => eassumption
       | |- ATOP <= _ => atop_facts; exact CEIL
       | |- mem_inv _ _ => assumption
       | |- m3_cells _ _ => eapply ZH_m3_cells_frame; [exact MC | exact MUN | exact WM | apply Forall_cons; [cbn [fst snd]; zrg_clear ltac:(clear -CEIL LO CX1 CXI); unfold AIMG_HI; lia | apply Forall_nil]]
       | |- rw_cells _ _ (bv_unsigned _ + _) _ => exact FR
       | |- rw_cells _ _ (aregion_info _ _ + 16) _ => rewrite RIE; exact REG
       | |- rw_cells _ _ (aregion_info _ _ + 68) _ => rewrite RIE; exact EXH
       | |- rw_cells _ _ (afreearr _ _ + _) _ => rewrite FAE; exact FJ
       | |- u64arr _ _ _ _ => exact STATS
       | |- length _ = _ => exact LSJ
       | |- azero _ (shad (afreearr _ _ + _)) _ => rewrite FAE; exact AZF1
       | |- (forall r', put_cls _ r' _ = put_cls _ r' _) => intros r'; reflexivity
       | |- a_space_beg _ = _ => exact SBE
       | |- rng_aimg _ => exact RIMG
       | |- rng _ _ (bv_unsigned _ - _) => exact RSTK
       | |- rng _ (aregion_info _ _) _ => rewrite RIE; exact RRI
       | |- rng _ (afreearr _ _ + _) _ => rewrite FAE; exact RFJ
       | |- rng _ _ _ => solve_rng
       | |- @eq word _ _ => first [reflexivity | exact TP]
       | |- _ \/ _ => first [unboxed TCX | unboxed SCX | unboxed TSP]
       | |- forall st2, _ => intros * TR; eapply KONT; eapply populate_ret_pre; [exact MUN | exact WM |];
                             eapply tail_to_populate; try eassumption; try (first [unboxed TSP | rewrite RBE; exact AZU1 | atop_facts; exact CEIL]);
                             unfold K_NUM_CLASSES, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN; change (2^37) with 137438953472;
                             zrg_clear ltac:(clear -MU MUX MUM NF MFA HC KM LO SZ SP1 SP2 SP3 T0 T1 TIC TB); lia
       end;
      unfold K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN; change (2^37) with 137438953472;
      clear KONT; first [assumption | zrg_clear ltac:(clear -MU MUX MUM AUM NF NFA MFA MFAM REQ KM LO HC SP1 SP2 SP3 CX0 CX1 T0 T1 TAL TIC CXI TB); lia]
    | cbv beta; intros ms' H; rewrite populate_unfold; cbv zeta; fold S mu au; fold total;
      replace (total <=? mu) with true by (symmetry; apply Z.leb_le; exact KM); exact H ]
  | ]
  end.
  step.
  step. zstep.
  step. if_cases K31; zify_cond K31.
  1: step.
  1: setreg 21 (Z_to_bv 64 S) ltac:(subst S; rewrite K31; reflexivity).
  2: step; step; if_cases K16; zify_cond K16.
  2: do 9 zstep.
  2: setreg 21 (Z_to_bv 64 S) ltac:(subst S; symmetry; apply size_formula; zrg_clear ltac:(clear -K16 K31 HC); lia).
  3: zstep.
  3: setreg 21 (Z_to_bv 64 S) ltac:(subst S; unfold size_of_class; replace (c <=? 16) with true by (symmetry; apply Z.leb_le; zrg_clear ltac:(clear -K16); lia);
                                   rewrite Z.shiftl_mul_pow2 by (clear; lia); f_equal; clear; lia).
  all: step; step.
  all: zstep; zstep; zstep.
  all: setreg 19 (Z_to_bv 64 total) ltac:(subst total; apply Z_to_bv_eqm; zrg_clear ltac:(clear -REQ SZ MU MUX); Z.div_mod_to_equations; nia).
  all: setreg 18 (Z_to_bv 64 (al_space_beg L + c * 4294967296)) ltac:(apply Z_to_bv_eqm; rewrite Z.shiftl_mul_pow2 by (clear; lia); clear; Z.div_mod_to_equations; lia).
  all: step; if_cases KM; zify_cond KM; rewrite ?unsigned_lit in KM by (zrg_clear ltac:(clear -MU MUX TOTB); lia).
  - apply MAPK. exact KM.
  - step. apply TAILK. exact KM.
  - apply TAILK. exact KM.
  - apply MAPK. exact KM.
  - apply MAPK. exact KM.
  - step. apply TAILK. exact KM.
Qed.
End CANSEC2.
End ZPORT.
End PopPShared.
