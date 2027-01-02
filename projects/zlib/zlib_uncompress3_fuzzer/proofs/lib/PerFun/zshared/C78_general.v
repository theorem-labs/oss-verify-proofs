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
   421ccacc85a2fee66c10334d9805fb367fb471cd4d49eb43edfdde4708f2242e; items without data of ck/C78.v; names of files that
   are joined now. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date; a tactic called by another name; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/C78_general.v,
   SHA-256 8efee8bb098d6d3ede42cb3e90993ba9e358cccdf0d528f57757f7ae4bd7b570; with the module paths of this target. *)
(* 4 modules: definitions, lemmas and tactics that hold no data of the program, from C78 (AdlAGlue, WStr,
   MemchrPShared, MemchrPShared_2). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From Ltac2 Require Ltac2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec MemAnd3More Arr LiaTuning StoreFast ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require StrFun
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general.

Module AdlAGlue.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Definition adl_resm (ab : Z * Z) : Z := Z.lor ((snd ab mod 65521) * 65536) (fst ab mod 65521).
Definition adl_resc (ab : Z * Z) : Z := Z.lor (snd ab * 65536) (fst ab).
Lemma adl_resm_resc : forall ab, adl_resm ab = adl_resc (fst ab mod 65521, snd ab mod 65521).
Proof. intros [a b]. reflexivity. Qed.
End AdlAGlue.

Module WStr.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run MachineSteps_MStateAndPropExec.MState
  MemAnd3More.Mem Arr MemAnd3More.Bytes StrFun.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= BothRuntimeState_general.ALayout.lia_of_ALayout.
Lemma le4_of_bytes : forall bs : list byte, length bs = 4%nat -> le4 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. unfold le4, le_bytes_to_word.
  pose proof (le_val_range _ (bytes_ok_map bs)) as HR. rewrite length_map, HL in HR.
  change (256 ^ Z.of_nat 4) with (2^32) in HR. rewrite <- bytes_le_to_Z_le_val in HR.
  rewrite unsigned_lit by lia. rewrite <- HL. apply Z_to_le_bytes_to_Z.
Qed.
Lemma u32s_of_bytes : forall k (bs : list byte), length bs = (4 * k)%nat ->
  exists ws, length ws = k /\ u32s ws = bs.
Proof.
  induction k as [|k IH]; intros bs HL.
  - exists []. destruct bs; [split; reflexivity| cbn in HL; lia].
  - destruct (IH (skipn 4 bs) ltac:(rewrite length_skipn; lia)) as (ws & Hlen & Hu).
    exists (le_bytes_to_word (firstn 4 bs) :: ws). split; [cbn; lia|].
    cbn [u32s]. rewrite Hu, le4_of_bytes by (rewrite length_firstn; lia). apply firstn_skipn.
Qed.
Lemma u32arr_of_u8arr : forall segs m A bs k,
  u8arr segs m A bs -> length bs = (4 * k)%nat ->
  exists ws, length ws = k /\ u32s ws = bs /\ u32arr segs m A ws.
Proof.
  intros segs m A bs k [Hb Hw] HL.
  destruct (u32s_of_bytes k bs HL) as (ws & Hlen & Hu). exists ws. split; [exact Hlen|]. split; [exact Hu|]. split.
  - rewrite Hu. exact Hb.
  - rewrite Hlen. replace (4 * Z.of_nat k) with (Z.of_nat (length bs)) by lia. exact Hw.
Qed.
Lemma u8arr_of_u32arr : forall segs m A ws, u32arr segs m A ws -> u8arr segs m A (u32s ws).
Proof.
  intros segs m A ws [Hb Hw]. split; [exact Hb|]. rewrite u32s_length.
  replace (Z.of_nat (4 * length ws)) with (4 * Z.of_nat (length ws)) by lia. exact Hw.
Qed.
End WStr.

Module MemchrPShared.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu MemAnd3More.Bytes asan_agrees_alloc_forced_only.Lib.LiaTuning
  asan_agrees_alloc_forced_only.Lib.StoreFast STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Open Scope Z_scope.
Lemma lxor_lt_256 : forall a b, 0 <= a < 256 -> 0 <= b < 256 -> 0 <= Z.lxor a b < 256.
  Proof using . ltac2:(PinC.pin_clear [@segs; @m; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96;
    @ZRG_d_96; @ZIMG]).
    intros a b Ha Hb. pose proof (Z.lxor_nonneg a b) as Hnn. split; [lia|].
    destruct (Z.eq_dec (Z.lxor a b) 0) as [->|Hnz]; [lia|].
    apply (proj2 (Z.log2_lt_pow2 (Z.lxor a b) 8 ltac:(lia))).
    pose proof (Z.log2_lxor a b ltac:(lia) ltac:(lia)) as Hl.
    assert (Z.log2 a < 8). { destruct (Z.eq_dec a 0) as [->|]; [cbn; lia|]. apply Z.log2_lt_pow2; lia. }
    assert (Z.log2 b < 8). { destruct (Z.eq_dec b 0) as [->|]; [cbn; lia|]. apply Z.log2_lt_pow2; lia. }
    lia.
  Qed.
Lemma lxor_split : forall x y x' y', 0 <= x < 256 -> 0 <= x' < 256 -> 0 <= y -> 0 <= y' ->
    Z.lxor (x + 256 * y) (x' + 256 * y') = Z.lxor x x' + 256 * Z.lxor y y'.
  Proof using . ltac2:(PinC.pin_clear [@segs; @m; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96;
    @ZRG_d_96; @ZIMG]).
    intros x y x' y' Hx Hx' Hy Hy'.
    pose proof (lxor_lt_256 x x' Hx Hx') as Hl.
    apply Z.bits_inj'. intros i Hi. rewrite Z.lxor_spec, !testbit_split by lia.
    destruct (i <? 8); rewrite Z.lxor_spec; reflexivity.
  Qed.
Lemma le_val_nonneg : forall bs, bytes_ok bs -> 0 <= le_val bs.
  Proof using . ltac2:(PinC.pin_clear [@segs; @m; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96;
    @ZRG_d_96; @ZIMG]). intros bs H. pose proof (le_val_range bs H). lia. Qed.
Lemma bytes_ok_xor : forall bs c, bytes_ok bs -> 0 <= c < 256 -> bytes_ok (map (fun b => Z.lxor b c) bs).
  Proof using . ltac2:(PinC.pin_clear [@segs; @m; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96;
    @ZRG_d_96; @ZIMG]).
    intros bs c H Hc. unfold bytes_ok in *. rewrite Forall_map. eapply Forall_impl; [|exact H].
    intros b Hb. apply lxor_lt_256; assumption.
  Qed.
Lemma In0_xor : forall bs c, In 0 (map (fun b => Z.lxor b c) bs) <-> In c bs.
  Proof using .
    intros bs c. rewrite in_map_iff. split.
    - intros (b & Hb & Hin). apply Z.lxor_eq in Hb. subst. exact Hin.
    - intros Hin. exists c. split; [apply Z.lxor_nilpotent| exact Hin].
  Qed.
Section ZFacts.
Variables img_lo img_hi : Z.
Variable d_88 : Z.
Variable d_96 : Z.
Hypothesis ZRG_d_88 : (img_lo <= d_88 /\ d_88 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_d_96 : (img_lo <= d_96 /\ d_96 + 0x1000 <= img_hi)%Z.
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
Lemma le_val_xor_bcast : forall bs c, bytes_ok bs -> 0 <= c < 256 ->
    Z.lxor (le_val bs) (c * ones (length bs)) = le_val (map (fun b => Z.lxor b c) bs).
  Proof using img_lo img_hi d_88 d_96 ZRG_d_88 ZRG_d_96 ZIMG. ltac2:(PinC.pin_clear [@img_lo; @img_hi; @d_88; @d_96;
    @ZRG_d_88; @ZRG_d_96; @ZIMG; @segs; @m; @za; @ZCA; @ZOK; @ZRO_d_88; @ZRO_d_96]).
    induction bs as [|b bs IH]; intros c Hok Hc.
    - cbn. rewrite Z.mul_0_r. reflexivity.
    - inversion Hok as [|b0 bs0 Hb Hbs]; subst. cbn [le_val ones length map].
      replace (c * (1 + 256 * ones (length bs))) with (c + 256 * (c * ones (length bs))) by lia.
      rewrite lxor_split; try lia.
      + rewrite IH by assumption. reflexivity.
      + apply le_val_nonneg. exact Hbs.
      + pose proof (le_val_range (repeat 1 (length bs))) as Hr. assert (0 <= ones (length bs)); [|nia].
        clear. induction (length bs); cbn; lia.
  Qed.
End ZFacts.
End MemchrPShared.

Module MemchrPShared_2.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Arr MachineSteps_MStateAndPropExec.MState
  asan_agrees_alloc_forced_only.Lib.LiaTuning MemAnd3More.Mem
  asan_agrees_alloc_forced_only.Lib.StoreFast StrFun STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Open Scope Z_scope.
Section Proofs.
Local Open Scope Z_scope.
Variable segs : list Segment.
Local Open Scope Z_scope.
Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (m :
  word -> option byte) (buf : list byte).
Local Open Scope Z_scope.
Hypothesis BUF : bytes_at segs m (bv_unsigned a0) buf.
Local Open Scope Z_scope.
Hypothesis OK : memchr_ok (bv_unsigned a0) (bv_unsigned a1 mod 256) (bv_unsigned a2) buf.
Local Notation A := (bv_unsigned a0).
Local Notation n := (bv_unsigned a2).
Local Notation c := ((bv_unsigned a1) mod 256)%Z.
Local Notation len := (Z.of_nat (length buf)).
Local Open Scope Z_scope.
Definition NOB (i : Z) : Prop :=
    forall j b, (j < Z.to_nat i)%nat -> nth_error buf j = Some b -> bv_unsigned b <> c.
Local Open Scope Z_scope.
Lemma A_bound : (0 <= A /\ A + len <= 2^64 /\ 0 <= n < 2^64 /\ 0 <= c < 256)%Z.
  Proof using segs a0 a1 a2 m buf BUF. ltac2:(PinC.pin_clear [@segs; @a0; @a1; @a2; @m; @buf; @BUF; @za; @d_88; @d_96;
    @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96; @ZRG_d_96; @ZIMG]).
    pose proof (bytes_at_bound _ _ _ _ BUF).
    pose proof (bv_unsigned_in_range 64 a2) as R. unfold bv_modulus in R. cbn in R.
    pose proof (Z.mod_pos_bound (bv_unsigned a1) 256). cbn. lia.
  Qed.
Local Open Scope Z_scope.
Lemma NOB_0 : NOB 0.
  Proof using a1 buf. ltac2:(PinC.pin_clear [@a1; @buf; @segs; @m; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88;
    @ZRO_d_96; @ZRG_d_96; @ZIMG]). intros j b Hj. cbn in Hj. lia. Qed.
Local Open Scope Z_scope.
Lemma NOB_S : forall i b, (0 <= i)%Z -> NOB i -> nth_error buf (Z.to_nat i) = Some b -> bv_unsigned b <> c -> NOB (i +
  1).
  Proof using a1 buf. ltac2:(PinC.pin_clear [@a1; @buf; @segs; @m; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88;
    @ZRO_d_96; @ZRG_d_96; @ZIMG]).
    intros i b Hi H Hn Hb j b' Hj Hn'.
    destruct (Nat.eq_dec j (Z.to_nat i)) as [->|NE]. { rewrite Hn in Hn'. injection Hn' as <-. exact Hb. }
    eapply H; [|exact Hn']. lia.
  Qed.
Local Open Scope Z_scope.
Lemma ok_cases :
    (exists j b, Z.of_nat j < n /\ nth_error buf j = Some b /\ bv_unsigned b = c /\
       (forall j' b', (j' < j)%nat -> nth_error buf j' = Some b' -> bv_unsigned b' <> c) /\
       (n <= len \/ Z.of_nat j + 1 + (- (A + Z.of_nat j + 1)) mod 8 <= len))%Z
    \/ ((forall j b, (Z.of_nat j < n)%Z -> nth_error buf j = Some b -> bv_unsigned b <> c) /\ (n <= len)%Z).
  Proof using a0 a1 a2 buf OK. ltac2:(PinC.pin_clear [@a0; @a1; @a2; @buf; @OK; @segs; @m; @za; @d_88; @d_96; @ZCA;
    @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96; @ZRG_d_96; @ZIMG]).
    pose proof OK as H. unfold memchr_ok in H.
    destruct (find_byte c (firstn (Z.to_nat n) buf)) as [j|] eqn:FB.
    - left. destruct (find_byte_Some _ _ _ FB) as (Hl & (b & Hn & Hb) & Hmin).
      rewrite firstn_length in Hl.
      rewrite nth_error_firstn in Hn. replace (Nat.ltb j (Z.to_nat n)) with true in Hn by (symmetry; apply Nat.ltb_lt; lia).
      exists j, b. repeat split; try assumption; try lia.
      intros j' b' Hj' Hn'. eapply Hmin; [exact Hj'|]. rewrite nth_error_firstn.
      replace (Nat.ltb j' (Z.to_nat n)) with true by (symmetry; apply Nat.ltb_lt; lia). exact Hn'.
    - right. split; [|exact H]. intros j b Hj Hn. eapply (find_byte_None _ _ FB j). rewrite nth_error_firstn.
      replace (Nat.ltb j (Z.to_nat n)) with true by (symmetry; apply Nat.ltb_lt; lia). exact Hn.
  Qed.
Local Open Scope Z_scope.
Lemma readable : forall i, (0 <= i < n)%Z -> NOB i -> exists b, nth_error buf (Z.to_nat i) = Some b.
  Proof using a0 a1 a2 buf OK. ltac2:(PinC.pin_clear [@a0; @a1; @a2; @buf; @OK; @segs; @m; @za; @d_88; @d_96; @ZCA;
    @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96; @ZRG_d_96; @ZIMG]).
    intros i Hi HN. destruct (nth_error buf (Z.to_nat i)) as [b|] eqn:E; [exists b; reflexivity|].
    exfalso. apply nth_error_None in E.
    destruct ok_cases as [(j & b & Hj & Hn & Hb & Hmin & _)|(Hall & Hlen)]; [|lia].
    pose proof (nth_error_lt _ _ _ Hn).
    destruct (Nat.lt_ge_cases j (Z.to_nat i)) as [Hlt|Hge]; [|lia].
    exact (HN _ _ Hlt Hn Hb).
  Qed.
Local Open Scope Z_scope.
Lemma readable8 : forall i, (0 <= i)%Z -> (i + 8 <= n)%Z -> ((A + i) mod 8 = 0)%Z -> NOB i ->
    (Z.to_nat i + 8 <= length buf)%nat.
  Proof using a0 a1 a2 buf OK. ltac2:(PinC.pin_clear [@a0; @a1; @a2; @buf; @OK; @segs; @m; @za; @d_88; @d_96; @ZCA;
    @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96; @ZRG_d_96; @ZIMG]).
    intros i Hi Hi8 Hal HN.
    destruct ok_cases as [(j & b & Hj & Hn & Hb & Hmin & Hsl)|(Hall & Hlen)]; [|lia].
    pose proof (nth_error_lt _ _ _ Hn).
    destruct (Nat.lt_ge_cases j (Z.to_nat i)) as [Hlt|Hge]. { exfalso. exact (HN _ _ Hlt Hn Hb). }
    destruct Hsl as [Hsl|Hsl]; [lia|].
    destruct (Nat.lt_ge_cases j (Z.to_nat i + 8)) as [Hlt8|]; [|lia].
    Z.div_mod_to_equations. lia.
  Qed.
Local Open Scope Z_scope.
Lemma res_found : forall i b, (0 <= i < n)%Z -> NOB i -> nth_error buf (Z.to_nat i) = Some b -> bv_unsigned b = c ->
    memchr_res A c n buf = (A + i)%Z.
  Proof using a0 a1 a2 buf. ltac2:(PinC.pin_clear [@a0; @a1; @a2; @buf; @segs; @m; @za; @d_88; @d_96; @ZCA; @ZOK;
    @ZRO_d_88; @ZRG_d_88; @ZRO_d_96; @ZRG_d_96; @ZIMG]).
    intros i b Hi HN Hn Hb. unfold memchr_res.
    rewrite (find_byte_charact c _ (Z.to_nat i) b); [lia| | exact Hb|].
    - rewrite nth_error_firstn. replace (Nat.ltb _ _) with true by (symmetry; apply Nat.ltb_lt; lia). exact Hn.
    - intros j b' Hj Hn'. rewrite nth_error_firstn in Hn'. destruct (Nat.ltb j (Z.to_nat n)); [|discriminate].
      exact (HN _ _ Hj Hn').
  Qed.
Local Open Scope Z_scope.
Lemma res_none : NOB n -> memchr_res A c n buf = 0%Z.
  Proof using a0 a1 a2 buf. ltac2:(PinC.pin_clear [@a0; @a1; @a2; @buf; @segs; @m; @za; @d_88; @d_96; @ZCA; @ZOK;
    @ZRO_d_88; @ZRG_d_88; @ZRO_d_96; @ZRG_d_96; @ZIMG]).
    intros HN. unfold memchr_res. rewrite find_byte_None_intro; [reflexivity|].
    intros j b Hn. rewrite nth_error_firstn in Hn. destruct (Nat.ltb_spec0 j (Z.to_nat n)); [|discriminate].
    exact (HN j b ltac:(lia) Hn).
  Qed.
Local Open Scope Z_scope.
Lemma b2z_word_zero_iff : forall t, bv_unsigned (Z_to_bv 64 (Z.b2z t)) = 0%Z <-> t = false.
  Proof using a1. intros t. rewrite unsigned_lit by (destruct t; cbn; lia). destruct t; cbn; split; intros; first
    [congruence | lia]. Qed.
End Proofs.
End MemchrPShared_2.
