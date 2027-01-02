(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). Addresses of this build written as names of its symbol module, Symbols.Asan; 2 duplicate
   definitions deleted (one copy of each is kept in asan_agrees_alloc_forced_only/AS/AsanPlanImages.v and
   asan_agrees_alloc_forced_only/AsanW/AImg.v). *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the proof of a_ro_addr now applies the lemma ro_addr_4segs of Lib/Image.v in place
   of a case split on every segment bound. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 2 section lemmas; 17 definitions and
   lemmas that only the ck/ copies used moved to ck/C7.v, and 1 that named them went; the tables' addresses written as
   names of this build's symbol module, Symbols.Asan. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). Addresses of this build written as names of its symbol module, Symbols.Asan, with offsets; 32
   definitions and lemmas that only the ck/ copies used moved to ck/C7.v, and 3 that named them went. *)
(* Modified by Theorem Labs, 2026-12: 2 Local redefinitions of tactics from Stdlib's Zify, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: removed the Require of CkATables, which it does not use. *)
(* Modified by Theorem Labs, 2026-12: 4 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; lines that got too long are broken; 2 comments are removed in the modules CkAImg (1), CkAShadow (1);
   a new comment says what the modules hold; the proofs are the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/CkAImg.v,
   sha256 ba435b1bec58095701f57d3591157ea6779cb3fd4916cc82dc0cd2445eb02fcb;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/CkATables.v,
   sha256 cec75572626e38af77919a6fca88ab79df7153ce96d2222c18bd766c3031b6b1;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/CkAShadow.v,
   sha256 98b42b5eabcff99a0196cf01cdf77f08d2a7239ad37281716fd4a116b749e33c;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/CkAIface.v,
   sha256 d19eed3d593011a3dd8d051f240747706b8da5cc39db4e8d1cca5f5683e2a01d. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/AsanChecksumImageAndStatements.v, SHA-256
   83074bc31a9fc21673efe5b6ca88636063057f5aa5bb711d78fc052aca3df453; this target's programs have no x2n_table;
   addresses, sizes and names are this target's; without the definitions of functions that this target does not have;
   names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/AsanChecksumImageAndStatements.v,
   SHA-256 77f9a590b60d7cf18048056080bfd27e69ee4a28651ada119b524c7da5364588; with the module paths of this target. *)
(* 4 modules, each named after the file that it was; other files name them AsanChecksumImageAndStatements.<module>. What
   they hold:
   - the image of the ASan build and its checksum tables, for the checksum walks: CkAImg;
   - statements about the checksum functions in the ASan build: CkAIface;
   - the shadow memory that the checksum walks of the ASan build read: CkAShadow;
   - no definition or lemma of their own: CkATables. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec MemAnd3More RegsEquivAnd2More Cells MachineStepsAndNumberGoals Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.World Require
  Tgt_zlib_uncompress3_fuzzer_asan.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.cks Require CkTables
  CkModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothChecksumStatementsAndImage_general.

Module CkAImg.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem
  RegsEquivAnd2More.Image.
Export Tgt_zlib_uncompress3_fuzzer_asan.
Import StepFAndExecF.ExecF.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition asegs : list Segment := Tgt_zlib_uncompress3_fuzzer_asan.M.loaded_segments.

Notation rng_aimg RNG := (rng RNG 0x10000 0x66e000).

Definition ACK_ADLER32Z  : Z := Symbols.Asan.s_adler32_z.
Definition ACK_ADLER32   : Z := Symbols.Asan.s_adler32.
End CkAImg.

Module CkATables.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MachineStepsAndNumberGoals.Step Arr RegsEquivAnd2More.Image.
Import CkTables.
Import CkAImg.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).



Section WithSegs.
Variable segs : list Segment.


End WithSegs.

End CkATables.

Module CkAShadow.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  Arr MemAnd3More.Bytes.
Import StepFAndExecF.ExecF Shadow.
Import CkAImg AsanChecksumImageAndStatements.CkATables.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).

Notation rt_got m :=
  (rw_cells asegs m Symbols.Asan.Sec.s_got_p50 [C8 (Z_to_bv 64 Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE);
    C8 (Z_to_bv 64 Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64
    Symbols.Asan.s___asan_shadow_memory_dynamic_address);
                             C8 (Z_to_bv 64 Symbols.Asan.s__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64
                               Symbols.Asan.s__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64
                               Symbols.Asan.s__ZN6__asan11kHighMemEndE)]).
Notation rt_shbase m := (rw_cells asegs m Symbols.Asan.s___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64
  0x7fff8000)]).

Notation rng_aimg_sh RNG := (rng RNG 0x7fffa000 0xcdc00).


Definition shrng (RNG : footprint) (lo hi : Z) : Prop :=
  lo < hi -> rng RNG (shad lo) (shad (hi - 1) + 1 - shad lo).

Import BothChecksumStatementsAndImage_general.CkBShadow.

Definition ck_buf (RNG : footprint) (m : word -> option byte) (A : Z) (bs : list Z) : Prop :=
  bytes_at asegs m A (zb bs)
  /\ Forall (fun b => 0 <= b < 256) bs
  /\ unpoisoned m A (A + Z.of_nat (length bs))
  /\ rng RNG A (Z.of_nat (length bs))
  /\ shrng RNG A (A + Z.of_nat (length bs)).








End CkAShadow.

Module CkAIface.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  Arr MemAnd3More.Bytes.
Import StepFAndExecF.ExecF Shadow.
Import CkTables CkModel.
Import CkAImg AsanChecksumImageAndStatements.CkAShadow.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Notation amem := (word -> option byte).

Definition CK_ADLER32Z_STACK : Z := 160.


Definition ck_postA (FRAME : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (FR : bvmap 5 word) (fc : bv 32) (res : Z) (lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 res) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - FRAME, bv_unsigned sp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp).

Notation ck_entry pc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m :=
  (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      FR (Z_to_bv 64 pc) fc None m (seg_rom asegs)).

Definition adler32_z_stmtA : Prop :=
  forall (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (adler A : Z) (bs : list Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - CK_ADLER32Z_STACK -> KHIGH <= lo ->
  rt_got m -> rt_shbase m ->
  a0 = Z_to_bv 64 adler -> 0 <= adler < 2^64 ->
  a1 = Z_to_bv 64 A -> 1 <= A -> A + Z.of_nat (length bs) <= lo ->
  a2 = Z_to_bv 64 (Z.of_nat (length bs)) ->
  ck_buf RNG m A bs ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (ck_postA CK_ADLER32Z_STACK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc (adler32_z_model adler bs) lo m)
       (ck_entry ACK_ADLER32Z ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).

Definition adler32_z_null_stmtA : Prop :=
  forall (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - CK_ADLER32Z_STACK -> KHIGH <= lo ->
  rt_got m -> rt_shbase m ->
  a1 = Z_to_bv 64 0 -> a2 = Z_to_bv 64 0 ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (ck_postA CK_ADLER32Z_STACK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc 1 lo m)
       (ck_entry ACK_ADLER32Z ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).

Definition adler32_stmtA : Prop :=
  forall (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (adler A v : Z) (bs : list Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - CK_ADLER32Z_STACK -> KHIGH <= lo ->
  rt_got m -> rt_shbase m ->
  a0 = Z_to_bv 64 adler -> 0 <= adler < 2^64 ->
  a1 = Z_to_bv 64 A -> 1 <= A -> A + Z.of_nat (length bs) <= lo ->
  a2 = Z_to_bv 64 v -> 0 <= v < 2^64 -> v mod 2^32 = Z.of_nat (length bs) ->
  ck_buf RNG m A bs ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (ck_postA CK_ADLER32Z_STACK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc (adler32_z_model adler bs) lo m)
       (ck_entry ACK_ADLER32 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).

Definition adler32_null_stmtA : Prop :=
  forall (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - CK_ADLER32Z_STACK -> KHIGH <= lo ->
  rt_got m -> rt_shbase m ->
  a1 = Z_to_bv 64 0 -> a2 = Z_to_bv 64 0 ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (ck_postA CK_ADLER32Z_STACK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc 1 lo m)
       (ck_entry ACK_ADLER32 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).

End CkAIface.
