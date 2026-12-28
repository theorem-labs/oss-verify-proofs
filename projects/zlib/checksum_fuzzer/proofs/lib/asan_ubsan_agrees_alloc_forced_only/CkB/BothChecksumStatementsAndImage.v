(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); Proof using lines that clear unused section variables on 2 section lemmas;
   17 definitions and lemmas that only the ck/ copies used moved to ck/C8.v, and 1 that named them went; the tables'
   addresses written as names of this build's symbol module, Symbols.AsanUbsan. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires). Addresses of this build written as names of its symbol module,
   Symbols.AsanUbsan; 32 definitions and lemmas that only the ck/ copies used moved to ck/C8.v, and 3 that named them
   went. *)
(* Modified by Theorem Labs, 2026-12: 2 Local redefinitions of tactics from Stdlib's Zify, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a Require sentence that named both kinds is split in two; removed the Require of CkBTables, which it does not use. *)
(* Modified by Theorem Labs, 2026-12: 3 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; lines that got too long are broken; 1 comment is removed in the module CkBShadow; a new comment says
   what the modules hold; the proofs are the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/CkB/CkBTables.v,
   sha256 400b90b9f101b56a43157c86a95afb8f9541c994b21b33e8fa5ad89ec1a3295e;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/CkB/CkBShadow.v,
   sha256 acb7595ad22b8a7fc218e6d429cbd57e30f84118d68d9c4537481c4558b49591;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/CkB/CkBIface.v,
   sha256 d665e6e0370bba4f364dbafdb507999f077625b5770cc2682b79ac25bcd38ac0. *)
(* 3 modules, each named after the file that it was; other files name them BothChecksumStatementsAndImage.<module>.
   What they hold:
   - statements about the checksum functions in the ASan+UBSan build: CkBIface;
   - the shadow memory that the checksum walks of the ASan+UBSan build read: CkBShadow;
   - the addresses of the checksum tables in the image of the ASan+UBSan build, and adler32's constant in that image:
     CkBTables. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Mem Cells MachineStepsAndNumberGoals Arr Image Frame Bytes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require CkTables CkModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require CkBImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel Symbols.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require ExecF Shadow.

Module CkBTables.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step Arr Image.
Import CkTables.
Import CkBImg.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition ACRCTAB   : Z := Symbols.AsanUbsan.s_crc_table.
Definition ABRAID    : Z := Symbols.AsanUbsan.s_crc_braid_table.
Definition AX2N      : Z := Symbols.AsanUbsan.Sec.s_rodata_p12600.
Definition AADLMAGIC : Z := 0x10310.



Section WithSegs.
Variable segs : list Segment.


End WithSegs.





Lemma adl_magic_bytesA : forall m, mem_inv asegs m -> bytes_at asegs m AADLMAGIC (le8 (Z_to_bv 64 AMAGIC)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI | unfold AADLMAGIC; lia | unfold AADLMAGIC; cbn; lia |].
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.





Lemma adl_magic_read : forall m a, mem_inv asegs m -> a = wa AADLMAGIC ->
  ov_read_bytes asegs m a 8 = Some (le8 (Z_to_bv 64 AMAGIC)).
Proof.
  intros m a MI ->. pose proof (adl_magic_bytesA m MI) as B.
  pose proof (bytes_at_ov_read asegs m AADLMAGIC _ 0 8 B ltac:(cbn; lia)) as R.
  rewrite Z.add_0_r in R. exact R.
Qed.
End CkBTables.

Module CkBShadow.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr Bytes.
Import ExecF Shadow.
Import CkBImg BothChecksumStatementsAndImage.CkBTables.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma no_image_asan : forall s1 s2, 0x5f7000 <= s1 -> no_image asegs s1 s2.
Proof. intros s1 s2 H z Hz. apply ref_find_segment_none; lia. Qed.

Notation rt_got m :=
  (rw_cells asegs m 0x998c8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv
    64 Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64
    Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address);
                             C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64
                               Symbols.AsanUbsan.s__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64
                               Symbols.AsanUbsan.s__ZN6__asan11kHighMemEndE)]).
Notation rt_shbase m := (rw_cells asegs m Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64
  0x7fff8000)]).

Notation rng_aimg_sh RNG := (rng RNG 0x7fffa000 0xbce00).


Definition shrng (RNG : footprint) (lo hi : Z) : Prop :=
  lo < hi -> rng RNG (shad lo) (shad (hi - 1) + 1 - shad lo).


Lemma shrng_rng : forall RNG lo hi, shrng RNG lo hi -> lo < hi -> rng RNG (shad lo) (shad (hi - 1) + 1 - shad lo).
Proof. intros RNG lo hi H L. exact (H L). Qed.












Definition ck_sh (m : word -> option byte) : Prop :=
  shadow_bytes m (shad ACRCTAB) (shad ACRCTAB + 128) (fun _ => 0)
  /\ shadow_bytes m (shad ABRAID) (shad ABRAID + 512) (fun _ => 0)
  /\ shadow_bytes m (shad AX2N) (shad AX2N + 16) (fun _ => 0).


Local Ltac lit_le := apply (proj1 (Z.leb_le _ _)); vm_compute; reflexivity.






Definition zb (l : list Z) : list byte := map (fun z => Z_to_bv 8 z) l.
Lemma zb_app : forall a b, zb (a ++ b) = zb a ++ zb b.
Proof. intros. unfold zb. apply map_app. Qed.

Definition ck_buf (RNG : footprint) (m : word -> option byte) (A : Z) (bs : list Z) : Prop :=
  bytes_at asegs m A (zb bs)
  /\ Forall (fun b => 0 <= b < 256) bs
  /\ unpoisoned m A (A + Z.of_nat (length bs))
  /\ rng RNG A (Z.of_nat (length bs))
  /\ shrng RNG A (A + Z.of_nat (length bs)).








Lemma firstn_S_nth : forall (l : list Z) k, (k < length l)%nat -> firstn (S k) l = firstn k l ++ [nth k l 0].
Proof.
  induction l as [|x l IH]; intros k Hk; cbn in Hk; [lia|].
  destruct k as [|k]; [reflexivity|]. cbn [firstn nth app]. f_equal. apply IH. lia.
Qed.
End CkBShadow.

Module CkBIface.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr Bytes.
Import ExecF Shadow.
Import CkTables CkModel.
Import CkBImg BothChecksumStatementsAndImage.CkBShadow.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Notation amem := (word -> option byte).

Definition CK_CRC32Z_STACK  : Z := 144.
Definition CK_COMBINE_STACK : Z := 16.
Definition CK_GEN_STACK     : Z := 16.
Definition CK_ADLER32Z_STACK : Z := 176.
Definition CK_FUZZ_STACK    : Z := 288.


Definition ck_postA (FRAME : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (FR : bvmap 5 word) (fc : bv 32) (res : Z) (lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 res) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - FRAME, bv_unsigned sp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp).

Definition ck_leaf_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (FR : bvmap 5 word) (fc : bv 32) (res : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 res) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None m (seg_rom asegs).

Notation ck_entry pc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m :=
  (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      FR (Z_to_bv 64 pc) fc None m (seg_rom asegs)).


Definition crc32_z_stmtA : Prop :=
  forall (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (c A : Z) (bs : list Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - CK_CRC32Z_STACK -> KHIGH <= lo ->
  rt_got m -> rt_shbase m -> ck_sh m ->
  a0 = Z_to_bv 64 c -> 0 <= c < 2^64 ->
  a1 = Z_to_bv 64 A -> 1 <= A -> A + Z.of_nat (length bs) <= lo ->
  a2 = Z_to_bv 64 (Z.of_nat (length bs)) ->
  ck_buf RNG m A bs ->
  rng_aimg RNG -> rng_aimg_sh RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (ck_postA CK_CRC32Z_STACK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc (crc32_z_model A c bs) lo m)
       (ck_entry ACK_CRC32Z ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).

Definition crc32_z_null_stmtA : Prop :=
  forall (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - CK_CRC32Z_STACK -> KHIGH <= lo ->
  a1 = Z_to_bv 64 0 ->
  rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (ck_postA CK_CRC32Z_STACK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc 0 lo m)
       (ck_entry ACK_CRC32Z ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).

Definition crc32_stmtA : Prop :=
  forall (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (c A v : Z) (bs : list Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - CK_CRC32Z_STACK -> KHIGH <= lo ->
  rt_got m -> rt_shbase m -> ck_sh m ->
  a0 = Z_to_bv 64 c -> 0 <= c < 2^64 ->
  a1 = Z_to_bv 64 A -> 1 <= A -> A + Z.of_nat (length bs) <= lo ->
  a2 = Z_to_bv 64 v -> 0 <= v < 2^64 -> v mod 2^32 = Z.of_nat (length bs) ->
  ck_buf RNG m A bs ->
  rng_aimg RNG -> rng_aimg_sh RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (ck_postA CK_CRC32Z_STACK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc (crc32_z_model A c bs) lo m)
       (ck_entry ACK_CRC32 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).

Definition crc32_null_stmtA : Prop :=
  forall (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - CK_CRC32Z_STACK -> KHIGH <= lo ->
  a1 = Z_to_bv 64 0 ->
  rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (ck_postA CK_CRC32Z_STACK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc 0 lo m)
       (ck_entry ACK_CRC32 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).


Definition crc32_combine_stmtA : Prop :=
  forall (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (crc1 crc2 len2 : Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - CK_COMBINE_STACK -> KHIGH <= lo ->
  rt_got m -> rt_shbase m -> ck_sh m ->
  a0 = Z_to_bv 64 crc1 -> a1 = Z_to_bv 64 crc2 -> a2 = Z_to_bv 64 len2 ->
  0 <= crc1 < 2^32 -> 0 <= crc2 < 2^64 -> 0 <= len2 < 2^63 ->
  rng_aimg RNG -> rng_aimg_sh RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (ck_postA CK_COMBINE_STACK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc (crc32_combine crc1 crc2 len2) lo m)
       (ck_entry ACK_COMBINE ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).

Definition crc32_combine_gen_stmtA : Prop :=
  forall (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (len2 : Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - CK_GEN_STACK -> KHIGH <= lo ->
  rt_got m -> rt_shbase m -> ck_sh m ->
  a0 = Z_to_bv 64 len2 -> 0 <= len2 < 2^63 ->
  rng_aimg RNG -> rng_aimg_sh RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (ck_postA CK_GEN_STACK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc (crc32_combine_gen len2) lo m)
       (ck_entry ACK_GEN ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).

Definition crc32_combine_op_stmtA : Prop :=
  forall (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem) (crc1 crc2 op : Z),
  a0 = Z_to_bv 64 crc1 -> a1 = Z_to_bv 64 crc2 -> a2 = Z_to_bv 64 op ->
  0 <= crc1 < 2^32 -> 0 <= crc2 < 2^64 -> 0 <= op < 2^64 -> op mod 2^32 <> 0 ->
  evtF asegs RNG (ck_leaf_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc (crc32_combine_op crc1 crc2 op) m)
       (ck_entry ACK_OP ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).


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

Definition adler32_combine_stmtA : Prop :=
  forall (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem) (ad1 ad2 len2 : Z),
  mem_inv asegs m ->
  a0 = Z_to_bv 64 ad1 -> a1 = Z_to_bv 64 ad2 -> a2 = Z_to_bv 64 len2 ->
  0 <= ad1 < 2^64 -> 0 <= ad2 < 2^64 -> 0 <= len2 < 2^63 ->
  rng_aimg RNG ->
  evtF asegs RNG (ck_leaf_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc (adler32_combine_model ad1 ad2 len2) m)
       (ck_entry ACK_ADLCOMB ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).

Definition ck_fuzz_stmtA : Prop :=
  forall (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (D n : Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - CK_FUZZ_STACK -> KHIGH <= lo ->
  rt_got m -> rt_shbase m -> ck_sh m ->
  a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> 0 <= n < 2^64 -> 1 <= D < 2^64 ->
  (1 <= n <= 2^20 -> exists bs, Z.of_nat (length bs) = n /\ ck_buf RNG m D bs /\ 1 <= D /\ D + n <= lo) ->
  rng_aimg RNG -> rng_aimg_sh RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (ck_postA CK_FUZZ_STACK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc 0 lo m)
       (ck_entry ACK_FUZZ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).
End CkBIface.
