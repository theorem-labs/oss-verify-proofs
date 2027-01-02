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
(* 4 modules, each named after the file that it was; other files name them AsanChecksumImageAndStatements.<module>.
   What they hold:
   - the image of the ASan build and its checksum tables, for the checksum walks: CkAImg, CkATables;
   - statements about the checksum functions in the ASan build: CkAIface;
   - the shadow memory that the checksum walks of the ASan build read: CkAShadow. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Mem Image Cells MachineStepsAndNumberGoals Arr Frame Bytes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Tgt_checksum_fuzzer_asan.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require CkTables CkModel.

Module CkAImg.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Image.
Export Tgt_checksum_fuzzer_asan.
Import ExecF.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition asegs : list Segment := Tgt_checksum_fuzzer_asan.M.loaded_segments.

Definition a_ro_lo   : Z := 0x10000.   Definition a_ro_hi   : Z := 0x31000.
Definition a_text_lo : Z := 0x31000.   Definition a_text_hi : Z := 0x99000.
Definition a_rw1_lo  : Z := 0x99000.   Definition a_rw1_hi  : Z := 0x9b000.
Definition a_rw2_lo  : Z := 0x9b000.   Definition a_rw2_hi  : Z := 0x5f7000.
Definition AIMG_TOP : Z := 0x5f7000.

Definition asan_reserved : list (Z * Z) :=
  [(0x10000, 0x21000); (0x31000, 0x68000); (0x99000, 0x2000); (0x9b000, 0x55c000)].

Lemma reservedZ_asan : reservedZ asegs = asan_reserved.
Proof. vm_compute. reflexivity. Qed.

Lemma segments_reserved_asan :
  segments_reserved asegs =
  [(Z_to_bv 64 0x10000, Z_to_bv 64 0x21000); (Z_to_bv 64 0x31000, Z_to_bv 64 0x68000);
   (Z_to_bv 64 0x99000, Z_to_bv 64 0x2000); (Z_to_bv 64 0x9b000, Z_to_bv 64 0x55c000)].
Proof. vm_compute. reflexivity. Qed.

Lemma reserved_top_asan : reserved_top (segments_reserved asegs) = 0x5f7000.
Proof. vm_compute. reflexivity. Qed.

Lemma a_seg_flags :
  map (fun s => (Z.of_N (seg_base s), Z.of_N (seg_size s), seg_readable s, seg_writable s, seg_executable s)) asegs
  = [(0x10000, 0x21000, true, false, false); (0x31000, 0x68000, true, false, true);
     (0x99000, 0x2000, true, true, false); (0x9b000, 0x55c000, true, true, false)].
Proof. vm_compute. reflexivity. Qed.

Lemma a_find_segment_1 : forall z, 0 <= z ->
  find_segment asegs z 1 =
    if (0x10000 <=? z) && (z + 1 <=? 0x31000) then Some Tgt_checksum_fuzzer_asan_segment_000
    else if (0x31000 <=? z) && (z + 1 <=? 0x99000) then Some Tgt_checksum_fuzzer_asan_segment_001
    else if (0x99000 <=? z) && (z + 1 <=? 0x9b000) then Some Tgt_checksum_fuzzer_asan_segment_002
    else if (0x9b000 <=? z) && (z + 1 <=? 0x5f7000) then Some Tgt_checksum_fuzzer_asan_segment_003
    else None.
Proof. intros z Hz. reflexivity. Qed.

Lemma a_ro_addr : forall a : word,
  ro_addr asegs a = ((0x10000 <=? bv_unsigned a) && (bv_unsigned a <? 0x99000))%bool.
Proof.
  intros a. pose proof (bv_unsigned_in_range 64 a) as [R _].
  eapply ro_addr_4segs; [exact (a_find_segment_1 _ R)|..]; first [reflexivity | lia].
Qed.


Lemma ref_find_segment_none : forall z n, 1 <= n -> (z + n <= 0x10000 \/ 0x5f7000 <= z) ->
  find_segment asegs z n = None.
Proof.
  intros z n Hn Hz. unfold asegs, Tgt_checksum_fuzzer_asan.M.loaded_segments, Tgt_checksum_fuzzer_asan_loaded_segments. cbn [find_segment].
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_asan_segment_000)) with 0x10000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_checksum_fuzzer_asan_segment_000)) with 0x21000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_asan_segment_001)) with 0x31000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_checksum_fuzzer_asan_segment_001)) with 0x68000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_asan_segment_002)) with 0x99000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_checksum_fuzzer_asan_segment_002)) with 0x2000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_asan_segment_003)) with 0x9b000 by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_checksum_fuzzer_asan_segment_003)) with 0x55c000 by (vm_compute; reflexivity).
  destruct (Z.leb_spec0 0x10000 z); destruct (Z.leb_spec0 (z + n) (0x10000 + 0x21000)); cbn [andb]; try lia;
  destruct (Z.leb_spec0 0x31000 z); destruct (Z.leb_spec0 (z + n) (0x31000 + 0x68000)); cbn [andb]; try lia;
  destruct (Z.leb_spec0 0x99000 z); destruct (Z.leb_spec0 (z + n) (0x99000 + 0x2000)); cbn [andb]; try lia;
  destruct (Z.leb_spec0 0x9b000 z); destruct (Z.leb_spec0 (z + n) (0x9b000 + 0x55c000)); cbn [andb]; try lia; reflexivity.
Qed.

Lemma ref_ro_addr_false : forall x : word,
  (bv_unsigned x + 1 <= 0x10000 \/ 0x5f7000 <= bv_unsigned x)%Z -> ro_addr asegs x = false.
Proof. intros x Hx. unfold ro_addr. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_memory_read_none : forall (x : word) n,
  (1 <= Z.of_N n)%Z -> (bv_unsigned x + Z.of_N n <= 0x10000 \/ 0x5f7000 <= bv_unsigned x)%Z -> memory_read asegs x n = None.
Proof. intros x n Hn Hx. unfold memory_read. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_wview_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= 0x10000 \/ 0x5f7000 <= bv_unsigned x)%Z -> wview asegs m x = m x.
Proof.
  intros m x Hx. unfold wview. destruct (m x); [reflexivity|]. rewrite ref_find_segment_none by lia. reflexivity.
Qed.

Lemma ref_seg_rom_none : forall (x : word),
  (bv_unsigned x + 1 <= 0x10000 \/ 0x5f7000 <= bv_unsigned x)%Z -> seg_rom asegs x = None.
Proof. intros x Hx. unfold seg_rom. rewrite ref_memory_read_none by (cbn; lia). reflexivity. Qed.

Lemma ref_mrd_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= 0x10000 \/ 0x5f7000 <= bv_unsigned x)%Z -> mrd asegs m x = m x.
Proof. intros m x Hx. unfold mrd. destruct (m x); [reflexivity|]. apply ref_seg_rom_none. exact Hx. Qed.

Notation rng_aimg RNG := (rng RNG 0x10000 0x5e7000).

Definition ACK_FUZZ      : Z := Symbols.Asan.s_LLVMFuzzerTestOneInput.
Definition ACK_CRC32Z    : Z := Symbols.Asan.s_crc32_z.
Definition ACK_CRC32     : Z := Symbols.Asan.s_crc32.
Definition ACK_COMBINE   : Z := Symbols.Asan.s_f_81c4c.
Definition ACK_GEN       : Z := Symbols.Asan.s_f_81ae0.
Definition ACK_OP        : Z := Symbols.Asan.s_f_81bd8.
Definition ACK_ADLER32Z  : Z := Symbols.Asan.s_adler32_z.
Definition ACK_ADLER32   : Z := Symbols.Asan.s_adler32.
Definition ACK_ADLCOMB   : Z := Symbols.Asan.s_f_82764.
Definition ACK_REPORT_LOAD1 : Z := Symbols.Asan.s___asan_report_load1.
Definition ACK_REPORT_LOAD4 : Z := Symbols.Asan.s___asan_report_load4.
Definition ACK_ASSERT_FAIL  : Z := Symbols.Asan.s___assert_fail.
End CkAImg.

Module CkATables.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step Arr Image.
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
Definition ACRCTAB   : Z := Symbols.Asan.s_crc_table.
Definition ABRAID    : Z := Symbols.Asan.s_crc_braid_table.
Definition AX2N      : Z := Symbols.Asan.Sec.s_rodata_p12680.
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
End CkATables.

Module CkAShadow.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr Bytes.
Import ExecF Shadow.
Import CkAImg AsanChecksumImageAndStatements.CkATables.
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
  (rw_cells asegs m Symbols.Asan.Sec.s_got_p50 [C8 (Z_to_bv 64 Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE);
    C8 (Z_to_bv 64 Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64
    Symbols.Asan.s___asan_shadow_memory_dynamic_address);
                             C8 (Z_to_bv 64 Symbols.Asan.s__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64
                               Symbols.Asan.s__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64
                               Symbols.Asan.s__ZN6__asan11kHighMemEndE)]).
Notation rt_shbase m := (rw_cells asegs m Symbols.Asan.s___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64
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
End CkAShadow.

Module CkAIface.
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
Import CkAImg AsanChecksumImageAndStatements.CkAShadow.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Notation amem := (word -> option byte).

Definition CK_CRC32Z_STACK  : Z := 144.
Definition CK_COMBINE_STACK : Z := 16.
Definition CK_GEN_STACK     : Z := 16.
Definition CK_ADLER32Z_STACK : Z := 160.
Definition CK_FUZZ_STACK    : Z := 272.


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
  a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> 0 <= n < 2^64 ->
  (1 <= n <= 2^20 -> exists bs, Z.of_nat (length bs) = n /\ ck_buf RNG m D bs /\ 1 <= D /\ D + n <= lo) ->
  rng_aimg RNG -> rng_aimg_sh RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (ck_postA CK_FUZZ_STACK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc 0 lo m)
       (ck_entry ACK_FUZZ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).
End CkAIface.
