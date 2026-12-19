(* pc-inflate U5 (b), 2026-11-04: the UBSan twin of GzIL/RodP (       , HNE-2 plain P5 G6). J6U's rod6_clear (no memory
(* reloc_lits: moved to the unpatched link (             ) *)
   byte on [img_lo, seg2_lo), InflRod6 with ROD6_HI := seg2_lo, as J6P's) from the memory invariant at minigzip-ubsan's
   image: those bytes are its two read-only segments, seg0 r-- [0x10000, 0x16000) and seg1 r-x [0x16000, 0x2f000), and
   mem_inv keeps memory off read-only bytes (Lib/Mem.mem_inv_ro). DU/DUImg.psegs is Tgt_minigzip_fuzzer_ubsan's segment
   list (MgU.Lib.ImageU.usegs has the same body). NEW. *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require InflRod6.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require DUImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma ro_img_u : forall i, 0x10000 <= i < (symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) -> ro_addr DUImg.psegs (wz i) = true.
Proof.
  intros i Hi. unfold ro_addr. rewrite unsigned_lit by lia.
  unfold DUImg.psegs. cbn [find_segment Tgt_minigzip_fuzzer_ubsan.M.loaded_segments Tgt_minigzip_fuzzer_ubsan_loaded_segments
                     seg_base seg_size Tgt_minigzip_fuzzer_ubsan_segment_000 Tgt_minigzip_fuzzer_ubsan_segment_001 Z.of_N].
  destruct (Z_lt_le_dec i (symaddr (Symbols.Ubsan.Sec.s_text / 4096 * 4096)%Z)) as [L|L].
  - replace ((65536 <=? i) && (i + 1 <=? 65536 + 24576))%bool with true
      by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
    reflexivity.
  - replace ((65536 <=? i) && (i + 1 <=? 65536 + 24576))%bool with false
      by (symmetry; apply andb_false_iff; right; apply Z.leb_gt; lia).
    replace ((90112 <=? i) && (i + 1 <=? 90112 + (symaddr ((Symbols.Ubsan.Sec.s_init_array / 4096 * 4096) - (Symbols.Ubsan.Sec.s_text / 4096 * 4096))%Z)))%bool with true
      by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
    reflexivity.
Qed.

Lemma rod6_of_mem_inv_u : forall m, mem_inv DUImg.psegs m -> InflRod6.rod6_clear m.
Proof.
  intros m MI x Hx. unfold InflRod6.ROD6_LO, InflRod6.ROD6_HI in Hx.
  destruct (m x) as [b|] eqn:E; [exfalso| reflexivity].
  pose proof (mem_inv_ro DUImg.psegs m x b MI E) as R.
  rewrite <- (Z_to_bv_bv_unsigned x) in R. rewrite ro_img_u in R by lia. discriminate R.
Qed.
