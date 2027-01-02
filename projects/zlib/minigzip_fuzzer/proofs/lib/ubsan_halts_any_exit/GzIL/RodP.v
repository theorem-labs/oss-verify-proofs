(*         2026-11-02 (HNE-2 plain P5 G6, gzio): J6P's rod6p_clear (no memory byte on [img_lo, seg2_lo), InflRod6p after
   the G6 line ROD6P_HI := seg2_lo) from gzio's memory invariant: those bytes are gzio's two read-only segments,
   seg0 r-- [0x10000, 0x15000) and seg1 r-x [0x15000, 0x2c000), and mem_inv keeps memory off read-only bytes
   (Lib/Mem.mem_inv_ro). GzW/Crc32Iface.ro_tables' computation over the snapshot's segment list. NEW. *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require InflRod6p.
(* TL 02:43Z (            's rename): the snapshot's own constants are Src_'s; at grade SrcO_ is only an alias of Src_.M *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Src_zlib_minigzip_fuzzer_repro.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Src_zlib_minigzip_fuzzer_repro.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma ro_img : forall i, 0x10000 <= i < (symaddr (Symbols.Plain.Sec.s_init_array / 4096 * 4096)%Z) -> ro_addr psegs (wz i) = true.
Proof.
  intros i Hi. unfold ro_addr. rewrite unsigned_lit by lia.
  unfold psegs. cbn [find_segment Src_zlib_minigzip_fuzzer_repro.M.loaded_segments Src_zlib_minigzip_fuzzer_repro_loaded_segments
                     seg_base seg_size Src_zlib_minigzip_fuzzer_repro_segment_000 Src_zlib_minigzip_fuzzer_repro_segment_001 Z.of_N].
  destruct (Z_lt_le_dec i (symaddr (Symbols.Plain.Sec.s_text / 4096 * 4096)%Z)) as [L|L].
  - replace ((65536 <=? i) && (i + 1 <=? 65536 + 20480))%bool with true
      by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
    reflexivity.
  - replace ((65536 <=? i) && (i + 1 <=? 65536 + 20480))%bool with false
      by (symmetry; apply andb_false_iff; right; apply Z.leb_gt; lia).
    replace ((86016 <=? i) && (i + 1 <=? 86016 + (symaddr ((Symbols.Plain.Sec.s_init_array / 4096 * 4096) - (Symbols.Plain.Sec.s_text / 4096 * 4096))%Z)))%bool with true
      by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
    reflexivity.
Qed.

Lemma rod6p_of_mem_inv : forall m, mem_inv psegs m -> InflRod6p.rod6p_clear m.
Proof.
  intros m MI x Hx. unfold InflRod6p.ROD6P_LO, InflRod6p.ROD6P_HI in Hx.
  destruct (m x) as [b|] eqn:E; [exfalso| reflexivity].
  pose proof (mem_inv_ro psegs m x b MI E) as R.
  rewrite <- (Z_to_bv_bv_unsigned x) in R. rewrite ro_img in R by lia. discriminate R.
Qed.
