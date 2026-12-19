(** * GzUW.UW_Hf_defs —deflate_huff's sites, frame and loop-head registers on gzio_fuzzer's patched UBSan link
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
(* reloc_lits: moved to the unpatched link (gu-mu) *)
    (U-B2 row 15, port-design, 2026-10-22)

    deflate_huff at 0x21490 (864 bytes; compress's U link 0x18a18 + 0x8a78, the same code) keeps a 64-byte frame:
    s5, s4, s3, s2, s1, s0, ra at sp+8 .. sp+56 (sp+0 is not written).  It traps (0x217ec) unless [s] is 8-aligned,
    and on each UBSan pointer-overflow check.  The loop head 0x214dc holds s0 = s, s1 = flush, s2 = 0xffffffff,
    s3 = s + 5888 (the pending block's [sym_buf] record), s4 = s + 212, s5 = ~(s + 212).  The sites are those of
    plain lineage's GzDA Hf walks and of GzDAA.DAA_HfDefs on the ASan link (the same C code, without shadow checks). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* deflate_huff's entry 0x21490 is GzUW.UW_DA_Stmt's [Z_DEFLATE_HUFF] (learnings-courier's statement file) *)
Definition UH_HEAD : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x4c)%Z).
Definition UH_FILL_RA : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x5c)%Z).
Definition UH_LIT : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x64)%Z).
Definition UH_FBA : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x15c)%Z).
Definition UH_FBA_RA : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x1c8)%Z).
Definition UH_FPA_RA : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x1d8)%Z).
Definition UH_AOUT : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x1d8)%Z).
Definition UH_TAIL : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x1f4)%Z).
Definition UH_FBB : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x204)%Z).
Definition UH_SYMC : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x24c)%Z).
Definition UH_FBC : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x254)%Z).
Definition UH_FINB : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x2c8)%Z).
Definition UH_FINC : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x334)%Z).
Definition UH_SET1 : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x34c)%Z).
Definition UH_RET0 : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x244)%Z).
Definition UH_BRK : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x24c)%Z).
Definition UH_FBC_RA : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x2b8)%Z).
Definition UH_FPC_RA : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x2c8)%Z).
Definition UH_FBD_RA : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x324)%Z).
Definition UH_FPD_RA : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x334)%Z).
Definition UH_EPI : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x350)%Z).
Definition UH_TRAP : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x374)%Z).

(* the frame ([huffU_frame]) and the loop-head registers ([hufRU]) are in GzUW.UW_Hf_kit, over the caller's
   [sregs] as P.Z_slow_kit's shapes are *)
