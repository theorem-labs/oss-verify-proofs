(* CLONE at zlib DEFAULT allocator words, haR -> haI in code only (pc-inflate                         ,                  (R)): from W5AR/G/DAA_RlDefs.v md5                                 ; global table               (0 hits); per-file table -. Comments below are the source's, unchanged. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* W5AR geo mover (mmap-port           ): W5A/GzDAA/DAA_RlDefs.v md5                                  *)
(* w5a-carry (            ): GzDAA/DAA_RlDefs.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta e2defce5311e47589e2b5202f886cf3f *)
(** * GzDAA.DAA_RlDefs: deflate_rle's frame and site registers on gzio's ASan image (gzio P2a)

    deflate_rle at         keeps a 272-byte frame: 21 slots at sp+0 .. sp+160, then s11 .. s0, ra (the layout of
    tier 1's [A.Z_slowA_defs.slowA_saved]).  The prologue never writes the slot at sp+0 ([j0]); the loop's
    FLUSH_BLOCK keeps a shadow address in the slot at sp+120 across its calls, so it is junk ([j120]) at the loop
    head.  [rleRA]: the registers at the loop head        ; [rleRB]: the same after it, where s2 holds
    (s + 96) >> 3 (the scan, the literal, the match and the loop's FLUSH_BLOCK).  As [DAA_HfDefs]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_slowA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_HfModelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_RlModelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition RA_HEAD : Z := 0x905e8.
Definition RA_FILL_RA : Z := 0x90604.
Definition RA_SCAN : Z := (symaddr (Symbols.Asan.s_deflate_rle + 0x190)%Z).
Definition RA_MATCH : Z := (symaddr (Symbols.Asan.s_deflate_rle + 0x39c)%Z).
Definition RA_LIT : Z := (symaddr (Symbols.Asan.s_deflate_rle + 0x554)%Z).
Definition RA_FBA : Z := (symaddr (Symbols.Asan.s_deflate_rle + 0x680)%Z).
Definition RA_FBA_RA : Z := (symaddr (Symbols.Asan.s_deflate_rle + 0x6e0)%Z).
Definition RA_BITA_RA : Z := (symaddr (Symbols.Asan.s_deflate_rle + 0x734)%Z).
Definition RA_MCA_RA : Z := (symaddr (Symbols.Asan.s_deflate_rle + 0x7c0)%Z).
Definition RA_FBA_J : Z := (symaddr (Symbols.Asan.s_deflate_rle + 0x860)%Z).
Definition RA_RET0 : Z := (symaddr (Symbols.Asan.s_deflate_rle + 0xaa4)%Z).
Definition RA_BRK : Z := (symaddr (Symbols.Asan.s_deflate_rle + 0xaac)%Z).
Definition RA_FBC : Z := (symaddr (Symbols.Asan.s_deflate_rle + 0xad0)%Z).
Definition RA_FBC_RA : Z := (symaddr (Symbols.Asan.s_deflate_rle + 0xb88)%Z).
Definition RA_BITC_RA : Z := (symaddr (Symbols.Asan.s_deflate_rle + 0xbdc)%Z).
Definition RA_MCC_RA : Z := (symaddr (Symbols.Asan.s_deflate_rle + 0xc58)%Z).
Definition RA_FBC_J : Z := (symaddr (Symbols.Asan.s_deflate_rle + 0xce4)%Z).
Definition RA_SYMQ : Z := (symaddr (Symbols.Asan.s_deflate_rle + 0xb10)%Z).
Definition RA_FBD : Z := (symaddr (Symbols.Asan.s_deflate_rle + 0xb28)%Z).
Definition RA_FBD_RA : Z := (symaddr (Symbols.Asan.s_deflate_rle + 0xd74)%Z).
Definition RA_BITD_RA : Z := (symaddr (Symbols.Asan.s_deflate_rle + 0xdc8)%Z).
Definition RA_MCD_RA : Z := (symaddr (Symbols.Asan.s_deflate_rle + 0xe44)%Z).
Definition RA_FBD_J : Z := (symaddr (Symbols.Asan.s_deflate_rle + 0xed0)%Z).
Definition RA_RET1 : Z := (symaddr (Symbols.Asan.s_deflate_rle + 0xef8)%Z).
Definition RA_EPI : Z := (symaddr (Symbols.Asan.s_deflate_rle + 0xefc)%Z).

(**         1.4 (deflate_rle at        , frame 256): the prologue (        ..        ) writes all 19 slots
    sp+0 .. sp+144 and nothing else in the function stores to the frame (1.3.1's FLUSH_BLOCK store of s3 to sp+120 is
    gone; s3 keeps shad(s)).  So there is no junk slot: [j0] and [j120] are kept as UNUSED parameters only so that the
    1.3.1 statements (RINVA, RKA, ...) keep their shape. *)
Definition rleA_slots (L : dlay) (flush : Z) (j0 j120 : list byte) : list cell :=
  let s := dl_As L in
  [C8 (wz (Z.land (s + 160) 7 + 3)); C8 (wz (Z.land (s + 172) 7 + 3)); C8 (wz (Z.land (s + 180) 7 + 3)); C8 (wz (s + 180));
   C8 (wz 4294967295); C8 (wz (s + 2504)); C8 (wz (s + 212)); C8 (wz (s + 5900)); C8 (wz (s + 160));
   C8 (wz (Z.shiftr (s + 172) 3 + SHB)); C8 (wz s); C8 (wz (s + 152)); C8 (wz (s + 172)); C8 (wz flush);
   C8 (wz SHB); C8 (wz (s + 5904)); C8 (wz (Z.shiftr (s + 180) 3 + SHB)); C8 (wz (s + 5888)); C8 (wz (Z.shiftr (s + 160) 3 + SHB))].

Definition FRMR (L : dlay) (flush : Z) (j0 j120 : list byte) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  rleA_slots L flush j0 j120 ++ slowA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

(** the registers at the loop head         (1.4): s1 = s + 160, s5 = s + 180, s6 = s + 5900, s7 = s + 172, s8 = s + 96,
    s10 = s + 212, s11 = s (1.3.1: s1 = s + 180, s5 = s + 96, s6 = s + 160, s7 = s, s8 = s + 172, s10 = s + 5900,
    s11 = s + 212); t2 .. t5, s0, s3, s4, s9 as at 1.3.1 *)
Definition rleRA (L : dlay) (sp : Z) (gp tp : word) (x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x18 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -256)) gp tp x5 x6 (wz SHB) (wz 259) (wz (s + 160)) x10 x11 x12 x13 x14 x15 x16 x17 x18
      (wz 3) (wz (Z.shiftr (s + 172) 3 + SHB)) (wz (s + 180)) (wz (s + 5900)) (wz (s + 172)) (wz (s + 96)) (wz (s + 152)) (wz (s + 212)) (wz s)
      (wz (s + 5888)) (wz (s + 5904)) (wz (Z.shiftr (s + 180) 3 + SHB)) x31.

(** after the head: s2 = (s + 96) >> 3 *)
Definition rleRB (L : dlay) (sp : Z) (gp tp : word) (x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x31 : word) : bvmap 5 word :=
  rleRA L sp gp tp x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 (wz (Z.shiftr (dl_As L + 96) 3)) x31.

(** the loop's break         (1.4), after fill_window: t4 not reloaded *)
Definition rleRT (L : dlay) (sp : Z) (gp tp : word) (x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x29 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -256)) gp tp x5 x6 (wz SHB) (wz 259) (wz (s + 160)) x10 x11 x12 x13 x14 x15 x16 x17 (wz (Z.shiftr (s + 96) 3))
      (wz 3) (wz (Z.shiftr (s + 172) 3 + SHB)) (wz (s + 180)) (wz (s + 5900)) (wz (s + 172)) (wz (s + 96)) (wz (s + 152)) (wz (s + 212)) (wz s)
      (wz (s + 5888)) x29 (wz (Z.shiftr (s + 180) 3 + SHB)) x31.
