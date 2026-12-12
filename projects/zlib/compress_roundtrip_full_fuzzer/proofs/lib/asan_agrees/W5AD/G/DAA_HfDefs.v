(* CLONE at zlib DEFAULT allocator words, haR -> haI in code only (pc-inflate                         ,                  (R)): from W5AR/G/DAA_HfDefs.v md5                                 ; global table               (0 hits); per-file table -. Comments below are the source's, unchanged. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* W5AR geo mover (mmap-port           ): W5A/GzDAA/DAA_HfDefs.v md5                                  *)
(* w5a-carry (            ): GzDAA/DAA_HfDefs.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 469ff4fd2ea2ac816d6c94c841b51697 *)
(** * GzDAA.DAA_HfDefs: deflate_huff's frame and loop-head registers on gzio's ASan image (gzio P2a)

    deflate_huff at         keeps a 288-byte frame: 23 slots at sp+0 .. sp+176, then s11 .. s0, ra (the layout
    of tier 1's [A.Z_slowA_defs.slowA_saved]).  The slot at sp+128 is not set by the prologue; the loop's
    FLUSH_BLOCK keeps a shadow address there across its calls, so it is junk ([j128]) at the loop head.  The
    sites are the twins of tier 1's [A.Zg_fastA_defs] ones. *)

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

Definition HA_HEAD : Z := (symaddr (Symbols.Asan.s_deflate_huff + 0x12c)%Z).
Definition HA_FILL_RA : Z := (symaddr (Symbols.Asan.s_deflate_huff + 0x144)%Z).
Definition HA_LIT : Z := (symaddr (Symbols.Asan.s_deflate_huff + 0x15c)%Z).
Definition HA_FBA : Z := (symaddr (Symbols.Asan.s_deflate_huff + 0x28c)%Z).
Definition HA_FBA_RA : Z := (symaddr (Symbols.Asan.s_deflate_huff + 0x2dc)%Z).
Definition HA_BITA_RA : Z := (symaddr (Symbols.Asan.s_deflate_huff + 0x32c)%Z).
Definition HA_MCA_RA : Z := (symaddr (Symbols.Asan.s_deflate_huff + 0x3b0)%Z).
Definition HA_FBA_J : Z := (symaddr (Symbols.Asan.s_deflate_huff + 0x448)%Z).
Definition HA_TAIL : Z := (symaddr (Symbols.Asan.s_deflate_huff + 0x578)%Z).
Definition HA_BRK : Z := (symaddr (Symbols.Asan.s_deflate_huff + 0x580)%Z).
Definition HA_FBC : Z := (symaddr (Symbols.Asan.s_deflate_huff + 0x5a4)%Z).
Definition HA_FBC_RA : Z := (symaddr (Symbols.Asan.s_deflate_huff + 0x650)%Z).
Definition HA_BITC_RA : Z := (symaddr (Symbols.Asan.s_deflate_huff + 0x69c)%Z).
Definition HA_MCC_RA : Z := (symaddr (Symbols.Asan.s_deflate_huff + 0x714)%Z).
Definition HA_FBC_J : Z := (symaddr (Symbols.Asan.s_deflate_huff + 0x7a0)%Z).
Definition HA_SYMQ : Z := (symaddr (Symbols.Asan.s_deflate_huff + 0x5e0)%Z).
Definition HA_FBD : Z := (symaddr (Symbols.Asan.s_deflate_huff + 0x5f4)%Z).
Definition HA_FBD_RA : Z := (symaddr (Symbols.Asan.s_deflate_huff + 0x834)%Z).
Definition HA_BITD_RA : Z := (symaddr (Symbols.Asan.s_deflate_huff + 0x880)%Z).
Definition HA_MCD_RA : Z := (symaddr (Symbols.Asan.s_deflate_huff + 0x8f8)%Z).
Definition HA_FBD_J : Z := (symaddr (Symbols.Asan.s_deflate_huff + 0x984)%Z).
Definition HA_RET1 : Z := (symaddr (Symbols.Asan.s_deflate_huff + 0x9b0)%Z).
Definition HA_EPI : Z := (symaddr (Symbols.Asan.s_deflate_huff + 0x9b4)%Z).

Definition gshA (a : Z) : Z := Z.shiftr a 3 + SHB.

(**         1.4 (deflate_huff at        ): the prologue (        ..        ) sets 21 of the 23 slots.  sp+0 is never
    stored or read in 1.4 ([j0], junk for the whole function); the 1.3.1 slot s + 172 is gone; slots 0 .. 104 of
    1.3.1 sit 8 higher.  sp+128 is the FLUSH_BLOCK shadow-address slot as before ([j128]). *)
Definition hufA_slots (L : dlay) (flush : Z) (j0 j128 : list byte) : list cell :=
  let s := dl_As L in
  [CB 8 j0; C8 (wz (Z.land (s + 160) 7 + 3)); C8 (wz (Z.land (s + 5900) 7 + 3)); C8 (wz (Z.land (s + 172) 7 + 3)); C8 (wz (Z.land (s + 180) 7 + 3));
   C8 (wz flush); C8 (wz 4294967295); C8 (wz (s + 212)); C8 (wz (s + 160)); C8 (wz (s + 5900)); C8 (wz (s + 180));
   C8 (wz (Z.shiftr (s + 96) 3 + SHB)); C8 (wz (s + 96)); C8 (wz (Z.shiftr (s + 172) 3 + SHB)); C8 (wz (s + 152)); C8 (wz s);
   CB 8 j128; C8 (wz SHB); C8 (wz (Z.shiftr (s + 5888) 3 + SHB)); C8 (wz (Z.shiftr (s + 160) 3 + SHB)); C8 (wz (Z.shiftr (s + 5900) 3 + SHB));
   C8 (wz (Z.shiftr (s + 180) 3 + SHB)); C8 (wz (s + 5904))].

Definition FRMH (L : dlay) (flush : Z) (j0 j128 : list byte) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  hufA_slots L flush j0 j128 ++ slowA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

(** at the exits the slot at sp+176 is abstracted ([j176]), as at 1.3.1 *)
Definition hufA_slots2 (L : dlay) (flush : Z) (j0 j128 j176 : list byte) : list cell :=
  let s := dl_As L in
  [CB 8 j0; C8 (wz (Z.land (s + 160) 7 + 3)); C8 (wz (Z.land (s + 5900) 7 + 3)); C8 (wz (Z.land (s + 172) 7 + 3)); C8 (wz (Z.land (s + 180) 7 + 3));
   C8 (wz flush); C8 (wz 4294967295); C8 (wz (s + 212)); C8 (wz (s + 160)); C8 (wz (s + 5900)); C8 (wz (s + 180));
   C8 (wz (Z.shiftr (s + 96) 3 + SHB)); C8 (wz (s + 96)); C8 (wz (Z.shiftr (s + 172) 3 + SHB)); C8 (wz (s + 152)); C8 (wz s);
   CB 8 j128; C8 (wz SHB); C8 (wz (Z.shiftr (s + 5888) 3 + SHB)); C8 (wz (Z.shiftr (s + 160) 3 + SHB)); C8 (wz (Z.shiftr (s + 5900) 3 + SHB));
   C8 (wz (Z.shiftr (s + 180) 3 + SHB)); CB 8 j176].

Definition FRMH2 (L : dlay) (flush : Z) (j0 j128 j176 : list byte) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  hufA_slots2 L flush j0 j128 j176 ++ slowA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

(** the registers at the loop head         (1.4): s2 = shad(s + 172), s4 = s + 96, s6 = SHB, s7 = s + 152 (1.3.1: s2 = SHB,
    s4 = shad(s + 172), s6 = s + 152, s7 = s + 96); the others as at 1.3.1 *)
Definition hufRA (L : dlay) (sp : Z) (gp tp : word) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x29 x30 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -288)) gp tp x5 x6 x7 (wz (s + 212)) (wz (Z.shiftr (s + 96) 3 + SHB)) x10 x11 x12 x13 x14 (wz (Z.shiftr (s + 180) 3 + SHB)) x16 x17
      (wz (Z.shiftr (s + 172) 3 + SHB)) (wz (s + 160)) (wz (s + 96)) (wz (s + 172)) (wz SHB) (wz (s + 152)) (wz (s + 5888)) (wz (s + 180))
      (wz (s + 5900)) (wz s) (wz (s + 5904)) x29 x30 x31.
