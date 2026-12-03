(* W5BD clone (                         ,                       ): W5BR/G/DAB_RlDefs.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/GzDAA/DAB_RlDefs.v md5                                  *)
(*              (pc-inflate, RT-both DAB relocations): W5B/GzDAA/DAB_RlDefs.v from live:BOBGzDAB/DAB_RlDefs.v, source md5                                  *)
(** * GzDAB.DAB_RlDefs: deflate_rle's frame and site registers on gzio's both (ASan + UBSan) image (gzio 2b, B rle arm)

    deflate_rle at         keeps a 208-byte frame: 13 slots at sp+0 .. sp+96, then s11 .. s0, ra at sp+104 .. sp+200
    (the layout of [W5BR.G.Z_slowA_defs.slowA_saved]).  The prologue never writes the slot at sp+0 ([j0]).  Every UBSan
    check of the function branches to the one trap [RB_TRAP] (an unimp), which [W5B.BOBB.Z_bkit.uwalk] steps past.
    [rleRA]: the registers at the loop head         (t1 = -1, t2 = s + 5904 and t3 = the shadow address of
    match_length are live there: the head's paths read them without reloading); [rleRB]: the same after the head's
    first steps, where s9 holds (s + 96) >> 3 (the scan, the literal and the match).  The twin of
    [GzDAA.DAA_RlDefs] on B's frame, in [B.Zg_fastA_defs]' form (junk slots as words). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Import Shadow ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_iface2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition RB_ENTRY : Z := 0x9001c.
Definition RB_HEAD : Z := 0x90110.
Definition RB_FILL_RA : Z := 0x90130.
Definition RB_SCAN : Z := 0x90180.
Definition RB_SCAN_LOOP : Z := 0x9023c.
Definition RB_SCAN_EXIT : Z := 0x905f4.
Definition RB_MLQ : Z := 0x903bc.
Definition RB_MATCH : Z := 0x903d0.
Definition RB_LIT : Z := 0x90618.
Definition RB_FBA : Z := 0x907e0.
Definition RB_FBA_RA : Z := 0x90864.
Definition RB_FPA_RA : Z := 0x90894.
Definition RB_RET0 : Z := 0x90b0c.
Definition RB_TAIL : Z := 0x90b14.
Definition RB_FBC : Z := 0x90b38.
Definition RB_FBC_RA : Z := 0x90c2c.
Definition RB_FPC_RA : Z := 0x90c5c.
Definition RB_SYMQ : Z := 0x90b90.
Definition RB_FBD : Z := 0x90bac.
Definition RB_FBD_RA : Z := 0x90d04.
Definition RB_FPD_RA : Z := 0x90d34.
Definition RB_RET1 : Z := 0x90d68.
Definition RB_EPI : Z := 0x90d6c.
Definition RB_TRAP : Z := 0x90da8.

(** the 13 slots at sp+0 .. sp+96: junk, the three shadow-partial bounds of match_length / lookahead / strstart,
    0xffffffff, s + 2504 and its complement, &block_start, flush, the shadow of match_length, &sym_end, &dyn_ltree and
    its complement *)
Definition rleB_slots (L : dlay) (flush : Z) (j0 : word) : list cell :=
  let s := dl_As L in
  [C8 j0; C8 (wz (Z.land (s + 160) 7 + 3)); C8 (wz (Z.land (s + 180) 7 + 3)); C8 (wz (Z.land (s + 172) 7 + 3));
   C8 (wz 4294967295); C8 (wz (s + 2504)); C8 (wnot (s + 2504)); C8 (wz (s + 152)); C8 (wz flush);
   C8 (wz (Z.shiftr (s + 160) 3 + SHB)); C8 (wz (s + 5904)); C8 (wz (s + 212)); C8 (wnot (s + 212))].

Definition FRMR (L : dlay) (flush : Z) (j0 : word) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  rleB_slots L flush j0 ++ slowA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

(** the registers at the loop head         *)
Definition rleRA (L : dlay) (sp : Z) (gp tp : word) (x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x29 x30 x31 : word)
    : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -208)) gp tp x5 (wz (-1)) (wz (s + 5904)) (wz s) (wz (s + 172)) x10 x11 x12 x13 x14 x15 x16 x17
      (wz SHB) (wz (s + 96)) (wz (Z.shiftr (s + 180) 3 + SHB)) (wz (s + 160)) (wz (s + 180)) (wz (s + 5900))
      (wz (s + 5888)) x25 x26 (wz (Z.shiftr (s + 172) 3 + SHB)) (wz (Z.shiftr (s + 160) 3 + SHB)) x29 x30 x31.

(** after the head's first steps (       ): s9 = (s + 96) >> 3 *)
Definition rleRB (L : dlay) (sp : Z) (gp tp : word) (x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 : word)
    : bvmap 5 word :=
  rleRA L sp gp tp x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 (wz (Z.shiftr (dl_As L + 96) 3)) x26 x29 x30 x31.

(** the loop's break to the tail (       ), straight after fill_window: t1, t2, t3 and t4 .. t6 are the callee's *)
Definition rleRT (L : dlay) (sp : Z) (gp tp : word) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word)
    : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -208)) gp tp x5 x6 x7 (wz s) (wz (s + 172)) x10 x11 x12 x13 x14 x15 x16 x17
      (wz SHB) (wz (s + 96)) (wz (Z.shiftr (s + 180) 3 + SHB)) (wz (s + 160)) (wz (s + 180)) (wz (s + 5900))
      (wz (s + 5888)) (wz (Z.shiftr (s + 96) 3)) x26 (wz (Z.shiftr (s + 172) 3 + SHB)) x28 x29 x30 x31.

Definition SH96r (L : dlay) : word := wz (Z.shiftr (dl_As L + 96) 3).
Definition SH152r (L : dlay) : word := wz (Z.shiftr (dl_As L + 152) 3 + SHB).
