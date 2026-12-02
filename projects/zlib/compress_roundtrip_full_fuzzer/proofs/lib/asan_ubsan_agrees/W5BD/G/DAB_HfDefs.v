(* W5BD clone (                         ,                       ): W5BR/G/DAB_HfDefs.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/GzDAA/DAB_HfDefs.v md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*              (pc-inflate, RT-both DAB relocations): W5B/GzDAA/DAB_HfDefs.v from live:BOBGzDAB/DAB_HfDefs.v, source md5                                  *)
(** * GzDAB.DAB_HfDefs — deflate_huff's frame, sites and loop-head registers on gzio's combined image B
    (port-design-2,           )

    deflate_huff at         keeps a 208-byte frame: 13 slots at sp+0 .. sp+96, then s11 .. s0, ra (the layout of
    W5BR.G.Z_slowA_defs.slowA_saved).  The prologue fills every slot; s10 is not set, so it is junk at the loop head
    (the loop's FLUSH_BLOCK keeps a shadow address there across its calls).  All UBSan checks branch to the one
    `unimp` at [HB_TRAP]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_defs.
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

Definition HB_ENTRY : Z := 0x8f6fc.
(** the loop head (lookahead's shadow check), the fill_window call's return, the literal (match_length = 0) *)
Definition HB_HEAD : Z := 0x8f808.
Definition HB_FILL_RA : Z := 0x8f820.
Definition HB_LIT : Z := 0x8f830.
(** the loop's FLUSH_BLOCK(s, 0): its _tr_flush_block / flush_pending returns *)
Definition HB_FBA : Z := 0x8fa00.
Definition HB_FBA_RA : Z := 0x8fa94.
Definition HB_FPA_RA : Z := 0x8fac4.
(** no lookahead after the fill: flush == Z_NO_FLUSH returns need_more, else the tail *)
Definition HB_NOLA : Z := 0x8fbe4.
Definition HB_RET0 : Z := 0x8fc68.
(** the tail (insert = 0, then the Z_FINISH and sym_next tests), reached from [HB_NOLA] with a3 = flush <> 0 *)
Definition HB_TAIL : Z := 0x8fbec.
(** the tail's FLUSH_BLOCK(s, 1) (Z_FINISH) and FLUSH_BLOCK(s, 0) (sym_next <> 0) *)
Definition HB_FBC : Z := 0x8fc0c.
Definition HB_FBC_RA : Z := 0x8fd08.
Definition HB_FPC_RA : Z := 0x8fd38.
Definition HB_SYMQ : Z := 0x8fc70.
Definition HB_FBD : Z := 0x8fc84.
Definition HB_FBD_RA : Z := 0x8fde0.
Definition HB_FPD_RA : Z := 0x8fe10.
Definition HB_RET1 : Z := 0x8fe44.
Definition HB_EPI : Z := 0x8fe48.
Definition HB_TRAP : Z := 0x8fe84.

(** the 13 slots at sp+0 .. sp+96 *)
Definition hufB_slots (L : dlay) (flush : Z) : list cell :=
  let s := dl_As L in
  [C8 (wz (Z.land (s + 160) 7 + 3)); C8 (wz (Z.land (s + 180) 7 + 3)); C8 (wz (Z.land (s + 172) 7 + 3)); C8 (wz (Z.land (s + 5900) 7 + 3));
   C8 (wz flush); C8 (wz 4294967295); C8 (wz (s + 152)); C8 (wz (s + 212)); C8 (wnot (s + 212));
   C8 (wz (Z.shiftr (s + 160) 3 + SHB)); C8 (wz (s + 160)); C8 (wz (Z.shiftr (s + 96) 3 + SHB)); C8 (wz (s + 96))].

Definition FRMHB (L : dlay) (flush : Z) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  hufB_slots L flush ++ slowA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

(** the registers at the loop head        : s0 = the state, s1 = &strstart, s2 = the shadow base, s3 / s4 = the
    shadow bytes' addresses of &sym_buf / &sym_next, s5 = &sym_next, s6 = &lookahead, s7 its shadow byte's address,
    s8 = &sym_buf, s9 = &sym_end, s11 = strstart's shadow byte's address; s10 junk *)
Definition hufRB (L : dlay) (sp : Z) (gp tp : word) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -208)) gp tp x5 x6 x7 (wz s) (wz (s + 172)) x10 x11 x12 x13 x14 x15 x16 x17
      (wz SHB) (wz (Z.shiftr (s + 5888) 3 + SHB)) (wz (Z.shiftr (s + 5900) 3 + SHB)) (wz (s + 5900)) (wz (s + 180))
      (wz (Z.shiftr (s + 180) 3 + SHB)) (wz (s + 5888)) (wz (s + 5904)) x26 (wz (Z.shiftr (s + 172) 3 + SHB)) x28 x29 x30 x31.
