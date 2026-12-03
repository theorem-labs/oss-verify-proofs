(* W5BD clone (                         ,                       ): W5BR/G/Zg_fastA_defs.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_fastA_defs.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_fastA_defs.v from live:BOBB/Zg_fastA_defs.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb e2c3dff36a8d25a1950936fa10b0c0ac *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition FA_HEAD : Z := 0x913cc.
Definition FA_FILL_RA : Z := 0x91424.
Definition FA_HASH : Z := 0x9147c.
Definition FA_LMQ : Z := 0x91644.
Definition FA_MTEST : Z := 0x9166c.
Definition FA_DIST : Z := 0x91688.
Definition FA_T1B : Z := 0x91858.
Definition FA_INS : Z := 0x91938.
Definition FA_INSL : Z := 0x919a8.
Definition FA_NOINS : Z := 0x91b70.
Definition FA_INSX : Z := 0x91c70.
Definition FA_LMC : Z := 0x91c88.
Definition FA_LM_RA : Z := 0x91c98.
Definition FA_LIT : Z := 0x91cc4.
Definition FA_FBA : Z := 0x91ec4.
Definition FA_FBA_RA : Z := 0x91f60.
Definition FA_FPA_RA : Z := 0x91f94.
Definition FA_RET0 : Z := 0x9238c.
Definition FA_TAIL : Z := 0x92394.
Definition FA_FBC : Z := 0x923e0.
Definition FA_FBC_RA : Z := 0x924ec.
Definition FA_FPC_RA : Z := 0x92520.
Definition FA_SYMQ : Z := 0x92448.
Definition FA_FBD : Z := 0x92464.
Definition FA_FBD_RA : Z := 0x925c0.
Definition FA_FPD_RA : Z := 0x925f4.
Definition FA_RET1 : Z := 0x92628.
Definition FA_EPI : Z := 0x9262c.
Definition FA_TRAP : Z := 0x92690.

Definition fastA_slots (L : dlay) (flush : Z) (j0 j32 j176 j192 : word) : list cell :=
  let s := dl_As L in
  [C8 j0; C8 (wz (Z.land (s + 144) 7 + 3)); C8 (wz (Z.land (s + 180) 7 + 3)); C8 (wz 4294967295); C8 j32; C8 (wz (s + 80)); C8 (wz (s + 2504)); C8 (wz (s + 192));
   C8 (wnot (s + 2504)); C8 (wz (s + 152)); C8 (wz flush); C8 (wz (s + 112)); C8 (wz (s + 120)); C8 (wz (s + 5904)); C8 (wz (s + 212)); C8 (wnot (s + 212));
   C8 (wz (s + 176)); C8 (wz (Z.shiftr (s + 144) 3 + SHB)); C8 (wz (s + 144)); C8 (wz s); C8 (wz (Z.shiftr (s + 180) 3 + SHB)); C8 (wz (s + 180)); C8 j176; C8 (wz (s + 96));
   C8 j192; C8 (wz (s + 5900)); C8 (wz (s + 5888))].

Definition FRMF (L : dlay) (flush : Z) (j0 j32 j176 j192 : word) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  fastA_slots L flush j0 j32 j176 j192 ++ slowA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

Definition fastRA (L : dlay) (sp : Z) (gp tp : word) (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x23 x24 x28 x29 x30 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 x8 (wz (s + 172)) x10 x11 x12 x13 x14 x15 x16 x17 (wz (s + 88)) (wz SHB)
      (wz (s + 112)) x21 (wz (s + 128)) x23 x24 (wz (s + 160)) (wz (s + 140)) (wz (s + 120)) x28 x29 x30 x31.

Definition SH96r (L : dlay) : word := wz (Z.shiftr (dl_As L + 96) 3).
Definition SH172r (L : dlay) : word := wz (Z.shiftr (dl_As L + 172) 3).
Definition SH160r (L : dlay) : word := wz (Z.shiftr (dl_As L + 160) 3).
Definition SH128r (L : dlay) : word := wz (Z.shiftr (dl_As L + 128) 3).
Definition SH140r (L : dlay) : word := wz (Z.shiftr (dl_As L + 140) 3).
Definition SH120r (L : dlay) : word := wz (Z.shiftr (dl_As L + 120) 3).
Definition SH112r (L : dlay) : word := wz (Z.shiftr (dl_As L + 112) 3).
Definition SH88r (L : dlay) : word := wz (Z.shiftr (dl_As L + 88) 3).
