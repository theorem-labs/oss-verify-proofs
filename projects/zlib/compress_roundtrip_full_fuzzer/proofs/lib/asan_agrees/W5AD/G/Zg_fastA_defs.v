(* CLONE at zlib DEFAULT allocator words, haR -> haI in code only (pc-inflate                         ,                  (R)): from W5AR/G/Zg_fastA_defs.v md5                                 ; global table               (0 hits); per-file table -. Comments below are the source's, unchanged. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_fastA_defs.v md5                                  *)
(* w5a-carry (            ): A/Zg_fastA_defs.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 919f47faf22a87c7e15c1838baf465a0 *)
(* [comment removed for export] *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_iface2A.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition FA_HEAD : Z := 0x918a4.
Definition FA_FILL_RA : Z := 0x918d4.
Definition FA_HASH : Z := 0x91928.
Definition FA_LMQ : Z := 0x91a4c.
Definition FA_MTEST : Z := 0x91a78.
Definition FA_DIST : Z := 0x91a94.
Definition FA_INS : Z := 0x91c8c.
Definition FA_INSL : Z := 0x91d50.
Definition FA_NOINS : Z := 0x91e60.
Definition FA_INSX : Z := 0x91f28.
Definition FA_LMC : Z := 0x91f50.
Definition FA_LM_RA : Z := 0x91f58.
Definition FA_LIT : Z := 0x91f8c.
Definition FA_FBA : Z := 0x920c8.
Definition FA_FBA_RA : Z := 0x92130.
Definition FA_BITA_RA : Z := 0x92180.
Definition FA_MCA_RA : Z := 0x9220c.
Definition FA_FBA_J : Z := 0x922ac.
Definition FA_RET0 : Z := 0x9264c.
Definition FA_TAIL : Z := 0x92654.
Definition FA_FBC_RA1 : Z := 0x926dc.
Definition FA_FBC_RA2 : Z := 0x92764.
Definition FA_FBC_J : Z := 0x9276c.
Definition FA_MCC_RA : Z := 0x92824.
Definition FA_SYMQ : Z := 0x926e8.
Definition FA_FBD_RA1 : Z := 0x92744.
Definition FA_FBD_RA2 : Z := 0x92930.
Definition FA_FBD_J : Z := 0x92938.
Definition FA_MCD_RA : Z := 0x929f0.
Definition FA_RET1 : Z := 0x92aa0.
Definition FA_EPI : Z := 0x92aa4.

(* 1.4 (       ): deflate_fast's frame at sp - 320 never writes slot 0 (no `0(sp)` access in the function): its
   cell is `CB 8 jf`, jf the bytes the caller left there (a section Variable of the kit and the walk texts).  The
   1.3.1 spill slots 0..40 move to 8..48, s5's slot (56) is GONE, s6 moves 48 -> 56, and slots 64 / 72 / 80 / 88
   hold s8 / s7 / s1 / s9 = s+180 / s+96 / s+152 / s+172 (1.3.1: s+96 / s+152 / s+172 / s). fastA_slots lists the
   26 slots from sp - 312. *)
Definition fastA_slots (L : dlay) (flush : Z) : list cell :=
  let s := dl_As L in
  [C8 (wz (Z.land (s + 180) 7 + 3)); C8 (wz (Z.land (s + 128) 7 + 3)); C8 (wz 4294967295); C8 (wz 65535); C8 (wz (s + 2504)); C8 (wz (s + 192));
   C8 (wz (s + 5900)); C8 (wz (s + 180)); C8 (wz (s + 96)); C8 (wz (s + 152)); C8 (wz (s + 172));
   C8 (wz flush); C8 (wz (s + 5904)); C8 (wz (s + 212)); C8 (wz (s + 176)); C8 (wz (s + 112)); C8 (wz (s + 120));
   C8 (wz (s + 128)); C8 (wz (s + 80)); C8 (wz (s + 88)); C8 (wz (s + 140)); C8 (wz (s + 144)); C8 (wz (s + 5888));
   C8 (wz (Z.shiftr (s + 180) 3 + SHB)); C8 (wz (Z.shiftr (s + 128) 3 + SHB)); C8 (wz (s + 160))].

Definition FRMF (L : dlay) (flush : Z) (jf : list byte) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  CB 8 jf :: fastA_slots L flush ++ slowA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

(* 1.4: the loop registers are renamed: s = s10 (1.3.1 s9), s+180 = s8 (s5), s+96 = s7 (s8), s+172 = s9 (s10),
   s+152 = s1 (s7); s5 is free.  The parameter that filled s1 at 1.3.1 now fills s5 (same position in the list). *)
Definition fastRA (L : dlay) (sp : Z) (gp tp : word) (x6 x8 x21 x10 x11 x12 x13 x14 x15 x16 x18 x19 x20 x29 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR (wz (s + 128)) (wz (sp + -320)) gp tp (wz (s + 80)) x6 (wz (s + 144)) x8 (wz (s + 152)) x10 x11 x12 x13 x14 x15 x16 (wz (s + 5888)) x18
      x19 x20 x21 (wz (s + 5900)) (wz (s + 96)) (wz (s + 180)) (wz (s + 172)) (wz s) (wz SHB) (wz (s + 140)) x29 (wz (s + 88)) x31.

Definition SH96r (L : dlay) : word := wz (Z.shiftr (dl_As L + 96) 3).
Definition SH172r (L : dlay) : word := wz (Z.shiftr (dl_As L + 172) 3).
Definition SH160r (L : dlay) : word := wz (Z.shiftr (dl_As L + 160) 3).
