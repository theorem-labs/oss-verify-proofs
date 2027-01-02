(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): GzWA/WA_DInit2.v, source md5                                 , mover md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rta 39bc8f24989fca7bd3d835f54ae6554f *)
(* ASan 1.4 (B) edition (            ,           ;           s8a): not ported: di_w2z, di_w3z (gzio's deflateInit2_
   walks past the state's ZALLOC, with the local abbreviation g of their section, at the 1.3.1 layout; no citer at
   1.4; the 1.3.1 text keeps them).  Every other name is kept. *)
(** * GzWA.WA_DInit2: deflateInit2_'s walks at wrap 2 and strategy st on gzio_fuzzer's ASan image (gzio P2a)

    GENERATED from tier 1's A/Zg_dinitGA.v by                                     (see there for the changes):
    the definitions, and [di_w2z] / [di_w3z] (the state block's set-up and the window's zcalloc) with the wrap
    register and cell 2 and the strategy [st].  gz_init's entry is in WA_DInit2a. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.P.Z_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.P.Z_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dresetA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_shlit ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).

Definition ZA_DEFLATE_INIT2 : Z := (symaddr Symbols.Asan.s_deflateInit2_).

Definition DI_RA1 : Z := (symaddr (Symbols.Asan.s_deflateInit2_ + 0x110)%Z).
Definition DI_RA2 : Z := (symaddr (Symbols.Asan.s_deflateInit2_ + 0x2b0)%Z).
Definition DI_RA3 : Z := (symaddr (Symbols.Asan.s_deflateInit2_ + 0x2f8)%Z).
Definition DI_RA4 : Z := (symaddr (Symbols.Asan.s_deflateInit2_ + 0x340)%Z).
Definition DI_RA5 : Z := (symaddr (Symbols.Asan.s_deflateInit2_ + 0x3cc)%Z).

Definition zs_rawI (ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate dt : word) (p3 : list byte) (adl resv : word) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 dt; CB 4 p3; C8 adl; C8 resv].

Definition zs_rawJ (ni ai ti no ao to : Z) (p1 p2 : list byte) (jstate dt : word) (p3 : list byte) (adl resv : word) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 jstate; C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); C4 dt; CB 4 p3; C8 adl; C8 resv].

Definition got_lib_cells : list cell := [C8 (wz (symaddr Symbols.Asan.s__length_code)); C8 (wz (symaddr Symbols.Asan.s__dist_code)); C8 (wz (symaddr Symbols.Asan.s_z_errmsg)); C8 (wz (symaddr Symbols.Asan.s_zcalloc)); C8 (wz (symaddr Symbols.Asan.s_zcfree))].

Definition diA_frame (j0 j1 j2 j3 j4 : list byte) (v40 v48 v56 v64 : word) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [CB 8 j0; CB 8 j1; CB 8 j2; CB 8 j3; CB 8 j4; C8 v40; C8 v48; C8 v56; C8 v64;
   C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition diA0 (g : Z -> Z) (jks : list byte) (pS pPB pPO pGZ pW pP pH : word) : list cell :=
  [C8 pS; C4 (wz (swrap32 (init_u32 g 8 0))); CB 4 (jp jks 12 4); C8 pPB; C8 (wz (init_u64 g 24 0)); C8 pPO; C8 (wz (init_u64 g 40 0)); C4 (wz (swrap32 (init_u32 g 48 0))); CB 4 (jp jks 52 4); C8 pGZ; C8 (wz (init_u64 g 64 0)); C1 (Z_to_bv 8 (init_u8 g 72 0)); CB 3 (jp jks 73 3); C4 (wz (swrap32 (init_u32 g 76 0))); C4 (wz (init_u32 g 80 0)); C4 (wz (init_u32 g 84 0)); C4 (wz (init_u32 g 88 0)); CB 4 (jp jks 92 4); C8 pW; C8 (wz (init_u64 g 104 0)); C8 pP; C8 pH; C4 (wz (init_u32 g 128 0)); C4 (wz (init_u32 g 132 0)); C4 (wz (init_u32 g 136 0)); C4 (wz (init_u32 g 140 0)); C4 (wz (init_u32 g 144 0)); CB 4 (jp jks 148 4); C8 (wz (swrap64 (init_u64 g 152 0))); C4 (wz (init_u32 g 160 0)); C4 (wz (init_u32 g 164 0)); C4 (wz (swrap32 (init_u32 g 168 0))); C4 (wz (init_u32 g 172 0)); C4 (wz (init_u32 g 176 0)); C4 (wz (init_u32 g 180 0)); C4 (wz (init_u32 g 184 0)); C4 (wz (init_u32 g 188 0)); C4 (wz (init_u32 g 192 0)); C4 (wz (swrap32 (init_u32 g 196 0))); C4 (wz (swrap32 (init_u32 g 200 0))); C4 (wz (init_u32 g 204 0)); C4 (wz (swrap32 (init_u32 g 208 0)))].
Definition diA2z (g : Z -> Z) (jks : list byte) (pS pPB pPO pGZ pW pP pH : word) : list cell :=
  [C8 pS; C4 (wz 42); CB 4 (jp jks 12 4); C8 pPB; C8 (wz (init_u64 g 24 0)); C8 pPO; C8 (wz (init_u64 g 40 0)); C4 (wz 2); CB 4 (jp jks 52 4); C8 pGZ; C8 (wz (init_u64 g 64 0)); C1 (Z_to_bv 8 (init_u8 g 72 0)); CB 3 (jp jks 73 3); C4 (wz (swrap32 (init_u32 g 76 0))); C4 (wz 32768); C4 (wz 15); C4 (wz 32767); CB 4 (jp jks 92 4); C8 pW; C8 (wz (init_u64 g 104 0)); C8 pP; C8 pH; C4 (wz (init_u32 g 128 0)); C4 (wz 32768); C4 (wz 15); C4 (wz 32767); C4 (wz 5); CB 4 (jp jks 148 4); C8 (wz (swrap64 (init_u64 g 152 0))); C4 (wz (init_u32 g 160 0)); C4 (wz (init_u32 g 164 0)); C4 (wz (swrap32 (init_u32 g 168 0))); C4 (wz (init_u32 g 172 0)); C4 (wz (init_u32 g 176 0)); C4 (wz (init_u32 g 180 0)); C4 (wz (init_u32 g 184 0)); C4 (wz (init_u32 g 188 0)); C4 (wz (init_u32 g 192 0)); C4 (wz (swrap32 (init_u32 g 196 0))); C4 (wz (swrap32 (init_u32 g 200 0))); C4 (wz (init_u32 g 204 0)); C4 (wz (swrap32 (init_u32 g 208 0)))].
Definition diD0 (g : Z -> Z) (jks : list byte) (pSB : word) : list cell :=
  [CB 7 (jp jks 5881 7); C8 pSB; C4 (wz (init_u32 g 5896 0)); C4 (wz (init_u32 g 5900 0)); C4 (wz (init_u32 g 5904 0)); CB 4 (jp jks 5908 4); C8 (wz (init_u64 g 5912 0)); C8 (wz (init_u64 g 5920 0)); C4 (wz (init_u32 g 5928 0)); C4 (wz (init_u32 g 5932 0)); C2 (wz (init_u16 g 5936 0)); CB 2 (jp jks 5938 2); C4 (wz (swrap32 (init_u32 g 5940 0))); C8 (wz (init_u64 g 5944 0))].
Definition diD5 (g : Z -> Z) (jks : list byte) (pSB : word) : list cell :=
  [CB 7 (jp jks 5881 7); C8 pSB; C4 (wz 16384); C4 (wz (init_u32 g 5900 0)); C4 (wz (init_u32 g 5904 0)); CB 4 (jp jks 5908 4); C8 (wz (init_u64 g 5912 0)); C8 (wz (init_u64 g 5920 0)); C4 (wz (init_u32 g 5928 0)); C4 (wz (init_u32 g 5932 0)); C2 (wz (init_u16 g 5936 0)); CB 2 (jp jks 5938 2); C4 (wz (swrap32 (init_u32 g 5940 0))); C8 (wz 0)].
Definition diA6z (lv st : Z) (g : Z -> Z) (jks : list byte) (pS pPB pPO pGZ pW pP pH : word) : list cell :=
  [C8 pS; C4 (wz 42); CB 4 (jp jks 12 4); C8 pPB; C8 (wz 65536); C8 pPO; C8 (wz (init_u64 g 40 0)); C4 (wz 2); CB 4 (jp jks 52 4); C8 pGZ; C8 (wz (init_u64 g 64 0)); C1 (Z_to_bv 8 8); CB 3 (jp jks 73 3); C4 (wz (swrap32 (init_u32 g 76 0))); C4 (wz 32768); C4 (wz 15); C4 (wz 32767); CB 4 (jp jks 92 4); C8 pW; C8 (wz (init_u64 g 104 0)); C8 pP; C8 pH; C4 (wz (init_u32 g 128 0)); C4 (wz 32768); C4 (wz 15); C4 (wz 32767); C4 (wz 5); CB 4 (jp jks 148 4); C8 (wz (swrap64 (init_u64 g 152 0))); C4 (wz (init_u32 g 160 0)); C4 (wz (init_u32 g 164 0)); C4 (wz (swrap32 (init_u32 g 168 0))); C4 (wz (init_u32 g 172 0)); C4 (wz (init_u32 g 176 0)); C4 (wz (init_u32 g 180 0)); C4 (wz (init_u32 g 184 0)); C4 (wz (init_u32 g 188 0)); C4 (wz (init_u32 g 192 0)); C4 (wz lv); C4 (wz st); C4 (wz (init_u32 g 204 0)); C4 (wz (swrap32 (init_u32 g 208 0)))].
Definition diD6 (g : Z -> Z) (jks : list byte) (pSB : word) : list cell :=
  [CB 7 (jp jks 5881 7); C8 pSB; C4 (wz 16384); C4 (wz (init_u32 g 5900 0)); C4 (wz 49149); CB 4 (jp jks 5908 4); C8 (wz (init_u64 g 5912 0)); C8 (wz (init_u64 g 5920 0)); C4 (wz (init_u32 g 5928 0)); C4 (wz (init_u32 g 5932 0)); C2 (wz (init_u16 g 5936 0)); CB 2 (jp jks 5938 2); C4 (wz (swrap32 (init_u32 g 5940 0))); C8 (wz 0)].

Lemma Zland7_mod8 : forall a, a mod 8 = 0 -> Z.land a 7 = 0.
Proof. intros a H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. exact H. Qed.

Section DIZ.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.

Section W.
Variables (S lo sp : Z) (lv st V : Z) (gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Variables (ni ai ti no ao to : Z) (p1 p2 : list byte) (p3 : list byte) (adl resv : word).
Hypothesis LO : lo + 176 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis RS : 0 < S /\ S mod 8 = 0 /\ S + 112 <= 2^47 /\ ZA_SEGTOP <= S /\ S + 112 <= lo.
Hypothesis SEP9 : S + 112 <= shad S \/ shad S + 14 <= S.

Hypothesis HLV : 0 <= lv <= 9.
Hypothesis HST : 0 <= st <= 4.
Hypothesis HV : 0 < V /\ V + 8 <= ZA_SEGTOP /\ V mod 8 = 0.

Definition diR (x1 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -176)) gp x4 x5 x6 x7 (wz (S + 48)) (wz (S + 64)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz (S + 80)) x21 x22 x23 x24 x25
      (wz SHB) (wz (Z.shiftr (S + 48) 3 + SHB)) x28 x29 x30 x31.

End W.
End DIZ.
