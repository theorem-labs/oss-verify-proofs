(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ASan 1.4 (                       ): from the w14a17rw copy.  Two 1.4 changes: [ZA_DR_STACK_R] is 112 + RT_STACK
   (deflateReset's frame grew 32 -> 48), and [dresetAR_cps] asks [ds_gzhead s = 0]: 1.4's deflateResetKeep clears
   s->gzhead, which the model's RK0 keeps (W5R/P/Zg_dresetGG's 1.4 statement asks the same; Z/RefDeflateRel's
   df_gzhead).  The caller, deflateInit2_'s tail call, has it from the init model.  Nothing else changed. *)
(** * W5AC.A.ZAr_env — deflateReset's contract on the ASan round-trip image at every geometry and wrap, and its
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      environment (mmap-port,           ; the ASan carry's deflate gap classes 1 + 2, road (B), steps 3 / 4)

    - [denvAG]: W5A/A/ZA_env's [denvA] with the state's chunk list at the walk's sizes ([dchunksAG L WS HS LB]);
    - [dr_WAG]: deflateReset's footprint (frames, the stream, the state's first 212 bytes, the head array);
    - [dresetAR_cps]: W5A/A/Zg_dresetGA.deflateReset_proofG's statement at every geometry (no [ds_w_size s = 32768] /
      [ds_hash_size s = 32768]), at wrap 0 .. 2 (gzio's is 0 .. 1), over W5AR/A/ZG_drepG's rep with the allocator's
        words ([haG], [zs_rawRA]); the stream's adler after it: crc32's 0 at the gzip wrap, adler32's 1
      otherwise.  The init composition (W5AR/A/Zr_dinitAR_cps) takes it as a section hypothesis; step 4 discharges it.
    NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.A.ZAr_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.A.Zr_dinitAR_w6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** deflateReset's stack need (W5A/A/Z_dresetA.ZA_DR_STACK: its frame, deflateResetKeep's, the checksum's); 1.4:
    deflateReset's frame is 48 bytes (was 32) *)
Definition ZA_DR_STACK_R : Z := 112 + RT_STACK.
Definition ZA_RK_STACK_R : Z := 64 + RT_STACK.
(** _tr_init (W5A/A/Z_trees_iface: entry        , stack 16 + RT_STACK) *)
Definition ZA_TR_INIT_RR : Z := (symaddr Symbols.Asan.s__tr_init).
Definition ZA_TRINIT_STACK_R : Z := 16 + RT_STACK.

(** [ag_blocksAG_of_pw], [dr_WAG], [denvAG], [denvA_AG], [denvAG_geom]: moved to W5AR/A/ZAr_envL (Require Export
    above), so the deflate-body twin can load them without the init kits (and            ) *)

Section EnvG.
Context {ALLOC : allocator}.
Variable RT : rt_sig.

(** _tr_init at every geometry (W5A/A/Z_trees_iface.tr_init_cpsA over DSTiAG / denvAG / DSTAG) *)
Definition tr_init_cpsAG : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (s : deflate_state) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = wz (dl_As L) -> tp = wz TP_A ->
  DSTiAG haG asegs m L s -> denvAG RT Σ m L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s) (bv_unsigned sp) lo ->
  lo + ZA_TRINIT_STACK_R <= bv_unsigned sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc ZA_TR_INIT_RR m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
            [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE)] 0 m
            (fun _ m' => DSTAG haG asegs m' L (tr_init s))).

Definition dresetAR_cps : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (s : deflate_state)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (dt : word) (p3 : list byte) (adl resv : word) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = wz (dl_S L) -> tp = wz TP_A ->
  DSTiAG haG asegs m L s -> rw_cells asegs m (dl_S L) (zs_rawRA (dl_As L) ni ai ti no ao to p1 p2 dt p3 adl resv) ->
  deflateStateCheck s = false -> 0 <= ds_wrap s <= 2 -> 0 <= ds_level s <= 9 -> ds_gzhead s = 0 ->
  denvAG RT Σ m L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s) (bv_unsigned sp) lo -> lo + ZA_DR_STACK_R <= bv_unsigned sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc ZA_DRESET_R m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (dr_WAG L (ds_hash_size s) lo (bv_unsigned sp)) 0 m
            (fun v m' => v = wz 0
                         /\ rw_cells asegs m' (dl_S L)
                              (zs_rawRA (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 2) p3 (wz (if ds_wrap s =? 2 then 0 else 1)) resv)
                         /\ DSTAG haG asegs m' L (LM (tr_init (RK0 s))))).

End EnvG.
