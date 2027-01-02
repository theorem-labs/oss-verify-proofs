(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ASan 1.4 (                       ): from the w14a17rw copy.  [dresetAR_cpsV] asks [ds_gzhead s = 0], as
   ZAr_env's [dresetAR_cps] at 1.4 does (1.4's deflateResetKeep clears s->gzhead; the model's RK0 keeps it).
   Nothing else changed. *)
(** * W5AC.A.ZAr_envV — W5AC/A/ZAr_env's two contracts at the V class (            ,           ;           s2,
      MR_fd option (i)): [tr_init_cpsAGV] and [dresetAR_cpsV], word for word ZAr_env's (md5                                 ) but for the
      name and the class [vmgrow_stable PMc] for [fdfs_only PMc] (made by                  ).  NEW. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.A.ZAr_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section EnvGV.
Context {ALLOC : allocator}.
Variable RT : rt_sig.

(** _tr_init at every geometry (W5A/A/Z_trees_iface.tr_init_cpsA over DSTiAG / denvAG / DSTAG) *)
Definition tr_init_cpsAGV : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (s : deflate_state) (lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> a0 = wz (dl_As L) -> tp = wz TP_A ->
  DSTiAG haG asegs m L s -> denvAG RT Σ m L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s) (bv_unsigned sp) lo ->
  lo + ZA_TRINIT_STACK_R <= bv_unsigned sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc ZA_TR_INIT_RR m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
            [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE)] 0 m
            (fun _ m' => DSTAG haG asegs m' L (tr_init s))).

Definition dresetAR_cpsV : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (s : deflate_state)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (dt : word) (p3 : list byte) (adl resv : word) (lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> a0 = wz (dl_S L) -> tp = wz TP_A ->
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

End EnvGV.
