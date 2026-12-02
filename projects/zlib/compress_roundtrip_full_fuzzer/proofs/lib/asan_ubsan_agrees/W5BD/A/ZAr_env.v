(* W5BD clone (                         ,                       ): W5BR/A/ZAr_env.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* W5BR B carry, first pass (mmap-port           ,                     ): W5AR/A/ZAr_env.v md5                                  *)
(** * W5AR.A.ZAr_env — deflateReset's contract on the ASan round-trip image at every geometry and wrap, and its
      environment (mmap-port,           ; the ASan carry's deflate gap classes 1 + 2, road (B), steps 3 / 4)

    - [denvAG]: W5A/A/ZA_env's [denvA] with the state's chunk list at the walk's sizes ([dchunksAG L WS HS LB]);
    - [dr_WAG]: deflateReset's footprint (frames, the stream, the state's first 212 bytes, the head array);
    - [dresetAR_cps]: W5A/A/Zg_dresetGA.deflateReset_proofG's statement at every geometry (no [ds_w_size s = 32768] /
      [ds_hash_size s = 32768]), at wrap 0 .. 2 (gzio's is 0 .. 1), over W5AR/A/ZG_drepG's rep with the round trip's
      allocator words ([haI], [zs_rawRA]); the stream's adler after it: crc32's 0 at the gzip wrap, adler32's 1
      otherwise.  The init composition (W5AR/A/Zr_dinitAR_cps) takes it as a section hypothesis; step 4 discharges it.
    NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib RefDeflSafeI5b.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.A.ZAr_dinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.A.Zr_dinitAR_w6.
Require Export OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** deflateReset's stack need (W5A/A/Z_dresetA.ZA_DR_STACK: its frame, deflateResetKeep's, the checksum's) *)
Definition ZA_DR_STACK_R : Z := 112 + RT_STACK.
Definition ZA_RK_STACK_R : Z := 64 + RT_STACK.
(** _tr_init (W5A/A/Z_trees_iface: entry        , stack 16 + RT_STACK) *)
Definition ZA_TR_INIT_RR : Z := 0x96d4c. (* B: P4 W5B/A/Z_trinitA_w ZA_TR_INIT; the symmap's         is wrong *)
Definition ZA_TRINIT_STACK_R : Z := 16 + RT_STACK.

(** [ag_blocksAG_of_pw], [dr_WAG], [denvAG], [denvA_AG], [denvAG_geom]: moved to W5AR/A/ZAr_envL (Require Export
    above), so the deflate-body twin can load them without the init kits (and            ) *)

Section EnvG.
Variable RT : rt_sig.

(** _tr_init at every geometry (W5A/A/Z_trees_iface.tr_init_cpsA over DSTiAG / denvAG / DSTAG) *)
Definition tr_init_cpsAG : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (s : deflate_state) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = wz (dl_As L) -> tp = wz TP_A ->
  DSTiAG haI asegs m L s -> denvAG RT Σ m L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s) (bv_unsigned sp) lo ->
  lo + ZA_TRINIT_STACK_R <= bv_unsigned sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc ZA_TR_INIT_RR m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
            [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE)] 0 m
            (fun _ m' => DSTAG haI asegs m' L (tr_init s))).

Definition dresetAR_cps : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (s : deflate_state)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (dt : word) (p3 : list byte) (adl resv : word) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = wz (dl_S L) -> tp = wz TP_A ->
  DSTiAG haI asegs m L s -> rw_cells asegs m (dl_S L) (zs_rawRA (dl_As L) ni ai ti no ao to p1 p2 dt p3 adl resv) ->
  deflateStateCheck s = false -> 0 <= ds_wrap s <= 2 -> 0 <= ds_level s <= 9 -> ds_gzhead s = 0 ->
  denvAG RT Σ m L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s) (bv_unsigned sp) lo -> lo + ZA_DR_STACK_R <= bv_unsigned sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc ZA_DRESET_R m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (dr_WAG L (ds_hash_size s) lo (bv_unsigned sp)) 0 m
            (fun v m' => v = wz 0
                         /\ rw_cells asegs m' (dl_S L)
                              (zs_rawRA (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 2) p3 (wz (if ds_wrap s =? 2 then 0 else 1)) resv)
                         /\ DSTAG haI asegs m' L (LM (tr_init (RK0 s))))).

End EnvG.
