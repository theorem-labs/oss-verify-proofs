(*          conv_large_r1: TACTIC text from main example_large_fuzzer lib/ubsan_halts_any_exit/U/Z_adler32.v (md5                                 ), relocated to the round trip UBSan image; head (module paths) from the replayed text it replaces. *)
(* W5V (                  , the UBSan bridge): copy of                   md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* kreplay_r: registers renamed (v14-ubsan-dry) *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* w5u-carry (       ): U/Z_adler32.v, source md5                                  *)
(* reloc-w5rtu c78969aabb40a3c4c2ec1fc5b7a4a5c9 *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Z_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZChecksum DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_ADLER32 : Z := (symaddr Symbols.Ubsan.s_adler32).
Definition Z_ADLER32_Z : Z := (symaddr Symbols.Ubsan.s_adler32_z).
Definition ADLER32_FRAME : Z := 128.

Definition adler32_postU (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (v lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz v) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp).



Lemma adler32_null_spec : forall (lo adler len : Z) ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  0 <= adler < 2^64 -> 0 <= len < 2^32 -> len <> 1 -> mem_inv usegs m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - ADLER32_FRAME ->
  evt usegs (adler32_postU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 1 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz adler) (wz 0) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_ADLER32) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros HA HL HN MI STK LO. unfold Z_ADLER32, ADLER32_FRAME in *.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (proj1 STK) as LO0.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  do 3 zstep.
  carve_frame 128%nat STK.
  do 14 zs.
  do 5 zstep.
  if_cases K; zify_cond K.
  2:{ exfalso. rewrite ?Z.mod_small in K by lia. lia. }
  zstep. if_true.
  do 14 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold adler32_postU. do 14 eexists. eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption| exact STK].
Qed.
