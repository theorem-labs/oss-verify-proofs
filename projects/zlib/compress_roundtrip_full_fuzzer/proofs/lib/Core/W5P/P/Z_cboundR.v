(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12. Link the scalar compressBound contract. *)
(* unit-d            c2fam at 1.4 (                       from md5                                 ): the walk over 1.4's compressBound (11 steps, the saturating sltu / neg / or); statement unchanged. *)
(* unit-d            W5 M2-callees (d): compressBound's value for every 0 <= n < 2^30. W5P/P/Z_cbound's post
   (Zlib_iface.compressBound_post) gives it only for 1 <= n <= ZH_MAX = 2^20; the round-trip harness passes
   0 <= n <= 2^28 (RtM2Defs r1 rt_bound_spec). The walk is Z_cbound's 8 steps; only the post's range moves. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Framework.Length
  Contracts.Framework.Size.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.Deflate ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Transparent the_zapi.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Definition compressBound_postR (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (n : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom psegs)
    /\ a0 = MallocRep.wz (z_bound the_zapi n).

Definition compressBound_stmtR : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (n : Z),
  0 <= n < 2^30 -> a0 = MallocRep.wz n -> mem_inv psegs m ->
  evt psegs (compressBound_postR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc n m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (MallocRep.wz Z_COMPRESSBOUND) fc None m (seg_rom psegs)).

Local Definition bound_image :=
  Size.load (Z_to_bv 64 Z_COMPRESSBOUND) ret_pc (seg_rom psegs)
    (mem_inv psegs) mkR MS (evt psegs) (evt_mono psegs).

Lemma bound_link : Size.contract bound_image.
Proof. Size.prove bound_image ltac:(do 11 zstep; apply evt_done). Qed.

Theorem compressBound_proofR : compressBound_stmtR.
Proof.
  unfold compressBound_stmtR. intros until n. intros Hn -> MI.
  refine (Size.project bound_image bound_link
    (Size.pack m F fc ra sp gp tp t0 t1 t2 s0 s1
       a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    n (fun a => a = Z_to_bv 64 (z_bound the_zapi n)) Hn MI _).
  f_equal. symmetry. first [exact (Length.saturated n 18446744073709551615 Hn) | exact (Length.wrapped n Hn)].
Qed.
End WithCeiling0.
