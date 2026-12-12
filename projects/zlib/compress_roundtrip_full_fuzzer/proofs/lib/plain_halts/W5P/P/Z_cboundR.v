(* unit-d            c2fam at 1.4 (                       from md5                                 ): the walk over 1.4's compressBound (11 steps, the saturating sltu / neg / or); statement unchanged. *)
(* unit-d            W5 M2-callees (d): compressBound's value for every 0 <= n < 2^30. W5P/P/Z_cbound's post
   (Zlib_iface.compressBound_post) gives it only for 1 <= n <= ZH_MAX = 2^20; the round-trip harness passes
   0 <= n <= 2^28 (RtM2Defs r1 rt_bound_spec). The walk is Z_cbound's 8 steps; only the post's range moves. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.Tac asan_agrees.Lib.Image asan_agrees.Lib.ZBridge asan_agrees.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.ZIface asan_agrees.Z.Deflate asan_agrees.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Spec.ZApi asan_agrees.Spec.ZHarness plain_halts.Spec.ZInst.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_agrees.ZL2W.RtImage.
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

Theorem compressBound_proofR : compressBound_stmtR.
Proof.
  unfold compressBound_stmtR. intros until n. intros Hn -> MI. unfold Z_COMPRESSBOUND, MallocRep.wz.
  do 11 zstep.
  apply evt_done. unfold compressBound_postR. do 15 eexists. split; [reflexivity|].
  cbn [z_bound the_zapi zinst]. unfold compressBound_m, sat_bound64, MallocRep.wz.
  (* 1.4: sltu / neg / or answer -1 on a wrapped sum; under n < 2^30 the sum does not wrap (rt14's Z_cbound) *)
  assert (SB : n <= n + n ≫ 12 + (n ≫ 14 + n ≫ 25) + 13 < 18446744073709551616).
  { rewrite !Z.shiftr_div_pow2 by lia. cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. lia. }
  change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia.
  rewrite (Z.mod_small (n + n ≫ 12 + (n ≫ 14 + n ≫ 25) + 13)) by (cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]; lia).
  replace (n + n ≫ 12 + (n ≫ 14 + n ≫ 25) + 13 <? n) with false by (symmetry; apply Z.ltb_ge; lia).
  change (0 + - Z.b2z false) with 0. rewrite Z.mod_0_l by (cbn; lia). rewrite Z.lor_0_l.
  rewrite wrap64_id.
  2:{ rewrite !Z.shiftr_div_pow2 by lia. cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. lia. }
  assert (S12 : 0 <= n ≫ 12) by (apply Z.shiftr_nonneg; lia).
  assert (S14 : 0 <= n ≫ 14) by (apply Z.shiftr_nonneg; lia).
  assert (S25 : 0 <= n ≫ 25) by (apply Z.shiftr_nonneg; lia).
  match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end; [exfalso; lia | f_equal; lia].
Qed.
End WithCeiling0.
