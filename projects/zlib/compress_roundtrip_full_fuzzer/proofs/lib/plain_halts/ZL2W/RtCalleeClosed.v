(* unit-d            c2fam at 1.4 (                     from RtCalleeClosed.v md5                                 ): 1.4's saturating compressBound; uncompress2 through the wrapper walk; UW0 / CU0 go *)
(* unit-d            (          s1 (a): the compress2 / uncompress2 / compressBound family into live, its premises
   discharged): the three callee contracts of           's RtM2Defs r5 (        ) CLOSED at the round trip's model
   instance (RtMSpec.rzc_spec cu u2win) and RtEnvLX r3:
     rt_compress2_closed   : rt_compress2_spec
     rt_uncompress2_closed : rt_uncompress2_spec (every destLen, 0 included)
     rt_bound_closed       : rt_bound_spec
   from W5P's walks of the round-trip image (Zlib_closed, Zc_compress2, Zc_uncompress2, Zc_uncompress2_0, Z_cboundR)
   through the bridges (RtCalleeBr, RtCalleeBr2), with the model's compress2 / uncompress2 arms equal to rzc_spec's by
   conversion and its compressBound W5P's (zb_eq_inst, ZRepro's agreement).
   Named premises left:               's model equalities (c2_eq of D5Compress2.rt_compress2; u2win_eq / cu_eq at
   destLen > 0, u2win_eq0 / cu_eq0 at destLen = 0) and the instance's two stack budgets (cstk). *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.Tac asan_agrees.Lib.Image asan_agrees.Lib.ZBridge asan_agrees.Lib.ITree asan_agrees.Lib.Nodes asan_agrees.Lib.Arr asan_agrees.Lib.Mem asan_agrees.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Spec.Prelim asan_agrees.Spec.Monad asan_agrees.Spec.Stdio asan_agrees.Spec.ZApi plain_halts.Spec.ZInst asan_agrees.Spec.ZApiC asan_agrees.Spec.ZHarnessC plain_halts.Spec.ZInstC plain_halts.Spec.Target plain_halts.Spec.Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Deflate.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInstC.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZRepro.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RMalloc_ifaceP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RF_malloc_spec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RF_free_spec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Zc_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Zc_compress2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Zc_uncompress2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Zc_uncompress2W.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Zg_zlib_iface0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Zg_inflate_ok0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Zg_inffast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Zg_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Zg_updwin.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Zlib_closed.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Z_cboundR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2 Require Import RtMProg D5Compress2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_agrees.ZL2W.RtImage plain_halts.ZL2W.RtEnvLX plain_halts.ZL2W.RtM2Defs plain_halts.ZL2W.RtCalleeBr plain_halts.ZL2W.RtMsim plain_halts.ZL2W.RtCalleeRef plain_halts.ZL2W.RtC2Arm
  plain_halts.ZL2W.RtU2Arm plain_halts.ZL2W.RtCalleeBr2.
Open Scope Z_scope.
Local Transparent the_zapi the_zapiC.

Section Closed.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Variable cstk : rt_callee -> Z.
Local Notation z := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMSpec.rzc_spec cu u2win).

(**               's model equalities (named) *)
Hypothesis C2EQ : c2_eq rt_compress2.
Hypothesis UW : u2win_eq u2win.
Hypothesis CU : cu_eq cu.
(** the instance's stack budgets (named) *)
Hypothesis CSTK : cstk RCCompress2 = ZC_WRAP_STACK.
Hypothesis CSTKU : cstk RCUncompress2 = ZC_U2W_STACK.

(** the model's compressBound is W5P's on the harness's sizes *)
Lemma zb_eq_inst : zb_eq z.
Proof.
  intros n Hn.
  change (zc_bound z n) with (rt_cbound n). unfold rt_cbound. rewrite ZRepro.zr_compress_bound_agrees.
  change (ZApiC.zc_bound the_zapiC n) with (ZApiC.zc_bound OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInstC.zinstC n).
  cbn [ZApiC.zc_bound OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInstC.zinstC].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Deflate.compressBound_m, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Deflate.sat_bound64.
  rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ 12) with 4096. change (2 ^ 14) with 16384. change (2 ^ 25) with 33554432.
  assert (A : 0 <= n / 4096 <= 65536) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]).
  assert (B : 0 <= n / 16384 <= 16384) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]).
  assert (C : 0 <= n / 33554432 <= 8) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]).
  rewrite !OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.wrap64_id by lia.
  (* zlib 1.4: compressBound saturates; on this range the sum is at least n, so it does not *)
  match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end; [lia| reflexivity].
Qed.

Theorem rt_compress2_closed : rt_compress2_spec z raddr rt_env rt_frame rt_client cstk.
Proof.
  assert (C2REF : c2_refines z).
  { apply c2_refines_of_msim. intros data bound level LV DL EB SF.
    exact (c2_arm_msim rt_compress2 C2EQ data bound level LV DL EB SF). }
  apply rt_compress2_br;
    first [ exact RHEAP_blocks_nodup_proof | exact RHEAP_blocks_disjoint_proof | exact RHEAP_block_range_proof
          | exact (compress2_proof zR zlib_closed RHEAP_frame_proof RHEAP_block_range_proof RHEAP_blocks_nodup_proof
                     RHEAP_blocks_disjoint_proof)
          | exact zb_eq_inst | assumption ].
Qed.

Theorem rt_bound_closed : rt_bound_spec z raddr rt_env rt_frame cstk.
Proof. apply rt_bound_br; first [ exact compressBound_proofR | exact zb_eq_inst ]. Qed.

Theorem rt_uncompress2_closed : rt_uncompress2_spec z raddr rt_env rt_frame rt_client cstk.
Proof.
  assert (U2REF : u2_refines2 z).
  { apply u2_refines2_of_msim. intros cb n DL CL CF. exact (u2_arm_msim cu u2win UW CU cb n DL CL CF). }
  assert (INFL0 : inflate_stmtG0 zR).
  { eapply inflate_okG0;
      first [ exact rmalloc_spec | exact RHEAP_frame_proof | exact RHEAP_block_range_proof | exact RHEAP_blocks_nodup_proof
            | exact RHEAP_blocks_disjoint_proof | exact inflate_fast_proof | exact adler32_g | exact updwin_have_g
            | exact updwin_ret_block_g | reflexivity ]. }
  apply (rt_uncompress2_br5 z cstk);
    first [ exact RHEAP_blocks_nodup_proof | exact RHEAP_blocks_disjoint_proof | exact RHEAP_block_range_proof
          | exact (Zc_uncompress2W.uncompress2w_proof zR zlib_closed INFL0 RHEAP_frame_proof RHEAP_block_range_proof
                     RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof)
          | assumption ].
Qed.

End Closed.
