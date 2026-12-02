(* TWIN at zlib's DEFAULT allocator words, V class (                                , a copy of pc-inflate                        ): from                       md5                                 ; global table                     (0 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_pureA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (6) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_pureA.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_ikit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_infl_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_infl_leave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZProg ZIface InflateState InflateArms Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

#[local] Transparent Z_infl_defs.iout_bytes.

Lemma iout_prefix_bytesA : forall (m : mem) L rest0 c put, iout m L rest0 c put -> 0 <= put <= Z.of_nat (length rest0) ->
  bytes_at asegs m (il_NO L) (av8 (ic_outbuf c) put).
Proof.
  intros m L rest0 c put H Hp. unfold iout in H.
  pose proof (u8arr_sub_bytes asegs m _ _ 0 (Z.to_nat put) H) as HB.
  rewrite Nat2Z.inj_0, Z.add_0_r in HB. cbn [skipn] in HB.
  unfold Z_infl_defs.iout_bytes in HB. rewrite firstn_app, av8_length, Nat.sub_diag, firstn_O, app_nil_r, firstn_all2 in HB by (rewrite av8_length; lia).
  apply HB. rewrite length_app, av8_length, length_skipn. lia.
Qed.
#[local] Opaque Z_infl_defs.iout_bytes.

Lemma iout_slice_bytesA : forall (m : mem) L rest0 c put a k, iout m L rest0 c put -> 0 <= a -> 0 <= k -> a + k <= put -> put <= Z.of_nat (length rest0) ->
  bytes_at asegs m (il_NO L + a) (map (Z_to_bv 8) (arr_slice (ic_outbuf c) a k)).
Proof.
  intros m L rest0 c put a k H Ha Hk Hak Hp.
  pose proof (iout_prefix_bytesA m L rest0 c put H ltac:(lia)) as HB.
  rewrite <- (Zg_infl_pure.av8_sub (ic_outbuf c) put a k) by lia.
  rewrite <- (firstn_skipn (Z.to_nat a) (av8 (ic_outbuf c) put)) in HB. apply bytes_at_app in HB. destruct HB as [_ HB].
  rewrite length_firstn, av8_length, Nat.min_l in HB by lia.
  rewrite <- (firstn_skipn (Z.to_nat k) (skipn _ _)) in HB. apply bytes_at_app in HB. destruct HB as [HB _].
  replace (il_NO L + a) with (il_NO L + Z.of_nat (Z.to_nat a)) by lia. exact HB.
Qed.
