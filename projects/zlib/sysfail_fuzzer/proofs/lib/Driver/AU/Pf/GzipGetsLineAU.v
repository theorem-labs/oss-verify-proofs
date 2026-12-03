(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Frame Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A35_proof SU_A35_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation io := AddrAUS.d_sc_io.
Definition prefix (raw:list Z) := firstn (DeflateApi2.zstrlen raw) raw.
Definition line m (out:option (list Z)) := match out with
  | None=>True
  | Some raw=>In 0 raw /\ Forall (fun b=>0<=b<256) raw /\ zlength raw<=32768 /\
      bytes_at psegsAUS m io (to_bytes raw)
  end.

Lemma one m : rw_cells psegsAUS m io [C1 (Z_to_bv 8 0)] -> line m (Some [0]).
Proof.
  intros ((_ & byte) & _). split;[now left|]. split;[constructor;[lia|constructor]|].
  split;[change (1<=32768);lia|exact byte].
Qed.

Lemma length_prefix raw : In 0 raw -> zlength (prefix raw)=Z.of_nat (DeflateApi2.zstrlen raw).
Proof.
  intro nul. pose proof (proj2 (SU_A35_proof.path_split35 raw nul)) as fits.
  unfold prefix,zlength. rewrite length_firstn in fits |- *. lia.
Qed.

Lemma before_nul m raw : line m (Some raw) ->
  Forall (fun b=>0<b<256) (prefix raw) /\ 0<zlength (prefix raw)+1<=32768 /\
  bytes_at psegsAUS m io (to_bytes (prefix raw)++[Z_to_bv 8 0]).
Proof.
  intros (nul & values & bound & data). destruct (SU_A35_proof.path_split35 raw nul) as (split & width).
  split;[exact (SU_A35_lib.zstrlen_bytes35 raw values)|]. split;[unfold zlength,prefix in *;lia|].
  unfold to_bytes in data;rewrite split in data. apply bytes_at_app in data as [before _].
  rewrite map_app in before;exact before.
Qed.

Lemma keep W m final out : line m out -> munch W m final ->
  (forall a,io<=a<io+32768 -> outside W a) -> line final out.
Proof.
  destruct out as [raw|];[|tauto]. intros (nul & chars & size & source) writes apart.
  split;[exact nul|]. split;[exact chars|]. split;[exact size|].
  eapply ShadowKitA.bytes_at_munch;[exact source|exact writes|].
  intros i inside;unfold to_bytes in inside;rewrite length_map in inside;apply apart;unfold zlength in size;lia.
Qed.
