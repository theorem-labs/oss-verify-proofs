(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Cells Frame Mem Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require IbStk6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation segs := psegsAS.
Local Notation wz := (Z_to_bv 64).
Local Notation W p := [(p+16,p+24)] (only parsing).

Definition advanced m a v := write_to_mem m (wa (a+16)) (le8 (wz (mv_pc v+1))).

Lemma advance m a v :
  0<=a -> a+648<=2^64 -> mem_inv segs m -> VAT segs m a v ->
  store_ok segs m (wa (a+16)) 8=true /\ VAT segs (advanced m a v) a (set_pc v (mv_pc v+1)) /\
  munch (W a) m (advanced m a v) /\ wmono segs m (advanced m a v) /\ mem_inv segs (advanced m a v).
Proof.
  intros low high inv vm.
  pose proof (rw_cells_store_ok segs m a (vcells v) 16 _ 8 vm eq_refl eq_refl) as ok.
  pose proof (rw_cells_write segs m a (vcells v) 16 _ (C8 (wz (mv_pc v+1))) vm eq_refl eq_refl I) as changed.
  split;[exact ok|]. split;[exact changed|].
  unfold advanced. split;[eapply munch_write;[apply munch_refl| | |];cbn;lia|].
  split;[apply wmono_write,wmono_refl|eapply mem_inv_store;[exact inv|exact ok]].
Qed.

Lemma vm_shadow R m a i :
  a mod 8=0 -> 0<=a -> 0<=i<81 -> shz0 segs m a VSIZE -> rng R (shadow_of a) (Z.of_nat (nshz a VSIZE)) ->
  rng R (shadow_of (a+8*i)) 1 /\ ov_read_bytes segs m (wa (shadow_of (a+8*i))) 1=Some [Z_to_bv 8 0].
Proof.
  intros aligned low idx bytes zone.
  assert (count:nshz a VSIZE=81%nat) by (apply Nat2Z.inj;rewrite nshz_val by (unfold VSIZE;lia);unfold VSIZE;cbn;Z.div_mod_to_equations;lia).
  unfold shz0 in bytes. rewrite count in bytes,zone.
  assert (sh:shadow_of (a+8*i)=shadow_of a+i) by (unfold shadow_of;rewrite shr3_add by lia;lia).
  rewrite sh. split;[eapply rng_sub;[exact zone|lia|cbn;lia]|].
  eapply (u8ro_read segs _ _ _ i _ _ bytes);[apply nth_error_repeat;lia|lia|reflexivity].
Qed.

Lemma shadow_separate data n a :
  amem_rng data n -> amem_rng a VSIZE -> 0<n ->
  shadow_of data + Z.of_nat (nshz data n)<=a+16 \/ a+24<=shadow_of data.
Proof.
  intros legal target nonempty.
  assert (low:0<=data) by (unfold amem_rng,SHB,HIGHMEM_LO in legal;lia).
  rewrite nshz_val by lia. rewrite shadow_of_div. unfold amem_rng,VSIZE,SHB,HIGHMEM_LO in *.
  Z.div_mod_to_equations;lia.
Qed.

Lemma preserve m m' a v payload :
  u8_pre a v payload -> amem_rng a VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
  0<mv_prog_len v -> munch (W a) m m' -> u8ro segs m (mv_prog v) payload ->
  shz0 segs m a VSIZE -> shz segs m (mv_prog v) (mv_prog_len v) ->
  u8ro segs m' (mv_prog v) payload /\ shz0 segs m' a VSIZE /\ shz segs m' (mv_prog v) (mv_prog_len v).
Proof.
  intros (_ & _ & _ & _ & len & _ & _ & start & disjoint) vm prog positive agree bytes clean (last & allowed & shadow).
  split.
  - eapply u8ro_transport;[exact bytes|exact agree|]. cbn [disjoint_from]. unfold VSIZE in *;intuition lia.
  - split.
    + unfold shz0 in *. eapply u8ro_transport;[exact clean|exact agree|]. cbn [disjoint_from]. rewrite repeat_length.
      split;[apply shadow_separate;[exact vm|exact vm|unfold VSIZE;lia]|exact I].
    + exists last. split;[exact allowed|]. eapply u8ro_transport;[exact shadow|exact agree|].
      cbn [disjoint_from]. rewrite IbStk6a.shz_bytes_length by lia. split;[apply shadow_separate;assumption|exact I].
Qed.

Lemma operand R m v payload :
  0<=mv_pc v<mv_frame_end v -> mv_frame_end v<=mv_prog_len v -> 0<=mv_prog v ->
  mv_prog v+mv_prog_len v<=2^47 -> Z.of_nat (length payload)=mv_prog_len v -> u8ro segs m (mv_prog v) payload ->
  shz segs m (mv_prog v) (mv_prog_len v) -> rng R (mv_prog v) (mv_prog_len v) ->
  rng R (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
  let ptr:=mv_prog v+mv_pc v in
  rng R ptr 1 /\ rng R (shadow_of ptr) 1 /\
  exists b k, u8_val v payload=bv_unsigned b /\ 0<=bv_unsigned b<256 /\
    ov_read_bytes segs m (wa ptr) 1=Some [b] /\
    ov_read_bytes segs m (wa (shadow_of ptr)) 1=Some [Z_to_bv 8 k] /\ addr_ok ptr k.
Proof.
  intros live bounded start cap len bytes clean data shade ptr.
  destruct (shz_read segs m (mv_prog v) (mv_prog_len v) ptr ltac:(lia) ltac:(lia)
    ltac:(lia) clean ltac:(unfold ptr;lia)) as (k & test & allowed).
  destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b & member & val).
  split;[eapply rng_sub;[exact data|unfold ptr;lia|unfold ptr;lia]|].
  split;[eapply rng_sub;[exact shade| |];unfold ptr;rewrite ?nshz_val, !shadow_of_div by lia;Z.div_mod_to_equations;lia|].
  exists b,k. split;[unfold u8_val;rewrite (proj2 (Z.ltb_lt _ _) (proj2 live));exact val|].
  split;[exact (bv_unsigned_in_range 8 b)|]. split;[eapply u8ro_read;[exact bytes|exact member|lia|reflexivity]|].
  split;[rewrite ov_rdn,rdn_unfold,test;reflexivity|exact allowed].
Qed.
