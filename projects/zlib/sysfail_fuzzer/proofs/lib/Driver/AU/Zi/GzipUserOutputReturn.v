(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Cells Mem ZBridge Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZIBA Require IbPostKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
Import ListNotations.
Open Scope Z_scope.
Local Notation segs := psegsAUS.
Local Notation placement := GzipOutputLayoutAU.location.
Local Notation static := GzipDecompStaticOutputAU.inside.
Local Definition epi (frame flag : Z) : MemRel.franges := [(frame,8);(shadow_of frame,8);(flag,1)].

Lemma write_range m p n : GzipDecompStaticOutputAU.backed m p n -> placement p n ->
  p+n<=2^64 -> wr_at segs m p n.
Proof.
  intros backing place high.
  pose proof (GzipOutputLayoutAU.output_lower_bound _ _ place) as low.
  split;[lia|split;[lia|]]. intros i hi. apply (GzipDecompStaticOutputAU.permission _ _ _ backing).
  rewrite wa_unsigned by lia;lia.
Qed.

Lemma output_bytes m m' F flagp p n written ob :
  wr_at segs m' p n -> placement p n -> p+n<=2^64 -> 0<=written<=n ->
  MemRel.cells segs m p 1 1 written (arr_get ob) ->
  MemRel.agree_out (epi F flagp) m m' -> MemRel.disj_franges (epi F flagp) p written ->
  exists junk, rw_cells segs m' p [CB (length (arr_slice ob 0 written)) (to_bytes (arr_slice ob 0 written));
                                    CB (Z.to_nat (n-zlength (arr_slice ob 0 written))) junk].
Proof.
  intros wr place high size contents frame disjoint.
  pose proof wr as (low & _ & perm).
  assert (copied : MemRel.cells segs m' p 1 1 written (arr_get ob)).
  { eapply MemRel.cells_agree_out;[exact frame|intros x hx;apply disjoint;lia|lia|lia|lia|exact contents]. }
  pose proof (IbPostKitA.cells1_bytes_atA m' p written ob written copied low ltac:(lia) ltac:(lia)) as bytes.
  pose proof (IbPostKitA.zlength_slice0A ob written ltac:(lia)) as len.
  assert (count : length (arr_slice ob 0 written)=Z.to_nat written)
    by (apply Nat2Z.inj;rewrite Z2Nat.id by lia;exact len).
  rewrite len.
  assert (rest : exists junk,rw_cells segs m' (p+written) [CB (Z.to_nat (n-written)) junk]).
  { destruct place as [above|fixed].
    - apply IbPostKitA.rw_cb_of_wviewA;[lia|lia|right;lia|].
      intros a hx;specialize (perm (a-p) ltac:(lia));replace (p+(a-p)) with a in perm by lia;exact perm.
    - apply GzipDecompStaticOutputAU.bytes;unfold static in *;rewrite Z2Nat.id by lia;lia. }
  destruct rest as [junk rest];exists junk;apply IbPostKitA.rw_join1A.
  - split;[split|].
    + cbn [cells_wf cell_wf];unfold to_bytes;rewrite length_map;split;[reflexivity|exact I].
    + cbn [cells_bytes cbytes];rewrite app_nil_r;exact bytes.
    + cbn [cells_size csize];rewrite Nat.add_0_r,count.
      pose proof (IbPostKitA.wr_subA m' p n 0 written wr ltac:(lia) ltac:(lia) ltac:(lia)) as sub.
      rewrite Z.add_0_r in sub;rewrite ?Z2Nat.id by lia;exact sub.
  - apply (IbPostKitA.rw_atA _ (p+written));[cbn [csize];rewrite count;lia|exact rest].
Qed.
