(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec StoreOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
Import ListNotations.
Local Open Scope Z_scope.
Section Output.
Variable segs : list Segment.
Local Notation mem := (word -> option byte).

Definition writable (m:mem) p n :=
  forall x:word, p <= bv_unsigned x < p+n -> wview segs m x <> None.

Lemma mapped_writable m p n : mapped m p n -> writable m p n.
Proof. intros H x range. specialize (H x range). unfold wview. destruct (m x); congruence. Qed.

Lemma grow m m' p n : mem_grows m m' -> writable m p n -> writable m' p n.
Proof. intros grows H x hx. apply (wview_grows segs m m' x grows), H, hx. Qed.

Lemma store m p cap a n : writable m p cap -> 0 <= a < 2^64 ->
  p <= a -> a + Z.of_nat n <= p+cap -> a + Z.of_nat n <= 2^64 ->
  store_ok segs m (zw a) n = true.
Proof. intros W low begin end_ bound. apply store_ok_of_all; rewrite u_zw_small by lia; [lia|].
  intros x hx. apply W; lia. Qed.

Lemma allowed m x : mem_inv segs m -> wview segs m x <> None -> ro_addr segs x = false.
Proof.
  intros inv ok. destruct (m x) as [b|] eqn:found; [exact (inv x b found)|].
  unfold wview in ok; rewrite found in ok. unfold ro_addr.
  destruct (find_segment _ _ _) as [s|]; [destruct (seg_writable s); [reflexivity|congruence]|reflexivity].
Qed.

Lemma store_preserves m p cap a bytes :
  mem_inv segs m -> writable m p cap -> 0 <= a -> p <= a ->
  a + Z.of_nat (length bytes) <= p+cap -> a + Z.of_nat (length bytes) <= 2^64 ->
  mem_inv segs (wbytes m (zw a) bytes).
Proof.
  intros inv W low begin end_ bound x b found.
  destruct (Z_le_dec a (bv_unsigned x)), (Z_lt_dec (bv_unsigned x) (a + Z.of_nat (length bytes))).
  1: apply (allowed m x inv), W; lia.
  all: rewrite MemRel.wbytes_inside in found by lia; exact (inv x b found).
Qed.

Definition byte_value (m:mem) a :=
  match mrd segs m (zw a) with Some b => bv_unsigned b | None => 0 end.

Lemma byte_cell m a : (exists b, mrd segs m (zw a) = Some b) ->
  MemRel.cell segs m a 1 (byte_value m a).
Proof.
  intros (b & found). unfold MemRel.cell, byte_value. rewrite rdn_unfold, found.
  cbn [rdn Z_to_le_bytes]. rewrite Z_to_bv_bv_unsigned; reflexivity.
Qed.

Lemma byte_from_cell m a v : 0 <= v < 256 -> MemRel.cell segs m a 1 v -> byte_value m a = v.
Proof.
  intros range H. unfold MemRel.cell in H. rewrite rdn_unfold in H. unfold byte_value.
  destruct (mrd segs m (zw a)) as [b|]; [|discriminate]. cbn [rdn Z_to_le_bytes] in H.
  injection H as ->. rewrite Z_to_bv_unsigned. unfold bv_wrap. apply Z.mod_small; exact range.
Qed.

Lemma cells_from_view m p n :
  (forall i, 0<=i<n -> exists b, mrd segs m (zw (p+i))=Some b) ->
  MemRel.cells segs m p 1 1 n (fun i=>byte_value m (p+i)).
Proof. intros read i hi. replace (p+1*i) with (p+i) by lia. apply byte_cell, read, hi. Qed.

Lemma buffer m p n : 0 <= p -> p + Z.of_nat n <= 2^64 ->
  writable m p (Z.of_nat n) ->
  (forall a, p<=a<p+Z.of_nat n -> exists b, mrd segs m (wa a)=Some b) ->
  exists bs, rw_cells segs m p [CB n bs].
Proof.
  intros low high W read. assert (S:stk segs m p (p+Z.of_nat n)).
  { split; [lia|]. split; [lia|]. intros a hi. split; [apply W; rewrite wa_unsigned by lia; lia|exact (read a hi)]. }
  destruct (stk_carve segs m p (p+Z.of_nat n) n S ltac:(lia)) as (_ & bytes & section).
  replace (p+Z.of_nat n-Z.of_nat n) with p in section by lia. exists bytes; exact section.
Qed.
End Output.
