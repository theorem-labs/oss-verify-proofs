(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Mem Cells Frame Walk FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS stage_siteSA_io_proof.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
Local Notation io := AddrAUS.d_sc_io.
Definition copied_at base len (m final:mem) := stage_siteSA_io_proof.splitmA base (base+len) final m.
Definition copied len (m final:mem) := stage_siteSA_io_proof.splitmA io (io+len) final m.

Lemma split_writes_at base len m final rest :
  munch ((base,base+len)::rest) m final -> wmono psegsAUS m final ->
  munch [(base,base+len)] m (copied_at base len m final) /\ munch rest (copied_at base len m final) final /\
  wmono psegsAUS m (copied_at base len m final) /\ wmono psegsAUS (copied_at base len m final) final.
Proof.
  intros writes wm. split;[apply stage_siteSA_io_proof.split_munch_backA|]. split.
  - intros x out. unfold copied_at. destruct (Z_le_dec base (bv_unsigned x)),(Z_lt_dec (bv_unsigned x) (base+len)).
    all: first [rewrite stage_siteSA_io_proof.splitmA_in by lia;reflexivity|rewrite stage_siteSA_io_proof.splitmA_out by lia;apply writes;split;[lia|exact out]].
  - unfold copied_at,stage_siteSA_io_proof.splitmA. split;intros x;unfold wview;destruct ((base<=?bv_unsigned x) && (bv_unsigned x<?base+len))%bool;
      first [tauto|exact (wm x)].
Qed.

Lemma split_writes len m final rest :
  munch ((io,io+len)::rest) m final -> wmono psegsAUS m final ->
  munch [(io,io+len)] m (copied len m final) /\ munch rest (copied len m final) final /\
  wmono psegsAUS m (copied len m final) /\ wmono psegsAUS (copied len m final) final.
Proof. apply split_writes_at. Qed.

Lemma whole (n:nat) m final new old :
  (n<=32769)%nat -> rw_cells psegsAUS m io [CB 32769 old] -> rw_cells psegsAUS final io [CB n new] ->
  exists bytes,rw_cells psegsAUS (copied (Z.of_nat n) m final) io [CB 32769 bytes].
Proof.
  intros size prior prefix. set (k:=(32769-n)%nat).
  assert (width:(n+k)%nat=32769%nat) by (unfold k;lia).
  assert (suffix:rw_cells psegsAUS m (io+Z.of_nat n) [CB k (skipn n old)]) by
    (apply stage_siteSA_io_proof.rw_cells_CB_suffixA;rewrite width;exact prior).
  set (patched:=copied (Z.of_nat n) m final).
  assert (pre:rw_cells psegsAUS patched io [CB n new]).
  { eapply (DrvAgree.rw_cells_magree _ (fun a=>io<=a<io+Z.of_nat n));[|exact prefix|].
    - intros a range inside. assert (same:patched (wa a)=final (wa a)) by
        (apply stage_siteSA_io_proof.splitmA_in;rewrite wa_unsigned by lia;exact inside).
      split;[exact same|unfold wview;now rewrite same].
    - cbn [cells_size csize];now rewrite Nat.add_0_r. }
  assert (tail:rw_cells psegsAUS patched (io+Z.of_nat n) [CB k (skipn n old)]).
  { eapply (DrvAgree.rw_cells_magree _ (fun a=>io+Z.of_nat n<=a));[|exact suffix|].
    - intros a range inside. assert (same:patched (wa a)=m (wa a)) by
        (apply stage_siteSA_io_proof.splitmA_out;rewrite wa_unsigned by lia;lia).
      split;[exact same|unfold wview;now rewrite same].
    - intros;lia. }
  exists (new++skipn n old). rewrite <-width. apply stage_siteSA_io_proof.rw_cells_CB_appA;assumption.
Qed.
