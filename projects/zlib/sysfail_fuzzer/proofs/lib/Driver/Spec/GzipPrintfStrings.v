(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List NArith ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require AstrOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A47_lib SU_A48_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU.
Import ListNotations.
Local Open Scope Z_scope.

Lemma arena_head segs m head ar blocks id size tail :
  ar = (id, size) :: tail -> VmRepA.arena_chain segs m head ar blocks ->
  exists more, blocks = (id, head, size) :: more /\ 0 < head.
Proof.
  intros -> chain. destruct blocks as [|[[id' base] size'] more]; [contradiction|].
  destruct chain as (-> & -> & <- & pos & _). exists more. auto.
Qed.

Lemma arena_bytes segs m addr raw :
  rw_cells segs m addr [CB (length raw) (F_fmt_fp_lib.zb raw)] ->
  Forall (fun v => 0 <= v < 256) raw -> In 0 raw ->
  let str := GzPutArmsS.cstr_before_nul raw in
  bytes_at segs m addr (F_fmt_fp_lib.zb str ++ [Z_to_bv 8 0]) /\
  Forall (fun v => 0 < v < 256) str /\ zlength str + 1 <= zlength raw.
Proof.
  intros [[_ bytes] _] valid nul str.
  destruct (SU_A47_lib.cstr_split47 raw nul) as (rest & shape).
  cbn [cells_bytes cbytes] in bytes. rewrite app_nil_r in bytes.
  change (raw = str ++ 0 :: rest) in shape.
  rewrite shape, F_fmt_fp_lib.zb_app in bytes.
  change (bytes_at segs m addr (F_fmt_fp_lib.zb str ++ [Z_to_bv 8 0] ++ F_fmt_fp_lib.zb rest)) in bytes.
  rewrite app_assoc in bytes.
  split; [exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) bytes))|].
  split; [exact (SU_A47_lib.cstr_bytes47 _ valid)|].
  pose proof (SU_A47_lib.cstr_len47 raw nul). unfold str, zlength. lia.
Qed.

Definition precision_data := repeat 65 (Z.to_nat GzPrintfArmS.ASTR_MAX).

Lemma precision_length : zlength precision_data = 40000.
Proof. unfold zlength, precision_data. rewrite repeat_length, SU_A48_proof.z2n_40000_48.
  exact SU_A48_proof.n2z_40000_48. Qed.

Lemma precision_bytes segs m addr :
  (exists bytes, rw_cells segs m addr [CB 40001 bytes] /\ AstrOk.astr_ok bytes) ->
  rw_cells segs m addr [C1 (Z_to_bv 8 65)] ->
  bytes_at segs m addr (F_fmt_fp_lib.zb precision_data ++ [Z_to_bv 8 0]).
Proof.
  intros (data & [[_ full] _] & _ & [cold|fill]) [[_ byte] _].
  all: cbn [cells_bytes cbytes] in full; rewrite app_nil_r in full.
  - destruct cold as (first & rest & -> & other).
    change (bytes_at segs m addr [Z_to_bv 8 65]) in byte.
    destruct full as (_ & _ & full), byte as (_ & _ & byte).
    specialize (full 0%nat ltac:(cbn [length]; lia)).
    specialize (byte 0%nat ltac:(cbn [length]; lia)).
    change (mrd segs m (wa (addr + 0)) = Some first) in full.
    change (mrd segs m (wa (addr + 0)) = Some (Z_to_bv 8 65)) in byte.
    rewrite byte in full. injection full as <-. exfalso. apply other. reflexivity.
  - rewrite fill in full. unfold precision_data, F_fmt_fp_lib.zb.
    rewrite SU_A48_proof.z2n_40000_48, map_repeat. exact full.
Qed.

Definition image_padding segs addr :=
  forallb (fun i => match seg_rom segs (wa (addr + Z.of_nat i)) with Some _ => true | None => false end) (seq 0 7).

Local Lemma padding segs m addr :
  0 <= addr -> addr + 7 <= 2^64 -> image_padding segs addr = true ->
  exists slack, length slack = 7%nat /\ bytes_at segs m addr slack.
Proof.
  intros pos top img. unfold image_padding in img. rewrite forallb_forall in img.
  assert (present : forall a, addr <= a < addr + 7 -> exists b, mrd segs m (wa a) = Some b).
  { intros a range. specialize (img (Z.to_nat (a-addr)) ltac:(apply in_seq; lia)).
    rewrite Z2Nat.id in img by lia. replace (addr+(a-addr)) with a in img by lia.
    unfold mrd. destruct (m (wa a)) as [b|]; [exists b; reflexivity|].
    destruct (seg_rom segs (wa a)) as [b|]; [exists b; reflexivity|discriminate]. }
  remember 7%nat as n in |- *. replace 7 with (Z.of_nat n) in top, present by (subst; reflexivity).
  clear img Heqn. revert addr pos top present. induction n as [|n ih]; intros addr pos top present.
  - exists []. split; [reflexivity|]. split; [exact pos|]. split; [exact top|]. intros i bound. inversion bound.
  - destruct (present addr ltac:(lia)) as (b & first).
    destruct (ih (addr+1) ltac:(lia) ltac:(lia) ltac:(intros; apply present; lia)) as (rest & len & _ & _ & read).
    exists (b::rest). split; [cbn [length]; congruence|]. split; [exact pos|]. split; [cbn [length]; rewrite len; exact top|].
    intros [|i] bound; cbn [nth_error]; [rewrite Z.add_0_r; exact first|].
    rewrite <- (read i ltac:(cbn [length] in bound; lia)).
    replace (addr + Z.of_nat (S i)) with (addr + 1 + Z.of_nat i) by lia. reflexivity.
Qed.

Definition precision_memory segs m addr :=
  exists slack, bytes_at segs m addr (F_fmt_fp_lib.zb precision_data ++ Z_to_bv 8 0 :: slack) /\
    zlength slack = 7 /\ (-(addr + zlength precision_data + 1)) mod 8 = zlength slack.

Local Lemma precision_padded segs m addr :
  (exists bytes, rw_cells segs m addr [CB 40001 bytes] /\ AstrOk.astr_ok bytes) ->
  rw_cells segs m addr [C1 (Z_to_bv 8 65)] ->
  0 <= addr -> addr + 40008 <= 2^64 -> addr mod 8 = 0 ->
  image_padding segs (addr+40001) = true -> precision_memory segs m addr.
Proof.
  intros whole first pos top aligned img.
  destruct (padding segs m (addr+40001) ltac:(lia) ltac:(lia) img) as (slack & len & tail).
  exists slack. assert (n : zlength slack = 7) by (unfold zlength; rewrite len; reflexivity).
  split.
  - change (F_fmt_fp_lib.zb precision_data ++ Z_to_bv 8 0 :: slack) with (F_fmt_fp_lib.zb precision_data ++ [Z_to_bv 8 0] ++ slack).
    rewrite app_assoc. apply (proj2 (bytes_at_app _ _ _ _ _)). split; [exact (precision_bytes _ _ _ whole first)|].
    rewrite length_app, F_fmt_fp_lib.zb_length, Nat2Z.inj_add.
    change (Z.of_nat (length precision_data)) with (zlength precision_data). rewrite precision_length.
    change (Z.of_nat (length [Z_to_bv 8 0])) with 1. replace (addr+(40000+1)) with (addr+40001) by lia. exact tail.
  - split; [exact n|]. rewrite precision_length, n. Z.div_mod_to_equations; lia.
Qed.

Local Ltac layout := first [solve [apply Z.leb_le; vm_compute; reflexivity] | vm_compute; reflexivity].

Theorem precision_A m :
  ArmStmtSA.astr_okSA m -> rw_cells DASImg.psegsAS m AddrAS.d_sc_astr [C1 (Z_to_bv 8 65)] ->
  precision_memory DASImg.psegsAS m AddrAS.d_sc_astr.
Proof. intros whole first. eapply precision_padded; [exact whole|exact first|layout|layout|layout|layout]. Qed.

Theorem precision_AU m :
  KeepDefsSAU.astr_okSAU m -> rw_cells DAUSImg.psegsAUS m AddrAUS.d_sc_astr [C1 (Z_to_bv 8 65)] ->
  precision_memory DAUSImg.psegsAUS m AddrAUS.d_sc_astr.
Proof. intros whole first. eapply precision_padded; [exact whole|exact first|layout|layout|layout|layout]. Qed.
