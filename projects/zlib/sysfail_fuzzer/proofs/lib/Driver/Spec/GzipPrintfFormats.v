(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Image PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPrintfPieces48 GzPrintfRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A48_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_model2 Printf_ref2s.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg RoLitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg RoLitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
Import ListNotations.
Local Open Scope Z_scope.

Definition text k := removelast (GzPrintfArmS.pf_fmt k).

Definition supported k := (k < 9)%N.

Definition format_result fmt args out r : Prop :=
  exists k n str w ps,
    supported k /\ fmt = text k /\ args = GzPrintfArmS.pf_args k n str w /\
    Printf_model2.printf_pieces2 (GzPrintfArmS.pf_fmt k) args = Some (ps, r) /\ out = concat ps /\
    (k = 6%N -> -1 <= w).

Lemma driver_result k n str w ps r :
  supported k -> 0 <= w ->
  Printf_model2.printf_pieces2 (GzPrintfArmS.pf_fmt k) (GzPrintfArmS.pf_args k n str w) = Some (ps,r) ->
  format_result (text k) (GzPrintfArmS.pf_args k n str w) (concat ps) r.
Proof.
  intros range width pieces. exists k,n,str,w,ps. repeat split; auto; lia.
Qed.

Local Ltac formats k :=
  let cases := fresh in
  assert (cases : k = 0%N \/ k = 1%N \/ k = 2%N \/ k = 3%N \/ k = 4%N \/
    k = 5%N \/ k = 6%N \/ k = 7%N \/ k = 8%N) by lia;
  destruct cases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]].

Theorem format_model k n str w :
  (k < 9)%N -> 0 <= w ->
  let fmt := GzPrintfArmS.pf_fmt k in
  let args := GzPrintfArmS.pf_args k n str w in
  fmt = text k ++ [0] /\ Printf_model2.pass1_ok2 fmt = true /\
  Printf_ref2s.star_args_ok fmt args /\ Printf_model.fp_calls (length fmt) fmt args = [].
Proof.
  intros bound width. formats k.
  all: cbn zeta; (split; [reflexivity|]); (split; [vm_compute; reflexivity|]); split.
  all: try reflexivity; try exact I.
  apply Printf_ref2s.star_args_ok_of_Forall. cbn [GzPrintfArmS.pf_args].
  apply Forall_cons; [exact (ltac:(lia) : -1 <= w)|].
  apply Forall_cons; [exact I|apply Forall_nil].
Qed.

Theorem rendered k n str w :
  (k < 9)%N -> 0 <= n < 2^32 -> Forall (fun ch => 0 < ch < 256) str ->
  (length str <= 255)%nat -> 0 <= w <= GzPrintfArmS.ASTR_MAX ->
  let fmt := text k ++ [0] in
  let args := GzPrintfArmS.pf_args k n str w in
  exists ps r, Printf_model2.printf_pieces2 fmt args = Some (ps, r) /\
    0 <= r <= GzPrintfArmS.ASTR_MAX /\
    Forall (fun ch => 0 <= ch < 256) (concat ps) /\
    Printf_model2.pass1_ok2 fmt = true /\ Printf_ref2s.star_args_ok fmt args /\
    Printf_model.fp_calls (length fmt) fmt args = [].
Proof.
  intros range nb bytes len wb. cbn zeta.
  destruct (format_model k n str w range (proj1 wb)) as (nul & pass & star & fp).
  rewrite <- nul.
  destruct (GzPrintfPieces48.pf48_pieces2_some k n str w range nb bytes len wb)
    as (ps & r & pieces & limit).
  exists ps, r. split; [exact pieces|]. split; [exact limit|]. split.
  - apply (GzPrintfRunPf.pp_op48 k n str w ps r); [|exact pieces].
    change (Forall (fun ch => 0 <= ch < 256) str).
    apply Forall_impl with (P := fun ch => 0 < ch < 256); [|exact bytes].
    intros ch HB. exact (conj (Z.lt_le_incl _ _ (proj1 HB)) (proj2 HB)).
  - exact (conj pass (conj star fp)).
Qed.

Module A.
Module Globals := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.
Local Notation segs := DASImg.psegsAS.

Definition address k :=
  nth (N.to_nat k)
    [AddrAS.d___str__103; AddrAS.d___str__104; AddrAS.d___str__105;
     AddrAS.d___str__106; AddrAS.d___str__107; AddrAS.d___str__108;
     AddrAS.d___str__109; AddrAS.d___str__110; AddrAS.d___str__111] 0.

Theorem literal k : (k < 9)%N ->
  RoLitSA.ro_lit (address k) (text k) /\
  In (address k, Z.of_nat (length (text k)) + 1) Globals.ASAN_GLOBALS_A /\
  ~ Globals.relro_globA (address k) /\
  65536 <= address k /\
  address k + Z.of_nat (length (text k)) + 1 <= AddrAS.d__ZTVN11__sanitizer17SymbolizerProcessE + 0x30.
Proof.
  intro range. formats k.
  all: (split; [apply RoLitSA.ro_lit_of_b; vm_compute; reflexivity|]);
    (split; [Globals.row_in|]);
    (split; [unfold Globals.relro_globA; vm_compute; intuition discriminate|]);
    split; apply Z.leb_le; vm_compute; reflexivity.
Qed.

Theorem format_bytes m k : (k < 9)%N -> Mem.mem_inv segs m ->
  Mem.bytes_at segs m (address k) (F_fmt_fp_lib.zb (text k) ++ [Z_to_bv 8 0]) /\
  Forall (fun ch => 0 < ch < 256) (text k) /\
  (forall i, 0 <= i <= Z.of_nat (length (text k)) ->
    PropExec.seg_rom segs (Mem.wa (address k + i)) <> None).
Proof.
  intros range inv. destruct (proj1 (literal k range)) as (_ & bytes & positive).
  split.
  - specialize (bytes m inv). rewrite map_app in bytes. exact bytes.
  - split; [exact positive|].
    assert (rom : Image.ro_bytes_b segs (address k) (F_fmt_fp_lib.zb (text k ++ [0])) = true).
    { formats k; vm_compute; reflexivity. }
    intros i bound. apply (SU_A48_proof.ro_bytes_b_rom48 _ _ _ rom).
    unfold F_fmt_fp_lib.zb. rewrite length_map, length_app. cbn. lia.
Qed.
End A.

Module AU.
Module Globals := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.
Local Notation segs := DAUSImg.psegsAUS.

Definition address k :=
  nth (N.to_nat k)
    [AddrAUS.d___str__104; AddrAUS.d___str__105; AddrAUS.d___str__106;
     AddrAUS.d___str__107; AddrAUS.d___str__108; AddrAUS.d___str__109;
     AddrAUS.d___str__110; AddrAUS.d___str__111; AddrAUS.d___str__112] 0.

Theorem literal k : (k < 9)%N ->
  RoLitSAU.ro_lit (address k) (text k) /\
  In (address k, Z.of_nat (length (text k)) + 1) Globals.ASAN_GLOBALS_A /\
  ~ Globals.relro_globA (address k) /\
  65536 <= address k /\
  address k + Z.of_nat (length (text k)) + 1 <= AddrAUS.d__ZTVN11__sanitizer17SymbolizerProcessE + 0x30.
Proof.
  intro range. formats k.
  all: (split; [apply RoLitSAU.ro_lit_of_b; vm_compute; reflexivity|]);
    (split; [Globals.row_in|]);
    (split; [unfold Globals.relro_globA; vm_compute; intuition discriminate|]);
    split; apply Z.leb_le; vm_compute; reflexivity.
Qed.

Theorem format_bytes m k : (k < 9)%N -> Mem.mem_inv segs m ->
  Mem.bytes_at segs m (address k) (F_fmt_fp_lib.zb (text k) ++ [Z_to_bv 8 0]) /\
  Forall (fun ch => 0 < ch < 256) (text k) /\
  (forall i, 0 <= i <= Z.of_nat (length (text k)) ->
    PropExec.seg_rom segs (Mem.wa (address k + i)) <> None).
Proof.
  intros range inv. destruct (proj1 (literal k range)) as (_ & bytes & positive).
  split.
  - specialize (bytes m inv). rewrite map_app in bytes. exact bytes.
  - split; [exact positive|].
    assert (rom : Image.ro_bytes_b segs (address k) (F_fmt_fp_lib.zb (text k ++ [0])) = true).
    { formats k; vm_compute; reflexivity. }
    intros i bound. apply (SU_A48_proof.ro_bytes_b_rom48 _ _ _ rom).
    unfold F_fmt_fp_lib.zb. rewrite length_map, length_app. cbn. lia.
Qed.
End AU.
