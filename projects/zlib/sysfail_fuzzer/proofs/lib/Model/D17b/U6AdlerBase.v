(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate U6AdlerBase to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/U6AdlerBase.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Inputs Require Tgt_checksum_fuzzer_dsl_ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU Require DUImg.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.cks Require Import CkTables CkMathAdler.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
 
Abbreviation USEGS := Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition AMAG : Z := AddrU.a_adler32_z_1.
Definition RO_LO : Z := AddrU.a_adler32_z_1.
Definition RO_HI : Z := (addr! (AddrU.a_adler32_z_1 + 0x8)).

Definition img_ok (m : word -> option byte) : Prop :=
  forall i, (RO_LO <= i < RO_HI)%Z -> m (Z_to_bv 64 i) = None.

 

 
Lemma wview_ro_none : forall m x, (AddrU.img_lo <= x < AddrU.seg1_lo)%Z ->
  m (Z_to_bv 64 x) = None -> wview USEGS m (Z_to_bv 64 x) = None.
Proof.
  intros m x Hx Hm. unfold wview. rewrite Hm. rewrite u64_lit by lia.
   
  change USEGS with DUImg.psegs. rewrite DUImg.p_find_segment_1 by lia.
  replace ((AddrU.img_lo <=? x)%Z && (x + 1 <=? AddrU.seg1_lo)%Z)%bool with true
    by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
  reflexivity.
Qed.

 
Lemma store_ok_off_ro : forall m lo (N : nat),
  store_ok USEGS m (Z_to_bv 64 lo) N = true -> (0 <= lo)%Z -> (lo + Z.of_nat N <= 2 ^ 64)%Z ->
  (0 < Z.of_nat N)%Z ->
  img_ok m -> (RO_HI <= lo \/ lo + Z.of_nat N <= RO_LO)%Z.
Proof.
  intros m lo N Hok Hlo Hhi HN Himg.
  destruct (Z.le_gt_cases RO_HI lo) as [|H1]; [left; assumption|].
  destruct (Z.le_gt_cases (lo + Z.of_nat N) RO_LO) as [|H2]; [right; assumption|].
  exfalso. unfold RO_LO, RO_HI in *.
  set (x := Z.max lo AddrU.a_adler32_z_1).
  assert (Hx1 : (lo <= x < lo + Z.of_nat N)%Z) by (subst x; lia).
  assert (Hx2 : (AddrU.a_adler32_z_1 <= x < (addr! (AddrU.a_adler32_z_1 + 0x8)))%Z) by (subst x; lia).
  apply (store_ok_all USEGS m N (Z_to_bv 64 lo) ltac:(rewrite u64_lit by lia; lia) Hok (Z_to_bv 64 x)).
  - rewrite !u64_lit by lia. lia.
  - apply wview_ro_none; [lia|]. apply Himg. unfold RO_LO, RO_HI. lia.
Qed.

 
Lemma img_ok_wbytes : forall m (wa : word) bs,
  img_ok m ->
  (bv_unsigned wa + Z.of_nat (length bs) <= RO_LO \/ RO_HI <= bv_unsigned wa)%Z ->
  (bv_unsigned wa + Z.of_nat (length bs) <= 2 ^ 64)%Z ->
  img_ok (wbytes m wa bs).
Proof.
  intros m wa bs Hi Hout Hnw i Hr. unfold RO_LO, RO_HI in *.
  rewrite wbytes_outside; [apply Hi; exact Hr | | exact Hnw].
  unfold in_rng. rewrite u64_lit by lia. lia.
Qed.

 
Definition amag_bs : list byte :=
  match rdn USEGS (fun _ => None) (Z_to_bv 64 AMAG) 8 return list byte with Some bs => bs | None => @nil byte end.

Lemma rd_amag_rom : rdn USEGS (fun _ => None) (Z_to_bv 64 AMAG) 8 = Some amag_bs.
Proof. vm_compute. reflexivity. Qed.

Lemma rd_amag : forall m, img_ok m -> rdn USEGS m (Z_to_bv 64 AMAG) 8 = Some amag_bs.
Proof.
  intros m Hm. rewrite (rdn_img USEGS m AMAG 8 RO_LO RO_HI Hm); [apply rd_amag_rom | | | |]; unfold AMAG, RO_LO, RO_HI; cbn; lia.
Qed.

Lemma amag_bs_val : bytes_le_to_Z amag_bs = AMAGIC.
Proof. vm_compute. reflexivity. Qed.

Lemma amag_bs_v : bytes_le_to_Z amag_bs = bv_unsigned (Z_to_bv 64 AMAGIC).
Proof. rewrite amag_bs_val. reflexivity. Qed.
End FXG.
