(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg StdioFiles RMallocRep RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_ctx RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition locale_tlsSU (a : Z) : Prop := RATP - 48 <= a < RATP - 40.

 
Definition exit_kitSU (m : word -> option byte) : Prop :=
  (exists tid, 0 < tid < 4194304 /\ RDriver_ctx.RSTAT tid m) /\ stderr_file m
  /\ GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP).

 
Definition exit_kit_cellsSU (a : Z) : Prop := RDriver_ctx.rstat_addr a \/ RDriver_ctx.stderr_addr a \/ locale_tlsSU a.

Lemma stderr_file_magreeSU : forall (P : Z -> Prop) m m',
  magree psegsUS P m m' -> (forall a, RDriver_ctx.stderr_addr a -> P a) -> stderr_file m -> stderr_file m'.
Proof.
  intros P m m' AG HP (flags & mode & e & wend & tail & H). exists flags, mode, e, wend, tail.
  eapply rw_cells_magree; [exact AG| exact H|]. intros a Ha. apply HP. unfold RDriver_ctx.stderr_addr. cbn in Ha. lia.
Qed.

 
Lemma Z_to_le_bytes_bytes_le_to_ZSU : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|].
  cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Hb. unfold bv_modulus in Hb. cbn in Hb.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N].
    rewrite <- Z.land_ones by lia. rewrite Z.land_lor_distr_l.
    rewrite (Z.land_ones (bv_unsigned b) 8) by lia. rewrite Z.mod_small by lia.
    replace (Z.land (Z.shiftl (bytes_le_to_Z bs) 8) (Z.ones 8)) with 0; [rewrite Z.lor_0_r; reflexivity|].
    symmetry. apply Z.bits_inj'. intros k Hk. rewrite Z.land_spec, Z.bits_0. destruct (Z.ltb_spec0 k 8).
    + rewrite Z.shiftl_spec_low by lia. reflexivity.
    + rewrite (Z.ones_spec_high 8) by lia. apply Bool.andb_false_r.
  - rewrite Z.shiftr_lor. rewrite (Z.shiftr_div_pow2 (bv_unsigned b) 8) by lia. rewrite Z.div_small by lia.
    rewrite Z.lor_0_l. rewrite Z.shiftr_shiftl_l by lia. rewrite Z.sub_diag, Z.shiftl_0_r. exact IH.
Qed.

Lemma le8_surjSU : forall bs : list byte, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs.
Proof.
  intros bs L. unfold le8, word_to_le_bytes, le_bytes_to_word. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  cbn [Z.of_N]. rewrite (Z_to_le_bytes_mod 8 _ 64) by lia. rewrite <- L at 1. apply Z_to_le_bytes_bytes_le_to_ZSU.
Qed.

 
Lemma rom8_ro_cellsSU : forall (m : word -> option byte) (A : Z), 0 <= A -> A + 8 <= 2^64 ->
  (forall i, 0 <= i < 8 -> seg_rom psegsUS (Mem.wa (A + i)) <> None) -> exists c, ro_cells psegsUS m A [C8 c].
Proof.
  intros m A HA HB HR.
  set (bs := map (fun i : nat => match mrd psegsUS m (wa (A + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end) (seq 0 8)).
  assert (LB : length bs = 8%nat) by (unfold bs; rewrite length_map, length_seq; reflexivity).
  exists (le_bytes_to_word bs). unfold ro_cells, cells_at. split; [cbn; tauto|].
  cbn [cells_bytes cbytes]. rewrite app_nil_r. rewrite (le8_surjSU bs LB).
  split; [lia|]. split; [rewrite LB; lia|].
  intros i Hi. rewrite LB in Hi. unfold bs. rewrite nth_error_map, nth_error_seq.
  replace (i <? 8)%nat with true by (symmetry; apply Nat.ltb_lt; lia). cbn [option_map]. replace (0 + i)%nat with i by lia.
  destruct (mrd psegsUS m (wa (A + Z.of_nat i))) eqn:E; [reflexivity|].
  exfalso. unfold mrd in E. destruct (m (wa (A + Z.of_nat i))); [discriminate|].
  apply (HR (Z.of_nat i)); [lia| exact E].
Qed.

 
Lemma LOCALE_OK_magreeSU : forall (P : Z -> Prop) m m', magree psegsUS P m m' -> (forall a, locale_tlsSU a -> P a) ->
  GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP) -> GzLocaleP.LOCALE_OK psegsUS m' (Z_to_bv 64 RATP).
Proof.
  intros P m m' AG HP (T & L & c & C1 & C2 & R). split; [exact T|].
  pose proof (cells_at_bound psegsUS m _ _ C2) as (B1 & B2). cbn [cells_size csize] in B2.
  destruct (rom8_ro_cellsSU m' (bv_unsigned L + 40)) as [c' C2']; [lia| lia| exact R|].
  exists L, c'. split; [| split; [exact C2'| exact R]].
  assert (ER : bv_unsigned (Z_to_bv 64 RATP) = RATP) by (unfold RATP; vm_compute; reflexivity).
  unfold ro_cells, cells_at in C1 |- *. destruct C1 as [W1 B1']. split; [exact W1|].
  eapply bytes_at_magree; [exact AG| exact B1'|].
  intros a Ha. apply HP. unfold locale_tlsSU. rewrite ER in Ha. cbn [cells_bytes cbytes] in Ha.
  rewrite app_nil_r, length_le8 in Ha. lia.
Qed.



Lemma exit_kitSU_frame : forall m m', exit_kitSU m -> magree psegsUS exit_kit_cellsSU m m' -> exit_kitSU m'.
Proof.
  intros m m' [(tid & TR & RS) [SE LO]] AG. split; [exists tid; split; [exact TR|]| split].
  - eapply (RDriver_ctx.RSTAT_agree tid _ m m' AG); [| exact RS]. intros a Ha. left. exact Ha.
  - eapply (stderr_file_magreeSU _ m m' AG); [| exact SE]. intros a Ha. right. left. exact Ha.
  - eapply (LOCALE_OK_magreeSU _ m m' AG); [| exact LO]. intros a Ha. right. right. exact Ha.
Qed.

Lemma exit_kitSU_munch : forall W m m', munch W m m' -> wmono psegsUS m m' -> (forall a, exit_kit_cellsSU a -> outside W a) ->
  exit_kitSU m -> exit_kitSU m'.
Proof.
  intros W m m' MU WM HW K. apply (exit_kitSU_frame m m' K).
  intros a Ha HC. exact (magree_of_munch psegsUS W m m' MU WM a Ha (HW a HC)).
Qed.



Lemma exit_kit_cells_imgSU : forall a, exit_kit_cellsSU a ->
  AddrUS.seg2_lo <= a < AddrUS.img_hi /\ ~ (RDriver_iface.PLIB_W_LO <= a < RDriver_iface.PLIB_W_HI) /\ ~ ralloc_static a
  /\ ~ (RSTDOUT <= a < RSTDOUT + 232) /\ ~ (RSTDOUT_BUF <= a < RSTDOUT_BUF + 1024).
Proof.
  intros a [Ha|[Ha|Ha]]; unfold RDriver_ctx.rstat_addr, RDriver_ctx.stderr_addr, locale_tlsSU, RATP in Ha;
    unfold RDriver_iface.PLIB_W_LO, RDriver_iface.PLIB_W_HI, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
Qed.
