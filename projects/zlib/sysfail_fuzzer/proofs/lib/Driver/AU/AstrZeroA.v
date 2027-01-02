(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require AstrOk.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Definition ASTRZA (m : mem) : Prop :=
  rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_astr [CB 40001 (repeat (Z_to_bv 8 0) 40001)].

 
Lemma astrzA_ok : forall m : mem, ASTRZA m ->
  exists sa, rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_astr [CB 40001 sa]
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.AstrOk.astr_ok sa.
Proof.
  intros m H. exists (repeat (Z_to_bv 8 0) 40001). split; [exact H|].
  split; [rewrite repeat_length; reflexivity|].
  left. exists (Z_to_bv 8 0), (repeat (Z_to_bv 8 0) 40000). split; [reflexivity|].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.AstrOk.ASTR_FILL. vm_compute. discriminate.
Qed.

 
Lemma ASTRZA_init : forall m : mem,
  (forall a : Z, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_astr <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_astr + 40001 -> m (wa a) = None) ->
  ASTRZA m.
Proof.
  intros m NONE. unfold ASTRZA.
   
  pose (zs := fix zs (k : nat) (z : Z) {struct k} : list Z := match k with O => [] | S k' => z :: zs k' (z + 1) end).
  assert (ZSin : forall k z0 z, z0 <= z < z0 + Z.of_nat k -> In z (zs k z0)).
  { induction k as [|k IH]; intros z0 z Hz; [cbn [Z.of_nat] in Hz; lia|].
    change (zs (S k) z0) with (z0 :: zs k (z0 + 1)).
    destruct (Z.eq_dec z z0) as [->|NE]; [left; reflexivity| right; apply IH; lia]. }
   
  pose (fz := fun z : Z =>
    match seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS (wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_astr + z)) with Some b => Z.eqb (bv_unsigned b) 0 | None => false end
    && match wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS (fun _ => None) (wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_astr + z)) with Some _ => true | None => false end).
   
  assert (C0 : forallb fz (zs 10001%nat 0) = true)
    by (unfold fz, zs; abstract (vm_cast_no_check (@eq_refl bool true))).
  assert (C1 : forallb fz (zs 10001%nat 10001) = true)
    by (unfold fz, zs; abstract (vm_cast_no_check (@eq_refl bool true))).
  assert (C2 : forallb fz (zs 10001%nat 20002) = true)
    by (unfold fz, zs; abstract (vm_cast_no_check (@eq_refl bool true))).
  assert (C3 : forallb fz (zs 9998%nat 30003) = true)
    by (unfold fz, zs; abstract (vm_cast_no_check (@eq_refl bool true))).
  assert (E1 : Z.of_nat 10001 = 10001) by (vm_compute; reflexivity).
  assert (E2 : Z.of_nat 9998 = 9998) by (vm_compute; reflexivity).
  rewrite forallb_forall in C0, C1, C2, C3.
  assert (FZ : forall z, 0 <= z < 40001 -> fz z = true).
  { intros z Hz.
    destruct (Z_lt_le_dec z 10001) as [L1|G1]; [apply C0; apply ZSin; lia|].
    destruct (Z_lt_le_dec z 20002) as [L2|G2]; [apply C1; apply ZSin; lia|].
    destruct (Z_lt_le_dec z 30003) as [L3|G3]; [apply C2; apply ZSin; lia|].
    apply C3; apply ZSin; lia. }
  clear C0 C1 C2 C3.
  assert (AB0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_astr) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (AB1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_astr + 40001 <= 2^64) by (apply Z.leb_le; vm_compute; reflexivity).
   
  assert (EN : Z.of_nat 40001 = 40001) by (vm_compute; reflexivity).
  set (n := 40001%nat) in *. clearbody n.
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [apply repeat_length | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r.
    split; [exact AB0|]. split; [rewrite repeat_length; lia|].
    intros i Hi. rewrite repeat_length in Hi.
    pose proof (FZ (Z.of_nat i) ltac:(lia)) as Z0. unfold fz in Z0. apply andb_prop in Z0 as [Z0 _].
    unfold mrd. rewrite NONE by lia.
    destruct (seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS (wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_astr + Z.of_nat i))) as [b|] eqn:E; [|discriminate Z0].
    apply Z.eqb_eq in Z0.
    rewrite (nth_error_nth' (repeat (Z_to_bv 8 0) n) (Z_to_bv 8 0)) by (rewrite repeat_length; exact Hi).
    rewrite nth_repeat. f_equal. apply bv_eq. rewrite Z0. reflexivity.
  - cbn [cells_size csize]. split; [exact AB0|]. split; [lia|].
    intros i Hi.
    pose proof (FZ i ltac:(lia)) as W0. unfold fz in W0. apply andb_prop in W0 as [_ W0].
    assert (EV : wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_astr + i))
                 = wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS (fun _ => None) (wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_astr + i)))
      by (unfold wview; rewrite NONE by lia; reflexivity).
    rewrite EV. destruct (wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS (fun _ => None) (wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_astr + i))); [discriminate | discriminate W0].
Qed.

 
Definition astrzA_addr (a : Z) : Prop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_astr <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_astr + 40001.

Lemma ASTRZA_agree : forall (P : Z -> Prop) (m m' : mem), magree OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS P m m' -> (forall a, astrzA_addr a -> P a) ->
  ASTRZA m -> ASTRZA m'.
Proof.
  intros P m m' AG HP H. unfold ASTRZA in *. eapply rw_cells_magree; [exact AG| exact H|].
  assert (CS : Z.of_nat (cells_size [CB 40001 (repeat (Z_to_bv 8 0) 40001)]) = 40001) by (vm_compute; reflexivity).
  intros a Ha. rewrite CS in Ha. apply HP. unfold astrzA_addr. lia.
Qed.

Lemma ASTRZA_munch : forall W (m m' : mem), munch W m m' -> wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' -> (forall a, astrzA_addr a -> outside W a) ->
  ASTRZA m -> ASTRZA m'.
Proof.
  intros W m m' MU WM HW. apply (ASTRZA_agree _ _ _ (magree_of_munch _ _ _ _ MU WM)). intros a Ha. cbn. apply HW. exact Ha.
Qed.
