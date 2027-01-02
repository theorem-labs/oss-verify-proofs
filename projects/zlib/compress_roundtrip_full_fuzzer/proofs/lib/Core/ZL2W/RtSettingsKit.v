(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtSettingsKit — what the proofs about rt_settings_decode in the four programs share

      The files U_, UU_, UA_ and UB_rt_settings_decode_pf.v walk the code of one C function, as the four builds have
      it.  The lemmas and tactics here name no address and no program:

      - [enum], [enumxy]: an equation between integers or words over one or two variables with known bounds, checked
        by computation on all their values; [fb] puts a shorter name in the place of a register's expression by it;
      - [sd_remuw_z]: the 32-bit remainder of the machine, as [mod];
      - [sd_iw_eq]: the case distinction with which the compiled code finds inflate's window;
      - [sd_ro_nth]: one byte of a list of bytes in read-only memory. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma imp_t : forall c d : bool, (negb c || d) = true -> c = true -> d = true.
Proof. intros [] []; cbn; congruence. Qed.
Lemma imp_f : forall c d : bool, (c || d) = true -> c = false -> d = true.
Proof. intros [] []; cbn; congruence. Qed.

Lemma wz_eq_of : forall a b, (a mod 2 ^ 64 =? b mod 2 ^ 64) = true -> wz a = wz b.
Proof.
  intros a b H. apply Z.eqb_eq in H. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2 ^ 64). exact H.
Qed.

Lemma zeq_of : forall a b, (a =? b) = true -> a = b.
Proof. intros a b H. apply Z.eqb_eq. exact H. Qed.

Ltac boolify :=
  lazymatch goal with
  | |- (?c = true) -> _ => let K := fresh "KB" in intro K; boolify; revert K; apply imp_t
  | |- (?c = false) -> _ => let K := fresh "KB" in intro K; boolify; revert K; apply imp_f
  | |- wz _ = wz _ => apply wz_eq_of
  | |- _ = true => idtac
  | |- @eq Z _ _ => apply zeq_of
  end.

Lemma sd_remuw_z : forall b k, 0 <= b < 2 ^ 31 -> 1 <= k < 2 ^ 31 -> v_remuw (wz b) (wz k) = wz (b mod k).
Proof.
  intros b k Hb Hk. unfold v_remuw. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (Z.of_N 64) with 64. change (Z.of_N 32) with 32.
  rewrite (Z.mod_small b (2 ^ 64)) by lia. rewrite (Z.mod_small k (2 ^ 64)) by lia.
  rewrite (Z.mod_small b (2 ^ 32)) by lia. rewrite (Z.mod_small k (2 ^ 32)) by lia.
  destruct (Z.eqb_spec k 0) as [E|E]; [lia|].
  f_equal. pose proof (Z.mod_pos_bound b k ltac:(lia)) as HM.
  unfold bv_swrap, bv_half_modulus, bv_wrap, bv_modulus. change (Z.of_N 32) with 32.
  change (2 ^ 32 `div` 2) with (2 ^ 31). rewrite Z.mod_small by lia. lia.
Qed.

Definition zr (lo hi : Z) : list Z := map (fun i => lo + Z.of_nat i) (seq 0 (Z.to_nat (hi - lo))).
Lemma zr_in : forall lo hi x, lo <= x < hi -> In x (zr lo hi).
Proof. intros lo hi x H. unfold zr. apply in_map_iff. exists (Z.to_nat (x - lo)). split; [lia|]. apply in_seq. lia. Qed.
Lemma enum1 : forall lo hi (P : Z -> bool), forallb P (zr lo hi) = true -> forall x, lo <= x < hi -> P x = true.
Proof. intros lo hi P H x Hx. rewrite forallb_forall in H. exact (H x (zr_in lo hi x Hx)). Qed.
Lemma enum2 : forall lo hi lo2 hi2 (P : Z -> Z -> bool), forallb (fun x => forallb (P x) (zr lo2 hi2)) (zr lo hi) =
    true ->
  forall x, lo <= x < hi -> forall y, lo2 <= y < hi2 -> P x y = true.
Proof.
  intros lo hi lo2 hi2 P H x Hx y Hy. rewrite forallb_forall in H. specialize (H x (zr_in lo hi x Hx)).
  rewrite forallb_forall in H. exact (H y (zr_in lo2 hi2 y Hy)).
Qed.
(** a goal between integers or words over one or two variables with known bounds, checked on all their values *)
Ltac enum x Hx := boolify; clear - Hx; revert x Hx; refine (enum1 _ _ _ _); vm_compute; reflexivity.
Ltac enumxy x Hx y Hy := boolify; clear - Hx Hy; revert y Hy; revert x Hx; refine (enum2 _ _ _ _ _ _); vm_compute;
    reflexivity.

(** name a register's expression over the byte value x as t *)
Ltac fb x Hx t :=
  match goal with |- context [Z_to_bv 64 ?e] =>
    lazymatch e with t => fail | _ => lazymatch e with context [x] =>
      let E := fresh "E" in assert (E : e = t) by (enum x Hx); rewrite E; clear E end end end.

(** inflate's window without the raw format, over the window w that deflate uses and the remainder k *)
Lemma sd_iw_eq : forall fmt W w b5 k, fmt = 0 \/ fmt = 2 -> w = (if (fmt =? 0) && (W <? 9) then 9 else W) ->
  k = b5 mod (2 * (17 - w)) ->
  iwbits_of fmt W b5 = (if 16 - w <? k then 32 else if fmt =? 2 then 16 else 0)
    + (if (if 16 - w <? k then k - (17 - w) else k) =? 0 then 0 else w + ((if 16 - w <? k then k - (17 - w) else k) -
        1)).
Proof.
  intros fmt W w b5 k Hf Ew Ek. unfold iwbits_of. rewrite <- Ew.
  replace (16 - w + 1) with (17 - w) by lia. rewrite <- Ek.
  replace (fmt =? 1) with false by (destruct Hf; subst fmt; reflexivity).
  destruct (16 - w <? k); reflexivity.
Qed.

(** one byte of a list of bytes in read-only memory *)
Lemma sd_ro_nth {segs} : forall m p (bs : list byte) k, ro_cells segs m p (map C1 bs) -> (k < length bs)%nat ->
  ro_cells segs m (p + Z.of_nat k) [C1 (nth k bs (Z_to_bv 8 0))].
Proof.
  intros m p bs k [_ H] Hk.
  assert (E : forall l : list byte, cells_bytes (map C1 l) = l)
    by (induction l as [|x l IH]; [reflexivity|cbn; f_equal; exact IH]).
  rewrite E in H. split; [cbn; tauto|]. cbn [cells_bytes cbytes app].
  destruct (nth_split bs (Z_to_bv 8 0) Hk) as (l1 & l2 & Eb & El). rewrite Eb in H.
  apply bytes_at_app in H. destruct H as [_ H]. rewrite El in H.
  change (nth k bs (Z_to_bv 8 0) :: l2) with ([nth k bs (Z_to_bv 8 0)] ++ l2) in H.
  apply bytes_at_app in H. exact (proj1 H).
Qed.
