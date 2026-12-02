(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z2StallT — IH3, the precise stall: the table facts the decoding arms need (pc-inflate,           ,
    DRAFT r0). From spec sinv's tables_ok: a first-level LENS / DISTS entry that links to a second level has
    code_bits = root, and root is 1 .. 15. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import Z2Stall.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2StallA.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma tab_ok_root : forall ty rd root ext i, tab_ok ty rd root ext = true -> 0 <= i < 2 ^ root ->
  root_ok ty rd root ext (rd i) = true /\ 1 <= root <= 15.
Proof.
  intros ty rd root ext i H Hi. unfold tab_ok in H.
  repeat match goal with H : (_ && _) = true |- _ => apply andb_prop in H; destruct H end.
  repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H end.
  match goal with H : forallb _ _ = true |- _ => rewrite forallb_forall in H; rename H into HF end.
  split; [| lia]. apply HF. apply zupto_spec. rewrite Z.shiftl_1_l. exact Hi.
Qed.

Lemma root_link_bits : forall ty rd root ext e, root_ok ty rd root ext e = true -> is_linkop (code_op e) = true ->
  code_bits e = root.
Proof.
  intros ty rd root ext e H L. unfold root_ok in H. rewrite L in H.
  repeat match goal with H : (_ && _) = true |- _ => apply andb_prop in H; destruct H end.
  match goal with H : (code_bits e =? root) = true |- _ => apply Z.eqb_eq in H; exact H end.
Qed.

(** An op byte with no bit of 240 set is at most 15 (checked over all 256 bytes). *)
Lemma op_low : forall op, 0 <= op < 256 -> Z.land op 240 = 0 -> op <= 15.
Proof.
  intros op Hr H.
  assert (C : forallb (fun o => implb (Z.land o 240 =? 0) (o <=? 15)) (zupto 256) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in C. specialize (C op (proj2 (zupto_spec 256 op) Hr)).
  rewrite H in C. cbn in C. apply Z.leb_le in C. exact C.
Qed.

Lemma code_op_range : forall e, 0 <= code_op e < 256.
Proof.
  intros e. unfold code_op. replace 255 with (Z.ones 8) by reflexivity. rewrite Z.land_ones by lia.
  apply Z.mod_pos_bound. lia.
Qed.

Lemma lk_len_link : forall e, lk_len (code_op e) = true -> is_linkop (code_op e) = true.
Proof.
  intros e H. unfold lk_len in H. apply andb_prop in H as [H1 H2]. apply negb_true_iff, Z.eqb_neq in H1.
  apply Z.eqb_eq in H2. pose proof (code_op_range e) as R. pose proof (op_low _ R H2) as L.
  unfold is_linkop. apply andb_true_intro. split; apply Z.leb_le; lia.
Qed.

(** The state length table: a linking first-level entry has code_bits = lenbits, and lenbits is 1 .. 15. *)
Lemma link_root_len : forall s h, tables_ok s = true ->
  let e1 := code_at s (is_lencode s) (BITSv h (is_lenbits s)) in
  lk_len (code_op e1) = true -> code_bits e1 = is_lenbits s /\ 1 <= is_lenbits s <= 15.
Proof.
  intros s h T e1 L. pose proof (lk_len_link e1 L) as LK. subst e1.
  unfold tables_ok, tables_okf in T.
  destruct (is_lencode s) as [o1| |] eqn:Elc; destruct (is_distcode s) as [o2| |] eqn:Edc; try discriminate T.
  - repeat match goal with H : (_ && _) = true |- _ => apply andb_prop in H; destruct H end.
    match goal with H : tab_ok LENS _ _ _ = true |- _ => rename H into TL end.
    assert (R : 1 <= is_lenbits s <= 15) by (unfold tab_ok in TL;
      repeat match goal with H : (_ && _) = true |- _ => apply andb_prop in H; destruct H end;
      repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H end; lia).
    assert (Hi : 0 <= BITSv h (is_lenbits s) < 2 ^ is_lenbits s)
      by (rewrite BITSv_mod by lia; apply Z.mod_pos_bound; apply Z.pow_pos_nonneg; lia).
    destruct (tab_ok_root _ _ _ _ _ TL Hi) as [RO _].
    rewrite <- code_at_cat in RO. split; [| exact R]. exact (root_link_bits _ _ _ _ _ RO LK).
  - apply andb_prop in T as [T1 _]. apply Z.eqb_eq in T1. rewrite T1 in *.
    assert (Hi : 0 <= BITSv h 9 < 2 ^ 9) by (rewrite BITSv_mod by lia; apply Z.mod_pos_bound; lia).
    destruct (tab_ok_root _ _ _ _ _ lenfix_ok Hi) as [RO _].
    split; [| lia]. cbn [code_at] in *. exact (root_link_bits _ _ _ _ _ RO LK).
Qed.

(** A DISTS first-level entry with op 0 is not valid (term_ok asks op 16 .. 29 or an invalid-code marker). *)
Lemma root_dist_op0 : forall rd root ext e, root_ok DISTS rd root ext e = true -> code_op e = 0 -> False.
Proof.
  intros rd root ext e H E. unfold root_ok, term_ok in H. rewrite E in H. cbn in H.
  repeat match goal with H : (_ && _) = true |- _ => apply andb_prop in H; destruct H end.
  match goal with H : negb (Z.land 0 64 =? 0) = true |- _ => vm_compute in H; discriminate H end.
Qed.

Lemma lk_dist_link : forall rd root ext e, root_ok DISTS rd root ext e = true -> lk_dist (code_op e) = true ->
  is_linkop (code_op e) = true.
Proof.
  intros rd root ext e RO H. unfold lk_dist in H. apply Z.eqb_eq in H.
  pose proof (code_op_range e) as R. pose proof (op_low _ R H) as L.
  destruct (Z.eq_dec (code_op e) 0) as [Z0|Z0]; [exfalso; exact (root_dist_op0 _ _ _ _ RO Z0)|].
  unfold is_linkop. apply andb_true_intro. split; apply Z.leb_le; lia.
Qed.

(** The state distance table: a linking first-level entry has code_bits = distbits, and distbits is 1 .. 15. *)
Lemma link_root_dist : forall s h, tables_ok s = true ->
  let e1 := code_at s (is_distcode s) (BITSv h (is_distbits s)) in
  lk_dist (code_op e1) = true -> code_bits e1 = is_distbits s /\ 1 <= is_distbits s <= 15.
Proof.
  intros s h T e1 L. subst e1.
  unfold tables_ok, tables_okf in T.
  destruct (is_lencode s) as [o1| |] eqn:Elc; destruct (is_distcode s) as [o2| |] eqn:Edc; try discriminate T.
  - repeat match goal with H : (_ && _) = true |- _ => apply andb_prop in H; destruct H end.
    match goal with H : tab_ok DISTS _ _ _ = true |- _ => rename H into TD end.
    assert (R : 1 <= is_distbits s <= 15) by (unfold tab_ok in TD;
      repeat match goal with H : (_ && _) = true |- _ => apply andb_prop in H; destruct H end;
      repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H end; lia).
    assert (Hi : 0 <= BITSv h (is_distbits s) < 2 ^ is_distbits s)
      by (rewrite BITSv_mod by lia; apply Z.mod_pos_bound; apply Z.pow_pos_nonneg; lia).
    destruct (tab_ok_root _ _ _ _ _ TD Hi) as [RO _].
    rewrite <- code_at_cat in RO. split; [| exact R].
    exact (root_link_bits _ _ _ _ _ RO (lk_dist_link _ _ _ _ RO L)).
  - apply andb_prop in T as [_ T2]. apply Z.eqb_eq in T2. rewrite T2 in *.
    assert (Hi : 0 <= BITSv h 5 < 2 ^ 5) by (rewrite BITSv_mod by lia; apply Z.mod_pos_bound; lia).
    destruct (tab_ok_root _ _ _ _ _ distfix_ok Hi) as [RO _].
    split; [| lia]. cbn [code_at] in *. exact (root_link_bits _ _ _ _ _ RO (lk_dist_link _ _ _ _ RO L)).
Qed.

End RtBudS.
