(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* UB twin of                       (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(* BridgeW twin of                       (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.IFixed — pair I7, the fixed tables ([inffixed.h]), by computation.

    S5 stores [lenfix]/[distfix] packed ([InflateState.lenfix_a]/[distfix_a]); RT as
    [Code] triples ([Inflate.lenfix]/[distfix]).  At every nonnegative index S5's entry is
    RT's [code_enc] (past the 512/32 entries both read 0), and both tables have the
    [tview] shape for their roots 9 and 5 (no sub-tables).

    Method: a boolean checker [fixchk] of every [tview] conjunct at one index, run over the
    whole root range by [zall] under [vm_compute], with the soundness lemma [tview_of_chk].
    The 512-entry lists are never unfolded outside the VM. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* Checkers and their soundness                                              *)
(* ------------------------------------------------------------------------- *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition code_rngb (e : Base.Code) : bool :=
  (0 <=? Base.c_op e) && (Base.c_op e <? 256) && (0 <=? Base.c_bits e) && (Base.c_bits e <? 256)
  && (0 <=? Base.c_val e) && (Base.c_val e <? 65536).

Lemma code_rngb_sound : forall e, code_rngb e = true -> code_rng e.
Proof.
  intros e H. unfold code_rngb in H.
  rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt in H.
  unfold code_rng. lia.
Qed.

(** [tent] as a boolean, on the packed entry. *)
Definition tentb (k : tkind) (e : Z) : bool :=
  let op := ubsan_halts.ZlibSpec.zmodel.InflateState.code_op e in let val :=
    ubsan_halts.ZlibSpec.zmodel.InflateState.code_val e in
  match k with
  | KCodes => true
  | KLens => ((Z.land op 16 =? 0) || ((Z.land op 15 <=? 5) && (val + 2 ^ Z.land op 15 <=? 259)))
             && ((op =? 0) || negb (Z.land op 16 =? 0) || negb (Z.land op 64 =? 0)
                 || (Z.land op 240 =? 0))
  | KDists => negb (op =? 0)
              && ((Z.land op 16 =? 0)
                  || ((Z.land op 15 <=? 13) && (1 <=? val) && (val + 2 ^ Z.land op 15 <=? 32769)))
              && (negb (Z.land op 16 =? 0) || negb (Z.land op 64 =? 0) || (Z.land op 240 =? 0))
  end.

Lemma tentb_sound : forall k e, tentb k e = true -> tent k e.
Proof.
  intros k e H. unfold tentb in H. unfold tent. cbv zeta in *.
  destruct k; [exact I| |];
    repeat first [ rewrite andb_true_iff in H | rewrite orb_true_iff in H
                 | rewrite negb_true_iff in H | rewrite Z.eqb_eq in H | rewrite Z.eqb_neq in H
                 | rewrite Z.leb_le in H ];
    tauto.
Qed.

(** Every [tview] conjunct at index [x], with "no sub-table" in place of the link clause. *)
Definition fixchk (f : Z -> Z) (g : Base.ztbl) (root : Z) (k : tkind) (x : Z) : bool :=
  (f x =? Base.code_enc (g x)) && code_rngb (g x) && (ubsan_halts.ZlibSpec.zmodel.InflateState.code_bits (f x) <=? root)
  && tentb k (f x) && negb (tsub k (ubsan_halts.ZlibSpec.zmodel.InflateState.code_op (f x))).

Lemma tview_of_chk : forall f g root k,
  1 <= root <= 15 -> zall 0 (2 ^ root) (fixchk f g root k) = true -> tview f g root k.
Proof.
  intros f g root k Hr H. split; [exact Hr|]. intros x Hx.
  pose proof (zall_sound _ _ _ H x Hx) as Hc. unfold fixchk in Hc.
  apply andb_prop in Hc as [Hc Hs]. apply andb_prop in Hc as [Hc Ht].
  apply andb_prop in Hc as [Hc Hb]. apply andb_prop in Hc as [He Hg].
  apply Z.eqb_eq in He. apply Z.leb_le in Hb. apply negb_true_iff in Hs.
  split; [exact He|]. split; [exact (code_rngb_sound _ Hg)|]. split; [exact Hb|].
  split; [exact (tentb_sound _ _ Ht)|].
  intros Hsub. rewrite Hsub in Hs. discriminate.
Qed.

(* ------------------------------------------------------------------------- *)
(* The two tables, by computation                                            *)
(* ------------------------------------------------------------------------- *)

Lemma lenfix_chk :
  zall 0 (2 ^ 9) (fixchk (fun i => arr_get ubsan_halts.ZlibSpec.zmodel.InflateState.lenfix_a i)
    UB.Spec.PngModel.Inflate.lenfix 9 KLens) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma distfix_chk :
  zall 0 (2 ^ 5) (fixchk (fun i => arr_get ubsan_halts.ZlibSpec.zmodel.InflateState.distfix_a i)
    UB.Spec.PngModel.Inflate.distfix 5 KDists) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma tview_lenfix : forall s st,
  tview (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at s ubsan_halts.ZlibSpec.zmodel.InflateState.CLenfix)
    (UB.Spec.PngModel.Inflate.tbl_of st UB.Spec.PngModel.Inflate.TRlenfix) 9 KLens.
Proof. intros s st. apply tview_of_chk; [lia|]. exact lenfix_chk. Qed.

Lemma tview_distfix : forall s st,
  tview (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at s ubsan_halts.ZlibSpec.zmodel.InflateState.CDistfix)
    (UB.Spec.PngModel.Inflate.tbl_of st UB.Spec.PngModel.Inflate.TRdistfix) 5 KDists.
Proof. intros s st. apply tview_of_chk; [lia|]. exact distfix_chk. Qed.

(** Past the lists' ends both tables read 0 (the brief's "both read 0" check, at every
    index of the next power-of-two block). *)
Lemma lenfix_past_end : forall x, 512 <= x ->
  arr_get ubsan_halts.ZlibSpec.zmodel.InflateState.lenfix_a x = 0 /\ Base.code_enc (UB.Spec.PngModel.Inflate.lenfix x) =
    0.
Proof.
  intros x Hx. split.
  - assert (E : zlength ubsan_halts.ZlibSpec.zmodel.InflateState.lenfix_l = 512) by (vm_compute; reflexivity).
    rewrite arr_get_oob; [vm_compute; reflexivity|]. unfold ubsan_halts.ZlibSpec.zmodel.InflateState.lenfix_a.
    rewrite arr_len_of_list, E. lia.
  - assert (E : length UB.Spec.PngModel.Inflate.lenfix_list = 512%nat) by (vm_compute; reflexivity).
    unfold UB.Spec.PngModel.Inflate.lenfix, UB.Spec.PngModel.Inflate.tbl_of_list. rewrite nth_overflow; [reflexivity|].
      rewrite E. lia.
Qed.

Lemma distfix_past_end : forall x, 32 <= x ->
  arr_get ubsan_halts.ZlibSpec.zmodel.InflateState.distfix_a x = 0 /\ Base.code_enc (UB.Spec.PngModel.Inflate.distfix x)
    = 0.
Proof.
  intros x Hx. split.
  - assert (E : zlength ubsan_halts.ZlibSpec.zmodel.InflateState.distfix_l = 32) by (vm_compute; reflexivity).
    rewrite arr_get_oob; [vm_compute; reflexivity|]. unfold ubsan_halts.ZlibSpec.zmodel.InflateState.distfix_a.
    rewrite arr_len_of_list, E. lia.
  - assert (E : length UB.Spec.PngModel.Inflate.distfix_list = 32%nat) by (vm_compute; reflexivity).
    unfold UB.Spec.PngModel.Inflate.distfix, UB.Spec.PngModel.Inflate.tbl_of_list. rewrite nth_overflow; [reflexivity|].
      rewrite E. lia.
Qed.

End RtBudS.
