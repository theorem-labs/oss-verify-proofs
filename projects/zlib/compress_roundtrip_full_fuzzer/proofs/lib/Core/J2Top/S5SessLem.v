(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * J2Top.S5SessLem — G1's connecting lemmas between        's S5 session (Mg3.MgS5Sess) and M4 r3
      (            ,           ;                         item 3)

    - [s5_call_SV]: an S5 call keeps the call's input array and [next_in + avail_in] (RefDeflSafeI4's [core_result]
      at RefDeflSafeI6's block-function specs: the [SV] half that [deflate_m_DD] drops);
    - [call_entry_of]: gzio's [call_strm] is M4a's [call_entry];
    - [unread_eq]: after a call,        's unread input [skipn used inb] is RT's [zs_in] ([strm_rel] + SV);
    - [s5_out_eq]: [s5_out] is strm_rel's [cs_output];
    - [em_core_bl_call]: the emitter invariant survives the boundary's new stream record.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.RefDeflSafeI1
  ubsan_halts.Z.RefDeflSafeI2 ubsan_halts.Z.RefDeflSafeI3 ubsan_halts.Z.RefDeflSafeI4 ubsan_halts.Z.RefDeflSafeI6
  ubsan_halts.Z.RefDeflSafeL0 ubsan_halts.Z.RefDeflSafeL2 ubsan_halts.Z.RefDeflSafeL3 ubsan_halts.Z.RefDeflSafeL4
  ubsan_halts.Z.RefDeflSafeL5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzW.DInstance.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Mg3.MgS5Sess.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.IRelCall Core.Bridge.IRelCallL0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MEntry
  Core.Bridge.DMatch.MEntryGz.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. The S5 call keeps its input *)

Lemma s5_call_SV : forall x inb ao flush, DD x -> dcall_wf (dcall (ds_strm x) inb ao) -> 0 <= flush < 16 ->
  SV (call_strm (ds_strm x) inb ao) (fst (s5_call x inb ao flush)).
Proof.
  intros x inb ao flush HDD Hzc Hfl.
  unfold s5_call, call_strm.
  set (zc := dcall (ds_strm x) inb ao) in *.
  set (c0 := cstrm_of_call zc).
  set (s0 := set_strm x c0).
  pose proof (C0OK'_of_call zc Hzc) as HC0. fold c0 in HC0.
  assert (H0 : DC c0 s0) by (split; [apply DD_set_strm; exact HDD | subst s0 c0; apply SV_entry; exact Hzc]).
  pose proof H0 as [[D0 X0] V0].
  assert (HS0 : ST c0 s0 s0) by (split; [exact H0 | reflexivity]).
  pose proof (core_result _ _ _ _ stored_bf_spec (huff_bf_spec FB_CALL_ok) (rle_bf_spec FB_CALL_ok)
                (fast_bf_spec FB_CALL_ok) (slow_bf_spec FB_CALL_ok) c0 s0 HC0 eq_refl D0 flush HS0 Hfl)
    as [[_ HV] _].
  exact HV.
Qed.

(** ** 2. gzio's call record is M4a's call entry *)

Lemma call_entry_of : forall c inb ao, Forall (fun b => 0 <= b < 256) inb ->
  call_entry c (call_strm c inb ao) inb ao.
Proof.
  intros c inb ao Hb.
  unfold call_entry, call_strm, dcall.
  rewrite (MEntryGz.map_mod_bytes inb Hb).
  cbn [ubsan_halts.Z.DeflateState.cstrm_of_call ubsan_halts.Z.DeflateState.cs_input
    ubsan_halts.Z.DeflateState.cs_next_in ubsan_halts.Z.DeflateState.cs_avail_in ubsan_halts.Z.DeflateState.cs_out_rev
    ubsan_halts.Z.DeflateState.cs_avail_out ubsan_halts.Z.DeflateState.cs_total_in
       ubsan_halts.Z.DeflateState.cs_total_out ubsan_halts.Z.DeflateState.cs_adler
         ubsan_halts.Z.DeflateState.cs_data_type zc_input zc_avail_out zc_strm ubsan_halts.Z.DeflateState.zstrm_of_cs
       ZIface.zs_total_in ZIface.zs_total_out ZIface.zs_adler ZIface.zs_data_type].
  split; [rewrite arr_len_of_list; apply MEntry.m_slice_of_list|].
  split.
  { intros i Hi. rewrite arr_len_of_list in Hi. rewrite MEntry.m_arr_get_of_list by exact Hi.
    apply (Forall_nth (fun b => 0 <= b < 256) inb); [exact Hb | unfold zlength in Hi; lia]. }
  split; [reflexivity|].
  split; [unfold zlength, Chunk.zlen; reflexivity|].
  split; [reflexivity|].
  repeat split; reflexivity.
Qed.

(** ** 3. The unread input agrees *)

Lemma arr_slice_nat_app : forall {A} (x : parr A) k m ofs,
  arr_slice_nat x ofs (k + m) = arr_slice_nat x ofs k ++ arr_slice_nat x (ofs + Z.of_nat k) m.
Proof.
  intros A x k. induction k as [|k IH]; intros m ofs.
  - cbn [Nat.add arr_slice_nat app]. rewrite Z.add_0_r. reflexivity.
  - cbn [Nat.add arr_slice_nat app]. rewrite IH.
    replace (ofs + 1 + Z.of_nat k) with (ofs + Z.of_nat (S k)) by lia. reflexivity.
Qed.

Lemma skipn_app_exact : forall {A} (l1 l2 : list A) n, length l1 = n -> skipn n (l1 ++ l2) = l2.
Proof.
  intros A l1. induction l1 as [|a l1 IH]; intros l2 n E; cbn in E; subst n; [reflexivity|].
  cbn [app skipn]. apply IH. reflexivity.
Qed.

Lemma unread_eq : forall (inb : list Z) (s : ubsan_halts.Z.DeflateState.deflate_state) (t : RtDeflate14.DSt) po pi,
  strm_rel s t po pi ->
  ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s) = arr_of_list inb ->
  ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s) + ubsan_halts.Z.DeflateState.cs_avail_in
    (ubsan_halts.Z.DeflateState.ds_strm s) = zlength inb ->
  skipn (Z.to_nat (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s))) inb =
    RtDeflate14.zs_in (RtDeflate14.d_strm t).
Proof.
  intros inb s t po pi Hs Hi Hl.
  destruct Hs as (Hn & Ha & _ & _ & Hsl & _).
  rewrite <- Hsl, Hi.
  set (n := ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s)) in *.
  set (a := ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)) in *.
  assert (E : inb = arr_slice (arr_of_list inb) 0 (zlength inb)) by (symmetry; apply MEntry.m_slice_of_list).
  rewrite <- Hl in E. unfold arr_slice in E.
  rewrite Z2Nat.inj_add in E by lia.
  rewrite arr_slice_nat_app in E. rewrite Z2Nat.id in E by lia. cbn [Z.add] in E.
  replace (0 + n) with n in E by lia.
  rewrite E at 1.
  apply skipn_app_exact. apply arr_slice_nat_length.
Qed.

(** ** 4. The call's output *)

Lemma s5_out_eq : forall x, s5_out x = ubsan_halts.Z.DeflateState.cs_output (ubsan_halts.Z.DeflateState.ds_strm x).
Proof. intros x. unfold s5_out, ubsan_halts.Z.DeflateState.cs_output. apply rev_alt. Qed.

(** ** 5. The emitter invariant across the boundary *)

Lemma em_core_call : forall s c, em_core s ->
  ubsan_halts.Z.DeflateState.cs_total_out c = ubsan_halts.Z.DeflateState.cs_total_out
    (ubsan_halts.Z.DeflateState.ds_strm s) -> ubsan_halts.Z.DeflateState.cs_data_type c =
    ubsan_halts.Z.DeflateState.cs_data_type (ubsan_halts.Z.DeflateState.ds_strm s) ->
  0 <= ubsan_halts.Z.DeflateState.cs_avail_out c < 2 ^ 31 ->
  ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.cs_avail_out c + 2 ^ 17 < 2 ^ 64 ->
  em_core (ubsan_halts.Z.DeflateState.set_strm s c).
Proof.
  intros s c H Et Ed Ha Hr.
  pose proof (ec_pbl _ H) as Pb. pose proof (ec_lbs _ H) as Lb. pose proof (ec_tout _ H) as To.
  destruct H. constructor.
  all: first [ assumption | (cbn [ubsan_halts.Z.DeflateState.set_strm ubsan_halts.Z.DeflateState.ds_strm
    ubsan_halts.Z.DeflateState.ds_pending_buf ubsan_halts.Z.DeflateState.ds_lit_bufsize] in *; lia) ].
Qed.

Lemma em_inv_call : forall s c, em_inv s ->
  ubsan_halts.Z.DeflateState.cs_total_out c = ubsan_halts.Z.DeflateState.cs_total_out
    (ubsan_halts.Z.DeflateState.ds_strm s) -> ubsan_halts.Z.DeflateState.cs_data_type c =
    ubsan_halts.Z.DeflateState.cs_data_type (ubsan_halts.Z.DeflateState.ds_strm s) ->
  0 <= ubsan_halts.Z.DeflateState.cs_avail_out c < 2 ^ 31 ->
  ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.cs_avail_out c + 2 ^ 17 < 2 ^ 64 ->
  em_inv (ubsan_halts.Z.DeflateState.set_strm s c).
Proof.
  intros s c [H Hn] Et Ed Ha Hr. split; [exact (em_core_call s c H Et Ed Ha Hr) | exact Hn].
Qed.

Lemma em_core_b_call : forall s c, em_core_b s ->
  ubsan_halts.Z.DeflateState.cs_total_out c = ubsan_halts.Z.DeflateState.cs_total_out
    (ubsan_halts.Z.DeflateState.ds_strm s) -> ubsan_halts.Z.DeflateState.cs_data_type c =
    ubsan_halts.Z.DeflateState.cs_data_type (ubsan_halts.Z.DeflateState.ds_strm s) ->
  0 <= ubsan_halts.Z.DeflateState.cs_avail_out c < 2 ^ 31 ->
  ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.cs_avail_out c + 2 ^ 17 < 2 ^ 64 ->
  em_core_b (ubsan_halts.Z.DeflateState.set_strm s c).
Proof.
  intros s c [Hc Hq] Et Ed Ha Hr. constructor; [|exact Hq].
  exact (em_inv_call (ubsan_halts.Z.DeflateState.set_pending (ubsan_halts.Z.DeflateState.set_pending_out s 0) 0) c Hc Et
    Ed Ha Hr).
Qed.

Lemma em_core_bl_call : forall s c, em_core_bl s ->
  ubsan_halts.Z.DeflateState.cs_total_out c = ubsan_halts.Z.DeflateState.cs_total_out
    (ubsan_halts.Z.DeflateState.ds_strm s) -> ubsan_halts.Z.DeflateState.cs_data_type c =
    ubsan_halts.Z.DeflateState.cs_data_type (ubsan_halts.Z.DeflateState.ds_strm s) ->
  0 <= ubsan_halts.Z.DeflateState.cs_avail_out c < 2 ^ 31 ->
  ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.cs_avail_out c + 2 ^ 17 < 2 ^ 64 ->
  em_core_bl (ubsan_halts.Z.DeflateState.set_strm s c).
Proof.
  intros s c [Hb | Hb] Et Ed Ha Hr.
  - left. exact (em_core_b_call s c Hb Et Ed Ha Hr).
  - right. destruct Hb as [L C Sy Bv]. constructor; [exact L | | exact Sy | exact Bv].
    exact (em_core_b_call (ubsan_halts.Z.DeflateState.set_level s 1) c C Et Ed Ha Hr).
Qed.
