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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.ZIface asan_agrees.Z.DeflateState asan_agrees.Z.Deflate asan_agrees.Z.DeflateSafe asan_agrees.Z.RefDeflSafeI1
  asan_agrees.Z.RefDeflSafeI2 asan_agrees.Z.RefDeflSafeI3 asan_agrees.Z.RefDeflSafeI4 plain_halts.Z.RefDeflSafeI6 asan_agrees.Z.RefDeflSafeL0 asan_agrees.Z.RefDeflSafeL2 asan_agrees.Z.RefDeflSafeL3 asan_agrees.Z.RefDeflSafeL4
  asan_agrees.Z.RefDeflSafeL5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.GzW Require Import DInstance.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Mg3 Require Import MgS5Sess.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel Require Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Bridge Require Import IRelArr IRelDefl IRelCall IRelCallL0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Bridge.DEmit Require Import DEmitDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Bridge.DMatch Require MEntry MEntryGz.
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
  cbn [DS.cstrm_of_call DS.cs_input DS.cs_next_in DS.cs_avail_in DS.cs_out_rev DS.cs_avail_out DS.cs_total_in
       DS.cs_total_out DS.cs_adler DS.cs_data_type zc_input zc_avail_out zc_strm DS.zstrm_of_cs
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

Lemma unread_eq : forall (inb : list Z) (s : DS.deflate_state) (t : RD.DSt) po pi,
  strm_rel s t po pi ->
  DS.cs_input (DS.ds_strm s) = arr_of_list inb ->
  DS.cs_next_in (DS.ds_strm s) + DS.cs_avail_in (DS.ds_strm s) = zlength inb ->
  skipn (Z.to_nat (DS.cs_next_in (DS.ds_strm s))) inb = RD.zs_in (RD.d_strm t).
Proof.
  intros inb s t po pi Hs Hi Hl.
  destruct Hs as (Hn & Ha & _ & _ & Hsl & _).
  rewrite <- Hsl, Hi.
  set (n := DS.cs_next_in (DS.ds_strm s)) in *.
  set (a := DS.cs_avail_in (DS.ds_strm s)) in *.
  assert (E : inb = arr_slice (arr_of_list inb) 0 (zlength inb)) by (symmetry; apply MEntry.m_slice_of_list).
  rewrite <- Hl in E. unfold arr_slice in E.
  rewrite Z2Nat.inj_add in E by lia.
  rewrite arr_slice_nat_app in E. rewrite Z2Nat.id in E by lia. cbn [Z.add] in E.
  replace (0 + n) with n in E by lia.
  rewrite E at 1.
  apply skipn_app_exact. apply arr_slice_nat_length.
Qed.

(** ** 4. The call's output *)

Lemma s5_out_eq : forall x, s5_out x = DS.cs_output (DS.ds_strm x).
Proof. intros x. unfold s5_out, DS.cs_output. apply rev_alt. Qed.

(** ** 5. The emitter invariant across the boundary *)

Lemma em_core_call : forall s c, em_core s ->
  DS.cs_total_out c = DS.cs_total_out (DS.ds_strm s) -> DS.cs_data_type c = DS.cs_data_type (DS.ds_strm s) ->
  0 <= DS.cs_avail_out c < 2 ^ 31 ->
  DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out c + 2 ^ 17 < 2 ^ 64 ->
  em_core (DS.set_strm s c).
Proof.
  intros s c H Et Ed Ha Hr.
  pose proof (ec_pbl _ H) as Pb. pose proof (ec_lbs _ H) as Lb. pose proof (ec_tout _ H) as To.
  destruct H. constructor.
  all: first [ assumption | (cbn [DS.set_strm DS.ds_strm DS.ds_pending_buf DS.ds_lit_bufsize] in *; lia) ].
Qed.

Lemma em_inv_call : forall s c, em_inv s ->
  DS.cs_total_out c = DS.cs_total_out (DS.ds_strm s) -> DS.cs_data_type c = DS.cs_data_type (DS.ds_strm s) ->
  0 <= DS.cs_avail_out c < 2 ^ 31 ->
  DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out c + 2 ^ 17 < 2 ^ 64 ->
  em_inv (DS.set_strm s c).
Proof.
  intros s c [H Hn] Et Ed Ha Hr. split; [exact (em_core_call s c H Et Ed Ha Hr) | exact Hn].
Qed.

Lemma em_core_b_call : forall s c, em_core_b s ->
  DS.cs_total_out c = DS.cs_total_out (DS.ds_strm s) -> DS.cs_data_type c = DS.cs_data_type (DS.ds_strm s) ->
  0 <= DS.cs_avail_out c < 2 ^ 31 ->
  DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out c + 2 ^ 17 < 2 ^ 64 ->
  em_core_b (DS.set_strm s c).
Proof.
  intros s c [Hc Hq] Et Ed Ha Hr. constructor; [|exact Hq].
  exact (em_inv_call (DS.set_pending (DS.set_pending_out s 0) 0) c Hc Et Ed Ha Hr).
Qed.

Lemma em_core_bl_call : forall s c, em_core_bl s ->
  DS.cs_total_out c = DS.cs_total_out (DS.ds_strm s) -> DS.cs_data_type c = DS.cs_data_type (DS.ds_strm s) ->
  0 <= DS.cs_avail_out c < 2 ^ 31 ->
  DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out c + 2 ^ 17 < 2 ^ 64 ->
  em_core_bl (DS.set_strm s c).
Proof.
  intros s c [Hb | Hb] Et Ed Ha Hr.
  - left. exact (em_core_b_call s c Hb Et Ed Ha Hr).
  - right. destruct Hb as [L C Sy Bv]. constructor; [exact L | | exact Sy | exact Bv].
    exact (em_core_b_call (DS.set_level s 1) c C Et Ed Ha Hr).
Qed.
