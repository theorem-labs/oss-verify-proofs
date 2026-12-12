(* reloc-zl14g5 4a38d753d68ce740afff38fd3aa352e7 *)
                                               
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep asan_agrees.P.Z_dkit asan_agrees.P.Z_trees_iface asan_agrees.P.Z_tr_bt_iface asan_agrees.P.Z_tr_kit asan_agrees.P.Z_tr_rod asan_agrees.P.Z_tr_emit asan_agrees.P.Z_tr_scan1 asan_agrees.P.Z_tr_cb3 asan_agrees.P.Z_tr_bt1 asan_agrees.P.Z_tr_bt2 asan_agrees.P.Z_tr_bt10 plain_halts.P.Z_tr_bt12 asan_agrees.P.Z_tr_bt13 asan_agrees.P.Z_tr_bt14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees SendModel TreeModel BuildTreeModel GenBitlenModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma g3i_model : forall s t FC DL HP HL HM DP BC OL SL MC f bits n h R m_,
  R = gen_bitlen_loop3i (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t MC bits n h -> n <> 0 -> m_ = arr_get HP (h - 1) ->
  R = (if MC <? m_ then gen_bitlen_loop3i f (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t MC bits n (h - 1)
       else if arr_get DL m_ =? bits then gen_bitlen_loop3i f (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t MC bits (n - 1) (h - 1)
       else gen_bitlen_loop3i f (bt_upd s t FC (arr_set DL m_ (wrap16 bits)) HP HL HM DP BC (wrap64 (OL + (bits - arr_get DL m_) * arr_get FC m_)) SL MC) t MC bits (n - 1) (h - 1)).
Proof.
  intros until m_. intros ER Hn Em. rewrite GL3i_step in ER. rewrite (proj2 (Z.eqb_neq n 0) Hn) in ER. cbn [negb] in ER.
  rewrite GB3i_flat in ER. rewrite <- Em in ER.
  destruct (MC <? m_); [exact ER|]. destruct (arr_get DL m_ =? bits); exact ER.
Qed.

Lemma g3i_ok_step : forall s t FC DL HP HL HM DP BC OL SL MC f bits n h m_,
  gb3i_ok t MC (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) bits n h -> n <> 0 -> m_ = arr_get HP (h - 1) ->
  1 <= h <= 573 /\ 0 <= m_ < 573
  /\ (if MC <? m_ then gb3i_ok t MC f (bt_upd s t FC DL HP HL HM DP BC OL SL MC) bits n (h - 1)
      else if arr_get DL m_ =? bits then gb3i_ok t MC f (bt_upd s t FC DL HP HL HM DP BC OL SL MC) bits (n - 1) (h - 1)
      else gb3i_ok t MC f (bt_upd s t FC (arr_set DL m_ (wrap16 bits)) HP HL HM DP BC (wrap64 (OL + (bits - arr_get DL m_) * arr_get FC m_)) SL MC) bits (n - 1) (h - 1)).
Proof.
  intros until m_. intros OK Hn Em. cbn [gb3i_ok] in OK. rewrite (proj2 (Z.eqb_neq n 0) Hn) in OK. cbn [negb] in OK.
  destruct OK as (A & B & C). rewrite bt_heap_get in B. rewrite <- Em in B. split; [exact A|]. split; [exact B|].
  rewrite GB3i_flat in C. rewrite <- Em in C.
  destruct (MC <? m_); [exact C|]. destruct (arr_get DL m_ =? bits); exact C.
Qed.

Lemma if_negb_false : forall (A : Type) (a b : A), (if negb false then a else b) = a.
Proof. reflexivity. Qed.

Lemma gb3_ok_S : forall t MC f X bits h,
  gb3_ok t MC (S f) X bits h =
  (if negb (bits =? 0) then
     gb3i_ok t MC 574 X bits (bl_count_get X bits) h
     /\ (let '(X', h') := gen_bitlen_loop3i 574 X t MC bits (bl_count_get X bits) h in gb3_ok t MC f X' (bits - 1) h')
   else True).
Proof. reflexivity. Qed.

Lemma g3_model : forall s t FC DL HP HL HM DP BC OL SL MC f bits h R,
  R = gen_bitlen_loop3 (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t MC bits h -> bits <> 0 ->
  R = (let '(X', h') := gen_bitlen_loop3i 574 (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t MC bits (arr_get BC bits) h in gen_bitlen_loop3 f X' t MC (bits - 1) h').
Proof.
  intros until R. intros ER Hb. rewrite GL3_step in ER. rewrite (proj2 (Z.eqb_neq bits 0) Hb) in ER. rewrite if_negb_false in ER.
  rewrite bt_bl_count_get in ER. exact ER.
Qed.

Lemma g3_ok_step : forall s t FC DL HP HL HM DP BC OL SL MC f bits h,
  gb3_ok t MC (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) bits h -> bits <> 0 ->
  gb3i_ok t MC 574 (bt_upd s t FC DL HP HL HM DP BC OL SL MC) bits (arr_get BC bits) h
  /\ (let '(X', h') := gen_bitlen_loop3i 574 (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t MC bits (arr_get BC bits) h in gb3_ok t MC f X' (bits - 1) h').
Proof.
  intros until h. intros OK Hb. rewrite gb3_ok_S in OK. rewrite (proj2 (Z.eqb_neq bits 0) Hb) in OK. rewrite if_negb_false in OK.
  rewrite bt_bl_count_get in OK. exact OK.
Qed.

Definition g3_DL (DL : arr) (mc m_ bits : Z) : arr := if (mc <? m_) || (arr_get DL m_ =? bits) then DL else arr_set DL m_ (wrap16 bits).
Definition g3_OL (FC DL : arr) (OL mc m_ bits : Z) : Z :=
  if (mc <? m_) || (arr_get DL m_ =? bits) then OL else wrap64 (OL + (bits - arr_get DL m_) * arr_get FC m_).
Definition g3_n (mc m_ n : Z) : Z := if mc <? m_ then n else n - 1.

Lemma g3i_model' : forall s t FC DL HP HL HM DP BC OL SL MC f bits n h R m_,
  R = gen_bitlen_loop3i (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t MC bits n h -> n <> 0 -> m_ = arr_get HP (h - 1) ->
  R = gen_bitlen_loop3i f (bt_upd s t FC (g3_DL DL MC m_ bits) HP HL HM DP BC (g3_OL FC DL OL MC m_ bits) SL MC) t MC bits (g3_n MC m_ n) (h - 1).
Proof.
  intros until m_. intros ER Hn Em. pose proof (g3i_model _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ER Hn Em) as E. unfold g3_DL, g3_OL, g3_n.
  destruct (MC <? m_); [exact E|]. destruct (arr_get DL m_ =? bits); exact E.
Qed.
Lemma g3i_ok_step' : forall s t FC DL HP HL HM DP BC OL SL MC f bits n h m_,
  gb3i_ok t MC (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) bits n h -> n <> 0 -> m_ = arr_get HP (h - 1) ->
  1 <= h <= 573 /\ 0 <= m_ < 573
  /\ gb3i_ok t MC f (bt_upd s t FC (g3_DL DL MC m_ bits) HP HL HM DP BC (g3_OL FC DL OL MC m_ bits) SL MC) bits (g3_n MC m_ n) (h - 1).
Proof.
  intros until m_. intros OK Hn Em. destruct (g3i_ok_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ OK Hn Em) as (A & B & C). split; [exact A|]. split; [exact B|].
  unfold g3_DL, g3_OL, g3_n. destruct (MC <? m_); [exact C|]. destruct (arr_get DL m_ =? bits); exact C.
Qed.

Definition g3R (L : dlay) (T bits n h mc A3 : Z) (ra sp gp tp t0 t1 t2 s1 a4 a5 a6 a7 s5 s6 s10 s11 t3 t4 t5 t6 : word) :=
  mkR ra sp gp tp t0 t1 t2 (wz (dl_As L + 2976)) s1 (wz (dl_As L + 3004)) (wz h) (wz n) (wz A3) a4 a5 a6 a7
      (wz T) (wz mc) (wz (dl_As L + 5300)) s5 s6 (wz T) (wz mc) (wz bits) s10 s11 t3 t4 t5 t6.

Notation Wg3 L T N := [(T%Z, (T + 4 * N)%Z); (dl_As L + 5881, dl_As L + 5968)] (only parsing).


Lemma wz_mulmod : forall a b c, wz (a mod 18446744073709551616 * b + c) = wz (wrap64 (c + a * b)).
Proof.
  intros a b c. apply Z_to_bv_eqm. rewrite wrap64_mod, Z.mod_mod by lia. change 18446744073709551616 with (2^64).
  rewrite (Z.add_comm c). rewrite Z.add_mod by lia. rewrite (Z.mul_mod (a mod 2^64) b) by lia. rewrite Z.mod_mod by lia.
  rewrite <- Z.mul_mod by lia. rewrite <- Z.add_mod by lia. reflexivity.
Qed.



Lemma g3_DL_len : forall DL mc m_ bits, arr_len (g3_DL DL mc m_ bits) = arr_len DL.
Proof. intros. unfold g3_DL. destruct (_ || _); [reflexivity| apply arr_len_set]. Qed.
Lemma g3_DL_range : forall DL mc m_ bits n, (forall j, 0 <= j < n -> 0 <= arr_get DL j < 65536) -> forall j, 0 <= j < n -> 0 <= arr_get (g3_DL DL mc m_ bits) j < 65536.
Proof. intros DL mc m_ bits n H. unfold g3_DL. destruct (_ || _); [exact H| apply arr_set_range16; exact H]. Qed.
Lemma g3_OL_range : forall FC DL OL mc m_ bits, 0 <= OL < 2^64 -> 0 <= g3_OL FC DL OL mc m_ bits < 2^64.
Proof. intros. unfold g3_OL. destruct (_ || _); [assumption| apply wrap64_range]. Qed.



Definition g3oR (L : dlay) (T bits h mc : Z) (ra sp gp tp t0 t1 t2 s1 a2 a3 a4 a5 a6 a7 s5 s6 s10 s11 t3 t4 t5 t6 : word) :=
  mkR ra sp gp tp t0 t1 t2 (wz (dl_As L + 2976)) s1 (wz (dl_As L + 3004)) (wz h) a2 a3 a4 a5 a6 a7
      (wz T) (wz mc) (wz (dl_As L + 5300)) s5 s6 (wz T) (wz mc) (wz bits) s10 s11 t3 t4 t5 t6.


