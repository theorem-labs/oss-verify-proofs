(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate ZiSetdictKit to the zlib scripted driver library from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefUpdWin1.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState Inflate InflateIeq InflateIeqKit InflateIeqApi.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel SymEx2Expr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require Import H_updwinU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require Import H_isdU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require Import H_uwrunU.
Import ListNotations.
Open Scope Z_scope.

Ltac isred := cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave
  is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
  is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits
  iset_mode iset_havedict iset_wsize iset_whave iset_wnext iset_window iset_window_blk].

Definition win_bytes (n : Z) (f : Z -> Z) : list byte := map (fun i => Z_to_bv 8 (f (Z.of_nat i))) (seq 0 (Z.to_nat n)).

Lemma win_bytes_length : forall n f, length (win_bytes n f) = Z.to_nat n.
Proof. intros. unfold win_bytes. rewrite length_map, length_seq. reflexivity. Qed.

Lemma arr_get_of_list' : forall l i, 0 <= i < zlength l -> arr_get (arr_of_list l) i = nth (Z.to_nat i) l 0.
Proof.
  intros l i Hi. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd l _ 0 i 0).
  unfold arr_inb. rewrite arr_len_make.
  replace (0 <=? i) with true by (symmetry; apply Z.leb_le; lia).
  replace (i <? 0 + zlength l) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (i <? zlength l) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb]. rewrite Z.sub_0_r. reflexivity.
Qed.

Definition uwk_body (src : arr) (e copy : Z) (s : inflate_state) : inflate_state :=
  if is_wsize s <=? copy then
    iset_whave (iset_wnext (iset_window s (arr_blit (is_window s) 0 src (e - is_wsize s) (is_wsize s))) 0) (is_wsize s)
  else
    let dist := wrap32 (is_wsize s - is_wnext s) in
    let dist := if copy <? dist then copy else dist in
    let s := iset_window s (arr_blit (is_window s) (is_wnext s) src (e - copy) dist) in
    let copy := wrap32 (copy - dist) in
    if negb (copy =? 0) then
      iset_whave (iset_wnext (iset_window s (arr_blit (is_window s) 0 src (e - copy) copy)) copy) (is_wsize s)
    else
      let s := iset_wnext s (wrap32 (is_wnext s + dist)) in
      let s := if is_wnext s =? is_wsize s then iset_wnext s 0 else s in
      if is_whave s <? is_wsize s then iset_whave s (wrap32 (is_whave s + dist)) else s.

Definition uwk_res (src : arr) (e copy : Z) (s : inflate_state) : inflate_state :=
  uwk_body src e copy (if is_wsize s =? 0 then UWnorm s else s).

Lemma UWK_res : forall {St : Type} src e copy s (st : St), UWK src e copy (Some s) st = Prog.MRet (Some (uwk_res src e copy s), st).
Proof.
  intros St src e copy s st. unfold UWK, UWbody, uwk_res, uwk_body.
  destruct (is_wsize _ <=? copy); [reflexivity|]. cbv zeta. destruct (negb _); [reflexivity|].
  destruct (_ =? _); destruct (_ <? _); reflexivity.
Qed.

Definition uw_out' (ws wh wn copy : Z) (bs dcb : list byte) : Z * Z * list byte :=
  if ws <=? copy then (ws, 0, skipn (Z.to_nat (copy - ws)) dcb)
  else if copy <=? ws - wn then ((if wh <? ws then wh + copy else wh), (if wn + copy =? ws then 0 else wn + copy),
                                lblit bs (Z.to_nat wn) dcb)
  else (ws, copy - (ws - wn), lblit (lblit bs (Z.to_nat wn) (firstn (Z.to_nat (ws - wn)) dcb)) 0 (skipn (Z.to_nat (ws - wn)) dcb)).

Lemma uw_out_eq : forall wbits wsize whave wnext copy bs dcb,
  uw_out wbits wsize whave wnext copy bs dcb
  = uw_out' (2 ^ wbits) (if wsize =? 0 then 0 else whave) (if wsize =? 0 then 0 else wnext) copy bs dcb.
Proof. reflexivity. Qed.

Lemma nth_lblit : forall (bs src : list byte) o j d, (o + length src <= length bs)%nat ->
  nth j (lblit bs o src) d =
  if (j <? o)%nat then nth j bs d else if (j <? o + length src)%nat then nth (j - o) src d else nth j bs d.
Proof.
  intros bs src o j d L. unfold lblit.
  destruct (Nat.ltb_spec j o) as [J1|J1].
  - rewrite app_nth1 by (rewrite length_firstn; lia). rewrite nth_firstn. destruct (Nat.ltb_spec j o); [reflexivity| lia].
  - rewrite app_nth2 by (rewrite length_firstn; lia). rewrite length_firstn. replace (Nat.min o (length bs)) with o by lia.
    destruct (Nat.ltb_spec j (o + length src)) as [J2|J2].
    + rewrite app_nth1 by lia. reflexivity.
    + rewrite app_nth2 by lia. rewrite nth_skipn. f_equal. lia.
Qed.

Lemma nth_win_bytes : forall n f j d, (j < Z.to_nat n)%nat -> nth j (win_bytes n f) d = Z_to_bv 8 (f (Z.of_nat j)).
Proof.
  intros n f j d H. apply nth_error_nth. unfold win_bytes. rewrite nth_error_map, nth_error_seq.
  replace (j <? Z.to_nat n)%nat with true by (symmetry; apply Nat.ltb_lt; lia). reflexivity.
Qed.

Lemma nth_to_bytes : forall (l : list Z) j, (j < length l)%nat -> nth j (to_bytes l) (Z_to_bv 8 0) = Z_to_bv 8 (nth j l 0).
Proof.
  intros l. induction l as [|x l IH]; intros j H; [cbn in H; lia|].
  destruct j as [|j]; [reflexivity|]. cbn [to_bytes map nth]. apply IH. cbn in H. lia.
Qed.

Lemma bv8_small : forall v, 0 <= v < 256 -> bv_unsigned (Z_to_bv 8 v) = v.
Proof. intros v H. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus. cbn. lia. Qed.

Lemma uw_corr_body : forall (s : inflate_state) (dc : list Z) (n wh' wn' : Z) (bs' : list byte),
  is_wsize s = n -> 1 <= n <= 8388608 -> arr_len (is_window s) = n ->
  0 <= is_whave s <= n -> 0 <= is_wnext s <= n ->
  zlength dc < 2^31 -> Forall (fun b => 0 <= b < 256) dc ->
  (forall i, 0 <= i < n -> 0 <= arr_get (is_window s) i < 256) ->
  uw_out' n (is_whave s) (is_wnext s) (zlength dc) (win_bytes n (arr_get (is_window s))) (to_bytes dc) = (wh', wn', bs') ->
  exists A', uwk_body (arr_of_list dc) (zlength dc) (zlength dc) s = iset_window (iset_whave (iset_wnext s wn') wh') A'
             /\ arr_len A' = n /\ length bs' = Z.to_nat n
             /\ (forall i, 0 <= i < n -> arr_get A' i = bv_unsigned (nth (Z.to_nat i) bs' (Z_to_bv 8 0))).
Proof.
  intros s dc n wh' wn' bs' WS N AL WH WN DL DB WR OUT.
  dstate1 s. cbn [is_wsize is_whave is_wnext is_window] in *. subst f_wsize.
  set (c := zlength dc) in *.
  assert (C0 : 0 <= c) by (unfold c, zlength; lia).
  set (bs := win_bytes n (arr_get f_window)) in *.
  assert (LBS : length bs = Z.to_nat n) by apply win_bytes_length.
  assert (LDC : length (to_bytes dc) = Z.to_nat c) by (unfold to_bytes, c, zlength; rewrite length_map; lia).
  assert (NB : forall j, (j < Z.to_nat n)%nat -> bv_unsigned (nth j bs (Z_to_bv 8 0)) = arr_get f_window (Z.of_nat j)).
  { intros j Hj. subst bs. rewrite nth_win_bytes by exact Hj. apply bv8_small. apply WR. lia. }
  assert (ND : forall j, (j < Z.to_nat c)%nat -> bv_unsigned (nth j (to_bytes dc) (Z_to_bv 8 0)) = nth j dc 0).
  { intros j Hj. rewrite nth_to_bytes by (unfold c, zlength in Hj; lia). apply bv8_small.
    apply (proj1 (Forall_forall _ _) DB). apply nth_In. unfold c, zlength in Hj. lia. }
  assert (ARR : forall j, 0 <= j < c -> arr_get (arr_of_list dc) j = nth (Z.to_nat j) dc 0) by (intros; apply arr_get_of_list'; lia).
  assert (INB : forall j, 0 <= j < n -> arr_inb f_window j = true)
    by (intros j Hj; unfold arr_inb; rewrite AL; apply andb_true_intro; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
  unfold uw_out' in OUT. unfold uwk_body. cbn [is_wsize is_whave is_wnext is_window iset_window iset_wnext iset_whave].
  destruct (Z.leb_spec n c) as [FC|PC].
  -  
    injection OUT as <- <- <-.
    exists (arr_blit f_window 0 (arr_of_list dc) (c - n) n).
    split; [reflexivity|]. split; [rewrite arr_len_blit; exact AL|].
    split; [rewrite length_skipn; lia|].
    intros i Hi. rewrite arr_get_blit, INB by lia.
    replace ((0 <=? i) && (i <? 0 + Z.max 0 n) && true) with true
      by (symmetry; rewrite andb_true_r; apply andb_true_intro; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
    rewrite ARR by lia. rewrite nth_skipn, ND by lia. f_equal. lia.
  - assert (WD : wrap32 (n - f_wnext) = n - f_wnext) by (apply wrap32_id; lia). rewrite WD.
    set (d := if c <? n - f_wnext then c else n - f_wnext).
    assert (Ed : d = Z.min c (n - f_wnext)) by (subst d; destruct (Z.ltb_spec c (n - f_wnext)); lia).
    assert (WC2 : wrap32 (c - d) = c - d) by (apply wrap32_id; lia). rewrite WC2.
    destruct (Z.leb_spec c (n - f_wnext)) as [DN|MR].
    +  
      injection OUT as <- <- <-.
      assert (Ed' : d = c) by lia. rewrite Ed'. rewrite Z.sub_diag. cbn [Z.eqb negb].
      assert (WN2 : wrap32 (f_wnext + c) = f_wnext + c) by (apply wrap32_id; lia). rewrite WN2.
      cbn [is_wnext is_wsize is_whave iset_wnext iset_window].
      assert (WH2 : wrap32 (f_whave + c) = f_whave + c) by (apply wrap32_id; lia).
      exists (arr_blit f_window f_wnext (arr_of_list dc) 0 c).
      split.
      * destruct (f_wnext + c =? n); isred; destruct (f_whave <? n); rewrite ?WH2; reflexivity.
      * split; [rewrite arr_len_blit; exact AL|].
        split; [rewrite lblit_length; [exact LBS| lia]|].
        intros i Hi. rewrite arr_get_blit, INB by lia. rewrite nth_lblit by lia.
        destruct (Z.leb_spec f_wnext i) as [I1|I1]; destruct (Z.ltb_spec i (f_wnext + Z.max 0 c)) as [I2|I2]; cbn [andb].
        -- replace (Z.to_nat i <? Z.to_nat f_wnext)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
           replace (Z.to_nat i <? Z.to_nat f_wnext + length (to_bytes dc))%nat with true by (symmetry; apply Nat.ltb_lt; lia).
           rewrite ARR by lia. rewrite ND by lia. f_equal. lia.
        -- replace (Z.to_nat i <? Z.to_nat f_wnext)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
           replace (Z.to_nat i <? Z.to_nat f_wnext + length (to_bytes dc))%nat with false by (symmetry; apply Nat.ltb_ge; lia).
           rewrite NB by lia. f_equal. lia.
        -- replace (Z.to_nat i <? Z.to_nat f_wnext)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
           rewrite NB by lia. f_equal. lia.
        -- lia.
    +  
      injection OUT as <- <- <-.
      assert (Ed' : d = n - f_wnext) by lia. rewrite Ed'.
      replace (c - (n - f_wnext) =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
      cbn [is_wnext is_wsize is_whave is_window iset_wnext iset_window iset_whave].
      set (B1 := arr_blit f_window f_wnext (arr_of_list dc) (c - c) (n - f_wnext)).
      exists (arr_blit B1 0 (arr_of_list dc) (c - (c - (n - f_wnext))) (c - (n - f_wnext))).
      split; [reflexivity|]. split; [unfold B1; rewrite !arr_len_blit; exact AL|].
      assert (L1 : length (firstn (Z.to_nat (n - f_wnext)) (to_bytes dc)) = Z.to_nat (n - f_wnext)) by (rewrite length_firstn; lia).
      assert (L2 : length (skipn (Z.to_nat (n - f_wnext)) (to_bytes dc)) = Z.to_nat (c - (n - f_wnext))) by (rewrite length_skipn; lia).
      assert (LB1 : length (lblit bs (Z.to_nat f_wnext) (firstn (Z.to_nat (n - f_wnext)) (to_bytes dc))) = Z.to_nat n)
        by (rewrite lblit_length; lia).
      split; [rewrite lblit_length; lia|].
      assert (INB1 : forall j, 0 <= j < n -> arr_inb B1 j = true)
        by (intros j Hj; unfold arr_inb; subst B1; rewrite arr_len_blit, AL; apply andb_true_intro; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
      intros i Hi. rewrite arr_get_blit, INB1 by lia. rewrite nth_lblit by lia.
      destruct (Z.ltb_spec i (c - (n - f_wnext))) as [J1|J1].
      * replace ((0 <=? i) && (i <? 0 + Z.max 0 (c - (n - f_wnext))) && true) with true
          by (symmetry; rewrite andb_true_r; apply andb_true_intro; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
        replace (Z.to_nat i <? 0)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
        replace (Z.to_nat i <? 0 + length (skipn (Z.to_nat (n - f_wnext)) (to_bytes dc)))%nat with true
          by (symmetry; apply Nat.ltb_lt; lia).
        rewrite ARR by lia. rewrite Nat.sub_0_r, nth_skipn, ND by lia. f_equal. lia.
      * replace ((0 <=? i) && (i <? 0 + Z.max 0 (c - (n - f_wnext))) && true) with false
          by (symmetry; rewrite andb_true_r; apply andb_false_intro2; apply Z.ltb_ge; lia).
        replace (Z.to_nat i <? 0)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
        replace (Z.to_nat i <? 0 + length (skipn (Z.to_nat (n - f_wnext)) (to_bytes dc)))%nat with false
          by (symmetry; apply Nat.ltb_ge; lia).
        subst B1. rewrite arr_get_blit, INB by lia. rewrite nth_lblit by lia.
        destruct (Z.leb_spec f_wnext i) as [I1|I1].
        -- replace (i <? f_wnext + Z.max 0 (n - f_wnext)) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb].
           replace (Z.to_nat i <? Z.to_nat f_wnext)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
           replace (Z.to_nat i <? Z.to_nat f_wnext + length (firstn (Z.to_nat (n - f_wnext)) (to_bytes dc)))%nat with true
             by (symmetry; apply Nat.ltb_lt; lia).
           rewrite ARR by lia. rewrite nth_firstn.
           replace (Z.to_nat i - Z.to_nat f_wnext <? Z.to_nat (n - f_wnext))%nat with true by (symmetry; apply Nat.ltb_lt; lia).
           rewrite ND by lia. f_equal. lia.
        -- cbn [andb].
           replace (Z.to_nat i <? Z.to_nat f_wnext)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
           rewrite NB by lia. f_equal. lia.
Qed.
