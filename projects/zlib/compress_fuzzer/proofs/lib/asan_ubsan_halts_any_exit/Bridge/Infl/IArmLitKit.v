(* SPDX-License-Identifier: MIT *)
(** * Bridge.Infl.IArmLitKit — the kit: moving [icore] and the
    two decoding tables across the state writes the decode arms make.

    Every lemma here takes [icore w q] (or [icb w q] = [icore] + [tviews_blk]) to the same
    invariant after one write on both sides: a reader move ([wbr] / [qset_br]), one
    [ICur] field or the mode ([iset_*] / [set_*]), or the output buffer and the
    [put]/[left] registers ([T_outp], stated over projections so that it applies to any
    term shape the arms build).  The decode arms chain these lemmas forward along S5's
    statement sequence; RT's own state is then convertible to the end of the chain. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require InflateState InflateFast InflateArms.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Base ZBitsIn Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge Require Import IRelArr IRelInfl.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge Require S5IFields.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.Infl Require Import IInv IBits.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_IArmLitKit () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2IS2iw00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2RI5InfSt00I47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2RI4Mode00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Infl:IArmLitKit3icbI47Corelib4Init5Logic3and00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Infl4IInv5icoreC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Infl4IInv:tviews_blkC47Corelib4Init5Logic3notI47Corelib4Init5Logic2eq00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2IS7is_modeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2IS3w_sC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2IS4HEADC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2RI5m_valC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2IS6wset_sC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2IS9iset_modeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2RI5qmodeK47Corelib4Init5Logic3and01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Infl:IArmLitKit6T_modeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Infl:IArmLitKit6tvb_trC47Corelib4Init5Logic8eq_ind_rI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFields2IS=inflate_state00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2IS8is_codesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFields2IS8is_codesK47Corelib4Init5Logic2eq01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFields2IS9iset_modeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsCis_codes__iset_modeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFields2IS3w_sC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFields2IS6wset_sC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFields;w_s__wset_sI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2IS7codeptr00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2IS:is_lencodeI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFields2IS7codeptr00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFields2IS:is_lencodeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsEis_lencode__iset_modeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2IS;is_distcodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFields2IS;is_distcodeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsFis_distcode__iset_modeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2IS:is_lenbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFields2IS:is_lenbitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsEis_lenbits__iset_modeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2IS;is_distbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFields2IS;is_distbitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsFis_distbits__iset_modeI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2RI4ITab00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2RI5s_tabC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2RI4q_stC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2IS:iset_extraC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2IS;iset_offsetC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2RI7qset_stC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2RI9set_extraC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2RI:set_offsetC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Infl:IArmLitKit8T_offextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFields2IS;iset_offsetC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsEis_codes__iset_offsetC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFields2IS:iset_extraC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsDis_codes__iset_extraC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsGis_lencode__iset_offsetC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsFis_lencode__iset_extraC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsHis_distcode__iset_offsetC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsGis_distcode__iset_extraC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsGis_lenbits__iset_offsetC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsFis_lenbits__iset_extraC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsHis_distbits__iset_offsetC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsGis_distbits__iset_extraC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2IS8iset_wasC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2RI7set_wasC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Infl:IArmLitKit5T_wasC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFields2IS8iset_wasC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsBis_codes__iset_wasC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsDis_lencode__iset_wasC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsEis_distcode__iset_wasC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsDis_lenbits__iset_wasC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsEis_distbits__iset_wasC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7swrap32C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2IS9iset_backC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2RI8set_backC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Infl:IArmLitKit6T_backC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFields2IS9iset_backC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsCis_codes__iset_backC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsEis_lencode__iset_backC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsFis_distcode__iset_backC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsEis_lenbits__iset_backC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge9S5IFieldsFis_distbits__iset_backC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2IS7is_backC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2RI6u_backC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelInfl2RI5s_curC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Infl:IArmLitKit9T_addback".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* Arithmetic                                                                *)
(* ------------------------------------------------------------------------- *)

Lemma k_wrap8_u8 : forall z, wrap8 z = RBa.u8 z.
Proof. intros z. rewrite wrap8_mod. reflexivity. Qed.

Lemma k_wrap32_u32 : forall z, wrap32 z = RBa.u32 z.
Proof. intros z. rewrite wrap32_mod. reflexivity. Qed.

Lemma k_swrap32_add : forall u v, swrap32 (swrap32 u + v) = swrap32 (u + v).
Proof.
  intros u v. unfold swrap32, two31. rewrite !wrap32_mod. f_equal.
  replace ((u + 2147483648) mod 2 ^ 32 - 2147483648 + v + 2147483648)
    with ((u + 2147483648) mod 2 ^ 32 + v) by ring.
  rewrite Z.add_mod_idemp_l by lia. f_equal. ring.
Qed.

Lemma k_swrap32_0 : swrap32 0 = 0.
Proof. reflexivity. Qed.

Lemma k_swrap32_m1 : swrap32 (-1) = -1.
Proof. reflexivity. Qed.

Lemma k_zok_ne_end : RBa.Z_OK <> RBa.Z_STREAM_END.
Proof. unfold RBa.Z_OK, RBa.Z_STREAM_END. discriminate. Qed.

(* ------------------------------------------------------------------------- *)
(* Tactics                                                                   *)
(* ------------------------------------------------------------------------- *)

Ltac icore_unf :=
  unfold icore, iw_rel, ist_core_rel, hdr_rel, win_rel, cur_rel, tab_rel, bld_rel, zstrm_rel.

Ltac destr_all := repeat match goal with H : _ /\ _ |- _ => destruct H end.
Ltac split_all := repeat match goal with |- _ /\ _ => split end.

Ltac rt_cbn :=
  cbn [RI.qset_st RI.qset_br RI.qset_ob RI.qset_z RI.qset_in RI.qset_out RI.qset_ret RI.qmode
       RI.set_mode RI.set_length RI.set_offset RI.set_extra RI.set_back RI.set_was
       RI.q_st RI.q_br RI.q_ob RI.q_z RI.q_in RI.q_out RI.q_ret RI.q_mode
       RI.s_hdr RI.s_win RI.s_cur RI.s_tab RI.s_bld RI.s_hold RI.s_bits
       RI.h_mode RI.h_last RI.h_wrap RI.h_havedict RI.h_flags RI.h_dmax RI.h_check RI.h_total RI.h_head
       RI.w_wbits RI.w_wsize RI.w_whave RI.w_wnext RI.w_alloc RI.w_win
       RI.u_length RI.u_offset RI.u_extra RI.u_back RI.u_was
       RI.t_lencode RI.t_distcode RI.t_lenbits RI.t_distbits RI.t_next RI.t_codes RI.t_sane
       RI.b_ncode RI.b_nlen RI.b_ndist RI.b_have RI.b_lens RI.b_work
       RI.o_buf RI.o_put RI.o_left RI.z_tin RI.z_tout RI.z_adler RI.z_dtype RI.z_msg].

(* ------------------------------------------------------------------------- *)
(* Facts read off [icore]                                                    *)
(* ------------------------------------------------------------------------- *)

Lemma icore_mode : forall w q, icore w q -> IS.is_mode (IS.w_s w) = RI.m_val (RI.q_mode q).
Proof. intros w q H. exact (proj1 (proj1 (proj1 (proj1 H)))). Qed.

Lemma icore_cur : forall w q, icore w q -> cur_rel (IS.w_s w) (RI.s_cur (RI.q_st q)).
Proof. intros w q H. exact (proj1 (proj2 (proj2 (proj1 (proj1 H))))). Qed.

Lemma icore_ret : forall w q, icore w q -> RI.q_ret q = RBa.Z_OK.
Proof. intros w q H. exact (proj1 (proj2 H)). Qed.

Lemma icore_regs : forall w q, icore w q ->
  IS.ir_put (IS.w_r w) = RI.o_put (RI.q_ob q) /\ IS.ir_left (IS.w_r w) = RI.o_left (RI.q_ob q)
  /\ IS.ir_have (IS.w_r w) = RB.br_have (RI.q_br q) /\ IS.ir_out (IS.w_r w) = RI.q_out q
  /\ 0 <= IS.ir_put (IS.w_r w) /\ 0 <= IS.ir_left (IS.w_r w)
  /\ IS.ir_put (IS.w_r w) + IS.ir_left (IS.w_r w) < 2 ^ 31
  /\ IS.ir_out (IS.w_r w) = IS.ir_put (IS.w_r w) + IS.ir_left (IS.w_r w).
Proof.
  intros w q H. revert H. icore_unf. cbv zeta. intros H. destr_all.
  split_all; assumption.
Qed.

Lemma icore_win : forall w q, icore w q ->
  IS.is_whave (IS.w_s w) = 0 /\ RI.w_whave (RI.s_win (RI.q_st q)) = 0
  /\ IS.is_sane (IS.w_s w) = 1 /\ RI.t_sane (RI.s_tab (RI.q_st q)) = 1.
Proof.
  intros w q H. revert H. icore_unf. cbv zeta. intros H. destr_all.
  split_all; congruence.
Qed.

(** The whole output buffer, written prefix and zeroed tail, agrees. *)
Lemma icore_outbuf : forall w q, icore w q ->
  arr_len (IS.ic_outbuf (IS.w_c w)) = IS.ir_put (IS.w_r w) + IS.ir_left (IS.w_r w)
  /\ arr_rel (IS.ic_outbuf (IS.w_c w)) (RI.o_buf (RI.q_ob q)) 0
             (IS.ir_put (IS.w_r w) + IS.ir_left (IS.w_r w)).
Proof.
  intros w q H. revert H. icore_unf. cbv zeta. intros H. destr_all.
  split; [assumption|].
  intros i Hi. destruct (Z.lt_ge_cases i (IS.ir_put (IS.w_r w))) as [L|L].
  - match goal with Hr : arr_rel _ _ 0 (IS.ir_put _) |- _ => apply Hr; lia end.
  - match goal with Hr : arr_rel _ _ (IS.ir_put _) _ |- _ => apply Hr; lia end.
Qed.

Lemma mval_ne_head : forall m, m <> RI.M_HEAD -> RI.m_val m <> IS.HEAD.
Proof.
  intros m Hm. unfold IS.HEAD.
  destruct m; cbn [RI.m_val]; first [discriminate | exfalso; apply Hm; reflexivity].
Qed.

Lemma icore_not_head : forall w q, icore w q -> RI.q_mode q <> RI.M_HEAD ->
  IS.is_mode (IS.w_s w) <> IS.HEAD.
Proof. intros w q H Hm. rewrite (icore_mode w q H). apply mval_ne_head. exact Hm. Qed.

Lemma icore_obytes : forall w q, icore w q -> zbytes (RI.o_buf (RI.q_ob q)).
Proof.
  intros w q H. unfold icore in H. cbv zeta in H.
  repeat match type of H with _ /\ (_ /\ _) => apply proj2 in H end. exact (proj2 H).
Qed.

Lemma icore_wbytes : forall w q, icore w q -> zbytes (RI.w_win (RI.s_win (RI.q_st q))).
Proof.
  intros w q H. unfold icore in H. cbv zeta in H.
  repeat match type of H with _ /\ (_ /\ _) => apply proj2 in H end. exact (proj1 H).
Qed.

Lemma u8_byte : forall v, 0 <= RBa.u8 v < 256.
Proof. intros v. unfold RBa.u8. apply Z.mod_pos_bound. lia. Qed.

(* ------------------------------------------------------------------------- *)
(* Leaves and BAD targets                                                    *)
(* ------------------------------------------------------------------------- *)

Lemma step_ok_leave_ok : forall sr q', RI.q_ret q' = RBa.Z_OK -> step_ok sr (RI.InfLeave q').
Proof.
  intros sr q' H. unfold step_ok. intros H'. exfalso. apply k_zok_ne_end. congruence.
Qed.

Lemma step_ok_bad : forall sr q', RI.q_mode q' = RI.M_BAD -> step_ok sr (RI.InfCont q').
Proof. intros sr q' H. unfold step_ok. intros H'. contradiction. Qed.

Lemma step_ok_cont : forall w' q', inv w' q' -> step_ok (IS.ARun tt w') (RI.InfCont q').
Proof. intros w' q' H. unfold step_ok. intros _. exists w'. split; [reflexivity|exact H]. Qed.

Lemma qbad_mode : forall q m, RI.q_mode (RI.qbad q m) = RI.M_BAD.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* The tables                                                                *)
(* ------------------------------------------------------------------------- *)

Lemma code_at_codes : forall s s' p, IS.is_codes s' = IS.is_codes s -> IS.code_at s' p = IS.code_at s p.
Proof. intros s s' p H. unfold IS.code_at. rewrite H. reflexivity. Qed.

Lemma tbl_of_tab : forall st st' r, RI.s_tab st' = RI.s_tab st -> RI.tbl_of st' r = RI.tbl_of st r.
Proof. intros st st' r H. unfold RI.tbl_of. rewrite H. reflexivity. Qed.

Lemma tvb_tr : forall w q w' q', tviews_blk w q ->
  IS.is_codes (IS.w_s w') = IS.is_codes (IS.w_s w) ->
  IS.is_lencode (IS.w_s w') = IS.is_lencode (IS.w_s w) ->
  IS.is_distcode (IS.w_s w') = IS.is_distcode (IS.w_s w) ->
  IS.is_lenbits (IS.w_s w') = IS.is_lenbits (IS.w_s w) ->
  IS.is_distbits (IS.w_s w') = IS.is_distbits (IS.w_s w) ->
  RI.s_tab (RI.q_st q') = RI.s_tab (RI.q_st q) ->
  tviews_blk w' q'.
Proof.
  intros w q w' q' H Hc Hl Hd Hlb Hdb Ht. unfold tviews_blk in *. cbv zeta in *.
  rewrite Hl, Hd, Hlb, Hdb, Ht.
  rewrite !(code_at_codes (IS.w_s w) (IS.w_s w') _ Hc).
  rewrite !(tbl_of_tab (RI.q_st q) (RI.q_st q') _ Ht).
  exact H.
Qed.

(** [icore] + the two tables: the invariant of the Huffman-block modes. *)
Definition icb (w : IS.iw) (q : RI.InfSt) : Prop := icore w q /\ tviews_blk w q.

Lemma icb_brel : forall w q, icb w q -> brel w (RI.q_br q).
Proof. intros w q [H _]. exact (icore_brel w q H). Qed.

(** [inv] at the target modes of the decode arms. *)
Lemma inv_blk : forall w q, icb w q ->
  RI.q_mode q = RI.M_LEN \/ RI.q_mode q = RI.M_LIT \/ RI.q_mode q = RI.M_LEN_ -> inv w q.
Proof.
  intros w q [H T] Hm. split; [exact H|]. unfold imode.
  destruct Hm as [E|[E|E]]; rewrite E; exact T.
Qed.

Lemma inv_type : forall w q, icore w q -> RI.q_mode q = RI.M_TYPE -> inv w q.
Proof. intros w q H Hm. split; [exact H|]. unfold imode. rewrite Hm. exact I. Qed.

Lemma inv_match : forall w q, icb w q -> RI.q_mode q = RI.M_MATCH ->
  0 <= RI.u_length (RI.s_cur (RI.q_st q)) <= 258 -> 1 <= RI.u_offset (RI.s_cur (RI.q_st q)) <= 32768 ->
  inv w q.
Proof.
  intros w q [H T] Hm HL HO. split; [exact H|]. unfold imode. rewrite Hm.
  pose proof (icore_cur w q H) as (EL & EO & _). rewrite EL, EO. tauto.
Qed.

(* ------------------------------------------------------------------------- *)
(* One write, both sides                                                     *)
(* ------------------------------------------------------------------------- *)

Ltac tclose := split_all; first [assumption | reflexivity | (intros _; auto)].

Lemma T_mode : forall w q v m, icore w q -> IS.is_mode (IS.w_s w) <> IS.HEAD -> v = RI.m_val m ->
  icore (IS.wset_s w (IS.iset_mode (IS.w_s w) v)) (RI.qmode q m).
Proof.
  intros w q v m H Hm ->. revert H. unfold RI.qmode. icore_unf. cbv zeta.
  autorewrite with s5w s5i_mode. rt_cbn. intros H. destr_all. tclose.
Qed.

Lemma T_length : forall w q v v', icore w q -> v = v' ->
  icore (IS.wset_s w (IS.iset_length (IS.w_s w) v)) (RI.qset_st q (RI.set_length (RI.q_st q) v')).
Proof.
  intros w q v v' H <-. revert H. icore_unf. cbv zeta.
  autorewrite with s5w s5i_length. rt_cbn. intros H. destr_all. tclose.
Qed.

Lemma T_offset : forall w q v v', icore w q -> v = v' ->
  icore (IS.wset_s w (IS.iset_offset (IS.w_s w) v)) (RI.qset_st q (RI.set_offset (RI.q_st q) v')).
Proof.
  intros w q v v' H <-. revert H. icore_unf. cbv zeta.
  autorewrite with s5w s5i_offset. rt_cbn. intros H. destr_all. tclose.
Qed.

Lemma T_extra : forall w q v v', icore w q -> v = v' ->
  icore (IS.wset_s w (IS.iset_extra (IS.w_s w) v)) (RI.qset_st q (RI.set_extra (RI.q_st q) v')).
Proof.
  intros w q v v' H <-. revert H. icore_unf. cbv zeta.
  autorewrite with s5w s5i_extra. rt_cbn. intros H. destr_all. tclose.
Qed.

Lemma T_offext : forall w q v1 v1' v2 v2', icore w q -> v1 = v1' -> v2 = v2' ->
  icore (IS.wset_s w (IS.iset_extra (IS.iset_offset (IS.w_s w) v1) v2))
        (RI.qset_st q (RI.set_extra (RI.set_offset (RI.q_st q) v1') v2')).
Proof.
  intros w q v1 v1' v2 v2' H <- <-. revert H. icore_unf. cbv zeta.
  autorewrite with s5w s5i_extra s5i_offset. rt_cbn. intros H. destr_all. tclose.
Qed.

Lemma T_was : forall w q v v', icore w q -> v = v' ->
  icore (IS.wset_s w (IS.iset_was (IS.w_s w) v)) (RI.qset_st q (RI.set_was (RI.q_st q) v')).
Proof.
  intros w q v v' H <-. revert H. icore_unf. cbv zeta.
  autorewrite with s5w s5i_was. rt_cbn. intros H. destr_all. tclose.
Qed.

Lemma T_back : forall w q v v', icore w q -> v = swrap32 v' ->
  icore (IS.wset_s w (IS.iset_back (IS.w_s w) v)) (RI.qset_st q (RI.set_back (RI.q_st q) v')).
Proof.
  intros w q v v' H ->. revert H. icore_unf. cbv zeta.
  autorewrite with s5w s5i_back. rt_cbn. intros H. destr_all. tclose.
Qed.

Lemma T_addback : forall w q v, icore w q ->
  icore (IS.wset_s w (IS.iset_back (IS.w_s w) (swrap32 (IS.is_back (IS.w_s w) + v))))
        (RI.qset_st q (RI.set_back (RI.q_st q) (RI.u_back (RI.s_cur (RI.q_st q)) + v))).
Proof.
  intros w q v H. apply T_back; [exact H|].
  pose proof (icore_cur w q H) as (_ & _ & _ & Hb & _). rewrite Hb. apply k_swrap32_add.
Qed.

(** The reader moves.  [bnx] is [bits - 8 next]: it never grows (a pull adds 8 to both
    sides, a drop lowers [bits]), which keeps [bits <= 8 next]. *)
Definition bnx (b : RB.BR) : Z := RB.br_bits b - 8 * RB.br_next b.

Lemma T_br : forall w q b', icore w q -> brel (wbr w b') b' ->
  RB.br_in b' = RB.br_in (RI.q_br q) ->
  RB.br_next b' + RB.br_have b' = RB.br_next (RI.q_br q) + RB.br_have (RI.q_br q) ->
  bnx b' <= bnx (RI.q_br q) ->
  icore (wbr w b') (RI.qset_br q b').
Proof.
  intros w q b' H Hb Hin Hsum Hbnx. unfold bnx in Hbnx. unfold brel in Hb.
  revert H Hb. icore_unf. cbv zeta. rewrite !wbr_s, !wbr_c, !wbr_r. setbr_cbn. rt_cbn.
  intros H Hb. destr_all. rewrite Hin.
  split_all; first [assumption | reflexivity | lia].
Qed.

(** Output-buffer and register writes, over projections. *)
Lemma T_outp : forall w q w' q',
  icore w q ->
  IS.w_s w' = IS.w_s w ->
  RI.q_st q' = RI.q_st q -> RI.q_z q' = RI.q_z q -> RI.q_br q' = RI.q_br q ->
  RI.q_in q' = RI.q_in q -> RI.q_out q' = RI.q_out q -> RI.q_ret q' = RI.q_ret q ->
  IS.ic_input (IS.w_c w') = IS.ic_input (IS.w_c w) ->
  IS.ic_total_in (IS.w_c w') = IS.ic_total_in (IS.w_c w) ->
  IS.ic_total_out (IS.w_c w') = IS.ic_total_out (IS.w_c w) ->
  IS.ic_adler (IS.w_c w') = IS.ic_adler (IS.w_c w) ->
  IS.ic_data_type (IS.w_c w') = IS.ic_data_type (IS.w_c w) ->
  IS.ir_next (IS.w_r w') = IS.ir_next (IS.w_r w) ->
  IS.ir_have (IS.w_r w') = IS.ir_have (IS.w_r w) ->
  IS.ir_hold (IS.w_r w') = IS.ir_hold (IS.w_r w) ->
  IS.ir_bits (IS.w_r w') = IS.ir_bits (IS.w_r w) ->
  IS.ir_in (IS.w_r w') = IS.ir_in (IS.w_r w) ->
  IS.ir_out (IS.w_r w') = IS.ir_out (IS.w_r w) ->
  IS.ir_ret (IS.w_r w') = IS.ir_ret (IS.w_r w) ->
  arr_len (IS.ic_outbuf (IS.w_c w')) = arr_len (IS.ic_outbuf (IS.w_c w)) ->
  IS.ir_put (IS.w_r w') = RI.o_put (RI.q_ob q') -> IS.ir_left (IS.w_r w') = RI.o_left (RI.q_ob q') ->
  0 <= IS.ir_put (IS.w_r w') -> 0 <= IS.ir_left (IS.w_r w') ->
  IS.ir_put (IS.w_r w') + IS.ir_left (IS.w_r w') = IS.ir_put (IS.w_r w) + IS.ir_left (IS.w_r w) ->
  arr_rel (IS.ic_outbuf (IS.w_c w')) (RI.o_buf (RI.q_ob q')) 0
          (IS.ir_put (IS.w_r w') + IS.ir_left (IS.w_r w')) ->
  zbytes (RI.o_buf (RI.q_ob q')) ->
  icore w' q'.
Proof.
  intros w q w' q' H Hs Hst Hz Hbr Hqin Hqout Hqret Hci Hcti Hcto Hca Hcd Hn Hv Hh Hb Hi Ho Hr
    Hlen Hput Hleft Hp0 Hl0 Hsum Hrel Hby. unfold zbytes in Hby.
  revert H. icore_unf. cbv zeta.
  rewrite Hs, Hst, Hz, Hbr, Hqin, Hqout, Hqret, Hci, Hcti, Hcto, Hca, Hcd, Hn, Hv, Hh, Hb, Hi, Ho, Hr.
  intros H. destr_all.
  split_all; first [assumption | lia | idtac].
  - refine (arr_rel_narrow _ _ _ _ _ _ _ _ Hrel); lia.
  - refine (arr_rel_narrow _ _ _ _ _ _ _ _ Hrel); lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The same writes on [icb]                                                  *)
(* ------------------------------------------------------------------------- *)

Ltac tvb_go H :=
  apply (tvb_tr _ _ _ _ H);
  first [ autorewrite with s5w s5i_mode s5i_length s5i_offset s5i_extra s5i_back s5i_was;
          rewrite ?wbr_s; reflexivity
        | reflexivity ].

Lemma B_mode : forall w q v m, icb w q -> IS.is_mode (IS.w_s w) <> IS.HEAD -> v = RI.m_val m ->
  icb (IS.wset_s w (IS.iset_mode (IS.w_s w) v)) (RI.qmode q m).
Proof.
  ltac2:(KReplay.run1 (kr_t_IArmLitKit ()) [] "p%1p'2g0000g001Ng002oS10g003Mg004mS11f3f2O2g006Ng006iS12f4f3O2g008FS13f4f3O2g009hS14g00:AS15Q10g00:[S16g00<<S17f5O1O1g00=YS18O3O1Q15Q10f4g00?7S19f3O1O3Q11g00@VS1:f7g00B6S1;Q17f7O1f5O2O2g00CYS1<f6f4O2O2pB1000pB1000f0Q12f6f5O2Q13f7f6O2Q14Q15Q10Q16Q17f8O1O1Q18O3O1Q15Q10f7Q19f6O1O3g00E8Q12Q1:f:Q1;Q17f:O1f8O2S1=O2S1>Q1<f9f7O2S1?O2Q13Q1>Q1?O2g00ESf:f9f8f7f3f1f0O7g00G7f:f9Q1>Q1?f2g00H[S1@g00I9S1AQ1=Q1AQ15g00JcS1Bg00L6S1Cf0O1Q1CQ17f;O1O1S1DO3i201ipB0120Q1@Q1Bg00MXS1EQ17f:O1O1Q1BQ15Q1Bf0Q1DO3i211apB0121g00O;S1FQ1BQ1CQ17f:O1O1O2Q1Eg00OUQ17f:O1f8O2S1GO1g00Q9Q17f:O1f8O2O6g00Rdg00TBf:Q1=O2O1S1Hg00Ucf:Q1=O2S1IO6Q1@Q1AQ1=Q1AQ15g00WFS1Jg00XiS1Kf0O1Q1KQ17f;O1O1S1LO3pB0120Q1@g00ZMS1Mg00\1S1NQ17f:O1O1Q1MQ15Q1Jf0Q1LO3i221cpB0122Q1FQ1JQ1KQ17f:O1O1O2Q1NQ1GO1g00]VQ17f:O1f8O2O6Q1HQ1IO6Q1@Q1AQ1=Q1AQ15Q1Jg00_CS1Of0O1Q1OQ17f;O1O1S1PO3pB0120Q1@Q1Mg00`hS1QQ17f:O1O1Q1MQ15Q1Jf0Q1PO3pB0122Q1FQ1JQ1OQ17f:O1O1O2Q1QQ1GO1g00bNQ17f:O1f8O2O6Q1HQ1IO6Q1@Q1AQ1=Q1AQ15Q10g00d<S1Rf0O1Q1RQ17f;O1O1S1SO3pB0120Q1@Q10g00e`S1TQ17f:O1O1Q10Q15Q10f0Q1SO3i231zpB0123Q1FQ10Q1RQ17f:O1O1O2Q1TQ1GO1g00gEQ17f:O1f8O2O6Q1HQ1IO6Q1@Q1AQ1=Q1AQ15Q10g00i2S1Uf0O1Q1UQ17f;O1O1S1VO3pB0120Q1@Q10g00jWS1WQ17f:O1O1Q10Q15Q10f0Q1VO3pB0123Q1FQ10Q1UQ17f:O1O1O2Q1WQ1GO1g00l=Q17f:O1f8O2O6Q1HQ1IO6Q1Fg00mkg00oKg010jf9O1O1O2O;O4i242HvpB0124i252HmpB0125i261TpB0126i271HpB0127f1f0O2n2001000000121000000i282H0pB0128i291mpB0129i2:1vpB012:i2;1qpB012;i2<1wpB012<o").
Qed.

Lemma B_length : forall w q v v', icb w q -> v = v' ->
  icb (IS.wset_s w (IS.iset_length (IS.w_s w) v)) (RI.qset_st q (RI.set_length (RI.q_st q) v')).
Proof.
  intros w q v v' [H T] Hv. split; [apply T_length; assumption|].
  apply (tvb_tr _ _ _ _ T); autorewrite with s5w s5i_length; reflexivity.
Qed.

Lemma B_extra : forall w q v v', icb w q -> v = v' ->
  icb (IS.wset_s w (IS.iset_extra (IS.w_s w) v)) (RI.qset_st q (RI.set_extra (RI.q_st q) v')).
Proof.
  intros w q v v' [H T] Hv. split; [apply T_extra; assumption|].
  apply (tvb_tr _ _ _ _ T); autorewrite with s5w s5i_extra; reflexivity.
Qed.

Lemma B_offset : forall w q v v', icb w q -> v = v' ->
  icb (IS.wset_s w (IS.iset_offset (IS.w_s w) v)) (RI.qset_st q (RI.set_offset (RI.q_st q) v')).
Proof.
  intros w q v v' [H T] Hv. split; [apply T_offset; assumption|].
  apply (tvb_tr _ _ _ _ T); autorewrite with s5w s5i_offset; reflexivity.
Qed.

Lemma B_offext : forall w q v1 v1' v2 v2', icb w q -> v1 = v1' -> v2 = v2' ->
  icb (IS.wset_s w (IS.iset_extra (IS.iset_offset (IS.w_s w) v1) v2))
      (RI.qset_st q (RI.set_extra (RI.set_offset (RI.q_st q) v1') v2')).
Proof.
  ltac2:(KReplay.run1 (kr_t_IArmLitKit ()) [] "p%1p'2g0000g001Ng002oS10Q10Q10Q10g004mS11f5f4O2g006Ng006iS12f6f5O2g008FS13f6f5O2g00:AS14Q10f5f4O3Q14Q10f4f3O3Q11g00@VS15f9g012HS16g013lS17g00<<S18f9O1f7O2f5O2O2g015QS19f8g0172S1:g018US1;g010jS1<f8O1f6O2f4O2O2O2pB1000pB1000f0Q12f8f7O2Q13f9f8O2Q14Q10f8f7O3Q14Q10f7f6O3g00E8Q12Q15f<Q16Q17Q18f<O1f:O2S1=f8O2S1>O2S1?Q19f;Q1:Q1;Q1<f;O1f9O2f7O2O2S1@O2Q13Q1?Q1@O2g01:9f<f;f:f9f8f7f3f1f0O9g00G7f<f;Q1?Q1@f2g00H[S1Ag00I9S1BQ1>Q1BQ14g00JcS1Cg00L6S1Df0O1Q1DQ18f=O1O1S1EO3i201ipB0120Q1AQ1Cg00MXS1FQ1=O1Q1CQ14Q1Cf0Q1EO3i211apB0121S1GQ1AQ1CQ1FQ18f<O1O1Q1Gg00O;S1HQ1CQ1DQ18f<O1O1O2Q1Fg01;_Q18f<O1f:O2S1IO1g01=EQ18f<O1f:O2O6Q1Fg01?2Q1=f8O2S1JO1g01@WQ1=f8O2O6g00Rdg00TBf<Q1>O2O1S1Kg00Ucf<Q1>O2S1LO6Q1AQ1BQ1>Q1BQ14g00WFS1Mg00XiS1Nf0O1Q1NQ18f=O1O1S1OO3pB0120Q1Ag00ZMS1Pg00\1S1QQ1=O1Q1PQ14Q1Mf0Q1OO3i221cpB0122S1RQ1AQ1PQ1QQ18f<O1O1Q1RQ1HQ1MQ1NQ18f<O1O1O2Q1QQ1IO1g01BCQ18f<O1f:O2O6Q1QQ1JO1g01D2Q1=f8O2O6Q1KQ1LO6Q1AQ1BQ1>Q1BQ14Q1Mg00_CS1Sf0O1Q1SQ18f=O1O1S1TO3pB0120Q1AQ1Pg00`hS1UQ1=O1Q1PQ14Q1Mf0Q1TO3pB0122S1VQ1AQ1PQ1UQ18f<O1O1Q1VQ1HQ1MQ1SQ18f<O1O1O2Q1UQ1IO1g01E`Q18f<O1f:O2O6Q1UQ1JO1g01GPQ1=f8O2O6Q1KQ1LO6Q1AQ1BQ1>Q1BQ14Q10g00d<S1Wf0O1Q1WQ18f=O1O1S1XO3pB0120Q1AQ10g00e`S1YQ1=O1Q10Q14Q10f0Q1XO3i231zpB0123S1ZQ1AQ10Q1YQ18f<O1O1Q1ZQ1HQ10Q1WQ18f<O1O1O2Q1YQ1IO1g01I?Q18f<O1f:O2O6Q1YQ1JO1g01JnQ1=f8O2O6Q1KQ1LO6Q1AQ1BQ1>Q1BQ14Q10g00i2S1[f0O1Q1[Q18f=O1O1S1\O3pB0120Q1AQ10g00jWS1]Q1=O1Q10Q14Q10f0Q1\O3pB0123S1^Q1AQ10Q1]Q18f<O1O1Q1^Q1HQ10Q1[Q18f<O1O1O2Q1]Q1IO1g01L\Q18f<O1f:O2O6Q1]Q1JO1g01NLQ1=f8O2O6Q1KQ1LO6Q1Hg00mkg00oKQ1<f;O1O1O2O;O4i242H2pB0124i252H1pB0125i261TpB0126i271HpB0127f1f0O2n2001000000121000000i282H0pB0128i293v2'pB0129i2:2v2pB012:i2;3v1'pB012;i2<2v1pB012<i2=1qpB012=i2>1wpB012>o").
Qed.

Lemma B_was : forall w q v v', icb w q -> v = v' ->
  icb (IS.wset_s w (IS.iset_was (IS.w_s w) v)) (RI.qset_st q (RI.set_was (RI.q_st q) v')).
Proof.
  ltac2:(KReplay.run1 (kr_t_IArmLitKit ()) [] "p%1p'2g0000g001Ng002oS10Q10g004mS11f3f2O2g006Ng006iS12f4f3O2g008FS13f4f3O2g00:AS14Q10f3f2O3Q11g00@VS15f6g01P;S16g00<<S17f6O1f4O2O2g015QS18f5g01Q]S19g010jS1:f5O1f3O2O2O2pB1000f0Q12f6f5O2Q13f7f6O2Q14Q10f6f5O3g00E8Q12Q15f9Q16Q17f9O1f7O2S1;O2S1<Q18f8Q19Q1:f8O1f6O2O2S1=O2Q13Q1<Q1=O2g01S>f9f8f7f6f2f0O6g00G7f9f8Q1<Q1=f1g00H[S1>g00I9S1?Q1;Q1?Q14g00JcS1@g00L6S1Af0O1Q1AQ17f:O1O1S1BO3i201ipB0120Q1>Q1@g00MXS1CQ17f9O1O1Q1@Q14Q1@f0Q1BO3i211apB0121g00O;S1DQ1@Q1AQ17f9O1O1O2Q1Cg01TaQ17f9O1f7O2S1EO1g01VDQ17f9O1f7O2O6g00Rdg00TBf9Q1;O2O1S1Fg00Ucf9Q1;O2S1GO6Q1>Q1?Q1;Q1?Q14g00WFS1Hg00XiS1If0O1Q1IQ17f:O1O1S1JO3pB0120Q1>g00ZMS1Kg00\1S1LQ17f9O1O1Q1KQ14Q1Hf0Q1JO3i221cpB0122Q1DQ1HQ1IQ17f9O1O1O2Q1LQ1EO1g01WnQ17f9O1f7O2O6Q1FQ1GO6Q1>Q1?Q1;Q1?Q14Q1Hg00_CS1Mf0O1Q1MQ17f:O1O1S1NO3pB0120Q1>Q1Kg00`hS1OQ17f9O1O1Q1KQ14Q1Hf0Q1NO3pB0122Q1DQ1HQ1MQ17f9O1O1O2Q1OQ1EO1g01YZQ17f9O1f7O2O6Q1FQ1GO6Q1>Q1?Q1;Q1?Q14Q10g00d<S1Pf0O1Q1PQ17f:O1O1S1QO3pB0120Q1>Q10g00e`S1RQ17f9O1O1Q10Q14Q10f0Q1QO3i231zpB0123Q1DQ10Q1PQ17f9O1O1O2Q1RQ1EO1g01[GQ17f9O1f7O2O6Q1FQ1GO6Q1>Q1?Q1;Q1?Q14Q10g00i2S1Sf0O1Q1SQ17f:O1O1S1TO3pB0120Q1>Q10g00jWS1UQ17f9O1O1Q10Q14Q10f0Q1TO3pB0123Q1DQ10Q1SQ17f9O1O1O2Q1UQ1EO1g01]3Q17f9O1f7O2O6Q1FQ1GO6Q1Dg00mkg00oKQ1:f8O1O1O2O;O4i242HvpB0124i251TpB0125i261HpB0126f1f0O2n2001000000121000000i272H0pB0127i282v'pB0128i291vpB0129i2:1qpB012:i2;1wpB012;o").
Qed.

Lemma B_back : forall w q v v', icb w q -> v = swrap32 v' ->
  icb (IS.wset_s w (IS.iset_back (IS.w_s w) v)) (RI.qset_st q (RI.set_back (RI.q_st q) v')).
Proof.
  ltac2:(KReplay.run1 (kr_t_IArmLitKit ()) [] "p%1p'2g0000g001Ng002oS10Q10g004mS11f3f2O2g006Ng006iS12f4f3O2g008FS13f4f3O2g00:AS14Q10f3g01^`S15f2O1O3Q11g00@VS16f6g01`7S17g00<<S18f6O1f4O2O2g015QS19f5g01aZS1:g010jS1;f5O1f3O2O2O2pB1000f0Q12f6f5O2Q13f7f6O2Q14Q10f6Q15f5O1O3g00E8Q12Q16f9Q17Q18f9O1f7O2S1<O2S1=Q19f8Q1:Q1;f8O1f6O2O2S1>O2Q13Q1=Q1>O2g01c<f9f8f7f6f2f0O6g00G7f9f8Q1=Q1>f1g00H[S1?g00I9S1@Q1<Q1@Q14g00JcS1Ag00L6S1Bf0O1Q1BQ18f:O1O1S1CO3i201ipB0120Q1?Q1Ag00MXS1DQ18f9O1O1Q1AQ14Q1Af0Q1CO3i211apB0121g00O;S1EQ1AQ1BQ18f9O1O1O2Q1Dg01d`Q18f9O1f7O2S1FO1g01fDQ18f9O1f7O2O6g00Rdg00TBf9Q1<O2O1S1Gg00Ucf9Q1<O2S1HO6Q1?Q1@Q1<Q1@Q14g00WFS1Ig00XiS1Jf0O1Q1JQ18f:O1O1S1KO3pB0120Q1?g00ZMS1Lg00\1S1MQ18f9O1O1Q1LQ14Q1If0Q1KO3i221cpB0122Q1EQ1IQ1JQ18f9O1O1O2Q1MQ1FO1g01goQ18f9O1f7O2O6Q1GQ1HO6Q1?Q1@Q1<Q1@Q14Q1Ig00_CS1Nf0O1Q1NQ18f:O1O1S1OO3pB0120Q1?Q1Lg00`hS1PQ18f9O1O1Q1LQ14Q1If0Q1OO3pB0122Q1EQ1IQ1NQ18f9O1O1O2Q1PQ1FO1g01i\Q18f9O1f7O2O6Q1GQ1HO6Q1?Q1@Q1<Q1@Q14Q10g00d<S1Qf0O1Q1QQ18f:O1O1S1RO3pB0120Q1?Q10g00e`S1SQ18f9O1O1Q10Q14Q10f0Q1RO3i231zpB0123Q1EQ10Q1QQ18f9O1O1O2Q1SQ1FO1g01kJQ18f9O1f7O2O6Q1GQ1HO6Q1?Q1@Q1<Q1@Q14Q10g00i2S1Tf0O1Q1TQ18f:O1O1S1UO3pB0120Q1?Q10g00jWS1VQ18f9O1O1Q10Q14Q10f0Q1UO3pB0123Q1EQ10Q1TQ18f9O1O1O2Q1VQ1FO1g01m7Q18f9O1f7O2O6Q1GQ1HO6Q1Eg00mkg00oKQ1;f8O1O1O2O;O4i242HvpB0124i251TpB0125i261HpB0126f1f0O2n2001000000121000000i272H0pB0127i282v'pB0128i291vpB0129i2:1qpB012:i2;1wpB012;o").
Qed.

Lemma B_addback : forall w q v, icb w q ->
  icb (IS.wset_s w (IS.iset_back (IS.w_s w) (swrap32 (IS.is_back (IS.w_s w) + v))))
      (RI.qset_st q (RI.set_back (RI.q_st q) (RI.u_back (RI.s_cur (RI.q_st q)) + v))).
Proof.
  ltac2:(KReplay.run1 (kr_t_IArmLitKit ()) [] "p%1p'2g0000g001Ng002oS10g004mS11f2f1O2g006Ng006iS12f3f2O2g008FS13f3f2O2Q11g00@VS14f4g01`7S15g00<<S16f4O1g01^`S17g01neS18g01oBS19Q16f4O1O1f2O2O1O2O2g015QS1:f3g01aZS1;g010jS1<f3O1Q18g020cS1=g022CS1>Q1<f3O1O1O1f2O2O2O2O2f0Q12f5f4O2Q13f6f5O2g00E8Q12Q14f7Q15Q16f7O1Q17Q18Q19Q16f7O1O1f5O2O1S1?O2S1@O2S1AQ1:f6Q1;Q1<f6O1Q18Q1=Q1>Q1<f6O1O1O1f5O2O2O2S1BO2Q13Q1AQ1BO2g023bf7f6f5f1O4g00G7f7f6Q1AQ1Bf0g00H[S1Cg00I9S1DQ1@Q1Dg00:AS1Eg00JcS1Fg00L6S1Gf0O1Q1GQ16f8O1O1S1HO3i201ipB0120Q1CQ1Fg00MXS1IQ16f7O1O1Q1FQ1EQ1Ff0Q1HO3i211apB0121g00O;S1JQ1FQ1GQ16f7O1O1O2Q1Ig01d`Q16f7O1Q1?O2S1KO1g01fDQ16f7O1Q1?O2O6g00Rdg00TBf7Q1@O2O1S1Lg00Ucf7Q1@O2S1MO6Q1CQ1DQ1@Q1DQ1Eg00WFS1Ng00XiS1Of0O1Q1OQ16f8O1O1S1PO3pB0120Q1Cg00ZMS1Qg00\1S1RQ16f7O1O1Q1QQ1EQ1Nf0Q1PO3i221cpB0122Q1JQ1NQ1OQ16f7O1O1O2Q1RQ1KO1g01goQ16f7O1Q1?O2O6Q1LQ1MO6Q1CQ1DQ1@Q1DQ1EQ1Ng00_CS1Sf0O1Q1SQ16f8O1O1S1TO3pB0120Q1CQ1Qg00`hS1UQ16f7O1O1Q1QQ1EQ1Nf0Q1TO3pB0122Q1JQ1NQ1SQ16f7O1O1O2Q1UQ1KO1g01i\Q16f7O1Q1?O2O6Q1LQ1MO6Q1CQ1DQ1@Q1DQ1EQ10g00d<S1Vf0O1Q1VQ16f8O1O1S1WO3pB0120Q1CQ10g00e`S1XQ16f7O1O1Q10Q1EQ10f0Q1WO3i231zpB0123Q1JQ10Q1VQ16f7O1O1O2Q1XQ1KO1g01kJQ16f7O1Q1?O2O6Q1LQ1MO6Q1CQ1DQ1@Q1DQ1EQ10g00i2S1Yf0O1Q1YQ16f8O1O1S1ZO3pB0120Q1CQ10g00jWS1[Q16f7O1O1Q10Q1EQ10f0Q1ZO3pB0123Q1JQ10Q1YQ16f7O1O1O2Q1[Q1KO1g01m7Q16f7O1Q1?O2O6Q1LQ1MO6Q1Jg00mkg00oKQ1<f6O1O1O2O;O4i241TpB0124i251HpB0125f1f0O2n2001000000121000000i262H0pB0126i271vpB0127i281qpB0128i291wpB0129o").
Qed.

Lemma B_br : forall w q b', icb w q -> brel (wbr w b') b' ->
  RB.br_in b' = RB.br_in (RI.q_br q) ->
  RB.br_next b' + RB.br_have b' = RB.br_next (RI.q_br q) + RB.br_have (RI.q_br q) ->
  bnx b' <= bnx (RI.q_br q) ->
  icb (wbr w b') (RI.qset_br q b').
Proof.
  intros w q b' [H T] Hb Hin Hsum Hbnx. split; [apply T_br; assumption|].
  apply (tvb_tr _ _ _ _ T); rewrite ?wbr_s; reflexivity.
Qed.

(** [bnx] along RT's reader functions. *)
Lemma nb_go_bnx : forall f n b b', RI.inf_nb_go f n b = RI.NBOk b' ->
  bnx b' = bnx b /\ RB.br_in b' = RB.br_in b.
Proof.
  induction f as [|f IH]; intros n b b' H; cbn [RI.inf_nb_go] in H.
  - destruct (RB.br_bits b <? n); [discriminate|]. injection H as <-. split; reflexivity.
  - destruct (RB.br_bits b <? n).
    + destruct (RB.br_pullbyte b) as [b1|] eqn:Hp; [|discriminate].
      destruct (IH n b1 b' H) as [E1 E2].
      pose proof (RB.br_pullbyte_step b b1 Hp) as (_ & Hn & Hbt & Hi).
      unfold bnx in *. split; [lia|congruence].
    + injection H as <-. split; reflexivity.
Qed.

Lemma nb_bnx : forall n b b', RI.inf_nb n b = RI.NBOk b' -> bnx b' = bnx b /\ RB.br_in b' = RB.br_in b.
Proof. intros n b b'. unfold RI.inf_nb. apply nb_go_bnx. Qed.

Lemma gfetch_bnx : forall f ix t cb b h b', gfetch f ix t cb b = RI.FetchOk h b' ->
  bnx b' = bnx b /\ RB.br_in b' = RB.br_in b.
Proof.
  induction f as [|f IH]; intros ix t cb b h b' H; cbn [gfetch] in H; [discriminate|].
  destruct (Z.leb _ _).
  - injection H as _ <-. split; reflexivity.
  - destruct (RB.br_pullbyte b) as [b1|] eqn:Hp; [|discriminate].
    destruct (IH ix t cb b1 h b' H) as [E1 E2].
    pose proof (RB.br_pullbyte_step b b1 Hp) as (_ & Hn & Hbt & Hi).
    unfold bnx in *. split; [lia|congruence].
Qed.

Lemma fetch_bnx : forall t nb b h b', RI.inf_fetch t nb b = RI.FetchOk h b' ->
  bnx b' = bnx b /\ RB.br_in b' = RB.br_in b.
Proof. intros t nb b h b'. unfold RI.inf_fetch. rewrite fetch_gfetch. apply gfetch_bnx. Qed.

Lemma fetch2_bnx : forall t lst b h b', RI.inf_fetch2 t lst b = RI.FetchOk h b' ->
  bnx b' = bnx b /\ RB.br_in b' = RB.br_in b.
Proof. intros t lst b h b'. unfold RI.inf_fetch2. rewrite fetch2_gfetch. apply gfetch_bnx. Qed.

Lemma drop_bnx : forall n b, bnx (RB.br_dropbits n b) = bnx b - n.
Proof. intros n b. unfold bnx. cbn [RB.br_dropbits RB.br_bits RB.br_next]. lia. Qed.
