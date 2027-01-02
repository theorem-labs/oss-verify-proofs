(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inflate InflateSync ZApiInst ZSyncInst ZSyncStep ZSyncStep2 ZSyncStep3.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zg_isync_pureA Zg_iresetGA Zg_isync_rstA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma bz8_to_bytes : forall l, Forall (fun c => 0 <= c < 256) l -> bz8 (map (Z_to_bv 8) l) = l.
Proof.
  induction 1 as [|c l Hc Hl IH]; [reflexivity|].
  cbn [map]. rewrite bz8_cons, IH. f_equal.
  rewrite bz_byte. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. lia.
Qed.

Lemma isy_pure_cases : forall s zc, is_mode s <> SYNC -> is_flags s = 0 ->
  let z := zc_strm zc in let input := zc_input zc in
  ((zlength input =? 0) && (is_bits s <? 8) = true -> sync_pure s zc = (s, mkZRet 0 [] z Z_BUF_ERROR))
  /\ ((zlength input =? 0) && (is_bits s <? 8) = false ->
      let sE := sync_enter s in
      let gl := syncsearch_loop input (is_have sE) 0 in
      let sG := iset_have sE (fst gl) in
      (fst gl <> 4 -> sync_pure s zc = (sG, mkZRet (snd gl) [] (zs_set_total_in (wrap64 (zs_total_in z + snd gl)) z) Z_DATA_ERROR))
      /\ (fst gl = 4 -> sync_pure s zc =
            (isy_rst_st (irg_keep (irg_s1 sG)) 0,
             mkZRet (snd gl) [] (mkZS (wrap64 (zs_total_in z + snd gl)) (zs_total_out z)
                                      (if is_reqwrap s =? 0 then zs_adler z else Z.land (is_reqwrap s) 1) 0 MSG_NULL) Z_OK))).
Proof.
  (* The state and the stream are destructed BEFORE any setter is reduced: on a constructor the setters compute in
     linear time; on a variable every level of nesting keeps unreduced copies (two builds, f31 and f32, ran past
     ten minutes on that and were stopped). *)
  intros s zc NS F0. destruct zc as [inp ao z]. destruct z as [zti zto zad zdt zmsg].
  cbv zeta. unfold sync_pure. cbn [zc_strm zc_input]. split.
  - intros E. rewrite E. reflexivity.
  - intros E. rewrite E.
    rewrite (sync_enter_form s NS). destruct (enter_hb (is_hold s) (is_bits s)) as [[h b] g].
    unfold syncsearch.
    destruct s. setters. subst.
    destruct (syncsearch_loop inp g 0) as [got len]. setters.
    split.
    + intros NE. replace (got =? 4) with false by (symmetry; apply Z.eqb_neq; exact NE). cbn [negb]. reflexivity.
    + intros ->. change (negb (4 =? 4)) with false. cbv iota.
      unfold inflateReset_tail, inflateResetKeep, auxp, inflateStateCheck, isy_rst_st, irg_keep, irg_s1. setters.
      change ((SYNC <? HEAD) || (SYNC <? SYNC)) with false. cbv iota.
      change (iv_aux ivar_ref) with true. cbv iota. setters.
      change (0 =? -1) with false. cbv iota.
      repeat match goal with |- context [if negb (?r =? 0) then _ else _] => destruct (r =? 0) end; cbn [negb]; reflexivity.
Qed.
