(*         (E9p, 2026-10-28): J6S/InffastFfOk.ffok over InflateInvC.pinvc, in the words of       's
   J6U/InflA_LenF.ffok_stmt (FFOKc). The fast loop's checker facts (InffastFfOk.TripOK) are the plain ones; only the entry
   invariant changes, and DEBT in LEN mode now comes from bcnt (InfcFastOk.DEBT_LEN). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require InffastCtx.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import InffastSafe InffastFfOk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarbFast InflateGarb.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateInv InflateInvRun InflateInvTab InflateInvDec InfcKit
  InflateInvFastA InflateInvFastB InfcFast.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateInvC InfcFastOk.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem ffokc : forall (NI NO WN TOT0 : Z) s c r ob,
  pinvc NI NO WN TOT0 (mkW s c r) -> is_mode s = LEN -> 6 <= ir_have r -> 258 <= ir_left r ->
  arr_len ob = NO -> (forall i, 0 <= i < ir_put r -> arr_get ob i = arr_get (ic_outbuf c) i) ->
  (forall i, 0 <= i < NO -> 0 <= arr_get ob i < 256) ->
  ff_ok (iset_bits (iset_hold s (ir_hold r)) (ir_bits r))
        (icset_outbuf (icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c (ir_put r)) (ir_left r)) (ir_next r)) (ir_have r)) ob) r = true.
Proof.
  intros NI NO WN TOT0 s c r ob PI Hm FH FL HobL Hagree Hobb.
  pose proof (InfcFastOk.DEBT_LEN NI NO WN TOT0 s c r PI Hm) as HD.
  pose (w := mkW s c r). change (mkW s c r) with w in PI, HD.
  change s with (w_s w) in Hm |- *. change c with (w_c w) in Hagree |- *. change r with (w_r w) in FH, FL, Hagree |- *.
  clearbody w. clear s c r.
  dworld w. cbn [w_s w_c w_r is_mode ir_have ir_left ir_put ir_hold ir_bits ir_next ic_outbuf] in Hm, FH, FL, Hagree |- *.
  unfold DEBT in HD. cbn [w_s w_r ir_bits ir_hold ir_next] in HD.
  pinv_open PI. subst f_mode. sinv_triage.
  destruct (dist_tab _ SIr eq_refl) as (extD & TD & HextD). cbn [is_codes is_distcode is_distbits] in TD, HextD.
  destruct (len_tab _ SIr eq_refl) as (extL & TL & HextL). cbn [is_codes is_lencode is_lenbits] in TL, HextL.
  destruct (tab_ok_root _ _ _ _ TL) as (Rl1 & _ & _). destruct (tab_ok_root _ _ _ _ TD) as (Rd1 & _ & _).
  assert (OL : r_out - r_left = r_put) by (destruct Xol as [X|[X1 X2]]; [exact X | exfalso; clear -X2 Klen Kcheck; lia]).
  unfold ff_ok, InffastCtx.ffx_of, InffastCtx.ff0_of. wred.
  rewrite (wrap32_id (r_have - 5)) by liaq. rewrite (wrap32_id (r_left - 257)) by liaq. rewrite OL. rewrite (wrap32_id r_put) by liaq.
  rewrite Z.sub_diag. rewrite HobL, ClNI.
  rewrite loop_ok_eq.
  match goal with |- eres (iterK_nat _ (estep ?X ?ST _ _ _) _) = true => set (XX := X); set (S1 := ST) end.
  assert (XL : x_lmask XX = Z.ones f_lenbits) by (unfold XX; cbn [x_lmask]; rewrite zmask_ones by liaq; f_equal; liaq).
  assert (XD : x_dmask XX = Z.ones f_distbits) by (unfold XX; cbn [x_dmask]; rewrite zmask_ones by liaq; f_equal; liaq).
  assert (TL1 : tab_ok LENS (fun i => code_at S1 f_lencode i) f_lenbits extL = true).
  { apply (tab_ok_ext LENS (fun i => cat f_codes f_lencode i)); [intros i Hi; unfold S1; rewrite code_at_cat; reflexivity | exact TL]. }
  assert (TD1 : tab_ok DISTS (fun i => code_at S1 f_distcode i) f_distbits extD = true).
  { apply (tab_ok_ext DISTS (fun i => cat f_codes f_distcode i)); [intros i Hi; unfold S1; rewrite code_at_cat; reflexivity | exact TD]. }
  assert (XWL : x_wsize XX <> 0 -> arr_len (x_window XX) = x_wsize XX) by (unfold XX; cbn [x_wsize x_window]; intros; lia).
  assert (XWN : x_wsize XX <> 0 -> x_wsize XX <= arr_len f_window) by (unfold XX; cbn [x_wsize]; intros; lia).
  apply (InffastFfOk.loop_okN XX S1 NI NO (arr_len f_window) (proj2 B)
           ltac:(unfold XX; cbn [x_input]; exact Cinb) ltac:(unfold XX; cbn [x_window]; exact Swinb)
           ltac:(reflexivity) ltac:(unfold XX; cbn [x_sane]; liaq) ltac:(unfold XX; cbn [x_whave x_wsize]; liaq) ltac:(unfold XX; cbn [x_wnext x_wsize]; liaq)
           XWL XWN ltac:(unfold XX; cbn [x_wsize]; liaq) XL XD extL extD TL1 TD1
           ltac:(rewrite ctab_len_cext; unfold S1; cbn [is_lencode]; exact HextL) ltac:(rewrite ctab_len_cext; unfold S1; cbn [is_distcode]; exact HextD)
           ltac:(unfold XX; cbn [x_last]; liaq) ltac:(unfold XX; cbn [x_end]; liaq)).
  - exact Rbits.
  - exact Rhold.
  - split; [exact HobL | exact Hobb].
  - liaq.
  - liaq.
  - liaq.
  - liaq.
  - intros h1 A1 A2 A3. specialize (HD h1 A1 A2).
    match type of HD with lcons ?S0 h1 + _ + _ >= _ =>
      replace (lcons S1 h1) with (lcons S0 h1) by (symmetry; exact (lcons_hb S0 r_hold r_bits h1)) end.
    clear -HD A3. lia.
  - rewrite Z2Nat.id by liaq. liaq.
Qed.
