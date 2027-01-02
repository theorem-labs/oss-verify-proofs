(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarbFast InflateGarb.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInv InflateInvRun InflateInvTab InflateInvDec InfcKit InflateInvFastA InflateInvFastB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvC InfcFast.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Section Call.
  Variables (iv : ivariant) (NI NO WN TOT0 : Z).
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.
  Local Notation pinvc := (pinvc NI NO WN TOT0).

  

  Theorem fast_next_mono_g : forall w, pinvc w -> is_mode (w_s w) = LEN -> fastcond iv (w_r w) = true -> DEBT w ->
    gFAST w = true /\ ir_next (w_r w) <= ir_next (w_r (LOAD (inflate_fast (RESTORE w)))).
  Proof.
    intros w PI Hm FC HD. dworld w. cbn [w_s is_mode] in Hm. unfold fastcond in FC. cbn [w_r ir_have ir_left ir_bits] in FC.
    apply andb_prop in FC as [FC FB8]. apply Z.ltb_lt in FB8.    
    apply andb_prop in FC as [FC FL]. apply andb_prop in FC as [_ FH]. apply Z.leb_le in FH. apply Z.leb_le in FL.
    unfold DEBT in HD. cbn [w_s w_r ir_bits ir_hold ir_next] in HD.
    pinv_open PI. subst f_mode. sinv_triage.
    destruct (dist_tab _ SIr eq_refl) as (extD & TD & HextD). cbn [is_codes is_distcode is_distbits] in TD, HextD.
    destruct (len_tab _ SIr eq_refl) as (extL & TL & HextL). cbn [is_codes is_lencode is_lenbits] in TL, HextL.
    destruct (tab_ok_root _ _ _ _ TL) as (Rl1 & _ & _). destruct (tab_ok_root _ _ _ _ TD) as (Rd1 & _ & _).
    assert (OL : r_out - r_left = r_put) by (destruct Xol as [X|[X1 X2]]; [exact X | exfalso; clear -X2 Klen Kcheck; lia]).
    cbn [w_r ir_next].
    unfold gFAST, ffG, ffx_of', ff0_of', ffuel, RESTORE, inflate_fast. wred.
    rewrite (wrap32_id (r_have - 5)) by lia. rewrite (wrap32_id (r_left - 257)) by lia. rewrite OL. rewrite (wrap32_id r_put) by lia.
    rewrite Z.sub_diag. rewrite ClNO.
    rewrite iterZ_nat.
    match goal with |- context [fast_loopN ?X ?ST NO ?n ?F0] =>
      change (Z.to_nat (8 * r_have + r_left + 80)) with n;
      replace n with (S (Z.to_nat (8 * r_have + r_left + 79))) by liaq;
      set (XX := X); set (S1 := ST)
    end.
    assert (EF : (fun f : ffs => match fast_trip XX S1 f with
                           | FCont f' => if (f_in f' <? x_last XX) && (f_out f' <? x_end XX) then inl f' else inr (f', None)
                           | FBreak f' mode msg => inr (f', Some (mode, msg)) end) = fstep_fn XX S1) by reflexivity.
    rewrite EF. clear EF.
    assert (XL : x_lmask XX = Z.ones f_lenbits) by (unfold XX; cbn [x_lmask]; rewrite zmask_ones by lia; f_equal; lia).
    assert (XD : x_dmask XX = Z.ones f_distbits) by (unfold XX; cbn [x_dmask]; rewrite zmask_ones by lia; f_equal; lia).
    assert (TL1 : tab_ok LENS (fun i => code_at S1 f_lencode i) f_lenbits extL = true).
    { apply (tab_ok_ext LENS (fun i => cat f_codes f_lencode i)); [intros i Hi; unfold S1; rewrite code_at_cat; reflexivity | exact TL]. }
    assert (TD1 : tab_ok DISTS (fun i => code_at S1 f_distcode i) f_distbits extD = true).
    { apply (tab_ok_ext DISTS (fun i => cat f_codes f_distcode i)); [intros i Hi; unfold S1; rewrite code_at_cat; reflexivity | exact TD]. }
    assert (XWL : x_wsize XX <> 0 -> arr_len (x_window XX) = x_wsize XX) by (unfold XX; cbn [x_wsize x_window]; intros; lia).
    destruct (loop_spec XX S1 NI NO NO32 ltac:(unfold XX; cbn [x_input]; exact Cinb) ltac:(unfold XX; cbn [x_window]; exact Swinb)
                ltac:(reflexivity) ltac:(unfold XX; cbn [x_sane]; liaq) ltac:(unfold XX; cbn [x_whave x_wsize]; liaq) ltac:(unfold XX; cbn [x_wnext x_wsize]; liaq)
                XWL ltac:(unfold XX; cbn [x_wsize]; liaq) XL XD extL extD TL1 TD1
                ltac:(unfold XX; cbn [x_last]; liaq) ltac:(unfold XX; cbn [x_end]; liaq)
                (Z.to_nat (8 * r_have + r_left + 79)) r_next r_put r_hold r_bits 0 0 0 (FOut 0) c_outbuf
                ltac:(liaq) ltac:(liaq) ltac:(split; [exact ClNO | exact Coutb]) ltac:(liaq) ltac:(liaq) ltac:(liaq) ltac:(liaq))
      as (h1 & H1 & M1 & L1 & G & P).
    rewrite G. split; [reflexivity|].
    clear TL1 TD1 XWL XL XD G.
    unfold LPOST in P.
    destruct (iterK_nat _ (fstep_fn XX S1) _) as [a'|[f' mm]]; cbn [lres fst snd] in P.
    1: destruct a' as [fi fo fh fb fl fd fop ffr fob]; destruct P as (Bf & OBf & Of & If & Cf & _).
    2: destruct f' as [fi fo fh fb fl fd fop ffr fob]; destruct P as (Bf & OBf & Of & If & Cf & Mf);
       destruct mm as [[md mmsg]|]; [destruct mmsg as [msg|] |].
    all: unfold FB in Bf; cbn [f_in f_out InflateFast.f_hold InflateFast.f_bits f_ob] in Bf, OBf, Of, If, Cf; fred.
    all: unfold LOAD; wred0.
    all: try rewrite (Z.shiftr_div_pow2 fb 3) by liaq; try change (2 ^ 3) with 8;
         pose proof (Z.div_mod fb 8 ltac:(liaq)) as DM; pose proof (Z.mod_pos_bound fb 8 ltac:(liaq)) as MB.
    all: liaq.
  Qed.

  Corollary fast_next_mono : forall w, pinvc w -> is_mode (w_s w) = LEN -> fastcond iv (w_r w) = true -> DEBT w ->
    ir_next (w_r w) <= ir_next (w_r (LOAD (inflate_fast (RESTORE w)))).
  Proof. intros w PI Hm FC HD. exact (proj2 (fast_next_mono_g w PI Hm FC HD)). Qed.
End Call.
