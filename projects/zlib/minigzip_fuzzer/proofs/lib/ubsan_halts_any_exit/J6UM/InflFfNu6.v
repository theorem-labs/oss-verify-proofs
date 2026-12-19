(* pc-inflate U5 P4c/P5 port, 2026-11-04: the J6U (minigzip-ubsan) twin of InflFfNu6p.v (md5 5125452f), made by          's
   token map, then fixed by hand where the build says so. *)
(* g-residue (HNE-2 plain P4c, pc-inflate's route (B) 18:54Z, 2026-11-02): the plain twin of             's
   J6A/InflFfNu6a (zd/a7k, green on env78 as a7k12n). LEN's fast path calls inflate_fast's contract (J6S/IfSpec, through
   J6P/IfSpec6p) at the PLAIN record w0 of NU (w = wpad w0), with base I0 + 4, where J6P's cells4 is exactly the
   contract's ifp_in; the walks of inflate_fast are not touched.
   - ffok_pinv:             's, word for word (image-free): J6S/InfcFfOk.ffokc over pinv instead of pinvc, DEBT from
     binv by spec/zmodel/InflateNoUnder.debt_LEN;
   - fpost_pad6p: the contract's post (J6S/IfSpec.FPOST) at the plain record and base I0 + 4 is the post at the padded
     record and base I0, for the padded result (InflatePad.inflate_fast_pad turns that into inflate_fast of the padded
     record). *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require InffastCtx.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import InffastSafe InffastFfOk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarbFast InflateGarb.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateInv InflateInvRun InflateInvTab InflateInvDec
  InflateInvFastA InflateInvFastB InfcFast.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateInvC InflatePad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateNoUnder.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import IfSpec.   (* pc-inflate U5: J6U's FPOST (frame + 160) *)
(* last, so that pinv_open is the pinv one (InfcKit's opens pinvc's bcnt) *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateInvKit.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem ffok_pinv : forall (NI NO WN TOT0 : Z) s c r ob,
  pinv NI NO WN TOT0 (mkW s c r) -> is_mode s = LEN -> 6 <= ir_have r -> 258 <= ir_left r ->
  arr_len ob = NO -> (forall i, 0 <= i < ir_put r -> arr_get ob i = arr_get (ic_outbuf c) i) ->
  (forall i, 0 <= i < NO -> 0 <= arr_get ob i < 256) ->
  ff_ok (iset_bits (iset_hold s (ir_hold r)) (ir_bits r))
        (icset_outbuf (icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c (ir_put r)) (ir_left r)) (ir_next r)) (ir_have r)) ob) r = true.
Proof.
  intros NI NO WN TOT0 s c r ob PI Hm FH FL HobL Hagree Hobb.
  pose proof PI as ([NI32 NO32] & _).
  assert (HD : DEBT (mkW s c r)) by (eapply InflateNoUnder.debt_LEN; eassumption).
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

Lemma arr_len_pad4p : forall a, arr_len (arr_pad4 a) = arr_len a + 4.
Proof. intros a. unfold arr_pad4. apply arr_len_init. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(** the post at the plain record and base I0 + 4 is the post at the padded record and base I0 *)
Lemma fpost_pad6p : forall segs LFX DFX MSGA mem sp c0 r0 ZP S I0 P0 WB m' w',
  FPOST segs LFX DFX MSGA mem sp c0 r0 ZP S (I0 + 4) P0 WB m' w' ->
  FPOST segs LFX DFX MSGA mem sp (padc c0) (padr r0) ZP S I0 P0 WB m' (wpad w').
Proof.
  intros segs LFX DFX MSGA mem sp c0 r0 ZP S I0 P0 WB m' [s' c' r'] H.
  unfold FPOST in *. rewrite wpad_eq. cbv zeta in *. cbn [w_s w_c w_r] in *.
  destruct H as (Hr & Hin & Htot & Hlen & Hb & Hcl & Hz0 & Hz8 & Hz24 & Hz32 & Hsc & Hmsg & Hag & Hgr & Hnin & Hnout
                 & Hh & Hbt).
  subst r'.
  destruct c0 as [i0 n0 a0 o0 no0 ao0 ti0 to0 ad0 dt0 ms0], c' as [i1 n1 a1 o1 no1 ao1 ti1 to1 ad1 dt1 ms1].
  cbv beta iota zeta delta [padc icset_next_in icset_input] in *.
  cbn [ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler
       ic_data_type ic_msg] in *.
  subst i1.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Htot|]. split; [exact Hlen|]. split; [exact Hb|].
  split; [exact Hcl|]. split; [replace (I0 + (n1 + 4)) with (I0 + 4 + n1) by lia; exact Hz0|].
  split; [exact Hz8|]. split; [exact Hz24|]. split; [exact Hz32|]. split; [exact Hsc|]. split; [exact Hmsg|].
  split; [exact Hag|]. split; [exact Hgr|]. split; [rewrite arr_len_pad4p; lia|]. exact (conj Hnout (conj Hh Hbt)).
Qed.
End FXG.
