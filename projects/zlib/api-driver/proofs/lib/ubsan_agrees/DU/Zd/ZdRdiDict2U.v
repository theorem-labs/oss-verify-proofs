(*              (Part D, RDI partial un-hold:           /       ,                    's shape rule), DRAFT until srep_def
   r16 is cut: deflateSetDictionary's rdi_core corollary over        's named groups (DU/Zd/ZdRdiU.v), the last of the
   five (Tune, SetHeader, Copy and Prime are in ZdRdiCoreU).
   - rdi_keep / rdi_tune / rdi_blk / rdi_bits: the call writes none of their fields, so they go through ZdRdiDictU's
     frame (dict_rest), over an abstract state;
   - rdi_win / rdi_cty: one invariant on the run (FillWinModel.fw_wf, ins_h below 2^16, high_water at most 2 * w_size,
     and the hash chains when the level is not 0) holds on the loaded state, is kept by fill_window
     (DeflInvFw.fw_loop_facts / fw_high_facts, at any status and level) and by each insert loop (hc_inv_insert_str),
     and gives the fields the call writes;
   - rdi_init: status, pending and sym_next by the frame, wrap restored.
   Premises beyond the call's own refusal checks: the dictionary's elements are bytes (the call reads them from memory)
   and the stream's total_in is a 64-bit value. Model-level, image free. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateInvHash DeflateInvKeep DeflateSetters OverlayFBS FillWinModel DeflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require DeflInvFw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require Import ZdRdiU ZdRdiDictU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdRdiDict2U () := KReplay.lz_vm "#$1FI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib4Init9Datatypes4list!sF/7Numbers7BinNums1Z00C!tmV2DU2Zd6ZdRdiU8rdi_core!tV25Logic3and00I!t3hkeep!srktune!srf7rdi_blk!tekbits!tekcty!sqkwin!uXkinit!zr4!yB%2eq!zNY!|=@<ds_lookaheadK!{r?1!{r];!uX$Dict2U7dd_wkey!u@g>!u@&InvKeep4u16a!v@t7ds_head!t#g6ZIface7arr_len!x<xhash_sizeC56Stdlib6ZArith6BinInt1Z2le!tHt9ds_insert!t%t;ds_strsta!t'v7ds_wrap!u+ucs_total_in!u+xstrm!xQ>t!sB<3pow!~H@2!sD=8positive!sKI3C4!tS&5Lists4List2In!|Zozlength!{8xw!|W$!#@2gFillWinModel5fw_wf!#?D^!#6P2loadI!#6Pt3cty00C!#:,68eq_ind_r!w?t8set!{D%!t$s=cset_avai!}Lx<!t,$next!t+w:!t+$input!|Mn;arr_of_list!zMi<!#=w%!x1\!sy56dd_keyK!#AM:1!v/n3arr!#3Rxindow!t%t>!t%+!#>3$!#9avprev!#6^ymask!}?u!#A=&!t+x=!#BC'hift!x?xmatch_!#A$x8!#C0$_h!v7yigh_water!#5Wv!#6[{;cs!#8f|8cs!#7^l!|R6bits!#6g\!#Q5'k_wbits!#C^F1K!#Wt;1!#EN;=pow_le_mono_r!sM<>pow_pos_nonneg!#Rj74True00!sj<:pow!sf&K!#[F@1I!#Ex&9micromega:ZM!s1';!t#%!vo$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#^4<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool00K!sFA1!t@A=!t@0C!y7<4find!yt@2!yVF8!sJF5!wRI3!xDE!t`G3!v]<6option02!#4gh!#A1w!#?,'!#6_kh!spm!#[$?3div!sC=sub!sC=add!#:EtMIN_MATCH!tF<7div_pos!z6E4!sIE3!t5<Bdiv_lt_upper_bound!v%=mul!t:E5!x=d9!x=$hif!#ZQ34Znat5Nat2Z9i!#;W&C!|a<!#XW%!uF;6of_na!#?kg!#U}16ct_w!#Aoh!#W#2u8a!s}v7ct!#LC[!x&05rw_wl!xqfw_pl_lenK!}2g!#\Z51!trd6rk_wsz!#7Vh!#NWZ!#5^4mask!#CjA!#:H6!#Cj:2!#;fC5Psatz06!sOK!#4^>3Pol!#Gs-!#ec53!t6K2!u|<3nat!sEC1!vBN!#CVI1!|lhsl!#AN?3!t3hms!smhih!#8~D7!x\>N!#AEe5rw_hw!yKK5!sOK7!#7+f!#_I%?!#uU%!#bV^!t%3:AdlerModel;adler_cano!#Tzx!t-$!#j376!#j3$!#Qj75False!#Jp3!#R/-1!s{89!s_$_in!#yysge!#fri8dd_cells".
Local Open Scope Z_scope.

(** a field a key function keeps *)
Lemma dd_key : forall {A} (k : deflate_state -> deflate_state) (f : deflate_state -> A) s s',
  (forall x, f (k x) = f x) -> k s' = k s -> f s' = f s.
Proof. intros A k f s s' H E. rewrite <- (H s'), <- (H s), E. reflexivity. Qed.

(* ===================================================================== *)
(** ** the run, cut into named pieces *)
(* ===================================================================== *)

Definition dd_pre (s : deflate_state) (dictionary : list Z) : deflate_state :=
  set_wrap (if Z.eqb (ds_wrap s) 1
            then set_strm s (cset_adler (ds_strm s) (adler32_upd (cs_adler (ds_strm s)) dictionary))
            else s) 0.

Definition dd_cut (s : deflate_state) (wrap : Z) (dictionary : list Z) : deflate_state * list Z :=
  let dictLength := zlength dictionary in
  if Z.leb (ds_w_size s) dictLength then
    let s := if Z.eqb wrap 0 then
               let s := clear_hash s in
               let s := set_strstart s 0 in
               let s := set_block_start s 0 in
               set_insert s 0
             else s in
    (s, zskipn (dictLength - ds_w_size s) dictionary)
  else (s, dictionary).

Definition dd_load (s : deflate_state) (dict : list Z) : deflate_state :=
  set_strm s (cset_avail_in (cset_next_in (cset_input (ds_strm s) (arr_of_list dict)) 0) (zlength dict)).

Definition dd_fin (o : deflate_state) (saved : cstrm) (wrap : Z) : deflate_state :=
  let s := set_strstart o (ds_strstart o + ds_lookahead o) in
  let s := set_block_start s (ds_strstart s) in
  let s := set_insert s (ds_lookahead s) in
  let s := set_lookahead s 0 in
  let s := set_prev_length s (MIN_MATCH - 1) in
  let s := set_match_length s (MIN_MATCH - 1) in
  let s := set_match_available s 0 in
  let st := ds_strm s in
  let st := cset_input (cset_next_in (cset_avail_in st (cs_avail_in saved)) (cs_next_in saved)) (cs_input saved) in
  let s := set_strm s st in
  set_wrap s wrap.

Lemma dd_run_eq : forall s d, dict_run s d =
  dd_fin (setdict_outer (Z.to_nat (zlength (snd (dd_cut (dd_pre s d) (ds_wrap s) d)) + 2))
            (fill_window (dd_load (fst (dd_cut (dd_pre s d) (ds_wrap s) d)) (snd (dd_cut (dd_pre s d) (ds_wrap s) d)))))
         (ds_strm (fst (dd_cut (dd_pre s d) (ds_wrap s) d))) (ds_wrap s).
Proof.
  intros s d. unfold dict_run, dd_cut, dd_pre, dd_load, dd_fin. cbv zeta.
  destruct (ds_w_size _ <=? zlength d); reflexivity.
Qed.

(* ===================================================================== *)
(** ** the groups the call does not write, through the frame *)
(* ===================================================================== *)

Local Ltac keep_group H := destruct H; constructor; assumption.

Lemma dd_rest_keep : forall s s', dict_rest s' = dict_rest s -> rdi_keep s -> rdi_keep s'.
Proof. intros s s' E K. assert (K0 : rdi_keep (dict_rest s)) by keep_group K. rewrite <- E in K0. keep_group K0. Qed.
Lemma dd_rest_tune : forall s s', dict_rest s' = dict_rest s -> rdi_tune s -> rdi_tune s'.
Proof. intros s s' E T. assert (T0 : rdi_tune (dict_rest s)) by keep_group T. rewrite <- E in T0. keep_group T0. Qed.
Lemma dd_rest_blk : forall s s', dict_rest s' = dict_rest s -> rdi_blk s -> rdi_blk s'.
Proof. intros s s' E B. assert (B0 : rdi_blk (dict_rest s)) by keep_group B. rewrite <- E in B0. keep_group B0. Qed.
Lemma dd_rest_bits : forall s s', dict_rest s' = dict_rest s -> rdi_bits s -> rdi_bits s'.
Proof. intros s s' E B. assert (B0 : rdi_bits (dict_rest s)) by keep_group B. rewrite <- E in B0. keep_group B0. Qed.

(* ===================================================================== *)
(** ** one insert, and the insert loop *)
(* ===================================================================== *)

(** the state without the three fields an insert writes *)
Definition dd_ikey (s : deflate_state) : deflate_state := set_head (set_prev (set_ins_h s 0) arr0) arr0.

Lemma dd_fwz_ikey : forall x, DeflInvFw.fwzap (dd_ikey x) = DeflInvFw.fwzap x.
Proof. intros []; reflexivity. Qed.

Lemma dd_inner_S : forall f s str n, setdict_inner (S f) s str n =
  if negb (n - 1 =? 0) then setdict_inner f (fst (insert_string s str)) (str + 1) (n - 1)
  else (fst (insert_string s str), str + 1).
Proof. reflexivity. Qed.

Lemma dd_ins_fields : forall s str,
  let s' := fst (insert_string s str) in
  let h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) in
  ds_ins_h s' = h /\ ds_prev s' = arr_set (ds_prev s) (Z.land str (ds_w_mask s)) (arr_get (ds_head s) h)
  /\ ds_head s' = arr_set (ds_head s) h (wrap16 str) /\ dd_ikey s' = dd_ikey s.
Proof. intros s str. cbv zeta. destruct s. repeat split; reflexivity. Qed.

Lemma dd_wf_ikey : forall ws hs s s', fw_wf ws hs s -> dd_ikey s' = dd_ikey s ->
  arr_len (ds_prev s') = ws -> arr_len (ds_head s') = hs -> u16a (ds_prev s') -> u16a (ds_head s') ->
  0 <= ds_ins_h s' < 2 ^ 32 -> fw_wf ws hs s'.
Proof.
  intros ws hs s s' HW K Lp Lh Up Uh Ih. unfold u16a in Up, Uh.
  pose proof (dd_key dd_ikey ds_w_size s s' (fun _ => eq_refl) K) as E1.
  pose proof (dd_key dd_ikey ds_window s s' (fun _ => eq_refl) K) as E2.
  pose proof (dd_key dd_ikey ds_window_size s s' (fun _ => eq_refl) K) as E3.
  pose proof (dd_key dd_ikey ds_w_mask s s' (fun _ => eq_refl) K) as E4.
  pose proof (dd_key dd_ikey ds_hash_size s s' (fun _ => eq_refl) K) as E5.
  pose proof (dd_key dd_ikey ds_hash_mask s s' (fun _ => eq_refl) K) as E6.
  pose proof (dd_key dd_ikey ds_hash_shift s s' (fun _ => eq_refl) K) as E7.
  pose proof (dd_key dd_ikey ds_insert s s' (fun _ => eq_refl) K) as E8.
  pose proof (dd_key dd_ikey ds_strstart s s' (fun _ => eq_refl) K) as E9.
  pose proof (dd_key dd_ikey ds_lookahead s s' (fun _ => eq_refl) K) as E10.
  pose proof (dd_key dd_ikey ds_match_start s s' (fun _ => eq_refl) K) as E11.
  pose proof (dd_key dd_ikey ds_high_water s s' (fun _ => eq_refl) K) as E12.
  pose proof (dd_key dd_ikey ds_strm s s' (fun _ => eq_refl) K) as E13.
  pose proof (dd_key dd_ikey ds_wrap s s' (fun _ => eq_refl) K) as E14.
  destruct HW; constructor; rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9, ?E10, ?E11, ?E12, ?E13, ?E14;
    try assumption.
  - intros i Hi. apply Up. lia.
  - intros i Hi. apply Uh. lia.
Qed.

Lemma dd_ins_step : forall ws hs s str, fw_wf ws hs s -> 0 <= ds_ins_h s < 2 ^ 16 -> (exists k, 0 <= k /\ ws = 2 ^ k) ->
  0 <= str -> str + 2 < 2 * ws ->
  let s' := fst (insert_string s str) in
  fw_wf ws hs s' /\ 0 <= ds_ins_h s' < 2 ^ 16 /\ dd_ikey s' = dd_ikey s
  /\ (forall Ins, hc_inv Ins str ws (ds_head s) (ds_prev s) hs ->
      hc_inv (fun q => Ins q \/ q = str) (str + 1) ws (ds_head s') (ds_prev s') hs).
Proof.
  intros ws hs s str HW Ih POW H0 Hb s'. subst s'.
  pose proof (wf_hl _ _ _ HW) as Lh. pose proof (wf_pl _ _ _ HW) as Lp. pose proof (wf_hmask _ _ _ HW) as Hm.
  pose proof (wf_hsr _ _ _ HW) as Hsr. pose proof (wf_wsr _ _ _ HW) as Wsr. pose proof (wf_wmask _ _ _ HW) as Wm.
  assert (P16 : 2 ^ 16 = 65536) by reflexivity.
  assert (Hh : 0 <= update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) < hs).
  { rewrite <- Lh. apply update_hash_lt. rewrite Hm, Lh. lia. }
  assert (Hland : Z.land str (ds_w_mask s) = str mod ws).
  { destruct POW as (k & Hk & Ek). rewrite Wm, Ek. apply land_mask_mod. exact Hk. }
  destruct (dd_ins_fields s str) as (E1 & E2 & E3 & K).
  set (h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))) in *.
  assert (Ih' : 0 <= ds_ins_h (fst (insert_string s str)) < 2 ^ 16).
  { rewrite E1. apply DeflInvFw.update_hash_range16. rewrite Hm. lia. }
  refine (conj _ (conj Ih' (conj K _))).
  - apply (dd_wf_ikey ws hs s _ HW K).
    + rewrite E2, arr_len_set. exact Lp.
    + rewrite E3, arr_len_set. exact Lh.
    + rewrite E2. apply u16a_set; [unfold u16a; rewrite Lp; exact (wf_pb _ _ _ HW) | exact (wf_hb _ _ _ HW h Hh)].
    + rewrite E3. apply u16a_setw. unfold u16a. rewrite Lh. exact (wf_hb _ _ _ HW).
    + assert (P32 : 2 ^ 32 = 4294967296) by reflexivity. lia.
  - intros Ins HC. rewrite E2, E3, Hland.
    apply (hc_inv_insert_str Ins str ws (ds_head s) (ds_prev s) hs h HC Hh H0).
    + apply wrap16_id. lia.
    + rewrite Lp. apply Z.mod_pos_bound. lia.
    + rewrite Lh. lia.
Qed.

(** the insert loop: n inserts from str on, the hash chains' bound growing to str + n *)
Lemma dd_inner : forall f ws hs s str n, fw_wf ws hs s -> 0 <= ds_ins_h s < 2 ^ 16 -> (exists k, 0 <= k /\ ws = 2 ^ k) ->
  Z.of_nat f = n -> 0 <= str -> str + n + 2 <= 2 * ws ->
  let r := setdict_inner f s str n in
  snd r = str + n /\ fw_wf ws hs (fst r) /\ 0 <= ds_ins_h (fst r) < 2 ^ 16 /\ dd_ikey (fst r) = dd_ikey s
  /\ ((exists Ins, hc_inv Ins str ws (ds_head s) (ds_prev s) hs) ->
      exists Ins, hc_inv Ins (str + n) ws (ds_head (fst r)) (ds_prev (fst r)) hs).
Proof.
  induction f as [|f IH]; intros ws hs s str n HW Ih POW Ef Hs Hb r; subst r.
  - cbn in Ef. subst n. cbn [setdict_inner fst snd]. rewrite Z.add_0_r.
    split; [reflexivity|]. split; [exact HW|]. split; [exact Ih|]. split; [reflexivity|]. intros H; exact H.
  - rewrite dd_inner_S. rewrite Nat2Z.inj_succ in Ef.
    destruct (dd_ins_step ws hs s str HW Ih POW Hs ltac:(lia)) as (HW1 & Ih1 & K1 & HC1).
    destruct (Z.eqb_spec (n - 1) 0) as [Z0|Z0]; cbn [negb fst snd].
    + split; [lia|]. split; [exact HW1|]. split; [exact Ih1|]. split; [exact K1|].
      intros [Ins HC]. exists (fun q => Ins q \/ q = str). replace (str + n) with (str + 1) by lia. exact (HC1 Ins HC).
    + destruct (IH ws hs (fst (insert_string s str)) (str + 1) (n - 1) HW1 Ih1 POW ltac:(lia) ltac:(lia) ltac:(lia))
        as (S2 & HW2 & Ih2 & K2 & HC2).
      split; [rewrite S2; lia|]. split; [exact HW2|]. split; [exact Ih2|]. split; [congruence|].
      intros [Ins HC]. replace (str + n) with (str + 1 + (n - 1)) by lia. apply HC2.
      exists (fun q => Ins q \/ q = str). exact (HC1 Ins HC).
Qed.

(* ===================================================================== *)
(** ** fill_window and the outer loop *)
(* ===================================================================== *)

Lemma dd_fw : forall ws hs s, fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> 0 <= ds_ins_h s < 2 ^ 16 ->
  (exists k, 0 <= k /\ ws = 2 ^ k) ->
  let r := fill_window s in
  fw_wf ws hs r /\ 0 <= ds_ins_h r < 2 ^ 16 /\ DeflInvFw.fwzap r = DeflInvFw.fwzap s
  /\ ds_high_water r <= Z.max (ds_high_water s) (2 * ws)
  /\ ((exists Ins, hc_inv Ins (ds_strstart s) ws (ds_head s) (ds_prev s) hs) ->
      exists Ins, hc_inv Ins (ds_strstart r) ws (ds_head r) (ds_prev r) hs).
Proof.
  intros ws hs s HW L Ih POW r. subst r.
  assert (Hm : 0 <= ds_hash_mask s < 2 ^ 16).
  { rewrite (wf_hmask _ _ _ HW). pose proof (wf_hsr _ _ _ HW). assert (P16 : 2 ^ 16 = 65536) by reflexivity. lia. }
  pose proof (wf_look _ _ _ HW) as L0.
  pose proof (DeflInvFw.fw_loop_facts ws hs 263 s HW L Hm Ih POW
    ltac:(unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *; change (Z.of_nat 263) with 263; lia)) as LF.
  cbv zeta in LF. destruct LF as (HW1 & T1 & _ & Ih1 & _ & _).
  pose proof (DeflInvFw.fw_high_facts ws hs _ HW1) as HF. cbv zeta in HF.
  destruct HF as (HW2 & Z2 & HWM2 & S2 & L2 & B2 & M2 & IH2 & IN2 & HD2 & PV2 & SM2 & W2 & WS2 & HS2).
  unfold fill_window. cbv zeta. rewrite (wf_ws _ _ _ HW).
  split; [exact HW2|]. split; [rewrite IH2; exact Ih1|].
  split; [rewrite Z2; exact (DeflInvFw.t_z _ _ T1)|].
  split; [rewrite (DeflInvFw.t_hw _ _ T1) in HWM2; lia|].
  intros HC.
  assert (HC0 : exists Ins, hc_inv Ins (ds_strstart s) (ds_w_size s) (ds_head s) (ds_prev s) (ds_hash_size s))
    by (rewrite (wf_ws _ _ _ HW), (wf_hs _ _ _ HW); exact HC).
  destruct (DeflInvFw.t_hash _ _ T1 HC0) as [Ins HC1].
  exists Ins. rewrite S2, HD2, PV2. rewrite (wf_ws _ _ _ HW1), (wf_hs _ _ _ HW1) in HC1. exact HC1.
Qed.

Lemma dd_wf_ss_la : forall ws hs s ss la, fw_wf ws hs s -> 0 <= la -> ss + la <= 2 * ws -> ds_insert s <= ss ->
  fw_wf ws hs (set_lookahead (set_strstart s ss) la).
Proof.
  intros ws hs s ss la HW H1 H2 H3. pose proof (wf_ins _ _ _ HW) as H4.
  destruct HW; constructor; cbn; try assumption; lia.
Qed.

Lemma dd_outer_S : forall f s, setdict_outer (S f) s =
  if MIN_MATCH <=? ds_lookahead s then
    setdict_outer f (fill_window (set_lookahead
      (set_strstart (fst (setdict_inner (Z.to_nat (ds_lookahead s - (MIN_MATCH - 1))) s (ds_strstart s)
                                        (ds_lookahead s - (MIN_MATCH - 1))))
                    (snd (setdict_inner (Z.to_nat (ds_lookahead s - (MIN_MATCH - 1))) s (ds_strstart s)
                                        (ds_lookahead s - (MIN_MATCH - 1)))))
      (MIN_MATCH - 1)))
  else s.
Proof.
  intros f s. cbn [setdict_outer]. destruct (_ <=? _); [| reflexivity]. cbv zeta.
  destruct (setdict_inner _ _ _ _). reflexivity.
Qed.

Lemma dd_outer : forall f ws hs s, fw_wf ws hs s -> 0 <= ds_ins_h s < 2 ^ 16 -> (exists k, 0 <= k /\ ws = 2 ^ k) ->
  ds_high_water s <= 2 * ws ->
  let r := setdict_outer f s in
  fw_wf ws hs r /\ 0 <= ds_ins_h r < 2 ^ 16 /\ ds_high_water r <= 2 * ws /\ DeflInvFw.fwzap r = DeflInvFw.fwzap s
  /\ ((exists Ins, hc_inv Ins (ds_strstart s) ws (ds_head s) (ds_prev s) hs) ->
      exists Ins, hc_inv Ins (ds_strstart r) ws (ds_head r) (ds_prev r) hs).
Proof.
  induction f as [|f IH]; intros ws hs s HW Ih POW Hhw r; subst r.
  - cbn [setdict_outer].
    split; [exact HW|]. split; [exact Ih|]. split; [exact Hhw|]. split; [reflexivity|]. intros H; exact H.
  - rewrite dd_outer_S. destruct (Z.leb_spec MIN_MATCH (ds_lookahead s)) as [LA|LA]; cbv iota;
      [| split; [exact HW|]; split; [exact Ih|]; split; [exact Hhw|]; split; [reflexivity|]; intros H; exact H].
    assert (M : MIN_MATCH = 3) by reflexivity.
    set (n := ds_lookahead s - (MIN_MATCH - 1)) in *.
    pose proof (wf_ins _ _ _ HW) as Ins0. pose proof (wf_sl _ _ _ HW) as Sl0.
    destruct (dd_inner (Z.to_nat n) ws hs s (ds_strstart s) n HW Ih POW ltac:(unfold n; lia) ltac:(lia)
                ltac:(unfold n; lia)) as (S1 & HW1 & Ih1 & K1 & HC1).
    set (s1 := fst (setdict_inner (Z.to_nat n) s (ds_strstart s) n)) in *.
    rewrite S1.
    assert (Ei : ds_insert s1 = ds_insert s) by exact (dd_key dd_ikey ds_insert s s1 (fun _ => eq_refl) K1).
    assert (Eh : ds_high_water s1 = ds_high_water s) by exact (dd_key dd_ikey ds_high_water s s1 (fun _ => eq_refl) K1).
    assert (HW2 : fw_wf ws hs (set_lookahead (set_strstart s1 (ds_strstart s + n)) (MIN_MATCH - 1))).
    { apply dd_wf_ss_la; [exact HW1 | lia | unfold n; lia | rewrite Ei; lia]. }
    set (s2 := set_lookahead (set_strstart s1 (ds_strstart s + n)) (MIN_MATCH - 1)) in *.
    assert (L2 : ds_lookahead s2 < MIN_LOOKAHEAD).
    { change (ds_lookahead s2) with (MIN_MATCH - 1). unfold MIN_LOOKAHEAD, MAX_MATCH. lia. }
    assert (Ih2 : 0 <= ds_ins_h s2 < 2 ^ 16) by exact Ih1.
    assert (Hw2 : ds_high_water s2 = ds_high_water s) by exact Eh.
    destruct (dd_fw ws hs s2 HW2 L2 Ih2 POW) as (HW3 & Ih3 & Z3 & Hw3 & HC3).
    destruct (IH ws hs (fill_window s2) HW3 Ih3 POW ltac:(lia)) as (HW4 & Ih4 & Hw4 & Z4 & HC4).
    split; [exact HW4|]. split; [exact Ih4|]. split; [exact Hw4|].
    split.
    { rewrite Z4, Z3. unfold s2. rewrite DeflInvFw.fwz_set_lookahead, DeflInvFw.fwz_set_strstart.
      rewrite <- (dd_fwz_ikey s1), K1, dd_fwz_ikey. reflexivity. }
    intros HC0. apply HC4. apply HC3. exact (HC1 HC0).
Qed.

(* ===================================================================== *)
(** ** the loaded state *)
(* ===================================================================== *)

(** the state without the fields the refusal-free prefix of the run writes (head, strstart, block_start, insert, wrap,
    the stream) *)
(*                         (slid      , for       ): 1.4's CLEAR_HASH in that prefix also writes slid, so it is
   zeroed here too *)
Definition dd_wkey (s : deflate_state) : deflate_state :=
  set_slid (set_strm (set_wrap (set_insert (set_block_start (set_strstart (set_head s arr0) 0) 0) 0) 0) cs0) 0.

Local Ltac wk := intros [] *; reflexivity.
Lemma dd_wkey_strm : forall s v, dd_wkey (set_strm s v) = dd_wkey s. Proof. wk. Qed.
Lemma dd_wkey_wrap : forall s v, dd_wkey (set_wrap s v) = dd_wkey s. Proof. wk. Qed.
Lemma dd_wkey_head : forall s v, dd_wkey (set_head s v) = dd_wkey s. Proof. wk. Qed.
Lemma dd_wkey_ss : forall s v, dd_wkey (set_strstart s v) = dd_wkey s. Proof. wk. Qed.
Lemma dd_wkey_bs : forall s v, dd_wkey (set_block_start s v) = dd_wkey s. Proof. wk. Qed.
Lemma dd_wkey_ins : forall s v, dd_wkey (set_insert s v) = dd_wkey s. Proof. wk. Qed.
Lemma dd_wkey_slid : forall s v, dd_wkey (set_slid s v) = dd_wkey s. Proof. wk. Qed.
Lemma dd_wkey_clear_hash : forall s, dd_wkey (clear_hash s) = dd_wkey s.
Proof. intros s. unfold clear_hash. cbv zeta. rewrite dd_wkey_slid, !dd_wkey_head. reflexivity. Qed.

Lemma dd_cells : forall l, (forall x, In x l -> 0 <= x < 256) ->
  forall i, 0 <= i < arr_len (arr_of_list l) -> 0 <= arr_get (arr_of_list l) i < 256.
Proof.
  intros l B i Hi. rewrite arr_len_of_list in Hi. unfold arr_of_list, parr_of_list.
  rewrite (arr_get_upd _ _ _ _ 0).
  destruct ((0 <=? i) && (i <? 0 + zlength l) && arr_inb (arr_make (zlength l) 0) i).
  - apply B. apply nth_In. unfold zlength in Hi. lia.
  - rewrite arr_get_make. lia.
Qed.

Lemma dd_in_zskipn : forall (l : list Z) k x, In x (zskipn k l) -> In x l.
Proof.
  intros l k x H. unfold zskipn in H. revert l H. induction (Z.to_nat k) as [| n IH]; intros l H; [exact H|].
  destruct l as [| a l]; [exact H|]. cbn in H. right. exact (IH l H).
Qed.

Lemma dd_zlength_zskipn : forall (l : list Z) k, 0 <= k <= zlength l -> zlength (zskipn k l) = zlength l - k.
Proof. intros l k Hk. unfold zlength, zskipn in *. rewrite length_skipn. lia. Qed.

Lemma dd_clear_zero : forall s h, arr_len (ds_head s) = ds_hash_size s -> 0 <= h < ds_hash_size s ->
  arr_get (ds_head (clear_hash s)) h = 0.
Proof.
  intros s h L Hh. unfold clear_hash. cbn [ds_head ds_hash_size set_head set_slid]. rewrite arr_get_fill. unfold arr_inb.
  rewrite arr_len_set, L.
  destruct (Z.eq_dec h (ds_hash_size s - 1)) as [E|E].
  - replace ((0 <=? h) && (h <? 0 + Z.max 0 (ds_hash_size s - 1)) && ((0 <=? h) && (h <? ds_hash_size s))) with false
      by (symmetry; rewrite !Bool.andb_false_iff, Z.ltb_ge; left; right; lia).
    rewrite E. unfold NIL. apply arr_get_set_same. rewrite L. lia.
  - replace ((0 <=? h) && (h <? 0 + Z.max 0 (ds_hash_size s - 1)) && ((0 <=? h) && (h <? ds_hash_size s))) with true
      by (symmetry; rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia).
    reflexivity.
Qed.

Lemma dd_pre_facts : forall s d, let P := dd_pre s d in
  dd_wkey P = dd_wkey s /\ ds_wrap P = 0 /\ ds_head P = ds_head s /\ ds_strstart P = ds_strstart s
  /\ ds_insert P = ds_insert s /\ ds_w_size P = ds_w_size s /\ ds_hash_size P = ds_hash_size s
  /\ cs_input (ds_strm P) = cs_input (ds_strm s) /\ cs_total_in (ds_strm P) = cs_total_in (ds_strm s).
Proof.
  intros s d P. subst P. unfold dd_pre.
  destruct (ds_wrap s =? 1); (split; [rewrite dd_wkey_wrap, ?dd_wkey_strm; reflexivity|]); repeat split; reflexivity.
Qed.

Lemma dd_cut_facts : forall P w d, 0 <= ds_w_size P -> arr_len (ds_head P) = ds_hash_size P ->
  let x := fst (dd_cut P w d) in let d' := snd (dd_cut P w d) in
  dd_wkey x = dd_wkey P /\ ds_strm x = ds_strm P /\ ds_wrap x = ds_wrap P /\ arr_len (ds_head x) = arr_len (ds_head P)
  /\ (forall y, In y d' -> In y d) /\ zlength d' <= ds_w_size P
  /\ ((ds_head x = ds_head P /\ ds_strstart x = ds_strstart P /\ ds_insert x = ds_insert P)
      \/ ((forall h, 0 <= h < ds_hash_size P -> arr_get (ds_head x) h = 0) /\ ds_strstart x = 0 /\ ds_insert x = 0)).
Proof.
  intros P w d Hws Lh x d'. subst x d'. unfold dd_cut. cbv zeta.
  destruct (Z.leb_spec (ds_w_size P) (zlength d)) as [LE|GT].
  - destruct (Z.eqb_spec w 0) as [W0|W0]; cbn [fst snd].
    + assert (Ews : ds_w_size (set_insert (set_block_start (set_strstart (clear_hash P) 0) 0) 0) = ds_w_size P)
        by reflexivity.
      rewrite Ews.
      refine (conj _ (conj eq_refl (conj eq_refl (conj _ (conj (dd_in_zskipn d _) (conj _ _)))))).
      * rewrite dd_wkey_ins, dd_wkey_bs, dd_wkey_ss, dd_wkey_clear_hash. reflexivity.
      * unfold clear_hash. cbn [ds_head set_insert set_block_start set_strstart set_head set_slid].
        rewrite arr_len_fill, arr_len_set. reflexivity.
      * rewrite dd_zlength_zskipn; lia.
      * right. split; [| split; reflexivity]. intros h Hh. exact (dd_clear_zero P h Lh Hh).
    + refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj (dd_in_zskipn d _)
                (conj _ (or_introl (conj eq_refl (conj eq_refl eq_refl))))))))).
      rewrite dd_zlength_zskipn; lia.
  - cbn [fst snd].
    refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj (fun y H => H)
              (conj _ (or_introl (conj eq_refl (conj eq_refl eq_refl))))))))).
    lia.
Qed.

(** the window invariant on a loaded state whose fields outside dd_wkey are the call state's *)
Lemma dd_wf_build : forall s x d', rdi_core s -> ds_lookahead s = 0 -> dd_wkey x = dd_wkey s ->
  u16a (ds_head x) -> arr_len (ds_head x) = ds_hash_size s -> 0 <= ds_insert x <= ds_strstart x ->
  ds_strstart x <= ds_strstart s -> ds_wrap x = 0 -> 0 <= cs_total_in (ds_strm x) < 2 ^ 64 ->
  (forall y, In y d' -> 0 <= y < 256) -> zlength d' <= ds_w_size s ->
  fw_wf (ds_w_size s) (ds_hash_size s) (dd_load x d').
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdRdiDict2U ()) [] "#&%vp%1p%2p%3p%4p%5p'2p'3g0000S10Q10g001QS11g0021S12O!s0$Of!s/%3YS13g0044S14f3O1Q!s5$5@S15!s5,6LS16!s5,7WS17!s5,8cS18!s5,9nS19f3!t,$;9S1:f3O1O2!s$'g00<ES1;Q1!s1$_S1<f4!sS$>=S1=O3Q1;!u,%>[S1>f4O1Q1>f5O1O3g00?iS1?g00AAS1@!s<$1Q!ss'BZS1AQ12Q1@f6O1!t:$CmS1Bf7O1O3!tm%EKS1CQ1=g00EgS1D!sB$2Q1CQ!s2%g00GBS1E!s>%!s@&Ef8O1Q1Ef9!sS%!t?&H_S1Ff9O1Q!u/%3Q!t%'J8S1Gg00KUS1Hf:O1O1S1I!t`$LnS1JQ1Ig00MJS1Kg00MgS1Lg00NES1Mg00NjS1N!sZ%OQ1LQ1M!s%4!sE&PO1S1QO1S1RO1S1SO1S1TO1S1UO2S1V!u7%2g00OOS1WQ12f0f;!ty-f1O2S1XQ1Jf1!t8-T!t+%YO1S1ZO2O2S1[pB1000i201ypB1120Q1Cg00OfS1\Q12f;!uT$Q9S1]f=!wD&RTS1^Q1]f>O1Q1Bf>!v~$SmS1_f=f<O2O3!s}%!s+Yf0Q14f5!z8$Q15f6!s0&6!s0+7!s0+8!s0+9!s0%:!y:%!s$'!si&7!si+!s0'7!s0+8!s0+9!s0%:!y;'!sg%;!z:$<!yB%!{0+Q1>!s8%>!yT$3Q1?Q1@!s2$!zy&Q!zt+:!yu%Bf;!zo&!wl%Q1D!s8$!ze';O!zK$;!z`0<!s;%=!z`,Q1Ff=O!z[2Q1GQ1Hf>!xP%`O2Q1JQ1`Q!yC+Q!y>'?O3Q!xe'!x`+Q!x[%?O2Q1]fA!t;%!xQ$BO!xQ$!s,$_fAf@!xLg5!|l%!wW$:!wW+!s0'8!s0+9!s0%:!v`%!x@-6!vK%!s]$!s0'8!s0+9!s0%:!vi'!x4/<O!x43!s8$>!w$$!x4'=!x47>!x4'?!x44?!x4-?!ww%?!x40@!s;%A!x41AO!x49B!x4%a!x4&a!x46C!x4>C!x4%E!x4-FO!x4$!s,$_fEfD!x4g6!zE%!wK$>!wK+!s0'9!s0%:!vV%!x$+7!v?%!sQ$!s0'9!s0%:!vS,!wt'@!wt4!s8$>!vh$!wt'A!wt7B!wt'C!wt4C!wt-C!w_%C!wt0D!s;%E!wt1E!wt:F!wt%b!wt&b!wt6G!wt>G!wt%I!wt-J!wt%!s,$_fIfH!wtg7!z,%!w?$B!w?+!s0$:!vL%!wh&8!v3%!sE$!s0$:!vP'!w\'D!w\4!s8$>!vP$!w\'E!w\7F!w\'G!w\4G!w\-G!wG%G!w\0H!s;%I!w\1I!w\:J!w\%c!w\&c!w\6K!w\>K!w\%M!w\-N!w\%!s,$_fMfL!w\g8!ym%8fF!w8&!uq$:!v+'!w8'H!w84!s8$>!v+$!w8'I!w87J!w8'K!w84K!w8-K!v{%K!w80L!s;%M!w81M!w8:!#@J%d!w8&d!w86O!w8>O!w8%Q!w8-R!w8%!s,$_fQfP!w8c!w>'g00U;!w1%!w;$!vk$:fH!tJ%!s9$!yn$:!s,%!wL'J!wL4!s8$>!vz'!wL$K!wL7L!wL'M!wL4M!wL-M!w7-!wL+!z/$EfO!wL1O!wL:P!wL%e!wL&e!wL6Q!wL>Q!wL%S!wL-T!wL%!s,$_fSfR!{^g9!z0%:!yz%!w#'M!w#4!s8$>!yr$!w#'N!w#7!v<&B!uv$!w#1P!w#-P!vj%P!w#0Q!s;%R!w#1R!w#:S!w#%f!w#&f!w#6T!w#>T!w#%V!t;%_fVfUO2!#M0$VTS1g!un&WO1!s0$;Q1!vN$>fYO1O3i211dpB0121f9Q1>g00W2fWg00XLg00Ykg00[IQ1HfWO1g00\eS1h!t;'=O2!tS&!u$$S1iO!#P=$^<fWQ!s4$6!w@,0!w@%XO1O3S1jeQ1jg00_OS1k!ub$>Q1]fYf1!u2%`\S1l!s>$]!sc&O1O2i221x!t}$2f0O7!v{']f!x0$]!uJ%Q1kg00a6S1m!uH%bES1nfZf2!tX$lQ1mQ1n!s|-!sw&1!sw&mQ1nf2O1Q1nfZ!sw&!tp%g00c`S1of[f3!sr'2Q1o!sr52!tk,o!#RR$of[!sr+!tf&e@S1pf\f4!tf-p!sr53!tf,p!#RF$pf\!tf3fYS1qf]f5!tf-q!sr54!tf,q!#M$$qf]!sr0Q1Bf^f6!sm-B!sm55!sm,B!#M=$Bf^!ta3h4S1rf_f7!sr-r!sr56!sr,r!#MF$rf_!sr3iRS1sf`f8!sr-s!sr57!sr,s!#Md$sf`!uU2<faf9!sm-<!sm58!sm,<!#Jx$<fa!ta3k1S1tfbf:!sr-t!sr59!sr,t!#KD$tfb!sr3lQS1ufcf;!sr-u!sr5:!sr,u!#KY$ufc!sr3mkS1vfdf<!sr-v!sr5;!sr,v!#Ky$vfd!sr%!sZ%=O!#Wh+oJS1wQ1H!#L7&=!sM,!~^$dO2S1x!sW,10fS1y!#PO'Q1x!sW&mQ1hfe!#5o'mg012CS1zQ1Hf?!sQ%!sF%!t-+GQ1Hfg!#5z${!#6N+!s=$@!sX%{!t',@fh!t',!#IB%!s<'!sy+DfiO!#7A,D!#F3$!s<%!sK+Efj!sK/E!#IP&j!sK/Ffk!sK/F!#F6$!s<%!sK+!#Z77!s%%YO1S1|!w^$!s$&S1}O1S1~O1S20!t$,KQ!#[%%RO1S21O2S22Q20!t3H!s%;~!tF/!s$7S23O1S24!tU6SO1S25O2S26Q24!tU`!s%R23!u,C!s$ES27!uJ,VQ27O3Q1g!uX+g013]S28fp!xK%2!#=I&LQ1|O1S29f!wa$Cf0!s:$}O1S2:O2O2i231z!|o$3g0158fpfjO!se,g016BS2;Q1!#B4$2<Q!t4,C!s2&Q1LQ2;!s%&!#`O%2!}-$S2>O2O2g016gS2?!sY$9!w[&28fqO!y-$@!ss&@Q2:!sS$7BS2A!sJ$<!sM&g017iS2B!s;$!x4$CQ1JQ1=Q1OO2S2D!#@/%25O!#?{$=Q26O2!#BR-S2E!#@T&!sY$Fg018QS2Gg018mS2H!t&%f1O3pB0000i242Ha!v:$4S2IQ2FQ2G!t6'!t'/!sF$JQ!tl%1UO2S2KQ!ta+1U!ta+1V!ta3L!s|&!tL%1U!tL,!tF'M!tF0!sh0!sF$N!tF&!|q%O!tF,21!v%,2!tF3P!tF021!tF5Q!uf12!tF3R!#DD2v!x_%SO2S2TQ1JQ2S!t}$S2UQ2DfR!sS0x!sS%!sE$W!tt$!s=$y!s=%X!s_&Yg019QS2Zg01:1S2[O1Q11Q2[!y#$:]S2\Q!#lg$1;;S2]!s3+YS2^g01<=S2_!s;'<hS2`g01=GS2aQ2ag01=gS2bg01>GS2c!#8U$?2S2d!|O$=O2S2eg01?US2fQ!s<&!yQ$gO4g01@<S2hO7g01@\Q!t6&Q2bO2S2ig01A>f0f2Q1lg01B0S2jg01BPS2k!~#%!s6$C0f0f2O2Q2kO3dg01C\!tJ%f1O3O4S2li254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q2Df0i287__arith!s<$8S2mi292H1!xK$9i2:2H!xW%:f1f0O2n20010!s#$12!s/&i2;7__sat65!sl$;i2<!s7&6!s7$<i2=!s7&7!s7$=i2>!s7&8!s7$>i2?!s7&9!s7$?i2@!s7%70!s7$@S2nQ2CQ2EQ2IQ2JQ2KQ2LQ2MQ2NQ2OQ2PQ2QQ!z'%2TQ2UQ1C!~t&xO1O2fRQ2WQ2Yp-0Q12Q2ZQ!y;2D;S2oQ12f!|,$pQ!y;,DYS2q!w~,`Q!y+$Q!y#$E=S2r!sB7Q2^!s=9c!tM$!y:$2<O2g01EaS2sg01FHS2t!xD$NO2S2uO4Q2hO7S2vg01FkS2w!sx7f3O6S2x!yu$GOS2yQ2aO1Q2vO8Q2iQ2l!y#%!xs%!xj%i2A4__x!xS%Ai2B4__p!s4%B!v>&!}i%2<f0O!v0$!s4&1!~;0A!s+$Bf0!#80%|O1Q2>O2!s2&f;O3!ym%!yd%!y^C!yS%!yH%!y=%!y2%!y#%!xt%O5Q!#8?%8fq!t=$Q!y-W!y'$!tz$!y-AQ!xw,Q!xr9Q!xm;x!xpBuQ2s!xv'>O2!x[+zO7Q!x3+z!x3=!x'%!w{2f1!#=Q$!#<<$Q1Cf!u\%!w{<<!wr&!w{~2@O5O4i2C1H!s5$CQ1]fp!|h$H1!#?+$O6!z/'9!sC&!z0%!s2%Q!#?g$!#@U1I;S2{!#>W$!#@U,Z!#@M+20O2O2S2|!#@C'JYS2}fqfk!#@F,Q1QO1S2~Q!ss,C!s2&Q2!#XH$!#?u$1Z!#?u&{frO1O2S3!t9%Q3!t:%!zW'~!sH&!zTK!#;4-wO1O1S3!t+$2Q1JQ31!#;$$33Q2DfS!sS&2XO2S34!#;U+z!s^%5!sS&6Q2m!x,mS37!uBK32Q3!x7%!u|$yO1O2fSQ34Q36!|pt!#6_E~O2!|u$!#6J'38Q2xO7S39!|s+38!|sR!uV%!#5p&S3:!s7&!#5s>{f}!yg&!s2&!#5s~!z?+1Q!x%W!w~$!tz$!x%|!#5sN1!#5s+3;O7S3<!x%,;!#5vZ!~8$S3=!#5y%!x%?~!wx&!x%~!#5y$!s0$CQ1B!#L6%Kc!#4Z$!#5t'1Z!sC&!#5t%!s2$!#5>%!#5t$g01LmS3>g01MJS3?g01MgS3@!y$&g01NDS3AO!#R,$N!sp$3AO2S3B!#6C,=f0O2S3CQ1Jf0Q25O2!#YQ%3S3DQ2}frfl!#6A'!#5F'!#69'r!#693=Q3>Q3?Q!tW%s!#Oo'!#Oi%3E!t_/S3FQ3EO2S3GO!#5Z$G!tR$g01O_Q!sC$!#>/KWQ1JQ2V!#5m%H!t['!tX'zO1Q!tK3IO2fT!sO'5O2S3J!#6f+{O1O!#78&K!{|\!#4',!{mAeQ2sg01P@!xI%PcS3L!|-'!|'$!vF%MO3!#K<&!u>,NO3S3O!|H&!|5P!#5#$!vF'f!vA5P!#5??~!#5?,~!|<y!xnN3H!#R9%!vI%QfTQ3JQ3K!w}5!#P0$!x&,!w`CfQ3M!v}&!v{;Q3Qf0!ussS3RO4g01QF!{s'5Q3R!v1T3Ig01R2S3S!sj%O2S3T!{b$!v>$!{C]<!{CI3OQ2fg01ROS3U!s7$M!#8@&5O2O3!zxX=!uP$PQ3T!#7wB~O!za~!#7w1!#Cj&3B!#5#%B!#6S%eQ1s!#7>%S2!#6T$!#8;+=!sC&!sZ%!s2%!s^&g01T=g01TbS3VQ12fqO2S3WO1!s_%g01UBS3XQ3W!u\%!#E_Osfz!tC-z!tC&!u9'XQ!t@%yO2O1O2f7!s],|!s]-}!s]+!#F_0}!#8?$Y!v#&YQ1V!t&5}!t&&Y!sa/p+01@O1!t2+!s:'A!#79'!znY!#7$D!#Dm-Z!#?b+Z!zYC!zP$CQ1X!zH/f0!u^+p+01BO2O1f?O2!z>%i2D2H!#<Z$D!zJ%!zD?012:!s+$C!zjai2E4cstr!s4$!#d&'\!yo&O2S3[eQ3[g01Ubftf\!z?$W<Q1nftO1!z}$XSfuf]O2Q1?Q1pfu!s=&YnfvfZO!#h_'!$#i$nfv!#?`$SQ1OQ1]!s5%O3g01[5fwf[!sW3pfw!xf%]!s/$3g01\@Q1]fxO1Q1BfxO1fPfNf7Q1g!#{'%!s@$m!sm/!#@c$\!tD,y!#:l$]O3i2F1!#f>$Ff1Q1nfPO1fMO6!#Q%&o!su%!td&f0Q3]O3!sV$3g01]YfxfrO!sN$PO1fL!s_&mQ1p!tV13\!tF'!sd%Ff0Q1p!s[$K!t<,q!t<4?!s]&!#<s+!tM-^a!tM'q!sp$JO6fI!~RT~!v'%^!}v&~!}v&S3_!#S1,!$7=$!}@'!#E[%!s5&!#E^%f;!sz+!}T'2S3`!s}%!{X%!t$'a!~{2!sD&O1S3bO2S3cQ1JQ3!$=z$S3d!tV8D!tV1D!tV,]!t%3D!#3C$S3e!#3F/E!t@%!$,r$S3gQ!#QZ~!#QZ51Z!#QZ1!#M1M0!#M1,h!#[~-!t\V3N!tT13!#<kE!tS$|!w_1!#ad%f!wO'!#5S1!wn%HO1fE!#5K&!#5E~!#5E6!}S'@fw!}S3B!}S0WQ1@!|a$>!}S,r!}S7B!}S<_k!}S'r!sp$H!sp,s!sp$3Df5Q1s!sC$G!sC,D!tj%2Q13Q3C!#w6%E!$=H$!#NK&!sR'E!sR-!{Z&D!#ik$!s5$!s2$f0!s^,fV!$7>%f<O6!$7P%f=!tJ,<!uY'3C!sW%S3i!#VDK^Q3_!tT'<!#30'f;Q3`Q!~P%3cQ3d!sI0!}{$f]Q3eQ3!#Q|%a5S3jQ2[g01aUS3kg01bAS3l!sD%bj!s-%cS!s-%d4!w@&g01dRS3m!s=%e;S3ng01eZS3o!~Z%pO3Q!sE$Q3oO2S3qO3S3rg01f9S3sO!~Y+O3!#?%kug01feS3tQ2e!~A+!#?'O!z%'!$,r$!#?52!vb%HO1fi!|`~!|`B<!y[$F!y[61CQ3@!zz&f0O2Q3]!#VL+u!sU'=Q!s2,!{6,CQ3@!un%!s]/g01gLfxf\O!t+-!t<$<!{]&!#=y'!s5$S3v!#G'T!zy+S3w!#:[+@!#:['x!tI+!s>'!tt%!tH&!#;B,yO2f<!s~0B!s?%z!s~,C!s~+{!#;[5C!#:A$|O2S3}Q1JQ3|!#:L%~!tT0D!tT7E!#39$f^!s|&3fO2S40!#;J/F!#W}+4!w@%!s%'!};$Q3kQ!}1$!|I'n!s%'o!th$42!uG$43!sL042O2S44Q3rO3O3Q!|l9g01hSS45!|8$oQ12f!s\$6f1Q!s;&!#TE$f3!sE&4O2O4O4!}I`!#Y;%t!s+$=O2S47!s4'!#]&%2S48O3Q2sQ!#QR$2g!sG&1M!sG+9O3S4:!~03!#3%XQ2sQ47!srg48Q!#3p7!v/GuQ2e!ul%!uN+O8O!#j=Ci2G4__x!}T%Gi2H4__x!#;I$Hi2I4__x4!s4$IQ!yq/!~<%3f2!zo'f!vu$;!#>}%f!$6Z'f4!#5P%!sW%!{I-f4O2S4<O!$-2/!#UN3G!s+$H!s+$If0!|;&IO1!#69%!s0$]!s0+E!#6M&?fefjO!$$@$8i2J2H!uK%J!#6]$!#6WA!#VDg!s+$C!#=E/<fxO1fZ!s1%!#6s1t!#6s'!#>t$Jf0Q26!#f=,4=g01i1!#6;&t!sg$E!sg,u!sg$!sL$j8!sL'!#4>'u!#?<&J!sP'2!$bK$!#6Z/!#6N,!#6f-!sm-!#6Z'!sp%!#6W'2!t<1!#6B'!sM,AO1!uG&f6!sN0B!sN1C!su5sp!#JM+J!s5,!#WL2u!#62'!st,E!tD,@!su0F!su1GO!#XC7!sA&O1S4>!sU%4>!#WW%!tE1I!tE1I!tE,b!sv3I!#XX5!$_m$4?!#X[{u!#`@$k?S4@!#5l$g01kbS4AQ1RO1!#`B'!#4oB!#Y<,!#Kp93Z!tYFQ!tT'Q4AQ1S!tO-O7S4B!#4gD!{Y$!|2$!yA$X!wV+!#9{$!|O$2!|O+!#3b2f0!wn&MO1f9f:!#az&i2K2H!#5G$K!#36$!#30A!#C/~!#C/1!#3V&u!~W$D!~W,v!#3@51V!#3@-Dg01l@!~r4v!#K0,!sk%3v!~r5!#JO=wQ3x!sv/!~T1!s5'!t[&f<Q3zQ!#A[$3}Q3~!s`3E!s`1E!s`,^Q40Q41!#xY&!#@i344Q!#J}&mG!s-%n!sQ%OO2Q!#JW$q!#@X=!#@>1!s632!s6&46f!s;+O4O4S4E!#@\E!|4]!#@P3!$Gc%!%%7'4F!#@]$G!|L-!#?hC!#V^9!$9W84O6S4H!#@EAG!#W},:O2S4I!t\6!#33kT!#33/O!$+0HG!s+$!$#3'!#TJ/4;!{[$13f3Q1Cf!u;%O2S4JQ13Q!#3Q&!|`'!#@5=!#nc&9!#?y+O2!#@,-v!s0&f?fGO!ty%8!#?}~!#?}>vfPO1fC!#3M+=Q!#V%Y=O2S4K!#U}44K!#Un'!#wWcs!#G=+S4L!#wZ;4K!#wZ/!#SM~!#SM3w!$mm+4MfB!vw,\Q12fvO2S4NQ4=!w%R!#5y'\!#pl%S4O!#?o%O!#?H&!#Z?4!s\0p!#nj$S4P!s_&P!s_'!we&!#6VCQ3p!#6?G4Ef!xJ+!#5pD!#?1-!#4ZO!#4?B!#OU'!#5v&QQ2sQ!#4D7!#OX\Q!#Ag2!#@D$!#4<X3CQ4JQ1Cf2f3!#=9,f3O2S4RQ1Jf3!#@Z8!#45FH!#45,HO1!y',FO2S4SfCfFf`O6!|F~!|F@y!|F-TfA!#4?-1!#\6,!sM$Q!#Ga&!#D-$z!s:-S4U!#e314N!sg+!$5-&4VQ!sM2mQ1hfvO!#gr$!sQ&!|{&w!#8T$WQ3\!sY&F!t$34Wf0!su+!#6:R!t:%!~,$4O!#e>9!sJ&PO2!s'$!#e?,!#J@?!#V/EeQ2u!#V/$!#n|,!#H@CCQ4V!ui%!#Gm%4SO1!yP~!yP@!ta%!x,$O2g01nY!s1$6!y/&!yj&Xf@O6Q!yq&!#7@/31Q4DfSQ1ef?!z5,F!#l,6O!#Gu-Y!z`,4Y!#7vS4KQ2!}0$Z!#;y5Z!#;yL!#5r9L!#<;Gg!#5b,!#<::Z!#<:~!#<:@!wJ$fTO6Q1FfPO1f;!wf7!#jy&!#qr%3g0204g021OQ1HfR!xm%[O1S4\!#6%&!x/%]!x/-]!$#N&=!so02iS4^Q!#45+2p-0f0Q2Gg023ES4_Q4_n011230003!u^&!s'$i2L1e!t8$LS4`g023bS4a!#va'0O6Q4_g024>S4bQ4\!|]%212Ci2M1X!s`$M!uySOO!%&_,4[!#>#%[!#F4%S4c!uw1d!uw-d!uw-OO3Q!um+4`Q4aQ1O!u%&Q4bQ4c!t|,!twD!$'R/!#QT/!#lR'zO1O!%@B+CQ1=g024]Q12f2f1O3S4eO2S4f!uD$eQ!%Md%4g!uD%i2N1ipB112N!t[$F!t53]O2O2f5f!$T>Pf7O2S4hQ1Jf7Q3y!#<~-8O2S4iQ1Jf8!$/7'p!#]Y&O!#]q,f9O2S4jQ1Jf:!#lA/DO1O!#]s5E!#:a$k!#]#+EO!#mm%4l!tN,<O2S4mQ1Jf<!tN0F!tN+A!s}0G!s}%n!s},H!s}+oQ!#^%4H!|B%pO2S4q!w;$p!#mq%r!tS,@O2S4sQ1Jf@!tS0J!tS+c!zG'?O2S4t!#^$/K!#nn,u!|i%Q!#EP53Q3r!#EE3S4v!#EH2!s+-!#n,23O2S4wO4!#Tc-!#Ev-S4x!#_:d!#m{6M!$LN+!wF%yO3S4z!#_HU!#m[V9Q3tQ!t<6!#T/_9!#`+,{!#FfQH!xT,!~\,f!~U&X!#4r%3Q4<!#4r$!#Fn%f4!~J%|!#m6Ff0!|m&NO1!zR0NO1O2fDf9f:fF!#Fb/!#`n~!#`nWO2i2O2Hi!sr$O!s+$N!$:-2!$9M/!#a#0!#6K'!vb$!#60&!$d7%4}!vX-!#6'8!$;[&O2f4!#6/L!#5}&!#{|,!s=$!#5z0p!#5z2!#5p&!#5j,!s]$kQ!#5D$!#5:1p!#5:24nQ!#4n$4qQ!#4I$!#4?1p!#4?24tQ!#3u-!#3O-!~dg4y!~<~!~<5!t<4!}Kcf!}C1f4O3Q!}1IS4~!}47p!}43E!}4~!}4h!}-1!$Bx0!$9$/!|E1B!}-+!|sGB!|s+Z!|sVB!|s?@!sC+!|s3B!|sH!sf$E!|sO!sX$I!|sI!#=D-w!#=$:!}?f!#<t%PO2S50!}J~!}J4!t<5!}JV!|Z%B!|Z2!w-$M!|Z-l!|Z~!|Zv!$B#0!#Yh/!|+1AQ!%&b$!|]%g!|]5g0260fvfRO2Q!#U/$OOi2P2P!v}%Pi2Q2W!s2%Qi2R2UP!s2$Ri2S2UW!s2$Si2T2Zd!s2$Ti2U3HS!$z:$Ui2V3HSR!s3$Vi2W3W!s3&Wi2X3P6!$Zr$Xi2Y3P3!#Ls$Yi2Z3P1!wT%Zi2[3WrL!s3$[i2\3Ss!s3%\i2]4In!s4&]i2^3Hd!s3%^i2_3Ti!s3%_i2`3In!%1+$`i2a2Ai!s2$ai2b2N!s2%bi2c3Fhw!s3$ci2d3Fi!%19$di2e3Fms!s3$ei2f5Flook!s5$fi2g4Fhs!sP%gi2h3Fhm!s3$hi2i3Fh!s]%ii2j3Fw!s@%ji2k5Fprev!s5$ki2l4Fwsz!s4$li2m4Fwin!s4$mi2n3Fw!sk%ni2o2K!uJ%oi2p1!s1%pi2q2L!%S^$qi2r2DB!s2$ri2s2T!#A/$si2t2Wr!s2$ti2u3Hss!s3$ui2v4Hin!s4%vi2w2Lh!s2$wi2x2U!s2%xi2y2KW!s2$yi2z2L!{>%zi2{3_!$YU%{i2|1!sJ%|!{P21!{v2Ci2}1!#RI$}f0O1i2~6rc_ctyn1!sX+1112~!sU%!suD303_!%5y$30!sSE13_!%6B$31!sSE22_H!sR$2!sRE31K!sQ$3!sQE42d'!sR$!$%N$2i351!wK$35o").
Qed.

Lemma dd_load_facts : forall s d, rdi_core s -> ds_lookahead s = 0 -> 0 <= cs_total_in (ds_strm s) < 2 ^ 64 ->
  (forall x, In x d -> 0 <= x < 256) ->
  let c := dd_cut (dd_pre s d) (ds_wrap s) d in
  let L := dd_load (fst c) (snd c) in
  fw_wf (ds_w_size s) (ds_hash_size s) L /\ 0 <= ds_ins_h L < 2 ^ 16 /\ ds_high_water L <= 2 * ds_w_size s
  /\ ds_lookahead L = 0
  /\ (ds_level s <> 0 -> exists Ins, hc_inv Ins (ds_strstart L) (ds_w_size s) (ds_head L) (ds_prev L) (ds_hash_size s))
  /\ cs_input (ds_strm (fst c)) = cs_input (ds_strm s).
Proof.
  intros s d R L0 Ti DB c L. subst c L.
  pose proof R as (K & _ & _ & _ & [C] & W & _).
  destruct (dd_pre_facts s d) as (PK & PW & PH & PS & PI & PWS & PHS & PIN & PTI).
  set (P := dd_pre s d) in *.
  assert (Hws0 : 0 <= ds_w_size P) by (rewrite PWS, (rk_wsize _ K); apply Z.pow_nonneg; lia).
  assert (Lh0 : arr_len (ds_head P) = ds_hash_size P) by (rewrite PH, PHS; exact (rw_hl _ W)).
  destruct (dd_cut_facts P (ds_wrap s) d Hws0 Lh0) as (CK & CS & CW & CL & CIN & CLEN & CASE).
  set (x := fst (dd_cut P (ds_wrap s) d)) in *.
  set (d' := snd (dd_cut P (ds_wrap s) d)) in *.
  rewrite PH, PS, PI, PHS in CASE. rewrite PH, (rw_hl _ W) in CL. rewrite PWS in CLEN.
  assert (KX : dd_wkey x = dd_wkey s) by (rewrite CK; exact PK).
  assert (KL : dd_wkey (dd_load x d') = dd_wkey s) by (unfold dd_load; rewrite dd_wkey_strm; exact KX).
  assert (Uh : u16a (ds_head x)).
  { destruct CASE as [(H1 & _ & _) | (H1 & _ & _)].
    - rewrite H1. exact (ct_head _ C).
    - intros i Hi. rewrite CL in Hi. rewrite (H1 i Hi). lia. }
  assert (Hins : 0 <= ds_insert x <= ds_strstart x /\ ds_strstart x <= ds_strstart s).
  { pose proof (rw_ins _ W). pose proof (rw_str _ W).
    destruct CASE as [(_ & H2 & H3) | (_ & H2 & H3)]; rewrite H2, H3; lia. }
  assert (Tx : 0 <= cs_total_in (ds_strm x) < 2 ^ 64) by (rewrite CS, PTI; exact Ti).
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - apply (dd_wf_build s x d' R L0 KX Uh CL (proj1 Hins) (proj2 Hins) ltac:(rewrite CW; exact PW) Tx
             (fun y H => DB y (CIN y H)) CLEN).
  - rewrite (dd_key dd_wkey ds_ins_h s _ (fun _ => eq_refl) KL). pose proof (rw_ih _ W). lia.
  - rewrite (dd_key dd_wkey ds_high_water s _ (fun _ => eq_refl) KL). pose proof (rw_hw _ W). lia.
  - rewrite (dd_key dd_wkey ds_lookahead s _ (fun _ => eq_refl) KL). exact L0.
  - intros Lv.
    rewrite (dd_key dd_wkey ds_prev s _ (fun _ => eq_refl) KL).
    change (ds_strstart (dd_load x d')) with (ds_strstart x). change (ds_head (dd_load x d')) with (ds_head x).
    destruct CASE as [(H1 & H2 & _) | (H1 & H2 & _)].
    + rewrite H1, H2. destruct (rw_hash _ W Lv) as [Ins HC]. exists Ins. rewrite Z.add_0_r in HC. exact HC.
    + exists (fun _ => False). apply hc_inv_empty. exact H1.
  - rewrite CS. exact PIN.
Qed.

(* ===================================================================== *)
(** ** the written fields, over an abstract outer-loop result *)
(* ===================================================================== *)

Lemma dd_fin_win : forall s o sv r, rdi_win s -> fw_wf (ds_w_size s) (ds_hash_size s) o -> 0 <= ds_ins_h o < 2 ^ 16 ->
  ds_high_water o <= 2 * ds_w_size s ->
  (ds_level s <> 0 -> exists Ins, hc_inv Ins (ds_strstart o) (ds_w_size s) (ds_head o) (ds_prev o) (ds_hash_size s)) ->
  r = dd_fin o sv (ds_wrap s) -> dict_rest r = dict_rest s -> rdi_win r.
Proof.
  intros s o sv r W HW Ih Hw HC Er E.
  pose proof (dd_key dict_rest ds_status s r (fun _ => eq_refl) E) as Fst.
  pose proof (dd_key dict_rest ds_level s r (fun _ => eq_refl) E) as Flv.
  pose proof (dd_key dict_rest ds_sym_next s r (fun _ => eq_refl) E) as Fsn.
  pose proof (dd_key dict_rest ds_w_size s r (fun _ => eq_refl) E) as Fws.
  pose proof (dd_key dict_rest ds_hash_size s r (fun _ => eq_refl) E) as Fhs.
  assert (R1 : ds_strstart r = ds_strstart o + ds_lookahead o) by (rewrite Er; reflexivity).
  assert (R2 : ds_lookahead r = 0) by (rewrite Er; reflexivity).
  assert (R3 : ds_insert r = ds_lookahead o) by (rewrite Er; reflexivity).
  assert (R4 : ds_block_start r = ds_strstart o + ds_lookahead o) by (rewrite Er; reflexivity).
  assert (R5 : ds_high_water r = ds_high_water o) by (rewrite Er; reflexivity).
  assert (R6 : ds_ins_h r = ds_ins_h o) by (rewrite Er; reflexivity).
  assert (R7 : ds_match_start r = ds_match_start o) by (rewrite Er; reflexivity).
  assert (R8 : ds_match_length r = MIN_MATCH - 1) by (rewrite Er; reflexivity).
  assert (R9 : ds_prev_length r = MIN_MATCH - 1) by (rewrite Er; reflexivity).
  assert (R10 : ds_match_available r = 0) by (rewrite Er; reflexivity).
  assert (R11 : ds_wrap r = ds_wrap s) by (rewrite Er; reflexivity).
  assert (R12 : ds_window r = ds_window o) by (rewrite Er; reflexivity).
  assert (R13 : ds_prev r = ds_prev o) by (rewrite Er; reflexivity).
  assert (R14 : ds_head r = ds_head o) by (rewrite Er; reflexivity).
  pose proof (wf_ins _ _ _ HW) as Oins. pose proof (wf_look _ _ _ HW) as Olook. pose proof (wf_sl _ _ _ HW) as Osl.
  pose proof (wf_ms _ _ _ HW) as Oms. pose proof (wf_wl _ _ _ HW) as Owl. pose proof (wf_pl _ _ _ HW) as Opl.
  pose proof (wf_hl _ _ _ HW) as Ohl. pose proof (wf_hw _ _ _ HW) as Ohw.
  assert (M : MIN_MATCH = 3) by reflexivity. assert (MX : MAX_MATCH = 258) by reflexivity.
  clear Er.
  constructor.
  - rewrite R1. lia.
  - rewrite R2. lia.
  - rewrite R1, R2, Fws. lia.
  - rewrite R3, R1. lia.
  - rewrite R4, R1. lia.
  - rewrite R5, Fws. lia.
  - rewrite R6. exact Ih.
  - rewrite R7. exact Oms.
  - rewrite R8. lia.
  - rewrite R9. lia.
  - left. exact R10.
  - rewrite R10. intros X. discriminate X.
  - intros _ _. rewrite R8. lia.
  - intros _ _. right. exact R9.
  - intros _ _ X. rewrite R8 in X. lia.
  - intros _ _. rewrite R8. lia.
  - intros Lv. rewrite Flv in Lv. destruct (HC Lv) as [Ins H]. unfold dhashb. exists Ins.
    rewrite R1, R14, R13, Fws, Fhs. apply (hc_inv_str_le Ins (ds_strstart o)); [exact H | lia].
  - intros _. exact R2.
  - rewrite R10. intros X. exfalso. apply X. reflexivity.
  - rewrite Fst, R11. exact (rw_gz _ W).
  - rewrite Fst, R11, R2. intros X. split; [exact (proj1 (rw_negwrap _ W X)) | reflexivity].
  - rewrite Fst, R11. exact (rw_initw _ W).
  - rewrite Fst, R2, Fsn. intros X. split; [reflexivity | exact (proj2 (rw_finlook _ W X))].
  - rewrite R12, Fws. exact Owl.
  - rewrite R13, Fws. exact Opl.
  - rewrite R14, Fhs. exact Ohl.
  - rewrite R11. exact (rw_wrap _ W).
Qed.

Lemma dd_fin_cty : forall s o sv r, cty s -> fw_wf (ds_w_size s) (ds_hash_size s) o ->
  r = dd_fin o sv (ds_wrap s) -> dict_rest r = dict_rest s -> cs_input sv = cs_input (ds_strm s) -> cty r.
Proof.
  intros s o sv r C HW Er E Ein.
  pose proof (dd_key dict_rest ds_dyn_ltree_fc s r (fun _ => eq_refl) E) as F1.
  pose proof (dd_key dict_rest ds_dyn_ltree_dl s r (fun _ => eq_refl) E) as F2.
  pose proof (dd_key dict_rest ds_dyn_dtree_fc s r (fun _ => eq_refl) E) as F3.
  pose proof (dd_key dict_rest ds_dyn_dtree_dl s r (fun _ => eq_refl) E) as F4.
  pose proof (dd_key dict_rest ds_bl_tree_fc s r (fun _ => eq_refl) E) as F5.
  pose proof (dd_key dict_rest ds_bl_tree_dl s r (fun _ => eq_refl) E) as F6.
  pose proof (dd_key dict_rest ds_bl_count s r (fun _ => eq_refl) E) as F7.
  pose proof (dd_key dict_rest ds_depth s r (fun _ => eq_refl) E) as F8.
  pose proof (dd_key dict_rest ds_pending_buf s r (fun _ => eq_refl) E) as F9.
  assert (Rw : ds_window r = ds_window o) by (rewrite Er; reflexivity).
  assert (Rp : ds_prev r = ds_prev o) by (rewrite Er; reflexivity).
  assert (Rh : ds_head r = ds_head o) by (rewrite Er; reflexivity).
  assert (Ri : cs_input (ds_strm r) = cs_input sv) by (rewrite Er; reflexivity).
  assert (UW : u8a (ds_window o)) by (unfold u8a; rewrite (wf_wl _ _ _ HW); exact (wf_wb _ _ _ HW)).
  assert (UP : u16a (ds_prev o)) by (unfold u16a; rewrite (wf_pl _ _ _ HW); exact (wf_pb _ _ _ HW)).
  assert (UH : u16a (ds_head o)) by (unfold u16a; rewrite (wf_hl _ _ _ HW); exact (wf_hb _ _ _ HW)).
  clear Er.
  destruct C; constructor; rewrite ?F1, ?F2, ?F3, ?F4, ?F5, ?F6, ?F7, ?F8, ?F9, ?Rw, ?Rp, ?Rh, ?Ri, ?Ein; assumption.
Qed.

Lemma dd_fin_init : forall s o sv r, rdi_init s -> r = dd_fin o sv (ds_wrap s) -> dict_rest r = dict_rest s ->
  rdi_init r.
Proof.
  intros s o sv r [I] Er E. constructor. unfold init_ok in *.
  rewrite (dd_key dict_rest ds_status s r (fun _ => eq_refl) E), (dd_key dict_rest ds_pending s r (fun _ => eq_refl) E),
    (dd_key dict_rest ds_sym_next s r (fun _ => eq_refl) E).
  assert (Rw : ds_wrap r = ds_wrap s) by (rewrite Er; reflexivity). rewrite Rw. exact I.
Qed.

(* ===================================================================== *)
(** ** deflateSetDictionary *)
(* ===================================================================== *)

(** the run on the call state (its stream the call's) *)
Theorem rdi_core_dict : forall s d, rdi_core s -> ds_lookahead s = 0 -> 0 <= cs_total_in (ds_strm s) < 2 ^ 64 ->
  (forall x, In x d -> 0 <= x < 256) -> rdi_core (dict_run s d).
Proof.
  intros s d R L0 Ti DB.
  pose proof R as (K & T & B & BI & [C] & W & I).
  pose proof (dict_rest_run s d) as E.
  destruct (dd_load_facts s d R L0 Ti DB) as (HW0 & Ih0 & Hw0 & La0 & HC0 & In0).
  assert (POW : exists k, 0 <= k /\ ds_w_size s = 2 ^ k)
    by (exists (ds_w_bits s); split; [pose proof (rk_wbits _ K); lia | exact (rk_wsize _ K)]).
  set (c := dd_cut (dd_pre s d) (ds_wrap s) d) in *.
  set (L := dd_load (fst c) (snd c)) in *.
  destruct (dd_fw (ds_w_size s) (ds_hash_size s) L HW0 ltac:(rewrite La0; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia)
              Ih0 POW) as (HW1 & Ih1 & _ & Hw1 & HC1).
  set (F := fill_window L) in *.
  destruct (dd_outer (Z.to_nat (zlength (snd c) + 2)) (ds_w_size s) (ds_hash_size s) F HW1 Ih1 POW ltac:(lia))
    as (HW2 & Ih2 & Hw2 & _ & HC2).
  set (o := setdict_outer (Z.to_nat (zlength (snd c) + 2)) F) in *.
  assert (Er : dict_run s d = dd_fin o (ds_strm (fst c)) (ds_wrap s)) by exact (dd_run_eq s d).
  assert (HCo : ds_level s <> 0 ->
                exists Ins, hc_inv Ins (ds_strstart o) (ds_w_size s) (ds_head o) (ds_prev o) (ds_hash_size s))
    by (intros Lv; exact (HC2 (HC1 (HC0 Lv)))).
  set (r := dict_run s d) in *.
  unfold rdi_core. refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
  - exact (dd_rest_keep s r E K).
  - exact (dd_rest_tune s r E T).
  - exact (dd_rest_blk s r E B).
  - exact (dd_rest_bits s r E BI).
  - constructor. exact (dd_fin_cty s o (ds_strm (fst c)) r C HW2 Er E In0).
  - exact (dd_fin_win s o (ds_strm (fst c)) r W HW2 Ih2 Hw2 HCo Er E).
  - exact (dd_fin_init s o (ds_strm (fst c)) r I Er E).
Qed.

(** the call state from the driver's: the stream replaced by the call's *)
Lemma rdi_core_strm : forall s st, rdi_core s -> u8a (cs_input st) -> rdi_core (set_strm s st).
Proof.
  intros s st (K & T & B & BI & [C] & W & I) U.
  unfold rdi_core. refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
  - keep_group K.
  - keep_group T.
  - keep_group B.
  - keep_group BI.
  - constructor. destruct C; constructor; assumption.
  - keep_group W.
  - keep_group I.
Qed.

Corollary rdi_core_dict_m : forall s zc dictionary, rdi_core (set_strm s (cstrm_of_call zc)) ->
  (forall x, In x dictionary -> 0 <= x < 256) -> 0 <= zs_total_in (zc_strm zc) < 2 ^ 64 ->
  rdi_core (fst (deflateSetDictionary_m s zc dictionary)).
Proof.
  intros s zc dictionary R DB Ti. destruct (deflateSetDictionary_m s zc dictionary) as [s' zr] eqn:E. cbn [fst].
  destruct (dict_cases s zc dictionary s' zr E) as [(-> & _) | (_ & _ & _ & L0 & -> & _)]; [exact R|].
  exact (rdi_core_dict _ dictionary R L0 Ti DB).
Qed.
