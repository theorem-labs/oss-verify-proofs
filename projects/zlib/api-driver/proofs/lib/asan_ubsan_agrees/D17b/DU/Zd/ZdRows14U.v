(*        (          ; the team     's        on TEAM-BOARD       ): the TWIN-LIFT ROWS of the three calls zlib 1.4
   changed, at the model level and with NO walk imported: deflateResetKeep / deflateReset / deflatePrime in their 1.4
   forms spec/zmodel/Api14's deflateResetKeep14_m / deflateReset14_m / deflatePrime14_m.
   - the DEQ congruence rows (DU/Zd/ZdDeqResetU's deq_resetkeep_core / deq_reset_core / deq_prime_core, restated and
     proved over the 1.4 rows): the cores take their single-state facts as premises on the first state, the `_tl` /
     `_ok` forms take them from the twin (s3's Section hypotheses DEQ_RK14 / DEQ_R14 in                  /
     ZdReset2A4 are discharged from the cores; ZdLiftU's rows from the `_ok` forms);
   - the RS rows (ZdLiftU's RS_resetkeep / RS_reset / RS_prime): the model triple dsk_ranges4 / dsk_legal / dsk_sym
     of the new model state, over ZdRdiStmtU.rdi_r4 (the triple word for word, so the rows are convertible with
     ZdRepU's, ZdRepP's and ZdRepA's forms).
   The 1.3.1 rows stay where they are for their other citers. Model facts only: spec/zmodel, ZdDeqU, ZdDeqBaseU,
   ZdDeqResetU (the 1.3.1 lemmas the proofs reuse), ZdRdiStmtU. NEW.

   What 1.4 changes in the rows (read in Api14):
   - deflateResetKeep14 = 1.3.1's deflateResetKeep, then gzhead := 0, matches := the old matches at level 0 (else 0),
     block_start := strstart mod 2^32, lookahead := 0, match_length := prev_length := MIN_MATCH - 1,
     match_available := 0 ([resetkeep14_eq]). So the level-0 hash clause HZ needs no guard premise at 1.4 (matches
     is kept), and `block_start <= strstart` needs 0 <= strstart (the mod);
   - lm_init14 = lm_init with matches := 0 after CLEAR_HASH;
   - deflatePrime14_m moves the pending bytes to the buffer's start first (the identity when pending_out = 0, which
     the row's guard pending = 0 and DEQs give) and tests the room against pending_buf_size. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters DeflateApi2 TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqLz DeflateDeqCore DeflateDeqSend
  DeflateDeqFbo DeflateDeqLz2 DeflateDeqTrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiStmtU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqBaseU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeqResetU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdRows14U () := KReplay.lz_vm "##vcI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4k:!t4&Deq4DRELI47Corelib4Init5Logic2eq00!s@,7Numbers7BinNums1Z!t_n6ZIface7arr_lenC!vmx7ds_head!t+y<ds_hash_size!t1\2DU2Zd:ZdDeqBaseU8core_eqsK!wP?1!x083and!wkn!ue08ds_level!t,y:ds_matches!t/y9ds_w!wra!t-@;ds_strstart!t0l5Api149lm_init14C56Stdlib6ZArith6BinInt1Z2le!sB>t!}nxget!{]mDset_windo!wk%_relh!uI<3mul!|-@2!sD=8positive!sKI3!yEy?!uf2!vhm?clear!#4I$!vc$!#9;u5DREL!t$m9!t$&Lz:!u3,C!#5868eq_ind_r!#5V19Datatypes4pro!#5[n!tj,Cconfiguration_tabl!#3Ry9set_ins_h!t-yCset!#6l$_avail!u@}@!t8,length!|\~prev!t4~te:!w]&e!#80m!#D-0set_looka!#@E|!vI$block_!#:Jp!#AS0set!#;Ut!t10D!yq%x_chain!xg~te>set_nice!{1%!t3~good!t3~eB!vS'lazy!t7~e;!~W+es!#=]<sub!#6@yMIN_MATCHK!#GO;1!tIl=!tI&DeqLz2>!#7d'!#<n`!#=p3!#6K+av!t%rK!#7N2_small!t4rJ!#7M1!t3g!wRA?!#7Y+!t5~2B!#7_/!t8|FboD!#7e1!whrG!#7^-_!#Bk$!t0qI!#7]6!t2rC!#7V0!t+w!#7O+!wHw!#7H0!#3M{es!ziq!#P+%3arrC;!szZ4D17b!u&%9ZdRows14U9r30_hd_mt!s~q:!s~'lm!u#yg!s~znm!v#zclK!#Mp;list01I4!#=d%9micromega:ZM!s1';!#=y$!t_$!#b+-!sr80K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE1!#X&F!tdE3Op205K!usA1!vZ<8B!uL&C!yK@CZ!sT$Checker_soundK!#hq:1!wQ=bool00K!sFA1!tZA=!tZ0C!zA<4fin!#Nal>!#F;&ettersAhead_s!#MZv!t82D!t8+!#Ozv!t;2B!t;+!#RCt!t92?!t9+!#T_q!v^<!#V}v!t;2E!t;+!#YIw!t<2H!t<2!#[qt!t?2>!wz/_h".
#[local] Opaque arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.
Import ListNotations.
Local Open Scope Z_scope.

(* ===================================================================== *)
(** ** deflateResetKeep14 over 1.3.1's deflateResetKeep *)

(** the stores 1.4 adds after _tr_init *)
Definition rk14_post (k : deflate_state) (mt bs : Z) : deflate_state :=
  set_match_available (set_prev_length (set_match_length (set_lookahead (set_block_start
    (set_matches (set_gzhead k 0) mt) bs) 0) (MIN_MATCH - 1)) (MIN_MATCH - 1)) 0.

(** the matches value 1.4 keeps across _tr_init *)
Definition rk14_mt (s : deflate_state) : Z := if ds_level s =? 0 then ds_matches s else 0.

(* both sides are normalized first (arr_fill is opaque here, arr_set kept): a bare `reflexivity` on the two store
   chains, which differ in the place of the gzhead store, ran past 100 s (b102x) *)
Lemma tr_init_gz : forall X g, tr_init (set_gzhead X g) = set_gzhead (tr_init X) g.
Proof. intros X g. destruct X. cbv -[arr_set]. reflexivity. Qed.

(* the projections are read off a VARIABLE state P: on rk_prefix's own store chain a bare `reflexivity` ran past
   100 s (b103x), and with the two facts as asserts inside resetkeep14_eq its Qed did (b104x) *)
Lemma mt_gz : forall P g,
  (if ds_level (set_gzhead P g) =? 0 then ds_matches (set_gzhead P g) else 0)
  = (if ds_level P =? 0 then ds_matches P else 0).
Proof. intros P g. reflexivity. Qed.

Lemma ss_rk : forall P g mt, ds_strstart (set_matches (set_gzhead (tr_init P) g) mt) = ds_strstart P.
Proof. intros P g mt. reflexivity. Qed.

(** the 1.4 stores after the shared prefix, over a variable prefix state *)
Lemma rk14_tail : forall P,
  (let s := set_gzhead P 0 in
   let matches := if Z.eqb (ds_level s) 0 then ds_matches s else 0 in
   let s := tr_init s in
   let s := set_matches s matches in
   let s := set_block_start s (ds_strstart s mod 2 ^ 32) in
   let s := set_lookahead s 0 in
   let s := set_match_length s (MIN_MATCH - 1) in
   let s := set_prev_length s (MIN_MATCH - 1) in
   let s := set_match_available s 0 in
   (s, Z_OK))
  = (rk14_post (tr_init P) (if ds_level P =? 0 then ds_matches P else 0) (ds_strstart P mod 2 ^ 32), Z_OK).
Proof.
  intros P. cbv zeta. rewrite mt_gz, tr_init_gz, ss_rk. unfold rk14_post. reflexivity.
Qed.

Lemma resetkeep14_eq : forall s, deflateStateCheck s = false ->
  deflateResetKeep14 s = (rk14_post (fst (deflateResetKeep s)) (rk14_mt s) (ds_strstart s mod 2 ^ 32), Z_OK).
Proof.
  intros s CK. destruct (rk_prefix_keeps s) as (KL & KM & KS).
  rewrite (deflateResetKeep_prefix s CK). cbn [fst]. unfold rk14_mt. rewrite <- KL, <- KM, <- KS.
  unfold deflateResetKeep14. rewrite CK. exact (rk14_tail (rk_prefix s)).
Qed.

Lemma rk14_post_rel : forall k1 k2 mt bs, DREL k1 k2 -> DREL (rk14_post k1 mt bs) (rk14_post k2 mt bs).
Proof.
  intros k1 k2 mt bs DK. unfold rk14_post.
  apply set_matchav_relh.
  apply set_prev_length_small_relh; [| unfold MIN_MATCH; lia].
  apply set_match_length_small_relh; [| unfold MIN_MATCH; lia].
  apply set_lookahead_relh, set_block_start_relh, set_matches_relh, set_gzhead_relh. exact DK.
Qed.

(** the fields the rows read of the state after the 1.4 stores *)
Lemma rk14_post_f : forall k mt bs,
  ds_level (rk14_post k mt bs) = ds_level k /\ ds_matches (rk14_post k mt bs) = mt
  /\ ds_strstart (rk14_post k mt bs) = ds_strstart k /\ ds_w_size (rk14_post k mt bs) = ds_w_size k
  /\ ds_head (rk14_post k mt bs) = ds_head k /\ ds_prev (rk14_post k mt bs) = ds_prev k
  /\ ds_hash_size (rk14_post k mt bs) = ds_hash_size k /\ ds_block_start (rk14_post k mt bs) = bs
  /\ ds_lookahead (rk14_post k mt bs) = 0 /\ ds_high_water (rk14_post k mt bs) = ds_high_water k
  /\ ds_window (rk14_post k mt bs) = ds_window k /\ ds_pending_out (rk14_post k mt bs) = ds_pending_out k
  /\ ds_pending (rk14_post k mt bs) = ds_pending k /\ ds_status (rk14_post k mt bs) = ds_status k.
Proof. intros k mt bs. repeat split; reflexivity. Qed.

Lemma rk14_mt_twin : forall s1 s2, DREL s1 s2 -> rk14_mt s2 = rk14_mt s1.
Proof.
  intros s1 s2 DR. destruct (core_eqs _ _ _ DR) as (ELv & EMt & _). unfold rk14_mt. rewrite ELv, EMt. reflexivity.
Qed.

(** zlib 1.4 (                 , the HZ restatement): the pair ZdHzNewU.HZ14 through deflateResetKeep14. 1.4 keeps
    the slide counter at level 0, so there is no guard premise for it.
    THE NAMED PREMISE "no buffered input", `ZdHzNewU.KEEP_NOBUF x1` (:= ds_lookahead x1 = 0; s2's finding of       ,
    the     's board       ): 1.4's keep-reset stores lookahead := 0 and keeps the hash, so with input buffered the
    third bound `p + MIN_MATCH <= strstart + lookahead` of the hashed positions would be lost.
    s2b            (the PREPARED flip set, way (i):             's word       ,          's yes       ): the lemma
    is the lead tree's ZdHzRowsU.resetkeep14_hz14 word for word, moved under its row as the seed's flip-b had it;
    the row's three lemmas below take the premise THROUGH THE NAME, never inline. *)
Lemma rk14_post_insert : forall k mt bs, ds_insert (rk14_post k mt bs) = ds_insert k.
Proof. reflexivity. Qed.

Lemma resetkeep14_hz14 : forall x1 x2, HZ14 x1 x2 -> DREL x1 x2 -> deflateStateCheck x1 = false ->
  KEEP_NOBUF x1 ->
  HZ14 (fst (deflateResetKeep14 x1)) (fst (deflateResetKeep14 x2)).
Proof.
  intros x1 x2 H DX Ck LK. unfold KEEP_NOBUF in LK.
  assert (Ck2 : deflateStateCheck x2 = false) by (rewrite (deflateStateCheck_rel _ _ _ DX); exact Ck).
  rewrite (resetkeep14_eq x1 Ck), (resetkeep14_eq x2 Ck2). cbn [fst].
  destruct (rk14_post_f (fst (deflateResetKeep x1)) (rk14_mt x1) (ds_strstart x1 mod 2 ^ 32))
    as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & _).
  destruct (rk14_post_f (fst (deflateResetKeep x2)) (rk14_mt x2) (ds_strstart x2 mod 2 ^ 32))
    as (_ & _ & _ & _ & _ & G6 & _).
  pose proof (resetkeep_sfk x1) as SK. unfold sfk in SK. injection SK as SKl SKs SKw SKh SKp SKhs SKla SKhw SKwn SKbs.
  apply (HZ14_keep x1 x2); [exact H | | | | rewrite G6; exact (resetkeep_prev x2)].
  - unfold hz14g.
    rewrite F1, F3, F4, F5, F6, F7, F9, rk14_post_insert, SKl, SKs, SKw, SKh, SKp, SKhs, (resetkeep_insert x1), LK.
    reflexivity.
  - intros L. rewrite F2. unfold rk14_mt. rewrite L. reflexivity.
  - intros N. rewrite F2. unfold rk14_mt. rewrite (proj2 (Z.eqb_neq _ _) N). reflexivity.
Qed.

(* ===================================================================== *)
(** ** DEQ: deflateResetKeep14_m *)

(** No guard premise at 1.4 for the slide counter (it is kept at level 0). [0 <= strstart] is for the stored
    block_start (strstart mod 2^32) against DEQs' block_start <= strstart. `KEEP_NOBUF ds1` is the named premise
    "no buffered input" (see resetkeep14_hz14). *)
Theorem deq_resetkeep14_core : forall ds1 ds2 zc, DEQs ds1 ds2 ->
  L_CODES <= arr_len (ds_dyn_ltree_fc ds1) -> D_CODES <= arr_len (ds_dyn_dtree_fc ds1) -> BL_CODES <= arr_len (ds_bl_tree_fc ds1) ->
  0 <= ds_strstart ds1 -> KEEP_NOBUF ds1 ->
  snd (deflateResetKeep14_m ds1 zc) = snd (deflateResetKeep14_m ds2 zc)
  /\ DEQs (fst (deflateResetKeep14_m ds1 zc)) (fst (deflateResetKeep14_m ds2 zc)).
Proof.
  intros ds1 ds2 zc DQ L1 L2 L3 SS0 NOBUF.
  pose proof DQ as (DR & HZ0 & PZ & BS & LA & DC & SH & GZ0).
  unfold deflateResetKeep14_m.
  set (x1 := set_strm ds1 (cstrm_of_call zc)). set (x2 := set_strm ds2 (cstrm_of_call zc)).
  assert (DX : DREL x1 x2) by (apply set_strm_relh; exact DR).
  destruct (resetkeep_rel x1 x2 DX L1 L2 L3) as (_ & DK).
  pose proof (resetkeep_sfk x1) as SK.
  assert (Ck2 : deflateStateCheck x2 = deflateStateCheck x1) by exact (deflateStateCheck_rel _ _ _ DX).
  destruct (deflateStateCheck x1) eqn:Ck.
  - assert (E1 : deflateResetKeep14 x1 = (x1, Z_STREAM_ERROR)) by (unfold deflateResetKeep14; rewrite Ck; reflexivity).
    assert (E2 : deflateResetKeep14 x2 = (x2, Z_STREAM_ERROR)) by (unfold deflateResetKeep14; rewrite Ck2; reflexivity).
    rewrite E1, E2. cbn -[zret_of_cs].
    split; [try rewrite (strm_eq _ _ _ DX); reflexivity|].
    apply (DEQs_by ds1 ds2 x1 x2 DQ DX); try reflexivity.
    apply (deq_gze_keep _ _ _ _ GZ0); reflexivity.
  - destruct (resetkeep_out x1 Ck) as (_ & PO0 & _ & _ & _). pose proof (resetkeep_status x1 Ck) as ST.
    pose proof (resetkeep_prev x2) as PV2.
    pose proof (resetkeep14_eq x1 Ck) as R1. pose proof (resetkeep14_eq x2 Ck2) as R2.
    destruct (core_eqs _ _ _ DX) as (_ & _ & _ & _ & ESs).
    rewrite (rk14_mt_twin x1 x2 DX), ESs in R2.
    (* zlib 1.4 (the HZ restatement): the pair through the keep-reset, on the pair with the call's stream *)
    assert (HZX : HZ14 x1 x2) by (apply (HZ14_by ds1 ds2); [exact HZ0 | reflexivity | reflexivity]).
    pose proof (resetkeep14_hz14 x1 x2 HZX DX Ck NOBUF) as HZK.
    destruct (deflateResetKeep x1) as [k1 r1] eqn:E1, (deflateResetKeep x2) as [k2 r2] eqn:E2.
    cbn [fst snd] in DK, PO0, SK, PV2, ST, R1, R2.
    rewrite R1, R2 in HZK. cbn [fst snd] in HZK.
    rewrite R1, R2. cbn [fst snd].
    pose proof (rk14_post_rel k1 k2 (rk14_mt x1) (ds_strstart x1 mod 2 ^ 32) DK) as DT.
    destruct (rk14_post_f k1 (rk14_mt x1) (ds_strstart x1 mod 2 ^ 32))
      as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14).
    destruct (rk14_post_f k2 (rk14_mt x1) (ds_strstart x1 mod 2 ^ 32)) as (_ & _ & _ & _ & _ & G6 & _).
    unfold sfk in SK. injection SK as SKl SKs SKw SKh SKp SKhs SKla SKhw SKwn SKbs.
    split; [rewrite (strm_eq _ _ _ DT); reflexivity|].
    split; [exact DT|]. split; [| split; [| split; [| split; [| split]]]].
    + exact HZK.
    + intros _. rewrite F12. exact PO0.
    + rewrite F8, F3, SKs. apply Z.mod_le; [exact SS0 | reflexivity].
    + rewrite F9. lia.
    + unfold dcells in *. rewrite F11, F4, F6, F7, F5, SKwn, SKw, SKp, SKh, SKhs. exact DC.
    + split; [rewrite F3, F10, SKs, SKhw; exact SH|]. apply gze_reset_vac. rewrite F14. exact ST.
Qed.

(** the three tree lengths of the first state, from the twin's *)
Lemma tree_lens_twin : forall ds1 ds2, DREL ds1 ds2 -> tree_lens ds2 ->
  L_CODES <= arr_len (ds_dyn_ltree_fc ds1) /\ D_CODES <= arr_len (ds_dyn_dtree_fc ds1)
  /\ BL_CODES <= arr_len (ds_bl_tree_fc ds1).
Proof.
  intros ds1 ds2 DR TL. destruct TL as (T1 & _ & T2 & _ & T3 & _).
  destruct DR as (_ & _ & _ & (Lw & Lp & Lh & Lb & Llf & Lld & Ldf & Ldd & Lbf & Lbd & Lbc & Lhp & Ldp) & _).
  unfold L_CODES, D_CODES, BL_CODES. repeat split; lia.
Qed.

(** s3's DEQ_RK14 (                ), with the one fact its form lacks: 0 <= strstart of the model state (the twin's
    dsk_inv gives it through DREL's core) *)
Theorem deq_resetkeep14_tl : forall ds1 ds2 zc, tree_lens ds2 -> 0 <= ds_strstart ds1 -> KEEP_NOBUF ds1 ->
  DEQs ds1 ds2 ->
  snd (deflateResetKeep14_m ds1 zc) = snd (deflateResetKeep14_m ds2 zc)
  /\ DEQs (fst (deflateResetKeep14_m ds1 zc)) (fst (deflateResetKeep14_m ds2 zc)).
Proof.
  intros ds1 ds2 zc TL SS0 NOBUF DQ.
  destruct (tree_lens_twin ds1 ds2 (proj1 DQ) TL) as (L1 & L2 & L3).
  exact (deq_resetkeep14_core ds1 ds2 zc DQ L1 L2 L3 SS0 NOBUF).
Qed.

(* ===================================================================== *)
(** ** DEQ: deflateReset14_m *)

(*      speed (         ): ds_head through the five setters lm_init14 applies after clear_hash, as rewrites over a VARIABLE state
   (cheap); with them the goal of `apply Z2` below is syntactically Z2's conclusion, so neither the unifier nor the kernel converts
   the setter chain over clear_hash (was 37 s + 25 s + a 72 s Qed) *)
Lemma r30_hd_mcl : forall s v, ds_head (set_max_chain_length s v) = ds_head s. Proof. reflexivity. Qed.
Lemma r30_hd_nm : forall s v, ds_head (set_nice_match s v) = ds_head s. Proof. reflexivity. Qed.
Lemma r30_hd_gm : forall s v, ds_head (set_good_match s v) = ds_head s. Proof. reflexivity. Qed.
Lemma r30_hd_mlm : forall s v, ds_head (set_max_lazy_match s v) = ds_head s. Proof. reflexivity. Qed.
Lemma r30_hd_mt : forall s v, ds_head (set_matches s v) = ds_head s. Proof. reflexivity. Qed.

Lemma lm_init14_rel : forall s1 s2, DREL s1 s2 -> arr_len (ds_head s1) = ds_hash_size s1 ->
  DREL (lm_init14 s1) (lm_init14 s2) /\ (forall h, 0 <= h < ds_hash_size s1 -> arr_get (ds_head (lm_init14 s1)) h = 0).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdRows14U ()) [] "#$&{p%1p%2p'2g0000S10Q10g001VS11f1f0O2g002oS12g003IS13g003gQ!s-$5?S14f2O1!sL$6]S15!s4$3g008@g009SS16f3f2f1O4g00:1S17Q12!se%:LS18f2O1Q18f3O1O3Q!sD-;kS19!sD%9!sD2Q!t6%Q15!s]5=LS1:!sD%:!sD'!sA&>lS1;!sA%;!sA%O2!s$%!t$-!tX$Q18f4!tA2!tS$Q19!s?4!tS$Q15!s?4!tN$Q1:!s?'!s<%!tI$Q1;!s<%!tN-1g00@NS1<f5O1Q1<!sG$!sZ%7g00AgQ16f0O2S1=g00BCS1>f0Q15f6O1!sk%!u^&B_S1?!s^$4Q1<f7O1O1f!tP$6O3pB1000i201hpB1120O2f0!us,!tI$8!sy$!us16!us%7!us4!s?$5!s?4:!s?%:!s?'!us'!s<$;!s<%!wC4!t-$Q19f8!t54!s?$5!s?4!t-$Q1:!s?'!t5'!s<$;!s<%!w$,Q1<f9!v{%8!v{,Q1=Q!vj':!vj/Q!ve/;!ve6!v`59!t-%9!so$!u81:!u8%;!u84!s?$:!s?'!u8'!s<$;!s<%!vE2!sk$Q15f<!sr4!s?$:!s?'!sr'!s<$;!s<%!v&/=!v&%<!v&9>!v&<?!v&H5!t-%!so%!tu1>!tu%?!tu1!s<$;!s<%!ug0!sP$Q1:f@!sW1!s<$;!s<'!uL'A!uL%@!uL9B!uL<C!uLH:!t-%:!so$!tZ-B!tZ%CO!#5V$D7Q16fDfCg00EVS1@g00F3S1Ag00FQg00G6S1BO1O1S1CQ1:fDO1O2S1DfBO5!~k%G[S1EfDQ1DO2Q1EfC!s0$O2g00IAQ16Q1EfEQ1@Q!sg%E!sg%FO2S1GQ!s`%!s3$Hf0!s{%7g00J[S1IQ16g00L5S1JQ1GO1Q1JQ1H!uF%!vN2Q1EfF!t3,F!t3%KO2S1L!vh:JQ1EfG!sZ,G!sN%S1M!w#>!tD$I!uL$JQ1L!tb&!uW$KO2!ti:M!tP?H!tP,H!u+%NO2O1S1O!tS:!yX,!v1$<!uc%!yX5H!yX<I!yXB!uV%O!vA,N!uQ<EfJ!u6,J!t@%!ud?K!sT,K!sT+!tZ9g00MSS1P!{5&JO1!tN'1g00N1S1QQ!s%&3Q13O2S1R!s-&S!s9$0g00NQS1TQ18!t<$1!sS$R!sC%f1!sa+!s4$g00P8S1Ug00QXS1Vg00SBS1Wg00TiS1Xg00VOS1Yg00X0S1Zg00YTS1[g00[:S1\g00\]S1]g00^HS1^g00_mS1_g00aRS1`g00c;S1a!v#&Q!v#,Q!xe%bO2O1Q16O2f0O2f1O2f2O2f4O2!s;$!s'2g00d]S1cg00e:S1dQ1AQ!}_$2S1eO2Q!s'%!sT'i212p0i224goodi234lazyn2001121000121122123i241pi254nice!sG&4!sG'1125i263cfgi275chain!sJ&6!sJ'4127S1f!v{$!wN&Q!wI%J!#3M$g!wL?Q1UQ1VQ1WQ1XQ1YQ1ZQ1[Q1\Q1]Q1^Q1_Q1`Q!vc+P!vc%f6!y_%!v[LQ!vA6!v'00!v'%!uv7!uf7O!}56!#3}:!v54M!zXC!v2QS!yo,S!|p'!v7m1!v7R!~99S1hO2i281zpB0128Q!~D&8!~D0Q!y\4f0!vHoPQ!}&R!v<t2Q1hO2!uz'g!ud+O2!uo-!v%%!u~,f0!uymR!yC,R!#3B$i!v0~!v01S1j!v37!ua{QQ!uR~!uR3!#3'JM!#3'Cf2!uymT!x\,T!x\%k!x\~!x\3l!#3#M!#?n$S!uq-!{o+l!v-mSQ!uw~!uw3O!xm6Q!xm=!uW'3!uW_V!x_,V!x_%m!uf4S1n!ui$6!uiv!xK;!s-$8f0!u]$!uU+!xT/!uj-2!ujCnf3!w}%!u6_!tAQ!w,1UQ!vv6!tcgO!yJ6U!yJ=!u5'4!u5QX!y<,X!#>p/S1o!uD+5!{|e!x}B!y',!x},g00fZ!y#$!uGOW!uG,W!{]%p!#Mi$q!uM&rf2O2S1sf3O2S1t!{m%u!#]L$v!sJ&w!s-&x!s-&y!s-&z!u`$S1{!s-&|!s>&}!us&!}VR!th&~!sl%20!th$21!th$2!}W%23!th$24!sJ&5!s-&6!s-&7!s-&8!t`%29!s-&:!s>&;!s-$O2S2<!ye5!x`&S2=!yh4!u@OY!w9,Y!yZ'S2>!tP&?f4O2S2@f5O2S2A!uS%B!ua%C!sJ&D!s-&E!s-&F!s-&G!uD&H!s-&I!s>&J!uL%1S2K!#E:82Lg00g5Q16Q1}Q!u|$g00h[!s7$|Q!v=$g00j6!s7${Q!vV$g00k\!s7$zQ!vo$g00m!#Wl$yQ!w0$g00nh!s7$xQ!wI$g010R!s7$wQ!wb$g01!up$Q1vQ!w{$g013`!s7$uQ23f0g015D!s6$tQ22f1g016b!s6$sQ21f3g018@!s6$rQ20f2g019!sF%qQ!y@$f>O5!s$'!xA4!wg1of3!}p%f2!~$%!#3E&Pg01;=S2MQ14Q2BO1S2NQ2M!xt/f0f2!vx&i291apB0129S2OQ1PQ!s_&AO1S2PQ!s:0@O1S2Q!s:1?O1S2R!s:1>O1Q2Of?!#l0$Q2Rg01<QQ!yM&O6Q2Qg01=iQ!yW%O6Q2Pg01?BQ!ya%O6Q2Ng01@ZQ!yk%O6!s~$CO1S2Sg01B2Q!y}%O6S2Ti2:2Hh!u;$:!s+$0O6!vb%g01CKg01CkS2UO1g01DWQ!s0&E7Q13!s0%U!s0'F3g01FWS2V!s8'GBg01GaS2WQ2Wg01HAS2Xg01HaQ13g01IL!s-&oS2Y!w#$Ag01JR!#Tb$1S2ZO2S2[Q!sC'!#Tz%O3g01K7Q2[O4g01K^O7g01L>Q!tH&Q2XO2g01L`f!y>%MRg01MlS2\g01NLS2]!#8y$!s6%l!x@$2Q2]O3dg01OX!t<$6f1O3O4i2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=Q1>Q1cQ2Z!t},Q2ZO2f0i2>7__arith!sQ$>!sQ$eQ1dO2eS2^O6Q2^!wB%Q13Q2=!y&-JO1S2_!y>1IO1S2`!s:1HO1S2a!s:1GO1S2b!s:1FO1S2c!s:1EO1S2d!s:1DO1S2e!s:,2SQ2OQ2TQ2eg01P7Q!#4W%O6Q2dg01QaQ!#4a%O6Q2cg01SNQ!#4k%O6Q2bg01U9Q!#4u%O6Q2ag01VaQ!#5#%O6Q2`g01XNQ!#51%O6Q2_g01Z<Q!#5;%O6Q2Kg01[mQ!#5E&6!z}04Q17Q2<Q2LO2ei2?1c!s?$?i2@1n!s1$@i2A1l!s1$Ai2B1g!s1$B!}$%!#C:'1!#=;$8128!sF$4!sF94!sFH2124Q18fIO1fCO6Q1:!s1$7O6!#R&4Q!#[TuQ1:fP!#XH~!#XHG!u\1T!v/&!#WenO!ue,O!#[/~!#[/H!#F$5!#f_%S2f!#^CDL!v:%!#Uh7!#Df;e!yg'<!#[~$!#iP$!t9$!tB6<!t3%!sr;i2C2Z!#Z&$Ci2D3DR!s3%D!{R-0!s#$!vA%!sb$2129i2E3DR1!s3$Ei2F3_H0!s`$Fi2G2Ws!s2$G!sl=i2H1H!sK$Hi2I2H!sW%I!tE?!sR%J2_!s^%J!sREK2Lv!s2$K!uEEL2L!#;l$Li2M2DR!s2$Mi2N2s!v1%Ni2O2s1!s2$Oo").
Qed.

Lemma lm_init14_fields : forall s,
  ds_strstart (lm_init14 s) = 0 /\ ds_lookahead (lm_init14 s) = 0 /\ ds_high_water (lm_init14 s) = ds_high_water s
  /\ ds_level (lm_init14 s) = ds_level s /\ ds_matches (lm_init14 s) = 0 /\ ds_hash_size (lm_init14 s) = ds_hash_size s
  /\ ds_w_size (lm_init14 s) = ds_w_size s /\ ds_pending_out (lm_init14 s) = ds_pending_out s
  /\ ds_strm (lm_init14 s) = ds_strm s /\ ds_block_start (lm_init14 s) = 0 /\ ds_window (lm_init14 s) = ds_window s
  /\ ds_prev (lm_init14 s) = ds_prev s /\ ds_status (lm_init14 s) = ds_status s.
Proof.
  intros s. unfold lm_init14, lm_init14_c. cbv beta zeta.
  destruct (configuration_table (ds_level s)) as [[[g l] n] c].
  repeat split; reflexivity.
Qed.

(** zlib 1.4 (the HZ restatement): lm_init14 zeroes matches and the lookahead and clears the head: the pair
    ZdHzNewU.HZ14 *)
Lemma reset14_hz14 : forall k1 k2,
  (forall h, 0 <= h < ds_hash_size k1 -> arr_get (ds_head (lm_init14 k1)) h = 0) ->
  HZ14 (lm_init14 k1) (lm_init14 k2).
Proof.
  intros k1 k2 ZL.
  destruct (lm_init14_fields k1) as (_ & A2 & _ & _ & A5 & A6 & _).
  apply HZ14_empty0; [exact A5 | | exact A2].
  intros h Hh. apply ZL. rewrite <- A6. exact Hh.
Qed.

(** deflateReset14_m: equal codes, twins again. The single-state facts are 1.3.1's: head's length (clear_hash), the
    tree lengths (init_block), 0 <= high_water (strstart <= high_water after strstart = 0). *)
Theorem deq_reset14_core : forall ds1 ds2 zc, DEQs ds1 ds2 ->
  arr_len (ds_head ds1) = ds_hash_size ds1 ->
  L_CODES <= arr_len (ds_dyn_ltree_fc ds1) -> D_CODES <= arr_len (ds_dyn_dtree_fc ds1) -> BL_CODES <= arr_len (ds_bl_tree_fc ds1) ->
  0 <= ds_high_water ds1 ->
  snd (deflateReset14_m ds1 zc) = snd (deflateReset14_m ds2 zc)
  /\ DEQs (fst (deflateReset14_m ds1 zc)) (fst (deflateReset14_m ds2 zc)).
Proof.
  intros ds1 ds2 zc DQ Lh L1 L2 L3 HW0.
  pose proof DQ as (DR & _ & _ & _ & _ & DC & _ & GZ0).
  unfold deflateReset14_m, deflateReset14.
  set (x1 := set_strm ds1 (cstrm_of_call zc)). set (x2 := set_strm ds2 (cstrm_of_call zc)).
  assert (DX : DREL x1 x2) by (apply set_strm_relh; exact DR).
  destruct (resetkeep_rel x1 x2 DX L1 L2 L3) as (_ & DK).
  pose proof (resetkeep_sfk x1) as SK.
  assert (Ck2 : deflateStateCheck x2 = deflateStateCheck x1) by exact (deflateStateCheck_rel _ _ _ DX).
  destruct (deflateStateCheck x1) eqn:Ck.
  - (* the state check fails: nothing changes but the stream *)
    assert (E1 : deflateResetKeep14 x1 = (x1, Z_STREAM_ERROR)) by (unfold deflateResetKeep14; rewrite Ck; reflexivity).
    assert (E2 : deflateResetKeep14 x2 = (x2, Z_STREAM_ERROR)) by (unfold deflateResetKeep14; rewrite Ck2; reflexivity).
    rewrite E1, E2. cbn [fst snd Z.eqb]. unfold Z_STREAM_ERROR, Z_OK. cbn -[zret_of_cs].
    split; [try rewrite (strm_eq _ _ _ DX); reflexivity|].
    apply (DEQs_by ds1 ds2 x1 x2 DQ DX); try reflexivity.
    apply (deq_gze_keep _ _ _ _ GZ0); reflexivity.
  - destruct (resetkeep_out x1 Ck) as (_ & PO0 & _ & _ & _). pose proof (resetkeep_status x1 Ck) as ST.
    pose proof (resetkeep14_eq x1 Ck) as R1. pose proof (resetkeep14_eq x2 Ck2) as R2.
    destruct (core_eqs _ _ _ DX) as (_ & _ & _ & _ & ESs).
    rewrite (rk14_mt_twin x1 x2 DX), ESs in R2.
    destruct (deflateResetKeep x1) as [k1 r1] eqn:E1, (deflateResetKeep x2) as [k2 r2] eqn:E2.
    cbn [fst snd] in DK, PO0, SK, ST, R1, R2.
    rewrite R1, R2. cbv beta iota. rewrite Z.eqb_refl. cbv beta iota. cbn [fst snd].
    pose proof (rk14_post_rel k1 k2 (rk14_mt x1) (ds_strstart x1 mod 2 ^ 32) DK) as DT.
    destruct (rk14_post_f k1 (rk14_mt x1) (ds_strstart x1 mod 2 ^ 32))
      as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14).
    unfold sfk in SK. injection SK as SKl SKs SKw SKh SKp SKhs SKla SKhw SKwn SKbs.
    destruct (lm_init14_rel _ _ DT ltac:(rewrite F5, F7, SKh, SKhs; exact Lh)) as (DL & ZL).
    destruct (lm_init14_fields (rk14_post k1 (rk14_mt x1) (ds_strstart x1 mod 2 ^ 32)))
      as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & _ & A10 & A11 & A12 & A13).
    split; [rewrite (strm_eq _ _ _ DL); reflexivity|].
    split; [exact DL|]. split; [| split; [| split; [| split; [| split]]]].
    + exact (reset14_hz14 _ _ ZL).
    + intros _. rewrite A8, F12. exact PO0.
    + rewrite A10, A1. lia.
    + rewrite A2. lia.
    + split; [| split].
      * destruct DC as (DW & _ & _). rewrite A11, A7, F11, F4, SKwn, SKw. exact DW.
      * destruct DC as (_ & DP & _). rewrite A12, A7, F6, F4, SKp, SKw. exact DP.
      * intros i Hi. rewrite A6 in Hi. rewrite (ZL i Hi). lia.
    + split; [rewrite A1, A3, F10, SKhw; lia|]. apply gze_reset_vac. rewrite A13, F14. exact ST.
Qed.

(* ===================================================================== *)
(** ** DEQ: deflatePrime14_m *)

Lemma pend_to_start_po0 : forall s, ds_pending_out s = 0 -> pend_to_start s = s.
Proof. intros s H. unfold pend_to_start. rewrite H. reflexivity. Qed.

(** deflatePrime14_m under the row's guard (pending = 0 once the state check passes): the pending move is the
    identity on both states, the room test reads core fields. The single-state fact is 1.3.1's: room for the loop's
    at most 2 bytes per trip (20 trips) in pending_buf. *)
Theorem deq_prime14_core : forall ds1 ds2 bits value, (deflateStateCheck ds1 = false -> ds_pending ds1 = 0) -> DEQs ds1 ds2 ->
  40 <= arr_len (ds_pending_buf ds1) ->
  snd (deflatePrime14_m ds1 bits value) = snd (deflatePrime14_m ds2 bits value)
  /\ DEQs (fst (deflatePrime14_m ds1 bits value)) (fst (deflatePrime14_m ds2 bits value)).
Proof.
  intros ds1 ds2 bits value G DQ Room.
  pose proof DQ as (DR & _ & PZ & _).
  unfold deflatePrime14_m. rewrite (deflateStateCheck_rel _ _ _ DR).
  destruct (deflateStateCheck ds1) eqn:Ck; [split; [reflexivity | exact DQ]|].
  destruct ((bits <? 0) || (16 <? bits)); [split; [reflexivity | exact DQ]|].
  assert (P0 : ds_pending ds1 = 0) by exact (G eq_refl).
  assert (PO1' : ds_pending_out ds1 = 0) by exact (PZ P0).
  pose proof (proj1 DR) as C. unfold dcoreq in C. injection C; intros.
  assert (PO2' : ds_pending_out ds2 = 0) by congruence.
  rewrite (pend_to_start_po0 ds1 PO1'), (pend_to_start_po0 ds2 PO2'). cbv zeta.
  replace (ds_pending_buf_size ds2) with (ds_pending_buf_size ds1) by congruence.
  replace (ds_pending ds2) with (ds_pending ds1) by congruence.
  replace (ds_bi_valid ds2) with (ds_bi_valid ds1) by congruence.
  destruct (ds_pending_buf_size ds1 - ds_pending ds1 <? Z.shiftr (ds_bi_valid ds1 + bits) 3);
    [split; [reflexivity | exact DQ]|].
  cbn [fst snd]. split; [reflexivity|].
  assert (PO1 : PO ds1) by (unfold PO; split; [exact PO1' | lia]).
  destruct (prime_loop_rel 20 ds1 ds2 bits value DR PO1 ltac:(cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia))
    as (DR' & _ & PF & PV).
  pose proof DQ as (_ & _ & _ & _ & _ & _ & _ & GZ0).
  destruct (prime_loop_sgz 20 ds1 bits value) as (S1 & G1). destruct (prime_loop_sgz 20 ds2 bits value) as (_ & G2).
  exact (DEQs_by_p _ _ _ _ DQ DR' PF PO1' PV (deq_gze_keep _ _ _ _ GZ0 S1 G1 G2)).
Qed.

(* ===================================================================== *)
(** ** the DEQ rows in ZdLiftU's form (the twin's shape from srep_def0; ZdDeqResetU.shape_twin) *)

(* THE NAMED PREMISE `KEEP_NOBUF ds1` ("no buffered input"): see resetkeep14_hz14. It is NOT in ZdLiftU's row form;
   how the lift's caller gets it follows the form of the keep-reset's guard (decided above this seat). *)
Theorem deq_resetkeep14_ok : forall ds1 ds2 zc,
  ZdRepU.dsizesU ds2 -> tree_lens ds2 -> (exists S p, ZdRepU.dsk_inv ds2 S p) -> KEEP_NOBUF ds1 -> DEQs ds1 ds2 ->
  snd (deflateResetKeep14_m ds1 zc) = snd (deflateResetKeep14_m ds2 zc)
  /\ DEQs (fst (deflateResetKeep14_m ds1 zc)) (fst (deflateResetKeep14_m ds2 zc)).
Proof.
  intros ds1 ds2 zc SZ TL IV NOBUF DQ.
  destruct (shape_twin ds1 ds2 (proj1 DQ) SZ TL IV) as (_ & _ & _ & _ & (SS0 & _) & L1 & L2 & L3 & _ & _).
  exact (deq_resetkeep14_core ds1 ds2 zc DQ L1 L2 L3 SS0 NOBUF).
Qed.

Theorem deq_reset14_ok : forall ds1 ds2 zc,
  ZdRepU.dsizesU ds2 -> tree_lens ds2 -> (exists S p, ZdRepU.dsk_inv ds2 S p) -> DEQs ds1 ds2 ->
  snd (deflateReset14_m ds1 zc) = snd (deflateReset14_m ds2 zc)
  /\ DEQs (fst (deflateReset14_m ds1 zc)) (fst (deflateReset14_m ds2 zc)).
Proof.
  intros ds1 ds2 zc SZ TL IV DQ.
  destruct (shape_twin ds1 ds2 (proj1 DQ) SZ TL IV) as (Lh & _ & _ & _ & _ & L1 & L2 & L3 & Hw & _).
  exact (deq_reset14_core ds1 ds2 zc DQ Lh L1 L2 L3 Hw).
Qed.

Theorem deq_prime14_ok : forall ds1 ds2 bits value, (deflateStateCheck ds1 = false -> ds_pending ds1 = 0) ->
  ZdRepU.dsizesU ds2 -> tree_lens ds2 -> (exists S p, ZdRepU.dsk_inv ds2 S p) -> DEQs ds1 ds2 ->
  snd (deflatePrime14_m ds1 bits value) = snd (deflatePrime14_m ds2 bits value)
  /\ DEQs (fst (deflatePrime14_m ds1 bits value)) (fst (deflatePrime14_m ds2 bits value)).
Proof.
  intros ds1 ds2 bits value G SZ TL IV DQ.
  destruct (shape_twin ds1 ds2 (proj1 DQ) SZ TL IV) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Rm).
  exact (deq_prime14_core ds1 ds2 bits value G DQ Rm).
Qed.

(* ===================================================================== *)
(** ** RS: the model triple (ZdRdiStmtU.rdi_r4 = dsk_ranges4 /\ dsk_legal /\ dsk_sym, word for word) of the new
       model state *)

Lemma ck_status14 : forall s s', ds_status s' = ds_status s -> deflateStateCheck s' = deflateStateCheck s.
Proof. intros s s' E. unfold deflateStateCheck. rewrite E. reflexivity. Qed.

Lemma ck_init_gzip : forall s, ds_status s = INIT_STATE \/ ds_status s = GZIP_STATE -> deflateStateCheck s = false.
Proof. intros s [E|E]; unfold deflateStateCheck; rewrite E; reflexivity. Qed.

(** the fields rdi_r4 reads of the state after the 1.4 keep-reset *)
Lemma rk14_end_f : forall s mt bs,
  ds_strategy (rk14_post (tr_init (rk_prefix s)) mt bs) = ds_strategy s
  /\ ds_last_flush (rk14_post (tr_init (rk_prefix s)) mt bs) = -2
  /\ ds_nice_match (rk14_post (tr_init (rk_prefix s)) mt bs) = ds_nice_match s
  /\ ds_match_available (rk14_post (tr_init (rk_prefix s)) mt bs) = 0
  /\ (ds_status (rk14_post (tr_init (rk_prefix s)) mt bs) = INIT_STATE
      \/ ds_status (rk14_post (tr_init (rk_prefix s)) mt bs) = GZIP_STATE)
  /\ ds_matches (rk14_post (tr_init (rk_prefix s)) mt bs) = mt
  /\ ds_block_start (rk14_post (tr_init (rk_prefix s)) mt bs) = bs
  /\ ds_bi_valid (rk14_post (tr_init (rk_prefix s)) mt bs) = 0
  /\ ds_sym_next (rk14_post (tr_init (rk_prefix s)) mt bs) = 0
  /\ ds_lit_bufsize (rk14_post (tr_init (rk_prefix s)) mt bs) = ds_lit_bufsize s
  /\ ds_pending_buf_size (rk14_post (tr_init (rk_prefix s)) mt bs) = ds_pending_buf_size s.
Proof.
  intros s mt bs. unfold rk_prefix. cbv zeta.
  destruct (ds_wrap _ <? 0);
    match goal with |- context [if ?b then GZIP_STATE else INIT_STATE] => destruct b end;
    repeat split; first [reflexivity | left; reflexivity | right; reflexivity].
Qed.

Lemma rk14_mt_range : forall s, 0 <= ds_matches s <= 2 -> 0 <= rk14_mt s <= 2.
Proof. intros s M. unfold rk14_mt. destruct (ds_level s =? 0); lia. Qed.

Lemma RS_resetkeep14_raw : forall s, ZdRdiStmtU.rdi_r4 s -> ZdRdiStmtU.rdi_r4 (fst (deflateResetKeep14 s)).
Proof.
  intros s ((R1 & R2 & R3 & R4) & (CK & M & LF & BSL & BV) & (Y1 & Y2)).
  rewrite (resetkeep14_eq s CK), (deflateResetKeep_prefix s CK). cbn [fst].
  destruct (rk14_end_f s (rk14_mt s) (ds_strstart s mod 2 ^ 32))
    as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
  pose proof (rk14_mt_range s M) as MR.
  pose proof (Z.mod_pos_bound (ds_strstart s) (2 ^ 32) ltac:(reflexivity)) as BR.
  unfold ZdRdiStmtU.rdi_r4. rewrite E1, E2, E3, E4, E6, E7, E8, E9, E10, E11.
  split; [repeat split; lia|].
  split; [| split; lia].
  split; [exact (ck_init_gzip _ E5)|]. repeat split; try lia; intros _; lia.
Qed.

Lemma rdi_r4_set_strm : forall s c, ZdRdiStmtU.rdi_r4 s -> ZdRdiStmtU.rdi_r4 (set_strm s c).
Proof. intros s c R. exact R. Qed.

(** ZdLiftU's RS_resetkeep at 1.4 *)
Theorem RS_resetkeep14 : forall ds zc, ZdRdiStmtU.rdi_r4 ds -> ZdRdiStmtU.rdi_r4 (fst (deflateResetKeep14_m ds zc)).
Proof.
  intros ds zc R. unfold deflateResetKeep14_m.
  pose proof (RS_resetkeep14_raw (set_strm ds (cstrm_of_call zc)) (rdi_r4_set_strm _ _ R)) as K.
  destruct (deflateResetKeep14 (set_strm ds (cstrm_of_call zc))) as [s rc]. exact K.
Qed.

Lemma cfg_nice14 : forall l, 0 <= snd (fst (configuration_table l)) <= 258.
Proof.
  intros l. unfold configuration_table.
  destruct l as [|p|p]; [cbn; lia| |cbn; lia].
  repeat (destruct p as [p|p|]; try (cbn; lia)).
Qed.

(** the fields rdi_r4 reads across lm_init14 *)
Lemma lm_init14_r4f : forall s,
  ds_strategy (lm_init14 s) = ds_strategy s /\ ds_last_flush (lm_init14 s) = ds_last_flush s
  /\ 0 <= ds_nice_match (lm_init14 s) <= 258 /\ ds_match_available (lm_init14 s) = 0
  /\ ds_bi_valid (lm_init14 s) = ds_bi_valid s /\ ds_sym_next (lm_init14 s) = ds_sym_next s
  /\ ds_lit_bufsize (lm_init14 s) = ds_lit_bufsize s /\ ds_pending_buf_size (lm_init14 s) = ds_pending_buf_size s.
Proof.
  intros s. unfold lm_init14, lm_init14_c. cbv beta zeta.
  pose proof (cfg_nice14 (ds_level s)) as N.
  destruct (configuration_table (ds_level s)) as [[[g l] n] c]. cbn [fst snd] in N.
  repeat split; first [reflexivity | exact (proj1 N) | exact (proj2 N)].
Qed.

Lemma RS_lm_init14 : forall s, ZdRdiStmtU.rdi_r4 s -> ZdRdiStmtU.rdi_r4 (lm_init14 s).
Proof.
  intros s ((R1 & R2 & R3 & R4) & (CK & M & LF & BSL & BV) & (Y1 & Y2)).
  destruct (lm_init14_fields s) as (_ & _ & _ & _ & A5 & _ & _ & _ & _ & A10 & _ & _ & A13).
  destruct (lm_init14_r4f s) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8).
  unfold ZdRdiStmtU.rdi_r4. rewrite B1, B2, B4, B5, B6, B7, B8, A5, A10, A13.
  split; [repeat split; lia|].
  split; [| split; lia].
  split; [rewrite (ck_status14 s); [exact CK | exact A13]|]. repeat split; try lia; exact BV.
Qed.

(** ZdLiftU's RS_reset at 1.4 *)
Theorem RS_reset14 : forall ds zc, ZdRdiStmtU.rdi_r4 ds -> ZdRdiStmtU.rdi_r4 (fst (deflateReset14_m ds zc)).
Proof.
  intros ds zc R. unfold deflateReset14_m, deflateReset14.
  pose proof (RS_resetkeep14_raw (set_strm ds (cstrm_of_call zc)) (rdi_r4_set_strm _ _ R)) as K.
  destruct (deflateResetKeep14 (set_strm ds (cstrm_of_call zc))) as [s rc]. cbn [fst] in K.
  destruct (rc =? Z_OK); cbn [fst]; [apply RS_lm_init14|]; exact K.
Qed.

(** deflatePrime's loop keeps the triple (ZdLiftU's R4_ / CK_ / MR_ / LF_ / ST_ / BS_ / BV_ / S3_prime_loop, in one
    statement over the fields rdi_r4 reads) *)
Definition r4_fields (s : deflate_state) :=
  (ds_strategy s, ds_last_flush s, ds_nice_match s, ds_match_available s, ds_status s, ds_matches s,
   ds_block_start s, ds_sym_next s, ds_lit_bufsize s, ds_pending_buf_size s).

Lemma flush_bits_r4f : forall s, r4_fields (tr_flush_bits s) = r4_fields s.
Proof.
  intros s. unfold tr_flush_bits, bi_flush, put_short, put_byte.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

Lemma BV_bi_flush14 : forall s, ds_bi_valid s <= 16 -> ds_bi_valid (bi_flush s) < 8.
Proof.
  intros s H. unfold bi_flush, put_short, put_byte.
  destruct (Z.eqb_spec (ds_bi_valid s) 16) as [E|E]; [cbn; lia|].
  destruct (Z.leb_spec 8 (ds_bi_valid s)) as [L|L]; cbn; lia.
Qed.

Lemma prime_loop_r4f : forall f s bits value, r4_fields (deflatePrime_loop f s bits value) = r4_fields s.
Proof.
  induction f as [|f IH]; intros s bits value; cbn [deflatePrime_loop]; [reflexivity|]. cbv zeta.
  match goal with |- context [tr_flush_bits ?x] =>
    assert (M1 : r4_fields (tr_flush_bits x) = r4_fields s) by (rewrite flush_bits_r4f; reflexivity) end.
  destruct (_ =? 0); [exact M1| rewrite IH; exact M1].
Qed.

Lemma prime_loop_bv : forall f s bits value, ds_bi_valid s < 8 -> ds_bi_valid (deflatePrime_loop f s bits value) < 8.
Proof.
  induction f as [|f IH]; intros s bits value B; cbn [deflatePrime_loop]; [exact B|]. cbv zeta.
  assert (P0 : (if bits <? Buf_size - ds_bi_valid s then bits else Buf_size - ds_bi_valid s) <= Buf_size - ds_bi_valid s)
    by (destruct (Z.ltb_spec bits (Buf_size - ds_bi_valid s)); lia).
  revert P0. generalize (if bits <? Buf_size - ds_bi_valid s then bits else Buf_size - ds_bi_valid s) as put. intros put P0.
  match goal with |- context [tr_flush_bits ?x] =>
    assert (B1 : ds_bi_valid (tr_flush_bits x) < 8) by (apply BV_bi_flush14; cbn; unfold Buf_size in P0; lia) end.
  destruct (bits - put =? 0); [exact B1| apply IH; exact B1].
Qed.

Lemma RS_prime_loop : forall f s bits value, ZdRdiStmtU.rdi_r4 s ->
  ZdRdiStmtU.rdi_r4 (deflatePrime_loop f s bits value).
Proof.
  intros f s bits value ((R1 & R2 & R3 & R4) & (CK & M & LF & BSL & BV) & (Y1 & Y2)).
  pose proof (prime_loop_r4f f s bits value) as E. unfold r4_fields in E.
  injection E as E1 E2 E3 E4 E5 E6 E7 E8 E9 E10.
  unfold ZdRdiStmtU.rdi_r4. rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E10.
  split; [repeat split; lia|].
  split; [| split; lia].
  split; [rewrite (ck_status14 s); [exact CK | exact E5]|].
  repeat split; try lia; intros HS; apply prime_loop_bv; exact (BV HS).
Qed.

Lemma RS_pend_to_start : forall s, ZdRdiStmtU.rdi_r4 s -> ZdRdiStmtU.rdi_r4 (pend_to_start s).
Proof. intros s R. unfold pend_to_start. destruct (negb _); exact R. Qed.

(** ZdLiftU's RS_prime at 1.4 *)
Theorem RS_prime14 : forall ds bits value, ZdRdiStmtU.rdi_r4 ds -> ZdRdiStmtU.rdi_r4 (fst (deflatePrime14_m ds bits value)).
Proof.
  intros ds bits value R. unfold deflatePrime14_m.
  destruct (deflateStateCheck ds); [exact R|].
  destruct ((bits <? 0) || (16 <? bits)); [exact R|]. cbv zeta.
  pose proof (RS_pend_to_start ds R) as R'.
  destruct (_ <? _); cbn [fst]; [exact R'|]. apply RS_prime_loop. exact R'.
Qed.
