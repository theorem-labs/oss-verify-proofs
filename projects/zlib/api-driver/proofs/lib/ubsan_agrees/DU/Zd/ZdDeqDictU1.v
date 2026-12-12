(*         (Part D unit E, cell E17,           ): DEQ_deflateSetDictionary, part 1 of 5 (model level, no machine walks).
   setdict runs fill_window and its own insert loops at ANY level, while DREL relates the hash chains only at level <> 0
   and HZ keeps them at level 0 with a pending slide (offset matches * w_size). So these files carry the twin relation
   without its level-conditional hash clause (DRELx) and the hash clause at an explicit offset B (HCB), carried when the
   DEQs at entry gives it.
   Part 1: DRELx / HCB, fill_window's slide (fwb_slide_rel), hash_ins over DRELx (hash_ins_x) and over the hash clause
   with NO 65536 cap on its bound (hash_ins_hcw: with a pending slide the bound is strstart + w_size, which passes 65536
   when w_size = 32768), fill_window_insert (fwi_rel_q). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqLz DeflateDeqCore DeflateDeqBits
  DeflateDeqLz2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeqBaseU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdDeqDictU1 () := KReplay.lz_vm "#$P4I47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t/V2DU2Zd;ZdDeqDictU15DRELx!t{g=!t{&DeqLz23HCF00!vA,4Init5Logic2eq!u4Y!t@36ZIface7arr_getC!w8s9ds_windowC56Stdlib6ZArith6BinInt1Z3add!sC=sub!tcuMIN_MATCHK!z>?2!sD=8positive03!wf83and00!uL<2le!tH@1!s`>t!tdG2!vRg>!vR&InvHash6hc_inv!wTt7ds_head!t#xpre!u$h:!}P,:prev!sM%!#3Fh:hash_ins_x!tyg9!ty&Lz;update_hash!v|t8ds!u&$!t$h!#5O08!v/'!#5R8or!#5l39Datatypes4prod!#5rh4Prog3blk!t;<6option!#:Hu5cstrm!u>i!zz-6dcoreq!x{t?ds_match_lengt!z+u>!~&&!t-~!u7&star!#;Nt=!u6'!t3$!t,g!#=P-len!w8yending_buf!yIxdyn_ltree_fc!t/~ree_dl!t/|d!u8~!u8$d!u8{=ds_bl_!u6{!t,/!u4v;!t,%coun!}gu!#?|%p!t#t8ds_dep!#4rh!#8%,5!sH$!t}t<ds_hash_size!y8xhigh_water!#4r~_ou!y;u:!t-,!u2xlit_buf!wAx;ds_sym_nex!|LvL_CODES!t#uD!t#z8B!u%'!#EJ67f_equalK!#EM@1!tet9ds_status!t%tC!#=w0!~?y7ds_wr!#6Eu9ds_gz!#PFw9ds_method!#5Fwlast_flu!#NRu9ds_w!x7y!t%%bits!t%zmask!#6Cw!#\m$!v4y!#;d'!v7x!t++!v:x=!#=p'hift!wAxblock!#MhyB!#Np'availabl!#;jytr!u7y<ds_looka!#4swC!v=$x_chain!#S<zA!t3&lazy!#R8l!t108ds_level!xK{ategy!|kxgood!v4z=ds_nice!t,z:!#DJ%end!t&xopt!#WZw=!#Ad%ic!t,x:!#3y&e!#;Kxinser!#q:xbi!#Zcw;!t%%valid!}Wyelf_bl!#;Dx!#>X%!t,w;!#`~&!t'{head!t'xB!#J51!t2w7!#6y$m!#zz9x!#v9=3pow!#Na78eq_ind_r!sa<>pow_pos_nonnegC4!sN&9micromega;ZifyClasses7rew_iff!su<4of_N!skB5mkrel!$$t=N00!#Q#8iff_sym!tL34Znat3N2Z7inj_iffK!#~]:1!sa<9i!uy'!wF84True!wH>:pow!sf&!#Rm<list01I!v<5:ZM!vG,!t#$!yg$!#r0>!sr$0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool00K!sFA1!t@A=!t@0C!y7<4find!yt@2!yVF8!w-I3!wxE2K!#yeB!$'dg!#sF-s!$1ph!sy&6wrap16!#67<lan!$1h<6modulo!t^g!$#<0>!$%D,_lt!tO<=mod_pos_bound!#6^73an!#`{i!$021=!$02$!#D8&!yB59SatDivModCZ_mod!#7/%!#:q&!uJ;7div_mod!#9b73no!v+=3mul!sC=div!vfAneg!vf%!sM+5!u>$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!}c@3!}cF5!x%W!$1/$:ZdDeqBaseU?!{N%_id_small!#;TA!#3L6!#;T:2!#3TC5Psatz06!sOK!#3\<3nat!sEC1!t5K4!#56=3Pol01!$:W?3!vBN!#:xI1C!w]<andb!{B=eqb!#6frinb!~2+4Bool!s'$=andb_true!#EF?3le!t|>lt!sC=6leb_le!sF>tb_!$>WH1!#=&A2!#:~D4!#4376!#I5$!tr<8eqb_refl!#F275False!#>p3!#FO-1!tE89!s_$!tH$!w_5;!w_,r!xyn;!$GS%!#<eZ!$>@4>land_wmask_m!#nuu8set!$BBx!t$$!$BCj!#XD0set!$?G$".
#[local] Opaque arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.
Import ListNotations.
Local Open Scope Z_scope.

(*                (      G12,     speed fix; statements unchanged): a tuple equation after injection, component by
   component (f_equal2 pair), each leaf closed by an injected equation or reflexivity, congruence only as a fallback
   (was: congruence over the 45 components of dcoreq with the whole context, up to 12.7 s) *)
Local Ltac tuple_close :=
  repeat (match goal with |- (_, _) = (_, _) => apply (f_equal2 (@pair _ _)) end);
  first [reflexivity | assumption | (symmetry; assumption) | congruence].

(** DRELh without its hash clause *)
Definition DRELx (s1 s2 : deflate_state) : Prop :=
  dcoreq s2 = dcoreq s1
  /\ (MIN_MATCH <= ds_match_length s1 \/ MIN_MATCH <= ds_prev_length s1 -> ds_match_start s2 = ds_match_start s1)
  /\ (MIN_MATCH <= ds_prev_length s1 -> ds_prev_match s2 = ds_prev_match s1)
  /\ (arr_len (ds_window s2) = arr_len (ds_window s1) /\ arr_len (ds_prev s2) = arr_len (ds_prev s1)
      /\ arr_len (ds_head s2) = arr_len (ds_head s1) /\ arr_len (ds_pending_buf s2) = arr_len (ds_pending_buf s1)
      /\ arr_len (ds_dyn_ltree_fc s2) = arr_len (ds_dyn_ltree_fc s1) /\ arr_len (ds_dyn_ltree_dl s2) = arr_len (ds_dyn_ltree_dl s1)
      /\ arr_len (ds_dyn_dtree_fc s2) = arr_len (ds_dyn_dtree_fc s1) /\ arr_len (ds_dyn_dtree_dl s2) = arr_len (ds_dyn_dtree_dl s1)
      /\ arr_len (ds_bl_tree_fc s2) = arr_len (ds_bl_tree_fc s1) /\ arr_len (ds_bl_tree_dl s2) = arr_len (ds_bl_tree_dl s1)
      /\ arr_len (ds_bl_count s2) = arr_len (ds_bl_count s1) /\ arr_len (ds_heap s2) = arr_len (ds_heap s1)
      /\ arr_len (ds_depth s2) = arr_len (ds_depth s1))
  /\ agree 0 (ds_hash_size s1) (ds_head s1) (ds_head s2)
  /\ agree 0 (ds_high_water s1) (ds_window s1) (ds_window s2)
  /\ agree (ds_pending_out s1) (ds_pending_out s1 + ds_pending s1) (ds_pending_buf s1) (ds_pending_buf s2)
  /\ agree (ds_lit_bufsize s1) (ds_lit_bufsize s1 + ds_sym_next s1) (ds_pending_buf s1) (ds_pending_buf s2)
  /\ agree 0 L_CODES (ds_dyn_ltree_fc s1) (ds_dyn_ltree_fc s2)
  /\ agree 0 D_CODES (ds_dyn_dtree_fc s1) (ds_dyn_dtree_fc s2)
  /\ agree 0 BL_CODES (ds_bl_tree_fc s1) (ds_bl_tree_fc s2).

(** the hash clause at offset B, at any level *)
Definition HCB (B : Z) (s1 s2 : deflate_state) : Prop :=
  exists Ins, hc_inv Ins (ds_strstart s1 + B) (ds_w_size s1) (ds_head s1) (ds_prev s1) (ds_hash_size s1)
              /\ prev_agree Ins (ds_strstart s1 + B) (ds_w_size s1) (ds_prev s1) (ds_prev s2).

Lemma DRELx_of : forall hb s1 s2, DRELh hb s1 s2 -> DRELx s1 s2.
Proof.
  intros hb s1 s2 (C & MS & PM & L & HD & W & PB & SB & FL & FD & FB & _).
  exact (conj C (conj MS (conj PM (conj L (conj HD (conj W (conj PB (conj SB (conj FL (conj FD FB)))))))))).
Qed.

Lemma DRELh_of_x : forall hb s1 s2, DRELx s1 s2 -> (ds_level s1 <> 0 -> HCB hb s1 s2) -> DRELh hb s1 s2.
Proof.
  intros hb s1 s2 (C & MS & PM & L & HD & W & PB & SB & FL & FD & FB) H.
  exact (conj C (conj MS (conj PM (conj L (conj HD (conj W (conj PB (conj SB (conj FL (conj FD (conj FB H))))))))))).
Qed.

Lemma HCB_of_DRELh : forall hb s1 s2, DRELh hb s1 s2 -> ds_level s1 <> 0 -> HCB hb s1 s2.
Proof. intros hb s1 s2 DR N. destruct DR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PR). exact (PR N). Qed.

(** the slide's window copy: the source [ws, ws + n) lies under the WAG bound *)
Lemma agree_slide_win : forall (w1 w2 : arr) Kw K' ws n, agree 0 Kw w1 w2 -> arr_len w2 = arr_len w1 -> 0 <= ws ->
  ws + n <= Kw -> K' <= Kw -> agree 0 K' (arr_blit w1 0 w1 ws n) (arr_blit w2 0 w2 ws n).
Proof.
  intros w1 w2 Kw K' ws n AG Lw Hws Hn HK i Hi. rewrite !arr_get_blit. unfold arr_inb. rewrite Lw.
  destruct ((0 <=? i) && (i <? 0 + Z.max 0 n) && ((0 <=? i) && (i <? arr_len w1))) eqn:E.
  - apply andb_true_iff in E. destruct E as [E1 _]. apply andb_true_iff in E1. destruct E1 as [_ E1]. apply Z.ltb_lt in E1.
    apply AG. lia.
  - apply AG. lia.
Qed.

(** ** fill_window_body, cut at the slide *)
Definition fwb_slide (s : deflate_state) (wsize more : Z) : deflate_state :=
  let s := set_window s (arr_blit (ds_window s) 0 (ds_window s) wsize (wrap32 (wsize - more))) in
  let s := set_match_start s (wrap32 (ds_match_start s - wsize)) in
  let s := set_strstart s (ds_strstart s - wsize) in
  let s := set_block_start s (ds_block_start s - wsize) in
  let s := if Z.ltb (ds_strstart s) (ds_insert s) then set_insert s (ds_strstart s) else s in
  slide_hash s.

Definition fwb_read (s : deflate_state) (more : Z) : deflate_state * bool :=
  if Z.eqb (cs_avail_in (ds_strm s)) 0 then (s, true)
  else
    let '(s, n) := read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more in
    let s := set_lookahead s (ds_lookahead s + n) in
    let s :=
      if Z.leb MIN_MATCH (ds_lookahead s + ds_insert s) then
        let str := ds_strstart s - ds_insert s in
        let s := set_ins_h s (arr_get (ds_window s) str) in
        let s := set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 1))) in
        fill_window_insert (Z.to_nat (ds_insert s)) s str
      else s in
    (s, false).

Lemma fwb_eq : forall s w, fill_window_body s w =
  let more := wrap32 (ds_window_size s - ds_lookahead s - ds_strstart s) in
  if Z.leb (w + (ds_w_size s - MIN_LOOKAHEAD)) (ds_strstart s) then fwb_read (fwb_slide s w more) (wrap32 (more + w))
  else fwb_read s more.
Proof.
  intros s w. unfold fill_window_body, fwb_read, fwb_slide. cbv zeta.
  destruct (Z.leb (w + (ds_w_size s - MIN_LOOKAHEAD)) (ds_strstart s)); reflexivity.
Qed.

(** the slide keeps DRELx and WAG; it moves the hash clause down with strstart *)
Lemma fwb_slide_rel : forall B s1 s2 w,
  DRELx s1 s2 -> WAG s1 s2 -> w = ds_w_size s1 -> 512 <= w <= 32768 ->
  ds_window_size s1 = 2 * w -> 0 <= ds_lookahead s1 -> ds_strstart s1 + ds_lookahead s1 <= 2 * w ->
  w + (w - MIN_LOOKAHEAD) <= ds_strstart s1 -> 0 <= ds_hash_size s1 <= arr_len (ds_head s1) ->
  arr_len (ds_prev s1) = w ->
  let more := wrap32 (ds_window_size s1 - ds_lookahead s1 - ds_strstart s1) in
  DRELx (fwb_slide s1 w more) (fwb_slide s2 w more) /\ WAG (fwb_slide s1 w more) (fwb_slide s2 w more)
  /\ (HCB B s1 s2 -> 0 <= B -> ds_strstart s1 + B <= 65536 + w -> HCB B (fwb_slide s1 w more) (fwb_slide s2 w more)).
Proof.
  intros B s1 s2 w DX WG Ew Hw Wsz La Sl Ss Hs Lp more. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in Ss.
  pose proof DX as (C & MS & PM & L & HD & W & PB & SB & FL & FD & FB).
  pose proof C as C'. unfold dcoreq in C'. injection C'; intros.
  destruct L as (Lw & Lpp & Lh & Lb & Llf & Lld & Ldf & Ldd & Lbf & Lbd & Lbc & Lhp & Ldp).
  assert (Emore : more = 2 * w - ds_lookahead s1 - ds_strstart s1)
    by (unfold more; rewrite Wsz; apply wrap32_id; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in Ss; lia).
  assert (En : wrap32 (w - more) = ds_strstart s1 + ds_lookahead s1 - w)
    by (rewrite Emore, wrap32_id by (unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in Ss; lia); lia).
  unfold fwb_slide. cbv zeta. rewrite !slide_hash_eq. pj.
  replace (ds_strstart s2) with (ds_strstart s1) by congruence.
  replace (ds_insert s2) with (ds_insert s1) by congruence.
  replace (ds_w_size s2) with (ds_w_size s1) by congruence.
  replace (ds_hash_size s2) with (ds_hash_size s1) by congruence.
  replace (ds_block_start s2) with (ds_block_start s1) by congruence.
  rewrite En. try rewrite <- Ew.
  assert (Kw : ds_strstart s1 + ds_lookahead s1 <= Z.max (ds_high_water s1) (ds_strstart s1 + ds_lookahead s1)) by lia.
  destruct (ds_strstart s1 - w <? ds_insert s1) eqn:EI; pj.
  all: try replace (ds_w_size s2) with (ds_w_size s1) by congruence;
       try replace (ds_hash_size s2) with (ds_hash_size s1) by congruence;
       try replace (ds_strstart s2) with (ds_strstart s1) by congruence;
       try replace (ds_insert s2) with (ds_insert s1) by congruence.
  all: split; [| split].
  (* DRELx *)
  1, 4: unfold DRELx, dcoreq; pj;
        refine (conj _ (conj _ (conj PM (conj _ (conj _ (conj _ (conj PB (conj SB (conj FL (conj FD FB))))))))));
        [ injection C; intros; tuple_close
        | intros X; rewrite (MS X); reflexivity
        | rewrite !slide_hash_loop_len, !arr_len_blit2;
          exact (conj Lw (conj Lpp (conj Lh (conj Lb (conj Llf (conj Lld (conj Ldf (conj Ldd (conj Lbf (conj Lbd (conj Lbc (conj Lhp Ldp))))))))))))
        | apply slide_hash_loop_agree; [rewrite Z2Nat.id; lia | lia | exact Lh | exact HD]
        | eapply agree_slide_win; [exact WG | exact Lw | lia | lia | lia] ].
  (* WAG *)
  1, 3: unfold WAG; pj; eapply agree_slide_win; [exact WG | exact Lw | lia | lia | lia].
  (* HCB *)
  all: intros (Ins & HC & PA) B0 Bnd; unfold HCB; pj; try rewrite <- Ew; exists (fun p => Ins (p + w) /\ 0 < p);
       rewrite <- Ew in HC, PA; split;
       [ replace (ds_strstart s1 - w + B) with (ds_strstart s1 + B - w) by lia;
         apply hc_inv_slide'; [exact HC | lia | lia | lia | lia | lia]
       | replace (ds_strstart s1 - w + B) with (ds_strstart s1 + B - w) by lia;
         apply slide_hash_loop_prev_agree; [rewrite Z2Nat.id; lia | lia | exact Lp | lia | exact PA] ].
Qed.

(** ** hash_ins and fill_window_insert over DRELx and the hash clause at offset B *)

(** ** hash_ins without DRELh: the relation part (DRELx) and the hash clause at explicit bounds, with no 65536 cap on
    the bound (only on the position): deflate_stored's pending slide (matches 1 at level 0) keeps the clause at
    strstart + w_size, which passes 65536 when w_size = 32768 and strstart > w_size *)
Lemma hash_ins_x : forall s1 s2 p, DRELx s1 s2 ->
  arr_get (ds_window s2) (p + (MIN_MATCH - 1)) = arr_get (ds_window s1) (p + (MIN_MATCH - 1)) ->
  update_hash s2 (ds_ins_h s2) (arr_get (ds_window s2) (p + (MIN_MATCH - 1)))
    = update_hash s1 (ds_ins_h s1) (arr_get (ds_window s1) (p + (MIN_MATCH - 1)))
  /\ DRELx (hash_ins s1 p) (hash_ins s2 p).
Proof.
  intros s1 s2 p DX EW.
  pose proof DX as (C & MS & PM & L & HD & W & PB & SB & FL & FD & FB).
  pose proof C as C'. unfold dcoreq in C'. injection C'; intros.
  assert (Eh : update_hash s2 (ds_ins_h s2) (arr_get (ds_window s2) (p + (MIN_MATCH - 1)))
             = update_hash s1 (ds_ins_h s1) (arr_get (ds_window s1) (p + (MIN_MATCH - 1)))).
  { unfold update_hash. rewrite EW.
    replace (ds_ins_h s2) with (ds_ins_h s1) by congruence.
    replace (ds_hash_shift s2) with (ds_hash_shift s1) by congruence.
    replace (ds_hash_mask s2) with (ds_hash_mask s1) by congruence. reflexivity. }
  split; [exact Eh|].
  unfold hash_ins. cbv zeta. rewrite Eh.
  destruct L as (Lw & Lp & Lh & Lb & Llf & Lld & Ldf & Ldd & Lbf & Lbd & Lbc & Lhp & Ldp).
  unfold DRELx. unfold dcoreq in C |- *. pj.
  refine (conj _ (conj MS (conj PM (conj _ (conj _ (conj W (conj PB (conj SB (conj FL (conj FD FB)))))))))).
  - injection C; intros; tuple_close.
  - rewrite !arr_len_set.
    exact (conj Lw (conj Lp (conj Lh (conj Lb (conj Llf (conj Lld (conj Ldf (conj Ldd (conj Lbf (conj Lbd (conj Lbc (conj Lhp Ldp)))))))))))).
  - apply agree_set; [exact HD | exact Lh].
Qed.

Lemma DRELx_set_insert : forall s1 s2 v, DRELx s1 s2 -> DRELx (set_insert s1 v) (set_insert s2 v).
Proof.
  intros s1 s2 v (C & R). unfold DRELx, dcoreq in *. pj.
  split; [injection C; intros; tuple_close | exact R].
Qed.

Lemma HCF_hash_ins : forall ws hs s p, HCF ws hs s -> HCF ws hs (hash_ins s p).
Proof.
  intros ws hs s p [A1 A2 A3 A4 A5 A6 A7 A8]. unfold hash_ins. cbv zeta.
  constructor; pj; rewrite ?arr_len_set; assumption.
Qed.

Lemma land_wmask_mod : forall p ws, 0 <= p -> (exists k, 0 <= k /\ ws = 2 ^ k) -> Z.land p (ws - 1) = p mod ws.
Proof.
  intros p ws Hp (k & Hk & ->).
  replace (2 ^ k - 1) with (Z.ones k) by (rewrite Z.ones_equiv; lia).
  apply Z.land_ones. exact Hk.
Qed.

Lemma hash_ins_hcw : forall ws hs s1 s2 p Ins X X',
  DRELx s1 s2 -> HCF ws hs s1 ->
  arr_get (ds_window s2) (p + (MIN_MATCH - 1)) = arr_get (ds_window s1) (p + (MIN_MATCH - 1)) ->
  0 <= p < 65536 -> p < X' -> X <= X' ->
  hc_inv Ins X ws (ds_head s1) (ds_prev s1) hs -> prev_agree Ins X ws (ds_prev s1) (ds_prev s2) ->
  hc_inv (fun q => Ins q \/ q = p) X' ws (ds_head (hash_ins s1 p)) (ds_prev (hash_ins s1 p)) hs
  /\ prev_agree (fun q => Ins q \/ q = p) X' ws (ds_prev (hash_ins s1 p)) (ds_prev (hash_ins s2 p)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdDeqDictU1 ()) [] "#5}/p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10Q10g000NS11Q11Q!s7$p-0pB1000Q!sF'1oS12f5f4O2g003;S13f8f7f6O3g004SS14!sO%4mS15!s1%6@S16f6O1g007[S17f5g0088S18g008US19g00:0S1:g00:NS1;O1O2S1<O2S1=O3Q!sp$Q16f7O1Q1=O3!t<$;3S1>g00;NS1?g00;jS1@f6!th$<HS1Af6Q!sy$<dS1BQ!s%Q;O1O1S1CO1S1DO1!s$=S1EO2O2Q1Af7f4O2Q1?f6f5!tT$=IS1F!v>$=g00>cS1Gf;!u~$@<S1Hf;O1f<O6g00AUS1If9f8f>Q1Hf<O1Q!sF%O5g00Bof=f<f;f7f5O5Q1>Q!w,'D@S1Jf<g00EZS1K!s_%!vL'!s3$7f;Q!vh%LO3O3Q1Jf=Q1Kf=!sP/!s3$!sF$O3Q12g00G4S1Mf=f;O2Q1Mf<f;O2!u^%!tK&!so>7f<!tA&N!tA'>Q1Kf>!sP/!s3$N!tA+Q1Mf>f<!t<%=f<!t:+F!u_%HOS1Of=f0O1!tN%f0f>O3O2i201qpB0120S1Pf:fAQ1GQ1Mf?f=O2S1Q!vi$Q1QO1S1Rf@O6Q1IQ!sP'R!sB$Mf>f=O2O1O5O2f0!uW,?Q1Kf?!u,/!s3$7f>!uW&S!uW'@Q1Kf@!sP/!s3$S!uW0Af?!uW%@f?O2O2f<Q12fBfA!vv'g00HiS1TQ!s%~!s%J0Q10O2S1U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&\!s-&]!s-&^!s-&_!s-&`!s-&a!s-&b!s-&c!s-&d!s-&e!s-&f!s-&g!s-&h!s-&i!s-&j!s-&k!s-&l!s-&m!s-&n!s-&o!s-&p!s-&q!s-&r!s-&s!s-&t!s-&u!s-&v!s-&w!s-&x!s-&y!s-&zg00IIS1{O2S1|g00JVS1}Q1{!#4z$~Q!s3,20!s3/1!s3/2g00K8S23O2S24g00LQS25fBO1Q25fCO1O3!y@$OQ1?Q19g00MgS26!s@$2!s:+OHS27!s:%S28O2!#35'PhS29fCO1Q29fDO1O3!#8-&>Q28!sM+RHS2:!sM%:!sM3!#4',SgS2;!{T&B!tO$!s5+!tJ$!tz&!|[$!s@&H!sO1H!sO<G!sO1G!sO:g00U:S2<!sT02<!sT=VZS2=!sT1=!sT=X;S2>!sT1>!sT=Y\S2?!sT1?!sT=[=S2@!sT1@!sT=\^S2A!sT1A!sT=^=S2B!sT1B!sT=_\S2C!sT1C!sT=a9S2D!sT1D!sT,!sQ0bRS2E!sQ1E!sQ'!#9E$!s$5Q1>g00clS2FQ1@g00eAS2!xm$!xt&!y2'4!zs$!sK&f_S2!yc$!z;&!zQ'!sK&g00h>S2I!sA%7Q!s0%g00i^S2J!ta%!yM&Q!yc&!s`,k:S2K!s`+K!s`&lZS2L!s`?!tg%n7S2M!yz&Q!z8&!sG0oPS2N!y?&Q!yU&4!sD'10iS2O!xY&Q!xo&4!vS8!#;p$Q1OfB!#;k/CO3O2!#;f%2Pf?fF!#;f%DfBO2S2!#;f%2QO1S2RfE!#;f$!sP&2!#;f&CfB!#;f024Q25fD!#4F$E!#4F2Q26fFO!#4A'Q27!s5%S2S!#4<&Q29fF!#47$G!#471S!sH':!sH%:!sH3!#3326!tP$!#4,,!t;&T!#407!sR0H!sR'U!#437!sR0G!sR'V!sR52<!sR02<!sR'W!sR6=!sR1=!sR'X!sR6>!sR1>!sR'Y!sR6?!sR1?!sR'Z!sR6@!sR1@!sR'[!sR6A!sR1A!sR'\!sR6B!sR1B!sR']!sR6C!sR1C!sR'^!sR6D!sR1D!sR'_!#3|0Q2E!sO1E!sO'`!#3z?!}$%Q2!xR$!xY&!xo'!}f,Q2!yF$!yy&!z7'!sF'2I!s<%7!s0'2J!tK%!x}&!y;'!sV+K!sV+!s0%2L!sV@1@Q!#3R$!sB$=!sB4N!xa&!xw'!#3M%Q!#3H$!s?$!x8%!#3H:!}t-GO!}t0!s5$S2a!}t/G!}t%H!}t2a!}t,!sH$:!sH3!xH,T!wk&1!t>&!xe0U!sC'H!sC6V!sC'G!sC6W!xj'<!sC6X!sC'=!sC6Y!sC'>!sC6Z!sC'?!sC6[!sC'@!sC6\!sC'A!sC6]!|9,!sC5^!|&,!sC5_!{s,!sC+!s@%`!{d,!s@&O!{_8!{a2G!{Z%G!{h+!{a2!s?$6!s,'F!{a1G!{a+!xe$J!tH%!wK&!#5g&!{a-!sV'!s0%2L!sV@!{a+!sB$=!sB4N!w\&!#5K&!{a1!s?$!#4d$4!uw7!#<%'F!#<%/G!#<%-bfCfJ!#<%%HfFO2S2c!#<%%cO1S2dfI!#<%%!sP%2d!#<%%GfF!#<%-!|r-IO!|r0!s5$!|o/I!|o%J!|M2!sV'J!se%!|{'J!|{%K!#;qB!tD%!s5+!sl$S2e!#6q41H!sR1H!sR'f!sR6G!sR1G!sR'g!#7q5<!sR02<!sR'h!sR6=!sR1=!sR'i!sR6>!sR1>!sR'j!sR6?!sR1?!sR'k!sR6@!sR1@!sR'l!sR6A!sR1A!sR'm!sR6B!sR1B!sR'n!sR6C!sR1C!sR'o!sR6D!sR1D!sR'pO!#;q3!sO0E!sO'q!#36IJ!#3/$!s,&I!#363!s?$6!s,'I!#360J!#36'!zx$J!tK%!x}&!y;'!#36,!sV'!s0%2L!sV@!#36'!sB$=!sB4N!xa&!xw'!#360!s?$!x8%!#368!}9'KO!}90K!}9%L!}9;e!w0&16!s`%!x&0f!sC'H!sC6g!sC'G!sC6h!x/'<!sC6i!sC'=!sC6j!sC'>!sC6k!sC'?!sC6l!sC'@!sC6m!sC'A!sC6n!{V,!sC5o!{G,!sC5p!{8,!sC+!s@%q!{%,!s@&O!z~GK!zw%K!{,+!z~2!s?$6!s,'J!z~1K!z~+!xe$J!tH%!wK&!#5+&!z~-!sV'!s0%2L!sV@!z~+!sB$=!sB4N!w\&!#4h&!z~1!s?$!#4%$4!uu5!#;4'J!#;4/K!#;4-rfGfN!#;4%LfJO2S2s!#;4%sO1S2tfM!#;4%!sP%2t!#;4%KfJ!#;4-!|7'M!|71M!|7%N!#:JB!s]%!s5+NO1O2S2u!#5J41H!sR1H!sR'v!sR6G!sR1G!sR'w!#6J5<!sR02<!sR'x!sR6=!sR1=!sR'y!sR6>!sR1>!sR'z!sR6?!sR1?!sR'{!sR6@!sR1@!sR'|!sR6A!sR1A!sR'}!sR6B!sR1B!sR'~!sR6C!sR1C!sR&30!sR6D!sR1D!sR'1O!#:J3!sO0E!sO'!~JKN!~C%!s,&M!~J4!s?$6!s,'M!~J1N!~J+N!~J%!tK$!x}&!y;'!~J-!sV'!s0%2L!sV@!~J+!sB$=!sB4N!xa&!xw'!~J1!s?$!x8%!~J7!w5+u!vX&16fOO!#6X2v!sC'H!sC6w!sC'G!sC6x!wW'<!sC6y!sC'=!sC6z!sC'>!sC6{!sC'?!sC6|!sC'@!sC6}!sC'A!sC6~!z~,!sC43!z~-!sC51!z`,!sC+!s@%!zQ-!s@&O!zNGO!zG%O!zU+!zN2!s?$6!s,'N!zN1O!zN+O!zN%O!yv'!s6$<!sV1K!sV+!s0%2L!sV@!zN+!sB$=!sB4N!w\&!#48&!zN1!s?$!#3Q$4!zL4!#9p&N!#9p/O!#9p,33fKfR!#9p%PfNO2S34!#9p$34O1S35fQ!#9p$!sP&35!#9p%OfN!#9p-!#3n016fPO!#8B,6fQ!y34!{h'!sO0H!sO<G!sO1G!sO;2<!sO02<!sO<=!sO1=!sO<>!sO1>!sO<?!sO1?!sO<@!sO1@!sO<A!sO1A!sO<B!sO1B!sO<C!sO1C!sO<D!sO1D!sO,!sL/E!sL1E!sL'!}KHR!}D%!s,&Q!}K4!s?$6!s,'Q!}K1R!}K+R!}K%R!tW%<!s6%<!sV1K!sV+!s0%2L!sV@!}K+!sB$=!sB4!}K$!sB$!xS%!}K1!s?$!wr%4!us<S!ul%S!uz+!us2!s?$6!s,'R!us1S!us+S!us%S!uC'!s6$<!sV1K!sV+!s0%2L!sV@!us+!sB$=!sB4!us$!sB$?!sB&!us/!s?$!uz$!us/Q!#4>-R!#4>/S!#4>-6fOfV!#4>%TfRO2S37!#4>%7O1S38fU!#4>%!sP%38!#4>%SfR!#4>,!w++U!v}%!s,&T!w+4V!v}%!s,&U!w+1V!w++V!w+%V!vT'!s6$<!sV1K!sV+!s0%2L!sV@!w++!sB$=!sB4!w+$!sB$?!sB&!w+/!s?$A!s?%!w+2!#7-0V!}U-16fWO!#7-:!sO0H!sO<G!sO1G!sO;!uk%!~x,<!sO<=!sO1=!sO<>!sO1>!sO<?!sO1?!sO<@!sO1@!sO<A!sO1A!sO<B!sO1B!sO<C!sO1C!sO<D!sO1D!sO,!#7-0!sL0E!sL'O2!s$7Q!}D/V!}D0W!}D/9fSfZ!}D&XfVO2S3:!}D&:O1S3;fY!}D&!sP%3;!}D&WfV!}D+5!zQ3XO!zQ0YO!zQ;Y!sO/HfZO1O2S3<!zT8!sR0G!sR'=!zW8!sR/2<!sR'>!zZ8!sR0=!sR'?!z]8!sR0>!sR'@!z`8!sR0?!sR'A!zc8!sR0@!sR'B!zf8!sR0A!sR'C!zi8!sR0B!sR'D!zl8!sR0C!sR'E!zo8!sR0D!sR'F!zr5!sO0E!sO'G!zu@!sh$3<!s\&1Hf[O!yV23=!sC'G!sC6>!t>'<!sC6?!sC'=!sC6@!sC'>!sC6A!sC'?!sC6B!sC'@!sC6C!wt,!sC5D!we,!sC5E!wV,!sC5F!wG,!sC+!s@%G!w8,!s@&!w3<!#3&&Z!#3&/[!#3&-HfWf^!#3&%\fZO2S3I!#3&%IO1S3Jf]!#3&%!sP%3J!#3&%[fZ!$CK3!xC+\O!~Y0]O!#3&8G!s@%!s5,^!yY%K!zV6<!sR02<!sR'L!sR6=!sR1=!sR'M!sR6>!sR1>!sR'N!sR6?!sR1?!sR'O!sR6@!sR1@!sR'P!sR6A!sR1A!sR'Q!sR6B!sR1B!sR'R!sR6C!sR1C!sR'S!sR6D!sR1D!sR'TO!~V4!sO0E!sO'U!zG>!zx%K!sZ&1Gf_O!{W3L!sw'<!sC6M!sC'=!sC6N!sC'>!sC6O!sC'?!sC6P!wd,!sC5Q!wU,!sC5R!wF,!sC5S!w7,!sC5T!w$,!sC+!s@%U!vq,!s@&O!~5A^!~50_!~5/Vf[fb!~5&`f^O2S3W!~5&WO1S3Xfa!~5&!sP%3X!~5&_f^!~5;Gf`O!}d0aO!~582<!s@%!s5,b!sO:=!sO1=!sO<>!sO1>!sO<?!sO1?!sO<@!sO1@!sO<A!sO1A!sO<B!sO1B!sO<C!sO1C!sO<D!sO1D!sO,!sL/E!sL1E!sL'!yS5fMQ!$?3'bO1Q25fcO1O3g012CS3YQ2!s~%4Q1TQ22Q23!yp$!s4$!$MO'Q10f1!s9$0!s94!$N7+!s9,|!s95zQ1{!s4,yQ10!s4,x!s40w!s40v!s40u!s40t!s40s!s40r!s40q!s40p!s40o!s40n!s40m!s40l!s40k!s40j!s40i!s40h!s40g!s40f!s40e!s40d!s40c!s40b!s40a!s40`!s40_!s40^!s40]!s40\!s40[!s40Z!s40Y!s40X!s40W!s40V!s40U!s400!s4'f1i211pi221zn2001121000120122122!s:31!s:~!s:$1!s:~!s:~!s:~!s:21!s:~!s:~!s:~!s:ci231b!s?63i241o!s?64!s:_i251c!s?65i261epB0126g012`S3Z!#8e%3Z!#8`-3Z!#8[-3Z!#8V-3Z!#8Q-3Z!#8L%3Z!#8G%3Z!#8B%3Z!#8=%3Z!#88%3Z!#83%3Z!#8-%3Z!#8%%3Z!#7|%3Z!#7w%3Z!#7r%3Z!#7m%3Z!#7h%3Z!#7c%3Z!#7^%3Z!#7Y%3Z!#7T%3Z!#7O%3Z!#7J%3Z!#7E%3Z!#7@%3Z!#7;%3Z!#76%3Z!#71%3Z!#7+%3Z!#7#%3Z!#6z%3Z!#6u%3Z!#6p%3Z!#6k%3Z!#6f%3Z!#6a%3Z!#6\%3Z!#6W%3Z!#6R%3Z!#6M%3Z!#6H%3Z!#6C%3!#77%g013@S3[fcO1g014[S3\fc!#b[$I!s/'J!s/%g016@S3]!s4+7YS3^!s4+94S3_!s4+:OS3`!s4+;nS3a!s4+=IS3b!s4+>dS3c!s4+@?S3d!tG&1K!tP'G!sF+A_S3e!s4+C=S3f!s4+D[S3g!s4+F:S3h!sg'6!s=+GZS3i!s4+I>S3j!s4+J[S3k!sY'7!s=+L9S3l!s4+M^S3m!s4+OAS3n!s4+P[S3o!s4+R8S3p!s4+SWS3q!t''!uP+L!sF+U6S3r!s4+VRS3s!s4+WnS3t!s4+YMS3u!s4+ZiS3v!s4+\DS3w!s4+]_S3x!t9'H!s=+_<S3y!s4+`YS3z!s4+b8S3{!s4+cUS3|!s4+e2S3}!s4+fVS3~!t'&!~E~!~E~!~E~!~E~!~EVQ3[fdO1Q3\fd!x{%I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S40f0O6!#Tx&[fcO1!wm&O3Q!#Mp~!#Mp~!#Mp~!#Mp~!#Mp~!#Mp~!#Mp~0f1f0!#LZ2!#Mf~!#Mf~!#Mf~!#Mf~!#Mf~!#Mf~!#Mf~!#Mf~!#Mf&!s:63!s:64!s:r5!#MR$Q40Q!#B1~!#B1~!#B1~!#B1~!#B1Ue!#B1$e!#>M$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S41f1!#B1+\fd!wf,!#B1~!#B1~!#B1~!#B1~!#B1~!#B1~!#B1u!#A{4!#9W$!s:~1!s:~!s:~!s:~!s:21!s:~!s:~!s:~!s:v!#Ag~!#Ag3!#AP$!#Ag~!#Ag~!#Ag~!#Ag~!#AgQf!#=#$f!#>'$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S42f2!#Ag'!#F?$!w]'!#Ag~!#Ag~!#Ag~!#Ag~!#Ag~!#Ag~!#Agg!#AY~!#:A-!s:~!s:~!s:~!s:&1!s:~!s:~!s:~!s:v!#AE~!#AE32Q!#AE~!#AE~!#AE~!#AE~!#AEUg!#AE$g!#=a$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S43f3!#AE+Jff!$l3$g!#AE~!#AE~!#AE~!#AE~!#AE~!#AE~!#AE\!#A7~!#A7~!#A7~!#A7z1!s:~!s:~!s:~!s:v!#@{~!#@{3!#@r$!#@{~!#@{~!#@{~!#@{~!#@{Qh!#@{$h!#=?$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S44f4!#v'+]fgO1!wK'!#@{~!#@{~!#@{~!#@{~!#@{~!#@{~!#@{K!#@mm1!s:~!s:~!s:y1!s:~!s:~!s:~!s:v!#@Y~!#@Y3!$Ri~!$Ri~!$Ri~!$Ri~!$RiWi!#@Y$i!#<u$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S45f5!#@Y+^fhO1!wB'!#@Y~!#@Y~!#@Y~!#@Y~!#@Y~!#@Y~!#@Y=!#@K~!#@K~!#@K~!#@KR1!s:~!s:~!s:~!s:v!#@7~!#@735Q!#@7~!#@7~!#@7~!#@7~!#@7Uj!#@7$j!#<S$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S46f6!#@7+_fiO1!w9'!#@7~!#@7~!#@7~!#@7~!#@7~!#@7~!#@7/!#@%~!#@%~!#@%~!#@%>1!s:~!s:~!s:~!s:v!#?m~!#?m36Q!#?m~!#?m~!#?m~!#?m~!#?mUk!#?m$k!#<1$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S47f7!#?m+`fjO1!w0'!#?m~!#?m~!#?m~!#?m~!#?m~!#?m}!#?_~!#?_~!#?_~!#?_&1!s:~!s:~!s:~!s:v!#?K~!#?K37Q!#?K~!#?K~!#?K~!#?K~!#?KUl!#?K$l!#;g$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S48f8!#?K+afkO1!w#'!#?K~!#?K~!#?K~!#?K~!#?K~!#?Ko!#?=Y1!s:~!s:~!s:=1!s:~!s:~!s:~!s:v!#?%~!#?%38Q!#?%~!#?%~!#?%~!#?%~!#?%Um!#?%$m!#;E$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S49f9!#?%+bflO1!vv'!#?%~!#?%~!#?%~!#?%~!#?%~!#?%a!#>s~!#>s~!#>s^1!s:~!s:~!s:~!s:v!#>_~!#>_39Q!#>_~!#>_~!#>_~!#>_~!#>_Un!#>_$n!#:{$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S4:f:!#>_+cfmO1!vm'!#>_~!#>_~!#>_~!#>_~!#>_~!#>_S!#>Q~!#>Q~!#>QJ1!s:~!s:~!s:~!s:v!#>=~!#>=3:Q!#>=~!#>=~!#>=~!#>=~!#>=Uo!#>=$o!#:Y$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S4;f;!#>=+dfnO1!vd'!#>=~!#>=~!#>=~!#>=~!#>=~!#>=E!#>/~!#>/~!#>/61!s:~!s:~!s:~!s:v!#=s~!#=s3;Q!#=s~!#=s~!#=s~!#=s~!#=sUp!#=s$p!#:7$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S4<f<!#=s'!#AI$!v['!#=s~!#=s~!#=s~!#=s~!#=s~!#=s7!#=e~!#=e~1!s:~!s:~!s:~!s:v!#=Q~!#=Q3<Q!#=Q~!#=Q~!#=Q~!#=Q~!#=QUq!#=Q$q!#9m$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S4=f=!%i>+GfpO1!vR'!#=Q~!#=Q~!#=Q~!#=Q~!#=Q~!#=Q%!#=C~!#=Cj1!s:~!s:~!s:~!s:v!#=/~!#=/3=Q!#=/~!#=/~!#=/~!#=/~!#=/Ur!#=/$r!#9K$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S4>f>!#jO+efqO1!vI'!#=/~!#=/~!#=/~!#=/~!#=/w!#<y~!#<yV1!s:~!s:~!s:~!s:v!#<e~!#<e3>Q!#<e~!#<e~!#<e~!#<e~!#<eUs!#<e$s!#9%$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S4?f?!#<e+ffrO1!v@'!#<e~!#<e~!#<e~!#<e~!#<ei!#<W~!#<WB1!s:~!s:~!s:~!s:v!#<C~!#<C3?Q!#<C~!#<C~!#<C~!#<C~!#<CUt!#<C$t!#8_$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S4@!,Fk$!#<C$gfsO1!v7'!#<C~!#<C~!#<C~!#<C~!#<C[!#<5~!#<5-1!s:~!s:~!s:~!s:v!#;y~!#;y3@Q!#;y~!#;y~!#;y~!#;y~!#;yUu!#;y$u!#8=$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S4AfA!#;y+hftO1!v-'!#;y~!#;y~!#;y~!#;y~!#;yM!#;kv1!s:~!s:~!s:~!s:v!#;W~!#;W3AQ!#;W~!#;W~!#;W~!#;W~!#;WUv!#;W$v!#7s$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S4BfB!$9_+6fuO1!u}'!#;W~!#;W~!#;W~!#;W~!#;W?!#;Ib1!s:~!s:~!s:~!s:v!#;5~!#;53BQ!#;5~!#;5~!#;5~!#;5~!#;5Uw!#;5$w!#7Q$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S4CfC!#Of+ifvO1!ut'!#;5~!#;5~!#;5~!#;5~!#;51!#;#E!#6w<!s:~!s:~!s:~!s:f!#:k~!#:k3CQ!#:k~!#:k~!#:k~!#:k~!#:kUx!#:k$x!#7/$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S4DfD!#:k+jfwO1!uk'!#:k~!#:k~!#:k~!#:k~!#:];!#8m~!#8m~!#8mC!s:~!s:T!#:I~!#:I3DQ!#:I~!#:I~!#:I~!#:I~!#:IUy!#:I$y!#6e$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S4E!->v$!#:I$kfxO1!ub'!#:I~!#:I~!#:I~!#:Iqf0!#5#/0!#6[O!s:~!s:~!s:~!s:>!#:#~!#:#3EQ!#:#~!#:#~!#:#~!#:#~!#:#Uz!#:#$z!#6C$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S4FfF!#uF+7fyO1!uY'!#:#~!#:#~!#:#~!#:#c!#9q~!#9q~!#9q~!#9qc!#9]~!#9]3FQ!#9]~!#9]~!#9]~!#9]~!#9]U!w+$\f{!#5y$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S4GfG!#L^+lfzO1!uP'!#9]~!#9]~!#9]~!#9]U!#9O~!#9O~!#9O~!#9OO!#9;~!#9;3GQ!#9;~!#9;~!#9;~!#9;~!#9;U|!#9;$|!#5W$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S4HfH!#9;+mf!{l$!uG%!#9;~!#9;~!#9;~!#9;G!#9,~!#9,~!#9,~!#9,;!#8q~!#8q3HQ!#8q~!#8q~!#8q~!#8q~!#8qU}!#8q$}!#55$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S4I!-s[$!#8q$nf|O1!u>'!#8q~!#8q~!#8q~!#8q9!#8c~!#8c~!#8c~!s%$!#8O~!#8O3IQ!#8O~!#8O~!#8O~!#8O~!#8OU~!#8O$~!#4k$I!s/'J!s/&3]!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/&1K!t$'G!sA'e!s/'f!s/'g!s/'h!sS'6!s8'i!s/'j!s/'k!sJ'7!s8'l!s/'m!s/'n!s/'o!s/'p!s/'q!se'!tg+L!sA'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!sn'H!s8'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/%S4JfJ!#8O+of}O1!u5'!#8O~!#8O~!#8O~!#8O'!#8A~!#8A~!#8Ao!#8,~!#8,3JQ!#8,~!#8,~!#8,~!#8,~!#8,Tp+01@O1Q3\!s0&O4Q2I!s2-J!s2,3]!s2-^!s2-_!s2-`!s2-a!s2-b!s2-c!s2-d!s2,1K!tF-G!sJ-e!s2-f!s2-g!s2-h!sb-6!s>-i!s2-j!s2-k!sV-7!s>-l!s2-m!s2-n!s2-o!s2-p!s2-q!sz-!uB/L!sJ-r!s2-s!s2-t!s2-u!s2-v!s2-w!s2-x!t--H!s>-y!s2-z!s2-{!s2-|!s2-}!s2-~!s2+S4KfK!#9\+pf~O1!ub-!#9_~!#9_~!#9_y!#9Q~!#9Q~!#9Q[!#9=~!#9=3KQ!#9=~!#9=~!#9=~!#9=~!#9=XA!#9='A!#4E$I!s2-J!s2,!#9=$!s2&^!s2-_!s2-`!s2-a!s2-b!s2-c!s2-d!s2,!#9=$!tF&G!sJ-e!s2-f!s2-g!s2-h!sb-6!s>-i!s2-j!s2-k!sV-7!s>-l!s2-m!s2-n!s2-o!s2-p!s2-q!sz-!uB/L!sJ-r!s2-s!s2-t!s2-u!s2-v!s2-w!s2-x!t--H!s>-y!s2-z!s2-{!s2-|!s2-}!s2-~!s2+S4LfL!#9=+!#;f&!uY-!#9@~!#9@~!#9@k!#92~!#92~!#92G!#8v~!#8v3LQ!#8v~!#8v~!#8v~!#8v~!#8vXB!#8v'!/tF%I!s2-J!s2,!#8v$!s2&^!s2-_!s2-`!s2-a!s2-b!s2-c!s2-d!s2,!#8v$!tF&G!sJ-e!s2-f!s2-g!s2-h!sb-6!s>-i!s2-j!s2-k!sV-7!s>-l!s2-m!s2-n!s2-o!s2-p!s2-q!sz-!uB/L!sJ-r!s2-s!s2-t!s2-u!s2-v!s2-w!s2-x!t--H!s>-y!s2-z!s2-{!s2-|!s2-}!s2-~!s2+S4M!/Oc$!#8W$!#;;&!uM-!#8v~!#8v~!#8v]!#8h~!#8h~!#8h3!#8T~!#8T3MQ!#8T~!#8T~!#8T~!#8T~!#8TXC!#8T'C!#3\$I!s2-J!s2,!#8T$!s2&^!s2-_!s2-`!s2-a!s2-b!s2-c!s2-d!s2,!#8T$!tF&G!sJ-e!s2-f!s2-g!s2-h!sb-6!s>-i!s2-j!s2-k!sV-7!s>-l!s2-m!s2-n!s2-o!s2-p!s2-q!sz-!uB/L!sJ-r!s2-s!s2-t!s2-u!s2-v!s2-w!s2-x!t--H!s>-y!s2-z!s2-{!s2-|!s2-}!s2-~!s2+S4NfN!#8T+!#:e&!uA-!#8T~!#8T~!#8TO!#8F~!#8F{!#82~!#823NQ!#82~!#82~!#82~!#82~!#82XD!#82'D!#3:$I!s2-J!s2,!#82$!s2&^!s2-_!s2-`!s2-a!s2-b!s2-c!s2-d!s2,!#82$!tF&G!sJ-e!s2-f!s2-g!s2-h!sb-6!s>-i!s2-j!s2-k!sV-7!s>-l!s2-m!s2-n!s2-o!s2-p!s2-q!sz-!uB/L!sJ-r!s2-s!s2-t!s2-u!s2-v!s2-w!s2-x!t--H!s>-y!s2-z!s2-{!s2-|!s2-}!s2-~!s2+S4OfO!#[X+!#:7&!u5-!#82~!#82~!#82A!#7|~!#7|g!#7h~!#7h3OQ!#7h~!#7h~!#7h~!#7h~!#7hXE!#7h'!0CC%I!s2-J!s2,!#7h$!s2&^!s2-_!s2-`!s2-a!s2-b!s2-c!s2-d!s2,!#7h$!tF&G!sJ-e!s2-f!s2-g!s2-h!sb-6!s>-i!s2-j!s2-k!sV-7!s>-l!s2-m!s2-n!s2-o!s2-p!s2-q!sz-!uB/L!sJ-r!s2-s!s2-t!s2-u!s2-v!s2-w!s2-x!t--H!s>-y!s2-z!s2-{!s2-|!s2-}!s2-~!s2+S4PfP!#7h+!#9a&!u%-!#7h~!#7h~!#7h3!#7Z~!#7ZS!#7F~!#7F3PQ!#7F~!#7F~!#7F~!#7F~!#7FXF!#7F'!0K$%I!s2-J!s2,!#7F$!s2&^!s2-_!s2-`!s2-a!s2-b!s2-c!s2-d!s2,!#7F$!tF&G!sJ-e!s2-f!s2-g!s2-h!sb-6!s>-i!s2-j!s2-k!sV-7!s>-l!s2-m!s2-n!s2-o!s2-p!s2-q!sz-!uB/L!sJ-r!s2-s!s2-t!s2-u!s2-v!s2-w!s2-x!t--H!s>-y!s2-z!s2-{!s2-|!s2-}!s2-~!s2+S4Q!0$]$!#7F$!#93&!tu-!#7F~!#7F~!#78~!#78B!#6|~!#6|3QQ!#6|~!#6|~!#6|~!#6|~!#6|XG!#6|'G!~+%I!s2-J!s2,!#6|$!s2&^!s2-_!s2-`!s2-a!s2-b!s2-c!s2-d!s2,!#6|$!tF&G!sJ-e!s2-f!s2-g!s2-h!sb-6!s>-i!s2-j!s2-k!sV-7!s>-l!s2-m!s2-n!s2-o!s2-p!s2-q!sz-!uB/L!sJ-r!s2-s!s2-t!s2-u!s2-v!s2-w!s2-x!t--H!s>-y!s2-z!s2-{!s2-|!s2-}!s2-~!s2+S4RfR!#6|+!#8]&!ti-!#6|~!#6|s!#6n~!#6n'!#6Z~!#6Z3RQ!#6Z~!#6Z~!#6Z~!#6Z~!#6ZXH!#6Z'H!}b%I!s2-J!s2,!#6Z$!s2&^!s2-_!s2-`!s2-a!s2-b!s2-c!s2-d!s2,!#6Z$!tF&G!sJ-e!s2-f!s2-g!s2-h!sb-6!s>-i!s2-j!s2-k!sV-7!s>-l!s2-m!s2-n!s2-o!s2-p!s2-q!sz-!uB/L!sJ-r!s2-s!s2-t!s2-u!s2-v!s2-w!s2-x!t--H!s>-y!s2-z!s2-{!s2-|!s2-}!s2-~!s2+S4SfS!#6Z+!#8/&!t]-!#6Z~!#6Ze!#6Ls!#68~!#683SQ!#68~!#68~!#68~!#68~!#68XI!#68'!0m\%I!s2-J!s2,!#68$!s2&^!s2-_!s2-`!s2-a!s2-b!s2-c!s2-d!s2,!#68$!tF&G!sJ-e!s2-f!s2-g!s2-h!sb-6!s>-i!s2-j!s2-k!sV-7!s>-l!s2-m!s2-n!s2-o!s2-p!s2-q!sz-!uB/L!sJ-r!s2-s!s2-t!s2-u!s2-v!s2-w!s2-x!t--H!s>-y!s2-z!s2-{!s2-|!s2-}!s2-~!s2+S4TfT!#68+!#7Y&!tQ-!#68~!#68W!#6&_!#5n~!#5n3TQ!#5n~!#5n~!#5n~!#5n~!#5nXJ!#5n'!0tL%I!s2-J!s2,!#5n$!s2&^!s2-_!s2-`!s2-a!s2-b!s2-c!s2-d!s2,!#5n$!tF&G!sJ-e!s2-f!s2-g!s2-h!sb-6!s>-i!s2-j!s2-k!sV-7!s>-l!s2-m!s2-n!s2-o!s2-p!s2-q!sz-!uB/L!sJ-r!s2-s!s2-t!s2-u!s2-v!s2-w!s2-x!t--H!s>-y!s2-z!s2-{!s2-|!s2-}!s2-~!s2+S4U!0Xy$!#5n$!#7'&!tE-!#5n~!#5nI!#5`K!#5L~!#5L3UQ!#5L~!#5L~!#5L~!#5L~!#5LXK!#5L'K!|T%I!s2-J!s2,!#5L$!s2&^!s2-_!s2-`!s2-a!s2-b!s2-c!s2-d!s2,!#5L$!tF&G!sJ-e!s2-f!s2-g!s2-h!sb-6!s>-i!s2-j!s2-k!sV-7!s>-l!s2-m!s2-n!s2-o!s2-p!s2-q!sz-!uB/L!sJ-r!s2-s!s2-t!s2-u!s2-v!s2-w!s2-x!t--H!s>-y!s2-z!s2-{!s2-|!s2-}!s2-~!s2+S4VfV!$M>+!#6U&!t9-!#5L'{!#5L0{!#5L4{!#5L4{!#5L4{!#5L4{!#5L/{!#5>9!#5&~!#5&3VQ!#5&~!#5&~!#5&~!#5&~!#5&XL!#5&'L!|2%I!s2-J!s2,!#5&$!s2&^!s2-_!s2-`!s2-a!s2-b!s2-c!s2-d!s2,!#5&$!tF&G!sJ-e!s2-f!s2-g!s2-h!sb-6!s>-i!s2-j!s2-k!sV-7!s>-l!s2-m!s2-n!s2-o!s2-p!s2-q!sz-!uB/L!sJ-r!s2-s!s2-t!s2-u!s2-v!s2-w!s2-x!t--H!s>-y!s2-z!s2-{!s2-|!s2-}!s2-~!s2+S4WfW!#5&%{!#6#+!t,-!#5&'!}`&!#5//!s:%!#544!s>&!#593!s>/!#5>-!s>0|!s>5!#5:7!#4~{WQ!#4~~!#4~~!#4~~!#4~~!#4~XM!#4~'!1;R%I!s2-J!s2,!#4~$!s2&^!s2-_!s2-`!s2-a!s2-b!s2-c!s2-d!s2,!#4~$!tF&G!sJ-e!s2-f!s2-g!s2-h!sb-6!s>-i!s2-j!s2-k!sV-7!s>-l!s2-m!s2-n!s2-o!s2-p!s2-q!sz-!uB/L!sJ-r!s2-s!s2-t!s2-u!s2-v!s2-w!s2-x!t--H!s>-y!s2-z!s2-{!s2-|!s2-}!s2-~!s2+S4XfX!#4~%!}A'!#5t&!s~-!#5'~!#5'3!#4ks!#4W'XQ!#4W~!#4W~!#4W~!#4W~!#4WXN!#4W'!1A[%I!s2-J!s2,!#4W$!s2&^!s2-_!s2-`!s2-a!s2-b!s2-c!s2-d!s2,!#4W$!tF&G!sJ-e!s2-f!s2-g!s2-h!sb-6!s>-i!s2-j!s2-k!sV-7!s>-l!s2-m!s2-n!s2-o!s2-p!s2-q!sz-!uB/L!sJ-r!s2-s!s2-t!s2-u!s2-v!s2-w!s2-x!t--H!s>-y!s2-z!s2-{!s2-|!s2-}!s2-~!s2+S4Y!1-^$!#4W,!#5A&!sr-!#4Ww!#4?_!#4''YQ!#4'~!#4'~!#4'~!#4'~!#4'XO!#4''O!{3%I!s2-J!s2,!#4'$!s2&^!s2-_!s2-`!s2-a!s2-b!s2-c!s2-d!s2,!#4'$!tF&G!sJ-e!s2-f!s2-g!s2-h!sb-6!s>-i!s2-j!s2-k!sV-7!s>-l!s2-m!s2-n!s2-o!s2-p!s2-q!sz-!uB/L!sJ-r!s2-s!s2-t!s2-u!s2-v!s2-w!s2-x!t--H!s>-y!s2-z!s2-{!s2-|!s2-}!s2-~!s2+S4ZfZ!#4'1!#4a&!sf-!#4'_!#3kK!#3W'ZQ!#3W~!#3W~!#3W~!#3W~!#3WXP!#3W'P!z_%I!s2-J!s2,!#3W$!s2&^!s2-_!s2-`!s2-a!s2-b!s2-c!s2-d!s2,!#3W$!tF&G!sJ-e!s2-f!s2-g!s2-h!sb-6!s>-i!s2-j!s2-k!sV-7!s>-l!s2-m!s2-n!s2-o!s2-p!s2-q!sz-!uB/L!sJ-r!s2-s!s2-t!s2-u!s2-v!s2-w!s2-x!t--H!s>-y!s2-z!s2-{!s2-|!s2-}!s2-~!s2+S4[f[!#3W1!#4%&!sZ-!#3W&23!#3R/23f0!#357!~y+[Q!~y~!~y~!~y~!~y~!~y]Q!~y+!1\g%I!s2-J!s2,!~y%!s2&^!s2-_!s2-`!s2-a!s2-b!s2-c!s2-d!s2,!~y%!tF&G!sJ-e!s2-f!s2-g!s2-h!sb-6!s>-i!s2-j!s2-k!sV-7!s>-l!s2-m!s2-n!s2-o!s2-p!s2-q!sz-!uB/L!sJ-r!s2-s!s2-t!s2-u!s2-v!s2-w!s2-x!t--H!s>-y!s2-z!s2-{!s2-|!s2-}!s2-~!s2+f\!~v%23!#37+!sF-3!sB0Q!sB+R!sB'!#3V0R!s0+S!sG4|!s=&!s0&T!sG4{!s=&!s0&U!sG4z!s=&!s0&V!sG+!#j9&VO!#j9&W!sB+!#xY&W!#xY'X!sB-!v|%XO!$/C&Y!sB/w!s8&!s0&Z!sB/v!s8&!s0&[!sB/u!s8&!s0&\!sB/t!s8&!s0&]!sB/s!s8&!s0&^!sB/r!s8&!s0&_!uV/L!s8&!s0&`!sB/K!s8&!s0&a!sz/q!s8&!s0&b!sB/p!s8&!s0&c!sB/o!s8&!s0&d!sB/n!s8&!s0&e!sB/m!s8&!s0&f!sB/l!s8&!s0&g!u:/7!s8&!s0&h!s^/k!s8&!s0&i!sB/j!s8&!s0&j!sB/i!s8&!s0&k!t>/6!s8&!s0&l!s^/h!s8&!s0&m!sB/g!s8&!s0&n!sB/f!s8&!s0&o!sB/e!s8&!s0%20!tZ/G!s8&!s0&1!sB-1K!s8&!s0&2!sz/d!s8&!s0&3!sB/c!s8&!s0&4!sB/b!s8&!s0&5!sB/a!s8&!s0&6!sB/`!s8&!s0&7!sB/_!s8&!s0&8!sB/^!s8&!s0&9!sB/]!s8&!s0&:!v6/J!s8&!s0&;!sB/I!s8&!s0&<!sz/\!s8&!s0&=!sB/[!s8&!s0&>!sB%3p+02Ap+02@p+02?!1Lt-!sM$!1Lw-!sH$!1Lz,4!t4$;p+02B!1M$$!so+>O2S4]O1Q1HQ4]O1S4!ux$AO6Q1IQ!s_04^!1M7$!t+$!sb&!1M=$p+0!2l<&!w\&GO1p+02IO3g01goS4_!ty$!2Jo'@f0O2S4`!s[%p+02Kg01hIS4aQ1:!2{X,4b!sP%cO3O2i271k!uJ$7!28+'!yT%IO1Q18!sn$!sf$;!1JE51Hp+02JO1!u#%L!{E2K!u%%!s=$?!sk'p+02M!t:,f!s6%!t:'N!t:=!sy$N!t:'OO3Q!uy/!uo/RQ!uS%!uN%Q1AQ1!w`$RO2f6!sV6T!sV&!vi,1O2S4d!sH,UQ4aQ4bf!te&!sw'V!2;i'@f3!uJ'p+02X!sV&4O2!wv$hfS4eQ10!s=&5O2S4f!tX$!xP-XO1f0O!~+1Y!v8$f1!wIBZO1O2f!sB$F!sq$p+02Wf3!vT&[!zL$!s0&p+02\!zK$!t/$!sU$f4!sF&\!sP/O5!ua%f5O2i282PApB1128i292HC!s2$9i2:3Hpl!s3$:i2;3Hwm!s3$;i2<3Hws!s3$<i2=2ws!wW$=!uk0WO1Q4f!ul2X!ul$!vK&6O2!utBYO!wv$g!sW&7O!v#,Wp+02V!s?&8O2!v/&Z!u]+Z!v/%[!v/+!vY%!sX&9O2!v,,!w2-5g01iDS4hQ4bf:g01ilS4i!ti$!#@B%!sW$!s0%!#>f,g01jSS4j!sJ,O1S4kQ!s8+\!s8%lO3S4mg01k1S4ng01kVS4o!yG&4oO1Q4j!sx%O1Q4oQ4og01l4!v:&4jf1!sI$f!#9i'4of!ys$g01lQ!s1$2O3i2>1y!wZ$>i2?1x!s1$?S4p!u9-4kg01m2S4q!t$$kO2S4r!t{,Q4lQ!sA&lO2S4sO<ftO4S4tQ!u6$mLS4u!uR1v!|?%!sW&wQ!sF+^!sF%x!sF'j!s>1yO2S4zQ!w:%=O2S4{!z]%Q4bO2S4|!}?&>O2S4}!sA'!x5$?O2O2!2E|$!s+%S4~!t4'bO2S50g01moS51g01nKQ4bf@f1O3pB0000i2@2Ha!v;$@S52Q50Q51!se'!t-$@!t-0!sM$3!#3S'p+02_O2S54Q1A!s3$Q1EO2S55Q4|!z0$!sN,aO2S56!sN&b!sN&7Q4|f6f0f@O2i2A1!tY%AS58Q4|!u^0D!tV&!sD$9g01noS5:g01oOS5;O1g020;S5<Q!s3'[S5=!y[$g0219S5>!s3+WS5?g022;S5@!s;'2fS5Ag023ES5BQ5Bg023eS5Cg024ES5D!{G$250S5E!zi$@O2S5Fg025SS5GQ!s<%4bO2O4g026:S5HO7g026ZQ!t3&Q5CO2S5Ig027<S5Jf0f2Q4qg027nS5Kg028NS5LO2S5MQ14Q!s9%nf0f2O2Q5LO3dg029!#R|$!x1$S5NO4S5Oi2B4__ffpB212Bi2C8__varmap!s8$Ci2D5__wit!s5$DQ4|f0i2E7__arith!s<$Ei2F7__sat45!s7$Fi2G3H4!#X~$Gi2H3H44!s3$H!|r%n20010!s#$!#YY$!ye$I!sk&4!sk$I!sq'J5cstr0!s5$Ji2K4cstr!s4$K!s+$HQ!|d$Q4vQ4wQ4xQ4zQ4{Q4~Q52Q!z/%54Q55!{n&!wD$P!yw%56Q57Q58Q59Q10Q5:!xp$Q!xx,:9S5QQ10f1O2S5RQ!xx,:WS5S!wf,AQ!xi$Q5CQ5?!s=9D!t1$Fg02;;S5Tg02;bS5U!wZ$;O2S5VO4Q5HO7S5Wg02<ES5XQ5BO1Q5WO8S5YQ5IQ5O!wp%!wd%!w[%i2L4__x1!w$$LS5!xU$4`Q4d!}2-LS5[f0fEfAO2!w|%!v~%!wj%!wcC!wX/!wO%!wG/O!xK%8!s+$9!s+$:!s+$;!s+$<p+02Yf0f?f=f!s3$Kp+02JO!sE%Hi2M2H!#BL$M!tQ?012H!s+$7!sL712?000!#?k+QO2fK!#<,/O!#Iy'!#a4$!#?a$1J!sT$!#Js%QO!3:G+!s6+7!sd$!3:w$5\O3O3S5]Q!#E:%!#GA,P!#GA2Q!#GA,5^p+02Mp+02Tg02<gS5!#C-$Gp+02RO1!tX&R!tX&R!tX2R!tX+P!tX$O3S5`O3S5ag02>:S5b!uP'4S5cQ!t'&H!sa&g02?LS5d!sf%!u|%!2=+$!t2&!tT+5aO3S5eO4S5fp+02SO6S5gQ1IQ!u8/Q5f!t10QO1Q!t+1Q!t+4Q!#CO$O4O5!v4&2!wJ&!sX+!vs&!t>Pf0O2S5h!t93!u?&iO4S5j!t@4!#G}$S!#Ax+S5k!x@,!tH1!vk4Q5hQ!v@%l!sl$!#L1$!s[1lQ!tD5g02?jS5mp+02!yG$SO2!tCLf0!tB&n!tB<n!vA3f0Q5i!w60!zv$g02@!z&45`!s~$f4!/t@$!#J%$A!{-%SO2O2g02AkS5o!t&$p+02Uf3O!#=f+Q!uN%!s@%O2S5pO2Q1AQ5p!s8&!sh$BRS5q!|C0R!|C3SO3O2S5r!|F'sp!vM'VQ!|A/TO1f2Q!{]%!2AR$!ut/TO1!t`&R!sa$O2S5t!y:0!sf$O3O4S5u!tq%!vq%!t>0u!s{0SO1Q!sl2S!sl'O5S5vg02B!u},P!sp-!tB+!tn,!tC$f2!tr+!s>$I!#Df%!~k%T!wg&T!~k2T!~k+R!~k&O3S5w!#N&&f2Q5wO3S5xeS5yQ5xQ!#HT1T!#HT'!#bU+0!#E1+TO1O1S5z!s8,U!s8%{O3S5|Q4nQ!#HE<p!t2-5z!uE&5zO2!sq,Q5{!s>'{O2O<fmO4S5}Q5|!#Fu+!t@&!#Eg&5{O2S60!sF,W!sF$61!#G=2!s>$O2S62g02DNS63p+02Vp+02ZO2S64!#E,+VO2!s3,[O2S65!{20Xp+02\O2S66!#GN167g02E?S68p!#Md&!sf$9g02E`S6:!v,%!s>$Q1@O3!{I'!s}$Q17g02F9S6;!t0$g02FVS6<!tB/O2Q66O2!2gl&S6=Q!}1%!tc,>!#;3+\!#TT,!u3&Yp+02]O2S6?!}?%6?!s8&!uB'S6@g02G3S6A!sW1B!#H8%]Q1@!t#&!s6$^!t%&Z!s3$O2S6C!v`%6C!sP$!t#,Dg02GZS6E!sU1F!u{,^!v5$!z7&!uq%[p!#J1$!s@$!sp'Gg02H@S6H!sH/S6I!sp,_!sp/!to%\p+02`!#X`$\!sr,J!t7&!sE'S6K!sZ,]p!#K/%6L!{@$!#5W/bO2S6M!#Dy%!#Ku%p!wo'f<!#E1%2O2S6NQ1Af!z2$eO2S6O!#Y4+BO2S6PQ1AfB!sE+Q!#L~/cO2S6R!t/&c!tt&O2fA!sh&DO2S6SQ1Af!vw$hO2S6T!sh0fO2S6U!sh&f!#M@$6V!sI0g!x}$!s0$p+02d!w~$!vf%!sI'!t#$W!sL&i!sl&XfAfLO1!uF,<O2S6YQ1A!#C[$nO!uv$ZfDf2O1!ss,oO2Q4}!wJ'[!vx$}Q1Af>p+030O2S6\!to0mO2S6]!tL&!wb$j!u|$1Q5!v\$Ap+033O2S6^!wp$!#I/6HfS6_!sA$QQ10f!se&!#O;$O4!#I>&Q!#I9WVQ5GQ!#I/%!#au%2S6`!#I4&6aQ!#I/'!t,:W!sH'g02ID!sJ;6aO7S6bO8O8!#Iq:pB012Li2N4__x!#=z$N!v2&1Af0f1O2Q4dQ1>Q!zV%2f3!#UJ2!#J<$!s+$N!{S%np+031!xi$f8O!#NL$Ei2O3H46!t1$O!s+$G!#JMGGi2P3H5!#J@$Pi2Q3H53!s3$Q!#Or>R3H5!uF%Ri2S3H5!#LL$S!sZ?T3H5!#JE$Ti2U3H4!#KQ$U!sZ?V1!#PY$V!s+$0i2W3H48!s3$Wi2X3H47!s3$X!s+$!wH%G!#Ld$!u[-!#L|/i2Y5heq_!#R{$Yf!xS$hp!#=|&KO2Q!#=&$!#;7$5~Q60Q61Q62Q64Q67Q69Q6=Q6>Q6@Q6BQ6DQ6FQ6GQ6IQ6JQ!#4b$!#4S-!#4G$4dQ1Af1!#a8/!28C$!#4Q$6NQ!#4;$6PQ!#3},f5O2S6cQ1Af5!sb0e!sb+AQ6SQ!#3n$6UQ!#3T,f9O2S6!tF$9!sb0i!sb'!#3^$6WQ!#3D'!~~+!~h+!~\-f?O2S6eQ1Af?!sw0o!t[+!~c$!~W+10g02K=S6fQ5;g02K]S6gg02LIS6h!sD%M2S6i!s1&[S6jQ!s%'g02N:S6k!#?-$lO1S6m!~%%nQ!sc'NYS6o!s1%OB!s-&c!~Q+pQ!t$$!su$k!s9%qO3!s;'kO2S6rO3S6sO3g02PAS6tO2!#4[&O3S6u!#4`&Q!#4[$!#4a-3O2S6vf2!#4d+S6w!#4s-S6x!#4vlCO2S6y!#4q'z!#4qL!tJYFQ5GQ!t?-{!su`6`g02PmS6|!sz/}!sz+!#6C$!#6GD!#6?$i2Z4__x!#4T$!$2p&!#6P&2O2S6~!||%Q1@f4O2S7!#no%f4f5!#M$,!3o[$A!s<$2S71O2S7!#6y2!#7,7!s+$Zf0p+03!}K033O1O2fCf1f@fSfXO!#4K$E!#7<T!#75$!#7-B!#7#$!#6xB!#6q$!#6jB!tF$!#6e%!s+$W!s+$!#6WM!s+$Y!#6;u!#3t,G!#65,!#635AfC!sP0!#5{%!#5y5AfG!sP0!#5i%!#5gJAfM!se0!#5W%!#5U3!uE$fQ5;Q6g!#4d$!#4,&mO2S73Q6sO3Q!#3~174!#3~7!#4+-!{=$5f3!#3u+!#48-!#B&xDO2S76!}u&!~nC!#38cQ6|Q!t<56a!#3-L!~~%i2[4__x!#@o$[!w_01Af!#7n$7!#|\%!s3%!$$O%f3f5O3S79Q1Af3!w8%:!~wG!s+$[!~}%4!#3&/G!#3&+Qf;fSfT!#3$~!#3$~!#3$^O@!yq$r!w:$8p!#Z+&XO2!#G6$e!sE$K!#=e$QTS7;g02R2S7<!#Oq%Up+02YO2S7=Q5m!#Z@$!s5$>O2S7?g02ROS7!t4$!#@,$VO1Q7=!$%b$!#[b,VO1!xQ%A!s='!sT,>O3n!ux'20!4+x&!#^D$!sT&!#\h-XO!#]e&!#Wp'7B!t;0XO1f6O3O4Q5m!#Q6$!sK$CO3O!#:h$!up0Q7;Q7?Q!u;/W!u;&S7D!u>2W!u>'E!u>0W!u>A!t7-<Q7BQ7CO2!t?5BO3S7F!t?66O3!t<5C!t<3f0!uT+5K!t@$>Q14Q5KQ7;!z$%Q5!2bT+5Kf!s6'!s3$1!s3$S7GO2S7H!|~%Q1>Q7G!sG&0!sG$!#_=$!sz%!yZ%5L!#VT'7IQ7H!sF,3!#vq'!sF%g02Sb!tX%f0!{\0!s-%0i2\2b!#LY$\i2]2b!#LX$]S7J!uI&7I!~P$\!s+$]S7Kf0g02TCS7LQ1@Q7BO2S7Mg02T`S7NQ7B!#Ga/XO1O2S7OO2S7PQ5q!ty'M!v#-Q7P!s4&!$5Q'!s=%L!vb0?!ut%S7Q!vI'?!sF&!sU+!v=5RQ7Q!sF,!v=6U=!v=A^1m!v0$^i2_1n!s1$_S7S!tz&7R!v5$^!s+$_S7Tf0!#^B+!#`#'7U!#e,/Y!#e,%Y!#e,1Y!#e,'W!#e,+7V!#e,'7Q7VO3S7WeS7XQ7W!#e,2Y!#e,'Z!#e,6YO1O1S7Y!s8,Z!s8%ZO3S7[!#e,HYO1Q7Y!uE&7Y!#e,'ZO1Q7Z!s>'!~Z$\O<frO4S7]Q7[!#dh+!tC&^!#ae%!sR%_!#|-%!#d]$!#_O'7`Q!#dC&p!#\}$!s\&6L!#dA17aQ!#d<$!#_D'7bQ!#d7-`!#d73]Q17Q!#d2$a!#`%%!#_l&O2!t0$!y],c!#d,%!#`5'7d!#d,+a!#d,4^p!#`E%7eO2S7fQ1AQ7e!s;&!#c/'7gQ!#d'$!sU,h!$,=+!#d'/c!t#&_p!#`7%7i!v'%7i!#d'07jQ!#c~$!sP,k!uj,c!#c~4`p!#_m$!#c~-7lQ!#cy$!sC'S7m!sk,d!sQ$S7nQ!#c|-ap!#b4%7!vH$a!ss,p!t8&!sH,q!s],bp!#an%7!&lk$!#d#/gO2S7sQ4dfAQ!#ca,jO2S7t!#LX+GO2S7uQ1AfG!sE+vQ6cfF!sG&IO2S7wQ1Af!}7$mO2S7xQ!#a+-kO2S7y!w3&k!#bR$7zQ6d!ug%!#aG'n!sA&{fAfQ!#bm$!#bc+33O2O2S7|!#bc134!#bc-7}Q!#bc05O2S7~Q6e!#bB08O2S80Q5ZQ5[f0fCf@!$%r&S81!#B0~!#B0pi2`2q!s2%`!#B6_3!s4%!#8t3N!#8t/A!#8t%8!{w&Q1A!#8t0N!#8t483Q8!sF-!#8t6]!#8t>!#8o$!#8j%84!tp&83!#8j/85f0Q7UQ4gQ!#7d$!#5n$7^Q!#5T'7`Q7aQ7bQ7cQ7dQ7gQ7hQ7jQ7kQ7lQ7mQ7pQ!|J%!|;/7sQ!#_a3f!#No$S86!|H%!|<%7uQ7vQ!#_R3j!sS'7fFQ7wQ!|%%7yQ7zQ!#_C3n!sS'8!|$+!{s+!{_+!{I+7~Q!#_4234!sh'9!{V%8!#Kz,!#P&-!#\NC!#[nD!#NeD!#ZE-!#N;S!u-,6~Q!#Mo,4O3Q!#McH!#M]$:!v>08O!z~$:fCf1fXf]O6!tN$!#M[~!#M[v!~KhO4!~U,!}U%D!#G[$8;eQ8;Q7JQ7Kf0Q!#Eb%UO2S8<Q7NQ7UQ7OO2S8=!#EK+8<!#EK-8=!s4%7SQ!#C=&66!#C-/Z!#C-%Z!#C-1Z!#C-'X!#C-+8>!#C-'8Q8>O3S8?eS8@Q8?!#C-2Z!#C-'!$bg-7ZQ4kO3S8A!#BhH!#BP%7\!sr,Q4kQ4rO<fsO4S8BQ8A!#BU+!$K\$8C!#@5%4kO2S8D!sF,]!sF%E!sF'j!s>1FO2S8G!#B~%!#BB'8H!#<0+\O2Q56Q7f!#Bv/8I!#Bv%!#Ap'8J!#Bv/a!#Bv3^!#Bv+b!#>x%!#AV&O2Q7e!#Bv,8K!#Bv%!#Aw'8L!#Bv+b!#Bv-!#Af$AQ7ip!#AN$!#Ah'8M!#Bd%!#Ah'8N!#BT'!#Bd0d!#@C%!#AM'8O!#Bd$8O!#Bd08P!#Bd%!sP,QQ!#Ag'7q!#BK-8R!#BK%!#AV'8S!v+,e!#C8-7r!uN%!sa+T!v?&!#A|'8UQ!#B9'cp!#Ay%8VQ1!#B92hO2S8WQ4dfB!#B9-!y,$X!#B9+HO2S8YQ1AfH!sE+ZQ6cfG!sG&JO2S8[Q1Af!|:$nO2S8!#|?0lO2S8!#Av&l!#Av$8^!#B9%e!sN,!sa$_!sN&o!sN&`f!3S+$!#BF04!#97$a!#BF25!#BF-8b!#BF16O2S8c!#BF39O2S8dQ!#B2~!#B2r!#6_lQ84Q85f0Q66Q4gQ!#4^$!#3A$8CQ8DQ8EQ8GQ8HQ8IQ8JQ8KQ8LQ8MQ8NQ8PQ8QQ8RQ8SQ8TQ!z9%!z&/8WQ86!yv%!yj%8YQ8ZQ87fGQ8[Q!y>%8]Q8^Q!#?5$eQ8_Q!xb+!xN+!x8+8cQ!#>t'd!#<l+!#hT5!#vC%Q6o!s+$!#v&'lO2O!#he$!#hg3!#hd8vf2Q75!#hCP!#@#f!#gfE!$+3&g02V=S8e!$g2%O2S8f!#i>I!t4@8fQ!#u%-!#A_3!#AaN!s+$!#hn0!#Aj$79!#;|%6f5O3Q71!#Am7!#As7!#hX&!#At/9O!$gr$3;Q!#Ay%Yp+02Kf^O!$&7$!#A~~!#A~~!#A~qF!#A~%geQ8gQ4eQ5KQ5LQ5!$Q'&!#dm-66Q5mf5p!$=Q%8hO2S8i!#d|/YO1Q66!#hR3YO1f8O3S8j!#d|/YO1Q8hO3S8k!#f=1!tE+8if0O2S8l!sv0Z!sv'm!sv0Z!sv+n!sv1O!#eu$3!uW<8lQ8jQ!tU?Q5LO2Q8mQ!t&B7<Q7UQ5mf4p!#a,$O2S8o!t>2f0!t==f0!t4@!sr%4qQ5K!#R,,!vE$3!t4&!tT%6CQ5mf7p!$@E$O2!$n=,!t6%1!vq0\O1f;!#id1\O1Q5mf8p!#_n%8pO3S8q!u+8!st1]!st6]O1Q!sh%r!uR3i2a1E!}~$af1!u9-?Q5mf6p!$Cx&S8s!#T>$+026f:!#Ht/\!#Ht%\!#Ht1\!#Ht'Z!#Ht,t!#Ht':Q8tO3S8ueQ8u!#Hq2\!#Hq'!%'z-4lQ8FO3S8v!#HqH!$ji&s!sr,Q8F!u4&8FO2O<fuO4Q8v!#<U%!#H\'_!#HD$w!#H\2!s>&xO2S8yQ63f!#GM$!#dF&f;O2Q6R!s\&5mf=p!$AZ'!#6I,!#I=%!#Fn&Q5!$Jt,d!#e:'7o!s\3!x~$!#af'6:Q7n!#I/-a!#I/+eQ7qO2!si$!#F'&!#Hx%!#Fc&!#Hu+e!#Hu/r!#Hu%rp!#FP$!tR'!#Hr%!#Fg&!$DR+!#Ho/gQ8!$M,%8V!#H`/!#H]%!#G9&!u',g!#d@4dp!#GF$!#Hs,!#Hp%!s@,!se'h!$I54ep+02iO2S8z!uU%!sj+<!sE/!sW,fp!#c;$!tP$8fDp!#H7$!#M=/k!#M=/fE!w1,lQ6<!$Gw$lO2O2Q5m!s4-!wC-!s<+!w@,l!w@/5mfFp!#dK%8{!sM%8{!s8&!wL-!sL+!$Fa&!wI2nQ5m!#e^$nO2S8|!wU&|!wU3!sJ+!u[,n!wR1!#K9$o!wO3!s=-!s_'o!wL1fIp!$Hj%8}fI!wF-!s?+!sN&Jp+031O!$]]'!|R$7O2S8~Q1Af7p+032!vC-fO!um$fO!%%B$31!$/>%LQ!$?-$:!#KK&!sW+R!sW%R!s?4S!s?%S!sp&5!sp&Q!sE&TO2S90Q1AfU!#[Z$2!#Mj-36!wE'36Q1E!s~/W!s~%W!s~&9!$1o+o!se,8O2S91!sh&9!sh$fAf\!#M~3>!tb$If]!s@&SQ1A!z^$3!4{-$Lf3!#N=-!xv$!tT$FO2S9!#eX'>Q!$AL%p+03A!t|/^!t|%^!t|&@!u|&!sm'AO2S93Q!$Q&%3D!sa%!#P}$!x&$!uq0b!ss%b!ss&D!ss&!$pI&LO2S94Q1AfMp+03HO!xe%!#Ee'!$@]3wf!s1'!#Ip%f4Q75O4S95!$3?m8eQ!#I1'S96O2S97!#I4JW!#K-~!#K-'!t^5!$?xP!#Ix;77Q4dQ!$?f,6O3Q!$?KN!#Ix&p+03!~9$J!xj&HO1fff@fAfhfl!#Io/W!#IoD012X!s+$O!#J=J212Ti2b3H5!$Ns$bi2c3H5!$sY$c!sl=i2d3H57!sM$di2e3H5!$QZ$e!sZ?f3H5!$z<$f!s+$P!sS?g2!$ys%gi2h2q1!s2$!$OC$Q!s+$R!s+$S!u;%!s+$U!s+$!#KDR!$vX5!s+$YO!$,5$aQ!#F0%sg02VbS98O3!$jc%Y!57g$!xs$!#C8$!#7s'8qQ8rO3!#D:$Zf8!$hF$Qf9f0!#D4/^!#D4%^!#D41^!#D4'\!#D4+99O!#D4&<Q99O3S9:eQ9:!#D42^!#D4'!%HP-4yQ8xO3S9;!#D4H^O1Q4y!%/w&y!$%i'_O1Q8x!#D<&xO2O<fwO4Q9;Q8wQ8y!#D<+aO1O!$gP3!s;$O2Q63!#Cl'!#5?%=O!$g?,e!s3'Q5mf?p!#B30!#;_&3p!#Bx-56Q6U!s[&8V!#D37!#Be'!#@2-f!#fI3c!#@5+g!#A5%!#B`&O2!t&$!#DL1!#B~+!#@2&gO!$&;3!#Bd&S9<!sP%9<!s8&!#D[1!#C5+!s5$h!#@81iQ8z!v<%8z!#D[6!#C0+!uF'i!#D[4!#CC+!#D[2!s@,!se'j!#D[4gp!#Cs$!s2$!#DX1!sB'!sT,hp!#C<&0Q68!#Bh+!wL/m!#DX0G!wI,nQ6<!#BT'O2Q8|!#DO0!#Bo+A!#ei+!#DO/!#BX&S9=!w@&=!s8&!#DO-!#B~+!#fI&!w=/30Q8}!w=&}!#DC3!#C#+!uF&30!#DC1!#C:+!#DC/!s=,!s_'1!#DC1Kp!#CT$fK!#D@-!s<'!sK&Lp!$'M$!~3$>Q!#D6,!$Rm$!$Bq%op!#CV$fNO2fN!#D+-7!ua%!#CB$T!s8+!s_&33p!#h@$fRO2fS!}g&V!sH$fWp+03:!sf&!#B|&8!#Cf%!sg'!tZ$=O2fV!#]}$!#B],:!w9'3;!#CY&^!#CY3@!#CY%_!#CY3A!#CY6BO2Q!#CO9C!te/>p!#B~$f]O2f2Q!#C;,FO!#C;2G!s_/!sJ$HO2faO2f5Q!#C#,JO!#C#1!#fa073!#fa&qQ6r!#fNJ!#CP&2Q9!#fS$6v!#CR`g02WBS9>!t'$!$jt&96O1O2S9?Q6`O3!#Cr/!$_d%9@!#exf!$\w%`!srhVQ5TQ9?!sr4!s[?!un&V!u^+!uN+!#DMe!y:$f3f!%L4$!#4E%!s0%?f2f5!y]'!$Q5$f5O!#Dh8!#Db=Efep+03!~S$Ffcfjp+03?!$Q+/!#D^{!#DW$!#DPB!#DI$!#DBB!#D;H!tF$g!s+$!#D/~!#D/43i2i2I!5NL$i!%/W,8p+02[!%:&&p!#C'$0!#6d+Zp!#~r$!#cv,7<Q7eQ5mf1p!#~Q'!#Dx$4!sa$!#bU,`O1Q!$R^&cO2S9A!#bv1aO1Q9A!$Pp$112ai2j2Hq!s2$j!tz$!tY-Yp!$}&-!t\-6LQ6L!tS&g02WeS9B!tw,7eO2!#es'f0!sL$!t%$3f0Q5Lg02XAQ7eO!39u%!#hq$!uF$!sl%!#i#$5Kp-0f0Q51g02XcS9Cn01123!#dv&!sx$6g02Y@Q98f0O6Q9Cg02Y\!v56aO1Q8O!v%2b!s;&O3f0O2!x'-!%Ju$!s+%jf9f0f7f2O8i2k2E!x?%kf0O1!z,-211000!s'$!sb%!tz-101f0O1!t$'2123Q7;Q8oQ5LO2g02Z;Q8o!v+$!#ms-XO1Q7U!tj$6!#n43!s?$1O6i2l2I!u1%li2m2I!t5%!#m?&!$W5-!$V&$Q7EO4Q7>!w~$ZZS9D!sH5>Q7EO5O6!sk6!$Y+$Q7A!sk&Q!sf/V!sf,AO5O!#O;$!yk%i!yq&5veO4i2n2Pm!tw$ni2o2H!}O%oi2p1!s1%p!%>#%OQ5k!vA$\!{`$!%</$!#Kw2P!#Kw'Q!$O$6P!#Vb$E!s8,Q!s8%FO3S9G!#L=HPO1Q9E!#K}%9E!#L='QO1Q9!#iS&9!#iS$iO4Q9!#iM,Q!#L7,9FO2!s@,S!#LQ6S!#LQ%!#^8,2R!#@s&2R!#AP%!s@'S!}T%!%/;$!%&10Q!%L'+Q!%Jh%!%PT$5MQ5N!$~c%!#:?5Q5!#8w$2Uf2!{}&E!#6X;!#5P/f8O4O6!%Ca+f7!s4+PO1!3`P$J!s4$!#Qo%P!#Qo1PO1Q!%H<%9!yi$@!%?~$!%>{-O!%>{2P!%H@,9Ip+02L!v8$Q1Gg02]FS9Jg02^`S9Kg02`:S9!sF$QQ5]O2S9M!{G+Q9MO!%E9&OQ3c!s6$O!#x&+!sF&]O3O4O2S9N!%@&'Q9N!s@$!%@%%OO1!sH%OO1!s~$OO1S9Pp!x8$6Q1IQ!tv09P!sK$JQ9KQ!tj%PQ9HO2S9Q!tj-Q!tj2!%H;0!sF%9H!tj'R!tj-R!s@$!tj1!%jz$S9SeQ9Se!w&&!v\2!%kU%Q!s]%2S9!%@Y$Q9TO1S9U!uE<U!%l9+!%AE$!t='ei2q4Ewm!yk%qi2r4Hws!y_%ri2s3Hhl!x7$si2t3Hh!$\3$ti2u4Hhs!%DL$ui2v3Hh!%do$v!s+$!%Q/%i2w4Hpow!s4$!s+%<f7f6f5f4f3f2f1f0O8i2x5hc_wsi2y6hc_powi2z!s9$mi2{5hc_pli2|5hc_hsi2}6!s/$ri2~!s9$mi30!s/$ln30!{{,8112x12y12z12{12|12}12~130!%^x$!s+~!s+~!s+uf0O1i311HpB213!#;_'!s0~!s0~!s0~!s0~!s0gi322C'!s2$2i333_H0pB0133i342Lh!s2$4!#Hc'1!#I1631i352Lp!s2$5!sRE62_H!s2$6!sR=i373_H1!sM$7i382HD!s2$8!t,E91L!s1$9!sQ'1!sQ:!u^%!swC!txC!tE':1C!s1$:!tE?2!sw+i3;2E!v}%;!#LbAApB!%`/+i3<2HX!s^$<i3=3Hp!s3%=i3>2H!wJ%>i3?2EW!s2$?i3@2HF!s2$@i3A2D!sV%Ai3B2X'!s2$Bi3C1!s=%Ci3D3Ins!s3$!#?,$1i3E2s2!s8$Ei3F2s!u9%Fi3G2!#7e$3!$8r$=o").
Qed.

(** fill_window_insert keeps DRELx, WAG, and the hash clause at offset B whenever it is carried (Q) *)
Lemma fwi_rel_q : forall f (Q : Prop) B ws hs s1 s2 str,
  DRELx s1 s2 -> (Q -> HCB B s1 s2) -> WAG s1 s2 -> HCF ws hs s1 -> 0 <= B -> ds_strstart s1 <= 65536 ->
  0 <= ds_insert s1 <= ds_strstart s1 -> str = ds_strstart s1 - ds_insert s1 ->
  (ds_insert s1 <> 0 -> 3 <= ds_lookahead s1 + ds_insert s1) ->
  let r1 := fill_window_insert f s1 str in let r2 := fill_window_insert f s2 str in
  DRELx r1 r2 /\ (Q -> HCB B r1 r2) /\ WAG r1 r2 /\ HCF ws hs r1
  /\ ds_strstart r1 = ds_strstart s1 /\ ds_lookahead r1 = ds_lookahead s1
  /\ ds_high_water r1 = ds_high_water s1 /\ ds_window r1 = ds_window s1 /\ 0 <= ds_insert r1 <= ds_insert s1.
Proof.
  induction f as [| f IH]; intros Q B ws hs s1 s2 str DX HC WG HF B0 SB IR Estr IL r1 r2.
  - subst r1 r2. cbn [fill_window_insert]. refine (conj DX (conj HC (conj WG (conj HF _)))).
    split; [lia | split; [lia | split; [lia | split; [reflexivity | lia]]]].
  - subst r1 r2. rewrite !fwi_step_eq.
    pose proof (proj1 DX) as C. unfold dcoreq in C. injection C; intros.
    replace (ds_insert s2) with (ds_insert s1) by congruence.
    destruct (negb (ds_insert s1 =? 0)) eqn:NZ.
    2:{ refine (conj DX (conj HC (conj WG (conj HF _)))).
        split; [lia | split; [lia | split; [lia | split; [reflexivity | lia]]]]. }
    apply negb_true_iff, Z.eqb_neq in NZ. specialize (IL NZ).
    assert (EW : arr_get (ds_window s2) (str + (MIN_MATCH - 1)) = arr_get (ds_window s1) (str + (MIN_MATCH - 1)))
      by (apply WG; unfold MIN_MATCH; lia).
    destruct (hash_ins_x s1 s2 str DX EW) as (_ & DX3).
    cbv zeta.
    set (s3 := hash_ins s1 str) in *. set (t3 := hash_ins s2 str) in *.
    assert (HC3 : Q -> HCB B s3 t3).
    { intros q. destruct (HC q) as (Ins & HCi & PA).
      pose proof HF as [Hws _ _ _ Hhs _ _ _]. rewrite Hws, Hhs in HCi. rewrite Hws in PA.
      destruct (hash_ins_hcw ws hs s1 s2 str Ins (ds_strstart s1 + B) (ds_strstart s1 + B) DX HF EW
                  ltac:(lia) ltac:(lia) ltac:(lia) HCi PA) as (HCi' & PA').
      exists (fun q => Ins q \/ q = str). unfold s3, t3.
      change (ds_strstart (hash_ins s1 str)) with (ds_strstart s1).
      change (ds_w_size (hash_ins s1 str)) with (ds_w_size s1).
      change (ds_hash_size (hash_ins s1 str)) with (ds_hash_size s1).
      rewrite Hws, Hhs. split; assumption. }
    assert (WG3 : WAG s3 t3) by exact WG.
    assert (HF3 : HCF ws hs s3) by exact (HCF_hash_ins ws hs s1 str HF).
    set (s4 := set_insert s3 (ds_insert s3 - 1)). set (t4 := set_insert t3 (ds_insert t3 - 1)).
    pose proof (proj1 DX3) as C3. unfold dcoreq in C3. injection C3; intros.
    assert (EI : ds_insert t3 = ds_insert s3) by congruence.
    assert (DX4 : DRELx s4 t4) by (unfold s4, t4; rewrite EI; apply DRELx_set_insert; exact DX3).
    pose proof (proj1 DX4) as C4. unfold dcoreq in C4. injection C4; intros.
    assert (HC4 : Q -> HCB B s4 t4) by exact HC3.
    assert (WG4 : WAG s4 t4) by exact WG3.
    assert (HF4 : HCF ws hs s4) by exact (HCF_set_insert _ _ _ _ HF3).
    assert (Sx4 : ds_strstart s4 = ds_strstart s1) by reflexivity.
    assert (Lx4 : ds_lookahead s4 = ds_lookahead s1) by reflexivity.
    assert (Hx4 : ds_high_water s4 = ds_high_water s1) by reflexivity.
    assert (Wx4 : ds_window s4 = ds_window s1) by reflexivity.
    assert (Ix4 : ds_insert s4 = ds_insert s1 - 1) by reflexivity.
    replace (ds_lookahead t4) with (ds_lookahead s4) by congruence.
    replace (ds_insert t4) with (ds_insert s4) by congruence.
    destruct (ds_lookahead s4 + ds_insert s4 <? MIN_MATCH) eqn:ST.
    + refine (conj DX4 (conj HC4 (conj WG4 (conj HF4 _)))).
      split; [lia | split; [lia | split; [lia | split; [congruence | lia]]]].
    + apply Z.ltb_ge in ST. unfold MIN_MATCH in ST.
      destruct (IH Q B ws hs s4 t4 (str + 1) DX4 HC4 WG4 HF4 B0 ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(intros _; lia)) as (DXr & HCr & WGr & HFr & Sr & Lr & Hr & Wr & Ir).
      refine (conj DXr (conj HCr (conj WGr (conj HFr _)))).
      split; [lia | split; [lia | split; [lia | split; [congruence | lia]]]].
Qed.
