(*              GZH_BLIND chunk 3 (generated; see DeflateGzSw0) *)
(*              speed edition (          ) of      's           the nine slow bodies (deflate_fast_body, deflate_tail,
   deflate_huff_body, deflate_rle_body, deflate_slow_body, deflate_stored_body, deflate_stored_used, deflate_blocks,
   str_loop) are proved by stages. Each stretch of the model text is a Local Definition; a split lemma
   (cbv delta, then reflexivity) puts the body in stage form; each stage lemma is proved by hand (field rewrites,
   generalize, the small local rewrite base gz3). Every statement and every other proof is unchanged. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreesTab DeflateLz DeflateBlk Deflate DeflateGz AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateGzSw0 DeflateGzSw1 DeflateGzSw2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflateGzSw3 () := KReplay.lz_vm "#$lzI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!sD+4Init5Logic8eq_ind_rC!tpx:set_gzhead!t/y<set_strstartC56Stdlib6ZArith6BinInt1Z3ad!tNz;ds!tM,!t0x?ds_match_lengthI!x572eq00!tNy9set_ins_h!t-y@set!uW0K!{+?1!tSl6ZIface7arr_ge!x'z9ds_window!t-l9!t-&Lz;update_has!wbz8ds!xi%!wZ@2!sD=8positive03!x#s3arrK!{r;1!v-tGzSw0@gzsw_!w=~!t5/!#3`~!t5$>!t5'!z`r!t30=!t3'!#3Ix!u?-!#4V|!t3$D!u?'!#4Z-!t9yE!uF+!t:~!t:&A!t:+!z'~Sw3;gzsw3_ff4me!#:a19Datatypes3nat!#@73!sE,7nat_in!#=al:!tp&BlkC!#B&'low_insertK!tv@1!u=<4bool00!#?u<leb!u[<3fst!#8{u=!uI%_string!#8}x?set_prev!zp'!uw<sub!tQy>ds!tP0!wi<negb!tn=eqb!xL=prod!#BLu!}E$3gzPK!tHA1!#7O~fst_pair!t2~_gzP!t2~B!t2$!{T~!t7'C!#8_&!z-/!#9q}!|k2!#4K@2!|my=set_looka!#O9o!#CY%6wrap3!u1z<ds!u0,I!#98u8loop_out!~zz39!#<1&5!v@yC!#?X+available!#5y;6to_nat!#IqF!x?z9MIN_MATCH!w5y<!w5+_gz!~7yH!#Co1!w=,!uHx!t=%!#@w5!uTyA!#5w&!#37t!#8@5!#4Hx!v^0!#FB%sb5d!vQm!#EZ7tored_loop!t6~!t6+body!#aT76!#aT$!zL~!zL,!tY,K!#G~@1!sFB!#3uy?set_block_!#`|}>ds!t3~!t3&9ds_w_siz!#3nx!#VW,!t3~!#B]'!vM~!#B]2!w`~!w`%:set!#Z,r!#B;%8arr_bli!#jD=lt!#NTy:!#Y,&es!t/y;!#<2'!t0{9!#]Y$e!xh~t!#<|~0?!{++!#`}~?!}L'!wS{!t4$@!#An0!t5{!#4v'!w^~!w^-!t4r!#>/,D!#<T1slide!t7w3MIN!|-yCds_pending_buf_size!#KCF!#X|y!#@K%!tb5!#Phk!#rF,!#9m'te!#x4z;cs!#KD$_in!t0y7!#o6$m!t+y<!u6+ou!#Hj~!#Hj'usedK!xZ~ate04!#cE<and!#=Bl!#>`%:Z_NO_FLUSH!t%s8Z_FINISH!vQ~!vQ$2!xjwB!xj2mid!$1Gx5cstrm!#h&z<!#4b&!}=x!#O:<loop!xf~!xf$1!t/~!t/$3!vOyG!vO7mi!#Sy~!#Sy2use!#vPw>!t61!t1l5Trees9send_bits!#c%<shiftl!#9gySTATIC_TREES!wtx1!$$e&!u^'!v_wcode!v?y9END_BLOCK!t-y?static_ltree_fc!t4~!t4+dl!wKr8bi_flu!$2gy!yX/!xWp!u3%=tr!u3%!z]q!#:R/!#fZ$!t7y!wI&tr_align!#=ik8GzHeader9gz_h!s0$!$B;{ds_statu!#XDy=COMMENT_STATE!xQy!#Sl'!u?%!$&V;6option00K!sHC2!$'B<lis!#wFn!xY+;gzh_comment!$4M<su!#Ccn!#@8&Gz8str!#mD$!v9<!$$-q!tJ,6gz_st!$Ofz!#Sh+!u1v;hcrc!$Bm%!u6z!$;_$!}W}:HCRC!}T%!{}D!$Ljs4Z_OKK!{T@1!sEA2!#3Yw3!#aV$!xL~!#`I2!xQz!#e%0!{os!vQ0!$6Y$!#3N'!|{uE!#J,&!#5|%!#Mn$!t7v:extra!u={:copy_!t1$!~0y;set!xY|!t0,gzindex!#7]|!t/s!$Ea,!#D:$!vB~te>set_last!#EO$!$Wf?!#Uqy!~V%!z,~G!#pY0!#3e~!#4s+!z6{!uC2!t5~!#K[&!zD~!t7'C!uF+!zI,".
Local Open Scope Z_scope.

(* the stage chains' rewrites: only the base lemmas they need (the whole gzsw base cost 2 s per chain) *)
#[local] Hint Rewrite gzsw_ds_lookahead gzsw_ds_prev_length gzsw_ds_match_length gzsw_ds_match_start gzsw_ds_strstart
  gzsw_ds_strm gzsw_ds_window gzsw_ds_ins_h gzsw_ds_w_size gzsw_ds_insert gzsw_ds_block_start gzsw_ds_pending
  gzsw_ds_pending_buf gzsw_ds_matches gzsw_set_lookahead gzsw_set_prev_length gzsw_set_prev_match gzsw_set_match_length
  gzsw_set_match_available gzsw_set_strstart gzsw_set_ins_h gzsw_set_window gzsw_set_matches gzsw_set_insert
  gzsw_set_block_start gzsw_set_strm gzsw_set_pending_buf gzsw_update_hash gzsw_deflate_fast_insert
  gzsw_flush_block_only gzsw_flush_pending : gz3.

(* ===================================================================== *)
(** ** deflate_fast_body (DeflateBlk.v), in stages; ff1 / ff2 / ff4l / ff5 also serve the other bodies *)
(* ===================================================================== *)

(* the lookahead *)
Local Definition gzsw3_ff1 (s : deflate_state) (flush : Z) : deflate_state * option loop_out :=
  if Z.ltb (ds_lookahead s) MIN_LOOKAHEAD then
    let s := fill_window s in
    if Z.ltb (ds_lookahead s) MIN_LOOKAHEAD && Z.eqb flush Z_NO_FLUSH then (s, Some (LRet need_more))
    else if Z.eqb (ds_lookahead s) 0 then (s, Some LBreak)
    else (s, None)
  else (s, None).
(* the hash insert *)
Local Definition gzsw3_ff2 (s : deflate_state) : deflate_state * Z :=
  if Z.leb MIN_MATCH (ds_lookahead s) then insert_string s (ds_strstart s) else (s, NIL).
(* the match *)
Local Definition gzsw3_ff3 (s : deflate_state) (hash_head : Z) : deflate_state :=
  if negb (Z.eqb hash_head NIL)
     && Z.leb (wrap32 (ds_strstart s - hash_head)) (ds_w_size s - MIN_LOOKAHEAD)
  then let '(s, ml) := longest_match s hash_head in set_match_length s ml
  else s.
(* a short match inserted *)
Local Definition gzsw3_ff4mt (s : deflate_state) : deflate_state :=
          let s := set_match_length s (ds_match_length s - 1) in
          let s := deflate_fast_insert (Z.to_nat (ds_match_length s)) s in
          set_strstart s (ds_strstart s + 1).
(* a long match skipped *)
Local Definition gzsw3_ff4me (s : deflate_state) : deflate_state :=
          let s := set_strstart s (ds_strstart s + ds_match_length s) in
          let s := set_match_length s 0 in
          let s := set_ins_h s (arr_get (ds_window s) (ds_strstart s)) in
          set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (ds_strstart s + 1))).
(* a match's tally *)
Local Definition gzsw3_ff4m (s : deflate_state) : deflate_state * bool :=
      let '(s, bflush) := tr_tally_dist s (wrap32 (ds_strstart s - ds_match_start s))
                                          (ds_match_length s - MIN_MATCH) in
      let s := set_lookahead s (ds_lookahead s - ds_match_length s) in
      let s :=
        if Z.leb (ds_match_length s) (ds_max_lazy_match s)
           && Z.leb MIN_MATCH (ds_lookahead s)
        then gzsw3_ff4mt s
        else gzsw3_ff4me s
      in (s, bflush).
(* a literal's tally *)
Local Definition gzsw3_ff4l (s : deflate_state) : deflate_state * bool :=
      let '(s, bflush) := tr_tally_lit s (arr_get (ds_window s) (ds_strstart s)) in
      let s := set_lookahead s (ds_lookahead s - 1) in
      let s := set_strstart s (ds_strstart s + 1) in
      (s, bflush).
Local Definition gzsw3_ff4 (s : deflate_state) : deflate_state * bool :=
  if Z.leb MIN_MATCH (ds_match_length s) then gzsw3_ff4m s else gzsw3_ff4l s.
(* the flush *)
Local Definition gzsw3_ff5 (s : deflate_state) (bflush : bool) : deflate_state * loop_out :=
  if bflush then
    let '(s, r) := flush_block s 0 in
    match r with Some bs => (s, LRet bs) | None => (s, LCont) end
  else (s, LCont).

Lemma gzsw3_ff_split : forall s flush,
  deflate_fast_body s flush
  = let '(s, early) := gzsw3_ff1 s flush in
    match early with
    | Some o => (s, o)
    | None =>
      let '(s, hash_head) := gzsw3_ff2 s in
      let s := gzsw3_ff3 s hash_head in
      let '(s, bflush) := gzsw3_ff4 s in
      gzsw3_ff5 s bflush
    end.
Proof.
  intros. cbv beta delta [deflate_fast_body gzsw3_ff1 gzsw3_ff2 gzsw3_ff3 gzsw3_ff4 gzsw3_ff4m gzsw3_ff4mt gzsw3_ff4me
                          gzsw3_ff4l gzsw3_ff5].
  reflexivity.
Qed.

Lemma gzsw3_ff1_gz : forall s flush g, gzsw3_ff1 (set_gzhead s g) flush = gzP g (gzsw3_ff1 s flush).
Proof.
  intros. cbv beta delta [gzsw3_ff1]. rewrite gzsw_ds_lookahead.
  destruct (Z.ltb (ds_lookahead s) MIN_LOOKAHEAD); [|reflexivity].
  cbv zeta. rewrite gzsw_fill_window, gzsw_ds_lookahead.
  destruct (Z.ltb (ds_lookahead (fill_window s)) MIN_LOOKAHEAD && Z.eqb flush Z_NO_FLUSH);
    [rewrite gzsw_gzP_pair; reflexivity|].
  destruct (Z.eqb (ds_lookahead (fill_window s)) 0); rewrite gzsw_gzP_pair; reflexivity.
Qed.
Lemma gzsw3_ff2_gz : forall s g, gzsw3_ff2 (set_gzhead s g) = gzP g (gzsw3_ff2 s).
Proof.
  intros. cbv beta delta [gzsw3_ff2]. rewrite gzsw_ds_lookahead.
  destruct (Z.leb MIN_MATCH (ds_lookahead s)); [rewrite gzsw_ds_strstart; apply gzsw_insert_string|reflexivity].
Qed.
Lemma gzsw3_ff3_gz : forall s h g, gzsw3_ff3 (set_gzhead s g) h = set_gzhead (gzsw3_ff3 s h) g.
Proof.
  intros. cbv beta delta [gzsw3_ff3]. rewrite gzsw_ds_strstart, gzsw_ds_w_size.
  destruct (_ && _); [|reflexivity].
  rewrite gzsw_longest_match. destruct (longest_match s h) as [s1 ml].
  cbv beta iota delta [gzP]; cbn [fst snd]. apply gzsw_set_match_length.
Qed.
Lemma gzsw3_ff4mt_gz : forall s g, gzsw3_ff4mt (set_gzhead s g) = set_gzhead (gzsw3_ff4mt s) g.
Proof. intros. cbv beta delta [gzsw3_ff4mt]. cbv zeta. autorewrite with gz3. reflexivity. Qed.
Lemma gzsw3_ff4me_gz : forall s g, gzsw3_ff4me (set_gzhead s g) = set_gzhead (gzsw3_ff4me s) g.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw3 ()) [] "##Axp%1p'2g0000S10g001VS11g0024S12Q!s9$2RS13g0043S14f1g005VS15g0063S16Q13f1f0O2S17O1S18g007US19Q!s6%:O2S1;O2S1<!sL%=!s}%9;S1>!s1&US1?Q1?g00;5S1@f0g00<\S1AO2S1Bg00=:S1CQ!th$>RS1DQ1BO1Q16!s-$O3O2S1Eg00@2S1FQ!s1$AQS1GQ1EO1Q!s`$Q1D!s4&5!s^$EO1g00C0S1Hg00CNS1IO1O2O3O3O2Q13Q!t`$Q1@Q14f2!s\%f2O1Q19f2!sP$2Q!tn%J!t/-J!td&J!td'KQ1FQ1KQ1GQ1KO1S1L!sT-!s7$M!t`'KO1Q1HQ!tV/f1O2S1NO3i201dpB0120Q!w^$!tp$@Q1<!tS&O!vz%P!sA$>!s+$?Q1?f0!t=+f0!tj$f0!ti'Q!ti$Q!ti$Q!vE0Q!vE,Q!tc5Q1NO3!tZ+g00D3S1R!s_$OO1Q1R!tO/!tv'!vb+Q13f!uN&S!vl$Q1SO1S1T!vp+!sC%U!t^%f0!sZ$U!u''V!u'$V!u'$V!u'0V!u',V!u':i211a!u0$1!vd$!v-$1O1!s0$!u&;f0Q!tk-S1W!tn%X!tI-W!xd&X!tt'Y!tt$Y!tt$Y!tt0Y!tt,Y!tt<21z!tt$2!tt+!t^&!sb&!u&%:!tc-Z!u;B!z{+!u@/[f1O2!tj-[O1f0!u7%\!u7$\!u7$\!u70\!u7,\!y2?!u2+9!w$D!tk&f0!tj-]!tj2]!w%&]!w%'^!tp$^!tp$^!tp0^!tp,^!tpE0!~J'!w#5!u0$O2O2S1_!te&`!t6-`!ta&`O1O3S1aO2S1b!}=%c!}=/f0Q1Ff0Q1G!}9%!}F05!}I&!tu3S1d!|v1!tx-b!uq$c!uq$cO1S1e!td-!s7$f!uw'!s4$g!t'1S1hO2f0O2!ts+f0!t:31!t'$bO1S1i!x&-!tN%!#5&$3Q1K!{q%j!#3l,Q1j!wE,j!uN/S1k!#5'+!wL3!#3E$!t>$l!#3H,!t>/jQ!#6:&f0Q!sr9!~4,!sr&m!u2:!sr,Q1M!~B&!#6x4!{36F!wD$i!sb'l!u`$m!sc/S1nO3S1o!tH5f0!s}4g00EG!xH1o!wb%O2!xS'iQ1nO3g00Ea!tK'nf0O4O6Q1gg00GHS1pQ!z8%O6Q1fg00HoS1q!s:-eg00JT!s7-?!t%$hO2g00L8S1r!sB$Q1hO3!sE&3Q1`!y;%aO2Q1r!s5$Q1a!sG%:g00M]!#>6$O6!#7}$Q1Z!s5$1Q1p!s2'6Q18Q1p!sO,DQ1PO1Q1qQ!#:Q$O!#51$=!|n$g00OHQ1<f0Q1A!t7%4Q17Q!#>}$sg00Q4f!xm$;!sD%!v~%s!s+$B!s+$Q!s+$di231spB2123!s+%S1t!s/%!tw$_!sL$!s8&!tU$3eQ!#?t&R\S1uQ17O1!sR$uf1!#4J%3ei241g!x%$4!s+$3o").
Qed.
Lemma gzsw3_ff4m_gz : forall s g, gzsw3_ff4m (set_gzhead s g) = gzP g (gzsw3_ff4m s).
Proof.
  intros. cbv beta delta [gzsw3_ff4m].
  rewrite gzsw_ds_strstart, gzsw_ds_match_start, gzsw_ds_match_length, gzsw_tr_tally_dist.
  destruct (tr_tally_dist s (wrap32 (ds_strstart s - ds_match_start s)) (ds_match_length s - MIN_MATCH)) as [s1 b].
  cbv beta iota zeta delta [gzP]; cbn [fst snd].
  rewrite gzsw_ds_lookahead, gzsw_ds_match_length, gzsw_set_lookahead.
  generalize (set_lookahead s1 (ds_lookahead s1 - ds_match_length s1)); intro s2.
  rewrite gzsw_ds_match_length, gzsw_ds_max_lazy_match, gzsw_ds_lookahead.
  destruct (_ && _); [rewrite gzsw3_ff4mt_gz| rewrite gzsw3_ff4me_gz]; reflexivity.
Qed.
Lemma gzsw3_ff4l_gz : forall s g, gzsw3_ff4l (set_gzhead s g) = gzP g (gzsw3_ff4l s).
Proof.
  intros. cbv beta delta [gzsw3_ff4l]. rewrite gzsw_ds_window, gzsw_ds_strstart, gzsw_tr_tally_lit.
  destruct (tr_tally_lit s (arr_get (ds_window s) (ds_strstart s))) as [s1 b].
  cbv beta iota zeta delta [gzP]; cbn [fst snd]. autorewrite with gz3. reflexivity.
Qed.
Lemma gzsw3_ff4_gz : forall s g, gzsw3_ff4 (set_gzhead s g) = gzP g (gzsw3_ff4 s).
Proof.
  intros. cbv beta delta [gzsw3_ff4]. rewrite gzsw_ds_match_length.
  destruct (MIN_MATCH <=? ds_match_length s); [apply gzsw3_ff4m_gz| apply gzsw3_ff4l_gz].
Qed.
Lemma gzsw3_ff5_gz : forall s b g, gzsw3_ff5 (set_gzhead s g) b = gzP g (gzsw3_ff5 s b).
Proof.
  intros. cbv beta delta [gzsw3_ff5]. destruct b; [|reflexivity].
  rewrite gzsw_flush_block. destruct (flush_block s 0) as [s1 [bs|]]; reflexivity.
Qed.

Lemma gzsw_deflate_fast_body : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_fast_body (set_gzhead s g) flush = gzP g (deflate_fast_body s flush).
Proof.
  intros. rewrite !gzsw3_ff_split, gzsw3_ff1_gz.
  destruct (gzsw3_ff1 s flush) as [s1 [o|]]; cbv beta iota delta [gzP]; cbn [fst snd]; [reflexivity|].
  rewrite gzsw3_ff2_gz. destruct (gzsw3_ff2 s1) as [s2 h]. cbv beta iota delta [gzP]; cbn [fst snd].
  rewrite gzsw3_ff3_gz, gzsw3_ff4_gz. destruct (gzsw3_ff4 (gzsw3_ff3 s2 h)) as [s4 b].
  cbv beta iota delta [gzP]; cbn [fst snd]. apply gzsw3_ff5_gz.
Qed.
#[export] Hint Rewrite gzsw_deflate_fast_body : gzsw.
Lemma gzsw_deflate_fast_loop : forall (fuel : nat) (s : deflate_state) (flush : Z) (g : Z),
  deflate_fast_loop fuel (set_gzhead s g) flush = gzP g (deflate_fast_loop fuel s flush).
Proof.
  intros fuel; induction fuel as [|fuel IH]; intros s flush g; [reflexivity|].
  cbv beta iota delta [deflate_fast_loop]; fold deflate_fast_loop.
  rewrite gzsw_deflate_fast_body. destruct (deflate_fast_body s flush) as [s1 o].
  rewrite gzsw_gzP_pair. cbv beta iota. destruct o; cbv beta iota; [apply IH| |]; rewrite gzsw_gzP_pair; reflexivity.
Qed.
#[export] Hint Rewrite gzsw_deflate_fast_loop : gzsw.
Lemma gzsw_deflate_tail : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_tail (set_gzhead s g) flush = gzP g (deflate_tail s flush).
Proof.
  intros. cbv beta delta [deflate_tail]. destruct (Z.eqb flush Z_FINISH).
  - rewrite gzsw_flush_block. destruct (flush_block s 1) as [s1 [bs|]]; rewrite gzsw_gzP_pair; cbv beta iota.
    + rewrite gzsw_ds_pending, gzsw_ds_wrap, gzsw_ifp. reflexivity.
    + rewrite gzsw_gzP_pair. reflexivity.
  - rewrite gzsw_ds_sym_next. destruct (negb (Z.eqb (ds_sym_next s) 0)).
    + rewrite gzsw_flush_block. destruct (flush_block s 0) as [s1 [bs|]]; rewrite gzsw_gzP_pair; cbv beta iota;
        rewrite gzsw_gzP_pair; reflexivity.
    + cbv beta iota. rewrite gzsw_gzP_pair. reflexivity.
Qed.
#[export] Hint Rewrite gzsw_deflate_tail : gzsw.
Lemma gzsw_lz_fuel : forall (s : deflate_state) (g : Z),
  lz_fuel (set_gzhead s g) = (lz_fuel s).
Proof. intros; cbv beta iota delta [lz_fuel]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_lz_fuel : gzsw.
Lemma gzsw_deflate_fast : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_fast (set_gzhead s g) flush = gzP g (deflate_fast s flush).
Proof.
  intros. cbv beta delta [deflate_fast]. rewrite gzsw_lz_fuel, gzsw_deflate_fast_loop.
  destruct (deflate_fast_loop (lz_fuel s) s flush) as [s1 [bs|]]; rewrite gzsw_gzP_pair; cbv beta iota zeta;
    [rewrite gzsw_gzP_pair; reflexivity|].
  rewrite gzsw_ds_strstart, gzsw_set_insert, gzsw_deflate_tail. reflexivity.
Qed.
#[export] Hint Rewrite gzsw_deflate_fast : gzsw.

(* ===================================================================== *)
(** ** deflate_huff_body, in stages *)
(* ===================================================================== *)

Local Definition gzsw3_hb1 (s : deflate_state) (flush : Z) : deflate_state * option loop_out :=
    if Z.eqb (ds_lookahead s) 0 then
      let s := fill_window s in
      if Z.eqb (ds_lookahead s) 0 then
        if Z.eqb flush Z_NO_FLUSH then (s, Some (LRet need_more)) else (s, Some LBreak)
      else (s, None)
    else (s, None).
Local Definition gzsw3_hb3 (s : deflate_state) (bflush : bool) : deflate_state * loop_out :=
  let s := set_lookahead s (ds_lookahead s - 1) in
  let s := set_strstart s (ds_strstart s + 1) in
  gzsw3_ff5 s bflush.
Local Definition gzsw3_hb2 (s : deflate_state) : deflate_state * loop_out :=
  let s := set_match_length s 0 in
  let '(s, bflush) := tr_tally_lit s (arr_get (ds_window s) (ds_strstart s)) in
  gzsw3_hb3 s bflush.

Lemma gzsw3_hb_split : forall s flush,
  deflate_huff_body s flush
  = let '(s, early) := gzsw3_hb1 s flush in
    match early with
    | Some o => (s, o)
    | None => gzsw3_hb2 s
    end.
Proof. intros. cbv beta delta [deflate_huff_body gzsw3_hb1 gzsw3_hb2 gzsw3_hb3 gzsw3_ff5]. reflexivity. Qed.

Lemma gzsw3_hb1_gz : forall s flush g, gzsw3_hb1 (set_gzhead s g) flush = gzP g (gzsw3_hb1 s flush).
Proof.
  intros. cbv beta delta [gzsw3_hb1]. rewrite gzsw_ds_lookahead.
  destruct (Z.eqb (ds_lookahead s) 0); [|reflexivity].
  cbv zeta. rewrite gzsw_fill_window, gzsw_ds_lookahead.
  destruct (Z.eqb (ds_lookahead (fill_window s)) 0); [destruct (Z.eqb flush Z_NO_FLUSH)|];
    rewrite gzsw_gzP_pair; reflexivity.
Qed.
Lemma gzsw3_hb3_gz : forall s b g, gzsw3_hb3 (set_gzhead s g) b = gzP g (gzsw3_hb3 s b).
Proof. intros. cbv beta delta [gzsw3_hb3]. cbv zeta. autorewrite with gz3. apply gzsw3_ff5_gz. Qed.
Lemma gzsw3_hb2_gz : forall s g, gzsw3_hb2 (set_gzhead s g) = gzP g (gzsw3_hb2 s).
Proof.
  intros. cbv beta delta [gzsw3_hb2]. rewrite gzsw_set_match_length.
  generalize (set_match_length s 0); intro s1. cbv zeta.
  rewrite gzsw_ds_window, gzsw_ds_strstart, gzsw_tr_tally_lit.
  destruct (tr_tally_lit s1 (arr_get (ds_window s1) (ds_strstart s1))) as [s2 b].
  cbv beta iota delta [gzP]; cbn [fst snd]. apply gzsw3_hb3_gz.
Qed.

Lemma gzsw_deflate_huff_body : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_huff_body (set_gzhead s g) flush = gzP g (deflate_huff_body s flush).
Proof.
  intros. rewrite !gzsw3_hb_split, gzsw3_hb1_gz.
  destruct (gzsw3_hb1 s flush) as [s1 [o|]]; cbv beta iota delta [gzP]; cbn [fst snd]; [reflexivity|].
  apply gzsw3_hb2_gz.
Qed.
#[export] Hint Rewrite gzsw_deflate_huff_body : gzsw.
Lemma gzsw_deflate_huff_loop : forall (fuel : nat) (s : deflate_state) (flush : Z) (g : Z),
  deflate_huff_loop fuel (set_gzhead s g) flush = gzP g (deflate_huff_loop fuel s flush).
Proof.
  intros fuel; induction fuel as [|fuel IH]; intros s flush g; [reflexivity|].
  cbv beta iota delta [deflate_huff_loop]; fold deflate_huff_loop.
  rewrite gzsw_deflate_huff_body. destruct (deflate_huff_body s flush) as [s1 o].
  rewrite gzsw_gzP_pair. cbv beta iota. destruct o; cbv beta iota; [apply IH| |]; rewrite gzsw_gzP_pair; reflexivity.
Qed.
#[export] Hint Rewrite gzsw_deflate_huff_loop : gzsw.
Lemma gzsw_deflate_huff : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_huff (set_gzhead s g) flush = gzP g (deflate_huff s flush).
Proof.
  intros. cbv beta delta [deflate_huff]. rewrite gzsw_lz_fuel, gzsw_deflate_huff_loop.
  destruct (deflate_huff_loop (lz_fuel s) s flush) as [s1 [bs|]]; rewrite gzsw_gzP_pair; cbv beta iota zeta;
    [rewrite gzsw_gzP_pair; reflexivity|].
  rewrite gzsw_set_insert, gzsw_deflate_tail. reflexivity.
Qed.
#[export] Hint Rewrite gzsw_deflate_huff : gzsw.

(* ===================================================================== *)
(** ** deflate_rle_body, in stages *)
(* ===================================================================== *)

Local Definition gzsw3_rb1 (s : deflate_state) (flush : Z) : deflate_state * option loop_out :=
    if Z.leb (ds_lookahead s) MAX_MATCH then
      let s := fill_window s in
      if Z.leb (ds_lookahead s) MAX_MATCH && Z.eqb flush Z_NO_FLUSH then (s, Some (LRet need_more))
      else if Z.eqb (ds_lookahead s) 0 then (s, Some LBreak)
      else (s, None)
    else (s, None).
Local Definition gzsw3_rb2c (s : deflate_state) : deflate_state :=
  if Z.ltb (ds_lookahead s) (ds_match_length s) then set_match_length s (ds_lookahead s) else s.
Local Definition gzsw3_rb2o (s : deflate_state) (w : arr) (prev scan : Z) (ok : bool) : deflate_state :=
      if ok then
        let strend := ds_strstart s + MAX_MATCH in
        let scan := rle_cmp_loop 33%nat w prev scan strend in
        let s := set_match_length s (MAX_MATCH - (strend - scan)) in
        gzsw3_rb2c s
      else s.
Local Definition gzsw3_rb2r (s : deflate_state) : deflate_state :=
      let w := ds_window s in
      let scan := ds_strstart s - 1 in
      let prev := arr_get w scan in
      let '(scan, ok) := rle_cmpk 3%nat w prev scan in
      gzsw3_rb2o s w prev scan ok.
Local Definition gzsw3_rb2 (s : deflate_state) : deflate_state :=
  let s := set_match_length s 0 in
  if Z.leb MIN_MATCH (ds_lookahead s) && Z.ltb 0 (ds_strstart s) then gzsw3_rb2r s else s.
Local Definition gzsw3_rb3dt (s : deflate_state) (bflush : bool) : deflate_state * bool :=
      let s := set_lookahead s (ds_lookahead s - ds_match_length s) in
      let s := set_strstart s (ds_strstart s + ds_match_length s) in
      let s := set_match_length s 0 in
      (s, bflush).
Local Definition gzsw3_rb3d (s : deflate_state) : deflate_state * bool :=
      let '(s, bflush) := tr_tally_dist s 1 (ds_match_length s - MIN_MATCH) in
      gzsw3_rb3dt s bflush.
Local Definition gzsw3_rb3 (s : deflate_state) : deflate_state * bool :=
  if Z.leb MIN_MATCH (ds_match_length s) then gzsw3_rb3d s else gzsw3_ff4l s.

Lemma gzsw3_rb_split : forall s flush,
  deflate_rle_body s flush
  = let '(s, early) := gzsw3_rb1 s flush in
    match early with
    | Some o => (s, o)
    | None =>
      let s := gzsw3_rb2 s in
      let '(s, bflush) := gzsw3_rb3 s in
      gzsw3_ff5 s bflush
    end.
Proof.
  intros. cbv beta delta [deflate_rle_body gzsw3_rb1 gzsw3_rb2c gzsw3_rb2o gzsw3_rb2r gzsw3_rb2 gzsw3_rb3dt gzsw3_rb3d
                          gzsw3_rb3 gzsw3_ff4l gzsw3_ff5].
  reflexivity.
Qed.

Lemma gzsw3_rb1_gz : forall s flush g, gzsw3_rb1 (set_gzhead s g) flush = gzP g (gzsw3_rb1 s flush).
Proof.
  intros. cbv beta delta [gzsw3_rb1]. rewrite gzsw_ds_lookahead.
  destruct (Z.leb (ds_lookahead s) MAX_MATCH); [|reflexivity].
  cbv zeta. rewrite gzsw_fill_window, gzsw_ds_lookahead.
  destruct (Z.leb (ds_lookahead (fill_window s)) MAX_MATCH && Z.eqb flush Z_NO_FLUSH);
    [rewrite gzsw_gzP_pair; reflexivity|].
  destruct (Z.eqb (ds_lookahead (fill_window s)) 0); rewrite gzsw_gzP_pair; reflexivity.
Qed.
Lemma gzsw3_rb2c_gz : forall s g, gzsw3_rb2c (set_gzhead s g) = set_gzhead (gzsw3_rb2c s) g.
Proof.
  intros. cbv beta delta [gzsw3_rb2c]. rewrite gzsw_ds_lookahead, gzsw_ds_match_length.
  destruct (Z.ltb (ds_lookahead s) (ds_match_length s)); [apply gzsw_set_match_length|reflexivity].
Qed.
Lemma gzsw3_rb2o_gz : forall s w prev scan ok g,
  gzsw3_rb2o (set_gzhead s g) w prev scan ok = set_gzhead (gzsw3_rb2o s w prev scan ok) g.
Proof.
  intros. cbv beta delta [gzsw3_rb2o]. destruct ok; [|reflexivity].
  cbv zeta. rewrite gzsw_ds_strstart, gzsw_set_match_length. apply gzsw3_rb2c_gz.
Qed.
Lemma gzsw3_rb2r_gz : forall s g, gzsw3_rb2r (set_gzhead s g) = set_gzhead (gzsw3_rb2r s) g.
Proof.
  intros. cbv beta delta [gzsw3_rb2r]. cbv zeta. rewrite gzsw_ds_window, gzsw_ds_strstart.
  destruct (rle_cmpk _ _ _ _) as [sc ok]. apply gzsw3_rb2o_gz.
Qed.
Lemma gzsw3_rb2_gz : forall s g, gzsw3_rb2 (set_gzhead s g) = set_gzhead (gzsw3_rb2 s) g.
Proof.
  intros. cbv beta delta [gzsw3_rb2]. rewrite gzsw_set_match_length.
  generalize (set_match_length s 0); intro s1. cbv zeta. rewrite gzsw_ds_lookahead, gzsw_ds_strstart.
  destruct (_ && _); [apply gzsw3_rb2r_gz|reflexivity].
Qed.
Lemma gzsw3_rb3dt_gz : forall s b g, gzsw3_rb3dt (set_gzhead s g) b = gzP g (gzsw3_rb3dt s b).
Proof. intros. cbv beta delta [gzsw3_rb3dt]. cbv zeta. autorewrite with gz3. rewrite gzsw_gzP_pair. reflexivity. Qed.
Lemma gzsw3_rb3d_gz : forall s g, gzsw3_rb3d (set_gzhead s g) = gzP g (gzsw3_rb3d s).
Proof.
  intros. cbv beta delta [gzsw3_rb3d]. rewrite gzsw_ds_match_length, gzsw_tr_tally_dist.
  destruct (tr_tally_dist s 1 (ds_match_length s - MIN_MATCH)) as [s1 b].
  cbv beta iota delta [gzP]; cbn [fst snd]. apply gzsw3_rb3dt_gz.
Qed.
Lemma gzsw3_rb3_gz : forall s g, gzsw3_rb3 (set_gzhead s g) = gzP g (gzsw3_rb3 s).
Proof.
  intros. cbv beta delta [gzsw3_rb3]. rewrite gzsw_ds_match_length.
  destruct (MIN_MATCH <=? ds_match_length s); [apply gzsw3_rb3d_gz|apply gzsw3_ff4l_gz].
Qed.

Lemma gzsw_deflate_rle_body : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_rle_body (set_gzhead s g) flush = gzP g (deflate_rle_body s flush).
Proof.
  intros. rewrite !gzsw3_rb_split, gzsw3_rb1_gz.
  destruct (gzsw3_rb1 s flush) as [s1 [o|]]; cbv beta iota delta [gzP]; cbn [fst snd]; [reflexivity|].
  rewrite gzsw3_rb2_gz, gzsw3_rb3_gz. destruct (gzsw3_rb3 (gzsw3_rb2 s1)) as [s3 b].
  cbv beta iota delta [gzP]; cbn [fst snd]. apply gzsw3_ff5_gz.
Qed.
#[export] Hint Rewrite gzsw_deflate_rle_body : gzsw.
Lemma gzsw_deflate_rle_loop : forall (fuel : nat) (s : deflate_state) (flush : Z) (g : Z),
  deflate_rle_loop fuel (set_gzhead s g) flush = gzP g (deflate_rle_loop fuel s flush).
Proof.
  intros fuel; induction fuel as [|fuel IH]; intros s flush g; [reflexivity|].
  cbv beta iota delta [deflate_rle_loop]; fold deflate_rle_loop.
  rewrite gzsw_deflate_rle_body. destruct (deflate_rle_body s flush) as [s1 o].
  rewrite gzsw_gzP_pair. cbv beta iota. destruct o; cbv beta iota; [apply IH| |]; rewrite gzsw_gzP_pair; reflexivity.
Qed.
#[export] Hint Rewrite gzsw_deflate_rle_loop : gzsw.
Lemma gzsw_deflate_rle : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_rle (set_gzhead s g) flush = gzP g (deflate_rle s flush).
Proof.
  intros. cbv beta delta [deflate_rle]. rewrite gzsw_lz_fuel, gzsw_deflate_rle_loop.
  destruct (deflate_rle_loop (lz_fuel s) s flush) as [s1 [bs|]]; rewrite gzsw_gzP_pair; cbv beta iota zeta;
    [rewrite gzsw_gzP_pair; reflexivity|].
  rewrite gzsw_set_insert, gzsw_deflate_tail. reflexivity.
Qed.
#[export] Hint Rewrite gzsw_deflate_rle : gzsw.
Lemma gzsw_deflate_slow_insert : forall (fuel : nat) (s : deflate_state) (max_insert : Z) (g : Z),
  deflate_slow_insert fuel (set_gzhead s g) max_insert = set_gzhead (deflate_slow_insert fuel s max_insert) g.
Proof. ltac2:(KReplay.run1z_chk (kr_t_DeflateGzSw3 ()) [] "##Tlp%1p%2p'2g00T>S10g00T]Q!s-$00S11g001VS12Q12g009;S13Q!s<$U>S14f3g002RS15f2f0O2S16f1O3Q15Q14f3f2f1O3f0O2O3i201gpB1120i21:max_insert!s:$1i221s!s1$2S17i234fuelpB0123Q11Q!tP'EGS18!s7$6O2Q!t[$Q16Q16O3e!s5'4g00VfS19Q!t]/Q19!t^/e!t&$0!s+$1!s+$2Q10Q17!t</24S1:!s7$5g0043S1;f2g005VS1<g0063S1=Q16O1S1>g00C0S1?g00CNS1@O1O2S1AO!v8$!sk$3Q11f0!t]$;f3Q1<Q1=f3O1Q1?Q!sV%O2S1Bf!s_$CO3i241d!tj$4Q1:!td$=f2O!tn%!ub%!sq+f0!sl/f1O2Q!si%51z!si$5Q!vW&!sY$2!tL&2!tL3D!x6%E!v|,EQ1E!v|$>g00GHS1F!x[%O6Q1;!wC$AO2S1Gg00Q4f2f0Q1AO3O6!sf'G!sf$Q!vg&C!v$01g00WES1H!s1&eS1IQ1=f0O1f4O2g00XBS1J!wZ%g00X_S1Kf0!sI&O2O3S1Lf0n010!s#$2000!s}&Z@S1Mf0g00[fS1Ng00\CS1Of0!uh3P!t+$!tP&]hS1Qg00^FS1RQ!sU%g00<\S1SO2O1S1TQ14f9f0f6O3!tH3pB2122!s+%S1U!s/%!w8&4!w8&4!tN1!tK$!sP&f2O2O3!x_'1!xb,0!xb,HQ1If0f4O2Q!vI%1!vI%S1V!sa&!xW%HQ!vh,3O2S1WO!sg+WQ1W!x@$=Q15f0f!u}$XO1S1YQ1F!s7%!x-&!sm%Y!si%Z!s^$!te$HQ1V!s+$3!v\+f0Q!wp'Q1KQ!~r$!tg$[!t7$[O1S1\O2S1]O3S1^Q1[!w}35!so%!u0&2O1f5O2!s{/f!{h'O2S1_O3S1`f2!sl1S1af4!#3w$61b!v/$6!tz'!t}B3f5O2S1b!t}$b!yu%Q1b!tt:!sf1f3!~&&!zR%cf3!s]1f5O2O3f0Q1:g00^cS1d!sb%O2S1eg00_CS1fQ12f4!u^&\!tM%!#5+'!t:&f0O3S1g!tU$c!u#%hO3i271p!uc$7!#30:!tz+!t4$5!u&$!#5a$O3Q1h!yS,_!tC$!tm&!sd96f0!s]%5Q1gf6!uQ'!sH%:Q11f1!s4$!sb7:g00`]S1i!uF&2f1O4!st&f0f:!{i/:!tY$!sP&Q15f1f9O2S1jf0O4S1k!v=-g!z/%:O2S1l!sh&7!#3{&j!t\+f0Q!sE+4!#5h&j!#5C+jQ1j!|%$!u'+kO3g00a=S1m!s9'!tM$O6!uG&9!tp+f1!tf%n!sY$ba!sD$!s;%O6!sy-nO3Q!st'!sE'!wD%!tf%!s:$2n2001127000121124!sF$2!uM$!vw74Q1_!w\+`!}1%o!uB$\Q1F!}C%O6Q1]g00dE!yy$f4!#7O-^Q!sV&!v4%[!v4,[Q1[O3en01126!{9$1!#5C%6!}c%!wb%3O2S1pO1S1q!tM%rf0O6i281E!sS$8!}6/Q1Z!}71XQ1Y!{Z%X!~w<WQ!#8=4!#64$!xY'!sQ+V!}U01!#6%%!zi$1!#392sf3!#=911Q!#8f,Q!#8C$:f0f7!#8C:S1t!#8=,a!s\$!s8&!#4>$!#7}0!tx%Mf0Q1NQ1O!{b%!vR$uO1S1v!#8q+S1wO!si$!tn0!sc$1!sc%f1!#:q2x!~w%y!|X02!#:m%!~4-!sl+!#>|15O2Q!sd+!#>w-P!tr%z!y1,zQ1z!yK$vg00enS1{!u?%O6Q1MQ1uQ1wO2S1|g00gXf0f4Q1w!z3/|!sf$!v2'y!wK3!wE-;f0f8!wE5S1}!w?-Mf2!v3&2!#<V5!sP&!#4`$!#<V3O!#<V1QQ1Rf0Q!#>7$!s5%!w4+!#>K%~!#<b2T!#<T+TQ1T!v8$!xL&6!sY$20Q!vA$6!#<Q-!t%$2!t9,T!#<T+~!#:U54f<!#5D$8O2S21f9O3S22Q21!|F<!u2'2!u2+!sl$f2!sb%3!#<42f8!v@+6!tR'!tU6!~V$3f9O2S24f:O3Q24!#;u=4f=f3f:O3S25!#;g39!#;g'!z'&23!uV%6!{_225!sR%!#7j/26O2Q22f;f2f9f8!yx-22Q26!#5,+21!zz+2!s4$!#5,:!vQ&!#50$7O!vX,f0O6!#4}$i292w!#J[$9Q1xO1!{Y$5f1!}5$27!~:&27!zI1!sg/:2w!#KJ$:Q1sO!{W+r!#5q0pQ1q!#5;$p!vT2!sq-;1w!sp$;Q1BO1Q1;!wc%1O2S28!#ES$Q28!tY;!xK'G!},-!#Do'!|N$!#6w3S29!sM$!#6#1!#>G'1!#OA$!#O<$!s+$3!sD-0Q11f2f1Q1D!wS$!sr6f7f3f0f4!#H7@!s+%i2<1f!x8$3!sK%1112<!v/$!#OE%!s+$3i2=Cdeflate_slow!#Q<&?100012=f7!t@61!#IQ12:!#3y,!u5%!s8&!#Pk%!vl'4g00iCS2;!#Im$!#QE-!s:%!#QIAi2>2IH!s2$>!u6%f0O4!s0%o").
Qed.
#[export] Hint Rewrite gzsw_deflate_slow_insert : gzsw.

(* ===================================================================== *)
(** ** deflate_slow_body, in stages (ff1 / ff2 / ff5 as in deflate_fast_body) *)
(* ===================================================================== *)

#[local] Hint Rewrite gzsw_deflate_slow_insert : gz3.

Local Definition gzsw3_sb3 (s : deflate_state) : deflate_state :=
  let s := set_prev_length s (ds_match_length s) in
  let s := set_prev_match s (ds_match_start s) in
  set_match_length s (MIN_MATCH - 1).
Local Definition gzsw3_sb4c (s : deflate_state) : deflate_state :=
      if Z.leb (ds_match_length s) 5
         && (Z.eqb (ds_strategy s) Z_FILTERED
             || (Z.eqb (ds_match_length s) MIN_MATCH
                 && Z.ltb TOO_FAR (wrap32 (ds_strstart s - ds_match_start s))))
      then set_match_length s (MIN_MATCH - 1)
      else s.
Local Definition gzsw3_sb4m (s : deflate_state) (hash_head : Z) : deflate_state :=
      let '(s, ml) := longest_match s hash_head in
      let s := set_match_length s ml in
      gzsw3_sb4c s.
Local Definition gzsw3_sb4 (s : deflate_state) (hash_head : Z) : deflate_state :=
    if negb (Z.eqb hash_head NIL) && Z.ltb (ds_prev_length s) (ds_max_lazy_match s)
       && Z.leb (wrap32 (ds_strstart s - hash_head)) (ds_w_size s - MIN_LOOKAHEAD)
    then gzsw3_sb4m s hash_head
    else s.
Local Definition gzsw3_sb5dt (s : deflate_state) (max_insert : Z) (bflush : bool) : deflate_state * loop_out :=
    let s := set_lookahead s (wrap32 (ds_lookahead s - (ds_prev_length s - 1))) in
    let s := set_prev_length s (ds_prev_length s - 2) in
    let s := deflate_slow_insert (Z.to_nat (ds_prev_length s)) s max_insert in
    let s := set_match_available s 0 in
    let s := set_match_length s (MIN_MATCH - 1) in
    let s := set_strstart s (ds_strstart s + 1) in
    gzsw3_ff5 s bflush.
Local Definition gzsw3_sb5d (s : deflate_state) : deflate_state * loop_out :=
    let max_insert := wrap32 (ds_strstart s + ds_lookahead s - MIN_MATCH) in
    let '(s, bflush) := tr_tally_dist s (wrap32 (ds_strstart s - 1 - ds_prev_match s))
                                        (ds_prev_length s - MIN_MATCH) in
    gzsw3_sb5dt s max_insert bflush.
Local Definition gzsw3_sb5lt (s : deflate_state) (bflush : bool) : deflate_state * loop_out :=
    let s := if bflush then flush_block_only s 0 else s in
    let s := set_strstart s (ds_strstart s + 1) in
    let s := set_lookahead s (ds_lookahead s - 1) in
    if Z.eqb (cs_avail_out (ds_strm s)) 0 then (s, LRet need_more) else (s, LCont).
Local Definition gzsw3_sb5l (s : deflate_state) : deflate_state * loop_out :=
    let '(s, bflush) := tr_tally_lit s (arr_get (ds_window s) (ds_strstart s - 1)) in
    gzsw3_sb5lt s bflush.
Local Definition gzsw3_sb5n (s : deflate_state) : deflate_state * loop_out :=
    let s := set_match_available s 1 in
    let s := set_strstart s (ds_strstart s + 1) in
    let s := set_lookahead s (ds_lookahead s - 1) in
    (s, LCont).
Local Definition gzsw3_sb5 (s : deflate_state) : deflate_state * loop_out :=
  if Z.leb MIN_MATCH (ds_prev_length s) && Z.leb (ds_match_length s) (ds_prev_length s) then gzsw3_sb5d s
  else if negb (Z.eqb (ds_match_available s) 0) then gzsw3_sb5l s
  else gzsw3_sb5n s.

Lemma gzsw3_sb_split : forall s flush,
  deflate_slow_body s flush
  = let '(s, early) := gzsw3_ff1 s flush in
    match early with
    | Some o => (s, o)
    | None =>
      let '(s, hash_head) := gzsw3_ff2 s in
      let s := gzsw3_sb3 s in
      let s := gzsw3_sb4 s hash_head in
      gzsw3_sb5 s
    end.
Proof.
  intros. cbv beta delta [deflate_slow_body gzsw3_ff1 gzsw3_ff2 gzsw3_ff5 gzsw3_sb3 gzsw3_sb4c gzsw3_sb4m gzsw3_sb4
                          gzsw3_sb5dt gzsw3_sb5d gzsw3_sb5lt gzsw3_sb5l gzsw3_sb5n gzsw3_sb5].
  reflexivity.
Qed.

Lemma gzsw3_sb3_gz : forall s g, gzsw3_sb3 (set_gzhead s g) = set_gzhead (gzsw3_sb3 s) g.
Proof. intros. cbv beta delta [gzsw3_sb3]. cbv zeta. autorewrite with gz3. reflexivity. Qed.
Lemma gzsw3_sb4c_gz : forall s g, gzsw3_sb4c (set_gzhead s g) = set_gzhead (gzsw3_sb4c s) g.
Proof.
  intros. cbv beta delta [gzsw3_sb4c]. rewrite gzsw_ds_match_length, gzsw_ds_strategy, gzsw_ds_strstart, gzsw_ds_match_start.
  destruct (_ && _); [apply gzsw_set_match_length|reflexivity].
Qed.
Lemma gzsw3_sb4m_gz : forall s h g, gzsw3_sb4m (set_gzhead s g) h = set_gzhead (gzsw3_sb4m s h) g.
Proof.
  intros. cbv beta delta [gzsw3_sb4m]. rewrite gzsw_longest_match. destruct (longest_match s h) as [s1 ml].
  cbv beta iota zeta delta [gzP]; cbn [fst snd]. rewrite gzsw_set_match_length. apply gzsw3_sb4c_gz.
Qed.
Lemma gzsw3_sb4_gz : forall s h g, gzsw3_sb4 (set_gzhead s g) h = set_gzhead (gzsw3_sb4 s h) g.
Proof.
  intros. cbv beta delta [gzsw3_sb4]. rewrite gzsw_ds_prev_length, gzsw_ds_max_lazy_match, gzsw_ds_strstart, gzsw_ds_w_size.
  destruct (_ && _ && _); [apply gzsw3_sb4m_gz|reflexivity].
Qed.
Lemma gzsw3_sb5dt_gz : forall s mi b g, gzsw3_sb5dt (set_gzhead s g) mi b = gzP g (gzsw3_sb5dt s mi b).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw3 ()) [] "##AZp%1p'2g0000S10g001VS11g00WEQ!s-$24S12Q!sA$2RS13g00ibS14f3g00kFS15g00[fS16g00l]S17Q13f3f0O2S18O1S19Q!sB$\CS1:Q!s9%;g00C0S1<g00CNS1=O1O2O2O1S1>O2f0O!t@&9;S1?g00^c!s6%n@S1@O2S1Ag00o_S1Bg0043S1Cg00;5S1Dg011?S1Eg00U>S1Fg012iS1GQ1:g00Z@S1Hf0Q16Q1:f0O1Q1<g013IQ!tQ$1S1IO2O2S1JO1O1Q1Jf3O3g00<\S1KO2!u?$13nQ1<!sW%2S1LO2S1Mg005VS1Ng0063S1OQ1M!t'$!sM&O2f2O2g00_CS1PQ1@f1Q1BQ1CQ1DQ1EQ1FQ!tq$Q1HQ14f4Q15!tr$7f4O1!t|&4!sw/S1QO2!s/%R!sF%Q1RO1Q!u6'S!u6%Sf3O3Q!u1%!tw$TQ1NQ1OQ1T!tm5O3S1UO3i201dpB0120Q12Q11Q1:f3O1!s0$?Q1A!u0=3!u31Q13f4f1!xF%VQ16f0!tB/O1O2f!u9$W!u9'W!u9-X!u9%X!u93Y!u9'Y!u95Q!u7%11z!u7$1!u7+Q14f3!tg'9!vp&3!vp1Z!vp'[!ucVVQ!wX'f1!y?$f0!u@+\!u@%\!u@3]!u@']!u@:!u;17!wLVf0!tf+S1^!ti&!sO$^!w1-_!to%_!to3`!to'`!toE0!tG$H!w/0!u$&!vw+a!tK'a!tK&S1bO2S1c!#34$d!sl$!uS<f0!}Y%ef0!tw3f!tw'f!tw?!{6,Q1cO1S1g!vl>!~|%3Q1Sf1O2!t?3h!t?'h!v8K!u;%gO1S1iQ1cf!|}$j!uo%k!uo8f0!t@$S1l!tC&m!tC'm!u\E!tC%EQ1j!sk&n!t9%o!t95f0!t-&p!t-'p!t-KDQ1n!sc&q!t-%r!t-2f0!s{%!#6k%!sz+S1s!wc:OQ1qO1S1t!wc43Q1T!{%%N!#3P0!w<=CQ1q!tO$t!~H/uO2S1v!#9]%!t2+f0!t`2g015NQ1vf1f0O!ss%rQ1uO2g00Q4Q1qf0Q1uO3O6!u+$rO1g00GH!s?$O2O6!v>$o!v>$g00OHQ1n!w2%!sX$EQ1k!wb$g0171Q1j!x^%!sB$FQ1iQ1df2O3g018`Q!yJ&f0O4O!|Q%d!t<$enS1wQ!|O%O6!~]'a!uQ%b!tF$gX!s7$Q1b!t&%9g01:O!#=8$!sr&3Q1[!s5$1Q1w!s2'6Q1;Q1w!sO,4Q18Q1>O2S1xg01<7f3f0Q1>!s}%!vc%x!vo$J!s+$FQ!}a$4O3!s5$l!s+$p!s+$s!s+$Bf0f7O2i221spB2122!s+;S1y!s/%Q!#<+$0Q1a!si$!s=&O3O3e!tR%g01=`S1zQ18f2f1O3!sY,zf3!s9%!sU$i231g!xW$3i241b!s1$4i252mi!s2$5!s+$2o").
Qed.
Lemma gzsw3_sb5d_gz : forall s g, gzsw3_sb5d (set_gzhead s g) = gzP g (gzsw3_sb5d s).
Proof.
  intros. cbv beta delta [gzsw3_sb5d]. cbv zeta.
  rewrite gzsw_ds_strstart, gzsw_ds_lookahead, gzsw_ds_prev_match, gzsw_ds_prev_length, gzsw_tr_tally_dist.
  destruct (tr_tally_dist s (wrap32 (ds_strstart s - 1 - ds_prev_match s)) (ds_prev_length s - MIN_MATCH)) as [s1 b].
  cbv beta iota delta [gzP]; cbn [fst snd]. apply gzsw3_sb5dt_gz.
Qed.
Lemma gzsw3_sb5lt_gz : forall s b g, gzsw3_sb5lt (set_gzhead s g) b = gzP g (gzsw3_sb5lt s b).
Proof.
  intros. cbv beta delta [gzsw3_sb5lt]. destruct b; cbv beta iota zeta; autorewrite with gz3;
  rewrite gzsw_ifp; reflexivity.
Qed.
Lemma gzsw3_sb5l_gz : forall s g, gzsw3_sb5l (set_gzhead s g) = gzP g (gzsw3_sb5l s).
Proof.
  intros. cbv beta delta [gzsw3_sb5l]. rewrite gzsw_ds_window, gzsw_ds_strstart, gzsw_tr_tally_lit.
  destruct (tr_tally_lit s (arr_get (ds_window s) (ds_strstart s - 1))) as [s1 b].
  cbv beta iota delta [gzP]; cbn [fst snd]. apply gzsw3_sb5lt_gz.
Qed.
Lemma gzsw3_sb5n_gz : forall s g, gzsw3_sb5n (set_gzhead s g) = gzP g (gzsw3_sb5n s).
Proof. intros. cbv beta delta [gzsw3_sb5n]. cbv zeta. autorewrite with gz3. rewrite gzsw_gzP_pair. reflexivity. Qed.
Lemma gzsw3_sb5_gz : forall s g, gzsw3_sb5 (set_gzhead s g) = gzP g (gzsw3_sb5 s).
Proof.
  intros. cbv beta delta [gzsw3_sb5]. rewrite gzsw_ds_prev_length, gzsw_ds_match_length, gzsw_ds_match_available.
  destruct (_ && _); [apply gzsw3_sb5d_gz|].
  destruct (negb _); [apply gzsw3_sb5l_gz|apply gzsw3_sb5n_gz].
Qed.

Lemma gzsw_deflate_slow_body : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_slow_body (set_gzhead s g) flush = gzP g (deflate_slow_body s flush).
Proof.
  intros. rewrite !gzsw3_sb_split, gzsw3_ff1_gz.
  destruct (gzsw3_ff1 s flush) as [s1 [o|]]; cbv beta iota delta [gzP]; cbn [fst snd]; [reflexivity|].
  rewrite gzsw3_ff2_gz. destruct (gzsw3_ff2 s1) as [s2 h]. cbv beta iota delta [gzP]; cbn [fst snd].
  rewrite gzsw3_sb3_gz, gzsw3_sb4_gz. apply gzsw3_sb5_gz.
Qed.
#[export] Hint Rewrite gzsw_deflate_slow_body : gzsw.
Lemma gzsw_deflate_slow_loop : forall (fuel : nat) (s : deflate_state) (flush : Z) (g : Z),
  deflate_slow_loop fuel (set_gzhead s g) flush = gzP g (deflate_slow_loop fuel s flush).
Proof.
  intros fuel; induction fuel as [|fuel IH]; intros s flush g; [reflexivity|].
  cbv beta iota delta [deflate_slow_loop]; fold deflate_slow_loop.
  rewrite gzsw_deflate_slow_body. destruct (deflate_slow_body s flush) as [s1 o].
  rewrite gzsw_gzP_pair. cbv beta iota. destruct o; cbv beta iota; [apply IH| |]; rewrite gzsw_gzP_pair; reflexivity.
Qed.
#[export] Hint Rewrite gzsw_deflate_slow_loop : gzsw.
Lemma gzsw_deflate_slow : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_slow (set_gzhead s g) flush = gzP g (deflate_slow s flush).
Proof.
  intros. cbv beta delta [deflate_slow]. rewrite gzsw_lz_fuel, gzsw_deflate_slow_loop.
  destruct (deflate_slow_loop (lz_fuel s) s flush) as [s1 [bs|]]; rewrite gzsw_gzP_pair; cbv beta iota;
    [rewrite gzsw_gzP_pair; reflexivity|].
  rewrite gzsw_ds_match_available. destruct (negb (Z.eqb (ds_match_available s1) 0)).
  - rewrite gzsw_ds_window, gzsw_ds_strstart, gzsw_tr_tally_lit.
    destruct (tr_tally_lit s1 (arr_get (ds_window s1) (ds_strstart s1 - 1))) as [s2 x].
    rewrite gzsw_gzP_pair. cbv beta iota zeta.
    rewrite gzsw_set_match_available, gzsw_ds_strstart, gzsw_set_insert, gzsw_deflate_tail. reflexivity.
  - cbv zeta. rewrite gzsw_ds_strstart, gzsw_set_insert, gzsw_deflate_tail. reflexivity.
Qed.
#[export] Hint Rewrite gzsw_deflate_slow : gzsw.

(* ===================================================================== *)
(** ** deflate_stored_body, in stages *)
(* ===================================================================== *)

(* the stored block's length bytes, then the flush *)
Local Definition gzsw3_stA (s : deflate_state) (len : Z) : deflate_state :=
      let pb := ds_pending_buf s in
      let p := ds_pending s in
      let pb := arr_set pb (p - 4) (wrap8 len) in
      let pb := arr_set pb (p - 3) (wrap8 (Z.shiftr len 8)) in
      let pb := arr_set pb (p - 2) (wrap8 (Z.lnot len)) in
      let pb := arr_set pb (p - 1) (wrap8 (Z.shiftr (wrap32 (Z.lnot len)) 8)) in
      let s := set_pending_buf s pb in
      flush_pending s.
(* the window's part *)
Local Definition gzsw3_stB (s : deflate_state) (left len : Z) : deflate_state * Z :=
        if negb (Z.eqb left 0) then
          let left := if Z.ltb len left then len else left in
          let st := ds_strm s in
          let st := cs_emit st (arr_slice (ds_window s) (ds_block_start s) left) in
          let st := cset_avail_out st (cs_avail_out st - left) in
          let st := cset_total_out st (wrap64 (cs_total_out st + left)) in
          let s := set_strm s st in
          let s := set_block_start s (ds_block_start s + left) in
          (s, len - left)
        else (s, len).
(* the input's part *)
Local Definition gzsw3_stC (s : deflate_state) (len : Z) : deflate_state :=
        if negb (Z.eqb len 0) then
          let '(s, _) := read_buf s RB_next_out len in
          let st := ds_strm s in
          let st := cset_avail_out st (cs_avail_out st - len) in
          let st := cset_total_out st (wrap64 (cs_total_out st + len)) in
          set_strm s st
        else s.
Local Definition gzsw3_stD (s : deflate_state) (left len last : Z) : deflate_state * Z * bool :=
      let s := tr_stored_block s None 0 last in
      let s := gzsw3_stA s len in
      let '(s, len) := gzsw3_stB s left len in
      let s := gzsw3_stC s len in
      (s, last, false).

Lemma gzsw3_st_split : forall s flush min_block,
  deflate_stored_body s flush min_block
  = let len := MAX_STORED in
    let have := Z.shiftr (ds_bi_valid s + 42) 3 in
    if Z.ltb (cs_avail_out (ds_strm s)) have then (s, 0, true)
    else
      let have := cs_avail_out (ds_strm s) - have in
      let left := wrap32 (ds_strstart s - ds_block_start s) in
      let avail_in := cs_avail_in (ds_strm s) in
      let len := if Z.ltb (left + avail_in) len
                 then wrap32 (left + avail_in) else len in
      let len := if Z.ltb have len then have else len in
      let allb := Z.leb left len && Z.eqb (len - left) avail_in in
      if Z.ltb len min_block
         && ((Z.eqb len 0 && negb (Z.eqb flush Z_FINISH))
             || Z.eqb flush Z_NO_FLUSH
             || negb allb)
      then (s, 0, true)
      else
        let last := if Z.eqb flush Z_FINISH && allb then 1 else 0 in
        gzsw3_stD s left len last.
Proof. intros. cbv beta delta [deflate_stored_body gzsw3_stD gzsw3_stA gzsw3_stB gzsw3_stC]. reflexivity. Qed.

Lemma gzsw3_stA_gz : forall s len g, gzsw3_stA (set_gzhead s g) len = set_gzhead (gzsw3_stA s len) g.
Proof. intros. cbv beta delta [gzsw3_stA]. cbv zeta. autorewrite with gz3. reflexivity. Qed.
Lemma gzsw3_stB_gz : forall s left len g, gzsw3_stB (set_gzhead s g) left len = gzP g (gzsw3_stB s left len).
Proof.
  intros. cbv beta delta [gzsw3_stB]. destruct (negb (Z.eqb left 0)); [|reflexivity].
  cbv zeta. autorewrite with gz3. rewrite gzsw_gzP_pair. reflexivity.
Qed.
Lemma gzsw3_stC_gz : forall s len g, gzsw3_stC (set_gzhead s g) len = set_gzhead (gzsw3_stC s len) g.
Proof.
  intros. cbv beta delta [gzsw3_stC]. destruct (negb (Z.eqb len 0)); [|reflexivity].
  rewrite gzsw_read_buf. destruct (read_buf s RB_next_out len) as [s1 x].
  cbv beta iota zeta delta [gzP]; cbn [fst snd]. autorewrite with gz3. reflexivity.
Qed.
Lemma gzsw3_stD_gz : forall s left len last g,
  gzsw3_stD (set_gzhead s g) left len last
  = let '(x, y1, y2) := gzsw3_stD s left len last in (set_gzhead x g, y1, y2).
Proof.
  intros. cbv beta delta [gzsw3_stD]. cbv zeta.
  rewrite gzsw_tr_stored_block, gzsw3_stA_gz, gzsw3_stB_gz.
  destruct (gzsw3_stB (gzsw3_stA (tr_stored_block s None 0 last) len) left len) as [s1 l1].
  cbv beta iota delta [gzP]; cbn [fst snd]. rewrite gzsw3_stC_gz. reflexivity.
Qed.

Lemma gzsw_deflate_stored_body : forall (s : deflate_state) (flush : Z) (min_block : Z) (g : Z),
  deflate_stored_body (set_gzhead s g) flush min_block = let '(x, y1, y2) := (deflate_stored_body s flush min_block) in (set_gzhead x g, y1, y2).
Proof.
  intros. rewrite !gzsw3_st_split. cbv zeta.
  rewrite gzsw_ds_bi_valid, gzsw_ds_strm, gzsw_ds_strstart, gzsw_ds_block_start.
  match goal with |- (if ?c then _ else _) = _ => destruct c end; cbv beta iota; [reflexivity|].
  match goal with |- (if ?c then _ else _) = _ => destruct c end; cbv beta iota; [reflexivity|].
  apply gzsw3_stD_gz.
Qed.
#[export] Hint Rewrite gzsw_deflate_stored_body : gzsw.
Lemma gzsw_deflate_stored_loop : forall (fuel : nat) (s : deflate_state) (flush : Z) (min_block : Z) (g : Z),
  deflate_stored_loop fuel (set_gzhead s g) flush min_block = gzP g (deflate_stored_loop fuel s flush min_block).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw3 ()) [] "##Tcp%1p'2g00T>S10g00T]Q!s-$00S11g001VS12Q!s%$g009;S13g00^cS14Q11Q12O2S15g01?BS16f4g002RS17f3f0O2S18f2f1O4g00_CS19Q12f0Q16f4f3!s@%O3O3i201gpB1120i219min_block!s9$1i225flush!s5$2i231s!s1$3S1:i244fuelpB012!ta&!t}+24S1;Q15g00`]S1<!sE'8g00<\S1=O4S1>Q15Q13!s+$!sH+7f4f1O2S1?Q1=O4f0O3i251p!t5$5g00EGS1@!sZ$>O2!se'>Q1>O3eQ!u^+!sv&f3!sl$O3S1Ag00baS1B!sH$!s?'6!sh-A!sh$!s5%6g00VfS1CQ!vg'!t&,6Q1C!vc/e!tj$0!s+$1!s+$2!s+$3Q10Q1:!v911@jS1D!s|'3S1EQ14!vH%WES1FO2S1GQ1@Q1Gf0!uW&Gf0Q1DQ1?f3f2O3O3g01BRQ1G!s<$7f5f2O2f4f3O3!s;$!sY$2f0O3!vT%f0!t2%Q1F!s[%f5!sT'!x#+Gf1!vT$!sK%!wU-1f6O2f0O4f2O4i261xi272y1n2001125000120126127i282y2!s@&6!s@'5128S1Hg01Bn!tH%f2!wA+!tF$HO3Q1;!tj$!tv16f5f!x+$I!tyI7!ty,!tn7!th7!vP'5!tJ-!vP'!t#%5f1!s<&2!yo,1f0O4S1J!s@%g00^FS1Kf0Q1=O2S1LQ16f=f1f:f9O4Q1Jn010!s#$20000i295broken01129!s=,:4last!u23312:S1M!u569!zU&4!u4/Q1Df7f6f5O3Q!s\9!~Z%;2e!zz%;Q1I!wD1!v/3!w_/!v;0!wS>9!wSW!w<9!w,&Q!vv%>f1f;f:!vv6!vm1!ve9N!ve>!xs4N!v\;f0!sN'!vL;!v>'2!v>;;!v>%S1O!vA;!v,IBf1f?f>!v,ZP!v,>9!tO02!tO;@f1f=f<!tO6S1Q!tRE!vm'!t9+!vm@0!vm-Og01D]!vZ;!uPM0Q1J!th<1!sN';!tE$!x10<!x1'R!sB$!#:j32f=O2f1!#:f$!#73$Q!#:\%R!#:\+RQ1R!#:\+<Q1JO3Q!#:G$<!#3o$O6i2<1z!sh$<i2=1d!s1$=!sD$!#6o&501012112=12<!vm[E=!vmhQ!vmE@!tB$L!u}&F!yb$LO3Q1Kf1Q1=O2!|l1!}H'6fD!#>d$?O2S1SfAf@O4!w;-Sf3O4S1T!zG1!tv&?!sn0f4!sd%S1U!#8#+4f3O4!sc1!z_'!xo%!so$>Q16fCf3f@f?O4S1VO3S1W!xs+f!t?-UO3!xj,V!wF13!sx,@f0O3S1XQ1X!t<%!z3<C!z3'Y!t>-!yw5Y!yw,YQ1Y!yw,C!yw/C!yw,>2z!#@S$>i2?2d!s2%?!yy20!yy,pB2!t=$6fCQ17f3f>O2S1Z!v1'[fB!v>%f>!#BG-[Q1W!tZ$!uP2Zf2O4S1\!uJ+Q1T!uK5\!uK,\Q1\!uK,>!x0,!#?E$3S1]!uZ&>!#?X/!sa%]O3ei2@1bn0112@!xY$101!uJ$@i2A1E!s1$A!}%%!||C!sk&1!sk%!}%B!#;w;:!#;w@!#8\HAf1f>f=!#8\W!~@>!#=1I?f1f<f;!tLX!#Gr+@!#F6%!w685!sF$2125f2f0O6!wn'!s++;!wF7E!u6G!}++2Q15!#Lr$!#Li$!#Ld$!s+$4!sM10Q15f3!z;,2Q1!wB$!#Bl03!#Id&^!tUEf9f4f1f6f5!x2li2B1f!sa$4!sa%1012B!w'$!#Kw/!s+$4i2CCdeflate_stored_loopp?1!sz$Cf9!tm91!tm21!#3;2!#?W$_!tp01!y|00!vW1^Q!sT9!y@$!xT'6g00iCS1`f5O1!#Nm8!sA$!#NqGi2D2IH!s2$D!v+%f0O4!s0%o").
Qed.
#[export] Hint Rewrite gzsw_deflate_stored_loop : gzsw.
(* the high-water mark (deflate_stored_fin's first step and deflate_stored_used's last) *)
Local Definition gzsw3_suh (s : deflate_state) : deflate_state :=
  if Z.ltb (ds_high_water s) (ds_strstart s) then set_high_water s (ds_strstart s) else s.
(* deflate_stored_fin after its first step *)
Local Definition gzsw3_sfr (s : deflate_state) (flush : Z) : deflate_state * block_state :=
  let have := Z.shiftr (ds_bi_valid s + 42) 3 in
  let have := MIN (ds_pending_buf_size s - have) MAX_STORED in
  let min_block := MIN have (ds_w_size s) in
  let left := wrap32 (ds_strstart s - ds_block_start s) in
  if Z.leb min_block left
     || ((negb (Z.eqb left 0) || Z.eqb flush Z_FINISH) && negb (Z.eqb flush Z_NO_FLUSH)
         && Z.eqb (cs_avail_in (ds_strm s)) 0 && Z.leb left have)
  then
    let len := MIN left have in
    let last := if Z.eqb flush Z_FINISH && Z.eqb (cs_avail_in (ds_strm s)) 0 && Z.eqb len left
                then 1 else 0 in
    let s := tr_stored_block s (Some (ds_block_start s)) len last in
    let s := set_block_start s (ds_block_start s + len) in
    let s := flush_pending s in
    (s, if negb (Z.eqb last 0) then finish_started else need_more)
  else (s, need_more).

Lemma gzsw3_sf_split : forall s flush, deflate_stored_fin s flush = gzsw3_sfr (gzsw3_suh s) flush.
Proof. intros. cbv beta delta [deflate_stored_fin gzsw3_sfr gzsw3_suh]. reflexivity. Qed.

Lemma gzsw3_suh_gz : forall s g, gzsw3_suh (set_gzhead s g) = set_gzhead (gzsw3_suh s) g.
Proof.
  intros. cbv beta delta [gzsw3_suh]. rewrite gzsw_ds_high_water, gzsw_ds_strstart.
  destruct (Z.ltb (ds_high_water s) (ds_strstart s)); [apply gzsw_set_high_water|reflexivity].
Qed.
Lemma gzsw3_sfr_gz : forall s flush g, gzsw3_sfr (set_gzhead s g) flush = gzP g (gzsw3_sfr s flush).
Proof.
  intros. cbv beta delta [gzsw3_sfr]. cbv zeta.
  rewrite gzsw_ds_bi_valid, gzsw_ds_pending_buf_size, gzsw_ds_w_size, gzsw_ds_strstart, gzsw_ds_block_start,
    gzsw_ds_strm.
  match goal with |- (if ?c then _ else _) = _ => destruct c end; [|rewrite gzsw_gzP_pair; reflexivity].
  rewrite gzsw_tr_stored_block, gzsw_ds_block_start, gzsw_set_block_start, gzsw_flush_pending, gzsw_gzP_pair.
  reflexivity.
Qed.

Lemma gzsw_deflate_stored_fin : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_stored_fin (set_gzhead s g) flush = gzP g (deflate_stored_fin s flush).
Proof. intros. rewrite !gzsw3_sf_split, gzsw3_suh_gz. apply gzsw3_sfr_gz. Qed.
#[export] Hint Rewrite gzsw_deflate_stored_fin : gzsw.
Lemma gzsw_deflate_stored_slide : forall (s : deflate_state) (have : Z) (g : Z),
  deflate_stored_slide (set_gzhead s g) have = gzP g (deflate_stored_slide s have).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw3 ()) [] "##`-p%1p%2p'2g0000S10g001VS11Q11g0024S12Q!s<$2RS13g01E]S14f2g00[fS15g01GCS16Q13f2f0O2S17O1S18g01HhS19Q!s6%:O2S1;O!sI$!sw%9;S1<Q10f0Q13Q14f3Q15Q16f3O1Q19f3O1O2O2S1=f1O2S1>O3i201dpB0120Q12Q11Q16f2O1!s0$<Q1!sp/f0Q19Q13f3!se%?O1S1@O2O2f1O2Q!su%11z!su$1!su'9!su;!tg&f0!sh0!sc%g00EGS1A!sX,2!sX&!ss$!sz$!s]$!v=$BO2!t+'BQ1BO3eQ1:g01JHS1C!vb%O6Q!v_$Km!s6,4Q17Q1;O2S1Dg01MWf2f0Q1;O3O6!sv'D!sv$!uB$0Q1>!s+$<g00^c!s1$!u~$Ef0!wF%43S1Ff0Q15g0063S1Gf0!t}%0!w@'H!sP$1OBS1If0g01PcS1J!y1%>RS1Kf0O1g00<\S1LQ!s5%!sg&Q!su%O6O2S1M!t@%WES1N!sy%R<S1Og01RYS1P!sl&C0S1Qg013Ig00CNS1RO1O1S1SO2S1Tg01T:S1Uf0g005VS1VQ!s`%Q1QQ!sQ$!w$$n010!s#$2!{7%W!tI%kFS1XQ1Vf7!uW,!xV%N!v9$OQ1Gf1O1g01U\S1Yf1O1O2g01W<S1Zf1!sE&O2f1!t01!t,%`]S1[!w&%f0f1O4S1\i221spB2122S1]i234have!s7$3!s=%!s+/S1^!s/%g00_CS1_Q11f2Q14f4!yb&4!vz%4!u`%!t;$!sY&O3!zH&0!s<$2!zF'!xL%Q1GQ13f0f!xA$`O1S1a!|%$!s1$bO2S1cO2f!sz'!}I-Ff1!sf%f1!tJ%1!y/'df3O2S1e!tF,!|M%!yY&!|M/!sk%!}D+1!s`%fO1S1g!wy$3O2Q!sp+!}?-!sp:!t]&!}?&!sc3!}:+H!ue%h!|{,hQ1h!|{$bQ1C!v,%O6Q1ag00GHS1i!s9,FQ1`Q1cO2S1jg00Q4f0f2Q1c!|y/j!st$!w3'e!vY'!|l%Q!{X$Q!z;$Q!z6%8!z63]!xx5S1k!s/%Q!xm%4Q1F!#3Q%G!#3Q1!t#$k!xm;!wP6I!wC%5O2S1lQ!}{$Q1KQ1lO1S1mQ1LQ1m!wi$!s7$nf0O6O2!vh$If1!sV+!xw%L!s0+!y%$!|&'!~I$o!t1%p!x>0!wY%If0!tG-3f0f4O2S1qO1S1r!s|$r!tP$!s7$s!#3G'S1tO2f4!z]2p!z9-g00D3S1u!#40'u!yL-!u5+f0Q1Lf0Q1n!u#-f5O2!ss$i241a!sx$4!zA>!v&=f0!s|7!zU4M!uj%v!zU,vQ1v!zU$s!zU%4!zB%rg00Ho!s6,IQ1qQ1tO2g01X]f0f4Q1t!zO%G!vQ&wQ!{'$!sW&!xe+q!u$'!w&+sQ1w!xM%v!{%,p!{%3!z{-9!z{-S1x!z~5S1y!zx06Q1If2!vI,2!vI+!{,,!{;&!tW%0Q!sh'!{48P!wQ/NQ1Of0Q1SO2Q1OQ1P!wP%SO2S1z!w:0NQ1T!w0&NQ1TQ1T!w0$P!z<%!zn${O1S1|g01ZCS1}!s<%!v]&N!t+$|!t$&~!sd$!t_$NQ1z!s+$!w&%N!zQ&U!#A:$8O2S20Q1VQ1PQ20O1S2!#:B,S22O2S23Q2!#:I1!y5$!#:''P!v@%!uY$Uf2!st%!s:%!#;4+S24f2!#;7125f8O2O3i251b!v%$5!t|'!u#93f9O2S26!u#'6!t21Q26!tv:!sh$f3!ti&3!ti37f3!s_1f9O2O3f!#:?-Uf2Q22O!vR$!~<03Q27!tf%8!#9Y2P!#C$4!tT%f0!#>H/9O2Q!sd+!}9-24!wh%9!}9+29Q29O3eQ21Q1}!x0%O6Q23g01[if2f8Q!zU$!|c'23!sV&!sz%20!sp,!s4$3en01125!uo$100!{>$5!xE%!#7+$7O2S2:O1S2;!yt%2<f0O6i261E!sT$6!wq/Q1~!wr${!w1$|!wd01{!wd6W!{'$3!w/-!sm%zQ1Uf1!ww&1!ww1!#@f2S2=f7!w\,!~s'!~m$:!#:j9S2>!~d08Q25!v5$>!~9>!#6d/1!t0'f0!t'%!t>,!#?b$1S2?!xB01Q1x!wF&1Q1xQ1x!w`$9!~A%8!sY%@!#6Y$8!~9+!t$'9Q2@!t7%x!vN&1Q2?!t\'!uk$!#DQ/!|?%;O2S2AO1S2BQ1YQ2A!~7%CQ1ZQ2AQ2BO2Q2A!vn3D!sl$\!#>/,3!vF&:!t\&;!#=w+!#Er3!|n$Y!#M'$S2EQ1Zf3!s>&O2!|y3S2F!t;5!wD+!t&%!wD%Y!|\/NQ1OQ2Bf0O2Q2E!#Bp2G!sQ3f0!t`+!sU0A!#69&!sX&!t2$O2S2G!#72'2GQ2G!wo$!vq$2f:O2S2HO1S2IQ1i!s7%O6!v|$!s<$Jg01]P!s>,!t|+IQ2JO2S2K!sw$!#7E%2E!#5D5ZQ13f4f<O2S2LQ1GQ2LO1S2MO2S2NQ2L!#75>G!#HL$Y!#HL$Q1Zf4!s;&O2S2Of4!wF3Pf<O2!v1&5!t^'!ta95f=O2S2Q!ta$Q!vl%Q!#6r=Zf5Q1Gf5!tJ%Rf5!#6e1=!#6e3Zf4Q2MO2f<!#6e4R!tL%S!#6e2!uh&!#6e-Zf5f0O2f=O2Q!sW+!#6X-O!v{%T!#5f+TQ2TO3eQ2MQ1i!wC%O6Q2Ng01_5f4f<Q2M!#6X-N!sV&!#6X%L!sp,LQ2L!#6X:2Cf0O6!#6752K!}I$HQ2IO2Q2H!xQ;2GQ1Zf2!#?x&2!#<D2!z4$!#6N,2Ff;!#5r4!#Og+3O4S2U!#5b/<Q2P!t9$U!#5b:E!sh+!#4j$<O2f2O4S2V!sB$<!sH31f=O2f3O4f0O3i271p!sv$7!v[$EQ2V!v[&EQ2VQ2V!vu$!tY&!ty-2O4O3g00ba!sA$!s8&6i282w4!sw$8Q2FO1Q2D!w',i292w!u5%9Q2?!#7O/!ti%9O!#4v%!s[/:2w2!s[$:Q2=O!#56&2<Q1UQ2:Q1VQ2;!#?b0:!wN2!ss-;2w1!ss$;Q1oO1Q1IQ!#LG+!#L?'nQ1GQ1l!#He%!se-<2w0!se$<Q1dO1Q1FQ1f!#S4&fO1Q!#QT%!sY-=1w!sX$=Q1!u4$4Q1?!#TJ$Q1!uz$@!sX1!wD%g01`[S2WQ17!#[}$!wJ$0Q2Wf2f1O!xw$ei2>1g!t'$>!s+$!vz%2o").
Qed.
#[export] Hint Rewrite gzsw_deflate_stored_slide : gzsw.
(* deflate_stored_mid's slide *)
Local Definition gzsw3_smA (s : deflate_state) (have : Z) : deflate_state * Z :=
    if Z.ltb have (cs_avail_in (ds_strm s)) && Z.leb (ds_w_size s) (ds_block_start s)
    then deflate_stored_slide s have
    else (s, have).
(* its read into the window *)
Local Definition gzsw3_smR (s : deflate_state) (have : Z) : deflate_state :=
      let '(s, _) := read_buf s (RB_window (ds_strstart s)) have in
      let s := set_strstart s (ds_strstart s + have) in
      set_insert s (ds_insert s + MIN have (wrap32 (ds_w_size s - ds_insert s))).
(* the rest *)
Local Definition gzsw3_smB (s : deflate_state) (have flush : Z) : deflate_state * block_state :=
  let have := if Z.ltb (cs_avail_in (ds_strm s)) have then cs_avail_in (ds_strm s) else have in
  let s := if negb (Z.eqb have 0) then gzsw3_smR s have else s in
  deflate_stored_fin s flush.

Lemma gzsw3_sm_split : forall s flush,
  deflate_stored_mid s flush
  = let have := wrap32 (ds_window_size s - ds_strstart s) in
    let '(s, have) := gzsw3_smA s have in
    gzsw3_smB s have flush.
Proof. intros. cbv beta delta [deflate_stored_mid gzsw3_smA gzsw3_smR gzsw3_smB]. reflexivity. Qed.

Lemma gzsw3_smA_gz : forall s have g, gzsw3_smA (set_gzhead s g) have = gzP g (gzsw3_smA s have).
Proof.
  intros. cbv beta delta [gzsw3_smA]. rewrite gzsw_ds_strm, gzsw_ds_w_size, gzsw_ds_block_start.
  destruct (_ && _); [apply gzsw_deflate_stored_slide|reflexivity].
Qed.
Lemma gzsw3_smR_gz : forall s have g, gzsw3_smR (set_gzhead s g) have = set_gzhead (gzsw3_smR s have) g.
Proof.
  intros. cbv beta delta [gzsw3_smR]. rewrite gzsw_ds_strstart, gzsw_read_buf.
  destruct (read_buf s (RB_window (ds_strstart s)) have) as [s1 x].
  cbv beta iota zeta delta [gzP]; cbn [fst snd]. autorewrite with gz3. reflexivity.
Qed.
Lemma gzsw3_smB_gz : forall s have flush g, gzsw3_smB (set_gzhead s g) have flush = gzP g (gzsw3_smB s have flush).
Proof.
  intros. cbv beta delta [gzsw3_smB]. cbv zeta. rewrite gzsw_ds_strm.
  destruct (negb _); [rewrite gzsw3_smR_gz|]; apply gzsw_deflate_stored_fin.
Qed.

Lemma gzsw_deflate_stored_mid : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_stored_mid (set_gzhead s g) flush = gzP g (deflate_stored_mid s flush).
Proof.
  intros. rewrite !gzsw3_sm_split. cbv zeta. rewrite gzsw_ds_window_size, gzsw_ds_strstart, gzsw3_smA_gz.
  destruct (gzsw3_smA s (wrap32 (ds_window_size s - ds_strstart s))) as [s1 h].
  cbv beta iota delta [gzP]; cbn [fst snd]. apply gzsw3_smB_gz.
Qed.
#[export] Hint Rewrite gzsw_deflate_stored_mid : gzsw.

(* ===================================================================== *)
(** ** deflate_stored_used, in stages *)
(* ===================================================================== *)

Local Definition gzsw3_sua (s : deflate_state) : deflate_state :=
          let s := set_matches s 2 in
          let st := ds_strm s in
          let s := set_window s (arr_upd (ds_window s) 0
                     (arr_slice (cs_input st) (cs_next_in st - ds_w_size s) (ds_w_size s))) in
          let s := set_strstart s (ds_w_size s) in
          set_insert s (ds_strstart s).
Local Definition gzsw3_sue (s : deflate_state) : deflate_state :=
  if Z.ltb (ds_matches s) 2 then set_matches s (ds_matches s + 1) else s.
Local Definition gzsw3_suf (s : deflate_state) : deflate_state :=
  if Z.ltb (ds_strstart s) (ds_insert s) then set_insert s (ds_strstart s) else s.
Local Definition gzsw3_sud (s : deflate_state) : deflate_state :=
              let s := set_strstart s (ds_strstart s - ds_w_size s) in
              let s := set_window s (arr_blit (ds_window s) 0 (ds_window s) (ds_w_size s) (ds_strstart s)) in
              let s := gzsw3_sue s in
              gzsw3_suf s.
Local Definition gzsw3_suc (s : deflate_state) (used : Z) : deflate_state :=
  if Z.leb (ds_window_size s - ds_strstart s) used then gzsw3_sud s else s.
Local Definition gzsw3_sub (s : deflate_state) (used : Z) : deflate_state :=
          let s := gzsw3_suc s used in
          let st := ds_strm s in
          let s := set_window s (arr_upd (ds_window s) (ds_strstart s)
                     (arr_slice (cs_input st) (cs_next_in st - used) used)) in
          let s := set_strstart s (ds_strstart s + used) in
          set_insert s (ds_insert s + MIN used (wrap32 (ds_w_size s - ds_insert s))).
Local Definition gzsw3_su1 (s : deflate_state) (used : Z) : deflate_state :=
      let s := if Z.leb (ds_w_size s) used then gzsw3_sua s else gzsw3_sub s used in
      set_block_start s (ds_strstart s).

Lemma gzsw3_su_split : forall s used,
  deflate_stored_used s used
  = let used := wrap32 (used - cs_avail_in (ds_strm s)) in
    let s := if negb (Z.eqb used 0) then gzsw3_su1 s used else s in
    gzsw3_suh s.
Proof.
  intros. cbv beta delta [deflate_stored_used gzsw3_suh gzsw3_sua gzsw3_sue gzsw3_suf gzsw3_sud gzsw3_suc gzsw3_sub
                          gzsw3_su1].
  reflexivity.
Qed.

Lemma gzsw3_sua_gz : forall s g, gzsw3_sua (set_gzhead s g) = set_gzhead (gzsw3_sua s) g.
Proof. intros. cbv beta delta [gzsw3_sua]. cbv zeta. autorewrite with gz3. reflexivity. Qed.
Lemma gzsw3_sue_gz : forall s g, gzsw3_sue (set_gzhead s g) = set_gzhead (gzsw3_sue s) g.
Proof.
  intros. cbv beta delta [gzsw3_sue]. rewrite gzsw_ds_matches.
  destruct (Z.ltb (ds_matches s) 2); [apply gzsw_set_matches|reflexivity].
Qed.
Lemma gzsw3_suf_gz : forall s g, gzsw3_suf (set_gzhead s g) = set_gzhead (gzsw3_suf s) g.
Proof.
  intros. cbv beta delta [gzsw3_suf]. rewrite gzsw_ds_strstart, gzsw_ds_insert.
  destruct (Z.ltb (ds_strstart s) (ds_insert s)); [apply gzsw_set_insert|reflexivity].
Qed.
Lemma gzsw3_sud_gz : forall s g, gzsw3_sud (set_gzhead s g) = set_gzhead (gzsw3_sud s) g.
Proof.
  intros. cbv beta delta [gzsw3_sud]. cbv zeta. autorewrite with gz3.
  rewrite gzsw3_sue_gz. apply gzsw3_suf_gz.
Qed.
Lemma gzsw3_suc_gz : forall s used g, gzsw3_suc (set_gzhead s g) used = set_gzhead (gzsw3_suc s used) g.
Proof.
  intros. cbv beta delta [gzsw3_suc]. rewrite gzsw_ds_window_size, gzsw_ds_strstart.
  destruct (Z.leb (ds_window_size s - ds_strstart s) used); [apply gzsw3_sud_gz|reflexivity].
Qed.
Lemma gzsw3_sub_gz : forall s used g, gzsw3_sub (set_gzhead s g) used = set_gzhead (gzsw3_sub s used) g.
Proof.
  intros. cbv beta delta [gzsw3_sub]. rewrite gzsw3_suc_gz.
  generalize (gzsw3_suc s used); intro s1. cbv zeta. autorewrite with gz3. reflexivity.
Qed.
Lemma gzsw3_su1_gz : forall s used g, gzsw3_su1 (set_gzhead s g) used = set_gzhead (gzsw3_su1 s used) g.
Proof.
  intros. cbv beta delta [gzsw3_su1]. rewrite gzsw_ds_w_size.
  destruct (Z.leb (ds_w_size s) used); [rewrite gzsw3_sua_gz|rewrite gzsw3_sub_gz];
    cbv zeta; autorewrite with gz3; reflexivity.
Qed.

Lemma gzsw_deflate_stored_used : forall (s : deflate_state) (used : Z) (g : Z),
  deflate_stored_used (set_gzhead s g) used = set_gzhead (deflate_stored_used s used) g.
Proof.
  intros. rewrite !gzsw3_su_split. cbv zeta. rewrite gzsw_ds_strm.
  destruct (negb _); [rewrite gzsw3_su1_gz|]; apply gzsw3_suh_gz.
Qed.
#[export] Hint Rewrite gzsw_deflate_stored_used : gzsw.
Lemma gzsw_deflate_stored : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_stored (set_gzhead s g) flush = gzP g (deflate_stored s flush).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw3 ()) [] "##fjp%1p%2p'2g0000S10g001VS11Q11g0024S12!s1$1HhS13f2O!s@&9;S14!s1%kFS15g01bDS16g00[fS17g01c\S18g002RS19f3f1O2S1:O1g00C0S1;g01eFg013Ig00CNS1<O1O1O1S1=O2S1>f0O!t=$5Q16Q17Q18f3O1Q1=O2Q13f3O1O2O1S1?O3i201zpB0120Q!u#$Q18!tz&Q!tu$!sl+f0!sg3Q1?O3!sb%g00EGS1@!sW/!sp+!s\&2!tE'AO2!t&'AQ1AO3eQ18Q19f2f0O2S1BO1S1Cg01ek!s9%O6Q13Q!s>%Dg01JH!s>,!tr0Q1C!t=&D!to%AO3!uM'?!uI%g00^cS1EQ10g01gZS1FO2S1Gf0!wt%i;S1Hg01j]S1IQ19f5f3O2!v|%J!si$EQ10!s/$Gg01?BS1Kg012iS1Lg005VS1Mg01l;S1NQ!sh%6f4O2S1OO1S1PO1Q1;Q!wx$!v'$QQ1Of5f1O4g01m^S1Rf1f2O2S1S!tq$0WES1T!t;$0]hS1Ug00^FS1Vf1g00<\S1W!so%Xg00`]S1Y!tm$Ff0g01oFS1ZO4S1[Q!sj&20gS1\Q!s%&UQ1Vf8g021ES1]!vQ%!s:+2`S1^!uq$2Q1VQ1HQ1If0O1O1Q1WO2S1_!s?$g0063S1`f0O1g01GCS1a!sM$2S1bO2Q!t_/249S1cO4S1dg025ZS1ef0f8O2n010!s#$20000!s41i211spB2121S1fi221xi234lastn2001122000121!s%$3i244used!sX$4i259min_block!s9$5g00_CS1gQ1Ff2!zl04!zl-4!{J'1!up&5!xr%h!xr2Q1KQ1LQ1MQ!x^$f6!v?%!xQ/if6!xP%Q1f!u$7!tx%!tk%O3!|a'!t,$2g027AS1jQ1I!tm%j!{Y'Hf0O1Q1hO3i261c!s[$6Q!}9&H!sV&O1S1k!|},kQ1k!|}$!zV$4f2!to%lg028_S1m!s9&!|e+HQ1lO1!s[$!|U'!uv%4Q!|@&!v%>Q19f7f5O2S1n!v33Q1nf6f3O4S1oQ!{P$!z_%Q1XQ!zk'Q!zf29Q!za09Q!z\,!zH$!z'$dQ!yi$9!yiA!yd'p!wU=Q!y7%4!vj&!xE&!xi@7!u\3f7!u['qQ!t:?!xc3!t3+O2S1r!tX$1f4!t=$Q!yb$2O4O3Q1r!wO$rf0!sI&5Q1qO3S1sO3i271p!sz$7!sw$j!u;&!yW'r!sY,!u;,!yh%!u65O3Q1s!tq&6!sW$i!tU'S1t!ss$!v4+!t&-6f0O3S1uQ1uO3f0!sH'2!sH$Y!s5'9f1f9O2f0O4S1v!uK-f0!tA&7!{<$rQ1v!{0&rQ1vQ1v!{0$!t8$9!sv+f1!so%wO3g00baS1x!sG$!s>%O6!w,%i281d!s1$8!s?$2!wb&7!wb'812!y;%7!uH04Q1tO3S1yQ1y!tL$PQ1m!#8-$O!v7%!#7u%!v8$zg02:B!wz+f4O5!|i&rQ1z!si$!v+'s!un'G!yw/f0Q1Rf1f4O2!|0H:!|01:!|0?:!|0I{!zt7!|&&6!{s?8!{s48f7f4O4Q!sz9!{j+7Q1q!yi4!v50!wS&7f0O3!v?%5!v?J;!v?1;!v??;!v?I|!v?>7!x;3|!up;!|+@:O2S1}f0O4!y<@9!u{J?!u{1?!u{+S1~!u~6?!u~G!u{>;Q1Rf2f7O2S20!to-!tK$2Q!#@M%21!t~<=!t~1=!w{?=!t{AS22!t~%O3S2!z/-!vW%9!vf%6O2S24!w<$25!s?$!#;4&0Q!sf'Q!sd+8Q1@!s@$5!#4K%0Q25Q25O3!sa$@Q1TQ21!sB&TQ21Q21O3!uB&3!uu&!uo$T!xI'T!t=&!#Ao%Q19f3f?O2S26Q1ZO4S27!vH9@!vH1@!xH,28!#CI'Q26!#CJ'O!#C`$`!s:$Q1a!s-$S29O2S2!uv$;!tT,26Q1cO4Q1eQ26f@!w/@1!xj&?!uC4f3!u9$!u60!tk-f3!tj-S2<!tm%!#L+$a!#K>%2S2=!sv0!td%f3!tcB0!|w'2!tI$!v|-2f>O2S2>!v|&?!sF$!wR$27!#9|1GQ2?!x;&GQ2?Q2?!#9|&Ff>!td,2!sq$O3S2@Q1x!sC$!s:'6!sc-@!sc$!#=5&2!#=5+T!v92!#=0$!wx%2:O2Q2=!#<~+!#Bw$`!#Nu-!sf$!v]$f0Q29!s^%=!#?L+!sY%a!sY9!w8&f0!s]4@!th,1~!w{,2!yg4!t#%a!#OZ%2S2A!{h,AQ2!#OZ$aQ2>O1S2Bg01Km!wL%O6!zM$!s>$Cg00GH!s>,I!s>&DQ1!sT-4!tb62D!t^02CQ2B!tV%E!tK$!uw$TQ2=!}+A4f@O2S2F!yy$S2G!{b$FfAO2S2H!yr1!xq&@!}O9A!}O1AQ!#Mo/k!vY14!vY%!#KG$!#MV,4!tU&IQ1ef4!tT%J!{H5i291b!ww$9!uW'!uZ?5!so%K!t'&L!uZ$KfB!|Y3!uW&A!~055!}8+5fBO2S2M!},>2G!|k-L!|k5G!|k,!s4$!|k+@Q2IO3S2N!|^&@!v-&!|^,GQ2N!|^'G!s\,JO3S2O!tD+f!u@,2M!#?[,2JQ!#<E+F!vO'!sP$Bf0O3S2PQ2P!#=@'F!#3M51fEO2S2Qf0O4S2R!tA-!u^/!t&+!#4//F!#G$%2SQ2S!t4%@!sL02Qg02<1O4O2!sA5!v$%2!sZ8=R!sZ;ZO4!xT$1290004!wy%0!#;6%Q2RQ2R!wF,E!x_,!#Gq$3!wO&E!#H%&i2:2b0!u]$:!#H&A9!#H&,GQ2OQ2OO3eQ2Hg02?3f4fAf@O3!xI,H!sG%!tz+20101!sj$:Q2;f0O6i2;1E!s8$;!{S/Q2!u-,Q2>!#:`+>!#@f4!#7l+!s`%A!#7u/!{I&2!s^5O3!ti,1!ti/!t]%i2<2w1!v/$<Q20O1!tt0!#?H%!#C:B<!#3G0<!#A:><!#A:BT!#@R%!uf%:Q2!#@D$!s=&!uE$Q1RQ1}f6O2g02@af1f6f:!wX%gQ11f:Q1w!xp&1f:!#Ms/9i2=1a!s1$=!xo21!#Ms4of0O6!vG'>2w!yV%>Q1hO1Q1J!sD/?1w!sC$?Q1?O!#a&'>Q13Q1:!#K&%!sU+!v}%g02BPS2UQ1Bf!vK$!uh$0Q2Uf2f1O2!ub$i2@1g!t$$@i2A5flush!s5$A!s+$1o").
Qed.
#[export] Hint Rewrite gzsw_deflate_stored : gzsw.
Lemma gzsw_run_compress_func : forall (s : deflate_state) (flush : Z) (g : Z),
  run_compress_func (set_gzhead s g) flush = gzP g (run_compress_func s flush).
Proof.
  intros. cbv beta delta [run_compress_func]. rewrite gzsw_ds_level, gzsw_ds_strategy.
  destruct (Z.eqb (ds_level s) 0); [apply gzsw_deflate_stored|].
  destruct (Z.eqb (ds_strategy s) Z_HUFFMAN_ONLY); [apply gzsw_deflate_huff|].
  destruct (Z.eqb (ds_strategy s) Z_RLE); [apply gzsw_deflate_rle|].
  destruct (Z.leb (ds_level s) 3); [apply gzsw_deflate_fast|apply gzsw_deflate_slow].
Qed.
#[export] Hint Rewrite gzsw_run_compress_func : gzsw.
Lemma gzsw_tr_align : forall (s : deflate_state) (g : Z),
  tr_align (set_gzhead s g) = set_gzhead (tr_align s) g.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw3 ()) [] "##1Lp%1p'2g0000S10g001Vg0024S11Q!s6$2RS12g02D3S13f1g02ELg02Elg00C0S14g00CNS15O1O2S16Q14g01eFQ!s8$1S17O3f0O2S18!sw%9;S19Q10f0Q12Q13f2Q16Q17O3S1:f!sk$;O3i201dpB0120g00EGS1<Q10Q18O2Q!se$Q18Q18O3eQ13Q12f1!t3%=!ss,>g02GOf1!s8%f0O4O6!sb'>!sb$Q!u[$Q1;!s+$!tc'0g02I4S1?f0g02JMS1@g02KmS1Ag02MSS1BO4S1C!sP%O9S1Df0O1i211spB2121S1E!s/%!uX&3!tc'!t6$!sB&f2O2O3!uY%!s>$!tZ%2Q1Cf2O2S1F!td02Q1?f1Q1@Q1AQ!tP%Gf3O2S1H!sl,!vB%F!vB,FQ1F!vB$?Q12f0f2O2!si0Ig02PQf0!s;+f2O5!vE,I!se$!ti'H!vE1Q!un%!u`-?f!t+/!sI3f4!ug9g02R6S1Jf0O!sJ$S1K!up3Df1O1f5!sf/<!vL'D!s^,L!uo,KQ1L!uo$J!uo%4O2O1g02SS!s3&6i222w0!su$2Q1GO1!vC&1f3!vC0f0O6i23!w}&3i241w!s\$4Q1:O1!z=&2f1O!{/+f0O6!sT%!t]%g02U<S1MQ1=O!vH%M!uG$0O2O3ei251g!sx$5!s+$1o").
Qed.
#[export] Hint Rewrite gzsw_tr_align : gzsw.

(* ===================================================================== *)
(** ** deflate_blocks (Deflate.v), in stages *)
(* ===================================================================== *)

(* the flush modes after a finished block *)
Local Definition gzsw3_dbf (s : deflate_state) (flush : Z) : deflate_state :=
        if Z.eqb flush Z_PARTIAL_FLUSH then tr_align s
        else if negb (Z.eqb flush Z_BLOCK) then
          let s := tr_stored_block s None 0 0 in
          if Z.eqb flush Z_FULL_FLUSH then
            let s := clear_hash s in
            if Z.eqb (ds_lookahead s) 0 then
              let s := set_strstart s 0 in
              let s := set_block_start s 0 in
              set_insert s 0
            else s
          else s
        else s.
(* the status after the compress function *)
Local Definition gzsw3_dbs (s : deflate_state) (bstate : block_state) : deflate_state :=
  if block_state_eqb bstate finish_started || block_state_eqb bstate finish_done then set_status s FINISH_STATE else s.
(* more input needed *)
Local Definition gzsw3_dbn (s : deflate_state) : deflate_state :=
  if Z.eqb (cs_avail_out (ds_strm s)) 0 then set_last_flush s (-1) else s.
(* the tail after a finished block *)
Local Definition gzsw3_dbt (s : deflate_state) : deflate_state * option Z :=
  if Z.eqb (cs_avail_out (ds_strm s)) 0 then (set_last_flush s (-1), Some Z_OK) else (s, None).
(* after the compress function *)
Local Definition gzsw3_dbb (s : deflate_state) (bstate : block_state) (flush : Z) : deflate_state * option Z :=
  let s := gzsw3_dbs s bstate in
  if block_state_eqb bstate need_more || block_state_eqb bstate finish_started then (gzsw3_dbn s, Some Z_OK)
  else if block_state_eqb bstate block_done then gzsw3_dbt (flush_pending (gzsw3_dbf s flush))
  else (s, None).

Lemma gzsw3_db_split : forall s flush,
  deflate_blocks s flush
  = if negb (Z.eqb (cs_avail_in (ds_strm s)) 0) || negb (Z.eqb (ds_lookahead s) 0)
       || (negb (Z.eqb flush Z_NO_FLUSH) && negb (Z.eqb (ds_status s) FINISH_STATE))
    then let '(s, bstate) := run_compress_func s flush in gzsw3_dbb s bstate flush
    else (s, None).
Proof.
  intros. cbv beta delta [deflate_blocks gzsw3_dbb gzsw3_dbf gzsw3_dbs gzsw3_dbn gzsw3_dbt]. reflexivity.
Qed.

Lemma gzsw3_dbf_gz : forall s flush g, gzsw3_dbf (set_gzhead s g) flush = set_gzhead (gzsw3_dbf s flush) g.
Proof.
  intros. cbv beta delta [gzsw3_dbf]. cbv zeta.
  destruct (Z.eqb flush Z_PARTIAL_FLUSH); [apply gzsw_tr_align|].
  destruct (negb (Z.eqb flush Z_BLOCK)); [|reflexivity].
  rewrite gzsw_tr_stored_block. generalize (tr_stored_block s None 0 0); intro s1.
  destruct (Z.eqb flush Z_FULL_FLUSH); [|reflexivity].
  rewrite gzsw_clear_hash. generalize (clear_hash s1); intro s2.
  rewrite gzsw_ds_lookahead.
  destruct (Z.eqb (ds_lookahead s2) 0); [rewrite gzsw_set_strstart, gzsw_set_block_start, gzsw_set_insert|]; reflexivity.
Qed.
Lemma gzsw3_dbs_gz : forall s b g, gzsw3_dbs (set_gzhead s g) b = set_gzhead (gzsw3_dbs s b) g.
Proof. intros. cbv beta delta [gzsw3_dbs]. destruct (_ || _); [apply gzsw_set_status|reflexivity]. Qed.
Lemma gzsw3_dbn_gz : forall s g, gzsw3_dbn (set_gzhead s g) = set_gzhead (gzsw3_dbn s) g.
Proof.
  intros. cbv beta delta [gzsw3_dbn]. rewrite gzsw_ds_strm.
  destruct (Z.eqb (cs_avail_out (ds_strm s)) 0); [apply gzsw_set_last_flush|reflexivity].
Qed.
Lemma gzsw3_dbt_gz : forall s g, gzsw3_dbt (set_gzhead s g) = gzP g (gzsw3_dbt s).
Proof.
  intros. cbv beta delta [gzsw3_dbt]. rewrite gzsw_ds_strm.
  destruct (Z.eqb (cs_avail_out (ds_strm s)) 0); [rewrite gzsw_set_last_flush|]; reflexivity.
Qed.
Lemma gzsw3_dbb_gz : forall s b flush g, gzsw3_dbb (set_gzhead s g) b flush = gzP g (gzsw3_dbb s b flush).
Proof.
  intros. cbv beta delta [gzsw3_dbb]. rewrite gzsw3_dbs_gz. cbv zeta. generalize (gzsw3_dbs s b); intro s1.
  destruct (block_state_eqb b need_more || block_state_eqb b finish_started); [rewrite gzsw3_dbn_gz; reflexivity|].
  destruct (block_state_eqb b block_done); [|reflexivity].
  rewrite gzsw3_dbf_gz, gzsw_flush_pending. apply gzsw3_dbt_gz.
Qed.

Lemma gzsw_deflate_blocks : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_blocks (set_gzhead s g) flush = gzP g (deflate_blocks s flush).
Proof.
  intros. rewrite !gzsw3_db_split.
  rewrite gzsw_ds_strm, gzsw_ds_lookahead, gzsw_ds_status, gzsw_run_compress_func.
  destruct (_ || _ || _); [| reflexivity].
  destruct (run_compress_func s flush) as [s1 b].
  cbv beta iota delta [gzP]; cbn [fst snd]. apply gzsw3_dbb_gz.
Qed.
#[export] Hint Rewrite gzsw_deflate_blocks : gzsw.
Lemma gzsw_crc_pending : forall (s : deflate_state) (beg : Z) (g : Z),
  crc_pending (set_gzhead s g) beg = set_gzhead (crc_pending s beg) g.
Proof. intros; cbv beta iota delta [crc_pending]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_crc_pending : gzsw.
Lemma gzsw_hcrc_update : forall (gzh : gz_header) (s : deflate_state) (beg : Z) (g : Z),
  hcrc_update gzh (set_gzhead s g) beg = set_gzhead (hcrc_update gzh s beg) g.
Proof. intros; cbv beta iota delta [hcrc_update]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_hcrc_update : gzsw.
(* MANUAL (zd/gzsw/gen/manual.v): str_loop *)
(** a 3-tuple match over an if whose branch is a let: by hand (field rewrites, one case per condition, IH) *)
Lemma gzsw_str_loop : forall (fuel : nat) (gzh : gz_header) (str : list Z) (s : deflate_state) (beg : Z) (g : Z),
  str_loop fuel gzh str (set_gzhead s g) beg = match (str_loop fuel gzh str s beg) with inl (x, b) => inl (set_gzhead x g, b) | inr x => inr (set_gzhead x g) end.
Proof.
  intros fuel; induction fuel as [|fuel IH]; intros gzh str s beg g; [reflexivity|].
  cbv beta iota zeta delta [str_loop]; fold str_loop.
  rewrite gzsw_ds_pending, gzsw_ds_pending_buf_size.
  destruct (ds_pending s =? ds_pending_buf_size s).
  - rewrite gzsw_hcrc_update, gzsw_flush_pending, gzsw_ds_pending.
    destruct (negb (ds_pending (flush_pending (hcrc_update gzh s beg)) =? 0)); cbv beta iota.
    + rewrite gzsw_set_last_flush. reflexivity.
    + rewrite gzsw_ds_gzindex, gzsw_set_gzindex, gzsw_put_byte, IH. destruct (buf_get _ _ =? 0); reflexivity.
  - cbv beta iota. rewrite gzsw_ds_gzindex, gzsw_set_gzindex, gzsw_put_byte, IH.
    destruct (buf_get _ _ =? 0); reflexivity.
Qed.
#[export] Hint Rewrite gzsw_str_loop : gzsw.

Lemma gzsw_deflate_comment_state : forall (gzh : gz_header) (s : deflate_state) (g : Z),
  deflate_comment_state gzh (set_gzhead s g) = gzP g (deflate_comment_state gzh s).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw3 ()) [] "##_Tp%1p%2p'2g02VTg0000S10g001VS11g0024S12Q11g02X2S13f1O1!s5$09;S14g00WES15g00]hS16g00^FS17f0g02YRS18O2O1Q16Q17Q13f!s3$!s:$S19O3i201zpB0120g00EGS1:Q15!sU,1!sU-;O2Q14!sE$;Q1;O3eQ13g002RS1<f1f0O2S1=O1S1>g02[6!s9%O6!s['!sz%>!sv&!sh$Q12!sA$9!s+$4g00^cS1?Q10g02\[S1@Q11O1O2S1A!sI$Af0g00`]S1BQ10Q!sF&Q1<f3f2O2S1Cg02]=S1D!s_%4S1EQ1@g02]_S1F!sT&Ag02^?S1Gf4O1g02_]S1HQ!tF$Q1!t<$I!s1$Ag02`<S1Jg00iCS1Kg02aXS1L!wV%b8S1MQ1Gf5O1O1S1N!vF%Of5Q1NQ1<f4f3O2S1Pg02cRS1QQ1PO1O5!t8+!uF&2e3S1Rf8!vO$3!sA$!uT/g02fRS1S!sQ$h3S1TO2S1UQ!uZ-Vi212s1pB2121i221pi234beg1n2001122000120121123S1W!t01!t$$iTS1X!uO%j6O2S1YO4S1Zi241x!sl&400021012!s'$1!sk1Q1SQ1CQ1TO2!ti,i251ln1!sc,112500S1[n010!s#$!ti$g00_CS1\!t`+!y-%A!zH,3!zH+!u223!v#/]!s=$!xV+Q!xQ%Q1HQ!xA'Q1JQ!wi&f4Q1Qf4!wY%WQ1Z!u]Jf3!u\2!uW7^!uW1O3O3i261b!|{$6!{Y'5!|'$!{B+!t93P!uR/_!uR55!uR6KQ!z^$Q!zY%6!zY%`!zY%af6Q1`Q1<f5f4O2S1bQ1QQ1b!zT5Q1Rf9!zO-V!yr%!ye9c!vZM!uJ$!v[B!vX1Q!y+-3!vG9f4!su,!vCI!v#%f5Q1Q!}t$5Q!u;Of4!u:RO3O3f0Q12!tN$E!s+$!xf%_f0O3!y&$2Q1:!sE%!#6f%!sP%EO3eQ!|#1]O3S1dg00baS1e!s@,!{q/!#6u%!sj%d!sj$:!v9-O1S1f!|+&!t=&!s5'!s<'3!vZ+f!vr0!s|%!w'/f0!zC>f1O1!z;%gf8!s6&Q1<f7f6O2S1h!z?$hO1S1i!zB7;!zBKj!zBO<f6f5O2!x42S1k!x75!wB/5!unD!uZ,f7Q1Qf7!yr%!tkNf6!td$S1l!yu?!yg'!tZ'2!tX+O2S1m!tf-m!~s4X!s]'f0!w_%n!s,%of8Q1nf7Q!wP2mf0g02kKS1p!s{'B!sB'<f1f9O2f0O4O3!w_34126S1qg02kjS1r!sc'<f0f7O2O3S1s!v384!u+$!y~%!v~,f0!y45<!y4Kt!wG>!xN,7!#6K?!vV,!{7&u!s,%vf9Q1uf8Q1Qf8!x^%!t==O3S1wO3i271s!~U$7!x'$1!yC&!s0$!up3!x<4!t@'f0!wo3Q!wj::O2S1x!wm=Q!we18O2!sN+!wb4!vj?w!#4{%0!tv$!yh,!{p&S1yQ!z\0!ua?!x_0!uR>;!z>?!uO29O2S1z!uR=!yw3=!ywK{!ywH8!{73!s]=!~@'I!tc-!vL5!v>G<!v>A!ui3?!ui%S1|!ulC!uiH:!t05>!vsI!ux'!sb%2!x2%Q1|f=O2S1}!s6$4Q10f!s>%Rf@f2f!|o$~f>O2S20O3i281d!zP$8Q1:!sY$}!#;6%0Q1}Q1}O3e!ul$!vJ%=!vJ$3S21g02lI!v'%f=!#<>'0Q21!s[$!t_&20!tU'A!ty&!uG&!uy/?Q1RfAf3f2!uk1O3!|<&8!s<$!#>[$!#LF1Q1Uf?O2S2!#:F-23!sQ$4!sW6S!u>%@!#:{3!#?N-!u1%2!u1+!#J+2!t9/4!ta6Sf1!t+$!t5%!#?Y'3!w/-AQ23!#@V'23Q23!w/$!tm$0f?!tm&g02n0S25f0f?Q1TO3O6!vW2VO3Q!#@r,?Q!#Lg-O6i291w!tE$9Q1~O1!xu$Q1<f2f>O!x|$f0O6i2:1E!w:$:!#4L$!tw%!#QW$!z9+!zy$128!sF'2f0O1!w`<zQ1YO4S26!wQ<x!sH$!#Cf326!v6,6Q26!#Cf19Q1Z!uj19f0!sp$O6!u,&0O!|>'701!#>Q$!s'$8i2;2s0!u_$;!#9=ByQ1qQ!#<o<j!~;H6!t-1y!s^?O3S27!uc$ig02oV!#D0$O6!#8x,Q1hQ1iO5S28g031<!#98-if6O6!#FT+!tE-28!t}@!tC$!vX$5!x?%!|v:Sf5!#BX$29f4O2S2:!{m/;!xU-k!|Z5:!|Z,!|@8l!#EE$!|9;;!y%,;Q2;!|9'b!t_&<Q25f5!#K<$!|12!t;329!t4/S2=!y`/4!sE16!zv82<!#Mc,2=O3ei2<1o!#EZ$<!z/'50!#Vl$<!|e%!sp'[!#Kq1^O3O3en01126010!|s$!sX$6!#U0'!}d%1O!#]0+f0O6!s}/g032`S2>f2Q1=O2!t1/0Q2>!sd&3!tx$=1g!vy$=!#B;$i2>3gzh!s3$>o").
Qed.
#[export] Hint Rewrite gzsw_deflate_comment_state : gzsw.
Lemma gzsw_copy_extra : forall (gzh : gz_header) (s : deflate_state) (n : Z) (g : Z),
  copy_extra gzh (set_gzhead s g) n = set_gzhead (copy_extra gzh s n) g.
Proof. intros; cbv beta iota delta [copy_extra]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_copy_extra : gzsw.
Lemma gzsw_extra_loop : forall (fuel : nat) (gzh : gz_header) (s : deflate_state) (beg : Z) (lft : Z) (g : Z),
  extra_loop fuel gzh (set_gzhead s g) beg lft = match (extra_loop fuel gzh s beg lft) with inl (x, b, l) => inl (set_gzhead x g, b, l) | inr x => inr (set_gzhead x g) end.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw3 ()) [] "#$0lp%1p%2p'2g00T>S10g00T]Q10g02VTS11g0000S12g001VS13Q!s%$g009;S14g02_]S15g00^cS16Q16Q12Q13O2S17!s-&8Q12O2S19g034IS1:f5f4g002RS1;f3f0O2S1<f2f1O5Q15Q!sW$Q19Q!sP%f3!sA'6Q!sz$Q19f0!t8+Q19f1g02kKS1=!sb%g00`]S1>!sU'>!sP';f1f5O2f0O4f2O4O3i202p0i211xi221bn2001120000120121122i231pi241l!sD&3!sD'0124S1?g02kjS1@!u/';f0f1O2O3S1A!sY&100021012310121O3i251gpB1125i263lft!s3$6i273be!s@%7i281s!s1$8i293gzh!s3$9S1Bi2:4fuelpB012:Q11!uY'!wd&EGS1C!vb$!v2&Q!v,6<f2O4f1O4O3S1DO2Q14!sY$DQ1DO3e!s5':g00VfS1Ef4Q!wn:Q1E!wo/?Q!up=e!u%$5!s+$6!s+$7!s+$8!s+$9Q10Q1B!uG524S1F!s1$2cRS1Gf3O1!sC$4g00WES1Hg01R<S1Ig01c\S1JQ1;f4f1O2S1KO1S1Lg005VS1Mf0f2O2O2Q1IQ1Jf4O1Q1MQ1Gf4O1f!zh$NO2S1OO3i2;1z!tf$;Q!tL$Q1J!tG,Q1HQ1If0Q1NO2Q1OO3!sQ'C!sA%!sT+!t+$3O1!y,$2S1P!w2&HQ1PQ1P!w2$JQ1<O1S1Qg01ekS1R!|$%O6Q1G!sA&Sg02oVS1T!sA,!tS&Q1Q!t4$S!t0'U!s}$!u'$HQ1O!s+$!x<%H!|M$g00kFS1Vg00[fS1W!tN$;f5!uv%XO1S1Y!tG$!s1$ZO2O1S1[!wF$35gS1\f7Q1;f6f!~@$]f0O3!}/$37ES1^f0Q1Jf0O!wC$_!s?$2e3S1`f9f0f7!sR'8gS1af0Q1Mg03:IS1bf0O1f3!u9%c!sK%;jS1df0O!y#%HQ19g00]hS1eg00^FS1fQ1Gf0O1g00<\S1g!tz%hQ!}G'g03=KS1if0g03?0S1jg00CNS1kO!}\&lQ1:f>f<f0Q1gQ1VQ1Wf9f5O2O1O5n010!s#$!~t$pB2!zi$!s+3S1m!s/%i2<4copy!s4$<S1n!}8@Xf4O4f3!}8%o!t9-100!|q1H!s+$!yi$5!yi+5!vL'!u'%!sC+!s@$!u~%p!t6$\f7f6!wk&Q!ty'!tq'q!tq>f5!tp,!tm3!#75<!uj@;f1f7O2S1r!#7-+!#6v6!#6l8sQ!#6g03!x1%t!#3u:!}I$2!{i'!{l2!vU+Q1]O1S1u!{Y$]!vZ'v!vZ&8Q1;f7f4O2f0O3S1w!tL$_!s+$`f:f0f8!vx&c!s+$!zm1Q1hQ!yy%?f=!yy/:!yySx!w~/!w&@]f5O4f4!w|7!yk3!u|-f6!yS%6!uw'y!uw'f7!up%z!s`$!tVKf6!tU=!yS^8!#=X-!yPK!yM24O2!sb+!yJ4f0!#8<&!|W$!s0$4!s+$!vG%uf0O2O1Q1y!#8A+!#8l&!sV5f0!vr-!sZ0C!sJ$p!#8[%3Q1pQ1pO3eQ1YQ1R!#73$O6Q1ZQ1T!s4,!sQ%[!sQ$!tF'y!tB'!vl$!wz$9Q1;f8f5O2S1{!~Y+!zs';f0f9!zsH@f>!zs/;!zsS|!yC1!z=/!z5'7!z5%7!vA'!u6%f8!u++!sj2!yR^9O2S1}!yUd5!yU?!xM'!wd%2Q1;Q1zf4O2S1~!s6$4Q12f0!s>$!u^%1O3S2!s|$S!#DK$=1d!sl$=!y;$2Q1~!y;&2Q1~Q1~!y;$wg03?N!}S%!|s$6!sI'w!sI$!tM&21!tC'!vM$!xs-<f0f:O3S22!s7$!#<y$Q!#<t%5!#9N$!y0>Af?!y0/<f7!y0P23!s/%!y&1\f:f9f2!xg%!sI,!xa^;O2S24!xad7!xaD=!sR$!xa+!#A<$!sc%6O2S25O1S26O2f6!vw&!xv-^f1Q1Jf1O1O2S27f7O2S28!t#,!#3e&0!#3e+!t4'1f0O2f7O2Q!sW+;!yM';Q1_!tK%9!yW+29Q29O3eQ26Q1R!tk%O6Q1^Q25Q2!sS$:g03A4f0f6Q26O3!yo+2:!sa$!yo'8Q!yo2`f=f0f;!}l&!yf16O2O2S2;Q!yi?Bf@!yi/=f8!yiIS2<!yc7^f2Q1Jf2O1!w8%!sL,!yf^=O2S2=!yfd9!yfR22f8O2S2>Q!yQ2`f=!{L$3S2?f9O2S2@!sg,!xu$2>!xk,>Q2>O3e!~]$!tW%8O2!~d%Ag02lI!~t%f8!#3V,2A!s[$!xe'@Q!xe2!xW17!#3?CCfA!xT/>!v&$!xT@S2B!xN7`f>f2f<!#33%B!xKf?O2S2C!xKd;!#33R!va+!sf%:O2S2DO1S2E!}u%F!wk$!#3=3af!#J%$bf1!w@'S2G!#5I$H!#3D2b!#3D4!sf%!#54%2f;O2Q!s^+!#3K,2;!t`%I!y^,IQ2IO3eQ2Eg03B[!u&%O6Q1aQ2DQ2FO2S2Jg03DAf0f:Q2F!#3M-J!sc$!yf'HQ!yf2!yN;DfB!yN/?!tA$!yN:S2K!yH7af2!vO&2O1f8!zi'!sS,!yR^A!#Ene=!yOS!vJ$f<O2S2LQ!y42d!y+$=O2S2M!~q3L!x9,LQ2L!~q$d!tR%<O2O1S2Ng03Eh!s6&!x%+N!sS$!x%'M!x%3!ww1EfC!ww/@!{~$!ww4S2O!wq7df2!xt%!sE,!wc^C!wcf?!wcM3!#W;%!|}'HQ1eQ1f!v+$!#Fc$eQ!#W`$1O1!s:&S2P!#\12h!#[o+hQ1h!wl$G!t[%>!sY%QQ1T!s4&6!t8/Q2Q!t9+h!ww&HQ2P!#Rb5!uZ+iQ1;f2f@O2S2RQ1jQ!#Xq$S2SO3S2TQ1:fFfDQ2R!xA,A!yD'UO5S2V!xG1!#Wh6!um'2!um+!tO/f2!tE/WO3!tB&f2Q1gQ!t3%X!t33!y+^E!y+WS2Y!y/2AO2O3S2Z!y2@2!wD'!wGB3fAO2S2[!v$,!u}%GfEQ2[!wA,Bf=!wA%\!|_3!#U;8!w+-3!w+/]!t,+f3!w+$\O5S2^!w+nF!w+Y_!w+2B!w+%`!w+;f0!#Ad,W!{,%a!s6$!w5%!ss&!#Pd$!t$,Q2]!x/%!#5y/!sV,Q2aO3S2b!}A&9Q2bQ2bO3eQ2Sg03GQf2f@!vo+!#;+&9Q2T!sM&1F!su$!wZ-2XQ2YQ!yF;S2c!sW$!#6U&!s_/^Q2_Q!uy=!u7$8Q2X!t@14!tO2f!x>aG!#6JeC!x;%d!uy;eQ2e!xA%!#8F-!u?%!u1^H!zIYfQ2f!t\%7!t?-!t_/!tQMJ!tQCS2gQ2gO3pB112;!#<G%!t=%!#r1C;f2fKO2f1O4f0O4O3O2i2>2z0!y0$>!#9T$!{M%!#PG$!uf+1!tO%=!sF'3!sF61123!sF,!#C'&!tc$2dO2!s~&0O1!s\&8010211!xD&=i2?2s!#B~$?Q2VfE!#8#+f@O5!|H,VQ2cO3en0112201020101!s^$2!#98'Q2C!#99'f0O6i2@1E!sJ$@i2A2w4!t\$A!#A<%O1Q1dQ2=!sR%!sM'B2w!|A%BQ2GO1Q1aQ24!#HV%24!#Gx&!sX/C2w!u]%CQ2?O1Q1`f=Q1}f;O3!sM/D2w1!sM$DQ27O1Q1^Q1rQ1JQ1rO1!sx1E2w!wc%EQ2!vp$\f9Q1{f1!sx1F1w!sL$FQ1yO1Q1v!sC,!zD'n!#8F0qQ1sQ!#j7<e!yd'o!#5/'1oQ1o!w><IQ1L!#n6$Q1K!#v$$!u@/!#:s-Q1U!#`l&QQ1S!#`d,5Q1K!#bk37f0f5O3S2h!s7$!#bn>0!#xh09!#{|$!#{u$!#{p$!#{i$!s+$:!sV40Q19f4!#i%>!|I-!tH'P!#c0+3O1!#wq%!#<i$i!uM'f4f0O3S2j!uO,!uDDf<f6f:!#GG-7!#e3$S2k!#_+J!s+-!#kP?3!#~%,2l!#kS0i2G1f!xb$:!t=%1112G!z+$!#}75!s+$:i2H:extra_loopp?100012Hf<!uG'!u941!u3;S2!#t>/Q1D!#nqBQ1PQ!wA%!w6%!sg2!uV3!$#vA!zw':g00iCS2nf6O1!$$y=!sG'!$$}gi2I2IH!s2$I!vx%f0O!#4i$:o").
Qed.
#[export] Hint Rewrite gzsw_extra_loop : gzsw.
