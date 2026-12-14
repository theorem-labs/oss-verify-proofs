(*              (Part D, FG P,          ): the P rle arm's SAFE reads no gzhead:
   rle_safe6p FBSAFE (set_gzhead ds g) f <-> rle_safe6p FBSAFE ds f, given the same for FBSAFE (FB6's transfer, a premise
   as in ZdGzkSlowP). As ZdGzkHuffP: the readers and the let-chain step functions of D6P/DeflRle6p_M go by the record
   (`destruct; reflexivity`), the fill by gzsolve3, the Prop readers by targeted gzsw rewrites with every callee result
   generalized first, the loop rloop_ok by induction on the fuel; the tail is deflate_huff's (ZdGzkHuffP.gz_htail_ok).
   NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Setoid.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import DeflSlow6_Mp DeflHuff6p_M DeflRle6p_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdGzkSlowP ZdGzkHuffP.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdGzkRleP () := KReplay.lz_vm "##;<I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!sD+4Init5Logic8eq_ind_rC!tpx<ds_lookaheadI!tO72eq!u//!s@$9Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3leb!u0y9MAX_MATCHK!u,;1!tHy:set_gzhead!t/tGzSw0Agzsw_!w`>!wF-prod!wf>6option00!{Gl:!tx&Blk8loop_out!zz4!to-and!xpm9!tK&Lz;fill_window!z<=eqbK!}&?1K!vwA!sF=!vw'1K!vw~t03K!vYvblock!#4B%!u6~out02!v_D2!|Ry3gzP!t$y@!}T$!z=/!t5x=!t5$gzP_pai!#8L\4D17b3D6P;DeflRle6p_M6r!u6$".
Local Open Scope Z_scope.

Section Gz.
  Variable g : Z.

  Lemma gz_fstR : forall {T} (p : deflate_state * T), fst (gzP g p) = set_gzhead (fst p) g.
  Proof. reflexivity. Qed.
  Lemma gz_sndR : forall {T} (p : deflate_state * T), snd (gzP g p) = snd p.
  Proof. reflexivity. Qed.

  (** *** readers and step functions, by the record *)
  Lemma gz_r_scan_st : forall X, r_scan_st (set_gzhead X g) = set_gzhead (r_scan_st X) g.
  Proof. intros X. destruct X; reflexivity. Qed.
  Lemma gz_rlit_st : forall X, rlit_st (set_gzhead X g) = set_gzhead (rlit_st X) g.
  Proof. intros X. destruct X; reflexivity. Qed.
  Lemma gz_rdist_st : forall X, rdist_st (set_gzhead X g) = set_gzhead (rdist_st X) g.
  Proof. intros X. destruct X; reflexivity. Qed.

  (** *** the body *)
  Lemma gz_r_fill : forall s flush, r_fill (set_gzhead s g) flush = gzP g (r_fill s flush).
  Proof. ltac2:(KReplay.run1z (kr_t_ZdGzkRleP ()) [] "##UFp%1p%2p'2g0000S10g001VS11g0024S12Q!s1%RS13f1O1!s5%45S14g004OS15g004oS16f0g005LS17O2S18Q16Q13f2O1Q!s8%9O3i201zpB0120g006lS1:Q15!sP&1!sP+;O2Q14!s@$;Q1;O3eQ13g007FS1<f1p,1gO2S1=O1S1>g008gS1?!s>'O6!sb'6Q1>!sx$!sj$Q12!s<$9!s+$4g00:OQ!uf$:oS1@g00;QS1AO1O2S1B!sK$Bf0!s-%g00=0S1C!tx%g00=NS1DQ1<f3!t['EO1S1FO1S1G!tB$g00>mS1Hf2g00?JS1IO2S1JO2S1Kg00?hS1LQ10Q1@Q1AO1Q1Fg00@HS1MQ1Ag00@jg00BI!t]%NO!uH%BQ1HQ1GQ1IO2Q!sf3Q!sa'CjO2S1OO4Q!t16EIS1P!s6$O4n010!s#$20000!s41S1Q!se3EQ!s`+S1R!sU-100g00EkS1S!sT'p,1g!u%'!xL$3!xL&!s;'!vj&Q1Df3O1O1S1T!sF&!vB$U!tK3!sM$Q!v$2T!v$8!sQ&!uw6!s@&!uvIV!sd1f3!uu/W!uu1O3O3i211b!{C$1!y|'5!zI$!yc2!ur/Q1<f4!yY'XO1S1YO1S1Z!v%&Hf3!uX$S1[O2S1\!uF3Y!v/3Z!v/8Y!v'8Y!v#I!s]3X!u}/]!u}1Q!xo7!un7f4!xb%^!u_&!uU$_!wu54!xb5^!xb:4!xb<4!xbK!x_24!s\8!x\&f0Q12!sT$<!yn&!x5'`!s<$!u%%!uh&f0O1!u`,Q1_O3i221d!yD$2!so$1!{4$1!s_-8!sS,!#61$Q!#6+%U!#5u+UQ1U!#5u$Q1`O1Q1?!t[0O6!~S%GES1a!#4Z&!#5w+K!sd$!#5o&_!zn6!vi2Q1<f5!sl&1S1b!wb$S1c!we-3Q1bO1!zt&d!sh3b!wi8b!we;S1e!wh3!#3h7!yo-5!yo%f!|P+4!tZ$!yH75!ys&S!so,HQ1f!u2&h!sW:!yy85!yy=S1i!s71O3!x?&1!w:'!w=G6!w=,j!{y33Q1j!w:+k!se3j!u&8j!{yK!~0:!ux36!vk+l!th1!sA$!tl+m!s`:!vt86O!}oJ!}G65!}G,n!}G'B!~?20!vg&!uY2l!wh+!}Q%!s]2Q1n!u`&o!sB$!t#5!tQ&6!tQ'!sU$f0O3i231p!t$$3!~'$BQ1o!~'&BQ1oQ1o!~'$!t^2gO3S1pg00HlS1q!sB1!{+,O6!|W$a!}W'S1r!~H&BQ1cQ1p!t%$!v@%!v0+5!wl%!#4N$IO2Q1m!uq01!{v$!#4D'Hf0!sM2!#4C'h!#4C+hQ1h!#4C&nO!#4C&5!#4C-bQ!tl+5Q1d!sW$!#46&m!{wI7!{w,s!yV$S1t!sO3s!#:J-u!#3QG!zs'7!zs+!zV57!zp&S1v!sC:!tD,w!~[=m!~[L8!ub,x!|:8x!|6;!}vL8!uJ+y!sC:!uJ,z!}4D7!}4,{!}4>O!}46y!}4C{!tv&|!}4A8!tQ,}!sX$f0!s~&!}2+|!}2,|Q1|!}27vO3S1~Q!},5!xr'O6!y}$a!zN'S20!},,tQ1~!},-!v%?!v|'!tP4z!v-F!wa+21!v3<}!sM,!v$421!v$+21Q21!v$7wO3S22!v$;!t%'!v,%!uz/uQ22O3en0112101020101pB2!{i$kf0O6i241E!s8$4!s['!tM5iO3!sl<\f0O6!sg1Q!sg4V!sg$!va'R!vF-]!y05R!y0,RQ1R!v-7WO3S23!v-2!#JC-!uy,RQ2!u3=!#@G$<f2!~B'Q17O2!uH3g00JPS24Q1=f0O2!t\324f1f0O2!uZ$i255flush!uJ$5i261s!s1$6o").
Qed.
  Lemma gz_r_bf : forall s b, r_bf (set_gzhead s g) b = gzP g (r_bf s b).
  Proof.
    intros s [|]; unfold r_bf; [| reflexivity].
    rewrite gzsw_flush_block. generalize (flush_block s 0). intros [X [bs|]]; reflexivity.
  Qed.
  Lemma gz_r_rest : forall s1, r_rest (set_gzhead s1 g) = gzP g (r_rest s1).
  Proof.
    intros s1. unfold r_rest. cbv zeta. rewrite gz_r_scan_st. generalize (r_scan_st s1). intros s2.
    rewrite gzsw_ds_match_length, gzsw_ds_sym_next, gzsw_ds_sym_end.
    destruct (MIN_MATCH <=? ds_match_length s2); [rewrite gz_rdist_st | rewrite gz_rlit_st]; apply gz_r_bf.
  Qed.
  Lemma gz_r_body : forall s flush, r_body (set_gzhead s g) flush = gzP g (r_body s flush).
  Proof.
    intros s flush. unfold r_body. rewrite gz_r_fill.
    destruct (r_fill s flush) as [s1 [o|]]; rewrite gzsw_gzP_pair; cbn [fst snd]; [reflexivity|].
    rewrite gz_r_rest. reflexivity.
  Qed.

  (** *** the Prop readers *)
  Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
  Context (FBgz : forall s b l t, FBSAFE (set_gzhead s g) b l t <-> FBSAFE s b l t).

  Lemma gz_rrest_ok : forall ws s1, rrest_ok FBSAFE ws (set_gzhead s1 g) <-> rrest_ok FBSAFE ws s1.
  Proof.
    intros ws s1. unfold rrest_ok. cbv zeta. rewrite gz_r_scan_st.
    assert (E : forall s2, (ds_sym_next (set_gzhead s2 g) + 3 = ds_sym_end (set_gzhead s2 g) ->
                            flush_ok6p FBSAFE (if MIN_MATCH <=? ds_match_length (set_gzhead s2 g)
                                               then rdist_st (set_gzhead s2 g) else rlit_st (set_gzhead s2 g)) 0)
                           <-> (ds_sym_next s2 + 3 = ds_sym_end s2 ->
                                flush_ok6p FBSAFE (if MIN_MATCH <=? ds_match_length s2 then rdist_st s2 else rlit_st s2) 0)).
    { intros s2. rewrite gzsw_ds_sym_next, gzsw_ds_sym_end, gzsw_ds_match_length.
      destruct (MIN_MATCH <=? ds_match_length s2); [rewrite gz_rdist_st | rewrite gz_rlit_st];
        rewrite (ZdGzkSlowP.gz_flush_ok6 g FBSAFE FBgz); reflexivity. }
    rewrite (E (r_scan_st s1)). generalize (r_scan_st s1). intros s2.
    rewrite gzsw_ds_strstart, gzsw_ds_lookahead, gzsw_ds_sym_next, gzsw_ds_lit_bufsize, gzsw_ds_sym_end, gzsw_ds_window,
      gzsw_ds_dyn_ltree_fc, gzsw_ds_dyn_dtree_fc.
    reflexivity.
  Qed.
  Lemma gz_rstep_ok : forall ws hs s flush, rstep_ok FBSAFE ws hs (set_gzhead s g) flush <-> rstep_ok FBSAFE ws hs s flush.
  Proof.
    intros ws hs s flush. unfold rstep_ok. rewrite gz_r_fill, gzsw_ds_lookahead, gzsw_ds_wrap, (ZdGzkSlowP.gz_fw_wf g).
    generalize (r_fill s flush). intros [s1 o]. rewrite gz_fstR, gz_sndR. cbn [fst snd].
    rewrite gzsw_ds_lookahead, gzsw_ds_strstart, gz_rrest_ok. reflexivity.
  Qed.
  Lemma gz_rloop_ok : forall ws hs fuel s flush,
    rloop_ok FBSAFE ws hs fuel (set_gzhead s g) flush <-> rloop_ok FBSAFE ws hs fuel s flush.
  Proof.
    intros ws hs fuel. induction fuel as [|f IH]; intros s flush; [reflexivity|].
    rewrite !rloop_ok_S, gz_rstep_ok, gz_r_body. generalize (r_body s flush). intros [s1 o].
    rewrite gz_fstR, gz_sndR. cbn [fst snd]. destruct o; try rewrite IH; reflexivity.
  Qed.

  (** *** the arm *)
  Theorem rle_safe6p_gz : forall ds f, rle_safe6p FBSAFE (set_gzhead ds g) f <-> rle_safe6p FBSAFE ds f.
  Proof.
    intros ds f. unfold rle_safe6p.
    rewrite gzsw_ds_w_size, gzsw_ds_hash_size, gzsw_lz_fuel, gzsw_deflate_rle_loop, gz_rloop_ok.
    generalize (deflate_rle_loop (lz_fuel ds) ds f). intros [X o]. rewrite gz_fstR, gz_sndR. cbn [fst snd].
    destruct o as [o|]; [reflexivity|]. rewrite (ZdGzkHuffP.gz_htail_ok g FBSAFE FBgz). reflexivity.
  Qed.
End Gz.
