(*              (Part D, FG P,          ): the P huff arm's SAFE reads no gzhead:
   huff_safe6p FBSAFE (set_gzhead ds g) f <-> huff_safe6p FBSAFE ds f, given the same for FBSAFE (FB6's transfer, a
   premise as in ZdGzkSlowP). As        's transfers: each state function of D6P/DeflHuff6p_M commutes with set_gzhead
   (gzsolve3 over the gzsw base), the Prop readers are iffs, the loop hloop_ok by induction on the fuel; flush_ok6p's
   transfer is ZdGzkSlowP's. Each state `if` is cased before the rewrite base runs (       's cost trap). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Setoid.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import DeflSlow6_Mp DeflHuff6p_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdGzkSlowP.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdGzkHuffP () := KReplay.lz_vm "##9RI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!sD+4Init5Logic8eq_ind_rC!tpx<ds_lookaheadI!tO72eq!u//!s@$9Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3eqbK!ul?1K!tC;1!uhy:set_gzhead!t/tGzSw0Agzsw_!vv>!v\-prod!v|>6option00!z]l:!tx&Blk8loop_out00!v#l9!t,&Lz;fill_windowK!uvA1K!uvC1K!uv~t03K!uvvblock!~W&!u6~out02!v_D2!{Qy3gzP!t$y@!|S$!yZ-!t5y=!t5$gzP_pai!#6a\4D17b3D6P!t'$Huff6p_M6h!u7$".
Local Open Scope Z_scope.

Section Gz.
  Variable g : Z.

  Lemma gz_fstH : forall {T} (p : deflate_state * T), fst (gzP g p) = set_gzhead (fst p) g.
  Proof. reflexivity. Qed.
  Lemma gz_sndH : forall {T} (p : deflate_state * T), snd (gzP g p) = snd p.
  Proof. reflexivity. Qed.
  #[local] Hint Rewrite @gz_fstH @gz_sndH : gzsl.

  (** *** state functions (hlit0 is a let-chain of 7 setters: gzsolve3's let pairing on it did not end in 600 s, so
      the two literal-step functions go by the record: every field hlit0 reads is set_gzhead's projection) *)
  Lemma gz_hlit0 : forall X, hlit0 (set_gzhead X g) = set_gzhead (hlit0 X) g.
  Proof. intros X. destruct X; reflexivity. Qed.
  #[local] Hint Rewrite gz_hlit0 : gzsw.
  Lemma gz_hlit_st : forall X, hlit_st (set_gzhead X g) = set_gzhead (hlit_st X) g.
  Proof. intros X. destruct X; reflexivity. Qed.
  #[local] Hint Rewrite gz_hlit_st : gzsw.
  Lemma gz_h_fill : forall s flush, h_fill (set_gzhead s g) flush = gzP g (h_fill s flush).
  Proof. ltac2:(KReplay.run1z (kr_t_ZdGzkHuffP ()) [] "##E~p%1p'2g0000S10g001VS11g0024S12Q!s1%RS13f1O1!s5%45S14g004OS15g004oS16f0g005LS17O2S18Q16Q13f2O1Q!s8%9O3i201zpB012!sR$jS1:Q15!sP&1!sP+;O2Q14!s@$;Q1;O3eQ13g006DS1<f1p,1gO2S1=O1S1>g007eS1?!s>'O6!sb'6Q1>!sx$!sj$Q12!s<$9!s+$4g009MQ!uf$9mS1@g00:OS1AO1O2S1B!sK$Bf0!s-%!tp%g00;nS1CQ1<f3!tS'DO1S1E!u1+Fg00=MS1GQ10Q1@Q1AO1Q1Eg00=mS1HQ1A!sx$AQ16f2!sZ$g00>OS1Ig00?nS1JO1g00AOS1Kn010!s#$20000O2S1LO4Q!t%6BnS1M!s6$O4!s[1S1N!sW3DQ!sR+S1O!sU1g00CPS1P!sT'p,1g!ux/f3!u_&!s;/Q1Cf3O1O1S1Q!u|&R!tC3!sH$Q!u67!s@&!u5;S!sV1f3!u4/T!v@23O3i211b!yx$1!xY'5!x~$!x@8Q!x;%4!x;'UO1S1V!x;+W!t{3VQ!x123!v+&IQ1JO1Q!wz7X!uj5V!uf;!sO3U!ud/Y!sR3!wm6!uU4f4O!|f,Z!wC54O1Q!tq7!s@&!tuGf4!sN;O3O3f0!}/$0Q1<!x[&!w3'[!s<$!}a+3f0!ys+ZO3i221d!x7$2!sg$1Q1Q!s+$!sW%8!sK$!#3Q$Q!#3L%R!#3=+RQ1R!#3=$Q1[O1Q1?!tK0O6!|G%DjS1\!~&'!#3?+F!sd$!#37&Z!yY6!vK2Q1<f5!sl&1S1]!y=34!y=E^O4S1_!t$3]!xo/`!xoF!xg,5!xg+!xJ55O1Q!t@%a!sC:!tD,b!xB5!|n'!v8%!v;G6!v;,c!v;35!v;Ed!z_5c!z[=!{~:!u^36O1Q1dO4S1e!sC:!u{,f!{?D5!{?,g!{?'B!|720!t>$!to4e!vr+!{Q%!s]2Q1g!ws&h!sB$!t#5!tQ&6!tQ,i!t8$f0O3i231p!t'$3!|6$BQ1h!|6&BQ1hQ1h!|6$!ta2aO3S1jg00FQS1k!sB1!yU,O6!z`$\!{b'S1l!|S&BQ1_Q1j!t%$!vC%!v3?!w-'!tU4f!v8F!wk,m!v=<i!sM,f0!sx&!v,+m!v,,mQ1m!v,7bO3S1nQ!v$:!t%'!v,&!uz-`Q1nO3en0112101020101pB2!|L$Wf0O6i241E!s8$4!s['N!tM4SO3!vh'BQ1O!u]-Y!uE5O!uE,OQ1O!uE7TO3S1o!uE2!#<I-!u8,OQ1o!u8<!#3q$<f2!~<'!~$$f0O6!uH/g00H5S1pQ1=f0O2!t\4pf1f0O2!uZ$i255flush!uJ$5i261s!s1$6o").
Qed.
  Lemma gz_h_lit : forall s, h_lit (set_gzhead s g) = gzP g (h_lit s).
  Proof.
    intros s. unfold h_lit. rewrite gzsw_ds_sym_next, gzsw_ds_sym_end.
    destruct (ds_sym_next s + 3 =? ds_sym_end s); [| rewrite gz_hlit_st; reflexivity].
    rewrite gz_hlit_st, gzsw_flush_block. generalize (flush_block (hlit_st s) 0). intros [X [bs|]]; reflexivity.
  Qed.
  #[local] Hint Rewrite gz_h_fill gz_h_lit : gzsw.
  Lemma gz_h_body : forall s flush, h_body (set_gzhead s g) flush = gzP g (h_body s flush).
  Proof.
    intros s flush. unfold h_body. rewrite gz_h_fill.
    destruct (h_fill s flush) as [s1 [o|]]; rewrite gzsw_gzP_pair; cbn [fst snd]; [reflexivity|].
    rewrite gz_h_lit. reflexivity.
  Qed.
  #[local] Hint Rewrite gz_h_body : gzsw.

  (** *** the Prop readers *)
  Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
  Context (FBgz : forall s b l t, FBSAFE (set_gzhead s g) b l t <-> FBSAFE s b l t).

  (* the callee result (hlit_st s, h_fill s flush) is generalized BEFORE the readers are rewritten: autorewrite with
     gzsw on the goal with `hlit_st s` in it did not end in 10 min (unifying set_gzhead patterns by unfolding it) *)
  Lemma gz_hlit_ok : forall ws s, hlit_ok FBSAFE ws (set_gzhead s g) <-> hlit_ok FBSAFE ws s.
  Proof.
    intros ws s. unfold hlit_ok. rewrite gz_hlit_st, (ZdGzkSlowP.gz_flush_ok6 g FBSAFE FBgz).
    generalize (flush_ok6p FBSAFE (hlit_st s) 0). intros FO.
    rewrite gzsw_ds_strstart, gzsw_ds_lookahead, gzsw_ds_sym_next, gzsw_ds_lit_bufsize, gzsw_ds_sym_end, gzsw_ds_window,
      gzsw_ds_dyn_ltree_fc.
    reflexivity.
  Qed.
  Lemma gz_hstep_ok : forall ws hs s flush, hstep_ok FBSAFE ws hs (set_gzhead s g) flush <-> hstep_ok FBSAFE ws hs s flush.
  Proof.
    intros ws hs s flush. unfold hstep_ok. rewrite gz_h_fill, gzsw_ds_lookahead, gzsw_ds_wrap, (ZdGzkSlowP.gz_fw_wf g).
    generalize (h_fill s flush). intros [s1 o]. rewrite gz_fstH, gz_sndH. cbn [fst snd].
    rewrite gzsw_ds_lookahead, gz_hlit_ok. reflexivity.
  Qed.
  Lemma gz_hloop_ok : forall ws hs fuel s flush,
    hloop_ok FBSAFE ws hs fuel (set_gzhead s g) flush <-> hloop_ok FBSAFE ws hs fuel s flush.
  Proof.
    intros ws hs fuel. induction fuel as [|f IH]; intros s flush; [reflexivity|].
    rewrite !hloop_ok_S, gz_hstep_ok, gz_h_body. generalize (h_body s flush). intros [s1 o].
    rewrite gz_fstH, gz_sndH. cbn [fst snd]. destruct o; try rewrite IH; reflexivity.
  Qed.
  Lemma gz_htail_ok : forall s flush, htail_ok FBSAFE (set_gzhead s g) flush <-> htail_ok FBSAFE s flush.
  Proof.
    intros s flush. unfold htail_ok. cbv zeta. rewrite gzsw_set_insert, !(ZdGzkSlowP.gz_flush_ok6 g FBSAFE FBgz).
    generalize (set_insert s 0). intros X.
    rewrite gzsw_ds_strstart, gzsw_ds_block_start, gzsw_ds_sym_next. reflexivity.
  Qed.

  (** *** the arm *)
  Theorem huff_safe6p_gz : forall ds f, huff_safe6p FBSAFE (set_gzhead ds g) f <-> huff_safe6p FBSAFE ds f.
  Proof.
    intros ds f. unfold huff_safe6p.
    rewrite gzsw_ds_w_size, gzsw_ds_hash_size, gzsw_lz_fuel, gzsw_deflate_huff_loop, gz_hloop_ok.
    generalize (deflate_huff_loop (lz_fuel ds) ds f). intros [X o]. rewrite gz_fstH, gz_sndH. cbn [fst snd].
    destruct o as [o|]; [reflexivity|]. rewrite gz_htail_ok. reflexivity.
  Qed.
End Gz.
