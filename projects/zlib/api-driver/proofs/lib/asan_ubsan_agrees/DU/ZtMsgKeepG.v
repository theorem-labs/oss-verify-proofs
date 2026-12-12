(*              (Part D E15 M5, E7g,           ): deflate_core_g leaves the msg as it was or sets one of its two
   error messages (ZtMsgKeepD.msk_deflate_core for the header record's model). The header states keep the msg:
   ZtKeepD's gzhead walk of the GZIP / EXTRA / NAME / COMMENT / HCRC states with the projection renamed to msk
   (                             counted renames; its base lemmas are ZtMsgKeepD's msk_X), then the whole call by
   hand. Model level: the imports are ZtKeepD's (a machine-level import shadows `fst`). *)
(*                     (claim                       ; the     's            speed ask): SUPERSEDES      's DU/ZtMsgKeepG.v
   312fea2d (cold 4.2 s u here, one 3.1 s sentence: mskg_gzip_header_g's mskgR after `cbv zeta`, rewriting over the
   zeta-expanded header chain). That one proof now closes by conversion after the two case splits it needs. Every other
   line, every name and every statement unchanged. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvKeep DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflatePost.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateParams DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require Import ZtMsgKeepD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZtMsgKeepG () := KReplay.lz_vm "##JwI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel8GzHeader9gz_h!s0$00!t+l<DeflateState=d!s3%_state00C47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbC!tox9ds!tj$us!t-y:HCRC_STATEI!ur<bool00!sF25Logic2eq!s@/7Numbers7BinNums1Z00C9!u/Z2DU:ZtMsgKeepD3msk!we<3fst!u6<6option!u84!uX-prod00K!sFA1K!t0C2C!{jt8gzh_hcrcK!w'?1!zY=lt!zYzCds_pending_buf_size!tU=add!{$z!tU,!vA@2!sD=8positive!sKI3!u?l9!u?&Lz=flush!u?'!t/tGz9need_room!{+D1!woy8set_strm!t,zput_byt!zB=4lan!zCz8cs_adler!t,y7ds!vX$!z\G!~i=6shift!tqz:cset!uzr!|,,:crc32_init!u5z!z[%!#<W}BUSY!#<W$K!#<7:!}/z>set_last_flush!#5|?!#52l6ZIface4Z_OKC!uh78eq_ind_r!#>_iAmsk_!#6E0!t#hGDmskg_!vc1'!t&j>!t&$!#4i&!s|q!#6n&!s|k@!s|-atus'!#:EuB!#H_&hcrc!#Hd$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* the one row the rename cannot keep: msk reads the strm, so only an adler update keeps it (the header states'
   only set_strm) *)
Lemma mskg_set_strm' y v : msk (set_strm y (cset_adler (ds_strm y) v)) = msk y. Proof. reflexivity. Qed.
Lemma mskg_set_pending' y v : msk (set_pending y v) = msk y.                   Proof. reflexivity. Qed.
Lemma mskg_set_pending_buf' y v : msk (set_pending_buf y v) = msk y.           Proof. reflexivity. Qed.
Lemma mskg_set_gzindex' y v : msk (set_gzindex y v) = msk y.                   Proof. reflexivity. Qed.
Lemma mskg_set_last_flush' y v : msk (set_last_flush y v) = msk y.             Proof. reflexivity. Qed.
Lemma mskg_set_status' y v : msk (set_status y v) = msk y.                     Proof. reflexivity. Qed.
Lemma mskg_put_byte' y v : msk (put_byte y v) = msk y.                         Proof. reflexivity. Qed.
Lemma mskg_set_matches' y v : msk (set_matches y v) = msk y.                   Proof. reflexivity. Qed.
Lemma mskg_set_level' y v : msk (set_level y v) = msk y.                       Proof. reflexivity. Qed.
Lemma mskg_set_max_lazy_match' y v : msk (set_max_lazy_match y v) = msk y.     Proof. reflexivity. Qed.
Lemma mskg_set_good_match' y v : msk (set_good_match y v) = msk y.             Proof. reflexivity. Qed.
Lemma mskg_set_nice_match' y v : msk (set_nice_match y v) = msk y.             Proof. reflexivity. Qed.
Lemma mskg_set_max_chain_length' y v : msk (set_max_chain_length y v) = msk y. Proof. reflexivity. Qed.
Lemma mskg_set_strategy' y v : msk (set_strategy y v) = msk y.                 Proof. reflexivity. Qed.
Lemma mskg_set_wrap' y v : msk (set_wrap y v) = msk y.                         Proof. reflexivity. Qed.
Lemma mskg_set_strstart' y v : msk (set_strstart y v) = msk y.                 Proof. reflexivity. Qed.
Lemma mskg_set_block_start' y v : msk (set_block_start y v) = msk y.           Proof. reflexivity. Qed.
Lemma mskg_set_insert' y v : msk (set_insert y v) = msk y.                     Proof. reflexivity. Qed.
Lemma mskg_set_lookahead' y v : msk (set_lookahead y v) = msk y.               Proof. reflexivity. Qed.
Lemma mskg_set_prev_length' y v : msk (set_prev_length y v) = msk y.           Proof. reflexivity. Qed.
Lemma mskg_set_match_length' y v : msk (set_match_length y v) = msk y.         Proof. reflexivity. Qed.
Lemma mskg_set_match_available' y v : msk (set_match_available y v) = msk y.   Proof. reflexivity. Qed.
Lemma mskg_set_ins_h' y v : msk (set_ins_h y v) = msk y.                       Proof. reflexivity. Qed.
Lemma mskg_set_prev' y v : msk (set_prev y v) = msk y.                         Proof. reflexivity. Qed.
Lemma mskg_set_head' y v : msk (set_head y v) = msk y.                         Proof. reflexivity. Qed.
Lemma mskg_crc_pending' y b : msk (crc_pending y b) = msk y.                   Proof. reflexivity. Qed.
Lemma mskg_hcrc_update' g y b : msk (hcrc_update g y b) = msk y.               Proof. unfold hcrc_update. destruct (_ && _); reflexivity. Qed.
Lemma mskg_copy_extra' g y n : msk (copy_extra g y n) = msk y.                 Proof. reflexivity. Qed.
Lemma mskg_need_room' y : msk (fst (need_room y)) = msk y.                     Proof. reflexivity. Qed.

Create HintDb mskgdb.
#[export] Hint Rewrite mskg_set_strm' mskg_set_pending' mskg_set_pending_buf' mskg_set_gzindex' mskg_set_last_flush' mskg_set_status'
  mskg_put_byte' mskg_set_matches' mskg_set_level' mskg_set_max_lazy_match' mskg_set_good_match' mskg_set_nice_match'
  mskg_set_max_chain_length' mskg_set_strategy' mskg_set_wrap' mskg_set_strstart' mskg_set_block_start' mskg_set_insert'
  mskg_set_lookahead' mskg_set_prev_length' mskg_set_match_length' mskg_set_match_available' mskg_set_ins_h' mskg_set_prev'
  mskg_set_head' mskg_crc_pending' mskg_hcrc_update' mskg_copy_extra' mskg_need_room' msk_flush_pending msk_clear_hash
  msk_slide_hash msk_fill_window msk_err_return : mskgdb.

(** ZDefKeepG's [bkR] driver at [msk] *)
Ltac mskgR1 :=
  first
    [ progress (autorewrite with mskgdb)
    | lazymatch goal with
      | |- msk ?x = msk ?x => reflexivity
      | |- context [msk (fst (?a, ?b))] => cbn [fst]
      | |- context [msk (if ?c then _ else _)] => destruct c
      | |- context [msk (fst (if ?c then _ else _))] => destruct c
      | |- context [msk (match ?o with Some _ => _ | None => _ end)] => destruct o
      | |- context [msk (fst (match ?o with Some _ => _ | None => _ end))] => destruct o
      | |- msk ?y = msk _ => is_var y; first [assumption| symmetry; assumption]
      end ].
Ltac mskgR := repeat mskgR1.

(** the EXTRA copy loop *)
Lemma mskg_extra_loop : forall fuel gzh s beg lft,
  match extra_loop fuel gzh s beg lft with
  | inl (s', _, _) => msk s' = msk s
  | inr s' => msk s' = msk s
  end.
Proof.
  induction fuel as [|f IH]; intros gzh s beg lft; cbn [extra_loop]; [reflexivity|].
  destruct (ds_pending_buf_size s <? ds_pending s + lft); [| reflexivity].
  cbv zeta.
  lazymatch goal with |- context [negb (ds_pending ?x =? 0)] =>
    assert (H1 : msk x = msk s) by mskgR; set (s1 := x) in *; clearbody s1
  end.
  destruct (negb (ds_pending s1 =? 0)); [mskgR|].
  lazymatch goal with |- match extra_loop f ?g ?a ?b ?c with _ => _ end =>
    pose proof (IH g a b c) as H2; destruct (extra_loop f g a b c) as [[[s2 b2] l2]|s2] end;
    (rewrite H2; exact H1).
Qed.

(** the NAME / COMMENT loop *)
Lemma mskg_str_loop : forall fuel gzh str s beg,
  match str_loop fuel gzh str s beg with
  | inl (s', _) => msk s' = msk s
  | inr s' => msk s' = msk s
  end.
Proof.
  induction fuel as [|f IH]; intros gzh str s beg; cbn [str_loop]; [reflexivity|].
  lazymatch goal with |- context [if ds_pending s =? ds_pending_buf_size s then ?A else ?B] =>
    assert (H1 : msk (fst (fst (if ds_pending s =? ds_pending_buf_size s then A else B))) = msk s);
    [| generalize H1; generalize (if ds_pending s =? ds_pending_buf_size s then A else B); intros [[s1 beg1] stop] H1']
  end.
  { destruct (ds_pending s =? ds_pending_buf_size s); [| cbn [fst]; reflexivity].
    cbv zeta. destruct (negb (ds_pending (flush_pending (hcrc_update gzh s beg)) =? 0)); cbn [fst]; mskgR. }
  cbn [fst] in H1'. cbv beta iota zeta.
  destruct stop; [exact H1'|].
  lazymatch goal with |- context [put_byte ?a ?v] =>
    assert (H2 : msk (put_byte a v) = msk s) by (mskgR; exact H1'); set (s2 := put_byte a v) in *; clearbody s2 end.
  destruct (buf_get str (ds_gzindex s1) =? 0); [exact H2|].
  pose proof (IH gzh str s2 beg1) as H3. destruct (str_loop f gzh str s2 beg1) as [[s3 b3]|s3]; (rewrite H3; exact H2).
Qed.

(** the header states *)
Lemma mskg_gzip_header_g : forall gzh s, msk (fst (deflate_gzip_header_g gzh s)) = msk s.
Proof.
  intros gzh s. unfold deflate_gzip_header_g.
  destruct (ds_gzhead s =? 0); [apply msk_deflate_gzip_header|].
  (*     (        ): every step of the header's let chain keeps msk by conversion (the mskg_* rows above are all
     reflexivity); only the two conditionals need a case: no zeta expansion, no rewriting over the expanded chain *)
  destruct (negb (gzh_hcrc gzh =? 0)); destruct (gzh_extra gzh); reflexivity.
Qed.
Lemma mskg_extra_state : forall gzh s, msk (fst (deflate_extra_state gzh s)) = msk s.
Proof.
  intros gzh s. unfold deflate_extra_state.
  destruct (negb (ds_status s =? EXTRA_STATE)); [reflexivity|].
  destruct (gzh_extra gzh) as [ex|]; [| cbn [fst]; mskgR].
  cbv zeta.
  lazymatch goal with |- context [extra_loop ?fu ?g ?a ?b ?c] =>
    pose proof (mskg_extra_loop fu g a b c) as HL; destruct (extra_loop fu g a b c) as [[[s1 b1] l1]|s1] end;
    cbn [fst]; mskgR.
Qed.
Lemma mskg_name_state : forall gzh s, msk (fst (deflate_name_state gzh s)) = msk s.
Proof.
  intros gzh s. unfold deflate_name_state.
  destruct (negb (ds_status s =? NAME_STATE)); [reflexivity|].
  destruct (gzh_name gzh) as [str|]; [| cbn [fst]; mskgR].
  lazymatch goal with |- context [str_loop ?fu ?g ?st ?a ?b] =>
    pose proof (mskg_str_loop fu g st a b) as HL; destruct (str_loop fu g st a b) as [[s1 b1]|s1] end;
    cbv zeta; cbn [fst]; mskgR.
Qed.
Lemma mskg_comment_state : forall gzh s, msk (fst (deflate_comment_state gzh s)) = msk s.
Proof.
  intros gzh s. unfold deflate_comment_state.
  destruct (negb (ds_status s =? COMMENT_STATE)); [reflexivity|].
  destruct (gzh_comment gzh) as [str|]; [| cbn [fst]; mskgR].
  lazymatch goal with |- context [str_loop ?fu ?g ?st ?a ?b] =>
    pose proof (mskg_str_loop fu g st a b) as HL; destruct (str_loop fu g st a b) as [[s1 b1]|s1] end;
    cbv zeta; cbn [fst]; mskgR.
Qed.
Lemma mskg_hcrc_state : forall gzh s, msk (fst (deflate_hcrc_state gzh s)) = msk s.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZtMsgKeepG ()) [] "##f<p%1p%2p'2g0000g001NS10g0034S11g003RS12g003of0O1g005OO2!s/$70S13Q13g007PS14g007jS15g008HS16g009SS17Q!sv$:0S18Q15O1!sY%:RS19Q10Q!s<&O2S1:f0g00;2S1;!s@-f2g00;RS1<!sO%4S1=Q!sb0Q1:Q13!s+$1Q!t|$<4S1>f3!tv$=OS1?O2O1!s[:g00=mS1@g00>JS1Af!uU%@4S1Bg00@QS1C!s:&B2S1Dg00BPS1Eg00C5S1FO1O1S1GO2O2S1H!tW/Q1Cg00CZS1If2O1O1Q!tW%g00E;S1JQ!s>,!ug/!s=&Q!ug+n010!s#$20000Q1=!s738Q15Q1:f0Q!vX5FXS1KQ15f0O2O4S1L!sJ1g00G:S1Mg00HYS1NQ1Nf1g00J8S1Og00JVS1Pg00L5S1Qf1!uc%RQ!u}$MSS1SQ!s%6!v2$!s$/S1TO2O2Q!sy$N8S1UQ!sk$Q1E!s%'!sZ+S1VO2Q!sW%S1Wg00NXS1XQ1QQ1W!u#$P9S1Y!sv%!vA'i202r3i212rcn1011!v8$21012101S1Zi221xi232s3n200112200012112312!vs21!vs2L!xD2Q1Ig00QWS1[!vK$S8S1\O2O1S1]!xT+S1^Q1JQ!s8%!xN1]!u/,S1_!x<1i242r2!u:%4!u:,0S1`i252s2!u53512!y811O3O1Q16!yr$3!|b$TYS1a!uF$6!x2$2!uA'>!z$%!u#&b!u^$3Q14!sR%Q!}t$!u-,!|N8f0!}D<@Q1Af!t[$BQ1C!s0%!|7$!vn5f3!|/-S1c!zd4U3S1d!sO&g00VXS1e!yL%2Q!{G$g00W6O2S1fO4!|_53!|_?!|C03!wc/g!sQ3Z!yT9g!yTG^!te3d!xy$!u=,!u0$!x~2!xx7h!xr7!xd'3!xd%Q!#4:%!x<N!xM<!ws44!ws-!uK6!sG$!uO,S1i!uR$S1j!w_54!w_L4!sN=!w\:!vF@4!vF'c!vFl!v#65!v#/Q!zZ95!uy?!uQW5!~W+XKS1k!uM'!w~&S1l!s8$4Q15f0!sV+i261zpB0126S1mQ!s]'!wg%mQ!#3F'4!xA%nQ1lg00XiS1o!s:$6!t2$i!}T$ZBS1p!xv4O6!w&<j!w\0e!z'/Q1[Q1MQ1N!s%$!sy&OQ1PQ1Q!uJ+O1S1qQ!#9\'Q1UQ1qQ!#9@/rQ!#9;%rO1Q!#96&!#7\%sO!#4%+t!x}B!x[=!tx36!tx26!tx'u!tx2u!tx1v!tx'v!tx5w!ydBw!y`81!#8c+6!{]'!y,,!u-35!u-25!u-'x!tq$S1yO2S1z!u4'x!u4,S1{O2S1|!u7'|!u7+S1}!u:$S1~O1S20O1S21!zE2!ti$!z@&22!tp-!sY$3Q!s:0}O1S24!s:1|O1S25!s:1zO1S26!s:1!uI&S27!s>/!un$22!{P,5!w+$27Q1o!s2$6Q26g00[^S28!vF+y!{>$25Q28Q1zQ1{!s6%4g00]4S29Q1|!uy%6Q23g00^JS2:Q!v+&O6Q21Q1o!uY$O6S2;!tn$dQ20!#6=,2<O1Q1p!s;0!|Z>!y#02<!y=$!~x0eQ2;!sdJ0!ye,!si1i271bn0112701!yx%pB2127!|F@Q1t!|G6s!{:Bs!{:C!#3;$!t\9!#3O8f3!{H+!#?`$S2=!}K12=!}K02>!{:&2>!}K42?O!#3E'2@!#3Egf5!tn,!zj&A!tn2A!tn1B!tn'B!tn5C!w#A2C!w#C5!#3;@f4!t|,!#9Y$2D!~n%2EO2S2F!u&'D!#31,2GO2S2H!u,'H!u,+S2I!#31$2JO1S2KO1S2LQ!#:1,Q!s?%M!s:1IO1S2N!s:1HO1S2O!s:1FO1S2PQ!#;%6nQ2PQ28f4Q2E!}S%OQ28Q2FQ2G!s6%NQ29Q2H!~0+MQ2:Q!t~&O6Q2LQ1o!tm$O6S2Q!~''K!~'/RO!~'%K!~'VR!~'0!#;r%2Q!sdJK!~'5!|H?!}~?2@!{$52?!y}B?!y}C3!}~Kf!{B,S!}2-T!}2_f4!sz+U!u?BU!#C5:!#E23!|>0f3!{>&VO1S2WO1S2X!sF$!#;I+4!#;I-Y!zt-!sY$ZQ!s:-f3O1!s6$a!s6,O2Q2ZQ2:!t8&O6Q2X!zP$V!zP%[!zP'W!zP/\!zP&W!zPV\!zP0!x/%Q2[!sdJW!zP5!xr00!zPNT!zP6S!x7BS!x7C2!|-U!#Rj9b!#S+@1O!#S+&!s0$!#\=$2]!sJ'!#N:,1!#S/-2!#Pb6!sJ$!#K<C!sJ$!#RH'2_!#N:?!sQ0`!#KjH!sN010!#K{B1!#Ip%!vuj!vZ+2!#Y}$!vW'!u_4!uE]`!uEE!yP-0!yPBg00_bf1f0O2!sj'0!#BI%81s!~r$8i293gzh!s3$9o").
Qed.

(** deflate() with the header record: ZDefKeepG.deflate_core_g_gk's walk, the gzhead only *)

(** deflate() with the header record leaves the msg as it was or sets one of its two error messages (the header
    states keep it: the walk above) *)
Theorem msk_deflate_core_g : forall gzh s flush,
  msk (fst (deflate_core_g gzh s flush)) = msk s \/ msk (fst (deflate_core_g gzh s flush)) = MSG_ERR Z_STREAM_ERROR
  \/ msk (fst (deflate_core_g gzh s flush)) = MSG_ERR Z_BUF_ERROR.
Proof.
  intros gzh s flush. unfold deflate_core_g.
  destruct (deflateStateCheck s || _ || _); [left; reflexivity|].
  destruct (Z.eqb (ds_status s) FINISH_STATE && _); [right; left; apply msk_err_return|].
  destruct (Z.eqb (cs_avail_out (ds_strm s)) 0); [right; right; apply msk_err_return|].
  cbv zeta.
  match goal with |- context [let '(s0, r) := ?P in _] => set (PR := P) end.
  assert (HP : msk (fst PR) = msk s \/ msk (fst PR) = MSG_ERR Z_BUF_ERROR).
  { subst PR. destruct (negb (Z.eqb (ds_pending (set_last_flush s flush)) 0)).
    - left. destruct (Z.eqb (cs_avail_out (ds_strm (flush_pending (set_last_flush s flush)))) 0); cbn [fst]; mskgR.
    - destruct (_ && _ && _).
      + right. destruct (err_return (set_last_flush s flush) Z_BUF_ERROR) as [e1 rc] eqn:ER. cbn [fst].
        rewrite <- (msk_err_return (set_last_flush s flush) Z_BUF_ERROR), ER. reflexivity.
      + left. cbn [fst]. mskgR. }
  clearbody PR. destruct PR as [s1 [rc1|]]; cbn [fst] in HP |- *.
  { destruct HP as [H|H]; [left | right; right]; exact H. }
  destruct (Z.eqb (ds_status s1) FINISH_STATE && _); [right; right; apply msk_err_return|].
  set (s2 := if Z.eqb (ds_status s1) INIT_STATE && Z.eqb (ds_wrap s1) 0 then set_status s1 BUSY_STATE else s1).
  assert (G2 : msk s2 = msk s1) by (subst s2; destruct (_ && _); reflexivity). clearbody s2.
  set (ZR := if Z.eqb (ds_status s2) INIT_STATE then deflate_zlib_header s2 else (s2, None)).
  assert (G3 : msk (fst ZR) = msk s1)
    by (subst ZR; destruct (Z.eqb (ds_status s2) INIT_STATE); [rewrite msk_deflate_zlib_header; exact G2| exact G2]).
  clearbody ZR.
  assert (FIN : forall x, msk x = msk s1 ->
            msk x = msk s \/ msk x = MSG_ERR Z_STREAM_ERROR \/ msk x = MSG_ERR Z_BUF_ERROR)
    by (intros x Hx; rewrite Hx; destruct HP as [H|H]; [left | right; right]; exact H).
  destruct ZR as [s3 [rc3|]]; cbn [fst] in G3 |- *; [exact (FIN s3 G3)|].
  set (GR := if Z.eqb (ds_status s3) GZIP_STATE then deflate_gzip_header_g gzh s3 else (s3, None)).
  assert (G4 : msk (fst GR) = msk s1)
    by (subst GR; destruct (Z.eqb (ds_status s3) GZIP_STATE); [rewrite mskg_gzip_header_g; exact G3| exact G3]).
  clearbody GR. destruct GR as [s4 [rc4|]]; cbn [fst] in G4 |- *; [exact (FIN s4 G4)|].
  pose proof (mskg_extra_state gzh s4) as G5. rewrite G4 in G5.
  destruct (deflate_extra_state gzh s4) as [s5 [rc5|]]; cbn [fst] in G5 |- *; [exact (FIN s5 G5)|].
  pose proof (mskg_name_state gzh s5) as G6. rewrite G5 in G6.
  destruct (deflate_name_state gzh s5) as [s6 [rc6|]]; cbn [fst] in G6 |- *; [exact (FIN s6 G6)|].
  pose proof (mskg_comment_state gzh s6) as G7. rewrite G6 in G7.
  destruct (deflate_comment_state gzh s6) as [s7 [rc7|]]; cbn [fst] in G7 |- *; [exact (FIN s7 G7)|].
  pose proof (mskg_hcrc_state gzh s7) as G8. rewrite G7 in G8.
  destruct (deflate_hcrc_state gzh s7) as [s8 [rc8|]]; cbn [fst] in G8 |- *; [exact (FIN s8 G8)|].
  pose proof (msk_deflate_blocks s8 flush) as G9. rewrite G8 in G9.
  destruct (deflate_blocks s8 flush) as [s9 [rc9|]]; cbn [fst] in G9 |- *; [exact (FIN s9 G9)|].
  destruct (negb (Z.eqb flush Z_FINISH)); [exact (FIN s9 G9)|].
  destruct (Z.leb (ds_wrap s9) 0); [exact (FIN s9 G9)|].
  apply FIN. rewrite msk_deflate_trailer. exact G9.
Qed.

(** ZtMsgKeepD.msg_deflate_core for deflate_core_g *)
Corollary msg_deflate_core_g : forall (zm : Z -> option Z) gzh s flush,
  (exists a, zm (cs_msg (ds_strm s)) = Some a) ->
  (exists a, zm (MSG_ERR Z_STREAM_ERROR) = Some a) -> (exists a, zm (MSG_ERR Z_BUF_ERROR) = Some a) ->
  exists a, zm (cs_msg (ds_strm (fst (deflate_core_g gzh s flush)))) = Some a.
Proof.
  intros zm gzh s flush H0 H1 H2.
  pose proof (msk_deflate_core_g gzh s flush) as [E|[E|E]]; unfold msk in E; rewrite E; assumption.
Qed.
