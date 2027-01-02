(*              (Part D E15 M5, E7g,           ): deflate_core_g leaves the msg as it was or sets one of its two
   error messages (ZtMsgKeepD.msk_deflate_core for the header record's model). The header states keep the msg:
   ZtKeepD's gzhead walk of the GZIP / EXTRA / NAME / COMMENT / HCRC states with the projection renamed to msk
   (                             counted renames; its base lemmas are ZtMsgKeepD's msk_X), then the whole call by
   hand. Model level: the imports are ZtKeepD's (a machine-level import shadows `fst`). *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvKeep DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflatePost.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateParams DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require Import ZtMsgKeepD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZtMsgKeepG () := KReplay.lz_vm "##O`I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel8GzHeader9gz_h!s0$00!t#g<DeflateState=d!s3%_state00C56Stdlib6ZArith6BinInt1Z3eqbC!tLs9ds_gzheadK47Corelib7Numbers7BinNums1Z01I!sD+4Init9Datatypes4bool00!sF25Logic2eq!s@/!s~60C9!uGU2DU:ZtMsgKeepD3mskC!tl;3fst!u1<6option!u34!uS-prod00!w<g7!w<&C!x]'gzip!yl&K!tNA1!xdt:set!z-$us!t&t;set_gzindex!w^<4neg!{3h!}Z+8gzh_hcrc!s|g9!uG&Gz;crc_pending!y==list!y=i!#3z-h_extra!wht8put_byte!t$u!yn%rm!zpucset_adler!t&t7ds!u'l!yP'Lz:crc32_init!#6Y?2!sD=8positive01!sKG3!sKG2!#9V<add!}Iutext!s|uname!s|p;gzh_comment!v@<4lan!vAwime!tB<6shift!{[u8ds_level!#<&<orb!yC=le!#7fg6ZIface>Z_HUFFMAN_ONLY!#:3t!~A%ategy!uJ>t!#:2p6gzh_os!szp=!#8f'_len!vGuEXTRA_STATEK!#AoB2!#CDdGmsk_!#AI5C!#D~68eq_ind_!#Ag2!#ED+1!t`dG>mskg_!#:g&'!swk!#<b&!swfA!sw$!#@#,!szl!#CA,!szf@!vh-atus'!#<OnGzE!yM6_g".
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
  ltac2:(KReplay.run1z (kr_t_ZtMsgKeepG ()) [] "#$'Zp%1p%2p%3p'2g0000g001IS10g002jS11g003Gf0O1g004bS12O2g005@S13Q13g005`S14g006:S15g006XS16g007^S17Q!so$8;S18Q15O1!sY%8]Q10Q!s9&O2f0g009=f2!t3$:]S19!sF-g00;=S1:g00<YS1;Q13!s|%>6S1<Q!tp$>TS1=f3O1Q12O2O1S1>g00?jS1?Q18g00ADS1@!tP&0g00AdS1Af3!t+$C;S1BQ!s%Cg00DUS1Cf3g00EoS1Dg00GKS1E!sm&HdS1FO2O2S1Gg00J=S1Hg00J[S1IQ!s%'g00K@S1JO1!s$%S1KO1S1LO2S1MQ1H!sL,eS1N!s4$N!s%'!s[$S1OO1S1P!sg'O1S1QO2S1R!sd$PO1S1SO2S1Tg00LJS1UQ!s%,3Q15Q!vR'LgS1Vf4!vR+!sf$J!s5$n010!s#$20000S1W!sa/Q1=!s\3!tk,X!sd4O2!x7$!wC'5Q1A!se%HQ!uA%YQ12i201xi211ln1011!s_$21012100S1Z!sj3g00N=S1[!so%SQ12!s]7\!s]6OSS1]!tN+N!vO$O1S1^!sj:_O!{V%PlS1`g00QJS1a!sf+!xF+K!wS,bO2S1cO2Q!sV$R`S1dQ!sY'SO2Q!sG%e!sG$Q!sB-^!sB+f!sB4H!xt-IQ!yT,O1S1g!s^+hO2S1i!wq'1g00S@S1jQ1iO1S1k!u$'O!s^%lO2Q1X!sT%g00TZS1mg00U7S1ng00UTS1og00VnS1p!si$!u~$XKS1qQ1kQ1XO2O2Q!x+$!x_1!s401!v#'XhS1r!uD%!t{$s!s?'Z<S1t!s?-u!ut,t!vT3vO2!}^CCf2Q1DQ1Ef!z[$!}G$Q1LO2Q1QO2!ss$S1wQ!{}:Q1V!#3L,!{x>x!s\'>Q!{ZJ!s}$Y!y}:y!sX5[!sX%!{C;z!sX5]!sX%!{1;{!v%%`Q1a!sO%!vq$|!z'/3!w51}!sB4!zc,~!sB4!zG+20O2S21!zG+Q1jQ21O1S22Q!z50Q1mQ1nQ1oQ1p!sH$O2Q1qQ22!ytQQ1r!uG,23O2S24!uw/112101S25!xE$Q25!sj-10!x[%g00[WS26!s0$]4S27!#::$4!t>2!t6$6f2O1O3f0g00]Vf1O1g00_0S28!uK$6Q!#:C&!#6/+2!yk+S29Q1?!x&00Q1A!sH%!{&$24!uK$t!uK+!w1,t!wi1O!{uF1!{u&1O!{u:!{r?!u,,!{r<!sY&29!{oK!ss$!{o9!sU5[!sU%S!sUJ]!sU%!{i9!{f-2!vx4!s:&!vx/!s?0^!s?;!{]'O2S2:!{Z1:O1S2;!{Z?:!{Z+;!{ZU!u;,!{T7<!{T&<!{T1S2=!s?$S2>O1S2?!ta$4Q15f0!{?+i221zpB0122S2@Q!{=+2=O1Q2@!xZ$3!s%$4!{W'3Q10f0!{?84O1!zdC!zj'4!zj&!sY$!#7a72A!zm?!tC$!#7aA2B!s\%f1!zoK!s0$!zoM!s0$!#7]92C!sX5]!sX%!#7]92D!zu-5!x`&S2E!zF/!t@%!zF&S2F!sB4!#7]'2G!sB4!#7]+HO2S2I!{%1IO1S2J!{%?I!{%+J!{%U!uG,K!s:&t!s:+!tx,t!uX1O!#5L:T!y21!#F4%f0!xW;ZO2Q!#DT$_!s|%cO2Q!#By$fO2Q1hO2S2L!v/1LO1S2M!v/?L!v/+M!v/Ps!}~9N!}~&N!}~1O1Q16f3!#9~$!}Y,!}443O!}4A!vR5XO2S2O!v<JP!v<1PO1S2Q!v<?P!v<+Q!v<SQ!#DJ$!#D3<!#C]1x!t/$Q!#B;$zO2Q!#A9&|O2Q!#@k$~O2Q!#@=$R!u?1RO1S2S!u??R!u?+S!u?O23!xU9T!~l&!#71+!xJ$!#7+$!x7+!xL+O1S2U!x\04!xp7f0!xk@!s%+Cf5!#6y%!s^$!#Q}$2VQ1LO2S2WQ1QO2S2X!#7&%Y!#7&>6O!#7&EZ!y}&[!#5c0f!#GI<2!#O43Q1[!t;%!#6j:]!sX5]!sX%!#6j:^!#6j,!sO$bO2S2_O!#62,!t@%O!#62&`!sB4!#6j+a!sB4!#6j+!s'$c!z21cO1S2d!z2?c!z2+d!#6jT!uG,!#Q3&t!s:-!#Q',t!u[3!u,$!yN7!#<|12B!}$&!xB00!xB=hO2Q2CO2Q!#;+%2EO2Q2FO2Q2GO2Q!#:0$i!vD1iO1S2j!vD?i!vD+j!}PPK!}P7O1Q16f4!#6f%!uM'!#6n+!|`:!|2/2[Q1YO2Q!zO$2^O2S2kO2S2lQ2_O2S2mQ2`O2S2nQ2aO2S2oQ!y5%p!uo1pO1S2q!uo?p!uo+q!uoLS2rO2S2sQ2eO2S2tQ2fO2S2uO1S2v!#4@16!#4@+S2w!#DF,tO1S2xQ!s:0sO1S2y!s:1!u9$z!s:1oO1S2{!s:1nO1S2|!s:1mO1S2}!s:1lO1S2~!s:1YO1S30!s:1XO1S31!s:1WO1S32!s:1VO1S33!s:/f!x\$wg00_NS34!s;,O2Q33g00_hS35f5!#62$6Q32g00a9S36Q!#6=%O6Q31Q36Q!#6E%O6Q30!s6$!#6M$O6S37Q2~!s9$YQ2k!sI$2}!s6$!y9%O6Q2|!s6$!yA%O6Q2{!s6$!yI%O6Q2z!s6$!yQ%O6Q2y!s6$pQ2r!s6%x!s6$!xU%O6Q2v!s6$!x]%O6!{1&2uQ2gO2O!t~%!s3&6!x`$1f0!{^B!#?0,2O!#@C$!#>}'S38O2S39Q1cO2S3:Q1eO2S3;Q1fO2S3<!#?4$3=!{X03=O1S3>!{X>3=!{X'3>!{XM3?O2S3@O1S3A!sx$!{H,4!{H-3B!ue,!tY%CQ!s:0<O1S3D!s:1;O1S3E!s:1:O1S3F!s:19O1S3G!s:01TO1S3H!s:1RO1S3I!s:1MO1S3J!s:1GO1S3K!s:/f3O1Q3BQ!zs+3!zs%KQ35f3!zn+JQ36Q1G!zi+I!s6$M!zi+H!s6$R!zi+LQ3G!s9$TQ38!sI%FQ36Q!xJ&O6Q3E!s6$!xR%O6Q3D!s6$!xZ%O6Q3C!s6$!xb%O6Q3A!s6$=Q3?!zI-3@Q1s!zI'!s3'6i231o!#7K$301!#7K'pB2123!s`$?Q2T!#?f%g00bJ!s5+6!#A{&!#And!#A712Z!#SX$3MQ2\!#86-O2!}u$!}j$!}_$!#8#$3N!{M1NO1S3O!{M?N!{M+O!#:pOeO2!~?$Q!#=YO!u-$!#=1F3!#It03PO1S3!#It>3!#It'3Q!#=1~!#=1K3M!#=123RO2S3S!#=1$3T!#=1$3U!#=1$3V!x0&W!uo1WO1S3X!uo?W!uo+X!#4WMYO2S3Z!#=1$3[!#=1$3\O1S3]!#:W/3[O1S3^!s:1ZO1S3_!s:1!tw$`!s:1VO1S3a!s:1UO1S3b!s:1TO1S3c!s:1SO1S3d!s:,!#<g$37Q3dQ!#:n$3R!~C%c!}~$S!#:n&3b!s6$T!#:n&3a!s6$U!#:n&3`!s6$V!#:n&3_!s6$WQ3Y!s6%^!s6$Z!#:n&3]!s6$[!#:n03\!#:n,!s3'!#:nU1!#Rx$!w|$!#:v1!wa$f!#:v%g!#:v%h!#:v%i!#:v%j!yE1jO1S3k!yE?j!yE+!#pxLS3lO2S3mO1S3n!#9d0!t?$o!s:1iO1S3p!s:1hO1S3q!s:1gO1S3r!s:1fO1S3s!s:,!#:T$3LQ3s!#8j&!w]&r!w@$f!#8j'q!s6$g!#8j'p!s6$h!#8j'o!s6$i!#8j'n!s6$jQ3l!xE/m!#8j-!s3&6!#8e:i241bn0112401!#Y3$!s?$4Q2?g00c^Q!#dA%!t-&:Q2>Q26O2S3tO1g00e2!s8'O6!#8~,7!$$2,Q!$$@/Q3tQ!#mW'!#mI&1O1O3S3ueQ3ue!t]-0!t]+!t%9g00fEf1f0O2!sq'0O1O3ei251s!{2$5i263gzh!s3$6o").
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
  intros gzh s. unfold deflate_hcrc_state.
  destruct (negb (ds_status s =? HCRC_STATE)); [reflexivity|].
  unfold need_room. cbv zeta.
  repeat (first [ progress cbv beta iota
                | match goal with |- context [match (if ?c then _ else _) with pair _ _ => _ end] => destruct c end
                | match goal with |- context [match (match (if ?c then _ else _) with pair _ _ => _ end) with pair _ _ => _ end] =>
                    destruct c end ]).
  all: cbn [fst]; mskgR.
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
