(** * ZREmitGz — the gzip-side plumbing for the level-9 emitter face.

    OWNER: q5-emitter (zlib z-repro campaign, 2026-08-20).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    The walk/body core is already wrap-generic; what gzip adds is the
    10-byte header ([deflate_body]'s GZIP arm) and the 8-byte
    little-endian CRC32+ISIZE trailer ([deflate_trailer]'s wrap-2 arm) —
    the mirrors of G5Chain's A2/A4.  Includes the general
    [flush_pending_all] drain (any queue that fits [avail_out]). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  CresChain CbFold.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import
  SwWin SwFill SwTally SwChain SwLm SwInv SwEv SwDrain ZREmitShell.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_ZREmitGz () := KReplay.lz_vm "##u3I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel7Deflate3DSt00I47Corelib4Init5Logic2eq!s@/7Numbers7BinNums1Z00C!tcy8d_status!t-z:GZIP_STATE!up29Datatypes4list!uXt8ZBitsOut6bw_out!t,r5Trees5ts_bw!vZz4d_tsK!vTA1!vT{8bw_validK!zU?1C56Stdlib6ZArith6BinInt1Z2le!s`@2!sD=8positive!sKI1!sKG3!wjz;zs_avail!yxu!t1'6d_strmC!#3?68eq_ind_r!#4by5DfOu!#4d4!zD-bool00C!sF<andb!y;<3eqb!vTz<FINISH!#4%$!tm=neg!tPs5Chunk4zlen!uRz5zs_inK!xa~!#3_t4Base;Z_BUF_ERROR!#9gzINIT!xd&!}F|wrap!#3WzsetD!#=&~te:BUSY!vA~te=flush_pending!#6y{lib_header!zkw4Z_OK!u2z>!xT$last!vH$!#;p?!#:Y{d!s-%_run!v^w8Z_!#7&$!u6{gzip!xn'!#8/:3app!#AyA2!usw2u8!#9Mw8dg_level!#9Qzd_cfg!vm=or!#=d=le!#=dz>Z_HUFFMAN_ONLY!vyx;dg_strategy!uZ>t!uZ{7OS_CODEK!#Co62eq!#=%s!#L1$6set_bw!#?4q!#Jf'2BW!#Kk|6bw_buf!wWz8put_byte!x_{setD_t!#=}z9!#?0%rm!t/z:setZ_adl!#<ns8Checksum7crc32_zK!#KF@1C8!tNb8ZREmitGzA!#@I/_allI4!~j&9micromega:ZM!s1';!#3#$!tB$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#O8<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA1!sF<6option02!v{<8B!uI&C!yL@CZ!sT$!{M$er_sound!sXA=!sX0C!y`<4find!#:];6of_nat!#=v;6length!#c'73and!#bf{6zs_out!#<f<subI!#B/wDeflGeom00!#fvzLSt!vV|4d_l!#97z7zs_don!#;Ez:zs_totali!#Xvz8zs!#:=w!#P,$zarr!#Bpw9ts_sym!#@gt!t,%:!t,%nextI!t-w4Tree!{Wt!t&%8ts_trees!t+x4TK_L!t$|D!#@SA2!{lz<!#U>&body".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Local Ltac dsimp :=
  cbn [d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm
       setD_cfg setD_status setD_lastflush setD_wrap setD_ts setD_ls
       setD_strm
       zs_in zs_done zs_out zs_availout zs_totalin zs_totalout zs_adler
       zs_datatype
       setZ_in setZ_done setZ_out setZ_availout setZ_totalin setZ_totalout
       setZ_adler setZ_datatype
       fst snd].

Local Ltac tsimp :=
  cbn [ts_bw ts_symbuf ts_symnext ts_trees ts_maxcode set_bw
       bw_out bw_buf bw_valid].

(* ==========================================================================
   1.  The general drain: an aligned queue that fits avail_out empties.
   ========================================================================== *)

Lemma flush_pending_all : forall s,
  bw_valid (ts_bw (d_ts s)) = 0 ->
  zlen (bw_out (ts_bw (d_ts s))) <= zs_availout (d_strm s) ->
  zs_out (d_strm (flush_pending s))
    = zs_out (d_strm s) ++ bw_out (ts_bw (d_ts s))
  /\ zs_availout (d_strm (flush_pending s))
     = zs_availout (d_strm s) - zlen (bw_out (ts_bw (d_ts s)))
  /\ bw_out (ts_bw (d_ts (flush_pending s))) = []
  /\ bw_valid (ts_bw (d_ts (flush_pending s))) = 0
  /\ d_status (flush_pending s) = d_status s
  /\ d_wrap (flush_pending s) = d_wrap s
  /\ d_cfg (flush_pending s) = d_cfg s
  /\ d_ls (flush_pending s) = d_ls s
  /\ zs_in (d_strm (flush_pending s)) = zs_in (d_strm s)
  /\ zs_done (d_strm (flush_pending s)) = zs_done (d_strm s)
  /\ zs_totalin (d_strm (flush_pending s)) = zs_totalin (d_strm s)
  /\ zs_adler (d_strm (flush_pending s)) = zs_adler (d_strm s)
  /\ ts_symbuf (d_ts (flush_pending s)) = ts_symbuf (d_ts s)
  /\ ts_symnext (d_ts (flush_pending s)) = ts_symnext (d_ts s)
  /\ ts_trees (d_ts (flush_pending s)) TK_L = ts_trees (d_ts s) TK_L
  /\ ts_trees (d_ts (flush_pending s)) TK_D = ts_trees (d_ts s) TK_D.
Proof.
  intros s Hbv Hfit.
  assert (Hfbw : ts_bw (tr_flush_bits (d_ts s)) = ts_bw (d_ts s))
    by (unfold tr_flush_bits; tsimp; apply bw_flush_valid0; exact Hbv).
  unfold flush_pending. cbv zeta.
  rewrite Hfbw.
  rewrite (proj2 (Z.ltb_ge (zs_availout (d_strm s))
                           (zlen (bw_out (ts_bw (d_ts s))))) Hfit).
  destruct (Z.eqb (zlen (bw_out (ts_bw (d_ts s)))) 0) eqn:E0.
  - apply Z.eqb_eq in E0.
    apply zlen_nil in E0.
    dsimp.
    rewrite ?E0, ?Hfbw.
    repeat split;
      first [ reflexivity
            | rewrite app_nil_r; reflexivity
            | change (zlen (@nil Z)) with 0; lia
            | exact Hbv
            | rewrite E0; reflexivity
            | (unfold tr_flush_bits; tsimp; rewrite ?E0; reflexivity) ].
  - assert (Efull : firstn (Z.to_nat (zlen (bw_out (ts_bw (d_ts s)))))
                      (bw_out (ts_bw (d_ts s)))
                    = bw_out (ts_bw (d_ts s))).
    { unfold zlen. rewrite Nat2Z.id. apply firstn_all. }
    assert (Eskip : skipn (Z.to_nat (zlen (bw_out (ts_bw (d_ts s)))))
                      (bw_out (ts_bw (d_ts s))) = []).
    { unfold zlen. rewrite Nat2Z.id. apply skipn_all. }
    dsimp. tsimp.
    rewrite ?Efull, ?Eskip, ?Hfbw.
    repeat split;
      first [ reflexivity
            | lia
            | exact Hbv
            | (unfold tr_flush_bits; tsimp; reflexivity) ].
Qed.

(* ==========================================================================
   2.  The ten header bytes, pinned at level 9 / strategy 0.
   ========================================================================== *)

Lemma gzip_header_pinned : forall s,
  dg_level (d_cfg s) = 9 ->
  gzip_header s
  = setD_status BUSY_STATE
      (setD_ts
         (put_byte OS_CODE (put_byte 2 (put_byte 0 (put_byte 0
            (put_byte 0 (put_byte 0 (put_byte 0 (put_byte 8
              (put_byte 139 (put_byte 31
                (d_ts (setD_strm (setZ_adler (crc32_z 0 true 0 [])
                                    (d_strm s)) s))))))))))))
         (setD_strm (setZ_adler (crc32_z 0 true 0 []) (d_strm s)) s)).
Proof.
  intros s Hlvl.
  unfold gzip_header. cbv zeta.
  rewrite Hlvl.
  reflexivity.
Qed.

(** GZIP-state entry: the ten bytes are written and drained. *)
Lemma deflate_body_gzheader : forall s,
  d_status s = GZIP_STATE ->
  bw_out (ts_bw (d_ts s)) = [] ->
  bw_valid (ts_bw (d_ts s)) = 0 ->
  10 <= zs_availout (d_strm s) ->
  deflate_body Z_FINISH s
  = deflate_run Z_FINISH (flush_pending (gzip_header s)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZREmitGz ()) [] "#$Ulp%1p%2p%3p%4p'2g0000S10g001MS11g001gS12g002ES13f0O1g003eS14O3Q!sG$5GS15Q12!s@$5gS16g007FS17g008aS18f1O!s$$g00:=S19!sS$!se$Q!t%$:]S1:Q17Q18f2!sQ+<>S1;O3g00<\S1<g00=8S1=g00=VS1>g00>;S1?Q!s1%`S1@!sa%O1S1Ag00?ES1Bg00@hS1Cf3!sA$2g00BFS1DQ12Q14!s+$1g00BdS1Eg00DCS1FQ!s1%cS1Gg00EAS1Hf0g00E^S1I!si$GBS1JQ1Hg00G`S1Kg00I:S1LQ1Cf5!tR%Q1;O2!t@&JWS1Mg00L6S1Nf5O2Q!t3$Q1HQ13!s2$0Q1GQ!t5&MVS1OO2S1P!t0%O8S1Qf5!sy'2g00PVS1Rg00R9S1Sf5O2f5n010!s#$2!x1%TO1S1UQ1O!t<,J!t?$KQ16!w2%g00S[S1Vg00U@S1WQ1T!v\%X!vg'!u;&Q!u4$VcS1Yg00X<S1Zg00YbS1[Q1@O1Q1X!tg&Z@S1\g00[cS1]!s=$!tf1!uo-UQ14!tj=Q!te$]@S1^!te+_!te5Q1YQ1ZQ!tV+_O2O2Q1\Q1]!s3$!tL3!s?%T!s?0100!s401!s[01!s['VQ1^!xK%S1`O2S1aO3i201zpB0120Q!yj1!uK$!uQ%P!uZ>Q1W!sz'b!uTEb!uT/b!vz<f0!vyB`!t9E`!t9%a!v_7f5!tI3!sL3aO3!v4-!~{%Q!~V&!s6,!s1+g00^cS1c!vY$!s+W!|F$_@S1d!#3W$_`S1eQ1=Q1?!s%-!~~+O1S1f!t`,O3S1gO3Q!sd$Q!s_0>!s+'!s%%!sh$S1hO1S1i!st/j!st1k!st3iO1S1l!sK1m!sK0;!sC1nO3Q!s'8!sW+F!s/$Hg00a7S1og00bUS1p!ye'q!u<'h!s6%rO2!s8$!u<,s!sj%g00d2S1tg00dOS1ug00dlS1vg00fRS1wQ!sz'!~?$h3S1xQ1qQ1s!y8%=!t0$S1yQ1;!y'?S1zO1S1{!u[/|!uG-g00hPS1}!u}1~!sH,f!s/'j!s/'l!s/';!s/O{!s/'}!t7-20O3!s$5i211l!{/$1g00ioS2!z|-!tdq!x?,Q1oQ1pf4!wk$22Q!x$%!ws&Q1tQ1uQ1vQ!w_%!sL$O2Q1xQ22!wZ+!wRD23O1S24Q!um7S25O2!#33'!tV'6O1S27f2O6!}n-!sL%g00jIS28g00keS29!}O'!sh$28Q!s8~!s8a27Q1gO3g00mBS2:Q26O1Q1!s-%O3!us'2S2;O1S2<O1Q!~7$2:Q!s3%!s-%O3Q2;O2S2=O1S2>O1Q!~8$2:Q!s3%!s-%O3Q2=O2S2?O1S2@O1!~,%2:Q!s3%!s-%O3Q2?O2S2AO1S2B!sL/B!sL&B!sL%AO2S2CO1S2D!sL/D!sL&D!sL%CO2S2EO1S2F!sL/F!sL&F!sL%EO2S2GO1S2H!sL/H!sL&H!sL%GO2S2IO1S2JO!{e'24!|R,!s\&J!s\&J!s\%IO2S2KO1S2LO1Q!~-$2:Q!s3%!s-%O3Q2KO2O1O1Q25O3e!yw7naS2MQ1}Q2MQ23Q2MQ1;!s+@l!s+$j!s+$f!x9+!s$6!tE=Q18Q1RQ1Sg010AS2NQ!tQag011`S2Og013AS2Pg014cQ1;g016CS2Q!~l$!vl&4S2RQ1C!u+%f4O2S2S!u79Q2S!u>'!u@&S2TeQ2T!uG:^!#3:%!sT,UeQ2Uf!#@C$2Q!#HW$!}m~!}md!s8;18!#;B%2VO1!~8$!z%$V!z%&V!~3'5!~3%WO1S2XO!~3-X!sP&X!zS%WO2S2YO1S2ZO!~3-Z!sL&Z!sL%YO2S2[O1S2\!|K/\!sL&\!sL%[O2S2]O1S2^!sL/^!sL&^!sL%]O2S2_O1S2`!sL/`!sL&`!sL%_O2S2aO1S2b!sL/b!sL&b!sL%aO2S2cO1S2d!sL/d!sL&d!sL%cO2S2eO1S2fO1Q1|!sL&f!sL&f!sL%eO2S2gO1S2hO!}{-h!sL&h!sL%g!|\&1;!|\'!yd+!|F'1z!|FV!ww%!s$6!t;9!}l'Q!}g/!tGXQ2OQ2PQ!}@%!tS$f5O2S2i!}@;i!te'!tg&S2jeQ2j!tn5!#Jg%!sO-keQ2kQ2!sN%BQ1Cf6!{2%lO!}P+BQ1C!uR7!#>w0!s^&m!#>w@!sL$!#>w%m!#>wK!vcc6!vc$6O2S2n!vc;n!vc'Q2lO3S2oeQ2oe!uz1^!u6&!sJ'peQ2pg016cQ1^f7O1f1!#K@/!#C2~1pf7!w9%q!w9A7!w9-q!w9LO1!#C+9r!uU,<Q1Kf0O1!v=,8!t`%sO1S2tO2!#FB$!#QY&!yu$!u&&u!s8$<Q1K!vD~!vD%!tb&v!vDA8!vD-v!vDcO1f0!ut&0!t:$9g018?S2wO1Q15Q2wO1g018kQ12f1O2g019I!vs$g019gg01:KS2x!s8';6S2yg01;US2zQ2zg01<5S2{g01<UQ!sN&Q2yQ!sD$Q!s?$=9Q12g01=!v4%A!t3$>Gg01>n!s8$@O2O4g01?QO7S2|g01@1Q2zO1Q2|O8g01@S!t%,{!se$A5f0f2Q21Q1FQ2Q!#3$%Fg01Agf0f!|U$QO3dg01BS!w\%f1O3O4i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!v_$5!y@'Af0O!s0'1O2pB1000pB1125f0!yt&!x4$f4O2i267__arith!sz$6Q1<g01C2g01CRQ12Q2rO!uQ$uO2e!zH&2r!s7,!{8'!zn&}O1S2~f0O6!#@b/!sD%30!s,%1f2O6O3g01D2S32!#Vh/1DMS33!s{$V!s`-4O1S35O1!#?8%33Q2}O1Q3!#FW$3!#7&,35!sm$EkS36Q2~Q1KQ3!zq$!sN,!#BS2!t+%7O1S38O!#R>,!s~-:Q!sA%;!s<03!sa$Q13!tx+!sE0Q!sE&Q!sE4g01FHS39Q1p!sJ&p!sJ7GhS3:g01IES3;!sO%3;!t:6!uG'L!ut$Q1L!v<$!sF3g01JaS3<!sK%3<!sK22g01L@S3=!sF&=!sF6MbS3>!sF&>!sF0g01OBS3?g01P[S3@Q37O1Q3@Q!xc$!sk0R:S3A!sF&A!sF0g01SZS3Bg01U6S3CQ37g01VTS3DO2Q3CQ30Q3D!x9$11Q3BQ!sI'WnS3E!sI,EO2O3!#:]6!s$,!vY2!z1/!#5_$3FO1S3G!z10sO!#Hy0!sP&H!s,%I!zJ5GO1Q36Q2t!zE$I!zEB!t@$JO1S3K!zE=K!zE8F!zE+8!zE7F!zE+!sE1!z@&F!z@+!sE2:Q3;!sE%!z6%8!z6<G!z6&s!sF63<!v$&<!sF22Q3=!sA&=!sA5>!sA&>!sA13?!ym$J!yu&H!s\2A!sA&A!sA1!yC&JQ!ya+H!ya5JQ!y\+H!y\F!tA$E!#ge?^f9!y3%LO!#E#,!vS$!#fR23LO!#ge+3LO2S3M!#Ce13MO3f0Q!zv::!t1,!zp'!#7B$!s?&!zy0!sS+!zs4!sv+;!u0%NO1S3O!{/%!#8='!sB&PO1!ui1!s@+Q!t+&!{V?!t$$RO1S3S!{V=S!{V8N!{V+!t>$!{V3N!{V+!sE1!{V&N!{V+!sE2!{V%N!{V+!t'2!{V-O!s-&P!{V:O!s-&P!{V5!sA$=!sA5>!sA&>!sA1!{V&R!{V&Q!{V5R!{V&Q!{V5R!{V,Q!{V5R!{V,Q!{VG!y=8<!x_%TO1S3U!y=2!sB&V!y=5!s@&W!y=F!t$$XO1S3Y!y==Y!y=8T!y=+<!y=7T!y=+<!y=7T!y=+<!y=7T!y=+<!y=<U!s-&V!y=:U!s-&V!y=5U!y=&V!y=5U!y=&V!y=5X!y=&W!y=5X!y=&W!y=5X!y=,W!y=5X!y=,W!y=D!t?$!#5kB=!xl%Z!xl&!#5k=ZO!#5k,ZO2S3[!#5k2[!#5k'!zW1>!t++!zQ/!s<&!zN3!sS+!zKA!t$%?!u5%\O1S3]O1S3^!zW=^!zW8\!zW+?O!zW6\!zW+!sE1!zW&\!zW+!sE2!zW%\!zW+!t'2!zW,1C!sM$S3_!s6+!uN,`!zk:_!s-&`!zk5_!zk&`!zk5_!zk&`!zk5]!zk%!wH%!tK&a!zw5]!zw&a!zw5]!zw,a!zw5]!zw,a!zwE!xa@!#w;$3bO1S3cO1S3d!xa=d!xa8b!xa+@!xa7b!xa+@!xa7b!xa+@!xa7b!xa+@!xa?!u5$e!xa/!uN&f!xa:e!s-&f!xa5e!xa&f!xa5e!xa&f!xa5c!xa/!tK&g!xa5c!xa&g!xa5c!xa,g!xa5c!xa,g!xaB!t=$!#4XBA!tq%hO!#3R&!#4X;hO!#4X,hO2S3i!#4X2i!#CE2!t;2B!t4'!yr<!sT/C!ti%jO1S3k!tj'!z32j!z3+C!z37j!z3+C!z37j!z3+C!z37j!z3+C!z3?!to$l!z3/!u0&m!z3:l!s-&m!z35l!z3&m!z35l!z3&m!z35k!z3/!tK&n!z35k!z3&n!z35k!z3,n!z35k!z3,n!z3D!$0@@!zN3!#an$!$1}:!xv$E!uG%o!z>/oO2S3p!z>3p!$1n%1Q2!t9%!$5Q,D!sl%qO2S3r!|'1g01YHS3s!{[6q!tC$3r!t83rO3e!#CI,q!{;%f1O6i273_H!#]J$7i283Hdr!s3$8f1f0O2n201!sr&12!s/&i291H!sK$9i2:3_H0!s3$:!sX=!sS';2_!s_%;!t+?<1apB212<i2=5Havo!#^K$=i2>4Hval!s4$>i2?5Hpend!s5$?!wu02Q!#3NA!$'-$3tO!#3NCt!x6/tO2S3u!$+M13v!$7O%4O2S3w!wB3u!#q%&!tk'3s!tk@W!tk'x!tkEx!tk/x!$8v2S3y!t8'HQ14!$:E$3vQ!tr3!u$93f4O1f3!$-A%E!sp-!s@$Q1OO2S3zQ!t30!sA&!t7P!t+3!s2$0Q1G!vH$HQ1Q!s{%;O2S3{O2!#r3$!w4%|f4!uj3}O1S3~!$Bi?!w-%Q3}!w/$40!w/D40!w/-40!$BF<3~!$BFBQ1^!tG+1!tGE1!tG/1!$BA93}!$BA@!w0E!y7&OO2Q!w%$!vw642O1S43!vwG42!uV%4!uVE4!uV/4!vw=43!vwG!tG'5!tGE5!tG/5!vw:42!vwAS46!vz7!zx%!tr+L!$,r&!t_,S47O2!td$N!{/$48Q46!tQ01!}>BG!|~/IO2Q!sx$48!|X:z!xF=9O1S4:!xFH!#^|$4;!v}E;!v}/;!xF>:!xFH!tG&<!tGE<!tG/<!xF;9!$KZO!xQ-g01Yh!#8;%!s>%i2@4HavopB012@i2A3Hbv!s3$Ai2B3Hbw!s3$Bi2C3Hst!s3$Ci2D1s!s1$Do").
Qed.

(* ==========================================================================
   3.  The gzip trailer: CRC32 then ISIZE, both little-endian, drained.
   ========================================================================== *)

Lemma deflate_trailer_gzip : forall s,
  d_wrap s = 2 ->
  bw_out (ts_bw (d_ts s)) = [] ->
  bw_valid (ts_bw (d_ts s)) = 0 ->
  8 <= zs_availout (d_strm s) ->
  let ad := zs_adler (d_strm s) in
  let ti := zs_totalin (d_strm s) in
  let tb := [u8 ad; u8 (Z.shiftr ad 8); u8 (Z.shiftr ad 16);
             u8 (Z.shiftr ad 24);
             u8 ti; u8 (Z.shiftr ti 8); u8 (Z.shiftr ti 16);
             u8 (Z.shiftr ti 24)] in
  let s' := setD_wrap (-2)
              (flush_pending
                 (setD_ts
                    (put_byte (Z.shiftr ti 24) (put_byte (Z.shiftr ti 16)
                      (put_byte (Z.shiftr ti 8) (put_byte ti
                        (put_byte (Z.shiftr ad 24) (put_byte (Z.shiftr ad 16)
                          (put_byte (Z.shiftr ad 8) (put_byte ad
                            (d_ts s)))))))))
                    s)) in
  deflate_trailer s = DfRet Z_STREAM_END s'
  /\ zs_out (d_strm s') = zs_out (d_strm s) ++ tb
  /\ d_wrap s' = -2
  /\ zs_in (d_strm s') = zs_in (d_strm s)
  /\ zs_done (d_strm s') = zs_done (d_strm s)
  /\ zs_adler (d_strm s') = zs_adler (d_strm s)
  /\ zs_totalin (d_strm s') = zs_totalin (d_strm s).
Proof.
  intros s Hwrap Hbw Hbv Havo.
  cbv zeta.
  set (ad := zs_adler (d_strm s)) in *.
  set (ti := zs_totalin (d_strm s)) in *.
  set (tst := put_byte (Z.shiftr ti 24) (put_byte (Z.shiftr ti 16)
                (put_byte (Z.shiftr ti 8) (put_byte ti
                  (put_byte (Z.shiftr ad 24) (put_byte (Z.shiftr ad 16)
                    (put_byte (Z.shiftr ad 8) (put_byte ad
                      (d_ts s))))))))) in *.
  set (sc := setD_ts tst s) in *.
  assert (Hpend : bw_out (ts_bw tst)
                  = [u8 ad; u8 (Z.shiftr ad 8); u8 (Z.shiftr ad 16);
                     u8 (Z.shiftr ad 24);
                     u8 ti; u8 (Z.shiftr ti 8); u8 (Z.shiftr ti 16);
                     u8 (Z.shiftr ti 24)]).
  { unfold tst, put_byte, bw_put_byte. tsimp.
    rewrite Hbw. reflexivity. }
  assert (HvalC : bw_valid (ts_bw (d_ts sc)) = 0).
  { unfold sc. dsimp.
    unfold tst, put_byte, bw_put_byte. tsimp. exact Hbv. }
  assert (HbwC : bw_out (ts_bw (d_ts sc))
                 = [u8 ad; u8 (Z.shiftr ad 8); u8 (Z.shiftr ad 16);
                    u8 (Z.shiftr ad 24);
                    u8 ti; u8 (Z.shiftr ti 8); u8 (Z.shiftr ti 16);
                    u8 (Z.shiftr ti 24)])
    by (unfold sc; dsimp; exact Hpend).
  destruct (flush_pending_all sc HvalC
              ltac:(rewrite HbwC; unfold sc; dsimp;
                    unfold zlen; cbn [length];
                    change (Z.of_nat 8) with 8; lia))
    as (Fout & Favo & Fbw & Fbv & Fstat & Fwrap & Fcfg & Fls & Fin & Fdn
        & Fti & Fad & Fsb & Fsn & FtL & FtD).
  unfold deflate_trailer. cbv zeta.
  rewrite Hwrap.
  change (Z.eqb 2 2) with true. cbv iota.
  fold ad. fold ti. fold tst. fold sc.
  assert (Ewfp : d_wrap (flush_pending sc) = 2).
  { rewrite Fwrap. unfold sc. dsimp. exact Hwrap. }
  rewrite Ewfp.
  change (Z.ltb 0 2) with true. cbv iota.
  change (- 2) with (-2).
  dsimp.
  rewrite Fbw.
  change (zlen (@nil Z)) with 0.
  change (negb (Z.eqb 0 0)) with false. cbv iota.
  split; [reflexivity|].
  split.
  { dsimp. rewrite Fout, HbwC.
    unfold sc. dsimp. reflexivity. }
  split; [dsimp; reflexivity|].
  split; [dsimp; rewrite Fin; unfold sc; dsimp; reflexivity|].
  split; [dsimp; rewrite Fdn; unfold sc; dsimp; reflexivity|].
  split; [dsimp; rewrite Fad; unfold sc; dsimp; reflexivity|].
  dsimp; rewrite Fti; unfold sc; dsimp; reflexivity.
Qed.

Print Assumptions deflate_body_gzheader.
Print Assumptions deflate_trailer_gzip.
