(** * Q6GzipEntry — the gzip header walk: init at wb 31 to M_TYPE in 2 steps.

    OWNER: q6-fixedtbl lane (zlib z-repro campaign, 2026-08-20).  At the
    harness frame ([ZR_FramedGzip 9]) the FLG byte is 0, so every
    optional header arm (EXLEN/EXTRA/NAME/COMMENT/HCRC) takes its
    flag-off fall-through and the header is TWO composite steps: HEAD
    reads the 2 magic bytes; FLAGS chains TIME/OS and the five skips to
    M_TYPE, reading CM+FLG (16), MTIME (32), XFL+OS (16).  Ten bytes
    consumed exactly.  Proof idiom is ZReproL0C's (zrq packaging, pull
    lemmas for NEEDBITS, closed atoms by replace-with-reflexivity).

    TRUST BOUNDARY: pure Gallina, image-independent. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits BwStream ZBitsIn Inflate Codec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import ZRepro ZReproL0C.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_Q6GzipEntry () := KReplay.lz_vm "#$2[I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel7Inflate4Strm00I47Corelib4Init9Datatypes4list!sF/7Numbers7BinNums1Z00C!tjq4Base4zarrC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC!u2;6length!sk36BinInt1Z2leK!uN?1!s`<6of_natK!vTA1I4!sf&9micromega:ZM!s1';!s{%!vN$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!yB=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2!yF=8positive03K!v?A1!sF<6option02!wH<8B!un&C!yq@CZ!sT$Checker_sound!tD25Logic2eq01!x?=bool00K!sFA!sf3!t$,0!ttA=!tt0C!{I<4find!#3jq5Chunk4zlenC!u578eq_ind_r!~b<3addC8!tcb6ZRepro>zr_gzip_header!#4D?!zBH1!sKG2!u5d;Q6GzipEntry=!u:$_hdr_!vs5!yJ,3app!tFd9!vU%L0C8zlen_app!#;fy2NB00K!t&}1!t&sZBitsIn2BR01!#=-v5zlist!{|=sub!#;}<shiftl!wqz7InfStep!#?vs!t/'6inf_OS!t+z5qmode!t'z7qset_br!t,~t_st!~7n3zrq!#4No7zr_gist!~'z4Mode03!u%p9!#6Q$ck2!|Az6IState00!#7U;4andb!sD=neg!~M=3eq!sC=4la!#=ks!zM+h_flags!}`{s_hd!|Y{4q_st!#4ozh_wrap!t+z9set_check!t/r8Checksum7crc32_z!yM}!u5$!#FnA2!#O]A2C!#=ix7br_hold!#<MAr!tMz;br_initbits!#6B~04!t+z!#>^'2!#WVwZ_OK!#E[zO!#E[}OB!#SJF4!#SJH1!#Mc;transI!zYy2BR00C5!#L`'!#LX%6IntDef!#Ek&!sE=add!u-87f_equalK!#<l~e!#Izt!|]'IHdr!t+~Win!#K&zzero!u-|Cur!#S#>1Z03!tJ|Tab!wX|6TblRef!wZztnone!v6|Bld!u-t!#A,,la!#B3{:h_havedic!#C=}dmax!#A+|total!u3}head!#HY|win!t'}cur!t'}tab!t'}bl!w:{6s!#E]$!t+|bits!#B$y5InfSt!#B'{!t,&!#4wz3q!#Lj{4q!#[d|4q_ob!t&}!~^}q_out!t'}re!t't!#G7%5br!v5v!#Q>-ave!t,~next!#I#=!#gn%!#40zinf_nb!#cRm<!sx%_pull4!#~#?!#{cF5!#NIH5!#w=73and00!$%I=tK!#wZ?!$$C/2!tXD5Psatz06!sOK4!#Q@=3Pol!#}bE!sp&!#ZD<3nat!sEC1!u|N1!x@@!$#<E3!{/z8inf_TIME".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(** The walk's gzip [IState]: closed except mode, BFINAL, flags, check,
    and the length counter (the tail leg reuses the template). *)
Definition zr_gist (m : Mode) (last flags check len : Z) : IState :=
  {| s_hdr := {| h_mode := m; h_last := last; h_wrap := 6; h_havedict := 0;
                 h_flags := flags; h_dmax := 32768; h_check := check;
                 h_total := 0; h_head := 0 |};
     s_win := {| w_wbits := 15; w_wsize := 0; w_whave := 0; w_wnext := 0;
                 w_alloc := false; w_win := zzero |};
     s_cur := {| u_length := len; u_offset := 0; u_extra := 0;
                 u_back := -1; u_was := 0 |};
     s_tab := {| t_lencode := TRcodes 0; t_distcode := TRcodes 0;
                 t_lenbits := 0; t_distbits := 0; t_next := 0;
                 t_codes := tnone; t_sane := 1 |};
     s_bld := {| b_ncode := 0; b_nlen := 0; b_ndist := 0; b_have := 0;
                 b_lens := zzero; b_work := zzero |};
     s_hold := 0; s_bits := 0 |}.

(** Init at 31 IS the template at M_HEAD (flags -1, per inflateReset). *)
Definition zr_gz0 : Strm :=
  {| z_tin := 0; z_tout := 0; z_adler := 0; z_dtype := 0; z_msg := 0 |}.

Lemma zr_init_31 :
  inflateInit2 z_fresh state_fresh 31 = Some (zr_gz0, zr_gist M_HEAD 0 (-1) 0 0).
Proof. vm_compute. reflexivity. Qed.

(** The magic-arm header CRC over the two magic bytes — closed. *)
Definition zr_gz_ck2 : Z := crc32_z (crc32_z 0 true 0 []) false 0 [31; 139].

(** The concrete header. *)
Lemma zr_gz_hdr_bytes : zr_gzip_header 9 = [31;139;8;0;0;0;0;0;2;3].
Proof. vm_compute. reflexivity. Qed.

Lemma zr_gz_hdr_len : zlen (zr_gzip_header 9) = 10.
Proof. vm_compute. reflexivity. Qed.

(** Header-region reads, pinned to their values in the goal's spelling. *)
Lemma zr_gz_byte : forall rest k v,
  0 <= k < 10 ->
  zlist (zr_gzip_header 9) k = v ->
  zlist (zr_gzip_header 9 ++ rest) k = v.
Proof.
  intros rest k v Hk Hv. unfold zlist in *.
  rewrite app_nth1; [exact Hv|].
  rewrite zr_gz_hdr_bytes. cbn [length]. lia.
Qed.

(** ---- step 1: HEAD takes the gzip-magic branch, 2 bytes. ---- *)
Lemma zr_gz_step_head : forall z rest obuf put cap, exists z',
  inf_step zr_ic (zrq (zr_gist M_HEAD 0 (-1) 0 0) z
                      (zr_gzip_header 9 ++ rest) 0 obuf put cap)
  = InfCont (zrq (zr_gist M_FLAGS 0 (-1) zr_gz_ck2 0) z'
                 (zr_gzip_header 9 ++ rest) 2 obuf put cap).
Proof.
  intros z rest obuf put cap.
  assert (Hr : 0 <= zlen rest) by (unfold zlen; lia).
  pose proof zr_gz_hdr_len as HL.
  assert (Hlen : zlen (zr_gzip_header 9 ++ rest) = 10 + zlen rest)
    by (rewrite zlen_app, HL; reflexivity).
  eexists.
  unfold inf_step.
  replace (q_mode (zrq (zr_gist M_HEAD 0 (-1) 0 0) z
                       (zr_gzip_header 9 ++ rest) 0 obuf put cap))
    with M_HEAD by reflexivity.
  unfold inf_HEAD. cbv zeta.
  unfold zrq. cbn [q_st q_br].
  replace (h_wrap (s_hdr (zr_gist M_HEAD 0 (-1) 0 0))) with 6 by reflexivity.
  replace (6 =? 0) with false by reflexivity.
  rewrite inf_nb_pull2 by lia.
  rewrite (zr_gz_byte rest 0 31 ltac:(lia) ltac:(vm_compute; reflexivity)).
  rewrite (zr_gz_byte rest (0 + 1) 139 ltac:(lia) ltac:(vm_compute; reflexivity)).
  cbn [br_hold br_bits br_in br_next br_have].
  replace (Z.shiftl 31 0 + Z.shiftl 139 8) with 35615 by reflexivity.
  replace (Z.land 6 2) with 2 by reflexivity.
  replace (2 =? 0) with false by reflexivity.
  replace (35615 =? 35615) with true by reflexivity.
  cbn [negb andb].
  replace (w_wbits (s_win (zr_gist M_HEAD 0 (-1) 0 0))) with 15 by reflexivity.
  replace (15 =? 0) with false by reflexivity.
  replace (Z.land 35615 255) with 31 by reflexivity.
  replace (Z.land (Z.shiftr 35615 8) 255) with 139 by reflexivity.
  unfold qmode, qset_br, qset_st, set_check, set_mode, br_initbits.
  cbn [q_st q_z q_br q_ob q_in q_out q_ret
       br_in br_have br_next br_hold br_bits
       s_hdr s_win s_cur s_tab s_bld s_hold s_bits
       h_mode h_last h_wrap h_havedict h_flags h_dmax h_check h_total h_head].
  f_equal.
Qed.

(** ---- step 2, factored per arm (the monolithic unfold of all five
    skip arms makes every subsequent tactic traverse the whole term —
    each lemma below keeps the NEXT arm's application opaque, so the
    conversions stay small). ---- *)

(** The five flag-off skips, zrq-packaged on BOTH sides — the abstract
    setter-nest form duplicates the state ~7x per layer through the
    projections (the R18 duplication class; measured as a 50 GB OOM), so
    each skip normalizes its one layer here, where the record is small. *)
Lemma zr_gz_exlen_skip : forall ck z stream n obuf put cap,
  inf_EXLEN (zrq (zr_gist M_EXLEN 0 8 ck 0) z stream n obuf put cap)
  = inf_EXTRA (zrq (zr_gist M_EXTRA 0 8 ck 0) z stream n obuf put cap).
Proof.
  intros. unfold inf_EXLEN. cbn [zrq q_st zr_gist s_hdr h_flags].
  replace (Z.land 8 1024) with 0 by reflexivity.
  cbn [Z.eqb negb]. f_equal.
Qed.

Lemma zr_gz_extra_skip : forall ck z stream n obuf put cap,
  inf_EXTRA (zrq (zr_gist M_EXTRA 0 8 ck 0) z stream n obuf put cap)
  = inf_NAME (zrq (zr_gist M_NAME 0 8 ck 0) z stream n obuf put cap).
Proof.
  intros. unfold inf_EXTRA. cbv zeta.
  cbn [zrq q_st zr_gist s_hdr h_flags].
  replace (Z.land 8 1024) with 0 by reflexivity.
  cbn [Z.eqb negb]. f_equal.
Qed.

Lemma zr_gz_name_skip : forall ck z stream n obuf put cap,
  inf_NAME (zrq (zr_gist M_NAME 0 8 ck 0) z stream n obuf put cap)
  = inf_COMMENT (zrq (zr_gist M_COMMENT 0 8 ck 0) z stream n obuf put cap).
Proof.
  intros. unfold inf_NAME. cbn [zrq q_st zr_gist s_hdr h_flags].
  replace (Z.land 8 2048) with 0 by reflexivity.
  cbn [Z.eqb negb]. f_equal.
Qed.

Lemma zr_gz_comment_skip : forall ck z stream n obuf put cap,
  inf_COMMENT (zrq (zr_gist M_COMMENT 0 8 ck 0) z stream n obuf put cap)
  = inf_HCRC (zrq (zr_gist M_HCRC 0 8 ck 0) z stream n obuf put cap).
Proof.
  intros. unfold inf_COMMENT. cbn [zrq q_st zr_gist s_hdr h_flags].
  replace (Z.land 8 4096) with 0 by reflexivity.
  cbn [Z.eqb negb]. f_equal.
Qed.

Lemma zr_gz_hcrc_skip : forall ck z stream n obuf put cap,
  inf_HCRC (zrq (zr_gist M_HCRC 0 8 ck 0) z stream n obuf put cap)
  = InfCont (zrq (zr_gist M_TYPE 0 8 (crc32_z 0 true 0 []) 0)
                 (zset_adler z (crc32_z 0 true 0 []))
                 stream n obuf put cap).
Proof.
  intros. unfold inf_HCRC. cbn [zrq q_st zr_gist s_hdr h_flags].
  replace (Z.land 8 512) with 0 by reflexivity.
  cbn [Z.eqb negb]. f_equal.
Qed.

(** The three reading arms, zrq-packaged, next arm kept OPAQUE. *)
Lemma zr_gz_flags_arm : forall z rest obuf put cap,
  inf_FLAGS (zrq (zr_gist M_FLAGS 0 (-1) zr_gz_ck2 0) z
                 (zr_gzip_header 9 ++ rest) 2 obuf put cap)
  = inf_TIME (zrq (zr_gist M_TIME 0 8 zr_gz_ck2 0) z
                  (zr_gzip_header 9 ++ rest) 4 obuf put cap).
Proof.
  intros z rest obuf put cap.
  assert (Hr : 0 <= zlen rest) by (unfold zlen; lia).
  assert (Hlen : zlen (zr_gzip_header 9 ++ rest) = 10 + zlen rest)
    by (rewrite zlen_app, zr_gz_hdr_len; reflexivity).
  unfold inf_FLAGS.
  unfold zrq at 1. cbn [q_st q_br].
  rewrite inf_nb_pull2 by lia.
  rewrite (zr_gz_byte rest 2 8 ltac:(lia) ltac:(vm_compute; reflexivity)).
  rewrite (zr_gz_byte rest (2 + 1) 0 ltac:(lia) ltac:(vm_compute; reflexivity)).
  cbn [br_hold br_bits br_in br_next br_have].
  replace (Z.shiftl 8 0 + Z.shiftl 0 8) with 8 by reflexivity.
  unfold set_flags. cbn [q_st s_hdr h_flags h_mode h_last h_wrap h_havedict
                         h_dmax h_check h_total h_head zr_gist].
  replace (Z.land 8 255) with 8 by reflexivity.
  replace (8 =? Z_DEFLATED) with true by reflexivity.
  replace (Z.land 8 57344) with 0 by reflexivity.
  replace (Z.land 8 512) with 0 by reflexivity.
  replace (0 =? 0) with true by reflexivity.
  cbn [negb andb].
  f_equal.
  unfold qmode, qset_br, qset_st, set_mode, set_flags, br_initbits, zrq, zr_gist.
  cbn [q_st q_z q_br q_ob q_in q_out q_ret
       br_in br_have br_next br_hold br_bits
       s_hdr s_win s_cur s_tab s_bld s_hold s_bits
       h_mode h_last h_wrap h_havedict h_flags h_dmax h_check h_total h_head].
  f_equal; first [reflexivity | lia | f_equal; first [reflexivity | lia]].
Qed.

Lemma zr_gz_time_arm : forall z rest obuf put cap,
  inf_TIME (zrq (zr_gist M_TIME 0 8 zr_gz_ck2 0) z
                (zr_gzip_header 9 ++ rest) 4 obuf put cap)
  = inf_OS (zrq (zr_gist M_OS 0 8 zr_gz_ck2 0) z
                (zr_gzip_header 9 ++ rest) 8 obuf put cap).
Proof.
  ltac2:(KReplay.run1z (kr_t_Q6GzipEntry ()) [] "#$Q#p%1p%2p%3p%4p'2g0000S10g001NS11g001nS12O1g002LS13Q12Q12g003eg004JS14Q12f3O2S15!sM$4jS16g005FS17g005dS18Q15O1O!sa&6DS19g006dS1:O1Q11Q1:!sb$7PS1;Q12f1O2S1<g007nS1=Q!tP&8LS1>g0090S1?!s;'9[S1@g00::S1AQ1Ag00:ZS1Bg00;:S1CQ!sQ&Q1@Q!sG$Q!sB%^S1D!t^%<IS1E!uO$7O2S1Fg00<lS1Gg00=SS1H!sL%>6S1IO2S1JO4g00>[S1KO7S1Lg00?;S1MQ1AO1Q1LO8g00?]!tF,BO2S1Ng00@?f0f2g00A1S1Og00AKS1Pg00AkS1QO2g00BKS1RQ!s;$Bef0f2O2Q1QO3dg00CQ!ts%f1O3O4S1Si204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB012!x8%6Q17f0O!s0'1O2pB1000pB1123f0Q18Q!xP%5O2O1f1O2i247__arith!s}$4i254cstr!s4$5!sp%g00D0S1Tf3O!x9$UeQ1Ug00EJS1V!vn%EhS1WQ1Tg00FEg00G\S1Xg00H:S1Yg00H_S1ZQ1ZQ1IO1O1S1[O1!s/%\O1S1]Q1Tf4!yk&Q1RQ12f0Q1WQ1X!s[$Y!sa,!s\%^Q1Tf!zD$S1_O3i261z!v$$6Q!ta$Q1^!sp+Q1Wf0!sV+Q1_O3!sQ'O!sE%!sT$!tO&S1`O2Q1]g00IDO6!uJ%J_S1a!sR$\f4O3O1S1bg00K<!s7%2O6!t9'bQ1`O3Q1Vg00LPS1cg00Mlg00OHS1dg00PdS1eQ!st+5O3S1fO1S1gg00R>S1hQ1hQ1TQ!s<%i!uy$[O1S1jO2S1kQ1jO!u&%j!s1$S1l!s4$WQ1Wg00R[S1mQ1eQ1f!sP&7O2Q!s9,!s^%X!vk%2S1nO2!w''!t3$oO1S1pO2!s[9!x-,qO2S1r!sc,!s^$sO1S1t!sc;Y!sc+uO2S1v!sc,Z!xS'!sF&w!xU'x!sr%!sL%!t+$yO1S1zO5S1{O1Q1cQ1Rg00S;S1|!s4$|f0g00T\S1}g00V:S1~g00WWS20g00Y6S21g00ZUS22g00[dS23g00]9S24Q17Q1pg00^WS25Q17O5S26f8!ws,7O3S27Q1jf6f5f4O7S28!~=%_nS29g00aNS2:g00alS2;g00bJS2<g00bgS2=g00cES2>g00ddS2?g00fAS2@Q28O1S2AO1S2BO1!v41ZQ1y!{^+2CO1S2D!xE&O1Q2;Q2<Q!t%$g]S2EQ!sg%!xg'!xR$2Fg00i;S2GQ2Ag00j\S2Hg00l<S2I!sW$S2Jg00m[S2K!~M%n;S2LQ12!t$%n[S2Mf0!th&Y!s%7!}Q&S2N!tz'O1S2OO2Q!sn,10:S2PQ!sq'pO2Q!sH0Q!sC-t!sC?x!sC'19Q12O1O3!s$%S2QO4O2Q2An010!s#$20100O2g010ZS2Rf0O1!s4$2=S2SO2O1g013[S2TQ20Q28f0O2O1i271xi281bn0112700021112810128Q1}Q22Q23Q2S!yI%Q!yD+Uf7!yD,6O3S2VQ1pf5f4f3O7O1O3i291npB0129!#4,%2=!si$DO2S2WO!#4b'7Q2WO3!sJ$PQ2<!t8$7O2S2X!sJ&PQ1QQ2X!sJ&2g015<S2YO2S2Z!sk&2YQ2YO3S2[!sJ%f5!t-'f5f5!s`'Q1T!u',9O3S2\O1S2]!tZ+2]Q2]!sT$g016US2^g0181S2_f9f8Q1hf7f8O2O3S2`!s[%2^Q2`Q2`!t1,!u1$a!uS,1!|Z$bQ2aQ2b!sK'p!uu,lQ1pO3S2c!s4$9Q!#?B-Q1<Q!#?-%Q!#>Q8Q!#>L%19MS2d!u:$!s+$1JQ!#>[%jO2S2eO3S2fQ2eO3g01:0S2g!sO4pO2O3O4Q1KO7Q1NQ1S!#=7$!#='$!#<z$!#<r,!u4%hQ1hf0!}>&!s'$!s5$!sr$!#<|+!w=-?O3S2hO1O!sx%4!so/!sO0>O3S2iO1S2j!t,0Q2j!t-&!vk$3Q1eQ2hO1S2k!vs&3Q2kQ2kO3!s4&!#9|-@O3S2lO1S2mQ2m!sI&!tM7AO3O1S2n!tJ2n!tJ'2cQ2bQ2bg01:WS2og01;5S2pQ1d!t?0EO3S2qO1S2rg01<QS2sQ2sQ1TQ!s<%t!t/,S2ug01=0S2v!#;:'2w!yZ&5S2xQ1dQ2rQ2sQ2t!tV$S2yQ1p!sH,zQ2zg01=OS2{!xz$pi2:7br_bits!wU$:Q2p!s@%!s5%f0Q17O1i2;1f!xK$;!t3'uQ!tJ$O4S2|!s:'!t<&O4S2}Q2o!so/Q2|Q2}!s%$!tI$!sA-i2<7br_hold!s7$<S2~!sa1~!tU&!tP5O3S30!tM/O3S31Q2oQ2~Q!s@/2wO3Q31!tL&2~i2=7br_next!t4$=S32!sZ$2f0Q2w!t:4O2S33!su+O2S34Q2oQ32Q33!s%$4!t%&32i2>!uF$ave!t%$>S35!sO$5f0Q!xM+!xp+FO3S36O1S37!xZ-38!tQ1O1S39Q39Q1OQ35Q39O2O6!tA+Q39!v-$yf3O6O6!s@+2~!tg$wQ1pf2!s@0!v~/31!y9%Q2a!sd1pQ2}!sA0i2?2H!#Dc$?i2@2H!~P%@i2A2H!t~%Ai2B2H0!s2$Bi2C1H!s1$Cf0!~1&!s0LQ1RQ!|?5;O3S3:O1S3;!}M,!s7%<!}C/l!{]'Q1dQ!sR%3<!#6X%!{y+!#3'%0f=!~z&0f=f=!s<%29g01=lS3=g01?LS3>!#;-&XQ1wO1S3?!#;<%!#@52!s%$2C!#>?+O1O1S3@!#;e$Q17O9g01@jQ1XQ2NO!wD'17Q2Kg01BHS3AO6S3Bg01Cb!sD+g01E@S3CQ1I!sZ$O5S3Dg01E^g01G<S3E!|3$Q!s-'!s^-H\!#Fi'7S3Fg01J6!tD,17Q3AQ!tB%G!tp&7S3H!#:a%9Q3=Q!ut$g01KTS3IQ2?Q1PQ29Q2:!#BX&WQ!#Bh1Q3?!#B^13JQ2G!ss'4!tE$!va'!v;0Q3BQ3DQ3FQ!t]/KQ2HQ25Q2K!vH$!#AE&!#Ii&!#H7&!y>'=O3S3L!tP,!sF&3LQ!#Ia$!#IQ-3LQ!#I9$t!s;2vO2Q!#HJ$S3M!#Bf43M!#CD93M!#C@93M!#C<<O4O2Q3K!#C9/1S3NO1S3OO1Q2EQ3OO1g01M2S3P!s3$Q2>!s;'NTS3Q!s;&I!s;'P2S3R!s3'QQS3S!s3$!z?$RoS3TQ3N!sB$TLS3U!s3'UiS3V!s3'WFS3W!s3'XcS3X!s3'ZAS3Y!s3$O7Q3H!#;t$!yE-Q!y@/!xk&!x4I2i!x#42i!x#62i!x#62i!x#1Z!wM6Z!x#;Z!x#;Z!x#T[O1S3\!x#&\O1Q3P!s-%2>!s6&Q!s6&I!s6&R!s-&S!s-$O9Q3TQ3[O1Q3U!s-&V!s-&W!s-&X!s-&Y!s-$!wM-10f@f@!wY&pQ1dQ2m!#6-+2lO1S3]!#6-;!sR%3]!#6-6!#FS$_f@f?Q1hf>f?O2O3S3^Q3^!#Ag+!#;#,BO3O1S3_Q3_!sF'!tj&2[Q2og01[_S3`g01]>S3a!yUgq!yU5q!yU7q!yU7q!yU1b!x{6b!yU;b!yU;b!yUTcO1S3d!yU&d!yU&d!yU&d!yU&d!yU&d!yU&d!yU&d!yU+c!yU&c!yU&c!yU&c!yU&c!yU&c!#8j$efFQ2xQ2_fDfCQ2sfBfC!xN%fQ2tfBQ2YO7Q3aQ3HfFQ2zQ!s>/S3gQ3g!#?|&`i2D5q_re!#B@$DQ3`!s>%!s5%f0Q2Y!#@s'3aQ!tJ'!sx&O6S3h!t86O6S3i!#E4%!sr'Q3hQ3iQ3i!#@l+!sA'i2E5q_ou!tS%ES3j!s_1jf0fC!tU<O5S3k!tS4O5S3lQ2oQ3jQ3kQ3lQ3l!ul'ji2F4q_in!t/$FS3m!sL$mf0Q37!t69O4S3n!t31O4S3o!t0$mQ3nQ3oQ3oQ2{Q2^Q3mi2G4q_ob!t0$GS3p!sL$pf0Q2_fEfDQ2sfCfDO2O3!t?6O3S3q!t<-O3S3r!t9$pQ!s?/xO3Q3r!tC$pQ3pi2H4q_br!tC$HS3s!sV$sf0!#C#%36O1Q38Q!#KX+!tJ3O2S3t!t-'O2S3u!tD$sQ3tQ3uQ3u!va$0Q3si2I3q_z!t9$IS3v!sK$vf0fG!sz1O1S3w!sx%O1S3x!sv$vQ3w!s%$x!u2$9Q3vi2J4q_s!xq%JS3y!sL$yf0!#3re36!#?J46!#?J66!#?J66!#3r0z!#3@5z!#3r:z!#3r:z!#3rS{O1S3|!#3r%|!#3r%|!#3r%|!#3r%|!#3r%|!#3r%|!#3r%|!#3r'{!#3r%{!#3r%{!#3r%{!#3r%{!#3r%{O1O!{r1aQ1OQ3yQ3a!#LF&!x#$!xU%Q3Hf6!#K`,0!x~$xfFfF!#I5%FO!#LL,!zm$!ye$xQ2zf4!s@-^!|8$rQ3fQ3fQ1O!s8$fO!#M103j!|{$tQ2t!#]0&tO!#MT3!#3H+lfBfB!#\F%B!sr3`Q3i!#\m$Q2Z!#MY$K2H5!uq$Ki2L2H4!s2$L!#Mk$!#Me$!#M_$!#MY$!#MTZ!#Mh:3`!vs$!{^12@Q3a!s+&!#IO2=Q2>!sJ,3Kf8!~P&27O1S3}!#?9&!s4$~!#Qt$40Q1j!#?7'2_f6f5Q1hf4f5O2O3S41Q3~f4!#9'$42O1S43O1S44O1Q!#fT6Q2EQ!sC$!#Jo/Q2GQ43!}\$I!sE%!}a22MQ1dQ!tq%40!#@w+!#>l17!#>l47!#>l67!#>l67!}x/Q1zO5S45O1S46!}P546!~&:46!~&:46!#fd=47!~,$43!~,1g01^]S48Q4!#fU$`8S49!s3'aTS4:!s3'c0S4;!s3'dLS4<!s3'eiS4=!s3$O7S4>O1Q48Q!s-$1dg01gFQ45!sO$hc!s0'jB!s0$!xd+4:!sW%4;!s-&<!s-&=!s-$O7S4?O1S4@O1S4A!#4&$!s-$3P!s-%2>!s6&Q!s6&I!s6&R!s-&S!s-$!#4&$4@!#4&$!s-%V!s-&W!s-&X!s-&Y!s-$O7!uD$?O1Q49!s-&:!s-&;!s-&<!s-&=!s-$!#A%'8!yg,3~!#GD2Q!{=/O3e!|}&1~Q20Q21Q28!|k'FQ2GQ2A!zy$J!zt&!x<&!#kz4Q2R!vx$O2Q2SO2S4BQ22Q2Uf8!z<$p!#q:'4CO3S4DeQ4D!tI42Q26f9!#Hc+8O3S4EQ1jf7f6f5O7S4F!~Y?4FO1S4GO1S4H!}[?H!}[8G!}['H!}[;1eQ4EO1!#Ki+!s4%!#Kf/!}m1!u4$!}m14E!}m64E!}m64E!}m6IO1S4J!};6J!}m;J!}m;J!#<qA4G!xT8I!xT+!xQ&9!tx$p!wk'O3Q2oQ1|Q1}!xJ3:Q2\Q1jf8f7f6O7S4K!x=@KO1S4LO1S4M!x=?M!x=8L!x='M!x=>2\O1S4N!x@&2]!x;@!u2$O2S4O!#7,/\!#7,6\!#7,6\!x>4O1S4P!wa6P!x;;P!x;;P!x;CL!x;71dQ4N!#fn%!ut02wQ2v!s%%g01kaS4QQ!un'4Q!uD&!#lR%!$$-'4R!u~,!sK3qO2S4S!v1,!sF3uO2S4T!v<3!z#&S4UO1S4VQ4V!#ww&U!yc&p!yc,WO1Q2{Q3`Q1|i2M1qpB112MQ1|!s:%!s5%f0!zT3;!#3x+:O3S4XQ1jf9f8f7O7S4Y!za@YO1S4ZO1S4[!za?[!za8Z!za'[!#3x>XO1S4\!#3{,!s7$!ziA!u:$O2S4^!#4%/X!#4%6X!#4%6X!zi8_!z76_!zi;_!zi;_!ziCZ!zi;\!zi&4!zi:Q4QQ!ui'!yw%4XQ!zT54XQ!zI54XQ!z><!#I}'1}!s%$O!yg/Q1}!#J-&!s<$Q1}Q4UQ4Wf0O6O6!#GB2Q1R!sK'BO1!s-$CO1O3e!sE%!sK3!zj26!$2I$f4f3f2O7S4`!z]@`O1S4aO1S4b!z]?b!z]8a!z]'b!z]9{O1S4c!xO6c!y%;c!y%;c!y%Ca!y%8{!wh-!~w,!vB%p!vB'O1S4dO3eg01lCS4eQ1z!|i$gQ1k!#Ix,S4fO2g01ma!sG$!sD+!$$\0g01o9S4g!$$S%!$@n&1oW!$$h8!$%#=!$$B&xO2g020;!s6'zO2S4h!$$S'!sh?4hQ1GQ!sS+!$%&<g020bg021=Q1x!t1$Q16!u^$zO2O2f!sS%4Q!#vs%LQ1:g021Yg022ES4iQ12g022n!s-%3WQ12Q!#rC%!u4$48S4j!sC%4aS4kQ4kg025@S4lO1O1O2O3Q!sl$Q!sM$Q4kQ!s@$!s6+lO2O3O3g025_O!$+r'O3!w>,26K!tm$;Q12f2O2f1Q!wM&O4!$,7+>!wMVJQ2gg026i!w[-^O2Q1H!s1$Z!#:}'m!$,2,!$Db&!t?WF!w|$m!sr4!s[?2eQ1GQ2f!xY'8O8!$-_@i2N4__x!s4%N!xH&1!$BK,^f!w^%!$Dn$2!y%&jQ1hf!#6X$!$E$,!$E-'!s+$N!$B@$6O1Q1TQ2VO1f1f2O4!y[%O6!$AW%!$=:%Q!}%%49Q3a!#4q$4fQ2_f4f3!t:$f3!tU%if2!#K[$1O2!#5P57Q2VQ1j!$6]&S4n!#5P?nO1S4oO1S4p!#5P>p!#5P7o!#5P&p!#5P+!$9d$4o!#475!$9_$!#46%S4qQ!$9X$4n!$9X$S4r!$9Q74d!#N>%!vH54`!|'%qQ!sbEg027L!sX$!s<%i2O4Hlen!wT$Oi2P2H!$IW$Pi2Q3cap!y$$Qi2R3put!s3$Ri2S4obu!$/e$Si2T4res!sB%T!s+$6o").
Qed.

Lemma zr_gz_os_arm : forall z rest obuf put cap,
  inf_OS (zrq (zr_gist M_OS 0 8 zr_gz_ck2 0) z
              (zr_gzip_header 9 ++ rest) 8 obuf put cap)
  = inf_EXLEN (zrq (zr_gist M_EXLEN 0 8 zr_gz_ck2 0) z
                   (zr_gzip_header 9 ++ rest) 10 obuf put cap).
Proof.
  intros z rest obuf put cap.
  assert (Hr : 0 <= zlen rest) by (unfold zlen; lia).
  assert (Hlen : zlen (zr_gzip_header 9 ++ rest) = 10 + zlen rest)
    by (rewrite zlen_app, zr_gz_hdr_len; reflexivity).
  unfold inf_OS.
  unfold zrq at 1. cbn [q_st q_br].
  rewrite inf_nb_pull2 by lia.
  cbn [s_hdr h_flags zr_gist].
  replace (Z.land 8 512) with 0 by reflexivity.
  replace (0 =? 0) with true by reflexivity.
  cbn [negb andb].
  f_equal.
  unfold qmode, qset_br, qset_st, set_mode, set_flags, br_initbits, zrq, zr_gist.
  cbn [q_st q_z q_br q_ob q_in q_out q_ret
       br_in br_have br_next br_hold br_bits
       s_hdr s_win s_cur s_tab s_bld s_hold s_bits
       h_mode h_last h_wrap h_havedict h_flags h_dmax h_check h_total h_head].
  f_equal; first [reflexivity | lia | f_equal; first [reflexivity | lia]].
Qed.

(** ---- step 2 composed: one [inf_step] from M_FLAGS to M_TYPE. ---- *)
Lemma zr_gz_step_flags : forall z rest obuf put cap, exists z',
  inf_step zr_ic (zrq (zr_gist M_FLAGS 0 (-1) zr_gz_ck2 0) z
                      (zr_gzip_header 9 ++ rest) 2 obuf put cap)
  = InfCont (zrq (zr_gist M_TYPE 0 8 (crc32_z 0 true 0 []) 0) z'
                 (zr_gzip_header 9 ++ rest) 10 obuf put cap).
Proof.
  intros z rest obuf put cap.
  eexists.
  unfold inf_step.
  replace (q_mode (zrq (zr_gist M_FLAGS 0 (-1) zr_gz_ck2 0) z
                       (zr_gzip_header 9 ++ rest) 2 obuf put cap))
    with M_FLAGS by reflexivity.
  cbv iota.
  rewrite zr_gz_flags_arm, zr_gz_time_arm, zr_gz_os_arm.
  rewrite zr_gz_exlen_skip, zr_gz_extra_skip, zr_gz_name_skip,
          zr_gz_comment_skip, zr_gz_hcrc_skip.
  reflexivity.
Qed.

(** ---- THE entry: init at 31, two steps, ten bytes, M_TYPE. ---- *)
Lemma zr_gz_entry : forall z rest obuf put cap, exists z2,
  inf_iter 2 zr_ic (zrq (zr_gist M_HEAD 0 (-1) 0 0) z
                        (zr_gzip_header 9 ++ rest) 0 obuf put cap)
  = Some (zrq (zr_gist M_TYPE 0 8 (crc32_z 0 true 0 []) 0) z2
              (zr_gzip_header 9 ++ rest) 10 obuf put cap).
Proof.
  intros z rest obuf put cap.
  destruct (zr_gz_step_head z rest obuf put cap) as [z1 S1].
  destruct (zr_gz_step_flags z1 rest obuf put cap) as [z2 S2].
  exists z2.
  cbn [inf_iter]. rewrite S1. cbv iota. rewrite S2. cbv iota. reflexivity.
Qed.

Print Assumptions zr_gz_entry.
