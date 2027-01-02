(** * spec/zmodel/DeflateApi2 — the deflate.c API calls only the dsl driver makes (zlib 1.3.1, as issued).

    SEED by              (          ): the two read-only accessors the driver's serializer needs
    (deflateGetDictionary, deflatePending).  The rest by              (                          ), from the m1b
    kit's use sites (DslSpec/ZArmsDef2.v, ZDefKeepG.v, ZArmsGen.v): deflateTune, deflatePrime, deflateReset /
    deflateResetKeep as the driver calls them, deflateSetHeader, deflateCopy, deflateBound with a header record.
    deflate() and deflateParams() with a header record are in DeflateGz. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface GzHeader DeflateState Trees DeflateLz Deflate.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflateApi2 () := KReplay.lz_vm "##LZI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!sKG1C!v978eq_ind_r!u><6modulo!u^=add!sc=shiftr!w\82eq!wv49Datatypes4bool!w{>3ltbC:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel;DeflateApi25SAT64!tA=divK!yv<!y<=7div_pos!sG<>pow_pos_nonneg!vL84True!v->:pow!sf&K!vr<list01I4!sj&9micromega:ZM!s1';!t#%!vm$!wf?!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA1!sF<6option02!v{<8B!uI&C!yl@CZ!sT$Checker_soundK!~t;!t^=!~t%1!t:A=!t:0C!zB<4find!{#@!wIJ5!wIE7!#8Y=N02!~5<Bdiv_lt_upper_boun!#6k<3mul!tXE5!v/69SatDivModCZ_div!#3O%!s,&!#5/@mod!#9P73no!#;c<=mod_pos!uHB!sM$neg!sM25!u'$8PreOmega1Z;div_0_r_ext!sL>mod!sL4!tA38ltb_spec!#36;8BoolSpec00!#6hA2K!zf@!#6h/2!z%D5Psatz06!sOK!~T=3nat!sEC1!t5K5!sOK7!v+N1!}M@3!#72E5!sJF!snG7!~aI!#7vE3!#=n75Fals!#=o>9mod_small!w/K4!tZ>3Pol!#6^-!#En53!tY<?!#CT$_!#@^$w2!#B^f6ZIface6wrap64!sxn:!sx%_mod!s|g7!#DV%?compressBound_m!#EZr;sat!#5E$64".
Local Open Scope Z_scope.
Local Open Scope sm_scope.

(** [deflateGetDictionary(strm, dictionary, dictLength)]: the last [min(strstart + lookahead, w_size)] window
    bytes ending at [strstart + lookahead]; the model returns the bytes a non-NULL [dictionary] receives. *)
Definition deflateGetDictionary_m (s : deflate_state) : Z * list Z :=
  if deflateStateCheck s then (Z_STREAM_ERROR, [])
  else
    let len := Z.min (ds_strstart s + ds_lookahead s) (ds_w_size s) in
    (Z_OK, arr_slice (ds_window s) (ds_strstart s + ds_lookahead s - len) len).

(** [deflatePending(strm, &pending, &bits)]: (rc, pending, bi_valid).  On Z_STREAM_ERROR zlib writes neither
    output; the driver initialises both to 0, so the model returns 0s there. *)
Definition deflatePending_m (s : deflate_state) : Z * Z * Z :=
  if deflateStateCheck s then (Z_STREAM_ERROR, 0, 0)
  else (Z_OK, ds_pending s, ds_bi_valid s).

(** zlib 1.4 (deflate.c l.736-748;             ,           ): when [pending] does not fit an unsigned, [*pending]
    gets [(unsigned)-1] and the call returns Z_BUF_ERROR ([*bits] is written first).  [deflatePending_m] keeps the
    1.3.1 form (~20 citers unfold it); the two agree whenever pending < 2^32, which every state meets (pending is
    at most the pending buffer, under 2^18). *)
Definition deflatePending14_m (s : deflate_state) : Z * Z * Z :=
  if deflateStateCheck s then (Z_STREAM_ERROR, 0, 0)
  else if negb (wrap32 (ds_pending s) =? ds_pending s) then (Z_BUF_ERROR, 4294967295, ds_bi_valid s)
  else (Z_OK, ds_pending s, ds_bi_valid s).

Lemma deflatePending_m_14 : forall s, 0 <= ds_pending s < 2^32 -> deflatePending_m s = deflatePending14_m s.
Proof.
  intros s P. unfold deflatePending_m, deflatePending14_m.
  destruct (deflateStateCheck s); [reflexivity|].
  rewrite wrap32_mod, (Z.mod_small (ds_pending s)) by lia. rewrite Z.eqb_refl. reflexivity.
Qed.

(** the four fields of a configuration_table row, as projections (the kit's ZArmsDef2.lm_init_shape rewrites with
    it so that lm_init's [let '(good, lazy, nice, chain) := ...] reduces on a symbolic level) *)
Lemma cfg_eta : forall l, configuration_table l =
  (fst (fst (fst (configuration_table l))), snd (fst (fst (configuration_table l))),
   snd (fst (configuration_table l)), snd (configuration_table l)).
Proof. intros l. destruct (configuration_table l) as [[[a b] c] d]. reflexivity. Qed.

(** [deflateTune(strm, good_length, max_lazy, nice_length, max_chain)]: four stores; [good_match],
    [max_lazy_match] and [max_chain_length] are uInt, [nice_match] is int. *)
Definition deflateTune_m (s : deflate_state) (good lazy nice chain : Z) : deflate_state * Z :=
  if deflateStateCheck s then (s, Z_STREAM_ERROR)
  else
    let s := set_good_match s (wrap32 good) in
    let s := set_max_lazy_match s (wrap32 lazy) in
    let s := set_nice_match s nice in
    let s := set_max_chain_length s (wrap32 chain) in
    (s, Z_OK).

(** [deflatePrime]'s [do { ... } while (bits);]: put up to [Buf_size - bi_valid] low bits of [value] into
    [bi_buf], then [_tr_flush_bits].  [bits <= 16] and each trip moves at least one bit after a full buffer is
    flushed, so 20 trips suffice. *)
Fixpoint deflatePrime_loop (fuel : nat) (s : deflate_state) (bits value : Z) : deflate_state :=
  match fuel with
  | O => s
  | S f =>
      let put := if bits <? Buf_size - ds_bi_valid s then bits else Buf_size - ds_bi_valid s in
      let s := set_bi_buf s (Z.lor (ds_bi_buf s)
                                   (wrap16 (Z.shiftl (Z.land value (Z.shiftl 1 put - 1)) (ds_bi_valid s)))) in
      let s := set_bi_valid s (ds_bi_valid s + put) in
      let s := tr_flush_bits s in
      if bits - put =? 0 then s else deflatePrime_loop f s (bits - put) (Z.shiftr value put)
  end.

(** [deflatePrime(strm, bits, value)] (no LIT_MEM: the check is [s->sym_buf < s->pending_out + ((Buf_size + 7) >> 3)],
    with [sym_buf = pending_buf + lit_bufsize]) *)
Definition deflatePrime_m (s : deflate_state) (bits value : Z) : deflate_state * Z :=
  if deflateStateCheck s then (s, Z_STREAM_ERROR)
  else if (bits <? 0) || (16 <? bits) || (ds_lit_bufsize s <? ds_pending_out s + Z.shiftr (Buf_size + 7) 3)
  then (s, Z_BUF_ERROR)
  else (deflatePrime_loop 20%nat s bits value, Z_OK).

(** [deflateReset(strm)] / [deflateResetKeep(strm)] on the driver's z_stream *)
Definition deflateReset_m (s : deflate_state) (zc : ZCall) : deflate_state * ZRet :=
  let '(s, rc) := deflateReset (set_strm s (cstrm_of_call zc)) in
  (s, zret_of_cs (ds_strm s) rc).

Definition deflateResetKeep_m (s : deflate_state) (zc : ZCall) : deflate_state * ZRet :=
  let '(s, rc) := deflateResetKeep (set_strm s (cstrm_of_call zc)) in
  (s, zret_of_cs (ds_strm s) rc).

(** [deflateSetHeader(strm, head)]: only a gzip stream takes a header; the state keeps the header's id
    ([ds_gzhead]), the driver keeps the struct *)
Definition deflateSetHeader_m (s : deflate_state) (hid : Z) : deflate_state * Z :=
  if deflateStateCheck s || negb (ds_wrap s =? 2) then (s, Z_STREAM_ERROR)
  else (set_gzhead s hid, Z_OK).

(** [deflateBound(strm, sourceLen)] with the record the stream's [gzhead] names (zlib 1.4's [deflateBound_z]): a
    gzip stream with a non-NULL header adds its extra field, its NUL-terminated name and comment, and the header
    CRC.  [Deflate.deflateBound_m] (no header) is still the 1.3.1 form; the driver never calls it. *)
Fixpoint zstrlen (l : list Z) : nat :=
  match l with [] => O | c :: r => if c =? 0 then O else S (zstrlen r) end.

(** [if (str != Z_NULL) do { wraplen++; } while ( *str++ );]: the bytes up to and including the NUL
    (0 past the buffer's end, as [DeflateGz.buf_get]) *)
Definition gz_strlen1 (o : option (list Z)) : Z :=
  match o with
  | Some l => Z.of_nat (zstrlen l) + 1
  | None => 0
  end.

(* zlib 1.4 (            ,           ; deflate.c 1.4 l.875-951, the same arithmetic as compress's Z/Deflate.v
   deflateBound_m, plus the user header): every bound is computed in z_size_t (64 bits on riscv64, so wrap64) and
   SATURATES to 2^64 - 1 when it wraps; a rejected state returns the larger bound + 18 (1.3.1: + 6); the wrapper
   switch reads |wrap| (1.3.1: wrap, so a finished stream's negative wrap took the default) and its default is 18
   (1.3.1: 6).  deflateBound is the uLong wrapper of deflateBound_z, the identity on riscv64. *)
Definition SAT64 : Z := 18446744073709551615.
Definition sat_add64 (b k : Z) : Z := if Z.ltb (wrap64 (b + k)) b then SAT64 else wrap64 (b + k).
Definition sat_bound64 (sourceLen v : Z) : Z := if Z.ltb (wrap64 v) sourceLen then SAT64 else wrap64 v.

Definition deflateBound_gm (gzh : gz_header) (s : deflate_state) (sourceLen : Z) : Z :=
  let fixedlen :=
    sat_bound64 sourceLen (sourceLen + Z.shiftr sourceLen 3 + Z.shiftr sourceLen 8 + Z.shiftr sourceLen 9 + 4) in
  let storelen :=
    sat_bound64 sourceLen (sourceLen + Z.shiftr sourceLen 5 + Z.shiftr sourceLen 7 + Z.shiftr sourceLen 11 + 7) in
  if deflateStateCheck s then sat_add64 (if Z.ltb storelen fixedlen then fixedlen else storelen) 18
  else
    let w := Z.abs (ds_wrap s) in
    let wraplen :=
      if Z.eqb w 0 then 0
      else if Z.eqb w 1 then 6 + (if negb (Z.eqb (ds_strstart s) 0) then 4 else 0)
      else if Z.eqb w 2 then
        if ds_gzhead s =? 0 then 18
        else 18 + (match gzh_extra gzh with Some _ => wrap32 (2 + wrap32 (gzh_extra_len gzh)) | None => 0 end)
                + gz_strlen1 (gzh_name gzh) + gz_strlen1 (gzh_comment gzh)
                + (if negb (gzh_hcrc gzh =? 0) then 2 else 0)
      else 18 in
    if negb (Z.eqb (ds_w_bits s) 15) || negb (Z.eqb (ds_hash_bits s) (8 + 7)) then
      sat_add64 (if Z.leb (ds_w_bits s) (ds_hash_bits s) && negb (Z.eqb (ds_level s) 0)
                 then fixedlen else storelen) wraplen
    else
      sat_bound64 sourceLen
        (sourceLen + Z.shiftr sourceLen 12 + Z.shiftr sourceLen 14 + Z.shiftr sourceLen 25 + 13 - 6 + wraplen).

(** [Deflate.compressBound_m] stays in the 1.3.1 form (wrap64, no saturation; ~25 citers); 1.4's compressBound_z
    saturates, and the two agree for every sourceLen below 2^63 (the driver's lengths are under 2^21). *)
Lemma compressBound_m_sat : forall n, 0 <= n < 2^63 ->
  compressBound_m n = sat_bound64 n (n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 13).
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflateApi2 ()) [] "#%Y@p%1p%2p%3p%4p%5p'2g0000S10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?S16g002\S17g003:S18g003_S19O1O1S1:Q!s@$4DS1;Q!s%0!sG&<O1!s/%=O1S1>O2S1?O2S1@O2g004iS1AQ!td$5GS1Bg005gS1CQ!s%'f1g006DS1Df1Q17Q18!s%$!t-,EO1S1FO1S1GO2S1HO2Q!sR/<O1S1IO1S1JO2S1K!sE/;Q!s_%LO1S1MO2S1NO2!s@'!s~$OO1S1PO2S1QQ16Q!ud$!tQ'!s%/!tZ&RO1S1S!ug'TO1S1UO2S1VO2!uZ%6dS1WQ10!v|$7>S1X!s>%7^S1Yf0f2!v3$8;S1Zf0n010!s#$20000O3i201zpB0120Q!vS'9QS1[f1!tk'!uy$\O2S1]Q10Q!t:$Q1BQ!vo/2f0!u{%2Q1JO2!s2+!uw$^O2Q1PO2Q1VO2S1_Q!tp$Q1YQ1_f!sR$ZQ1_!th01O3!tc/Q!t^/!w:$`!ut$!t[:Q1[f2Q1\O2O2S1a!tj%!tT2b!tT-b!tT+b!tTL!uP$c!tT<a!tR&`O2S1dO!v>&!tM,e!tM-e!tM+e!tM9g009nS1fQ12Q13Q1]O2S1gQ15Q1]!yY4O!y?%hO1S1iO2S1jO2S1kg00:IS1lf1Q1\g00:jS1m!s`$!|M$n!st$3Q1:O2S1o!t8'>O2!s?'?O2pB1000!s+%S1p!sK'!sY$qg00;RS1rg00;nS1s!t&%f!u;%000i212Ha!uG$1S1tQ1qQ1r!si'!t'/!sF$uQ11!sC%f3O2S1vQ15f!sO%S1w!s@&4O2S1xf2!s5&5O2S1yQ15f6!sO&z!{7%<RS1{g00=2S1|O1g00=^S1}Q!s3&>>S1~Q10f1O2S!w4$>\S21Q10!sE$?:S22g00?^S23!s;'@IS24g00@hS25Q25g00AHS26g00AhS27Q!sQ&Q24Q!sG$Q!sB$BLS28!tc%C7S29!xq$3O2S2:g00CZS2;g00DAS2<!sA$9O2S2=O4g00DdS2>O7S2?g00EDS2@Q25O1Q2?O8g00Ef!tA,6O2S2Ag00FHf0f2g00G:S2BQ1Xg00GTS2CO2!zs$Xg00H4!#3&$Q2CO3dg00H`!td%f1O3O4S2Di224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!xY$5S2E!su$4!wk&!w&$F!x[-5S2Gf0f8f2O2i267__arith!sr$6i272H0!sp$7i281H!s1$8f1f0O2n20!|='12!s/&i296__sat0!sg$9i2:!s6%1!s6$:Q!{[&GO2S2HQ!{P,!s7$I!{S'\O2S2J!{V02K!zq'!{A%G!{A,!{;&2L!{;1!sk$M!{>02NQ1nQ1pQ1tQ!{J&!zo$5!zo$Q2Jf!vF'7O2S2OQ15f8!sB%1{!zn$Q!zv,I?S2P!xa&!zl%Q!z79Q!z2$Q!yz$I]S2Qg00JDS2R!s<$!zC%:O2S2Sg00JgS2TQ1FO1O3S2UO4Q!z5%VQ2AQ2D!xs%!xg%!x^%Q2Jf!w4%6!wo%!wjC!w`%!wV%i2;!wf%!sy%;i2<!s6%!t'%<S2W!{d$KES2Xf1Q1\Q1jQ2W!x6'iO2S2Y!x6-i!#4`+j!#4`12Z!x01i!x05[!x01j!#4E12\Q2HQ2KQ2LQ!x95!wu%7!wu&5f8g00L1S2]!u+%O2S2^O2f6!xP&!~:$_Q15f:!sY&0!xS3Q20!xI,2!xI9!x`@=Q2QQ!xV&SQ2TQ1=O!~5$!xC&`Q!#3M'!snDg00LNS2a!s7$U!s|1h!s|$!s~'O8!yB;!~r%!u`$@Q15f1Q2^!w&05f0f<f1O2!yg[!y]%!yS%i2=!yc%4!s6$=i2>!s6%5!s6$>O5O4!}:$gQ1kO2Q!#<P+dO2S2b!y_$d!#<P0LO1S2cO1S2!sJ$eO2S2fQ1lf2Q1`Q2YQ2ZQ2[Q!y@=g00M1S2gf8Q1\O!#:Z&8O2S2hQ2M!tP'[f:!#3H%i!{,1g00MbS2jf9!sF$g00NCS2k!#?k&\Q13O3S2lO1S2m!s<%f:Q1CQ!zF%2!|/$B!t+&O2O3!s}+N\S2n!s?&Q2J!#<p'Q1Bf;!t[&o!|m%2o!se&!sc+OCS2p!sM&!vV$\!#:w%q!sn$!s7%Bf<!sn&r!up%2r!sL$!sn/jS2s!sM&Q2l!uM'[f=!t%&3!u$-PPS2t!s@'!sS,Bf>!t5&uf>!sU'Q1[!s=+v!sM&?!s6&w!s6$1Q2F!zS%!}c%x!wb&AO2S2yf>Q!#?l$4!sE&z!#@1+DO2S2{Q15fD!~%&!s=$EO2S2|fC!s5&FO2S2}Q15fG!sL$f?f1O1!xb+f:O2S2~!#4[%30Q2EQ2Gf0fJf3!{v,!#:s$?2H!{|%?i2@2H!|6%@!#;]>A2H5!sL$Ai2B2H!}@%B!sX?C1r!t=$Ci2D1q!s1$Di2E2H!~&%Ei2F2H!tf%Fi2G2H!#<Q$G!s+$7!s+$8!}P;!}F%!}<%i2H!}L%!uT%H!|SG!#8M&JO2S31!#8M,!s7$!#8P'`O2S33!#8S/34!#8S0J!#8S335!#8S0!sk$6!#8V/37Q2g!|8+~!}m0!{H&38!}m1Q2j!|+'!}M+<!}M,38O2Q2r!}F,Q2n!{l+!}A1!{U%S39!|w%39!}A0Q2p!{w+!}1-2u!}#&u!}#0Q2s!{{&!|z0?!|z3Q2t!s;'!|u/@!tY&:f@!|u/!s=';!sM&A!s6&<!|u,2xQ33f@Q1vQ!|W%!|#%F!|M%33fE!{{&HO2S3=Q15fI!|C/3!#;r5!#ABP!#;`3IO1O3S3>!#;c&3?!#A$;33!#A$+!{G%012?!};C!}5%!}/C!sx$C!s+$!tI%E!s+$F!s+$!|kT!s+$Hi2I!|q%!s`%Ii2J!s6%!sj%JS3@O4Q2X!#:c%eQ3@!}<H31Q34Q35Q37!}H&2dO2S3A!}H,2d!#Bo'2e!#Bo13B!}B02d!}B5C!}B0!sh0!sF$DQ2g!|6'!yG%<O2S3E!}I,2v!}?5=!}?2>!#;f,vO2!|<$!}?/>!}?52w!#;P%w!}54?!}553:!tn%3:!}54@!}55A!}57A!}55B!|f&FfB!}5/!s='G!sM&C!s6&H!}5015fE!uj$`!vu$S3IO2fB!}G,!}'%H!#FL'IQ!sH$G!w,&JO2S3JQ15fK!}N3!#FEW!#E`NQ!#E[$3>!}w02c!#E[[3I!#E[3Nf2!#<c0!~B~!~Bh!s+$I!s+$Ji2K!~>%!s`%Ki2L7!#Rd$!tI%L!#Fx&2bQ2fO!#Fx-[f3Q1cO2S3KO2S3LQ15Q3K!#G&,!#eb'R!#br%3MO1S3NO2S3OO2S3PQ1l!sk$!#3IS3AQ3BQ3CQ!~5%=!#<j%Q!z1&=O2Q36!tw,?!sF$!#3Z2RQ2g!#Co&3S!sa&>O2S3T!~s,3;!s]3UQ2j!}p+!~v'@!#=7,;O2!}}$!~v/@!~v53<!#=,%<!~v4A!~v6F!~v&F!~v4B!~v5C!~v7C!~v5D!ut&VfD!~v/!s='!sM'E!s6&X!|R$jfF!vn$Q!#Jj+`!#Jj$3YO1S3Z!v2&G!v2'`Q1[fG!wj&[O2Q1B!s5&!vC1!s:%Q33!#@T/H!s_&\!vM&\!x;0Q2p!sH&!vG$!tW$2S3]!vX'`Q1BfI!si&^!vb&^!vb4!sH%Q3Y!vb,J!s|&!vb0J!sN3BfK!t'&_fK!vb/!s='!#^b$BfL!s6&a!#6Z+!#R5$eO2S3b!z=&NO2fJ!#J]'!sB%cQ11Q3EQ15f<!#Jp$3d!sU&RO2S3efOQ3TQ15f?!sE&f!#K7+U!#7:$U!#K4-VO2fT!s2&WO2S3gQ15fX!#7D$J!#K1&2|!{X'hfLf2O1!|a+f?O2S3i!sE'j!#KF'\f4!#5a/!#47$9i2M3H1!#6L$Mi2N3H1!#h~$N!#Jt>O3H12!sM$Oi2P3H1!#a^$P!sZ?Q3H1!#6X$Qi2R2H!#72$R!sY?S2r!#5A$Si2T2q!s2%Ti2U2H!#6R$U!s+$?!s+$@!s+$A!s+$B!s+$!#7B}!s+$K!s+$Li2V!#7>%!#MR$V!#61_3QQ3RQ3SQ3U!#M6&MO2S3k!#M6,!s7$l!#M6&cO2S3m!#5_0n!#M60M!#Br4o!#M60!sk$p!sk+!sI$qQ2j!#5F'!#6L&B!#6L,GO2Q3F!#3/0B!#6L5H!~}&H!#6L3C!#6L5V!~h&V!~h4D!#6L4E!#6L6E!#6L4F!#5}%rfF!~h/!s=%!sJ&G!s3+2j!#4g&!#60'I!#60/!#4B$O2Q3^!uu1I!#5~7!#4I$S3s!v#&s!#5~3!#4k&!#5s,3_!v#&_!v#4K!#5i4L!#5i6L!#5i4M!tY&tfM!v#/!s=%!sJ&N!s3,1Q2FQ3bQ3mfLQ1vQ!#5H'3dQ3mfQQ3TQ!#5&$!#4X$W!#Ob%mfV!#4?%YO2S3uQ15fZ!#4t$L!#E:$hfN!#4h$j!#OksL!#Ok$v!#Ok'w!#Ok<m!#Ok/<!~a'012M!#5^B!#5W$!#5PB!#5I$!#5CB!tF$S!s+$T!s+$!#51~!#51K!s+$Vi2W!#57%!vZ%Wi2X!s7&!ve%XS3x!#Q1$3Q1cQ3OQ3x!#5[/!#4w$!#E5$y!#4w+3N!#>Y%3Q3O!#CR2z!#4q/3N!#4q4{!#4q/!sh0!sF$|!#F-V!#Ef$Q3i!#E|/A!}g0!|o'g!#Dj&!{P%@O2!#Es,G!sT23kQ3nQ3oQ!#6V$C!#6V1D!#6V,WO2Q3V!#3_0D!#6V5X!#3U%X!#6V3E!#6V5!#f+%3r!#3U3F!#6V4G!#6V6G!#6V4!#7y$S3}fH!#3U-!s='~!sM&I!s6%40!#6\%J!#6\1K!#6\+3!s?$_!ut1K!#6U43a!ut&a!#6K3L!#6K5t!ut&t!ut4M!#6K4N!#6K6N!#6K4O!#6K$41fO!ut/!s='!#6N&P!s6&3!#6Q/15fR!uj$c!zz$S44O2fN!#6c215fVQ!sA$S!#6j,uQ15fY!#U,'Z!sH%X!zG&[!s<%\!#6n;!#U3~!#U3/v!#7?/3M!#U3[44!~<05f0f`!#jp1!#7b~!#7b~!#7b~V!s+$W!s+$Xi2Y!#7]%!#vI$Yi2Z!s7&!#vJ$Z!#VP&3LQ3PO2!$5H&!$6U,4Q1[f4!#3v%!s2&`!s2-c!s2%PO2S4!x/%!~>$0!$5@'f0f5O2Q!$9}6!w-$0g00Q6Q45f4O2g00QXS46Q15!s8&Q12f4Q4!si$Y!s:&O3Q1Y!tt05Q1[f5!tt-5!tt-5!tt/!t[%XQ!t2%!sj/6Q1[f6!sj-6!sj-6!#GX$47!uc+8f6!tl%6Q48O2!#3&&!sw-8Q1[!#x~%!sk%8!sw-8!vY19!vN%f1Q1ZQ49!$8`2f1!t|37Q1[f7!t'-7!t'-7!t'1:f7O2Q!#z[$cO2Q2hQ3!$7n'[f:!sT&!#;20!#LA93yQ3zQ3{Q3|!#<PJE!#6F$2|!#<P+3[!#<I4!#:3&}!#<B,~!#<B@I!#<B1J!#9L&\Q!#V3$!v<&B!s2&S4;!#9]0!s=%!#qb2K!sS&!#[[%4!#[[4!sH%Q!#{m1L!s^&=!y/$Q4=!#9q3!sH%!#<g/M!s9%!#9q0M!sN3BfN!s9$fN!#9n-!s:%!#::+!#L<+P!#<^1QQ!#L<-Q!yB+B!s2&S4>!v81!s=%!#LF2R!sS&!#9}$Q4!#`[0Q2p!sH&Q!#[;1S!s^&@!v8&@!v84!sH%!#='/T!s9%!v81T!sN3BfU!s9$fU!v8/!s:%!sG&V!s3+2jfW!{j&!#^n'c!#^n$4AO1S4B!vN&X!vN'cQ1[fX!|^+B!s2&S4C!vN1!s=%Q3m!vN0Y!sS&D!vN&D!|y0Q2p!sH&!vH$!tW$2S4E!vY'cQ1BfZ!si&!#bR%4!#bR4!sH%Q4A!vY,[!s|&!vY0[!sN3Bf\!s9$f\!vY/!s:%!sG&]!s3,!#^e+!#@L$G!#5I5_f@O2f9O2f!#4+&Q1ZO3fZ!#_,'!sb%HQ!#_,,2eO2S4I!su6cfDO2f=O2!#6j$!su+_!#_J'!sb%!}u,fGO2S4KQ!$'5$jO2S4L!t#6gfHO2fAO2f:!t#0!#`Z&IO2S4MQ15fJ!sl&N!t1,!s6$OQ15fj!#Bo%!t-4kfLO2fEO2f>!t-0i!si&l!xa$fm!#C7$W!$,$0P!xK'S4PfY!#`|&3!$@#%S4Qfgf3O1Q3pQ2{!s;'Rp-0!s%+!t]$!s%3g00R<S4SQ1|g00R\S4Tg00SHS4U!sD%T1S4V!s1&ZS4WQ!s%4g00U9S4XO1O1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O2S4_Q!s~$Q!sy$Q4]O2S4`Q!t:'UXS4a!s1%VAS4b!tq$!$Ro4T!#nl$!t>%cO1O2S4d!sy'\O2S4eO3!t7'a!s+$!sE+[O2S4f!sE3!t81!sz$1S4g!t%%h!sb'ZO2S4iO3S4j!se1!sH+YO2S4k!t+A!s%A!tC$!s$;2S4l!t9'WQ!w8$2S4mO3!t84;!t8C!sG%!$VV$4n!t@=!t='XO2S4oO3!s$1g00VjS4pO!$Ej'O3!$El,WVS4q!se$!s+-!$Mv$7O2S4rf4!#[+&O4f2!sA&5O2S4sO4f1!sX&!sI&f3!sG&6O2S4tO4O4!#KtC!s=93w!#L3&g00X4S4u!$Nb9XXS4v!sB7f9O!$BNB!$/H$SO2S4wQ2QQ!#\w'!#La$!#M[&!u/Og00Y<S4x!$D+T3vg00Y`S4yQ2:!tV'6S4z!#O4K4yg00ZGS4{!s7$!#O?'!u]%RO2S4|O3S4}Q4w!#OB/!u_WQ3?!s_+!wc9Q!w^::!w^J<O2S4~!w^$>!w^dQ!wYX>Q!wT250!wTNQ!wO0>!uN'!$c?%2S51O3S52Q4~!wTe2V!wTZ;!wTJEO2S53Q2QQ!$Pt'!wT~!wT72U!wT44!wT[2U!uN'8!wT+5O3S56Q53!wTO!tE?!t?%!s+52=Q55O3Q51O3Q4|O3!$U+&PO2O3S57!w+$=!tS&!tQD!}>-!xQ9<O6O8!s$1!#Zn@i2[4__x!#y/$[i2\4__x!#UL$\i2]4__x!sP%]i2^4__x!$F&$^i2_4__x!$F^$_i2`4__x!$Fx$`i2a4__p!#yv$ai2b4__p!t0%bi2c4__p!t0%ci2d4__p!t0%d!#AUC!#I1$f8Q!$T|$cO2S5!$CT'Q4Ag00ZjS59!#GO&WQ10f2!#JE'f5O2f8!#J2+S5:!#MS$f;Q!$Zm$`O2S5!$-@'Q3YQ!ss24!#Nb'f6!#Gl$!ss,<!#QZ$f>Q15!$Oj%S5=!#I|+l!ss36!ss'\f7!#Fe$!ss,>!#XI3!sJ$8!tC%!#Xu$6O2Q2OfB!sZ%!s+P125!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$df0!#Gw5rfSO2!#G{&!#Gw+Q3e!#G[%KO2Q2{fDfKfRfEfLfSfrfIfJfPfQfWfXfjf5O!#_p$6i2e!#^E%!#b#$e!s+$!#b,%i2f3H2!yh%fi2g3H2!z'%g!$$H>h3H2!#at$hi2i3H1!$$|$i!sZ?j3H18!sM$ji2k3H1!{I%k!sZ?l3H1!{~%li2m3H1!|A%m!sZ?n2r!$$7$ni2o2q!s2%o!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!#ci-R!s+$!#co:!#ci-!#c{$!#co:!#ciq!s+$Y!s+$Z!s+$e!v-$8f0O1Q12f7Q4:O2Q2BQ10Q49O2!sE,i2p1bn211212p!vQ$0211000!s'$i2q2b!#fh$!$Rd$pQ1BQ45Q1VO2g00[G!s3%Q2g!#d5%Q1x!#_=+47!#_6|!#tJ$Q2y!#t`/C!#Z%/!tD'g!$&~&!|4%BO!#t`-W!#_D=!$,a%UO2!$,^,!$4/$!s1$V!sb2!$,U/U!#wb2!$,R0!sb/121Q2j!#sp'!#`X&H!#4m'Q3~O2Q3}!#Ye0H!#`G440!tl%40!#`=3I!#`=44;!v3%4;!#YF3J!#`34K!#`36K!sN24=fL!#Y?-L!#`+-M!#`+-!#s`&!#`+&O!#8H'Q42O2Q41!ud1O!#_s443!ud&3!#_i3P!#_i44>!ud&>!ud4Q!#__4R!#__6R!sN24@fS!ud/S!#_X-T!#_X-U!#\f%!#_B&VQ!#_B-V!#_B,!s2'!ur/V!#_?7!#`T$S5!#bg%5?!#_?3!#`v%!#_4-4C!u|&C!u|4X!#_&4Y!#_&6Y!sN24FfZ!u|/Z!#^{-[!#^{14G!u:-!#:{,]!#^t3S5@!uO&@!|=$!#x:$vQ!#^w'4I!sq9a!#^p3S5A!sq&A!sq']Q3TQ!#^s$4KQ4L!sq9e!#^b3S5B!sq&B!sq'bQ4MQ!#^[-h!sH$fh!#^X%!t#7i!#^[3S5C!t#&C!t#'gQ!#_I$k!#^a$Yf1O1Q4Pf[f2O1Q4Qfif3O1Q4RQ!#CS74SQ1|Q4T!#\s0!#]`'^O1S5DO1S5EO1S5FO2!sO05EO2S5G!#\G3_!#\[5`!s:3hQ!#\d-j!#[g9!#ZUI;!#]9%!s$>2S5HQ!#[a-lQ4oO3S5I!#Z`0Q4pO2!v7<5F!#[J$!#`-%[jS5J!s1%\SS5K!s1%]4S5L!#LW%Q5G!#_a:5DO2!sB+!sm$Q!sh$Q5L!uE%2!vU9e!s[<g!s[%i!s[25HQ4kO3Q!ua9!#]>'!#]@+!#]554O2f2Q4t!#\t,4sf3Q4r!#\eg!#SM:!$:AC;Q4~!#Ny'!#P,?~!#\biQ!#[jO!#QA&}!#Vvg!#[LD!vOF53!vOH!#V}$!#[Sf!#ZeV52!#UqQ!#ZGZ!vOF!#Wb$4nO2S5M!vZIM!#ZYj!#YkV56Q5M!vZO`!#XDN!z6]7!vZI7!$EO3T!%&v,O7!#YTP!s+$[!s+$\!s+$]!s+$^!s+$_!s+$!$WV$!#X88Q2OQ!#X/,!#WU&Q2hQ!#WL,!#Vw&Q2_Q!#Vn,5>Q1zQ2O!#=w88f9!#>t$f;!#=w'!$C@%5N!#=w%!so%!s+P!#VVIf0!#U\/p!#U\/4f5O!#Qu$6i2r!#U\%!$6;$!${>$!#Q8$=!v]$g!s+$h!#Sb11!$8=1i!s+$j!sLBk!s+$l!sLBm!s+$M!sL?212n!s+$!#Tp$!#Tj:!#T^$!$9[~!$9[i!s+$!#Tp/i2s!w_&!tE%s!s+$rO3O6i2t1!tx%ti2u1!u1%ui2v1!uB%vQ1Ng00]RS5Of1Q1M!%<#3vQ1wQ3lf2Q1yQ1z!$PYd;!#eL&MO2!~e+!$PK:l!%;:\O3O6Q1KQ!uO%J!uO:2!uOvJ!uOF2!uOcH!uO&G!uO92I!uOvG!uOE2I!uOag00^;Q1QO1g00_M!s0$O6!#PK$g00`cf1!sA$b?f1Q1QO2O3ei2w1N!t7$wi2x1n!s1$xo").
Qed.

(** [deflateCopy(dest, source)] for the driver's non-NULL [dest]: a fresh state block, then the window, prev,
    head and pending buffers ([deflateEnd(dest)] frees the ones it got when any of the four is refused, in
    deflateEnd's order); the state, the four arrays and the [pending_out] offset are copied, so the copy is the
    source with its five blocks replaced.  The z_stream is copied by [zmemcpy(dest, source)]; the model returns
    only the new state and the code.  ZALLOC's [items] are the uInt fields [w_size] / [hash_size] / [lit_bufsize],
    hence the [wrap32] (the identity on every reachable state). *)
Section WithHooks.
  Context {St : Type}.
  Variable hooks : zhooks St.

  Definition deflateCopy_m (s : deflate_state) : SM St (option deflate_state * Z) :=
    if deflateStateCheck s then sret (None, Z_STREAM_ERROR)
    else
      do r0 <- zalloc hooks 1 SIZEOF_deflate_state ;
      match r0 with
      | None => sret (None, Z_MEM_ERROR)
      | Some (b0, _) =>
          do rw <- zalloc hooks (wrap32 (ds_w_size s)) 2 ;
          do rp <- zalloc hooks (wrap32 (ds_w_size s)) 2 ;
          do rh <- zalloc hooks (wrap32 (ds_hash_size s)) 2 ;
          do rb <- zalloc hooks (wrap32 (ds_lit_bufsize s)) LIT_BUFS ;
          match rw, rp, rh, rb with
          | Some (bw, _), Some (bp, _), Some (bh, _), Some (bb, _) =>
              let d := set_self_blk s b0 in
              let d := set_window_blk d (Some bw) in
              let d := set_prev_blk d (Some bp) in
              let d := set_head_blk d (Some bh) in
              let d := set_pending_buf_blk d (Some bb) in
              sret (Some d, Z_OK)
          | _, _, _, _ =>
              try_free hooks (option_map fst rb) ;;
              try_free hooks (option_map fst rh) ;;
              try_free hooks (option_map fst rp) ;;
              try_free hooks (option_map fst rw) ;;
              zfree hooks b0 ;;
              sret (None, Z_MEM_ERROR)
          end
      end.
End WithHooks.
