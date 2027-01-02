(** * Bridge.DMatch.MFast4 — group M: pair D14, the symbol a [deflate_fast] trip emits.

    [s5_fast_emit] / [rt_fast_emit]: after the insert and the search, a
    trip tallies a match (then inserts the strings it covers, or skips
    them and re-seeds the hash) or a literal; the flush that a full symbol
    buffer triggers is [s5_flush_step] / [rt_flush_step].  The shape lemmas
    cut each model's trip there.  [m_fast_emit] relates the two emits under
    group D's tally pairs ([DEmitIface]) and the match-start live range
    (group R's [ms_fast_emit]), and returns the RT facts the flush and the
    loop need. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require DeflateState DeflateLz DeflateBlk Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge.DEmit Require Import DEmitIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge.DMatch Require Import DMatchDefs MBasic MLz MFill1 MFast1 MFast2 MFast3.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge.DMatch Require MFill3.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_MFast4 () := KReplay.lz_vm "##l-I47Corelib7Numbers7BinNums1Z00I;9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit6Bridge6DMatch6MBasic2RD3DSt00C56Stdlib6ZArith6BinInt1Z3lebC!tJzC9MIN_MATCH!t1{D;ls_matchlen!w$,4Init9Datatypes4bool!w&~3L!w&$!tM<andb!sD=negb!wf=eq!sa=3fst!uk=prod00C:!ukb4Spec8PngModel5Chunk!xG~!xG'<ls_lookahead!t4|4d_ls!t+|=insert_string!t5|5d_cfg!|q~s_strstartK!z+A1!tS|3NIL!|3=su!|3>snd!{kx;dg_max_dist!un|?setL!#58$!wG$!zj}longest!t:%!t5}!uF,!#7X45Logic2eq!#7R}6DsStep00I!y&rTrees3TSt!#6rt!t%$=tr_tally!z/~!xv$s!z,/!|Gw:dg_sym_en!#8#~_t!#8#|7setD_ls!#<k;6option!{-~:BlockState00!#8J|flush_blockK!#F?>!#8H|>setL!#>I,!zPwA!#7q%lazy!#5W~!#5W'!#<>&!#:q<ad!|'}9df_!#@%$!#;|13Nat!tH$!te;6to_nat!xy@2!sD=8positive03!#?0;3nat!sj/!sE7!z+}9!we$ins!xp};update_ha!t3~9ls_window!#5[~tD_tsK!#=A~tep02!t0~!t0%1!#=Hw<!#=H'lit!#?Uc!u:&8IRelDefl2RT!#?Ti!t$6!#?S0!#:cj4Risk6MsDefs!#S=+!t'x!#Vzu!u42!#QWw!t22!#QUo!t&2!#QSx!t32!#QQp!t'2!#QO-!t1z3NIL!z_z!#PMv!u42!#PKz!y`3!#PIw!t33!#PG/!#:szC!#Kb~!#Kb%C!#ED5!#7iu!#9t/K!#So:!#B$|7df_body!uRk!t/+Fast4=rt_!#Kb$step!t2y<rt_fast_emit".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module SLz := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z.DeflateLz.
Module SBlk := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z.DeflateBlk.
Module STr := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z.Trees.

(* ------------------------------------------------------------------------- *)
(* 1.  Both trips, cut after the search                                      *)
(* ------------------------------------------------------------------------- *)

Definition s5_fast_emit (s : DS.deflate_state) : DS.deflate_state * bool :=
  if Z.leb DS.MIN_MATCH (DS.ds_match_length s) then
    let '(s, bflush) := STr.tr_tally_dist s (wrap32 (DS.ds_strstart s - DS.ds_match_start s))
                                          (DS.ds_match_length s - DS.MIN_MATCH) in
    let s := DS.set_lookahead s (DS.ds_lookahead s - DS.ds_match_length s) in
    let s :=
      if Z.leb (DS.ds_match_length s) (DS.ds_max_lazy_match s) && Z.leb DS.MIN_MATCH (DS.ds_lookahead s)
      then
        let s := DS.set_match_length s (DS.ds_match_length s - 1) in
        let s := SBlk.deflate_fast_insert (Z.to_nat (DS.ds_match_length s)) s in
        DS.set_strstart s (DS.ds_strstart s + 1)
      else
        let s := DS.set_strstart s (DS.ds_strstart s + DS.ds_match_length s) in
        let s := DS.set_match_length s 0 in
        let s := DS.set_ins_h s (arr_get (DS.ds_window s) (DS.ds_strstart s)) in
        DS.set_ins_h s (SLz.update_hash s (DS.ds_ins_h s) (arr_get (DS.ds_window s) (DS.ds_strstart s + 1)))
    in (s, bflush)
  else
    let '(s, bflush) := STr.tr_tally_lit s (arr_get (DS.ds_window s) (DS.ds_strstart s)) in
    let s := DS.set_lookahead s (DS.ds_lookahead s - 1) in
    let s := DS.set_strstart s (DS.ds_strstart s + 1) in
    (s, bflush).

Definition s5_flush_step (s : DS.deflate_state) (bflush : bool) : DS.deflate_state * SBlk.loop_out :=
  if bflush then
    let '(s, r) := SBlk.flush_block s 0 in
    match r with Some bs => (s, SBlk.LRet bs) | None => (s, SBlk.LCont) end
  else (s, SBlk.LCont).

Lemma m_s5_fast_body_shape : forall s flush,
  SBlk.deflate_fast_body s flush
  = match s5_early s flush with
    | (s', Some o) => (s', o)
    | (s', None) => let (s3, bf) := s5_fast_emit (s5_fast_l1 s') in s5_flush_step s3 bf
    end.
Proof.
  intros s flush. unfold SBlk.deflate_fast_body. fold (s5_early s flush).
  destruct (s5_early s flush) as [s' [o|]]; [reflexivity|].
  unfold s5_fast_l1.
  destruct (if Z.leb DS.MIN_MATCH (DS.ds_lookahead s') then SLz.insert_string s' (DS.ds_strstart s')
            else (s', DS.NIL)) as [s0 hh].
  reflexivity.
Qed.

Definition rt_fast_emit (p0 : RD.DSt) : bool * RD.DSt :=
  let g := RD.d_cfg p0 in
  let l1 := RK.df_l1 p0 in
  let s2 := RD.setD_ls l1 p0 in
  if Z.leb RC.MIN_MATCH (RD.ls_matchlen l1) then
    let tt := RT.tr_tally_dist (RD.ls_strstart l1 - RD.ls_matchstart l1)
                               (RD.ls_matchlen l1 - RC.MIN_MATCH) (RC.dg_sym_end g) (RD.d_ts s2) in
    let l2 := RD.setL_lookahead (RD.ls_lookahead l1 - RD.ls_matchlen l1) l1 in
    let l4 :=
      if (Z.leb (RD.ls_matchlen l2) (RC.dg_max_lazy_match g)) && (Z.leb RC.MIN_MATCH (RD.ls_lookahead l2)) then
        let l3 := RD.setL_matchlen (RD.ls_matchlen l2 - 1) l2 in
        let l3b := RD.df_insert (Z.to_nat (RD.ls_matchlen l3) + 1) g (RD.ls_matchlen l3) l3 in
        RD.setL_strstart (RD.ls_strstart l3b + 1) (RD.setL_matchlen 0 l3b)
      else
        let l3 := RD.setL_matchlen 0 (RD.setL_strstart (RD.ls_strstart l2 + RD.ls_matchlen l2) l2) in
        let h0 := RD.ls_window l3 (RD.ls_strstart l3) in
        RD.setL_insh (RD.update_hash g h0 (RD.ls_window l3 (RD.ls_strstart l3 + 1))) l3 in
    (fst tt, RD.setD_ls l4 (RD.setD_ts (snd tt) s2))
  else
    let tt := RT.tr_tally_lit (RD.ls_window l1 (RD.ls_strstart l1)) (RC.dg_sym_end g) (RD.d_ts s2) in
    (fst tt, RD.setD_ls (RD.setL_strstart (RD.ls_strstart l1 + 1)
                          (RD.setL_lookahead (RD.ls_lookahead l1 - 1) l1))
                        (RD.setD_ts (snd tt) s2)).

Definition rt_flush_step (bflush : bool) (s3 : RD.DSt) : RD.DsStep :=
  if bflush then
    match RD.flush_block 0 s3 with
    | (Some bs, s4) => RD.DsRet bs s4
    | (None, s4) => RD.DsCont s4
    end
  else RD.DsCont s3.

Lemma m_rt_df_body_shape : forall flush p0,
  RD.df_body flush p0 = rt_flush_step (fst (rt_fast_emit p0)) (snd (rt_fast_emit p0)).
Proof.
  ltac2:(KReplay.run1z (kr_t_MFast4 ()) [] "##ekp%1p%2p%3p'2g0000S10g000NS11g001mS12g002JS13g003mS14g005RS15g0062S16g007QS17g007oS18g008MS19g008jS1:Q10Q16Q!sW$9GS1;!s7%O2S1<Q!t,$9gS1=g00;FS1>g00<lS1?f0O1O1O2g00>JS1@g00@1S1Af0O1g00APS1BQ!sM'!s/'3g00C5S1C!t2%g00CUS1D!sE'4n010!s#$2!uc%EO3S1FQ1DO2O1!t[%E2S1GQ1Bg00EOS1H!u5'!sQ$IO1Q1F!tc$ElS1JQ!t^%O1O2!s;$GMS1KQ!s[&0g00I6S1L!sL&Q1IQ1FO3S1M!tw$J]S1NQ!v?&0Q1MO3Q1IO2O2Q1I!tx-100S1OO1S1PO2Q15!vi%LDS1Qg00L^S1R!s<$Rf0!s-%!sz$5g00N@S1Sg00O[S1TQ!uM$!sH$6Q17Q18Q19Q!wf-Q!wV$Q1=Q1>Q1?f2!uO%Q1@Q1Af!v?$B!s>+!s/'3Q!w3'Q!w-%2!w-7UO3S1V!w-,!tZ'!v|+!sG$WO1Q1VO2Q!vw%!tN&O2Q!vr-Q!vm%!sm$WQ1VO3S1XO3Q!vh0!s7$W!sa%W!vh3YO1S1Zg00Q>S1[Q1Y!u[%GQ14!s3$S1\Q1=!x=$ReS1]!tY+S1^g00TES1_g00UcS1`Q1Yf2O2S1aO1S1bO4S1cO3Q1;g00WDS1dg00WfS1eO1Q11Q1Rg00YLS1fg00[1S1gQ1`!wX-2Q!|m$[OS1h!t`$>!t`&iQ1\O2Q1YO2S1jO1S1kg00]7S1l!vH-!x+-j!zQ+^^S1mg00`ES1n!{>%`bS1og00bES1pg00b\S1q!uu$N!tD$kg00c<S1rg00cZS1s!t'%jO2S1tO1S1u!}9$d?S1vg00d^S1w!sI%!w_&uQ1tO4S1xO1Q1rQ!sg'NQ1gQ1x!tg&e=S1yg00f`S1z!sa&g00hES1{!sR'mQ!u&$!uF$Q1k!tT&O2S1|!s=$|O1S1}O2Q1{Q1|!sS$}!t@,O2O3Q1|O2!xq01g00ihS1~!yj$5Q1SQ!w{%a!t$$20O2Q1dQ1eQ1Rf1g00kIf0f!#48$lkS21f0O1i201oi212bsn1011!{N$21012100S22i221xi232s4n200112200012!s%%3Q21Q20O1!tg1!}t/Q!}o$nMS23!uS$YQ1ZO2Q1^Q1bO3S24!y}$!tw%!ys'Q1fQ!yi&!vW%Z!wD/!yh%i!s9/Y!|1%!v$-!s~%!v$&5O2Q22!u6<5!u63!uD?!s5%;!s2%O2S26f0Q1C!sB'!#4_%ooS27g011IS28!#4_'g012kS29!#4d229!s{'0Q29O2S2:Q12g014HS2;g015iS2<g017MS2=!|4'g018iS2>g01:NS2?!z6%1;kS2@Q!sM'!s/'!#55&29g01=NS2A!s@'!#5:22BO3S2CQ2A!#5:,2@!#4g%29Q!sG%DO1Q2C!tT$>iS2EQ2!#6g'!s;$@LS2F!#98,1B3S2G!sL&Q2DQ2CO3S2HO3g01CXS2I!#5N+2HO3Q2D!xC$2D!#5N12JO1S2KQ1[Q2J!#5I,!s>%LQ13!tN$E=S2M!#5I+2NQ1_Q1`Q2Jf!y&$OO1S2PO4S2QO3!#4l4!y}'>!s~&RQ2LO2Q2JO2S2SO1S2Tg01FaS2U!#4g23!s\$S!#8A&!~Y+oQ1pQ!#4N-2T!{&-2SO2S2VO1S2WO1Q1vQ!#4:02WQ2VO4S2X!#4:52X!t:%yQ!#40'Q!#4'42SO1Q2T!t;&O2S2Y!s=$YO1S2!}K${Q2YQ1nQ2Z!#4'12Y!#4'2!||,27Q!vb$2O!sS$4!{t2Q!{o$HLS2[!t/$JQ2KO2Q2NQ2PO3S2\!wE&!tt$2K!~H42R!vD/J!~H127Q!sg$!tJ'!tr1S2]!#3d=!#31$1Q2]O3S2^!#3&@^O1i246bflushn01124!t4'O3f0g01ImS2_Q!#@Q&!#35,!v+3Q!~p-Q!~k;!~`$Q2;Q2<Q2=f1!yv&2>Q2?f!~6$@!s>+!s/'!~B,Q!~=%1!~=7`O3S2a!~=>!sG$bO1Q2aO2Q!~8%1!#@Q'!~3-Q!~-%!tP$bQ2aO3S2cO3Q!~%0!s7$b!sa%b!~%3dO1S2e!~%$d!~%/!s>$f!~%$Q!}|%!tO$S2g!}|'df1O2S2hO1S2iO4S2j!}|B!sy$kQ2fO2Q2dO2S2lO1S2mQ!}w%1!}w4l!}wFm!zY/lO2S2nO1S2o!}w3!vA$oQ2nO4S2p!}w7p!}w11!}w9lO1Q2m!t;&O2S2q!s=$qO1S2r!}w&q!|V$r!}w3q!}wAjO3Q2h!|S%S2s!|EGsO3S2t!|EAtO1!|;22Q!|4K!#35$dQ2eO2Q2gQ2iO3S2u!#35/e!#354k!wZ/d!#354u!u`0v!u`GvO3S2w!u`Aw!u`5i251b!s;$501!s;%pB2125Q1Q!uy-!#Fj$!#M%&!#Am+Q!#LY+OO1S2xQ1[!s1$!|6&PQ1=O2Q!#IO$0!|-%y!|-&1Of0O2S2zO1S2{O4S2|!#BF@!|E:!tH%}!tm&OO2S2~O1S30Q!#I#$0!#I#22~!|EE30!wi/~O2S31O1S32!|E30O1Q32Q31O4S33!|E633!|E10!|E9~O1Q30!t;&O2S34Q1BQ34O1S35!|E%34Q1nQ35!|E234!|E=1SQ!vt$2z!s{%6!y7@36!#GLAQ!#GG%OQ2xO2Q2yQ2{O3S37!#GGE2x!{n5!#J^,!x$$O!#GG0!s~$!u1'8!u1A8!#GGS26!#6H&4Q!#;+L0!#;+/0!#;+'0!#;+&0!#;+6!#X_639O3S3:!#;+<!sG%;O1Q3:O!#;+&0!#;+=!zJ$;Q3:O3S3<!#;+1!s7$3;!sa$3;!#;+13=O1S3>O2!#>I>!sK%?Q1[!s1$!~A%3>!#;I-!~A%3@!~A&3=!~A$3AO1S3BO4S3C!#;I@!t1%DQ!tY$3=O2S3EO1S3F!#;I%0!#;I23E!~&FF!y}-3EO2S3GO1S3H!~&8HQ3GO4S3I!~&7I!~&G3EO1Q3F!t;&O2S3J!s=$JO1S3K!~&&J!~&$K!~&3J!#;I?!v]$3AO!#FB9!#:-%3=Q3?O2Q3@Q3BO3S3L!#:--3?!}>43D!v?/=!#:-3!sg$!tE'!#F=13M!#:<E3MO3S3N!}xAN!#:<33e!#9|$g01JGf1f0O2g01Kh!}}+g01MLS3O!}''!t>+!s8&O2O3ei262p0pB0126i275flush!s5$7o").
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  RT's emit, field by field                                             *)
(* ------------------------------------------------------------------------- *)

Lemma rt_dfi_frame : forall m g n l,
  RC.dg_hash_mask g = 32767 -> RC.dg_w_mask g = 32767 ->
  1 <= n -> n < Z.of_nat m -> dfi_frame l (RD.df_insert m g n l) n.
Proof.
  induction m as [|m IH]; intros g n l Hhm Hwm Hn Hm; [lia|].
  cbn [RD.df_insert]. cbv zeta.
  destruct (rt_ins_facts g (RD.ls_strstart (RD.setL_strstart (RD.ls_strstart l + 1) l))
              (RD.setL_strstart (RD.ls_strstart l + 1) l) Hhm Hwm)
    as (_ & _ & _ & _ & Kw & Kss & Kla & Kml & Kpl & Kms & Kpm & Kma & Kbs & Kins & Khw & Kws).
  rt_ls.
  cbn [RD.setL_strstart RD.ls_window RD.ls_strstart RD.ls_lookahead RD.ls_matchlen RD.ls_prevlen
       RD.ls_matchstart RD.ls_prevmatch RD.ls_matchavail RD.ls_blockstart RD.ls_insert RD.ls_highwater
       RD.ls_windowsize] in Kw, Kss, Kla, Kml, Kpl, Kms, Kpm, Kma, Kbs, Kins, Khw, Kws.
  set (l2 := snd (RD.insert_string g (RD.ls_strstart l + 1) (RD.setL_strstart (RD.ls_strstart l + 1) l))) in *.
  destruct (Z.eqb_spec (n - 1) 0) as [E|E].
  - unfold dfi_frame. rewrite Kw, Kss, Kla, Kml, Kpl, Kms, Kpm, Kma, Kbs, Kins, Khw, Kws.
    repeat (split; [reflexivity || lia|]). reflexivity.
  - destruct (IH g (n - 1) l2 Hhm Hwm ltac:(lia) ltac:(lia))
      as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12).
    unfold dfi_frame. rewrite B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12.
    rewrite Kw, Kss, Kla, Kml, Kpl, Kms, Kpm, Kma, Kbs, Kins, Khw, Kws.
    repeat (split; [reflexivity || lia|]). reflexivity.
Qed.

Record emit_facts (p0 t3 : RD.DSt) : Prop := mkEmitFacts {
  ef_frame : rt_frame p0 t3;
  ef_win : RD.ls_window (RD.d_ls t3) = RD.ls_window (RD.d_ls p0);
  ef_hw : RD.ls_highwater (RD.d_ls t3) = RD.ls_highwater (RD.d_ls p0);
  ef_ma : RD.ls_matchavail (RD.d_ls t3) = RD.ls_matchavail (RD.d_ls p0);
  ef_ml : 0 <= RD.ls_matchlen (RD.d_ls t3) < 3;
  ef_pl : RD.ls_prevlen (RD.d_ls t3) = RD.ls_prevlen (RD.d_ls p0);
  ef_sum : RD.ls_strstart (RD.d_ls t3) + RD.ls_lookahead (RD.d_ls t3)
           = RD.ls_strstart (RD.d_ls p0) + RD.ls_lookahead (RD.d_ls p0);
  ef_adv : RD.ls_strstart (RD.d_ls p0) + 1 <= RD.ls_strstart (RD.d_ls t3);
  ef_la : 0 <= RD.ls_lookahead (RD.d_ls t3);
  ef_bs : RD.ls_blockstart (RD.d_ls t3) = RD.ls_blockstart (RD.d_ls p0);
  ef_ms : RD.ls_matchstart (RD.d_ls t3) = RD.ls_matchstart (RD.d_ls p0)
          \/ 1 <= RD.ls_matchstart (RD.d_ls t3) < RD.ls_strstart (RD.d_ls p0);
  ef_ins : RD.ls_insert (RD.d_ls t3) = RD.ls_insert (RD.d_ls p0);
  ef_ws : RD.ls_windowsize (RD.d_ls t3) = RD.ls_windowsize (RD.d_ls p0)
}.

Lemma rt_fast_emit_facts : forall p0,
  mt_inv p0 -> RC.dg_level (RD.d_cfg p0) <= 3 ->
  RD.ls_strstart (RD.d_ls p0) + 262 <= 65536 -> 1 <= RD.ls_lookahead (RD.d_ls p0) ->
  emit_facts p0 (snd (rt_fast_emit p0)).
Proof.
  intros p0 Hm Hlev Hroom Hla1.
  pose proof (m_cfg_facts p0 Hm) as Hc.
  destruct (mt_fast p0 Hm Hlev) as [Hf1 Hf2]. change RC.MIN_MATCH with 3 in Hf1, Hf2.
  pose proof (mt_ml p0 Hm) as Hml.
  destruct (rt_df_l1_facts p0 Hm Hroom) as (Fw & Fss & Fla & Fbs & Fhw & Fma & Fins & Fpl & Fws & Fpm & Fml & Fms).
  unfold rt_fast_emit. cbv zeta. set (l1 := RK.df_l1 p0) in *.
  change RC.MIN_MATCH with 3.
  destruct (Z.leb_spec 3 (RD.ls_matchlen l1)) as [Mt|Lt]; cbn [snd].
  - assert (Hml1 : RD.ls_matchlen l1 <= RD.ls_lookahead (RD.d_ls p0)) by (destruct Fml; lia).
    rt_ls.
    destruct (Z.leb (RD.ls_matchlen l1) (RC.dg_max_lazy_match (RD.d_cfg p0)) && (3 <=? RD.ls_lookahead l1 - RD.ls_matchlen l1)).
    + set (n := RD.ls_matchlen l1 - 1).
      destruct (rt_dfi_frame (Z.to_nat n + 1) (RD.d_cfg p0) n
                  (RD.setL_matchlen n (RD.setL_lookahead (RD.ls_lookahead l1 - RD.ls_matchlen l1) l1))
                  (cf_hash_mask _ Hc) (cf_w_mask _ Hc) ltac:(lia) ltac:(lia))
        as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12).
      rt_ls. constructor; cbn [RD.d_cfg RD.d_wrap RD.d_ls RD.d_strm RD.setD_ls RD.setD_ts]; rt_ls;
        rewrite ?B1, ?B2, ?B3, ?B4, ?B5, ?B6, ?B7, ?B8, ?B9, ?B10, ?B11, ?B12; rt_ls;
        rewrite ?Fw, ?Fss, ?Fla, ?Fbs, ?Fhw, ?Fma, ?Fins, ?Fpl, ?Fws; try reflexivity; try lia.
      all: first [ constructor; reflexivity | exact Fms | destruct Fml; lia ].
    + rt_ls. constructor; cbn [RD.d_cfg RD.d_wrap RD.d_ls RD.d_strm RD.setD_ls RD.setD_ts]; rt_ls;
        rewrite ?Fw, ?Fss, ?Fla, ?Fbs, ?Fhw, ?Fma, ?Fins, ?Fpl, ?Fws; try reflexivity; try lia.
      all: first [ constructor; reflexivity | exact Fms | destruct Fml; lia ].
  - rt_ls. constructor; cbn [RD.d_cfg RD.d_wrap RD.d_ls RD.d_strm RD.setD_ls RD.setD_ts]; rt_ls;
      rewrite ?Fw, ?Fss, ?Fla, ?Fbs, ?Fhw, ?Fma, ?Fins, ?Fpl, ?Fws; try reflexivity; try lia.
    all: first [ constructor; reflexivity | exact Fms | destruct Fml; lia ].
Qed.
