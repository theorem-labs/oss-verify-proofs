(** * BsAsm — ladder (b)+(c): the block walk in selection form, and the
    frozen heads (an earlier development run bodyasm fork).

    bs_blocks mirrors ZReproQ6W.zr_body_blocks GOOD-ONLY: the TYPEDO
    starve dies by BsSupport.bs_typedo_cont (K1); the dispatch BAD dies
    by zr_typedo_sound_plus's refutable arm against dec_blk_strict's
    success (weakened); the stored arm is BsStored's good-only trip;
    the fixed/dyn arms are the leavekill K2/K3 good-only legs (the dyn
    EOB carrier from BsSupport.bs_dec_256); room threads by
    BsSupport.bs_zlen_mono.  bs_close mirrors zr_body_tail good-only.

    TRUST BOUNDARY: pure Gallina, image-independent. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Chunk Bits BwStream ZBitsIn Huff InflateFast Inflate DeflateSpec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import
  ZReproQ6A ZReproQ6B ZReproQ6I ZReproQ6Q ZReproQ6W ZReproL0E W2Stream GtBrAlign.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import Gap7Strict.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import Gap7LeaveKill LkK2 LkK3.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import Gap7Sib Gap7BodySel GtBodySelect.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import BsSupport BsStored.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_BsAsm () := KReplay.lz_vm "#$UvI47Corelib4Init9Datatypes3nat00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel7Inflate6InfCtx!t-|5InfSt00!uT<4lis!sF07Numbers7BinNums1Z!sd?bool00C8!u3b9ZReproL0E<zr_cflush_okC!tF15Peano2ltC!t^;6length!t^kQ6A9br_streamC!why4q_br!u#mW=zr_body_entry!x$25Logic2eq!z/|4Mode00!vKz6h_mode!t+z5s_hdr!xV}stK!w;~0<!}]<6option!~#?prod!~#f:Gap7StrictFdec!|I&_s!s8$_fuel!v}z8ob_slice!x,}obK!#5|>1!zT{o_putK!xJC1K!xJA1C56Stdlib6ZArith6BinInt1Z2l!vSs5Chunk4zlen!v3{q_out!zmd5BsAsm7bs_packI!#9e8!#4}uZBitsIn5br_wf!#6&zo_left!xe<3add!{7@2!sD=8positive!z5/!sK=3!uYz7w_whav!#8^}winC!#<163not!w~{t_san!uJ~tab!}L}re!}Le8W2Stream;br_haligned!}9z7!t1$ve!|5=div!tJ~bits!|QG2!#C6y7InfStep!#C9{8inf_step!t-z:inf_TYPEDOI!wmy2BR!#GU{2OB!w@|4q_i!#<nz6h_las!#5Y{h_wrap!#9+}siz!#6`z7h_flags!t,}check!t,}total!#PG73and!zm|7n_flush!t,r4Base7Z_BLOCK!u1{Z_TREES!#>i78eq_ind_r!#Ho;3nat01!sc86!sc%!wT85False!#O;3!sC%4True00K!sB=!t?99!s{$_ind!t}A2!#P9n>dec_blk!#P6%!u'82eq!#LR=!#Lt&!tepE!te1_weak!#L@s;De!yZ$Spec7!t?&!t1~?!uJ+horte!#\heBsSupport>bs!t$$extract!#\i9x!#3Gs4Bits9read_bits!#CP<eqb!tc9or!tct!w:/=decode_stored!#cC;3app!#?Mq4Huff6lz_sym!uY~ec>!uY'ymbols!t8~Afixed_lit_!#fk$!t;~cB!t;%dis!t<{!wh$:resolve_lz!#4nnL!w[&dynamic_tables!#4|%!};w?!};+_bound!#\a=!#W>=pow!sC<6of_na!u3x@!u3,!#m\%!}_13Nat!#Y&0!}v2!#os$!#<E87f_equalC4!uO&9micromega;ZifyClasses7rew_iff!sMB5mkrel!t79iff_sym!v`34Znat5Nat2Z7inj!t3F6mkapp2!so+5!sn$8PeanoNa!v,+!t7C!sIA6inj_!x{5!sH4e!sH>9is_nonneg!uH69SatDivModCZ_div!sP&!sW'!y~;7div_mo!{$=3mul!zd=modulo!sF<=mod_po!|4C!sM$neg!sM25!uO$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!{&=list01I!vg5:ZM!y<,!tv$!}-$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eK!#Gl4!ul-uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr02!stD3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_s!z%$!sX@=!sX0C!xO<4f!#Jd>!#6+$2!#EVm<bs_zlen_mono!zT@3!sD@1!zTF8!x+I5!xvE!t<G:!sJF2!z|B!z-J1!#8dA;!#:@%_rev!#3LA!t@7!#3L:!tlE5Psatz06!sOK!tLO!}eF3!#M?qtypedo_con!#~Sz!#fX'1!$,4lI<inf_iter_o!#na{8!t2'!u-d7Gap7SibDzr!w7'sound_plus!$&j~0N!w:mB;zr_q6_frame!u'~e0>!t+~e0D!$;IzTblRef!#bv{9t_lencod!wC{!u7'2!u7~enbit!#haz:t_dist!vA~!vA'3!u8~istbit!~u~de0A!$=?m>!#5'+ride!t$n@!t$-ead!#a[fGtBrAlign>br_budget!#C,:!#@g26!sJF5!sJF3!#Nm<to_na!#Q;9Z2Nat2id!v~mQ?zr!$9b$!#Vg'!tG&5Lists4List:!sA%_app!#A$J4!#@T=3Pol!$0z>1Z!#G;7!vb37!$'bdBsS!#d5$bs!#d?%_trip_good!$76i8bs_close!#A/w!#[I4!#us,!#q|<sym!t]d4LkK2Ak2_!#d2%eg!vUi=Q6HuffResidue<zr_blk!#?W$!$O?<!$,r+0!#GBm:bs_dec_256!#e@v8code_for!wRh3?k3_dyn!wP+!#th9x01".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Definition bs_pack (c : InfCtx) (q : InfSt) (X : list Z) (rem : list bool)
  : Prop :=
  exists k q',
    inf_iter k c q = Some q'
    /\ br_stream (q_br q') = rem
    /\ ob_slice (q_ob q') 0 (o_put (q_ob q')) = X
    /\ br_wf (q_br q')
    /\ 0 <= o_put (q_ob q')
    /\ 0 <= o_left (q_ob q')
    /\ o_put (q_ob q') + o_left (q_ob q')
       = o_put (q_ob q) + o_left (q_ob q)
    /\ h_mode (s_hdr (q_st q')) = M_TYPE
    /\ h_last (s_hdr (q_st q')) <> 0
    /\ q_ret q' = q_ret q /\ q_in q' = q_in q /\ q_out q' = q_out q
    /\ h_wrap (s_hdr (q_st q')) = h_wrap (s_hdr (q_st q))
    /\ h_flags (s_hdr (q_st q')) = h_flags (s_hdr (q_st q))
    /\ w_wsize (s_win (q_st q')) = w_wsize (s_win (q_st q))
    /\ w_whave (s_win (q_st q')) = w_whave (s_win (q_st q))
    /\ t_sane (s_tab (q_st q')) = t_sane (s_tab (q_st q))
    /\ W2Stream.br_haligned (q_br q')
    /\ br_have (q_br q') + br_bits (q_br q') / 8 <= 4294967290
    /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q))
    /\ h_total (s_hdr (q_st q')) = h_total (s_hdr (q_st q)).

(** The close: final block exits, non-final recurses (zr_body_tail's
    good-only mirror at the strict fuel). *)
Lemma bs_close : forall (n' f : nat) c q (k13 : nat) q3 X rem,
  (forall q0 (fs0 : nat) X0 rem0,
      (length (br_stream (q_br q0)) < n')%nat ->
      zr_body_entry q0 ->
      h_mode (s_hdr (q_st q0)) = M_TYPE ->
      dec_stream_strict_fuel fs0 (br_stream (q_br q0))
        (ob_slice (q_ob q0) 0 (o_put (q_ob q0))) = Some (X0, rem0) ->
      zlen X0 <= q_out q0 ->
      bs_pack c q0 X0 rem0) ->
  (length (br_stream (q_br q)) <= n')%nat ->
  br_wf (q_br q) ->
  q_out q = o_put (q_ob q) + o_left (q_ob q) ->
  q_out q <= 4294967295 ->
  w_whave (s_win (q_st q)) = 0 ->
  t_sane (s_tab (q_st q)) <> 0 ->
  q_ret q = 0 ->
  br_have (q_br q) + br_bits (q_br q) / 8 <= 4294967290 ->
  inf_iter k13 c q = Some q3 ->
  (length (br_stream (q_br q3)) < length (br_stream (q_br q)))%nat ->
  br_wf (q_br q3) ->
  0 <= o_put (q_ob q3) ->
  0 <= o_left (q_ob q3) ->
  o_put (q_ob q3) + o_left (q_ob q3) = o_put (q_ob q) + o_left (q_ob q) ->
  h_mode (s_hdr (q_st q3)) = M_TYPE ->
  0 <= h_last (s_hdr (q_st q3)) < 2 ->
  q_ret q3 = q_ret q -> q_in q3 = q_in q -> q_out q3 = q_out q ->
  h_wrap (s_hdr (q_st q3)) = h_wrap (s_hdr (q_st q)) ->
  w_wsize (s_win (q_st q3)) = w_wsize (s_win (q_st q)) ->
  w_whave (s_win (q_st q3)) = w_whave (s_win (q_st q)) ->
  t_sane (s_tab (q_st q3)) = t_sane (s_tab (q_st q)) ->
  h_flags (s_hdr (q_st q3)) = h_flags (s_hdr (q_st q)) ->
  h_check (s_hdr (q_st q3)) = h_check (s_hdr (q_st q)) ->
  h_total (s_hdr (q_st q3)) = h_total (s_hdr (q_st q)) ->
  W2Stream.br_haligned (q_br q3) ->
  (if Z.eqb (h_last (s_hdr (q_st q3))) 1
   then X = ob_slice (q_ob q3) 0 (o_put (q_ob q3))
        /\ rem = br_stream (q_br q3)
   else dec_stream_strict_fuel f (br_stream (q_br q3))
          (ob_slice (q_ob q3) 0 (o_put (q_ob q3))) = Some (X, rem)) ->
  zlen X <= q_out q ->
  bs_pack c q X rem.
Proof.
  intros n' f c q k13 q3 X rem IH Hn Hwf0 Htie Hcap Hwh0 Hsn0 Hrt0 Hbud0
         HI13 Hshort Hwf3 Hput3 Hleft3 Hsum3 Hm3 Hlb3 Hret3 Hin3 Hout3
         Hwr3 Hws3 Hwh3 Hsn3 Hfl3 Hck3 Hto3 Hha3 HFIN HX.
  assert (Hbud3 : br_have (q_br q3) + br_bits (q_br q3) / 8 <= 4294967290).
  { pose proof (br_budget_mono (q_br q) (q_br q3) Hwf0 Hwf3
                  ltac:(lia)) as HBM. lia. }
  destruct (Z.eqb_spec (h_last (s_hdr (q_st q3))) 1) as [E|N].
  - destruct HFIN as (HXv & HRv).
    exists k13, q3.
    split. { exact HI13. }
    split. { exact (eq_sym HRv). }
    split. { exact (eq_sym HXv). }
    split. { exact Hwf3. }
    split. { exact Hput3. }
    split. { exact Hleft3. }
    split. { exact Hsum3. }
    split. { exact Hm3. }
    split. { rewrite E. discriminate. }
    split. { exact Hret3. }
    split. { exact Hin3. }
    split. { exact Hout3. }
    split. { exact Hwr3. }
    split. { exact Hfl3. }
    split. { exact Hws3. }
    split. { exact Hwh3. }
    split. { exact Hsn3. }
    split. { exact Hha3. }
    split. { exact Hbud3. }
    split. { exact Hck3. }
    exact Hto3.
  - assert (E0 : h_last (s_hdr (q_st q3)) = 0) by lia.
    cbv iota in HFIN.
    assert (Hentry3 : zr_body_entry q3).
    { split; [exact Hwf3|]. split; [exact Hput3|]. split; [exact Hleft3|].
      split; [rewrite Hout3, Hsum3; exact Htie|].
      split; [rewrite Hout3; exact Hcap|].
      split; [rewrite Hwh3; exact Hwh0|].
      split; [rewrite Hsn3; exact Hsn0|].
      split; [rewrite Hret3; exact Hrt0|].
      split; [exact E0|].
      split; [exact Hha3|].
      exact Hbud3. }
    destruct (IH q3 f X rem ltac:(lia) Hentry3 Hm3 HFIN
                ltac:(rewrite Hout3; exact HX))
      as (k2 & q4 & HI2 & HR2 & HX2 & Hwf4 & Hput4 & Hleft4 & Hsum4
          & Hm4 & Hl4 & Hret4 & Hin4 & Hout4 & Hwr4 & Hfl4 & Hws4
          & Hwh4 & Hsn4 & Hha4 & Hbud4 & Hck4 & Hto4).
    exists (k13 + k2)%nat, q4.
    split. { rewrite (inf_iter_add k13 k2 c q q3 HI13). exact HI2. }
    split. { exact HR2. }
    split. { exact HX2. }
    split. { exact Hwf4. }
    split. { exact Hput4. }
    split. { exact Hleft4. }
    split. { rewrite Hsum4. exact Hsum3. }
    split. { exact Hm4. }
    split. { exact Hl4. }
    split. { rewrite Hret4. exact Hret3. }
    split. { rewrite Hin4. exact Hin3. }
    split. { rewrite Hout4. exact Hout3. }
    split. { rewrite Hwr4. exact Hwr3. }
    split. { rewrite Hfl4. exact Hfl3. }
    split. { rewrite Hws4. exact Hws3. }
    split. { rewrite Hwh4. exact Hwh3. }
    split. { rewrite Hsn4. exact Hsn3. }
    split. { exact Hha4. }
    split. { exact Hbud4. }
    split. { rewrite Hck4. exact Hck3. }
    rewrite Hto4. exact Hto3.
Qed.

(** One block, good-only, parameterised by the TYPEDO source (the two
    entries of the walk share it). *)
Lemma bs_blocks : forall (n' fs : nat) c q qsrc X rem,
  zr_cflush_ok c ->
  (forall q0 (fs0 : nat) X0 rem0,
      (length (br_stream (q_br q0)) < n')%nat ->
      zr_body_entry q0 ->
      h_mode (s_hdr (q_st q0)) = M_TYPE ->
      dec_stream_strict_fuel fs0 (br_stream (q_br q0))
        (ob_slice (q_ob q0) 0 (o_put (q_ob q0))) = Some (X0, rem0) ->
      zlen X0 <= q_out q0 ->
      bs_pack c q0 X0 rem0) ->
  (length (br_stream (q_br q)) <= n')%nat ->
  br_wf (q_br q) ->
  0 <= o_put (q_ob q) ->
  0 <= o_left (q_ob q) ->
  q_out q = o_put (q_ob q) + o_left (q_ob q) ->
  q_out q <= 4294967295 ->
  w_whave (s_win (q_st q)) = 0 ->
  t_sane (s_tab (q_st q)) <> 0 ->
  q_ret q = 0 ->
  W2Stream.br_haligned (q_br q) ->
  br_have (q_br q) + br_bits (q_br q) / 8 <= 4294967290 ->
  dec_stream_strict_fuel fs (br_stream (q_br q))
    (ob_slice (q_ob q) 0 (o_put (q_ob q))) = Some (X, rem) ->
  zlen X <= q_out q ->
  inf_step c q = inf_TYPEDO c qsrc ->
  q_br qsrc = q_br q ->
  q_ob qsrc = q_ob q ->
  q_ret qsrc = q_ret q ->
  q_in qsrc = q_in q ->
  q_out qsrc = q_out q ->
  h_last (s_hdr (q_st qsrc)) = 0 ->
  h_wrap (s_hdr (q_st qsrc)) = h_wrap (s_hdr (q_st q)) ->
  w_wsize (s_win (q_st qsrc)) = w_wsize (s_win (q_st q)) ->
  w_whave (s_win (q_st qsrc)) = w_whave (s_win (q_st q)) ->
  t_sane (s_tab (q_st qsrc)) = t_sane (s_tab (q_st q)) ->
  h_flags (s_hdr (q_st qsrc)) = h_flags (s_hdr (q_st q)) ->
  h_check (s_hdr (q_st qsrc)) = h_check (s_hdr (q_st q)) ->
  h_total (s_hdr (q_st qsrc)) = h_total (s_hdr (q_st q)) ->
  bs_pack c q X rem.
Proof.
  ltac2:(KReplay.run1z (kr_t_BsAsm ()) [] "#6_cp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3p'4g0000S10Q10g000Og001oS11Q11g003NS12g003nS13O1Q!s3$4LS14O1g004lf4O1Q11Q10Q12Q!sJ&Q!sE&6DS15g006\S16Q14g007<S17g008QS18f3O1O1O2f;O2g009mf!s^%;FS19g00;`S1:g00=>S1;g00>\S1<g00@9S1=f5O1O1S1>O1S1?g00AUS1@O3S1AQ!sd$C3S1Bg00CUS1C!tl3O2S1DO1S1Eg00D5S1Ff5Q17Q18f6!s~%Gg00EXS1Hg00G8S1If6!tk$HTS1Jg00I2S1KQ!s=%O1O3O3g00JOS1LQ1Dg00K1S1M!tE3f4f3O4O2!sS$KQS1Ng00KmS1Of5!t+$MGS1Pf7O1!v0$NdS1Qf>f8f6f5O4pB1000!s+;i204rem0pB1120i212X!s2%1i223fs!s3%2i232q!s2%3g00P3S1RQ!we$!uv&!vv&SO2f8!tT$PMS1T!v8-UQ1NQ1JQ!uu%7!x2%!s:%g00QjS1VQ1If8!sT%WO2S1XQ19Q13Q1Pf9!u^$SHS1Y!sh&9!sO%ZQ!s^%!s5&[O2S1\O3!t#$Pf:!s]%eS1]g00TCS1^Q!s%|g00ThS1_!uQ$1S1`!s/%!s$OS1a!s1,bO2!uw%g00UMS1cg00VlS1dQ1=f;!sL%Q1J!y+$XIS1e!sT+XbS1fg00Z@S1gQ1=f<!sz'h!sW$O1!sQ+[]S1if=!sp,]:S1jQ18f>!t-%NQ1Yg00^PS1kQ18f?O1!vs$_oS1lg00`LS1m!s?+Q!w/$akS1nQ!s%&!v-$S1oO1S1pO1S1qO2O2Q1]!sD$^!s+$!ul-r!ul&EQ1FfB!yt&@!sB%sQ1HQ1If@!t}$!xw&!sB&tO3O3Q!|V$Q!|Q6>f=!|Q%!uH$Of?O1Q1PfA!zD%9g00bPS1ug00d1S1vfCfB!{,$eQS1wfCfA!sb%9g00g3S1xQ18fBO1Q18fCO1!sA'hOS1yQ1IfCO1Q1IfD!sA&!{+$ifDO1Q1ifE!s<,g00ikS1zfEO1Q1zfF!sW/PfF!tt%G!sW0kGS1{Q1<Q1=!s@$!xu'!sG+leS1|!sG&H!v<%}O1S1~Q!s=+I!s=$20O1S2!t&/nCS22Q!yy%!sJ&3O1S24Q!s=+J!s=%5!tx/cQ25O1Q1c!sJ&K!x>&!sG+fQ!zG%!s?&!s7,L!st%6O1S27!tW-obS28!t{&!sJ&9O1S2:Q!s=+M!s=%;O1S2<!sa,11AS2=Q!s>%>Q2=!sU&N!sU%?!vj/12`S2@Q2?O1Q2@!sO&O!sO%AO1O3g014?S2BQ!|l,14ZS2CfQO1g0169S2D!|_%!sG&Q!sB+7US2EO!v]$F!sE0RO1Q!s@%fL!s?0SO1Q!su6T!sV,0i242HTpB0124i252_H!s2$5f1f0O2n20010!s#$12!s-%0Q2Fg0194S2GQ!zv%QO1!s0$Tf0O1i261b!sj$6fJQ18fPO1f=O6Q!#7d$P!wu%0!t\$!}J$0!}J&S!vE%H!}J&S!}J/!sB$O3S2I!}J?QfPO4O2S2!z{$QfUfTfRfQO4S2Ki273HDXpB1127fT!tM+g019RS2L!tS&R!tm%!tP$R!tP/!s?$!~qAPfO!#<D&1:1S2M!t0%Q2LQ2HQ!u1%EQ1BQ1Dp-0f0g01:MS2Ng01:jS2Oi281on1011280002!w?&i291e!vo$9S2Pg01;FS2QQ2Jf0O6Q!se$;bS2RQ2Kf0O2i2:1HpB212:!s[$7!w3/g01<AS2Sf0O1!uh&T!uh-T!uh/T!uhE!v{$!uh&<`S2T!sz&U!sz-U!sz/U!sz&2!u}$C!s%$4!s}'O2S2U!#AQ,2VO1S2Wg01>;S2XQ2Wf0!#7s$2WQ!t:+V!t:-V!t:/V!t:'f0O3Q1BQ2V!sb3X!sb-X!sb/X!sb1!v\%!sh%Ef1Q1CQ!tx,Q1Ef0!u@1!sL&4!s-&!v];0f2!zn%YQ1Ff:f!t<$i2;3finn0112;000!},$i2<2p0i2=4acc'!}L$12<!}L%12;12=i2>1pi2?3rem!sF&>!sF'<12?g01>US2ZQ1DO1S2[i2@1x!z'%@!z'$!sW%!t{=WfV!t{%\!|k%[fZfXfWO4S2]!|d%i2A2SD!s2$Af1!vK$!vF1!wC1Z!wC-Z!wC/Z!y;,LQ2Vf0!#;q%!wK$!w@31!w@?!vw%;!vw%!vp1!vb7!vV7!v/=YfX!#>@&Qf]f\fZfYO4!v%%!u{&0!t{$!tn1!v'9^!#5S$^!v-&^!v-/^!v-1Q1M!uz-f1f0!tU'!v@'!v,12!zGG3O4O2Q1Ff=f3!vKI!st=]f\!v7,af`f^f]!v71i2B1l!s1$Bf0!v<Fa!v<%_!v<&a!v</a!v<?!tm$!t,+f2f1O4!vN3!v;$!#5;=!s[$!v;%>f1f2!v;3!s`=`f_!#5u'?7!uB&c!uB%`!uB&c!uB/!sB$O3S2af4f3!tH$6!v&%g01@YS2bQ2`Q2a!ucH4f3O4!#3h$!tP$B<!tP&d!tP%c!tP&d!tP/!sB$O3f5!tO$0O6Q15!#NV$f!w%$6Q14Q2cO2O2g01Cg!sy&e!~&-e!sv/e!sv&6!sx%O6g01EAS2dQ13Q13Q!s/0!u='!s-&!s97B!w|$!#92$3!s='O2S2eO1S2fg01E[S2gQ2SQ2LO!#;&&i!tT$!vS%e!vE$!sb+f3!xM%S2hO3!t-&2fQ!si&!sl%O1S2if!t5$j!sj82!yj%S2kO3S2l!tu'4f:g01G9S2mf3Q1]!#L&$2S2n!wW$GVS2o!sR'3f2Q1JO3S2p!uo'!ya'3!uo,Eg01H0S2qf!w6$!~-=9!{J-!x~&:g01IYS2r!u0$!wq$j!wq/j!z;'sf0O3O3O2i2C7payloadpB012CO2O2Q!u&2!uL&3S2t!u/%g01J6S2u!t^%!s-$!w}0!s:&!x&-vO1S2wg01KSS2xg01M=S2yg01NjS2zf!t'${!w?$v!ud&!sh/!ud2B!ug'O1S2|g01PXS2}f0Q2s!xp%!v-+O2!u[%D4syms!uX$D!uX%!uU1!#Q&'2~O3S30!wf'0!tR&0!zj,!s96!{85!v9=C!sk3O2S3!vI/32O1S33g01R7S34!#^6$LQ32Q1MQ!sP,!y&'!sp-f3f2O4!{R&35O3S36!{U'wQ2x!#3u%3S37!w0?<!sf%8!w3%2|Q!vy$!yd%m!yd/m!yd&39!w<1=O2O3S3:O2O2!w9'i2E2r3!s4$EO2i2F3dst!s5$FO2i2G3li!s5%GO2!s$/i2H2r!sl%HO2i2I2r1!s4$IO2i2J5btyp!#G`$JO2i2K6bfinal!s8$KO2Q!#44`!#3++!#3o+!|R%2Q!#3S&!~j/;Q2nO3!|M&!~DAQ!~?E:!~?5;Q!~:/k!wT/k!wT';!~:'!~/4!}u'!z]72wQ!}7A!t\-!y&'3;!xg1;!|}%!|u1!|[u!{</!{1A=!{1%<!{17n!v[/n!v['=!uH1>!{1%>!{1/!{''!z|'!zu7!zo'!zi'!z`'!zV%Q1QfhfgfefdO4f0!z]pl!z]>=!z]p<!z]5=!z]&39!zB^38O3Q3:!y^~!y^T?!y^%?!y^7p!y^/p!y^'@!y^1@!y^%A!y^k!yFmm!#An=!#9B%!y_5>Q2mf4!#@},3B!ynm=!yn5>!yn'=!yn_<O3Q3>!yn~!ynT@!yn%C!yn7q!yn/q!yn'D!yn1A!yn%E!yniQ1Qflfkfifh!#4F-!yu_o!yu>6!yu;@Q2mf6!yu,!yrm?!yr5@!yr'@!yr_?O3Q3A!yr~!yrTB!yr%F!yr7s!yr/s!yr'G!yr1C!yr%H!yrc!yZdp!yZ>7!yZ/!sf&!#O#83!#O#%3I!sS+14fAQ2mf7!z%6!#J<$3!#p4$!z3a@!z35A!z3'D!z3<!tO+!#N<&!zBDCO3Q3E!zB3!sn'2~!u?,!zL~!zL:C!wB%J!zL7t!zL/t!zL'K!zL1D!zL%L!zLaQ1Qfpfofmfl!#58$!zNWr!zN>9!#N=&M!zQF5!zQ'N!zQ/CQ2mf9!zQ<5!#VB$3O!zTbB!zT5C!zT'G!zTB5!#Uj,3P!zWDFO3Q3H!zW95!zW$S3Q!zZ~!zZBE!wK%R!zZ7v!zZ/v!zZ'S!zZ1F!zZ%T!zZ[!z=Qs!z=>:!#aC&!sf1if2!#<r;!zA&U!zA/DQ2mf:!zA<6!zA&V!zAbC!zA5D!zA'K!zAB6!zA/W!zADJO3Q3L!zA96!zA&X!zA~!zABF!wK%Y!zA7w!zA/w!zA'Z!zA1G!zA%[!zAYQ1Qftfsfqfp!#5m0!zC<u!zC><f4!uE%\!zF5!s>$]!s]88!zI'^!zI/FQ2mf<!zI<8!zI&_!zIbE!zI5F!zI'S!zIB8!zI/`!zIDRO3Q3T!zI98!zI&a!zI~!zIBHO!#[-3!zF%y!zF/y!zF%!zC1IO2O3!z@S!y{>v!y{>=f5!yD%b!y{55O2S3cQ!#<r,14fGQ2mf=!y_<9!y_&d!y_C2!y_AF!y_5G!y_'Z!y_B9!y_/e!y_AxQ2yQ2zf2O3Q3YO3Q3[!yi99!yi&f!yis19Q33Q34f5O1Q35!wM,!yxCI!x#%g!y{7z!y{/z!#5C&h!y~1J!#5C$i!z%QQ1Qfxfwfuft!#5;$!z39x!z3>?f7!u2%j!z358O2Q!#5H,14fJQ2mf@!z0<<!z0&k!z0C5!z0AI!z05J!z0'h!z0B<!z0/l!z0I5O3Q!x'$3i!z09<!z0&m!z0|8!z0RL!#5&:}!z,/}O1O1S3n!#5,2M!#5,T!y339O2Q!#4X,14fKQ2mfA!y3<=!y3&o!y3C6!y3AJ!y35K!#mZ/{!ux/{!}#'p!yNB=!yN/q!yNI6O3!wj?J!wj53p!wO1KO!#mv5!t_'!z2%r!z2|9!z2RM!#30$s!z57~!w;/~!w;'t!ud1N!#5<$u!z8OQ1Qf|f{fyfx!#5:1if;O2Q!#4g,14fNQ2mfD!zB<@!zB&v!zBC9!zBAM!zB5N!#4O&t!z#B@!z#/w!z#I9O3Q!w>$3u!yC9@!yC&x!yC|<!yCRP!#4O9p+01B!yC-!s6&O1S3yO3S3z!yI1Q!#4XR!xz,OQ2mfE!xz<A!xz&{!xzC:!xzAN!xz5O!#4>-p+01@!ug2@!|/'|!yCBA!yC/}!yCI:!#4D@N!#4D5|!w;1O!#4D<A!z#&~!z#|=!z#RQO4O2S40!z&:C!wA2C!wA&41!uj1RO2O3S42!z&MQ1Qp+01A!x?$f}f|!#4N&14fQQ2mfG!z:<D!z:%4!#e^C=!z:AQ!z:5R!z:&41!yqB!#5|+3S44!yqI=O3Q!w0$42!y59D!y5%45!y5|@!y5RT!#46=F!y22F!y2'6!y21U!#43Pg01S`!#HR0!z8+S47fIfAf9O5!u8$NQ1JfI!sZ$UDS48fIg01U`Q2~g01V=S49!$<~+!t++V]S4:!t/5D!t/%;fJfBf:O5!wZ$0g01XBS4<!$@_%BO2!sx+!$@i&4;!vA$4:Q2ifCfGf?f7!se'Q!s`+?O2Q2i!s['!#p[$fR!zj&!$E#$V!zk=U!wP%Q1FfafTfU!$E#K!uP$!v^%!x8&4!x;$!$GP+p+01!$`0$4=!xK,H!xK2H!xK'>!#Ly%!$Dw@0fWO4!$Od$!|o&E!$JqDXfW!u['dfWfX!u[PG!zA%!zm,WQ2b!uX,!$ah$4?!uX,J!uX2!sH$O!$J3JYO4!$O2+9Q14f3Q2mfQ!#4c/!un/4!un=[fZ!#7+$@Q1FfgfZf[!uqPJp+01!#SK$4AO!$h+&\O1Q1Op+01KO1O2i2L4HDX2pB112Li2M4EFIN!s4$Mi2N3SDW!s3$N!$QD/W!yC6G!vi%B!vi,G!vi2G!yC'CO2S4D!voEg01XYS4EfVO4fU!yL02\!ur@Fp+01!#kw$4F!xh8!$gi$4G!t},I!t}2I!xh'S4H!tzEQ4EfXO4!zj%!xl'Q4EQ2mfP!xm,S4I!xp,!xh;ZfY!{X%!uX>!}5&!uX$JO3g01Y9S4K!s~$!tn'!$aY%!s~+0Q!$y/4!sC,f0!$W\2B12BS4Lf[!$b%/!sG$pB0129Q4@Q4A!$OC$9!u5,!v\%3Q!t],3!t]33!t]?!#31$1!t]9Mf]!t]<!vp<\f[!vpDK!~M%4O!$S3'!tZ'\!|=%!#>Q/]p+01L!s:,4!s:/2G!sN'p+01N!t<,!}9$0O!}9'O!}9%O4out!$EF$Og01YVS4N!#8w2JO2S4OQ2iO2S4P!s;&NO2S4Q!tS&3Q1YQ49Q4OO1S4RQ2~O2S4S!s9$QO1S4TO3S4Ug01Z=S4VQ10!sZ$9!#>s$49!sk%O!$jq$0g01Zb!s~&49f1!sI$f0O!$na&0f1f0!z6$[?!$lP$O3i2P1y!u=$P!s+$@S4WQ4PQ4Sg01[bS4X!t&%!tI'3!$nt$\HS4!u0%!s%$1Yg01\hS4ZQ4OQ4RQ2X!tS$RO2Q2iQ2~!s7&!uV%[OBQ4QQ4T!sM'TO2O<f:O4Q4UQ!vf5OO2S4\!#=D+S4]!$~l-p+01Q!~y%^O2S4_!v{3\O1S4`!~//a!s>$_O1S4bO3S4cQ!v{?4WQ4]Q4aQ!v'7Q!u~1Q4ZQ4\Q4`!uR'`!#?N+!tP'!sA&!t^-dOBQ4_Q4b!s\'b!v0$<O4Q4c!v0$!$Y~&`O2S4e!uu3R!uu%fO2S4gO2Q48!t_$eO1S4h!s1$gO1S4!zG$j!ub-5!sB$8g01]KS4kQ4eQ4h!tR'hO2Q4gQ4i!s7'i!tc$\O4Q4j!tc$R!tV3!$q|$4lO2S4mp+01VO2Q1N!t4$mO1S4nQ49!s>%!un$o!tZ-R!v_$Ng01]mS4pQ4mQ4n!tI'nO2!s]$!se,!s@'!su,O<p+01MO4Q4og01^OS4q!vT&bO2S4r!~+&J!t]$rO1O2Q!sH+SO2S4s!sH0s!sH&p+01Y!s@-!s6&!sd-!uw,W!uw%tO2S4u!st0u!t>1RO2S4v!sH0vO1O2g01_4S4wQ1m!sy&Y!sy%xQ1q!vk%1JQ4x!s1+1qO2S4y!s4'l!s_,[!s_%z!sI&{O2!%0y-g01_eS4|!sV,Z!sV%}!t7&!$y%&1q!#Nc%~O1S50!#3f&z!~S%`FS51Q1qQ4{!u3$`cS52Q!tC&O2O3!t<+aCS53!s@'Q48!u3+54!#Ix'Q52!t^,\!t^$55!sL&6!s\%56!t%&!t#,jS57Q!sN&!t#$!u$$2S58Q2B!s7&!t#/]!t#%9!t#&:!vj%5:!s\$!t#-bQS5;Q!sN&Q4~!v/'!w&-!$l$$5<!vR&J!uf-c7S5=Q!sA'!sd+!tW/_!sd%>!sI%5>!sd'Q1lQ!s<'!sY2`O1O1!s@+!#MP'!~S%fg!#6`$5?!#:U$!sW&!s0,O2fM!sX&i!sX%j!sX$!#7{$c]S5@g01d=S5A!#<W$5AO1g01diS5BQ13f!z`%eGS5CQ1!#Cu$eeS5Dg01fIS5E!s;'g4S5Fg01gSS5GQ5Gg01h3S5Hg01hSS5I!t?%i>S5J!vq$_O2S5Kg01iaS5LQ5KO4g01jHS5MO7g01jhQ!t'&Q5HO2S5Ng01kJf0f2!~g$4Q4EO!%1a$4g01l<f0f2O2Q4EO3dg01lh!t5$Jf1O3O4S5Oi2Q4__ffpB212Qi2R8__varmap!s8$Ri2S5__wit!s5$Si2T4__x!#>/$T!sr$Nf0f0!yD$12Tf0!w'&dO1O1i2U7__arith!se$Ui2V2H5!sc$Vi2W2H4!s2$W!%&F5!$~6'X1r!sc$X!s+$3i2Y2H3!s2$Yi2Z2H2!s2$Zi2[2H1!s2$[i2\2H0!s2$\!$~C$i2]6__sat4!s6$]i2^5cstr!so%^i2_!s5$!sr%_i2`!s5$!su%`i2a!s5$!sx%ai2b4cst!td%bi2c3Hn!sA%ci2d7Hshort!s7%di2e3HL!s3%e!s+%f_f1O6i2f2ER!ut$fi2g2EX!s2$gf0O!tD%:!s0,!s@$L!s+$M!s+$N!s+$7!s+$AQ!#J?$!#K[ImGS5P!#K[51FfcfVfWO3Q!#K<,!#J\G5P!#J\55PQ!#JM-FfffYfZO3Q!#Ih%mg!#O}$p!#OT'!#HY$NQ1Of[!}b+J!#8|$!#AA3GO2S5Q!#E%$5!#<m%fKO2S5S!#A+15QO1S5T!~o&U!s9$SO1S5VO3S5W!#A#B5RQ5U!#A#J5QQ5!#CS&5T!#Cz'4[OBQ5SQ5V!sB'VO2O<f7O4Q5W!uT6LO2S5X!#Co,5Y!#<O2!%66$5ZO2S5[!ui3XO1S5\!#B7,5]!s>$[O1S5^O3S5_!unDYQ5]!unLXQ5\!uR'\!#Co54dOBQ5[Q5^!sL'^!ux$9O4Q5_!#C_/]O2S5`!ue3!%8L$5aO2S5b!#C_'5`O1S5c!s1$bO1S5dO2S5e!#C_4Q4kQ5`Q5c!tM'cO2Q5bQ5d!s7'd!t^$YO4Q5e!#CZ8P!tQ%fO2S5gp+01S!#CZ'5gO1S5h!#AJ%S!w9%i!#CZ4Q4pQ5gQ5!#E1&5h!#CU$S!s`,!#CU/S!#CU+JO4Q5i!#An+_O2S5j!#An-5j!#B80PO2S5k!sH0k!#CP,V!#CP1V!#CP9T!um%lO2S5m!st0m!sX'4\!s>,`O2Q!#C<-V!se%n!#=A%!#@k$nO2Q!#C17X!sT%o!#?x%p!#C10Q!#C+-!#E8$5q!#>r%!#Bn&5oQ1YQ!#Bi$5pO2Q52Q!sv&!#Bd+Q53!s;'Q!#BT1!#E6%S5r!#BE%r!#BE/Q57!sI'Q!#B51!#D_%S5s!#A~%s!#A~/Q5;!sI'!#A;+4{!#Ab,Q5=!#DE+!#A]'6Q55!#AF/5!#AF+:Q!#A2-d!#@X$d!#@X%NQ1O!$l1$Op!#Cs%2fJ!sR&fO2Q5?!~2,5@Q!#@y1o?S5t!sA$t!#@3$o]S5u!#V?$2!s;%Q!s6'3!s65BQ13f3O2S5vO4S5wO4O4f1!sH'O4Q!#Ao'20;S5x!#@e+FQ5G!s%$HQ5D!s=9I!t;$KQ5LQ!#An%n!#5@'yO4Q5MO7S5zQ2ZQ5GO1Q!t,X!t#+`!t#%{g020_g021FS5|Q!#Tt&5}!t?&!t<Bg021i!s?4g022M!s<731S5~O5!tr9~!tr'{g023QS60Q!t`%!#8@+61!te&O6!tg,zO8O8O8Q5NQ5OpB212Q!s+$R!s+$S!#C[$i2h4__x!#o&$hi2i4__x!$z6$i!yG,1Nf0f!~^$8!$Y0$2!#>7+3BO!sG$3f4!}w1!s++12T!s+$h!s+$if0fi!ze&a!zo$frO1fFf1fHO6!tj$Ui2j2H6!tT$j!#Dn$!#Db<!sX$!#D]%!s+$W!s+$Y!s+$Z!s+$[!s+$!#DK$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+-!#BzAn0112601020101fTfSfRf5f0O5!sd$L!}\&U!}\+DO1O2Q!%J2&p!#hX&xQ1RQ2SQ2iO1S6!#q]&17f0O1!#t6'6g0248S63Q1RQ!sK+4BO2S64!~p&]Q1^!y9%1S65Q49Q64O1S66O2!#:M862Q65!#:3%65O2S67Q64Q66!s:'6O2O<!#@R5AO2S68!#C$$69!s;&EO2S6:!#@=168O1S6;!|]%6<!s9$:O1S6=O3S6>!#@8B69Q6<!#@8J68Q6;!u1';!#C$06:Q6=!sB'=O2O<f1O4Q6>!uT6FO2S6?!#C$,6@!w6'=O2S6A!uZ3?O1S6B!}W/C!s>$AO1S6DO3S6E!u_D@Q6C!u_L?Q6B!uC'B!#Bq:6AQ6D!sL'D!ui$3O4Q6E!#Bq/WO2S6F!uV'GO2S6G!#Bb'6FO1S6H!s1$GO1S6IO2S6J!#Bb86FQ6H!t>'HO2Q6GQ6I!s7'I!tO$SO4Q6J!#Bb/4?O2S6Kp+01M!#BS'6KO1S6L!#@M%M!vs%M!{+:KQ6L!t5'L!#BS$M!s`,!#BS/M!#BS+DO4Q6M!#B1+YO2S6N!#A;-6N!#A;'O!s>,R!#BD'P!#BD1P!sU'5[!s@+5^!#C=-!v]$O!t20O!s[%!#B4,!#Eb$6P!#B4-6P!#B4:!#dD$6Q!#@-$6R!#B4=Q!#YM+!#B1'6Q!#B1+6R!#B1$!ss&!#B10!s;&Q!#]_:!#dD$6S!tV&T!yZ%6T!#B@3!sI&Q!#]O:!#Ej$6U!so&!#e3%6V!#BO3!sI&!#]J8U!sl%W!vc&!#Bf/!s<'!#]E-!#FC&5n!#Bn/n!#Bn+2Q!#Ef&!#Bv-!xM$8f^!#Bv'!#6w$!#H61!#ce$6XO2O1O2fD!sc&`!sc%a!#]5&!s%%g024cS6YQ5Ag025CS6Zg025oS6[!sD%6XS6\!x'$2O2S6]Q!s?$Q!s:%!#7:$^!s:1!$+1'!s6&LO2S6_O3S6`O3S6aO3g027AS6bO2!#D]&O3!#D_&Q!#DZ,!#DE4!s+/vf!sG+O4!s2;!#DZ$!sc5!s+%BQ13f2O2!spG!s|1!#EL&!#D@X!#BA$JO2S6c!#ER,!%jK$pO1S6d!#44$e!#DAH!t=@g027mS6fQ!#Eb/^!t7$!t4%gQ61O3Q60Q5K!t?fQ!t:%6eQ5}!s}%6g!s}4!v>E65O2Q!#cA%!#EW$!#EJE!#EB$!#E:4!#c0$2!#<9'!%Iw-f!%i?,Y!#EZ%f4O!s]$65f3!#EQJ!}B+f[O2O1Q!#:j$!}T2]!w;%O1f=fDfE!#El&!#E`$!s+$W!#EfM!#E`::!s+$!#EfYO4!tz&FO1frO6!#D4/!u?+F!#3m$h!$8H$28Pp!$&o&Gfffnfe!%d>$dQ1!%~J$9Q1uQ1wp!#`5&H!s]$9jS6i!#|@$i2k2q'!uy$kO2!s`9K!t3$O2Q!s['!sU%!$A#%K!t',!tV$!$A,$!sh1M!sO$!sh-g02;!s_$N!sE$f1Q2G!sU,!s;$LO2!s8$9Q1uf0Q6if2!u#%l1i!tO$lf0Q1v!sk,O2fyO6O4!sY$BQ11O1g02<cS6j!#5v&!sS-!%X;$1f!}B$k!t`$>Cp+0!#I?$Mf2flftfkf1O7!$A^,:Q1;!%o8%2!yj$1g02?aS6l!#6K$!|j$!$1i'5Zf0O2Q2ZQ2VO1S6mO3i2m3acc!z|$mO!%HMJ!$@j$!$`Z/5fO2Q2k!$`540O2S6nQ!$`l61Q1S!#fe%!$C%&Q1{Q1>O1S6of!s>'TQ!&#b'6pQ2Bg02A?S6!#AH$f5!$Dg11!#vV$6r!v?'?g02BVS6sO3!sQ5!$E:'6t!vr-?g02D4S6u!th'g02ERS6vg02G2S6w!%u/%!tc&x!w=$HSS6y!uA-g02J3S6zQ6x!#GO%^Q1oO1S6{O1S6|!sQ+!s}$KTS6}Q!sq&M6S6~!#4>&g02NVS70!sn0!%R^'7!s'$!$D/%O!$Pr/3f1!$Fn$73!uO/P8S74!sV/!s$%!{&$IO2i2n2t!$-:$nO2i2o5last!%sD$oO!$Hu0!z=-!&1#$1Q!z8:a!z8$6mO3!z%e4^!z%4!yw=G!yw7!u$$!&-2$75O1!z$+UQ2BQ!yo%Qf6!ua+!yb,;Q75O1S76Q!ye0!yS/76Q!yN,Q6vQ!yD+!t?&7O1Q!y?0Q6zQ!s<%!y&/Q6}!s<&!xx+Q70!s9%!x^5!xQ+76Q!xL?!xF'!x='!#63%!s'$P!#4=,4f0!xS64!u8%8O1S79!xY;f!xY6!|h,!s\:4^!s\2!tg&Sp+01R!tl+OO4S7:!$Q~%!tg-7!tg%;O1S7<!tg;l!t132R!t4&Vp+01U!t>,!#9&$!$@]&!%v+-!s6&O1O3S7=!t,1Q7=!t-&Q2M!#Yi+!se$x!sO,!#Y^$!t,,W!t,2W!t,'>!t|+0126f0!#iz+p+01B!%hU&!$Bk/!#j?$7!$HU,V!t,2!%w%'!tx+!wH&tQ!t@$2!$Ei%f0!tK,8f0!$I'EgffO4feO4O2S7@fb!to+7@!t:/!soEhfgO4ffO4!t]&BQ2Vp-0f0Q2OQ2N!%|}4!ts$9Q2QQ6m!%|p%Q2RQ2N!$#1$!#}I$p2HN!s2$p!s+/!{q&pi2q4HBAD!s4$q!#B\>0!#|<%!#4o]f!#4oM7Q18!{F'A!#4{57;!#4o,T!sS+!#4x+Rf7!#4x47<!#4p=<!#4p:!tU&B!#4p7B!#4p7B!#4p4B!#4pA<!#4pP!wM]l!wMS8!|J$!#9G:!&?}$7CO1S7D!wY1!sA&E!w\,Sf8!#9V8!se$F!wd>F!wd;!t3&G!wd8G!wd8G!wd5G!wdBF!wdNQ!#7R$!waU!#4~'!#6j$!wmR:!wm@!sD$S7H!|E3:!|E1Uf:!wg9HO1S7I!wg>I!wg;!tH&J!wg8J!wg8J!wg5J!wgBI!wgH!wYT7?O2Q!%NJ,!wME;!wM@!sD$S7KO1f3!wM/!s>&L!wP,Vf;!wP9KO1S7M!wP>M!wP;!t3&N!wP8N!wP8N!wP5N!wPBM!wPF!#?h%Wp!#?m&T!~|$!%Zm>!|>?!$%%$7OO2Q!%Kk,!wrE=!wr@!sD$S7PO1S7Qf5!wu/=!|D1Xf=!wr9!sb$R!wr>R!wr;!tK&S!wr8S!wr8S!wr5S!wrBR!wr@!wNK6XO2Q!%Hi,!w?=2!w?&>!w?@!sD$S7TO1f6!w</>!w<1Yf>!vs+2p!w<-TO1S7U!w<12!w</U!w<;!tH&V!w<8V!w<8V!w<5V!w<830!tM,!w<=!|$&[p+01Z!yr$!|7$!%FnHp!$N$&O2Q!%Ev,!wV=4Q1s!wM<!&PM$7WO1S7Xf8!wP/@!wP1[f@O!#Vc04!#W6$7Y!w]-!so$ZQ!#W95!%kj+3!wl-Z!wl;!tg&[!wl8[!wl8[!wl5[!wl8!t_'2!sS'!tW$!wv7!wMA\!wM'!%YXG!{}&A!{}@!sD$S7\O1S7]f9!wV/A!wV1\fA!w$+3O!wI-!sb$^!wI13P!w:-^!w:;!tK&_!w:8_!w:8_!w:5_!|$9Q!tM,!w05!{x&_p+01^!uT$!{M%!%AS<p!$Rk&O!%AV8;!&ak&!w_,!%OS:!w_&D!w_@!$x2$7`O1S7af<!w_/D!w_1_fD!w>,_!w_-!sb$b!w_2`!w_-b!w_;!tK&c!w_8c!w_8c!w_5c!w_9a!tM,!w_6!v\,c!v\89!v\&E!v\@!sD$S7dO1S7ef=!v\/E!v\1`fE!v;,d!v\-!sb$f!v\2e!v\-f!v\;!tK&g!v\8g!v\8g!v\5g!v\9f!tM,!v\3!{;&cp+01b!uR$!y5$!%;T37!{%;!vy&G!vy;}O1S7hf@!vm/H!vm1cfH!vL,k!vm,!sb%i!vm2l!vm-i!vm;!$~0$7j!vm8j!vm8j!vm5j!vm9m!tM,!vm4!ur/20O1S7kfA!ur/I!ur1dfI!uQ,o!ur,!sb%l!ur2q!ur-l!ur;!$x`$7m!ur8m!ur8m!ur5m!ur9!#Wh'l!ur2!y_&gp+01f!uP$!xI$!%4e'!|w-!&b@%fC!v6/L!v61gfL!um,v!v6-9O1S7n!v62w!v6-n!v6526!v&7!s<%!v&3!s<%!v&0!s9$!v&6x!tA,!v&2!uL+M!uL1hfM!u',{!uL-;O1S7o!uL2}!uL-o!x\;!&e9$7p!x\8p!x\8p!x\5p!uX9~!tM,!uX/!xZ&kp+01j!uN$!wy$!xZ%!un$O!un1kfP!uM+43!un,!x~%!$4o$7qO1S7r!uz144!uz-r!uz;!sg&s!uz8s!uz8s!uz5s!uz845!tM,!uz0!uS+lfQ!t~+!st$fEQ1!&l[&!u]-!$w5$7tO1S7u!#ET6E!#ET7u!ul;!sv&v!ul8v!ul8v!ul5v!#ET=E!#ET/u!uv-!xp&op+01n!u{$!xU$!xp$!v4%nfS!uU2H!v48!$7e$7wO1S7x!v47H!v48x!v4;!sv&y!v48y!v48y!v45y!v4>H!v40x!v4/!#n7,20O!#n7'!#DH1!$Hw$!#<=7N!%oA%7z!#n7'A!sv&1!#n7$]!#lF%!#ED721O!#ED<M!%k|'2M!sf;!$$U$2Q2f!t3%!#n8%!sq3OfG!tu%{!#na1!sO3xfp!sO%|fh!u/+7|Q7z!%/}$2f!#P[+fQ1B!sh$!sb&0!&W90!s>,f0i2r1z!%/}2r12BS7}fr!%/}>!tp4yfqO4O2Q7{!%1u2qfG!ts,3!tn-3!ti53!%1^6!t_%~f{!t_PzfrO4!x1:P!%n,$!%1N'3fzfP!zw'f{f!%/i&!sU&tfJ!x\%13f}!sn$!{G$!#<w'!$yC$80O1f0O3!~2%2:p+029p+027p+026O4i2s6HLast1pB112!&U-$o!ss3!#UF$1f}!tA&!tR&v!vC,!#UW>Q!#Dv%!$6Z$4O2S81!ta+;!tf+!zc$7O4i2t3R2m!t^$ti2u3r1!$3}$u!|'-ifv!vf;!t<&\O!#F4,!{{+ifw!{iERQ2^!tv%2!{jB{fs!sO%3fk!{j+83Q!uW$!{jD7}fu!yVP|ft!yV$82!{73tQ2^!{8=7~f~!t7P}fu!zg<S!w#&_!w#'!zq-}f!$qM'f~fT!zq1wQ2_!zr'p+01A!tw$!#8],0!#Zo$8!$7?$!#9?,!&g+$85O1S86!#9?60!$36,87!#9B+8!$+a;!sy&8!#9B6!s<%!#9B2!s<%!#9B/!s9$!#9B:0!$2A$89!tZ,!#<S22Ap+02@p+02>p+02=O4S8:i2v4HAr!{h%v!#iC%!ud-!vZ&!#<_5b!}^%S8;!vC6!s]&!#<_48;!vC;!sv$S8<!vC8<!vC8<!vC5<!vC=!tb%!#<b,8;!#<b/!sM%yQ!&li&I!vI$!u5/3Q1z!sB%z!sB7P!sB%P!sB7i!sB%i!sB,!s?%!'0:'!&mw$1!s7+!sO'1!$'m$!tq$8:f?!ts,e!ts+@!ts4f!ts+A!ts4f!ts+!sB3i!sB%i!sB,!ts2f!ts6A!ts2!tU/g!tU+B!tU4g!tU+!sB3i!sB%i!sB,!tU2g!z9'=!tX0B!tX/!{[&Ep+02D!sD$!t{%!#PV,zfi!tn+D!tn4j!tn+E!tn4j!tn+E!tn7j!vE6E!tk0!t7/k!t7+F!t74k!t7+F!t77k!u}%>O1S8?!t=0F!t=,!v$&!y@$H!sB$!t^%!v$-P!&gH$!tS$H!tS4n!tS+I!tS7n!ud6I!tM-!sq/o!sq+J!sq7o!sq6J!sq'!u>&Mp+02L!s@$!t8%!u>-i!&T,$!t/$L!t/7r!t/6M!t/+2M!|i%p+02NO1!s3$!||'t!#@k$!#=8%=!sL&OO1p+02:!#:3%!sP$sO1!sD,!s|&3!y}&OO1!s3$!z?'u!s|-rf:!sL&P!s|%9!#;1&Q1z!&H<$!sD'!s|,P!s8&!s|-Pfv!s|07!sL&Q!s|4Pfu!xe+Q!s|/i!s8&!s|-ifw!s|04!sL&R!s|%<!s|,i!&B\$!sD'!s|+!w:/!'6r$!t--!wh+xO!{9$@!t;2!sc/!$a%$8AO1S8!~4$8!tK+!sm+!&<_$1Q8BO3g02QVp+02U!sd$fxfwO4!zU-!'@x&!tI&CO1!s:+!t=-DO1S8E!|%0cQ8@O1S8F!s1$!t^$G!sG0!'@I&!&-[$1S8H!s:+!t$+O1S8!&R:,3Q28Q!tR$28Q!tC%J!sD0=!sD&=!sD&K!{L,@!sA$S8L!s1$!sD$M!#;Q7!uj,y!tO%N!uj2!#R\$8OO1S8P!uj2!w#%y!u2'Q!s:+!s_-RO1S8S!v&8!s_+T!v&0T!s='U!v&3N!v&&!t[$V!v&3N!v&&!sD$W!v&0NO1S8X!s1$!sD$YO!#\h12Wp+02!y1$T!wV%!#3R,!v@'{!te%Z!v@2!$BA$8[!#6+1!v='|!uE'\!v=0!%,7$8]O1S8^!v=8!s_+_!v=0W!s='`!v=2!ts%!s\$S8a!vI%!ts+!t=&bO1S8c!vX3a!vX&!sD$d!vX0!sA$@!sA&eO3!yW6!u_'!&14$8fO1S8g!ub0!$-C$8hO1S8i!ub8}!uK'j!ub0X!s='k!ub8!t@&lO1S8m!ue0!t@&nO1S8o!ue3!sV$p!s1$!sG$q!uh0!sD$r!s1$!sD$s!#Gc1[p+02Z!t3$!vw%!y@-!uj,!%{z%1S8t!v%0!';>$1!u{7p+01!#Ay%S8u!u~0!#Rh%S8v!u~7!s_+S8w!xe2!%Pk$8xO1S8y!u~3w!xe&!sD$z!u{0w!xe&!sA${!#CX5!u&-!#BK%S8|!u&0\!s='}!u&;!&%~$8~O1S90!u,0!#VE$9!s'$2!u,3!sV$!s1$!sG%4!u00!sD$5Q2@!sD&6!#D3/_p+02^!t1$!v=%!x'-!uI-!#{[$1!uF0^!x$5!uC/!#vm$97!wG2!$Z3$98O1S99!u@2!sS%=Q!sD%:!u=/!sA%@!sA&;!#DZ2!tG/!$eI$9<!tG2`!s=%=O1S9>!tG3<!tG&!sD$?!tG0<!tG&!sA$@!#Dd,cp+02b!t%$!uO%!vY,!t]/!%tf$!tZ1!#O7$9!#K'1!'Sk&p!%mJ'9B!tf%!s_+!#S5$9CO1S9D!tu0B!tu&!sA$E!#E40!t#/!%t5$9F!t#2!';e$9GO1S9H!t#0F!t#&!sA$I!#EB'gp+02f!sa$!tg%!ut-!t=-L!ut'!t:-f!yO+!t4+!sV+!#EH%!s:/2g!tj%JO1S9KO!#Bh'!#9h,h!sH%LO1S9!sC%9!sI2!%Eh$!#Ap/A!si0i!si%NO1S9Op+02O!#C=+!sm-N!tn&9O!tW,!#4|,!'<b$!#DK-!#5X,P!tQ4>!sc0!#M2%S9Pp+02N!tN,!sj-!u=&Q9P!tN,!}J-j!tN4!}{-Q!tN4;!sc0k!tN'Q!tN2!sj-!u:&Q9Q!tN+!{?/!#N4$9RO1S9S!tT,!{v/!%%T$9T!tW08!sl0l!sI%UO1S9V!tZ1!sp/!uF&Q9V!tZ,=Q!s]%W!tK-!zM-!#F/$9X!tK05!z\0m!sI%YO1S9Z!tK2=Q9TO1Q9Z!t?,@Q9Y!#H|/!{3-T!w745!{?0!#P,%S9[!t62@Q9XO1Q9[O3!%9S-2oO!#oW$j!%Vk$0126p+02`!sE&n!#K7$[O6Q1j!s:,O1g02S0p+03!sF$op!$`[%!#Ck$N!ty$f0O7!s\+!$Pd$!#h2,p+01l!#h5+!%Tp&0O2S9\!$uJ13!#oH%!$@5%BQ!%;$$!sK$!sn$O2S9!%op23!v$$O2S9^O!%38&9]O1S9_!s1$^O1S9`!%;<:9]Q9_!%2t%9_O2Q9^Q9!%o1&9`!%;9'!$wH530!tG'aO!%+\,9aO1S9bO2S9c!%<X>67Q9aQ9!%og&9b!%4:&ZO4Q9c!%:%4p+01mO2S9d!%+F$9e!s>+2!tU$f!#5n'!%:%$9dO1S9!%dP%9h!s9$fO1S9iO3S9j!%9|B9eQ9h!%9|J9dQ9g!uA'gO!%<]/9fQ9!%pa&9i!u]']O4Q9j!u]822O2S9k!%-i+S9l!wC3!'y|%S9m!ul3kO1S9n!%<o,9o!s>$mO1S9pO3S9q!uqDlQ9o!uqLkQ9!%qm&9nO!%<o99mQ9p!sL'pO2S9r!u~%_O4Q9q!%<u-p+02CO2S9s!uk34!uk't!%=+'9sO1S9u!s1$tO1S9vO2S9w!%=+89sQ9u!tS'uO2Q9tQ9v!s7'v!wa&2?O4Q9w!%Xk735!tQ'xp+038!}%,xO1S9y!%;D$38!sJ%z!}':xQ9y!tD'yO2!sX$!s`,!%=;-!sp%!te%oO4Q9z!%</'p+02EO2S9{O!%<2,9{O!%X,-p+026O2S9|!sK0|!sK43O2S9}!sK0}!sK&p+03<O!%=u/3<!sg0!v=,:!v='~O1S:0!st-~!s>$:1Q:0Q:1!%={-!ss$1S:2!%={-:2!%={93!$PM$:3!%;Z$:!%N81!%={-3!$V@$!%={0:3!%={+:4!%={$!ss&O!%={/!s;&!%={:3?!tV%!%t\%:!%t\%:6!%={3!sI&!%={:3!$N$$:7!so&!yj&:8!%={3!sI&!%={73!#Nu$:9!%={6:9!%={4!s_+!#MR$::!sI%::O!%>2,!s<'!sY2!&Bo$:;!%>A3p+02K!v#$!s0$!%>G'!%3n&p+02@O2!#3w%!yQ1!#iC$2O1!{w$21!sx,M!sx+N!%>\0Q6YQ5AQ6ZQ6aQ!%=FF!s+/w!%<8;2!s2-!%Zh5!%9j]!%:~+!s%+!%Q\':!+%\%O2S:=!%;8+y!%;8l5K!%;8':=!s}4z!%:\[!#9t%!'Z},!%:R11!%:R$3O3Q1Nf2!%:Q5!%:K<p+02HO2S:>O1S:?!yO6I!yO'!sZ0DO2O1fEfF!%W%%!%:asi2w!%vh$!t-%wi2x5cstr!%vw$x!s+$!%:zSi2y4H3b!tU%yO4Q7?fcO6!#:#+7?O2Q9^O2g02TL!ux&2O1!s0%1W!#FG$kfvf0O5!|Q$YQ1k!sD,O1Q1l!%I4&O2S:@!sH/!#EX$!#3^/2!#6B'O2O2!#;[/7OO2S:AQ9m!~D+:AO1S:B!#=y$:C!#;F8:AQ:!%Ta&:BO2!#>[%9r!%W/%:C!#EJ+!t&'65!sz&D!#E'B!sr+!#BD&:D!#BD80O2S:E!#D{$:F!s>,4O2S:G!#B51:EO1S:H!#D{$:I!s9$GO1S:JO3S:K!#B0B:FQ:I!#B0J:EQ:!%V;&:H!#D{0:GQ:J!sB'J!#D{&`O4Q:K!u]95O2S:L!#D{,:M!|P36!#3~&N!ul3LO1S:O!#D{,:P!s>$NO1S:QO3S:R!uqDMQ:P!uqLLQ:O!uU'O!#D{::NQ:Q!sL'Q!u{'bO4Q:R!#Dx2FO2S:S!uh3!+=W%S:T!#Dx':SO1S:U!s1$TO1S:VO2S:W!#Dx8:SQ:U!tP'UO2Q:TQ:!%{<&:V!#C9&BO4Q:W!#Dx88!tQ'Xp+0!'^=$!|Q%XO1S:Y!#BG%;!sJ%Z!|X:XQ:Y!tD'Y!#Dx$;!s`,!#Dx/!sp$!te$32O4Q:ZQ4qQ:>!#C_':?O2!#B{&!#DG,:O2S:[!#DG-:[!#DG,?!#DG1?O!#E028O2S:\!sg0\O!#Dl8=!v1']!sU0]!sU9!&0I$O2S:^!sU0^!sU%!%\4,e!#<O$_!#@>%!ue%_!#E791!#^t$:`!#CO/!#E4&w!#B''!sm&9!sm2!#AL%!#El4!sw&!#E`+!t?+!#_k$:a!#Eo+1lQ:a!sn&Q52!s3,!#Ew/!s;%!%\t;!#`#$:b!sL$S:c!#Ew%c!tn0Q57Q!sI&!%\t;j!so%d!so&e!#Ew%e!#Ew4!sI%!%\t8!#]x$:f!v\&!#Ew0f!s_2!tM/!#]k$:g!sI%:g!#Ew/!s<&!sY2m!#:S'!{f$!#J1,IO!#J14!sC+!#fa$:h!wO1h!wO/h!wO7h!wO@3K!s}%i!v^&j!wO&j!wO5i!wO@3!'yS$:k!so&l!wO&l!wO5k!wO=3!$YL$:m!wO8m!wO=3!&0Y$:!%a>%:!%aT/:n!wO73O!wO0!#JE-W!#IK'W!#JE'!#?p,26O1O1f9O2Q1r!#J0$=!sc,Y!sc+Z!sc$p-0!s%2Q!#9['1!#JH1!%aB062O1S:oO2S:pQ6`O3Q6bO2S:q!sX&!s/e!#KY'!s$3!#KiD!%a<,5O2f5!#KR+S:r!s51s!s5/!&$F+!sb$4O2S:t!sG/!%bU4v!sf05!%b&k!#K@+yO3S:uQ5L!#Lz/6{O2!#M,+7!yw$vO2S:wO3S:x!&#YKUfS:y!sB:VJS:z!%d5U!td'!%ct%:{Q60Q6c!&&V&:|g02VnS:}!sk7f7O6O7Q!tc9Q!t^W!tN&!&$~&S:~Q!tI:8!tI%!t2\!&'q'S;0!t2;9O6O7O7!#QOD!uxQ:|!t?;:!vnV!vA=;!vA?!ul=<!ulK!w+AxQ5L!%k,&rO2S;1!%hOO!|U%!s[+!%hG$!#TkNi2z4__x!&Js$zi2{4__x!&K5${i2|4__p!#p4$|i2}4__p!#nP$}i2~4__p!#qK$~i304__p!sl$30i314__p!sl$31i324__p6!s4$!#7FE1NQ1Y!&08%1Y!#Uz$!$N}'3O!%XA,3P!%JT$BQ3Qf8!#QM%!sA&V!%AP,3W!%=3$BQ3Xf<!sN&!t5%5!su$!+ZJ$!s7$4f5!#9_&!#W>0!#WJ=!s+$z!s+${!s+$|!s+$}!s+$~pB113!s\$31!s+$2f!+2$v33Q34p!$:I$!&}tNp+02h!$[c%1!&}w43YO!%TI/3YO1O!'Nb2p+02iO!$R6%!y$$!&}w=!u9=!'%],p+02QO3!u-Be!u->!%VQ13!%VQ%S;2!u14fO2S;!''n+D!tr+!}'$!s-'!$+9%EQ2qp!$EV&!',,;!tl2!t;/!',3%;2!',32!sO$!$Wi+p+02!%H[$;4O1S;5Q74!$-i+:Q;5Q6uO3S;!'T3&!$WU,!sb-!%`X7;!%`X7;!%`X4;!%`X2!tK-sO3p+02Xf6!#[|+UO1O1f=!#CC+!tT$fRp!&}3%2Cp+03EO?pB212Ui333H10!~y$3i342H9!s2$4!#_}11!&X+,352!&VU$35i362q2!s2$6i372H8!s2$7i382H7!s2$!s8$2j!s+$V!s+$!&:x$!#`gH39!#`g$6!sr$9i3:!s6%!t&%:i3;5cstr5!s5$;!s[$!#`}Y!s+$yi3<6HlenT!uW%<i3=3HBM!s3$=Q1NQ:@!#4[$2G!$Or'3!z7$!#Q-'K!$q-$!yk$!wH$k!%_:%XO1fSO6!sN+!s=,O1!sx24!sx0V!sx;YO1fT!sx,V!s=,!sx+!$Oj%35O!$'f+f0Q!+oc&p!%A8&!sd,!%AG%!$'u&!tf05O!$RT'!t#'6O1!st%!%c6$!tz&S;8!sg&!u#0ZO1fUO6!sa%!s4$S!$P},!s:&!tk0Z!tk1Z!tk'!uS06!uS&Nf0Q1b!vH&r!tG&P!uK&!vH+!s7'!sQ$!sn'!$3e+!#]#%1S;!te$8!#=0$rS;:!sw&!$48,!$@]&;;f!$R@+;;!$d?$!t$&!$3?+!#\V%1S;<!s@$eQ84!$/%%!t{'!$3l,]!sS'=!t&%!&lB&;!'PS$O1!t/'ip+039O1Q!tp+ip!%=h$fV!v|,!s:'!tj,!xC':!xC,!#6D&Hf0!{2-!'CK+3;O!#7{0!%Tl$3!xZ'Q2X!sk-!t-/!sZ-!#z7$3S;>O2!xE&_O1fZO6!tR1!sB,!|>0!$lZ$3Q;>O3!$gz12>!uT&!#93C7O!#93BK!#937L!'FT1!#||$!uS-<!uS'?!'?a@!t|&!$ix+!#=&I7!#=&CK!#=&4;?!#<a3L!#>l$!#<^&O2!th2!+#>v!#A[-:!#A[TNO4O2S;@!#?V9?!wP2?O!#A^8OO2O3S;!+<cK!$Cr$3!}w$<!z~$!|~%4p+01i!vU0?!z=K8!z=DL!z=8M!z=3=!uk2=!z='B!z=7!ty-@!tyK9!tyDM!ty8N!ty3>!ty2>!ty'C!#Bf4!w8$?!sL$!w=+;O4S;D!$H/&p+02B!u:K<!u:DP!u:8Q!u:3A!u:2A!u:'E!u:4!tdE=!tdDQ!td8R!td3!'VI1!$+u$O3S;F!td1!vv&C!sJ$p+03@!w,$!%Xz'!tr6?!trDS!tr8T!tr3D!tr2D!tr'!+,k'!tI3@!tI?!t3%!tI8U!tI3E!tI2!$-\$3f1!#a0$!v2$Gp+03F!tg$!vA$!$O0'!t\'B!t\?!zL$V!t\8X!t\3!'Ha13!'Ha%f4!t\$!#8p1L!$|I6p+01!$G\&;H!$|L82L!$|L6;H!$|L9!sy+S;I!#Ku7I!#Ku7I!#Ku4I!$|O?2L!$|O-;H!$|O'!wM&Kp+03J!v5$!w\$O4fz!sf0M!v/;!$ry%S;J!v/+!s]-N!s]$S;K!s`520!s`'L!s`$S;M!t[&Mp+03L!t`+IO4S;N!#4--P!s|&O!s|6!&4X%S;P!s|$!$Je02J!s3'Q!yz'!#Gd$!yw;<p!$YS$!#He'Hf7!#v{'2!&0?$;Qp!&'w+!sz$Q;!#S&?;p+0!%2{$O!'A9-!zo3P!zo2!%FD$;RO3S;Sf<O3S;T!t&,!#EC$!'Ak%!#I>+3!%D4$;UQ1Of=!#J~,O!tH$!$%]'3Q;SO2S;V!s4%f<O2S;WO2S;!$$C$!t,$!'@g$Q1YQ;UQ!$3/%3f=O2O1S;YO2S;ZO3i3>1npB013>!#GO&YQ49Q;V!$%M$;WO1S;[O2!sA$9!#M,$;Z!#Le/0g02WRQ;RO1S;\!tO,!sp$!tR$;YO2!s\+!t8+;R!s{+Q1Yf0!sM12r!#~K%1YQ;RQ;[!{g$49Q;\O1g02X2Q;R!~y%2O6Q;Vg02XP!wT-;R!s?$49Q;XO1Q4ZQ;VQ;W!s;$!vc&TO2g02Yk!vp%f<O3!#J$+OQ;T!v]&RQ1Of<!#No$]O3ep+02`f7!sR-!s8$O1Q;]!#JT1!yq$!#QY$Of>O1!#Q]1!$&G72!$-\&;^!$#V2Q!s@'_O!$&\&;^O1S;`!s1$_O1S;aO2S;b!$&]8;^Q;!$RK&;`O2Q;_Q;a!s7'!s`$cO<fOO4Q;b!$4B+!t='65!sK&d!$4BA!s}%;c!$,'$;O4Q;d!$1c8NO2S;e!$4B$;f!s>,RO2S;g!#63'!zT&eO1S;h!$4B$;i!s9$gO1S;jO3S;k!$1OB;fQ;i!$1OJ;eQ;!&}d&;hO!$4B/;gQ;j!sB'j!$/b&>O4Q;k!u]9!}e$l!$4B,;m!xJ3T!xJ'n!ul3lO1S;o!$4B,;p!s>$nO1S;qO3S;r!uqDmQ;p!uqLlQ;o!uU'oO!$4B9;nQ;q!sL'q!u{'@O4Q;r!$4B2dO2S;!$R<3!&,g%S;!$R<+;sO1S;u!s1$tO1S;vO2S;!$R<9;sQ;!$R<&;uO2Q;tQ;!$R<&;!$R<'`O4Q;!$R<9V!tQ'xp+03Y!|d,xO1S;!$R<&Y!sJ%!$R<9;xQ;!$R<&;!$R<%Y!s`,!$4B/!sp$!$4B$PO4Q;!$R<0fO2S;!$R</;{O1S;|!$3C7!#^Q%S;!$Q|/;!$Q|&!s},XO2S;~!sK0~O!$5$+!$4&-!s6&!sg2VO2S<0!sg/<0O!$5$8!#^V%S<1!sU01!sU9!%8|%2S<2!sU02O!$5$12!$N@$<!$QY%!sP%<3O!$5$8!%86$!$-+/!$4E&!$T4,!$KL$<4!sy04!sy:3!,02$<!$R\%<6O!$T4<!'EX,!$1%'<5!$0r+<6!$0j$!ss&O!$0j/!s;&!$0j;!$ro$<!$SC%<8!|I%<8!ud0Q57Q!sI&!$0j;!$s#$<!'IZ%<!'IZ%<:!$0j3<!'IU=3!$rl$<!$Rx&!$0j/!s<'!$0j7!$:A$<!'Is%<<!$0j-!s<'!sY2fO!$5;92LO!$5;<!%9Q$S<=!$5;/<=!vO&!wO$=!wO7=!wO@2!$2{$<!'KK$S<?!wO&?!wO5>!wO@2!':`$<@!so&A!wO&A!wO5@!wO=2!#EG$<B!wO8B!wO=2!#EJ$<C!wO&C!wO0C!wO7!%9/$!s@+2!$5;+35O!$4V%35!$5;+!'C=%!#hl%3!+iM%p+02[!s`,7!s`+8!$XB11!$5/>g02ZJS<D!s1%[3!s-&T!#;q&<E!&om,!s%$:oO1S<FO1S<GO1S<HO2O3!$5|%:p!$6,&]Q6`!$4d%6bO2S<I!$6P8<GO2!s7&!tS$Q!t?+<F!t#%^!sk+!sh&!sq+<I!$6&2Q!$5xN7O2f8!$4r,8!sD08!sD1O4f4!$6-;6!$6j0!$6'$v!$5_a!$1t%!$[M-^!w\+JQ5KO3!$5CK\2S<K!tQU!$\l-:vO1S<!#B[$<M!$5//!'5_-!u_V!st%!t:%:<O2S<N!$]Yf:{Q5LQ:w!srhw!&u+,oO2S<O!s}J!w=W<N!v}2S<P!w$aO!ya,<JQ5y!yQ6!':`%!$2yT!s+$z!s+${i3?4__x!$1{$?i3@4__x7!s4$@i3A4__x8!s4$AQ!#4M:19!|`$!$22$!,Mq$3_Q2N!#6S&!sE$9!+CW$Nf9f!$it$f9f7O2Q3d!sP4Q1Yf8f7!#^s$Nf7f8O!$1j>!$1|S3?!s+$@!s+$Af0Q8k!#R/$3CO!'9r%41O!%76/4!#ZU%!#xs$43O1!#Wh'!sA%!#8:'!s5'Of_O1fRfjfwp+02]p+03ap+03fp+03i!$&F&!vy$!#U{$4!$c8@3!$$Z$!$%#$!$%ye!sh$9!s+$!s2%!$%\e!sn$<!v#%26O1fq!#|I%O!+6k$V!sA,O1O2g02\Vp+03Sp+027f>p+02!vC$Np+01WfNfMf3!yk$;Q2d!#O,%2!&w<&!#`W%!&u3$Q6jf1p+03Up+029O!&u$&0O2S<Q!#c=+!#_E&7Q18f0!#>G$Rp+02!%E~&T!s?-S!s\-!xb$HQ1I!#\R$!#^7%!sP'TO3S<!#h02!#p2$!#^a+2!,ra$<VO3f@O3!#dz-1YQ<T!,s/%!sy&WO2S<X!s@$V!vY,!si$!#`$$!#C%&<TO2S<Y!s7-!sa$Z!t+'!%dk,!t%&[O1Q1@O3S<\!tQ-{Q<[O1S<]!%o{'!u&-^O!%Du0i!u}%i!sI'!sB/z!sB%z!sB7P!sB%P!sB7|!tO&_!s1$!t@2!%Si'!u:&`O1S<a!%TO/!ty&b!s}2cQ!sS%c!s1$!sD3!%J3&!#fm&<d!%7^/!w6%!tX18!tv&e!s1$!tv3=!sD&f!s1$!sD3@!sD&g!s1$!sD%!,t|$!uN&h!#j@+!s$?pB!'$3$i3B1kpB013B!#sc%!|3GVp+02:O3Q!|%6!{u%d!s>%!{i4!{K5!$'M1!$:=%<iO3fA!{K1!{4&i!{4,:!{4/!{%%!zv%!zW/!zO%;4!z@>:!z@>:!z@>!sB2!z8%!t83!y|2!uV&j!sK2!yt%!s<3!yc$;7!s<2!yO$!t54!yG$!s<4!y?$!s<&!y3S!y-%!#nu%Up+03Tp+03Rp+03QO4S<kf!yDGXp+02<!yD?f!yDL!$/>12!%+G$<lO3fC!yD8l!yD,<!yDM!#4m'!t-&m!yS><!yS><!yS><!yS7!t83!yS2!t]&n!yS8n!yS7!#48'!sa&o!yb7!tD4!#4'$m!yb7!s<&!ybS!y;>!#a6$p+02=!y;?g!y;L!$-<12!&_k$<pO3fD!y;8p!y;,=!y;V!t-&q!y;>=!y;>=!y;>=!y;8q!y;@!t]&r!y;8r!y;@=!#:M4!y8&q!y88q!y88q!y8V!#3l%Y!#37&3Vp+03UO4S<sf0!yN84p+03[p+02?!yN?i!yNL!$7Q12!%6~$<tO3fF!yN8t!yN,?!yNV!t-&u!yN>?!yN>?!yN>?!yN8u!yN@!t]&v!yN8v!yN@!sa&w!yQ8u!yQ8u!yQ8u!yQPQ!y&45p+03\p+02@O3Q6k!y&4!#I0$!#C2%xp+02!+hs&T!s?-yQ!yB1!#I0$1!y6-!sP'zO3S<{!y`3!+b312!%<o$<|O3fG!#I04z!#I0%!sy&}O2S<~!s@$|!yw,@O!#I04zO2S=0!s7-}O2S=!|9+!#I0,!t%%=2O!#I0%=!tQ/{Q=2O1S=4!z\0!u&%=5!z\41!z\+!&'H41!z\+!sB3Pf!#R_'!sB4|!tO$!s-$!t=2!#I,'!u7&6O!%{L0!ts&!#AX11cQ!sP$1cQ!sA4!#I#&!#5?$!%de0!st&8!tR28!tm%28!tm5=!sA&=!sA5@!sA&@!sA'!#Hv$!u?&9O!{FG!#5k$]!{;'3Zp+03YO4S=!'8V&!{a,7p+03^p+02B!#Qu'3O2S=;!{k:!$1V$=<p+02m!{k/!s?&=!s\-!{k,4!{k/!sP&>O3S=?!{k3!+f]1!#t@%=@O3fJ!{k4=>!{k&!sy&AO2S=B!s@$@!{k,C!{k5=>O2S=C!s7-!sa$D!t+':Q79!{Z&E!t@-{Q78O1S=F!{Z0!tq&G!{Z44!{Z+C!{Z44!{Z+!sB3P!sB%P!sB7|!tO$!{Z$G!{Z:!v%&H!{Z2!ts&I!{Z5H!{Z&I!{Z:4!{Z6!st&J!{Z4!tm$28!tm5=!sA&=!sA5@!sA&@!sA'!{Z%!u?&KO!{ZG2!zi1Sp+0!,g/$BQ6p!sD-!zQ,5!zQ/!'K]$=LO3S=!$K^22!$Cu12!&k<$=NO3fK!zQ5L!zQ&!sy&OO2S=P!s@$N!zQ,D!zQ6LO2S=Q!s7-!sa$R!s7$A!t2,6o!z;0!t[&S!z;45!z;+!&7V2z!sB%!&7r95!z;+!sB3|Q1>!z;&S!z;:!uk&T!z;2!ts&U!z;5T!z;&!sA3f!'Nz%!z2-!sk&V!z24!td$28!td5=!sA&=!sA5@!sA&@!sA'!z2%!u6&W!z0F!#6d$ap+03`!#6C&3]O4S=X!#6d%!zK&7Ap+030!tM%7!#3U'!zK08!zK/!':4$=YO3S=Z!zK3G!zK2!+d%$=[O3fN!zK5YQ1WO2S=\!s4$[!z?,G!z?6YO2S=]!s7$X!sm':Q7F!#5_%^!t%,7D!zB0!tR&_!zB48!zB+!#5s2z!sB%z!sB7P!sB%P!sB7|Q7!&3z%!t=3!zB+!v]&`!zB2!ts&a!zB5`!zB&!sA3f!'=q$!zB/!sk&b!zB47!&44%!td4=!sA&=!sA5@!sA&@!sA'!zB%!u6&c!zBF2!#<k&!#bd$=d!t+'!ys0!#g8&ZO3S=e!yg3!$O&12!&q}$=fO3fO!yg2!y\%f!y\,H!y\51ZO2S=g!s7-[O2S=h!sm'!#E5,!u'&iO!#E5&j!t:-{Q=iO1S=k!z$0!tk&l!z$49!z$+!&Br2z!sB%z!sB7P!sB%P!sB7|!tO$!s-$l!z$:!u7&m!z$2!ts&n!z$5m!z$&!sA3!#<Y&!#fw%!z10!&#U%!z-2!tj$28!tj5=!sA&=!sA5@!sA&@!sA'!z-%!u<&o!z+D!#5H$ep+03dp+03bp+03aO4f0Q!'?c$!z84!#__-!-^l$S=pO3S=q!zD3K!zD2!%@&$=rO3fR!#5,4!#Yq%!sy'sO2S=t!s@$r!z[,K!z[5=pO2S=u!s7-!sa$v!z[6!t%&w!z[+x!z[1wO1S=y!z[0!u&&z!z[4<!z[+K!z[4<!z[+!sB3P!sB%P!sB7|!tO$!s-$z!z[:!u7&{!z[2!ts&|!z[5{!z[&!sA3h!zM0K!zM9!&6U%!t\4=!sA&=!sA5@!sA&@!sA'!zM%!u-&}!zMD!z/7!#`S-!'A=%=~O3S>0!z/3L!z/2!%FB$>1O3fS!z/5~!z/&!sy%>2O2S>!s@$>!#yX,L!z/6~O2S>!$:9,!sa%5!z/,7R!yv%>6!t@,7Q!yn0!ti&!#QJ2!-h-%i!sI'!yn1=!yn+!sB3P!sB%P!sB7|Q7P!yn%!t=3!yn+!uy&8!yn2!ts&!#v]2cQ!sP$1cQ!sA4f!'E9$!ys/L!ys8!ta$28!ta5=!sA&=!sA5@!sA&@!sA'!ys%!u3&:!yqB!#5@$ip+03hp!$%v&eO4S>;!#Cb+!z4,!#a9-!-kw$O3S><!z13N!z12!$@%$>=O3S>>fU!z441!#a`%!'@B%>?O2S>!%dF$!si'!%L6%V!s5/!#<~1tO2S>A!z@-!sm$B!z@-Z!z@&C!z@-X!z@0!$A2$>!#J/2i!-mI$ip!&Tn+!z@-@!z@+!sB3P!sB%P!sB7|Q7W!z@&D!z@:!v,&E!z@2!ts&F!z@5E!z@&F!z@5[!z@2O!z@9W!z@&D!z@5W!z@&D!z@5W!z@&D!z@-!u3&G!z@B!xv0!yn$!%vG$>H!y&&!s5&IO2S>J!y&0P!y&1!&7G$2S>K!y,/>HO2S>L!s7-!sp$M!y,-^!y,&N!y,-!#hY0!$FK$>OO1S>!&RX0ifA!y0+P!y04AO!&Z>1!y0-A!y0+P!y05\!y0&O!y0:!v3&Q!y02!tv&R!y05Q!y0&R!y05_!y02P!y09\!y0&O!y05\!y0&O!y05\!y0&O!y0-!u3&S!y-@!#4H$mp+03lp+03jp+03iO4S>Tf0!yI3C!xx,!s2%O2S>U!yC0R!yC1R!sL'V!yC/!st%!#WZ%S>W!s@-V!s@0!#PE-b!yU&Y!yU-aQ1{!&Yc$>Z!yF2D!yF+!#Wq2z!sB%z!sB7P!sB%P!sB7|Q7`O1Q!&\v0!yA+!#VL$>[!&^6%!y,1!s<$!&]527cO1Q!&\m3!t2%!&\e2!s<%K!xe3!s<$M!x`+!tR&\!x`@!wL2!&#u%S>]!wL3!s@+^!wL-f!wL&_!wL-e!wL$!}l$`!wL2E!wL+T!wL4E!wL+!sB3P!sB%P!sB7|Q7dO1Q!&^X0!wL+!&Oz$>a!}g%8!}X6aO1Q!&^\37gO1Q!&^<3!t7%!&^42!s<%W!wQ3!s<$Y!wQ+!tW&b!wO>!}1$41p+040p+03n!}@$O4S>cf0!wj0!#YS%S>d!wj3!#S7%S>!'K#-i!wj&f!wj-h!wj$bO1S>g!wj2H!wj+W!wj4H!wj+!sB3P!sB%P!sB7~Q1|!t;$!wj8!#R,$>h!wj&]!wj5hO1Q!&`137jO1Q!&_i4}O1Q!&_F3!s<%d!wj2!s<%e!wj+!tW&i!wj>!w52!&&a%S>j!w5-l!w5&k!w5-k!w5$nO1S>l!w52I!w5+X!w54I!w5+!sB3P!sB%P!sB621!w5$!#UZ1!/+:$8h!v|423O1Q!&aK37mO1Q!&a'320O1Q!&`]3!s<%q!v|2!s<%s!v|+!&V_$>m!vz<!{f%5p+044p+042!$K:$4S>n!{f,!w=$!#T$%S>o!w=-n!w=&p!u>-{!'J:$>q!wE$xO1S>r!wE2L!wE+!&ge2z!sB%z!sB7P!sB%P!sB7|!tC$!wJ$x!{Y:!#L;%s!#?-1!&ab$>t!{h5sO!#?-$!sA227Q!&bo1:Q!&bD3!t\$8z!we3!s<${!we+!ta&u!we<!w0,o!w0&v!w01;O1S>wQ1{!&a-$>x!w02M!w0+\!w04M!w0+!sB3P!sB%P!sB7|!tC$Q1|!t@$!w08!$ft$>y!w02!&ce$>z!w05y!w0&!sA3f!'M#$!&dz1<Q!&dL1>Q94!w03;O1Q96!w0+!ta&{!w-:!{m%9p+048p+046!{|$O4S>|!#B`%!'P,$AO!#\$%>}!wN07qO1S>~!wN$8O1S?0!wN2P!wN+!#jo2z!sB%z!sB7P!sB%P!sB7|!tC$!wN$8!wN:!#GI$?1!wN2!$q3$?2!wN4!sP$1cQ!sA4f!'NS$!#G`-!%Kk$!tF18!ta%!&fp3!s<%:!wi2!s<%;!wi+!t|&3!wi:!w50tO1S?4!w5$=O1S?5!w52Q!w5+`!w54Q!w5+!sB3P!sB%P!sB7|!tC$!w5$=!w5:!$l<$?!$,o2!&ha$?!$,o4?!$,o%!sA4f!'Ot$!w5/`!w59tO1Q!&i^3!s<%?!w53!s<$@!w5+!t|&8!w38!{v%=p+04<p+04:!|,$O4S?9!#KX+!'EG&!&}\&?:!wW$!'5k4T!wT+c!wT4T!wT+!sB3P!sB%P!sB7|Q7!#dY%9C!wT:!&|w$?;!wT2!$vy$?<!wT5;!wT&<!wT5y!wT2c!wT9!#d^%!ta4=!sA%9D!wY3!s<$E!wY+!u%&=O!{fAi!+tI$!vo$d!vo4U!vo+!sB3P!sB%P!sB7!&~'&!+eU$?!#~Q%9!$,f:!sM&?!v{2!$z0$?@!v{5?!v{&!sA3!#p3&!%,f$!w+1d!w+8?!#~W%!tj4=!sA%9H!w+2!s<%I!w++!u2&AO!{];Ap+04@p+04>!{l$O4S?B!{],ifW!wE+f!wE4X!wE+g!wE4X!wE+g!wE:!&}W$?!#{T%9J!wE:!sM&D!wE2!&8[$?E!wE5D!wE&E!wE:X!wE6g!wE9!#{Z%!tj4=!sA&=!sA5@!sA%9K!wJ+!u7&F!{N@zfY!vk+!#Gi2P!sB%P!sB7!vk'!+l'$?GO1Q9M!vf8!sH&!$5m2!&;&$?!$5m4?!$5m%?!$5m:Y!vf6h!vf9G!vf&L!vf5G!vf&L!vf5!sA$@!sA'!vk%!u<&J!{5:Ep+04Dp+04B!{D$O4S?K!{5,z!$~`$!w+$j!w+4\!w++k!w+480!ze&R!ze:!#Cw$?L!v}2!&<K$?M!v}5L!v}&M!v}:!%h\%!&tF%!vl-!tY$9S!vg2!s<$2=!to5@!sA&@!sA'!vg%!+'%%!zO<Pf]!v,+l!z3:!,T,$?NO1S?O!v<$U!v<:!sP&PO1S?Q!v?0!&?'$?!#Y/4!sS%S!s1$R!vB:!%jt&?!'8m0l!s='!#YW2!ty%V!&v^%!zE/!s?$WQ9!#Y]2!s?%X!v]$U!v]-]!v]5!zA&Ip+04Hp+04F!zP$O4S?Y!zA,Pf_!vv+n!vv:!#A|%ZO1S?[Q!&}j-o!s@%\!w,:!s_&]O1S?^!w,0!s_&_!w,5!sS$`!s1$_!w,:!#Bo%S?a!w,0!%TT%!w&3!u,$b!s1$!tv3=!sD&c!s1$!sD3@!sD&d!s1$\!w4-`!w46!vU5!%;A$?eO1S?f!vU/!&uh$S?g!vU:!s_&hO1S?i!vU/!s_'j!vU5!sS$k!s1$j!vU:!/b\%S?l!vU/!&wE%!vU4!u,$m!s1$g!vU5!sD$n!s1$g!vU5!sD$o!s1$g!vU-a!vU3!za&Mp+04Lp+04J!zp$O4S?p!za,|Q85!#5D$!v_+2!u&6!v\'!#A?%qO1S?r!v\03!s@%s!v\5!sS$t!s1$s!v\:!#AH%S?!';-/!&v^%!v\3!xo%!tX&vO1S?wQ!'&7,!tX'x!vw5!sS$y!s1$x!vw5!sD$z!s1$x!vw-d!vw4!v55!%>w$?{O1S?|!v50!$IN$?}!v55!sS$~!s1$}!v5:!/Gp$1S@0!v504!v5>!tX%@!s'$2!v50!tX%@3!v54!sS%4!s1$!sD3@!sD&5!s1$3!v5-e!v51!z+&!s'$Pp+04N!z;$O4S@6!z++!'Z50!&^0%!v73!vp%!#@9$@7O1S@8Q;9!v>8!#?h%S@9!v>07!v>>!s~&:O1S@;!v>0!+]S$@<!v>5!sS$=!s1$<!v>5!sD$>!s1$<!v>-h!v>2!uY5!&Uq$@?O1S@@Q!&$V-8!v76!uj'!'6b%S@AQ;<!uY8!s~&BO1S@C!uY0!$BK$@!#~V4!sS%E!s1$!#~Y4!sD%F!s1$!#~\-i!uY/!xo&Up+04Tp+04R!x~$O4S@G!#3u+cQ8>!#AB$!uc+:!uc>!#=s&@!'R}/!&$J%!xO9!#?J$@IO1S@J!ut0!+U'$@K!ut5!sS$L!s1$K!ut5!sD$M!s1$K!ut-l!ut0!u25m!u2'N!u20<!u2>!'6{$@OO1S@P!u20!$8v$@Q!u25!sS$R!s1$Q!u25!sD$S!s1$Q!u2-m!u2,!w~&Yp+04Xp+04V!x5$O4S@!#};,!uK'!'_n&!uH/>!uH>p!u-%UO1S@V!uH0!$j-$@W!uH5!sS$X!s1$W!uH5!sD$Y!s1$W!uH-p!uH-!tU5q!t;%ZO1S@[!tU0!$-`$@\O1S@]!tX3!sV$^!s1$!sG$_!t[3!sG$`!s1$!sG$a!t^+q!t^'!v~&]p+04\p+04Z!w5$O4S@b!v~+!tw+!-xZ$1S@c!tt0B!w%6!/tB&t!sW%dO1S@eQ!'=b,!&~`%@fO1S@g!u13!sV$h!s1$!sG$i!u1+t!u1+!t;5u!sy%jO1S@k!t;0!#~]$@lO1S@m!t;3!sV$n!s1$!sG$o!t;+!-s~'!vD$ap+04`p+04^!vS$O4S@!#@;+!tT+!'`R%S@q!tQ0F!vD5!'^0$!sH+!$R0$@rO1S@!#sS+!-gH&!s\,X!s\0!#wq$@tO1S@u!s\+yO!{o$!u-$ep+04dp+04b!u=$O4S@v!u-,@Q8!y@$w!s}0!'i6,!sw$|O!'@:$^4S@xp+04jp+04Cp+04hp+04gQ4<!%c}&!%s7$2S@yf}!tO7!vf+!z6,[p!z;+p+04WQ2G!$j:,!sw$!t9'3LO3!sB+1!$ja'f!-@U$1f~O!+#y+yQ6jQ@y!tt,O3g02_DS@z!t{0!sG,p!%wC'O6O6!%tn&!%v^$46!$c]+5Q!'B;34!#=U%{O!${\&!s~$!+^k&}O1O1fuO6fqfefa!%sD+!$2`&!&f;%@!$s;+!s8%O!%U1$9!&AY3!t?'}!sW+!s8%O2S@~!&A_64gO!&A_,;8Q!sM+8!%sB+!t++!#]o$A0!t+,!#]3$2O2!tm,p+02HO6Q1YQ3n!#zS%!'^_$2fiO6f]!u^'!$:K+!u^&A!s'$!%X_/f0O2Q48!'~V$!vc'rSA!&@C%p+03nQA!s-$TQA2p+02`O6Q1{!'^H$A4fY!wz&3!#aa$3LO!&E60i!vC'!v<&p+02EQ1if}!&D1%!sc&z!sc7z!sc6GQ1z!sc$Q!sc,P!sc7P!sc6FQ1P!sc$M!sc,|Q!v7%5!sd0!#Lp+!xc&A6!sq01nQ1|!u|$fI!sr+!#FM-!w:&7O1SA8!t%/!sK-!t%'9!tt1DQ22Q8fO1fE!tu,cQ!sr%:!tu0cQ!sc21mQ8gfA!s^,!#=1,!$K%%SA;!sj0!sH,4!#`S'!sv,lQ8jf=!uY,8!vM&<!uJ08Q!v>3kQ8mf9!s^,=!s^&=!s^0=!s^4jQ8pf5!s^,@!s^&>!s^0@!s^4iQ8rf1O6f0!s`&!{P%14p-0Q2mf!+0]+2SA?!#8+&!$L:$p+04fQ3tO3!s;'!#4-%e!#3Q%~!vV%@O3O2SAA!sL$EQ1Fp+04DQA@!sb&!-E|<4f!su$O4O2SABO3SACn!%PE&2!%PA$!}0%D!}00DQ2M!%oH$48Q14!uD%f0QAAQ!sg8!#5u$!-OJ&@{!$N?'4hO1Q1JQ@}!&A@&!-UIB!tB$O!tI$7!&5$,!-UODp!$#I'O!-UU$p!#et&8!sA$!-RkN4g!vZ$!&FH,!,4//4jO1O!&JA+4!/o4-!sE+!ugJ2p+04:!ug%!/md-!-Ua$p!#9N$!yX'O!yo&f4!y_5jQ41!y_4iQ47!tW%!yP-HQ47!sS&!uy>j!sf$!yP%E!v[$!xd0112M!s+$!-UA/!w5$!xx,!vO+g!vO1g!vO%A0!{?%F!vFEQ!x9%7!vG%6!y01!u<>8!s\&O2QAB!x:8i!ti1i!x:2i!x:'SAG!tuL!&Hl$!zH%!x>'!-U3$p+041!~q/HO3f2!u?F;p!y>%O!-QL?4!#;>%!tF%!-U6C!#_y$<!-S#Sp!$$H&;!vx%E!+Az1!u#+i!-U,F!#aT$>!tTX=!tY$!v5Dkp!}M$!-T[4!sj+k!|J,!s=&>p+04l!|a4!s='g02`\SAI!s\2nQ4C!sZ4mQ4BO!&<s'!sP&@!tw,9!v+/>O3SAJi3C1XpB013CQ2!&;c:50!zl15!#fh$3SAKp+01]O3SA!&Q3'QAJ!vo$O!sv=3!,D41!&,_%3SAM!sv&!u&6!tb31!tb2!#=q&+01^O3SAN!'eb'B!tX/AK!t&7A!&O-%f0!sf&!sa,!&[1+ALO2Q!tq%fO6Q4CfvO6p!$#M%1X!s2%n!xh$!&A>/4?!s3'!wv-f0Q4=!t4&?g02a7SAO!sN+!#x4$?f~!~@%mf0O6O!&`1$f!s+$!-?492!-?4D!#5]G5Pp!#5];!#>U$!sF$p+048O3!#5J-!#4mG!t,%!#4m75PQAHO!&C0'!v`&:!v`0!#9X'f0!#9W$AE!xY7!yG%;S!wd%!yj1!si+p+04;f0!sk0SAP!sn/!#7['k!z114!/yl&AQ!t&>!yo/YO3!t|2!}a0;QAPf2!u-&AQ!u-&p+01SO6!u?&aO6Q3z!%iA$!#9R%!+#3%ARfyO6!xl;!-$~0p!$If/3p+03VO4!#9/$3!'ea,!s?%6!#M3,!#M'$p+04UOVi3D4Hha!uD$3Di3E4Hto!s4%E!,ImBi3F4Hck!sT%F!sTEG4Hfl!sT%G!sTEH4Hsn!sT%H!sTEI4Hwh!sT%I!sT+1!sT;J4Hws!sT%J!sTEK4Hw!0+'$3K!sTEL5Hout!sU%L!sUEM4Hi!u]&M!sTEN5Hre!t'&N!sUEO3H!w7&O!sSEP3Hm!sS%P!sSEQ6Hlef!tX&Q!sVER5Hp!v4'R!sUES5Hsu!t\&S!sUET4HS!u_&T!sTEU4Hwf!sT%U!sTEV3HS!sS%V!sSEW3HI!sS%W!sSEX2q!sR%X!sR7!0K|$!sR'Y2k1!sR$Y!sR?2129i3Z6Hroom1pB213Zi3[2LS!s2$[i3\3HDs!s3$\i3]3Hm!s|%]i3^3H!,co$3^!t1+!,UF?!&Zf0M!&Zf7J!&Zf=!$'~$A!,@X7A!,@X7A!,@X4AS!&Zf@M!&Zf/J!&Zf+!u52N!u58L!u5=!&Z,$SAT!u58T!u58T!u55T!u54SAU!th2!u8/L!u8&SAVQ;N!,bu+!sQ$O!u;7!&[3-!#B@$1SAW!uO>!sI&X!uO8X!uO8X!uO5X!uO6Y!t|0!-z\+3SAZ!u#9!$'c%SA[!u#>!sK$SA\!u#8\!u#8\!u#5\!u#2SA]!$r0%Op!&#$%!#g-$KO4SA^!#jM&p+02R!u@/_!u@95!u@'`!u@>!%Ey$Aa!u@8a!u@8a!u@5a!'0X22!+f|%!-aK$8!#?6$JSAbf1Q1JfA!&Y=+J!yX/M!s9'3Q13!,bP,Q2Nn0112r0003!'0F'!~|'9SAcQ2!/,p'!,b_,!vl%Tp!&'#%3!s5$PO!+,p$Ad!#G$+3^!sp$5!#4<11!#4<>!{m0!|@-AW!|@+e!z=22~O3SA!,73&A[!sO$SAgQ!xL3!sO%h!sO'`!'5v%!vt19!vt'i!vt6!&zD$!vo'!v?%2~!v:'!urF!#70=n21!#Yi'!vA$!s'$!sF/!vX+!sF-i3_4HOUT!t6$_!s+$\!t<C!s+$C!sL7!#:K0`3HT!s3$3`!x'I!#720?!'#UU8O!'#UB!/Y;5;BO!&|c2!/X{%!tk$!'#U4?!'#U~4p+02;!'#UTO!#_a$j!uR1!#TX'!%hH1!$#%$O!'#U4PO2O3SAkO!'#UJ!w|2@!w|V9!w|DM!w|6C!u24N!w|@@!w|~!w|%<!w|U!/S95;E!uO4!/RpMQ;D!#>M1A!wXV:O3Q;@O3Q;A!vn<B!s~V;O3Q!za$Ak!s~,!#8`%Ap!&}y&>p+03=O4SAl!#7$-D!t?V>!yqDR!|F%m!|F:!%h{1!$,u$!|F6S!|F%n!uM-!trK?!trDS!y<6G!tQ4T!{e/!vs&Ep!&~b&B!w&$O4SAof0!t_AA!t_DU!vS%p!vS:!/M{1!$-b%!vS5V!vS%q!yp+!tW2B!tW?!sh&!v82!'<w,!%_-1!$/n$O3SAr!tW4WO2SAsO!'&=&!sU$Hp!'&B&EO4SAt!zI%!tp2D!tp?!zt$X!tp34!tp,!/ID1!$0'%3SAu!tp4ZO2SAvO!'&Q&;KQ;!,F3%AUQAVO2Q;Nf|!}W0O!'#c-AW!'#O,!&~A'A[!&~,$!#FG3!s_-`!&~P+!#@v,!#cJ$JSAw!-8@+f?!#@{+!s8%!'4`%M!s90!#Dv,N!-$K%!#Dv?xQ2Q!$+3$!#A]e!vP$YQAe!#:Y'AZQA]!v6%AfQAgO2!v,%!vi/Q!#O~7P!#I:=!$NN$A!,A#7A!,A#7A!,A#4A!,A#8!#J{:!$M9%SAz!tg>!$M$$A{!tg8{!tg8{!tg5{!'TU3!|G$!#IB$p!#M?&MO4SA|!yq/T!#QRB!'KT&A}!u:>!$K|$A~!u:8~!u:8~!u:5~!#M73!t_7!$K]%!t\>!$K#$B0!t\7!s<%!t\3!s<%!t\0!s9$!t\,Q<kf0Q!'Ya:!$IK$B1!t@81!t@81!t@51!t@1!t8/<o!t%7!s<%!t%3!s<%!t%0!s9$!t%'Q!&6g$!u;4!$Gh%!t56w!t58w!t55w!t5/!si/=!,8U&SB!uO/}!s?&!sl0=!,8X+SB3Q!&%x'!so$!t|+!#ka$B4!s~+5!s~1!-#z4=!-#z+SB6!sT1!,rt&SB7!sW-!,rw&SB8Q!%si&!sW%!tU+!$Ct%!t93b!s`+9!'6y1^!s3'Q!#:[0f0!#:X>!}t$!,i|%pB012HfI!&xz+!$DI$B:p+01!'Sy%!t$-QB!/nL?Mp!+1}$O2O3!#qS63d!#;[1!$^2$B;O!#rW/!#<:$Of0!#;p235!u'+BfI!%Z9+!/Y61!,0b%3SB<fY!u:&!sy$NQB<!sz4!t|,!$<u&e!#:h%!/?b%36O1f0!$?@&!'2l8!#=t$2SB=!&}B2!$\E%SB>O!'%-&B=O1SB?!s1$>O1SB@O2SBA!'%/8B=QB?!$BH%B?O2QB>QB@!s7'!s`$BO<fcO4QBA!'2l+!t='65!sK&C!'2lA!s}%BB!''U$OO4QBC!'058bO2SBD!'2l$BEQ;{!zm+!'/q$BDO1SBF!'2_$BGQ;!|b$H!'/dBBEQBG!'/dJBDQBF!u{'FO!'2W0{Q;|!'+Y&|!',w&RO4QBH!uH9gO2SBI!'2W,BJ!x53!$GK&BK!ud3IO1SB!'Ez+2SBM!s>$KO1SBNO3SBO!uqDJQBM!uqLIQB!-p[&BLO2SBP!'2Z8BKQBN!sO'N!u~'TO4QBO!'2Z138O2SBQ!uk3!$^N%SBRO!'2Z&BQO1SBS!s1$RO1SBTO2SBU!'2Z8BQQBS!tP'SO2QBRQB!/<P&BT!'0s&4O4QBU!'2Z8!0z'%SBVp+03!+II+BVO1SBW!'/t%m!sJ%X!|Q:VQBW!tD'WO2SBY!s[$!sc,!'2]/!ss$!th%dO4QBX!'0u-3:O2SBZO!'/o,BZO!'0u8!$_7%SB!+@7/B[O!'1q2lO2SB!+?s/B\O1SB]O!'2]%!&m3$!sC&!s6&!sj2jO2SB!+?Y/B^!tf:!&~Z%SB_!sU0_O1SB`!sX72!'7$&Ba!sX0aO!'2`2!,0U$B!+=Q%!sP%BbO!'2`9YO!uN$!'2`?!&oD$SBc!sy0c!sy:4!#j~$B!+>T%BeO!'2`;44!tL+!'-N+BdQ!'-?'Be!'-7$!ss&O!'-7/!s;&!'-7:4!-Wb$B!+?$$SB!/]d%Bg!ud0Q57Q!sI&!'-7:4!#G6$B!+=c$SBi!uz%Bi!'-73!sI&!'-774!#FF%!+=s$!'-71!s<'!'-764!&#E$B!+=P%BkO!'-7,!s<'!sY2!&c4$Bl!u$&mQ!'2f1!'6x6!sC+!$zl$BnQ!'2f-B!+=]$!wU&n!wU7n!wU@!,'$%B!/@$%Bp!wU&p!wU5o!wU@!%?<%B!+WP$SB!+'s%Br!wU5q!wU=!%<,%Bs!wU8s!wU=2!$ud$Bt!wU&t!wU0t!wU7!,&}$SBu!u$&vQ!$Y3,p+03IO!'22&I!'2l,p+03SO!%'r%4CO!'2j%o!s^,!+e$'3L!'2j7!'1@2!-{K'^Q6_O!'0}&SBw!sP&!s/8!'111SBxQ!-{9>!'0@&:t!-yo0SBy!-zp8!s^&5Q:r!+?G0!+?SP!'/^]^Q!'/V%Bz!'/Vn!st%!'/Kh!/C1$!'/Ko!+gfJ!'-R-!',S%SB{!',R\Q!zc27Y!'+:25!+g7+5!{s$f6f4O2Q3V!sP-N!+7S$!#9Q-!s+8!'+E=SB|f0Q?U!'++%EO!'++0!#cW$!}6'GO!'+T%3WO1f~p+01Lp!,+-%!$=z$:O!$DH$!''e~!''e~!''eAPp!#M{$p+01D!''h&p!+'M&!sD'O2g02aSp+03gp+02KfP!sJ$p+036p!&:R%1kfefcfbfaf`f_f^f]f@f<f8!1P|&f0OGQ2!&ztIip+02M!&gq=37!s>%!&gq5p+038!#Xn-!&gH$!#Q|'!--H$!%x''!,;Q$2!su&!&gTH!,ZO,Bg02bkSB}!s>$f0!#YL$<h!vi$!+R@%f0!tA%!#:H%!s5'!#<i$1rO2O2SB~O2!s$5!|l$!&xM'O!&~ULjp+02N!v_?8!v_@9!v_5>=!vS,N!vSVN!vS-Q!vN%N!vN$!uqGQ!&3&$!unDlp+02P!un?:!un@;!un2!&+N&!uZ>!&'k&!uI%P!uIF!u;>2p!&$W%2Q!u;?;!u;@<!{d>Q!{d1Q!x7VQ!x75Q!ulDQ!&&i$!&sB:op+02S!ui?=!ui@>!ui>S!ui1S!uiJ!&&k&!uX%S!uX<SC0!#dy+!&oe040p+02T!&oe8<x!u/-!&oM3<{p+03!%bb/!&nG$!uM+T!uM1T!uM/!&nH$!&n=$!&mv-=4Q!&$l&!uM%Tf!%$_%=9!#4`/1!#4`01!#4`5C1!v&5Q!%~4$!&j'342p+02VO3Q!&iy5=<p+03!-DJ%!&ia3=?p+03!&,c/!&h[$!v#+W!v#1W!v#0C!s+$D!s+$!&hC,=FQ!&#%&!v#%Wf4!v#&K!v#04!v#14!v#72!v#6!uY11S!u;-!&di3=Mp+03C!uY0P!uY0X!uY1!'d+&C!&@k%!&cg$!&c\7!%}P&!u\%X!/3m$BQ=W!u\05!u\15!u\74!uZ4!%{%$!u\,!&_z$!%e{%!&_z3=Zp+03F!u\0\!u\0!+DU02[!x70!&_%,!&^s1!%{d&!uY%[!-u#$BQ=c!uY08!uY18!uY75O!x56!&[F3=ep+03!&4w0!u?1\!u?1!%Xe%SC!-dj%!&Zg$!&Z\$!&Z=-=kQ!%yv&!uB%\f9!tR&o!uB09!uB19!uB77!u@2>|!&VP6=qp+03!&6g/!&UJ$!uB+_!uB1_!w[0u!s+$v!s+$!&Ty,=yQ!%wg&!u?%_f<!u?&}!u?0<!u?1<!u?78!wY5!u7->0p+03!&8b/>!%/b/!#Xf&V!s5/O2SC!#@q%!&PV$!&PK$!&P=1!%ul&!u:%`!-mi$BQ>:!u:0=!u:1=!u:7!&M1/Q!%rb'!u:'<p+0!1#[-3Q!&KX1c!u:1c!wK/!&KM$!&KB$!&K44!%pZ+!u<%c!-g?$BQ>G!u<0@!u<1@!u<7;!wN73Q!&GP1d!tz1!+}N&C!#?|%!&GE$!&G:$!&G+49GO1SC=!u$/d!-di$BQ>S!u$0A!u$1A!u$7>!w</!%nA+!&C51f!u$1f!v|0W!s+$X!s+$!&BT3!%kp+!tz%g!-b+$BQ>\!tz0D!tz1D!tz7?!vz1!&?q$!&?]$!&?O49LO1SC@!tJ/h!-_r$BQ>b!tJ0E!tJ1E!tJ7!%r&'Q?Kf0Q!&<Q$!&<=$!&</4!%g4+!tG%k!-]L$BQ>i!tG0H!tG1H!tG7B!ui0j!s+$!&9939UO1SCC!tB/l!-[t$BQ>m!tB0I!tB1I!tB7D!ua'Yf0Q!&6L$!&6>-!&66$!%b#+!t?%o!-Y}$BQ>u!t?0L!t?1L!t?7E!uY-!&3E,!&3=$?gO1SCF!t:-30!-Xk$BQ>{!t:0M!t:1M!t:7!$Eh$?pf0Q!&01-!&0%$!%\|+!t7%3!-W4$BQ?3!t70P!t71P!t77HO!~c0!&+{$@3O1SCI!t2/4!-Uk$BQ?8!t20Q!t21Q!t27JO2Q!%Zu,!&%V$!%?b'!%Zu/!t;%7fT!t;&=!t;0T!t;1T!t;7K!s`%!so%8fU!so&A!so0U!so1U!so7LQ@Gf0!so&:fW!so&F!so0X!so1X!so7M!s^$J!s^0Y!s^1Y!s^3SCNQ!%SW$jQ18!-KR$SCO!sj0\!sj1\!sj5!-t/'3Q1z!%qk$zp!$Qy%!#:D,!%r/-!sB4i!sB%i!sB6!%qe0!%Rz%C!%VU1!%r\$@!%l?1?VQ!%SF0?WQ!%S60?XQ@a!s70SQ1cQ!t,&!s9&!%r:/!$TH%1O!&5Q3Q@bf5!v#,_!v#+!->L4`!v#+!'2}2i!sB%i!sB6!%p_0!%SO%C!%tH1!%qe$@!&%a1!%ot$!s<4cQ!%T10?dQ@!&Fe/!%qM$!t2&!s9&!%q9/!$N-%!v+7!uf/a!uf+!&cG4a!uf+!sB2!%op1!%Tz$C!&Vb1!%pv$@!%xo1!%o,$!s<4nQ!%U\0?oQ@!&Hy/!%p^$!t2&!s9&!%pJ0D!uf9Q!%Uh,!-G@-3!-@s4d!uf+!&/z1!%nz1!%Um$C!&T|4?vO1SCU!un$!'O=1!%n3$!s<4yQ2=!s<5zQ@s!s70t!us$T!us/!%oa0G!us:!uU/e!uU+!&}e1!%nB1!$:C$CVO1SCW!uX2@!sA$X!s1$tO1SCY!sG/!%mY$!s?%!&]Z/!%mE%!s?$[!s?05Q@u!tZ0~!ua$!tK$\!ud+!%o81!&~5%SC]!ug1Q!%Y<,!-I4-3!&2_4@7O1SC!}n1!&xM$C_!xF4@:O1SC`!%uM/!sS&!'/>1!%m;$!s<4=Q2=!s<5>Q2@!s<58!uw$_!xZ-!%nn1K!xZ7!uS1?O1SCbQA8!u?3BO1SCcQA!&Co/@CQA!#bK/@EQA=!s70FQA!#`&/@@QA!-,I+@AQA;!$N&/!%]~$!%@r$p!%LL,!we+!-JE03!#g|/!t},IO1SCd!w>0!&o0$Ce!vT2J!w>$!s<3L!w>$!s<3M!w>$!s<2!%pv'!%m[&Cf!%n6/!&oc+!sl&!%mz0O!w[5!uA1OO1SCg!uA0!&Hx$ChO1SC!#8'/!%l<$!s?%j!s?0R!uG$!s?$!&X-/!%k{$!s?%l!uM8!%mv&Cm!uM0!tR&nO1SCo!uS,!%nC0!&lM%SCp!$Qn24mp+04lp!%KM,!}8,!&&[&!+Yi&Cq!uu0RO!xb4!%lc1!-#g$C!#5u1!%l[$!s<4Y!ux$r!xD:p!tR's!uu0!t0&t!xG-!%n{'!sY+!#6i0!&Hu%!$R\43Q!%mC1!&E^$CvO1SCw!tz0^!u8$!s?$!&Vh/!%m3$!s?%y!u>8q!tc'z!u>0!-F4&C{!u>5!sY+!-;h/!sY,}!$R#'!xA$51p+050p+04n!xP$!xA-!%m~1VO!x05!%mj0!$:P$C~!sK2h!u]$~!wr:!%mh$1SD0!uZ0W!t<+!uW2!sV+!%so0!sV+!wm4!%nI0!&A{$D2O1SD!'#M/!%nA$!s?%4!tx8u!tH'5!tx0!-Dg&D6!t{5!sY+7!t{0!sY+8!$TC%!wR%5p+054p+052!%Hp$!wR-!%o40!-Ca5!%o41!#Jc$D!',A1!-PC$!u1+[O!w'1!-P80!sE,!vp1!%oh1!&@?$D:O1SD!#w1/!-Nc0!sN%O1SD!2j&'Q!-NL0!sH,=O!->J'59p+058p+056!vB$!v3/!%pB0!-Al5!-Lw0!+Lp$!uf/!-L]/!sE,!ud0!-J~/3!&:a&D>!sl,!-Jg/!sH,?O!$jG%5=p+05<p+05:!uI$!#;a-!-I&/!+L\$!tp/!#4=0!&SJ+@xp+05Bp!%qs%5@p+05?!%rd1FO2SD@p!%pq%!tU4!vx+!z7,3p!z<+p+04oQ2!%rg2F!t<'3dO!%rg>p+01C!$Vb'8SDAf}Q6jQ!t^$!t}&O3Q!%rh0!t'+5?p!'AS'!%rh5N!#q\+!%rh55!#QS$DBO!%rh/JQ!%Ii$fufife!$WM&YQB;!#a~'!$Y<$O!$<o$9!%rP3!t#'C!sW+!s8%O2SDD!%hM&!t#$!%rP%5?O!%rP0!sM+!%rP55!&%,$DE!t+,!'o=&2!tm,p!%q+&YQ3y!sP+!-M0%2SDFfmO6!%u6+!#Yr,!$A`$DGO1SDHQ!%r4,4F!%r4%lQDHp+038!%r4%~O1SDIf]!%r41dO!%r44!v#$!ux&p+02]!s=%1B!%oy/!#T7$!sf3z!sf6_!s=%!sf$!%r:2!sf3P!sf6^!s=%!sf$!%r=/DG!sd2!#@3+!xM'JO!%s,2|!v&&K!%pZ,!#FP-!vy&!%s{1!sH-!t%'M!t%1\!sJ/!%QN%DNO1SDO!%rL0DLO1SDP!u/0cQ!su3E!s;$!sf$Q!%YN$!%rT3!&AD&DR!sr0!sH,5!#YO'!s~,DQ8|!$s^$!%rT&!vd328Q!vU3CQ90!%s1-=!s[5=!s[4BQ93!%s--@!s[5@!s[4AQ95f5O6fU!s]&DH!sX$4p-0Q!%r<55>!%k[55=!%k[%SDS!s@$!%W=&\!%k^F5>!si$O4O2SDTO3SDU!%r07DV!}+/DV!%r0+PQ1!%r0+DSQ!sg8!%r00D!1BE+5!%4#%DCO!%r0MP!%\@$O!%]G0!%r0EQ!sd&O!%r0&]p!&Bz&Q!%r0N5?!vZ$!$~:,!%lt/5!{x$!u[,!,-Q1!sE%O!%r0MR!ug%!,/h-!%r0+!%Bm+!sB$!%r095B!%gq55AQ4BO!%r02`Q4!sS'!uy>B!sf$!yP%W!%r0NP!xx,!vO+?!vO1!'Gv%DE!{?%XQ!%p9JO!vG%N!y01!y$>P!y_+QDT!x:8A!ti1!,5K1!sE%!tu%Y!tuLQ!tu%!,6f-!%r0,I!$gp,DZ!%r0IS!y>&O!%ny?5A!}'%!tF%!%r0IT!%pZWT!td$!vx%W!%r05S!v\%!%r0KV!tTX!&HJ$!zd%[!v8@C!}P%!sP$\!%r65U!sK$!|P,!s=&Vp+05D!|g3!s=,!%r125F!yb+1!'^211!#^s$3SD]!}_4E!%g,+!#`c$D^O!%ra2!,K4,9!v]-!t=+!'X@1!-_p%!%oj%3CSD_Q!%nZ%3O1QD]!sz$fz!zj$5F!%oW5W!s3'!t{-f0!tx,L!#=#,?SD`Q!%oa,D^!sh$!#H=$!t0$E!%odm!#39G5!~['p!#394!#<1$!sF$p!}`$3!~~/!~IH!t,%!~I85PQDZO!%od2R!vm0!#74'f0!#73$DW!vi&!%od-p+04S!xf0!s^+!sA$f0!s`0f2Q46fuO6Q6hf}!%m]N!&^r+Kp+03n!%m]&4F!#4\+!s?%6!#H\,!#HT$p+04mOV!y}$H!s+$I!%PTF!%msD!sL$F!sLHG!%PsB!sL$K!sLHJ!sLHN!sLHL!sLH!%ld=i3a6Hbud3!+SW$a!s+$D!s|Ci3b4HBF!~Y%b!tRHO!sLHP!sLHQ!sLHR!sLHS!sLHT!sLHU!sLHV!sLHW!sLH!%lEC!sL$!%l?Cp!%l5%c4HRz!%lC$ci3d5HDsym!s5$di3e4HtDb!sw$ei3f3HtD!s3$f!t++!|P:i3g4HtL!sa%g!sTEh3HtL!sS$h!sSC!sL$]!vIH!%`sTQ!%j5/P!%`s%Q2BQ!%`7+z!%`7$!%?o2!%aT-}!%`Z1VQ!%`N$!%FV%A!%FV3!%`X-!%FV6g02dGSDa!%Ff+NQ2On!/W/&3!uL$!uQ&!%G#312>!s'$!uj$9!%a[0!%do'!+L6$p!%dt&R!%do$!#<0+!%ax~!%ax0i3HRz!t5$i!s+$d!y$G2D!{}Ci3j3HT!%tG$j!y/TA!%[4~4p!+Ud%!%[4Q!#OE,!%Tv'FO!%OQ2RO!%[4L!ui/B!ui~!ui%>!ui7AmO3QAn!u#GQ!%Zo2!u#~!u#$A!u#8pO3QAq!u#H!tj~B!yVU!%X<30QArO2QAs!yGGQ!%[@&!u=pD!u=U!%Xa3!%\%,!%C,1!-^a%!%\%4Y!|3C!uWlEO1Q!391I4!391+!v//2xf4!39'$!v7BY!xN6uO2QAv!ub?Q!%]2$!uZ_G!uZM6!uZ<6!uZH[!xk>!#Qv%@|!x_6\!x_;!uhYH!uhM7f3!uh:7f3!uhF\!uh>MO!{U1M!{U:]!ut9!&+'$!ulMJ!ulM9f5!ul:9f5!ulF^!ul>O!ul2O!ul:_!ul3!uYFK!uYM:f6!3O_+!uY0:!{M$!uYC_!#=e5S!u;4`!u;1!#E^%!u39M!u3M<f8O4!2h2$!u32<f8!1&C$!u3@a!wf>R!wf2R!wf:bO!%Ys0!u>+N!u>M=f9O4!2cM$!u>2=!zB$!%lpBb!u>3!%VI,S!u>2S!u>:c!u>%!%_[$!u>/P!u>M?f;O4f7!u>6@!wr$!u>>!t9$!->Z34Q;2O2Q;!,s4-!sw%A!vS$!sw>5p+02f!sw35!v7,!0p,1!$3k%!v75g!sh$!%`O&!tL%C!ua$!tL>7p!-C%68!tL,Z!tL2Z!tL:j!vi%!&#G0^!,oy1=5O1SDb!,rv9^!%h>6D!0Fl5!%aO$!$:L%B2QB!$;_4!sv%!#PE,D!0F5+Q=:p+01M!sS0_!,qt9!/lS&SDc!,qt6`!s];!/P3&Dd!%qI$!#Oo$_p!+VY&\p+03[O4SDe!#H5-b!sv;!/jc%!%r>1dQAwf1Q2~f!/FM+2~!%r$-2~Q!%qK2!#QM'dp+03cp!+XF'!#QMd!xA3_!xA8c!%kg=!+0E$DfO!%h;5!s<%!%h;2!s<%!%e:/!s9$!&DQ=_!y00c!&DQ;`!u58d!u55!%h:$!zP'!%h=0!sB%!%l=04!tnA`!tn0d!#Xx&!yA$!sN/a!%qX9=GO1SDg!|H6!0kA7=!0kA'B6!t^8b!t6;SO1SDh!t66!0^u7=!0^u-B7QB!$wH'!%ja'!{='!t>:_O1SD!0K95=b!t>8b!yF7!s<%~O3QB!+q7'!|`,fQAb!|`%Q!|`0!t^,!|e'!#\2/Q!#\,-!%{m'!#\,V!#]^&!}c3!+F3$!}h+b!}cJ!#YzJa!z10g!#`',!xt-!sI/h!#_m$!x#3!sI/i!#`8+!#9e$p!%oK233Q34!tZ$!#=PINfJO4!2zQ&!uA$Hf=Q!%oE/!sz$QB:!s{MMfIO4!0=1&g02dlfNfJfFfBp+033f:O6!#L#61!$?U$!s4%O1SDjg02fBSDkfO!,^8+!s%2<!+[G&!s$+SDl!sT<!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%aDl!{O3!s$~!s$~!s$~!s$~!s$~!s$-SDm!#J{$!#Jm&0O2SDnO3i3k2cwpB013k!#[<819QDjQDkfPQDlQ!sn$Dn!$-{%!,=_&g!#;>'!#F$$!-CT'!sg0R!sg0!$&l,!#L3+!''?1!%u^$SDoO!&$55Hf!&$54:!#9d'Bf>Q>>f^!&#l-GQ>>!sY49!#L~$!$JO,jO!&#l0;!vN%!s}$!&#l9!+[G%SDpQB!2K9+DpO1SDq!%uQ$Dr!%uz8DpQD!-+W&DqO2!%v3%BYO<fhO4QDr!&#B,!1f0&5!sz&s!&#BB!sr+p!%yx%Ds!%|x/BI!&#5$Dt!%u#+kO2SDu!#G,'1YQB!%h7$SDv!uM$uO1SDwO3SDx!%|OBDtQDv!%|OPBP!&#:-DuQDw!v='w!%|:&WO4QDx!u@1!2TO-Dy!%vy2!'Vf%SDz!uO0]!$>3-{!uT$zO1SD|O3SD}!uTDyQD{!uTL\QB]!%{S&]O!-2V9DzQD!&%z&D!&%z'YO4QD}!%~z2=O2SD~!u`3!-He$2SE!'H-$!uJ$~O1SE!u4$E0O1SE2O2SE3!%~z8D~QE!%}-&E1O2QE0QE2!s7'2!%}8&9O4QE3!zZ&B_p+042!z\%B`!%{r%2!tV%4!%~[9_QB!-;t&B`O2!sX$!s`,!%~X-!sp%!tF%iO4QE4!%~X/?O2SE5O!%{g,E5O!%|p741!v;'6!sU06O!%}l13!sK$7!sK07!sK&p!%y\$!s@+!s6&!sg12oO2SE8!sg08!tc:4!tc'9!sU09!sU9!%Ld&SE:!sU0:O!%~R2!$eB$E!-,T&!sP$E;O!%~R9^O!%2C+!%jl-Q4w!%zH'!s\%Bj!sj2!%yi&E<!sa3|!%zJ'!%~$+lQ!%yY'E<O2QBmO!%yI0!st%!%}x;!&BG$E!-,W$SE>!{M%E>!u20Q57Q!sI&!%}x;!'cQ$E!-,j$SE@!uW%E@!%yI3!sI&!%}x8!+oB$EA!v@&!%yI/!s<'!%}x7!/bX$E!-,T%EBO!%yI,!s<'!sY2?!wj+!|&$|!%yq'!v|,uQ!%}W/!%yt$O2QBv!w+2u!w+@!+4X%E!--a$SED!w+&D!w+5C!w+@!+1a%EE!so&F!w+&F!w+5E!w+=!/~U%EG!w+8G!w+=!/|x$SEH!w+&H!w+0H!w+7!+/d$!s@+2!%}I,NO!%|i&N!%}I1!+9/'4HO!$Br%4!s^,P!s^+Q!%}I7!%|L3!%{}-!%{q'!%|%3sO4!%{k~!-,j$^Q6{!#3x&I!%{pn!st%!%{p4!%y]_B|f!%2/0!#G$%!%x<%JO!%x<0!'W=%!x%&L!sN'3\O1p!3$~&Qp!%tt%!+H2$?!%x?~!%x?Hi3l8__sat25!st%li3m!s8'!/%5$!$?d$!%xWr!0Or$1I!%xW-:!v]'2OO!%xW$g_p!%pw'fUfQfMfIp!-ns&;p!%xs&0fjfhfgfffefd!%xg%8f7g02i5!#KM<V!#KM5!4>]%A!wL$IQ2!%uYInp+02R!%mi>!%4i%!%mi9!%4v/<XQ!+qt&!%p4I!%-c/!%PR$Rf!%uEJO!%x8L!%pH0C0!sq3!#O'%!+jv$p+03kp+03j!#O'$!t+C41p+02U!vc??!vc@@!vc2!%Ym-!%MS%V!s5/!#xX&!w'JU!w'5Uf!%w#c!%nl+!ul<@!ul@A!ul>V!ul1V!ulM!0Ni+!u`%V!u`D!%6i%2!x8'!yC$3n!xj%!us64p!'Em%2X!us?B!us@C!us2!%nc&!%vi>!%nc1!uN=!u&55p!&0z%2Y!%vf>!td&!%vf9!+Uo/!%vf1Y!ww1Y!ww/!%vf=!ze/Y!ze5Yf1O2Q!%vB7!w{%6!uN'43!x2$!%+V'!%vX17p+02[!%vX>!%\J%!%vX9!%o-/=BQ!%nc'!%v8=!%nc14O2Q!%u[K!t>&!%u[9!+V:/!%u[1]!wO1]!wO0!%uX<!wO/]!wO5]f5O2Q!%u45!wM%!+__$!w/'46!wM+!uK&!%uJ$!%^0%!%uJ9!%n\/=\Q!%n9&!%u&=!%n928O2Q!%tMOL!tB/!%tM1a!vg1a!vg0!%tJ<!vg/a!vg5af9O2Q!%s~3!ve%!+Zg$p!'cl,!%t<<O!vM0tQ!%mP&!%st=!%mH2<O2Q!%s?G!,%w/!%s?1e!vE1e!vE/!%s<=!vE/e!vE5ef=O2Q!%rp1!vC%!+Uu$p+04?!vR$!z&/3!%s-'R!u%0!%s-0h!u%1h!u%0!%s-<!%m_2@O2Q!%rLIi!t@1i!t@0!%rI@N!v71ifAO2Q!%qi/!v5%!'rE+C!vD$!%;8,!%r#1k!t[1k!t[0!%r#<!%mq2DO2Q!%qEQY!uB1mfEO2Q!%pe,!u@%!+LH$p+04G!uO$!u@$!%p{=!%m,2HO2Q!%pAH!%7O'1!z@431fIO2Q!%om'!ti%!+G,$p!$nI%4J!ti%!%p'6!%lM2LO2Q!%oI@!t[+5!t[55fMO2Q!%nu%!tY%!+Bo$p!$s,&N!tY%!%o33!+D/+!sp%8fPO2Q!%nV8!tP+9!tP59fQO2QCJ!tN+!+??$p!$~>,!z-+!%n@$!+B[+!sh%<fTO2Q!%mW0=fUO2QCL!sz&!+4~,!t1$!sz$!sP%?fWO2Q!%l['CN!sY&!+9P$p!+5h'!sY$COQ!%kc;!+h&2!%kc-!sB3!%kc-!sB2!%kc1!,7&$E!%^G1!%kc$!vu+!sK&!+Ek1?VQ28Q!s<4WQ2=!s<5XQ2@!s<5SQ1cQ!tK&!s9&!%I^0!$<?%!$7&-!{>0!+9]+_!vs$O4!%l?8!,ie4!%l?+!,bc2!%l?-!%d@2^Q!%d%0?[Q!%cq0?bQ!%ci0?cQ!%ca0?d!%ca2`Q!%cY,?aQ!%cE2!{Y1!%kc/!+jG2!%kc-!sB2!%kc1!,4%$E!+iz1!+][1!sK&!+gV1!%kr$!s<4n!xg$!s<3o!xg$!s<3k!xg$L!xg/!%k|0I!xg9!xe&!%am$p+04c!xt$!}z-!%l:/K!v=4!%l:+!up3r!%dE1CU!%d=1?w!%d=1?y!%d=1?z!%d=1?t!%d=-?u!%d=1!xG2!%kQ-!vO3!%kQ0!,0=$EN!sK1!%kF$!x'+!sK&!,Lx1!%kR$!s<44!x'$!s<35!x'$!s<2!%kQ$!tK&!sO&!#`E0M!x'7!x%&!%aE$p!+0q,!x%,!%ka-!tC2!%kY$C!+i51C`Q!%dP1;Q!%dH1=Q!%d@1>Q!%d80@8Q!%ch-9Q!%cT-!wh1Cb!wL0!,'i$E!,S:1Cc!wL0!sK&!%{D1!+X`$!s<4E!wL$!s<3F!wL$!s<3@!wL$P!wL/A!wL0Q!wL5!wJ&!%`N$p!+&5,!wJ+!%kF$C!,<B1!%k2$C!->Y1@JQ!%cF1LQ!%c>1MQ!%c60CfQ!%bi,@HQ!%bD+!w12!%j10!,#;$E!%|%1!%j-$!s<4R!vd$!s<3S!vd$!s<2!%il1!#\_+!s[&!%if0U!vp3!vn%!%XT-!v}$!vn-!%iR$!%co3VQ28QD!,7n1@XQ!%bG1YQ!%b?0CsQ!%ar,CuQ!%aM&!v[1!%h>1!+z_$E!%|v1!%h;$!s<4`!vE$!s<2!%g|1Y!vE2!%gh1Y!vE1!vC&!%_z$p!%\$'!vC-!%ge$!%b`2!%gY$D!-Yq1@hQ!%ar0D0Q!%a^,D1Q!%aJ$!v02!%fY0!+xj$E!%}@1!%fV$!s<3!%fB1]!ur2!%f-1]!ur/!up&!%_%+7!v#$!up/!%f'0!%bT+!tM+!%f'1!,9_58FQ!%bA-HQD?!tM&!sI,!%e^0a!sk6!%eX0a!u\2!%eU1!sE+!uZ+!%R3$p+05;!ui$!uZ/!%eR0!,7C58\QD!1Z='Q8_QDR!$LF/!%e02e!tl3!%e,0!sE-!tj$!%MM$p!%PR,!#5E+!%e&0g!t#3!%e&0!+Kl'!%e&%Gp!%>3%5Ep+05DQ!%dp,!tC3!v>+!%e#1!y%%p+054Q2!%dp7Ep+03iO3Q!%dF0!tA%!%dF8!sB%p!,p^&g!%dF5S!#`G+!%dF6!#Ii%UO!#h<&Bp+04O!%dF9Do!%dF+!5:P'!vc&f!%dF0!t#&!-nh+5!,_&&E!%Ai&!%dF0DO!%dF0!sM+!%dF6!&39$EX!t+,!,dV%O2!tm,!#ZY$6Q!%d/=!$$@%YO1SEZ!%d//K!%d/$41QEZp+03=!%BQ'!sm'i!sg&!ux0i!u`'!%\{,b!%d#=!sf3z!sf6d!%d#=!sf3P!sf6c!%d#:EYO!%d#;!x-&[!sq1KQ!%cw;!vi&\O!%cw;!sy&]!sy1aQ!%c`2!sj31cQ!s[3JQ!%cU;!1+D2f!%cR0!#Px'!ss,I!%cR3!v7328Q!v$3H!%cR3!s[4=!s[4G!%cR3!s[4@!s[4F!%cR2EZ!sX$!%cR;C!%cR6B!%cR&E^!s@$!%L:&a!%cR'D\O3SE_!%c'7E`!|$/E`!%c'+UQ!%c',E^Q!sg8!%c'0EU!%[:+!/db%EV!#9Z$!%c'HU!%O_$!/em-!%c'H!+ss&O!%c'&bp!#[k&V!%c'OD!w-$!$q`,!%]o0G!z@%!u['!'d>1!sE%!ugJ2p+04W!ug%!/fx-!%c'+O!%c'HG!%c'6F!%c'6e!%c'GG!sf$O4O2SEa!%c'NU!xx,!vO+D!vO1!-O<%EX!zp%b!vFE!%a4%T!vG%!/mB-EQD[!{B$!wn6F!tE1!'j\15!'j\'SEc!tQLV!tQ%!3a8-!%b_,!+4V+2SEd!%b_IX!xr&O!%b_@!#>Q$!tF&!%b_IY!%a1W!+}U$!t_$Ea!%b_5X!v\%!%b_K[!tTX!+zy&!v5BH!}%%!+Ui8Z!sH$!{~,!s=&[p+05I!|=3!s=,!%bY3KQ!%b85JQ!%b%5]Q!%aC6]!%aC&K!%aC5\Q!%`o6\!%`o,J!%`om!|}H!%_h$!|}8!#9N%p!%hw&U!#9R%!t,'c!t,L!|Y85PQEdO!%`o2!%d^0!#4x'!%`o&Ea!#<@%!%`o2!%fW0!s^+!sA$f0!s`0!%`o\!#oq+!uM$3!%`o'K!%`o/43O6!#ED3p+052!%`o~!%`o~!%`o~!%`of!sF$!%`eI!sL$!%`]~!%`]~!%`]~!%`]~!%`]{p!%`U%n4H25!/Ks$!/wk$k!sfCi3o3HDD!sg$o!sY$]!s+$!%[0}!t-$!%[%M3o!voG!%[OD!s+$E!sLHF!sLHG!sLCi3p3HT!$F2$p!u;C!vo&1!voA!sF7i3q4HSl!%fK$qi3r4Hrt!s4%ri3s5Hsn1'!s5$si3t5Hwh!s5&ti3u5Hcap!sS%ui3v5Htie!s5%vi3w!+YN$!s6%wi3x5Hpu!s5&xi3y5Hbud!s5%yi3z5HlenT!s5$zi3{4Hha!sC%{i3|4Hha!+UB$|i3}4HTo!sB%}i3~4HCk!s4%~i404HF!uC%40i414HSn!s4%1i424HWh!s4%2i434HW!4&X$4!$Mm$}!s+$~!ylG40!sLH1!sLH2!z`G43!sL=i441a!u?$4i454HWs!uM%5i465HRe!w:%46i475HO!wI&47i484HI!v=&8i494HOb!s4%9!tA$5!s+$6!u;H7!sLH8!sLH9!sLBvfVf1f=O7i4:3ES1!s[$:i4;3E!%f%$4;!#Cx;!5hi$tfLf1fDO!#@5$sfSf1f?O7i4<3ER!si%<i4=3EL!s3%=!sv7i4>3R1m!vO$>!s+'012vi4?3HQF!s`$?!xKCi4@4Hwf!t6%@!#4[Gs!sLHt!ymH>!srHu!#4[B!s+$n!sLHo!sLC!#8K>2128i4A3HI!zg%Ai4B2ET!uA$Bi4C2q!vg%!+O@?2129i4D3H3b!sk$Di4E6Hout1X!s6$Ei4F3HL2!s3$Fi4G3HL!t=%Gi4H3HB!s]%Hi4I4ARMS!t@$I!u3$!+inD4J2E2!sX$!+kuD4K2E!uF%!#E#G2H!wGHI!sLHJ!sLHK!sL?!w-%L!49`%!v`%L!s=$!#JC/i4M4re!+f<$4!#Jc$O!s+$;!x3-12>!0cW$12612B!sF$>!sF9>!sF,0!#L;$!#YX,fW!#X6+f!%Q8-f!%Q5+6!1Zs&EQ2!&74<fV!4:9'2M!sR&2PQ2QQ2\!%@s,2]f!%@],!#M1,!#U=%1!674&1!4A9$!sP$A!{P%!sV%i4N1f!v;$N!|%$0113>0002011113>fAO1i4O4Hwfs!w&$Oi4P3HFl!s3$Pi4Q4Htos!sh$Qi4R4Hck!s4%Ri4S4Hfl!s4%Si4T4Hsn!s4%Ti4U4Hwh!s4%Ui4V3Hw!s3%Vi4W3Hwr!s3$Wi4X3Hl!y'$4Xi4Y4Hout!s4$Yi4Z3Hin!s3$Zi4[3Hr!s@%[i4\3Hob!s3$\i4]3Hb!su%]i4^5HSTEP!s5$^i4_2HX!s2$_p!v,&`4Hbud!s:$`i4a3Hha!s3$ai4b4Hrt!tZ%bi4c3Hs!tL%ci4d3Hwh!s3$di4e4Hcap!s4$ei4f4Htie!s4$fi4g5Hlef!tw%gi4h4Hp!uG&hi4i3Hw!wS%ii4j2H!t,%ji4k2IH!s2$ki4l2Hc!s2$!5z\$?pB013Ci4m4qsr!s@%mi4n1q!s1$ni4o1!s<%oi4p2f!w+%pi4q2n'!s2$qo").
Qed.

(** The fuel walk. *)
Lemma bs_walk : forall n (fs : nat) c q X rem,
  zr_cflush_ok c ->
  (length (br_stream (q_br q)) < n)%nat ->
  zr_body_entry q ->
  h_mode (s_hdr (q_st q)) = M_TYPE ->
  dec_stream_strict_fuel fs (br_stream (q_br q))
    (ob_slice (q_ob q) 0 (o_put (q_ob q))) = Some (X, rem) ->
  zlen X <= q_out q ->
  bs_pack c q X rem.
Proof.
  induction n as [|n' IHn]; intros fs c q X rem Hc Hn Hentry Hm HDX HX;
    [lia|].
  destruct Hentry
    as (Hwf & Hput & Hleft & Htie & Hcap & Hwh & Hsn & Hrt0 & Hlast
        & Hha & Hbud).
  apply (bs_blocks n' fs c q q X rem Hc).
  - intros q0 fs0 X0 rem0 Hf He0 Hm0 HD0 HX0.
    exact (IHn fs0 c q0 X0 rem0 Hc Hf He0 Hm0 HD0 HX0).
  - lia.
  - exact Hwf.
  - exact Hput.
  - exact Hleft.
  - exact Htie.
  - exact Hcap.
  - exact Hwh.
  - exact Hsn.
  - exact Hrt0.
  - exact Hha.
  - exact Hbud.
  - exact HDX.
  - exact HX.
  - exact (zr_step_at_type c q Hc Hm).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact Hlast.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** Ladder (b): the fueled head. *)
Theorem zr_body_select_fuel_holds : ZrBodySelectFuel_STMT.
Proof.
  intros n c q X rem Hc Hn Hentry Hm HDX HX.
  exact (bs_walk n (S (length (br_stream (q_br q)))) c q X rem Hc Hn
           Hentry Hm HDX HX).
Qed.

(** Ladder (c), half 1: the frozen M_TYPE head. *)
Theorem zr_body_select_holds : ZrBodySelect.
Proof.
  intros c q X rem Hc Hentry Hm HDX HX.
  exact (bs_walk (S (length (br_stream (q_br q))))
           (S (length (br_stream (q_br q)))) c q X rem Hc
           (Nat.lt_succ_diag_r _) Hentry Hm HDX HX).
Qed.

(** Ladder (c), half 2: the frozen raw-lane wrap-0 M_HEAD head. *)
Theorem zr_body_select_head0_holds : ZrBodySelectHead0.
Proof.
  intros c q X rem Hc Hentry Hm Hw HDX HX.
  pose proof Hentry as (Hwf & Hput & Hleft & Htie & Hcap & Hwh & Hsn
                        & Hrt0 & Hlast & Hha & Hbud).
  assert (PACK : bs_pack c q X rem).
  { apply (bs_blocks (length (br_stream (q_br q)))
             (S (length (br_stream (q_br q)))) c q (qmode q M_TYPEDO)
             X rem Hc).
    - intros q0 fs0 X0 rem0 Hf He0 Hm0 HD0 HX0.
      exact (bs_walk (S (length (br_stream (q_br q0)))) fs0 c q0 X0 rem0
               Hc (Nat.lt_succ_diag_r _) He0 Hm0 HD0 HX0).
    - exact (Nat.le_refl _).
    - exact Hwf.
    - exact Hput.
    - exact Hleft.
    - exact Htie.
    - exact Hcap.
    - exact Hwh.
    - exact Hsn.
    - exact Hrt0.
    - exact Hha.
    - exact Hbud.
    - exact HDX.
    - exact HX.
    - exact (zr_step_at_head0 c q Hm Hw).
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - exact Hlast.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity. }
  destruct PACK as (k & q' & C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9
                    & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17 & C18
                    & C19 & C20 & C21).
  exists k, q'.
  split. { exact C1. }
  split. { exact C2. }
  split. { exact C3. }
  split. { exact C4. }
  split. { exact C5. }
  split. { exact C6. }
  split. { exact C7. }
  split. { exact C8. }
  split. { exact C9. }
  split. { exact C10. }
  split. { exact C11. }
  split. { exact C12. }
  split. { exact C13. }
  split. { exact C14. }
  split. { exact C15. }
  split. { exact C16. }
  split. { exact C17. }
  split. { exact C18. }
  exact C19.
Qed.

Set Printing Width 2000.
Print Assumptions zr_body_select_fuel_holds.
Print Assumptions zr_body_select_holds.
Print Assumptions zr_body_select_head0_holds.
