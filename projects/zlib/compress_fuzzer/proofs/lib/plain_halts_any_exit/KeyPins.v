(** * KeyPins — the pins conjunct of B3, from the ent tie clause


    g1's fused B3 heads conclude [... /\ zr_len_ents lit ent] (resp.
    [zr_dist_ents dst ent]) at the witness tied by
    [ent sym = ZReproQ6K.it_entry cL (Z.of_nat sym) (c_bits (ent sym))].
    Given the tie, the pins are VALUE facts about [it_entry] over the
    build ctx's base/extra arrays — no canonical-code content ([code_for]
    only selects coded syms and bounds them by the list length).  This
    file: the [it_pre] PreGo ctx shape, the base/extra vm bridges (over
    the [mkCodeT] projections, absorbing the u8/u16 casts), and the two
    pins lemmas.  Generic in the lens list per g1's seam flag (NEVER
    instantiated at lit ++ dst). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Huff DeflateSpec Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import ZReproQ6F ZReproQ6K.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require ZReproQ6P.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_KeyPins () := KReplay.lz_vm "##{rI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel8Inftrees5ItCtx00C!t-q4Base4zarrI47Corelib7Numbers7BinNums1Z!tE{tbl!vN{4ItSt00!uL,4Init9Datatypes4lis!sF?3nat00I!umwCode!tH45Logic2eq!tCt!yY/Pre!x:t!t-+6it_pre!t,{7CT_LENSK!v=~re04!w_3Peano2le00C!yC;6lengthK!yc@2!sEA1C8!uNb9ZReproQ6K8it_entryC56Stdlib6ZArith6BinInt1Z6of_nat!~5w6c_bits!uEd7KeyPins=!ym%_go_ctx!|E83and!{>}7x_match!#3R<bool00!w3<3eqbK!#6]>2!sD=8positive01!sKG!spH3!vH{8CT_DISTS!ud@1!#4/{x_bas!#4/{5l!t+~s5d!t+~s6x_work!|1~extra!t-{4lext!t'|dext!#6|lP;zr_len_entsC!#4]68eq_ind_rK!#>B:1!#3r;6option!#BptHuff8code_forK!tMC1!#8,k?!tB'_sym_ltC!#<m8t!#Af8or!#Eryc_op!t#w5c_val!y,83not!#9:;4land!#Db9x00C4!s^&5Lists4List9nth_error!u?r;DeflateSpec;!#A1$!#6w$!tm13Nat3sub!tL~<!tL&!#4'$!#<n;add!tj7add!sZ+5!sY$8!z+$Na!sF%pow!sz=ltb!y6w7mkCodeT!tG>eb!sC=sub!uI?;lt_ge_casesK!|_;1!t,<8ltb_spec!#4M;8BoolSpec!#AE=2l!{M=2le!tf83and!#>ws!w7$2u8!s}w3u16!s~w6u16_id!~N+9micromega;ZifyClasses7rew_iff!sMB5mkrel!wS34Znat5Nat2Z6inj_!wu5!sH4e!sH>9is_nonneg!#9L;!#T;$1I!t|5:ZM!u/,!t$$!vf$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKi!#7[3!ul-uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!#RQ<!ur%1!#?NC2!t3E3!t}I5!vfF5!x9<8B!sJ&C!zb@CZ!sT$Checker_sound!uz=bool01!sxA=!sx0C!{><4fin!~tC;!~t&_rev!sQB9and_morph!sOB6eq_iff!v{F3!#:7>6eq_d!#9N36Specif7sum!#Si$!#:R;2!#B077iff_sym!#4L=7inj!#6$$!sf68!vK%fl!u{Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#7[Dapp!#5V?!#=X>e!#=X$!uf8!x;$!#E=95Fals!#c>:4True!we:!sB%1!t?89!s{$_!zyE9not!zN%!z$F7!~pI!vD=3max!#DH?!#BE-!yj5;inj_sub_!sm/!wP4max!wP$!#;\A!#5X6!#;\:2!uoD5Psatz06!sOK!tLO1!zR@3!x#F6!#8<D4!#Q/k>forallb_seq_at!s~l:len_pin_ok!szl<!sz&s_chk!#hU;4and!#Iu?3leb!#:,A2!t+<9andb_prop!{:<6eqb_eq!#87?leb_!#I[92ex!}K?!#NM-!uS7!#O5-!#879!sIF!#O[>>pow_po!#FN&!sN<:pow!#Fr'!|wI4!{a>3Pol!#f}>1Z03!z%l@!#Q7%_val!#l7p?!t$'op!t#$".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  The PreGo ctx shape: base/extra/match are type-pinned.
   ========================================================================== *)

Lemma it_pre_go_ctx : forall ty lens codes root0 t0 c st,
  it_pre ty lens codes root0 t0 = PreGo c st ->
  x_match c = (if Z.eqb ty CT_LENS then 257
               else if Z.eqb ty CT_DISTS then 0 else 20)
  /\ x_base c = (if Z.eqb ty CT_LENS then lbase
                 else if Z.eqb ty CT_DISTS then dbase else x_work c)
  /\ x_extra c = (if Z.eqb ty CT_LENS then lext
                  else if Z.eqb ty CT_DISTS then dext else x_work c).
Proof.
  intros ty lens codes root0 t0 c st H.
  revert H. unfold it_pre. cbv zeta.
  set (cnt := it_count (Z.to_nat codes) 0 lens zzero).
  set (mx := it_findmax 15%nat MAXBITS cnt).
  set (wk := snd (it_sort (Z.to_nat codes) 0 lens
                    (it_offs 14%nat 1 cnt (zset zzero 1 0)) zzero)).
  destruct (Z.eqb mx 0); [intros H; discriminate|].
  destruct (it_kraft 15%nat 1 1 cnt) as [lft|]; [|intros H; discriminate].
  destruct (it_incomplete ty lft mx); [intros H; discriminate|].
  match goal with
  | |- context [if it_enough ?a ?b then _ else _] =>
      destruct (it_enough a b)
  end; [intros H; discriminate|].
  intros H. injection H as <- _.
  repeat split; reflexivity.
Qed.

(* ==========================================================================
   2.  The base/extra vm bridges, stated over the [mkCodeT] projections
       so the u8/u16 casts are inside the checked values.
   ========================================================================== *)

Definition len_pin_ok (w : nat) : bool :=
  match nth_error length_base w, nth_error length_extra w with
  | Some b0, Some e0 =>
      let e := mkCodeT (lext (Z.of_nat w)) 0 (lbase (Z.of_nat w)) in
      (c_op e =? 16 + Z.of_nat e0)
      && (Z.land (c_op e) 32 =? 0)
      && (Z.land (c_op e) 64 =? 0)
      && (Z.land (c_op e) 15 =? Z.of_nat e0)
      && (c_val e =? Z.of_nat b0)
      && (3 <=? b0)%nat && (b0 <=? 258)%nat && (e0 <=? 5)%nat
      && (b0 + 2 ^ e0 - 1 <=? 258)%nat
  | _, _ => false
  end.

Lemma len_pins_chk : forallb len_pin_ok (seq 0 29) = true.
Proof. vm_compute. reflexivity. Qed.

Definition dist_pin_ok (w : nat) : bool :=
  match nth_error dist_base w, nth_error dist_extra w with
  | Some b0, Some e0 =>
      let e := mkCodeT (dext (Z.of_nat w)) 0 (dbase (Z.of_nat w)) in
      (c_op e =? 16 + Z.of_nat e0)
      && (Z.land (c_op e) 64 =? 0)
      && (Z.land (c_op e) 15 =? Z.of_nat e0)
      && (c_val e =? Z.of_nat b0)
      && (1 <=? Z.of_nat b0) && (Z.of_nat b0 <=? 32768)
      && (e0 <=? 13)%nat
  | _, _ => false
  end.

Lemma dist_pins_chk : forallb dist_pin_ok (seq 0 30) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma forallb_seq_at : forall f n k,
  forallb f (seq 0 n) = true -> (k < n)%nat -> f k = true.
Proof.
  intros f n k H Hk.
  rewrite forallb_forall in H. apply H, in_seq. lia.
Qed.

(** The projections of [mkCodeT] ignore the bits argument, so the
    checker's b=0 instance speaks for every bits value. *)
Lemma mkCodeT_op_bits : forall op b b' v,
  c_op (mkCodeT op b v) = c_op (mkCodeT op b' v).
Proof. reflexivity. Qed.

Lemma mkCodeT_val_bits : forall op b b' v,
  c_val (mkCodeT op b v) = c_val (mkCodeT op b' v).
Proof. reflexivity. Qed.

(* ==========================================================================
   3.  Coded symbols are in range.
   ========================================================================== *)

Lemma code_for_sym_lt : forall (L : list nat) (sym : nat) cw,
  code_for L 15%nat sym = Some cw -> (sym < length L)%nat.
Proof.
  intros L sym cw H. unfold code_for in H.
  destruct (nth_error L sym) eqn:E; [|discriminate].
  apply nth_error_Some. rewrite E. discriminate.
Qed.

(* ==========================================================================
   4.  The pins lemmas.
   ========================================================================== *)

Theorem zr_len_ents_of_tie :
  forall (cL : ItCtx) lens codes root0 t0 stL (ll : list nat)
         (ent : nat -> Code),
    it_pre CT_LENS lens codes root0 t0 = PreGo cL stL ->
    (length ll <= 286)%nat ->
    (forall sym, ent sym = it_entry cL (Z.of_nat sym) (c_bits (ent sym))) ->
    ZReproQ6P.zr_len_ents ll ent.
Proof.
  ltac2:(KReplay.run1z (kr_t_KeyPins ()) [] "#+M`p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000g001PS10g002iS11Q11g003Gg004`g006?S12g006_S13O1Q13g007>S14pB1!sf%8YS15g0093g00:Sg00<2S16f6f5f4f3O5g00=Rf7f2O2O3g00?2S17g00?LS18Q13f2O2g00?lS19Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Fg00@KS1:O1O1S1;O1S1<O1S1=O1S1>O1!s$5S1?!s=7!sE,@!sE?!s$~!s$~!s$~!s$~!s$aS1AO1S1BO1S1C!sUE!s$9S1DO2Q13Q15Q14f3f0O1g00@jS1Ef:g00B>S1F!s<&B^S1G!sJ%O1O3O3i203sympB1120g00D9Q16f9f8f7f6f:f5f2O8g00EPS1H!t1$1g00EkS1If:!sy$GKS1J!s=%GkS1KQ16Q16O2S1Lg00HHS1Mg00HfS1Ng00IKS1OQ!s%4g00J0S1P!uG%QO1S1RO1S1SO1S1TO1S1UO1S1V!sF%WQ!t@$Q!t;$g00JUO2S1Xg00L6S1YQ1M!t#'N!s+$!s}&Z!vO%n010!s#$20000!s41S1[O3Q!u`&0g00LTS1\f:O1!tA$0Q!uK$N3S1]!s7'Xg00OQS1^g00PoS1_f:!t2AO3!t++RNS1`!t+3SnS1a!t+/UKS1bQ!t#GO2O2!u4'1Q1If;O1Q!uI0Q1\!s;%!t>&Q!u?-Q1^Q1_f;!u5IQ1`!sp2!u',Q!t~%!spDO2g00VhS1cf6f5O2f0!u1,=!u17>!u1A>!u1M>!u1A!spD!w/,!tg$?!tgA?!tgM?!tgA!spFcf:f9!vk+!tm$A!tmAA!tmMB!tmAB!spCg00X?S1d!xT$[!s+$5Q11f0Q1WO3i211zpB0121g00X]S1e!sI$WO2S1fQ1IfCO1f5O6!y>,CO!sF$3Q1d!tX$!u\=D!tjA!sR$5Q10f0Q1]O3!tU%Q1e!s?$]O2Q1\fDO1f2!tM&0!s7&!sT$!tM4!v94E!tMNa!tM3aO2Q1`fE!tM1!s7$!sT$Q13Q12Q1JO1Q15g00Y7S1g!s9'O1S1hg00YYS1ifBQ1?f1!wQ$[6S1j!sL'f0!#JC%[XfCf2f1f0O4g00]1S1kf2Q!#JO$C!#3k$dQ14Q1EfJQ1Ff3O1Q1GfCf3!#9N$S1lQ1!sa$IS1m!|7$kf4Q1AO2S1nQ!#9@,]cS1of0O1Q1YO3S1p!s@+_<S1q!s@%Ff4O1!#54&m!se'3!sx%3S1rQ1Hg00`VS1sQ1pO1S1t!sL$s!st+`oS1uQ!t9'MQ!#9K$vO2!tF&wO1!#67,!sP0SO1S1x!sP&!sz+!sK2UO1S1y!sK&O1O2S1zO2!u$/7Q1Bf4O2S1{g00aMS1|!w{$3Q!s/,!tO%gQ13O1g00agS1}!#O]$bES1~g00clS20f6Q1BO2S21O3Q1jQ13f1O2S22O3S2!sm2Q!sh'dCS24Q!sY-0O2S25O3S26!uq-of2!tJ$ekS27Q1xQ!#>z$O2S28!#73+!uu'2O1Q!vd+!sC8y!sC?MQ1N!s%'!#=;$29!s,%:O2!tH'!sa/q!s^%Ff1!s?+7Q1<f1!#75%7f1Q1C!s3+0Q1>O2S2;Q17Q20g00fHS2<f1g00f_S2=Q1;!u~%>O2Q19Q1:!ua%?!sl$!s$%S2@!s1'!s$%i222e0!}V$!s4$32b!s4%!#<n+!z=%wQ!xs'!s]%41c!sN$4Q!#5V%W!s+$!y6%n!wK/Q1J!|O%g?S2AQ27!{k&!vQ$P!tr%Bf0O2g00g\S2CQ1YQ1GfD!|8$1S2D!|D+S2E!st+i8S2Ff0!sB'2Q2CQ1`fKg00iUS2G!s?&!v1%HO2Q2DQ1\fKQ2HO2O3Q2C!tY$v!xE$S2I!sF$YO3S2J!#51=1S2KO1S2L!sR&M!x<+Q2K!~>:r!s+$sQ2MO1S2N!s4&!yW+2L!z5,S2O!}s22LQ!}g92LQ!}[12PO!}[0{Q!}L8!|c%!|61!vs%Q!wd+6!wd1Qf2!v~&!w_$!sF$O1S2R!sR&O3S2S!sj'Ff2!s='!wZ'MQ!wU%6O1f!zC$TO2Q2RQ1\fMQ2T!wU+I!s;$!u}$U!wJAVO1S2WQ!}}42W!}y:2W!}u:2WQ!}W<Q2V!}X/!|J3!|D'!|>1!xO%2OQ!wV'!sQ+1!#<F&]!s+$!|9<!wN$B!#>g$2XQ!{Z'Q2F!|t$!{V&S2Y!{Y'Q!{T+!s[&Z!{U$f0Q2ZO1S2[O3Q!{<C\O1S2]!wD&^!uy-\!{<C^O1S2_!{<4]!{</`!{<3]!{<;]!{<3a!{<gQ!v7&bQ!zg-!vl&!zh$S2c!zk5!s[&d!zl$f2Q2dO1S2eO3Q!z^CfO1S2g!z^6g!z^;g!z^;g!z^?f!z^V!wq$2`Q!vx'!z^5a!z^C!zS/!zD$2[Q2DQ1]!z/$!z+FhO1S2i!y3&j!uG-h!z+CjO1S2k!z+4i!z+/l!z+3i!z+;i!z+3m!z+d!yy/!yj$2eQ2R!v:$!yU$n!yUFoO1S2p!yU6p!yU;p!yU;p!yU?o!yUV!wB$2lQ!vI'!yU,g00j2f3Q1A!v_&k!s3&S2qQ17Q1Af!xB,n!s8&4!w3,kf5!sU&r!vw7!#:;&5!#:;-!}Y&s!#:<+Ef5!#:<$t!sS&O3!~P35!xZ%u!s[$a!~N&5!~N+vO1S2wQ2t!w{$!s4$x!#:@+t!w'$!x-AyO1S2z!zL&{!w7-y!w7%5!#Iy7!ut$3!{O'{O1S2|!{O4z!{O/}!{O3z!{O;z!{O3~!{O17Q1Bf5O2Q!#I@A!#HQ$Q1~Q20f7!#I1$30O3Q22O!sQ924Q!sG%5!z<0!xE47!xE531!xE,Gf7!xE$32!sS&!xE57!#?Y'!xB'7!xB'33O1Q32Q1]Q33!{T%!x<$32!x<E34O1S35!}D535!}D:35!}D:35!}D>34!}DV!y7$2}Q!x>'O2O2f0Q2rg00jZS3!#4Q$kf6!}L&!#4^E1aQ2dO1Q2RQ!#4[F37O1S38!zP%39!uF-!wD$!#DO%!{S4!t_$3S3:!{H&39O1S3;!{V338!{V-3<!{V238!{V:38!{V23=!{V66!{VR8!{V&>!{VC>!{VF8!{V/S3?!zg$!{V,Hf8!{V%@!sS&!{V58!{V48!{V+AO1Q3@!{V$A!{V/@!{VFBO1S3C!{V6C!wR/D!sB4!w7'S3E!sB3!{\>!t<$F!{_S!y@%3<Q!xG'O2g00k4S3G!#Ct&g00kVS3Hg00l:S3I!s>-lVS3JQ1WQ2QO2Q2bO3Q31Q1JQ3HQ3IQ!wS'!sJ%3?!|G&kf:!#:>$3K!xG5f!#4Z,Jf!#uw$3LQ1F!s2$3S3M!x,3:!x,4:!x,+NO1Q3L!x,$N!x,/L!x,6S3O!x03PO!#\r$!w,-!s9$!t[&O2O2f1Q3I!zI&9!zI1!vE+m2S3RQ!ud-g00mMS3SQ1Y!t0&S3T!sA+nd!t0'!t9,S3UO2f4Q3RQ3TQ3UQ!#d3%YO2S3Vg010<!sR&g011WS3WQ3KQ3I!v,+!#oe$VO1S3XO1S3!s_$Zg012>S3[!}R$1Q1kQ1FQ3Ig012cS3\f:!sf+!t=%!w4&S3]Q1AQ3Y!s>&!st%^O<S3_f4O4S3`Q3ZQ3WQ1kf;!#a[%LO2S3aO2!td&;!uT$Q3aO1S3bO2S3cQ!tW4Q3\f;!sT+!tR';!x`$3aQ3b!tO'bO2O<f8O4S3dQ3c!tI$7!tG&MO2S3eQ1D!zI&FQ3eO1S3f!v4'N!s%-RO!#vF-3gO2S3h!tg-7!sf$Jg013ES3iQ3eQ3f!tT'fO2Q1DQ3g!s7'!se$jO<fJO4S3kQ3hg013gS3l!tj&NO2S3mO1S3n!tj$Y!t,$m!w'%oQ3lf>O1!s@+f>!s?%p!y?$14LS3qg014lS3rO1Q12Q3r!xp$5XS3sQ11f!sU$tg0166S3uQ11!sE$6TS3vg0178S3w!s;'7cS3xg018BS3yQ3yg018bS3zg019BS3{Q!sQ&Q3xQ!sG$Q!sB%fS3|!t^%:QS3}!zU,~g01;4S40g01;[S41!sA$PO2S42O4g01<>S43O7S4!s3$^S45Q3yO1Q3v!t:7Q!tQ9Q!tL'=@S46Q11Q42Q!tU&!}B+47O3S48g01=cS49!sF'WO2S4:O4Q!tU%;Q!tP&g01>JS4<!t>844!tX@Q42Q!t0,MQ!#zy6Q1OQ3X!z$/!z-&4=O2!t]&O7O8O8g01>n!t;,zO2S4>g01?Pf0f2!y}$Jg01@BS4?O2Q15!s6&bf0f2O2Q4?O3dg01AN!w^%f1O3O4S4@i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128!{B$JQ1Yf0!~-%27f!w50A!vz&BQ1H!sP&2!sP$f2Q!uZ$2!$9e$!s++128!#bb$@O1f1f6O3i297__arith!tQ$9i2:5cstr0!s5$:i2;4cstr!s4$;i2<5Hlen!sC%<i2=5Hsym!s5%=i2>4Hlt!s4%>O2O4O4!th$!#9w03M!#8>4M!#8>1ei2?1H!u}$?f0!}R&WQ3QO2g01AmS4C!t$7O!t$5O!t$0S4D!#=$%ZQ4D!ss$BXS4EQ3KQ4D!s<%Q3_g01CAS4FQ4DQ4DQ1ep-0!sV$O3O6Q!#6u%!#5X$kQ3hQ3nQ!#3M,pp-0!x&$qQ!#37-Q3tQ!~{&!}2W!{X03YO2S4G!{'&Q!~1^Q4:Q40Q48!sr2g01CgS4H!s`7f3O6S4IO8O8Q4>Q4@!{E%!{9%!{0%!{$%i2@4__p!{6%@!v5'If0!u7$!xC&4AO2f3!zh5!s+$@f0!wu$I!zt&!s_%!#F#5!#@6&@!#@63@!#@6&4JO1Q1GfP!sK$1S4KQ1]Q4J!#@A,4K!#@A64L!yn4!s9%!t=%!#Cm%!|d%5f6O4!|Y%!|P%!|H%!|?%!|6%!|-&4!{E,i2A1bn200212A000010211000!s'$!sV$3!s+$AO3i2B3Hlt!sc$B!#u\$7Q1Af5!{4$DK!#MS%g01DnS4MQ3:Q1sQ3!#CF$4!#lp$3f7!#L?$4NQ1sQ4NO!#os'kf8!#N;13C!#Ar$4O!s7'FQ!#I[&O!#M?28!s~&P!s9$sQ4OO1S4Q!s4&3DO!#M%1C!#M%03E!#50$RO!#Ln48!#LnQ:!#Ln$4S!#LnA!sG%!#LnA!#Cd&!#6x%T!yh&UQ3MQ!#FP34VO1S4!#l_54!#l_:4!#l_:4!#l_>4!#l_U!wR%3DQ!w&'O!#T2$4PQ1d!v[$A!s+$5Q1hQ1ifKQ1?f0O!#zY$!$$<%9O!vm$kf1Q3aO2!z?&!wv,2q!vi?3O!#Y12!#KR+M!$$V$S4X!sP&!#PV43!~?43!~?+YO1Q4X!~4$Y!~4/XQ!#PVC4ZO1S4[!{Q&\!w'-Z!w'%3!{V83!{V&]!{V'\O1S4^!s4&!x5,[!#QC,4_!{l24[!#Uo94[!#Uo14`!|#63O2S4a!|&P5!|&&b!|&&S4c!|,<b!|,&S4d!xE7!#cS,O!#cS%4eQ!#cS2u!wQ$wQ4eQ!#b},4e!w_FfO1S4!#n\54!#n\:4!#n\:4!#n\>4!#n\U!xW%4_Q!w^'O2O2i2C3HgepB112Ci2D4H!$C,&Di2E3Hcf!s3$E!sq$0!|x,JQ1?!#e&%!|y,8!|y&!}M$8Q13fK!tK%7!s8$AO2S4hg01ENS4i!uF$k!s?'!}:>Q1AO1S4j!#5%-k!|R&l!x>,L!sN$O1S4mQ4j!}A24jO2S4n!}@,4j!sh&oO1S4pQ4m!}?$!s4$q!xa,m!xa3101!s41S4rO1S4s!|<&t!wj-rO1!tX$!}>3!uj&3S4u!}?'tO1S4v!}?4s!}?/!$3B24s!}?;s!}?3x!x[%S4y!}B/!w?&!}@M!u/$!}A$z!#:EBz!#:E<!w{/N!w{+{!w{/!wp%4pQ4{Q!wU/{!wUF|O1S4}!}86}!}8;}!}8;}!}8?|!}8V!xP$4wQ!wW,~O2Q36Q4yQ4~Q3GQ!{@&!#^l%!{N'50!#EU&kO2S51Q4lO3Q4l!#_>%50Q5!y2$!yg+!w91!#_#-P!w8'52!w8$S5!w;452!w;/52!w;DO1S54!z,&!{&354!w=,!{#254!{#:54!{#1!s$%f1Q50Q!#Mb$!u_553O1S55!tT;5!tT=5!tT;5!tT5S56!#4Z-3YQ3YO3S57Q!s?$4EQ4uQ56Q!s7$!#[i,5!|-&F!s_%O1!|y%g01Eh!t@'!yb$!z'-5Q13f1f0O3g01FEf!$Ao%i2F1y!yn$Fi2G1x!s1$GS58!#_e%3^!s/+O<S59Q4F!t`$6!#P$%56!#P$&WQ50!#c0%3Y!#6\,5:!z4&;!u8$1!u`$IQ11f!$9v$G!s4%!#YY$FhS5<Q3I!tm&!#MT$F!sN&4kQ27!s_0YO1S5=!t;/>g01GFS5?!t8&!s%/!sc1!s19!sJ$!s%$e!t`%Gl!tk+HOQ27!th&4O2i2H1m!s]$Hi2I1n!s1$IQ4jQ5=g01I3S5@!wx'!s%%F!s%$!tQ93!#b\+0O1!~J&GS5A!wF0B!ub'!s-,!s\%!ux,COBS5DQ1W!s%$fO<f0O4Q5;!#d[$!#<;+RO2S5E!#YT$3YQ1FQ5EO1S5FO2S5G!#dX7!y&,5EQ5F!tJ&!sX%HO<f6O4Q5GQ3WQ4hQ3J!{7&2S5I!#cf4Q3i!yy9J!sm%I!#e8/TO2S5K!#e8-5KO1S5L!#d0$5M!t/95KQ5L!tu'LO!#dj&3jO<fQO4Q5MQ!#dW'UO2S5NO!#d:+Q5N!wO$-0!#Wu2g01IXS5O!#Ut%!#X#^!#b-$GQ47O3Q49Q!#ac'!#X#'!#W-92O6S5P!#W+A@!}Y$;f1!#V[,!#VU%57!#5J2!#7{'V!#7{%!#?U$1S5Q!#5^:Q!#5^<Q!#5^:Q!#7475O2!#V8,!#V2%i2J4Hge!#U\$J!#V@$i2K2H!s8%K!#VF-Q51g01J6S5R!#C%&Q3H!#;/&jO2S5SQ3I!#C1'5TQ4nO3Q4n!#;=&SQ5T!#;=C4pQ1GfT!#;='UQ4qO3S5V!#:~&U!uP$S5W!#:s4X!ve;X!ve=X!ve;X!#:s:S!#:s<VO1S5Y!tT;Y!tT=Y!tT;Y!#:s6Z!#:s$57Q!s1$!#:e%Z!s7%Q!#9:%ZQ5Z!#9:&Z!#9:,S!#cv&YO2S5[!#9&,J!#8I/!$dz$1Q5<Q3J!#8}6S5\!#5['!#7;$Q5B!#5d&[!t:$!#e2&5:O2S5]!t:>!sr0kQ5>Q5DO<f5O4Q5]!#6X2!yu$^!#6X/^O1S5_O2S5`!#6XB^Q5_!#4a&!sX$aO<f;O4Q5`!#6X%5IQ5J!s9%!#5|0!vQ$b!#5|/bO1S5c!#5|%d!#5|9bQ5c!tA'c!#5|0VO4Q5d!#5|+ZO2S5e!#5|/e!#5|9Q!#5wg!#ey$!#fm3!#5QI[!#5QK!~7%[!#5Q'q!#5Q$f!|<;f!|<=f!|<;f!}j86!#5Q6!#5I0L2H1!s2$L!s+%!#5O%K!#5O$TQ3R!~M33SQ2IO1S5g!t=&S5h!u:4!#VD,O1S5i!u=1g!u=,S5j!s`4!u@,S5kO2S5lO2S5mO!#s:$!$>[%3RQ5hQ5m!sa'!#t\4!$Y;&!#tR,5n!t#$g01JXS5o!zU$n!se$1p-0f0g01K4S5pg01KQS5qQ5pn0112100030!#6u$!s'$i2M1e!vH$MS5rg01KmS5s!#s\$6Q!sg$LIS5tQ5pf0O2S5ui2N2H!wU%N!s_$LQ5he!u=$iQ5l!u='v!xK%!tj%1vQ5rQ!s~/Q5u!si1i!si%jQ5kQ3V!sl'y!sl0y!slDkeO4!s$%!#8-9WO1S5v!zp;v!zp=v!zp;v!zp7e!z;,n211!#l#C!#=;+!sUHO3!$gn%C!s+$D!s+$Ef9f0f7f6f3O9!xA%!#lo$sQ4PO1Q!#[H&f9!#[G=!$/W%!#@x+If!$`H$5wQ!$0+$O!#eJ39O!#eJ29O!#eJ%5xO1Q5wQ1]Q5x!#eJ,5w!vO$!#`i?5yO1S5!$Dh%5!$Dh,5!$Dh%9!#eJ7!uT$3S5!$D]&5{O1S5}!xZ4!$Dk-5~!x]3!$Dk:5!$Dk260!#=j%61!#eM/9O2S6!#nQP;!#[2$63!#[2A!sG%!#nQA;O!$Dq364!xE,Kf;!xE$65!sS&!xE5;!xE4;!xE'66O1Q65Q1]Q66!xE-65!xEE67O1S68!#[v468!#[v968!#[v968!#[v=6!$BQ%!#[vJS69Q1HQ!y@%5~Q!xG%S6:O2S6;O2Q4iQ61Q6;Q36Q69Q6:Q4CQ6!#zF&!{n+!#O,8B!#AP$f9!|,+!#R%&!s\$S6<O<Q3W!zo$|!}k%!u@&!sU%3YO3S6=O1S6>g01LhS6?Q5|Q6=!#XC?58!t@,6<!#PS,O3f0O4Q6>!#AT&Af:!#AI$3YQ!$8q'6@!#QL@!$9R+3]O<f4O4Q6@!$%2>Q!$%/uGQ40Q42!$$|Hg01MQS6A!$&?Vg01N5S6B!#BJ+O6!t=,!#C%E!tr'S6C!$%TD!vI$JQ3!$1V$!x?$f!xv%Q5p!#C8$!z9%f!$1@A5f6O!#9-$!$#Z@Ji2O4Hn!#PZ%OO4!{C$GQ!#zm%!#dP&!s4'!#PD$TO2Q4UO3Q64Q!$Db'!#40$<!#40-S6D!s^/6!$07%!#6&$>O2S6E!#6&O@!#6&%F!#tQ&6G!#6,;F!#tQ&6H!#604f3!#5k%4K!vO&O3S6IQ4L!#4f2JO1S6K!#4f5K!#4f:K!#4f:K!#4f>J!#4fP!$F;-=!w91L!w9%!#RK$!w#;!vW%!v926IO1S6M!uc6M!uc;M!uc;M!uc?I!ucOS6N!yM%!#6q'!$B&$6OQ!s@$4EQ6EQ6NQ!s7$!#70A>!sf&!#70+!ss$O<S6PQ5<Q6NO1!#Sw$6E!sw$P!#56$O!#7M%15Q13f!#w:$S6Q!#7Z1?!#7Z'RO1S6SQ6?Q6QQ6R!#7UB?!sd'!te+?!#=X$!#7a-6O4Q6S!#7a+@!#7a-@!v2%T!#7aA@!sR&!t7,!s_$O<f:O4Q6T!$Ip%AQ!#d0&1FfAO!#cR%6U!#TR7fA!sL'!s{+A!u4$!#d;$5HO<f>O4Q6U!#TC/SO2S6V!#TC-6VO1S6W!#TC$6X!uA96VQ6W!t8&6WO!#TC/PO4Q6XQ3lQ5KO!#T9&5LO2Q3lfDO!$H],DO!#TJ%!#:9W6C!$;eB!$Eh+Q!$:sF!s+$!$:k'JQ1Wf0O2S6YQ4B!$:fC!{}'F!yI%!#6NMH!#6N%ZO3S6[!#EU@Z!#EU6!#E0'XfHO1!~4%H!#6K$\O1S6]!#3R5]!#3R:]!#3R:]!#3R>\!#67P!vG&f7f8!$<BG!#Vi$O!s+$!#e-0!#:r%LO2Q!#e1$!#3S&Q3HQ6O!|K&>O!#Gd$!#H0+!#3w$3!s7,!~I&J!#em+!$?Z'!$@2+!sj$1!#<&&!w|$^!xZPD!xZ&_O3S6`!#<,%a!x]<_!#<,'b!x`0!#<,-!#J@&D!tn&S6cO1Q1GfT!|n$1S6dQ1]Q6c!#JK-d!#N;$6e!#JN0S6fO1S6!$1J56!$1J:6!$1J:6!$1J>6!$1JQf1!w[,!#5,$4CQ1kQ20fB!vq&hQ1@O2S6i!$Yw$N\S6jQ1Y!v<&B!v<&O2S6kQ1!%5<$OQ29O1S6l!vF%m!#Ja/!#d,,6hQ6kQ5?!xM'!#v4+g01O9S6nQ!#v<%F!s@&!tI'!#fy%!u@%!$Le$IS6og01OYS6pfB!tj+!#7[&B!#99$q!#;t'OBQ1@Q6m!#6l&mO2S6r!#Ky$6^!v5,!s_&s!#<jA!t@+6qO<S6tf8O4S6uQ6s!#<K/C!#<K%vO!#<K0C!#<K'wO1S6xQ6?Q6vQ6w!#<KBC!sd'!u`+C!#<K4:O4S6yQ6x!#<N+D!#<N-D!uZ%z!#<NAD!{v+!t:'D!#<N%>O4S6{Q6z!#<Q%E!#;M%VO2S6|!~J+E!u5%6|O1S6}O2S6~!#<c8E!sT+!t8'E!uL$6|Q6}!wx'}!tI$BO4S70Q6~!uR&5^!#<d'5_!#<\$71!#iy9^Q5_Q5a!#<T-TO4S72Q71!#it+XO2S73O1S74!#<R'Q7!#Xz$75Q3lfH!#<l-H!s?%6g01P@S77!|;,I!#3Q&78O!#[$&3IQ1YQ!s7%5!{I,78O2S79Q78!%N>&3JQ78Q1Y!sO+79!#ZQ$2O2Q!}I/J!}I+!#di$!#<g%!|f'PbS7:Q3rg01QBS7;g01QnS7<!sD%RWS7=!sR$>O2S7>Q!s?$Q!s:&=O2S7?!s:1<O2!s1':O2S7@O3O3S7AO3g01S@S7BO2!#?l&O3!#|;,SlS7C!so$!s+$!$aO$2O2f3!#mZ&O4f!sD13O2S7D!sG/O4!#@]Ag01TJS7E!#@W8!$_19!#|k85O6!$VoC6Bg01TnS7F!s7$!w=%QO2S7GQ4:O3!$_+'!tJR6O6S7H!tMFQ3~!#TA&7I!t7%!$X:^!u7%ZO2S7JQ40!$YD&gO2!$YAf7GQ49Q7J!srJ!#X2V7GQ!#X,:!#tG\6!u3'7!x@+!#Y+I!$]%,6m!$e'+8!s$'!$[eBP4__x!#;=$Pi2Q4__x!#jU$Q!#H4$i2R4__p!sH%R!~\2!#3y$f!$Z4%f0Q2Gf!#32%!#3k$f4!sA+!#3a'3Jf3!x_$Q3If3!%1G$!sJ$4!#ZX6Q27f5!#T_+O2S7KQ3If5!ue$!#Ib1!s+5!#It&P!s+$Q!#J$$!s+$Rf!t0$!#59$L!#6G'L!#5h$!#6D%LO2Q1F!#7]%]O!%MW%LO1f1f2f5f6f8f>O!#G4$9i2S4z258!s4$Si2T4H!s4'T!#G\KLO4Q6ig01UQg01ViS7MQ1@Q20fC!#Av$7Ng01X=f0O5!vV$JQ7MQ7NO1Q4?O3Q6`!#Eu+e!s1'f0O2S7O!#F:4!#Fk$E!t$$O3!$Vd$g!s?$!sP9G!sP0!tL$!sV&Jf1!s1+!#G?+20fI!sY&S7Pg01YSS7QQ!s%81K!#M:&aQ1FQ20fJ!uh&RO1S7SO1Q1YQ1]Q7SO1O3S7TO1S7UQ28O2!sc$uQ7U!#F{'2!s;0y!s;6!#Fs-!yn$V!sB$qQ!t#%WQ!#Fu%2O2g01Z1S7X!%S5%O2Q7X!%S4%!s2%!%S3%7Y!s5$Q!%Rb'g01ZQS7Zn10112G00021112200Q!s;4300!x1%!#K~'IO2S7[!#K~Bf4!#QA?20fK!wI+\!#QK8!#Ka&K!{m+]O1Q1Gf[fK!#Q_$]Q7]!w<%^O1S7_!#K?47_!#K?97_!#K?97_!#K?=7^O!#K?;S7`!#KB6i2U4Hpin!~=$Ui2V2Eb!s2$Vf1!{:26[!v#&!{%0Q7P!zV4!y'$!x{%2O!xj'Q1<f2!xj'2!xv+!xl'0Q2<f2Q!%Xg0!sL+!x{7!xf%!wy'7R!}>'O1Q!}m17\!}[?!x]%M!}[@!}5MO!sn%1S7a!}2,a!xt%bO1S7c!}20c!}2,S7d!s>0!}5'S7e!s>/2:O2S7f!};-!}8'b!xk%7!#Fx$g!w;+7O2S7h!w>%7!vp$S7i!wA47!wAU!}%'OO2S7j!#V%DjQ13f9O2!#Up$7k!}I5!|v?Q!|v+l!|v%afQ!|v+l!w$%mO1S7n!|v6n!|v;n!|v;n!|v?m!|v;S7oO!#U:7!|n'W2E!$_J$W!|n4!zM/N!zM&!}$/!zC>7cQ2!%dk&!#6}%Q!ye$!yR'!yG%!sA+!y3$!y%$!xw$Xf!#K1$!x~2=Q1;!#7a%!y,44?O3g01[1S7p!|&KP!|&+q!|&,q!x$%rO1S7s!u<,2!{B-uQ7s!#:B6s!#:B6s!w~+2!|,1r!wz%8!#4?/8!s2&f8!#:7,2!v'&S7t!v-,8!v-&2!v-6S7u!#3>$H!wq't!|1&!s4%u!s4$O2!sG-!vPIQ!vP+v!vP,v!vP%wO1S7x!vP,3!vP1x!vP7x!vP7x!vP+3!vP1w!vP%9!vP09!vD'9!vP-3!yU'!ul/!vX'9!vX&3!vX6!#3P1RO2!#3MI<!#3M%!sC86O2!#3R@T!#3R'y!#3R$dfT!#3R'y!v~%zO1S7{!#3R5{!#3R:{!#3R:{!#3R>zO!#acP0!yYQS!yY+|!yY,|!uY%}O1S7~!yY,5!yY1~!yY7~!yY7~!uW+5!yY1}!uS%;!yY0;!yM';!yY-5!yY?<!yY&6!yY<!#447!v+5U!v+'80!v++8!w[$S81O1S82!v+,7!v+082!v+682!v+682!v++!si/qQ8!yx$Ff=!v+0=!ux'=!v+&S83!#=A%>O2S84f!yI-JQ83!v@/84!#3aE!u}5V!u}+5!u},5!u}%6O1S87!u},8!u}17!u}77!u}77!u}+8!u}16!u}%>!u}0!#9u&f>!#9Y-!xw+f8!v,$!#361WO!#36JA!#36>;!#36BY!#36&88!#36$ifY!#36&88!vV%9O1S8:!#3648:!#3698:!#3698:!#36=89!#36k!y-5X!y-+;!y-,;!uV%<O1S8=!y-,:!y-1=!y-7=!y-7=!uT+:!y-1<!uP%@!y-0@!y-'@!y-9;!y--!~c5!uY5Z!uY+>!uY,>!uY%?O1S8@!uY,<!uY1@!uY7@!uY7@!uY+<!uY1?!uY%B!uY0BO!~T$AQ7XfB!#?7$8B!~T2A!~T0B!~TC!un5[!un+C!un,C!un%DO1S8E!un,=!un1E!un7E!un7E!un+=!un1D!un%C!un0!x=7C!#>U6\O!~EKF!~E?@!~EC^!~E+F!~E%nf^!~E+F!vJ%GO1S8H!~E6H!~E;H!~E;H!~E?G!~Ei!xw5]!xw+I!xw,I!uS%JO1S8K!xw,?!xw1K!xw7K!xw7!$9?+?!xw1!$9;%E!xw0E!xw6F!#=s<!uJ5_!uJ+L!uJ,L!uJ%MO1S8N!uJ,A!uJ1N!uJ7N!uJ7N!uJ+A!uJ1!%I=%G!s<%S8O!uM&GO2S8P!~#2O!~#0P!~#@!u_5`!u_+Q!u_,Q!u_%RO1S8S!u_,B!u_1S!u_7S!u_7S!u_+B!u_1R!u_%H!s<&!#C001<fH!}p4aO!}pKK!}p?E!}pCc!}p+T!}p%sfc!}p+T!v>%UO1S8V!}p6V!}p;V!}p;V!}p?U!}pf!xh5b!xh+W!xh,W!uP%XO1S8Y!xh,D!xh1Y!xh7Y!xh7Y!uN+D!xh1X!uJ%J!xh;K!}a7!u;5d!u;+Z!u;,Z!u;%[O1S8\!u;,F!u;1\!u;7\!u;7\!u;+!si&S8]!u>'[!u>%LO1O2S8^!}R2]!}R0^!}R=!uP5e!uP+_!uP,_!uP%`O1S8a!uP,G!uP1a!uP7a!uP7a!uP+G!wO5!uX&`!uX%MO1!}C4fO!}CKP!}C?J!}CCh!}C+b!}C%xfh!}C+b!v2%cO1S8d!}C6d!}C;d!}C;d!}C?c!}Cc!xY5g!xY+e!xY,eO1O3O1S8f!xV,I!xV1f!xV7f!xV7f!uH+I!xV;!t_/h!t_+g!t_,g!t_%Q1FfP!xz,!}U+!uM5i!sl+h!sl,h!uM'i!uM,K!uM1i!uM7i!uM/S8j!s>,!uP'!sl$S8k!}92j!}90k!}9:!u45j!u4+l!u4,l!u4'm!u4,L!u41m!u47m!w[0!wB2!sF$!u<'L!|u6kO!|uKU!|u?O!|uCm!|u+n!|u%}fm!|u+n!|u%oO1S8!&3k58!&3k:8!&3k:8!&3k>8o!|u`!x=5l!x=+!#gQ+8q!x='r!x=,N!x=1r!x=7r!x=A!tI2m!tI+s!tI,s!|\&!uy'O!|a3!u95n!sn+t!sn,t!u9'u!u9,P!u91u!u9/S8v!s>-!u<'S8w!|E2v!|E0w!|E7!tp5o!tp+x!tp,x!tp'y!tp,Q!tp1y!w'0!|,5y!tx,!|%2p!|%LZ!|%?T!|%Cr!|%+z!|%$p+01Cfr!|++z!|+%{O1S8|!|+6|!|+;|!|+;|!|+?{!|+]!w|5q!w|+}!w|,}!w|'!#fL,S!w|1~!w|A!t42r!t4'9!#dW+90!#9J&!xM17p!tu6s!sg+1!sg,1!tu&9!#e=,U!tu%S93!tX&9!#e@,S9!#d,19!#d,/9!#d,4!tX5t!tX+!#cs+95!tX'6!tX,V!#<[8uQ96!t`,!{82u!{8L_!{8?Y!{8Cw!{8'97!{8+Hfw!{8'97!{8$98O1S99!{8599!{8:99!{8:99!{8>98!{8Z!wd5v!wd+:!wd,:!#6m&!wa'X!wa;!st2w!st+!#cG+9;!zu'!x22!$<<$!yO,!$QF$!t2,1f2f1O!$]r%S9<!s;&1f0O3S9=!s^,2f!#8\&S9>!$<7%9>!sU&3f2!sj'g01[T!t4%f1n2!%-i%0012!s-%!%9l$!$Rh&9!%L7&9<pB1!s>$1!s>$@f0!#D12y!un+A!un,A!{J'BQ1FfaO1f@!uP'Q!s:+O3Q9?Q!sz%!vm4{!s}+!#ak+9CO!#;R+S9DQ1Ff]O1f=!t&,!s:'!t&@}!t&+E!t&,E!#3h,S9FQ1Yf:!s~,F!ze%!sz<p+01@!s}+G!s},G!xp-S9HQ1Yf7!s},H!s}2!sz4B!sz+!#^q+9I!v|'J!ze,cO1O2S9K!u'/JQ9KO3!~w1JQ7X!z+07!yZ%!z%'LQ1!%P|%!sU,!y{/M!y{'MQ17!yx$2!yx+\4!yxMN!te&9L!yx1Of0!#vx%k!#vx%e!#9A$!&h@'9PQ1Cf^!u2$Q!s3$O2Q9NQ9Of0fgQ1>f[!uN%g!#kf$!sA'oQ1CfX!sA%o!s\0Q1<fqfU!sx%1<fqO2Q3R!#6e$p+01K!#6hKtO2S9Q!#6k<nO2S9R!#6n?p+01M!#6q'S!#6q']!s?&O1S9T!xu$!$AN$9UO1S9!#\K59!#\K:9!#\K:9!#\K>9!#\KMS9WO2p+01Ag01\WS9X!xY$WfrQ!s1%!v]:sO2S9YQ9YO3S9Z!sI8mO2S9[!v`D!$IX'9\!v`+\!s?&O1S9]!v`$\!v`%^O1S9!$@r59!$@r:9!$@r:9!$@r>9!$@r%s!s@+!z+$!uk$`!s6%fs!#q;$9aQ1HQ!&qC&Q2<fs!$;'8!s$5!wP%flQ4C!tI'!#3S&!$DG$S9bO1S9c!vK,!$D6'9dO3S9e!s^&!$[[$9dO2S9fQ9dO3Q3!%Kr&!sH$O1!%\;/!s9+Q!%M8$9=!%_119cQ9fQ!%]6M5AQ9b!sZ$!$fb5Q!$f]-6oQ6p!uZ&!uJ,!$a3%!s6&O2!$f;,O<Q9dQ9d!sK&9dO2!%35%!w8'r!#4-%lO2S9gO2S9h!#44-i!#3I$3J!$^{+27Q!#Ix$g01]1S9j!%EQ&P!z3%kQ1Ffl!se%!s|$m!$RH-!sS'NQ1UO1!sX%nO2S9o!$b\89iQ6oQ!sj/!vEJQ9hQ9m!$jV:]N!sU,27g01]nfr!uN&!$d}+r!t>$9gQ9l!tD92=!sm,9jg01^QQ1;Q9k!w7'kO2fl!v/&!s~,!v<$OBOB!w1'!%bQ'5COBQ1CQ9n!sh'!v;$p!%a8%9o!x'%fm!$-;$9qQ3JQ!#WR&MQ1ZO1S9rO2S9!$kQ8fm!sT+!t['m!yJ%>Q9r!tB'rO2!%T0%9!$k_$7ft!}i&t!t?&tO!tj'u!t79t!sL'!t7+t!~0&Q9nQ!uH$4O4Q9u!$k4&<fu!$~E%M!&~>,9vQ1Ffu!ye%w!$kA9<Q9v!u2'vO2fu!sZ&!tJ,!sg$O<f3O4Q9w!$kF$!#36%!$J0$S9xQ1@!$Xs$!$gN,!sG$O!$gQ'6mO2S9y!$q_89xQ6o!sZ2!~2NO!sa/!~2-O!~22!$qG%6rO<f{O4Q9y!v`'Bp+01PO!%?@+!s6%!vY$z!$qP@!sP$!sX,!tO0!}p%<p+01FO4Q9z!$qb-p+01Q!$qe$9{O!$qe/!sA$O!$qh%9|O1S9}Q6?Q9{Q9|!$qhA!s}&!sj+!t^/Q!v/%!$qq,p+01HO4Q9}!$qq'p+01R!$qt,!s6%!v%$~!$qw@!sP$!sX,!tI0R!v%,LO4Q9!$p]$kp+01S!$_7$p+01dO2S:!&GC%!s^%S!uV%:0O1S:1O2S:!$x;8!so&!sZ,!tJ-S!um$:0Q:!s>':!t[+PO4Q:2!%0&-p+01eO2S:3!%0,-:3O1S:4!$rO$:5!v#9:3Q:4!t1'4O!%0,-p+01bO4Q:5!$rW'p+01fO2S:6O!%]P,:!'$I$3lp+01V!s@-!s6&!sB$fx!s?-fx!sX-@!sX2!%4I$:7Q!$s/,p+01!$8F':!$s22:!$s22:8O2S:9Q:!$s2-:!$s2/:!$s28p+01Z!~b,11!tT,27!sF&CO1Q9jQ!#;C$|O!#;1+!}5%::!tm3:!tm3:O2S:;Q::!tm/:!tm0;!tm6!tP+D!tP/}!tP3!u-$g01_4!sH&~!w4%!t[$9kO2S:<Q:7!s7'!sn&p+01!$&j%!$hQ-!wa&!s]%=Q5qg01_\!sY,BO1!#U-$0000i2X2HapB012XQ!sT$!se'j!sX0O2S:>!t6-!sU$<f2f0f8O2i2Y1!sk%YQ:<!vc'!sV%12Y!$l-01Q7:Q3rQ7;Q!$wX&`@!s-&i!s-%aJ!#?4&7?O3Q7@O3S:?Q7BO2!sc-A!s73!$wy$>Q:!s[$!$wZ/O3O!$w^'Q!$wY-!$w+%f2!s624!$wU%4!&QI$f!sV34!sl'Df4!$wq-!$wsC!$qjW3~!$q&+9k!$tg5!scE!$u]$6l!$qg,!$sMB!$yhP!$x%H!$yK/O!}8+@Q4:O3S:A!$xG&:B!$yV<!t5@:AQ40!$y8+Q!$y8H!$w=V:@!$w=n!xK&vO2Q40!v?'NQ1Z!~@$!$zGe!$xF-:@!$xF7:B!$wlJ!s+$P!s+$Qi2Z4__x!%<%$Z!s+$@!~Q3!~t'f4!#3K&!$wo%!$sX$1f1Q2Gf!%]h%:C!#6d-C!#6d,f1!#6c+!s7%3!$wh49vf5O2Q7K!sI&5Q2Gf6!#8o$3!$weWZ!$wk$f0!#51%!#9o'a!#9o+!#6/-!%4,%!s2$!%Ly$!sS&f6f1f7f?fBp+01S!$wm+[8__sat26!%oT$[i2\!s8'!%Tg$\!s>']4z25!%@a$]i2^4H!s4'^!s+$S!s+$Ti2_5cstr!%l@$_i2`!s5$!t+%`!s+$!$xiAi2a2H!t$%ai2b3Hw!tW%b!s9%!s+5O4Q9e!%lB&!#UE&L!#ar&:D!s>$!#YD/9QQ9QO3S:E!s?3RQ9RO3S:F!#YV4f0O1Q9TQ1]!#X,$S:GO1S:H!#be+n!#3Y$I!#Xf1:!$E9::!$E9::!$E9+n!#Y@3:!$E9%t!#Y@0t!zw%9!'J1$7fn!#a7$!#U$'t!#U$%nO!#b0/!#YA,S:JO!#YD41!'Jc&!#\U&:DO1S:KQ!#ef$!s4%LO3S:MO1S:!&gz$HQ!vy%!vf-f0Q!v83f0!v79f0!v69f0!v5>!#gb1M!xn+OO1S:P!x$%Q!s4%Q!#hd$!vb'!unAqQ!uP%R!uP;!v9&:PQ1YQ!t&%S:S!ud4Q:S!xv;S!xv;S!ug:f0!u4D3RQ!#a|39[Q9[O3S:T!t5,:!$H2,mO1O2O3S:U!tU1!$H;+3S:V!sB4!u2'S:W!sB3!u5'm!|@%X!tF-RQ!#aE&S:YQ1HQ!#a>$!#a4$9q!#a4/!zx$mO!zx5S:ZO2S:[O2S:\O2S:]O2S:^O2S:_O2S:`O2S:aO2S:bO!%{m$!v%'Y!#i^$:TQ:b!s?0[!s?&UQ:af9!s1$VQ:`f;!s1$WQ:_f=!s1$XQ:^f?!s1$YQ:]fA!w:$`Q:\f!wE%aQ:[f3!s1$qQ:Zf5f7!%yE&!s$/!z|&:KQ9]Q!|Y%cO1g01ah!s;&1YQ:LO4O6Q1oQ!sC&cB!sC49\f0O6!#5k&O4O4i2c2H!%QC$c!#6P&d2H!%f=$d!#6C,N!s2-L!s2-U!s\'e2H!%1U$e!s8'f2H7!s2$f!s8'g2H!tL%g!s8'h2H!#=Z$h!sz'01!%zk%U!#p=$n2111000010!&#5$000!tH'0!t&$!sRLg!sRNh!sRNc!sR20!sR>d!s~NN!s~NL!s~N!s+%W!s+$2f0O1!~a/!$zL-!#;j$S:dO3S:eQ4!#Yh$O!#~$&7Z!#uM$:fQ5o!s7&1JQ1Jp-0f0Q5pQ5qn01!&#C$20!#u<&MQ5sQ4?f0O6S:g!sM$tQ1HQ!%#Q:!%#72!tV'!#oM$!$}/:f0O!#?I$L!uj/i2i1o!%%/$i!&$}$12I01!&{?$!sU$W!s+$i!s[-V!s{%!vG9!%7q$F!#9C$3!vA-:fQ!uS0!%4%C!uM,2O3Q!%1L8!uK8V!uF@V!uF'212Ui2j2Hw!s2$j!sb$!&3u$!%eC+1!%l-,!%['9!%ZX$!%Z:16eO1S:h!#s+4:h!#:r:h!#:r:h!#s+=6e!#=-$!$-_HS:iO2!t|$sQ!s1$4EQ6^Q:i!s7%Q6tQ5<Q:iO1O6Q!%Ue$!%T7$!%S4$!%Qo$!%P~$74Q!%P\+76!%f>}!%EyE!&Jp5!%fhR6YQ3I!%E6%!%feKJ!#<E$!#~'B!|#':dO!&,/7:e!#z@72IQ1Gf\fL!$5S$YO3S:jO1S:k!ym6k!ym;k!ym;k!ym>:j!ymO!sl%J!%fIY!&>$/!&{lG!sU$?!sULi2k4H25!#<j$k!#\P$i2l3Hn!#<G$lf0O1i2m1sn211112m!#3@&M1112I!s^$!&XT$C!tC%!#9D'!t@3iQ1`!v#$4O6Q1\!s1$5O6Q1I!s1$6O6!&vB9lO1S:l!xS&!&?1'q!s?$Q!&tM5!&t@':mO1S:!']o$!&5=,:l!#EX-oO!&5t0:l!&5t9:l!yD,!#NZ$p!xa%!tE'!&t69!&sf$!&sH2EfLQ!'W3%2tO3S:qO1S:r!z|6r!z|;r!z|;r!z|?q!z|SHQ!va%:oQ!uh'O2O2e!'|$$f@!wF$!#3C$!&=B%i2n2cw!s2$!&^T$0Q1cf@f?O2ei2o3He!#DD$oi2p3Hb!s3%pi2q3Hm!s3%qi2r2H!zA%ri2s2Hb!s2$s!#@B&!$5',!#@B'012?i2t2H!zN%t!sR?212Yi2u4Hti!t4%ui2v4Hle!u#%vi2w4Hpr!sB%wi2x3en!',O$xi2y2ll!s2$yi2z3st!#<O$zi2{2t!tV%{i2|5roo!s5&|i2}5codes!s5$}i2~4len!s4%~i302c!sj$30o").
Qed.

Theorem zr_dist_ents_of_tie :
  forall (cD : ItCtx) lens codes root0 t0 stD (dl : list nat)
         (ent : nat -> Code),
    it_pre CT_DISTS lens codes root0 t0 = PreGo cD stD ->
    (length dl <= 30)%nat ->
    (forall sym, ent sym = it_entry cD (Z.of_nat sym) (c_bits (ent sym))) ->
    ZReproQ6P.zr_dist_ents dl ent.
Proof.
  intros cD lens codes root0 t0 stD dl ent Hpre Hlen Htie.
  destruct (it_pre_go_ctx _ _ _ _ _ _ _ Hpre) as (Hm & Hb & He).
  assert (HmD : x_match cD = 0) by (rewrite Hm; reflexivity).
  assert (HbD : x_base cD = dbase) by (rewrite Hb; reflexivity).
  assert (HeD : x_extra cD = dext) by (rewrite He; reflexivity).
  intros sym cw Hcf.
  pose proof (code_for_sym_lt _ _ _ Hcf) as Hsym.
  rewrite (Htie sym). unfold it_entry.
  rewrite HmD, HbD, HeD.
  left.
  destruct (Z.ltb_spec (Z.of_nat sym + 1) 0); [lia|].
  destruct (Z.leb_spec 0 (Z.of_nat sym)); [|lia].
  assert (Hw : (sym < 30)%nat) by lia.
  pose proof (forallb_seq_at _ _ _ dist_pins_chk Hw) as Hpin.
  unfold dist_pin_ok in Hpin.
  destruct (nth_error dist_base sym) as [b0|] eqn:Eb; [|discriminate].
  destruct (nth_error dist_extra sym) as [e0|] eqn:Ee; [|discriminate].
  cbv zeta in Hpin.
  repeat (apply andb_prop in Hpin as [Hpin ?]).
  repeat match goal with
  | H : (_ =? _)%Z = true |- _ => apply Z.eqb_eq in H
  | H : (_ <=? _)%Z = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _)%nat = true |- _ => apply Nat.leb_le in H
  end.
  exists b0, e0.
  replace (Z.of_nat sym - 0) with (Z.of_nat sym) by lia.
  rewrite (mkCodeT_op_bits (dext (Z.of_nat sym)) (c_bits (ent sym)) 0
             (dbase (Z.of_nat sym))).
  rewrite (mkCodeT_val_bits (dext (Z.of_nat sym)) (c_bits (ent sym)) 0
             (dbase (Z.of_nat sym))).
  repeat split; try assumption; try congruence; try lia.
Qed.
