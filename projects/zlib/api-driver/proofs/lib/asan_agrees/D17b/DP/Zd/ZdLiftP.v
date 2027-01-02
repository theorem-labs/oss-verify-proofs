(*         (Part D, ZD_P_SMALLS,           ): the deflate small-call contracts for ZdRepP.srep_def (the twin form) on
   the plain image, the twin of               (            's E2a;                           +            ), from
   their proofs for the exact form ZdRepP.srep_def0 (ZdPendP, ZdBoundP, ZdSmallP, ZdResetP, ZdReset2P, ZdPrimeP,
   ZdDictP: the theorems named ..._stmtP0_...). U's text: the DEQ rows are its Section hypotheses (image free, the
   same rows the U lift takes), the model lemmas are unchanged. The contracts are named ..._stmtP_r11. NEW.
   r16 rider (                       , E15 M3, ZdRepP r16): dsk_legal has no di_live conjuncts (RC_prime's pattern), as
   ZdLiftU's r16 rider.
   The U text's comment follows. *)
(* (U)              (Part D E2a,           ): the deflate call contracts for srep_def r11 (the twin form), from their proofs
   for r10's exact form ZdRepP.srep_def0 (ZdPendU, ZdBoundU, ZdSmallU, ZdResetU, ZdReset2U, ZdPrimeU, ZdDictU: the
   theorems named ..._stmtP0_...).
   Each lift runs the srep_def0 contract at the twin ds' and moves its post to the model state ds:
   - the call's outputs are equal and its new states are twins again: the call's DEQ congruence row (unit E cell E17,
            's deflate half), a Section hypothesis here in the form of        's        note (rows without a new state
     are plain equalities);
   - the scalars the premises read (block ids, status, pending, gzhead) are DREL core fields (ZdTwinU);
   - the four int ranges r11 adds (dsk_ranges4) hold of the new model state: model lemmas below.
   r12 (          , srep_def r12): the new model state also passes deflateStateCheck (the RC_ lemmas).
   r13 (          , srep_def r13): and its symbol buffer stays inside pending_buf (dsk_sym; the RS_ lemmas). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Ck Require CkStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require Import ZdDeqU.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zd Require Import ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdTwinU.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdRdiDefU ZdRdiStmtU.   (* r17, image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Api14.   (* zlib 1.4: the rows of the three changed calls *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdRows14U.     (* zlib 1.4: their RS rows (image free) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdHzNewU.      (* KEEP_NOBUF, by its own Require (qualified only) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zd Require ZdPendP ZdBoundP ZdSmallP ZdResetP ZdReset2P ZdPrimeP ZdDictP.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ZdLiftP () := KReplay.lz_vm "##poI:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C;!t-T4D17b2DP2Zd6ZdRepP;dsk_ranges4C!u#e7!u#&Ad!u/-CheckI47Corelib4Init9Datatypes4bool00C!sF;3fst!sc,7Numbers7BinNums1Z00!t%=prod00K!sFA1!unf6ZIface>Z_STREAM_ERRORC!xpr;set_matches!t&s<set_sym_next!t's>!t'$tatic_len!v6xopt!t&|tree_fc!v5xbl!t,{@set_dyn_d!t/~!t/$l!t/z!zS$bi_valid!t's:!t'&buf!xGxlast_flush!t,s8!|]%rm!v1xstatusC56Stdlib6ZArith6BinInt1Z3ltb!tFs7ds_wrap!s~s?set_pending_out!~{x!t-&!yZtc!|l$ata_type!yZt!t,$ms!u-ztotal!w9w=!t,-in!zGwstrmK!#?W>!#>om8MSG_NULL!sym9Z_UNKNOWN!#3}w!}]$!~z<op!sC>eqb!vv@2!sD=8positive!sKI3!#5osGZIP_STATE!t%tINIT!t%z!|:$adler!t%f9!t%&Lz:crc32_init!s~p<!ty$!t$&!yA@3!}9narr_fill!#9ssds!#AS~e7L_CODES!u-{!#Ddz7D!u-y=ds!#Gs}8B!w5&K!v,s!u#$i!#Q>o7arr_se!#<ks7!v{z9END_BLOCK!uzm6wrap16!swm4Z_OK!#WM15Logic7and_indI!sC73and00!#;\;2le!#;x<pow!#;5F1!wVs;!#A=$ategy!u0>t!}yw!#MM|=ds_nice!#Y9$!t+sBds!t#%_availableK!x~<1!vt<>pow_pos_nonneg!yi84True!yj>:pow!sf&!tQ82eq01!#^t;:comparison!t2>7!sL%e!#_C<list01I4!sg&9micromega:ZM!s1';!s|%!wE$!#`W>!sr$0K!sr56VarMap1t03!sD@2I!sD?!t$75Tauto8GFormula08!sh6=Ring!uC+7!sQ'0C!su;5eK!#3-4!u^-uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr06!sIE7!sIE1!#C}=N02!u$D3Op2!xy8!t622K!wJA1!t8I!w,G3!t9<6option02!yF<8B!sl&!sH6!|U-CZ!sT$Checker_sound!uW=bool!~^4!~x,0!t:A=!t:0!sR6!|e&4fin!#`Bf!#mi&@!#mi%ResetKeep".
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** generic pieces *)

Lemma zd_ret_mono : forall F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W (m : mem) rcv (P P' : mem -> Prop) ms,
  ZdStmt2DP.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W m rcv P ms -> (forall m', P m' -> P' m') ->
  ZdStmt2DP.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W m rcv P' ms.
Proof.
  unfold ZdStmt2DP.zd_ret. intros until ms.
  intros (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & fc' & m' & E & R1 & R2 & R3 & R4 & R5 & R6 & HP) IMP.
  exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', fc', m'.
  repeat (split; [eassumption|]). exact (IMP _ HP).
Qed.

Lemma stk_apart_twin : forall L pv ds ds2 lo sp, DEQs ds ds2 ->
  ZdStmt2DP.stk_apart L pv ds lo sp -> ZdStmt2DP.stk_apart L pv ds2 lo sp.
Proof.
  intros L pv ds ds2 lo sp DQ H. unfold ZdStmt2DP.stk_apart, ZdStmt2DP.strm_ivls in *.
  rewrite (ZdTwinU.DEQs_def_blks _ _ DQ). exact H.
Qed.

Lemma check_twin : forall ds ds2, DEQs ds ds2 -> deflateStateCheck ds2 = deflateStateCheck ds.
Proof.
  intros ds ds2 DQ. unfold deflateStateCheck.
  assert (E : ds_status ds2 = ds_status ds) by ZdTwinU.deq_eq DQ. rewrite E. reflexivity.
Qed.

(** the twin form from the exact form at a twin (r12: and the model state's check; r13: and its symbol buffer) *)
Lemma srep_def_of0 : forall (m : mem) L HA pv z ds ds2,
  DEQs ds ds2 -> srep_def0 m L HA pv z ds2 -> dsk_ranges4 ds /\ dsk_legal ds /\ dsk_sym ds ->
  ZdRdiDefU.dsk_rdi ds z -> srep_def m L HA pv z ds.   (* r17: and dsk_rdi *)
Proof.
  intros m L HA pv z ds ds2 DQ S (R1 & R2 & R3) RD. exists ds2.
  exact (conj DQ (conj S (conj R1 (conj R2 (conj R3 RD))))).
Qed.

(** r12: the check reads the status alone *)
Lemma ck_status : forall s s', ds_status s' = ds_status s -> deflateStateCheck s' = deflateStateCheck s.
Proof. intros s s' E. unfold deflateStateCheck. rewrite E. reflexivity. Qed.

(* ===================================================================== *)
(** ** the four int ranges of r11 across the calls (model level) *)

Ltac r4_close :=
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
  unfold dsk_ranges4 in *; cbn; try tauto; try lia.

Lemma cfg_nice : forall l, 0 <= snd (fst (configuration_table l)) <= 258.
Proof.
  intros l. unfold configuration_table.
  destruct l as [|p|p]; [cbn; lia| |cbn; lia].
  repeat (destruct p as [p|p|]; try (cbn; lia)).
Qed.

Lemma R4_tune : forall ds good lazy nice chain, dsk_ranges4 ds -> -2^31 <= nice < 2^31 ->
  dsk_ranges4 (fst (deflateTune_m ds good lazy nice chain)).
Proof. intros ds good lazy nice chain R N. unfold deflateTune_m. r4_close. Qed.

Lemma R4_sethdr : forall ds hid, dsk_ranges4 ds -> dsk_ranges4 (fst (deflateSetHeader_m ds hid)).
Proof. intros ds hid R. unfold deflateSetHeader_m. r4_close. Qed.

Lemma R4_resetkeep_raw : forall s, dsk_ranges4 s -> dsk_ranges4 (fst (deflateResetKeep s)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdLiftP ()) [] "#$I-p%1p%2p%3p%4p'2g0000S10g001PS11f0O1g002af1!s/$4>S12Q12Q1!s4$^S13Q!sT$5;S14Q12g005YQ10Q14O2f0g0069S15!s8%f3g006YS16O4Q!s;'g0082S17g009NS18g00:kS19g00<JS1:g00=fS1;g00?BS1<g00@aS1=g00BBS1>g00CcS1?g00E@S1@g00F[S1Ag00H:S1Bg00ISS1C!u+$0g00JnS1Dg00KKS1Eg00LcS1Fg00NCS1GQ1B!tt$O_S1Hg00Q>S1Ig00RWS1Jg00T6S1Kg00UTS1Lf3!v3$VlS1MO2Q1MO2g00WJS1N!s0$X]S1OO2!sA&!s'$S1PO1S1Q!sS'Z1S1RQ1Pg00[JS1SQ1QO1O2S1TQ1Pn010!s#$2!w]%U!u:$4g00[gS1VQ1EQ1U!tQ$\DS1Wg00\bS1Xg00]GS1YO1O1S1Z!t6$]lS1[g00_GS1\!s~1O2S1]g00`bS1^Q1LQ1]O1!t8%Q!t3&!s7$!so%b=S1_g00cUS1`!so3!sH$doQ1XQ!tM'a!ut1bg00eMS1c!u>%f`S1dQ1bO1Q1Mg00h@S1eQ1MO5O2S1fQ!sN'iXS1gQ1f!sN'k8S1h!sN+i!sN+lPS1jQ1i!sN'mnS1k!sN+lg00oGS1mg010aS1n!s[$123S1oQ1lQ1mO2g013KS1pg014eQ1W!u?+qO4O3!uA,!s',g0166S1rO4!v,01O3O1f0g017ES1sg017bS1tg018=S1uQ1Sg018YQ1ZQ1Wg0196S1vQ!s%,!tE$!tI%wO1S1xO2S1yO1S1zg019[S1{f2O1!tN$;7S1|Q!s7%Q1yO2O2S1}Q1t!s%$uQ!sY$;SS1~!sY%Q1|Q!s2%!sT&!sQ2=1S20!sQ,!s2%!sQ/!sN&>OS21!sN-1!sN-!tS$2!sU%}Q2!s`$!ta0Q1~f3!t\-3!t\8Q20!sL,!s2%!tW3Q21!sI-1!sI-!sM%s!t>'{f4!|k$23!tA$!s5$!sP$S24!tB&23Q24!tP21~!s^%!tv&4!tv<4!tv-4!tv9!sI,1!sI-!tx&!tf+5!s@&!u2$!tU-6!tU-6!xY,25!tX36!tX-6!tX9!sI,1!sI-O2S26!ut1{!tE-{!st225Q26!u2%!tR47!tR-7!tR9!sI,1!sI-O!wz/~f8!wz%7!un&8!wz+8!tv38!tv-8!wl327Q28O!wz48!tt-8!tt9!sI,1!sI-!wz'!tf'9!tf+9!w}020f:!t2-:!w}-:!t50!sL,1!sL0;!u]3:!u]-:!u]3!vU+!sL,~!sL22:Q2;!u5'!tR1;!tR-;!s[-s!uC,<!wU%<!uF&<!um+=!tv3<!tv-<!tv<!sL,~!sL52<Q2=!wU2<!tr-<!wU4!tf'=!s@&!u2-1f>!u2%>!sd&>!u2+?!u23>!u2->!u2<!sL,~!sL;20!sL,!s2%!wP/>Q2?!u2,!tf'?!sK&g01@2S2@!th0@!u:%A!tk&@!u:+B!tn5!sR&C!tq&!sR,DO2S2E!tw3!sU&F!tz&!sU,GO2S2H!wL0!sR&I!u%&!sR,JO2S2KO2S2LO2Q2@Q2AQ2Bf;f:O4!s5$EQ2L!s/$CQ2Df7f6!s>&HQ2K!s/$FQ2Gf3f2!s>&IQ2Jf1f0O4!s$%i202H7pB0120i211H!s1$1f2O5i222H6!s6$2i232H3!s2$3f1O5i242H5!s6$4!sX/52H!s6%5i262H0!s2$6f1O!sR%3!sR/72H2!s6$7i282H1!s2$8!sR+!tH%1f1O!#5c01{Q13!#Fl$!#Fu'f2Q16O4O3S2MO1S2N!y9&N!z%9Q!sL%O!sL&O!z%9!sL&P!sL&P!sL/!x#&!sI&Q!sI&Q!|M0eQ1!sG%eQ1DQ1EQ1FQ!#G:$2Q1HQ1IQ1JQ1KQ1L!#>#$!#A>+!u5$!#Fj1!sH+!#JP%!u{5Q17Q18Q19Q1:Q1;Q1<Q1=Q1>Q1?Q1@Q1AQ1BQ!#I1&f0Q1R!t`,4!t`34!t`ES2RQ1SQ1EQ2RO1!{$%SQ2R!#H712T!#F}/2TO!#F}$Q1[Q!#Gd52UQ!#G_$2UO!#G_0!s7%!s`$_Q!#GU6Q!#GF12V!#FI$Q1dQ2V!uG$Q!#G7+2W!sD'gQ2W!sD&!#G,'2X!sD'jQ2X!sD&!#F{'2YQ1mQ1n!sG$oQ!s5$O2Q1pQ!#FX<Q1rO4!#FE$!#J$&!v%,!xCe!x;-5!x;35!x;GZ!x;'Z!x;'[!wE%f0!wq7S2\O2S2]!wt'!#LU22]!wtS^!wt-^!wt4_!wt-_!wt4`!wt-`!wt4a!wt1a!wtYCQ2SQ1[!}A%!w|u6!w|36!w|Gb!w|'b!w|'c!tr$S2d!w`'d!w`'f0!wR7S2e!wU8f!wU-f!wU4g!wU-g!wU4h!wU-h!wU4i!wU1i!wUQg01@MQ1ZQ1xO!#>m$M!wU$S2jQ1u!s4$!s?-yO2pB1!u]$k!s/%!sK'!sY$lg01A5S2mg01AQ!s|%f1O3pB0000i292HapB0129Q2lQ2m!sc'!s}+pB1129f1g01B5S2ng01BOg01C5!t3'O2Q2jeO1Q2kp-!y3%4!#S1$CVg01D6S2oO1g01DbQ!s0&EB!sG%E`S2pQ14f2O2f1Q!s2%3O2O4g01F>Q14!sU$F\g01G@S2q!s8'GkS2rg01HJS2sQ2sg01HjS2tg01IJS2uQ!sQ&Q2rQ!sG$Q2tQ!s=9g01InS2v!sB:JRS2w!t|%K=!s-&`!s-%LCS2x!uc$ZO2g01LfQ1wO1O3S2yO2S2zg01MDS2{g01MkS2|!sR$YO2S2}!uX$NNS2~O7Q!tK9Q!tF$Q2}g01NnS30Q2yO4Q2~O7O7S31!uF=OU!s?7f5O6Q!v9P!tgBzQ2{Q!uL&!#Za%2S32!tr&!scA32Q!uG1!tQev!tQ+3!tQI3!tQ2O7S34O7O7g01P9Q2sO!w&;Q!wD<!u=_!yb%aO2S35!u8I5!vc3!u6%O8g01P[!s`,t!z^$Q=f0f2Q2nQ1!s5$oS36!s?$RO!s8%Rif0f2O2Q36O3dg01SU!ta$Mf1O3O4i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x!#Fu$=i2>4__x!#G7$>i2?4__x!#GU$?i2@4__p!sP%@!#3K-!#F0-f0O2Q1|f0!#E~+f3!sG0!#MO$f!#MJ&S37!sB,!sW$|f2!sB+8!#FC$Q1tQ!sN&!#Gf'a!#6]%a!#G8,38!sr,3!sr%3!#G4/!#6,,=!s+$>!s+$?!s+$@f0!#Hn-f9O1O2Q29O2Q21f9O1Q20!#Uj${f9O1f8O5i2A7__arith!vn$Ai2B6__sat1!s6$Bi2C!s6%0!s6$C!s<%S39Q!#JlB!#=TJ2[!#<Y$3:!#<Y%3:O1S3;Q1_!#<@63<!#<@+3<!#<@23=!#<@+3=!#<@23>!#<@+3>!#<@23?!#<@/!s5$O!#<@HS3@O1S3A!xA%3A!#MG9!sL%B!sL&B!#MG9!sL%C!sL&C!#MG6!sI%D!sI&D!#MG43@O1eQ!wlk!wa%3;Q1`!wY8E!wY-E!wY4F!wY-F!wY4G!wY-G!wY4H!wY1H!wYOIO1S3J!vB&J!wY;!sL$K!sL&K!wY;!sL$L!sL&L!wY8!sI$M!sI&M!wY6IO1ei2D1bn0112D0102010!|v%D!#GE0\!#GEn2c!sw$S3N!|o'NO1Q!#F-83O!x9-O!x94P!x9-P!x94Q!x9-Q!x94R!x91R!#J]Q!#3xq!v/$S!v/'SO1S3T!#3x:U!v2-U!v24V!v2-V!v24W!v2-W!v24X!v21X!{EOYO1S3!y8$|Q3Z!{E;!sL$[!sL&[!{E;!sL$\!sL&\!{E8!sI$]!sI&]!{E6Y!#3xo!wa$3T!#3x:!#RD,3!#RD33!#RD,3!#RD33!#RD,3!#RD33!#RD03!#RDMS3bO1S3c!vB&c!wY;!sL$d!sL&d!wY;!sL$e!sL&e!wY8!sI$f!sI&f!wY6bO1e!#3s6!#4/;Q!#3zkZQ2!|q$g!|q'gO!#X$0!s7%!#X$M3h!xb-h!xb4i!xb-i!xb4j!xb-j!xb4k!xb1k!#X$[R!#X$q2b!#AR%l!ve'l!#7a<m!v>-m!v>4n!v>-n!v>4o!v>-o!v>4p!v>1p!#7a~!#7aAZ!v/&q!v/'qO1S3r!#7a:s!v2-s!v24t!v2-t!v24u!v2-u!v24v!v21v!#3-NwO1S3!#YU%3x!#3-:!sL$y!sL&y!#3-:!sL$z!sL&z!#3-7!sI${!sI&{!#3-5w!#7ao!wa$3r!#7a:|!wY-|!wY4}!wY-}!wY4~!wY-~!wY340!wY0!s5$!wYK41O1S4!t}$|Q42!wY:!sL%!#NW$Q43!wY:!sL%4!sL&4!wY7!sI%5!sI&5!wY541!#7a9!#3s0\!#3sr\O2S46!|j&46!#3s;47!x4,47!x4348!x4,48!x4349!x4,49!x44:!x41:!#3s~!#3sD!v/$;!v/';O1S4<!#3s94=!v2-=!v24>!v2->!v24?!v2-?!v24@!v21@!{@OAO1S4!#Q&%4B!{@;!sL$!#Q&%4C!{@;!sL$!#Q,%4D!{@8!sI$E!sI&E!{@6A!#3sn!wa%4<!#3s94F!wY-F!wY4G!wY-G!wY4H!wY-H!wY4I!wY1I!wYOJO1S4!#Q&%4K!wY;!sL$!#Q&%4L!wY;!sL$M!sL&M!wY8!sI$!#}c%4N!wY6J!#DVM!#D~L!#49+g01T4f1O1O3O1ei2E1RpB012Ei2F1s!s1$Fo").
Qed.

Lemma R4_lm_init : forall s, dsk_ranges4 s -> dsk_ranges4 (lm_init s).
Proof.
  intros s R. unfold lm_init, clear_hash. rewrite cfg_eta. pose proof (cfg_nice (ds_level s)) as N.
  unfold dsk_ranges4 in *. cbn. lia.
Qed.

Lemma R4_set_strm : forall s c, dsk_ranges4 s -> dsk_ranges4 (set_strm s c).
Proof. intros s c R. unfold dsk_ranges4 in *. cbn. exact R. Qed.

Lemma R4_resetkeep : forall ds zc, dsk_ranges4 ds -> dsk_ranges4 (fst (deflateResetKeep_m ds zc)).
Proof.
  intros ds zc R. unfold deflateResetKeep_m.
  pose proof (R4_resetkeep_raw (set_strm ds (cstrm_of_call zc)) (R4_set_strm _ _ R)) as K.
  destruct (deflateResetKeep (set_strm ds (cstrm_of_call zc))) as [s rc]. exact K.
Qed.

Lemma R4_reset : forall ds zc, dsk_ranges4 ds -> dsk_ranges4 (fst (deflateReset_m ds zc)).
Proof.
  intros ds zc R. unfold deflateReset_m, deflateReset.
  pose proof (R4_resetkeep_raw (set_strm ds (cstrm_of_call zc)) (R4_set_strm _ _ R)) as K.
  destruct (deflateResetKeep (set_strm ds (cstrm_of_call zc))) as [s rc]. cbn [fst] in K.
  destruct (rc =? Z_OK); cbn [fst]; [apply R4_lm_init|]; exact K.
Qed.

Lemma R4_prime_loop : forall f s bits value, dsk_ranges4 s -> dsk_ranges4 (deflatePrime_loop f s bits value).
Proof.
  induction f as [|f IH]; intros s bits value R; cbn [deflatePrime_loop]; [exact R|].
  match goal with |- context [tr_flush_bits ?x] =>
    assert (R1 : dsk_ranges4 (tr_flush_bits x))
      by (unfold tr_flush_bits, bi_flush, put_short, put_byte; r4_close) end.
  destruct (_ =? 0); [exact R1| apply IH; exact R1].
Qed.

Lemma R4_prime : forall ds bits value, dsk_ranges4 ds -> dsk_ranges4 (fst (deflatePrime_m ds bits value)).
Proof.
  intros ds bits value R. unfold deflatePrime_m.
  destruct (deflateStateCheck ds); [exact R|].
  destruct (_ || _)%bool; [exact R|]. cbn [fst]. apply R4_prime_loop. exact R.
Qed.

(* ===================================================================== *)
(** ** r12: the ranges and the state check of the new model state, together *)

Ltac if_split := repeat match goal with |- context [if ?b then _ else _] => destruct b end.

Lemma CK_set_strm : forall s c, deflateStateCheck s = false -> deflateStateCheck (set_strm s c) = false.
Proof. intros s c C. rewrite (ck_status s); [exact C| reflexivity]. Qed.

Lemma CK_lm_init : forall s, deflateStateCheck s = false -> deflateStateCheck (lm_init s) = false.
Proof. intros s C. rewrite (ck_status s); [exact C|]. unfold lm_init, clear_hash. rewrite cfg_eta. reflexivity. Qed.

Lemma CK_resetkeep_raw : forall s, deflateStateCheck s = false -> deflateStateCheck (fst (deflateResetKeep s)) = false.
Proof.
  intros s C. unfold deflateResetKeep. rewrite C. cbv beta iota zeta. unfold tr_init, init_block, set_Freq.
  if_split; reflexivity.
Qed.

Lemma CK_prime_loop : forall f s bits value, deflateStateCheck s = false -> deflateStateCheck (deflatePrime_loop f s bits value) = false.
Proof.
  induction f as [|f IH]; intros s bits value C; cbn [deflatePrime_loop]; [exact C|].
  match goal with |- context [tr_flush_bits ?x] =>
    assert (C1 : deflateStateCheck (tr_flush_bits x) = false)
      by (rewrite (ck_status s); [exact C| unfold tr_flush_bits, bi_flush, put_short, put_byte; if_split; reflexivity]) end.
  destruct (_ =? 0); [exact C1| apply IH; exact C1].
Qed.

(** r12: deflate_stored's slide counter, untouched by every lifted call *)
Lemma MR_set_strm : forall s c, ds_matches (set_strm s c) = ds_matches s.
Proof. intros s c. reflexivity. Qed.

Lemma MR_lm_init : forall s, ds_matches (lm_init s) = ds_matches s.
Proof. intros s. unfold lm_init, clear_hash. rewrite cfg_eta. reflexivity. Qed.

Lemma MR_resetkeep_raw : forall s, deflateStateCheck s = false -> ds_matches (fst (deflateResetKeep s)) = 0.   (* init_block clears it *)
Proof.
  intros s C. unfold deflateResetKeep. rewrite C. cbv beta iota zeta. unfold tr_init, init_block, set_Freq.
  if_split; reflexivity.
Qed.

Lemma MR_prime_loop : forall f s bits value, ds_matches (deflatePrime_loop f s bits value) = ds_matches s.
Proof.
  induction f as [|f IH]; intros s bits value; cbn [deflatePrime_loop]; [reflexivity|].
  match goal with |- context [tr_flush_bits ?x] =>
    assert (M1 : ds_matches (tr_flush_bits x) = ds_matches s)
      by (unfold tr_flush_bits, bi_flush, put_short, put_byte; if_split; reflexivity) end.
  destruct (_ =? 0); [exact M1| rewrite IH; exact M1].
Qed.

(** r14c: last_flush and status (dsk_legal's di_lf / di_live): kept by lm_init and deflatePrime's loop, set by
    deflateResetKeep to -2 and to INIT_STATE or GZIP_STATE *)
Lemma LF_lm_init : forall s, ds_last_flush (lm_init s) = ds_last_flush s.
Proof. intros s. unfold lm_init, clear_hash. rewrite cfg_eta. reflexivity. Qed.

Lemma ST_lm_init : forall s, ds_status (lm_init s) = ds_status s.
Proof. intros s. unfold lm_init, clear_hash. rewrite cfg_eta. reflexivity. Qed.

Lemma LF_resetkeep_raw : forall s, deflateStateCheck s = false -> ds_last_flush (fst (deflateResetKeep s)) = -2.
Proof.
  intros s C. unfold deflateResetKeep. rewrite C. cbv beta iota zeta. unfold tr_init, init_block, set_Freq.
  if_split; reflexivity.
Qed.

Lemma ST_resetkeep_raw : forall s, deflateStateCheck s = false ->
  ds_status (fst (deflateResetKeep s)) = INIT_STATE \/ ds_status (fst (deflateResetKeep s)) = GZIP_STATE.
Proof.
  intros s C. unfold deflateResetKeep. rewrite C. cbv beta iota zeta. unfold tr_init, init_block, set_Freq.
  if_split; first [left; reflexivity | right; reflexivity].
Qed.

Lemma LF_prime_loop : forall f s bits value, ds_last_flush (deflatePrime_loop f s bits value) = ds_last_flush s.
Proof.
  induction f as [|f IH]; intros s bits value; cbn [deflatePrime_loop]; [reflexivity|].
  match goal with |- context [tr_flush_bits ?x] =>
    assert (M1 : ds_last_flush (tr_flush_bits x) = ds_last_flush s)
      by (unfold tr_flush_bits, bi_flush, put_short, put_byte; if_split; reflexivity) end.
  destruct (_ =? 0); [exact M1| rewrite IH; exact M1].
Qed.

Lemma ST_prime_loop : forall f s bits value, ds_status (deflatePrime_loop f s bits value) = ds_status s.
Proof.
  induction f as [|f IH]; intros s bits value; cbn [deflatePrime_loop]; [reflexivity|].
  match goal with |- context [tr_flush_bits ?x] =>
    assert (M1 : ds_status (tr_flush_bits x) = ds_status s)
      by (unfold tr_flush_bits, bi_flush, put_short, put_byte; if_split; reflexivity) end.
  destruct (_ =? 0); [exact M1| rewrite IH; exact M1].
Qed.

(** r14d: block_start (dsk_legal's lower bound): kept by deflatePrime's loop and deflateResetKeep, 0 after lm_init *)
Lemma BS_lm_init : forall s, ds_block_start (lm_init s) = 0.
Proof. intros s. unfold lm_init, clear_hash. rewrite cfg_eta. reflexivity. Qed.

Lemma BS_resetkeep_raw : forall s, deflateStateCheck s = false -> ds_block_start (fst (deflateResetKeep s)) = ds_block_start s.
Proof.
  intros s C. unfold deflateResetKeep. rewrite C. cbv beta iota zeta. unfold tr_init, init_block, set_Freq.
  if_split; reflexivity.
Qed.

Lemma BS_prime_loop : forall f s bits value, ds_block_start (deflatePrime_loop f s bits value) = ds_block_start s.
Proof.
  induction f as [|f IH]; intros s bits value; cbn [deflatePrime_loop]; [reflexivity|].
  match goal with |- context [tr_flush_bits ?x] =>
    assert (M1 : ds_block_start (tr_flush_bits x) = ds_block_start s)
      by (unfold tr_flush_bits, bi_flush, put_short, put_byte; if_split; reflexivity) end.
  destruct (_ =? 0); [exact M1| rewrite IH; exact M1].
Qed.

(** r14e (until E15): bi_valid below 8 while no header is out. deflateResetKeep zeroes it, lm_init keeps it, and
    deflatePrime's loop never holds a byte (it flushes at most 16 bits after each step) *)
Lemma BV_lm_init : forall s, ds_bi_valid (lm_init s) = ds_bi_valid s.
Proof. intros s. unfold lm_init, clear_hash. rewrite cfg_eta. reflexivity. Qed.

Lemma BV_resetkeep_raw : forall s, deflateStateCheck s = false -> ds_bi_valid (fst (deflateResetKeep s)) = 0.
Proof.
  intros s C. unfold deflateResetKeep. rewrite C. cbv beta iota zeta. unfold tr_init, init_block, set_Freq.
  if_split; reflexivity.
Qed.

Lemma BV_bi_flush : forall s, ds_bi_valid s <= 16 -> ds_bi_valid (bi_flush s) < 8.
Proof.
  intros s H. unfold bi_flush, put_short, put_byte.
  destruct (Z.eqb_spec (ds_bi_valid s) 16) as [E|E]; [cbn; lia|].
  destruct (Z.leb_spec 8 (ds_bi_valid s)) as [L|L]; cbn; lia.
Qed.

Lemma BV_prime_loop : forall f s bits value, ds_bi_valid s < 8 -> ds_bi_valid (deflatePrime_loop f s bits value) < 8.
Proof.
  induction f as [|f IH]; intros s bits value B; cbn [deflatePrime_loop]; [exact B|]. cbv zeta.
  assert (P0 : (if bits <? Buf_size - ds_bi_valid s then bits else Buf_size - ds_bi_valid s) <= Buf_size - ds_bi_valid s)
    by (destruct (Z.ltb_spec bits (Buf_size - ds_bi_valid s)); lia).
  revert P0. generalize (if bits <? Buf_size - ds_bi_valid s then bits else Buf_size - ds_bi_valid s) as put. intros put P0.
  match goal with |- context [tr_flush_bits ?x] =>
    assert (B1 : ds_bi_valid (tr_flush_bits x) < 8) by (apply BV_bi_flush; cbn; unfold Buf_size in P0; lia) end.
  destruct (bits - put =? 0); [exact B1| apply IH; exact B1].
Qed.

Lemma RC_tune : forall ds good lazy nice chain, dsk_ranges4 ds /\ dsk_legal ds -> -2^31 <= nice < 2^31 ->
  dsk_ranges4 (fst (deflateTune_m ds good lazy nice chain)) /\ dsk_legal (fst (deflateTune_m ds good lazy nice chain)).
Proof.
  intros ds good lazy nice chain [R [C M]] N. split; [exact (R4_tune ds good lazy nice chain R N)|].
  unfold deflateTune_m. rewrite C. cbv beta iota zeta. cbn [fst].
  split; [rewrite (ck_status ds); [exact C| reflexivity]| exact M].
Qed.

Lemma RC_sethdr : forall ds hid, dsk_ranges4 ds /\ dsk_legal ds ->
  dsk_ranges4 (fst (deflateSetHeader_m ds hid)) /\ dsk_legal (fst (deflateSetHeader_m ds hid)).
Proof.
  intros ds hid [R [C M]]. split; [exact (R4_sethdr ds hid R)|].
  unfold deflateSetHeader_m. destruct (_ || _)%bool; cbn [fst];
    [split; [exact C| exact M]| split; [rewrite (ck_status ds); [exact C| reflexivity]| exact M]].
Qed.

Lemma RC_resetkeep : forall ds zc, dsk_ranges4 ds /\ dsk_legal ds ->
  dsk_ranges4 (fst (deflateResetKeep_m ds zc)) /\ dsk_legal (fst (deflateResetKeep_m ds zc)).
Proof.
  intros ds zc [R [C M]]. split; [exact (R4_resetkeep ds zc R)|]. unfold deflateResetKeep_m.
  pose proof (CK_resetkeep_raw (set_strm ds (cstrm_of_call zc)) (CK_set_strm _ _ C)) as K.
  pose proof (MR_resetkeep_raw (set_strm ds (cstrm_of_call zc)) (CK_set_strm _ _ C)) as K2.
  pose proof (LF_resetkeep_raw (set_strm ds (cstrm_of_call zc)) (CK_set_strm _ _ C)) as K3.
  pose proof (ST_resetkeep_raw (set_strm ds (cstrm_of_call zc)) (CK_set_strm _ _ C)) as K4.
  pose proof (BS_resetkeep_raw (set_strm ds (cstrm_of_call zc)) (CK_set_strm _ _ C)) as K5.
  pose proof (BV_resetkeep_raw (set_strm ds (cstrm_of_call zc)) (CK_set_strm _ _ C)) as K6.
  cbn [ds_block_start set_strm] in K5.
  destruct (deflateResetKeep (set_strm ds (cstrm_of_call zc))) as [s rc]. cbn [fst] in K, K2, K3, K4, K5, K6 |- *.
  split; [exact K| rewrite K2, K3, K5, K6; unfold INIT_STATE, GZIP_STATE in K4; lia].
Qed.

Lemma RC_reset : forall ds zc, dsk_ranges4 ds /\ dsk_legal ds ->
  dsk_ranges4 (fst (deflateReset_m ds zc)) /\ dsk_legal (fst (deflateReset_m ds zc)).
Proof.
  intros ds zc [R [C M]]. split; [exact (R4_reset ds zc R)|]. unfold deflateReset_m, deflateReset.
  pose proof (CK_resetkeep_raw (set_strm ds (cstrm_of_call zc)) (CK_set_strm _ _ C)) as K.
  pose proof (MR_resetkeep_raw (set_strm ds (cstrm_of_call zc)) (CK_set_strm _ _ C)) as K2.
  pose proof (LF_resetkeep_raw (set_strm ds (cstrm_of_call zc)) (CK_set_strm _ _ C)) as K3.
  pose proof (ST_resetkeep_raw (set_strm ds (cstrm_of_call zc)) (CK_set_strm _ _ C)) as K4.
  pose proof (BS_resetkeep_raw (set_strm ds (cstrm_of_call zc)) (CK_set_strm _ _ C)) as K5.
  pose proof (BV_resetkeep_raw (set_strm ds (cstrm_of_call zc)) (CK_set_strm _ _ C)) as K6.
  cbn [ds_block_start set_strm] in K5.
  destruct (deflateResetKeep (set_strm ds (cstrm_of_call zc))) as [s rc]. cbn [fst] in K, K2, K3, K4, K5, K6.
  unfold INIT_STATE, GZIP_STATE in K4.
  destruct (rc =? Z_OK); cbn [fst];
    [split; [apply CK_lm_init; exact K| rewrite MR_lm_init, LF_lm_init, ST_lm_init, BS_lm_init, BV_lm_init, K2, K3, K6; lia]
    | split; [exact K| rewrite K2, K3, K5, K6; lia]].
Qed.

Lemma RC_prime : forall ds bits value, dsk_ranges4 ds /\ dsk_legal ds ->
  dsk_ranges4 (fst (deflatePrime_m ds bits value)) /\ dsk_legal (fst (deflatePrime_m ds bits value)).
Proof.
  intros ds bits value [R [C M]]. split; [exact (R4_prime ds bits value R)|]. unfold deflatePrime_m. rewrite C.
  destruct (_ || _)%bool; cbn [fst]; [split; [exact C| exact M]|].
  split; [apply CK_prime_loop; exact C|].
  rewrite MR_prime_loop, LF_prime_loop, ST_prime_loop, BS_prime_loop.
  destruct M as (Mm & Ml & Mb & Me).   (* r16: no di_live conjuncts *)
  refine (conj Mm (conj Ml (conj Mb _))).
  intros HS. apply BV_prime_loop. exact (Me HS).
Qed.

(* ===================================================================== *)
(** ** r13: the symbol buffer (dsk_sym) across the calls: sym_next, lit_bufsize and pending_buf_size are kept, or
    sym_next is cleared (init_block) *)

Definition sym3 (s : deflate_state) : Z * Z * Z := (ds_sym_next s, ds_lit_bufsize s, ds_pending_buf_size s).

Lemma SY_keep : forall s s', sym3 s' = sym3 s -> dsk_sym s -> dsk_sym s'.
Proof. intros s s' E Y. unfold sym3 in E. injection E as E1 E2 E3. unfold dsk_sym in *. rewrite E1, E2, E3. exact Y. Qed.

Lemma SY_clear : forall s s', sym3 s' = (0, ds_lit_bufsize s, ds_pending_buf_size s) -> dsk_sym s -> dsk_sym s'.
Proof. intros s s' E Y. unfold sym3 in E. injection E as E1 E2 E3. unfold dsk_sym in *. rewrite E1, E2, E3. lia. Qed.

Lemma S3_lm_init : forall s, sym3 (lm_init s) = sym3 s.
Proof. intros s. unfold lm_init, clear_hash. rewrite cfg_eta. reflexivity. Qed.

Lemma S3_resetkeep_raw : forall s, deflateStateCheck s = false ->
  sym3 (fst (deflateResetKeep s)) = (0, ds_lit_bufsize s, ds_pending_buf_size s).
Proof.
  intros s C. unfold deflateResetKeep. rewrite C. cbv beta iota zeta. unfold tr_init, init_block, set_Freq.
  if_split; reflexivity.
Qed.

Lemma S3_prime_loop : forall f s bits value, sym3 (deflatePrime_loop f s bits value) = sym3 s.
Proof.
  induction f as [|f IH]; intros s bits value; cbn [deflatePrime_loop]; [reflexivity|].
  match goal with |- context [tr_flush_bits ?x] =>
    assert (M1 : sym3 (tr_flush_bits x) = sym3 s)
      by (unfold tr_flush_bits, bi_flush, put_short, put_byte; if_split; reflexivity) end.
  destruct (_ =? 0); [exact M1| rewrite IH; exact M1].
Qed.

Lemma RS_tune : forall ds good lazy nice chain, dsk_ranges4 ds /\ dsk_legal ds /\ dsk_sym ds -> -2^31 <= nice < 2^31 ->
  let d := fst (deflateTune_m ds good lazy nice chain) in dsk_ranges4 d /\ dsk_legal d /\ dsk_sym d.
Proof.
  intros ds good lazy nice chain (R & C & Y) N. cbv zeta.
  destruct (RC_tune ds good lazy nice chain (conj R C) N) as [R' C']. split; [exact R'|]. split; [exact C'|].
  apply (SY_keep ds); [| exact Y]. unfold deflateTune_m. if_split; reflexivity.
Qed.

Lemma RS_sethdr : forall ds hid, dsk_ranges4 ds /\ dsk_legal ds /\ dsk_sym ds ->
  let d := fst (deflateSetHeader_m ds hid) in dsk_ranges4 d /\ dsk_legal d /\ dsk_sym d.
Proof.
  intros ds hid (R & C & Y). cbv zeta.
  destruct (RC_sethdr ds hid (conj R C)) as [R' C']. split; [exact R'|]. split; [exact C'|].
  apply (SY_keep ds); [| exact Y]. unfold deflateSetHeader_m. if_split; reflexivity.
Qed.

Lemma RS_resetkeep : forall ds zc, dsk_ranges4 ds /\ dsk_legal ds /\ dsk_sym ds ->
  let d := fst (deflateResetKeep_m ds zc) in dsk_ranges4 d /\ dsk_legal d /\ dsk_sym d.
Proof.
  intros ds zc (R & C & Y). cbv zeta.
  destruct (RC_resetkeep ds zc (conj R C)) as [R' C']. split; [exact R'|]. split; [exact C'|].
  destruct C as [CK _]. unfold deflateResetKeep_m.
  pose proof (S3_resetkeep_raw (set_strm ds (cstrm_of_call zc)) (CK_set_strm _ _ CK)) as K.
  destruct (deflateResetKeep (set_strm ds (cstrm_of_call zc))) as [s rc]. cbn [fst] in K |- *.
  exact (SY_clear ds s K Y).
Qed.

Lemma RS_reset : forall ds zc, dsk_ranges4 ds /\ dsk_legal ds /\ dsk_sym ds ->
  let d := fst (deflateReset_m ds zc) in dsk_ranges4 d /\ dsk_legal d /\ dsk_sym d.
Proof.
  intros ds zc (R & C & Y). cbv zeta.
  destruct (RC_reset ds zc (conj R C)) as [R' C']. split; [exact R'|]. split; [exact C'|].
  destruct C as [CK _]. unfold deflateReset_m, deflateReset.
  pose proof (S3_resetkeep_raw (set_strm ds (cstrm_of_call zc)) (CK_set_strm _ _ CK)) as K.
  destruct (deflateResetKeep (set_strm ds (cstrm_of_call zc))) as [s rc]. cbn [fst] in K.
  destruct (rc =? Z_OK); cbn [fst]; [apply (SY_keep s); [apply S3_lm_init|]|]; exact (SY_clear ds s K Y).
Qed.

Lemma RS_prime : forall ds bits value, dsk_ranges4 ds /\ dsk_legal ds /\ dsk_sym ds ->
  let d := fst (deflatePrime_m ds bits value) in dsk_ranges4 d /\ dsk_legal d /\ dsk_sym d.
Proof.
  intros ds bits value (R & C & Y). cbv zeta.
  destruct (RC_prime ds bits value (conj R C)) as [R' C']. split; [exact R'|]. split; [exact C'|].
  apply (SY_keep ds); [| exact Y]. unfold deflatePrime_m.
  destruct (deflateStateCheck ds); [reflexivity|]. destruct (_ || _)%bool; [reflexivity|]. cbn [fst].
  apply S3_prime_loop.
Qed.

(** the twin's shape facts the E17 rows that write cells take (r2) *)
Lemma srep0_shape : forall (m : mem) L HA pv z ds, srep_def0 m L HA pv z ds ->
  dsizesP ds /\ tree_lens ds /\ exists S p, dsk_inv ds S p.
Proof.
  intros m L HA pv z ds (S & p & gh & SAt).
  destruct SAt as (_ & _ & _ & _ & _ & _ & _ & _ & TL & _ & DZ & _ & _ & _ & _ & _ & _ & _ & _ & DIv).
  exact (conj DZ (conj TL (ex_intro _ S (ex_intro _ p DIv)))).
Qed.

(* ===================================================================== *)
(** ** the lifts, under the calls' DEQ congruence rows (E17) *)

Section Lift.
  Context {rc : runConstT}.
  (* r17: the per-call rows keeping dsk_rdi (       's) *)
  Hypothesis RDIS : ZdRdiStmtU.rdi_apisU.

  (** E17 rows (       ), in the form of the        note *)
  Hypothesis DEQ_PEND : forall ds1 ds2, DEQs ds1 ds2 -> deflatePending14_m ds1 = deflatePending14_m ds2.
  Hypothesis DEQ_BOUND : forall gzh ds1 ds2 slen, DEQs ds1 ds2 -> deflateBound_gm gzh ds1 slen = deflateBound_gm gzh ds2 slen.
  (** DEQs r3 (                      ): the window facts are no longer in DEQs; the two guarded rows take them from
      their calls' guards (13x for getdict, 17x for keep-reset) *)
  Hypothesis DEQ_GETDICT : forall ds1 ds2, ds_strstart ds1 + ds_lookahead ds1 <= ds_high_water ds1 -> DEQs ds1 ds2 ->
    deflateGetDictionary_m ds1 = deflateGetDictionary_m ds2.
  Hypothesis DEQ_TUNE : forall ds1 ds2 good lazy nice chain, DEQs ds1 ds2 ->
    snd (deflateTune_m ds1 good lazy nice chain) = snd (deflateTune_m ds2 good lazy nice chain)
    /\ DEQs (fst (deflateTune_m ds1 good lazy nice chain)) (fst (deflateTune_m ds2 good lazy nice chain)).
  Hypothesis DEQ_SETHEADER : forall ds1 ds2 hid, DEQs ds1 ds2 ->
    snd (deflateSetHeader_m ds1 hid) = snd (deflateSetHeader_m ds2 hid)
    /\ DEQs (fst (deflateSetHeader_m ds1 hid)) (fst (deflateSetHeader_m ds2 hid)).
  (** r2 (              , section 2): the rows that write cells take the twin's shape facts (array lengths, the
      invariants), which srep_def0 gives at the twin. DEQ_RESETKEEP is false as stated on some deflateResetKeep paths:
      a named gap *)
  (* zlib 1.4 (                 ; TEAM-BOARD       ): the three rows below name the 1.4 model rows (Api14), as the
     call statements do. The keep-reset row has no guard premise at 1.4 (the level-0 slide counter is kept:
     ZdRows14U.deq_resetkeep14_ok); the statement's guard is still handed to the srep_def0 contract and the RDI row.
     s2b            (with the flip of DEQs' second conjunct; the guard's form decided       ): the keep-reset row
     takes `KEEP_NOBUF ds1` (no buffered input), the statement's new last premise, as deq_resetkeep14_core does *)
  Hypothesis DEQ_RESETKEEP : forall ds1 ds2 zc,
    dsizesP ds2 -> tree_lens ds2 -> (exists S p, dsk_inv ds2 S p) -> ZdHzNewU.KEEP_NOBUF ds1 -> DEQs ds1 ds2 ->
    snd (Api14.deflateResetKeep14_m ds1 zc) = snd (Api14.deflateResetKeep14_m ds2 zc)
    /\ DEQs (fst (Api14.deflateResetKeep14_m ds1 zc)) (fst (Api14.deflateResetKeep14_m ds2 zc)).
  Hypothesis DEQ_RESET : forall ds1 ds2 zc, dsizesP ds2 -> tree_lens ds2 -> (exists S p, dsk_inv ds2 S p) -> DEQs ds1 ds2 ->
    snd (Api14.deflateReset14_m ds1 zc) = snd (Api14.deflateReset14_m ds2 zc)
    /\ DEQs (fst (Api14.deflateReset14_m ds1 zc)) (fst (Api14.deflateReset14_m ds2 zc)).
  Hypothesis DEQ_PRIME : forall ds1 ds2 bits value, (deflateStateCheck ds1 = false -> ds_pending ds1 = 0) ->
    dsizesP ds2 -> tree_lens ds2 -> (exists S p, dsk_inv ds2 S p) -> DEQs ds1 ds2 ->
    snd (Api14.deflatePrime14_m ds1 bits value) = snd (Api14.deflatePrime14_m ds2 bits value)
    /\ DEQs (fst (Api14.deflatePrime14_m ds1 bits value)) (fst (Api14.deflatePrime14_m ds2 bits value)).

  Lemma deflatePending_lift : ZdStmtDP.deflatePending_stmtP srep_def0 -> ZdStmtDP.deflatePending_stmtP srep_def.
  Proof.
    unfold ZdStmtDP.deflatePending_stmtP.
    intros H0 d L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv pendc bitsc z ds jp jb (ds2 & DQ & S0 & _).
    rewrite (DEQ_PEND ds ds2 DQ). rewrite <- (ZdTwinU.DEQs_def_blks _ _ DQ).
    exact (H0 d L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             lo pv pendc bitsc z ds2 jp jb S0).
  Qed.

  Lemma deflateBound_lift : forall trep, ZdStmtDP.deflateBound_stmtP srep_def0 trep -> ZdStmtDP.deflateBound_stmtP srep_def trep.
  Proof.
    unfold ZdStmtDP.deflateBound_stmtP.
    intros trep H0 d L HA LA t m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv slen z ds (ds2 & DQ & S0 & _).
    rewrite (DEQ_BOUND _ ds ds2 slen DQ).
    assert (EG : ds_gzhead ds2 = ds_gzhead ds) by ZdTwinU.deq_eq DQ. rewrite <- EG.
    exact (H0 d L HA LA t m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             lo pv slen z ds2 S0).
  Qed.

  Lemma deflateGetDictionary_lift :
    ZdStmt2DP.deflateGetDictionary_stmtP srep_def0 -> ZdStmt2DP.deflateGetDictionary_stmtP srep_def.
  Proof.
    unfold ZdStmt2DP.deflateGetDictionary_stmtP.
    intros H0 L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv dp lp dcap z ds junk jl (ds2 & DQ & S0 & (R4a & R4b & R4c & RD)) PRE SA DST DCR DP0 LPC LP4 DPS LPS PREM DLS HW.
    rewrite (DEQ_GETDICT ds ds2 HW DQ). rewrite <- (ZdTwinU.DEQs_def_blks _ _ DQ) in PREM.
    assert (HW2 : ds_strstart ds2 + ds_lookahead ds2 <= ds_high_water ds2).
    { assert (E1 : ds_strstart ds2 = ds_strstart ds) by ZdTwinU.deq_eq DQ.
      assert (E2 : ds_lookahead ds2 = ds_lookahead ds) by ZdTwinU.deq_eq DQ.
      assert (E3 : ds_high_water ds2 = ds_high_water ds) by ZdTwinU.deq_eq DQ.
      rewrite E1, E2, E3. exact HW. }
    eapply evt_mono.
    { exact (H0 L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               lo pv dp lp dcap z ds2 junk jl S0 PRE (stk_apart_twin _ _ _ _ _ _ DQ SA) DST DCR DP0 LPC LP4 DPS LPS PREM DLS HW2). }
    intros ms' P. destruct (deflateGetDictionary_m ds2) as [rcv dd].
    eapply zd_ret_mono; [exact P|]. intros m' (S' & REST).
    exact (conj (srep_def_of0 _ _ _ _ _ _ _ DQ S' (conj R4a (conj R4b R4c)) RD) REST).
  Qed.

  Lemma deflateTune_lift : ZdStmt2DP.deflateTune_stmtP srep_def0 -> ZdStmt2DP.deflateTune_stmtP srep_def.
  Proof.
    unfold ZdStmt2DP.deflateTune_stmtP.
    intros H0 L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv good lazy nice chain z ds (ds2 & DQ & S0 & (R4a & R4b & R4c & RD)) PRE SA G1 G2 G3 G4 G5.
    pose proof (DEQ_TUNE ds ds2 good lazy nice chain DQ) as (ER & DQ').
    pose proof (conj R4a (conj R4b R4c)) as R4.
    pose proof (RS_tune ds good lazy nice chain R4 G3) as R4'. cbv zeta in R4'.
    pose proof (proj1 RDIS ds z good lazy nice chain R4 RD G1 G2 G3 G4 G5) as RD'.
    assert (G52 : 0 <= good <= 258 /\ 0 <= lazy <= 258 /\ 0 <= nice <= 258 /\ 0 <= chain <= 4096
                  /\ (ds_level ds2 <> 0 -> 1 <= chain)).   (* r17 *)
    { assert (E : ds_level ds2 = ds_level ds) by ZdTwinU.deq_eq DQ. rewrite E. exact G5. }
    eapply evt_mono.
    { exact (H0 L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               lo pv good lazy nice chain z ds2 S0 PRE (stk_apart_twin _ _ _ _ _ _ DQ SA) G1 G2 G3 G4 G52). }
    intros ms' P. rewrite (ZdTwinU.DEQs_def_blks _ _ DQ) in P.
    destruct (deflateTune_m ds good lazy nice chain) as [d1 r1], (deflateTune_m ds2 good lazy nice chain) as [d2 r2].
    cbn [fst snd] in ER, DQ', R4', RD'. subst r2.
    eapply zd_ret_mono; [exact P|]. intros m' S'. exact (srep_def_of0 _ _ _ _ _ _ _ DQ' S' R4' RD').
  Qed.

  Lemma deflateSetHeader_lift : ZdStmt2DP.deflateSetHeader_stmtP srep_def0 -> ZdStmt2DP.deflateSetHeader_stmtP srep_def.
  Proof.
    unfold ZdStmt2DP.deflateSetHeader_stmtP.
    intros H0 L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv hp hid z ds (ds2 & DQ & S0 & (R4a & R4b & R4c & RD)) PRE SA G1 G2 G3.
    pose proof (DEQ_SETHEADER ds ds2 hid DQ) as (ER & DQ').
    pose proof (conj R4a (conj R4b R4c)) as R4.
    pose proof (RS_sethdr ds hid R4) as R4'. cbv zeta in R4'.
    pose proof (proj1 (proj2 RDIS) ds z hid R4 RD G1) as RD'.
    eapply evt_mono.
    { exact (H0 L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               lo pv hp hid z ds2 S0 PRE (stk_apart_twin _ _ _ _ _ _ DQ SA) G1 G2 G3). }
    intros ms' P. rewrite (ZdTwinU.DEQs_def_blks _ _ DQ) in P.
    destruct (deflateSetHeader_m ds hid) as [d1 r1], (deflateSetHeader_m ds2 hid) as [d2 r2].
    cbn [fst snd] in ER, DQ', R4', RD'. subst r2.
    eapply zd_ret_mono; [exact P|]. intros m' S'. exact (srep_def_of0 _ _ _ _ _ _ _ DQ' S' R4' RD').
  Qed.

  Lemma deflateResetKeep_lift : ZdStmt2DP.deflateResetKeep_stmtP srep_def0 -> ZdStmt2DP.deflateResetKeep_stmtP srep_def.
  Proof.
    unfold ZdStmt2DP.deflateResetKeep_stmtP.
    intros H0 L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv z ds (ds2 & DQ & S0 & (R4a & R4b & R4c & RD)) PRE SA BR NB.
    pose proof (srep0_shape _ _ _ _ _ _ S0) as (SZ2 & TL2 & DI2).
    pose proof (DEQ_RESETKEEP ds ds2 (mkZCall [] 0 z) SZ2 TL2 DI2 NB DQ) as (ER & DQ').
    pose proof (conj R4a (conj R4b R4c)) as R4.
    pose proof (ZdRows14U.RS_resetkeep14 ds (mkZCall [] 0 z) R4) as R4'.
    pose proof (proj1 (proj2 (proj2 RDIS)) ds z R4 RD BR) as RD'. cbv zeta in RD'.
    assert (BR2 : ds_strstart ds2 - ds_block_start ds2 <= 2 ^ 30).   (* r17c *)
    { assert (E3 : ds_strstart ds2 = ds_strstart ds) by ZdTwinU.deq_eq DQ.
      assert (E4 : ds_block_start ds2 = ds_block_start ds) by ZdTwinU.deq_eq DQ.
      rewrite E3, E4. exact BR. }
    assert (NB2 : ds_lookahead ds2 = 0).   (* zlib 1.4: no buffered input, at the twin *)
    { assert (E5 : ds_lookahead ds2 = ds_lookahead ds) by ZdTwinU.deq_eq DQ.
      rewrite E5. exact NB. }
    eapply evt_mono.
    { exact (H0 L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               lo pv z ds2 S0 PRE (stk_apart_twin _ _ _ _ _ _ DQ SA) BR2 NB2). }
    intros ms' P. unfold ZdStmt2DP.strm_ivls in *. rewrite (ZdTwinU.DEQs_def_blks _ _ DQ) in P.
    destruct (Api14.deflateResetKeep14_m ds (mkZCall [] 0 z)) as [d1 r1],
             (Api14.deflateResetKeep14_m ds2 (mkZCall [] 0 z)) as [d2 r2].
    cbn [fst snd] in ER, DQ', R4', RD'. subst r2.
    eapply zd_ret_mono; [exact P|]. intros m' S'. exact (srep_def_of0 _ _ _ _ _ _ _ DQ' S' R4' RD').
  Qed.

  Lemma deflateReset_lift : ZdStmt2DP.deflateReset_stmtP srep_def0 -> ZdStmt2DP.deflateReset_stmtP srep_def.
  Proof.
    unfold ZdStmt2DP.deflateReset_stmtP.
    intros H0 L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv z ds (ds2 & DQ & S0 & (R4a & R4b & R4c & RD)) PRE SA URC ATL PVR.
    pose proof (srep0_shape _ _ _ _ _ _ S0) as (SZ2 & TL2 & DI2).
    pose proof (DEQ_RESET ds ds2 (mkZCall [] 0 z) SZ2 TL2 DI2 DQ) as (ER & DQ').
    pose proof (conj R4a (conj R4b R4c)) as R4.
    pose proof (ZdRows14U.RS_reset14 ds (mkZCall [] 0 z) R4) as R4'.
    pose proof (proj1 (proj2 (proj2 (proj2 RDIS))) ds z R4 RD) as RD'. cbv zeta in RD'.
    eapply evt_mono.
    { exact (H0 L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               lo pv z ds2 S0 PRE (stk_apart_twin _ _ _ _ _ _ DQ SA) URC ATL PVR). }
    intros ms' P. unfold ZdStmt2DP.strm_ivls in *. rewrite (ZdTwinU.DEQs_def_blks _ _ DQ) in P.
    destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [d1 r1], (Api14.deflateReset14_m ds2 (mkZCall [] 0 z)) as [d2 r2].
    cbn [fst snd] in ER, DQ', R4', RD'. subst r2.
    eapply zd_ret_mono; [exact P|]. intros m' S'. exact (srep_def_of0 _ _ _ _ _ _ _ DQ' S' R4' RD').
  Qed.

  Lemma deflatePrime_lift : ZdStmt2DP.deflatePrime_stmtP srep_def0 -> ZdStmt2DP.deflatePrime_stmtP srep_def.
  Proof.
    unfold ZdStmt2DP.deflatePrime_stmtP.
    intros H0 L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv bits value z ds (ds2 & DQ & S0 & (R4a & R4b & R4c & RD)) PRE SA G1 G2 GP GS.
    pose proof (srep0_shape _ _ _ _ _ _ S0) as (SZ2 & TL2 & DI2).
    pose proof (DEQ_PRIME ds ds2 bits value GP SZ2 TL2 DI2 DQ) as (ER & DQ').
    pose proof (conj R4a (conj R4b R4c)) as R4.
    pose proof (ZdRows14U.RS_prime14 ds bits value R4) as R4'.
    pose proof (proj2 (proj2 (proj2 (proj2 RDIS))) ds z bits value R4 RD G1 G2 GP GS) as RD'.
    assert (GS2 : deflateStateCheck ds2 = false -> ds_status ds2 = INIT_STATE \/ ds_status ds2 = GZIP_STATE).
    { rewrite (check_twin _ _ DQ). assert (E : ds_status ds2 = ds_status ds) by ZdTwinU.deq_eq DQ. rewrite E. exact GS. }
    assert (GP2 : deflateStateCheck ds2 = false -> ds_pending ds2 = 0).
    { rewrite (check_twin _ _ DQ). assert (E : ds_pending ds2 = ds_pending ds) by ZdTwinU.deq_eq DQ. rewrite E. exact GP. }
    eapply evt_mono.
    { exact (H0 L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               lo pv bits value z ds2 S0 PRE (stk_apart_twin _ _ _ _ _ _ DQ SA) G1 G2 GP2 GS2). }
    intros ms' P. rewrite (ZdTwinU.DEQs_def_blks _ _ DQ) in P.
    destruct (Api14.deflatePrime14_m ds bits value) as [d1 r1], (Api14.deflatePrime14_m ds2 bits value) as [d2 r2].
    cbn [fst snd] in ER, DQ', R4', RD'. subst r2.
    eapply zd_ret_mono; [exact P|]. intros m' S'. exact (srep_def_of0 _ _ _ _ _ _ _ DQ' S' R4' RD').
  Qed.

  (** *** the contracts for r11's srep_def (deflateBound: [deflateBound_lift] with ZdBoundP.deflateBound_stmtP0_holds,
      whose header premise is TREP_GZ_r2's) *)
  Theorem deflatePending_stmtP_r11 : ZdStmtDP.deflatePending_stmtP srep_def.
  Proof. apply deflatePending_lift. exact ZdPendP.deflatePending_stmtP0_holds. Qed.

  Theorem deflateGetDictionary_stmtP_r11 : ZdStmt2DP.deflateGetDictionary_stmtP srep_def.
  Proof. apply deflateGetDictionary_lift. exact ZdDictP.deflateGetDictionary_stmtP0_ok. Qed.

  Theorem deflateTune_stmtP_r11 : ZdStmt2DP.deflateTune_stmtP srep_def.
  Proof. apply deflateTune_lift. exact ZdSmallP.deflateTune_stmtP0_holds. Qed.

  Theorem deflateSetHeader_stmtP_r11 : ZdStmt2DP.deflateSetHeader_stmtP srep_def.
  Proof. apply deflateSetHeader_lift. exact ZdSmallP.deflateSetHeader_stmtP0_holds. Qed.

  Theorem deflatePrime_stmtP_r11 : ZdStmt2DP.deflatePrime_stmtP srep_def.
  Proof. apply deflatePrime_lift. exact ZdPrimeP.deflatePrime_stmtP0_ok. Qed.

  Theorem deflateResetKeep_stmtP_r11 : (forall (F : bvmap 5 word) (fc : bv 32), @CkStmtDP.ck_libDP (PropExec.mkFP F fc)) ->
    ZdStmt2DP.deflateResetKeep_stmtP srep_def.
  Proof. intros CK. apply deflateResetKeep_lift. exact (ZdResetP.deflateResetKeep_stmtP0_ok CK). Qed.

  Theorem deflateReset_stmtP_r11 : (forall (F : bvmap 5 word) (fc : bv 32), @CkStmtDP.ck_libDP (PropExec.mkFP F fc)) ->
    ZdStmt2DP.deflateReset_stmtP srep_def.
  Proof. intros CK. apply deflateReset_lift. exact (ZdReset2P.deflateReset_stmtP0_ok CK). Qed.
End Lift.
