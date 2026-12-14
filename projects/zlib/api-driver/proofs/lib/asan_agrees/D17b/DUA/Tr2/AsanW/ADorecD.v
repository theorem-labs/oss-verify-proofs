(* reloc14 68d84a6b3dbb1ca8b21dc4b2642c3e30 *)
(*            (W4's free-list piece (d), ADorecS r2 arep_secstepA): AREP with both holes off, across W8's footprint
   (lda_W), with no wmono (W8 unmaps the chunk). ARepExt.AREP_frame_ext's frame, munch-only:
   - every component of AREP is aknown, below ATOP, and apart from the instance window and the thread's stats;
   - every nonempty range of lda_W is at or above ATOP (the call's stack), inside the instance window, inside the
     stats, or nowhere aknown (the secondary pointer array, the chunk, its shadow, the chunks' header words: the
     clear lemmas of ASecFrame);
   - the instance cells and the stats are the caller's, at the new memory.
   The munch-only primitives are mmap-port's (F_alda.v), renamed and guarded at length 0; the component frames are
   ARepFrame's, munch-only. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr RunConst ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg AProto ABase ARep ARepQ AHeapP ASec ARecycleS ADorecS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ALayout ACanary ARepFrame ARepExt ASecFacts ASecFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import FrameShA.   (* r2 ARepFrame imports shad_div from FrameShA (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.   (*              addr! for the RELRO shadow block *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ADorecD () := KReplay.lz_vm "##H_C<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr25AsanW4ARep7arep_rtI47Corelib5Lists7ListDef6Forall00!sG,4Init9Datatypes4prod!sF/7Numbers7BinNums1Z00C9!u$T3Lib5Frame=disjoint_fromC!tW;3fst!sC=snd!vUi9ARep!tf$8rt_hullsC46Std!vZ+4List:!vW%_invK!vYA1!tfi5ABase8GOT_PGSZK!wV?2!sD=8positive!sKI3!uS=list02!uSo:GOT_CFLAGS!tjG1C5!w^&6ZArith6BinInt1Z3add!tgo5ATP88!sxo4ATSD!swo3ATP!svo6al_ctx!xmB1!|%7?!|%,_tail!#3a15Logic3and!#3>[4Step8rw_cells!#6,jImg5asegsI!#4|YCells4cell00K!sje1C45stdpp9bitvector;definitions7Z_to_bv!~h>N02!|2=pow!tsf3!sjf4!sjf2!#5g?1!z#V4LibA6Shadow4KLOW!vi=sub!t/dEN!~np4al_tK!}0<!#:3i7ADorecD<!}?$_munchD!vF<6of_natC!x\_:!t8%size!#A]m8!#A]%3!#?&r9rt3!#?'%!v4<shiftr!#5|72ex!#By>list00I!#3,?2bv!#4<g5!#8Y;3nat!}6/!sE7!#A;o?ARELRO_SH_BYTES!{2kCanaryApremap_c!s4$_any".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.

(** ** munch-only primitives: outside W, munch keeps the memory, so the read and the writable views *)
Lemma wr_at_munchD : forall W m m' A n, wr_at asegs m A n -> munch W m m' -> (0 < n -> disjoint_from W A n) ->
  wr_at asegs m' A n.
Proof.
  intros W m m' A n (Ha & Hn & H) Hm Hd. split; [lia|]. split; [lia|].
  intros i Hi. unfold wview. rewrite Hm; [apply H; exact Hi|].
  eapply disjoint_outside; [exact (Hd ltac:(lia))|]. rewrite wa_unsigned by lia. lia.
Qed.
Lemma cells_munchD : forall W m m' A cs, rw_cells asegs m A cs -> munch W m m' ->
  disjoint_from W A (Z.of_nat (cells_size cs)) -> rw_cells asegs m' A cs.
Proof.
  intros W m m' A cs [[Hwf Hb] Hw] Hm Hd. split; [split; [exact Hwf|]|].
  - eapply bytes_at_transport; [exact Hb| exact Hm|]. rewrite cells_bytes_length by assumption. exact Hd.
  - eapply wr_at_munchD; [exact Hw| exact Hm| intros _; exact Hd].
Qed.
Lemma junk_munchD : forall W m m' A n, junk_at m A n -> munch W m m' ->
  (0 < n -> disjoint_from W A n) -> junk_at m' A n.
Proof.
  intros W m m' A n [bs H] MU D. exists bs.
  pose proof H as H0. destruct H0 as [[[HL _] [B0 [B1 B]]] [W0 [W1 WR]]]. cbn in HL, B1, W1.
  destruct (Z.lt_ge_cases 0 n).
  - eapply cells_munchD; [exact H | exact MU |]. cbn [cells_size csize]. rewrite Nat.add_0_r.
    rewrite Z2Nat.id by lia. exact (D ltac:(lia)).
  - assert (bs = []) as -> by (destruct bs; [reflexivity| cbn in HL; lia]).
    split; [split; [cbn; lia|]|]; unfold bytes_at, wr_at; cbn.
    + split; [lia|]. split; [lia|]. intros i Hi. lia.
    + split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.
Lemma fill_munchD : forall W m m' A n v, fill_at m A n v -> munch W m m' ->
  (0 < n -> disjoint_from W A n) -> fill_at m' A n v.
Proof.
  intros W m m' A n v H MU D. unfold fill_at in *.
  destruct (Z.lt_ge_cases 0 n).
  - eapply cells_munchD; [exact H | exact MU |]. cbn [cells_size csize]. rewrite Nat.add_0_r.
    rewrite Z2Nat.id by lia. exact (D ltac:(lia)).
  - pose proof H as HH. destruct HH as [[[HL _] [B0 [B1 B]]] [W0 [W1 WR]]]. cbn in HL, B1, W1.
    replace (Z.to_nat n) with 0%nat in * by lia. cbn [repeat] in *.
    split; [split; [cbn; lia|]|]; unfold bytes_at, wr_at; cbn.
    + split; [lia|]. split; [lia|]. intros i Hi. lia.
    + split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.
Lemma u64arr_munchD : forall W m m' A ws, u64arr asegs m A ws -> munch W m m' ->
  disjoint_from W A (8 * Z.of_nat (length ws)) -> u64arr asegs m' A ws.
Proof.
  intros W m m' A ws [B Wr] Hm Hd. split.
  - eapply bytes_at_transport; [exact B| exact Hm|]. rewrite u64s_length. rewrite Nat2Z.inj_mul. exact Hd.
  - eapply wr_at_munchD; [exact Wr| exact Hm| intros _; exact Hd].
Qed.
Lemma u32arr_munchD : forall W m m' A ws, u32arr asegs m A ws -> munch W m m' ->
  (0 < 4 * Z.of_nat (length ws) -> disjoint_from W A (4 * Z.of_nat (length ws))) -> u32arr asegs m' A ws.
Proof.
  intros W m m' A ws [B Wr] Hm Hd. destruct ws as [|w ws'].
  - destruct B as (B0 & B1 & _). split; [split; [lia| split; [exact B1| intros i Hi; cbn in Hi; lia]]|].
    destruct Wr as (W0 & W1 & _). split; [lia|]. split; [exact W1|]. intros i Hi. cbn in Hi. lia.
  - assert (Hd' : disjoint_from W A (4 * Z.of_nat (length (w :: ws')))) by (apply Hd; cbn [length]; lia).
    split.
    + eapply bytes_at_transport; [exact B| exact Hm|]. rewrite u32s_length. rewrite Nat2Z.inj_mul. exact Hd'.
    + eapply wr_at_munchD; [exact Wr| exact Hm| intros _; exact Hd'].
Qed.
Lemma azero_munchD : forall W m m' A n, azero m A n -> munch W m m' ->
  (0 < n -> disjoint_from W A n) -> azero m' A n.
Proof.
  intros W m m' A n [Z0 WR] MU D. split.
  - intros i Hi. rewrite <- (Z0 i Hi). pose proof WR as (W0 & W1 & _).
    pose proof (MU (wa (A + i))) as E. rewrite wa_unsigned in E by lia. apply E.
    eapply disjoint_outside; [apply D; lia | lia].
  - eapply wr_at_munchD; [exact WR | exact MU | exact D].
Qed.
Lemma arelro_munchD : forall W m m', arelro m -> munch W m m' -> disjoint_from W ARELRO_LO (ARELRO_HI - ARELRO_LO) ->
  arelro m'.
Proof.
  intros W m m' R MU D i Hi. rewrite <- (R i Hi). apply MU. unfold ARELRO_LO, ARELRO_HI in *.
  rewrite wa_unsigned by lia. eapply disjoint_outside; [exact D| lia].
Qed.
End CANSEC1.

(** ** ARepFrame's component frames, munch-only *)
Section CANSEC2. Context {rc : runConstT}.
Section FramesD.
Variables (L : alayout) (W : list (Z * Z)) (m m' : amem).
Hypothesis MU : munch W m m'.

Ltac xcellD := eapply cells_munchD; [eassumption | exact MU | cbn -[Z.add Z.mul]; assumption].

Lemma arep_rt_munchD : arep_rt L m -> Forall (fun p => disjoint_from W (fst p) (snd p)) (rt_hulls L) -> arep_rt L m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_ADorecD ()) [] "#$[sp%1p%2p%3p%4p'2g0000S10p,1Lp,1mO2g001CS11g001dg002DS12Q12O2S13Q13g002bS14p,1Wg003mQ!sE$f0O3g004J!s5,O3i201ppB0120S15g004gp,1LO1!sR$6@S16Q13Q!sA$6_S17!sc%g007?S18g008TS19g0092S1:Q!s%$g009WS1;O1O1S1<O1S1=O1S1>O4S1?g00:<S1@!s~$!sv,:\S1AQ19Q!sl'!so%<3S1BQ!sr'CO1S1DO1S1EO1O1O4S1FQ!sq4<XS1G!sq2Q1B!s27B!s%1!t%$H!t%$!s$>!t%4!uT$IO1S1JO1S1KO1S!vb$2S1MQ!um%N!tu2!sj1B!ta'B!tj1:!s%1BQ!ux%OO1S1PO!v1$Q!td'S1R!t{7S1S!tQ&T!tQC!v12!su:U!su&V!uHFB!s21!s5+Q!sy1W!t45X!su$!vr$YO4S1Z!t<4G!va:!uE/!tQ2!vQ&[!t=3!s$/!xK4!yQ5!zN,\!sj82S1]!sm$O!za%^!vHI!u%8!tz@S1_!sr-!s]%!th&`O1S1aO1S1b!tS%c!v_7!se2!s[$dO1S1e!u?'f!sH$D!sj%g!sj=!u&+!tB$hO!v$+i!sE$;!sg%j!v$X!x@2O!uX%kO1S1lO!v=@m!zj&n!tF=!t@5!tO5k!t$5o!s73p!u^/q!u^@!tG+!sk&S1r!sn,s!sn/t!u-@!s\-u!s@$<O1S1vO4S1w!#3uK!td5!vr2S1x!s3/y!s,%z!sx'!z-&{O4S1|!umIxO1S1}O1S1~!t$-20!sU$E!up$21!wxF}O1S22!si/3Q!uu$24!tWIB!v%:!s;%hO1!s$CS25!{d'!u~$O4S26!tJI!tV;!s8%!}6$S27!tMC8!{G%29!tCF:!t11!s%-!t61S2:!t97;Q1YO4S2<!#70E!s+-!ss9=!sY$JO1O2S2>!u;&?!t$6!sP&!sw%=!sg&2S2@!|5-2A!s_@!td+\O1S2BO1S2C!tT%D!sr%E!tN&!#?15=5S2G!sE&H!sE5>GS2I!sE&J!tS5g00?XQ1YO2S2K!zY&L!sM8@hS2M!#BX$Q1>O2S2N!sV&O!uR7!sQ+!~45<!w102S2P!tn&Qg00B;S2RQ13O1S2SO3S2TO3S2UO3S2VO3S2WO3S2XO3S2YO3S2ZO3S2[O3S2\O3S2]O3S2^O3S2_O3S2`O3S2aO3S2bO3S2cO3S2dO3S2eO3S2fO3S2gO3S2hO3S2iO3S2jO3S2kO3S2lO3S2mO3S2nf0O5Q15Q1?O1g00B[S2o!ug$5Q1?Q2nf1O5Q11!s9&2nO3Q!#Ek&Q1FQ2m!sg+FO1Q!sb,!sA$!sb1m!sb0NQ2l!sb+N!sb0!sA$!sb1l!sb0TQ2k!sb+T!sb0!sA$!sb1k!sb0VQ2j!sb+V!sb0!sA$!sb1j!sb0ZQ2i!sb+Z!sb0!sA$!sb1i!sb0^Q2h!sb+^!sb0!sA$!sb1h!sb0cQ2g!sb+c!sb0!sA$!sb1g!sb0gQ2f!sb+g!sb0!sA$!sb1f!sb0jQ2e!sb+j!sb0!sA$!sb1e!sb0nQ2d!sb+n!sb0!sA$!sb1d!sb0qQ2c!sb+q!sb0!sA$!sb1c!sb0tQ2b!sb+t!sb0!sA$!sb1b!sb0wQ2a!sb+w!sb0!sA$!sb1a!sb0|Q2`!sb+|!sb0!sA$!sb1`!sb/21Q2_!sb'21!sb/!sA%!sb1_!sb04Q2^!sb+4!sb0!sA$!sb1^!sb06Q2]!sb+6!sb0!sA$!sb1]!sb09Q2\!sb+9!sb0!sA$!sb1\!sb0<Q2[!sb+<!sb0!sA$!sb1[!sb0?Q2Z!sb+?!sb0!sA$!sb1Z!sb0AQ2Y!sb+A!sb0!sA$!sb1Y!sb0FQ2X!sb+!#5B/!sA%!sb1X!sb0HQ2W!sb+H!sb0!sA$!sb1W!sb0JQ2V!sb+J!sb0!sA$!sb1V!sb0LQ2U!sb+L!sb0!sA$!sb1U!sb0OQ2T!sb+O!sb0!sA$!sb1T!sb0QQ2S!sb+Q!sb0!sA$!sb1SO3g00C?S2pg00CZS2qg00D_S2rp,1mQ18Q1@g00F0S2sg00G4S2tg00H8S2ug00H^S2vQ1KO1S2wQ28O2O1Q2RQ2sO1O3S2xO4S2yQ2pQ2qQ!sz'AQ1@Q2sQ2tQ2uQ2wQ2=!s^$!s<21_!s<8m!s<8!#>M1!#H,,!sUD:Q!#Gq-!sU720!uN1!s$,S2zO4S2{!uX2M!t?B!tw,!#UW3!v`3|O4S2}!t-2S!t-7BQ!#Ki$!sh3~O4S30!sh2U!sh4YO2S31!sa032O4S33!sa2X!uS=!#H47!sA2:Q!#\V+S34!uv4!u~/!xTB!t75BQ!sxB!x2-S35O4S36!uU2]!tD2g00I<Q1{!tL'b!sr&!tn+g00IYS37Q!v\$!sc%37!xg:LO1S38O!ur$9O1S3:O1O2S3;!st-J]S3<!sf$v!#_H$3=!#Ij'2O1S3>!wj/?!zH&3@O4S3A!uD2_!s|+KaS3B!yE1!s%s2B!wB<!s$BS3C!xa0!tx/!vM$!sA:9!sA3!wJ/BQ!vu$!}m4S3DO4S3E!vI2f!t/61:Q!wh$!wj$F!tR4g00LeS3GO2S3HO1S3I!sj9!vC,d!ul-!#3Z3S3JO4S3K!tg2iQ3?O4S3L!s>2m!zh5MC!~\23MO4S3N!s`2p!sx&O!s>2s!s>&P!s>2u!uM'I!t%/QO4S3R!sQ2z!sQ'>Q3?O3S3SO4S3T!sL120!u15NGg00Nd!{P-!~`0!v~%!#4e&3U!~$1VO3S3WO4S3X!t823!wX62C!#5|33YO4S3Z!sc25!sc'!}E$3=Q3G!}8%[!u\,!s/&[!x93\O4S3]!sw28!uG-F!tO1^O4S3_!sV2;Q3VO4S3`!s>2>!v^2!#9W9!s%AB!sPK2D!}n;!s$J!w22aO4S3b!uI2@!z:&c!s>2E!ua7B!s%~1BQ3C!uKF!s$C!uk2dO4S3e!uS2G!uS32I!s^3fO4S3g!s^2I!s^4!#Xg%!sd3hO4S3i!sd2KQ!}r%j!s>2N!s>&k!s;/P!}a5Oh!t;9lO4S3mO2S3nO2S3oO2S3pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{O2S3|O2S3}O2S3~O2S40O2S41O2S42O2S43O2S44O2S45O2S46O2S47O2S48Q!#y'&2m'O2S49fiQ2yQ48!uf${Q47Q49f0!s1&2pQ2}Q46!s:&!s1$2pQ30Q45!s:%!s1%2pQ33Q44!s:&!s1$2pQ36Q43!s:&!s1$2pQ3AQ42!s:&!s1$2pQ3EQ41!s:&!s1$2pQ3KQ40!s:&!s1$2pQ3LQ3~!s:&!s1$2pQ3NQ3}!s:&!s1$2pQ3OQ3|!s:&!s1$2pQ3PQ3{!s:&!s1$2pQ3RQ3z!s:&!s1$2pQ3TQ3y!s:&!s1$2pQ3XQ3x!s:&!s1$2pQ3ZQ3w!s:&!s1$2pQ3]Q3v!s:&!s1$2pQ3_Q3u!s:&!s1$2pQ3`Q3t!s:&!s1$2pQ3bQ3s!s:&!s1$2pQ3cQ3r!s:&!s1$2pQ3eQ3q!s:&!s1$2pQ3gQ3p!s:&!s1$2pQ3iQ3o!s:&!s1$2pQ3jQ3n!s:&!s1$2pQ3kQ3m!s:&kQ3mg00Q9S4:!{N'2m'Q18Q2xO!xA$!s</AQ2zO4S4;!s?3MQ2|O4S4<!s?3SQ2~O4S4=!s?3UQ32O4S4>!s?3XQ35O4S4?!s?3]Q3@O4S4@!s?3_Q3DO4S4A!s?3fQ3JO4S4B!s?3!#?'%4C!s?3mQ3MO4S4D!s?3!#>c%4E!s?3!#>d%4F!s?3u!#3F$4G!s?3zQ3SO4S4H!s?220Q3WO4S4I!s?33Q3YO4S4J!s?35Q3\O4S4K!s?38Q3^O4S4L!s?3!#<2%4M!s?3>Q3aO4S4N!s?3!#:%%4O!s?3EQ3dO4S4P!s?3GQ3fO4S4Q!s?3IQ3hO4S4R!s?3!#7&%4S!s?3!#7'%4T!s<0PQ3lO4S4UO2S4VO2S4WO2S4XO2S4YO2S4ZO2S4[O2S4\O2S4]O2S4^O2S4_O2S4`O2S4aO2S4bO2S4cO2S4dO2S4eO2S4fO2S4gO2S4hO2S4iO2S4jO2S4kO2S4lO2S4mO2S4nO2g00QTS4op,1Wp,1m!xO&8Q2xp+01Zp,2MUp+02TQ!$0V$Q18g00RoS4pg00SOS4qQ2!#vV$3eO8Q4:Q4;Q4nQ!sz4AQ2zp+01V!sz+R!sz+AQ4pQ4qQ2z!sp1<Q4m!sp5MQ2|p+01R!sp+P!sp+M!sp'|!sp1=Q4l!sp5SQ2~p+01N!sp+N!sp+S!sp'~!sp1>Q4k!sp5UQ32p+01J!sp+L!sp+U!sp&32!sp1?Q4j!sp5XQ35p+01F!sp+J!sp+X!sp'5!sp1@Q4i!sp5]Q3@p+01B!sp+H!sp+]!sp'@!sp1AQ4h!sp5_Q3Df}!sm+F!sm+_!sm'D!sm1BQ4g!sm5fQ3Jfy!sm+D!sm+f!sm'J!sm1CQ4f!sm5iQ3?fu!sm+B!sm+i!sm'?O1O1S4r!sp,DQ4e!sp5mQ3Mfq!sp+@!sp+m!sp'M!t_1EQ4d!sm5pQ3?fm!sm+>!sm+pQ!tR/FQ4c!sc5sQ3?fi!sc+<!sc+s!sc0GQ4b!sc5uQ3Qfe!sc+:!sc+u!u7'Q!v%%s!sp,HQ4a!sp5zQ3Sfa!sp+8!sp+z!sp'S!v%1IQ4`!sm420Q3Wf]!sm+6!sm'20!sm'W!sm1JQ4_!sm53Q3YfY!sm+4!sm+3!sm'Y!sm1KQ4^!sm55Q3\fU!sm+2!sm+5!sm'\!sm1LQ4]!sm58Q3^fQ!sm+0!sm+8!sm'^!sm1MQ4\!sm5;Q3VfM!sm'1n!sm+;!sm'V!sm1NQ4[!sm5>Q3afI!sm+l!sm+>!sm'a!sm1OQ4Z!sm5@Q3?fE!sm+j!sm+@!z60PQ4Y!sc5EQ3dfA!sc+h!sc+E!tR'd!tR1QQ4X!sm5GQ3ff=!sm+f!sm+G!sm'f!sm1RQ4W!sm5IQ3hf9!sm+d!sm+I!sm'h!sm1SQ4V!sm5KQ3Qf5!sm+b!sm+KQ!|N/TQ4U!sc5NQ3Qf1!sc+`!sc+N!sc,!sZ3PQ3lf0!sZ+^!sZ+P!u-'l!u-+O4!s$WQ49ei213R28pB0121i223R27!s3$2f1f0O2n20010!s#$12!s/&i231H!sK$3i243R26!s3$4!sX+1!sX3!sS'53R25!s3$5!sSE63R24!s3$6!sSE73R23!s3$7!sS'1!sS<83R22!s3$8!sSE93R21!s3$9!sSE:3R2!s3%:!sSE;3R19!s3$;!sSE<3R1!wm%<!sSE=3R1!x5%=!sSE>3R1!x0%>!sSE?3R1!x0%?!sSE@3R1!x0%@!sSEA3R1!x0%A!sSEB3R1!x0%B!sSEC3R1!x0%C!sSED3R1!s3%D!sSEE2R!x/%E!sREF2R!x-%F!sREG2R!x,%G!sREH2R!x+%H!sREI2R!x'%I!sREJ2R!x&%J!sREK2R!x%%K!sREL2R!x$%L!sREM2R!x#%M!sR=i2N3CLRpB212Ni2O3D26!s3$O!s9'P3D25!s3$P!s9'Q3D24!s3$Q!s9'R3D23!s3$!sr+S3D22!s3$S!s9'T3D21!s3$T!s9'U3D20!s3$U!s9'V3D19!s3$V!s9'W3D18!s3$W!s9'X3D17!s3$X!s9'Y3D1!u4%Y!s9'Z3D1!u4%Z!s9'[3D1!u4%[!s9'\3D1!u4%\!s9']3D1!u4%]!s9'^3D1!u4%^!s9'_3D1!u4%_!s9'`2D!u3%`!s8'a2D!u2%a!s8'b2D!u1%b!s8'c2D!u0%c!s8'd2D!u/%d!s8'e2D!u-%e!s8'f2D!u,%f!s8'g2D!u+%g!s8'h2D!u'%h!s8'i2D!u&%i!s8'j1D!s1$j!yE$Ni2k2RT!s2$ko").
Qed.

Lemma arep_rt2_munchD : arep_rt2 m -> disjoint_from W (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x104) 1 -> disjoint_from W (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x90) 8 -> disjoint_from W AddrA.d__ZN14__interception11real_memchrE 8 ->
  arep_rt2 m'.
Proof. intros (R1 & R2 & R3) D1 D2 D3. split; [xcellD|]. split; xcellD. Qed.

Lemma arep_rt3_munchD : arep_rt3 m -> Forall (fun p => disjoint_from W (fst p) (snd p)) rt3_hulls -> arep_rt3 m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_ADorecD ()) [] "#$sqp%1p%2p%3p'2g00TWS10p,1mO1g001CS1!s-$dg002DS12Q12O2S13Q13g002bS14p,1Wg003mQ!sE$f0O3g004J!s5,O3i201ppB0120S15g00Uk!sL$6@S16Q13Q!s;$6_S17!s]%g008TS18g0092S19Q!s%1g00<3S1:Q1:!s7$!s//!sL+!s8&g009WS1;O1O1S1<O1S1=O1S1>O1!s$,S1?O1S1@O1S1A!s?/!sC%BQ18!tQ1!su&CO1S1DO1S1EO1S1FO4S1Gg00:<S1H!uO$!uG&!sg4!to+AO1S1I!su%J!tC/K!sZ$!t'$LO4S1MQ!sy?:Q!sd1NQ!s\%O!s\C!v]2!u~$P!uw1!sx%Q!sx&RQ!uQB!sr%I!sf3S!sf&T!sf2g00<XS1U!th:!tt2:!t}1!u4/!wZ&VO1S1W!tD'X!u?3!s$1S1Y!u64V!sG-2S1Z!u-&[!un4UQ!sd3!to/;!t0'\!sv1]!sv&^Q!y9E!s|2!v<5=!t1%_O1!s$?S1`!t+$!zm$aO4S1b!uC7!u@;9!s/4!s%%>!tDAO1!uI4!}5$cO1S1dO1S1e!sM$2S1f!sP$;O1O4S1g!zqC:!s{1!ty2!x`4S1h!s73iQ!u}%j!zJ57?S1kQ!~%%l!tXF!s%+!|C8m!x[&nQ!~nH!tw4o!sf&p!z;C!xp'2S1q!sZ&r!zoF9Q!z]3s!sd&t!y8C!u{2!waA!x]$u!uT3v!s71!s$'!t6$e!t]%w!t]&x!#3|E!tN+@!sz5S1y!sp&z!uO5g00WEg00NG!uY@!#4<:!{7${!t4%|O1!s$=!t+:W!sN2!uS%!#3I'2g00MCO2S1}!#3&9EO!tJ$~O1S20!sk%S21!|\$22g00B;S23Q13O1S24O3S25O3S26O3S27O3S28O3S29O3S2:O3S2;O3S2<O3S2=O3S2>O3S2?O3S2@O3S2AO3S2BO3S2CO3S2DO3S2Ef0O5Q15Q1GO1g00B[S2F!w'$5Q1GQ2Ef1O5Q11!s9&2EO3Q!#>8&Q1MQ2D!sg+MO1Q!sb,!sA$!sb1D!sb0OQ2C!sb+O!sb0!sA$!sb1C!sb0RQ2B!sb+R!sb0!sA$!sb1B!sb0TQ2A!sb+T!sb0!sA$!sb1A!sb0[Q2@!sb+[!sb0!sA$!sb1@!sb0^Q2?!sb+^!sb0!sA$!sb1?!sb0bQ2>!sb+b!sb0!sA$!sb1>!sb0gQ2=!sb+g!sb0!sA$!sb1=!sb0jQ2<!sb+j!sb0!sA$!sb1<!sb0lQ2;!sb+l!sb0!sA$!sb1;!sb0nQ2:!sb+n!sb0!sA$!sb1:!sb0pQ29!sb+p!sb0!sA$!sb19!sb0rQ28!sb+r!sb0!sA$!sb18!sb0tQ27!sb+t!sb0!sA$!sb17!sb0xQ26!sb+x!sb0!sA$!sb16!sb0zQ25!sb+z!sb0!sA$!sb15!sb/22Q24!sb'22!sb/!sA%!sb14O3g00C?S2Gg00CZS2Hg00D_S2Ip,1mQ1BQ1Hg00F0S2Jg00G4S2Kg00H8S2Lg00H^S2MQ!#5C$N!#5g9:!s/:uO1S2OO1!s$>2O1Q1HQ2JQ2KQ2LQ!t26!#8V4!tM2!#8Z$2PO1S2Q!t:B23Q2JO1O3O3S2RO4S2SQ2GQ2HQ!v-'K!t^=!#<l@9Q!#:,@!tN1S2TO4S2U!tL2N!v+@!tO5!s8-!w0F!tL-VO4S2W!tL2Q!wRF!uo/!s/-2!#Bo%S2X!tOIYO4S2Z!tO2S!uuC!tR5!tL%!xfLS2[O4S2\!tG2Z!upC!s%X2!tO$S2]!tl>!s$3!t|2^O4S2_!t|2]!t|7:!tU:!s>~!s>B!#AT&!s$,S2`!s95a!s93!s$X!vV2bO4S2c!vV2`!vV%g00KaS2d!v[-;!sh5eO4S2f!sh2f!sh+J]!se$M!#V3$2g!sm;hO4S2i!sm2i!x/'!tR&g00Le!s`3jO4S2k!s`2k!xi4o!#6C7m!#5E4lO4S2m!sv2m!s`4!#K?F~!wK9!zF'!#3#6!}h21C!si9!s$&2!v'3nO4S2o!u32o!{n6!|{$!sc2pO4S2q!sc2q!~QO!{K;9Q!z}J!t`2rO4S2s!t`2s!#43w!s%B!uP>`!uNF!s$U!v$2tO4S2uQ2Gg00WeS2vg00X?g00X_Q2gO1O1S2wQ2w!vG/8!u9:!s/+!#RI9S2x!}v+YBS2yg00ZFS2zQ!s%7g00Ze!si5{f0O2!u8/|O4i212cbpB0121O2S2}!xH2wQ!zB%~!s>2y!#?S?!|F59Q!#<MI30O4S31!t:/}!t:'yQ!ug:!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%u{!#JK9!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$&g00[D!#b}/32O4S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DQ10p,2m'O1fUQ2SQ3DQ2GQ2UQ3C!sA-0!s8&2GQ2WQ3B!sA1!s8$2GQ2ZQ3A!sA1!s8$2GQ2\Q3@!sA1!s8$2GQ2_Q3?!sA1!s8$2GQ2cQ3>!sA1!s8$2GQ2fQ3=!sA1!s8$2GQ2iQ3<!sA1!s8$2GQ2kQ3;!sA1!s8$2GQ2mQ3:!sA1!s8$2GQ2oQ39!sA1!s8$2GQ2qQ38!sA1!s8$2GQ2sQ37!sA1!s8$2GQ2uQ36!sA1!s8$2GQ2}Q35!sA1!s8$2GQ2~Q34!sA1!s8$2GQ31Q33!sA0!s8$g00Q9S3E!#gj&2m'Q1BQ2RO!s\$!s</KQ2TO4S3F!s?3NQ2VO4S3G!s?3QQ2YO4S3H!s?3SQ2[O4S3I!s?3ZQ2^O4S3J!s?3]Q2bO4S3K!s?3`Q2eO4S3L!s?3fQ2hO4S3M!s?3iQ2jO4S3N!s?3kQ2lO4S3O!s?3mQ2nO4S3P!s?3o!#l`$3Q!s?3qQ2rO4S3R!s?3sQ2tO4S3!$,g$vQ!#o\/2m'Q2xQ2|O4!#m|'3T!si3!#m}%3U!s?3yQ!#m#$V!s<0}Q!~{%WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]O2S3^O2S3_O2S3`O2S3aO2S3bO2S3cO2S3dO2S3eO2S3fO2S3gO2g00QTS3hp,1Wp,1m!t@&BQ2Rfup,2MUp+01\Q!$W8$Q1Bg00RoS3ig00SOS3jQ2RO1O1O3eO8Q3EQ3FQ3gQ!sw4KQ2Tfq!sw+Z!sw+KQ3iQ3jQ2T!sm1GQ3f!sm5NQ2Vfm!sm+X!sm+N!sm'V!sm1HQ3e!sm5QQ2Yfi!sm+V!sm+Q!sm'Y!sm1IQ3d!sm5SQ2[fe!sm+T!sm+S!sm'[!sm1JQ3c!sm5ZQ2^fa!sm+R!sm+Z!sm'^!sm1KQ3b!sm5]Q2bf]!sm+P!sm+]!sm'b!sm1LQ3a!sm5`Q2efY!sm+N!sm+`!sm'e!sm1MQ3`!sm5fQ2hfU!sm+L!sm+f!sm'h!sm1NQ3_!sm5iQ2jfQ!sm+J!sm+i!sm'j!sm1OQ3^!sm5kQ2lfM!sm+H!sm+k!sm'l!sm1PQ3]!sm5mQ2nfI!sm+F!sm+m!sm'n!sm1QQ3\!sm5oQ2pfE!sm+D!sm+o!sm'pO1O1S3k!sp,RQ3[!sp5qQ2rfA!sp+B!sp+q!sp'r!t_1SQ3Z!sm5sQ2tf=!sm+@!sm+s!sm't!sm1TQ3Yg00\`!sg$O1!s;$UQ3X!t&5wQ2pf5!t&$f}!t#+wQ!uS/VQ3W!s`5yQ30f1!s`%{!s`+y!ta&30!ta-!sa3}Q32f0!sa%y!sa+}!sa'2!sa+O4!s$E!#<a+ei223R19pB0122i233R18!s3$3f1f0O2n21110!s#$12!s/&i241H!sK$4i253R17!s3$5!sX=!sS'63R16!s3$6!sSE73R15!s3$7!sSE83R1!#:?$8!sSE93R13!s3$9!sSE:3R12!s3$:!sSE;3R11!s3$;!sSE<3R1!s3%<!sSE=2R!wl%=!sRE>2R!x3%>!sRE?2R!x,%?!sRE@2R!x+%@!sREA2R!x'%A!sREB2R!x&%B!sREC2R!x%%C!sRED2R!x$%D!sREE2R!x#%E!sR=i2F3CLRpB212Fi2G3D16!s3$G!s9'H3D15!s3$H!s9'I3D14!s3$I!s9'J3D13!s3$J!s9'K3D12!s3$K!s9'L3D11!s3$L!s9'M3D10!s3$M!s9'N2D9!s2$N!s8'O2D8!s2$O!s8'P2D7!s2$P!s8'Q2D!u0%Q!s8'R2D!u/%!uU+S2D!u-%S!s8'T2D!u,%T!s8'U2D!u+%U!s8'V2D!u'%V!s8'W2D!u&%W!s8'X1D!s1$X!w7$Fi2Y2RT!s2$Yo").
Qed.

Lemma ashadow_avail_munchD : forall st st' c,
  ashadow_avail L st m c ->
  c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c) ->
  c_mapped_free_array (get_cls st' c) = c_mapped_free_array (get_cls st c) ->
  (0 < shlen (K_FREEARR_OFF - c_mapped_user (get_cls st c)) ->
     disjoint_from W (shad (aregion L c + c_mapped_user (get_cls st c))) (shlen (K_FREEARR_OFF - c_mapped_user (get_cls st c)))) ->
  (0 < shlen (K_FREEARR_MAX - c_mapped_free_array (get_cls st c)) ->
     disjoint_from W (shad (afreearr L c + c_mapped_free_array (get_cls st c))) (shlen (K_FREEARR_MAX - c_mapped_free_array (get_cls st c)))) ->
  ashadow_avail L st' m' c.
Proof.
  intros st st' c [Z1 Z2] E1 E2 D1 D2. unfold ashadow_avail. cbv zeta. rewrite E1, E2.
  split; [eapply azero_munchD; [exact Z1 | exact MU | exact D1] | eapply azero_munchD; [exact Z2 | exact MU | exact D2]].
Qed.

Lemma aregion_cells_munchD : forall st st' c,
  aregion_cells L st m c ->
  c_num_freed (get_cls st' c) = c_num_freed (get_cls st c) ->
  c_mapped_free_array (get_cls st' c) = c_mapped_free_array (get_cls st c) ->
  c_allocated_user (get_cls st' c) = c_allocated_user (get_cls st c) ->
  c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c) ->
  disjoint_from W (aregion_info L c) 128 ->
  aregion_cells L st' m' c.
Proof.
  intros st st' c RC E1 E2 E3 E4 D. unfold aregion_cells in *. cbv zeta in *. rewrite E1, E2, E3, E4.
  destruct RC as (A1 & A2 & A3 & A4 & A5).
  pose proof (disjoint_from_sub W _ _ (aregion_info L c) 16 D ltac:(lia) ltac:(lia) ltac:(lia)) as Da.
  pose proof (disjoint_from_sub W _ _ (aregion_info L c + 16) 48 D ltac:(lia) ltac:(lia) ltac:(lia)) as Db.
  pose proof (disjoint_from_sub W _ _ (aregion_info L c + 64) 4 D ltac:(lia) ltac:(lia) ltac:(lia)) as Dc.
  pose proof (disjoint_from_sub W _ _ (aregion_info L c + 68) 1 D ltac:(lia) ltac:(lia) ltac:(lia)) as Dd.
  pose proof (disjoint_from_sub W _ _ (aregion_info L c + 72) 56 D ltac:(lia) ltac:(lia) ltac:(lia)) as De.
  split; [xcellD|]. split; [xcellD|]. split; [eapply junk_munchD; [exact A3 | exact MU | intros _; exact Dc]|].
  split; [xcellD|]. eapply junk_munchD; [exact A5 | exact MU | intros _; exact De].
Qed.

(** guarded at a zero-size free array (ARepFrame's afreearray_frame takes the range unguarded) *)
Lemma afreearray_munchD : forall st st' X c,
  afreearray L st X m c ->
  c_num_freed (get_cls st' c) = c_num_freed (get_cls st c) ->
  c_mapped_free_array (get_cls st' c) = c_mapped_free_array (get_cls st c) ->
  Z.of_nat (length (xc_free (x_cls X c))) = c_num_freed (get_cls st c) -> 0 <= c_num_freed (get_cls st c) ->
  (0 < c_mapped_free_array (get_cls st c) -> disjoint_from W (afreearr L c) (c_mapped_free_array (get_cls st c))) ->
  4 * c_num_freed (get_cls st c) <= c_mapped_free_array (get_cls st c) ->
  (0 < shlen (c_mapped_free_array (get_cls st c)) ->
     disjoint_from W (shad (afreearr L c)) (shlen (c_mapped_free_array (get_cls st c)))) ->
  afreearray L st' X m' c.
Proof.
  intros st st' X c FA E1 E2 LEN POS D LE DS. unfold afreearray in *. cbv zeta in *. rewrite E1, E2.
  destruct FA as (A1 & A2 & A3).
  split; [| split].
  - eapply u32arr_munchD; [exact A1 | exact MU |]. rewrite length_map. intros Hp.
    eapply disjoint_from_sub; [exact (D ltac:(lia)) | lia | lia | lia].
  - eapply junk_munchD; [exact A2 | exact MU |]. intros Hp. eapply disjoint_from_sub; [exact (D ltac:(lia)) | lia | lia | lia].
  - eapply junk_munchD; [exact A3 | exact MU | exact DS].
Qed.

Lemma acache_cells_munchD : forall st st' X c,
  acache_cells L st X m c ->
  c_count (get_cls st' c) = c_count (get_cls st c) -> a_cinit st' = a_cinit st ->
  disjoint_from W (acache_addr L c) 80 ->
  acache_cells L st' X m' c.
Proof.
  intros st st' X c [tail (A1 & A2 & A3)] E1 E2 D. unfold acache_cells. cbv zeta.
  rewrite E1, (max_count_eq st st' c E2), E2. exists tail.
  split; [| split; [| exact A3]].
  - eapply cells_munchD; [exact A1 | exact MU |]. cbn [cells_size csize Nat.add].
    eapply disjoint_from_sub; [exact D | lia | lia | lia].
  - eapply u32arr_munchD; [exact A2 | exact MU |]. rewrite length_app, length_map. intros _.
    eapply disjoint_from_sub; [exact D | unfold acache_addr; lia | lia | lia].
Qed.

Lemma aslot_busy_munchD : forall b,
  aslot_busy L m b -> xb_fits b ->
  disjoint_from W (xb_alloc L b) (size_of_class (xb_class b)) ->
  aslot_busy L m' b.
Proof.
  intros b SB FIT D. unfold aslot_busy, xb_fits in *. cbv zeta in *. unfold xb_hdr, xb_user in *.
  set (AB := xb_alloc L b) in *. set (S := size_of_class (xb_class b)) in *. set (n := xb_n b) in *. set (rz := rz_size n) in *.
  destruct (xb_st b).
  - destruct FIT as (N & RZ & FIT). destruct SB as (LH & [stb [E HDR]] & UJ). split; [| split].
    + intros H16. destruct (LH H16) as [LC J]. split.
      * eapply cells_munchD; [exact LC | exact MU |]. cbn [cells_size csize Nat.add]. eapply disjoint_from_sub; [exact D | lia | lia | lia].
      * eapply junk_munchD; [exact J | exact MU |]. intros Hp. eapply disjoint_from_sub; [exact D | lia | lia | lia].
    + exists stb. split; [exact E|]. eapply cells_munchD; [exact HDR | exact MU |]. cbn [cells_size csize Nat.add].
      eapply disjoint_from_sub; [exact D | lia | lia | lia].
    + eapply junk_munchD; [exact UJ | exact MU |]. intros Hp. eapply disjoint_from_sub; [exact D | lia | lia | lia].
  - destruct FIT as (N & RZ & FIT). destruct SB as (LH & [stb [E HDR]] & UJ). split; [| split].
    + intros H16. destruct (LH H16) as [LC J]. split.
      * eapply cells_munchD; [exact LC | exact MU |]. cbn [cells_size csize Nat.add]. eapply disjoint_from_sub; [exact D | lia | lia | lia].
      * eapply junk_munchD; [exact J | exact MU |]. intros Hp. eapply disjoint_from_sub; [exact D | lia | lia | lia].
    + exists stb. split; [exact E|]. eapply cells_munchD; [exact HDR | exact MU |]. cbn [cells_size csize Nat.add].
      eapply disjoint_from_sub; [exact D | lia | lia | lia].
    + eapply junk_munchD; [exact UJ | exact MU |]. intros Hp. eapply disjoint_from_sub; [exact D | lia | lia | lia].
  - eapply junk_munchD; [exact SB | exact MU | intros _; exact D].
Qed.

Lemma aslots_munchD : forall st st' X c,
  aslots L st X m c ->
  ndist st' c = ndist st c ->
  c_allocated_user (get_cls st' c) = c_allocated_user (get_cls st c) ->
  c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c) ->
  (forall k, 0 <= k < ndist st c ->
       disjoint_from W (aslot_addr L c k) (size_of_class c)
    /\ (forall b, busy_of X c k = Some b -> xb_class b = c /\ xb_slot b = k /\ xb_fits b)) ->
  (0 < c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c) ->
   disjoint_from W (aregion L c + c_allocated_user (get_cls st c)) (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c))) ->
  aslots L st' X m' c.
Proof.
  intros st st' X c [SL UND] E0 E1 E2 OTH DU. unfold aslots. cbv zeta. rewrite E0, E1, E2. split.
  - intros k Hk. destruct (OTH k Hk) as (D & WFB). specialize (SL k Hk).
    destruct (busy_of X c k) as [b|].
    + destruct (WFB b eq_refl) as (C1' & K1 & FIT1).
      eapply aslot_busy_munchD; [exact SL | exact FIT1 |].
      unfold xb_alloc. rewrite C1', K1. exact D.
    + eapply junk_munchD; [exact SL | exact MU | intros _; exact D].
  - eapply junk_munchD; [exact UND | exact MU | exact DU].
Qed.

Lemma aslot_shadow_munchD : forall st st' X c,
  aslot_shadow L st X m c ->
  ndist st' c = ndist st c ->
  c_allocated_user (get_cls st' c) = c_allocated_user (get_cls st c) ->
  c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c) ->
  (forall k, 0 <= k < ndist st c -> disjoint_from W (shad (aslot_addr L c k)) (shlen (size_of_class c))) ->
  (0 < shlen (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c)) ->
   disjoint_from W (shad (aregion L c + c_allocated_user (get_cls st c))) (shlen (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c)))) ->
  0 <= shlen (size_of_class c) ->
  aslot_shadow L st' X m' c.
Proof.
  intros st st' X c [SL UND] E0 E1 E2 OTH DU POS. unfold aslot_shadow. cbv zeta. rewrite E0, E1, E2. split.
  - intros k Hk. specialize (SL k Hk).
    eapply cells_munchD; [exact SL | exact MU |]. cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by exact POS.
    exact (OTH k Hk).
  - eapply fill_munchD; [exact UND | exact MU | exact DU].
Qed.
End FramesD.
End CANSEC2.

(** ** lda_W's ranges, and the disjointness every component of AREP needs from them *)
Section CANSEC3. Context {rc : runConstT}.
Section LdaW.
Variables (L : alayout) (st : astate) (cs : list achunk) (mb ms n : Z) (sp : word) (STK : Z).
Hypothesis SWF : asec_wf L st cs.
Hypothesis CIN : In (CSec mb ms n) cs.
Hypothesis HSTK : ATOP <= bv_unsigned sp - STK.

Let ALO : alayout_ok L := proj1 SWF.
Let WL := lda_W L st cs mb ms (AINSTANCE + 688) sp STK.

Lemma swf1_of : forall ch, In ch cs -> sec_wf1 L ch.
Proof. intros ch Hin. pose proof SWF as (_ & _ & _ & _ & _ & F & _). rewrite Forall_forall in F. exact (F ch Hin). Qed.

Lemma sec_ms_ge : forall mb0 ms0 n0, sec_wf1 L (CSec mb0 ms0 n0) -> 4096 <= ms0.
Proof.
  intros mb0 ms0 n0 W1. cbn [sec_wf1] in W1. destruct W1 as (G1 & G2 & G3 & G4 & G5 & G6 & _).
  pose proof (sec_facts n0 ltac:(unfold AREQMAX in *; lia) G6) as (_ & _ & _ & _ & _ & NSE & _ & MSR & _).
  rewrite <- G4 in MSR. pose proof (rounded_size_ge n0) as RG. lia.
Qed.

(** every nonempty range of lda_W *)
Lemma ldaW_class : forall iv, In iv WL -> fst iv < snd iv ->
     ATOP <= fst iv
  \/ (AINSTANCE <= fst iv /\ snd iv <= AINSTANCE + 728)
  \/ (al_t L + 2800 <= fst iv /\ snd iv <= al_t L + 3168)
  \/ (forall a, fst iv <= a < snd iv -> ~ aknown L a).
Proof.
  intros iv IN NE. unfold WL, lda_W in IN. apply in_app_iff in IN. destruct IN as [IN|IN].
  - pose proof SWF as (_ & PA & (NR1 & NR2) & _). pose proof (swf1_of _ CIN) as W1.
    cbn [In] in IN. destruct IN as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; cbn [fst snd] in *.
    + left. lia.
    + right; left. lia.
    + right; left. unfold AINSTANCE in *. lia.
    + right; right; right. intros a Ha K. apply (clear_ptr L ALO a); [lia| exact K].
    + right; right; left. lia.
    + right; right; right. intros a Ha K. exact (clear_chunk L ALO mb ms n a W1 Ha K).
    + right; right; right. intros a Ha K. apply (clear_chunk_shadow L ALO mb ms n a W1); [rewrite shlen_div in Ha; lia| exact K].
  - unfold sec_hdr_W in IN. apply in_flat_map in IN. destruct IN as (ch & CH & IN).
    destruct ch as [c0 n0|mb0 ms0 n0]; cbn in IN; [destruct IN|].
    destruct IN as [<-|[]]. cbn [fst snd] in *. right; right; right. intros a Ha K.
    pose proof (swf1_of _ CH) as W1. pose proof (sec_ms_ge _ _ _ W1) as MS.
    apply (clear_chunk L ALO mb0 ms0 n0 a W1); [lia| exact K].
Qed.

Let WF := List.filter nonempty WL.

(** a range of AREP's: aknown, below ATOP, apart from the instance window and the stats *)
Lemma Kd : forall A k, 0 < k -> A + k <= ATOP ->
  (A + k <= AINSTANCE \/ AINSTANCE + 728 <= A) -> (A + k <= al_t L + 2800 \/ al_t L + 3168 <= A) ->
  (forall a, A <= a < A + k -> aknown L a) -> disjoint_from WF A k.
Proof.
  intros A k K0 K1 K2 K3 K4. apply ARepExt.disjoint_from_Forall. apply Forall_forall. intros iv IN.
  unfold WF in IN. apply List.filter_In in IN. destruct IN as [IN NE]. unfold nonempty in NE. apply Z.ltb_lt in NE.
  destruct (ldaW_class iv IN NE) as [C|[C|[C|C]]]; [lia|lia|lia|].
  destruct (Z_le_gt_dec (A + k) (fst iv)) as [D|D]; [left; exact D|].
  destruct (Z_le_gt_dec (snd iv) A) as [D'|D']; [right; exact D'|].
  exfalso. apply (C (Z.max A (fst iv))); [lia|]. apply K4. lia.
Qed.

(** the regions AREP lives in *)
Lemma Kimg : forall A k, 0 < k -> AIMG_LO <= A -> A + k <= AIMG_HI -> (A + k <= AINSTANCE \/ AINSTANCE + 728 <= A) ->
  disjoint_from WF A k.
Proof.
  intros A k K0 K1 K2 K3. pose proof atop_range as ATR. pose proof (ao_t L ALO) as (_ & OT1 & OT2 & _ & OTi).
  apply Kd; [exact K0| unfold AIMG_HI in *; lia| exact K3| unfold iclr, AIMG_LO, AIMG_HI in *; lia|].
  intros a Ha. unfold aknown. left. left. split; [unfold AIMG_LO in *; lia| unfold AINSTANCE in *; lia].
Qed.
Lemma Kt : forall A k, 0 < k -> al_t L <= A -> A + k <= al_t L + 4096 -> (A + k <= al_t L + 2800 \/ al_t L + 3168 <= A) ->
  disjoint_from WF A k.
Proof.
  intros A k K0 K1 K2 K3. pose proof (ao_t L ALO) as (_ & OT1 & OT2 & _ & OTi).
  apply Kd; [exact K0| lia| unfold iclr, AIMG_LO, AIMG_HI, AINSTANCE in *; lia| exact K3|].
  intros a Ha. unfold aknown. do 5 right. left. lia.
Qed.
Lemma Kctx : forall A k, 0 < k -> al_ctx L <= A -> A + k <= al_ctx L + 65536 -> disjoint_from WF A k.
Proof.
  intros A k K0 K1 K2. pose proof (ao_ctx L ALO) as (_ & OC1 & OC2 & _ & OCi). pose proof (ad_t_ctx L ALO) as D.
  unfold adisj in D.
  apply Kd; [exact K0| lia| unfold iclr, AIMG_LO, AIMG_HI, AINSTANCE in *; lia| lia|].
  intros a Ha. unfold aknown. do 6 right. left. lia.
Qed.
Lemma Kres : forall A k, 0 < k -> al_res L <= A -> A + k <= al_res L + 137439023104 -> disjoint_from WF A k.
Proof.
  intros A k K0 K1 K2. pose proof (ao_res L ALO) as (_ & OR1 & OR2 & _ & _). pose proof (ao_res_hi L ALO) as ORH.
  pose proof (ad_t_res L ALO) as D. unfold adisj in D.
  apply Kd; [exact K0| lia| unfold AINSTANCE; lia| lia|].
  intros a Ha. unfold aknown. do 7 right. left. lia.
Qed.
(*              the RELRO globals' shadow block in          's r2 spelling (ARep / ARepFrame / ARepExt: the shadow of
   configuration_table - 736, 1024 bytes); 11-15 had its numerals *)
Lemma Kgsh : forall A k, 0 < k -> (addr! (Z.shiftr (AddrA.d_configuration_table - 736) 3 + 2147450880)) <= A ->
  A + k <= (addr! (Z.shiftr (AddrA.d_configuration_table - 736) 3 + 2147450880 + 1024)) -> disjoint_from WF A k.
Proof.
  intros A k K0 K1 K2. pose proof atop_range as ATR. pose proof (ao_t L ALO) as (_ & OT1 & OT2 & OTs & _).
  apply Kd; [exact K0| lia| unfold AINSTANCE; lia| unfold sclr, KLS in OTs; lia|].
  intros a Ha. unfold aknown. left. right. left. split; [unfold KLS; lia|].
  rewrite shad_div. unfold AIMG_HI, ASHOFF. lia.
Qed.
(** the size classes' shadows (regions 1 .. 31) *)
Lemma Kregsh : forall X0 X1 A k, 0 < k -> al_space_beg L + K_REGION <= X0 -> X1 <= al_space_beg L + K_SPACE_SIZE ->
  shad X0 <= A -> A + k <= shad X1 -> disjoint_from WF A k.
Proof.
  intros X0 X1 A k K0 K1 K2 K3 K4. pose proof atop_range as ATR.
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4). pose proof (ao_t L ALO) as (_ & OT1 & OT2 & OTs & _).
  assert (B0 : shad (al_space_beg L) + 536870912 <= shad X0).
  { rewrite !shad_div. unfold K_REGION, K_ALIGN in *. change (2^32) with 4294967296 in K1. clear -K1 SP3. Z.div_mod_to_equations. lia. }
  assert (B1 : shad X1 <= shad (al_space_beg L) + 17179869184).
  { rewrite !shad_div. unfold K_SPACE_SIZE, K_ALIGN in *. change (2^37) with 137438953472 in K2. clear -K2 SP3. Z.div_mod_to_equations. lia. }
  assert (B2 : shad (al_space_beg L) + 17179869184 <= 0x10007fff8000).
  { rewrite shad_div. unfold K_SPACE_SIZE, K_SPACE_EXTRA, ASHOFF in *. change (2^37) with 137438953472 in SP2.
    clear -SP2 SP4 ATR. Z.div_mod_to_equations. lia. }
  assert (B3 : 0x7fff8000 <= shad (al_space_beg L)).
  { rewrite shad_div. unfold ASHOFF. pose proof (Z.div_pos (al_space_beg L) 8 ltac:(lia) ltac:(lia)). lia. }
  apply Kd; [exact K0| lia| unfold AINSTANCE; lia| unfold sclr, KLS in OTs; lia|].
  intros a Ha. unfold aknown. right. left. lia.
Qed.
(** the stack's shadow above ATOP *)
Lemma Kstksh : forall k, 0 < k -> shad ATOP + k <= shad (al_top L) -> disjoint_from WF (shad ATOP) k.
Proof.
  intros k K0 K1. pose proof atop_range as ATR. pose proof ATOP_al16 as ATA.
  pose proof (ao_stack L ALO) as (S1 & S2 & S3 & S4). pose proof (ao_t L ALO) as (_ & OT1 & OT2 & OTs & _).
  assert (B1 : shad (al_top L) <= 0x10007fff8000).
  { rewrite shad_div. unfold ASHOFF. change (2^47) with 140737488355328 in S3. clear -S3. Z.div_mod_to_equations. lia. }
  assert (B2 : 0x7fff8000 + 0x7fff7f800000 / 8 <= shad ATOP).
  { rewrite shad_div. unfold ASHOFF. clear -ATR. Z.div_mod_to_equations. lia. }
  apply Kd; [exact K0| lia| unfold AINSTANCE; lia| unfold sclr, KLS in OTs; lia|].
  intros a Ha. unfold aknown. do 3 right. left. lia.
Qed.

(** the depot hole's frame condition, over every nonempty range of lda_W *)
Lemma depot_clear : Forall (fun iv => forall a, fst iv <= a < snd iv ->
                       ~ (AddrA.d__ZN11__sanitizerL10stackStoreE <= a < AddrA.d__ZZN11__sanitizer17StackTracePrinter9GetOrInitEvE18stacktrace_printer) /\ ~ (al_nodes L <= a < al_nodes L + 1048576)
                       /\ ~ (al_store L <= a < al_store L + 8388608)) WF.
Proof.
  apply Forall_forall. intros iv IN a Ha.
  unfold WF in IN. apply List.filter_In in IN. destruct IN as [IN NE]. unfold nonempty in NE. apply Z.ltb_lt in NE.
  pose proof atop_range as ATR.
  pose proof (ao_nodes L ALO) as ON. pose proof (aobj_img _ _ ON ltac:(lia)) as ONI. destruct ON as (_ & ON1 & ON2 & _).
  pose proof (ao_store L ALO) as OS. pose proof (aobj_img _ _ OS ltac:(lia)) as OSI. destruct OS as (_ & OS1 & OS2 & _).
  pose proof (ao_t L ALO) as (_ & OT1 & OT2 & _ & OTi).
  pose proof (ad_t_nodes L ALO) as DTN. pose proof (ad_t_store L ALO) as DTS. unfold adisj in DTN, DTS.
  destruct (ldaW_class iv IN NE) as [C|[C|[C|C]]].
  - unfold AIMG_HI in *. lia.
  - unfold AINSTANCE, AIMG_HI in *. lia.
  - unfold iclr, AIMG_LO, AIMG_HI in *. lia.
  - specialize (C a Ha). split; [| split]; intros Hd; apply C; unfold aknown.
    + left. left. unfold AIMG_HI, AINSTANCE. lia.
    + do 8 right. left. exact Hd.
    + do 9 right. left. exact Hd.
Qed.
End LdaW.

(** ** piece (d) *)
Theorem arep_secstep : arep_secstepA.
Proof.
  intros H L st X m m' cs mb ms n sp STK AR HL HDM SWF CIN HSTK MU0 INST' STATS'.
  pose proof SWF as (ALO & _).
  pose proof (munch_filter_nonempty _ m m' MU0) as MU. clear MU0.
  pose proof (Kimg L st cs mb ms n sp STK SWF CIN HSTK) as KI. pose proof (Kt L st cs mb ms n sp STK SWF CIN HSTK) as KT.
  pose proof (Kctx L st cs mb ms n sp STK SWF CIN HSTK) as KC. pose proof (Kres L st cs mb ms n sp STK SWF CIN HSTK) as KR.
  pose proof (Kgsh L st cs mb ms n sp STK SWF CIN HSTK) as KG. pose proof (Kregsh L st cs mb ms n sp STK SWF CIN HSTK) as KRS.
  pose proof (Kstksh L st cs mb ms n sp STK SWF CIN HSTK) as KSS. pose proof (depot_clear L st cs mb ms n sp STK SWF CIN HSTK) as DPC.
  set (WF := List.filter nonempty (lda_W L st cs mb ms (AINSTANCE + 688) sp STK)) in *.
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (ao_t L ALO) as OT. pose proof (ao_ctx L ALO) as OC. pose proof (ao_res L ALO) as ORS.
  pose proof (ao_res_hi L ALO) as ORH. unfold aobj, sclr, KLS in OT, OC, ORS. pose proof (ao_space L ALO) as RSP.
  pose proof atop_range as ATR.
  destruct AR as (WFX & RT & INST & THR & CLS & HQ & HS & HD & HRO & RT2 & AVL & RT3).
  pose proof WFX as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ & CINIT).
  split; [exact WFX|].
  split. { eapply arep_rt_munchD; [exact MU | exact RT |]. unfold rt_hulls, ATP88, ATSD.
           repeat (apply Forall_cons; [cbn [fst snd]; first [apply KI; clear; unfold AIMG_LO, AIMG_HI, AINSTANCE, GOT_PGSZ, GOT_CFLAGS, ATP; lia | apply KC; clear; lia] |]).
           apply Forall_nil. }
  split; [exact INST'|].
  split.
  { destruct THR as (T0 & T40 & CACHES & CSTATS & _ & UNW & TFS & TSH). unfold athread.
    split; [eapply cells_munchD; [exact T0 | exact MU | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply KT; clear; lia]|].
    split; [eapply cells_munchD; [exact T40 | exact MU | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply KT; clear; lia]|].
    split. { intros c Hc. eapply acache_cells_munchD; [exact MU | exact (CACHES c Hc) | reflexivity | reflexivity |].
             unfold acache_addr. unfold K_NUM_CLASSES in Hc. apply KT; clear -Hc; lia. }
    split; [eapply junk_munchD; [exact CSTATS | exact MU | intros _; apply KT; clear; lia]|].
    split; [exact STATS'|].
    split; [eapply cells_munchD; [exact UNW | exact MU | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply KT; clear; lia]|].
    split; [destruct TFS as (fs & TF1 & TF2); exists fs; split; [eapply cells_munchD; [exact TF1 | exact MU | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply KT; clear; lia] | exact TF2]|].
    eapply wr_at_munchD; [exact TSH | exact MU |]. intros POS. apply KSS; [exact POS|].
    pose proof ATOP_al16 as ATA. rewrite <- shad_add_shlen by (clear -ATA; Z.div_mod_to_equations; lia).
    replace (ATOP + (al_top L - ATOP)) with (al_top L) by lia. lia. }
  split.
  { intros c Hc. destruct (CLS c Hc) as (REG & FARR & SLOTS & SHADOW).
    destruct (PERC c Hc) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & QLENF & QLENC & QCNTB & QND & QRANGE).
    pose proof (size_of_class_facts c Hc) as [QS QS16]. pose proof (aregion_mod L c SAL) as RM. unfold K_NUM_CLASSES in Hc.
    assert (RI : al_res L <= aregion L c /\ aregion L c + K_REGION <= al_space_beg L + K_SPACE_SIZE
                 /\ al_space_beg L + K_SPACE_SIZE + 4096 <= al_res L + 137439023104).
    { unfold aregion, K_REGION, K_SPACE_SIZE. change (2^37) with 137438953472. clear -Hc RSP. lia. }
    assert (RL : al_space_beg L + K_REGION <= aregion L c) by (unfold aregion, K_REGION; change (2^32) with 4294967296; clear -Hc; lia).
    destruct RI as (RI1 & RI2 & RI3). unfold K_REGION, K_SPACE_SIZE in RI2, RI3, RL. change (2^37) with 137438953472 in RI2, RI3.
    change (2^32) with 4294967296 in RI2, RL.
    split; [| split; [| split]].
    - eapply aregion_cells_munchD; [exact MU | exact REG | reflexivity | reflexivity | reflexivity | reflexivity |].
      apply KR; unfold aregion_info, ARI_STRIDE, K_SPACE_SIZE; change (2^37) with 137438953472; clear -Hc RSP; lia.
    - eapply afreearray_munchD; [exact MU | exact FARR | reflexivity | reflexivity | exact QLENF | exact Q5 | | clear -Q6; lia |].
      + intros POS. apply KR; unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX in *; [clear -POS; lia | clear -RI1; lia | clear -RI2 RI3 Q6; lia].
      + intros POS. apply (KRS (afreearr L c) (afreearr L c + c_mapped_free_array (get_cls st c))); [exact POS | | | lia |].
        * unfold afreearr, K_REGION, K_FREEARR_OFF. change (2^32) with 4294967296. clear -RL. lia.
        * unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX, K_SPACE_SIZE in *. change (2^37) with 137438953472. clear -RI2 Q6. lia.
        * rewrite <- shad_add_shlen by (unfold afreearr, K_FREEARR_OFF; clear -RM; Z.div_mod_to_equations; lia). lia.
    - eapply (aslots_munchD L WF m m' MU st _ X c); [exact SLOTS | reflexivity | reflexivity | reflexivity | |].
      + intros k Hk. pose proof (slot_in_region L st c k ltac:(clear -QS; lia) (proj1 Q1) Hk) as (P5 & P4 & P0).
        split.
        * apply KR; [clear -QS; lia | clear -P5 RI1; lia | clear -P4 Q1 Q2 RI2 RI3; unfold K_FREEARR_OFF in *; lia].
        * intros b Hb. pose proof Hb as Hb'. unfold busy_of in Hb'. apply find_some in Hb'. destruct Hb' as [HIn HP].
          apply andb_true_iff in HP. destruct HP as [HP1 HP2]. apply Z.eqb_eq in HP1. apply Z.eqb_eq in HP2.
          split; [exact HP1|]. split; [exact HP2|]. exact (awf_fits L st X b WFX HIn).
      + intros POS. apply KR; [clear -POS; lia | clear -Q1 RI1; lia | clear -Q1 Q2 RI2 RI3; unfold K_FREEARR_OFF in *; lia].
    - eapply (aslot_shadow_munchD L WF m m' MU st _ X c); [exact SHADOW | reflexivity | reflexivity | reflexivity | | | apply shlen_nonneg; clear -QS; lia].
      + intros k Hk. pose proof (slot_in_region L st c k ltac:(clear -QS; lia) (proj1 Q1) Hk) as (P5 & P4 & P0).
        pose proof (slot_aligned L c k SAL ltac:(unfold K_NUM_CLASSES; clear -Hc; lia)) as AL.
        assert (SP : 0 < shlen (size_of_class c)) by (rewrite shlen_div; clear -QS; Z.div_mod_to_equations; lia).
        apply (KRS (aslot_addr L c k) (aslot_addr L c k + size_of_class c));
          [exact SP | unfold K_REGION; change (2^32) with 4294967296; clear -P5 RL; lia | | lia |].
        * unfold K_SPACE_SIZE. change (2^37) with 137438953472. clear -P4 Q1 Q2 RI2. unfold K_FREEARR_OFF in *. lia.
        * rewrite <- shad_add_shlen by (clear -AL; Z.div_mod_to_equations; lia). lia.
      + intros POS. apply (KRS (aregion L c + c_allocated_user (get_cls st c)) (aregion L c + c_mapped_user (get_cls st c)));
          [exact POS | unfold K_REGION; change (2^32) with 4294967296; clear -Q1 RL; lia | | lia |].
        * unfold K_SPACE_SIZE. change (2^37) with 137438953472. clear -Q1 Q2 RI2. unfold K_FREEARR_OFF in *. lia.
        * replace (aregion L c + c_mapped_user (get_cls st c))
            with (aregion L c + c_allocated_user (get_cls st c) + (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c))) by lia.
          rewrite <- shad_add_shlen by (pose proof (mod16_of_class _ _ Q3 QS16 ltac:(clear -QS; lia)) as AM; clear -AM RM; Z.div_mod_to_equations; lia).
          lia. }
  split; [exact I|].
  split; [exact I|].
  split; [exact (HDM L m m' WF HD MU DPC)|].
  split; [eapply arelro_munchD; [exact HRO | exact MU | apply KI; clear; unfold ARELRO_LO, ARELRO_HI, AIMG_LO, AIMG_HI, AINSTANCE; lia]|].
  split; [eapply arep_rt2_munchD; [exact MU | exact RT2 | | |]; apply KI; clear; unfold AIMG_LO, AIMG_HI, AINSTANCE, GOT_PGSZ, GOT_CFLAGS, ATP; lia|].
  split; [| eapply arep_rt3_munchD; [exact MU | exact RT3 |]; unfold rt3_hulls;
            repeat (apply Forall_cons; [cbn [fst snd]; first [apply KI; clear; unfold AIMG_LO, AIMG_HI, AINSTANCE, GOT_PGSZ, GOT_CFLAGS, ATP; lia | apply KG; clear; first [lia | apply Z.leb_le; vm_compute; reflexivity]] |]); apply Forall_nil].
  intros c Hc. destruct (PERC c Hc) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & _). unfold K_NUM_CLASSES in Hc.
  pose proof (aregion_mod L c SAL) as RM.
  assert (RI2 : aregion L c + K_REGION <= al_space_beg L + K_SPACE_SIZE).
  { unfold aregion, K_REGION, K_SPACE_SIZE. change (2^37) with 137438953472. clear -Hc. lia. }
  assert (RL : al_space_beg L + K_REGION <= aregion L c) by (unfold aregion, K_REGION; change (2^32) with 4294967296; clear -Hc; lia).
  unfold K_REGION, K_SPACE_SIZE in RI2, RL. change (2^37) with 137438953472 in RI2. change (2^32) with 4294967296 in RI2, RL.
  eapply (ashadow_avail_munchD L WF m m' MU st); [exact (AVL c ltac:(unfold K_NUM_CLASSES; clear -Hc; lia)) | reflexivity | reflexivity | |].
  - intros POS. apply (KRS (aregion L c + c_mapped_user (get_cls st c)) (aregion L c + K_FREEARR_OFF));
      [exact POS | unfold K_REGION; change (2^32) with 4294967296; clear -Q1 RL; lia | | lia |].
    + unfold K_SPACE_SIZE, K_FREEARR_OFF. change (2^37) with 137438953472. clear -RI2. lia.
    + replace (aregion L c + K_FREEARR_OFF) with (aregion L c + c_mapped_user (get_cls st c) + (K_FREEARR_OFF - c_mapped_user (get_cls st c))) by lia.
      rewrite <- shad_add_shlen by (clear -RM Q4; unfold K_USER_MAP in *; Z.div_mod_to_equations; lia). lia.
  - intros POS. apply (KRS (afreearr L c + c_mapped_free_array (get_cls st c)) (afreearr L c + K_FREEARR_MAX)); [exact POS | | | lia |].
    + unfold afreearr, K_FREEARR_OFF, K_REGION. change (2^32) with 4294967296. clear -Q5 Q6 RL. lia.
    + unfold afreearr, K_SPACE_SIZE, K_FREEARR_OFF, K_FREEARR_MAX. change (2^37) with 137438953472. clear -RI2. lia.
    + replace (afreearr L c + K_FREEARR_MAX) with (afreearr L c + c_mapped_free_array (get_cls st c) + (K_FREEARR_MAX - c_mapped_free_array (get_cls st c))) by lia.
      rewrite <- shad_add_shlen by (unfold afreearr, K_FREEARR_OFF; clear -RM Q7; unfold K_FREEARR_MAP in *; Z.div_mod_to_equations; lia). lia.
Qed.
End CANSEC3.
