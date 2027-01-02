(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import BImg AProto ABase ABytes ARep ARepKit ARepFrame ALayout AHeapP AKitQ AMalloc_iface ADepot_iface ASec ASecFacts ASecFrame ASecModel. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import AModelFacts APrimFacts. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import F_amalloc_arep ARepExt.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ASecStore () := KReplay.lz_vm "#$:CC:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW5BothW9ASecModelAsfresh_true_factsI47Corelib4Init5Logic3and00!sA82eq!s@49Datatypes4bool00C9!uIySpec8AsanCtrl>mmap_answer_ok!tBz3Lib8RunConst4ATOP!uS~!uS,<sec_map_sizeK!w5A1!t`~!t`,6is_err!tZB2!tZ~!tZ,:avoid!sM$!t>~!t>,;asec_rangesC56Stdlib6ZArith6BinInt1Z2lt!v;,7Numbers7BinNums1Z01I!sD?0!s~<6modulo!t&@2!sD=8positive!sKI3!uV>e!sB<3add!wP~!wP,5TWO64!vh,5Lists7ListDef6Forall!#4O>pro!#51;or00C!s`;3fst!sC=snd!#7n~!#7n$4ASec>astartup_hullsC<!#94~!#94'Store7CANSEC15Valid9valid_geo!up~!up&5ABase4ablk!t;~!t;&=AM!sE%iface4pcov!uX~!uX07AIMG_HI!}`G1!}D=mul!wZ~!wZ2l_V!#8c;3nat!#3~-!sE71!ty~!ty0<al_ptr_array!v>~!v>4t!t;~!t;06al_ctx!t=~!t=08al_nodes!t?~!t?4store!}F~!}F1al_fak!#B`,!#9g8!{I=!#9g$1!sF=list02!uG~!uG&7ALayout7al_dtls!t@~!t@26al_res!uyB1!#8#~!#8#6:pcov_clearI4!#6H%9micromega:ZM!s1';!#6]$!ta$!#?A>!u=$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kin!{:$!tXK!sQ77EnvRing5PExpr05!sIE!slF2!tbD3Op2!t;G3K!v<A1!v{<8B!um&C!yl@CZ!sT$Checker_soundK!#Em7eq!t<8!sr-=!sr0C!yz<4fi!t3/!#4z81C;!#E%~!#E%88wt!#W6%!#4E~!#4E/:al!s-$_ok!#N<=3sub!#4H~!#4H$6AHeapP9sec!#4@$!#Wt}5Frame=disjoint_from!#8[~!#8[04ao!#AF~!#AF&!t=-bj!#;1~!#;12o!#B_~!#B_+!t?/re!#=c~!#=c18ao!#Cz~!#Cz-!tA/!#C|~!#C|,!vu/ptr!#5`~!#5`:9aobj4_int!#eV9x00!#7H~!#7H;aobj_int!#@o?1!#<oH3!x9~!x929!|0%_hi!vT~!vT>blk_in!#Oi~!#Oi/!t?%lin!#:p<pow!}s~!}s4d_t!#4Q~!#4Q45adis!#8C~!#8C1<ad!#5i$!u]~!u]6<ad!#5m$!tE~!tE6:ad_ptr!#9l~!#9l6d_t!#<H~!#<H4:!tA$!#;1~!#;15!tC%!#;3~!#;35!v{%ptr!zz~!zz6ctx!v}~!v}8!tE'!w#~!w#7:!tE&ptr!#ku~!#ku:2KW7WT_sha!#qZ~c9AsanEmbed4!t9$!#9v;div!u}~!u}?4KT_X!#R}'!#R]$4List2In!#>\~!#>\:2WT!#>V~!#>V-9AINSTANCE!#E,75False!#uU3!sC%6eq_in!yS{6Common7RunDraw:atop!#|Z$K!#XC?!#_}/!#[?D5Psatz06!sOK2!tLN1!#G:?3!#`eE8!#\];6option!t^8!#]J14!t7F6!sJF3!#\059SatDivModCZ_div_nonneg!s,&!~K<7div_mod!yn83not!s`<=mod_pos_bound!sMAneg!sM25!u'$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#_s74True!$0@{3Lib9LiaTuning9zify_done!zrK5!sOK7!xtF5!sJF7!#OUH1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Lemma sec_chunk_in_ranges : forall st mb ms n, In (CSec mb ms n) (sec_chunks_of st) -> In (mb, mb + ms) (asec_ranges st).
Proof.
  intros st mb ms n H. unfold sec_chunks_of in H. apply List.filter_In in H. destruct H as [H _].
  unfold asec_ranges. apply in_flat_map. exists (CSec mb ms n). split; [exact H| left; reflexivity].
Qed.

Lemma avoids_all_In : forall a n l iv, avoids_all a n l = true -> In iv l -> a + n <= fst iv \/ snd iv <= a.
Proof.
  intros a n l iv H Hin. unfold avoids_all in H. rewrite forallb_forall in H. specialize (H iv Hin).
  unfold iv_clear in H. apply orb_prop in H. destruct H as [H|H]; apply Z.leb_le in H; lia.
Qed.

(* [comment removed for export] *)
Lemma asec_wf_all : forall L st cs ch, asec_wf L st cs -> In ch cs -> exists mb ms n, ch = CSec mb ms n /\ sec_wf1 L (CSec mb ms n).
Proof.
  intros L st cs ch (_ & _ & _ & _ & _ & WF1 & _) Hin. pose proof (proj1 (Forall_forall _ _) WF1 ch Hin) as W1.
  destruct ch as [c n|mb ms n]; [destruct W1|]. exists mb, ms, n. split; [reflexivity| exact W1].
Qed.

Section Valid.
Variables (L : alayout) (RESV : list (Z * Z)) (st : astate) (n a : Z).
Let ms := sec_map_size n.
Hypothesis ALO : alayout_ok L.
Hypothesis N : 1 <= n <= AREQMAX.
Hypothesis PRIM : is_primary n = false.
Hypothesis FR : sfresh RESV st n a = true.
Hypothesis ROK : aresv_ok L RESV.

Lemma valid_geo : a mod 4096 = 0 /\ ablk a (a + ms) /\ a + ms <= ATOP /\ 0 < ms /\ ms = sec_map_size n.
Proof.
  destruct (sfresh_true_facts RESV st n a FR) as (_ & _ & AV & _ & POS & AL & TOPB & _).   (* [comment removed for export] *)
  pose proof (sec_facts n N PRIM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MSB).
  destruct ROK as (R1 & R2 & _).
  pose proof (pcov_clear _ _ _ _ _ R1 AV ltac:(unfold AIMG_HI; clear; lia) ltac:(clear -MSB; lia)) as C1.   (* [comment removed for export] *)
  pose proof (pcov_clear _ _ _ _ _ R2 AV ltac:(clear; lia) ltac:(clear -MSB; lia)) as C2.                    (* [comment removed for export] *)
  subst ms. split; [exact AL|]. split; [| split; [exact TOPB| split; [clear -MSB; lia| reflexivity]]].
  unfold ablk, KLS. unfold AIMG_HI in *. clear -C1 C2 POS TOPB MSB. lia.   (* [comment removed for export] *)
Qed.

(* [comment removed for export] *)
Lemma valid_hulls : Forall (fun iv => a + ms <= fst iv \/ snd iv <= a) (astartup_hulls L).
Proof.
  ltac2:(KReplay.run1z (kr_t_ASecStore ()) [] "#$HEp%1p%2p%3p'2g0000p,2rcp,4RESVp,2stp,1np,1ap,2FRO6g001nS10g002IS11g002cS12g003Cg0057S13!sk$O1g006`S14p,1nO1p,1aO3g008RS15O3S16Q10Q11Q!sd$92!sG$1g00:^O3S17!sD/;>S18p,1aQ!su,!tr$O3Q!ss%9!sU+Q!sP2g00<n!uB$O1!sU+:Q!u:$>_S1;g00?;S1<!tO$2S1=!sq%g00?YS1>g00@7p,1ag00@WS1?g00A5S1@Q!s%Cg00AZS1AO1!s$9S1BO1S1CO2Q1<O3S1D!td%B?S1Eg00B[S1F!uB0O2Q!v}+O2S1GQ1;!ti&C8O2S1HO2S1IO2S1JO2S1KO2S1LO2S1MO2S1NO2!uR$6Q1Ng00Dcg00EDQ1>Q1>O2S1OQ1Og00EdS1PQ1EQ!tL%p,2msO2S1Qg00F>S1R!sX%f0O3O2Q!ty$F[S1S!s=,!vi%O2i202ivpB0120S1Tg00G8p,1LO1O3S1Uf!tZ&!tc$7Q1MQ!s:%!s1%0Q19Q1L!s:&!s1%0Q1:Q1K!s:&!s1%0Q1=Q1J!s:&!s1%0Q1DQ1I!s:&!s1%0Q1GQ1H!s:&GQ1Hg00Hn!sS'0g00K2!{g&1aQ1QO3S1V!sE$EQ1Q!w@1W!s>$;Q1<!v=+X!z>$>!s6$!wx,3S1YO2S1ZO2S1[O2S1\!wL&DQ1\!to,\!s:$VQ1[!s:&!s1%0Q1WQ1Z!s:&!s1%0Q1XQ1Y!s:&XQ1Yp,3ROK!u:%L_S1]!|,&Q1?!zR1!z/$^!z='_O1S1`g00NTO3S1a!t%$!sb<!{K<PDS1bQ!s%&@Q!s2,!s%D!|%$S1c!|0;!s$E!ttJ!s%-b!s%R^!tSE!s$B3S1d!vy0g00PiS1eQ1Cg00QFS1fp,1Lg00S3S1gQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%9g00SR!{RF!s$~!s$[S1h!sKE!s$~!s$~!s$MS1iO1S1jO2O2S1kQ1FQ1k!#6;Kb!s2:@Q1_!t0,lO1!s$ES1mO2O3S1n!#5i2T1S1o!#>\$!tm$!s2+!ts/!t2+S1pO2S1qO3S1r!sq3UfS1s!sq-!s2+CO2S1tO3S1u!sZ3WSS1v!sZ-!s2+`O2S1wO3S1x!sZ3YBS1y!sZ-y!u%-lO1S1zO2S1{O3S1|!sb3[3S1}!sb-!s2+!uN$~O3S20!sZ3\dS21!sZ,!s2,!x6Sb!s>4!s8%AO1!s$QS22O2S23O3S24!#>~1eQ1CQ!#:y$!#3xU!s%~!s%~!s%nj!wDE!s$KS25!sKE!s$~!s$$S26O!yC$7!zz$7!}D$O3S28!yN?hO2S29O2S2:!s]$:!}G%2;O3S2<!s`?iO2S2=O2S2>!s`$>!#DZNb!{{-!s%%!#E{KS2?O2S2@O3S2A!to>25O2S2BO2S2C!to$C!#4N$2DO3S2E!|[~!|[~!|[~!|[`!s%~!s%~!s%V26!z`E!s$~!s$~!s$~!s$XS2FO2S2GO2S2H!}w$H!}w&IO3S2J!}t~!}t~!}tx2F!vmE!s$~!s$I2S2KO2S2L!x:$L!x:&MO3S2NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[!#[:%aQ2!#Z~&!s1%0Q1dQ2!#Z~&!s1%0Q1nQ2!#Z~&!s1%0Q1rQ2X!s:&!s1%0Q1uQ2W!s:&!s1%0Q1xQ2V!s:&!s1%0Q1|Q2U!s:&!s1%0Q20Q2T!s:%!s1&0Q24Q2S!s:&!s1%0Q28Q2R!s:&!s1%0Q2<Q2Q!s:&!s1%0Q2AQ2P!s:&!s1%0Q2EQ2O!s:&!s1%0Q2JQ2N!s:&JQ2Ng00^TS2\Q1OQ1Tg00_5S2]!#b&$Q2LQ2MO4S2^g00_US2_Q1OQ!sE,HQ2IO4S2`Q!s@2!#Gu+~O4S2a!sF4!#Hy'{O4S2b!sF3!#H%'23O4S2c!sF2g00`5S2d!#HZ,!s2+!yM$eO4S2f!s|4CQ2DO4S2g!t^4!#K5'wO4S2h!sF4!#L1'tO4S2i!t^5agS2j!t^-!s2+mO2S2kO4S2l!t^4>Q2@O4S2m!s@4:Q2;O4S2n!tX4!#NV'qO4S2og00cXS2pQ1OO1S2qO3S2rO3S2sO3S2tO3S2uO3S2vO3S2wO3S2xO3S2yO3S2zO3S2{O3S2|O3g00d8S2}!#63&!xj$!#hO'f0p+01L!tj$pg00f3S2~O1g00f_S30Q!s3&g?Q1>f1O2S3!s5$]S32Q1>!sB$h;S33g00h_S34!s;'iJS35g00iiS36Q36g00jIS37g00jiS38!v{%kT!s-%l7S39!u|$CO2S3:g00lZ!s6$AO2S3;O3S3<g00m=S3=g00mdS3!vT$3<Q3:O3O4g00nGS3?O7g00ngQ!tX&Q37O2S3@g00oIf0f2g010;Q12Q15O2!#oo&10Uf0f2O!s<$3dg011A!tL$<f1O3O4S3Ai214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124S3B!su$;!#:P$f0O2S3CQ1FQ3!#Es$O2pB1!sO$Df0Q2KO1i257__arith!sx$5fjO9Q!#mV%QQ!#mC&Q2^!#mD%Q!#m?&!s9$!#m@&eQ!~`'Q2`Q2|Q!xv-HQ2I!xv,1!xv%3BQ!tR%GO1!tGA`!tG5`!tG9aQ2{!tG-!#3J,!tM,I!zE-!z3$Q!z;&Q31Q!z&&Q33!xF,5Q!yn$Q37Q!yd$Q3;Q3=Q!y,&;Q!yf&pO2O3O4Q3?O7Q3@Q3A!x0%!w|%!ws%!wk'E!wk%f0Q1Ff0!sb%!w_+!s8$!u0&!v9Ca!v95a!v99bQ2z!v9/!#6=+!v9,M!v9zz!v9L!v62z!v6,f0!u&+!v3Cb!v35b!v39cQ2y!zg/!#9&+!v3,E!v3y22!v3Z!s_$!v3,!u&'!v3Cc!v35c!v39fQ2x!v3/!#;^&2e!v3,A!v3t:!|KLG!v-1!#5+0Hf0!u$+!v1Cf!v15f!v19gQ2w!v1/CQ2D!v',5!#5#1B!tGCg!tG5g!tG9hQ2v!}l/!#?K+!tM,Q!}lz`O2S3I!}oY`!}o1v!wWIh!v65h!v69iQ2u!v6/!#B;+!v6,U!w]&GQ!y+$!sJ'!tSCi!tS5i!tS9lQ2t!y+/!#C7&2k!tS,]!wczm!#6QZm!#3D0j!v3Il!v35l!v39mQ2s!v3/>Q2@!v,,9!v,e<!v,-<!#6K&?!v,RQ!#AK'!sa$!v/-=!v%Cm!v%5m!v%9nQ2r!v%/:Q2;!v%,=!v%tI!uyZ!}d229!uyCn!uy5n!uy9oQ2q!}^/!#KA+!v#,Y!}^&EQ!#A1$o!zQIo!tS5o!tS-g011`!tU%O2O6!s$;Q1Uei263R15!v;$6i273R14!s3$7f1f0O2n21110!s#$12!s/&i281H!sK$8i293R1!vz%9!sX=!sS':3R12!s3$:!sSE;3R1!#IQ$;!sSE<3R1!s3%<!sSE=2R9!s2$=!sR'0!sR<>2R8!s2$>!sRE?2R7!s2$?!sRE@2R6!s2$@!sREA2R!wh%A!sREB2R!x/%B!sREC2R!x%%C!vRED2R!x$%D!sREE2R!x#%E!tR=i2F2a0!{M$Fi2G3_H!t,%Gi2H3MSP!s3$H!sf+0!t:;I3_H!t;%I!sSEJ3_H!s3%J!sSEK2_!{L%K!sR?2!sR$L3_H!wi%Li2M3_H!wJ%M!t4EN3_H!wK%N!sSC!v>%!sLH!v&FO2AV!s2$O!y?C!vO2!sL?K!sL?212Fo").
Qed.

Lemma valid_clear : sec_clear L a ms.
Proof.
  pose proof valid_hulls as H. unfold astartup_hulls in H.
  repeat lazymatch type of H with Forall _ (_ :: _) => apply Forall_cons_iff in H; destruct H as [? H] | _ => idtac end.
  cbn [fst snd] in *. unfold sec_clear. repeat split; lia.
Qed.

Lemma valid_chunks : Forall (fun ch => a + ms <= sec_mb ch \/ sec_mb ch + sec_ms ch <= a) (sec_chunks_of st).
Proof.
  destruct (sfresh_true_facts RESV st n a FR) as (_ & _ & _ & AV & _ & _ & _ & _).   (* [comment removed for export] *)
  apply Forall_forall. intros ch Hin. destruct ch as [c k|mb ms' k]; cbn [sec_mb sec_ms].
  - pose proof valid_geo as (_ & G & _). pose proof (ablk_lin _ _ G) as (_ & G0 & _). right. clear -G0. lia.   (* [comment removed for export] *)
  - pose proof (avoids_all_In _ _ _ _ AV (sec_chunk_in_ranges st mb ms' k Hin)) as D. cbn [fst snd] in D. exact D.
Qed.

Lemma valid_wf1 : sec_wf1 L (CSec a ms n).
Proof.
  pose proof valid_geo as (G1 & G2 & G3 & G4 & G5). pose proof (sec_facts n N PRIM) as (NB & _).
  cbn [sec_wf1]. split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G5|].
  split; [lia|]. split; [exact PRIM| exact valid_clear].
Qed.
End Valid.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma wview_some : forall m (x : word) b, m x = Some b -> wview bsegs m x = Some b.
Proof. intros m x b H. unfold wview. rewrite H. reflexivity. Qed.

Lemma ashz_azero : forall L cs m a ms,
  ashz L cs m ->
  a mod 8 = 0 -> ablk a (a + ms) -> a + ms <= ATOP -> 0 <= ms ->
  Forall (fun iv => a + ms <= fst iv \/ snd iv <= a) (astartup_hulls L) ->
  Forall (fun ch => a + ms <= sec_mb ch \/ sec_mb ch + sec_ms ch <= a) cs ->
  azero m (shad a) (ms / 8).
Proof.
  intros L cs m a ms SHZ A8 ALO AHI MS0 HH HC.
  assert (PT : forall i, 0 <= i < ms / 8 -> m (wa (shad a + i)) = Some (Z_to_bv 8 0)).
  { intros i Hi. replace (shad a + i) with (shad (a + 8 * i)) by (rewrite !shad_div; clear -A8; Z.div_mod_to_equations; lia).
    apply SHZ.
    - unfold ablk, KLS, K_HIGH_MEM in *. unfold AIMG_HI in *. clear -Hi ALO AHI A8. Z.div_mod_to_equations. lia.   (* [comment removed for export] *)
    - eapply Forall_impl; [| exact HH]. cbn beta. intros iv Hiv. clear -Hi Hiv A8. Z.div_mod_to_equations. lia.
    - eapply Forall_impl; [| exact HC]. cbn beta. intros ch Hch. clear -Hi Hch A8. Z.div_mod_to_equations. lia. }
  assert (SR : 0 <= shad a /\ shad a + ms / 8 <= 2^64).
  { pose proof (ablk_lin _ _ ALO) as (AL1 & AL2 & AL3 & AL4). rewrite shad_div. unfold ASHOFF in *. clear -AL2 AL4 AHI MS0. Z.div_mod_to_equations. lia. }   (* [comment removed for export] *)
  split; [exact PT|]. split; [lia|]. split; [lia|]. intros i Hi. rewrite (wview_some _ _ _ (PT i Hi)). discriminate.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma filter_is_sec_perm : forall (l l' : list achunk), Permutation l l' -> Permutation (List.filter is_sec l) (List.filter is_sec l').
Proof.
  intros l l' HP. induction HP; cbn; [constructor| | |].
  - destruct (is_sec x); [apply perm_skip|]; assumption.
  - destruct (is_sec x), (is_sec y); try apply perm_swap; try apply perm_skip; try apply Permutation_refl.
  - eapply Permutation_trans; eassumption.
Qed.

(* [comment removed for export] *)
Lemma sec_chunks_of_insert_sec : forall st st' p mb ms n,
  (a_live st) !! p = None ->
  a_live st' = <[p := CSec mb ms n]> (a_live st) -> a_qloc st' = a_qloc st -> a_qglob st' = a_qglob st ->
  Permutation (sec_chunks_of st') (CSec mb ms n :: sec_chunks_of st).
Proof.
  intros st st' p mb ms n NONE E1 E2 E3. unfold sec_chunks_of, achunks. rewrite E1, E2, E3, !filter_is_sec_app.
  change (CSec mb ms n :: List.filter is_sec (map snd (map_to_list (a_live st))) ++ List.filter is_sec (flat_map b_chunks (a_qloc st ++ a_qglob st)))
    with ((CSec mb ms n :: List.filter is_sec (map snd (map_to_list (a_live st)))) ++ List.filter is_sec (flat_map b_chunks (a_qloc st ++ a_qglob st))).
  apply Permutation_app_tail.
  pose proof (map_to_list_insert (a_live st) p (CSec mb ms n) NONE) as P.
  apply (Permutation_map snd) in P. cbn [map snd] in P.
  eapply Permutation_trans; [apply filter_is_sec_perm; exact P|]. cbn. apply Permutation_refl.
Qed.

Lemma awf_fresh_none : forall L st X, awf L st X -> (a_live st) !! (a_next st) = None.
Proof.
  intros L st X WF. destruct WF as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FRESH & _).
  destruct ((a_live st) !! (a_next st)) as [ch|] eqn:E; [| reflexivity]. exfalso. pose proof (FRESH _ _ E) as F. clear -F. lia.
Qed.

Lemma awf_sec : forall L st X nres' a ms n, awf L st X -> awf L (st_sec st nres' a ms n) X.
Proof.
  intros L st X nres' a ms n WF.
  pose proof (awf_fresh_none L st X WF) as NONE.
  pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ).
  pose proof (st_sec_fields st nres' a ms n) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12).
  unfold awf. rewrite E1, E2, E7, E8.
  split; [exact SBE|]. split; [exact PAE|]. split; [exact SAL|]. split; [exact SLO|]. split; [exact SHI|].
  split. { intros c Hc. rewrite get_cls_st_sec, max_count_st_sec. unfold ndist. rewrite get_cls_st_sec. exact (PERC c Hc). }
  split. { intros c Hc. rewrite get_cls_st_sec. exact (OUTC c Hc). }
  split. { intros b Hb. destruct (BUSY b Hb) as [CLB M]. split; [exact CLB|]. destruct (xb_st b) as [p| |]; try exact M.
           destruct M as (M1 & M2 & M3 & M4 & M5 & M6). repeat (split; [assumption|]).
           rewrite lookup_insert_ne; [exact M6|]. intros E. assert (X0 : a_live st !! p = None) by (rewrite <- E; exact NONE). rewrite X0 in M6. discriminate. }
  split. { intros p c k Hp. destruct (N.eq_dec p (a_next st)) as [->|NE].
           - rewrite lookup_insert_eq in Hp. discriminate.
           - rewrite lookup_insert_ne in Hp by (intros E; apply NE; symmetry; exact E). exact (LIVE p c k Hp). }
  split. { intros p ch Hp. destruct (N.eq_dec p (a_next st)) as [->|NE]; [lia|].
           rewrite lookup_insert_ne in Hp by (intros E; apply NE; symmetry; exact E). pose proof (FRESH p ch Hp). lia. }
  exact UNIQ.
Qed.

Lemma ablocks_sec : forall L st X LB nres' a ms n,
  awf L st X -> ablocks L st X LB -> sec_wf1 L (CSec a ms n) ->
  ablocks L (st_sec st nres' a ms n) X (HB (a_next st) (a + SEC_UOFF) n :: LB).
Proof.
  intros L st X LB nres' a ms n WF (BH & BF & NDI & NDL) W1.
  pose proof (awf_fresh_none L st X WF) as NONE.
  destruct WF as (_ & _ & _ & _ & _ & _ & _ & BUSY & _ & FRESH & _).
  pose proof (st_sec_fields st nres' a ms n) as (_ & _ & _ & _ & _ & _ & E7 & _).
  assert (OLD : forall p A n', In (HB p A n') LB -> (p < a_next st)%N).
  { intros p A n' Hin. destruct (BH p A n' Hin) as [(b & Hb & Sb & _)|(mb & ms' & Lp & _)].
    - destruct (BUSY b Hb) as [_ M]. rewrite Sb in M. destruct M as (_ & _ & _ & _ & _ & M5). exact (FRESH _ _ M5).
    - exact (FRESH _ _ Lp). }
  split; [| split; [| split]].
  - intros p A n' [E|Hin].
    + injection E as <- <- <-. right. exists a, ms. rewrite E7, lookup_insert_eq. split; [reflexivity|]. split; [reflexivity| exact W1].
    + destruct (BH p A n' Hin) as [(b & Hb & R)|(mb & ms' & Lp & R)].
      * left. exists b. split; [exact Hb| exact R].
      * right. exists mb, ms'. split; [| exact R]. rewrite E7, lookup_insert_ne; [exact Lp|].
        intros E. pose proof (OLD _ _ _ Hin) as F. rewrite E in F. clear -F. lia.
  - intros cls A n' [E|Hin]; [discriminate| exact (BF cls A n' Hin)].
  - cbn. constructor; [| exact NDI]. intros Hin. unfold hb_ids in Hin. apply in_flat_map in Hin. destruct Hin as (b & Hb & Hp).
    destruct b as [[p|cls] A n']; cbn in Hp; [| destruct Hp]. destruct Hp as [E|[]]. subst p. pose proof (OLD _ _ _ Hb) as F. clear -F. lia.
  - constructor; [| exact NDL]. intros Hin. pose proof (OLD _ _ _ Hin) as F. clear -F. lia.
Qed.

Lemma arng_sec : forall L RNG RNG' st X nres' a ms n,
  awf L st X -> arng L RNG st -> fp_le RNG RNG' ->
  rng RNG' a ms -> rng RNG' (shad a) (ms / 8) -> rng RNG' (al_ptr_array L) (8 * nres') ->
  arng L RNG' (st_sec st nres' a ms n).
Proof.
  intros L RNG RNG' st X nres' a ms n WF AR LE R1 R2 R3.
  pose proof (arng_mono L RNG RNG' st LE AR) as (A1 & A2 & A3 & A4 & A5 & A6 & A6a & A6b & A6c & A7 & A8 & A9 & A10).
  pose proof (st_sec_fields st nres' a ms n) as (_ & _ & E3 & _ & _ & _ & E7 & _ & E9 & _ & E11 & _).
  unfold arng. rewrite E3. repeat (split; [assumption|]). split; [| exact A10].
  eapply RSEC_perm; [apply Permutation_sym; eapply sec_chunks_of_insert_sec; [eapply awf_fresh_none; exact WF| exact E7| exact E9| exact E11]|].
  constructor; [| exact A9]. cbn [sec_mb sec_ms]. split; [exact R1| exact R2].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma ASECc_perm : forall cs cs' L st X m, Permutation cs cs' -> ASECc cs L st X m -> ASECc cs' L st X m.
Proof.
  intros cs cs' L st X m P (WFS & ARR & INST & PZ & SHZ).
  split; [| split; [| split; [exact INST| split; [exact PZ|]]]].
  - destruct WFS as (ALO & WP & WR & WL & WB & WF1 & WD). unfold asec_wf.
    split; [exact ALO|]. split; [exact WP|]. split; [exact WR|]. split; [rewrite <- (Permutation_length P); exact WL|]. split; [exact WB|].
    split; [| eapply sec_disjoint_perm; [exact P| exact WD]].
    rewrite Forall_forall in WF1 |- *. intros ch Hin. apply WF1. eapply Permutation_in; [apply Permutation_sym; exact P| exact Hin].
  - destruct ARR as (order & PO & U64 & JK & PER). exists order. split; [eapply Permutation_trans; [exact PO| exact P]|].
    split; [exact U64| split; [exact JK| exact PER]].
  - intros x Hx HF HC. apply (SHZ x Hx HF). rewrite Forall_forall in HC |- *. intros ch Hin. apply HC.
    eapply Permutation_in; [exact P| exact Hin].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma asec_chunk_frameW : forall L W m m' mb ms n idx lv,
  munch W m m' -> wmono bsegs m m' ->
  sec_wf1 L (CSec mb ms n) ->
  (forall A k, mb <= A -> A + k <= mb + ms -> 0 < k -> disjoint_from W A k) ->
  (forall A k, shad mb <= A -> A + k <= shad mb + ms / 8 -> 0 < k -> disjoint_from W A k) ->
  asec_chunk m (CSec mb ms n) idx lv -> asec_chunk m' (CSec mb ms n) idx lv.
Proof.
  intros L W m m' mb ms n idx lv MU WM WF1 DC DS CH.
  pose proof WF1 as WF0. cbn [sec_wf1] in WF0. destruct WF0 as (G1 & G2 & G3 & G4 & G5 & G6 & _).
  pose proof (sec_facts n ltac:(lia) G6) as (_ & _ & RSE & RSR & _ & NSE & _ & MSR & MSM & _). rewrite <- G4 in MSR, MSM.
  assert (GR : 0 <= granules n /\ shad (mb + SEC_UOFF) = shad mb + 768 /\ 768 + granules n <= ms / 8).
  { unfold granules, SEC_UOFF. rewrite !shad_div, shlen_div. clear -G1 G5 RSR NSE MSR MSM. Z.div_mod_to_equations. lia. }
  destruct GR as (GR1 & GR2 & GR3).
  cbn [asec_chunk] in CH |- *. destruct CH as (H1 & H2 & H3 & H4 & (b1 & ctx & H5 & B1 & B3 & CX) & H6 & S1 & S2 & S3).
  unfold SEC_UOFF in *.
  split; [eapply cells_frame; [exact H1| exact MU| exact WM| cbn; apply DC; clear -RSR NSE MSR G4 G5; lia]|].
  split; [eapply junk_frame; [exact H2| exact MU| exact WM| intros _; apply DC; clear -RSR NSE MSR G4 G5; lia]|].
  split; [eapply cells_frame; [exact H3| exact MU| exact WM| cbn; apply DC; clear -RSR NSE MSR G4 G5; lia]|].
  split; [eapply junk_frame; [exact H4| exact MU| exact WM| intros _; apply DC; clear -RSR NSE MSR G4 G5; lia]|].
  split. { exists b1, ctx. split; [| split; [exact B1| split; [exact B3| exact CX]]].
           eapply cells_frame; [exact H5| exact MU| exact WM| cbn; apply DC; clear -RSR NSE MSR G4 G5; lia]. }
  split; [eapply junk_frame; [exact H6| exact MU| exact WM| intros _; apply DC; clear -RSR NSE MSR G4 G5; lia]|].
  split; [eapply fill_frame; [exact S1| exact MU| exact WM| intros _; apply DS; clear -GR3 GR1; lia]|].
  assert (GRP : 0 < granules n) by (unfold granules; rewrite shlen_div; clear -G5; Z.div_mod_to_equations; lia).
  split; [eapply cells_frame; [exact S2| exact MU| exact WM| cbn; rewrite Nat.add_0_r, Z2Nat.id by exact GR1; rewrite GR2; apply DS; clear -GR3 GR1 GRP; lia]|].
  eapply fill_frame; [exact S3| exact MU| exact WM| intros POS; rewrite GR2; apply DS; clear -GR3 GR1 POS; lia].
Qed.

Lemma junk_zero_len : forall m A n, junk_at m A n -> n <= 0 -> forall m', junk_at m' A n.
Proof.
  intros m A n [bs H] Hn m'. exists bs.
  pose proof H as H0. destruct H0 as [[[L _] [B0 [B1 B]]] [W0 [W1 WR]]]. cbn in L, B1, W1.
  assert (bs = []) as -> by (destruct bs; [reflexivity| cbn in L; lia]).
  split; [split; [cbn; lia|]|]; unfold bytes_at, wr_at; cbn.
  - split; [lia|]. split; [lia|]. intros i Hi. lia.
  - split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.

Section Append.
Variables (L : alayout) (W : list (Z * Z)) (m m' : amem).
Hypothesis MU : munch W m m'.
Hypothesis WM : wmono bsegs m m'.
Variables (st : astate) (X : aconc) (nres' a n id : Z).
Let ms := sec_map_size n.
Let cs := sec_chunks_of st.
Let nsec := a_nsec st.
Let nres := a_nres st.
Let PA := al_ptr_array L.
Let UB := a + 6144.
Hypothesis WF : awf L st X.
Hypothesis SEC : ASECc cs L st X m.
Hypothesis N : 1 <= n <= AREQMAX.
Hypothesis PRIM : is_primary n = false.
Hypothesis W1 : sec_wf1 L (CSec a ms n).
Hypothesis DJ : Forall (fun ch => a + ms <= sec_mb ch \/ sec_mb ch + sec_ms ch <= a) cs.
Hypothesis NR' : (nsec <> nres /\ nres' = nres)
              \/ (nsec = nres /\ nres' = nres + 16384
                  /\ rw_cells bsegs m' (PA + 8 * nres + 8) [CB (Z.to_nat (131072 - 8)) (repeat (Z_to_bv 8 0) (Z.to_nat (131072 - 8)))]).
Hypothesis NRB : nres' <= 1048576.
(* [comment removed for export] *)
Hypothesis Wch : forall ch, In ch cs ->
     (forall A k, sec_mb ch <= A -> A + k <= sec_mb ch + sec_ms ch -> 0 < k -> disjoint_from W A k)
  /\ (forall A k, shad (sec_mb ch) <= A -> A + k <= shad (sec_mb ch) + sec_ms ch / 8 -> 0 < k -> disjoint_from W A k).
Hypothesis Wpa : 0 < nsec -> disjoint_from W PA (8 * nsec).
Hypothesis Wpj : nsec + 1 < nres -> disjoint_from W (PA + 8 * nsec + 8) (8 * (nres - nsec - 1)).
Hypothesis Wbase : disjoint_from W (AINSTANCE + 80) 8.
Hypothesis Wp0 : disjoint_from W (shad (al_space_beg L)) (shlen K_REGION).
Hypothesis Wshz : forall x, (AIMG_HI <= x < KLS \/ K_HIGH_MEM <= x < ATOP) -> (x < a \/ a + ms <= x) -> disjoint_from W (shad x) 1.   (* [comment removed for export] *)
(* [comment removed for export] *)
Hypothesis C_srt : rw_cells bsegs m' (AINSTANCE + 128) [C1 (Z_to_bv 8 0)].
Hypothesis C_jst : junk_at m' (AINSTANCE + 136) 32.
Hypothesis C_jbs : junk_at m' (AINSTANCE + 168) 512.
Hypothesis C_mtx : rw_cells bsegs m' (AINSTANCE + 680) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)].
Hypothesis C_jgl : junk_at m' (AINSTANCE + 704) 16.
Hypothesis C_slot : rw_cells bsegs m' (PA + 8 * nsec) [C8 (Z_to_bv 64 a)].
Hypothesis C_hdr : rw_cells bsegs m' a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 (needed_size n)); C8 (Z_to_bv 64 nsec)].
Hypothesis C_pgj : junk_at m' (a + 32) (4096 - 32).
Hypothesis C_mag : rw_cells bsegs m' (a + 4096) [C8 (Z_to_bv 64 0xCC6E96B9CC6E96B9); C8 (Z_to_bv 64 (UB + -16))].
Hypothesis C_lcj : junk_at m' (a + 4096 + 16) (2048 - 32).
Hypothesis C_ahd : rw_cells bsegs m' (UB + -16) [C1 (Z_to_bv 8 2); C1 (Z_to_bv 8 17); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 id)].
Hypothesis IDR : 0 < id < 2^31.
Hypothesis C_usr : junk_at m' UB (ms - 6144).
Hypothesis C_shf : fill_at m' (shad a) 768 0xfa.
Hypothesis C_shu : rw_cells bsegs m' (shad UB) [CB (Z.to_nat (granules n)) (block_shadow_bytes n)].
Hypothesis C_sht : fill_at m' (shad UB + granules n) (ms / 8 - 768 - granules n) 0xfa.

Lemma asec_chunk_new : asec_chunk m' (CSec a ms n) nsec true.
Proof.
  cbn [asec_chunk]. unfold SEC_UOFF, SEC_MAGIC. fold UB.
  replace (UB - 16) with (UB + -16) by (subst UB; lia).
  split; [exact C_hdr|]. split; [exact C_pgj|]. split; [exact C_mag|]. split; [exact C_lcj|].
  split. { exists 17, id. split; [exact C_ahd|]. split; [lia|]. split; [reflexivity| lia]. }
  split; [unfold SEC_UOFF; exact C_usr|]. split; [exact C_shf|]. split; [| exact C_sht].
  unfold sec_user_shadow. exact C_shu.
Qed.

Theorem asec_append : ASEC_of L (st_sec st nres' a ms n) X m'.
Proof.
  pose proof (awf_fresh_none L st X WF) as NONE.
  pose proof (st_sec_fields st nres' a ms n) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12).
  destruct SEC as (WFS & ARR & INST & PZ & SHZ).
  pose proof WFS as (ALO & WP & WR & WL & WB & WF1 & WD).
  pose proof W1 as W0. cbn [sec_wf1] in W0. destruct W0 as (G1 & G2 & G3 & G4 & G5 & G6 & GC).
  pose proof (sec_facts n N PRIM) as (NB & _ & RSE & RSR & _ & NSE & _ & MSR & MSM & MSB). fold ms in MSR, MSM, MSB.
  pose proof (ao_ptr L ALO) as OP. unfold aobj in OP. fold PA in OP.
  assert (NEWNOT : ~ In (CSec a ms n) cs).
  { intros Hin. pose proof (proj1 (Forall_forall _ _) DJ _ Hin) as D. cbn [sec_mb sec_ms] in D. clear -D MSB. lia. }
  assert (NSR : 0 <= nsec /\ nsec + 1 <= nres' /\ (nres' = nres \/ nres' = nres + 16384)).
  { subst nsec nres. destruct NR' as [(A1 & A2)|(A1 & A2 & _)]; clear -A1 A2 WB; lia. }
  destruct NSR as (NS0 & NS1 & NS2).
  unfold ASEC_of. eapply ASECc_perm; [apply Permutation_sym; eapply sec_chunks_of_insert_sec; [exact NONE| exact E7| exact E9| exact E11]|].
  fold cs. split; [| split; [| split; [| split]]].
  - (* [comment removed for export] *)
    unfold asec_wf. rewrite E2, E3, E4. split; [exact ALO|]. split; [exact WP|].
    split. { split; [| clear -NRB NS0 NS1; lia]. destruct WR as [WRM _]. destruct NS2 as [-> | ->]; [exact WRM|].
             subst nres. clear -WRM. Z.div_mod_to_equations. lia. }
    split; [cbn [length]; subst nsec; clear -WL; lia|]. split; [clear -NS0 NS1; subst nsec; lia|].
    split; [constructor; [exact W1| exact WF1]|].
    destruct WD as [ND PW]. split; [constructor; [exact NEWNOT| exact ND]|].
    intros ci cj [<-|Hi] [<-|Hj] NE; [exfalso; exact (NE eq_refl)| | |].
    + pose proof (proj1 (Forall_forall _ _) DJ _ Hj) as D. cbn [sec_mb sec_ms] in D |- *. clear -D. lia.
    + pose proof (proj1 (Forall_forall _ _) DJ _ Hi) as D. cbn [sec_mb sec_ms] in D |- *. clear -D. lia.
    + exact (PW ci cj Hi Hj NE).
  - (* [comment removed for export] *)
    destruct ARR as (order & PO & U64 & JK & PER). unfold asec_arr. rewrite E3, E4. fold PA. fold nsec.
    assert (LEN : Z.of_nat (length order) = nsec) by (rewrite (Permutation_length PO); exact WL).
    exists (order ++ [CSec a ms n]).
    split. { eapply Permutation_trans; [apply Permutation_app_comm|]. cbn [app]. apply perm_skip. exact PO. }
    split; [| split].
    + rewrite map_app. cbn [map sec_mb]. apply u64arr_snoc.
      * destruct order as [|o0 order'].
        { destruct U64 as [[B0 [B1 _]] _]. apply u64arr_nil; [clear -OP; lia| clear -OP; atop_facts; lia]. }
        eapply u64arr_frame; [exact U64| exact MU| exact WM|]. rewrite length_map. cbn [length] in LEN |- *.
        replace (8 * Z.of_nat (S (length order'))) with (8 * nsec) by (clear -LEN; lia). apply Wpa. clear -LEN; lia.
      * rewrite length_map. replace (PA + 8 * Z.of_nat (length order)) with (PA + 8 * nsec) by (clear -LEN; lia). exact C_slot.
    + destruct NR' as [(A1 & A2)|(A1 & A2 & ZC)].
      * rewrite A2. destruct (junk_split m (PA + 8 * nsec) 8 (8 * (nres - nsec - 1))
                      ltac:(replace (8 + 8 * (nres - nsec - 1)) with (8 * (nres - nsec)) by (clear; lia); exact JK) ltac:(clear; lia) ltac:(clear -A1 WB; subst nsec nres; lia))
          as [_ JR].
        replace (PA + 8 * (nsec + 1)) with (PA + 8 * nsec + 8) by (clear; lia).
        replace (8 * (nres - (nsec + 1))) with (8 * (nres - nsec - 1)) by (clear; lia).
        destruct (Z_lt_le_dec (nsec + 1) nres) as [LT|GE].
        { eapply junk_frame; [exact JR| exact MU| exact WM| intros _; apply Wpj; exact LT]. }
        eapply junk_zero_len; [exact JR| clear -GE; lia].
      * rewrite A2, A1. subst nres. replace (PA + 8 * (a_nres st + 1)) with (PA + 8 * a_nres st + 8) by (clear; lia).
        replace (8 * (a_nres st + 16384 - (a_nres st + 1))) with (131072 - 8) by (clear; lia). eexists. exact ZC.
    + intros i ch Hi.
      destruct (Nat.lt_ge_cases i (length order)) as [LT|GE].
      * rewrite nth_error_app1 in Hi by exact LT. destruct (PER i ch Hi) as (lv & LV & CH).
        assert (Hin : In ch cs) by (eapply Permutation_in; [exact PO| eapply nth_error_In; exact Hi]).
        destruct (asec_wf_all L st cs ch WFS Hin) as (mb & ms' & n' & -> & WF1c).
        exists lv. split.
        { rewrite LV. unfold sec_live. rewrite E7. split; intros [p Hp].
          - exists p. rewrite lookup_insert_ne; [exact Hp|]. intros E. subst p. rewrite NONE in Hp. discriminate.
          - destruct (N.eq_dec p (a_next st)) as [->|NE].
            + rewrite lookup_insert_eq in Hp. injection Hp as Ea Em En. exfalso. apply NEWNOT. rewrite <- Ea, <- Em, <- En in Hin. exact Hin.
            + exists p. rewrite lookup_insert_ne in Hp by (intros E; apply NE; symmetry; exact E). exact Hp. }
        destruct (Wch _ Hin) as [DC DS]. cbn [sec_mb sec_ms] in DC, DS.
        eapply asec_chunk_frameW; [exact MU| exact WM| exact WF1c| exact DC| exact DS| exact CH].
      * rewrite nth_error_app2 in Hi by exact GE.
        assert (EI : i = length order) by (destruct (i - length order)%nat as [|k] eqn:EK; [clear -GE EK; lia| cbn in Hi; destruct k; discriminate]).
        subst i. rewrite Nat.sub_diag in Hi. cbn in Hi. injection Hi as <-.
        exists true. split.
        { split; [intros _| reflexivity]. exists (a_next st). rewrite E7, lookup_insert_eq. reflexivity. }
        rewrite LEN. exact asec_chunk_new.
  - (* [comment removed for export] *)
    destruct INST as (I1 & _ & _ & _ & _ & _). unfold asec_inst. unfold AINSTANCE in *.
    split; [eapply cells_frame; [exact I1| exact MU| exact WM| cbn; exact Wbase]|].
    split; [exists (Z_to_bv 8 0); exact C_srt|]. split; [exact C_jst|]. split; [exact C_jbs|]. split; [| exact C_jgl].
    pose proof C_mtx as M4. rw_split M4 1%nat M0 M3. exact M3.
  - (* [comment removed for export] *)
    unfold aprim0 in *. eapply azero_frame; [exact PZ| exact MU| exact WM| intros _; exact Wp0].
  - (* [comment removed for export] *)
    intros x Hx HF HC. apply Forall_cons_iff in HC. destruct HC as [HCn HC]. cbn [sec_mb sec_ms] in HCn.
    assert (SX : 0 <= shad x < 2^64) by (rewrite shad_div; unfold ASHOFF, K_HIGH_MEM in *; unfold AIMG_HI, KLS in Hx; clear -Hx; Z.div_mod_to_equations; lia).   (* [comment removed for export] *)
    rewrite <- (SHZ x Hx HF HC). apply MU. rewrite wa_unsigned by exact SX.
    eapply (disjoint_outside W (shad x) 1); [| clear; lia]. apply Wshz; [exact Hx| clear -HCn Hx; lia].
Qed.
End Append.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition WT (L : alayout) (sp a ms nsec nres nres' : Z) : list (Z * Z) :=
  [(sp - 4096, sp); (al_t L + 2800, al_t L + 3169); (AINSTANCE + 112, AINSTANCE + 720);
   (al_ptr_array L + 8 * nsec, al_ptr_array L + 8 * nsec + 8); (al_ptr_array L + 8 * nres, al_ptr_array L + 8 * nres');
   (a, a + ms); (shad a, shad a + ms / 8);
   (0x1aba48, 0x5fba90); (al_nodes L, al_nodes L + 1048576); (al_store L, al_store L + 8388608)]%Z.

(* [comment removed for export] *)
Definition wt_facts (L : alayout) (sp lo a ms nsec nres nres' : Z) : Prop :=
     alayout_ok L /\ ATOP <= lo /\ lo <= sp - 4096
  /\ ablk a (a + ms) /\ a + ms <= ATOP /\ a mod 4096 = 0 /\ ms mod 4096 = 0 /\ 0 < ms /\ sec_clear L a ms
  /\ 0 <= nsec /\ nsec + 1 <= nres' /\ 8 * nres' <= 8388608 /\ 0 <= nres <= nres'.

(* [comment removed for export] *)
Local Lemma ablk_int : forall lo hi, ablk lo hi ->      (* [comment removed for export] *)
  exists k, 0 <= k <= 1 /\ 6811648 <= lo /\ 17594333495296 * k <= lo /\ hi <= 2147446784 + k * 18446744073709551616 /\ hi <= ATOP.
Proof. intros lo hi H. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; lia. Qed.
Local Lemma aobj_int : forall a n, aobj a n -> 0x10000 <= n ->
  6811648 <= a /\ a + n <= ATOP /\ exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof.
  intros a n H Hn. unfold aobj, sclr, iclr, KLS, AIMG_LO, AIMG_HI in H. pose proof atop_range. destruct H as (H1 & H2 & H3 & H4 & H5).
  split; [lia|]. split; [lia|]. destruct H4; [exists 0 | exists 1]; lia.
Qed.
Local Lemma aobj4_int : forall a, aobj a 4096 ->
  4096 <= a /\ a + 4096 <= ATOP
  /\ (exists k, 0 <= k <= 1 /\ a + 4096 <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a)
  /\ (exists j, 0 <= j <= 1 /\ a + 4096 <= 65536 + j * 18446744073709551616 /\ 6811648 * j <= a).
Proof.
  intros a H. unfold aobj, sclr, iclr, KLS, AIMG_LO, AIMG_HI in H. pose proof atop_range. destruct H as (H1 & H2 & H3 & H4 & H5).
  split; [lia|]. split; [lia|]. split; [destruct H4; [exists 0 | exists 1]; lia | destruct H5 as [_ [H5|H5]]; [exists 0 | exists 1]; lia].
Qed.

Section KW.
Variables (L : alayout) (sp lo a ms nsec nres nres' : Z).
Hypothesis WTF : wt_facts L sp lo a ms nsec nres nres'.
Let W' := List.filter nonempty (WT L sp a ms nsec nres nres').

Local Ltac inWT Hiv := unfold WT in Hiv; cbn [In] in Hiv;
  destruct Hiv as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]; cbn [fst snd] in *.
Local Ltac facts :=
  lazymatch goal with |- _ =>
  pose proof WTF as (ALO & CEIL & LO & AHI0 & ACE & AAL & MSM & MSP & (C_t & C_c & C_r & C_p & C_n & C_s & C_f & C_d) & NS0 & NS1 & NS8 & NS9);
  pose proof (ao_t L ALO) as OT; pose proof (ao_ctx L ALO) as OC; pose proof (ao_res L ALO) as ORS; pose proof (ao_nodes L ALO) as ON;
  pose proof (ao_store L ALO) as OS; pose proof (ao_ptr L ALO) as OP; unfold aobj in OT, OC, ORS, ON, OS, OP;
  pose proof (aobj4_int _ (ao_t L ALO)) as (_ & _ & [kT OTs] & [jT OTi]); pose proof (aobj_int _ _ (ao_ctx L ALO) ltac:(clear; lia)) as (OCi & _ & [kC OCs]);   (* [comment removed for export] *)
  pose proof (aobj_int _ _ (ao_nodes L ALO) ltac:(clear; lia)) as (ONi & _ & [kN ONs]); pose proof (aobj_int _ _ (ao_store L ALO) ltac:(clear; lia)) as (OSi & _ & [kS OSs]);
  pose proof (aobj_int _ _ (ao_ptr L ALO) ltac:(clear; lia)) as (OPi & _ & [kP OPs]); pose proof (ao_res_hi L ALO) as RHI;
  destruct (ablk_int _ _ AHI0) as [kA ABND]; pose proof (ablk_lin _ _ AHI0) as (AL1 & AL2 & _ & _); unfold AIMG_HI in AL1;   (* [comment removed for export] *)
  pose proof (ad_t_res L ALO) as D_t_res; pose proof (ad_nodes_res L ALO) as D_n_res; pose proof (ad_store_res L ALO) as D_s_res;
  pose proof (ad_ptr_res L ALO) as D_p_res; pose proof (ad_t_ctx L ALO) as D_t_c; pose proof (ad_t_nodes L ALO) as D_t_n;
  pose proof (ad_t_store L ALO) as D_t_s; pose proof (ad_t_ptr L ALO) as D_t_p; pose proof (ad_ctx_nodes L ALO) as D_c_n;
  pose proof (ad_ctx_store L ALO) as D_c_s; pose proof (ad_ctx_ptr L ALO) as D_c_p;
  unfold adisj in D_t_res, D_n_res, D_s_res, D_p_res, D_t_c, D_t_n, D_t_s, D_t_p, D_c_n, D_c_s, D_c_p
  end.

Lemma WT_shad : 0x800c7e00 <= shad a /\ shad a + ms / 8 = shad (a + ms) /\ shad (a + ms) <= 0x10007fef8000      (* [comment removed for export] *)
                /\ (forall x, x < a -> shad x + 1 <= shad a) /\ (forall x, a + ms <= x -> shad (a + ms) <= shad x).
Proof.
  facts. rewrite !shad_div. unfold ASHOFF in *. split; [clear -AL1; Z.div_mod_to_equations; lia|].
  split; [clear -AAL MSM; Z.div_mod_to_equations; lia|]. split; [clear -ACE; Z.div_mod_to_equations; lia|].
  split; intros x Hx; rewrite shad_div; unfold ASHOFF; [clear -Hx AAL| clear -Hx]; Z.div_mod_to_equations; lia.
Qed.

Lemma KT_X : forall A k, 0 <= k ->
  (forall iv, In iv (WT L sp a ms nsec nres nres') -> fst iv < snd iv -> A + k <= fst iv \/ snd iv <= A) ->
  disjoint_from W' A k.
Proof.
  intros A k Hk H. subst W'. apply disjoint_from_Forall. apply Forall_forall. intros iv Hiv.
  apply List.filter_In in Hiv. destruct Hiv as [Hiv NEV]. unfold nonempty in NEV. apply Z.ltb_lt in NEV. exact (H iv Hiv NEV).
Qed.

Lemma KT_img : forall A k, 65536 <= A -> 0 <= k -> A + k <= AIMG_HI ->      (* [comment removed for export] *)
  (A + k <= AINSTANCE + 112 \/ AINSTANCE + 720 <= A) -> (A + k <= 0x1aba48 \/ 0x5fba90 <= A) -> disjoint_from W' A k.
Proof.
  facts. pose proof WT_shad as (SA1 & SA2 & SA3 & _).
  intros A k H1 H2 H3 H4 H5. apply KT_X; [exact H2|]. intros iv Hiv NEV. inWT Hiv; unfold AIMG_HI, AINSTANCE in *;
    clear -H1 H2 H3 H4 H5 NEV CEIL LO OT OP AL1 SA1 ON OS NS0 NS9 OTs OTi ONs ONi OSs OSi OPs OPi; lia.
Qed.

Lemma KT_obj : forall A k, (A + k <= 65536 \/ 6811648 <= A) -> (A + k <= 2147446784 \/ 17594333495296 <= A) -> 0 <= k -> A + k <= ATOP ->      (* [comment removed for export] *)
  (A + k <= al_t L + 2800 \/ al_t L + 3169 <= A) -> (A + k <= al_ptr_array L \/ al_ptr_array L + 8388608 <= A) ->
  (A + k <= a \/ a + ms <= A) -> (A + k <= al_nodes L \/ al_nodes L + 1048576 <= A) -> (A + k <= al_store L \/ al_store L + 8388608 <= A) ->
  disjoint_from W' A k.
Proof.
  ltac2:(KReplay.run1z (kr_t_ASecStore ()) [] "#&&Zp%1p%2p%3p%4p%5p'2p'3p,3WTFg012Ap,1Lp,2spp,2lop,1ap,2msp,4nsecp,4nresp,5nres'O8g001nS10g014>p,2rcp,1LO2S11Q10g00B?S12g0057S13!sG$O1!t%$O2S14Q10Q12!s6$g0165S15!tK$g00@WS16g00A5S17Q!s%Cg00AZS18O1O1S19O1S1:O1!s$1S1;O1S1<O1S1=O2S1>O2S1?!tv%K2!u4'ag00B[S1@!us+O2S1AO3S1B!t~%Q1AQ!uC+O2S1C!sj%2IS1Dg00?YS1Eg00@7S1Fp,1aQ1=O2g00?;S1GO3S1H!so$DQ1EQ1F!t2$!sI$Q!sD%I!su%>_S1JQ1G!tR+K!s>$16R!wk%!tl'3S1L!tg'G!wo&O2S1M!s;'@!s;&Q16Q!vA$2!x/+2S1N!sM%g00PiS1O!sK$:O1S1P!sL/Q!s>$!wOD!v{$R!w6'S!wA,T!s/'UO1S1VO2S1W!u'0resO2!x{$!yy12S1XO2S1YO2S1ZO2S1[O2S1\O2S1]O2S1^O2S1_O2S1`O2S1aO2S1bO2S1!u{$d!w&$Eg00EdS1e!v-%f1f0O2!uH$SO1S1f!tH$!uXI7g00PDS1gQ!s%6!sI%gQ!zG'hO1S1i!zG3!s$;S1jf1O2O2S1kQ!tz+2f1O!tjK!tY1g!s%L!t}&lO1S1m!tk;n!s1,o!sJ9!sC%p!vlO!u17!s%JR!tM9q!s=7!s$;S1rf2!w9%s!zJ%f!s3$t!wC&4f3O2!~K1u!wa,5f4O2Q1@g00UfS1vp,1LO1!up4!u'/7!s+'!w9&w!td9xO2S1y!vg&@Q!t%0g!t+77Q!y~7S1zO2S1{f5!uZ%|!u2,6f5O2g00T1S1}!t+%!t=,!s7&Q!}_%~f6!se$20!se,7f6O2p,1a!s[&Af7!sJ%1!sJ,8f7!t1$YBS22!t12!s7'!uH$TO1S23O2S24f8!sm%5!sm,9f8!sm$[3S26!sm36!tx/27f9!se%8g018Ep,2W'f:f9O3pB1000!s+Si201kpB1120i211A!s1$1S29f0Q11Q1dQ10Q14Q1cQ!s:%!s1$10Q1?Q1b!s:&!s1$10Q1BQ1a!s:&!s1$10Q1CQ1`!s:&!s1$10Q1HQ1_!s:&!s1$10Q1IQ1^!s:&!s1$10Q1KQ1]!s:&!s1$10Q1LQ1\!s:&!#8c$!vd%A!yY+!yj6=O2S2:!x;%O2S2;!s_/g00WSS2<!w?3!s7&Q1fO2S2=!sd,>!sd2agS2?!sd3?!|9:!s%;g!s21T!{Q5!s$5S2@!za'O2S2A!v,1!{Z1~!sN,B!sN0!zw124!sN,C!sN1!zX027!sN,D!v-2\dS2E!v-3E!v-[!~k5wO1S2FO1S2G!vBE!s$&!vE-H!tz/`5S2I!tz3I!yN-!s^,JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2P!zU%!|d%S2Qf0Q2;Q2PQ10Q2>Q2OQ!s:%!s1$10Q2AQ2N!s:&!s1$10Q2BQ2M!s:&!s1$10Q2CQ2L!s:&!s1$10Q2DQ2K!s:&!s1$10Q2HQ2J!s:&!s1$1\!w]$MQ1[!|=&!s1$10Q1NQ1Z!s:&!s1$10Q1WQ1Y!s:&WQ1Yg01:4S2R!#Fp'fyO3g01;cS2S!s;$!|m03g01=RS2T!sV,zO3Q!sQ'!|Z/3g01?C!sN,{!sN/!|D'2@!sN$A4S2U!sQ,|!sQ/!#6]&23!sQ$BgS2V!sQ,}!sQ/!#6A,3g01DZS2W!sQ,~!sQ-!#8f-3g01FK!u],!v'-p+01@O3O2!vY$2Q1=!#4+,S2X!s=&2:!#<G/2Y!#F]$HIS2Z!#C<$!sO$!#DR%!#C8$2f0!#FD+O2S2[!ss-@Q1pQ1O!sI&7!s%~!s%BU!}%F!s$U2S2\O2S2]!}A&OQ1rf0O2S2^!v~-!v5%_pB0120S2`O2S2aQ!vp/!vR3fQ2\O2!s{,j!w1%!sx2bi221j!s}$2S2cO2S2dO2S2eO2S2f!xZ%2XQ2f!|5%!s1%10Q2YQ2e!s:&!s1$10Q2aQ2d!s:&!tj'2`!s:%!#3%$f0!s:$_!s:$!sF%!#<Q&EQ2bg01HcS2g!|I/Q!|m-p+01UO3g00cXS2hg00f3S2iO1g00f_S2jQ!s3%1J`S2kQ1E!s@$g]S2l!s3'h;S2mg00h_S2n!s;'iJS2og00iiS2pQ2pg00jIS2qg00jiS2r!#K0$l7S2s!w3$fO2S2tg01K>S2uQ2tO4g00nGS2vO7g00ngQ!t'&Q2qO2S2wg00oIf0f2g010;g002cS2xg008RS2yO2Q1DQ2xg010Uf0f2O2Q2yO3dg011A!tA$Gf1O3O4S2zi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5!xm$f!u&$f0i267__arith!sD$6O!#TZ%Q1j!w;+O2S2{!yb'=!~'1|!z1:=Q!z~'2^!so-!yz%}!zt'~O2S30O2S31!yp&{Q31!yH&!s1$10Q2|Q30!s:&!s1%!y?%~!y?,}Q2g!#5b-Q!#6-,p+01bO3Q2h!x{$Q!y'&Q!x~&Q!xy&Q2m!wj,oQ!xe$Q2qQ!x[$Q2tQ2uQ!x\%23O2S32O4Q2vO7Q2wQ2z!wB%!w6%!w,023O2f0!vz6!#?V'S33!vS'4!vz034!vz:4!vz02!vz035!vz&36O2S37O2S38!vz%33Q38!vR%!s1%10Q34Q37!s:&!s1%!t@$36!vz+35!vz$!#93+Q!#9W,p+01o!vzo1VO2S39!vzI1V!vz,S3:!v}0!#C,'S3;!vV'7!v}1<!v}:7!v}06!v}1=!v}'>O2S3?O2S3@!v}&;Q3@!vi&!s1$10Q3<Q3?!s:&!s1%!v}%>!v},=Q2g!#<_-Q!#=',p+02<O3Q!uR1!#FQ+S3A!s='~!uR1B!uR91~!uR/!so,!uR%C!uR'DO2S3EO2S3F!uR&AQ3F!u>&!s1$10Q3BQ3E!s:&!s1%!uR%D!uR,Cg01Ke!uE0IO3!tW$r!#@t'O2g01MY!#^~$Ap+02>O3!u5:j!#Q@&!wp%^!s501A!uS&C!uG%O2S3G!uI'HO2!to'H!to,Gg01O!{5+!tN'C!w4'g00NT!t2%S3I!t5'G!s8'J!s8$C!s;$@Q1AQ1P!uC$QG!#@#&8O1!#T{+gQ2FO1O1S3K!w:%S3LO2S3MO2S3N!w/&IQ3N!vs&!s1$10Q3JQ3M!s:&!s1$!tD%3L!u>&CQ3Lg01Qd!w/0\O3g01SWS3O!#Ez-!#E3/4g01UG!s]0]O3Q3O!#6J0!sX2W>!sX0^!sX&!#3$-!sX2Y5!sX0_!sX%!{[0!sX2Zj!sX0`!sX&!u>/!#Gs,4g01\]!sX0a!sX6!#GR,4g01^!#FH/2b!sX6!#GY,4g01`!vJ1c!sX5!#G`-4g01b:!sX0d!vJ&!#@\-!td2d1!sX0e!sX6!td2eh!sX0f!sX5!td3g]!{2'!#Gf@!#_r4!sA2;O1!s$KS3Pg01i\S3Q!|N$1O2S3R!tV$!#j>$@Q!s@'g01k!#j+$!|`$S3SO2S3TQ3QQ1AO1S3UO3S3V!u:&3U!#bac7Q!#b+Q3WO2S3!#LO$EQ1Jf0p!#^a+@Q3Qf!~V'8O1O2!uP+O2!#\^&71xpB1127!sg$2Q1A!#Lg%Q3U!sf&!sS'!sN%O2S3YO2S3ZO2S3[!#35%RQ3!#R6%!s1%10Q3VQ3!#R6%!s1%10Q3XQ3!#R6%!s1%!#6Z%kQ1sQ1tQ1uQ1|Q20Q21Q25Q28g01kdf:f9f6g00E!wh%EO2S3\g01m`Q3\f0g01n7!z5$!#sO$!#sJ@7O3Q1Jg00F>S3]!sw%f1O3S3^g00F[S3_!s;/`O2Q1eQ1DQ3\g00_5S3a!u,'>!t?$O4S3bf2O3!sN+Q!sI,yQ1{O4S3c!sG;@g01onS3d!yT4l!xW/eO2S3f!xC$!sP5gQ!#Yr0S3gO2S3hO4S3i!tG<!}E-OQ1P!#r$'O2S3j!t8$j!{^&kO4S3l!soOres!so%m!sF1QO2S3nO4S3o!su9!#;E%O4S3p!t?:!{''Q3TO4S3q!tf;6!|w1!s/8!#jF4gQ1h!vd'rO1!s$AS3s!#kD6!t02!t65gQ3K!t&CO!t-$tO4S3u!uY:!#7Z+4O4S3v!sM;!#7O&27O4S3wf2O3g021`S3x!#@1&!s$,!#_v&@f>f=O2Q!|2+3!#YY$2Q!|/+3O3f>O2O2f1!tB'bf3!t'$2=S3y!s8%Q3\Q1J!sn,0O3!si,0O3O2S3z!tD,Af@O2Q3^!t:&`fAO2O2i283NEVpB1128i292ivpB0129!t%/Q3bO3S3{!t,+!s7&|O2g022YS3}!#Er%!#9nH!s%M!#7o1o!xIE!s$;!#Gf-!tq$!s5'!t{|!s%/n!toE!s$D!~V$~p-0!}?'!s%&g00_US40Q2ig024JS41g0256S42!sD$25_S43!sO%S3S44Q!s%$g00SRS45O1O1S46O1S47O2S48Q!s^$Q!sY$Q46O2S49!s:14Q!s]$2S4:!s9'5O2S4;O3O!ze%6HS4<O2!#PG&O3!#PI&g0274S4=!s[$=!tc%g?S4>Q1Ef4O2S4?f2!#Pn&O4S4@f1!sO%Q!sJ%!t7$Af3!sJ,O4S4B!#QA&g027RS4C!#QF8!#Q]=g00mdS4D!#[A%ZS4!v}%8O2S4FQ!s4&!#Ij%2S4GO3S4HQ2u!sA'9O2S4I!#R8%g0286S4JQ2pO1Q!t]V!s|'wO2S4KQ2ug028X!s?-g!tX+L!#Sb&=O2O3S4M!#Sd&!tM`I!uQ$K!sr2g029;S4N!swV!vJ%M!v?,9_S4O!sX7f7O6S4PO7O8O8O8!#U|:i2:4__x1pB012:i2;4__x2!s4$;i2<4__x3!s4$<i2=4__x4!s4$=i2>4__x!#Y?$>i2?4__p!sl%?!|l5!#6<%0f!w2$Q!$#-$2f5Q15f3!w:%!s7%f6!#82-3!{3%RQ15f5!sM&f8!#Cy,!s+/12:!s+$;!s+$<!s+$=!s+$>!s+$?f0!$5u$spfBO!$5~$Q!$6E-spfAfBf=p+03?p+03CO9!#Y-$i2@1H!s1$@!tk,@f?O2S4SQ1>!u3$!sh%@O2O2e!sL&4SQ3{!#8y%|!sA&!vA$8f4f0f2O7!s4$@f0O1!#;a,cf3!#;q/i!s62l!s62o!s62p!s62q!s62u!s62v!s62w!s6$!#<m;!ts'4!ts2!s61l!s62o!s62p!s62q!s62u!s62v!s62w!s6$!ts5!sI$!wA%!#=j&5!#>Z35O3!wU%f0!uF,5O3Q!#>U%c!s+$!#>6,CfB!#>60CO2!zF$128!#>%6cO3S4T!#>%,!s7$UO2Q!#=|+3~g02:C!#O&,4VQ!#Y2%2m!$7g$Q1G!sA$!s1&3S!{c1S4Wg02;4!sj/Xg02;UQ!#P?%P!$;M$4YO1!s9%!sQ&@!#G5$!sx$!$;}+!sg$ZO2!$+Q&S4[g02;n!sE/\Q1J!te'S4!#S''GQ4ZO2Q1JQ4Z!sB&^!t{'S4_g02<U!sm/`!sm$!tm$!#]2$!s4$!sj%2!sj$G!w%&!sg$ag02=<!sg/bQ4Y!u\&3S!u\$!sR'cg02=b!sR/d!sR,4Z!$>#%!sT'eg02>Hg02>d!sY/feS4gQ4f!#4r+!#f>2!#<?-2O2S4hf1!s5&3O2S4iO4S4j!#f]'!#979!#8U]!uF%!#:X'xO2O3!#g;'!sf@!s`2zO2O3!sy$F!sf&O7S4k!#;B+k!#97<!#9/$!#9#$!#8w$!vP,!}A&QQ1@f2!to%!#UT%f2!tD$f0O!#IK/1!vg%lQ1@f3!sW13!sW%1!y',!#8B4f0!#\V'fJfKfEO!ts%6!t0,JfIO2S4mQ!$8_'{fJO2O2ei2A3H1!sW%Ai2B3H1!u_%Bi2C3H12!s3$Ci2D3H11!s3$Di2E3H1!#j|$Ei2F2H!#9$$Fi2G7__sat!sC&G!#942BfAO2S4n!tV/BO!#92-nQ4T!{s&U!sA&!#92%6f0f4!#929if5!#7,1!s61o!s62p!s62q!s62u!s62v!s62w!#65$!#7,8!ta'6!ta2!s61o!s62p!s62q!s62u!s62v!s62w!s6$!ta3!sG$!vu$!#8f'7!#8f37O3!w1%!#8f+if7!#8f+i!s+$!#8f,EfD!#8f0EO!#8f?iO3S4o!#8f,!s7$p!#8f1Q4VQ4WQ4XQ4[Q4\Q4_Q4`Q4aQ4bQ4cQ4dQ4eQ!#4L-!#4I9hf1!#I|-q!#4:|2t!#4#G!#3v%jO2!#3t3r!#3t+!#5ha!t3&6!#Pc3!s5/!#XZ0!#YCBS4sO2S4t!t&&3e!#6iR!s`+g!#6i5!#6[HQ!#6R2!$N#&j!#6D$S4!$Gs&4lQ1@Q4s!tv$S4v!#6B&!s9$gO2S4w!#6F:f0fLfMfKO3!#672LfKO2S4xQ!sv'4wfLO!#4D$212A!#6%$!#5z$!#5s$!#5l$!#5f$!#5[8DfCO2S4yQ3!uB&3hfDO!#5[-yQ4o!t=&p!sA&!#5[%8f0f6!#5[9l!}j$!#3h-!s61p!s62q!s62u!s62v!s62w!~r%!#3h6!tO'8!tO2!s61p!s62q!s62u!s62v!s62w!s6$!tO1!vQ,!#57'9!#5739O3!ve%!#57+lf9!#57+l!s+$!#57,GfF!#570!#Bt&!#579lO3S4z!#57,!s7${!#57b!s%+40Q2iQ41!#YB3!s%%7O1S4|O1S4}!#U-$~!sO1|O2S50Q!#Zs&@SS51!s1%A!#@F$PO2S52Q48O3S53Q!#Z+&Q4<O2!tK4!t''!sj$Q52Q49O3Q4:!sX,!#ZY'!#Z[+Q!#ZV,!s+'Af4!#7O+!#ZY-f1Q4iO4!#Ds}L!#45%S54!#DcI39!#D[455!#Xw_!#7Y%GO2S56!t&$G!te+!#Yy_g00kTS58!t3-!xP$9!#[H&:O2S5:!uG%!$/y+!#[;_!vF%I!#9~,!$B?$!t2$5:!t2g!vC&!#^g&S5;!#<+k4LQ!vM%59Q4IO3S5<O3S5=!t9+>!uuG5=Q5!y=5!#\y$!#\}>!#Jl4!s+$!$2o$>Q!~k2!#5H%Qf2O2S5?Q!#Jy'V!#Jy&S5@Q!$\n%OQ1P!#\M$V!#;W&f6!we,f7!s<&Gf7O2S5A!#5Z+!#]+%@f7!sl&8O2S5BO2S5C!#<J'5C!yq$!$[c$!#]77!#]CIf0!#x\&!$h8'!#tP%fNfOfHfKp+02Lp+02Pp+02TO:!#=B2NfMO2S5DQ3j!#7^%kfNO!#=B`FfEO2S5E!sz/FO!#=B,5EQ4z!#=B%{!sA&!#=B%:f0f8!#=B9of9!#;a1!s61q!s62u!s62v!s62w!#:m$!#;a4!t=':!t=2!s61q!s62u!s62v!s62w!s6$!t=/!v,,!#<v';!#<v3;O3!vA%!#<v+of;!#<v+o!#<v2IfH!#<v0I!#<v@oO3S5F!#<v,!s7$G!#<v[!#fR5!#<y8}O2S5H!s:'9!#<0%!#<-7!sM+5!#;{EB!#;JB!#9yD!#9ACg02AeS5I!sd9;Q4P!#7^b!#6X'KO3S5J!#9l9!#7i8!#6xH4LQ5J!#6x;!#6vX!s+$!#lE6!#6\%!#a8%f5!#6E,OQ1P!#6H$K!#6p%!{1'4f5!#6M$6Q5KO!#[$+6Q5BO2f4!#6?A!#lVGX!#6B-res!#6B+PfQfJfMp+02!s'$N!#6=4PfOO2S5LQ3m!|}&nfP!#6=aHfGO2S5M!sz/H!#6=/MQ5F!sA%5G!sA&!#6=%<f0f:!#6=9pf;!#4n1!s61u!s62v!s62w!#3|$x!#6'7pf<!t'2!s61u!s62v!s62w!s6$!t',!ua,!#5q'=!#5q3=O3!uu%!#5q+pf=!#5q+p!#5q2KfJ!#5q0K!#5q@pO3S5N!#5q,!s7$O!#Kih!#Z$9@!#I?`!#HjK!#C8$P!#Hm3Q!#3c'5Q!~dU!uX01eQ!#BI+f3!#fC14lf3O2S5R!s3$R!#f-@!}r%f0!$:p%1afRfSfKO5!}H3RfQO2S5S!$>?,AfR!}I_4m!sr0J!}A/4mQ5N!}A&O!sA&!}A&>f0f<!}A:q!zd$!|+/!s61v!s62w!{<%x!}/6qf>!sq2!s61v!s62w!s6$!sq'!u=,!|u+?!|u4?O3!uQ%!|u,qf?!|u,q!|u3MfL!|u1M!|uAqO3S5!#uY-!s7$U!#?hn!s%%!#?<:49!#?</!#?c;!#Ue%Q48!#UE1!#TkC?f2!s71>!#gk$2f7!#Tq,!s2-!#U#$!sR$!s:&f3!#UZ+7!sg&6O2O4O4!#34E!#PIWg00m=Q5!#?]3!#A-9!#Q?F!wQ%!#e&$9!$5~$S5V!t/+!$,w89O6O7O8!#B/B!#C1;B!t~W9g02BmS5WQ56!#5v&6!tQ+!#6c@!u\%mO2Q5W!#RF&<Q5V!#g1'!uCE!#WtD!#kJ]!#Vn$pO!$dd+!#YjEr!#kR3!#XL`!#;L$FO2S5X!td,3W!td,!#Gg_PQ5WQ5X!srg!th&P!uw&L!{v4Q!#WV+!#Gb\i2H4__x6!s4$Hi2I4__x!#97$I!s+$?!#5/<]Q10Q5A!$4a+Q4YQ3x!s2&1DQ1Ef7!$'R'f5!$54$!$$i&Q!#Hc$3!#8_+RQ!%8^'rf3!#8y$2f8!wd$Q!$Ux&f7!#X-$Y!#S_$2Q3Pf8!#CB+Yf9!si&@f9f:!#Ih$!#X@E!#I9NH!s+$I!#IE'4^!$'=&Q3UQ3S!$M<'fTfUf5f6fQfRfWf[f_O?!#>z2TfS!$Us/!uI$TfT!#>|_x!sw5L!#?%/xQ5!#}T%5U!#p6'0128f@f0f>!#?%9uf?!#=~1!s61w!#=8$x!#>o3uf@!s_2!s61w!s6$!s_%!u:-!#>]&A!#>]3AO3!u,%!#>]+ufA!#>]+u!#>]2OfN!#>]0O!#>]@uO3S5Z!#>],!s7$[!#{Ps!#{;D!#ypf!#3R%s!#6zO3t!#6z3!#xYO!#x?-3!$8>%3t!#x%=VfWfU!#x%4VfUO2!sh/V!|&_5D!sq/N!{|/5DQ5!$7G%5[!#bp'!{|$Bf0f@!{|:v!z7$!{3/A!{31!sM'B!sM2B!sM&!th-!{X'C!{X4CO3!ta%!{X,vfC!{X,v!{X3QfP!{X1Q!{XAvO3S5\!{X-!s7$]!#Q-e!{[4j!#Pv~Q4LQ3!$8?55^!#<%+^!$8?[!#l5,2!#Pk/!#Pa$1@f3!s?%!$7pB!$\-&fXfYfP!$7p4XfWO2!%?93fX!{b`L!sw5P!{h0LQ5\!{h&]!#\C'!{h$Df0fB!{h:w!zG%x!{V0wfD!s;$!t%,!{D+E!{D4EO3!t=%!{D,wfE!{D,w!{D3SfR!{D1S!{DAwO3S5_!{D-!s7$`!{D~!{D=!#g1,55!zHY5@!z221V!z2G!$bk%fZf[fQ!z25ZfYO2!%Eu3fZ!z2`S!sw5R!z20SQ5_!z2&`!#Y+'!z2$Ff0fD!z203x!yh-!$Lr,G!yh4GO3!ss%f0n010!s#%!sp,n21!s<'21100!s3%!sF/01!sF11!sf3!sFB0!sF~!sFg!u6\8i2J3H!$g&%J!s+$9O4i2K2H!}1%Ki2L2H!w}%Li2M2H!#J}$Mi2N2H!{>%Ni2O2H!$Yd$Oi2P2H!$Y~$Pi2Q2H!$Z@$Qi2R2H!$Yl$Ri2S2H!tO%S!s+$!s2%1i2T2_H!s2$Ti2U3SA!so%U!%`G$!xV+1012!uG&!sF$@i2V3SA!t8%V!sS'!uk&!sS6W3SA!tY%W!t$+!sS62!sS$X5D_c_!%<&$Xi2Y!s5$s!s5$Yi2Z!s5$n!s5$Zi2[5D_t!sS&[i2\!s5$!sS%\i2]!s5$!sS%]i2^!s5$c!s5$^i2_7D_p_re!sU%_i2`7D_s!s7+`i2a7D_n!s7+ai2b7D_t!s7+bi2c3_!vw&c!ve%!v'+!vX<d3AL!vX%d!sSEe3AL!vX%e!sS?!vX%f4ABND!sT$fi2g2kA!s2$g!wg7127000i2h1!#4K$hi2i3RHI!s3$ii2j3OPs!se$ji2k2kP!s2$k!sq=!u$%!u{2!y$<l3OPi!s3$l!sS?!uN%m3OS!tZ%mi2n2k!{&%n!tZko3OS!tZ%o!tZEp3ON!tZ%pi2q2kN!s2$q!tZkr3ON!tZ%r!tZEs3OC!tZ%si2t2k!%96$t!tZku3OC!tZ%u!tZEv3OT!sS%vi2w2jT!s2$w!tZCi2x3OT!u;%xi2y2k!s_%y!s_C!sF'1!u5:!s+$c!u[C!v%E!uT%z2OP!s2$zi2{2OS!s2${i2|2ON!s2$|i2}3OR!s?%}i2~2O!#=y$~i302OTpB2130i313NS9pB0131i323NS8!s3$2!tQ+!~h;333NS!~h$33!x%D343NS!s3$34!sSE53C_d!sS$5i363C_f!s3$6!w%+!tb<73C_!x&$37!wVCi383C_n!sS$8!tbE93C_p!sS$9!t$E:3C_r!sS$:!sSE;3C_c!sS$;!tUE<3C_t!sS$<!sSC!ssE=3MSP!ss$=!sSE>3MSM!sS$>!sSE?3AAL!sS$?!sSE@3ACE!sS$!u&FA4AHI!y`%A!sTEB2LO!sR$B!sREC4CEI!u'%C!sTED3A!t%&D!sS?212@o").
Qed.

Lemma KT_shad : forall A k, 2147446784 <= A -> 0 <= k -> A + k <= 17594333495296 ->      (* [comment removed for export] *)
  (A + k <= shad a \/ shad (a + ms) <= A) -> disjoint_from W' A k.
Proof.
  facts. pose proof WT_shad as (SA1 & SA2 & SA3 & _).
  intros A k H1 H2 H3 H4. apply KT_X; [exact H2|]. intros iv Hiv NEV. inWT Hiv; unfold AIMG_HI, AINSTANCE in *;
    clear -H1 H2 H3 H4 NEV CEIL LO OT OP ABND ON OS SA2 NS0 NS1 NS8 NS9 OTs OTi ONs ONi OSs OSi OPs OPi; lia.
Qed.

(* [comment removed for export] *)

Lemma KT_t : forall A k, al_t L <= A -> 0 <= k -> A + k <= al_t L + 2800 -> disjoint_from W' A k.
Proof. facts. intros A k H1 H2 H3. apply KT_obj; atop_facts; clear -H1 H2 H3 OT D_t_p C_t D_t_n D_t_s OTs OTi; lia. Qed.   (* [comment removed for export] *)

Lemma KT_ctx : forall A k, al_ctx L <= A -> 0 <= k -> A + k <= al_ctx L + 65536 -> disjoint_from W' A k.
Proof. facts. intros A k H1 H2 H3. apply KT_obj; atop_facts; clear -H1 H2 H3 OC OT D_t_c D_c_p C_c D_c_n D_c_s OTs OTi OCs OCi; lia. Qed.

Lemma KT_res : forall A k, al_res L <= A -> 0 <= k -> A + k <= al_res L + 137439023104 -> disjoint_from W' A k.
Proof. facts. intros A k H1 H2 H3. apply KT_obj; atop_facts; clear -H1 H2 H3 ORS RHI OT D_t_res D_p_res C_r D_n_res D_s_res OTs OTi; lia. Qed.   (* [comment removed for export] *)

Lemma KT_res_geo : 2201439137792 <= shad (al_res L) /\ shad (al_res L) + shlen 137439023104 = shad (al_res L + 137439023104)
                   /\ shad (al_res L + 137439023104) <= 0x10007fef8000      (* [comment removed for export] *)
                   /\ (shad (al_res L + 137439023104) <= shad a \/ shad (a + ms) <= shad (al_res L)).
Proof. facts. rewrite !shad_div, shlen_div. unfold ASHOFF in *. clear -ORS RHI C_r AAL. Z.div_mod_to_equations. lia. Qed.

Lemma KT_res_sh : forall A k, shad (al_res L) <= A -> 0 <= k -> A + k <= shad (al_res L + 137439023104) -> disjoint_from W' A k.
Proof. pose proof KT_res_geo as (SR1 & SR2 & SR3 & SR4). intros A k H1 H2 H3. apply KT_shad; clear -H1 H2 H3 SR1 SR3 SR4; lia. Qed.

(* [comment removed for export] *)
Lemma KT_rt : forall m m', munch W' m m' -> wmono bsegs m m' -> arep_rt L m -> arep_rt L m'.
Proof.
  intros m m' MU WM RT. eapply arep_rt_frame; [exact MU | exact WM | exact RT |]. unfold rt_hulls, ATP88, ATSD.
  repeat (apply Forall_cons; [cbn [fst snd]; first [apply KT_img; clear; unfold AIMG_HI, AINSTANCE; lia | apply KT_ctx; clear; lia] |]). apply Forall_nil.
Qed.
Lemma KT_rt2 : forall m m', munch W' m m' -> wmono bsegs m m' -> arep_rt2 m -> arep_rt2 m'.
Proof. intros m m' MU WM RT2. eapply arep_rt2_frame; [exact MU | exact WM | exact RT2 | | |]; apply KT_img; clear; unfold AIMG_HI, AINSTANCE; lia. Qed.
Lemma KT_rt3 : forall m m', munch W' m m' -> wmono bsegs m m' -> arep_rt3 m -> arep_rt3 m'.
Proof.
  intros m m' MU WM RT3. eapply arep_rt3_frame; [exact MU | exact WM | exact RT3 |]. unfold rt3_hulls.
  repeat (apply Forall_cons; [cbn [fst snd]; apply KT_img; clear; unfold AIMG_HI, AINSTANCE; lia |]). apply Forall_nil.
Qed.
Lemma KT_relro : forall m m', munch W' m m' -> arelro m -> arelro m'.
Proof. intros m m' MU HRO. eapply arelro_frame; [exact MU | exact HRO | apply KT_img; clear; unfold ARELRO_LO, ARELRO_HI, AIMG_HI, AINSTANCE; lia]. Qed.
End KW.

Section Store.
Variable DI : ADepotIface.
Variables (AQ : alayout -> astate -> aconc -> amem -> Prop) (AFK : alayout -> list ablock -> amem -> Prop).
Let AHS : aholes := AH DI AQ ASEC_of AFK.
Hypothesis HL : ahole_laws AHS.
Variable CI : list (Z * Z).
Hypothesis CI_OK : Forall (fun iv => 0x10000 <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI) CI.
Hypothesis CI_OK2 : Forall (fun iv => snd iv <= AINSTANCE \/ AINSTANCE + 728 <= fst iv) CI.

Theorem store_sec : forall (L : alayout) (RNG RNG' : footprint) (sp lo : Z) (m m' : amem) (st : astate) (X : aconc) (LB : list ablock)
    (n a nres' id : Z) (sj' : list word) (RESV : list (Z * Z)),
  let nsec := a_nsec st in let nres := a_nres st in let PA := al_ptr_array L in let ms := sec_map_size n in
  let UB := a + 6144 in let t := al_t L in
  alayout_ok L -> arng L RNG st -> AREP AHS L st X m -> ablocks L st X LB -> AFK L LB m ->
  1 <= n <= AREQMAX -> is_primary n = false ->
  sfresh RESV st n a = true -> aresv_ok L RESV ->
  ATOP <= lo -> lo <= sp - 4096 -> sp <= 2^47 ->
  fp_le RNG RNG' -> rng RNG' a ms -> rng RNG' (shad a) (ms / 8) ->
  ((nsec <> nres /\ nres' = nres)
   \/ (nsec = nres /\ nres' = nres + 16384
       /\ rw_cells bsegs m' (PA + 8 * nres + 8) [CB (Z.to_nat (131072 - 8)) (repeat (Z_to_bv 8 0) (Z.to_nat (131072 - 8)))])) ->
  nres' <= 1048576 -> rng RNG' PA (8 * nres') ->
  munch (WT L sp a ms nsec nres nres') m m' -> wmono bsegs m m' ->
  (* [comment removed for export] *)
  u64arr bsegs m' (t + 2800) sj' -> length sj' = 46%nat -> rw_cells bsegs m' (t + 3168) [C1 (Z_to_bv 8 0)] ->
  rw_cells bsegs m' (AINSTANCE + 112) [C8 (Z_to_bv 64 nres'); C8 (Z_to_bv 64 (nsec + 1))] ->
  rw_cells bsegs m' (AINSTANCE + 128) [C1 (Z_to_bv 8 0)] -> junk_at m' (AINSTANCE + 136) 32 -> junk_at m' (AINSTANCE + 168) 512 ->
  rw_cells bsegs m' (AINSTANCE + 680) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
  junk_at m' (AINSTANCE + 704) 16 ->
  rw_cells bsegs m' (PA + 8 * nsec) [C8 (Z_to_bv 64 a)] ->
  rw_cells bsegs m' a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 (needed_size n)); C8 (Z_to_bv 64 nsec)] ->
  junk_at m' (a + 32) (4096 - 32) ->
  rw_cells bsegs m' (a + 4096) [C8 (Z_to_bv 64 0xCC6E96B9CC6E96B9); C8 (Z_to_bv 64 (UB + -16))] ->
  junk_at m' (a + 4096 + 16) (2048 - 32) ->
  rw_cells bsegs m' (UB + -16) [C1 (Z_to_bv 8 2); C1 (Z_to_bv 8 17); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 id)] ->
  0 < id < 2^31 ->
  junk_at m' UB (ms - 6144) ->
  fill_at m' (shad a) 768 0xfa ->
  rw_cells bsegs m' (shad UB) [CB (Z.to_nat (granules n)) (block_shadow_bytes n)] ->
  fill_at m' (shad UB + granules n) (ms / 8 - 768 - granules n) 0xfa ->
  ADEPOT DI L m' ->
     aheap_pres CI LB sp m m'
  /\ AHEAP_P AHS L RNG' (st_sec st nres' a ms n) (HB (a_next st) UB n :: LB) m'.
Proof.
  intros until RESV. cbv zeta.
  intros ALO ARNG AR BL HFK N PRIM FRSH ROK CEIL LO SP47 FPLE RA RSA NR' NRB RPA' MU0 WM
         STATS LSJ UNW I112 I128 J136 J168 I680 J704 SLOT HDR PGJ MAG LCJ AHD IDR USR SHF SHU SHT DEP.
  set (ms := sec_map_size n) in *.
  (* [comment removed for export] *)
  pose proof (valid_geo L RESV st n a N PRIM FRSH ROK) as (AAL & AHI0 & ACE & MSP & _). fold ms in ACE, MSP.
  pose proof (valid_clear L RESV st n a N PRIM FRSH ROK) as VC. fold ms in VC.
  pose proof (valid_hulls L RESV st n a N PRIM FRSH ROK) as VH. fold ms in VH.
  pose proof (valid_chunks L RESV st n a N PRIM FRSH ROK) as VK. fold ms in VK.
  pose proof (valid_wf1 L RESV st n a N PRIM FRSH ROK) as VW. fold ms in VW.
  pose proof (sec_facts n N PRIM) as (NB & _ & RSE & RSR & _ & NSE & _ & MSR & MSM & MSB). fold ms in MSR, MSM, MSB.
  destruct VC as (C_t & C_c & C_r & C_p & C_n & C_s & C_f & C_d).
  unfold K_HIGH_MEM in AHI0.
  pose proof (munch_filter_nonempty _ m m' MU0) as MU. clear MU0. set (W' := List.filter nonempty (WT L sp a ms (a_nsec st) (a_nres st) nres')) in *.
  assert (NE : Forall (fun iv => fst iv < snd iv) W') by (apply nonempty_filter).
  (* [comment removed for export] *)
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (ao_t L ALO) as OT. pose proof (ao_ctx L ALO) as OC. pose proof (ao_res L ALO) as ORS. pose proof (ao_nodes L ALO) as ON. pose proof (ao_store L ALO) as OS.
  pose proof (ao_fake L ALO) as OFK. pose proof (ao_ptr L ALO) as OP. pose proof (ao_dtls L ALO) as OD.
  unfold aobj in OT, OC, ORS, ON, OS, OFK, OP, OD. pose proof (ao_space L ALO) as RSP.
  pose proof (aobj4_int _ (ao_t L ALO)) as (_ & _ & [kT OTs] & [jT OTi]). pose proof (aobj_int _ _ (ao_ctx L ALO) ltac:(clear; lia)) as (OCi & _ & [kC OCs]).   (* [comment removed for export] *)
  pose proof (aobj_int _ _ (ao_nodes L ALO) ltac:(clear; lia)) as (ONi & _ & [kN ONs]). pose proof (aobj_int _ _ (ao_store L ALO) ltac:(clear; lia)) as (OSi & _ & [kS OSs]).
  pose proof (aobj_int _ _ (ao_ptr L ALO) ltac:(clear; lia)) as (OPi & _ & [kP OPs]). pose proof (aobj_int _ _ (ao_fake L ALO) ltac:(clear; lia)) as (OFKi & _ & [kF OFKs]).
  pose proof (aobj4_int _ (ao_dtls L ALO)) as (_ & _ & [kD ODs] & [jD ODi]). pose proof (ao_res_hi L ALO) as RHI.
  destruct (ablk_int _ _ AHI0) as [kA ABND]. pose proof (ablk_lin _ _ AHI0) as (AL1 & AL2 & _ & _). unfold AIMG_HI in AL1.   (* [comment removed for export] *)
  pose proof (ad_t_res L ALO) as D_t_res. pose proof (ad_ctx_res L ALO) as D_c_res. pose proof (ad_nodes_res L ALO) as D_n_res. pose proof (ad_store_res L ALO) as D_s_res.
  pose proof (ad_fake_res L ALO) as D_f_res. pose proof (ad_ptr_res L ALO) as D_p_res. pose proof (ad_t_ctx L ALO) as D_t_c.
  pose proof (ad_t_nodes L ALO) as D_t_n. pose proof (ad_t_store L ALO) as D_t_s. pose proof (ad_t_fake L ALO) as D_t_f. pose proof (ad_t_ptr L ALO) as D_t_p.
  pose proof (ad_ctx_nodes L ALO) as D_c_n. pose proof (ad_ctx_store L ALO) as D_c_s. pose proof (ad_ctx_fake L ALO) as D_c_f. pose proof (ad_ctx_ptr L ALO) as D_c_p.
  pose proof (ad_nodes_fake L ALO) as D_n_f. pose proof (ad_nodes_ptr L ALO) as D_n_p. pose proof (ad_store_fake L ALO) as D_s_f. pose proof (ad_store_ptr L ALO) as D_s_p.
  pose proof (ad_fake_ptr L ALO) as D_f_p. pose proof (ad_dtls_res L ALO) as D_d_res. pose proof (ad_t_dtls L ALO) as D_t_d. pose proof (ad_dtls_ptr L ALO) as D_d_p.
  pose proof (ad_nodes_dtls L ALO) as D_n_d. pose proof (ad_store_dtls L ALO) as D_s_d. pose proof (ad_fake_dtls L ALO) as D_f_d.
  unfold adisj in D_t_res, D_c_res, D_n_res, D_s_res, D_f_res, D_p_res, D_t_c, D_t_n, D_t_s, D_t_f, D_t_p, D_c_n, D_c_s, D_c_f, D_c_p,
                   D_n_f, D_n_p, D_s_f, D_s_p, D_f_p, D_d_res, D_t_d, D_d_p, D_n_d, D_s_d, D_f_d.
  (* [comment removed for export] *)
  pose proof AR as AR0. destruct AR0 as (WF & RT & INST & THR & CLS & HQ & HS & HD & HRO & RT2 & AVL & RT3).
  pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ).
  pose proof HS as HS0. unfold AHS, AH in HS0. cbn [ah_sec] in HS0. unfold ASEC_of in HS0.
  pose proof HS0 as (WFS & ARR & INST2 & PZ & SHZ). pose proof WFS as (_ & WP & WR & WL & WB & WF1 & WD).
  assert (NSR : 0 <= a_nsec st /\ a_nsec st + 1 <= nres' /\ 8 * nres' <= 8388608 /\ a_nres st <= nres').
  { destruct NR' as [(A1 & A2)|(A1 & A2 & _)]; clear -A1 A2 WB NRB WR; lia. }
  destruct NSR as (NS0 & NS1 & NS8 & NS9).
  (* [comment removed for export] *)
  assert (WTF : wt_facts L sp lo a ms (a_nsec st) (a_nres st) nres').
  { unfold wt_facts. repeat lazymatch goal with |- _ /\ _ => split end; try assumption.
    - unfold sec_clear. repeat (split; [assumption|]). assumption.
    - clear -WB; lia. }
  pose proof (WT_shad L sp lo a ms _ _ _ WTF) as (SA1 & SA2 & SA3 & SAlt & SAge).
  pose proof (KT_X L sp a ms (a_nsec st) (a_nres st) nres') as KX. pose proof (KT_img L sp lo a ms _ _ _ WTF) as Kimg.
  pose proof (KT_obj L sp lo a ms _ _ _ WTF) as Kobj. pose proof (KT_shad L sp lo a ms _ _ _ WTF) as Kshad.
pose proof (KT_t L sp lo a ms _ _ _ WTF) as Kt.   (* [comment removed for export] *)
  pose proof (KT_ctx L sp lo a ms _ _ _ WTF) as Kctx. pose proof (KT_res L sp lo a ms _ _ _ WTF) as Kres.
  pose proof (KT_res_sh L sp lo a ms _ _ _ WTF) as Kres_sh. pose proof (KT_res_geo L sp lo a ms _ _ _ WTF) as (SR1 & SR2 & SR3 & SR4).
  fold W' in KX, Kimg, Kobj, Kshad, Kt, Kctx, Kres, Kres_sh.
  Local Ltac inWT Hiv := unfold WT in Hiv; cbn [In] in Hiv;
    destruct Hiv as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]; cbn [fst snd] in *.
  (* [comment removed for export] *)
  assert (BB : forall b, In b (x_busy X) -> al_res L <= xb_alloc L b /\ xb_alloc L b + size_of_class (xb_class b) <= al_res L + 137439023104).
  { intros b Hb. destruct (BUSY b Hb) as [CLB _].
    destruct (PERC (xb_class b) CLB) as (Q1 & Q2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & QR).
    pose proof (size_of_class_facts (xb_class b) CLB) as [QS _].
    assert (KB : 0 <= xb_slot b < ndist st (xb_class b)).
    { apply QR. apply in_app_iff. right. apply in_app_iff. right. unfold busy_slots. apply in_map_iff. exists b. split; [reflexivity|].
      apply filter_In. split; [exact Hb| apply Z.eqb_refl]. }
    pose proof (slot_in_region L st (xb_class b) (xb_slot b) ltac:(clear -QS; lia) (proj1 Q1) KB) as (P5 & P4 & P0).
    unfold xb_alloc, aregion, K_REGION, K_FREEARR_OFF, K_NUM_CLASSES in *. clear -P5 P4 Q1 Q2 CLB RSP. lia. }
  pose proof (st_sec_fields st nres' a ms n) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12).
  set (st2 := st_sec st nres' a ms n) in *.
  (* [comment removed for export] *)
  assert (AR' : AREP AHS L st2 X m').
  { split; [apply awf_sec; exact WF|].
    split. { eapply arep_rt_frame; [exact MU | exact WM | exact RT |]. unfold rt_hulls, ATP88, ATSD.
             repeat (apply Forall_cons; [cbn [fst snd]; first [apply Kimg; clear; unfold AIMG_HI, AINSTANCE; lia | apply Kctx; clear; lia] |]). apply Forall_nil. }
    split. { (* [comment removed for export] *)
      destruct INST as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9). unfold ainstance. subst st2. rewrite E3, E4.
      split; [eapply cells_frame; [exact I1| exact MU| exact WM| cbn; apply Kimg; clear; unfold AIMG_HI, AINSTANCE; lia]|].
      split; [eapply cells_frame; [exact I2| exact MU| exact WM| cbn; apply Kimg; clear; unfold AIMG_HI, AINSTANCE; lia]|].
      split; [eapply cells_frame; [exact I3| exact MU| exact WM| cbn; apply Kimg; clear; unfold AIMG_HI, AINSTANCE; lia]|].
      split; [eapply cells_frame; [exact I4| exact MU| exact WM| cbn; apply Kimg; clear; unfold AIMG_HI, AINSTANCE; lia]|].
      split; [exact I112|].
      split; [pose proof I680 as M4; rw_split M4 1%nat M0 M3; exact M0|].
      split; [eapply cells_frame; [exact I7| exact MU| exact WM| cbn; apply Kimg; clear; unfold AIMG_HI, AINSTANCE; lia]|].
      split; [eapply cells_frame; [exact I8| exact MU| exact WM| cbn; apply Kimg; clear; unfold AIMG_HI, AINSTANCE; lia]|].
      eapply cells_frame; [exact I9| exact MU| exact WM| cbn; apply Kimg; clear; unfold AIMG_HI, AINSTANCE; lia]. }
    split. { (* [comment removed for export] *)
      destruct THR as (T0 & T40 & CACHES & CSTATS & _ & _). unfold athread.
      split; [eapply cells_frame; [exact T0 | exact MU | exact WM | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply Kt; clear; lia]|].
      split; [eapply cells_frame; [exact T40 | exact MU | exact WM | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply Kt; clear; lia]|].
      split. { intros c Hc. eapply acache_cells_frame; [exact MU | exact WM | exact (CACHES c Hc) | subst st2; reflexivity | subst st2; reflexivity | reflexivity |].
               unfold acache_addr. unfold K_NUM_CLASSES in Hc. apply Kt; clear -Hc; lia. }
      split; [eapply junk_frame; [exact CSTATS | exact MU | exact WM | intros _; apply Kt; clear; lia]|].
      split; [exists sj'; split; [exact STATS| exact LSJ]| exact UNW]. }
    split. { (* [comment removed for export] *)
      intros c Hc. destruct (CLS c Hc) as (REG & FARR & SLOTS & SHADOW).
      destruct (PERC c Hc) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & QLENF & QLENC & QCNTB & QND & QRANGE).
      pose proof (size_of_class_facts c Hc) as [QS QS16]. pose proof (aregion_mod L c SAL) as RM. unfold K_NUM_CLASSES in Hc.
      assert (RI : al_res L <= aregion L c /\ aregion L c + K_REGION <= al_space_beg L + K_SPACE_SIZE
                   /\ al_space_beg L + K_SPACE_SIZE + 4096 <= al_res L + 137439023104).
      { unfold aregion, K_REGION, K_SPACE_SIZE. change (2^37) with 137438953472. clear -Hc RSP. lia. }
      destruct RI as (RI1 & RI2 & RI3). unfold K_REGION, K_SPACE_SIZE in RI2, RI3. change (2^37) with 137438953472 in RI2, RI3.
      split; [| split; [| split]].
      - eapply aregion_cells_frame; [exact MU | exact WM | exact REG | subst st2; reflexivity | subst st2; reflexivity | subst st2; reflexivity | subst st2; reflexivity |].
        apply Kres; unfold aregion_info, ARI_STRIDE, K_SPACE_SIZE; change (2^37) with 137438953472; clear -Hc RSP; lia.
      - eapply afreearray_frame; [exact MU | exact WM | exact FARR | subst st2; reflexivity | subst st2; reflexivity | reflexivity | exact QLENF | exact Q5 | | clear -Q6; lia |].
        + apply Kres; unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX in *; [clear -RI1; lia | clear -Q5 Q6; lia | clear -RI2 RI3 Q6; lia].
        + apply Kres_sh; [apply shad_mono; unfold afreearr, K_FREEARR_OFF; clear -RI1; lia | apply shlen_nonneg; clear -Q5 Q6; lia |].
          rewrite <- shad_add_shlen by (unfold afreearr, K_FREEARR_OFF; clear -RM; Z.div_mod_to_equations; lia). apply shad_mono.
          unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX in *. clear -RI2 RI3 Q6. lia.
      - eapply (aslots_update L W' m m' MU WM st st2 X X c (-1)); [exact SLOTS | subst st2; reflexivity | subst st2; reflexivity | subst st2; reflexivity | | | intros Hk; exfalso; clear -Hk; lia].
        + intros k Hk _. pose proof (slot_in_region L st c k ltac:(clear -QS; lia) (proj1 Q1) Hk) as (P5 & P4 & P0).
          split; [reflexivity|]. split.
          * apply Kres; [clear -P5 RI1; lia | clear -QS; lia | clear -P4 Q1 Q2 RI2 RI3; unfold K_FREEARR_OFF in *; lia].
          * intros b Hb. pose proof Hb as Hb'. unfold busy_of in Hb'. apply find_some in Hb'. destruct Hb' as [HIn HP].
            apply andb_true_iff in HP. destruct HP as [HP1 HP2]. apply Z.eqb_eq in HP1. apply Z.eqb_eq in HP2.
            split; [exact HP1|]. split; [exact HP2|]. exact (awf_fits L st X b WF HIn).
        + intros POS. apply Kres; [clear -Q1 RI1; lia | clear -POS; lia | clear -Q1 Q2 RI2 RI3; unfold K_FREEARR_OFF in *; lia].
      - eapply (aslot_shadow_update L W' m m' MU WM st st2 X X c (-1)); [exact SHADOW | subst st2; reflexivity | subst st2; reflexivity | subst st2; reflexivity | | | intros Hk; exfalso; clear -Hk; lia | apply shlen_nonneg; clear -QS; lia].
        + intros k Hk _. pose proof (slot_in_region L st c k ltac:(clear -QS; lia) (proj1 Q1) Hk) as (P5 & P4 & P0).
          pose proof (slot_aligned L c k SAL ltac:(unfold K_NUM_CLASSES; clear -Hc; lia)) as AL.
          split; [reflexivity|]. apply Kres_sh; [apply shad_mono; clear -P5 RI1; lia | rewrite shlen_div; clear -QS QS16; Z.div_mod_to_equations; lia |].
          rewrite <- shad_add_shlen by (clear -AL; Z.div_mod_to_equations; lia). apply shad_mono. clear -P4 Q1 Q2 RI2 RI3. unfold K_FREEARR_OFF in *. lia.
        + intros POS. apply Kres_sh; [apply shad_mono; clear -Q1 RI1; lia | clear -POS; lia |].
          rewrite <- shad_add_shlen by (pose proof (mod16_of_class _ _ Q3 QS16 ltac:(clear -QS; lia)) as AM; clear -AM RM; Z.div_mod_to_equations; lia).
          apply shad_mono. clear -Q1 Q2 RI2 RI3. unfold K_FREEARR_OFF in *. lia. }
    split. { (* [comment removed for export] *)
      eapply (hq_frame _ HL L st st2 X X m m' W'); [exact HQ | exact MU | exact WM | |].
      - unfold quar_untouched. apply Forall_forall. intros iv Hin.
        unfold W' in Hin. apply List.filter_In in Hin. destruct Hin as [Hin NEV]. unfold nonempty in NEV. apply Z.ltb_lt in NEV.
        inWT Hin. all: unfold AINSTANCE in *.
        all: split; [clear -NEV CEIL LO OT OP AHI0 SA1 SA2 SA3 ON OS C_t D_t_p D_t_n D_t_s NS0 NS1 NS8 NS9 WB ABND AL1 OTs OTi ONs ONi OSs OSi OPs OPi; lia|].
        all: split; [clear -NEV CEIL LO OT OP AHI0 SA1 SA2 SA3 ON OS NS0 NS1 NS8 NS9 WB ABND AL1 OTs OTi ONs ONi OSs OSi OPs OPi; lia|].
        all: split; [clear -NEV CEIL LO OT OP AHI0 SA1 SA2 SA3 ON OS NS0 NS1 NS8 NS9 WB ABND AL1 OTs OTi ONs ONi OSs OSi OPs OPi; lia|].
        all: split; [clear -NEV CEIL LO OT OP AHI0 SA1 SA2 SA3 ON OS NS0 NS1 NS8 NS9 WB ABND AL1 OTs OTi ONs ONi OSs OSi OPs OPi; lia|].
        all: intros b Hb; destruct (BB b Hb) as [B1 B2]; destruct (xb_st b); [exact I| |];
          clear -NEV B1 B2 CEIL LO OT OP ORS AHI0 SA1 SA2 SA3 SR1 ON OS D_t_res D_p_res C_r D_n_res D_s_res NS0 NS1 NS8 NS9 WB ABND AL1 RHI OTs OTi ONs ONi OSs OSi OPs OPi; lia.
      - unfold quar_same. subst st2. rewrite E9, E10, E11, E12, E1. repeat (split; [reflexivity|]).
        split; intros b Hb; destruct (xb_st b); first [exact I | exact Hb]. }
    split. { (* [comment removed for export] *)
      unfold AHS, AH. cbn [ah_sec]. subst st2.
      eapply (asec_append L W' m m' MU WM st X nres' a n id WF HS0 N PRIM VW VK NR' NRB).
      - intros ch Hin. destruct (asec_wf_all L st _ ch WFS Hin) as (mb & ms' & n' & -> & W1c). cbn [sec_mb sec_ms].
        pose proof W1c as W0. cbn [sec_wf1] in W0. destruct W0 as (G1 & G2 & G3 & G4 & G5 & G6 & (Ct & Cc & Cr & Cp & Cn & Cs & Cf & Cd)).
        pose proof (proj1 (Forall_forall _ _) VK _ Hin) as D. cbn [sec_mb sec_ms] in D.
        pose proof (sec_facts n' ltac:(clear -G5; lia) G6) as (_ & _ & _ & _ & _ & _ & _ & _ & MSM' & MSB'). rewrite <- G4 in MSM', MSB'.
        destruct (ablk_int _ _ G2) as [kB GB].   (* [comment removed for export] *)
        assert (SHc : 0x800c7e00 <= shad mb /\ shad mb + ms' / 8 = shad (mb + ms') /\ shad (mb + ms') <= 0x10007fef8000
                      /\ (shad (mb + ms') <= shad a \/ shad (a + ms) <= shad mb)).
        { rewrite !shad_div. unfold ASHOFF, K_HIGH_MEM in *. clear -G1 GB G3 MSM' D AAL MSM. Z.div_mod_to_equations. lia. }
        destruct SHc as (SC1 & SC2 & SC3 & SC4). unfold K_HIGH_MEM in *.
        split; intros A k H1 H2 H3.
        + apply Kobj; clear -H1 H2 H3 GB G3 Ct Cp Cn Cs D; lia.
        + apply Kshad; clear -H1 H2 H3 SC1 SC2 SC3 SC4; lia.
      - intros POS. apply KX; [clear -POS; lia|]. intros iv Hiv NEV. inWT Hiv; unfold AIMG_HI, AINSTANCE in *;
          clear -POS NEV CEIL LO OT OP AHI0 ON OS SA2 SA3 D_t_p C_p D_n_p D_s_p NS0 NS1 NS8 NS9 WB ABND AL1 SA1 OTs OTi ONs ONi OSs OSi OPs OPi; lia.
      - intros LT. apply KX; [clear -LT NS0; lia|]. intros iv Hiv NEV. inWT Hiv; unfold AIMG_HI, AINSTANCE in *;
          clear -LT NEV CEIL LO OT OP AHI0 ON OS SA2 SA3 D_t_p C_p D_n_p D_s_p NS0 NS1 NS8 NS9 WB ABND AL1 SA1 OTs OTi ONs ONi OSs OSi OPs OPi; lia.
      - apply Kimg; clear; unfold AIMG_HI, AINSTANCE; lia.
      - replace (shlen K_REGION) with 536870912 by reflexivity.
        apply Kres_sh; [apply shad_mono; clear -RSP; lia| clear; lia|].
        rewrite !shad_div. clear -RSP. Z.div_mod_to_equations. lia.
      - intros x Hx Hxa. unfold K_HIGH_MEM, KLS in Hx. unfold AIMG_HI in Hx.
        assert (SX : 2147446784 <= shad x /\ shad x + 1 <= 17594333495296) by (rewrite shad_div; unfold ASHOFF; clear -Hx; Z.div_mod_to_equations; lia).   (* [comment removed for export] *)
        apply Kshad; [clear -SX; lia| clear; lia| clear -SX; lia|].
        destruct Hxa as [Hxa|Hxa]; [left; apply SAlt; exact Hxa| right; apply SAge; exact Hxa].
      - exact I128. - exact J136. - exact J168. - exact I680. - exact J704. - exact SLOT. - exact HDR. - exact PGJ. - exact MAG. - exact LCJ.
      - exact AHD. - exact IDR. - exact USR. - exact SHF. - exact SHU. - exact SHT. }
    split; [exact DEP|].
    split; [eapply arelro_frame; [exact MU | exact HRO | apply Kimg; clear; unfold ARELRO_LO, ARELRO_HI, AIMG_HI, AINSTANCE; lia]|].
    split; [eapply arep_rt2_frame; [exact MU | exact WM | exact RT2 | | |]; apply Kimg; clear; unfold AIMG_HI, AINSTANCE; lia|].
    split; [| eapply arep_rt3_frame; [exact MU | exact WM | exact RT3 |]; unfold rt3_hulls;
              repeat (apply Forall_cons; [cbn [fst snd]; apply Kimg; clear; unfold AIMG_HI, AINSTANCE; lia |]); apply Forall_nil].
    intros c Hc. destruct (PERC c Hc) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & _). unfold K_NUM_CLASSES in Hc.
    assert (RI : al_res L <= aregion L c /\ aregion L c + K_REGION <= al_space_beg L + K_SPACE_SIZE
                 /\ al_space_beg L + K_SPACE_SIZE + 4096 <= al_res L + 137439023104).
    { unfold aregion, K_REGION, K_SPACE_SIZE. change (2^37) with 137438953472. clear -Hc RSP. lia. }
    destruct RI as (RI1 & RI2 & RI3). unfold K_REGION, K_SPACE_SIZE in RI2, RI3. change (2^37) with 137438953472 in RI2, RI3.
    eapply (ashadow_avail_frame L W' m m' MU WM st); [exact (AVL c ltac:(unfold K_NUM_CLASSES; clear -Hc; lia)) | subst st2; reflexivity | subst st2; reflexivity | |].
    - intros POS. apply Kres_sh; [apply shad_mono; unfold aregion in *; clear -Q1 RI1; lia | clear -POS; lia |].
      rewrite <- shad_add_shlen by (pose proof (aregion_mod L c SAL) as RM; clear -RM Q4; unfold K_USER_MAP in *; Z.div_mod_to_equations; lia).
      apply shad_mono. unfold K_FREEARR_OFF, K_REGION in *. clear -Q1 Q2 RI2 RI3. lia.
    - intros POS. apply Kres_sh; [apply shad_mono; unfold afreearr, K_FREEARR_OFF, aregion in *; clear -Q5 Q6 RI1; lia | clear -POS; lia |].
      rewrite <- shad_add_shlen by (pose proof (aregion_mod L c SAL) as RM; unfold afreearr, K_FREEARR_OFF; clear -RM Q7; unfold K_FREEARR_MAP in *; Z.div_mod_to_equations; lia).
      apply shad_mono. unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX, K_REGION in *. clear -Q5 Q6 RI2 RI3. lia. }
  (* [comment removed for export] *)
  assert (SHFK : 0x800c7e00 <= shad (al_fake L) /\ shad (al_fake L) + shlen 11571200 = shad (al_fake L + 11571200)      (* [comment removed for export] *)
                 /\ shad (al_fake L + 11571200) <= 0x10007fef8000
                 /\ (shad (a + ms) <= shad (al_fake L) \/ shad (al_fake L + 11571200) <= shad a)).
  { rewrite !shad_div, shlen_div. unfold ASHOFF in *. clear -OFK C_f AAL OFKs OFKi. Z.div_mod_to_equations. lia. }
  destruct SHFK as (SF1 & SF2 & SF3 & SF4).
  assert (FKD : forall cls FA sz, In (mkABlock (ABFake cls) FA sz) LB -> al_fake L <= FA /\ 0 <= sz /\ FA + sz <= al_fake L + 11571200)
    by (intros cls FA sz Hin; exact (proj1 (proj2 BL) cls FA sz Hin)).
  split.
  - (* [comment removed for export] *)
    intros x Hx CL. split; [| intros Hw; apply WM; exact Hw]. apply MU. rewrite wa_unsigned by exact Hx.
    destruct CL as [STa | [CIa | [BLK | SH]]].
    + eapply (disjoint_outside W' x 1); [| clear; lia]. apply KX; [clear; lia|]. intros iv Hiv NEV. inWT Hiv; unfold AIMG_HI, AINSTANCE in *;
        clear -STa NEV CEIL LO OT OP AHI0 ACE ON OS SA2 SA3 NS0 NS1 NS8 NS9 WB SP47 ABND AL1 SA1 OTs OTi ONs ONi OSs OSi OPs OPi; lia.
    + destruct CIa as (iv & Hiv & R). pose proof (proj1 (Forall_forall _ _) CI_OK iv Hiv) as (Q1 & Q2 & Q3).
      pose proof (proj1 (Forall_forall _ _) CI_OK2 iv Hiv) as Q4. cbn [fst snd] in *.
      eapply disjoint_outside; [eapply (Kimg x 1); unfold AIMG_HI, AINSTANCE in *; clear -R Q1 Q2 Q3 Q4; lia | clear; lia].
    + destruct BLK as (b & Hb & R). destruct b as [[p|cls] A n']; cbn [ab_addr ab_size] in R.
      * destruct (proj1 BL p A n' Hb) as [(xb & Hxb & Sb & Ub & Nb)|(mb0 & ms0 & Lp & EUA & Gs)].
        -- destruct (BB xb Hxb) as [Bb1 Bb2].
           pose proof (awf_fits L st X xb WF Hxb) as FIT. unfold xb_fits in FIT. rewrite Sb in FIT. unfold xb_user in Ub. subst A n'.
           eapply disjoint_outside; [eapply (Kres x 1) | clear; lia]; clear -R Bb1 Bb2 FIT; lia.
        -- (* [comment removed for export] *)
           assert (Hin : In (CSec mb0 ms0 n') (sec_chunks_of st)).
           { unfold sec_chunks_of, achunks. apply List.filter_In. split; [| reflexivity]. apply in_app_iff. left.
             apply in_map_iff. exists (p, CSec mb0 ms0 n'). split; [reflexivity|]. apply list_elem_of_In. apply elem_of_map_to_list. exact Lp. }
           pose proof (proj1 (Forall_forall _ _) VK _ Hin) as D. cbn [sec_mb sec_ms] in D.
           cbn [sec_wf1] in Gs. destruct Gs as (Gs1 & Gs2 & Gs3 & Gs4 & Gs5 & Gs6 & (Ct & Cc & Cr & Cp & Cn & Cs & Cf & Cd)).
           pose proof (sec_facts n' ltac:(clear -Gs5; lia) Gs6) as SFc. subst A. unfold SEC_UOFF, K_HIGH_MEM in *.
           destruct (ablk_int _ _ Gs2) as [kB GB].   (* [comment removed for export] *)
           eapply disjoint_outside; [eapply (Kobj x 1) | clear; lia]; clear -R GB Gs3 Gs4 Gs5 SFc Ct Cp Cn Cs D; lia.
      * destruct (FKD cls A n' Hb) as (K1 & K2 & K3). atop_facts.
        eapply disjoint_outside; [eapply (Kobj x 1) | clear; lia]; clear -R K1 K3 OFK D_t_f D_f_p C_f D_n_f D_s_f OFKs OFKi; lia.
    + destruct SH as (x' & Hx' & ->).
      destruct Hx' as [STa | [CIa | FK]].
      * assert (SX : shad (a + ms) <= shad x' /\ shad x' + 1 <= 17594333495296).
        { split; [apply SAge; atop_facts; clear -STa ACE; lia|]. rewrite shad_div. unfold ASHOFF. clear -STa. Z.div_mod_to_equations. lia. }
        eapply disjoint_outside; [eapply (Kshad (shad x') 1); clear -SX SA1 SA2 MSB; lia | clear; lia].
      * destruct CIa as (iv & Hiv & R). pose proof (proj1 (Forall_forall _ _) CI_OK iv Hiv) as (Q1 & Q2 & Q3). cbn [fst snd] in *.
        assert (SX : 2147446784 <= shad x' /\ shad x' + 1 <= 0x800c7e00) by (rewrite shad_div; unfold ASHOFF, AIMG_HI in *; clear -R Q1 Q3; Z.div_mod_to_equations; lia).   (* [comment removed for export] *)
        eapply disjoint_outside; [eapply (Kshad (shad x') 1); clear -SX SA1; lia | clear; lia].
      * destruct FK as (cls & FA & sz & Hin & R). destruct (FKD cls FA sz Hin) as (K1 & K2 & K3).
        assert (SX : shad (al_fake L) <= shad x' /\ shad x' + 1 <= shad (al_fake L + 11571200)).
        { rewrite !shad_div. clear -R K1 K3 OFK OFKs OFKi. Z.div_mod_to_equations. lia. }
        eapply disjoint_outside; [eapply (Kshad (shad x') 1) | clear; lia]; clear -SX SF1 SF3 SF4; lia.
  - (* [comment removed for export] *)
    split; [exact ALO|].
    split; [eapply (arng_sec L RNG RNG' st X); [exact WF| exact ARNG| exact FPLE| exact RA| exact RSA| exact RPA']|].
    split; [exists X; split; [exact AR'| replace (a + 6144) with (a + SEC_UOFF) by reflexivity; apply ablocks_sec; [exact WF| exact BL| exact VW]]|].
    unfold AHS, AH. cbn [ah_fake].
    eapply (hf_blocks _ HL L LB); [eapply (hf_frame _ HL L LB m m'); [exact HFK | exact MU | exact WM |] |].
    + unfold fake_untouched. apply Forall_forall. intros iv Hin.
      unfold W' in Hin. apply List.filter_In in Hin. destruct Hin as [Hin NEV]. unfold nonempty in NEV. apply Z.ltb_lt in NEV.
      inWT Hin. all: unfold AINSTANCE in *.
      all: clear -NEV CEIL LO OT OP OFK OD AHI0 ACE SA1 SA2 SA3 SF1 SF2 SF3 SF4 ON OS D_t_f D_t_d D_f_p D_d_p C_f C_d D_n_f D_s_f D_n_d D_s_d NS0 NS1 NS8 NS9 WB ABND AL1 OTs OTi ONs ONi OSs OSi OPs OPi OFKs OFKi ODs ODi.
      (* [comment removed for export] *)
      all: first [ lazymatch goal with
                   | |- context [al_t _] => clear D_f_p D_d_p C_f C_d D_n_f D_s_f D_n_d D_s_d
                   | |- context [al_ptr_array _] => clear D_t_f D_t_d C_f C_d D_n_f D_s_f D_n_d D_s_d
                   | |- context [al_nodes _] => clear D_t_f D_t_d D_f_p D_d_p C_f C_d D_s_f D_s_d
                   | |- context [al_store _] => clear D_t_f D_t_d D_f_p D_d_p C_f C_d D_n_f D_n_d
                   | |- _ => clear D_t_f D_t_d D_f_p D_d_p D_n_f D_s_f D_n_d D_s_d
                   end; repeat (split; [lia|]); lia
                 | repeat (split; [lia|]); lia ].
    + intros c F n'. split; [intros H; cbn [In] in H; destruct H as [H|H]; [discriminate H| exact H]| intros H; cbn [In]; right; exact H].
Qed.
End Store.
End CANSEC1.
