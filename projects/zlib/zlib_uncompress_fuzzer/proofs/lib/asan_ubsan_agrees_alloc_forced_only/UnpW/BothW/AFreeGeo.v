(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import BImg ABase ARep ARepQ ARepFrame ALayout AHeapP. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import AModelFacts.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AFreeGeo () := KReplay.lz_vm "##awC;9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW5BothW8AFreeGeo7CANSEC18slot_geoI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z02!sD=8positive!sKI3C9!v9ySpec8AsanCtrl=size_of_class!v082eq00I!uk?!vM=6modulo!vQ@1C:!xr~!xr$4ARep:a!xg$addr!t@~!t@/7aregion!v=<3add!xU~!xU,@c!sH%ated_user!tD~!tD,7get_cls!{0~!{0-c_mapp!uV~!uV4=K_FREEARR_OFF!yk~!yk&5ABase<al_space_beg!u^~!u^,<K_SPACE_SIZE!#4jF1!tez3Lib8RunConst4ATOP!uv~c9AsanEmbed4shad!t9~!t9-5shlen!}U~!}U-rz_size!t;~!t;,3rup!#6u~!#6u,8granules!#?C~!#?C9=!vr&_fact!tO~!tO<Brounded!tT/!#3&~!#3&'!tF/C!#?-68eq_ind_r!#;U<div!|t~!|t-6ASHOFF!tX=pow!sC=mul!sC=sub!sC<7div_mod!v>83not!s`<=mod_pos_bound!#Eu=!siBneg!si25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL+!wzy6Common7RunDraw:atop_range!uZ<>pow!vE$nonneg!#FN74True!#F2=:pow!sf&K!sf19Datatypes4list02I4!sj&9micr!vA$:ZM!s1';!t#%!v/$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!#Hq?!t_L2!vP<3nat!sEC1!vBN2!taK5!sOK7!tLN1!y0B1I!sFA!x|76VarMap1t!w58!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!x~8!t|35!sJF3!sJF4K!ulL1!|[>5PExpr!z\F3Op2!tg8!sp2!z$>!vb$!sF=6option!tZ8!ut37!t~I!upF!uIF5!t;I5!spE4!z><8B!uQ&!sH6!~3-CZ!sT$Checker_soundK!#XS:!~3>bool00K!sFA1!tZA=!tZ0!sR6!}}&4f!|h5!ts%5False00!#H6~!#H6$9ARepFrame9shlen_div!tD~!tD48shad_div".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Section Slot.
Variables (L : alayout) (st : astate) (X : aconc) (c k : Z).
Hypothesis ALO : alayout_ok L.
Hypothesis WF : awf L st X.
Hypothesis HC : 1 <= c < K_NUM_CLASSES.
Hypothesis KR : 0 <= k < ndist st c.

Let S := size_of_class c.
Let AB := aslot_addr L c k.

Lemma slot_geo :
     16 <= S <= 65536 /\ S mod 16 = 0 /\ AB mod 16 = 0
  /\ aregion L c <= AB /\ AB + S <= aregion L c + c_allocated_user (get_cls st c)
  /\ c_allocated_user (get_cls st c) <= c_mapped_user (get_cls st c) /\ c_mapped_user (get_cls st c) <= K_FREEARR_OFF
  /\ al_space_beg L <= AB /\ AB + S <= al_space_beg L + K_SPACE_SIZE
  /\ 0x10007fff8000 <= AB /\ AB + S <= ATOP
  /\ aregion L c mod 8 = 0 /\ c_mapped_user (get_cls st c) mod 8 = 0.
Proof.
  pose proof (size_of_class_facts c HC) as [S1 S2].
  destruct WF as (SBE & PAE & SAL & SLO & SHI & PERC & _).
  destruct (PERC c HC) as (A1 & A2 & A3 & A4 & _).
  pose proof (slot_in_region L st c k ltac:(fold S; lia) ltac:(lia) KR) as (G1 & G2 & G3).
  pose proof (slot_aligned L c k SAL HC) as AL16.
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  assert (R8 : aregion L c mod 8 = 0 /\ c_mapped_user (get_cls st c) mod 8 = 0).
  { generalize SAL A4. clear. unfold aregion, K_REGION, K_USER_MAP, K_ALIGN. intros. Z.div_mod_to_equations. lia. }
  assert (RS : al_space_beg L <= aregion L c /\ aregion L c + K_FREEARR_OFF <= al_space_beg L + K_SPACE_SIZE).
  { generalize HC. clear. unfold aregion, K_REGION, K_FREEARR_OFF, K_SPACE_SIZE, K_NUM_CLASSES. change (2^37) with 137438953472. change (2^32) with 4294967296. intros. lia. }
  subst S AB. generalize S1 S2 A1 A2 G1 G2 G3 AL16 SP1 SP2 R8 RS. clear. unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_FREEARR_OFF. intros. repeat split; lia.
Qed.

(* [comment removed for export] *)
Lemma slot_sep_objects :
     (al_t L + 4096 <= AB \/ AB + S <= al_t L) /\ (al_ctx L + 65536 <= AB \/ AB + S <= al_ctx L)
  /\ (al_nodes L + 1048576 <= AB \/ AB + S <= al_nodes L) /\ (al_store L + 8388608 <= AB \/ AB + S <= al_store L)
  /\ (al_fake L + 11571200 <= AB \/ AB + S <= al_fake L).
Proof.
  pose proof slot_geo as (S1 & _ & _ & _ & _ & _ & _ & G7 & G8 & _).
  exact (alayout_slot_disj L AB S ALO G7 G8 ltac:(lia)).
Qed.

Lemma slot_rng : forall RNG, arng L RNG st -> rng RNG AB S /\ rng RNG (shad AB) (shlen S).
Proof.
  intros RNG (_ & _ & _ & _ & _ & _ & _ & _ & _ & RC & _). destruct (RC c HC) as (R1 & R2 & _).
  pose proof slot_geo as (S1 & S2 & AL & G1 & G2 & G3 & G4 & _ & _ & _ & _ & R8 & M8).
  split.
  - eapply rng_sub; [exact R1| lia| lia].
  - eapply rng_sub; [exact R2| |].
    + rewrite !shad_div. generalize G1 R8. clear. intros. Z.div_mod_to_equations. lia.
    + rewrite !shad_div, !shlen_div. generalize G1 G2 G3 R8 M8 S1. clear. intros. Z.div_mod_to_equations. lia.
Qed.
End Slot.

(* [comment removed for export] *)
Lemma slots_sep_any : forall L st X c1 k1 c2 k2,
  alayout_ok L -> awf L st X -> 1 <= c1 < K_NUM_CLASSES -> 1 <= c2 < K_NUM_CLASSES ->
  0 <= k1 < ndist st c1 -> 0 <= k2 < ndist st c2 -> (c1 <> c2 \/ k1 <> k2) ->
  aslot_addr L c1 k1 + size_of_class c1 <= aslot_addr L c2 k2 \/ aslot_addr L c2 k2 + size_of_class c2 <= aslot_addr L c1 k1.
Proof.
  intros L st X c1 k1 c2 k2 ALO WF H1 H2 K1 K2 NE.
  pose proof (slot_geo L st X c1 k1 ALO WF H1 K1) as (S1 & _ & _ & G1 & G2 & G3 & G4 & _).
  pose proof (slot_geo L st X c2 k2 ALO WF H2 K2) as (T1 & _ & _ & F1 & F2 & F3 & F4 & _).
  destruct (Z.eq_dec c1 c2) as [<-|NC].
  - apply (slots_disjoint L c1 k1 k2); lia.
  - generalize S1 G1 G2 G3 G4 T1 F1 F2 F3 F4 NC. clear. unfold aregion, K_REGION, K_FREEARR_OFF. change (2^32) with 4294967296.
    intros. destruct (Z.lt_ge_cases c1 c2); [left| right]; lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma rz_log_range : forall n, 0 <= rz_log n <= 7.
Proof. intros n. unfold rz_log. repeat (destruct (_ <=? _)); lia. Qed.
Lemma rz_size_facts : forall n, 0 <= n -> 16 <= rz_size n <= 2048 /\ rz_size n mod 16 = 0.
Proof.
  intros n Hn. rewrite rz_size_eq. pose proof (rz_log_range n) as R.
  assert (E : exists i, (i <= 7)%nat /\ rz_log n = Z.of_nat i) by (exists (Z.to_nat (rz_log n)); split; lia).
  destruct E as (i & Hi & ->). do 8 (destruct i as [|i]; [cbn; lia|]). lia.
Qed.

Lemma rounded_size_facts : forall n, 0 <= n -> n <= rounded_size n /\ 8 <= rounded_size n /\ rounded_size n mod 8 = 0 /\ rup n 8 <= rounded_size n
  /\ rounded_size n <= n + 15.
Proof.
  intros n Hn. unfold rounded_size, rup. Z.div_mod_to_equations. nia.
Qed.

Section Chunk.
Variables (L : alayout) (st : astate) (X : aconc) (c k n : Z).
Hypothesis ALO : alayout_ok L.
Hypothesis WF : awf L st X.
Hypothesis HC : 1 <= c < K_NUM_CLASSES.
Hypothesis KR : 0 <= k < ndist st c.
Hypothesis N0 : 0 <= n.
Hypothesis FIT : rounded_size n + rz_size n <= size_of_class c.
Let S := size_of_class c.
Let AB := aslot_addr L c k.
Let UB := AB + rz_size n.
Let hm := UB - 16.

Lemma chunk_geo :
     hm mod 16 = 0 /\ UB mod 16 = 0 /\ AB + 16 <= UB /\ AB <= hm
  /\ 0x10007fff8000 <= hm /\ UB + rup n 8 <= AB + S /\ AB + S <= ATOP /\ hm + 16 + rup n 8 <= ATOP /\ n <= 65536 /\ n <= Q_MAX
  /\ 0x10007fff8000 <= AB /\ n <= rup n 8 <= n + 7 /\ rup n 8 mod 8 = 0 /\ 8 <= S - rz_size n.
Proof.
  pose proof (slot_geo L st X c k ALO WF HC KR) as (S1 & S2 & AL & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & _).
  pose proof (rz_size_facts n N0) as [RZ1 RZ2]. pose proof (rounded_size_facts n N0) as (RS1 & RS2 & RS3 & RS4 & RS5).
  subst S AB UB hm. generalize S1 S2 AL G1 G2 G7 G8 RZ1 RZ2 RS1 RS2 RS3 RS4 RS5 FIT N0. clear. unfold Q_MAX, rup. intros. Z.div_mod_to_equations. lia.
Qed.

(* [comment removed for export] *)
Lemma chunk_shadow_geo :
     shad UB = shad AB + shlen (rz_size n) /\ 2 <= shlen (rz_size n)
  /\ shlen (rup n 8) = granules n /\ 0 <= shlen (rup n 8)
  /\ shlen (rz_size n) + granules n <= shlen S
  /\ 0x2008fff7000 <= shad AB /\ shad AB + shlen S <= 0x10007fff8000
  /\ shad (aregion L c) <= shad AB /\ shad AB + shlen S <= shad (aregion L c) + shlen (c_mapped_user (get_cls st c)).
Proof.
  ltac2:(KReplay.run1z (kr_t_AFreeGeo ()) [] "#%usp%1p%2p%3p%4p%5p'2p'3p'4g0000p,1Lp,2stp,1Xp,1cp,1kp,3ALOp,2WFp,2HCp,2KRO9g001lS10Q10g002GS11g002cS12g003AS13Q!s%'g003fS14O1O1S15O1S16O1S17O1S18g004KS19p,1cO1O2Q11Q!s4'Q12Q!so-!s%=!sq$:O1!s$%S1;!s,%<!s,%=!s?'O2O2S1>!u'%6>S1?g006XS1@g0076S1A!tI-8O2S1Bg007VS1CO3S1DQ10Q1?Q1@Q1Ag0084!vQ%!vH%O3S1E!s]&FQ!sX%G!sX$1g009f!sR'O2S1HQ1EO2S1I!sF+;US1JQ1E!tO+O2S1KQ1JQ1Hg00<2g00=h!we'!sk$LO1S1M!uJ%N!so%Q1Mg00?UQ!sC%OO2S1P!sA'Og00AHO2S1Q!tE+C;S1Rp,1LO1!ta&S!sU'!tK%!sC&g00E0!t9%T!sG'!wbJ!s%&g00FbS1UQ!s%Q!x&,!s$ZS1V!uP&W!uP+g00GGS1Xp,2r!w1&Y!xJ/Q1H!uU$!ze$ZO2S1[!x?&\!sJ-OQ!sB%]!sB&^O2S1_O2S1`O2S1aO2S1bO2S!wt%dO2S1eO2S1fO2S1gO2S1hO2S1iO2!tJ$>Q1i!tS+g00I0S1jp,2UBO1!wQ$jp,2AB!wR$J[S1kg00LGS1lp,1n!u`%mO2O3!we1!}+&nQ1mO2S1o!u]-kg00N4p,1n!u?&pO1S1qg00O]S1r!s}&3S1s!sy'CQ1qO2S1t!s7'JQ1mQ!sQ+2S1uQ1kp,1S!~$%!y>P!xa+3!y0I!s_/;O1!s$cS1v!w%,!u3,!w>-!uQ-S1wQ1V!sL,jQ1HO1S1x!si11Q1w!si$xQ1kQ1OO1S1yO2S1zO2!s$3S1{f!xt/DQ1hQ!s:%!s1%0Q1GQ1g!s:&!s1%0Q1IQ1f!s:&!s1%0Q1NQ1e!s:&!s1%0Q1PQ1d!s:&!s1%0Q1QQ1c!s:&!s1%0Q1SQ1b!s:&!s1%0Q1TQ1a!s:&!s1%0Q1WQ1`!s:&!s1%0Q1YQ1_!s:&!s1%0Q1\Q1^!s:&\Q1^g00QMp,1np,2N0!v`&!vc%8Q!{2+!vZ%!s4&!yX$<!w=%|O2S1}!};-!sJ+8O2S1~!}A%2!t#'}Q20!tK&}Q20g00SN!tK31p,1ng00UTS21!{0+2!xJ+ZQ!s=/!|m%!tM'!s@'!|O%24!tM&5!sb'p!sb06Q11!sY-J!}1%2!{:-!}d%27O1S28!#:N%29O2S2:O2S2;O2S2<!u-%22Q2<!uR%!s1&0Q23Q2;!s:&!s1%0Q25Q2:!s:&!s1%0Q26Q29!s:&6Q29g00WFS2=!uL$Jg00WdS2>Q!#:/%!w[+S2?!u_&@g00XAS2AO2S2B!s]$!v4&f0!|B%Q1EO1S2C!#3~$2D!#4F%!#4--q!{{$!u|+!ul%EO2S2FO1S2GO3S2H!sV$!#3v02GO2!sa$!#;p&1S2IO2S2J!sM'vQ2C!}y/2CQ!sH%K!}l0x!sM&1Q2KQ!}J,S2L!}M,i201zpB0120Q!v?'Q2>!v7$!v%$MQ!u|%N!u|/Q2BQ1Jf0Q!#79,!uq$!uG/!t~-f0!t}-f0!t|&O!t|1!sK%1Q2OQ!#3G6!ts7H!ts&P!ts&Q!ts5Q2N!ttKQ2NO2S2R!vw-N!ty&S!ty$S2!#>[%f0!sR$!t|$S!v$&y!u%5!u'22>!~--!u-$U!t~8f0O2S2V!#;1+n!v^'!yF4f0!yE%2I!sG&!u3$!tu'Q2Q!uJ&W!ty+Q2Q!tz$S2X!ts'S2Y!u$>p!tz&Z!vz92UO2O3S2[!t{+!s9$S2\!sS+!ts%!uD+C!x|0Q2U!u9-!tX?2F!tX&]!tX&!tB%!t7-Q2Zf0!t7-Q2!sV$^!t;/!tK$!t:D!#GM+!sh$_!t@>Q2]O3S2`!s@$!t90Q2]O2S2a!x++!yp'2V!{`+!w`&VQ!wU,!td>!#Bq%2b!t^6!tP22aQ2_O2S2c!tI0!w{&!s@$d!{;&e!tW-d!y9%f0!t\5!t^+1>Q1DQ1GQ1IQ1NQ1P!t#$O!#GXR!s%N!#6:$fO1S2gO1!s$Z2Q1S!tx$!#Ip2YnQ!#:G+!#BO$5O1S2hO1S2iO1O1S2jO2S2kO2O2Q1WQ1Y!#>7&}Q2!#:?$3Q25!#K:$ZKS2lQ2>g00ZhS2m!#8R'ZO2!t4$4!#9c$!#Em%2o!s-&!#<;-Q29!wt'!#<>'!#>{,!#MZ+2q!{Q%!sB$2S2rg00[ES2sQ!#:k%g00[fS2t!#:4&Z!#=Z%uO1S2v!{+'?!t9$lQ1ZQ2@O2Q1A!sf'S2wO2O3pB1000g00\?S2x!t'-\fS2yQ1C!sS&zQ!}3,wO2Q2yQ2w!sB$O2!sj+]BS2{!sj'Q2y!td&2S2|!zI$!s7$!se$11!se$C!se1iS2}!se,u!u;'@!uQ$!sM+^OS2~!sM6wQ2?!sM'!s[$!s:$1@Q2s!#;=&Q!v8+1E!v8-M!v8%!#;b&30!v8,Q2x!sc,!u{-30!uX%30!u{0Q2{!sU,!uk-3!#;J%30!uk0Q2}!sU,!u?+M!uf-Q2~!sH530Q1E!sH,M!s:'!ua%!#:%-!ug-!s=+!um+U!um&!#:Z/31!us2!su1!uy/1!uy&1!uy5!s[1!v#/!#GK%31!v#5!s[1!v,+U!v,3!sN93!|Y-!sT+U!s@'!v9$2p!v322p!v,->!sF'S32!|9&!s6'3!v21!sn+!v+/3!v+&3!v+4!sU+!u~/3!u~&3!u~4!sU+!uP+2!ux2!sH53Q2p!sH+32!s:&!ul&F!ul3F!ul-]!ua&!#<s%34!ua2F!ua64!ua&4!ua5F!ua64!ua&4!ua5F!x[3]!ua3!sH334Q2F!sH,]!s:&!{b&!#=u-!{b-!s=+!um+_!{b&!#>N/35!{b2!su1!uy/5!uy&5!uy4!s[2!v#/5!v#&5!{b5!s[1!v,+_!{b3!sN935!#92+!sT+_!s@'!v9%H!v33H!v,-PO2Q1[!ut2H!un51[!un%1[!un5H!uh5!sU$11!sU$!uh3H!ub3P!ub3!sH31[Q1H!sH,P!s:'!uV%O!uV3O!uV-bO2Q1]!uV2O!uV6]!uV&]!uV5O!uV6]!uV&]!uV5O!uV3b!uV3!sH31]Q1O!sH,b!s:'!}|%n!uV22n!uV-o!}|&!#?b%36!}|2n!ua536!ua%36!ua4!sU+!z{/6!z{&6!}|5n!ua3o!}|3!sH336Q2n!sH,o!s:&!ua&1!#:`7!#W$,!#7Y,!#Wp/37O2Q2!#4q21!#:`:2!#4w%2!#4w51!#:`:2!#4}%2!#4}51!#:887!v,3!sN924!#DX+!sT'37!s@&1!#=s18O2Q!#D++8!t0$S38O1S39!s<'!#>118!#Q`08O2S3:O2Q1~!#>1:!t3$!#D4$!sT$;!|8-~!sB&~!sB$!#><8!sf'!tm$2S3<!ve'8!sf%11!sf$!#>G;8O2Q38!ve':Q!#>G:!sN01~!#>G43:!s@'!#D='!sZ$!vI+E!vC1!#ow%3=O2Q1F!#D=4!sc$!v+/F!u`&F!v+5!sU'!us/F!us&FQ!#D=6!um1=Q!#D=4!ug1F!#D=-3=!s:'!#;Y1!ug1!#;Y18!#R|0!us$>O2Q1B!#;Y:!uy4B!uy&B!uy5!s[1!v#/B!v#&B!#;Y=!v,1>!#;Y;!v31B!#;Y43>!s@'@g00_5!#pV%!u:'!#REj!#lh=U!s%B2!}w$?!#RF6S3@!s=7!s$QQ!#sC-3A!um$!s8'!uw~!uw&UQ3@O1S3B!twE!s$AS3!yC$g00`fQ1nQ2j!#4W+n!yh&C!s</2k!yq'!xy&!zr&nO2S3Dg00aNS3Eg00aj!sv%f!yL$0000i212HapB0121Q3DQ3E!t,'!sz/121p-0p-0!yx$!s%~!s%+g00bNS3Fg00bnS3Gg00cZS3Hg00dFS3I!sI%doS3J!s1%eX!s-%f9!#WQ&3Kg00fWS3L!s@%g@S3MQ!s%~!s%?g00g_S3N!xN%OO1S3PO1S3QO1S3R!s<%SO1S3TO1S3U!s7%VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_O1S3`O1S3aO1S3bO1S3cO1S3dO1S3e!sx%fO1S3g!s2%hO1S3iO1S3jO1S3kO1S3lO1S3mO1S3nO1S3o!sP%pO1S3qO2S3rO3S3sQ!wF$Q!vw$Q3_O2S3t!s:1^O2S3uQ!wc$Q3K!s='OO2S3vO3S3wO3O3O3S3xQ3H!sb'!t#2cO2S3y!s:1bO2S3z!t#4WO2S3{!sz%O3g00h>S3|Q!y>'hjS3}!s1%iSS3~!yz$ZO2S40!sh'MQ!wc$2S41O3S42!tE'}Q1@Q!sM,NO2S43O3S44!tg1!xV%qO1S45O1S46O2S47!sJ045O2S48!s:'!vQ+!uB2]O2O3!t'1XO2S49!s:1QO2S4:!to-vO3S4;!uz'!v&-j<S4<O2O2O2Q3FQ3G!w97!tS2pO2S4=O3S4>!tE1\O2!s71[O2S4?!sm:VO2O3S4@Q!x_'O3O3Q!w`'Q!vc+!v4,r!t+1dO2S4A!t+4zO3S4B!sQ1aO2S4C!sQ4tO3S4D!s='{!sZ1PO2S4EQ4!tt$F!vZ3Q!vU%!vS3!v1,z!s8'CQ4@!uS'H!uA3!u6+!u$,{!tA$!v,3!x:%!z]&8O2S4GQ!zM%H!sH04GQ!zB%I!t#'!v]'49Q!{m,Q!xd<!us%oO2S4J!vO4!sC%m!zD5gO2S4!sG+fO2S4LO!x@<L!t#:eO2S4MO3!ux+!w+;MQ4AO3S4N!t+7J!ti1nO2S4O!s:1hO2S4P!tT34KO3S4Q!wF-!tP6!tBA!t7+4?!x5/!u=9!tG,8!vn3i!|Y+4P!sN-1!sx+!v&,=!sO-!s/%Q!sr1YO2Q49O!yi4!#4w'!#4^446O1!~',!~g'4M!u/33y!u/+!~F<Z!yD-4EQ!#454!zL9!#8K,!{%,!}y'4DQ!}I'!uF-!sV+!{b+!#6c03TO2S4RQ4:!tG<|!s`:jO2S4S!uX34PO3S4T!sQ1`O2S4U!v'4uO3S4V!sQ1SO2Q44!v$4!u|1!#5g=!w02lO2S4W!ya,!sE2UO2S4X!wR,:Q!#5,-!zb2!tD+W!u%1k!zW,!v,'!uw+!ul+!u^+4X!s/'R!sm1R!sm,:!uy2!t_0g00jhQ3GO1!sI7O3g00kH!sF$g00khS4Y!sz$!s+9g00lFS4ZQ1@fOO2fSg00ldS4[Q1@O1O4f8Q!sC%GO2O4f4!sh1!s@$SO2fCQ!sX,<!s>&KO2O4O4f2!tJ7!sH$QO2fA!s`-:!s>&I!t:$6!sR0EO2f>!s2&M!t$%O4f1!uN;!sP&PO2f@!t0-9!s>&H!t0$5!sR0DO2f=!s2&L!u2&3!t$<RO2fB!t$-;!s>&J!t$$7!sR0FO2f?!s2&N!u2'O4g00mB!sf$g00m`S4\g00nDS4]!s;'noS4^g00oNS4_Q4_g00onS4`g010NS4aQ!sQ&Q4^Q!sG$Q!sB$12S4b!sB7fUO6g011VS4c!sb:2:S4d!y/$12eS4eQ1@Q1U!$D5$4fO2S4gg013HS4hg013oS4iQ1@Q3CO2O4g014RS4jO7O7g0152S4kQ4_O1Q4\!t>7!s=:g015TS4l!sY9!u08Q!u'$Q!t[%!#>K$mg0168S4n!s<'CO2S4oO4Q!to$6S4pQ!tm+!s{@!u{$2hO2S4qQ4ng016_S4r!vD%7BS4s!sM$m!sP&13Q2iO1O2O3!s8,1!#UJ$!$:{$4tO1S4uO2S4vO3!t`'8Q!vLXQ!u>Q1!#V{'!tZ&wO1S4xO2S4yQ4nQ!uN$Q!uI3UQ4f!uI1UQ!u<%zO2S4{!u<~!u<93Q4u!#KG$|!u+=3!u+7!s]&}!u%f!z`]ZO2S4~!u0$!zP-50!x8R4z!uC$51!uz4~!x]-7!zK43Q!xe$52!se%3!v&f!t~@og017eS54Q4~!t8&S55!t9,a!szWQ4h!uI':O2S56!t$&!s^A56Q!tU/!ui^!wtJg018L!u$$rQ!z~0!x&&7Q4~O3!y/'!$2Y&O3!xA?!x#'8O3Q56!x+e!z7Q28O2S59!to=6O2S5:!}+/2h!u#%;!tz~!tz852O2S5<!tz<27O2S5=!tz+2iO2S5>!tuf!{Em3?O2S5?!{EI?!{E~!{E7Q4q!v{<4wO2S5@O3Q5?!vp~!vpU13Q!$Pj$S5A!vuIA!vu~!vu9!vo$57!~w&2E!~r@4tO2S5BO3Q5A!w0~!w0VUQ2f!w0%C!w0IC!w0~!w09!vi$58!#7-%!#5':5O2S5DO3Q5C!w$~!w$U2gO2S5E!v{IE!v{~!v{9|!#@%?!#n:$5FO3Q5E!zw~!zwX4x!tl%G!vzIG!vz~!vz9y!vz=3!vz+HO3Q5G!#6}~!#6}V!vz'I!vzII!#6}~!#6}<4yQ4|!~s?4O2S5JO3Q5I!w$O!vGE57!v7+!sr_!#9;$1!u<&hQ4q!s}g53!#L$/!sra7!ue$1!ueh}!tfQ!{,Wm!ve$|!t1+!#Y_8VO6!v6c;!w&n>!srm!|#,qO3S5K!v,$g!t$h!#Lp$VO2S5L!s}$y!s}h!#;l$fO2S5M!z&$9!vrh!up%!|o%<Q5M!~^+!s}a<!upn{!xenv!sr:a!yY[5J!#RR,!$2qN!$2QDS5NO2S5O!#7`/!tC%HQ5OO3S5PQ5F!wx-a!zm\nO2!yk$F!sr_5DQ4nQ5B!t^`!#9-$D!sj`!vC%FQ5B!#8~$5@!vAfv!vA&P!tifPQ5@O3S5Q!sx$L!sxf=!y$&R!tr2!wv@Q!~[-RQ5:!#>;+!s$38!s$ig018o!t`,`O2g019Qf0f2g01:Cg01:]S5Sg01;=S5TO2Q1?Q!s6%]f0f2O2Q5TO3dg01<I!w]$Cf1O3O4i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x!$ld$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__x8!s4$<i2=4__x9!s4$=i2>5__x10!s5$>i2?!s5$!t\%?i2@!s5$!t]%@i2A!s5$!t^%Ai2B!s5$!t_%Bi2C!s5$!t`%Ci2D!s5$!ta%Di2E!s5$!tb%Ei2F!s5$!tc%Fi2G!s5$!td%Gi2H5__x2!td%Hi2I!s5$!td%Ii2J!s5$!td%Ji2K!s5$!td%Ki2L!s5$!td%Li2M!s5$!td%Mi2N!s5$!td%Ni2O!s5$!td%Oi2P!s5$!td%Pi2Q!s5$!td%Qi2R5__x3!td%Ri2S!s5$!td%Si2T!s5$!td%Ti2U!s5$!td%Ui2V!s5$!td%Vi2W!s5$!td%Wi2X4__p!sp%Xi2Y4__p!so%Y!$@H~!$@H5Q10fSQ11f?!#t2$2Q38g01<hS5U!$B/$S5V!$I=$f:!$Kg'fTO2S5Wf;!$KW,!sM+?Q1JQ5Wf=!sC7F!sC&G!$L9-uQ!t;,X!sO&J!$VY'fTO2fK!sV/!$V5+fTO2Q2yfT!$V30!sl'Q2mQ1JfK!$U3$!#gC'!t%,NO2fU!tv/X!tv/!sJ%?O2fIO2S5Y!sM5DQ!s<-!tf/WO2S5ZQ2yfW!ti9fC!t0,@O2fX!uW:X!uW%X!uW:1JfQQ2E!uJ/AO2fY!st:YO2S5[Q2yfY!vP;lfV!vM&!sw'BO2fZ!sw:Z!tm%Z!u[:S!sl,CO2f[!sl:!$cP$f[!sl:!$at+fDO2f\!sl:\!sl%\!vI>fW!uO/EO2f!$bg-5[!sp$Jf[fXO2fN!#8S$1@f!$j$$Q11f\f]O2S5!%Bb%f\!$[2$5]!tT'8f\O2fnO2Q5]Q5]!sv&YfU!u-%!s6$V!vT$5\!sC&\!xR$!tD$]!}8$5\!sc'!%4V'JfTQ5!t^$JQ1JfU!s3$S5^fVO!%BM,nf!%1b&!tk$WfX!sB%5Z!sH'JfV!uQ$YO!%+L'vQ5^!s4,JQ5^!y<%_!%2X/JfZ!tB&`!sV&1Q5_!sV$`!xE$!%$W51!$OI'!s+~!s+~!s+<125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Yf0Q1|Q3Af5f<fCfJfPfeflfsfzp+01Bp+01IfQfI!$dL'p,1nfB!$`t'fWf^!$Wm-OQ1MQ1EQ1Hf;f4!$[M'fXf_fffmftf{p+01Cp+01Jf3f:fAfHfOfUfVf]fdfjfkfqfrfxfyp+01@p+01Ap+01Gp+01Hp+01Np+01Op+01Pp+01Qp+01Tp+01Vp+01Wp+01Xp+01Yp+01Zp+01[p+01\p+01`p+01ap+01bp+01cp+01dOyi2Z7__arithpB212Zi2[7__sat65!s7$[i2\!s7&6!s7$\i2]3H64!s3$]i2^3r11!s3$^i2_3q!s3&_i2`3H63!s3$`i2a3H62!s3$ai2b3H6!sM%bi2c3H60!s3$ci2d3H59!s3$di2e3r1!s@%ei2f3q!s3&fi2g3H58!s3$gi2h3H57!s3$hi2i3H5!tw%ii2j3H5!u=%ji2k3H5!u+%ki2l2r!t5%li2m2q!s2%mi2n3H5!u&%ni2o3H5!u&%oi2p3H5!u&%pi2q3H5!t[%qi2r3H4!sg%ri2s2r!tg%si2t2q!s2%ti2u3H4!s3%ui2v3H4!u$%vi2w3H4!u$%wi2x3H4!u$%xi2y3H4!u$%yi2z2r!sY%zi2{2q!s2%{i2|3H4!u$%|i2}3H4!u$%}i2~3H4!u$%~i303H4!u$$30i313H3!u$$31i322r!tM$32i332q!s2%3i343H3!u$$34i353H3!tA$35i363H3!sM%6i373H3!u$$37i383H3!u$$38i392r!s?%9i3:2q!s2%:i3;3H3!u$$3;i3<3H3!u$$3<i3=3H3!u$$3=i3>3H3!u$%>i3?3H2!u$%?i3@2r!t3%@i3A2q!s2%Ai3B3H2!u$%Bi3C3H2!u$%Ci3D3H2!u$%Di3E3H2!t[%Ei3F3H2!sg%Fi3G2r!tg%Gi3H2q!s2%Hi3I3H2!s3%Ii3J3H2!u$%Ji3K3H2!u$%Ki3L3H2!u$%Li3M3H1!u$%Mi3N2r!sY%Ni3O2q!s2%Oi3P3H1!u$%Pi3Q3H1!u$%Qi3R3H1!u$%Ri3S3H1!u$%Si3T3H1!u$%Ti3U2r!tM%Ui3V2q!s2%Vi3W3H1!u$%Wi3X3H1!tA%Xi3Y3H!}Y%3Yi3Z3H!|c%3Zi3[2H!u#%[i3\2r!s>%\i3]2q!s2%]i3^2H!t~%^i3_2H!t}%_i3`2H!t|%`i3a2H!t{%ai3b2H!tz%bi3c1r!s1$ci3d1q!s1$di3e2H!tw%ei3f2H!tv%fi3g2H!tu%gi3h2H!tP%hi3i1H!s1$ii3j2N0pB013ji3k3FIT!s3$ki3l3RS5!s3$li3m3RS4!s3$mi3n3RS3!s3$ni3o3RS2!s3$oi3p3RS1!s3$pi3q3RZ!s@%qi3r3RZ!s@%ri3s2M8!s2$si3t2R!s2%ti3u2G!s2%ui3v2G7!s2$vi3w2G6!s2$wi3x2G!td%xi3y2G!tc%yi3z2G!tb%zi3{2G!tG%{i3|2G!tF%|i3}2AL!s2$}i3~2!u,&~i402!u+%4!%A@7QQ1SQ1T!%>d>!%QU$2qQ2rQ1!%CK<!%C@-!%C&6Q2b!#AR913j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$p!s+$q!s+$r!s+$s!s+$t!s+$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB1140efsfofkfgfcf_f[fWfSfOfKfGfFfBfAf=f9f5f1f0p,!y[$,2N0OFQ1yg01=ES5aQ1OO1O6Q2IQ5a!$r?+!s9$GQ5aQ2F!s3$1q!sF$p!s3%m!s3$!$xb&!s9$xg01?;S5bQ1H!se%CQ5bQ1E!sE%jQ2?O1S5cQ5b!s1$O6!#G@+5cQ!%U/1!%a`$!%N='u!%Jg%!%SV,e!y<$l!s+$mf1f0O2n200100001012!s/$0!|R%i!s+$n!sLHo!sLHp!sL+1!sL52!sL'q!s+$r!sx?!sR+s!s+$t!tLHu!sLHv!sL'1!sL?w!u@?!sL+x!sLHy!sLHz!sLH{!sLH|!sLH}!sLH~!sLG40!xhCo").
Qed.
End Chunk.
End CANSEC1.
