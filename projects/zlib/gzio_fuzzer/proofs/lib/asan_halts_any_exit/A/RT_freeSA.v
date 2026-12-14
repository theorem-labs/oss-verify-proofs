(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/A/RT_freeSA.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_defs D_kit R_sizeclass R_cache_defs R_prim_defs
  R_thread R_m2s R_leaves R_poison R_setshadow R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc
  RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep RT_malstate RT_freelift RT_geo0 RT_fkit RT_freestate RT_freeA
  RT_freeS RT_drain_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RT_freeSA () := KReplay.lz_vm "#%L@C99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1A7RT_geo0:geo_of_ART!swi6!sw$k!ssefkit6fk_prbI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2ltK!s]+7Numbers7BinNums1Z01!tpa8RT_state5l_PRB!ssj3lay!uH>e!sB<3add!ue@2!sD=8positive!sKI1!sKG3!v/j7l_ACEIL!sueiface8SEGTOP_A!tmj4l_SB!w[=pow!t7a6Layout@K_HIGH_SHADOW_hi!u5ks_mb!srlmsz!{mks_n!~R82or00!vqh?K_LOW!vp'lo!}wl_T!#3_lDNB!ssmSS!ssb;R_glue_defs3ru8!{^=div!wkbShadow3SHB!soh4shad!yh9eq00I!#68>!#9Y<6modu!yQc6RT_sep9geo_gran!#:T,!{_21!u729Datatypes4prod00K!sFA1C4!u?&5Lists4List2In!s]=list02!zAmPA!{6nTCX!|xnTV!ssmFSB!vrB1K!zJ;!#?}j>startup!yj%s!s|j8!st$!#Cec<RT_drain_kit6dk_map!{C<3nat!}Y/!sE26option00!{D79nth_errorK!sfC1I!xnjsecst!#:Db!#;Q,ecC!yC73not!t2a!#H3-map!{fkapart!wu,!wT%7ListDef6Forall00C!x]<fst!sC=sndK!y?@2!sEA1!vQi8fk_aceil!#7S;!#64j9layou!}%e!sw+7regs_wf!suj6sec!stm5f!ti$!#<_;of_na!y5=6length!vHkSEC_MA!#9\j8sec_nresI!#8j@!#3@j5pg_dn!ssnu!#3%j2aw!#5%75proj!#@47=!#3=$_f!s,$!sH7<!#88'_!#@`3!#V-,1!#F3<mul!sC<Bdiv_le_lower_bound!sR<>pow_pos_nonneg!#EL74True!#E0=:pow!sf&!uc+9micromega9SatDivModCZ_mod!sP&!t?+!sW4:ZM!s1';!t8%!x'$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!|C=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool!#JC>!sF$1!t@A=!t@0C!y7<4find!yt@2!yVF8!w-I3!wxE2!#D-C2!skE5!sIE3!}eCdiv!}e1K!w6@!}e03!v,D5Psatz!uB8!s{;2!s{K6!s{N1!xi@3!#8L78eq_ind_r!#5l;7mod_mul!yPF7!yPI1!#7D75Fals!#7E>8mul_comm!#;W`!#UQ%7mod8_of!#Oz9x01!vN86!vN%!#=&dfreeA:shad_add8'!wF=add_mod!#Gjh<fk_!tC$mono!u<j7!sw$l!suqhi!~VE7!#j3<1N02!vq=div_pos!#Fq<divid!#lg<:mod_!sJ%!#]v9x!{/>!tM$mo!#@[<=mod_pos!#A&$!#9R;:comparison!#9X=!sL/2K!#AN<!#Nc_3Lib9LiaTuning9zify_done!#3;E6!#5aJ4!y#>3Pol!#p2>1Z03I45stdpp9bitvector;definitions2bv00!#W4`<R_depot_defs5!s1$!#Jv`3Lib5Frame5munch!|oj4W_A1!tfjw!#3Nb3Lib6ImageA5aseg!#^sa!#jM-5qhdr3!tkc4Step8rw_cellsI!vUcCells4cell00K!ssn5!#4{<to!#Tn0!#[c1repeatC!|+@7Z_to_b!#mwa!|/09!s1%re!#R?j6DEP_BK!tqn7hash_of!syn4d_h!#g>j3d!vZc!ti08!s1%!#^2ldep_in!yJb!#d^'kv_reg!ssi<ris_of_wholeC:!sy_9!#6T%SA5SegAS6ss_ris!s{q5ss_fa!szq;ss!#D8$!vtd8RT_trans9reg_avoid!yYj2pr!x_i9kv_pchunk!vcq7ss_slot!s|q<!wa'slot!#p0i4ck!#cmm4r_st!yLj<!w_%!yOg!x]/s!x]v!|B+app!t$q9ss_sec!#rpg!vt%s!vtl<!tz&!xh$:ARTc_intr!#OViS6free_s!vnucons!#|sf!vn$Areg_rep!s4%por!{eb6RT_rep8ART_prim!stiprim!#B1h!u]$Dpclass!uno!#>]+ca_ini!suk2ca!vah9ART_cache!#9pnlas!#>QuT!$=Qa<R!u`%!#Fk$pc_addr!#TaE5!sJF!#N6c!#Po$=disjoint_fro!|3i9!uj%!|4d!yG0hunk!suh6p!srns!srm9!#9E$!#3bl@!#>5%!#3^m!#9E%s_nthK!#3]h!$2w%!$-@a!#W<-4shdr!sudsizeclass6needed!swm7rz!s3$!}vc3Mem5wr_at!vZm3lc!$,>j6s_quar!xFna!xFb!#5K+3stk!wEg8bytes!wHp5farun!svod!svd!$JM%7us!s-$!$,C<sub!#|wA2!#Uctge!#p#la_disj!y{iB!#cY&!#7$+!#bnn1!#IFtmap_lo!#~&5;ZifyClasses;rew_iff_rev!sQB5mkrel!#{]8!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappC!wkh:!xi%!#87b!z\'ame;wr_at_w!#yOh!zR$=lch!#>^j!yg,<ss_stk!txg!#Gg/;img_hull!#zZG4!}|j!#81&!vF-!#XAu!}1&!#8Ea!t$%lift:farun_lenZ!{6i8!{6%!#;1`!su4!$GI`!su,;!su%!wr$!$M=<app!$Rm7app_nil_!#d:i;!$+1&le2!yB{!$icf!#JD$s!#JD2!$0d:sym!#3$j:sec_rep_f!#\+k!sx'!#\+p7ART_sec!y/i6kv!sse!#@<'4IZ_A!#B,timg!s{q8ss!$_U$!vci9dsjb_all'!yQj8sec_lits!~z77!$Mr$b!ydesep4dsjb!u+jBquar!#d^z!#Nwd!wt'7kv!#Omq7qcacheT!sxm:i_q_global!s{rcmutex!#Xxi!#sg$4!xTh6ART!$]6mrt!ssm7live!sun!|6$!sul9budge!uee!$+G/3d_n!sun5d_to!#lej8rt_coun!svk6p_ab!$%Gf!z8%bat!#]Hk2ql!spl!uWk6q!#FR$!stjQMAX_L!stpGI3!$:7$4base5NoDup!$o/-!$:k03!$u&45Peano2le!$%sk7qen!$5~m5qe!$xzc!#D~&dep!#lQnfs!#>Au6ART!#Hhc!#>?&5kv!#I\l7fs!#C0$!v]jia!v]{ia!v]m!src!v],ia!v]oD!#g5$!vav:ART_!#h;%!veh9kv!svh!tn&=vi!}/%!#_si!#?A$rtA_all!trj7ART_vis".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Lemma ss_stk_wmono : forall (m m' : mem) lo hi, stk asegs m lo hi -> wmono asegs m m' -> img_hull_hi <= lo -> stk asegs m' lo hi.
Proof.
  intros m m' lo hi (H1 & H2 & H) WM Hi. split; [lia|]. split; [lia|]. intros x Hx.
  pose proof (proj1 (H x Hx)) as X. pose proof (WM (wa x) X) as X'. split; [exact X'|].
  unfold mrd. unfold wview in X'. destruct (m' (wa x)) as [b|] eqn:E; [exists b; reflexivity|].
  exfalso. apply X'. rewrite find_segment_above; [reflexivity| rewrite wa_unsigned by lia; lia|].
  rewrite wa_unsigned by lia. apply (forallb_mono_top asegs img_hull_hi); [lia | exact asegs_top].
Qed.

Lemma map_upd' : forall {X Y} (f : X -> Y) (l : list X) i x, map f (upd l i x) = upd (map f l) i (f x).
Proof. intros X Y f l. induction l as [|y l IH]; intros [|i] x; cbn; [reflexivity | reflexivity | reflexivity | f_equal; apply IH]. Qed.

Lemma upd_nth_id : forall {X} (l : list X) i x, nth_error l i = Some x -> upd l i x = l.
Proof. intros X l. induction l as [|y l IH]; intros [|i] x H; cbn in *; try discriminate; [injection H as ->; reflexivity | f_equal; exact (IH i x H)]. Qed.

Lemma sec_rep_fs : forall Σ k s D' (m : mem), nth_error (sec Σ) k = Some s -> sec_rep Σ m -> sec_rep (free_s Σ k s D') m.
Proof.
  intros Σ k s D' m Hk H. unfold sec_rep, free_s in *. cbn [sec sec_nres lay] in *. rewrite upd_length.
  rewrite map_upd'. rewrite (upd_nth_id (map (fun s0 => Z_to_bv 64 (s_mb s0)) (sec Σ)) k (Z_to_bv 64 (s_mb s))) by (rewrite nth_error_map, Hk; reflexivity).
  exact H.
Qed.

Section SegAS.
Variables (Σ : rtsA) (m : mem) (k : nat) (s : secst) (usp : Z).
Hypothesis HA : ART_A Σ m.
Hypothesis Hk : nth_error (sec Σ) k = Some s.
Hypothesis Hq : s_quar s = false.
Hypothesis Hsp : l_ACEIL (lay Σ) + 0x10000 <= usp.
#[local] Notation L := (lay Σ).
#[local] Notation T := (l_T (lay Σ)).
#[local] Notation SB := (l_SB (lay Σ)).
#[local] Notation PRB := (l_PRB (lay Σ)).
#[local] Notation DNB := (l_DNB (lay Σ)).
#[local] Notation SSB := (l_SSB (lay Σ)).
#[local] Notation MB := (s_mb s).
#[local] Notation MSZ := (smsz (s_n s)).
#[local] Notation n := (s_n s).
#[local] Notation M := (s_mb s + 6128).
#[local] Notation W := (W_A1 (l_T (lay Σ)) (l_DNB (lay Σ)) (l_SSB (lay Σ)) (s_mb s + 6128) (s_n s) usp).
#[local] Notation TZ := [(l_T (lay Σ) + 2824, l_T (lay Σ) + 2840)].

Let HG : geo_ok Σ := geo_of_ART Σ m HA.

Lemma ss_geo :
  0 < PRB /\ SEGTOP_A <= PRB /\ K_HIGH_SHADOW_hi <= PRB /\ PRB + 0x2000011000 <= l_ACEIL L /\ PRB <= SB /\ SB + 2 ^ 37 + 4096 <= PRB + 0x2000011000
  /\ 0 < MB /\ MB + MSZ <= l_ACEIL L /\ (MB + MSZ <= 0x10000 \/ SEGTOP_A <= MB)
  /\ (MB + MSZ <= K_LOW_SHADOW_lo \/ K_HIGH_SHADOW_hi <= MB) /\ (MB + MSZ <= PRB \/ PRB + 0x2000011000 <= MB)
  /\ (MB + MSZ <= T \/ T + 4096 <= MB) /\ (MB + MSZ <= DNB \/ DNB + 0x100000 <= MB) /\ (MB + MSZ <= SSB \/ SSB + 0x800000 <= MB)
  /\ 64513 <= n /\ 6144 + ru8 n <= MSZ /\ n <= ru8 n /\ 8 <= ru8 n /\ 0 <= ru8 n / 8
  /\ SHB <= shad MB /\ shad MB <= shad (M + 16) /\ shad (M + 16) + ru8 n / 8 <= shad (MB + MSZ) /\ shad (MB + MSZ) <= 2 ^ 44 + SHB
  /\ 0 < T /\ T + 4096 <= l_ACEIL L /\ 0 < DNB /\ SEGTOP_A <= DNB /\ DNB + 2 ^ 20 <= l_ACEIL L /\ 0 < SSB /\ SEGTOP_A <= SSB
  /\ SSB + 2 ^ 23 <= l_ACEIL L /\ 2 ^ 44 + SHB <= l_ACEIL L /\ l_ACEIL L <= 2 ^ 47 /\ M mod 16 = 0.
Proof.
  ltac2:(KReplay.run1z (kr_t_RT_freeSA ()) [] "#'j7p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000p,2Σp,1mp,2HAO3g001AS1!s>%O1g002N!s2$f0O2g003[S11g0046S12g004RS13g0050g006=S14!s`&O1S15O2S16Q!sW$7HS17g007dS18Q15g008AS19g008_S1:Q!s%Cg009DS1;!s:-;Q!s^F!s%;g009iS1<!ty%=O1S1>O1S1?O1!s$%S1@O1S1A!s4'BO1S1CO1S1D!s7%E!sP,F!s1'!s$?S1GO2S1Hg00:NQ!vH0IO2S1JQ11Q!vC$;]S1KQ!v^%L!s<%!vQ%<m!s^1MO2S1N!sE$8!s%$Mg00>9S1OQ19!u^$!uV&P!s6$!vO%;Q!ue%Q!sA%RO1S1SO2S1TO2!sM$!u`$UO2Q1HO2S1VO2S1WO2S1XO2S1YO2!ta$6Q1Y!s/'1Q!tv'g00>VS1Z!u4&[!s<$!uP%N!s+$V!s+$2Q!yM$?lS1\p,1sO1O2S1]!ub'8Q!s='g00A8S1^g00BDS1_!sS&1S1`O2S1aQ!vZ%b!y|%COS1c!sh$a!u@$EO1S1dO2S1e!s<$K!s~+O2O2S1f!t?$!sX&g00CiS1gO2!s6$Z!sR2h!sR/!uU$!s1$H!sM2i!sy2E>!wy1j!s^&8Q1jQ1UO2S1k!si2l!si2FI!si1m!si,m!u]$FO1S1nO2S1o!sq2p!sq2GV!sq1q!sq,q!yI'!s%%!{9&S1rO1S1sO2S1t!t'2u!wu'9!}BC;!s%1!zS&v!t1'wO!|?:xQ!x`+2S1y!y5-9!t>@!tD+!t8&z!s,%{!t27|g00HcQ!yq/}O2Q!yv%~!tA'!sD&Q1}O2S20!up->O1S2!s?'2!s?'3g00J1S23Q1}Q21O2S24O2S25!|5+JNS26g00KWS27!vx,1S28O2S29!sp&28Q2!~=+!sK&!uu4;!s%7!~\+2:O1S2;O1S2<O1S2=!uq&2>!u~-2?O2S2@!t%$?O1S2AO2S2BO1S2CO2S2D!wC,2CQ!uC%E!ti$aO1S2FO2S2G!u&'F!t|$OQ!#3~%!ts$2;!t6%HO1S2IO2S2JQ26O2S2KO2S2L!~v+Q1jO2S2M!t?'k!~B%2N!sH-mO2S2O!sH'K!s7&P!y7-m!tN4!u|$QO1S2RO1S2SO2S2TO2!t+&U!t+-qO2S2V!t+-!s7$W!t+-q!t+,!vr%XO2S2Y!st+Z!v$'K!s7&[!sc'I!s`-=O1S2\O2S2]O2S2^g00LaS2_g00M;S2`g00MYS2aQ2@Q!wV%bQ13O3S2cO2S2dO2S2eO2S2fO2!s$]S2gf0!#7v,JQ1XQ!s:%!s1$1!#8+$W!s:&!s1$1!#7v$V!s:&NQ1Vg00N9S2h!#?90Q15Q1Gg00OHS2iQ!uR$ObQ2`Q2`O2S2jg00PBS2k!s9%!sU%O4S2lQ2lO3g00PbS2mQ2jQ2lg00Q9S2n!s4$!sX&g00QY!#5'-Q1sO4S2oQ!sN1!#6m%4S2pQ!sh4Rf!sh1dO4S2q!sN5T3!sN1!sv$r!sN5U@!#6e/2s!#4_H!#@b-!s/'2HO1!s$GS2tO4S2u!um4mQ1nO4S2v!s@4q!vI&wg00VMS2xQ2jO1S2yO3S2zO3S2{O3S2|O3S2}O3S2~O3S30O3S31!wa$VmS32!wa%O2O3Q!wn-WG!ux033O3eO6g00X]S34!sB,!x_&3!yh$6Q11Q2_!tn$a!s@$UO2!{X%35!zZ'!#:n'HQ!#=B$[O2S36!s<-dO2Q1LO2S37O2S38O2S39O2S3:!zm&6Q3:Q11Q35Q39!s:%!s1%!t1%38!{e+38!sN$6Q37!sN&6Q37g00Ym!#G=$Rp,1kp,1sp,2HkO!tt%!#@V$b!s+$!#?I$!#>{$!#>Z$l!#@:$[?S3;!wQ&!{}$[^S3<!wI%3=g00\@S3>Q2jQ33f2!w6$\^S3?!x2/f1f0O4!wB$!#={&f2!#=i&f2f1O2!#=J/pB1000i202gnpB1120i211b!s1$1i221j!s1$2S3@!ty$!#5e$`O2S3AQ3;g00]@S3BQ2_Q3<Q3BO1Q3>Q3Bg00^OS3C!xC&f1O3Q3?Q3Bf0O2O3S3Dg00_ZS3E!sa$;f2p,1kO3O1S3F!#B3,\f2O1!#?y+!s5$Q1^Q1_!s?$1S3G!uH8!uN'32s'!u8$3i242k!s2%4S3HO2S3IO2S3JO2S3KO2S3!y7$MO2S3NO2S3O!#FU%]Q3O!xm&!s1$!x8%3N!s:&!s1$!xF%3M!s:&!s1$!xT%3L!s:&!s1$!xb%3K!s:&!s1$!xp%3J!s:&!s1$11Q3@Q3I!yy&!s1$11Q3AQ3H!s:&AQ3Hg00`3!z5%s!z57y!z;8g00a@S3P!#>|,!#6e+3Q!t7$!sC12sQ2tO4S3R!se%bMS3S!z5$j!sQ2g00bn!zI&!~v$Tg00cK!s8/UO4i251gpB0125Q3!~'$!#<J$~Q11Q20Q3;Q3BQ3DQ3F!tY3!xq&3GO4!xX/!xR%!xL'WO2S3XO2S3YO2S3ZO2S3!~s$\O2S3]O2S3^O2S3_!xQ&yQ3_!wE&!s1$!xe&^!xe,^!xe']!xe,]!xe'\!xe,\!v\$QQ3[!wm&!s1$11Q3RQ3Z!s:&!s1$11Q3VQ3Y!s:&!s1$!uz%3!#<[&!s1$!v0&!#<[%!s1$fZg00chS3`Q!s%1g00dGS3a!|$%bO1S3cO1S3d!s7%e!#8J$Q32Q3=Q!#3Q&Q3eO3O2O4Q1pf[!so$eO1S3f!#8^$!sT4f!sT'ug00df!#=t$+01[!vk%2[Q2^!s1-!u-&!s1%!#>J3jQ1Ug00f5S3gQ2_!#8|$Q2p!#92+pQ31O3Q!sE,o!sE30O3Q2i!sE'p!sE22~O3Q!#:3%pO2O3O3!sd0!#9~$Q!#9y0jQ1U!#9y$!#EL$!#9y+j!#9y-h!sB$!~]%c!#Eq&!#P=,jO2O2!sA-d!sA&K!sA&O2S3iO2S3jO2S3k!vI&MQ3k!y5$hQ3j!y5&!s1$!t;%3i!sN&!s1%!vq4!xQ%!vl/v!ug,v!vl6!sE10!sE0p!sE2!vl%!sE+q!sE3}!sE0r!sE3|!sE0u!sE3{!x80v!sE3z!x8,v!x8'!s$'!u8-!x@8mQ1n!x@&O!x@1m!x@/!#Sp$7Q1o!#Hu$3m!xK-o!xK0m!x-%n!sD-dO2Q2PO2S3oO2S3pO2S3qO2S3r!wy&OQ3r!xI$lQ3q!xI&!s1$11Q3mQ3p!s:&!s1$11Q3nQ3o!s:&!s1%!x]4!}Z%!x]/w!v+,w!x]6!sE1!x]4!sE0!x]5!sE1!x]4!sE1!x]4!sE1{!sE0v!sE3z!x|0w!sE3y!x|,w!x|3!uY0!x~8qQ1s!x~&V!x~1q!x~/s!x~'t!x~&t!x~-t!x~0q!x~%u!sD-!x~$WO2S3vO2S3wO2S3xO2S3y!x~&VQ3y!xV$sQ3x!xV&!s1$11Q3tQ3w!s:&!s1$11Q3uQ3v!s:&uQ3vp+02OQ!#et'!#=4$fO!#H80z!s=%g`S3{!sO0hoS3|!s8&g00j=S3}!s^'2S3~O2S40!t<&zQ40!tP$!si+3~!sA&!s8/11Q!sy+Q!st+!sO&!s?61!#XJ%kJg00kjQ3BQ!#Dc'O2!te$lJO2S4!sQ%c!wn%g00mYS42!sl+!x_$!x0$!s;-9Q1DO1O3S43O2S44!tk$E!#H%$niS45!#F-%!t>'Q2x!s8$O3O1Q43!#??$S46!s^$S!ti$B!tT$!y$%xQ1_f0!#Et'!s2$!#O<3r!#NN,47!#8]$1!zI2\!s`%^!sv'1S48!zY%3P!sD'48!#C$&!s>4!#B{%Q!#Bp0f1!sz+!tL$Q3TQ3UO4!#BT,!#UE&i261s!s>$6S49!wF-3S4!#M+$;!#Bp&!#I_4!sU,f3!#IZ'1O2O3S4;Q4;Q!#IX'5f4!vx$!tm%4!tm+4!tm$1\f3!s9+3!vP$!#Cg2000i272s2pB1127i282s1!s2$8i292k!s>%9i2:2k!s>%:!w~,!~m&!#T@+oIQ27!ve&O1O1g010V!#_@&!v{'O2!tX%g011c!v5+!vJ%!vG/O2S4<O2S4=O2S4>O2S4?Q2gf1Q41Q4?Q11Q44Q4>!{o%!s1%11Q46Q4=!s:&!s1$11Q4:Q4<!s:&:Q4<g012mQ4:!u;&3Bf0!tH/Q49f1O1!v=';1x!up$;S4@!s:%Q4@Q4:!s2%g013HQ3BQ!xU1f1p,1sg013!}71!#Jq1O6Q49!#HX&!s%%y!{a%!s;&47O2S4AO2S4B!{M6!#I;'O3S4C!sG$!#K3$RQ3VO2O2S4DO2S4E!ut&!|{%yQ4AQ!s:$!u:%!#Hs$!s:%11Q4CQ4D!sW&!sz$!#L]$!#7u+!tE+UO2S4F!#7~$4!#bw$!#M&$hQ1fO2S4HO2S4IO2S4J!sz%!~`'K!#I{$4J!t?$GQ4IQ!s:$!s1%!so%4H!s:%!s1%!s}'!s:&!s1%Dg014KS4LQ17Q21g014fS4MQ21Q23!z5$_!#fL,vO1S4NO2S4O!#gU$4PO2S4QO2!uS,4Q!sA$!uJ$g015CQ!sS$!sf$<!{9$5oS4RQ1PQ1SO2S4S!#Tp&!sr$T!x+$3!sB$!s?'T!#SH0S4U!sK'!sY$Vg016WS4Wg0173S4X!t&%f!{|%!zA$<2Ha!|0$<S4YQ4VQ4W!si'!t'/!sF$ZQ!tl%2\O2S4[Q!ta+2\!ta+2]!ta3\!s|&!tL%2\!tL,!tF']!tF0!sh0!sF$^!tF'!x]$_!tF-I!tF,J!tF3`!tF1I!tF5a!tF1J!tF3bg017WS4c!zV3d!vA'!#Wp'S4e!s:'U!#9Y%3Q4FO2S4f!te1gQ2xg018HS4hO1Q45Q4h!xk$94S4iQ2`!s3%RS4j!s3':0S4kg01:TS4l!s;';?S4mg01;^S4nQ4ng01<>S4og01<^S4pQ2`g01=IS4qQ2`Q13O2S4rg01=lS4sQ!s<%!zi%tO4g01>SS4uO7g01?3Q!t6&Q4oO2S4vg01?US4wf0f2Q32g01@GS4xg01@gS4yO2S4zQ2_Q!s9$AGf0f2O2Q4yO3dg01B3!tP%f1O3S4{O4S4|i2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?!xT'!t~$}f0i2@7__arith!sG$@S4~i2A7__sat10!s:$Ai2B!s7&1!s7$Bi2C!s7&2!s7$Ci2D!s7&3!s7$Di2E!s7&4!s7$Ei2F!s7&5!s7$Fi2G!s7&6!s7$GQ4SQ4UQ4YQ4ZQ4[Q4\Q4]Q4^Q4_Q4`Q4aQ4bQ4dQ4g!w8$xQ!xf2BRS50Q2`f1O2S51Q!xf,C0S52!wQ,mQ!xW$Q4oQ4k!s=9pQ2`!xI&1xO2S53g01CTS54g01D;S55!sA$<O2S56O4Q4uO7S57g01D^S58Q4nO1!t'@g01E@S59!t6$t!t9'!#4o$O2S5:O3Q!t;$EcS5;Q2`Q56!sL&4NO2O3!tC&O8Q4vQ4|!xm%!xa%!xX%i2H4__x1!}[$H!t,$7Q1xf0O2S5<Q17Q!#7'$!tC+Q18f1!t+%!}v/Hf0!#7I'p+0!~<%212@!y2%!y#%!xt%!xi%!x^%!xS%!xH%O5!tJ$!t7%Q4PO2!xZGg01FFS5=!#8+$!~k,O!s1+!{+$5>!s?'P!#4h0!yB-!s%%nQ4hg01G7g01GcS5?Q2`Q3aO2S5@g01HLS5Ag01I8S5B!w8$@Q!sJ&dO2S5CO3g01IaS5DO2O2!z@'O3!zB-JMS5E!sb$!s+/!zT$3O2S5Ff3Q!#4K%O4S5Gf3!sD&2O2S5HO4f1!sF,!{$'Q!z{W5:Q54Q!z[+Q!zS'!srX3!sr$!{Z%>O2S5I!s}g4rQ4s!s}'zO2!|V+JQ!|QGQ4t!te$!|R'56!{|-O8!|$=!{x%i2I4__x2!s4$Ii2J4__x!#Fc$J!yK,!zv,f0!z6&xf3!#;t&!xC%KQ17Q21!|^%f3!#kU2!|Z/!s+$I!s+$J!|f-!#;^+4Pf9p+02Lp+02mO6!|ySi2K!#6T%7!s7$Ki2L1H!s1$Lg01JkS5L!vN$MQ4P!|e%2`!#B9'f0!#B8+i2M1z!v,$Mg01KI!sV%!#7KN!#7H0!{>'!#7>,KjS5M!yNVtg01LNS5NQ4r!x`'6!x\;!uS'!#S6$S5Og01M5S5P!w^%f!#;&$@S5Q!w+MO3Q4Qg01MR!v1$PO2O6!#QZ$2!#E~,!$-p&5R!tI&SO2S5TeQ5T!sQ&5S!#X`%2Q5Sg01N4!#AX-!w2Ic!t6,!#F3'}O2S5VQ!#5q'5RO2S5W!#Aw/5X!wnI!}zG!#:]%UO2S5Y!~y'4vQ!#@w%4zQ4{O4!wb6!#HM%!s_$Z!wQ'!wNM!s+$Kf?g01OAS5[!}n'!wH$1UQ4M!{8&!#Qt%M!~'$AO1S5\Q32!{o&5\!sJ%2O4O5!#MZ5!v{%]!#Yf$!wZK!sc1^Q4e!wU-]O2S5_!wU1`Q5UQ!w[,!#@p3Q5!wYJ!#>m11|O2S5aO3S5bQ5N!sE'!sK12?O2S5cO3!s6'AO2S5dO3S5e!x>/!#6L;!w=-8f0!tC&f!$6n$f0!t-&g!s~&hO3!#?A+!$7W+5i!xnYi2N!#5J%8!s7$N!tX+!|\-!t_$jQ2BO3g01O[S5k!ux$j!u0,27!#]%$8Q28Q23Q1|!x+&lO2S5m!yZ'g01P7S5n!t'/f1!ye&13O2S5oO4Q2Bf0!#7f%L!t/'CQ5mO3Q!#7%$18Q27Q5jO1Q24!#7-/Ef0!zo+!z-G5^Q!yU25=!u4,p!~t'!uy$q!zE-l!#OQ15rQ!z6_e!yu$b!yFR5hQ5f!y#'Q!xr0!xlH!xa%i2O!xr&9!s7$Oi2P!s7%2!#3\$P!v{'BQ5jO3Q!xm%2B!w=/!wY%!xs$24!#3;,!xI%2EO2Q5j!xD/7Q18Q5j!#6o%sO1S5tQ5n!s9%!xU&2a!sK$]!s/$!wZ'uO2!#<k0f0!#8r%v!tB&!y:&3!tn-a!|Z%!sc,13!tq+5oQ5]f1O6Q2a!{;$1O2g01QI!zd/!#=VJ!yf6pQ5rQ!#;i%!w]N!wR%!wG%O4O6f2O4O6!w7,5t!}E$QjQ5sQ1a!tlT5=!#;D+wQ!#;9$25!{;1x!u:02!#J,'!{M3!#Hz$Hf1Q5FO4S5y!#HN`!#6_$a!#F^&:!#OA'zO!#Gu-;!s>+{!#Gz2!t-GbQ!sv+!#7x&5{!#P+E!}<%!#Fz$!#Fr68Q1|f1O2!#K_$|!s:'8f!#6I$!$5t$8f!#Fm2!#Fa5`Q1}!zC+p+02:!#>H%@!y]Yi2Q!~7&!#W3$Qi2R!s7&!#QO$RO3Q17Q5tQ2F!{k$S=!#H-,!ywSwQ!yW6!#5x<!#Lv]!#VF+}!#LnIr!#OI/S5~!x^C!xL$2Q13f0O2S60!#8W$f1O2S61!#UJ2!wy,38!#UJ/!wsN!wh%!w]%i2S!wn&!#[j$SO2Q29g01TL!~YX!w`8!#UC/Q5AQ!#Ty%!#Tv$cO2S62!s:1bO2Q5@O3O3Q5D!#U,6Q!#U$:4O2S63!#U$-f2!s2-!#Txj!#RE%!#Sy&S64!#T{`!#3-'zO3S65!#4:,=O2S6!#V0g66!#]T$U[S67Q!#_2+PO2S68g01V>S6!$Nx$O3S6:!tBJ!|$K!uL%!s}+!#Ue$!#5cNi2T4__x!#y-$TQ!yp/17!#U<%!#5j$f1f2O2S6;f3O2S6<Q17f4Q2]O2Q!#Uo$18f4f5O2S6=!#lC3!#Uw@!s+$Tf0Q1}Q1I!$=]$!}J%fBfLp+020p+039O8!}S-!}MT!}B%i2U!}S&!#7C$UO2Q2Lg01V\!#<P$!}V1!#L[-!}b-!#68~!#687t!#5X06>!yX,!#5cH!x;$0O2S6?Q!#5Y4}fC!#5P/!vuT!vj%i2V!v{&!#ir$V!vkf4~!t`_!tU%O4Q25!{=&3EQ5vO1S6@!#y?-!$Lj&!#vh$W=S6Af2!{P%B!#B>%6CQ6A!{l%!s],3!#>_$3O3S6D!sO'EQ6DQ6Af3f4!{m'g01W]f2f1f0O3S6Ff1n20010!s#$12!s-%0!#st,1i2W1!#vg$W!u0&6@Q6C!x$-!$%;$W!#:a,!#YB3!z}Y!#XvA!#]aV5YQ!#]\O1U!vs&GQ!#]W2!xw_i2X!z_&!#LI$XfGO4Q6A!t>$!#wB'g01XA!#5_&!t]%!#B5'Mf0!#Ze$6HO3S6!#6E$MQ2cf0!wj$I!#L?%4Mf!#xK$!sk,2aQ!#Up%!#L?-!xJ+11Q6CQ6EQ6B!yv,4!#7#$!sU$1000Q6Ff0!yQC!yL4E!yL98Q4Mf2!tt&?O2Q2A!yUZ!yO~d!yOQ2A!yO&J!yOpQ!#_Z2!vZ$3!vZ-!#_i$A!#_i-!v~'9Q1@O1S6KO!s3$2>O1S6L!#r{2!w3S!#^wc9Q!#AV%YO3Q5cO3Q5N!s<'!sH1!#@c$6KO2!#^w'6L!s3$5d!#NB'!#^vLQ6H!vR'!vC&0!t'$!s{$!vb+!#::$f=O1!x,eO4!#NJ%L!#?A+0O6i2Y2Eq!to$Yi2Z1!s1%Zf1f0O2!|t0112;000i2[2G!#;o$[!sv&2cQ4L!$zs&7!$f6K!s%%!$f<-!$ss5!s$7S6M!${r$6N!tAX!$r\:!s%>C!tdE!s$AS6O!u&&!$q$$!$}v4!$\s-cQ!$|l$6M!#7:,O2S6Q!sE'!$}F'!udP!upAw!u=E!s$5S6R!#GF$6O!tz2S!tz$!$f?+Q!$|I%!${J$!$_`$!$]f&!#p2$11Q!$x<$!$wq$!$v?$!$uy$!$uC$!$Vj%!vU$!$tz'6M!$tz$6!#py$U!s+$V!sC-qO2S6UQ2fO2S6VO2S6WO2S6XO2S6YO2S6ZO2S6[O2S6\O2S6]O2S6^O2S6_O2S6`O2S6aO2S6bO2S6cO2S6dO2S6eO2S6!s{$gO2S6hO2S6iO2S6jO2S6kO2S6lO2S6!tk$nO2S6oO2S6pO2S6q!#5R[!#@6$4c!$u8'6r!#fc%2@!$%e+!s?$s!s4'!u/$t!#KI-S6u!#Hy^!#N\,5}!#HLBS6vQ2`Q60!#W7%1O2S6w!#HO-S6xf0Q15p+03_!#HU/!#5>S!s+$Xi2\!#@t%!#{b$\i2]!s7&!#MX$]Q4LQ6NQ6q!wM`6rQ!vga!#Lb@!#9^$MO2!#Lj1y!wD+6y!#LjI6M!#Lj$z!s3&1!$1p4!wE$W!wEg!w:%!w/-PQ6p!w/kg01X[S6{!#k%'6|Q3EQ5OO1S6}!#<Q&|!#<F$Q21Q5lO2Q5u!#<B%!{c$~g01Y<S70!#jI%32g01Ycg01ZIO2S71Q4}eS72O3S7!$vg$!#pU$u!$+=$5u!#y=%S74g01ZoS75g01[KS76!te+77eS78Q77Q6{!#i1'79Q!tr,}!tr,24O2Q5R!tr-7:Q70!#T?%!tW%;Q11Q5W!tO$R!tO+<Q75Q76!t0,=eS7>Q7=Q6{!#3&'7?Q3EQ6JO!#OV'@!tJ'AQ23!sN'O2Q2b!tR/@Q70!sC%Q7!$u3&2AO2eO3S7AQ11Q6tQ12Q2b!sf&S7B!t^&!tI+CeS7DQ7C!u}$!#Ne+O2S7E!td$G!td+!sE,!tj$1UQ23!sZ1O2Q4F!tp/F!vD$!#Od,71Q5Z!tn$GQ11Q4fQ12Q4F!sd&S7H!vN'!tY1IeS7JQ7I!tt0!vo%K!wy-!to1!$K_%!sU/O2Q5]!to/L!to0!x;+M!x;$_!x;$]!x;+N!tk3!tP%OeS7PQ7O!#3jWg01\_S7Q!#K@U!$#E1GO2S7RO3S7SQ54!#4M&RO2S7T!#G%'!#5#EO!#5#27U!#aGO7U!#`qD!u#$!#A_$8f0!u2&VQ!#@<+f0O2S7WO2Q6w!s8&!wI$X!#;m-!#5s1Qp+03nO!#iK$@Q6Pei2^3H!$FH%^i2_3H!$Ff%_i2`3H!$G+%`i2a3H!$GJ%ai2b2H!#zZ$bi2c2H!#:1$ci2d2H!#:N$di2e2H!#TP$ei2f2H!#\=$fi2g2H!#I?$gi2h2H!tI%hi2i2H!tH%ii2j2H!tG%ji2k2H!tF%k!s+$L!s+$!#7~i1JQ6o!#</o!#wS?!$AE+7Y!#<G_!z~%5z!z>+Z!yr,Z!#gcH!t|&17Q7Vf!%&_'f1!z$&[f!#v&7f0Q1I!yc&[!y^'!wXpNQ6n!wX~hO1Q!wCb56!wC2\!wC,\!wCIS7]!wF+f0!wE&!#bw$!w:5S7^f0Q1M!w=&S!w=xVQ6m!w=~!w=g!$7s0!#qb$68Q69Q1RO1!#ul$Y!$#G/zQ7R!#X''S7_!wn,_!|3S!$8+&!%RP$UO2Q7[!|C'!|F&!s@+18f2!|U&`!|S;5Q1Mp+03R!x<x]Q6l!x<l6vQ!#LM$!#=j%p+03=!#H4v1bQ6k!zCs!#775!$/T`!#y}%!$/%&S7a!ym,a!$-D]!~f%S7b!#=]$cQ6<!yQ5!s+$J!#7+%`!wY09!$-&/!#LgjQQ6j!y`m|Q6~Q73Q74Q!#Jx$79Q7:Q7;Q7<Q!#Ik$7?Q7@Q7AQ7BQ!#HE$7EQ7FQ7GQ7HQ!#Fa$7KQ7LQ7MQ7NQ!#E-+!x[Z!#E/V!xr%!#E+%dO2S7d!#Dn&6yO7S7e!$#y_!$04%!yy,f!yy,e!#~\P!y{-cQ17Q7b!%$C$6z!#~4%!#E9&!#v%$7g!%42'6Mf2!$U65!zI65!zI3D!#E=$!#Cy$@Q6Qe!s0$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$!sV%!$fg$g!s+$!$f1$!$Ah$j!s+$!#D=u6SQ6i!{T~!{T~!{T~!{T&!#M9+7UO7S7h!{IC!zt/h!ztd6RO2Q7W!zt/7g!s<&X!zdX@!zd2S!zd~!zdo1iQ6h!zd~!zd~!zdb7a!#DQG{Q7R!#D6%!#TP&O7S7i!zoOi!zo^7!z\%`f0!#YE$!zn,f4O2S7j!#6q%4Q1G!$E6$!z~X<!z~11i!z~~!z~plQ6g!z~~!z~u!#U';!s+$63!$AB15FO4S7k!{K~!{K$!#L['!{K/l!#?_e!$AN'S7m!{x,l!{xQ!s+$!$?51!|%'!#M7$UO2!|0&!#pe$!|&$n!sL$!|0-U!|0I!s+$T!|6&j!|938!|9%!$my%Q1l!|9~!|9ppQ6f!|9~!|9~!|9+!{o~!{o&!#HV%nO2S7o!{z6p!#8GC!{M-p!{Msn!{M+!{C5n!{CVm!{C22I!{C2p!{C~!{CpuQ6e!{C~!{C~!{C~!{C:sO2S7q!{C6r!{COr!{Css!{C>s!{CVq!{C3H!{C2u!{C~!{CpyQ6d!$&y~!$&yD5!#tA,7!#suF!%5A$1x!$&:6!%5+,\!#a2w~Q6c!#hO~!#hOkaQ56!}>&!#lq+s!|r,s!#h%V|f0O!$Q6$5|!#gW8`Q1}p+02@!#gWv20Q6b!wDl7]Q!#nq$}!yN0<!u0x2Q6a!|v~!|vF!$Z$,6>!|vG6?Q!$Z'$!|v6}fF!|mw25Q6`!#4=~!#4=E~!#4=+!$]GJ!$l+$!$]D424f>!vEx9Q6_!{nt28Q26f!}oyDQ6^!#pAu!s%%!$mo1C!s/%g01]C!s-&l!s-%^M!%G?&62O3!$mzM!#S=%f2Q5F!#SB$!$n?95O2S7tf4!#So,5!s29O!$nAC!#RxY54Q5a!#d2&!#Sla54Q4t!sr3!tOG!$|8'>O1O2S7u!#D9&8O8!tc`5z!%5H,6Q7u!$U++!ub`t!u,-Q!%F7'!szC!%FV,7\!$o:T!#F7$i2l4__x5!s4$lQ!{D2!%2=,f6!#E{0!$;3$f!$~5%5O2!$|U$2!s2$!#WT%!&NK$!$oV$!#F_1!#FkC!s+$lf0Q5l!$~p-Q2CQ28f1fCfF!#|S$9!#38uGQ6]!#38{!#3;;Q6!$yqT!~{'6!~h06O2f6!~M/f2!sF&7t!s?21!so23Q63!#3#F!|7A!$m]$RO2S7v!#~I/!|7`65Q5NQ7v!}'s2QO2S7w!#4fi!%Q;+v!~&57a!}`[!}X%i2m4__x6!s4$mQ!yr517f5!$q3,6;f6!}P+6!}P+6!#z^%=!~53!}QM!s+$mf0Q5t!}W1FQ24Q2CfAfB!}Z':!}ZvLQ6\!#L{~!#L{e6!$5~+!$6I-2HO1O3S7xQ5z!$69,!$T_+7y!#M6Qf0Q18Q2J!$/D$z!$;1%!s:&!#V^0!#MG-26Q2Ff?!#BSwMQ6[!#]Ol!$5u&jp+020!#FUwNQ6Z!#Sc~!#Sck6!#o<+!#Sc+{!yS,{!#ScTf!$wT$!$Ez0!#ml%!#Sq8I!wR%1h!ySxOQ6Y!ySump+01c!ySw6TQ6X!#e}~!#e}p!zUT!$Uo_7oO3S7|Q54Q!$7i0!#F_C}!#<yfz!#<q26yO8S7}!#<rJ!|6'!$U~,nO2S7~!$83,6w!%7D%6Mf3!#<?9!|M05!zL&ep+022!$031T!#f>~!#f>m2UQ6W!{\[!%~x$SO2!%~u,!&%x+2!&%x1!%~r0S!%~r2!%~o0!&%W1!#7E~!#7E-!{I%!z-5!|4I!#>_/!$N&'!sv-!#7|R7~!#7u/2T!#7uA!zN$]!#7uri2n!$pb%!#Nf$ni2o!s7%3!$\`$o!y`$VQ6V!#8?tqp+01R!#8?wUQ2!$#[~!$#[t!$0k=!#\O,G!%K/P!#8f`qO3S80!#8f~!#8f=!#OU4!#8a$!$Ay^!#8l$sO2S81!#8l07nQ7n!#8o%4!#N0Nf0Q1m!#xE$p+01Tp+01a!#9',!$g1$@Q6U!#9'~!#9'nZQ2e!#9'`X!#9'/X!#9'+Y!#9'>X!#9'@Y!#9'~!#9'<!{f%!#9'g<!#9'e81!#9'0Y!#9'A!zS$L!#9'r!s+$n!s+$!#8m$[Q2d!#NZ~!#NZj7x!#{?582!xD+82!#{?U2J!#{?'17Q7z!wW?26p+025!#NSw^Q2!$#d1!w?-!wW/!#uu{!#YdE!%ZC'S83!w=,3!#vJHf0!%Y`$17f1!&F-2H!w#$p+024!#?7t!#h8s!#>+=5G!%bA/!$v;,3!#s#~!#s#,!#4l$!#eP$:O2S84Q5c!#pYi!t0%d!sr4~!#r[d6!%M9/S85!suC!%e0a!#@6$84!uB385!#giT!y1,!#;5$!#8+$?O2O2Q!%=Y&f!$9=1!#r@%!&`g%!#gh$4!$9|$!s@%4!%S8,!#@ZJ!#gO-bf2f=!#gI&7!|bqO4!s$cQ2gei2p4HM!&J0%pi2q3Q!&JN%qi2r3Q!&Jl%ri2s3Q!%'h%si2t3Q!%'h%ti2u3Q!%'h%ui2v3Q!%'h%vi2w3MB!%']$wi2x2U!&>:$xi2y2U!%V\$y!%M:11012!s/$00i2z1!ut%zi2{2_!x]%{i2|2G!#wt$|i2}2G!%hB$}!so=!sF$Li2~2G!%SY$~!sR+1!sR9!s+$[!sLCi302G!u=$30!sRC!srE13Hn!v>$31i323Hn!t$%2!uNC!sF'1!t$62!t$$33_H!t$%3i343HSF!s3$4!s`?!tb%53_H!tU%5!u7E63_H!s3$36!v~H{!sLA35i372HS!s2$7!u|C!tF20!tFH0!vP;83GS!yy$38!t#1!vI=93GS!yt$39!utg2Li3:3GS!wD%:!sS?!u%%;3GD!u%%;p!wJHi3<3GD!u%%<!u%k=3GD!u%%=!u%C!tt%i3>3GT!tT%>!tTk?3GT!tT%?!vWE@2X!|'%@i3A2X!s^%A!y:EB2QSpB213Bi3C2QD!s2$Ci3D3_H4!sk$Di3E2Y9!s2$E!zYCi3F2Y!z+%F!sREG2YG!sR$G!v+EH3_H!w#%H!{,C!sL$3!sLH5!wsG!~hi2Li3I2Y!w`%I!x@EJ2Q!w;%Ji3K2Q!vs%K!vsEL2Q7!sR$!#7TEM2Q6!sR$M!sREN2Q!}P%N!vxCi3O2Q!yS%O!s~EP2Q!xF%P!sREQ2Q!{L%Q!sRER2Q!w2%R!w2C!sL$3i3S3P!#<u$3S!ySQ1!yS~!y#,T2P!tl%Ti3U2P!vS%U!v#EV2P!vS%V!sREW2P!vS%W!xSEX2P!s2$3X!u2EY3HG!s3$3Yo").
Qed.

Ltac geoS := pose proof ss_geo as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17 & K18 & K19
  & K20 & K21 & K22 & K23 & K24 & K25 & K26 & K27 & K28 & K29 & K30 & K31 & K32 & K33 & K34);
  pose proof (sa_disj Σ m HA) as (T5 & T4 & D4 & S4 & ATP & ATD & ATS & APD & APS).
Ltac ssdj := unfold fa, RIS_of in *; unfold SEGTOP_A, SHB, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, rb, kUserCap, kFaCap, apart in *; lia.
Ltac ssw7 t1 t2 t3 t4 t5 t6 t7 := unfold W_A1; cbn [disjoint_from];
  split; [t1|]; split; [t2|]; split; [t3|]; split; [t4|]; split; [t5|]; split; [t6|]; split; [t7 | exact I].

Lemma ss_img : forall a k', 0x10000 <= a -> a + k' <= SEGTOP_A -> disjoint_from IZ_A a k' -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros a k' H1 H2 HZ. geoS. cbn [IZ_A disjoint_from] in HZ. destruct HZ as [HZ _].
  ssw7 ltac:(clear - H1 H2 T5; ssdj) ltac:(clear - HZ; ssdj) ltac:(clear - H2 K27; ssdj) ltac:(clear - H2 K30; ssdj)
       ltac:(clear - H1 H2 K9 K16 K18; ssdj) ltac:(clear - H2 K20 K21; ssdj) ltac:(clear - H2 K32 Hsp; ssdj).
Qed.

Lemma ss_Tz : forall a k', T <= a -> a + k' <= T + 4096 -> disjoint_from TZ a k' -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros a k' H1 H2 HZ. geoS. cbn [disjoint_from] in HZ. destruct HZ as [HZ _].
  ssw7 ltac:(clear - HZ; ssdj) ltac:(clear - H1 H2 T5; ssdj) ltac:(clear - H1 H2 ATD; ssdj) ltac:(clear - H1 H2 ATS; ssdj)
       ltac:(clear - H1 H2 K12 K16 K18; ssdj) ltac:(clear - H1 H2 T4 K20 K21 K22 K23; ssdj) ltac:(clear - H2 K25 Hsp; ssdj).
Qed.

Lemma ss_grant : forall j b gn a k', nth_error (startup_grants L) j = Some (b, gn) -> (j = 1 \/ j = 3 \/ j = 4 \/ j = 5)%nat ->
  b <= a -> a + k' <= b + gn -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros j b gn a k' Hj Hjr H1 H2. geoS. pose proof (geo_grant Σ m HA b gn (nth_error_In _ _ Hj)) as (B1 & B2 & B3 & B4 & B5).
  assert (Hj2 : j <> 2%nat) by (clear - Hjr; lia). assert (Hj6 : j <> 6%nat) by (clear - Hjr; lia). assert (Hj7 : j <> 7%nat) by (clear - Hjr; lia).
  pose proof (sa_apart Σ m HA j 2 (b, gn) (T, 4096) Hj2 Hj eq_refl) as HT1.
  pose proof (sa_apart Σ m HA j 6 (b, gn) (DNB, 0x100000) Hj6 Hj eq_refl) as HT3. pose proof (sa_apart Σ m HA j 7 (b, gn) (SSB, 0x800000) Hj7 Hj eq_refl) as HT4.
  pose proof (dk_map Σ HG k s Hk) as (_ & _ & _ & _ & _ & _ & Q7 & _). pose proof (Q7 j b gn Hj) as HM.
  cbn [fst snd] in HT1, HT3, HT4.
  ssw7 ltac:(clear - H1 H2 HT1; ssdj) ltac:(clear - H1 H2 B1 B5; ssdj) ltac:(clear - H1 H2 HT3; ssdj) ltac:(clear - H1 H2 HT4; ssdj)
       ltac:(clear - H1 H2 HM K16 K18; ssdj) ltac:(clear - H1 H2 B1 B4 K20 K21 K22 K23; ssdj) ltac:(clear - H2 B3 Hsp; ssdj).
Qed.

Lemma ss_ris : forall a k', RIS_of SB <= a -> a + k' <= RIS_of SB + 4096 -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros a k' H1 H2. geoS.
  ssw7 ltac:(clear - H1 H2 ATP K5 K6; ssdj) ltac:(clear - H1 K2 K5; ssdj) ltac:(clear - H1 H2 APD K5 K6; ssdj) ltac:(clear - H1 H2 APS K5 K6; ssdj)
       ltac:(clear - H1 H2 K11 K5 K6 K16 K18; ssdj) ltac:(clear - H1 K3 K5 K20 K21 K22 K23; ssdj) ltac:(clear - H2 K4 K6 Hsp; ssdj).
Qed.

Lemma ss_fa : forall c' a k', 1 <= c' <= 31 -> fa SB c' <= a -> a + k' <= fa SB c' + kFaCap -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros c' a k' Hc' H1 H2. geoS.
  ssw7 ltac:(clear - Hc' H1 H2 ATP K5 K6; ssdj) ltac:(clear - Hc' H1 K2 K5; ssdj) ltac:(clear - Hc' H1 H2 APD K5 K6; ssdj)
       ltac:(clear - Hc' H1 H2 APS K5 K6; ssdj) ltac:(clear - Hc' H1 H2 K11 K5 K6 K16 K18; ssdj)
       ltac:(clear - Hc' H1 K3 K5 K20 K21 K22 K23; ssdj) ltac:(clear - Hc' H2 K4 K6 Hsp; ssdj).
Qed.

Lemma ss_slot : forall c' i' st a k', 1 <= c' <= 31 -> nth_error (r_st (pr Σ c')) i' = Some st -> ~ In (c', i') ([] : list (Z * nat)) ->
  p_abeg SB c' i' <= a -> a + k' <= p_abeg SB c' i' + ClassSize c' -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros c' i' st a k' Hc' Hn' _ H1 H2. geoS.
  pose proof (fk_slot Σ HG c' i' _ Hc' Hn') as (Z1 & Z2 & Z3 & Z4).
  assert (Z5 : PRB <= p_abeg SB c' i' /\ p_abeg SB c' i' + ClassSize c' <= PRB + 0x2000011000) by (clear - Hc' Z1 Z2 Z3 K5 K6; unfold rb, kUserCap in *; lia).
  destruct Z5 as (Z5 & Z6).
  ssw7 ltac:(clear - H1 H2 ATP Z5 Z6; ssdj) ltac:(clear - H1 K2 Z5; ssdj) ltac:(clear - H1 H2 APD Z5 Z6; ssdj) ltac:(clear - H1 H2 APS Z5 Z6; ssdj)
       ltac:(clear - H1 H2 K11 Z5 Z6 K16 K18; ssdj) ltac:(clear - H1 K3 Z5 K20 K21 K22 K23; ssdj) ltac:(clear - H2 K4 Z6 Hsp; ssdj).
Qed.

Lemma ss_shad_off : forall lo hi, 0 <= lo -> hi <= 2 ^ 47 -> (hi <= MB \/ MB + MSZ <= lo) ->
  shad hi <= shad (M + 16) \/ shad (M + 16) + ru8 n / 8 <= shad lo.
Proof using HA Hk.
  intros lo hi H0 H47 Hoff. geoS. destruct Hoff as [Ho|Ho].
  - left. pose proof (fk_shad_mono hi MB Ho). lia.
  - right. pose proof (fk_shad_mono (MB + MSZ) lo Ho). lia.
Qed.

Lemma ss_shad_slot : forall c' i' st a k', 1 <= c' <= 31 -> nth_error (r_st (pr Σ c')) i' = Some st -> ~ In (c', i') ([] : list (Z * nat)) ->
  shad (p_abeg SB c' i') <= a -> a + k' <= shad (p_abeg SB c' i' + ClassSize c') -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros c' i' st a k' Hc' Hn' _ H1 H2. geoS.
  pose proof (fk_slot Σ HG c' i' _ Hc' Hn') as (Z1 & Z2 & Z3 & Z4).
  assert (Z5 : PRB <= p_abeg SB c' i' /\ p_abeg SB c' i' + ClassSize c' <= PRB + 0x2000011000) by (clear - Hc' Z1 Z2 Z3 K5 K6; unfold rb, kUserCap in *; lia).
  destruct Z5 as (Z5 & Z6).
  pose proof (ss_shad_off (p_abeg SB c' i') (p_abeg SB c' i' + ClassSize c') ltac:(clear - Z5 K1; lia) ltac:(clear - Z6 K4 K33; lia)
                ltac:(clear - K11 Z5 Z6; ssdj)) as Ysh.
  pose proof (shad_lo (p_abeg SB c' i') ltac:(clear - Z5 K1; lia)) as Q1.
  pose proof (shad_hi (p_abeg SB c' i' + ClassSize c') ltac:(clear - Z6 K4 K33; lia)) as Q2.
  ssw7 ltac:(clear - H1 H2 T4 Q1 Q2; ssdj) ltac:(clear - H1 Q1; ssdj) ltac:(clear - H1 H2 D4 Q1 Q2; ssdj) ltac:(clear - H1 H2 S4 Q1 Q2; ssdj)
       ltac:(clear - H1 H2 K10 K7 K16 K18 Q1 Q2; ssdj) ltac:(clear - H1 H2 Ysh; ssdj) ltac:(clear - H2 Q2 K32 Hsp; ssdj).
Qed.

Lemma ss_shad_reg : forall c' a k', 1 <= c' <= 31 -> shad (rb SB c' + ClassSize c' * Z.of_nat (length (r_st (pr Σ c')))) <= a ->
  a + k' <= shad (rb SB c' + 2 ^ 32) -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros c' a k' Hc' H1 H2. geoS.
  assert (Hau : 0 <= ClassSize c' * Z.of_nat (length (r_st (pr Σ c'))) <= kUserCap) by exact (dk_auser Σ HG c' Hc').
  pose proof (ss_shad_off (rb SB c' + ClassSize c' * Z.of_nat (length (r_st (pr Σ c')))) (rb SB c' + 2 ^ 32)
                ltac:(clear - Hc' Hau K1 K5; unfold rb in *; lia) ltac:(clear - Hc' K4 K5 K6 K33; unfold rb in *; lia)
                ltac:(clear - K11 Hc' Hau K5 K6; ssdj)) as Ysh.
  pose proof (shad_lo (rb SB c' + ClassSize c' * Z.of_nat (length (r_st (pr Σ c')))) ltac:(clear - Hc' Hau K1 K5; unfold rb in *; lia)) as Q1.
  pose proof (shad_hi (rb SB c' + 2 ^ 32) ltac:(clear - Hc' K4 K5 K6 K33; unfold rb in *; lia)) as Q2.
  ssw7 ltac:(clear - H1 H2 T4 Q1 Q2; ssdj) ltac:(clear - H1 Q1; ssdj) ltac:(clear - H1 H2 D4 Q1 Q2; ssdj) ltac:(clear - H1 H2 S4 Q1 Q2; ssdj)
       ltac:(clear - H1 H2 K10 K7 K16 K18 Q1 Q2; ssdj) ltac:(clear - H1 H2 Ysh; ssdj) ltac:(clear - H2 Q2 K32 Hsp; ssdj).
Qed.

Lemma ss_shad_app : forall lo hi a k', 0 <= lo -> hi <= 2 ^ 47 -> (hi <= PRB \/ PRB + 0x2000011000 <= lo) ->
  (forall k'' s', nth_error (sec Σ) k'' = Some s' -> In k'' [k] -> hi <= s_mb s' \/ s_mb s' + smsz (s_n s') <= lo) ->
  shad lo <= a -> a + k' <= shad hi -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros lo hi a k' H0 H47 Hoff HDS H1 H2. geoS.
  pose proof (ss_shad_off lo hi H0 H47 (HDS k s Hk (or_introl eq_refl))) as Ysh.
  pose proof (shad_lo lo H0) as Q1. pose proof (shad_hi hi H47) as Q2.
  ssw7 ltac:(clear - H1 H2 T4 Q1 Q2; ssdj) ltac:(clear - H1 Q1; ssdj) ltac:(clear - H1 H2 D4 Q1 Q2; ssdj) ltac:(clear - H1 H2 S4 Q1 Q2; ssdj)
       ltac:(clear - H1 H2 K10 K7 K16 K18 Q1 Q2; ssdj) ltac:(clear - H1 H2 Ysh; ssdj) ltac:(clear - H2 Q2 K32 Hsp; ssdj).
Qed.

Lemma ss_secmap : forall k' s' a k'', nth_error (sec Σ) k' = Some s' -> ~ In k' [k] -> s_mb s' <= a -> a + k'' <= s_mb s' + smsz (s_n s') ->
  disjoint_from W a k''.
Proof using HA Hk Hsp.
  intros k' s' a k'' Hk' HDk H1 H2. geoS.
  pose proof (dk_map Σ HG k' s' Hk') as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9).
  assert (Hne : k <> k') by (intros ->; exact (HDk (or_introl eq_refl))).
  pose proof (Q9 k s Hk Hne) as AP. pose proof (Q7 6%nat DNB 0x100000 eq_refl) as QD. pose proof (Q7 7%nat SSB 0x800000 eq_refl) as QS.
  ssw7 ltac:(clear - H1 H2 Q6; ssdj) ltac:(clear - H1 H2 Q3; ssdj) ltac:(clear - H1 H2 QD; ssdj) ltac:(clear - H1 H2 QS; ssdj)
       ltac:(clear - H1 H2 AP K16 K18; ssdj) ltac:(clear - H1 H2 Q4 Q1 K20 K21 K22 K23; ssdj) ltac:(clear - H2 Q2 Hsp; ssdj).
Qed.

Lemma ss_stack : forall a k', usp <= a -> a + k' <= USTACK_TOP -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros a k' H1 H2. geoS.
  ssw7 ltac:(clear - H1 K25 Hsp; ssdj) ltac:(clear - H1 K32 Hsp; ssdj) ltac:(clear - H1 K28 Hsp; ssdj) ltac:(clear - H1 K31 Hsp; ssdj)
       ltac:(clear - H1 K8 K16 K18 Hsp; ssdj) ltac:(clear - H1 K22 K23 K32 Hsp; ssdj) ltac:(clear - H1; ssdj).
Qed.

Lemma ss_client : forall x, aclient (live_remove (s_ubeg s) (live Σ)) (frames Σ) usp x -> outside W x.
Proof using HA Hk Hsp.
  intros x Hx. apply (kv_client Σ W [] [k] IZ_A usp HG ss_img ss_grant ss_slot ss_shad_app ss_secmap ss_stack
                        (dsjb_all IZ_A CLIENT_STATIC ltac:(vm_compute; reflexivity)) (live_remove (s_ubeg s) (live Σ))); [|exact Hx].
  intros p' n' Hin. apply live_remove_In in Hin as (Hin & Hne). cbn [fst] in Hne.
  pose proof (ART_wf Σ m HA) as (_ & _ & HV & _). destruct HV as (_ & _ & V3 & _).
  destruct (V3 p' n' Hin) as [(c' & i' & Hc' & Hn' & ->)|(t & Ht & Htq & Htn & ->)].
  + left. exists c', i'. split; [exact Hc'|]. split; [exact Hn'|]. split; [reflexivity | intros []].
  + right. destruct (In_nth_error _ _ Ht) as (k' & Hk'). exists k', t. split; [exact Hk'|]. split; [exact Htq|]. split; [exact Htn|].
    split; [reflexivity|]. intros [E|[]]. subst k'. rewrite Hk in Hk'. injection Hk' as <-. exact (Hne eq_refl).
Qed.

Lemma ss_consts : forall (m' : mem), munch W m m' -> wmono asegs m m' -> consts_rep L m'.
Proof using HA Hk Hsp.
  intros m' MU WM. apply (consts_rep_frame L m m' (ART_consts Σ m HA)); [|exact WM].
  intros a Ha. apply MU. destruct (Z.eq_dec (bv_unsigned a) (T + 0xc60)) as [E|NE].
  + apply (disjoint_outside W (T + 0xc60) 1); [|lia]. apply ss_Tz; [lia | lia|]. cbn. split; [lia | exact I].
  + apply (kv_consts Σ W TZ IZ_A ss_img ss_Tz ss_grant); [apply dsjb_all; vm_compute; reflexivity | cbn; split; [lia | exact I] | exact Ha | exact NE].
Qed.

Lemma ss_map_lo : forall a k', MB <= a -> a + k' <= M -> 0 <= k' -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros a k' H1 H2 H3. geoS.
  ssw7 ltac:(clear - H1 H2 K12 K16 K18; ssdj) ltac:(clear - H1 H2 K9 K16 K18; ssdj) ltac:(clear - H1 H2 K13 K16 K18; ssdj)
       ltac:(clear - H1 H2 K14 K16 K18; ssdj) ltac:(clear - H2; ssdj) ltac:(clear - H1 H2 K10 K7 K16 K18 K20 K21 K22 K23; ssdj)
       ltac:(clear - H2 K8 K16 K18 Hsp; ssdj).
Qed.

Lemma ss_shmap_lo : forall a k', shad MB <= a -> a + k' <= shad (M + 16) -> 0 <= k' -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros a k' H1 H2 H3. geoS.
  ssw7 ltac:(clear - H1 H2 T4 K19 K20 K21 K22 K23; ssdj) ltac:(clear - H1 K20; ssdj) ltac:(clear - H1 H2 D4 K19 K20 K21 K22 K23; ssdj)
       ltac:(clear - H1 H2 S4 K19 K20 K21 K22 K23; ssdj) ltac:(clear - H1 H2 K10 K7 K16 K18 K19 K20 K21 K22 K23; ssdj) ltac:(clear - H2; ssdj)
       ltac:(clear - H2 K19 K21 K22 K23 K32 Hsp; ssdj).
Qed.

Lemma ss_shmap_hi : forall a k', shad (M + 16) + ru8 n / 8 <= a -> a + k' <= shad (MB + MSZ) -> 0 <= k' -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros a k' H1 H2 H3. geoS.
  ssw7 ltac:(clear - H1 H2 T4 K20 K21 K22 K23 K19; ssdj) ltac:(clear - H1 K20 K21 K19; ssdj) ltac:(clear - H1 H2 D4 K20 K21 K22 K23 K19; ssdj)
       ltac:(clear - H1 H2 S4 K20 K21 K22 K23 K19; ssdj) ltac:(clear - H1 H2 K10 K7 K16 K18 K20 K21 K22 K23 K19; ssdj) ltac:(clear - H1; ssdj)
       ltac:(clear - H2 K22 K23 K32 Hsp; ssdj).
Qed.

Theorem segA_ART_s : forall (m' : mem) (D' : depot), munch W m m' -> wmono asegs m m' -> qhdr3 m' M n ->
  rw_cells asegs m' (shad (M + 16)) [CB (Z.to_nat (ru8 n / 8)) (repeat (Z_to_bv 8 253) (Z.to_nat (ru8 n / 8)))] ->
  depot_rep D' (DEP_BK (hash_of (d_hs (dep Σ)) 1)) DNB SSB m' -> depot_ok D' DNB SSB (l_ACEIL L) -> dep_inv D' ->
  hash_of (d_hs D') 1 = hash_of (d_hs (dep Σ)) 1 ->
  ARTc (free_s Σ k s D') m'.
Proof using HA Hk Hq Hsp.
  ltac2:(KReplay.run1z (kr_t_RT_freeSA ()) [] "#'\cp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g01^kS10g01V>S11g008_S12Q!s%1g009iS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1g00[^S1:Q10Q11Q!sM%;O1S1<O1pB1000g01_Ng01`ag01amg00E>g006=S1=p,2Σ!t4%>g00FIS1?Q!s=0@g00GVS1A!s=1Bg007dS1Cg00?lS1Dp,1s!t]$8AS1E!uC3DS1FQ!s%62Q!u['GO1S1HO1S1IO1S1JO1!s$%S1K!s1,LO2S1Mg00BDS1N!tA%p,3uspO6S1Op,1mf1O3g01c9g01dES1P!s;$2!s;$eRS1Qf3Q1MQ!sd'!s>$fbQ1Pf4g00KWS1RQ1C!sI$EQ!w7%SO2S1TO1S1Ug00Q9S1Vg01h0S1Wg01i=g01jJg00J1S1Xg00HcS1Y!t0,1S1Z!ss$!wb$[O2S1\O1S1]g01jjQ1<g01kIS1^Q1;!sN$!v6%!vH2!vE&_O1S1`O1S1aO1S1bO1S1c!v=$2Q1]O3S1dO2g00VMS1eQ1WO1O3S1fO4g01koS1gf4g01mDS1hg01nRS1ig01oeS1jg0215S1k!xT+!t[$3O1O2S1lO1Q1@Q1Bf5O5g022@S1mf5!s:%g00:N!y61nO4g023TS1of6!y-$LaS1pg00M;S1qQ1iQ1jf7!t3/Q1lO3g024c!sn$Q1OQ1eQ1qO1p,2HGg0260g00<mS1r!t;1s!sR-g027CO4Q1q!s%%g003[S1tg007HS1u!t>'f2O2S1vQ1uf2!s:$!vn$wO!s=$xg00_ZS1yg00PbS1zQ1qf3!t1'O3O1S1{g028Xf4f3f2f1O4pB0000i203Hc0pB0120i212k'!s2$1i221a!s1$2i232!sI&3!tv+Q1xQ!sz$9l!sz3!ss%!sm%!sh%!sb%O7!s^$tQ!uL-0O2Q1uf0Q!uA'|Q1yQ!u7%1!u7,S1}O1S1~g02;F!v\$sf2g02<WS20!vx$!v>$2!tR$1!tR$1!uT$41cpB1124g02=a!wo-g00ObS22!w9%[?S23O2S24O1S25!x/'?1S26g02@GO6Q1qQ23g02AbS27!uu$pQ1:Q27!yE$\@S28Q27g02C0S29Q!tf'3O2!x+$3g00\^S2:Q27f1O2S2;O3S2<!uf&24g00PBS2=!t7%f4f3O4Q25O3S2>!y>$D<!up&5!sC$5!u`/!uf'52st!ug$5i261i!s1$6!ux+EP!ux,VQ23p,1kQ1eQ23!w'$2?!uo'F`S2@g02H:O6!ul$0]@S2A!ui'AO1Q28Q2Ag00^OS2B!{C&f1O3Q2:Q2Af0O2S2CO3S2D!uX'3f2Q2?O3!uC$IRQ1Of2O2!u6171s!t|$7i281k!s1$8g02Jfg02L<S2E!t8$p,1kp,1sf;O4S2Ff<g02MJf<f:f9O!zb%|g02Nb!vO&1!wT+1O2p,1mf>g02P;!ss'mp,2HAf1f0O5f<f;f4f1f0Q1}g01M5S2GQ2Gf0n010!s#%S2Hi291H!{>$9Q1~eO3O:i2:3Hc!|N%:i2;2!s2&;g02QIQ2Ff<O2e!tl+RW!tl$>f1g02T3!va&g02UB!tz5VL!tz;g02W[!xE02!}X%O2S2IQ!yf%1qQ1CQ1>Q!#;1/F!#=]0HO1O1S2JO1S2!#:c'!s:%LO2S2M!sj:FQ!sU3NO2S2OO4!yr$IO1S2PO3S2Qg02XkS2Rf1f0g014KS2Sg00COS2T!~t$Cg02Z?!v3$O2S2U!t:12Q1G!t/%V!t8'WO2Q2MO2Q1uQ2OQ2UO!~f$Xg016WS2Yp-0p-0!uy'Vg018HS2Zg01G7g01GcS2[!~a%dGS2\O2S2]g01HLS2^g01I8S2_!}G$]Q!sO'chS2`Q2`Q2\!tR%aO2S2bO3g01IaS2cO2O2!up$Z!#=F$0niS2d!s5$g01JMS!xs$g01BRS2fQ1q!#4j$gf1g0194S2h!#5L$4S2ig019RS2j!#8z%1C0S2kg01:TS2l!s;';?S2mg01;^S2nQ2ng01<>S2og02[RQ!sN&Q2mQ!sD$Q!s?$\6S2p!sB7f4O6g01:0S2q!sb91<^S2r!u9%D;S2s!vz$!#AQ%2S2tg01CTS2ug01=IS2v!sF$wO2O4g01>SS2wO7O7g01D^S2xQ2n!u<$\_S2y!t@7Q!tW9Q!tR'EcS2z!wk$!s+/!td%3O2S2{Q!tR&!yc2!#@G'!#@;$2|O1S2}!{//~O!#Bh$E@S3!y\$!so%2WO2S31Q2tO3O3Q31O3Q2u!tH'!t='2LO2O3S32O4Q2wO7Q!w7:5O6O7O8g01?3!sG,oO2S33g01?Uf0f2g00VmS34g01@GS35g01@gS36O2S37Q1pQ!s9$AGf0f2O2Q36O3dg01B3!zs%4RS38f1O3O4S39i2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x!#=c$?i2@4__x!#=k$@i2A4__p!sB%Ai2B4__p!sB%B!}31tf2Q1uf1!xy$S3:O2Q!~T'!s%%f1Q2~O2g014fS3;Q2W!|#$3<O2!w8$!sI&LO2O2f4!#90,12?!s+$@!s+$A!s+$Bf0!~r&!t,&>!t'$Q3<!}U%vf2!#3m$5i2C7__arith!ue$CQ2Xeg01ZoS3=O4g02\ZS3>Q2QQ2UQ2WO3eO7O;!#85$!#8/']n!#8/&g02_=!#7T0O3Q1t!y%$3Q!#>z$2<g02`LS3?Q1s!#Aw$p,1m!#=k3125!#=Z-S3@!sj$AQ2Dg02aXS3Af2f1!sb$3!s\-7!#<%$S3BO2Q1tQ3@Q3Bg02bdQ!#<22=O4f>O2f0!sK%Q2S!tx0!#@t+Q28Q27Q29Q20!sl4DO4!#@y+Q2;O3S3CQ3?Q1rQ1=!sU4EO4O1O1!#Di%F!unC!uk&!#?e2Q2B!t$4BO4!#?o&CO3S3DQ!vA%fD!v?7!ua03Cg02d3!#>s%!w[+fFf6!#Fb&f0O5fDfCf;!s8,Q2>f0i2D1X!x|$DO6O;i2E3Hn!#>>$E!yA-5i2F2i!s>%F!yS%!uR&3Dg02eK!uC0p,2Hk!tE&7!|<$tQ1pQ2!tg%kO3S3E!s7$Af1g02fYQ!#R7&!#O5'!~h$S3FO3!xw%1yQ3EO1!vi7!#CK&2!#CK'1O2O3!|>$!tJ/3!tJ'G!tJ&2Q!t-1G!t-A3!t-+2!t-%Q3A!vl$FO3f0!t6,4!t6'H!t6&3!t6/!sI$5!sI'I!sI&4!sI$Q3Af6f5fHO3S3Jf0!sT&7!sT'Kg01JkS3L!#G&&23!yrHJ!yr$0!u6+8O2O3!tH&9!tH+2f:fM!z''i2G3Hk'!z+$G!x_$1!t9HIO4O1!t~%!t;&7O2S3M!t>+8!t>&L!yS$F!|,KL!s~/C!u#$p,1kf1fN!u%$12Gi2H1t!ty$H!syHK!ty3Q3FO2O3f<!{-0!t:+!s8%1m!#Hx%!#A_$Q!#AX%Q!#AH$1O2S3NQ!#A/%!#>@?!#<e21!#<e%Og01LNS3P!#>V0!#>K:!s%%8!#><,3QO1S3RO1S3SO2S3TO3S3U!#?2<bO1S3V!sg/W!{F$!#><%33Q39!#<`$!#<T$!#<K$!#<C$!sy$p!s+$Cf0!u:$S3X!#;^%0Q!tO%YQ!sx%!#;9$f0!~L+O1S3Z!#:[$S3[!so'M!#;A&!~r'!sl%\!sl$S3]O3S3^Q3LQ1qQ3]!#=:$g02ghS3_p,1mQ!#^d,A8S3`!#[j-3a!#H|$i7S3b!s?-g02jHS3c!s9-O2S3dg00kJS3e!y>$1O5S3f!t=%kZS3gQ!#^6$!ty-aO4S3h!sI%ldS3i!sF$3\!}4$1tQ35p-0g02n2S3j!#5J&Qp,1mf0!#^l/2o@S3k!s?4!#O3'20000!t6$30OS3l!tY+R!v}0!s7%!vk/aO2S3nO1S3oO4S3p!sj%1YS3q!sj'3mg032fS3rQ1!x;$3SQ1EQ!yo%sO2Q1[O2O1S3tO4S3u!uN$q!tO/CQ3\Q3sO2S3vO1S3wQ35Q2dQ1<O1S3xQ!uq'g0346S3yQ1\O1S3zg035FS3{!wx0|!uj1S3}O4!t>5vQ1Z!tc%~Q!u-$g036SS40Q!s%%3a!y^$!td$!sQ$S41!u>$S42O1S43O4O2O2O2S4!s/&O2i2I1z!{O$If1Q1Mf0O6!uc$f!s+$h!s+$!xP'Q1MO3S45!xT+Q!xO2!#d>0S46Q!xN%!s>37!uf248Q!ta,!#4%6!#3wP3O!~i'SO2S49O3S4:Q!#3u'!#30'!x,$4;!~gVQ3X!t'&<!s4$Y!sr$!~^'Q!~Q+4=!sY'TQ3vO3S4>!~5'!to%!w01!vy%48!s8$p!s+$!z94f0O1Q!y77f0!y6'4?Q!x[,!s$'!xS,T!xS7!tIFU!tE$S4@!zY41T!z-&AO1S4B!tL$S4CO2S4DO2S4EO2S4FO2S4GO2S4HO2S4I!#F}%fQ4I!#9u%Q3FfSO3f0!s<&!tk%4H!sE-W!sE%!s<$!u+%4G!sE-[!sE$!s<%!uE%4F!sE-_!sE%!s<$!u^%4E!sE-c!t'%!s<$!uw%4D!sE-g!sE%!s<$1tQ4@Q4C!sE-k!t'%@Q4Cg01O[S4JQ35!|1,35!|C%f0Q46Q!{j3i2J1b!wj$Jf=g0370S4Kp,2HqO6Q47Q!ss6!w`05Q3xf0Q3zQ!#3T2O4!s}&2Q!sx,!sc1|O4g037PQ1tg0046S4LQ38g0050!#j>/4MO2S4NQ1tQ1ug00;]S4OQ!s<%P!s<+>VS4Q!s<&R!s<%Q1CQ4M!#=p9!s%5F!s2:!s%13R!#=f'4S!s1,T!s1'!s$@2S4UQ1nO2S4V!tr&4MQ1!~p$W!u',1CQ1sg00>9S4X!u6'!#W;$4Y!#pr04!t&'S4!{r$[O2!#76$4UO2S4\!yJ$LQ38!#:\+2S4]!t:&3n!t\&^Q1t!#T,%3nQ1EQ4SO1S4_!#_0$4O!sd-O2S4`!sU/g00CiS4a!sR&Q!sR2b!t%04!#`'%4U!sM2c!tP1>!sM%!#TX$3SO2S4d!sX2e!sX1@!sX,@!u8$T!#qL$!sZ0f!sZ1B!sZ,B!y>0!x>-!si3gQ!#nq+!y==!#u+%!s$2S4h!#:1+2S4i!xb-!zdC2|O1S4jO1S4kO1S4l!s{,m!s1,nQ1ZO2!#?t$4o!t,'!#Oc&!#6-$p!s='[!s7&!#q<&38Q1\O2S4rQ!|e'JNS4sQ3mO2S4t!sM'mQ1!yt$u!u5-U!sa&vQ3oO2S4w!sS'o!}=$XQ!zx%2JO1S4xO2S4yQ4!{_$zO2S4{Q!zg,>O2S4|!sf&4d!za&}!sH-@O2S4~!sH'O!s7%50!t]-@!tA-VO1S51O2S52O2S53!sw%54!sw-BO2S55!sw-!s7$6!sw-B!sw,1IO1S57O2S58O2S59!sw&:!sf'z!s7&;!sf'n!sc-JO1S5<O2S5=O2S5>!#=B$g00MYS5?Q1M!#=z$5@Q38O3S5AO2S5!t]$CO2S5DO2S5EO2S5FO2S5GO2S5HO2S5IO2S5JO2S5KO2S5LO2S5MO2S5NO2S5OO2S5PO2S5QO2S5RO2S5!t5$TO2S5UO2S5VO2S5WO2S5XO2S5YO2S5ZO2S5[O2S5\O2S5]O2S5^O2S5_O2S5`O2S5!~V$tQ4NQ5a!#:7,r!#:7$!s<$1tQ4PQ5`!sE-v!sE%!s<$1tQ4RQ5_!sE-z!sE%!s<$1tQ4VQ5^!sE-~!sE%!s<$1tQ4WQ5]!sE,p+01C!sH%!s?$1tQ4\Q5\!sH1G!sH%!s?$1tQ4]Q5[!sH1K!sH%!s?$1tQ4^Q5Z!sH1O!sH%!s?$1tQ4`Q5Y!sH1!#?@$!s?%1tQ4bQ5X!sH1!#?C$!s?%1tQ4cQ5W!sH1!#?F%!s?$1tQ4eQ5V!sH1!#?I%!s?$1tQ4fQ5U!sH1!#?L$!s?%1tQ4gQ5T!sH1!#?O$!s?%1tQ4iQ5S!sH1!#?R%!s?$1tQ4oQ5R!sH1o!sH%!s?$1tQ4pQ5Q!sH023!sH%!s?$1tQ4qQ5P!sH17!sH%!s?$1tQ4rQ5O!sH1;!sH%!s?$1tQ4tQ5N!sH1?!sH%!s?$1tQ4uQ5M!sH1!y6&!s?$1tQ4wQ5L!sH1!y6&!s?$1tQ4{Q5K!sH1!y6&!s?$1tQ4|Q5J!sH1!y6&!s?$1tQ4}Q5I!sH1!y6&!s?$1tQ4~Q5H!sH1!y6&!s?$1tQ50Q5G!sH1!y6%!s?%1tQ54Q5F!sH1!y6%!s?%1tQ55Q5E!sH1!y6%!s?%1tQ56Q5D!sH1!y6%!s?%1tQ5:Q5C!sH1!y6%!s?%1tQ5;Q5B!sH1!y6%!s?%1tQ5>Q5A!sH03!y6%!s?$g038e!#jW6!#=V$4dQ!#@-->O2O2S5b!sG1!#?{,!sG&!#?N,53!sG0@!sG%d!sG-9!sG0B!sG%e!t11!#@_,!t1&f!sG0!#@#&53!sG+g!sG1!#?l%59!sG+h!sG-U!sh/4M!sG%i!sD-!se,!sD'jO2S5kO2S5lO2S5mO2S5nO2S5oO2S5pO2S5q!#7\$5bQ5q!wH18!wH%!s?$1tQ5cQ5p!sH1<!sH%!s?$1tQ5dQ5o!sH1@!sH%!s?$1tQ5eQ5n!sH1D!sH%!s?$1tQ5fQ5m!sH1H!sH%!s?$1tQ5gQ5l!sH1L!sH%!s?$1tQ5hQ5k!sH1P!sH%!s?$1tQ5iQ5j!sH1T!sH%iQ5jg015oS5rQ4YQ4ZO2S5s!#>]%4YO2S5!#AY&4ZO2!s?'[!$-/0S5u!sK'!sY$vQ2Yg0173S5w!s}%f1O3!$6%&K2H!$5i$KS5xQ!sS$!sd'!s~/!sF$yQ!tg%!#>x$zQ!t\+5<!t\+5=!t\3{!s|&!tL%5<!tL,!tF'|!tF0!sh0!sF$}!tF&4xO2S5~!tF,4x!u|,y!tF260!tF04x!tF461!uf1y!tF262g01FFS63Q1Z!#\=$64!sS&1Z!{W%38!s?&5Q4r!tN16!vL'7O2S67!vL-7!vL,8!u+38!vL17!u+59!vL18!u+3:!tF'1O2S6;!tF-1!tF,!$4S1S6<!tF11!tF5=!tF12!tF3>g017WS6!#Dm+6@!vA'M!vL,!s?$A!sl'@!tV3BQ3[i2L7__sat35pB212Li2M!s7&6!s7$Mi2N!s7&7!s7$Ni2O!s7&8!s7$Oi2P!s7&!#]m$Pi2Q!s7%40!s7$Qi2R!s7&1!s7$Ri2S!s7&2!s7$Si2T!s7&3!s7$Ti2U!s7&4!s7$Ui2V!s7&!tx%Vi2W!s7&!tx%WQ3^Q4J!#ir&!#^6$_p+03!#un,3aQ3dQ!#hV,6C!sN$gQ1P!sQ4O4S6D!sE$i!sB%!#hN+1Q!s8$!#gz/!sP$l!so+3mQ3oO4S6!#[-$q!s?0tO4S6F!s?3wQ3z!#_Z'!s9%~!#_L;Q5sQ5uQ5xQ5yQ5zQ5{Q5|Q5}Q5~Q60Q61Q62Q64Q66Q67Q68Q69Q6:Q6;Q6<Q6=Q6>Q6@Q6BQ4!#b`$L!x^%!xS%!xH%!x=%!x2%!x#%!wt%!wi%!w^%!wS%!wH&4>!wH'T!wH0Z!wH=!wE0!sN0O4!wB,Z!#g@&!wC,Z!#fo0!wD0Z!wD'!w$0Z!wA'!s<2!#cv&!wB0ZQ!#ch=Q2SQ!yP%!y73!#i5$6G!y;-!#hg16H!s^$!y+$!xq41U!xq4!#cq%O2O2S6IO2S6JO2S6KO2S6LO2g03:4Q1PQ!$Ow$p!{'11VQ1Wg03;MS6MQ1^Q19!#X--!sG&Q!sB+3a!s<8d!s<8!x2'!sB$!$N=&!s$%S6Np+034p+03Wp+03Vg03<ZS6!#\I+Q3eQ!$;P%!s%waO1S6PO1S6Q!#Z96!s$GS6RO1S6S!|xl!#n3^{Q2uQ2{!#m\GS6!}5%uf0f0O2!#mG$S6U!#mJ'!~Okg03>2S6VQ!#Y+%!xI'6SO2S6W!#:+'!sB/1EQ17O1S6XO2S6Y!sJ$g03>]S6Z!u+$q!sX$qf0i2X1x!uH$X!s9%Q1qg03?BQ1uf1f0O2O1i2Y1y!sJ$Y!sP%S6[Q6WQ6Yg03?`!sw'!s%/C!t'$!s~'!s19C!sS&34!tB%@F!tM+@iQ1C!tM&4O2i2Z1m!s]$Zi2[1n!s1$[!ue-!{U+!$TT$!}3+Q6SQ6Xg03AMQ!$Rx-3eQ3e!tf:23!sm&3ef0O1!#4=%XQ6RQ6X!sA&6XO2O<S6\OBQ1MQ1M!tH'MO2O<!{2~!{2M!$&i0!xw%]!$A;$3O!#u~Lu!#t?$6XO2Q3X!{N'!{KtO4Q!{H%38!{?$!s1'!u,$^Q!zt3!zo,6[Q38!s%$!wz%8O2S6_!xf%Q6\!wSo!$/l2!$Iz$!wUJv!tl,`Q2uQ6]!wJBQ6^f0!w'sO5Q3>Q1!#8o/g03B2S6aQ6NO1O1O3eO:Q2SQ6DQ6Lg03CC!#;:53ap+030p+03VO6!sU$GQ6Kg03DV!#;l/3\Q1Mp+02l!#:E+Q6O!s>$!#8C~!#8CQ3U!{yNf0Q3Y!{q|!#3D~!#3DP3UQ49!#39XQ3YQ1S!#3:~!vGo!~8_!~,%49!~,DA!~,t5O9!}0$HQ6Jp+03U!s4$EQ6Ig03Ek!};-mQ3op+02d!}6%!yx~!yx/k!$V%S!$>7?!s%>F!s%<3VO1S6b!#E]B!s$3S6cO2!#D<0!$XU%!u6u!#{8'FQ4k!tiEO!tm$d!tm2O8!}PH6c!$l>%Q6df1!#XB/?f0Q3mp+01VO2!zhqQ1ug03G@Q3mO2e!$m{%qQ1y!#wO$f0!#w>$6eO1S6fQ1t!$6'%5?f2f1O2!sE$g01W=S6gf2f3O2S6h!#YZ&iQ6gf1f2O2!s],3!$YY$!s|$j!sO'kQ6jQ6gf3!$WA+g01W]!$N}%3S6lf1n20!$0D&12!s-%0!#\$,J!s+$!$f>%Q6fQ6i!vb-J!s+$2f0!#[{$!#3fHg01KjS6m!|<U49Q3PQ6`!xr'6!#4+;!$9s%S!v1$Q2G!u&%!#4@0fTO4Q6gQ1S!#JN%1XAS6n!ws'!$F0&3;f0Q1SO2O3S6o!v,$I!w?+!#Hb,[O2S6p!wJ&qf0!vN$o!vW,1tQ6iQ6kQ6h!w~,4f3!w~&!tp%Q6lf0!wYTk!wY9!ti,!#8AC!wTW!~Z&!un$r!w_R[!w_9S6sg01OA!wJ1!#Bc'!wP$[!$?V$!wM$40Q3;Q4Y!{s%EQ1KO1S6tO2S6!#OB%Q1VQ2ZQ2^Q2_!$er$]CS6v!s1&l!s-%^M!$gP&6w!$js$Q2!$jk%2S6xO3Q2]O3Q2cO!$jd,!vj,i!#8Q_3OQ3PQ!$fJ%tQ49!$Bu+!#7%H{!sf+g03HWS6y!s}$!$gC,4YO2Q2tO3!#M4&tO2O3Q6r!t9+!#6MB!s+$@!w]03XQ3;f1!|%&!#50%1Q3;Q6u!wl+!#6l+!s+$@f0f3!x?+f!sI$212CO4O!#ei$9i2\2Eq!t=$\i2]1!s1%]!#Rz$!|#0112X000i2^3K3!sd%^!sj%Q6q!#>1H!}u4z!#i]&!#SX,5!#NZ&p!#ic2{!#R3~!#R354nO2S6|O3Q3PQ4:!$TtV4nO2Q4<!$I#3!#5h$!s+$!#;@_i2_!#j_%!#lH$_S6}!$J[+!w4+!u@%~Q1TO3S70!#f_%6~!t|-!#dn$1CQ3mQ1EQ4mO1S71O2S7!~],!$Jp$!sJ&XQ4n!z6%2!sm+f0Q!sU/4Q1qQ7!sG$RQ6~O1g01P7S73!th/f!#YM&5?!sx'S74O2O4O6!$Jb%!uQ$9!tx'U!t2$Q2S!#e8+[Q3mQ3rQ71O1S75!#gD1[!#ei&S76!s</!$J_&77O2g03I:S78!#e\0!s~$75p+02b!#Fi%!uy$71Q1q!#RI%3mf0!ui'g03JS!sZ$1!{xIzQ!{<J6TQ6Uf0Q3mO1!yYq!yN%!t}r1!#`;-!#8`/Q6!#5i$!#8G&6PO2S79!#8BBeQ1q!s+'!#<:$f2!s624!$ao%4O2S7:O4O4f1!sI5!s6%!sO$3O2S7;f4!sE'O4O4O4!#J~`t!$UU+!#3N'!|U%<O3S7=!#9a3!t3V6rQ2uQ!$|c+_O1O2!t#h`g01=lS7>!t+'H!t#6!sh?7=!ti$t!#;,'O8!#;1Hi2`4__x!|V%`i2a4__x!$P_$aQ!yd0!#;>%1Cf0!vx$O3Q1uQ1[f4!#}F&!s0$!#b8$3!sI$!$xy/!s+/!$y,0`!s+$af0Q1!#ts,1UQ3mf>p+01ap+02MO!#6i$!}7~!}7g!#Vrd7<!#VrB!#=?$!w$$!#Vzq!s+$_S7?O5Q3eg00kjS7@Q1<Q75O2O1g03KmS7AQ71Q7?O2O6!#WR$76Q77!$e]$MBS7B!#8P-1fO4!#zE+!#8c$eQ6aQ1fO1O1S7C!#w[-\!#9'&!#Wy$!sq+]!sq+!t4$NQ!se$S7D!sa,^Q1Ug03O`!sA&E!tF/_Q1UQ!t91`!t9+!#Hk%Q!st/a!sW$!sj0b!sj+4JQ3xg03Q2S7FQ1<Q1dQ1eQ1<O1O3Q3x!sm,dQ1Uf0O4i2b1l!|f$bf1Q1dg03QO!s`%O2O!#;f,c!u_$dO4f0!sl1!ty$ei2c2Hb!wn$ci2d3_H!#MD$d!s+$ci2e2_!%:|$e!#D{&111000010121!#M|'129!sF=Q!#=#44BQ43p+02]!#=#-42Q!#=#'4B!#=#+Q73!$ak$Q6}Q!#A/75?!#LS%!#O|%012IS7G!s~&5?Q1CQ6pQ74O!$kr$!sf$e!#AG/38!su/!#4H%!sV+!s},Q6_Q6pf2O6Q5?!tS$[O2g01QI!#AF-Q1[!#>zrs!}MsH!#B{4!v%&;!$oM%!$V~+E!#:?%!#C`%I!v4%7Gg01KIQ!s6$Q7HO3!sb$[Q7I!v2$MR!s3'O6!vy-Z!vr,eO4!s?&4BQ4vO3g03QmQ4AQ41!#@\{!#@Y079!s/&2b!#@k&xQ2]!$%u$!#@YG!#@+/3Q7;O4f2!#?v+f!#7_'!#?~a!#>q%t!#>df!#>Y$4jO2S7J!s}n!#N2$h!#bW$7J!#@_hQ7>!#e:R!#;D$!#CJ$4:!%=8$!#@]-!#@_H!#@W$Q!yQ,uQ1[f!{n$u!#au%1uQ4h!#@E,3!#z6'!$g7%Cf4Q1LO2Q1SO2f5O2!#@U9!#@[7!$:6,!#@^-p+01bp+01fp+01np+02N!#@`~!#@`l!ve%!#@f2!#[S`!xT%6|!#ZL%u!yBY!#[H$!s+/2{Q3TO3Q4;O3!yX1!yRGS7K!yL-CQ4nf1O2!#jx&38!$|v%40f1!$|x+f2O2S7L!#k:0!y#%S7M!#FS$3ap+01j!#[M&!s+$!x^lO4!t}'BQ4!t[$N!$w]%4AQ41O2S7O!#[%$3Q!$~o&7P!uH'!#[B/4!$GW27Q!#7y{!yg3!#79$gf1Q7;O4S7R!#\&RtO3S7SQ!%3<14:!#Mj&!%JL%2S7TO3!yR7t!yR-7TO3!$~vI!#3~9!#\{'f!tB$U!#3c%4<f2O2Q7L!%#5+!#3D2ZQ3a!#`%+!yJxi2f!#]V%!$Jg$f!#cs&nQ7O!%::$1qQ7O!u:$uQ!yh$!$5L,If1Q3n!%#M$!sD$3oO2g03S?!zC%Q7PQ!yQ~!#>U9!#X02QO2!#X,N!#>R/6Q7:!#>R4!sO8!#W{$5O2O4f3!sD:6O2!#X4e7TQ3PQ7S!#Wss`O2S7V!#?4g!#8#&7V!#8#%!t0$2}!#XxjQ7>!#@36!vU@SQ2uQ7T!s[&S7W!#?7T!s+$ai2g4__x5!s4$gi2h4__x6!s4$hQ!z^6pQ1qf2Q7U!#X{'6!#Xq&Q4nf7O2!s7$!#?m$!sA+f4f5!s@%!#?\L!#Y9$!s+$g!s+$h!#3P3Q4BQ1\Q1UfB!#?n0RO:!um$!#3jq!s+$f!~i~1!#9<4!#9+-!yu97W!yK+7W!#E%[7U!#Dx&1C!$$2$f3!#>@6!#7{'3oQ42Q4Bf?!#r`%!w3xg01V\S7X!#=~$!wAx7KQ!#@d0n!#:@x!uG%!yTy!#`2a7>Q6r!#`2B!%$|%[!#`2|Y!s/$fO4O5i2i2Q!wM%i!s+$!t`%ii2j2Q!$1k$jQ3eQ!#`Y$43O2O1Q7AQ42Q!yC+!y=~p+01i!y=yQ7YO4!#bf$O4O4i2k2Q!#q_$ki2l3MB!#@n$l!#<l$O4O4Q3v!#Y5-]!#u?-!$^r&WQ1DQ3FO1S7ZQ3`Q1N!s4&[O1S7\Q1CQ3bQ7[O1Q3c!s-$O2!$_>:WQ7ZQ7\!$_8-WQ1CQ7Z!%6'$7]!s4$]!%OB$7^!%M;,Q3j!tF&_!$]g%WQ7^Q7[O3Q3k!s60!%=i,101!$_w/WQ1RQ7ZO1S7`!#J7%!t`%2O1!#wX1WQ7`!$`44W!s\']!%G8$7aO!%?G$xQ7_Q3yQ1XQ1Y!u}$S7b!#z:$1Q3{!s8$!%?R2!s}6aQ7b!sY%rQ1X!#M{'Q7\!%Kv,7b!#]a%O1!$aN2e!$sn0WO3ei2m3APSpB012mi2n3APD!s3$n!#c{10!#dC2i2o3AT!s`%o!sSEp3AT!t$%p!sSEq3ATP!s3$q!sSEr2S!#q>$r!$+C'!sR<s2D!sR%s!sREt2T!sR%t!sREu2T!#@z$u!t~?!#3v$012^i2v3K3!#eM$v!$-J6!t,1w3K3!#Jo$w!tZEx3K3!%nj$x!sSEy3K3!s3%y!sSEz3K!u7&z!sSE{3K28!s3${!sSE|3K27!s3$|!sSE}3K2!#Dz$}!sSE~3K2!wa%~!sSD303K2!xb$30!sSE13K2!x0$31!sSE23K!&2B$32!{8D333K!&2u$33!t$E43K!&3P$34!sSE53K1!x0$35!sSE63K1!x0$36!sSE73K1!x0$37!sSE83K1!x0$38!sSE93K1!x0$39!sSE:3K1!x0%:!w-E;3K1!x0%;!sSE<3K1!x0%<!tUE=3K1!x0%=!t$E>3K1!x0%>!t$E?2K!x/%?!sRE@2K!x-%@!sREA2K!x,%A!sREB2K!x+%B!uSEC2K!x'%C!s~ED2K!x&%D!s~EE2K!x%%E!s~EF2K!x$%F!sREG2K!x#%G!sR?2!sR$H2X7pB213Hi3I2X4!s2$Ii3J2X!w>%J!s+$H!uDEK2X!vp%K!sREL2X!vp%L!uDC!sL$I!sxEM2X!vj%M!sREN2X!vj%N!vjEO2X!vj%O!vjBD!#;b&!s25012Gf9f0f1O7!uL,2Gf8f0f6!s:'!t-+!#<19!$>:$!%wa$HO!%wa?4O!%t<&3!%wa%!s^&I!s^A5!s^+4O2O3Q!%w;$yQ3K!s^A8O3Q3MO3g03TYQ1Of9f8p,1mfKf:f9f8f0O3fIfHf?!s4%!&>f%9Q2?O3S7cQ2TQ1p!%x4%f:O3!sG&:Q1!&@D&Q2Gf0!sK-;O3f4g03V1!s8'<f0O4O1i3P1E!wx$P!vP%!sp$;!sp/H!vo,!w5-!w4%1!w7,Q1yQ7cO1eO4O9i3Q3Hk!s@$3Qi3R3Hne!s3$R!w~G!t50100!yZ%i3S1o!}#$!#EY$!%yo$!tl%1O4i3T2Sc!t3$Ti3U1P!s1$U!t>?212!v3$M!%xI0;f<p,2Hkg03W`Q1O!%CD'f<g03Y9!%CT2f:f9g03ZF!s?$Q1Og03[SS7d!&Dg%3\_S7eg03^4S7fg03_KS7gQ7dg03`[S7hQ!&4[+3akS7iQ2IQ2Ig03bG!sM$0bnS7j!#YZ$f0O3g00cKS7k!s8,O3i3V1r!uj$VS7lQ7hO3!&5G$O3O7O8O7g03cQ!uE4dk!uE:f9!uE'Q25Q2QQ!uF&Q7eQ2RQ26Q2S!%CF%1Cg03gGQ1>O1S7m!$uQ$!&?g,7mO2O2S7nQ2Y!#]16!$L;-y!#e/Z!#oT'31O3S7oQ!$wb'!#e5+!#p<Hv!s/$NO2O3S7pQ2uQ7o!#v'&!$MBE!v2'!$0D$2WO2S7!$yE$!s8&LO2S7r!#^b'0!t:$S7sQ7q!#|>%!%{O%!vm$!&9e$CQ7neQ3=O4Q!&6t$!w,%3eQ!y`$Q1VQ!&FV,g03hYQ6XO4!s?5inQ1E!%eI$4Q2PO3O3S7u!zA+Q!z<%7lQ7u!yX,!&+z,!&5J1!y;&EQ4kO1S7vO2!&+{,7g03kCO2S7wO3S7x!&O:$!t\&23Q7vf!tT$5O3S7y!#3q'Q1yQ7yO1ei3W3H!&2w$3W!sB$Fg03lQ!zq3g03m]!#6]%!%kO$fO!%kD/7z!s=%g`S7{!sO/3njS7|!sa0hoS7}!s8/409S7~!sJ0j=!sG01H!s5,Q1mQ!&Yv'!&YQ$Q1nO!%`6&1Cg042YQ!&ZA-4YO2!%_B&S!$Q4$!sR,3hQ!&Zm16bO1O2Q5!sO&1o!sG/g0459!s4'!#U`,S80O2S81O2S8!s5$3O2S84g00bMS85!&M7%2d!&Ka$86O2S87Q87Q6nQ2!xn%tQ7!&;@$qQ!#4;$86!&`7$46IS88Q1sQ7v!#4;$!#uc%6!s-&JQ7Fg047Wg048dS8!to'g049nS8:!t~'3S8;O3S8<f0Q7zQ8!vS$!ww,83Q!sA%!s8/1tQ!x/,82!sH&!s8/1tQ!x?,81!sH&!s8/1tQ!xO,80!sH&!xa-Q1ug04;8S8=Q!u4+O1!wh%<FQ4_!w&%>!sR%Q8=Q!uL,!sM&=T!sM+?Q1tQ8<!yS%>bS8@!}R$4?7S8AQ87!w%/O2Q8;O4S8!&@C%85Q!w_$g04?SQ7@!}d$k!wU&0O3O2!%9IQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%+6RO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$e!#cO&8;!$?+$85Q2Ig04?m!#cR+A<S8C!#cR'!sL$@Q1qQ8AQ2I!#`b+1qO2Q!sO,4O!#eQ$!%xS$!'=\+1O2Q3:O2!#k?81!&wv%7w!%y4%pQ1qf3Q7v!#x^$1qQ!#ei'2O3Q8BO3!$RT3!&yA'!#gL+DO2S8EO2S8F!#d8$!$c5%8Gf0Q8>Q8F!uN$?Q8EQ!s:%!s1$!#cV$8D!s:&!s1%0f2i3X3_H!$$x$Xi3Y3_H!$$Y$Yi3Z3HBt!s3$Z!$#l1!$|>3i3[3_H!$+Y$[!$#A1!sS6\3_H!$$n$\!sSC!ssE]3_H!$%7$]!sSE^3_H!$%8$^!sSC!s+$d!sLHe!sL?2129O=O8!%?r&l!s+$gQ1k!&tC3<O4S8HO1Q1h!#~+$?Q1=Q8HO1S8IO1Q1AQ8IO1f=O!$;G$If6!'Hs%;O!'Hs,f3O6g04BIQ1=Q2FO1!t:$FO1f<O3eg04CV!#y^24Dn!s6+!#y^/4F!#jF$Q1OQ2?!#y^47fQ2@!#u;$g04GFS8J!#tZ58J!#tZ-S!#w&-!'<K%4lO1S8KO2S8L!%dV$!#z?,8LO2O2!#z<~!#z<'!#yT$8KO2O3S8M!%fm+!#zDH!#z-$8M!#z-[!uy%N!uy%!#y|&7sQ8N!#yr+Q!#yk'!#yg,!vU%3eO<O8g04HU!xQ4Im!xQ:K9Q1OQ7dQ7e!x8+LES8O!x87O!$$F,4!t9$MTQ1!#wu,!t>+O0!t>:P@!yi-!yc%2@O5!ss$QP!sp,g04Rc!s|3T4!s|49O6O=i3_2KSpB213_i3`2KP!s2$`i3a2KR!s2$ai3b2Dh!~]$bi3c4Dinv!s4$ci3d3Dok!s3$di3e2DR!s2$ei3f2SH!s2$fi3g2HQ!s2$gi3h2WM!s2$hi3i2MU!s2$ii3j2D!#{X$ji3k2m!s2%ko").
Qed.

End SegAS.
