(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/Spec/ProgDetMalloc.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 132 of its 375 lines of code are new or changed and 89 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/ubsan_agrees_alloc_forced_only/PlainE0/GzEq/PDMalloc.v of this fuzz target, with its module paths changed; 3 of its 375 lines of code are new or changed and 3 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import Spec.Prelim Spec.Monad Spec.STree Spec.Malloc Spec.MallocCtrl Spec.Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzInst.GzSt GzInst.GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import PlainE0.GzEq.PDW PlainE0.GzEq.PDNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PDMalloc () := KReplay.lz_vm "#$&RI99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec6M!s>$6mstate00I47Corelib7Numbers7BinNums1Z00C!tMz4optr!t'{1M!u,|aptrC:!t'm7PlainE04GzEq8PD!wc&oktreeK!wa+4Init9Datatypes6option01C;!tY~!tY$4Walk=!sS%meta_okI!teC0!sH<4bool00C56Stdlib6ZArith6BinInt1Z3ltb!sC=div!xG|PGSZK!{q?2!sD=8positive!sKI3!uX=add!sC=mul!uu|UNIT!t'{:size_classC!y/<and!xh>eqb!vxG1!u9{>small_cnt_pick!t5{5usage!t+{9halve_big!#3_;3nat!{'/!sE7!w'|:!tn%even!t1{7med_cnt!z$<4lan!}9>leb!#52<prod00!{I=negb!uO{;is_bouncing!uS=!vy~c8step_seq!}:|account!u^%e!#7S?1!wL<3or!wK}round_up_pg!t2{2IBK!z@A1K!tIs5STree5stree02!#Ehz2ev00K!t'~2!#3\{PROT_RW!yn|MAP_PRIVATE!}u|MAP_ANONI!yT~e!#Jo|>mmap_answer_o!#=8{;live_ranges!#;N{bad!u@&!t1{6is_er!t,|9free_meta!#L1C2!#Q6=N!yE}:new_region!#3yz5rkind03!#3|{ag_tai!#J2{7upd_ctx!#8>z4mctx!xP}@set_!~s$count!|Z}3u3!#9P{>c!u9~!u9,8upd!}e$!t/{<m_!wU$aplen!#Ev;6shiftr!#HM<su!#CB{=size_to!#Q^%!#6vzactiv!#OH{7lh_nest!t-|slot_of!#C+~6!t'{<undef_reason03!#O-15Logic2eq00K!#]T@!#R}2!s`%4True!#K>3!sB%8eq_ind_!#<^|add_slot!#?z|get_strid!z{|<get!#bA$rec!vH|put_group!#:u|eta!#:u|?!#6H$size!#4X~c>!t6%freeable!t5~set_last_idx!xe|!#9v%em!t0{;!vN,d!u<}ask_upto!u<~set_av!#E-}9set_!#co~c6lh_hdr!#7nA1!#?N;2le!sB<8ltb_spec!#a>;8BoolSpec!#oN=2lt!tl=list01I4!sb&9micromega:ZM!s1';!sw%!vS$!#p~>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!stD3Op205!spE1K!urA1!t8I3!uyF3!wL<8B!sJ&C!z=@CZ!sT$Checker_soundK!#B/:1!srA=!sr0C!zK<4fin!#6Y{;!sD%group".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Fixpoint oktree {R} (t : stree ev Z R) (P : R -> Prop) : Prop :=
  match t with
  | SRet r => P r
  | SVis e k =>
      match e with
      | EUndef _ | EPeek _ _ _ => True
      | EMmap _ _ _ flags =>
          if Z.land flags MAP_FIXED =? 0 then forall z, is_err z = false -> oktree (k z) P
          else forall z, oktree (k z) P
      | EMprotect _ _ _ => oktree (k 0) P
      | _ => forall z, oktree (k z) P
      end
  end.

Lemma oktree_mono : forall {R} (t : stree ev Z R) (P P' : R -> Prop),
  oktree t P -> (forall r, P r -> P' r) -> oktree t P'.
Proof.
  intros R t. induction t as [r|e k IH]; intros P P' H HP; cbn in *; [auto|].
  destruct e as [a|a len prot flags|a len|a len prot|p c h|w]; eauto.
  destruct (Z.land flags MAP_FIXED =? 0); intros; eauto.
Qed.

Lemma oktree_sbind : forall {R S} (t : stree ev Z R) (f : R -> stree ev Z S) P,
  oktree t (fun r => oktree (f r) P) -> oktree (sbind t f) P.
Proof.
  intros R S t. induction t as [r|e k IH]; intros f P H; cbn in *; [exact H|].
  destruct e as [a|a len prot flags|a len|a len prot|p c h|w]; eauto.
  destruct (Z.land flags MAP_FIXED =? 0); intros; eauto.
Qed.

Lemma oktree_true : forall {R} (t : stree ev Z R), oktree t (fun _ => True).
Proof.
  intros R t. induction t as [r|e k IH]; cbn; [exact I|].
  destruct e as [a|a len prot flags|a len|a len prot|p c h|w]; auto. destruct (Z.land flags MAP_FIXED =? 0); auto.
Qed.

Lemma guard_ok : forall {R} tag c (k bail : Malloc.M R) P, (c = true -> oktree k P) -> oktree (guard tag c k bail) P.
Proof. intros R tag c k bail P H. unfold guard. destruct c; [apply H; reflexivity| exact I]. Qed.

Section Walk.
Context {R : Type}.
Variable P : R -> Prop.

Lemma queue_ok : forall h m st (k : mstate -> Malloc.M R) bail,
  (forall st', oktree (k st') P) -> oktree (queue h m st k bail) P.
Proof.
  intros h m st k bail Hk. unfold queue. apply guard_ok; intros _. apply guard_ok; intros _.
  destruct (get_head st h); apply Hk.
Qed.

Lemma activate_group_ok : forall m st (k : mstate -> Z -> Malloc.M R) bail,
  (forall st' mask, oktree (k st' mask) P) -> oktree (activate_group m st k bail) P.
Proof. intros m st k bail Hk. unfold activate_group. apply guard_ok; intros _. apply Hk. Qed.

Lemma am_take_ok : forall st (k : mstate -> optr -> Malloc.M R) bail,
  (forall st' m, oktree (k st' (Some m)) P) -> oktree (am_take st k bail) P.
Proof. intros st k bail Hk. unfold am_take. destruct (c_avail_meta (ctx st)); [apply Hk| exact I]. Qed.

Lemma am_carve_ok : forall st p (k : mstate -> optr -> Malloc.M R) bail,
  (forall st' m, oktree (k st' (Some m)) P) -> oktree (am_carve st p k bail) P.
Proof. intros st p k bail Hk. unfold am_carve. apply am_take_ok. exact Hk. Qed.

Lemma am_finish_ok : forall st nu (k : mstate -> optr -> Malloc.M R) bail,
  (forall st' m, oktree (k st' (Some m)) P) -> oktree (am_finish st nu k bail) P.
Proof.
  intros st nu k bail Hk. unfold am_finish. destruct (c_avail_meta_areas (ctx st)) as [p|]; [|exact I].
  destruct (if negb (snd p mod PGSZ =? 0) then false else nu).
  - cbn [oktree]. change (mprotect_answer_ok 0) with true. cbn [negb].
    change ((0 =? 0) || (0 =? TWO64 - ENOSYS)) with true. apply am_carve_ok. exact Hk.
  - apply am_carve_ok. exact Hk.
Qed.

Lemma am_after_brk_ok : forall st nu (k : mstate -> optr -> Malloc.M R) bail,
  (forall st' m, oktree (k st' (Some m)) P) -> oktree (am_after_brk st nu k bail) P.
Proof.
  intros st nu k bail Hk. unfold am_after_brk.
  destruct (c_avail_meta_area_count (ctx st) =? 0).
  - cbn [oktree]. change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true. intros z Hz.
    destruct (negb (mmap_answer_ok _ _ z)); [exact I|]. rewrite Hz.
    destruct (new_region RKMeta z _ st). apply am_finish_ok. exact Hk.
  - apply am_finish_ok. exact Hk.
Qed.

Lemma alloc_meta_ok : forall st (k : mstate -> optr -> Malloc.M R) bail,
  (forall st' m, oktree (k st' (Some m)) P) -> oktree (alloc_meta st k bail) P.
Proof.
  intros st k bail Hk. unfold alloc_meta. cbv zeta.
  set (st1 := if c_init_done (ctx st) =? 0 then _ else st).
  destruct (c_free_meta_head (ctx st1)); [apply Hk|].
  destruct (negb (c_avail_meta_count (ctx st1) =? 0)); [apply am_take_ok; exact Hk|].
  destruct ((c_avail_meta_area_count (ctx st1) =? 0) && _); [|apply am_after_brk_ok; exact Hk].
  destruct (c_brk (ctx st1)) as [| |rid off].
  - cbn [oktree]. intros cur. destruct (negb (brk0_answer_ok cur)); [exact I|].
    cbn [oktree]. intros r. destruct (negb (brk_answer_ok _ _ r)); [exact I|].
    destruct (negb (r =? _)); [apply am_after_brk_ok; exact Hk|].
    destruct (negb (brk_pages_ok _ _ _)); [exact I|].
    cbn [oktree]. change (Z.land (MAP_PRIVATE + MAP_ANON + MAP_FIXED) MAP_FIXED =? 0) with false. intros rg.
    destruct (negb (mmap_fixed_answer_ok _ rg)); [exact I|].
    destruct (new_region RKBrk _ _ st1). apply am_after_brk_ok. exact Hk.
  - apply am_after_brk_ok. exact Hk.
  - cbn [oktree]. intros r. destruct (negb (brk_answer_ok _ _ r)); [exact I|].
    destruct (negb (r =? _)); [apply am_after_brk_ok; exact Hk|].
    destruct (negb (brk_pages_ok _ _ _)); [exact I|]. apply am_after_brk_ok. exact Hk.
Qed.

Ltac okcase :=
  match goal with
  | |- oktree (match ?x with _ => _ end) _ => destruct x
  | |- oktree (if ?x then _ else _) _ => destruct x
  end.

Lemma try_avail_ok : forall sc st (k : mstate -> Z -> Malloc.M R) bail,
  (forall st' first, oktree (k st' first) P) -> oktree (try_avail sc st k bail) P.
Proof.
  intros sc st k bail Hk. unfold try_avail. destruct (active st sc) as [m|]; [|apply Hk]. cbv zeta.
  destruct (negb _); [unfold ta_fin; apply Hk|].
  repeat okcase; try first [ apply Hk | exact I ];
  apply activate_group_ok; intros st4 mask; apply guard_ok; intros _; unfold ta_fin; apply Hk.
Qed.

Section AllocGroup.
Variable lay : layout_hook.
Variable rec : mstate -> Z -> Z -> (mstate -> Z -> Malloc.M R) -> Malloc.M R -> Malloc.M R.
Hypothesis Hrec : forall st sc req k bail,
  (forall st' idx, 0 <= idx -> oktree (k st' idx) P) -> oktree (rec st sc req k bail) P.

Lemma alloc_group_ok : forall st sc req (k : mstate -> optr -> Malloc.M R) bail,
  (forall st' m, oktree (k st' (Some m)) P) -> oktree (alloc_group R lay rec st sc req k bail) P.
Proof.
  ltac2:(KReplay.run1z (kr_t_PDMalloc ()) [] "#$R2p%1p%2p%3p%4p'2g0000S10g001QS11Q11Q!s4%oS12g003LS13p,1RO1pB1000!s+%Q!s;'!sT%4fS14g006CS15p,1Rf3f1g007lS16Q14f0O2O2p,1PO3i201mpB1120i213st'!s3$1g008Nf5Q10Q!tH$:CS17Q14!t9+f0g00:eS18!s9+g00;ES19g00;bS1:g00<?S1;g00=\S1<g00>:S1=g00>_S1>O1O1S1?O2S1@g00?DS1Ag00?aS1BQ1Bg00@>S1Cg00A[S1Df7O1O2S1EQ18Q11g00C>S1Fg00C\S1G!s<%Q19f7Q!t:$D9S1HQ1=!s%$!t;&I!s,%JO2g00D^S1Kf7g00FES1Lf2f7O2S1M!sC$GcS1Ng00IES1OQ!s%7g00IdO1!s$1S1Pg00JCS1QQ!s1$KfS1Rg00MFS1S!ti$Q1H!t^+TO2S1UO1Q1MO3Q1EO3n010!s#$2!x{%V!sX$>O1!td$MdS1WQ1AQ1BQ1EQ1VO2Q1CO2Q1@O2O2Q1?Q1V!si01S1XO2S1Y!sN$!sk$NAS1ZQ!yu&!yP+8Q!s;'O2S1[Q!vx$NaS1\g00O?S1]f7f2O2O1S1^Q1W!w6'FQ19!s2+g00PcS1_f7O!wQ+!wI'=Q1IO1S1`!uq%aO1S1b!u+%AQ1MQ1Lg00QAS1cg00RbS1d!t?'Q1A!sp&!u~$!sZ%M!vH3e!v3$<!t4&fQ1X!sO%^O2!tz-GQ1U!sq,!u2$!s\%`O1Q1;O2S1gQ1YO2S1h!vo&!sb2?!s],f!sX&i!sX$O2Q1T!sU2g00TIS1jO2S1kQ!sy%!sJ/k!sq'?!sq&l!sq+!y?%!zz'O1S1mQ1X!xK1!s4M!sa1101S1n!t2'H!t2-o!tK%8Q1[g00TgS1pQ!~1$UDS1q!wq$Af6g00VhS1r!z=&O1S1s!sB$E!y}&!uS$WQ1iQ1s!vN&e!u^'n!x1%!zJ$XCS1t!zJ'!w\%Q1sO4Q!s<,nQ!tF&!{Y%n!tB+O4S1u!u\3u!u\3vg00XcS1wg00ZBS1xQ11p,!}J$[_Q1jf0g00]<Q1Ag00^\g00`@O2O4S1y!tM$8g00aaQ!s^+O3S1zQ!{|$c@S1{g00dgS1|Q1cQ1df:f5!v-%}O1f1f0O3O1g00fKS1~p,1Rf7!v}&zg00gnS20f0!sH$iMS2!t/$f3Q1}Q10f9!ti$joS22Q14O1O2i223st2pB0122S23f7O5!}m$0g00kQS24!s~%koS25g00mRS26f0f1Q1}O4g00o2S27p,1Rp,3layg010RS28g0122g013Qg015:!v&$16Vf0O1!},-1f0O2i231c!tO$3S29g018=S2:f5g019^S2;g01;CS2<f3!~Y-!yw,O1S2=!v?$2>f1O3O2S2?f<f5Q1tQ24Q11f0Q1jO4S2@f4!#7z'!s/+g01;cS2Af4!tg,S2BQ2AQ1:!s+$!#3v-!s%/a!#7Q2!y\$S2C!yo$CQ1Df<!#3d$!t$/DO2Q2BQ2D!#3t12EQ1jO2Q1jQ2E!zB1f:O9i241xi253ridn2001124000121122125!}`?i261r!w$$6O5i273cnti286neede!st47128p,3recf2g01<@S2F!u~$A!uK$BQ1XQ1E!uM%rO2S2GO1S2HQ2GQ10!{G%!#8S,9!wD%2S2IQ!zL&2f1Q10f8f0Q!zF+!z?'Jf6O5Q!#>W0g01=fS2Kf1Q!tX3!#5p-!#=C&9Q1JO2Q1Kf9Q1Lf4f9O2S2LO2Q1NQ1PQ1Q!s+$RQ1Sf9Q1TO2O1Q2LO3!w},9!wq%M!#<'32N!#88-!#;~&2MQ2NO!#;~32N!#;~12OQ2M!vW+O1S2PO2S2QQ!|P/Q2:f3Q2;Q1j!uq$?ES2!sA&f2!}0$!u{G:!u{+:Q1Lf5f:O2S2S!u{8:!u{+S!u{/:!u{%T!u{5U!u{8TQ2U!u{6U!u{3VQ2T!u{0W!sb$VO7S2XO3f:f3g01@eS2Y!ug%O3S2ZQ2VQ2AQ2!#@L,S2[f8O9Q1w!#6J+g01BES2\g01CbS2]O1Q11f7pB0000O5S2^i291gn1!{Y'21112900!|@3:3idx!zT$:i2;3st1!s3$;f4O5!#8_0f4f1!{/,i2<2mo!t-%<!t-'000!sd$<i2=2st!s2$=!{l$!{N$9Q1@!#:-&!wD'6!uX%_!xM96!xM+6Q1Lf1f6O2S2`!xM86!xM$S2aO1Q2`O3Q2_!xA5b!xA8_Q2b!xA6b!xA3cO2S2d!#=?%S2e!tw$8Q!#JJ$!~n/f0Q!#DW8[!uX$\Q1]f8f3!y-%f!#DB:Q1_f8!#3c$8Q!#Cx,Lf3f8O2S2gQ1L!#<+%!st&Q1Af8!#Cw12g!u|3h!#Bb&!w:78!w:+8Q2g!w188!w1&iO1Q2g!|[/8!x=%j!w@5k!w@8jQ2k!w@6k!w@3l!u@%fO!#Eh02i!#Eh1g!s|'lO2S2mO2S2nO!#Ec32i!#Ec+iQ2mO!#EX52i!#7v%oQ!si%!sE-2o!sa$l!sa+mQ2l!#:8>!s4?!sa1101S2pQ!#D|-Q1p!t=$!#Dr&7Q!#Dm-2!s=$2j!#Dm32q!uX%!x\&?Q2p!y#%O2Q!#Dh32q!#Dh-2p!#Dh+2j!s_$!#Dh+2r!u63r!u61!#4W/Q!#D;&Q1z!{_${Q!#Cx';f6!u9%s!#Cx+Q!#Cs%8!ut&zQ!#Cn$!#<C&5Q2sQ10f:!#<D4f8!#CZ&Q24!s`$5Q!#CK%2sO4!#9t18Q29Q2:f7Q!#B-&f=f7Q!#As8Q!#A_+!#A+,=!#A+4t!#A+%t!{e3u!#A++!#HH1f;O9!#@xR!#@s&!#@b=3!#<-22lQ2j!#:/'S2vO1S2wQ2v!#@]5!#@S+4f1Q!#GU&!#@</Q!#@7$WO2!#=m35!#=m&Q!#=hU;!#4,';Q1Lf6f;O2S2xO!#466;!#=h'x!#43-;!wR%y!#434z!#437yQ2zO!#434z!#432{Q2y!v_+O1!s_${O7O3f;f5Q2ZQ2{Q2AQ2{!t4,f9!#=O1Q2\Q!#=E&8!#=E&!#==B!#=6$!#=/%5!#=/2!#\~$f0Q1vQ1[!#9o,!#:5%!#:#2f0!}XL<f7!}X%|!}X59!}X:6Q2|Q10f;!}X69!}X=|!}X<8!}X,>f8!}XP!}L&}!}[1~!}[&~!y5230!}[+3!wH2f<!}[s!wz'!wa%1g01EIS3!wN$!#R8&1EcS32O3S33!w_3>f9!w_$34O1f2!v<$1S35!v,$!#?w/zf0!ww'=!ww/3!ww,:!sz&@f;!sz%6Q10f?!x,6=O5S37!x063f4Q36!x0<<Q2;Q2<f6Q!#Qy$!x<&Bf<Q2@f7!x<7!#]N/S38!xK6B!sA%9!xK03:O2Q38Q3:!xK3;!xK,;!xK2@!xK9S3<!xN@!x2&g01FCS3=g01F_Q18Q32!wK637Q!su3!#go&>1b!w#$>!vl&2f3!wY&?f:!#<d$!w:+O2!wE-!~?,!wU&f0!wH:=!wH&7!wH1Cf=Q2@f8!wH9!#Dw,S3>!wH6C!#;G33?O2Q3>Q3?!wE3@!wE,@!wE2A!wE9!|2,0Q24f@g01G=S3Af>Q2@g01H_S3Bg01JBS3Cg01KgS3DQ2@Q!#kr$>O2!uM99!t~/E!uM6D!uM5FO2Q3EQ3F!uM3G!uM,G!#8~13HQ2:f>g01MIS3Ig01NhS3JfEg01PPS3K!t/'g01R7S3LQ2Af:!tD/Mg01S^S3N!uI%!#[0+1Q1jO4O2g01U@S3OQ2Ag01VdS3PQ3MO1Q3P!ur63M!uc6E!uc5QO2Q3MQ3Q!uc3R!uc,R!uc1O1S3S!t^$XFS3TQ3S!#p:$!s$'!#5b$g01YjS3UfD!#L6$g01[LS3V!zl3>!zl&8!zl0S3WQ2@O3S3XfDO2f9O2Q3XO3O3O4S3Yf>!sQ$9Q3YO5!xl%!|-%!{x03WfD!yW$f9Q3HfBO9!y}%ei2?1n!tu$?i2@2m!#R$$@f!#`J%A1p!zb&A01!zb%012?pB212AQ20f!tu%6n0112>01!#8Q&212>i2B2Hz!sv$Bi2C1!s1%CQ18p-0g01\kS3ZQ11Q33!#3</Q35!#7b&;!#7b-1!#7b+8Q34Q10f=!#\S53[f;!#<^71f2Q34!#7T;:!wD&4!#320@f:Q2@f5!|c95!yW/\!y~6@!y~5]O2Q3\Q3]!y~3^!y~,^!#321>!#<vU!xO$!#xE'!w@$1!w/1!#<L1=f8!#;P$_!#A,4:O!#A,87Q3_Q10f<!#;~5:!#A,;3_!wM<9!#A,+?f9!#A,O?!v~%`!w51a!#A,$3a!w53b!w5,!#XA1f=!w5US3c!w8+12C!sC-101e!w>+!#EX43c!#Ah&!}I&!s5$8!s+$7!}>%!}93C12C!}9%p,4Hrecf2Q!#ey:!#LB+3f1Q!#eX7Q!#c&54!#L;+!#`D$4Q!#`4%!#_|$2^!#I4O4!th%g01]KS3dQ1jf0O2g01]g!#7|$2g01^IS3eg01^mS3f!s=&Q!sS%!x8$gQ19!s=&O3Q19f2!x0&8Q3eQ3ff3!sY/3!#5a+!v--f!#3J+f6Q!#32&!#OI36!#NsG>!#Ns'>Q1Lf9f>O2S3hO!#Ns6>!#Ns&3hO3Q2}!#Nd33i!#Nd7}Q3iO!#Nd33i!w31Q2}!#Na,O2S3j!xA49!#QV47f0!uaJ?!ua+?Q1Lf:f?O2S3k!ua8?!ua+kO3Q3`!ua5l!ua73`Q3l!ua6!#\Q1S3mQ3`!#QG-3`Q3mO7O3!#38$Y!uM%O3Q3mQ2AQ3m!#QO,=!#QO=<!#QOK!#C%$1Q3ff4!z2$p-!{E&_Ig01_iS3nO1g01`UQ!s0&a5Q11f1!{O$aSQ11!s<$b1S3og01bUS3p!s;'c@S3qg01c_S3rQ3rg01d?S3sg01d_S3tQ!sQ&Q3qQ!sG$Q!sB$eCS3u!tT%en!w}$!zM$vg01fQg01g!x:%jO2S3wO4g01g[S3xO7Q22Q3rO1Q3o!t%7Q!t@9Q!t;$Q3wg01h;Q3vO4Q!st/g01hb!s_7f3O6O8O8g01iF!sG,s!v9$ihf0f2g01jZ!~6$ZO2Q3!#|D$1k4f0f2O2Q3ZO3dg01k`!uH%f1O3O4i2D4__ffpB212Di2E8__varmap!s8$Ei2F5__wit!s5$Fi2G4__x!#4V$Gi2H4__p!s4%H!x=%Q3f!#u5%Q3gf3!$5X-pB112G!s+$Hf0!#BQ'!#3`$9f7Q10f>!#;Y5<!#84&f6f1f5O4i2I7__arith!te$Ii2J1H!sT$Jf0O1!#4{%4O2Q3jQ12!#4Z&!#5/%!$5y1!~R4;!~R59f0f8!~RHA!~R+AQ1Lf<fAO2S3y!~R8A!~R+y!#]&-A!#4;$z!~a5{!~a8zQ3{!~a6{!~a3|Q3z!~a0zQ3|O7O3S3}fAf;Q2Y!u_%O3S3~Q3|!~g$|!#>V,40f?O9S41!~m<>!~m=!#Nb+4f=Q3Af;Q3~Q3BQ3CQ3DQ3~!#NK%;O2Q40!wO%3IQ3JfBQ!#Lo+Q3L!wK$!wB7B!wB+BQ1Lf=fBO2S42!wB8B!wB'42O3Q39!w3443!w389Q43!w354!sd1!$'W,S44Q!#NS'2Yf:f1f9O3O2Q3O!v~$PQ44O1S45Q45O2Q3TQ45!#M#6Q3Uf!z;%LQ!#Lu'3}Q3~O3S46fAO2Q3|O2Q46!#LV%47!#ZD$Q3|Q47O5!#J8$!{k%41!#L:'K1a!t0$K!|I%=i2L1!#wT%L01!x,%K00!|x$L!|s,n200212>000!sL%000!s'$i2M2b!sU%M!#LC&N4H!#y2&N!#@r-!#Ls/1!#Ls&!#?i5Q2e!#u}D6f1O2O1S48!#u}>6!#u}$6!#u},2`!#ut+!sk&Q1Af6!x5,!sP$2`!y:3!$9X&2c!sG$4!#nI&!#rx'a!y[/9Q1gQ2dO2S4:O!#sp4a!#sp/d!tk%T!sJ4jO2S4;Q!si%!sE-4;Q!#sp%!sa&mQ2c!#HL>!s4?!sa1101S4<!#sp?5!#sp/4=!vu$_!#sp34=!uX%!vX&?Q4<O!#sp;4=!#sp-4<!#sp,_!s_$!#sp+4>!u62!s70!#spN9f4!u9%?!#O746O!#O783Q4?!#JE'!#N{74?!#N{3?!#ly$!#NjD2yO!#N[-4@!#N[$4@!zL3A!#N['4A!v,1f9!#s?w!#q]32cQ2_O!#9Z&S4BO1Q4B!#Mx?!$4i%7!#>755!#sP:w!#sP53!#sP;PQ2MQ2OO7O3f9f3Q2ZQ2OQ2AQ2O!#Fc,7!#Fc=6!#q4W3!#q48!#Qb$!#[z$1O!#?}&g01l?!uH,!w#&5f4f3f2f1O8!#7V'O2Hk!sc$Oi2P4bail!s4$Pi2Q1!s?%Qi2R3req!s3$Ri2S2s!#S6$S!s+$=o").
Qed.
End AllocGroup.

Lemma alloc_slot_ok : forall lay fuel st sc req (k : mstate -> Z -> Malloc.M R) bail,
  (forall st' idx, 0 <= idx -> oktree (k st' idx) P) -> oktree (alloc_slot lay fuel st sc req k bail) P.
Proof.
  intros lay fuel. induction fuel as [|f IH]; intros st sc req k bail Hk; cbn [alloc_slot]; [exact I|].
  apply try_avail_ok. intros st1 first. destruct (negb (first =? 0)).
  - apply Hk. unfold ctz32. apply Z.log2_nonneg.
  - apply alloc_group_ok; [exact IH|]. intros st2 g. cbv zeta. apply queue_ok. intros st4. apply Hk. lia.
Qed.

Lemma malloc_small_ctrl_ok : forall lay st n (k : mstate -> option (aptr * Z) -> Malloc.M R) bail,
  (forall st' gi, oktree (k st' (Some gi)) P) -> oktree (malloc_small_ctrl lay st n k bail) P.
Proof.
  intros lay st n k bail Hk. unfold malloc_small_ctrl. cbv zeta.
  assert (Hs : forall sc, oktree (alloc_slot lay FUEL st sc n (fun st1 idx =>
              if idx <? 0 then k st1 None else match active st1 sc with Some gp => k st1 (Some (gp, idx))
                                                | None => SVis (EUndef UBadPtr) (fun _ => bail) end) bail) P).
  { intros sc. apply alloc_slot_ok. intros st1 idx Hidx. destruct (Z.ltb_spec idx 0); [lia|].
    destruct (active st1 sc); [apply Hk| exact I]. }
  repeat okcase; first [ apply Hk | apply Hs ].
Qed.

End Walk.

Lemma malloc_core_ok : forall lay st n, size_overflows n = false ->
  oktree (malloc_core lay st n) (fun r => snd r <> None).
Proof.
  intros lay st n Hn. unfold malloc_core. cbv zeta. rewrite Hn. destruct (MMAP_THRESHOLD <=? n).
  - cbn [oktree]. change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true. intros z Hz.
    destruct (negb (mmap_answer_ok _ _ z)); [exact I|]. rewrite Hz.
    match goal with |- oktree (match ?x with _ => _ end) _ => destruct x end.
    apply alloc_meta_ok. intros st' g. cbn [oktree snd]. discriminate.
  - apply malloc_small_ctrl_ok. intros st' gi. cbn [oktree snd]. discriminate.
Qed.

Lemma cmalloc_ok : forall cs n, size_overflows n = false -> oktree (cmalloc cs n) (fun r => snd r <> None).
Proof.
  intros cs n Hn. unfold cmalloc. apply oktree_sbind. eapply oktree_mono; [apply malloc_core_ok; exact Hn|].
  intros [st1 [[g idx]|]] H; cbn in *; [discriminate| contradiction].
Qed.

(* ------------------------------------------------------------------------- *)
(* The allocator's nodes in the word logic                                   *)
(* ------------------------------------------------------------------------- *)

Section PS.
Context {CE__ : Ceiling}.

(** A frame the allocator keeps: it may change the allocator's state and lps's memory, not the stdout state, the
    fd table or the file system. *)
Definition fstable (K : assnW (St:=PState)) : Prop :=
  forall s mo w tr s' mo', K s mo w tr -> ps_so s' = ps_so s -> m_fds mo' = m_fds mo -> m_fs mo' = m_fs mo ->
    K s' mo' w tr.

Lemma msysW_mm {St A} X n (dec : resp -> option A) (P : assnW (St:=St)) (Q : A -> assnW) :
  is_mm n ->
  (forall s mo w tr rsp mo' a, P s mo w tr -> m_fds mo' = m_fds mo -> m_fs mo' = m_fs mo -> ans_ok n rsp ->
     dec rsp = Some a -> Q a s mo' w tr) ->
  mspecW no_enomemG X P (msys n dec) Q.
Proof.
  intros Hn Hk. apply msysW_plain; [destruct n; first [exact I| contradiction]| destruct n; first [reflexivity| contradiction]|].
  intros s mo w tr rsp mo' evs a HP Hst Hd. destruct (stepG_mm n mo w rsp mo' evs Hn Hst) as (-> & Hfd & Hfs & Hok).
  rewrite app_nil_r. eapply Hk; eauto.
Qed.

Lemma is_err_errno_none : forall w, errno_of w = None -> is_err (bv_unsigned w) = false.
Proof.
  intros w H. unfold errno_of in H. unfold is_err, TWO64.
  destruct (Z.leb_spec0 (2^64 - 4095) (bv_unsigned w)); [discriminate|]. apply Z.ltb_ge. lia.
Qed.

Lemma dec_mmap_MmOk : forall len avoid rsp x, dec_mmap len avoid rsp = Some (MmOk x) -> x = bv_unsigned (eff_ret rsp).
Proof.
  intros len avoid [r ws zs us cs ci] x H. unfold dec_mmap in H.
  destruct ws; [|discriminate]. destruct zs as [|[a n] [|? ?]]; try discriminate.
  - destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
    destruct (errno_of r); discriminate.
  - destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
    destruct (_ && _ && _); [|discriminate]. injection H as <-. reflexivity.
Qed.

Lemma dec_mmap_none_MmOk : forall len avoid rsp x, dec_mmap_none len avoid rsp = Some (MmOk x) -> x = bv_unsigned (eff_ret rsp).
Proof.
  intros len avoid [r ws zs us cs ci] x H. unfold dec_mmap_none in H.
  destruct ws; [|discriminate]. destruct zs; [|discriminate].
  destruct us as [|[a n] [|? ?]]; try discriminate; destruct cs; try discriminate; destruct ci; try discriminate.
  - destruct (errno_of r); discriminate.
  - destruct (_ && _ && _); [|discriminate]. injection H as <-. reflexivity.
Qed.

Lemma dec_mmap_MmErr : forall len avoid rsp e, dec_mmap len avoid rsp = Some (MmErr e) -> errno_of (eff_ret rsp) <> None.
Proof.
  intros len avoid rsp e H. pose proof (dec_mmap_Some _ _ _ _ H) as [-> He]. cbn [eff_ret efferr eff0].
  rewrite errno_of_errno_ret by exact He. discriminate.
Qed.

Lemma dec_mmap_none_MmErr : forall len avoid rsp e, dec_mmap_none len avoid rsp = Some (MmErr e) -> errno_of (eff_ret rsp) <> None.
Proof.
  intros len avoid rsp e H. pose proof (dec_mmap_none_Some _ _ _ _ H) as [-> He]. cbn [eff_ret efferr eff0].
  rewrite errno_of_errno_ret by exact He. discriminate.
Qed.

Lemma dec_mprotect_rw_RgErr : forall addr len rsp e, dec_mprotect_rw addr len rsp = Some (RgErr e) -> errno_of (eff_ret rsp) <> None.
Proof.
  intros addr len rsp e H. unfold dec_mprotect_rw in H.
  destruct (dec_mprotect addr len rsp) as [[e'|[|]]|] eqn:E; try discriminate.
  destruct (e' =? ENOSYS); [discriminate|]. injection H as <-.
  pose proof (dec_mprotect_Some _ _ _ _ E) as [-> He]. cbn [eff_ret efferr eff0].
  rewrite errno_of_errno_ret by exact He. discriminate.
Qed.

Definition okans (e : ev) (z : Z) : Prop :=
  match e with
  | EMmap _ _ _ flags => (Z.land flags MAP_FIXED =? 0) = true -> is_err z = false
  | EMprotect _ _ _ => z = 0
  | _ => True
  end.

Variable X : list event -> Prop.

Lemma ev_step_W : forall e (K : assnW), fstable K ->
  mspecW no_enomemG X K (ev_step e) (fun z s mo w tr => K s mo w tr /\ okans e z).
Proof.
  intros e K HK.
  assert (Hupd : forall v, mspecW no_enomemG X K (mupd (set_brk_ps v)) (fun _ => K)).
  { intros v. apply mspecW_upd. intros s mo w tr H. eapply HK; [exact H| reflexivity| reflexivity| reflexivity]. }
  assert (Hmm : forall n A (dec : resp -> option A), is_mm n -> mspecW no_enomemG X K (msys n dec) (fun _ => K)).
  { intros n A dec Hn. apply msysW_mm; [exact Hn|]. intros s mo w tr rsp mo' a HKs Hfd Hfs _ _.
    eapply HK; [exact HKs| reflexivity| exact Hfd| exact Hfs]. }
  destruct e as [req|addr len prot flags|addr len|addr len prot|p c h|w0]; cbn [ev_step].
  - destruct (req =? 0).
    + eapply mspecW_seq; [apply Hmm; exact I|]. intros r. eapply mspecW_seq; [apply Hupd|]. intros _.
      apply mspecW_ret. intros s mo w tr H. split; [exact H| exact I].
    + eapply mspecW_bind with (Q1 := fun s0 s mo w tr => K s mo w tr /\ s = s0);
        [apply mspecW_get; intros s mo w tr H; exact (conj H (eq_refl s))|]. intros s0.
      eapply mspecW_bind.
      { apply (msysW_mm X (NBrk req) _ (fun s mo w tr => K s mo w tr /\ s = s0) (fun _ s mo w tr => K s mo w tr /\ s = s0)); [exact I|].
        intros s mo w tr rsp mo' a [HKs ->] Hfd Hfs _ _. split; [eapply HK; [exact HKs| reflexivity| exact Hfd| exact Hfs]| reflexivity]. }
      intros [|].
      * eapply mspecW_seq; [eapply mspecW_pre; [apply Hupd| intros s mo w tr [H _]; exact H]|]. intros _.
        apply mspecW_ret. intros s mo w tr H. split; [exact H| exact I].
      * apply mspecW_ret. intros s mo w tr [H _]. split; [exact H| exact I].
  - destruct (negb (Z.land flags MAP_FIXED_Z =? 0)) eqn:Ef.
    + eapply mspecW_seq; [apply Hmm; exact I|]. intros a.
      apply mspecW_ret. intros s mo w tr H. split; [exact H|]. cbn [okans].
      change MAP_FIXED with MAP_FIXED_Z. rewrite <- (negb_involutive (Z.land flags MAP_FIXED_Z =? 0)), Ef. discriminate.
    + apply negb_false_iff in Ef. destruct (prot =? 0).
      * eapply mspecW_bind.
        { apply (msysW_mm X (NMmap addr len prot flags) _ K (fun a s mo w tr => K s mo w tr /\ exists x, a = MmOk x /\ is_err x = false)); [exact I|].
          intros s mo w tr rsp mo' a HKs Hfd Hfs Hok Hd. split; [eapply HK; [exact HKs| reflexivity| exact Hfd| exact Hfs]|].
          cbn [ans_ok] in Hok. apply Z.eqb_eq in Ef. specialize (Hok Ef).
          destruct a as [e|x]; [exfalso; exact (dec_mmap_none_MmErr _ _ _ _ Hd Hok)|].
          exists x. split; [reflexivity|]. rewrite (dec_mmap_none_MmOk _ _ _ _ Hd). apply is_err_errno_none. exact Hok. }
        intros a. apply mspecW_ret. intros s mo w tr [H (x & -> & Hx)]. split; [exact H|]. intros _. exact Hx.
      * eapply mspecW_bind.
        { apply (msysW_mm X (NMmap addr len prot flags) _ K (fun a s mo w tr => K s mo w tr /\ exists x, a = MmOk x /\ is_err x = false)); [exact I|].
          intros s mo w tr rsp mo' a HKs Hfd Hfs Hok Hd. split; [eapply HK; [exact HKs| reflexivity| exact Hfd| exact Hfs]|].
          cbn [ans_ok] in Hok. apply Z.eqb_eq in Ef. specialize (Hok Ef).
          destruct a as [e|x]; [exfalso; exact (dec_mmap_MmErr _ _ _ _ Hd Hok)|].
          exists x. split; [reflexivity|]. rewrite (dec_mmap_MmOk _ _ _ _ Hd). apply is_err_errno_none. exact Hok. }
        intros a. apply mspecW_ret. intros s mo w tr [H (x & -> & Hx)]. split; [exact H|]. intros _. exact Hx.
  - eapply mspecW_seq; [apply Hmm; exact I|]. intros a.
    apply mspecW_ret. intros s mo w tr H. split; [exact H| exact I].
  - eapply mspecW_bind.
    { apply (msysW_mm X (NMprotect addr len prot) _ K (fun a s mo w tr => K s mo w tr /\ exists b, a = RgDone b)); [exact I|].
      intros s mo w tr rsp mo' a HKs Hfd Hfs Hok Hd. split; [eapply HK; [exact HKs| reflexivity| exact Hfd| exact Hfs]|].
      cbn [ans_ok] in Hok. destruct a as [e|b]; [exfalso; exact (dec_mprotect_rw_RgErr _ _ _ _ Hd Hok)| eauto]. }
    intros a. apply mspecW_ret. intros s mo w tr [H (b & ->)]. split; [exact H| reflexivity].
  - apply mspecW_munr.
  - apply mspecW_munr.
Qed.

Lemma membed_W : forall {R} (t : stree ev Z R) (P : R -> Prop) (K : assnW), fstable K -> oktree t P ->
  mspecW no_enomemG X K (membed t) (fun r s mo w tr => K s mo w tr /\ P r).
Proof.
  intros R t. induction t as [r|e k IH]; intros P K HK Ht; cbn [membed].
  - apply mspecW_ret. intros s mo w tr H. split; [exact H| exact Ht].
  - assert (Hpk : match e with EPeek _ _ _ | EUndef _ => True | _ => False end \/ forall z, okans e z -> oktree (k z) P).
    { cbn [oktree] in Ht. destruct e as [a|a len prot flags|a len|a len prot|p c h|w]; cbn [okans]; [right..|left; exact I|left; exact I].
      - intros z _. exact (Ht z).
      - destruct (Z.land flags MAP_FIXED =? 0) eqn:E; intros z Hz; [exact (Ht z (Hz eq_refl))| exact (Ht z)].
      - intros z _. exact (Ht z).
      - intros z ->. exact Ht. }
    destruct Hpk as [Hpk|Hpk].
    + destruct e; try contradiction; intros s mo w tr _; exact I.
    + eapply mspecW_bind; [apply ev_step_W; exact HK|]. intros z. apply mspecW_pure. intros Hz.
      apply IH; [exact HK| exact (Hpk z Hz)].
Qed.

Lemma raw_malloc_W : forall n (K : assnW), fstable K -> size_overflows n = false ->
  mspecW no_enomemG X K (raw_malloc n) (fun r s mo w tr => K s mo w tr /\ r <> None).
Proof.
  intros n K HK Hn. unfold raw_malloc.
  eapply mspecW_bind with (Q1 := fun s0 s mo w tr => K s mo w tr /\ s = s0);
    [apply mspecW_get; intros s mo w tr H; exact (conj H (eq_refl s))|]. intros s0.
  eapply mspecW_bind.
  { eapply mspecW_pre; [apply membed_W; [exact HK| apply cmalloc_ok; exact Hn]| intros s mo w tr [H _]; exact H]. }
  intros [st' p]. cbv beta iota. apply mspecW_pure. intros Hp. cbn [snd] in Hp.
  eapply mspecW_seq with (R := K).
  { apply mspecW_upd. intros s mo w tr H. eapply HK; [exact H| reflexivity| reflexivity| reflexivity]. }
  intros _. apply mspecW_ret. intros s mo w tr H. split; [exact H|]. destruct p; [discriminate| contradiction].
Qed.

Lemma raw_free_W : forall p (K : assnW), fstable K -> mspecW no_enomemG X K (raw_free p) (fun _ => K).
Proof.
  intros p K HK. unfold raw_free.
  eapply mspecW_bind with (Q1 := fun s0 s mo w tr => K s mo w tr /\ s = s0);
    [apply mspecW_get; intros s mo w tr H; exact (conj H (eq_refl s))|]. intros s0.
  eapply mspecW_bind.
  { eapply mspecW_pre; [apply membed_W; [exact HK| apply oktree_true]| intros s mo w tr [H _]; exact H]. }
  intros st'. apply mspecW_upd. intros s mo w tr [H _]. eapply HK; [exact H| reflexivity| reflexivity| reflexivity].
Qed.

End PS.

(* ------------------------------------------------------------------------- *)
(* The lift to gzio's state                                                  *)
(* ------------------------------------------------------------------------- *)

Section Lift.
Context {CE__ : Ceiling}.
Variable X : list event -> Prop.

Lemma set_p_gs_p : forall s, set_p (gs_p s) s = s.
Proof. intros [p fds fs]. reflexivity. Qed.

(** A spec of [c] on [PState] is a spec of [lift c] that leaves the ghost alone. *)
Lemma mspecW_lift_at {A} (c : Monad.M PState A) (s0 : GSt) (P : assnW (St:=PState)) (Q : A -> assnW (St:=PState)) :
  mspecW no_enomemG X P c Q ->
  mspecW no_enomemG X (fun s mo w tr => s = s0 /\ P (gs_p s) mo w tr) (lift c)
    (fun a s mo w tr => exists p, s = set_p p s0 /\ Q a p mo w tr).
Proof.
  intros H s mo w tr [-> HP]. unfold lift. apply twfW_ebind.
  eapply twfW_mono; [exact (H (gs_p s0) mo w tr HP)|]. intros [a p] mo1 w1 tr1 HQ. cbn. exists p. split; [reflexivity| exact HQ].
Qed.

(** A frame on [GSt] the allocator keeps: the ghost, the stdout state, the fd table and the file system. *)
Definition fstableG (K : assnW (St:=GSt)) : Prop :=
  forall s mo w tr p' mo', K s mo w tr -> ps_so p' = ps_so (gs_p s) -> m_fds mo' = m_fds mo -> m_fs mo' = m_fs mo ->
    K (set_p p' s) mo' w tr.

Lemma lift_W : forall {A} (c : Monad.M PState A) (K : assnW (St:=GSt)) (R : A -> Prop),
  fstableG K ->
  (forall Kp : assnW (St:=PState), fstable Kp -> mspecW no_enomemG X Kp c (fun a s mo w tr => Kp s mo w tr /\ R a)) ->
  mspecW no_enomemG X K (lift c) (fun a s mo w tr => K s mo w tr /\ R a).
Proof.
  intros A c K R HK Hc. apply mspecW_pointwise. intros s0 mo0 w0 tr0 H0.
  eapply mspecW_conseq; [apply (mspecW_lift_at c s0 (fun p mo w tr => K (set_p p s0) mo w tr)); apply Hc| |].
  - intros p mo w tr p' mo' Hp Hso Hfd Hfs. exact (HK (set_p p s0) mo w tr p' mo' Hp Hso Hfd Hfs).
  - intros s mo w tr (-> & -> & -> & ->). split; [reflexivity|]. cbv beta. rewrite set_p_gs_p. exact H0.
  - intros a s mo w tr (p & -> & HKp & HR). split; [exact HKp| exact HR].
Qed.


Lemma drv_free_W : forall p (K : assnW), fstableG K -> mspecW no_enomemG X K (drv_free_g p) (fun _ => K).
Proof.
  intros p K HK. unfold drv_free_g. eapply mspecW_post; [apply (lift_W (raw_free p) K (fun _ => True)); [exact HK|]|].
  - intros Kp HKp. eapply mspecW_post; [apply raw_free_W; exact HKp|]. intros u s mo w tr H. split; [exact H| exact I].
  - intros u s mo w tr [H _]. exact H.
Qed.

Lemma g_malloc_W : forall n (K : assnW), fstableG K -> size_overflows n = false ->
  mspecW no_enomemG X K (g_malloc n) (fun r s mo w tr => K s mo w tr /\ r <> None).
Proof.
  intros n K HK Hn. unfold g_malloc.
  eapply mspecW_bind; [apply (lift_W (raw_malloc n) K (fun r => r <> None)); [exact HK| intros Kp HKp; apply raw_malloc_W; assumption]|].
  intros [b|]; cbv beta iota; [|apply mspecW_pure; intros []; reflexivity]. apply mspecW_pure. intros _.
  unfold pick_z.
  eapply mspecW_bind with (Q1 := fun _ s mo w tr => K s mo w tr).
  { eapply mspecW_bind with (Q1 := fun _ s mo w tr => K s mo w tr); [apply mspecW_pick; auto|].
    intros bs. apply mspecW_ret. auto. }
  intros a. apply mspecW_ret. intros s mo w tr H. split; [exact H| discriminate].
Qed.

Lemma g_free_W : forall o (K : assnW), fstableG K -> mspecW no_enomemG X K (g_free o) (fun _ => K).
Proof.
  intros [p|] K HK; cbn [g_free]; [|apply mspecW_ret; auto].
  eapply mspecW_post; [apply (lift_W (raw_free (fst p)) K (fun _ => True)); [exact HK|]|].
  - intros Kp HKp. eapply mspecW_post; [apply raw_free_W; exact HKp|]. intros u s mo w tr H. split; [exact H| exact I].
  - intros u s mo w tr [H _]. exact H.
Qed.

End Lift.
