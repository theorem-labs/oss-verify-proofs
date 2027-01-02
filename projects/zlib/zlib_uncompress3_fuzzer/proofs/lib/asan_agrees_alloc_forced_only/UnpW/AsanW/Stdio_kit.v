(* reloc-zl14c 2fdc581a2a8c702a277db17ed7281d83 *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Export Stdio_pure.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Stdio_kit () := KReplay.lz_vm "##;wI47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3ivlI45stdpp9bitvector;definitions2bv00K!tq+7Numbers7BinNums1N02!sD=8positive!sKI3!v%<6option00C;!v's4UnpW5AsanW9Stdio_kit7CANSEC16ashenv!tf25Logic3and!wd{4Step8rw_cellsC:!uk~4AImg5asegs!xU>Z!x0I1K!{3A2I!{3yCells4cell00K!t1~!t1%1C!|A@7Z_to_bv!v&B1!tw~!tw&4!x@@1!#3`~5munch!t0~e5wmono!~o~!~o77ashsafe!uO~e=disjoint_fromK!#4&;!x-~meB!#4'&_transportC56Stdlib6ZArith6BinInt1Z6of_natC!{6~:!tZ%size".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Definition FMT_FP_DEPTH : Z := 4640.
Definition fmt_fp_entry : Z := 0xc3ed4.

(* [comment removed for export] *)
Definition ICPT_DEPTH : Z := 2240.

Lemma rw_cells_bytes_at' : forall segs m A cs, rw_cells segs m A cs -> bytes_at segs m A (cells_bytes cs).
Proof. intros segs m A cs [[_ H] _]. exact H. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition ashenv (m : word -> option byte) : Prop :=
  rt_got m /\ rt_got_ric m /\ rt_shbase m /\ rt_inited m /\ rt_layout m /\ rt_real_mem m
  (* [comment removed for export] *)
  /\ rt_real_printf m /\ rt_real_wcslen m /\ rt_real_read m
  /\ rw_cells asegs m 0xd1f00 [C8 (Z_to_bv 64 0xc2ab8)]
  /\ rw_cells asegs m 0xd1fd8 [C8 (Z_to_bv 64 0xc6d3c)]
  /\ rw_cells asegs m 0xd1ee8 [C8 (Z_to_bv 64 0xc63b4)]
  /\ rw_cells asegs m 0x16a4f8 [C8 (Z_to_bv 64 4294967296)]
  /\ rw_cells asegs m 0x16a5a0 [C8 (Z_to_bv 64 0x101010101010101)].

(* [comment removed for export] *)
Definition ashsafe (W : list (Z * Z)) : Prop :=
  disjoint_from W 0xd0168 48 /\ disjoint_from W 0xd0ce0 8 /\ disjoint_from W 0xd2028 16
  /\ disjoint_from W 0xd8978 8 /\ disjoint_from W 0xd9658 2 /\ disjoint_from W 0xd9660 24
  /\ disjoint_from W 0xd1f18 16 /\ disjoint_from W 0xd1ee8 8 /\ disjoint_from W 0xd1ef8 8
  /\ disjoint_from W 0xd1f00 8 /\ disjoint_from W 0xd1fd8 8 /\ disjoint_from W 0xd1ee8 8
  /\ disjoint_from W 0x16a4f8 8 /\ disjoint_from W 0x16a5a0 8.

Lemma ashenv_transport : forall W m m', ashenv m -> munch W m m' -> wmono asegs m m' -> ashsafe W -> ashenv m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_Stdio_kit ()) [] "#$sap%1p%2p'2g0000g000PO1g0020S10g002SS11g0031S12Q!s%1g003VS13O1O1O1S14O1S15!s2%6O1S17!sq$4;Q10Q11Q!sG%8O1O1pB1000S19Q19g004]S1:f1!sU$6SS1;g006nS1<g008RS1=f2g00::S1>!tL/:XS1?!s4$?Q!s/,2!s%7!sD+!t|$S1@O1S1AO1S1BO1S1CO1S1DO1S1E!uD%!s$7S1Fg00;=S1Gg00;]S1Hg00=@S1Ig00>cS1JQ17Q!tr-!td1?!s;1!sD5!s/%3!tL;K!s,%L!sB42O1Q1GQ1HQ1IQ!tS9?!vB=!s>%BO1!s$B!t4[?!sJ1A!su%S1M!t<?S1N!t?G!vV/2!tK1!t,2S1OO1S1PO1S1Q!s?-!t3C!ss%P!ss0!sZF!t1-S1RO2!{A$?IS1SQ1HO1O3!s$,S1TO4Q1;Q1<Q1=f2!sr42!vw1!s5+!zi@U!tp7!vG5O!sZ/V!s/$!uT$!tu'S1W!tk2N!uqC!s%D?!s%O!{t:!u',X!sGA!uG5Y!w48!ur$S1Z!uT%g00?i!uV$8!sG$3!sm%S1[!ut'[!sy,O3S1\!s{2R!wE:!s%}!u~E!s$C!{=5g00AL!uo%]!sA']!uo/O3S1^!z|>!#3w7!sD/C!tbAS1_!}TF!#3w:?!s2-@O1S1`O1S1aO1S1b!t+%cO1S1d!tN<!~G@?!tM:!s2%!t$$e!t$A!yW/f!vdA?!s54!s%+D!s{'S1gO1S1h!s4'i!t@/S1j!uA@!s%52!s21bO1!s$@!vJC!sx5!v\5!wa$k!u#'l!t:A!v\/m!zBG!t;+g!so'S1n!s~/S1o!x]O!s2+!yWB!#4%+pO4S1q!xVB!ta2r!taX!s22`!tp<!s$,!tz2s!#:3C!yv2t!#=CB!x[2!s+%!xSJS1u!|/G!s/%h!st5S1v!{eI!vx2!}xJS1w!tm&!xLC!s%%!#CJ3S1x!#<Fc!s%D6O1S1y!uD8!s$C!ud2zO4!#@=A!ug+K!sv7S1{!#@-?!sv8!s>~!s>=!vMY!s$S!v}2|O4O2!s$9g00AjS1}f4f3f2O3g00CLS1~Q1=f4f3!s7$DnS20f6O1Q1:f5!#N+&!s+/f0!x,&4Q1FQ!#EW05Q1UQ!#C}05Q1NQ!#Ao05Q1ZQ!#A,05Q1RQ!#>M05Q1_Q!#:z05Q1jQ!#7W05Q1oQ1pO4S21!s<0rQ!#4505Q1tQ!~h15Q1vQ!}4'!se2xQ!zg-5Q1{Q!vx?!sa,6!ux56!ux56!ux56!ux56!ux56!ux56!ux,!tV1!ux36!ux56!ux0!se1!ux06!uxAQ1}f8f7f6O3Q!yf%8f7O3Q20f:!ya%9!ya@8!vT59!vT59!vT59!vT59!vT59!vT59!vT,3!s<0!vT39!vT59!vT0!se1!vT09!vTC!s_':!uc5:!uc5:!uc5:!uc5:!uc5:!uc,!s<1!uc3:!uc5:!uc0!s?1!uc0:!uc?Q1}f<f;f:!y7+<f;!y7%>!y7%=!y7@<!v?5=!v?5=!v?5=!v?5=!v?5=!v?,5!s<0!v?3=!v?5=!v?0!se1!v?0=!v?A!s]'>!uN5>!uN5>!uN5>!uN5>!uN,6!s<0!uN3>!uN5>!uN0!se1!uN0>!uN=Q1}f@f?f>!xe+@f?!xe%B!xe%A!xe@@!v&5A!v&5A!v&5A!v&5A!v&,7!s<0!v&3A!v&5A!v&0!se1!v&0A!v&?!s['B!u95B!u95B!u95B!u9,8!s<0!u93B!u95B!u90!se1!u90B!u9;Q1}fDfCfB!x;+DfC!x;%F!x;%E!x;@D!um5E!um5E!um5E!um,9!s<0!um3E!um5E!um0!se1!um0E!um=!sY'F!t|5F!t|5F!t|,:!s<0!t|3F!t|5F!t|0!se1!t|0F!t|9Q1}fHfGfF!wi+HfG!wi%J!wi%I!wi@H!uX5I!uX5I!uX,;!s<0!uX3I!uX5I!uX0!se1!uX0I!uX;!sW'J!tg5J!tg,<!s<0!tg3J!tg5J!tg0!se1!tg0J!tg7Q1}fLfKfJ!w?+LfK!w?%N!w?%M!w?@L!uC5M!uC,=!s<0!uC3M!uC5M!uC0!se1!uC0M!uC9!sU'N!tR,>!s<0!tR3N!tR5N!tR0!se1!tR0N!tR5Q1}fPfOfN!vm+PfO!vm%R!vm%Q!vm@P!u-'!tD,Q!u'5Q!u'5Q!u'/!s9+!sr6!u80Q!u87!sS'R!tG5R!tG5R!tG5R!tG5R!tG2R!tG3Q1}fTfSfR!vW+TfS!vW%V!vW%U!vW@T!t{5U!t{5U!t{5U!t{5U!t{2U!t{5!sQ'V!t25V!t25V!t25V!t22V!t21Q1}fXfWfV!v,+XfW!v,%Z!v,%Y!v,@X!tf5Y!tf5Y!tf5Y!tf2Y!tf3!sO'Z!su5Z!su5Z!su2Z!su/Q1}f\f[fZ!u[+\f[!u[%^!u[%]!u[@\!tQ5]!tQ5]!tQ2]!tQ1!sM'^!s`5^!s`2^!s`,Q1}f`f_f^!u1+`f_!u1%b!u1%a!u1@`!t<5a!t<2a!t</!sK'b!sK2b!sK'Q1}fdfcfb!t_+dfc!t_%f!t_%e!t_@d!t#2e!t#/gfffe!t#+gff!t#%iO1Q1;g00FeS2?fjQ1FQ1>Q1kO1S2@O3Q1;Q!s>%U!s>$4O1S2A!s>/_!s>$5O1S2B!s>/NQ!sN1Z!#_W&!$$X$2C!sC/R!sC$aO1S2D!s>/jQ!s{1o!s{$S2E!s9,r!t62t!s62v!s6,!s\-x!s<%!s3%{!s3$!#6>+!s$1Q1:fiO1f0Q2?flQ1FQ!v7-mQ1U!t?/mQ1_!u&/m!v#2mQ1ZQ!ur-mQ1RQ!uj-m!uj2m!uj,F!s9,r!sy2t!s62!uj-!s\-!uj,m!ujE!s[$n!uT2n!uT2n!uT2n!uT2n!uT2n!uT2n!uT,G!s9,r!sy2t!s62!uT-!s\-!uT,n!uTAQ1:fm!x>'p!uX2q!uX2q!uX2q!uX2q!uX2q!uX2q!uX,H!s9,r!sy2t!s62!uX-!s\-!uX,q!uXC!sY$r!uB2r!uB2r!uB2r!uB2r!uB2r!uB,I!s9,r!sy2t!s62!uB-!s\-!uB,r!uB?Q1:fq!wr't!uF2u!uF2u!uF2u!uF2u!uF2u!uF,J!s9,r!sy2t!s62!uF-!s\-!uF,u!uFA!sW$v!u02v!u02v!u02v!u02v!u0,K!s9,r!sy2t!s62!u0-!s\-!u0,v!u0=Q1:fu!wN'x!u42y!u42y!u42y!u42y!u4,L!s9,r!sy2t!s62!u4-!s\-!u4,y!u4?!sU$z!tv2z!tv2z!tv2z!tv,M!s9,!tv0z!tv2z!tv0!s\-!tv,z!tv;Q1:fy!w&'|!tz2}!tz2}!tz2}!tz,N!s9,!tz0}!tz2}!tz0!s\-!tz,}!tz=!sS$~!td2~!td2~!td,O!s9,!td0~!td2~!td0!s\-!td,~!td9Q1:f}!v^&p+01A!tk1p+01B!tn1!s9&!tq'P!s<0!tt/!s9&t!s95!tz-!se1!t}+!s6&!u$9!sW'C!tg5C!tg,Q!s<0!tg3C!tg5C!tg0!se1!tg0C!tg7Q1:!u'$!vj-E!tn5F!tn,R!s<0!tn3F!tn5F!tn0!se1!tn0F!tn9!sU'G!tR,S!s<0!tR3G!tR5G!tR0!se1!tR0G!tR5!v@&F!v@-I!tY'!so,J!tV5J!tV5J!tV0!s9'!sr6!tc0J!tc7!sS'K!tG5K!tG5K!tG5K!tG5K!tG2K!tG3!v&&J!v&-M!tN5N!tN5N!tN5N!tN5N!tN2N!tN5!sQ'O!t25O!t25O!t25O!t22O!t21!uX&N!uX-Q!t95R!t95R!t95R!t92R!t93!sO'S!su5S!su5S!su2S!su/!u-&R!u--U!s|5V!s|5V!s|2V!s|1!sM'W!s`5W!s`2W!s`,!t\&V!t\-Y!sg5Z!sg2Z!sg/!sK'[!sK2[!sK'!t2&Z!t2-]!sR2^!sR'g00HOS2T!#S3$!sQ&!$,&1!s<&!#~]$S2U!s?3!#xe$S2V!s?3!#s?$S2W!s?3!#nC$S2X!s?3!#iq$S2Y!s?3!#eq$S2Z!s?3!#dK&[!s?3!#_'$S2\!s?3!#\=$S2]!s?3!#Yy$S2^!w&$!sw4!#VT$S2_!s<0!#VZ$S2`O2S2aO2S2bO2S2cO2S2dO2S2eO2S2fO2S2gO2S2hO2S2iO2S2jO2S2kO2g00HjS2l!sz&_!wf$!wP-p+01Yfffefa!x+&_Q1Fg00JYS2mg00K9S2nQ1TO1O1O3eO:Q2TQ2UQ2kQ!s|9UQ1Wp+01U!s|$]!s|,UQ2mQ2nQ1W!sr1VQ2j!sr:NQ1Yp+01Q!sr$U!sr,N!sr'Y!sr1WQ2i!sr:ZQ1\p+01M!sr$Q!sr,Z!sr'\!sr1XQ2h!sr:RQ!s1%I!sr$M!sr,R!sr'^!sr1YQ2g!sr:_Q1fp+01E!sr$Y!sr,_!sr'f!sr1ZQ2f!sr:jQ1mp+01A!sr$I!sr,j!sr'm!sr1[Q2e!sr:oQ1pfl!so$5!so,o!so'p!so+S2o!sr$\Q2d!sr:rQ1sfx!sr$A!sr,r!sr's!tc1]Q2c!so:tQ1uft!so$=!so,t!so'u!so1^Q2b!so:vQ1wfp!so$9!so,v!so'w!vE4aQ!u]&_Q2`!s{:xQ1zfh!s{$1!s{,x!s{'z!s{-!sf8{Q1|!#a|$!#6Z'_Q1{!sf'|!sf+O4!s$;!#7E%]O1ei203D14pB0120i213D13!s3$1f1f0O2n20010!s#$12!s/&i221H!sK$2i233D12!s3$3!sX+1!sX3!sS'43D11!s3$4!sSE53D1!s3%5!sSE62D9!s2$6!sRE72D8!s2$7!sRE82D7!s2$8!sRE92D6!s2$9!sRE:2D5!s2$:!sRE;2D!wg%;!sRE<2D!x-%<!sRE=2D!x$%=!sRE>2D!x#%>!sRE?2WM!s2$?i2@2MU!s2$@i2A3A!z$&Ai2B3A!z$&B!sx'1!sx<C3A!y{&C!sSED3A!y{&D!sSEE3A!y{&E!sSEF2A!y{%F!sREG2A!y{%G!sREH2A!y{%H!sREI2A!y{%I!sREJ2A!y{%J!sREK2A!wb%K!sREL2A!x%%L!sREM2A!x$%M!sREN2A!x#%N!sREO2m'!s2$Oi2P1m!s1$Pi2Q1W!s1$Qo").
Qed.

(* [comment removed for export] *)
Lemma ashenv_core : forall m, ashenv m -> rt_got m /\ rt_got_ric m /\ rt_shbase m /\ rt_inited m /\ rt_layout m /\ rt_real_mem m.
Proof. intros m (A1 & A2 & A3 & A4 & A5 & A6 & _). exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 A6))))). Qed.

(* [comment removed for export] *)
Lemma ashsafe_cons_high : forall lo hi W, 0x16a5a8 <= lo -> ashsafe W -> ashsafe ((lo, hi) :: W).
Proof. intros lo hi W H D. unfold ashsafe in *; cbn [disjoint_from]. repeat split; try apply D; lia. Qed.
Lemma ashsafe_cons_file : forall lo hi W, 0xd2038 <= lo -> hi <= 0xd8978 -> ashsafe W -> ashsafe ((lo, hi) :: W).
Proof. intros lo hi W H1 H2 D. unfold ashsafe in *; cbn [disjoint_from]. repeat split; try apply D; lia. Qed.
Lemma ashsafe_nil : ashsafe [].
Proof. repeat split. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition hull64 (lo hi RLO RHI : Z) : Prop :=
  RLO <= lo /\ hi <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO /\ RHI <= KEND.

Definition shclean (m : word -> option byte) (lo hi RLO RHI : Z) : Prop :=
  unpoisoned m lo hi /\ hull64 lo hi RLO RHI /\ wr_at asegs m (shad RLO) (shad RHI - shad RLO) /\ app_blk lo hi.

Lemma shclean_sub : forall m lo hi RLO RHI lo' hi',
  shclean m lo hi RLO RHI -> lo <= lo' -> lo' <= hi' -> hi' <= hi -> shclean m lo' hi' RLO RHI.
Proof.
  intros m lo hi RLO RHI lo' hi' (U & (H1 & H2 & H3) & W & AB) Hlo Hm Hhi. split; [| split; [| split; [exact W|]]].
  - eapply unpoisoned_sub; [exact U| lia| lia].
  - unfold hull64 in *. lia.
  - eapply app_blk_sub; eauto.
Qed.

Lemma shclean_hull : forall m lo hi RLO RHI, shclean m lo hi RLO RHI ->
  RLO <= lo /\ hi <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO /\ RHI <= KEND.
Proof. intros m lo hi RLO RHI (_ & H & _). exact H. Qed.
Lemma shclean_unpoisoned : forall m lo hi RLO RHI, shclean m lo hi RLO RHI -> unpoisoned m lo hi.
Proof. intros m lo hi RLO RHI (H & _). exact H. Qed.
Lemma shclean_wr : forall m lo hi RLO RHI, shclean m lo hi RLO RHI -> wr_at asegs m (shad RLO) (shad RHI - shad RLO).
Proof. intros m lo hi RLO RHI (_ & _ & H & _). exact H. Qed.
Lemma shclean_app_blk : forall m lo hi RLO RHI, shclean m lo hi RLO RHI -> app_blk lo hi.
Proof. intros m lo hi RLO RHI (_ & _ & _ & H). exact H. Qed.

(* [comment removed for export] *)
Lemma shclean_transport : forall W m m' lo hi RLO RHI,
  shclean m lo hi RLO RHI -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (shad RLO) (shad RHI - shad RLO) -> lo < hi ->
  shclean m' lo hi RLO RHI.
Proof.
  intros W m m' lo hi RLO RHI (U & H & WR & AB) MU WM D LT. split; [| split; [exact H| split; [eapply wr_at_transport; eauto| exact AB]]].
  eapply unpoisoned_munch; [exact U| exact MU|].
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6).
  assert (S1 : shad RLO <= shad lo) by (apply shad_mono; lia).
  assert (S2 : shad (hi - 1) + 1 <= shad RHI).
  { rewrite !shad_div. unfold ASHOFF. Z.div_mod_to_equations. lia. }
  revert D. clear - S1 S2. induction W as [|[a b] W IH]; cbn [disjoint_from]; [auto|].
  intros [D1 D2]. split; [lia| apply IH; exact D2].
Qed.

(* [comment removed for export] *)
Lemma shclean_empty : forall m lo RLO RHI,
  hull64 lo lo RLO RHI -> wr_at asegs m (shad RLO) (shad RHI - shad RLO) -> app_blk lo lo -> shclean m lo lo RLO RHI.
Proof.
  intros m lo RLO RHI H W AB. split; [| split; [exact H| split; [exact W| exact AB]]].
  destruct H as (H1 & H2 & _ & _ & H5 & H6). unfold KEND in H6.
  apply unpoisoned_nil. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition appW (W : list (Z * Z)) : Prop := Forall (fun iv => snd iv <= KLOW \/ KHIGH <= fst iv) W.

Lemma appW_shadow_disjoint : forall W RLO RHI, appW W -> 0 <= RLO -> RHI <= KEND ->
  disjoint_from W (shad RLO) (shad RHI - shad RLO).
Proof.
  intros W RLO RHI HW H0 H1. induction HW as [|[a b] W Hab HW IH]; cbn [disjoint_from]; [exact I|].
  cbn [fst snd] in Hab. split; [| exact IH].
  rewrite !shad_div. unfold ASHOFF, KLOW, KHIGH, KEND in *. Z.div_mod_to_equations. lia.
Qed.

Lemma shclean_transport_app : forall W m m' lo hi RLO RHI,
  shclean m lo hi RLO RHI -> munch W m m' -> wmono asegs m m' -> appW W -> lo < hi -> shclean m' lo hi RLO RHI.
Proof.
  intros W m m' lo hi RLO RHI SH MU WM HW LT. pose proof (shclean_hull _ _ _ _ _ SH) as (_ & _ & _ & _ & H0 & H1).
  eapply shclean_transport; eauto. apply appW_shadow_disjoint; auto.
Qed.

Lemma appW_cons : forall a b W, (b <= KLOW \/ KHIGH <= a) -> appW W -> appW ((a, b) :: W).
Proof. intros a b W H HW. constructor; [exact H| exact HW]. Qed.
Lemma appW_nil : appW []. Proof. constructor. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Record region := mkRegion { r_lo : Z; r_hi : Z; r_rlo : Z; r_rhi : Z }.

(* [comment removed for export] *)
Definition rclean (m : word -> option byte) (r : region) : Prop :=
  shclean m (r_lo r) (r_hi r) (r_rlo r) (r_rhi r) /\ r_lo r < r_hi r.
(* [comment removed for export] *)
Definition rrng (RNG : footprint) (r : region) : Prop := rng RNG (shad (r_rlo r)) (shad (r_rhi r) - shad (r_rlo r)).
(* [comment removed for export] *)
Definition inreg (r : region) (a n : Z) : Prop := r_lo r <= a /\ a + n <= r_hi r.

Lemma rclean_transport : forall W m m' r,
  rclean m r -> munch W m m' -> wmono asegs m m' -> appW W -> rclean m' r.
Proof. intros W m m' r [SH LT] MU WM HW. split; [| exact LT]. eapply shclean_transport_app; eauto. Qed.

Lemma rclean_shclean : forall m r, rclean m r -> shclean m (r_lo r) (r_hi r) (r_rlo r) (r_rhi r).
Proof. intros m r [H _]; exact H. Qed.
Lemma rclean_lt : forall m r, rclean m r -> r_lo r < r_hi r.
Proof. intros m r [_ H]; exact H. Qed.
Lemma inreg_sub : forall r a n a' n', inreg r a n -> a <= a' -> a' + n' <= a + n -> inreg r a' n'.
Proof. unfold inreg. intros. lia. Qed.

(* [comment removed for export] *)
Definition RBstdout : region := mkRegion 0x67c248 0x67c648 0x67c240 0x67c680.
Example RBstdout_hull64 : 0x67c240 mod 64 = 0 /\ 0x67c680 mod 64 = 0 /\ 0x67c240 <= 0x67c248 /\ 0x67c648 <= 0x67c680. Proof. repeat split; first [reflexivity | lia]. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

End CANSEC1.
Ltac solve_ashsafe :=
  repeat first [ apply ashsafe_nil
               | apply ashsafe_cons_high; [unfold KHIGH in *; lia|]
               | apply ashsafe_cons_file; [lia| lia|]
               | (* [comment removed for export] *)
                 unfold ashsafe; cbn [disjoint_from]; unfold KHIGH in *; repeat split; lia ].
Ltac solve_appW :=
  repeat first [ apply appW_nil
               | apply appW_cons; [unfold KLOW, KHIGH in *; cbn [fst snd]; first [lia | left; lia | right; lia] |] ].

(* [comment removed for export] *)
Tactic Notation "xport_env" constr(ENV) constr(MU) constr(WM) "as" ident(X) :=
  pose proof (ashenv_transport _ _ _ ENV MU WM ltac:(solve_ashsafe)) as X.
(* [comment removed for export] *)
Tactic Notation "xport_reg" constr(RC) constr(MU) constr(WM) "as" ident(X) :=
  pose proof (rclean_transport _ _ _ _ RC MU WM ltac:(solve_appW)) as X.
