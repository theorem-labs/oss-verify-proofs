(*      (                             ): the 11-15 hex spelling of the ASan layout constants (0x7fff7000, 0x7fff8000, 0x10007fff8000, 0x7fffffffffff, 0x1e00010000, 0x101010101010101,         ) is restored where my retarget map had rewritten it as decimal (                against the       source); the terms are unchanged; non-addresses keep their form with             rows where addr-audit asks. *)
(*                        (api r2         , ASAN+UBSAN pin                     , lps         ):                                ,                
   11-15 ASan+UBSan text D17b/Both/AsanW/Stdio_kit.v (            unreplayed edition, md5                                 ) by                    e1: module paths
   only (D17b/Both -> D17b/DUAU/Tr2, AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USpFrame, USpInv -> DU/Tr2/PSpFrame, PSpInv). Image values: see
   the RETARGET notes below this header (none yet = the 11-15 values). *)
(* RETARGET r1 (             for            ,           , group STDIO;                   +                   ): the 33 image
   values. The interceptor cells __interception::real_{vfprintf, fwrite, strnlen, memchr, read, memcpy} and the functions
   they hold (vfprintf, vsnprintf, fwrite, strnlen, memchr), __asan_shadow_memory_dynamic_address, asan_inited, kHighMemEnd,
   kSuppressionTypes -> their AddrAU names; the sanitizer common_flags fields at +0x50 / +0xf8 / +0x100 -> AddrAU
   common_flags_dont_use + the same offsets (the runtime is byte-equal up to addresses); the six runtime pointers at
   .got+0x50 and replace_intrin_cached's slot at .got+0xbc8 -> AddrAU.sec_got_lo + those offsets (           's
                  ,           ); 0x0101010101010101 in decimal. Written by meaning, not by the tool's next-symbol match:
   RBstdout = stdout's buffer [stdout_buf + 8, stdout_buf + 0x408) and its 64-byte-aligned shadow window (computed
   roundings); ashsafe_cons_file's lower bound = the end of the last interceptor cell, real_memcpy + 0x10 (AU order checked:
   every interceptor cell ends at or below it, every runtime cell above starts at or above
   __asan_shadow_memory_dynamic_address). No other text changed. addr-audit OK. *)
(* reloc14 bebf1a0c97dd116764eb4d8035e7b8eb *)
(* ported to env14 names by mmap-port                      *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Export Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import RtCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Stdio_kit () := KReplay.lz_vm "##8UI47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib5Frame3ivlI45stdpp9bitvector;definitions2bv00K!tX+7Numbers7BinNums1N02!sD=8positive!sKI3!uh<6option00C=!ujZ4D17b4DUAU3Tr25AsanW9Stdio_kit7CANSEC16ashenv!tV25Logic3and!w;b4Step8rw_cellsC<!uBn4AImg5asegs!wt>Z!wOI1K!z9A2I!z9`Cells4cell00K!spk1C!{-@7Z_to_bv!uPB1!t^l4!wM@1!}sf5munch!sogwmono!|i~SEC17ashsafe!t~f=disjoint_fromK!}c<!w'gB!}d'_transportC56Stdlib6ZArith6BinInt1Z6of_natC!yYe:!tA%size".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Definition FMT_FP_DEPTH : Z := 4640.
(* [comment removed for export] *)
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
  (* REAL(vfprintf) = musl's vfprintf, REAL(vsnprintf) = musl's vsnprintf: the set-16 .data values (mmap-port
               ; RtCells.rt_real_printf carries other values, which no run of the set-16 image holds) *)
  /\ rw_cells asegs m AddrAU.d__ZN14__interception13real_vfprintfE [C8 (Z_to_bv 64 AddrAU.f_vfprintf); C8 (Z_to_bv 64 AddrAU.f_vsnprintf)] /\ rt_real_wcslen m /\ rt_real_read m
  /\ rw_cells asegs m AddrAU.d__ZN14__interception11real_fwriteE [C8 (Z_to_bv 64 AddrAU.f_fwrite)]
  /\ rw_cells asegs m AddrAU.d__ZN14__interception12real_strnlenE [C8 (Z_to_bv 64 AddrAU.f_strnlen)]
  /\ rw_cells asegs m AddrAU.d__ZN14__interception11real_memchrE [C8 (Z_to_bv 64 AddrAU.f_memchr)]
  /\ rw_cells asegs m (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x50)) [C8 (Z_to_bv 64 4294967296)]
  /\ rw_cells asegs m (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0xf8)) [C8 (Z_to_bv 64 0x101010101010101)].

(* [comment removed for export] *)
Definition ashsafe (W : list (Z * Z)) : Prop :=
  disjoint_from W (addr! (AddrAU.sec_got_lo + 0x50)) 48 /\ disjoint_from W (addr! (AddrAU.sec_got_lo + 0xbc8)) 8 /\ disjoint_from W AddrAU.d__ZN14__interception11real_memcpyE 16
  /\ disjoint_from W AddrAU.d___asan_shadow_memory_dynamic_address 8 /\ disjoint_from W AddrAU.d__ZN6__asanL11asan_initedE 2 /\ disjoint_from W AddrAU.d__ZN6__asan11kHighMemEndE 24
  /\ disjoint_from W AddrAU.d__ZN14__interception13real_vfprintfE 16 /\ disjoint_from W AddrAU.d__ZN14__interception11real_memchrE 8 /\ disjoint_from W AddrAU.d__ZN14__interception9real_readE 8
  /\ disjoint_from W AddrAU.d__ZN14__interception11real_fwriteE 8 /\ disjoint_from W AddrAU.d__ZN14__interception12real_strnlenE 8 /\ disjoint_from W AddrAU.d__ZN14__interception11real_memchrE 8
  /\ disjoint_from W (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x50)) 8 /\ disjoint_from W (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0xf8)) 8.

Lemma ashenv_transport : forall W m m', ashenv m -> munch W m m' -> wmono asegs m m' -> ashsafe W -> ashenv m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_Stdio_kit ()) [] "#$s4p%1p%2p'2g0000g000PO1g001WS10g002:S11g002XS12Q!s%1g003=S13O1O1O1S14O1S15!s2%6O1S17!sq$3bQ10Q11Q!sG%8O1O1pB1000S19Q19g004DS1:f1!sU$5jS1;g006ES1<g007PS1=f2g008hS1>Q!tU4!t[+9FS1?!sF:?!s+'!t|$S1@O1S1A!u0'BO1S1C!s4%!s$7S1Dg009kS1Eg00:KS1Fg00;US1Gg00<_S1HQ17Q!tl0!t@+?!s8-?!sG1!sJ23!tL;IO1S1J!sB62O1Q1EQ1FQ1GQ!tS9!tP>!s;+!v#$S1K!t06!t<g!s++KO1S1L!t2?S1M!t5G2!u?:?Q!t,3S1NO1S1OO1S1P!s?-!t3C!sv%O!ss0!sZF!t1-S1QO2!{9$=ES1RQ1FO1O3!s$,S1SO4Q1;Q1<Q1=f2!vj:!yI5!zg@T!tp7!wY5N!sZ/U!s/$!uT$!tu'S1V!tk2M!uqC!s%D?!s%O!{r:!u',W!sGA!uG5X!w48!ur$S1Y!uT%g00=e!uV$8!sG$3!sm%S1Z!ut'Z!sy,O3S1[!s{2Q!wE:!s%}!u~E!s$C!{=5g00>o!uo%\!sA'\!uo/O3S1]!z|D!}b/!s%/B!tI'S1^!s,%_!tc3S1`!#3qH!~k5?!s/1@O1S1aO1S1b!t#%cO1S1dO1S1e!s7%fO!v25!~KB?!tP:?Q!s{%!sx=!yS/g!v`>!vf22Q!vI'hO1S1i!t%1S1j!tz@!wO5!wm8!vD$k!sy'lO1!s$<!v;C2!t<4!s+/c!t$>!vE6m!vEA!t1+h!sq3S1n!x1O2Q!xy?!#3O+oO4S1p!x$B2Q!wk%S1q!t_/r!#9kE!t_/!s;+!sA+b!tq8!s$/!t}2s!}^A!tm0t!vNC!t^5!s2%l!t^Mu!t^A!s2+!~r6v!z3F!vV8d!tg8!s$%!tm2w!tm&p!#=1D!s2%!#Bv5S1x!#;tc!s%D6O1S1y!uG6!s$E!ui2zO4!#43G?Q1I!sv7S1{!#?\?!sv5!s>~!s>@!vMY!s$S!v}2|O4O2!s$9g00?MS1}f4f3f2O3g00@VS1~Q1=f4f3!s7$A_S20f6O1Q1:f5!#MR&!s+/f0!x,&4Q1DQ!#E,05Q1TQ!#CS05Q1MQ!#AE05Q1YQ!#@[05Q1QQ!#={05Q1`Q!#:T05Q1jQ!#7H05Q1nQ1oO4S21!s<0rQ!#4:05Q1tQ!~m15Q1vQ!}9'!se2xQ!zg-5Q1{Q!vx?!sa,6!ux56!ux56!ux56!ux56!ux56!ux56!ux,!tV1!ux36!ux56!ux0!se1!ux06!uxAQ1}f8f7f6O3Q!yf%8f7O3Q20f:!ya%9!ya@8!vT59!vT59!vT59!vT59!vT59!vT59!vT,3!s<0!vT39!vT59!vT0!se1!vT09!vTC!s_':!uc5:!uc5:!uc5:!uc5:!uc5:!uc,!s<1!uc3:!uc5:!uc0!s?1!uc0:!uc?Q1}f<f;f:!y7+<f;!y7%>!y7%=!y7@<!v?5=!v?5=!v?5=!v?5=!v?5=!v?,5!s<0!v?3=!v?5=!v?0!se1!v?0=!v?A!s]'>!uN5>!uN5>!uN5>!uN5>!uN,6!s<0!uN3>!uN5>!uN0!se1!uN0>!uN=Q1}f@f?f>!xe+@f?!xe%B!xe%A!xe@@!v&5A!v&5A!v&5A!v&5A!v&,7!s<0!v&3A!v&5A!v&0!se1!v&0A!v&?!s['B!u95B!u95B!u95B!u9,8!s<0!u93B!u95B!u90!se1!u90B!u9;Q1}fDfCfB!x;+DfC!x;%F!x;%E!x;@D!um5E!um5E!um5E!um,9!s<0!um3E!um5E!um0!se1!um0E!um=!sY'F!t|5F!t|5F!t|,:!s<0!t|3F!t|5F!t|0!se1!t|0F!t|9Q1}fHfGfF!wi+HfG!wi%J!wi%I!wi@H!uX5I!uX5I!uX,;!s<0!uX3I!uX5I!uX0!se1!uX0I!uX;!sW'J!tg5J!tg,<!s<0!tg3J!tg5J!tg0!se1!tg0J!tg7Q1}fLfKfJ!w?+LfK!w?%N!w?%M!w?@L!uC5M!uC,=!s<0!uC3M!uC5M!uC0!se1!uC0M!uC9!sU'N!tR,>!s<0!tR3N!tR5N!tR0!se1!tR0N!tR5Q1}fPfOfN!vm+PfO!vm%R!vm%Q!vm@P!u-'!tD,Q!u'5Q!u'5Q!u'/!s9+!sr6!u80Q!u87!sS'R!tG5R!tG5R!tG5R!tG5R!tG2R!tG3Q1}fTfSfR!vW+TfS!vW%V!vW%U!vW@T!t{5U!t{5U!t{5U!t{5U!t{2U!t{5!sQ'V!t25V!t25V!t25V!t22V!t21Q1}fXfWfV!v,+XfW!v,%Z!v,%Y!v,@X!tf5Y!tf5Y!tf5Y!tf2Y!tf3!sO'Z!su5Z!su5Z!su2Z!su/Q1}f\f[fZ!u[+\f[!u[%^!u[%]!u[@\!tQ5]!tQ5]!tQ2]!tQ1!sM'^!s`5^!s`2^!s`,Q1}f`f_f^!u1+`f_!u1%b!u1%a!u1@`!t<5a!t<2a!t</!sK'b!sK2b!sK'Q1}fdfcfb!t_+dfc!t_%f!t_%e!t_@d!t#2e!t#/gfffe!t#+gff!t#%iO1Q1;g00CFS2?fjQ1D!#^W&kO1O1S2@O3Q1;Q!sC%T!sC$4O1S2A!s>/`!s>$5O1S2B!s>/MQ!sN1Y!t''!$$'$2C!sC/Q!sC$kO1S2D!s>/jQ!s{1n!s{$S2E!s9,r!t62t!s62v!s6,!s\-x!s<%!s3%{!s3$!#6C+!s$1Q1:fiO1f0Q2?flQ1DQ!v7-mQ1T!t?/mQ1`!u&/m!v#2mQ1YQ!ur-mQ1QQ!uj-m!uj2m!uj,F!s9,r!sy2t!s62!uj-!s\-!uj,m!ujE!s[$n!uT2n!uT2n!uT2n!uT2n!uT2n!uT2n!uT,G!s9,r!sy2t!s62!uT-!s\-!uT,n!uTAQ1:fm!x>'p!uX2q!uX2q!uX2q!uX2q!uX2q!uX2q!uX,H!s9,r!sy2t!s62!uX-!s\-!uX,q!uXC!sY$r!uB2r!uB2r!uB2r!uB2r!uB2r!uB,I!s9,r!sy2t!s62!uB-!s\-!uB,r!uB?Q1:fq!wr't!uF2u!uF2u!uF2u!uF2u!uF2u!uF,J!s9,r!sy2t!s62!uF-!s\-!uF,u!uFA!sW$v!u02v!u02v!u02v!u02v!u0,K!s9,r!sy2t!s62!u0-!s\-!u0,v!u0=Q1:fu!wN'x!u42y!u42y!u42y!u42y!u4,L!s9,r!sy2t!s62!u4-!s\-!u4,y!u4?!sU$z!tv2z!tv2z!tv2z!tv,M!s9,!tv0z!tv2z!tv0!s\-!tv,z!tv;Q1:fy!w&'|!tz2}!tz2}!tz2}!tz,N!s9,!tz0}!tz2}!tz0!s\-!tz,}!tz=!sS$~!td2~!td2~!td,O!s9,!td0~!td2~!td0!s\-!td,~!td9Q1:f}!v^&p+01A!tk1p+01B!tn1!s9&!tq'P!s<0!tt/!s9&t!s95!tz-!se1!t}+!s6&!u$9!sW'C!tg5C!tg,Q!s<0!tg3C!tg5C!tg0!se1!tg0C!tg7Q1:!u'$!vj-E!tn5F!tn,R!s<0!tn3F!tn5F!tn0!se1!tn0F!tn9!sU'G!tR,S!s<0!tR3G!tR5G!tR0!se1!tR0G!tR5!v@&F!v@-I!tY'!so,J!tV5J!tV5J!tV0!s9'!sr6!tc0J!tc7!sS'K!tG5K!tG5K!tG5K!tG5K!tG2K!tG3!v&&J!v&-M!tN5N!tN5N!tN5N!tN5N!tN2N!tN5!sQ'O!t25O!t25O!t25O!t22O!t21!uX&N!uX-Q!t95R!t95R!t95R!t92R!t93!sO'S!su5S!su5S!su2S!su/!u-&R!u--U!s|5V!s|5V!s|2V!s|1!sM'W!s`5W!s`2W!s`,!t\&V!t\-Y!sg5Z!sg2Z!sg/!sK'[!sK2[!sK'!t2&Z!t2-]!sR2^!sR'g00DWS2T!#S8$!sQ&!$,/1!s<&!#~b$S2U!s?3!#xj$S2V!s?3!#sD$S2W!s?3!#nH$S2X!s?3!#iv$S2Y!s?3!#ev$S2Z!s?3!#dP&[!s?3!#_0$S2\!s?3!#\B$S2]!s?3!#Y~$S2^!w&$!sw4!#VY$S2_!s<0!#V_$S2`O2S2aO2S2bO2S2cO2S2dO2S2eO2S2fO2S2gO2S2hO2S2iO2S2jO2S2kO2g00E2S2l!sz&_!wf$!wP-p+01Yfffefa!x+&_Q1Dg00FHS2mg00FhS2nQ1SO1O1O3eO:Q2TQ2UQ2kQ!s|9TQ1Vp+01U!s|$]!s|,TQ2mQ2nQ1V!sr1VQ2j!sr:MQ1Xp+01Q!sr$U!sr,M!sr'X!sr1WQ2i!sr:YQ1[p+01M!sr$Q!sr,Y!sr'[!sr1XQ2h!sr:QQ1]p+01I!sr$M!sr,Q!sr']!sr1YQ2g!sr:`Q1gp+01E!sr$Y!sr,`!sr'g!sr1ZQ2f!sr:jQ1mp+01A!sr$I!sr,j!sr'm!sr1[Q2e!sr:nQ1ofl!so$5!so,n!so'o!so+S2o!sr$\Q2d!sr:rQ1sfx!sr$A!sr,r!sr's!tc1]Q2c!so:tQ1uft!so$=!so,t!so'u!so1^Q2b!so:vQ1wfp!so$9!so,v!so'w!vE4aQ!u]&_Q2`!s{:xQ1zfh!s{$1!s{,x!s{'z!s{-!sf8{Q1|!#b%$!#6Z'_Q1{!sf'|!sf+O4!s$;!#7E%]O1ei203D14pB0120i213D13!s3$1f1f0O2n20010!s#$12!s/&i221H!sK$2i233D12!s3$3!sX+1!sX3!sS'43D11!s3$4!sSE53D1!s3%5!sSE62D9!s2$6!sRE72D8!s2$7!sRE82D7!s2$8!sRE92D6!s2$9!sRE:2D5!s2$:!sRE;2D!wg%;!sRE<2D!x-%<!sRE=2D!x$%=!sRE>2D!x#%>!sRE?2WM!s2$?i2@2MU!s2$@i2A3A!z$&Ai2B3A!z$&B!sx'1!sx<C3A!y{&C!sSED3A!y{&D!sSEE3A!y{&E!sSEF2A!y{%F!sREG2A!y{%G!sREH2A!y{%H!sREI2A!y{%I!sREJ2A!y{%J!sREK2A!wb%K!sREL2A!x%%L!sREM2A!x$%M!sREN2A!x#%N!sREO2m'!s2$Oi2P1m!s1$Pi2Q1W!s1$Qo").
Qed.

(* [comment removed for export] *)
Lemma ashenv_core : forall m, ashenv m -> rt_got m /\ rt_got_ric m /\ rt_shbase m /\ rt_inited m /\ rt_layout m /\ rt_real_mem m.
Proof. intros m (A1 & A2 & A3 & A4 & A5 & A6 & _). exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 A6))))). Qed.

(* [comment removed for export] *)
Lemma ashsafe_cons_high : forall lo hi W, (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x100)) <= lo -> ashsafe W -> ashsafe ((lo, hi) :: W).
Proof. intros lo hi W H D. unfold ashsafe in *; cbn [disjoint_from]. repeat split; try apply D; lia. Qed.
Lemma ashsafe_cons_file : forall lo hi W, (addr! (AddrAU.d__ZN14__interception11real_memcpyE + 0x10)) <= lo -> hi <= AddrAU.d___asan_shadow_memory_dynamic_address -> ashsafe W -> ashsafe ((lo, hi) :: W).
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
(* [comment removed for export] *)
(* [comment removed for export] *)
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
(* [comment removed for export] *)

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
Definition RBstdout : region := mkRegion (addr! (AddrAU.d_stdout__buf + 0x8)) (addr! (AddrAU.d_stdout__buf + 0x408)) (addr! ((AddrAU.d_stdout__buf + 0x8) / 64 * 64)) (addr! ((AddrAU.d_stdout__buf + 0x408 + 63) / 64 * 64)).
(* [comment removed for export] *)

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
