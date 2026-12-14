(*                               r2 retarget (ASan pin         ) of 11-15 D17b/AsanW/Stdio_kit.v (                                                     md5                                 ), base            relabel e3. Hand rows: the two .got ranges (r2 slots by content, as RtCells), common_flags +0xf8 (eight bytes of 1; start-up value,            to confirm), RBstdout = stdout's buffer data [buf + 8, buf + 0x408) and that range rounded out to 64 bytes (r2: down to ofl_lock, up to buf + 0x428, as 11-15; no asan_globals record meets it). *)
(* reloc14 bebf1a0c97dd116764eb4d8035e7b8eb *)
(* ported to env14 names by mmap-port                      *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Export Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg RtCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_Stdio_kit () := KReplay.lz_vm "##7yI47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3Lib5Frame3ivlI45stdpp9bitvector;definitions2bv00K!tR+7Numbers7BinNums1N02!sD=8positive!sKI3!ub<6option00C=!udT4D17b3DUA3Tr25AsanW9Stdio_kit7CANSEC16ashenv!tO25Logic3and!w-\4Step8rw_cellsC<!u5g4AImg5asegs!w`>Z!w;I1K!ywA2I!ywZCells4cell00K!sje1C!zf@7Z_to_bv!uDB1!tXf4!w;@1C56Stdlib6ZArith6BinInt1Z3add!}d`5munch!siawmono!|T{7ashsafe!tq`=disjoint_fromK!}H<1!t4`B!}I'_transport!x#<6of_natC!yQ_:!t;%size".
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
(* r2 start-up value: to confirm (          ): common_flags +0x50 (2^32) and +0xf8 (eight bytes of 1) keep 11-15's
   values, as RtCells' rt_shbase / rt_inited / rt_layout do; the REAL() cells are r2 .data initial values (checked). *)
Definition ashenv (m : word -> option byte) : Prop :=
  rt_got m /\ rt_got_ric m /\ rt_shbase m /\ rt_inited m /\ rt_layout m /\ rt_real_mem m
  (* [comment removed for export] *)
  (* REAL(vfprintf) = musl's vfprintf, REAL(vsnprintf) = musl's vsnprintf: the set-16 .data values (mmap-port
               ; RtCells.rt_real_printf carries other values, which no run of the set-16 image holds) *)
  /\ rw_cells asegs m AddrA.d__ZN14__interception13real_vfprintfE [C8 (Z_to_bv 64 AddrA.f_vfprintf); C8 (Z_to_bv 64 AddrA.f_vsnprintf)] /\ rt_real_wcslen m /\ rt_real_read m
  /\ rw_cells asegs m AddrA.d__ZN14__interception11real_fwriteE [C8 (Z_to_bv 64 AddrA.f_fwrite)]
  /\ rw_cells asegs m AddrA.d__ZN14__interception12real_strnlenE [C8 (Z_to_bv 64 AddrA.f_strnlen)]
  /\ rw_cells asegs m AddrA.d__ZN14__interception11real_memchrE [C8 (Z_to_bv 64 AddrA.f_memchr)]
  /\ rw_cells asegs m (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x50) [C8 (Z_to_bv 64 4294967296)]
  /\ rw_cells asegs m (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0xf8) [C8 (Z_to_bv 64 (addr! (Z.ones 64 / 255)))].

(* [comment removed for export] *)
Definition ashsafe (W : list (Z * Z)) : Prop :=
  disjoint_from W (addr! (AddrA.sec_got_lo + 0x50)) 48 /\ disjoint_from W (addr! (AddrA.sec_got_lo + 0xbc8)) 8 /\disjoint_from W AddrA.d__ZN14__interception11real_memcpyE 16
  /\ disjoint_from W AddrA.d___asan_shadow_memory_dynamic_address 8 /\ disjoint_from W AddrA.d__ZN6__asanL11asan_initedE 2 /\ disjoint_from W AddrA.d__ZN6__asan11kHighMemEndE 24
  /\ disjoint_from W AddrA.d__ZN14__interception13real_vfprintfE 16 /\ disjoint_from W AddrA.d__ZN14__interception11real_memchrE 8 /\ disjoint_from W AddrA.d__ZN14__interception9real_readE 8
  /\ disjoint_from W AddrA.d__ZN14__interception11real_fwriteE 8 /\ disjoint_from W AddrA.d__ZN14__interception12real_strnlenE 8 /\ disjoint_from W AddrA.d__ZN14__interception11real_memchrE 8
  /\ disjoint_from W (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x50) 8 /\ disjoint_from W (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0xf8) 8.

Lemma ashenv_transport : forall W m m', ashenv m -> munch W m m' -> wmono asegs m m' -> ashsafe W -> ashenv m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_Stdio_kit ()) [] "#$s-p%1p%2p'2g0000g000PO1g001QS10g0024S11g002RS12Q!s%1g0037S13O1O1O1S14O1S15!s2%6O1S17!sq$3\Q10Q11Q!sG%8O1O1pB1000S19Q19g004>S1:f1!sU$5]S1;g0068S1<g007=S1=f2g008NS1>!tR58lS1?Q1?!s7$?!s@'?!s%1!s;+!t|$S1@O1S1AO1S1B!s7%C!u<%!s$9S1Dg009QS1Eg00:1S1Fg00;5S1Gg00<9S1HQ17Q!tl0?!s+7!ta2!s>/2!tj+I!tY?!s$,S1JO2O1Q1EQ1FQ1GQ!tS9!t>2?!s>:!v/$KO1S1L!tID!tD[!v72K!su%S1M!t<?S1N!t?G!t65!sA+!t,2S1OO1S1PO1S1Q!s?-!t3C!ss%P!ss0!sZF!t1-S1RO2!{K$<_S1SQ1FO1O3!s$,S1TO4Q1;Q1<Q1=f2!vt7!u^2!ug2!x&$S1U!ts0!s$2S1V!u&7?!t64O!sZ/W!s/$!uf$!u/'S1X!t}2N!v'C!s%D?!s%O3!tm,YO!ub:Z!s?9!s$-!uJ2[!wI8!uu$S1\!uW%g00=?!uY$8!sG$3!sm%S1]!uw']!sy,O3S1^!s{2R!wH:!s%}!u~E!s$C!{R5g00>C!uo%_!sA'_!uo/O3S1`!{9D!#4A:!{++S1aO1S1b!tc5S1c!z1=?!yk7!sA22Q!#8O&dO1S1eO1S1f!s7%g!t=5!#5RH!uC8f!st81!z>3O3S1h!vP>!vY22Q1aO!t|$i!s~3S1j!}DI?!s/:!s+%AO1S1k!sw%lO1!s$>!#6>H!vA2!s>%e!s}C!v=/m!v=A!s{+iO1S1n!st1S1o!x+O2Q!xt?!#3:+pO4S1q!w{B?Q!t\%S1r!t_/s!{#@?!vM7!s%+!#@C?!ts3t!}?A!tc0u!vDC?!vJ4!s8+!y<F!tc,v!tcA!uo/!~]8w!z1F!vY/!s//d!tm6!s$,!tw2x!tw&!xT/g00>aS1yQ1J!tF4!#CK-2S1z!#;`c!s%D6O1S1{!uH>!s$=!ub2|O4!wX,!uT5!#<Z+2S1}!#?2?!s%2!s>~!s>C!v7Y!s$S!vg2~O4O2!s$9g00?>S20f4f3f2O3g00@AS21Q1=f4f3!s7$ADS22f6O1Q1:f5!#ML&!s+/f0!wo&4Q1DQ!#Dm05Q1VQ!#C%05Q1NQ!#@p05Q1\Q!#@-05Q1RQ!#=N05Q1cQ!#:705Q1jQ!#7305Q1oQ1pO4S23!s<0sQ!#4+05Q1uQ!~Z15Q1wQ!|t'!se2zQ!zQ-5Q1}Q!vx?!sa,6!ux56!ux56!ux56!ux56!ux56!ux56!ux,!s<1!ux36!ux56!ux0!s?1!ux06!uxAQ20f8f7f6O3Q!yf%8f7O3Q22f:!ya%9!ya@8!vT59!vT59!vT59!vT59!vT59!vT59!vT,5!s<0!vT39!vT59!vT0!se1!vT09!vTB!s_+:!uc5:!uc5:!uc5:!uc5:!uc5:!uc,6!s<0!uc3:!uc5:!uc0!se1!uc0:!uc?Q20f<f;f:!y7+<f;!y7%>!y7%=!y7@<!v?5=!v?5=!v?5=!v?5=!v?5=!v?,7!s<0!v?3=!v?5=!v?0!se1!v?0=!v?@!s]+>!uN5>!uN5>!uN5>!uN5>!uN,8!s<0!uN3>!uN5>!uN0!se1!uN0>!uN=Q20f@f?f>!xe+@f?!xe%B!xe%A!xe@@!v&5A!v&5A!v&5A!v&5A!v&,9!s<0!v&3A!v&5A!v&0!se1!v&0A!v&>!s[+B!u95B!u95B!u95B!u9,:!s<0!u93B!u95B!u90!se1!u90B!u9;Q20fDfCfB!x;+DfC!x;%F!x;%E!x;@D!um5E!um5E!um5E!um,;!s<0!um3E!um5E!um0!se1!um0E!um<!sY+F!t|5F!t|5F!t|,<!s<0!t|3F!t|5F!t|0!se1!t|0F!t|9Q20fHfGfF!wi+HfG!wi%J!wi%I!wi@H!uX5I!uX5I!uX,=!s<0!uX3I!uX5I!uX0!se1!uX0I!uX:!sW+J!tg5J!tg,>!s<0!tg3J!tg5J!tg0!se1!tg0J!tg7Q20fLfKfJ!w?+LfK!w?%N!w?%M!w?@L!uC5M!uC,?!s<0!uC3M!uC5M!uC0!se1!uC0M!uC8!sU+N!tR,@!s<0!tR3N!tR5N!tR0!se1!tR0N!tR5Q20fPfOfN!vm+PfO!vm%R!vm%Q!vm@P!u-'!tD,Q!u'5Q!u'5Q!u'/!s9+!sr6!u80Q!u86!sS+R!tG5R!tG5R!tG5R!tG5R!tG2R!tG3Q20fTfSfR!vW+TfS!vW%V!vW%U!vW@T!t{5U!t{5U!t{5U!t{5U!t{2U!t{4!sQ+V!t25V!t25V!t25V!t22V!t21Q20fXfWfV!v,+XfW!v,%Z!v,%Y!v,@X!tf5Y!tf5Y!tf5Y!tf2Y!tf2!sO+Z!su5Z!su5Z!su2Z!su/Q20f\f[fZ!u[+\f[!u[%^!u[%]!u[@\!tQ5]!tQ5]!tQ2]!tQ0!sM+^!s`5^!s`2^!s`,Q20f`f_f^!u1+`f_!u1%b!u1%a!u1@`!t<5a!t<2a!t<-!sK+b!sK2b!sK'Q20fdfcfb!t_+dfc!t_%f!t_%e!t_@d!t#2e!t#/gfffe!t#+gff!t#%iO1Q1;g00BdS2AfjQ1D!#^;&!#i{$2BO3Q1;Q!sC%V!sC$4O1S2C!s>/c!s>$5O1S2D!s>/NQ!sN1\!t''!#~9$2E!sC/R!sC$kO1S2F!s>/jQ!s{1o!s{$S2G!s9,s!t62u!s62w!s6,!s\-z!s<%!s3%}!s3$!#6C+!s$1Q1:fiO1f0Q2AflQ1DQ!v7-mQ1V!t?/mQ1c!u&/m!v#2mQ1\Q!ur-mQ1RQ!uj-m!uj2m!uj,H!s9,s!sy2u!s62!uj-!s\-!uj,m!ujE!s[$n!uT2n!uT2n!uT2n!uT2n!uT2n!uT2n!uT,I!s9,s!sy2u!s62!uT-!s\-!uT,n!uTAQ1:fm!x>'p!uX2q!uX2q!uX2q!uX2q!uX2q!uX2q!uX,J!s9,s!sy2u!s62!uX-!s\-!uX,q!uXC!sY$r!uB2r!uB2r!uB2r!uB2r!uB2r!uB,K!s9,s!sy2u!s62!uB-!s\-!uB,r!uB?Q1:fq!wr't!uF2u!uF2u!uF2u!uF2u!uF2u!uF,L!s9,s!sy2u!s62!uF-!s\-!uF,u!uFA!sW$v!u02v!u02v!u02v!u02v!u0,M!s9,s!sy2u!s62!u0-!s\-!u0,v!u0=Q1:fu!wN'x!u42y!u42y!u42y!u42y!u4,N!s9,s!sy2u!s62!u4-!s\-!u4,y!u4?!sU$z!tv2z!tv2z!tv2z!tv,O!s9,!tv0z!tv2z!tv0!s\-!tv,z!tv;Q1:fy!w&'|!tz2}!tz2}!tz2}!tz,P!s9,!tz0}!tz2}!tz0!s\-!tz,}!tz=!sS$~!td2~!td2~!td,Q!s9,!td0~!td2~!td0!s\-!td,~!td9Q1:f}!v^&p+01A!tk1p+01B!tn1!s9&!tq'R!s<0!tt/!s9&u!s95!tz-!se1!t}+!s6&!u$9!sW'C!tg5C!tg,S!s<0!tg3C!tg5C!tg0!se1!tg0C!tg7Q1:!u'$!vj-E!tn5F!tn,T!s<0!tn3F!tn5F!tn0!se1!tn0F!tn9!sU'G!tR,U!s<0!tR3G!tR5G!tR0!se1!tR0G!tR5!v@&F!v@-I!tY'!so,J!tV5J!tV5J!tV0!s9'!sr6!tc0J!tc7!sS'K!tG5K!tG5K!tG5K!tG5K!tG2K!tG3!v&&J!v&-M!tN5N!tN5N!tN5N!tN5N!tN2N!tN5!sQ'O!t25O!t25O!t25O!t22O!t21!uX&N!uX-Q!t95R!t95R!t95R!t92R!t93!sO'S!su5S!su5S!su2S!su/!u-&R!u--U!s|5V!s|5V!s|2V!s|1!sM'W!s`5W!s`2W!s`,!t\&V!t\-Y!sg5Z!sg2Z!sg/!sK'[!sK2[!sK'!t2&Z!t2-]!sR2^!sR'g00CoS2V!#S8$!sQ&!$,/1!s<&!#~b$S2W!s?3!#xj$S2X!s?3!#sD$S2Y!s?3!#nH$S2Z!s?3!#iv$S2[!s?3!#ev$S2\!s?3!#dP&]!s?3!#_0$S2^!s?3!#\B$S2_!s?3!#Y~$S2`!w&$!sw4!#VY$S2a!s<0!#V_$S2bO2S2cO2S2dO2S2eO2S2fO2S2gO2S2hO2S2iO2S2jO2S2kO2S2lO2S2mO2g00DJS2n!sz&_!wf$!wP-p+01Yfffefa!x+&_Q1Dg00EZS2og00F:S2pQ1TO1O1O3eO:Q2VQ2WQ2mQ!s|9VQ1Xp+01U!s|$]!s|,VQ2oQ2pQ1X!sr1XQ2l!sr:NQ1[p+01Q!sr$U!sr,N!sr'[!sr1YQ2k!sr:\Q!s1%M!sr$Q!sr,\!sr'^!sr1ZQ2j!sr:RQ1`p+01I!sr$M!sr,R!sr'`!sr1[Q2i!sr:cQ1hp+01E!sr$Y!sr,c!sr'h!sr1\Q2h!sr:jQ1mp+01A!sr$I!sr,j!sr'm!sr1]Q2g!sr:oQ1pfl!so$5!so,o!so'p!so+S2q!sr$^Q2f!sr:sQ1tfx!sr$A!sr,s!sr't!tc1_Q2e!so:uQ1vft!so$=!so,u!so'v!so1`Q2d!so:wQ1xfp!so$9!so,w!so'x!vE4cQ!u]&aQ2b!s{:zQ1|fh!s{$1!s{,z!s{'|!s{-!sf8}Q1~!#b%$!#6Z'_Q1}!sf'~!sf+O4!s$;!#7E%]O1ei203D14pB0120i213D13!s3$1f1f0O2n21110!s#$12!s/&i221H!sK$2i233D12!s3$3!sX'0!sX4!sS'43D11!s3$4!sSE53D1!s3%5!sSE62D9!s2$6!sRE72D8!s2$7!sRE82D7!s2$8!sRE92D6!s2$9!sRE:2D5!s2$:!sRE;2D!wg%;!sRE<2D!x-%<!sRE=2D!x$%=!sRE>2D!x#%>!sRE?2WM!s2$?i2@2MU!s2$@i2A3A!z$&Ai2B3A!z$&B!z$=!sx'C3A!y{&C!sSED3A!y{&D!sSEE3A!y{&E!sSEF2A!y{%F!sREG2A!y{%G!sREH2A!y{%H!sREI2A!y{%I!sREJ2A!y{%J!sREK2A!wb%K!sREL2A!x%%L!sREM2A!x$%M!sREN2A!x#%N!sREO2m'!s2$Oi2P1m!s1$Pi2Q1W!s1$Qo").
Qed.

(* [comment removed for export] *)
Lemma ashenv_core : forall m, ashenv m -> rt_got m /\ rt_got_ric m /\ rt_shbase m /\ rt_inited m /\ rt_layout m /\ rt_real_mem m.
Proof. intros m (A1 & A2 & A3 & A4 & A5 & A6 & _). exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 A6))))). Qed.

(* [comment removed for export] *)
Lemma ashsafe_cons_high : forall lo hi W, (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x100) <= lo -> ashsafe W -> ashsafe ((lo, hi) :: W).
Proof. intros lo hi W H D. unfold ashsafe in *; cbn [disjoint_from]. repeat split; try apply D; lia. Qed.
Lemma ashsafe_cons_file : forall lo hi W, AddrA.d__ZN6__asanL17kSuppressionTypesE <= lo -> hi <= AddrA.d___asan_shadow_memory_dynamic_address -> ashsafe W -> ashsafe ((lo, hi) :: W).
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
Definition RBstdout : region :=
  mkRegion (addr! (AddrA.d_stdout__buf + 8)) (addr! (AddrA.d_stdout__buf + 0x408)) AddrA.d_ofl_lock (addr! (AddrA.d_stdout__buf + 0x428)).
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
