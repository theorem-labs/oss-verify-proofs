(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep SFModel Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_example_large_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import F_malloc_free.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Export MallocKit_B.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMallocTree.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl.
Import ListNotations.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMallocKit_B () := KReplay.lz_vm "#$~|C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t?~lWin;!t?-I!t9r4Spec!t>&6mstate00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00!wcs3Lib5Frame3ivl!t+s7!wQ%P:R!s/%Rep5rmrep!u]25Logic3and!uXu!tR6;rregions_wf!t=~!t='9!ui$_ctx!t;~!t;'=!t;%globals!vk~!vk,!t?$area!t=~!t=+<!uV&roup!t>~!t>3shadow!}4}5munch!t-~wmono!t-xImage5pseg!#91z;!s,%Kit_B9ivs_avoidC:!xky<R!t=-<WithCeiling08rrepfoot!#4m72eq!#7f>prod!sF/!#9`3Z!#5Rt!#;V-:s_reserved!|E~!|E,ef!t>+!uk>N00!#>C~6!#87$00C3!#>C$4base6lookupI!s:'gma!s'%00C!#>k%7n!tw%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%!x@~c9s_!#:f%K!#?>B1C56Stdlib6ZArith6BinInt1Z2lt!#A4=Z01!u8~c6r_base!tk<6modulo!to@2!uQ>e!u3~c5r_len!tL<3add!tM~c;round_up_pg!#7~v7!#5L%=!sD%c!s4%!#56<bool!#4p~oc;ranges_freeK!tVA1C!#E77n!#7a:or!u1u!}\'!#5j'5lr_lo!#5E~4area!wK~!t1$ptr!#5c'decidable;prod_!#6%%!#6B2Z!#6B;>!s]$!#6E3!#6c,Z!sD-!uM~7s!#F@$!#=p9x00C!z0;3fst!sC=snd!x`~c5rki!#MLv!#7L1kindK!u=~!u=&3!|'~c4ghdr!vH~loc8s!#K_%I!#77u5Cells4cell!#U^x4Step8rw_cells!#='<of_natC!uY|:!tN$_size!u]|>!u]'_bound!#=\<pow!#K/~!#K/8?r!tm+!sk$!#:9y!#Mn-;munch!t=&!v+24Znat5Nat2Z9is_nonneg!vQ<>pow_po!sN'!#6P74True00!sj<:pow!sf&K!#N&:1!#?r;:comparison!t2>7!sL%!#?1=list01I4!sg&9micromega:ZM!s1';!s|%!w[$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#CO<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!uvG3!#NUC2!wk<8B!sl&C!z<@CZ!sT$Checker_sound!sXA=!sX0C!zP<4find!{5@3!sD@!wtF!wMF7!~\83and!#QOt!#Wl54RCTX!t6~!t6'?rctx_head!#<j%!#;=u3Arr6u64arr!#njF1!#L}~!uk$7actives!t7~!t7%6usage!vs|5u8arr!u<~!u<%:unmap_seq!vP~!vP&8bounces!t8~!t8&>ctx_tail!{_&!~M78eq_ind_r!#:R;3nat!#N`=6length!sF,5Lists7ListDef3seqK!t%@1!sEA!#7m+!t#%4List:!tC%_seq!tG<map!w$~!w$%2pw!#P'~6!}|%!ux?!u\~!u\,wz!u\~c5usage!u<~!u<&b8!u<~c9!#3I'!t4~c7!#3C%!#6nz<!#:c$!#NwBmul!tP{;u8!tO,!#P'~!#P'7<!#t4&_ctx!#CG5;ZifyClasses7rew_iff!sMB9and_morph!sOB6eq!suF5mkrel!#7r8iff_refl!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!t~87iff_sym!#Rq=7inj_iff!#KBH5!yG~!yG:=r!|@&!si$!u]8!xF$!#If7!#H_15!viB;!z/&_rev!|%~!|%<!}P%!u_%9!tMy!#I-,6RMLOCK!#V@A2K!#46u!#aD-2!ua~!ua';RNEED_LOCKS!uF~!uF$4!uF~!uF':RPAGE_SIZE!uE~!uE$!#Q`~!#Q`&8RGOT_SSP!vY~!vY,SSP_GUARD!t<s1P3Rnd8rr_guar!#<K~!#<K9>!#<K'mlock!tO~!tO:;!tO+nl!#8y~!#8y:!tL'pgsz!#@j~!#@jBgot!xl~!xlD!z=%!#GL}4conc!#HU~7a_checkC!$L,?;bv_unsign!$7}t!~'%9rr_secret!ud~c6a_nex!t1~oc8a_nslots!u>~c6NSLOTS!u>~c8AREA_HDR!t3~c9META_SIZE!t4s!#S;3:meta!#dfx!uH/<get_!t9$re!}o~oc4aadd!#?z~ell05!w]~!w]%5zero!$Mx~!$Mx&9rarea_rep!#;v~!#;vBarea!#MU5!#xx:2!#P<C5Psatz06!sOK!sxL5!sOK7!uFN!$Cm~c6m_prev!t1~c6m!#96~!s>$5m_mem!#>1~7m_avail!t2~c7m_fre!#>kt!#3F39meta_wo!#Be~oc6g_meta!#a};4lan!tO~oc<g_!#j`$_id!$`n~!$`n&:rgroup_rep!$0$9x01!#HH~!#HHCro!$RUt3Lib3Mem5wr_at!$>d~7cellva!$L9~loc9cell_rea!zZ~oc:get!$c@%K!vQ~!vQ+1!xe{8bytes_!$?[t!#^g6r!vP%_re!{,x!$ef$?!{/$_transpor!$J_25Peano2lt!vp{3m!#7>t!t&'2wa!#yE69nth_error!$B/~!$B/:!yX'!sk%!#5w~!#5wBknown!#n'H!$6CE4!#v@<sub".
Open Scope bv_scope.
Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* [comment removed for export] *)
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Definition rrepfoot (st : mstate) (a : Z) : Prop :=
  (RCTX <= a < RCTX + 928) \/ (RMLOCK <= a < RMLOCK + 4) \/ (RNEED_LOCKS <= a < RNEED_LOCKS + 1) \/ (RPAGE_SIZE <= a < RPAGE_SIZE + 8)
  \/ (exists ak ar, (s_areas st) !! ak = Some ar /\ conc st ak <= a < conc st ak + 4096)
  \/ (exists b gh, (s_groups st) !! b = Some gh /\ conc st b <= a < conc st b + 9)
  \/ (exists rid r v, (s_regions st) !! rid = Some r /\ r_kind r = RKGroup
        /\ r_base r <= a < r_base r + round_up_pg (r_len r) /\ cell_read (get_shadow st rid) (a - r_base r) = Known v)
  \/ (RGOT_SSP <= a < RGOT_SSP + 8) \/ (RSSP_GUARD <= a < RSSP_GUARD + 8).

Lemma rrepfoot_ctx st a : RCTX <= a < RCTX + 928 -> rrepfoot st a. Proof. intros; left; assumption. Qed.
Lemma rrepfoot_mlock st a : RMLOCK <= a < RMLOCK + 4 -> rrepfoot st a. Proof. intros; right; left; assumption. Qed.
Lemma rrepfoot_nl st a : RNEED_LOCKS <= a < RNEED_LOCKS + 1 -> rrepfoot st a. Proof. intros; do 2 right; left; assumption. Qed.
Lemma rrepfoot_pgsz st a : RPAGE_SIZE <= a < RPAGE_SIZE + 8 -> rrepfoot st a. Proof. intros; do 3 right; left; assumption. Qed.
Lemma rrepfoot_area st a ak ar : (s_areas st) !! ak = Some ar -> conc st ak <= a < conc st ak + 4096 -> rrepfoot st a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros; do 4 right; left. exists ak, ar. auto. Qed.
Lemma rrepfoot_group st a b gh : (s_groups st) !! b = Some gh -> conc st b <= a < conc st b + 9 -> rrepfoot st a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros; do 5 right; left. exists b, gh. auto. Qed.
Lemma rrepfoot_known st a rid r v : (s_regions st) !! rid = Some r -> r_kind r = RKGroup ->
  r_base r <= a < r_base r + round_up_pg (r_len r) -> cell_read (get_shadow st rid) (a - r_base r) = Known v -> rrepfoot st a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros; do 6 right; left. exists rid, r, v. auto. Qed.
Lemma rrepfoot_got st a : RGOT_SSP <= a < RGOT_SSP + 8 -> rrepfoot st a. Proof. intros; do 7 right; left; assumption. Qed.
Lemma rrepfoot_guard st a : RSSP_GUARD <= a < RSSP_GUARD + 8 -> rrepfoot st a. Proof. intros; do 8 right; assumption. Qed.

Lemma rbytes_at_agree : forall m m' A bs,
  bytes_at psegs m A bs -> agree_on m m' A (Z.of_nat (length bs)) -> bytes_at psegs m' A bs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros m m' A bs (H0 & H1 & HB) AG. split; [exact H0|]. split; [exact H1|].
  intros i Hi. unfold mrd. rewrite (AG (A + Z.of_nat i)) by lia. apply HB. exact Hi.
Qed.

Lemma rrw_cells_agree : forall m m' A cs,
  rw_cells psegs m A cs -> agree_on m m' A (Z.of_nat (cells_size cs)) -> wmono psegs m m' -> rw_cells psegs m' A cs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros m m' A cs [[Hwf HB] HW] AG WM. split; [split; [exact Hwf|]|].
  - eapply rbytes_at_agree; [exact HB|]. rewrite cells_bytes_length by assumption. exact AG.
  - eapply wr_at_transport; eauto.
Qed.

Lemma ru64arr_agree : forall m m' A ws,
  u64arr psegs m A ws -> agree_on m m' A (8 * Z.of_nat (length ws)) -> wmono psegs m m' -> u64arr psegs m' A ws.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros m m' A ws [HB HW] AG WM. split; [|eapply wr_at_transport; eauto].
  eapply rbytes_at_agree; [exact HB|]. rewrite u64s_length. replace (Z.of_nat (8 * length ws)) with (8 * Z.of_nat (length ws)) by lia. exact AG.
Qed.

Lemma ru8arr_agree : forall m m' A bs,
  u8arr psegs m A bs -> agree_on m m' A (Z.of_nat (length bs)) -> wmono psegs m m' -> u8arr psegs m' A bs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros m m' A bs [HB HW] AG WM. split; [eapply rbytes_at_agree; eauto| eapply wr_at_transport; eauto]. Qed.

(* [comment removed for export] *)
Lemma rmrep_transport_unowned : forall st m m' W,
  rmrep st m -> munch W m m' -> wmono psegs m m' -> ivs_avoid W (rrepfoot st) -> rmrep st m'.
Proof. ltac2:(KReplay.run1z (kr_t_RMallocKit_B ()) [] "#+Ywp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000p,4CE__O1g001a!s4/3Lg0051S10g005TS11g0062S12Q!s%1g006WS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g007<S1;Q10Q11Q!sP%<O1S1=O1S1>pB1000S1?Q1?g007^S1@g008>!tb$9\S1A!ts&p,4RN__f3f2O4g00;ES1Bg00;`S1C!sJ&f4O2Q!s<$=OS1D!sY'4f3O3!s>%?<S1E!sq+!sT'@mS1F!sT6B\S1G!s7$2g00DLS1H!s4%!s$'g00F<S1If2!s]%g00G\S1Jg00I<S1Kf5f4!s<$J\S1Lf4g00LIS1Mf7O1O2Q!uS48f6O4!v2%!s+/f0Q!uZ,6!u+$Q!uU,7f6!u#$Q!uP,!sJ'F!sJ5G!s2$2Q1H!s/%!s$'!sz18f7!sz37!sz3!sJ,G!s2$!sz$!s/$!sx'If6!sL'JQ1Kf9f8O3Q1Lf8Q1Mf;!uz9<f:!uz;!tm+:f9!tm3:!tm3;f:!tm+;!sE%H!s/%!ug-!se+;!se3<f;!se+<!sE%H!s/%!uR':!sJ'!uR$=f<!uR%<Q1Mf?!uR9@f>!uR;!tX+=!tX3?f>!tX+?f>!tX%!s/$!u=+!sR+@f?!sR+@f?!sR%!s/$!u&%>!sH'!u&$Af@!u&%@Q1MfC!u&9DfB!u&;!tE+BfA!tE+CfB!tE%!s/$!to&GfDfC!s=%!s/&IfB!s1$!tZ'EfD!tZ%DQ1MfG!tZ9HfF!tZ;GfFfE!t0%GfF!t0%E!s1$!t0'HfG!t0%GQ1MfJO1O2fD!|g-KO!~m&NDS1NQ1@g00N^S1Og00O>S1PQ1PO2O1S1Qg00O\S1RfLO1g00QCS1SO!#3;%S3S1Tg00SQS1UQ1NQ1;Q1U!sN$U6S1VQ1TQ1Ug00UJS1WQ!sR$U^S1Xg00V7S1YQ1UO4S1Zg00VUS1[!sW$XQ!s?+\f1g00VnS1]fNO1O6g00XTS1^Q1Uf0O2S1_!tZ'Y6S1`g00YRS1ag00Z0S1bf1!v{%B!tk$Pg00[SS1cQ!s@%g00\3S1dQ!#8G3Q18!#8B$eO1!s$'S1fO2Q1a!t?'\QS1gQ!t:$\mS1h!t:-gg00^OS1i!t7,^lS1jQ!sL&1S1kO2g00`T!#:6'O2Q1Ng00b>S1lg00b^Q1S!sf&Q1kO3g00dFS1mO!#7;'S1n!y'%i201rpB1120i213rid!s3$1!t[$TQ1U!s+'!wh+Q!wc'Q1ZQ1\f3Q1]fPO1O6Q!v{%!t,$oO3!sZ>2Q1]fQ!sZ-1O2S1p!tx%fS1q!sb$Tf5f3O3!u{$e?Q1gQ!v5%5O1Q!v0%5!v0%r!v0$eYS1sf3!v-%!sR'3!sR+!#<y%tO2Q1s!s`$2O2!u{%S1u!|7/i222r2!u~$2i234rid!s4%3i242r1!s2$4i254rid!s4%5!vN$O!u[$PO2S1vg00g@S1w!u|'w!u|&vQ1wQ1Wg00hcS1xg00jD!zz'Pg00jbS1yO4S1zg00k;!{=-PQ1yg00k\O6S1{Q1wO4S1|Q1[Q1xQ1zQ!s:+}!{a$l:S1~!{a%!w'$w!{\$20!w'$m^S21!wV$U!{I'!wp8g00n8!uL%f3O3S22!x\-_O3S2!#5#$!{4&nU!sR/4O2S!v8&!wU$24Q!{o%!wV$0!wV$26!|s-Q1c!sK,!|<%Q!xz$g00o2S27g010VS28f0O1g0129S29O3S2:O1!t2$sf0O1!xh&0O1Q24!{W'!{[$2;O2pB0120!xh'i262a!{f%6i271a!s1$7Q1vg013]S2<!v:&2<!x-+2<Q1W!w:,2<O4S2=!wN0!s:%>f1g015@S2?!wN,2<!wN%@O3Q!wI/!vg%2:!s+$!vS2dQ16O1S2AO2Q!vO%!vL-!s<$1a!~:'S2B!u[582gh!uP$8i291b!s1$9!#;`&!#952MfKO4f0!t3$QQ1RfNO1Q!#7`%!~lD1!~8-_O3Q!#3n&!#3i$!#3bWS!st%!#3XET!sP%pO3Q!~01!~&%!}z%!}t%!}l-!}H%!}\7|Q1}f1Q1~!uH&20!w{2!t^<Q!|7%S!|7-CQ!z=5!z7%!z2+Q!z,:2=Q2>f1Q2?!tW'!yT4CQ!xf5!x`%!x[1!x0JR!x0pT!x0LU!x0|R!x0YT!x0-D!x0hR!x0:D!x0F!}c5QfO!}c%!xDGT!xDpW!xDLX!xD|U!xDYW!xD-E!xDhU!xD:E!xDH!w>PX!w>LY!w>|V!w>YX!w>-F!w>hV!w>:F!w>D!|Z5UfS!|Z/!wRGZ!wRL[!wR|Y!wRY[!wR-G!wRhY!wR:G!wRF!ubJZ!ubY\!ub-H!ubhZ!ub:H!ubB!z45YfW!z4%!uvG\!uvY^!uv+!ush]!us9!tTC_!tT-!vCBPQ1@g016eS2IO1g018FS2JQ1Kf]f1f0O4S2K!sL$BQ1gf3f0O2Q1`f0Q1if3g019hS2Lg01:HS2Mf2O1O1O2S2N!#6m$Mfaf1!tG07S2Og01;mQ1Kf_f3f2f1O!#HT'af3O2S2PQ1gQ2Ng01=UQ!#UR%!#Pd$2Q!s6$8O1S2RO2S2SO2O2g01>2f`f_f4f3f2g01@4S2!#Tf&f^f`f_!t[$O1f4Q2LQ2M!#Q\%2UfHfFf1g01AcS2V!s@-W!t`%Q2UO2S2Xg01BHQ2QQ!tF%YQ1`!sD$QO2S2Z!sR'R!v=$!s1$S!un'S2[!s/'\!sN'!s\$]g01C0S2^g01CL!t&%f1O3pB0000i2:2Ha!x&$:S2_Q2]Q2^!sf'S!vs0:S2`!u:$D0S2ag01DJg01E0!t9'O2S2bQ2ZeO1S2cQ2[p-0Q1Pg01EQS2dg01F1S2eO1Q1@Q2e!xv$F]S2fQ1Pf!x>$gg01G;S2hQ1P!sE$GYS2ig01H=S2j!s;'HhS2kg01IGS2lQ2lg01IgS2mg01JGS2nQ!sQ&Q2kQ!sG$Q!sB%kS2o!sB:KOS2p!tz%L:S2q!zJ$aO2S2rg01L]S2sg01MDS2t!sA$!yV$uO4g01MgS2vO7S2wg01NGS2x!t27f3O6S2yO7g01NkS2zQ2lO1Q2wO8g01OM!sZ,mO2S2{g01OoS2|f0f2Q2aQ1lQ1!s@$}!}M$lg01Paf0f!{f$mO3dg01QM!u,%f1O3S2~O4S30i2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x1!x~$>i2?4__p!s4%?!x<%!|R,0O2S31f!#Z=&!}9$S3!yG/>!s+$?f0!#RZ$f9!{{&!#_8$33O2!yy$f9f5O3i2@7__arith!tZ$@i2A6__sat2!s6$Ai2B!s6%1!s6$B!s<'C4cstr!s4$CQ2WQ2XQ2YQ2\Q2_Q2`Q!zH-Q1PQ2dQ!zA2QlS34!sA$!zG$2O2S35!{N$RJS36!w]$O4S37Q!zV&Q2i!xQ7Q!z89Q!y#:4O6Q!zN9Q!zI'RhS38!th$uQ!z7&!#4Q%2S39O3Q!zT$SK!sI$!zr$2QO2Q19O3S3:O4Q!zW$3;O7Q!z/'3;O8Q2{Q30!y$%!xt%!xk%!xc'D4__x!#7u$D!xi1PQ1Bf!#_t%f0!xi$!#5q$!s9&1!zN$!#3=1!xt%D!xz0af9O2Q33!xi$4!x^%!x>%!xJ/!xB%O<fGO7i2E2H!u'%Ei2F2HP!ti$Fi2G1H!s1$Gi2H2cs!s2$Hi2I1A!s1$I!#9t$Q2IO1Q2KQ2OQ!#9p$^!#vT$!#CB3H!s+$Ig01SnS3<!#jJ,]O!#s71]f[O3S3=!s<$!#o2'[O2S3>!s:$F!sP2?!s<$G!s5$2S3@Q1H!s2'AO2S3BO2S3CO2S3DO2fVQ3<Q3=Q3DQ1B!u+&\g01TIS3Eg01V1S3!t0,O2O4Q1Bg01WdS3G!sS$Q1iQ3EQ!#iO0g01YCS3H!#;7,3I!s,%JO1S3K!s2%LO2S3Mg01YhS3Nf]O1!t-$Q!t%?Q!s|%3H!s/$!t&&OO1S3PO!#j]+3QO1S3RO2S3Sg01[QS3T!t-+g01]9S3U!t3G!s+&!t6&VO1S3W!t6,!s<%XO2S3Yg01^WS3Z!u=-!t0B3HQ!ss5!wp$\g01`CS3]!ss&!w_&!tz@P!sp3^O2S3_g01amS3`!sp%!#c_&!yx-^f\O3fR!zq'Q3EQ!xa,_!xa&!wY&_Q3MQ3Nf`!wp1_Q3SQ3T!s=-U!s=&YQ3Z!s=6\Q3]!s=&!tE%_Q3_Q3`!s:%!ts,!t/'`!tF&a!tF1`!tF&a!t/1`!tF&!s=5!tF$a!tF-`!tF&a!tF,!v9-bf`O3f0!t<&b!tS&c!tS1c!tS&d!t<1c!tS&!s=5!tS$d!tS-c!tS&d!tS/!t,'d!t,&e!sn1d!t,&!s=5!t,$e!t,-d!t,&e!t,'!uX-ffd!uX-f!t:&g!s{1g!t:&h!s=4!t:$h!t:-g!t:&h!t:,!sU'h!sl&i!sl1h!sl&i!sl-h!sl&!s:$!t~0jfh!t~%!sb$j!sy&k!sy1k!sy&l!sy-k!sy&l!sy'!sS'l!sS&m!sS-l!sS&!s:%!tL,nfl!tL-n!s`&o!s`-o!s`&pO1O4g01c]S3ag01d;S3bg01dZS3cQ!s1$e:S3dg01eVS3eg01f5S3fQ!s%~!s%Ve!#3P$gO1S3hO1S3i!#3e+jO1S3k!#3{2l!s71O1S3m!s95n!s95o!s95pO2S3qO2S3rQ3bQ1NQ3bf0Q3pO3i2J1npB012JS3sQ3aQ3bQ3pQ3sQ2!s2&O2Q3rg01fTS3t!sB$eO2O6S3uQ3cQ1:g01g3S3v!t%$:!wZ%gOS3wfrg01i3frQ2Lf0!#xD$i2K1i!t>$KS3xQ3qO4O2g01jVS3y!sh'!s>&6!tx%!t4%Q3NfqO1O2!u,$S3zeQ3z!t~'rQ3sQ!t^'Q!tY1k5S3{g01lYfs!tW,1!tR'|!tR&Q!tM,|!tM8Tfr!tM-}eQ3}!tM'c!s+$dQ3eQ3nO2S3~O2S40!w20nO3!w,&41!s^'nQ41!w,'nO2Q40Q3tQ3n!w$'42!tK$=!uH'=!uH%n;S43g01o_ft!uH544Q3~!uH/=Q!s9'!uH/=Q3Zfs!uH%nO3S45eQ45!th&40Q41Q!tM7Q43g021Efu!tH66!tH56!tH8]ft!tH-7eQ47g022iS48Q1Kft!#8o%uO1fA!#Ub,Q3MO2S49!#wF%3Mg024NS4:Q1d!$<i$4;Q2L!yG,u!tn%O2!#F|+!t0%u!#7G%vO1f>!t00SO2S4<!t0'SQ4:Q!s{0!sZ$!s{2g024kS4=Q1Kfv!#6I%wO1f;!t$0YO2S4>!t$'Y!sz'=!sT&!sz%!tu+!ss$w!#5p%xO1f8!ss0\O2S4!$&w&3\!ss-!sT$!ss13<!#6T%w!#?{0yO2S4@!#<r-w!w@&yO1O4S4A!s@0!vP$!s@&B!#8G+w!uh&!s@&C!s@0!u5$!s@&D!tT,_Q3`!s='EO2S4FO2S4GO2S4HO2fLQ3EQ4@fI!#Q|+3E!#\X-Q3E!#QW$!uD-zO!#\[%!wY&6OS4If{f1g028NS4J!v]'!#Dn6!#F%5!#GH-I!#6S34K!s/'L!s>1Mf1O2S4NQ1`f1Q1iQ4M!wd$f!s%~3fQ3p!tq3!s$SS4OO1S4PO2S4QO2S4R!#=u$!uA13LO2S4!yn$S4Tg0295S4UQ4NQ4R!sQ21Pf0i2L1x!~~$LQ3LO1S4VO2S4W!wh$9^S4X!sa$NQ2ap-0Q4NO2Q1N!s1%Q4NO3eO3g02:DS4Y!#R6&`!t$$!s{&!s4$Q1Pg02:iS4Z!tO$f0O2O1i2M1y!sM$M!sS%S4[f1f1Q2a!#]]&4\Q4QQ4Wg02;GS4]!t1'!s%/i!t=0!s19i!sS&!t$$g02;mS4^!tg+<PS4_!#S{$0O2O4O2i2N1m!sc$N!#8d&`Q4M!yB$aQ1PQ4MO2Q4PQ4Vg02=4S4aQ3b!tc,2LQ!t[<3b!sj&!#7G&!us'bQ4OQ3L!sD&3LO2O<OBO<O6f0O4Q4TQ4J!#7N2|O!vE$cQ3n!#pw%!tK$4cO1S4d!|Z$7O1S4eO3S4fQ4Y!tu'NQ3bO1!tt$N!#Y,$3bQ3bg02=Y!sn+f1!sI$!tu$3!#;r%1f0!xa$>6!vM&3!x11gQ4cQ4d!vF'dO2Q3nQ4e!s7'eO2S4hO<f7O4S4iQ4f!uM4Zf}!uM%j!uM3jO1S4kQ!uE%l!uE@4gQ4jQ4k!tF'k!tW+!tL$9O4S4mQ4l!tL1:Q3Tf~!tL%nQ3p!tL0nO1S4o!#4O/3VO1S4pO1S4q!}[%rO3S4s!tiDnQ4o!ti'oO2Q3pQ4r!s7'rO2S4tO<f;O4S4uQ4s!tt4Np+01@!tw%v!tw3vO1S4wQ!tZ%x!tZDvQ4w!tI'w!tZ+!tO$=O4S4yQ4xQ2V!v?+p+01A!tI%zO1S4{!#;<%2LQ!s7%|O2S4}!sY'=Q3]p+01B!sY%~O1S50!sY-!w5%51!t1-!uT$C!s>%2O1S53!sV,52!s>%4!t--Zp+01D!s>%5O1S56!sV-5!s>%7!#cR4Q!#cL4Q2g!#b{Z!#b`=!#b2%4MO2S58Q2sQ2u!#b3&59!saBug02>YS5:Q!#cI$58!su&3LO2S5;O3S5<!st&!#b~,!tu:!t=EQ!t85!{Y%3Q!{I$5=O2O3!t?+S5>!#d7B!si$BQ1gQ4M!#>e+!#:D$!#:a4!t-$2O2S5?!#d&-f0f>f<O2S5!#cf$@i2O!#i<$7!s6$Oi2P!s6%6!s6$P!s<'Q5cstr!#iq$Qi2R!s5$!#ip$Ri2S!s5$!u1%S!#dU$i2T2L!s8%T!s+5i2U3Ha!sE%U!#A4+1!uM%1!#A4%!u;,Ae!#5y%:!s+$7O4Q3<Q4AQ4Hg02?@S5Bfx!#C`-fEQ!#ua+v!sB$1MfyO1Q3M!#Fn3!#D:$2S5!|<$f`f^!#P3,b!w?,3!w?$S5D!#C%+!ss,!$M<$S5E!u&%Q1Mf|f!s8$F!#xX-!#;Q$g02A@S5GQ3bQ5C!t3$BQ!#Ik,!s|,0!s|%H!#Fh%S5I!#;3%Jf3Q3pf7O6S5J!se;Q3pO1S5KO2S5!{O$M!sl&NO2S5O!uQ&!uG'5M!#Hf$If|f1Q!#D{'4S!u>%P!yw,SQ!su%QO2S5!#Az%!sF1!tP%4rO2S5!t@$T!x8%UQ4UQ5PQ5R!sW8!#=z,4rO1S5VO2S5WO2S5XO2Q4X!sb$P!#B%%5P!#B%'!s=$O3eO3Q!#A|<!#AR%4\Q5QQ5XQ!#AC^4`!u+$S!#8C&SO!$Fw&!s=$O3eQ5LQ5W!t394:!t3E!sJ$Q!#BP&Q!#BK&Q4_Q4:!#BF+!sT$!#BA&5Y!w=$;!sZ';O2S5ZQ5KQ5VQ!#B?M4b!#:`,S5[OBS5\OBS5]!#B&'5U!y9,1a!uw$S5^Q1gQ5Q!y|&_!y0&!s<%T!#Nj%S5`!xs$^Q5_!sB'X!sB$!xN$^Q5^!xN'^!xN,^Q5^!xN3g!u40g!v>'ZQ1g!#GG&!sC$!#B7&5a!xg&5]Q2S!s%$!#Dt$!t|$b!#><&SQ2SO3eS5c!uc$3O4Q5`!#Dg5!#<c%d!#B@15dO1S5e!#B@$5f!#>yB5dQ5!#C`&5e!#B@45gQ5!#Cf5!#@J+5h!tO3hO1S5i!tO&j!tODhQ5i!tO'i!tO1;O4S5kQ5j!tO,4z!#Aa-4|!#AY$5!#DxDzQ4|!zV'|!#AY45mQ5l!#C&8!#A+$5!#D{25nO1S5o!tO&p!u^DnQ5!#D^&5o!tO1?O4S5qQ5p!#C&2!#Aw%rO1S5s!#AG,r!s>%t!#C#2!#Aw%uO1S5v!sV-u!s>%w!#C#2E!s>%xO1S5y!sV-x!s>%z!#C#2F!s>%{O1S5|!sV-{!s>%}!#C#~!#C#B5<!#Bt/!#AZM<g02A\S5~Q!#Cn+;O2S60!s4'rO2O3S61!#Ak,!#C+'!#AsOS!#As+!#:2$Q!#AY3?f=O2S6!#@|$!#A_$O!#AE-!#A<$!#A3$!#A&-!#@|<V2B!tj%V!s+$UQ!#@`3i2W2B!t@%WQ5Cf7O6Q5JQ5OQ4!s+$!#=w15SO2S63!#4h$64O2S65Q4UQ49Q5N!sP1WO2S66!#6^'49Q49!#W1&9!#W1+9Q49!#6^B5aQ5MQ66!#<#b3MQ3!#U\&3MO2S67!#;s%5\OB!#7A%!#6|%0O4S68Q65!#7#5!{[%69!#5V169O1S6:!#5V$6;!~vC69Q6:!t\&6:!#5V06O4S6<Q6;!#Sg5!#V6$6=!tL3=O1S6>!tL&?!tLD=Q6>!tL'>!tL18O4S6@Q6?!#Sg5!#U5$6A!#5j16AO1S6B!#5j$6C!tLDAQ6B!tL'B!#5j0:O4S6DQ6C!#7;4!#;A%6E!tL3EO1S6F!tL&G!tLDEQ6F!tL'F!tL1<O4S6HQ6G!#782!#;;$6IO1S6J!#5X+6I!s>%K!#782!#Sl$6LO1S6M!sV-L!s>%NQ2V!#9@$6O!sD&5oO2S6P!#6y2!#8Y$6QO1S6R!so-Q!s>%S!$7N;!#R}~!#R},rQ2sQ!$6`'5;O3S6T!#S$&6UQ2yO7S6V!#65'6U!#65B!s+$!$;p2Q1if0!#S>$6WO2f!us$X!sB,1!sB&YO!$<'864Q3Ef<O3!t8$!#6]e!s+$!#6W$W!#Nw/5I!#G<$!#6G$g02B?S6ZQ5NQ64!#5<D3!#5<h!#51%S!#I~_!#IM'!#IB$4rQ5[OBS6[!#6++bO<Q!#5~$!#4^$!#3>$!}v%!|V%6JQ6KQ6MQ6NQ6OQ6PQ6RQ!zu~!zu,y!zxA!zr%6TQ61O3!{'$!$>+'6\!#=~,6\!zoRf!$q-$iQ6WQ5S!$=u1Q6Y!s;,!zh849!zhx!$>`%!#=}&O<f_O7Q3<Q4BQ4GQ!#Wq&!#t9&fA!#Wq;!#wa6!#Wq$6]O!#Wq@Sf0O2S6^!#Wq+SQ!#Wb'!#WY6Q!#WT$6]Q!#WT%!#y7,!#WE+6_!#WE'2Q3pf6O6S6`!sV4LO2S6!$NP$S6bO2S6c!tj&!t`'6a!#W27!#qW%RO2S6d!#4%$e!#VD'6d!t$&fO2S6g!#Q3$!sF2!t@$hO2O2S6iQ4UQ6eQ6g!sL3WO2S6j!#Ag$6eQ6e!#Ag%6e!#Ag'!s=$!#VoL6fQ6j!#3Xb6dQ6!#m+&6d!#Vo'!s=$!#Vo+5\OBS6k!#TW'6i!#TW/6dO2S6lQ1gQ6f!wI&m!vJ&!s<%h!#TW&6n!v@$lQ6m!sB'j!#Dw'6lQ6l!v6'l!v6,lQ6l!#DwE!v/%6k!#Ct03O4Q6nQ!#RR$!#Q/$!#O~$!#N[$5sQ5tQ5vQ5wQ5yQ5zQ5|Q!#Lc~!#LcD!#gv2!zY$oO3S6p!#L|Y6pQ!#LVd6d!#LV+!{V%!#LV1Q!#LNl!s+$!#LH=X2B!#6A$XQ6]f6O6Q6`Q6cQ4JQ6c!~z4!zO$q!zW&rO2S6sQ4UQ4<Q6b!sP1!}\$t!#LH+<Q4<!#LH&<!#LH+<Q4<!zOGaQ6t!#>2cSQ3!#\D&3!u8$u!#LH@vQ6s!#=H~!#=HA!#D=,!#E3N!{G%w!za'!#=+N!#DY1!|=$xO!$Y^=!#kx7p+01HO!$3k0Q3EfAO3S6y!tK$!{?qX!#<6/6_!#;[%!{/%6ZQ6bQ6r!ywEq!ywi!yl&SQ!#D03!yf~!yfG!#D0`w!#D06z!#D0-z!#D0Z!#K{$RO2!#D76x!#D7B<!#D7~!#5l&!#D7,CQ4Fg02BjS6{!#D<$!$95&f=!#D<;!$;u0!#D6%|O1!#D4-n!#D40Y!#D4$}!#D4+Y!#ty'!#D8C|!#D8&!$=G/!#t`$!#7e%~!#D<'1Q3nf5O6S70!sZ5Q3nO1S71O2S7!sa&73O2S74!tz&!tp'72!#DD>XO2S75f!sm$6!#CV'75Q!t$%7O2S78!#@x$!sF14eO2S79O2O2S7:Q4UQ76Q78!sL2!#NQ-eO1S7;O2S7<!#9s$76Q76!#9s%76!#9s'!s=$!#DTL77Q7<!#3%b75Q75!#9z%75!#DT'!s=$O3eQ71Q7;!#rkR!#]''S7=OBS7>!#E5'7:!#E5/75O2S7?Q1gQ77!x:&@!w;&!s<%9!#E5&7A!w1$?Q7@!sB'<!#=d'7?Q7?!vo'?!vo,?Q7?!#=dE!vh%7>!#E547A!#E5~!#E5~1P!{J&BO3S7C!#E5Y7C!#jr&!{\$D!#E@b75!#E@+!|R%!#E@~!#E@@Y2B!#6R$YQ6|f5O6Q70Q74Q4JQ74!#3~2!uv%E!zb&FO2S7GQ4UQ4>Q73!sP0!~H%H!#E@+>Q4>!#E@&>!#E@+>Q4>!zZG2Q7H!#>GcYQ3Y!#E@&YO2S7I!~8&7=!#E@67JQ7G!#E@~!#E@x!{R%K!#E@e!|H$L!#=x6Q!#D`wY!#<b/6~!tj$J!zO&6ZQ73Q7F!y?EE!y?i!y4%4e!y40bO<Q!y-~!y-H!#D`_7KQ7D!#D`27M!#4x,7M!#D``XO2Q4e!#D`27L!s;,!#D`8>!#D`~!#54&!#D`,DQ4EQ!#D[&!$VP&f9!#D[;!$X]0!#D[$7N!#D[?\f0O2S7O!#D[+\!#D[K7N!#D[&!$Z//!#D[-7P!#D['0Q3nf4O6S7Q!sZ3!#CQ$R!sY&!s'$T!tr&!th'7R!#DS>[O2S7!%_y$7V!#Ce+U!t$&WO2S7X!#@>%!sF0!#8}$Y!#@H$ZQ4UQ7VQ7X!sL2!#8y$[!#@R%VQ7V!#@R&V!#@R+VQ7V!#DCMWQ7[!#DCcUQ7U!#DC&U!#DC+UQ7U!#DC+!#Cb$\!#Cb+Z!#Cb0UO2S7]Q1gQ7W!wI&^!vJ&!s<%Y!#Cb'_!v@$]Q7^!sB'[!#Cb+]Q7]!v6']!v6,]Q7]!#<-F!v/$7\!#Cb5_!#Cb~!#Cb~1P!zY&`O3S7a!#CbZaQ!#CWeU!#CW,Y!#CW~!#CWDZ2B5!sD$ZQ7Nf4O6Q7QQ7TQ4JQ7T!~z3!}X%b!zW&cO2S7dQ4UQ4?Q7S!#3L0!}\$e!#CW+?Q4!#K3&4!#K3+!s=$!zOGRQ7e!#=>c\Q3\!#CW&\O2S7f!#CW@gQ7d!#CW~!#CWy!{G$h!#CWe!|=$i!#CW~!#CW0Z!#;^/7!%6p$J!zO&6ZQ7SQ7c!y?Eb!y?i!y4%!#CW6!y-~!y-G!#CW`h!#CW6j!#CW-j!#CW`[!#CW8i!#CWB?!#CW~!#54&!#CW$fL!$r\+f!v5$!#B`%_!$r>0_Q!$r>%`fz!$n`%!#^^'{!#A15^O2S7k!#A1$l!#@C+kQ2LQ3lO1S7mO2S7nO2S7o!#=m%!sN1AO2S7p!#=w$qQ4UQ7lQ7o!sL2!zo-2AO1S7rO2S7s!#>9%lQ7!#y+&7!#y++!s=$!#AIMnQ7s!#AIck!uJ$!#AI$k!#AI+kQ7kO3eQ7mQ7r!#^fRlQ2A!sz&2A!$mT17qQ!$k3%!$ik$!$g{$yQ4xQ4{Q4}Q50Q51Q53Q54Q56Q!$d]~!$d]D!#@+2^O2O3S7t!#@%Zt!%Hc&A!$cA/!#@1Xk!#@1,p!#@16!$c#&!}S-!}__!#@'5O4!s$,!sJ$Z!s+$Y!s+$X!s+$Wi2[2L!sD%[i2\2L!#3E$\i2]2L!#A{$]i2^2L!$d9$^!%7f,qfoO3ei2_2C6!t?$_i2`2C5!s2$!$wf%n20010!s#$12!s/&!sF$Gi2a2C4!s2$a!sR+1!sR;b2C!uQ%b!sREc2C!#Ne$c!sREd2C!$Y7$d!sR=Q3<Q3>Q3CQ!%IK-2DiS7ug02FSS7vQ2Ig02G3S7wQ3{Q1aO1O1!{m$IO1O3S7x!%'#$!se,HTS7yQ!s`'JCS7zQ43!s`6{!s`3KdS7|!s`+MRS7}!tB$f!s`3~!s`3O3S80!s`%Q!s[$g02P_S81!s`282O!%GL+81!sX+g02RM!xm&!sY33!%BK+!%Mo'\O2fN!so&^Q7uQ!u}1_Q7yQ!uV1_Q7|Q!u/1_Q80Q!t`-_Q81Q!t=/!sO'`!su5`!su5`!su2`!su/!u2-`O2f0!sJ&b!t$5c!t$5c!t$2c!t$1!sM'd!s`5d!s`2d!s`,!t`-d!t`-f!sk5g!sk2g!sk/!sK'h!sK2h!sK'!t6-h!t6-j!sV2k!sV'S84!%3X+k!xJ5k!vQ'S85!s<0!u,%S86!s</!t3&S87Q84O2S88O2S89O2f@!t%%f=!#6Y,u!#?K/7u!#?K%7x!#?G+g02Slfo!#?I/!$}#-HQ12Q!%1k18:f1O2S8;!#>i'8:Q2LQ3iO1S8<O2S8=O2S8>!vo%!sN11dQ14O1S8?O2S8@O2O2S8AQ4UQ8;Q8>!sT3!#=%+8?O1S8BO2S8C!#?g$8;Q8;!#?g%8;!#?g'!s=$!#?gL8=Q8C!#?gb8:!uz$aQ1PQ8:O2Q8<Q8B!#?XRiQ8?!sk'?!#?X18AQ1!$|M~!$|M48:O2S8D!#>cY8D!sm'?!$z~08E!#>f'8E!#>fL8:!{3,!yM%Q8A!$`<13!zV%F!sh$!#>n$U!{r,!$yI-7u!tf%2O2!$yF785Q89f@!}R%f9!tU,7y!|b1y!|b'{!|b0Um!|b4!%<$-!s2+12Q4KO1S8GO1S8H!|u/O1S8I!uG%J!{y,IQ!%;d%!%M:$8KO2S8LO2S8M!||&!sS01d!%e,&8N!|y%O!|y$JQ8M!sQ3!zU-!s\&1S8PO2S8Q!|~&JQ8J!|~'J!|~,JQ8J!|~NLQ8Q!|~dI!v%$!|9%IO2Q8KQ8P!|~S!ve%!ue'!su&!vQ+O<S8R!}8/OQ!}8~!}88IO2S8S!}8[S!%,E,!xs&T!}@0U!}@,U!}@NI!}@-!%zG$8O!#I$/!}89y!}81y!w0-!}=<6Q88f@!#;S$f5!tR,7|!}=1|!}='~!}=0Wk!#:yB!}@%8G!}01O1S8V!}2%W!|2,V!}2$jO1S8XO2S8YO2S8Z!},&!sN04;O2S8[!}$%\!}$$WQ8Z!sL2!zL/;O1S8]O2S8^!|{&WQ8W!|{'W!|{,WQ8W!|{NYQ8^!|{dV!ur$!|{%VO2Q8XQ8]!|{Sj!$]K$O<S8_!|d/\Q!|d~!|d8VO2S8`!|d[`Q60!|T0a!|T,a!|TNV!|T-!y@$Q8\!|TF|!|T1|!z&$!|O=7Q84f@!#Df$f1!tM-0!|O080!|O&8!%O|0Y!|O>!|U/!|d6J!|a3!|m1b!|m%c!{w,bQ!|e%dO2S8e!|e&!sF0!|e%f!|e%g!|e$cQ8e!sL2!|U%h!|U&cQ8c!|U'c!|U,cQ8c!|UNdQ8h!|UdbQ8!%K3&8b!|U+!{t1g!{t~!{t9bO2S8i!{t[i!{t3j!{t,j!{tNb!{t-!xO$Q8g!{tE80!{t080!{t=f@!#NP$f!$o$,81!{k11!{k'3!{k0[j!#9<?!{Y%!#CC4!#eu$8!#e#+8k!{H&mO2S8n!{H&!sF0!{H%o!{H%p!{H$lQ8n!sL2!{H%q!{H&lQ8!#e]&8!#e]+!s=$!{HNmQ8!$QHc8kQ8!#e]&8k!{H:p!{H~!{H9kO2S8r!{H[r!{H3s!{H,s!{HN!#cn,!xO%Q8p!{HF1!{H11!{H=!s$'i2e2G!#b;$ei2f2G!#as$f!#bGDg2G!sz%g!sREh2G!#as$h!#asDi2G!#as$i!#asA?Q3BQ1x!&DN5x!&DN1_!&DN'fMf2!%XU$Q!#^I+g02]kS8tf`f!|Y$u!#`[-Q1ig02_LS8v!&n8$2a0S8wQ19g02aZ!#`F+2S8x!%dU$!se-wf`g02c:S8y!$5G%!sD+w!#a`$d]S8z!&o'$O1Q7xO3!s$$4!xA$!x~$31!xw$g02!&uk$S8{!u0&a!|}$iQ8tfbf4O2S8|g02geS8}O2Q4:g02iJS8~f1O2S90O2g02k0S91fbg02l\S92!s0$nES93f4!sq$}Q90O2S9!&$p&!&28%i2j1k!z:$j!vU'!sU$u!#=|8!s%,OO1O1S95O!#=k296O2!#eF'ofQ3ng031GQ3n!$8&$!#d3'97!#`{2`Q8tf!&EU$98!ws2Q8vf2O1Q!wS8aQ8yf2!wN5Q8z!&G5%!wI6!w5+b!w5,cf5O2S99Q!w0$90O2Q91fcQ92fcQ93f5Q!v_3!vZ0`Q1iQ98Q!uz$!uV%g032nS9:!&'^,f4f3O5!#d^,99!uc64!uc;cQ8yf4!uc94!ucDe!uc,ff8O2!u`1fQ92ffQ93f8!u`Ac!sj&df6O2S9;!ui/!tA3f!tA,gf9O2S9<!tD1gQ92fgQ93f9!tDAd!sm&ef7O2S9=!tD,Q!w$,ffdf8f7!w$$!tU/h!tU,if;O2S9>!tU1iQ92fiQ93f;!tUAg!sm&hf:O2!tR-!#fa'gQ9>!xA6:!xA;iQ8yf:!xA9:!xA2S9?!xD5i!uR,kf=O2S9@!uR,S9AQ91fkQ92fkQ93f=!uU+S9B!uX1S9C!u[/9>!uU$S9D!uX$S9EO2f<!s=$?!#T9-8tfjf<O2S9Ff!t@$G!#B/'9F!#TE&!v-4;!v-;jQ8y!'2&$!v-5;!{I31!#C++34[S9Hfkf1f=f<f;!#C5+9@!#6'$I!#<4'9@Q2LQ3mO1S9JO2S9KO2S9L!z}%!sN11dQ4qO1S9M!vT'NQ4UQ9IQ9L!sQ3!#AE+9MO1S9OO2S9PO2Q4ZQ9IO1S9Q!#BjG9KQ9P!#Bjb9@!u]$aQ1PQ9@O2S9RQ9JQ9O!#TfRmQ9!%B?&!u{$!#hc-9N!sk'!#CV1!&J2\!#BvA2sQ39!#Bk%S9S!$%-A9!#CN+2u!#D=%!u;$3S9!%:n&O!%ezC!t5X1f!#im09!%;iHD!w_'BQ1g!&Jh$S9!$Ju'f0!u5$S9W!#<+&1g!&Jz$S9XQ1`f2!$;W$!tK$!s<$Y!$4q3Df0f3Q8tfmf?O2S9Zf1O3S9[!#ES,EO!$$6$G!s+$!#55%9CQ9EQ1PQ8{f>Q9AQ9Bf3!#CV$!u#+!#49+lf>O2S9\!t~$Q!&,J$3KO1S9]!t}%^O2S9!$4t09_!}M$oO1S9`!u7%Q9Hfmf1f?f>f=!$4t/1iQ9Z!t++9]!'A~$S9!&St$9b!}P,aQ9`O2S9cO2S9d!~C&!sF1]!vM'e!~;$bQ9d!sI2!~;/]O1S9fO2S9g!~;&bO1!~8IcQ9g!~8daQ9a!}H'aO2Q9`Q9f!~5SoQ9]!sk']!~53e!sn,7vQ2eg036[S9hg037GS9iQ1Pg0380S9jQ1PQ3iO2S9kQ!s?+YS9l!s1%9B!t0'S9mQ!sU&gO2S9nO3!s6'eO2S9oO3O3g039kS9p!#Dv%eQ9h!s|%!sQ'hO2S9q!s:'l!s+$!s~+!#o}%2S9rO3Q!sx%Q!ss$!#4N%!s7$!#4R'4!s[$5f1!&X/%3O2S9sO4S9t!$6D|9TQ!%WB-!v8%!&Wl&!&Nr&2S9v!#>/$w!#5H/!#46L9wQ9u!$6Z6!#75nrQ2sQ9v!tkH9vQ5:!#nO+!#a^'4!&0X'S9xO2!u#59UO8!#69Hi2k4__x!#Qy$kQ!|i,!#3:&9WQ!#3~$!#nI09y!~`+Q1BQ2PQ1`f3Q!t]$!#6c&2!y4%z!sA%1if2!#6c'!#6`'!#6f1!s+$kf0f5!#6n$ofAO2f1f4O5!#6j<!t~01iQ9\!#CS$4:Q8~!#68${O2S9|!#BJ$!$}E+9|Q!#63'1Mfm!#5]$~!te-7!~4%BQ!s\1!#C$2wflg03:WQ92flQ93f>Q!#PS%{!#5|%:0!#B}0!s[+<:Q!sB<=]!sB4!#S5$3??!s@%1!s@4@c!s@4!$6K$3BG!s@,!#Pe'!s$-!#DG'Q!uyM91flQ:0O2!sd=O4i2l2Hk!wr$l!s+$jf<Q9DQ97!#b7-!#Fz$96O2S:!#bB0:!#bB&97!t5/!#F77!#E,$!sl%!%R{$:3!zs+:2!$c,$:4O2S:5!zg%!sF14e!ww'6Q4UQ:3Q:5!sI27;O2S:7!#:e$:3!#:eI:4Q:7!#:eb:2Q:!&l0$PQ:2O2!$X0,!#:#':6!s}&!#E6~!#E6+!#DX26O2O3S:8!#7&Y:8!$_i9!#D:V!#D+%!x{$9!#4m/:9!xX+Q!#Cv6Q!#Cb@!#ai$m2A!#66$mi2n2A!#`i$n!#`iDo2A!#`i$o!sR'1!sR6212!sX%!#c3$6i2p2a!|T%pQ3?eQ3<Q3@Q3AQ1x!&},5x!&},1_!&},'fI!#a3'21Q1=!s%$!#\B+!#\9/wfag03D2S::!#[w2z!'G'$!#]6':;!#Y6$N!#@S$EUS:<Q8wQ1<!~'%dQ95O1S:=O2S:>g03F3S:?!s|$3O2i2q2w8!uT$qO2!tg6aQ8|!tg0bQ::!'NO$O1Q!tK/Q:>Q:?!sA$3!$oz%qg03G\S:@!#\>'4f0!t,0cQ9;!t,0dQ::!'O/%!t,85!t,%!sh,dQ9=!sh0eQ::f6!vS3!#6|2!s|+!vK'1O2Q:=O2Q:?!sd$3Q:@!#ZC'4!$BC,9<!t=0gQ::f8!t=33!t=C4!t=-9O1O3g03IJ!wD3hQ9F!t<0jQ::!#Vq&S:A!v@7;!wG/f5!#[5;wfiQ::!#Zn2zf5!u11S:B!u455!u4-:O1O3!#Yd$:Bf!#}N&!#YQ<:A!t:,6!vE2!#Xs-Id!#9_3!#Xf4kO1S:CO2S:DO2S:E!#Xf93HQ14O1O1S:F!#9_&G!#Xk%:E!#Xk<:FO1S:HO2S:IO2Q!#XcI:DQ:I!#Xch9RQ:CQ:H!#MIRkQ:!%my&!uh$!#MI-:GQ!#:Hq!#VtW!tf$!#Vt,:J!#9k':J!#9kR!#Vv/!xR'!s?$!#Vj-!s?'!#9oSf0!#9q$r3H!#6+%ri2s1R!s1$s!#t0B!}A&!#:?512L!#9k'i2t2Hb!sR$t!s+$!t7%9Q3@e!'@GC1!'7211NQ27Q28!#5N$9O3fI!'5W$!xp$1Bg03KeS:K!#9r$1bf2O!'_:&!#E&$4!vz,3!#=V&!sE$4!}['Q1Ng03MCS:Lg03NiS:Mg03POS:N!#k6$f!}~%R6S:Of1O1O!'dX$3S\S:P!#jF'1bf6O1f3!#SM$1=Q43!t[$2dQ1=O1S:QO3S:R!#gs%gQ1a!'/V$!xC$dQ1eO1S:!$}T$:T!#LP0i2u1v!xN$ui2v1o!s1$v!#EU%!uq$a!'b,'t!uh8r!u_&Q:LQ:MQ:N!#lB$!tP$!uK-Q!uF%!#ns$bf7!uF&!u+$!tc3!t^%!tY%g03U=fcfaf5f4O4f0!te&c!'d@'r!wO=8!wO-!tn,hf:!tn<!#mq$bf:!tnKQ3<!t`&d!uN&!tJ&7!#6J$U!tl=9!tl'S:V!to0if;!to2S:W!tr5;!tr%S:X!veHVl!wG$!tv,:Uf1fLO!#Q[$PQ:VQ:W!'=I$!{j+!t@&iQ!t2/!s>,j!tX&<O1f4!z\/3O1Q:Q!#td&!#T1&:!&Jr'!se1=O1f5!se/4!se0!{8%4O2S:YQ1`f4!so&O2f0!sp&l!sp&>O1f6!sp/5!sp66!|&%6!t^'3<!sl&m!sl&@O1f8O2S:Z!so,7!so&S:[!sr/7!sr%7!sr&f1!sq&nQ:ZQ!sQ0!t&&AO1f9O2S:\!v$%!#P#$:!%6t,!tA+8!u2'!&h^+Q3bg03XVS:]f0!sV39!tq+^!{Z'1>g03XnS:_Q1Kfqg03ZJS:`!tZ$!t]$CO1f;O2S:a!%7X+!#BH$[eS:b!t-0:!t-&f1O3O3!yz-KO2!um&o!s}&BO1f:O2Q:^!#FM$!uw$:a!ui/!sO%DO1f<O2!ut6;!ut8Q!uo7<!sQ+S:c!uo'Q!uj%tQ!ue/FO1f>O2S:d!ue0Q!u`2=!vh+e!uc8!u;2EO1f=!u;%:c!t|;:e!w[,!tj&u!tj0GO1f?O2S:f!tj@>!tj+g!tj5!wM&sQ:dQ:e!wB+iQ!s{$!tX'g!vrF@!t5+hO2S:i!u12x!u10JO1fBO2S:j!u1@A!sz+k!u15g03\Cfwfv!sz&IO1fAO2S:lQ:hf:!%@>,u!sL%MfxO1Q:l!w=$iO1f_f!#D}$!wc$:jf0O2S:m!#H2':jQ8KO!#Ga&^Efzf1fLfKfBfJfI!#nL0bfKO1fCO2S:n!#ZI$o!#F}':n!sn$S:pO2S:qO2S:rQ1BQ!sI1!$Sl+:sO2S:tO2S:uQ4UQ:oQ:q!s+$tQ4ZQ:oO1S:v!#G\HpQ:!${dc:nQ:n!#Fw&nO2S:wQ8K!$XE'!$X3/:u!v6$!{R-LO1fDO2S:x!u|&y!%6T$:z!z$'x!ur/{!sD&|!%/e@:yQ:{!uOdxQ:x!uO'xO2S:}!uO3!%/u,f4O4Q:|!$|w-f1Q2bO1!$|{%!s%+7!#ny1!#p$%Q9n!#nS/!sM3!#o='r!#nzJ!'H+,4O2f2Q!'G|'f1Q9sO4!#^d~!'G`&4O2S:~O3S;0!#^gY;0Q!$\H/!#nk|:~!tkH:~Q5:!#o@+!#~as9v!ud-!#oE&!'QJ&}Q2~!%#-%!#Nc;!s+$ki2w4__x!$B~$wQ!{k0!#aj'f3O2S;!$D50;1!$^{0Q1BQ!#Aa%!#|6$Q1BQ!#oS-f!$2S%!#D\3!#oR/!s+$wf0fI!#F/%QO1O1f7Q1bfQO1f5fGO!&fL$@i2x!&f\$!%%=$x!s+$A!s2-W!s+$UQ4JQ:rQ!#5_1!#6X-PO2S;2O2Q!#5iL;2!#5ih!#5^$8P!#5Y6:zQ!#4rE!#5U$8PO2!#4zh!#4o$!t`&!%Co,!#4j5!%2c+!s%%!#W_2!#{K~9vQ2uO3S;3!#38Z3!#38:!~b@ug03`Fg03`m!sx&!}@/!#XmG!}0%!wh-!|w'2f0O2S;4!|w14!|w3NQ1Pf1g03aPS;5!#yN$!#@f/!#y41!|J'7fI!'U$1!|B=!t3%CQ;5f1!#@%%O2O3Q5GQ1Pf!#[$$!#PL,|fNO!u4$Q:OfDO1O3i2y1z!u`$yfAQ;5f2!#=`%!sN$!}y%GO9!sH$!$PN%!v&&!#Au0!#Dp+k!#Dp$!uz%Mfzf!'g}1ef5f1O<O6i2z2_!'Vv$zi2{2B!#mu${!#mu>!#[V'V!#no>212Gf0O4i2|2Hv!sV$|i2}2B!#[`$}!#\`11!sb27i2~2Hc!sR$~i302HopB013!tN%u!s+$vO4i312HB!s@$1i323HWr!s3$2!ti=i332!&ta$3!#q:$li342H!s^%!#8'$!t3%1Q3Ae!$TW,352TC!s^$5i362W!u{$36i372WA!s2$7!vUCi382DJ!sR$8!sRE92WR!sR$9!sRE:4Hres!sT$:!w]Ci3;2HW!sR$;i3<2WM!s2$<i3=2MU!s2$=i3>2S!y/$3>i3?2G!tX%?!#a_Bi3@2A!sR%@!sREA2GL!sR$A!sREB2CX!sR$B!sREC2WF!sR$C!sRED1!v%%Di3E2m'!s2$E!sC$Ni3F2s!zn$3Fi3G<CEIL_RANGE__!xw$Go").
Qed.

Lemma rmrep_put_meta_frame : forall st m m' g mr',
  rmrep st m -> meta_slot st g ->
  munch [(conc st g, conc st g + META_SIZE)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (conc st g) (meta_cells st mr') ->
  rmrep (put_meta g mr' st) m'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m m' g mr' MR (a & ar & k & Ha & Hk & Eg) MU WM CH.
  pose proof MR as (WF & CX & GL & AR & GR & SH).
  destruct (rarea_conc st a ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC). unfold OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  assert (HG : conc st g = conc st a + (AREA_HDR + META_SIZE * k)) by (rewrite Eg, conc_aadd by (rewrite Hra; eauto); reflexivity).
  unfold AREA_HDR, META_SIZE, NSLOTS in *.
  pose proof WF as (Hres & WR & DJ & WA & WG).
  destruct (WR (fst a) ra Hra) as (_ & _ & _ & _ & RFa). destruct (rreserved_disjoint _ _ RFa) as [_ DRa].
  pose proof (round_up_pg_ge (r_len ra)) as RU.
  (* [comment removed for export] *)
  assert (Hconc : forall q, conc (put_meta g mr' st) q = conc st q) by (intros; reflexivity).
  assert (Hpw : forall q, pw (put_meta g mr' st) q = pw st q) by (intros [q|]; reflexivity).
  assert (Hmc : forall mr, meta_cells (put_meta g mr' st) mr = meta_cells st mr) by (intros; unfold meta_cells; rewrite !Hpw; reflexivity).
  assert (TC : forall A cs, rw_cells psegs m A cs ->
            (A + Z.of_nat (cells_size cs) <= conc st g \/ conc st g + 40 <= A) -> rw_cells psegs m' A cs).
  { intros A cs H HD. eapply rw_cells_transport; eauto. cbn. split; [lia|exact I]. }
  split; [|split; [|split; [|split; [|split]]]].
  - exact WF.
  - eapply rmrep_ctx_ext; [reflexivity|exact Hconc|].
    destruct CX as (C1 & C2 & C3 & C4 & C5 & C6). unfold rmrep_ctx. unfold RCTX in *.
    assert (L1 : length (actives st) = 48%nat) by (unfold actives; rewrite map_length, seq_length; reflexivity).
    assert (L2 : length (usages st) = 48%nat) by (unfold usages; rewrite map_length, seq_length; reflexivity).
    assert (L3 : length (unmap_seqs st) = 32%nat) by (unfold unmap_seqs; rewrite map_length, seq_length; reflexivity).
    assert (L4 : length (bouncess st) = 32%nat) by (unfold bouncess; rewrite map_length, seq_length; reflexivity).
    split; [|split; [|split; [|split; [|split]]]].
    + apply TC; [exact C1 | cbn; lia].
    + eapply u64arr_transport; eauto. cbn [disjoint_from]. rewrite L1. split; [lia|exact I].
    + eapply u64arr_transport; eauto. cbn [disjoint_from]. rewrite L2. split; [lia|exact I].
    + eapply u8arr_transport; eauto. cbn [disjoint_from]. rewrite L3. split; [lia|exact I].
    + eapply u8arr_transport; eauto. cbn [disjoint_from]. rewrite L4. split; [lia|exact I].
    + apply TC; [exact C6 | cbn; lia].
  - destruct GL as (G1 & G2 & G3 & G4 & G5). unfold rmrep_globals, RMLOCK, RNEED_LOCKS, RPAGE_SIZE, RGOT_SSP, RSSP_GUARD in *.
    split; [|split; [|split; [|split]]]; (apply TC; [assumption | cbn; lia]).
  - intros a' ar' Ha'. cbn in Ha'.
    destruct (rarea_conc st a' ar' WF Ha') as (ra' & Hra' & Ca' & Sa0' & Sa1' & SaL' & NK' & _).
    destruct (decide (a' = a)) as [->|NEa].
    + rewrite Ha in Ha'. inversion Ha'; subst ar'.
      destruct (AR a ar Ha) as (HD & SL & PD). unfold rarea_rep. rewrite !Hconc, Hpw.
      split; [|split].
      * apply TC; [exact HD| cbn; lia].
      * intros k' Hk'. rewrite Hmc, get_meta_rec_put.
        destruct (Z.eq_dec k' k) as [->|NEk].
        -- rewrite <- Eg, aptr_eqb_refl.
           replace (conc st a + 24 + 40 * k) with (conc st g) by (rewrite HG; lia). exact CH.
        -- replace (aptr_eqb (aadd a (24 + 40 * k')) g) with false.
           2:{ symmetry. rewrite Eg. unfold aptr_eqb, aadd. cbn. rewrite N.eqb_refl. cbn. apply Z.eqb_neq. lia. }
           apply TC; [apply SL; lia|]. unfold meta_cells. cbn [cells_size csize Nat.add length]. unfold AREA_HDR, META_SIZE. nia.
      * apply TC; [exact PD| cbn; lia].
    + assert (PG : fst a' <> fst a \/ (fst a' = fst a /\ (snd a' + 4096 <= snd a \/ snd a + 4096 <= snd a'))).
      { destruct (N.eq_dec (fst a') (fst a)) as [E|NE]; [right|left; exact NE]. split; [exact E|].
        assert (snd a' <> snd a) by (intros E2; apply NEa; destruct a, a'; cbn in *; congruence).
        Z.div_mod_to_equations. nia. }
      assert (DD : conc st a' + 4096 <= conc st g \/ conc st g + 40 <= conc st a').
      { rewrite Ca', HG, Ca. destruct PG as [NE|[E PG]].
        - pose proof (rarea_lr_lo st a ar ra WF Ha Hra). pose proof (rarea_lr_lo st a' ar' ra' WF Ha' Hra').
          destruct (DJ (fst a') ra' (fst a) ra Hra' Hra NE); lia.
        - rewrite E, Hra in Hra'. inversion Hra'; subst ra'. lia. }
      eapply rarea_rep_ext; [exact Hconc| |].
      { intros k0 Hk0. rewrite get_meta_rec_put. unfold AREA_HDR, META_SIZE, NSLOTS in *.
        replace (aptr_eqb (aadd a' (24 + 40 * k0)) g) with false; [reflexivity|].
        symmetry. rewrite Eg. unfold aptr_eqb, aadd. cbn [fst snd].
        destruct PG as [NE|[E PG]].
        - rewrite (proj2 (N.eqb_neq _ _) NE). reflexivity.
        - rewrite E, N.eqb_refl. cbn [andb]. apply Z.eqb_neq. lia. }
      destruct (AR a' ar' Ha') as (HD & SL & PD). split; [|split].
      * apply TC; [exact HD| cbn; lia].
      * intros k0 Hk0. apply TC; [apply SL; exact Hk0|]. unfold meta_cells. cbn [cells_size csize Nat.add length]. unfold AREA_HDR, META_SIZE, NSLOTS in *. nia.
      * apply TC; [exact PD| cbn; lia].
  - intros b gh Hb. cbn in Hb. eapply rgroup_rep_ext; [exact Hconc|].
    destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Kb & Sb0 & Sb1 & _).
    destruct (GR b gh Hb) as (w8 & R & Hw8). exists w8. split; [|exact Hw8].
    apply TC; [exact R|]. cbn. rewrite Cb, HG, Ca.
    assert (NE : fst b <> fst a) by (intros E; rewrite E, Hra in Hrb; inversion Hrb; subst; congruence).
    pose proof (rarea_lr_lo st a ar ra WF Ha Hra). pose proof (lr_lo_group rb Kb).
    destruct (DJ (fst b) rb (fst a) ra Hrb Hra NE); lia.
  - intros rid r' Hr' Hk'. cbn in Hr'. eapply rshadow_rep_ext; [reflexivity|].
    destruct (SH rid r' Hr' Hk') as [HWr HB]. split; [eapply wr_at_transport; eauto|].
    intros o v Ho Hc. destruct (HB o v Ho Hc) as [Bt Hv]. split; [|exact Hv].
    eapply bytes_at_transport; eauto. cbn. split; [|exact I].
    assert (NE : rid <> fst a) by (intros E; subst; rewrite Hra in Hr'; inversion Hr'; subst; congruence).
    pose proof (rarea_lr_lo st a ar ra WF Ha Hra). pose proof (lr_lo_group r' Hk').
    rewrite HG, Ca. destruct (DJ rid r' (fst a) ra Hr' Hra NE); lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rmrep_ctx_frame' : forall st st' m m',
  rmrep st m -> munch [(RCTX, RCTX + 928)] m m' -> wmono psegs m m' ->
  s_regions st' = s_regions st -> s_metas st' = s_metas st -> s_areas st' = s_areas st ->
  s_groups st' = s_groups st -> s_shadow st' = s_shadow st -> s_reserved st' = s_reserved st ->
  rmrep_ctx st' m' -> rmrep st' m'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st st' m m' (WF & CX & GL & AR & GR & SH) MU WM ER EM EA EG ES ERs CX'.
  pose proof WF as (Hres & WR & DJ & WA & WG).
  assert (Hconc : forall q, conc st' q = conc st q) by (intros q; unfold conc, get_region; rewrite ER; reflexivity).
  assert (Hgm : forall q, get_meta_rec st' q = get_meta_rec st q) by (intros q; unfold get_meta_rec; rewrite EM; reflexivity).
  assert (Hsh : forall rid, get_shadow st' rid = get_shadow st rid) by (intros rid; unfold get_shadow; rewrite ES; reflexivity).
  assert (TC : forall A cs, rw_cells psegs m A cs -> (A + Z.of_nat (cells_size cs) <= RCTX \/ RCTX + 928 <= A) -> rw_cells psegs m' A cs).
  { intros A cs H HD. eapply rw_cells_transport; eauto. cbn. split; [lia|exact I]. }
  unfold RCTX in *.
  split; [|split; [exact CX'|split; [|split; [|split]]]].
  - unfold rregions_wf. rewrite ER, EA, EG, ERs. exact WF.
  - destruct GL as (G1 & G2 & G3 & G4 & G5). unfold rmrep_globals, RMLOCK, RNEED_LOCKS, RPAGE_SIZE, RGOT_SSP, RSSP_GUARD in *.
    split; [|split; [|split; [|split]]]; (apply TC; [assumption | cbn; lia]).
  - intros ak ar Ha. rewrite EA in Ha. eapply rarea_rep_ext; [exact Hconc| intros; apply Hgm |].
    destruct (rarea_conc st ak ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC).
    destruct (WR (fst ak) ra Hra) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [_ D].
    pose proof (round_up_pg_ge (r_len ra)).
    destruct (AR ak ar Ha) as (A1 & A2 & A3). split; [|split].
    + apply TC; [exact A1| cbn; lia].
    + intros k Hk. apply TC; [apply A2; exact Hk|]. unfold meta_cells, AREA_HDR, META_SIZE, NSLOTS in *. cbn [cells_size csize Nat.add length]. lia.
    + apply TC; [exact A3| cbn; lia].
  - intros b gh Hb. rewrite EG in Hb. eapply rgroup_rep_ext; [exact Hconc|].
    destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Kb & Sb0 & Sb1 & SbA & RB0 & RBC).
    destruct (WR (fst b) rb Hrb) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [_ D].
    pose proof (round_up_pg_ge (r_len rb)).
    destruct (GR b gh Hb) as (w8 & R & Hw8). exists w8. split; [|exact Hw8]. apply TC; [exact R| cbn; lia].
  - intros rid r Hr Hk. rewrite ER in Hr. eapply rshadow_rep_ext; [apply Hsh|].
    destruct (WR rid r Hr) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [_ D].
    destruct (SH rid r Hr Hk) as [HWr HB]. split; [eapply wr_at_transport; eauto|].
    intros o v Ho Hc. destruct (HB o v Ho Hc) as [Bt Hv]. split; [|exact Hv].
    eapply bytes_at_transport; eauto. cbn. split; [lia|exact I].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rmrep_del_group : forall st m p, rmrep st m -> rmrep (del_group p st) m.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m p (WF & CX & GL & AR & GR & SH). pose proof WF as (Hres & WR & DJ & WA & WG).
  assert (Hconc : forall q, conc (del_group p st) q = conc st q) by (intros; reflexivity).
  split; [|split; [|split; [exact GL|split; [|split]]]].
  - split; [exact Hres|]. split; [exact WR|]. split; [exact DJ|]. split; [exact WA|].
    intros b gh Hb. cbn in Hb. apply lookup_delete_Some in Hb. destruct Hb as [_ Hb]. exact (WG b gh Hb).
  - eapply rmrep_ctx_ext; [reflexivity|exact Hconc|exact CX].
  - intros a ar Ha. eapply rarea_rep_ext; [exact Hconc|intros; reflexivity|exact (AR a ar Ha)].
  - intros b gh Hb. cbn in Hb. apply lookup_delete_Some in Hb. destruct Hb as [_ Hb].
    eapply rgroup_rep_ext; [exact Hconc|exact (GR b gh Hb)].
  - intros rid r Hr Hk. eapply rshadow_rep_ext; [reflexivity|exact (SH rid r Hr Hk)].
Qed.

Lemma rmrep_set_slots : forall st m v, rmrep st m -> rmrep (set_slots v st) m.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m v (WF & CX & GL & AR & GR & SH).
  assert (Hconc : forall q, conc (set_slots v st) q = conc st q) by (intros; reflexivity).
  split; [exact WF|]. split; [|split; [exact GL|split; [|split]]].
  - eapply rmrep_ctx_ext; [reflexivity|exact Hconc|exact CX].
  - intros a ar Ha. eapply rarea_rep_ext; [exact Hconc|intros; reflexivity|exact (AR a ar Ha)].
  - intros b gh Hb. eapply rgroup_rep_ext; [exact Hconc|exact (GR b gh Hb)].
  - intros rid r Hr Hk. eapply rshadow_rep_ext; [reflexivity|exact (SH rid r Hr Hk)].
Qed.

Lemma rmrep_del_slots : forall st m p s c, rmrep st m -> rmrep (del_slots p s c st) m.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. rewrite del_slots_eq. apply rmrep_set_slots. assumption. Qed.

Lemma rmrep_active_read : forall st m sc a, rmrep st m -> 0 <= sc < 48 -> a = wa (RCTX + 80 + 8 * sc) ->
  ov_read_bytes psegs m a 8 = Some (le8 (pw st (active st sc))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m sc a (_ & (_ & C2 & _) & _) Hsc ->.
  eapply u64arr_read; [exact C2 | apply actives_nth; exact Hsc | lia | reflexivity].
Qed.

Lemma rmrep_usage_read : forall st m sc a, rmrep st m -> 0 <= sc < 48 -> a = wa (RCTX + 464 + 8 * sc) ->
  ov_read_bytes psegs m a 8 = Some (le8 (wz (usage st sc))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m sc a (_ & (_ & _ & C3 & _) & _) Hsc ->.
  eapply u64arr_read; [exact C3 | apply usages_nth; exact Hsc | lia | reflexivity].
Qed.

Lemma rmrep_bounces_read : forall st m i a, rmrep st m -> 0 <= i < 32 -> a = wa (RCTX + 880 + i) ->
  ov_read_bytes psegs m a 1 = Some [b8 (bounces st i)].
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m i a (_ & (_ & _ & _ & _ & C5 & _) & _) Hi ->.
  eapply u8arr_read; [exact C5 | apply bouncess_nth; exact Hi | lia | reflexivity].
Qed.

Lemma rmrep_seq_read : forall st m a, rmrep st m -> a = wa (RCTX + 912) ->
  ov_read_bytes psegs m a 1 = Some [b8 (c_seq (ctx st))].
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m a (_ & (_ & _ & _ & _ & _ & C6) & _) ->.
  apply (rw_cells_read_at psegs m _ _ 0 (C1 (b8 (c_seq (ctx st)))) 1 _ C6); reflexivity.
Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma rmeta_slot_bounds : forall st m g, rmrep st m -> meta_slot st g ->
  0 < conc st g /\ conc st g + 40 <= alloc_ceiling /\ (conc st g + 40 <= 0x10000 \/ 0x5c000 <= conc st g) /\ conc st g mod 4 = 0
  /\ conc st g mod 4096 >= 24.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m g MR (a & ar & k & Ha & Hk & Eg). pose proof MR as (WF & _). pose proof WF as (_ & WR & _).
  destruct (rarea_conc st a ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC).
  destruct (WR (fst a) ra Hra) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [D1 D2].
  assert (HG : conc st g = conc st a + (AREA_HDR + META_SIZE * k)) by (rewrite Eg, conc_aadd by (rewrite Hra; eauto); reflexivity).
  unfold AREA_HDR, META_SIZE, NSLOTS, OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. pose proof (round_up_pg_ge (r_len ra)).
  rewrite HG, Ca. repeat split; first [lia | Z.div_mod_to_equations; nia].
Qed.

Lemma rgroup_bounds : forall st m b gh, rmrep st m -> (s_groups st) !! b = Some gh ->
  0 <= conc st b /\ conc st b + 16 <= alloc_ceiling /\ (conc st b + 16 <= 0x10000 \/ 0x5c000 <= conc st b) /\ conc st b mod 16 = 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m b gh MR Hb. pose proof MR as (WF & _). pose proof WF as (_ & WR & _).
  destruct (rgroup_conc st b gh WF Hb) as (r & Hr & Cb & Kr & Sb0 & Sb1 & SbA & RB0 & RBC).
  destruct (WR (fst b) r Hr) as (_ & RAL & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [D1 D2].
  unfold OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. pose proof (round_up_pg_ge (r_len r)).
  rewrite Cb. repeat split; try lia. all: apply base16_mod; assumption.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition rfree_fp (st : mstate) (lo sp : Z) (a : Z) : Prop :=
  (lo <= a < sp
   \/ RCTX <= a < RCTX + 928
   \/ exists rid r, (s_regions st) !! rid = Some r /\ r_kind r <> RKGroup /\ lr_lo r <= a < r_base r + round_up_pg (r_len r))
  \/ (exists b gh, (s_groups st) !! b = Some gh /\ conc st b <= a < conc st b + 8)
  \/ (exists rid r v, (s_regions st) !! rid = Some r /\ r_kind r = RKGroup
        /\ r_base r <= a < r_base r + round_up_pg (r_len r) /\ cell_read (get_shadow st rid) (a - r_base r) = Known v).

Lemma rfree_fp_stack st lo sp a : lo <= a < sp -> rfree_fp st lo sp a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros; left; left; assumption. Qed.
Lemma rfree_fp_ctx st lo sp a : RCTX <= a < RCTX + 928 -> rfree_fp st lo sp a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros; left; right; left; assumption. Qed.
Lemma rfree_fp_region st lo sp a rid r : (s_regions st) !! rid = Some r -> r_kind r <> RKGroup ->
  lr_lo r <= a < r_base r + round_up_pg (r_len r) -> rfree_fp st lo sp a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros; left; right; right. exists rid, r. auto. Qed.
Lemma rfree_fp_group st lo sp a b gh : (s_groups st) !! b = Some gh -> conc st b <= a < conc st b + 8 -> rfree_fp st lo sp a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros; right; left. exists b, gh. auto. Qed.

Lemma rfree_fp_meta : forall st m lo sp q a, rmrep st m -> meta_slot st q ->
  conc st q <= a < conc st q + 40 -> rfree_fp st lo sp a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m lo sp q a MR (ar & arr & k & Har & Hk & Eq) Ha. pose proof MR as (WF & _).
  destruct (rarea_conc st ar arr WF Har) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC).
  assert (HG : conc st q = conc st ar + (AREA_HDR + META_SIZE * k)) by (rewrite Eq, conc_aadd by (rewrite Hra; eauto); reflexivity).
  pose proof (rarea_lr_lo st ar arr ra WF Har Hra).
  unfold AREA_HDR, META_SIZE, NSLOTS in *.
  eapply rfree_fp_region; [exact Hra | exact NK | lia].
Qed.

(* [comment removed for export] *)
Lemma rfree_fp_mono : forall st st' lo sp sp' a,
  s_regions st' = s_regions st -> s_shadow st' = s_shadow st ->
  (forall b gh, (s_groups st') !! b = Some gh -> (s_groups st) !! b = Some gh) ->
  sp' <= sp ->
  rfree_fp st' lo sp' a -> rfree_fp st lo sp a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st st' lo sp sp' a ER ES HG HS H.
  assert (Hconc : forall q, conc st' q = conc st q) by (intros q; unfold conc, get_region; rewrite ER; reflexivity).
  destruct H as [H|[H|H]].
  - left. destruct H as [H|[H|H]]; [left; lia| right; left; exact H |].
    right; right. destruct H as (rid & r & H1 & H2 & H3). exists rid, r. rewrite <- ER. auto.
  - right; left. destruct H as (b & gh & H1 & H2). exists b, gh. rewrite <- Hconc. auto.
  - right; right. destruct H as (rid & r & v & H1 & H2 & H3 & H4). exists rid, r, v.
    rewrite <- ER. unfold get_shadow. rewrite <- ES. auto.
Qed.

Lemma rpres_except_of_munch' : forall C W m m',
  munch W m m' -> wmono psegs m m' ->
  (forall lo hi, In (lo, hi) W -> forall x, lo <= x < hi -> C x) ->
  rpres_except C m m'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros C W m m' MU WM HW. eapply rpres_except_of_munch; [exact MU | exact WM |].
  intros a _ HC. eapply outside_of_cover; eauto.
Qed.

Lemma rpres_except_of_munch_cov : forall C W m m',
  munch W m m' -> wmono psegs m m' -> ivs_covered C W -> rpres_except C m m'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. eapply rpres_except_of_munch'; eauto. apply ivs_covered_In. assumption. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Section CTXFRAME.
Variables (st st' : mstate) (m m' : word -> option byte) (W : list (Z * Z)).
Hypothesis MR : rmrep st m.
Hypothesis MU : munch W m m'.
Hypothesis WM : wmono psegs m m'.
Hypothesis ER : s_regions st' = s_regions st.
Hypothesis EM : s_metas st' = s_metas st.
Hypothesis EA : s_areas st' = s_areas st.
Hypothesis EG : s_groups st' = s_groups st.
Hypothesis ES : s_shadow st' = s_shadow st.
Hypothesis ERs : s_reserved st' = s_reserved st.
(* [comment removed for export] *)
Hypothesis WIN : forall lo hi, In (lo, hi) W -> RCTX <= lo /\ hi <= RCTX + 928.

Lemma rctxW_avoid : forall A n, (A + n <= RCTX \/ RCTX + 928 <= A) \/ (forall lo hi, In (lo, hi) W -> A + n <= lo \/ hi <= A) ->
  0 <= A -> A + n <= 2^64 -> agree_on m m' A n.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros A n HD HA HB a Ha. apply MU. rewrite wa_unsigned by lia.
  clear -WIN HD Ha. induction W as [|[lo hi] W' IH]; cbn; [exact I|]. split.
  - destruct HD as [HD|HD].
    + pose proof (WIN lo hi ltac:(left; reflexivity)). lia.
    + pose proof (HD lo hi ltac:(left; reflexivity)). lia.
  - apply IH.
    + intros lo' hi' Hin. apply WIN. right; exact Hin.
    + destruct HD as [HD|HD]; [left; exact HD| right]. intros lo' hi' Hin. apply HD. right; exact Hin.
Qed.

Lemma rmrep_ctx_frameW :
  (rw_cells psegs m' RCTX (rctx_head_cells st') \/ (rctx_head_cells st' = rctx_head_cells st /\ forall lo hi, In (lo, hi) W -> RCTX + 80 <= lo \/ hi <= RCTX)) ->
  (u64arr psegs m' (RCTX + 80) (actives st') \/ (actives st' = actives st /\ forall lo hi, In (lo, hi) W -> RCTX + 464 <= lo \/ hi <= RCTX + 80)) ->
  (u64arr psegs m' (RCTX + 464) (usages st') \/ (usages st' = usages st /\ forall lo hi, In (lo, hi) W -> RCTX + 848 <= lo \/ hi <= RCTX + 464)) ->
  (u8arr psegs m' (RCTX + 848) (unmap_seqs st') \/ (unmap_seqs st' = unmap_seqs st /\ forall lo hi, In (lo, hi) W -> RCTX + 880 <= lo \/ hi <= RCTX + 848)) ->
  (u8arr psegs m' (RCTX + 880) (bouncess st') \/ (bouncess st' = bouncess st /\ forall lo hi, In (lo, hi) W -> RCTX + 912 <= lo \/ hi <= RCTX + 880)) ->
  (rw_cells psegs m' (RCTX + 912) (ctx_tail_cells st') \/ (ctx_tail_cells st' = ctx_tail_cells st /\ forall lo hi, In (lo, hi) W -> RCTX + 928 <= lo \/ hi <= RCTX + 912)) ->
  rmrep st' m'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros H1 H2 H3 H4 H5 H6.
  pose proof MR as (WF & (C1 & C2 & C3 & C4 & C5 & C6) & GL & AR & GR & SH).
  assert (CX' : rmrep_ctx st' m').
  { unfold rmrep_ctx. split; [|split; [|split; [|split; [|split]]]].
    - destruct H1 as [H|[-> HD]]; [exact H|]. eapply rrw_cells_agree; eauto. apply rctxW_avoid; [right| unfold RCTX; lia| unfold RCTX; cbn; lia]. cbn. intros lo hi Hin. destruct (HD lo hi Hin); lia.
    - destruct H2 as [H|[-> HD]]; [exact H|]. eapply ru64arr_agree; eauto. rewrite actives_length. apply rctxW_avoid; [right| unfold RCTX; lia| unfold RCTX; cbn; lia]. cbn. intros lo hi Hin. destruct (HD lo hi Hin); lia.
    - destruct H3 as [H|[-> HD]]; [exact H|]. eapply ru64arr_agree; eauto. rewrite usages_length. apply rctxW_avoid; [right| unfold RCTX; lia| unfold RCTX; cbn; lia]. cbn. intros lo hi Hin. destruct (HD lo hi Hin); lia.
    - destruct H4 as [H|[-> HD]]; [exact H|]. eapply ru8arr_agree; eauto. rewrite unmap_seqs_length. apply rctxW_avoid; [right| unfold RCTX; lia| unfold RCTX; cbn; lia]. cbn. intros lo hi Hin. destruct (HD lo hi Hin); lia.
    - destruct H5 as [H|[-> HD]]; [exact H|]. eapply ru8arr_agree; eauto. rewrite bouncess_length. apply rctxW_avoid; [right| unfold RCTX; lia| unfold RCTX; cbn; lia]. cbn. intros lo hi Hin. destruct (HD lo hi Hin); lia.
    - destruct H6 as [H|[-> HD]]; [exact H|]. eapply rrw_cells_agree; eauto. apply rctxW_avoid; [right| unfold RCTX; lia| unfold RCTX; cbn; lia]. cbn. intros lo hi Hin. destruct (HD lo hi Hin); lia. }
  eapply rmrep_ctx_frame'; [exact MR | | exact WM | exact ER | exact EM | exact EA | exact EG | exact ES | exact ERs | exact CX'].
  eapply munch_weaken; [|exact MU]. intros x Hx. cbn in Hx. destruct Hx as [Hx _].
  clear -WIN Hx. induction W as [|[lo hi] W' IH]; cbn; [exact I|]. split.
  - pose proof (WIN lo hi ltac:(left; reflexivity)). lia.
  - apply IH. intros lo' hi' Hin. apply WIN. right; exact Hin.
Qed.
End CTXFRAME.

(* [comment removed for export] *)
Definition rntf_ret_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (st : mstate) (m : word -> option byte) (st' : mstate) (a0v a1v : word) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0v a1v a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ rpres_except (rfree_fp st lo (bv_unsigned sp)) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ rmrep st' m'.
End WithCeiling0.
