(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Tac Image. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import SysStep SFModel. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import SrcO_zlib_example_large_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import F_malloc_free.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Export MallocKit_B.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MallocP Require Import RMallocRep RMallocTree.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl.
Import ListNotations.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMallocKit_B () := KReplay.lz_vm "#%:KC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t?~lWin;!t?-I!t9r4Spec!t>&6mstate00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00!wcs3Lib5Frame3ivlC:!wVrUnpW7!wV%P:R!s/%Rep5rmrep!ub25Logic3and00!tW~!tW0;rregions_wf!tB~!tB09!us$_ctx!t@~!t@0=!t@%globals!vz~!vz2!tD$area!tB~!tB1<!u`&roup!tC~!tC8shadow!}W}5munch!t-~wmono!vSx!t3$Image5pseg!w`y!#8F%;!s,%Kit_B9ivs_avoidC;!xz~<R!tB-<WithCeiling08rrepfoot!#5B72eq!#8@>prod!sF/!#::3Z!#8^t!#<0-:s_reserved!|Y~!|Y2ef!tC+!up>N00!#>z~6!#8d$00C3!#>z$4base6lookupI!s:'gma!s'%00C!#?J%7n!tw%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%!xE~c9s_!#;;%K!#?uB1C56Stdlib6ZArith6BinInt1Z2lt!#Ak=Z01!u8~c6r_base!tk<6modulo!to@2!uQ>e!u3~c5r_len!tL<3add!tM~c;round_up_pg!#9Bv7!#5Q%=!sD%c!s4%!#5;<bool!#4u~oc;ranges_freeK!tVA1C!#Ei7n!#7f:or!#F%y!}a'!#5o'5lr_lo!#5J~4area!wP~!t1$ptr!#5h'decidable;prod_!#6-%!#6G2Z!#6G;>!s]$!#6J3!#6h,Z!sD-!uM~7s!#Fc$!#=z9x00C!z5;3fst!sC=snd!x`~c5rkind!xa~!#7Q$kindK!u=~!u=&3!|'~c4ghdr!vH~loc8s!#K}%I!#7<u5Cells4cell!#VBx4Step8rw_cells!#=0<of_natC!uY|:!tN$_size!u]|>!u]'_bound!#=a<pow!#K>~!#K>=?r!tr+!sp$!#N/~!#N/-;munch!tB&!v624Znat5Nat2Z9is_nonneg!v[<>pow_po!sN'!#6Z74True00!sj<:pow!sf&K!#N>:1!#@%;:comparison!t2>7!sL%!#?@=list01I4!sg&9micromega:ZM!s1';!s|%!w`$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#C^<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!uvG3!#NdC2!wk<8B!sl&C!z<@CZ!sT$Checker_sound!sXA=!sX0C!zP<4find!{5@3!sD@!wtF!wMF7!~\83and01!#X$~!#X$-4RCTX!t;~!t;0?rctx_head!#<~%!#;Qu3Arr6u64arr!#obF1!#M>~!#M>+7actives!t<~!t<-6usage!v}|5u8arr!uA~!uA-:unmap_seq!vZ~!vZ/8bounces!t=~!t=/>ctx_tail!{x&!~p78eq_ind_r!#:u;3nat!#O5=6length!sF,5Lists7ListDef3seqK!t%@1!sEA!#88+!t#%4List:!tC%_seq!tG<map!w,~!w,-2pw!#P]~6!~=%!u}?!ua~!ua2wz!#a^~5usage!uA~!uA/b8!uA~c9!#3b'!#Y}~7!#3W%!#74z<!#;3$!#O[Bmul!tP{;u8!tO,!#Pg~!#Pg<<!#u#&_ctx!#C~5;ZifyClasses7rew_iff!sMB9and_morph!sOB6eq!suF5mkrel!#8-8iff_refl!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!t~87iff_sym!#SP=7inj_iff!#KyH5!yL~!yL?=r!|J&!sn$!ub8!xK$!#JJ7!#IC15!vnB;!z4&_rev!|3~!|3A!}_%!ud%!#Ij~!#Ij,6RMLOCK!#W-A2K!#b<~ll02!uf~!uf0;RNEED_LOCKS!uK~!uK$4!uK~!uK0:RPAGE_SIZE!uJ~!uJ$!#RX~!#RX/8RGOT_SSP!vc~!vc2SSP_GUARD!#<xr1P3Rnd8rr_guar!#<s~!#<s>>!#<s'mlock!tT~!tT?;!tT+nl!#9N~!#9N?!tQ'pgsz!#AI~!#AIGgot!y$~!y$I!zV%!#H5}4conc!#I>~7a_checkC!$N6?;bv_unsigned!~Dy9rr_secret!#R0~6a_nex!t1~oc8a_nslots!u>~c6NSLOTS!u>~c8AREA_HDR!#Qb~9META_SIZE!#_^~!#_^,meta!#e|x!uM/<get_!t9$re!}t~oc4aadd!#@J~ell05!wb~!wb-5zero!$Om~!$Om/9rarea_rep!#<<~!#<<Garea!#NH5!#zO:2!#Q4C5Psatz06!sOK!sxL5!sOK7!uFN!$ES~c6m_prev!t1~c6m!#9J~!s>$5m_mem!#>E~7m_avail!t2~c7m_fre!$QUy!#3U39meta_wo!#B~~oc6g_meta!#c#;4lan!tO~oc<g_!#kl$_id!$c%~!$c%/:rgroup_rep!$1a9x01!#Hk~!#HkHro!$TJt3Lib3Mem5wr_at!$@T~7cellva!$N-~loc9cell_rea!zd~oc:get!$eI%K!vQ~!vQ+1!xe{8bytes_at!#__~!#__/r!vU%_re!{2x!$gt$?!{4$_transpor!$LT25Peano2lt!vu{3m!#7Mt!t&'2wa!#z`69nth_error!$C|~!$C|?!yb'!sp%!#6-~!#6-Gknown!#oAH!$88E4!#w[<sub!wX72In!#jn<prod01C<!vB~!vB=8CTXFRAME;rctxW!$nc$!#;@8or0!#tyB8or!#w$$!$?6E6!#Ac~!$J&-8!sW$_on!t?~!t?0>!$8J%_!$1<%!tE~!tE/=!$8S$!tD~!tD7A!$7V+!tH~!tH7?!$7_&!tF'!#3l~!#3l<@!%%}'_frame'!#:j|<!$R4$weaken!t5}7outside!$9U;8list!#|T$!#3/5!$Rl$1!#3K;!$K3F7!$Sn75False!%3C~6sub_fp".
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
Proof. ltac2:(KReplay.run1z (kr_t_RMallocKit_B ()) [] "#+Ywp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000p,4CE__O1g001a!s4/3Lg0051S10g005TS11g0062S12Q!s%1g006WS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g007<S1;Q10Q11Q!sP%<O1S1=O1S1>pB1000S1?Q1?g007^S1@g008>!tb$9\S1A!ts&p,4RN__f3f2O4g00;JS1Bg00;eS1C!sJ&f4O2Q!s<$=YS1D!sY'4f3O3!s>%?KS1E!sq+!sT'AAS1F!sT6C5S1G!s7$2g00DjS1H!s4%!s$'g00F_S1If2!s]%g00H?S1Jg00I_S1Kf5f4!s<$KDS1Lf4g00M6S1Mf7O1O2Q!uS48f6O4!v2%!s+/f0Q!uZ,6!u+$Q!uU,7f6!u#$Q!uP,!sJ'F!sJ5G!s2$2Q1H!s/%!s$'!sz18f7!sz37!sz3!sJ,G!s2$!sz$!s/$!sx'If6!sL'JQ1Kf9f8O3Q1Lf8Q1Mf;!uz9<f:!uz;!tm+:f9!tm3:!tm3;f:!tm+;!sE%H!s/%!ug-!se+;!se3<f;!se+<!sE%H!s/%!uR':!sJ'!uR$=f<!uR%<Q1Mf?!uR9@f>!uR;!tX+=!tX3?f>!tX+?f>!tX%!s/$!u=+!sR+@f?!sR+@f?!sR%!s/$!u&%>!sH'!u&$Af@!u&%@Q1MfC!u&9DfB!u&;!tE+BfA!tE+CfB!tE%!s/$!to&GfDfC!s=%!s/&IfB!s1$!tZ'EfD!tZ%DQ1MfG!tZ9HfF!tZ;GfFfE!t0%GfF!t0%E!s1$!t0'HfG!t0%GQ1MfJO1O2fD!|g-KO!~m&O6S1NQ1@g00OPS1Og00P0S1PQ1PO2O1S1Qg00PNS1RfLO1g00R5S1SO!#3;%SjS1Tg00THS1UQ1NQ1;Q1U!sN$UmS1VQ1TQ1Ug00VAS1WQ!sR$VUS1Xg00VnS1YQ1UO4S1Zg00WLS1[!sW$XQ!s?+\f1g00WeS1]fNO1O6g00YKS1^Q1Uf0O2S1_!tZ'YmS1`g00ZIS1ag00ZgS1bf1!v{%B!tk$Pg00\JS1cQ!s@%g00\jS1dQ!#8G3Q18!#8B$eO1!s$'S1fO2Q1a!t?']HS1gQ!t:$]dS1h!t:-gg00_FS1i!t7,_cS1jQ!sL&1S1kO2g00aK!#:6'O2Q1Ng00c5S1lg00cUQ1S!sf&Q1kO3g00e=S1mO!#7;'S1n!y'%i201rpB1120i213rid!s3$1!t[$TQ1U!s+'!wh+Q!wc'Q1ZQ1\f3Q1]fPO1O6Q!v{%!t,$oO3!sZ>2Q1]fQ!sZ-1O2S1p!tx%]S1q!sb$Tf5f3O3!u{$f6Q1gQ!v5%5O1Q!v0%5!v0%r!v0$fPS1sf3!v-%!sR'3!sR+!#<y%tO2Q1s!s`$2O2!u{%S1u!|7/i222r2!u~$2i234rid!s4%3i242r1!s2$4i254rid!s4%5!vN$O!u[$PO2S1vg00h<S1w!u|'w!u|&vQ1wQ1Wg00i_S1xg00k@!zz'Pg00k^S1yO4S1zg00l7!{=-PQ1yg00lXO6S1{Q1wO4S1|Q1[Q1xQ1zQ!s:+}!{a$m6S1~!{a%!w'$w!{\$20!w'$nZS21!wV$U!{I'!wp8g00o4!uL%f3O3S22!x\-_O3S2!#5#$!{4&oQ!sR/4O2S!v8&!wU$24Q!{o%!wV$0!wV$26!|s-Q1c!sK,!|<%Q!xz$g00onS27g011RS28f0O1g0135S29O3S2:O1!t2$sf0O1!xh&0O1Q24!{W'!{[$2;O2pB0120!xh'i262a!{f%6i271a!s1$7Q1vg014YS2<!v:&2<!x-+2<Q1W!w:,2<O4S2=!wN0!s:%>f1g016<S2?!wN,2<!wN%@O3Q!wI/!vg%2:!s+$!vS2dQ16O1S2AO2Q!vO%!vL-!s<$1a!~:'S2B!u[582gh!uP$8i291b!s1$9!#;`&!#952MfKO4f0!t3$QQ1RfNO1Q!#7`%!~lD1!~8-_O3Q!#3n&!#3i$!#3bWS!st%!#3XET!sP%pO3Q!~01!~&%!}z%!}t%!}l-!}H%!}\7|Q1}f1Q1~!uH&20!w{2!t^<Q!|7%S!|7-CQ!z=5!z7%!z2+Q!z,:2=Q2>f1Q2?!tW'!yT4CQ!xf5!x`%!x[1!x0JR!x0pT!x0LU!x0|R!x0YT!x0-D!x0hR!x0:D!x0F!}c5QfO!}c%!xDGT!xDpW!xDLX!xD|U!xDYW!xD-E!xDhU!xD:E!xDH!w>PX!w>LY!w>|V!w>YX!w>-F!w>hV!w>:F!w>D!|Z5UfS!|Z/!wRGZ!wRL[!wR|Y!wRY[!wR-G!wRhY!wR:G!wRF!ubJZ!ubY\!ub-H!ubhZ!ub:H!ubB!z45YfW!z4%!uvG\!uvY^!uv+!ush]!us9!tTC_!tT-!vCBPQ1@g017aS2IO1g019BS2JQ1Kf]f1f0O4S2K!sL$BQ1gf3f0O2Q1`f0Q1if3g01:dS2Lg01;DS2Mf2O1O1O2S2N!#6m$Mfaf1!tG07S2Og01<iQ1Kf_f3f2f1O!#HT'af3O2S2PQ1gQ2Ng01>QQ!#UR%!#Pd$2!s6%8O1S2RO2S2SO2O2g01>nf`f_f4f3f2g01A5S2T!#Y@&^f`f_!t[$O1f4Q2LQ2M!#Q\%2UfHfFf1g01BiS2V!s@-W!t`%Q2UO2S2Xg01CNQ2QQ!tF%YQ1`!sD$QO2S2Z!sR'R!v=$!s1$S!un'S2[!s/'\!sN'!s\$]g01D6S2^g01DR!t&%f1O3pB0000i2:2Ha!x&$:S2_Q2]Q2^!sf'S!vs0:S2`!u:$E6S2ag01EPg01F6!t9'O2S2bQ2ZeO1S2cQ2[p-0Q1!sJ$WS2dg01G7S2eO1Q1@Q2e!xv$GcS2fQ1Pf!x>$gg01HAS2hQ1P!sE$H_S2ig01ICS2j!s;'InS2kg01JMS2lQ2lg01JmS2mg01KMS2nQ!sQ&Q2kQ!sG$Q!sB$L1S2o!sB;US2p!tz%M@S2q!zJ$aO2S2rg01McS2sg01NJS2t!sA$!yV$uO4g01NmS2vO7S2wg01OMS2x!t27f3O6S2yO7g01P1S2zQ2lO1Q2wO8g01PS!sZ,mO2S2{g01Q5S2|f0f2Q2aQ1lQ1!s@$}!}M$lg01Qgf0f!{f$mO3dg01RS!u,%f1O3S2~O4S30i2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x1!x~$>i2?4__p!s4%?!x<%!|R,0O2S31f!#Z=&!}9$S3!yG/>!s+$?f0!#RZ$f9!{{&!#_8$33O2!yy$f9f5O3i2@7__arith!tZ$@i2A6__sat2!s6$Ai2B!s6%1!s6$B!s<'C4cstr!s4$CQ2WQ2XQ2YQ2\Q2_Q2`Q!zH-Q1PQ2dQ!zA2S2S34!sA$!zG$2O2S35!{N$SPS36!w]$O4S37Q!zV&Q2i!xQ7Q!z89Q!y#:4O6Q!zN9Q!zI'SnS38!th$uQ!z7&!#4Q%2S39O3Q!zT$TQ!sI$!zr$2QO2Q19O3S3:O4Q!zW$3;O7Q!z/'3;O8Q2{Q30!y$%!xt%!xk%!xc'D4__x!#7u$D!xi1PQ1Bf!#_t%f0!xi$!#5q$!s9&1!zN$!#3=1!xt%D!xz0af9O2Q33!xi$4!x^%!x>%!xJ/!xB%O<fGO7i2E2H!u'%Ei2F2HP!ti$Fi2G1H!s1$Gi2H2cs!s2$Hi2I1A!s1$I!#9t$Q2IO1Q2KQ2OQ!#9p$^!#vT$!#CB3H!s+$Ig01U4S3<!#jJ,]O!#s71]f[O3S3=!s<$!#o2'[O2S3>!s:$F!sP2?!s<$G!s5$2S3@Q1H!s2'AO2S3BO2S3CO2S3DO2fVQ3<Q3=Q3DQ1B!u+&\g01UOS3Eg01W<S3!t0,O2O4Q1Bg01Y4S3G!sS$Q1iQ3EQ!#iO0g01ZSS3H!#;7,3I!s,%JO1S3K!s2%LO2S3Mg01[8S3Nf]O1!t-$Q!t%?Q!s|%3H!s/$!t&&OO1S3PO!#j]+3QO1S3RO2S3Sg01\fS3T!t-+g01^SS3U!t3G!s+&!t6&VO1S3W!t6,!s<%XO2S3Yg01`1S3Z!u=-!t0B3HQ!ss5!wp$\g01abS3]!ss&!w_&!tz@P!sp3^O2S3_g01cQS3`!sp%!#c_&!yx-^f\O3fR!zq'Q3EQ!xa,_!xa&!wY&_Q3MQ3Nf`!wp1_Q3SQ3T!s=-U!s=&YQ3Z!s=6\Q3]!s=&!tE%_Q3_Q3`!s:%!ts,!t/'`!tF&a!tF1`!tF&a!t/1`!tF&!s=5!tF$a!tF-`!tF&a!tF,!v9-bf`O3f0!t<&b!tS&c!tS1c!tS&d!t<1c!tS&!s=5!tS$d!tS-c!tS&d!tS/!t,'d!t,&e!sn1d!t,&!s=5!t,$e!t,-d!t,&e!t,'!uX-ffd!uX-f!t:&g!s{1g!t:&h!s=4!t:$h!t:-g!t:&h!t:,!sU'h!sl&i!sl1h!sl&i!sl-h!sl&!s:$!t~0jfh!t~%!sb$j!sy&k!sy1k!sy&l!sy-k!sy&l!sy'!sS'l!sS&m!sS-l!sS&!s:%!tL,nfl!tL-n!s`&o!s`-o!s`&pO1O4g01eFS3ag01edS3bg01fCS3cQ!s1%cS3dg01g?S3eg01g^S3fQ!s%~!s%Ve!#3P$gO1S3hO1S3i!#3e+jO1S3k!#3{2l!s71O1S3m!s95n!s95o!s95pO2S3qO2S3rQ3bQ1NQ3bf0Q3pO3i2J1npB012JS3sQ3aQ3bQ3pQ3sQ2!s2&O2Q3rg01h=S3t!sB$eO2O6S3uQ3cQ1:g01h\S3v!t%$:!wZ%i8S3wfrg01jafrQ2Lf0!#xD$i2K1i!t>$KS3xQ3qO4O2g01lDS3y!sh'!s>&6!tx%!t4%Q3NfqO1O2!u,$S3zeQ3z!t~'rQ3sQ!t^'Q!tY1lcS3{g01nLfs!tW,1!tR'|!tR&Q!tM,|!tM8Tfr!tM-}eQ3}!tM'c!s+$dQ3eQ3nO2S3~O2S40!w20nO3!w,&41!s^'nQ41!w,'nO2Q40Q3tQ3n!w$'42!tK$=!uH'=!uH%onS43g021Wft!uH544Q3~!uH/=Q!s9'!uH/=Q3Zfs!uH%nO3S45eQ45!th&40Q41Q!tM7Q!tH$3=fu!tH66!tH56!tH8]ft!tH-7eQ47g024aS48Q1Kft!#8o%uO1fA!#Ub,Q3MO2S49!#wF%3Mg026FS4:Q1d!$<i$4;Q2L!yG,u!tn%O2!#F|+!t0%u!#7G%vO1f>!t00SO2S4<!t0'SQ4:Q!s{0!sZ$!s{2g026cS4=Q1Kfv!#6I%wO1f;!t$0YO2S4>!t$'Y!sz'=!sT&!sz%!tu+!ss$w!#5p%xO1f8!ss0\O2S4?!ss'\!ss-!sT$!ss13<!#6T%w!#?{0yO2S4@!#<r-w!w@&yO1O4S4A!s@0!vP$!s@&B!#8G+w!uh&!s@&C!s@0!u5$!s@&D!tT,_Q3`!s='EO2S4FO2S4GO2S4HO2fLQ3EQ4@fI!#Q|+3E!#\X-Q3E!#QW$!uD-zO!#\[%!wY&8GS4If{f1g02:KS4J!v]'!#Dn7H!#F%3!#GH-I!#6S34KO1S4L!s2%M!sA1Nf1O2S4OQ1`f1Q1iQ4N!wg$f!s%~3fQ3p!tt3!s$SS4PO1S4QO2S4RO2S4S!#=x$!uA13LO2S4TO2O2S4Ug02;2S4VQ4OQ4S!sQ21Pf0i2L1xpB012LQ3LO1S4WO2S4X!wk$;[S4Y!sa$OQ2ap-0Q4OO2Q1N!s1%Q4OO3eO3g02<AS4Z!#R9&`!t$$!s{&!s4$Q1Pg02<fS4[!tO$f0O2O1i2M1y!sM$M!sS%S4\f1f1Q2a!#]`&4]Q4RQ4Xg02=DS4^!t1'!s%/i!t=0!s19i!sS&!t$$g02=jS4_!tg+>MS4`!#S~$0O2O4O2i2N1m!sc$N!#8g&aQ4N!yB$aQ1PQ4NO2Q4QQ4Wg02?1S4bQ3b!tc,2LQ!t[<3b!sj&!#7J&!us'cQ4PQ3L!sD&3LO2O<OBO<O6f0O4Q4UQ4J!#7Q2|O!vE$dQ3n!#pz%!tK$4dO1S4e!|]$7O1S4fO3S4gQ4Z!tu'NQ3bO1!tt$N!#Y0$3bQ3bg02?V!sn+f1!sI$!tu$3!#;u%1f0!xa$@3!vM&3!x11hQ4dQ4e!vF'eO2Q3nQ4f!s7'fO2S4iO<f7O4S4jQ4g!uM4Zf}!uM%k!uM3kO1S4lQ!uE%m!uE@4hQ4kQ4l!tF'l!tW+!tL$9O4S4nQ4m!tL1:Q3Tf~!tL%oQ3p!tL0oO1S4p!#4R/3VO1S4qO1S4r!}[%sO3S4t!tiDoQ4p!ti'pO2Q3pQ4s!s7'sO2S4uO<f;O4S4vQ4t!tt4Np+01@!tw%w!tw3wO1S4xQ!tZ%y!tZDwQ4x!tI'x!tZ+!tO$=O4S4zQ4yQ2V!v?+p+01A!tI%{O1S4|!#;?%2LQ!s7%}O2S4~!sY'=Q3]p+01B!sY$50O1S51!sY,5!{k$S52!t1-!uT$C!s>%3O1S54!sV-!#`G$55!t--Zp+01D!s>%6O1S57!sV-6!s>%8!#cU4Q!#cO4Q2g!#b~Z!#bc=!#b5%4NO2S59Q2sQ2u!#b6&5:!saBug02@VS5;Q!#cL$59!su&3LO2S5<O3S5=!st&!#c%,!tu:!t=EQ!t85!{Y%3Q!{I$5>O2O3!t?+S5?!#d:B!si$BQ1gQ4N!#>h+!#:D$!#:a45!$Pk%S5@!#d,-f0f>f<O2S5!#cW$@i2O!#i?$7!s6$Oi2P!s6%6!s6$P!s<'Q5cstr!#it$Qi2R!s5$!#is$Ri2S!s5$!u1%S!#dX$i2T2L!s8%T!s+5i2U3Ha!sE%U!#A7+1!uM%1!#A7%!u;,Be!#5y%:!s+$7O4Q3<Q4AQ4Hg02A=S5Cfx!#Cc-fEQ!#ud+v!sB$1MfyO1Q3M!#Fq3!#D=$2S5!{d$f`f^!#P6,b!w?,3Mf0O2S5E!#C++!ss,!$M?$S5F!u&%Q1Mf|f!s8$G!#x[-!#;Q$g02CBS5HQ3bQ5D!t3$BQ!#In,!s|,!~7&I!#Fk%S5J!#;3%Jf3Q3pf7O6S5K!se;Q3pO1S5!{J$MO2S5N!sl&OO2S5!#jd%Q!uG'5!#zb$4If|f1Q!#D~'4T!u>%Q!yw,TQ!su%RO2S5!#Az%!sF1!tP%4sO2S5TO2S5U!x8%VQ4VQ5QQ5S!sW8!#=z,4sO1S5WO2S5XO2S5YO2Q4Y!sb$Q!#B%%5Q!#B%'!s=$O3eO3Q!#A|<!#AR%4]Q5RQ5YQ!#AC^4a!u+$T!#8C&TO!$Fz&!s=$O3eQ5MQ5X!t394:!t3E!sJ$Q!#BP&Q!#BK&Q4`Q4:!#BF+!sT$!#BA&5Z!w=$;!sZ';O2S5[Q5LQ5WQ!#B?M4c!#:`,S5\OBS5]OBS5^!#B&'5V!y9,1a!uw$S5_Q1gQ5R!y|&`!y0&!s<%U!#Nm%S5a!xs$_Q5`!sB'Y!sB$!xN$_Q5_!xN'_!xN,_Q5_!xN3g!u40g!v>'[Q1g!#GG&!sC$!#B7&5b!xg&5^Q2S!s%$!#Dt$!t|$c!#><&SQ2SO3eS5d!uc$3O4Q5a!#Dg5!#@r$5e!#B@15eO1S5f!#B@$5g!#>yB5eQ5!#C`&5f!#B@45hQ5!#Cf5!#@J+5i!tO3iO1S5j!tO&k!tODiQ5j!tO'j!tO1;O4S5lQ5k!tO,4{!#Aa-4}!#AY$5!#DxD{Q4}!zV'}!#AY45nQ5m!#C&8!#A+%!#D{25oO1S5p!tO&q!u^DoQ5!#D^&5p!tO1?O4S5rQ5q!#C&2!#Aw%sO1S5t!#AG,s!s>%u!#C#2!#Aw%vO1S5w!sV-v!s>%x!#C#2E!s>%yO1S5z!sV-!#:0%{!#C#2F!s>%|O1S5}!sV-!#L3$5~!#C#~!#C#B5=!#Bt/!#AZM=g02C^S60Q!#Cn+;O2S61!s4'sO2O3S6!#Ak-!#C+'!#AsOT!#As+!#:2$Q!#AY3?f=O2S63!#AY$!#A9$!#AE-!#A<$!#A3$!#A&-!#@|<V2B!tj%V!s+$UQ!#@`3i2W2B!#B>$WQ5Df7O6Q5KQ5PQ4JQ5P!#=w25TO2S64!#4h$65O2S66Q4VQ49Q5O!sP1XO2S67!#6^'49Q49!#W1&9!#W1+9Q49!#6^B5bQ5NQ67!#<#b3MQ3M!#TR&MO2S68!#;s%5]OB!#7A%!#6|%0O4S69Q66!#7#5{!{[$6:!#5V16:O1S6;!#5V$6<!~vC6:Q6!#;w&6;!#5V06O4S6=Q6<!#Sg5!}%%6>!tL3>O1S6?!tL&@!tLD>Q6?!tL'?!tL18O4S6AQ6@!#Sg5!#U5$6B!#5j16BO1S6C!#5j$6D!tLDBQ6C!tL'C!#5j0:O4S6EQ6D!#7;4!#;A%6F!tL3FO1S6G!tL&H!tLDFQ6G!tL'G!tL1<O4S6IQ6H!#782!#;;$6JO1S6K!#5X+6J!s>%L!#782!#Sl$6MO1S6N!sV-M!s>%OQ2V!#9@$6!{X%aQ5pO2S6Q!#6y2!#8Y$6RO1S6S!so-R!s>%T!$7Q;!#R}~!#R},rQ2sQ!$6c'5<O3S6U!#S$&6VQ2yO7S6W!#65'6V!#65B!s+$!$;s2Q1if0!#S>$6XO2f!us$Y!sB,1!sB&ZO!$<-865Q3Ef<O!#6]k!s+$!#6W$W!#Nw/5J!#G<$!#6G$g02DAS6[Q5OQ65!#5<D4!#5<h!#51%T!#I~_!#IM'!#IB$4sQ5\OBS6\!#6++cO<Q!#5~$!#4^$!#3>$!}v%!|V%6KQ6LQ6NQ6OQ6PQ6QQ6SQ!zu~!zu,y!zxA!zr%6UQ62O3!{'$!$>/'6]!#=~,6]!zoRf!#^a$iQ6XQ5T!$=x1Q6Z!s;,!zh849!zhx!$>c%!#=}&O<f_O7Q3<Q4BQ4GQ!#Wq&!#t<&fA!#Wq;!#wd6!#Dg$6^O!#Wq@Sf0O2S6_!#Wq+SQ!#Wb'!#WY6Q!#WT$6^Q!#WT%!#y:,!#WE+6`!#WE'2Q3pf6O6S6a!sV4MO2S6b!sY&cO2S6d!tj&!t`'6b!#W27!#qW%RO2S6e!#4%$f!#VD'6e!t$&gO2S6h!#Q3$!sF2TO2S6iO2O2S6jQ4VQ6fQ6h!sL3XO2S6k!#Ag$6fQ6f!#Ag%6f!#Ag'!s=$!#VoL6gQ6k!#3Xb6eQ6!#m+&6e!#Vo'!s=$!#Vo+5]OBS6l!#TW'6j!#TW/6eO2S6mQ1gQ6g!wI&n!vJ&!s<%i!#TW&6o!v@$mQ6n!sB'k!#Dw'6mQ6m!v6'm!v6,mQ6m!#DwE!v/%6l!#Ct03O4Q6oQ!#RR$!#Q/$!#O~$!#N[$5tQ5uQ5wQ5xQ5zQ5{Q5}Q!#Lc~!#LcD!#gv2!zY$pO3S6q!#L|Y6qQ!#LVd6e!#LV+!{V%!#LV1Q6!#<ov!#LH7X2B!t:%XQ6^f6O6Q6aQ6dQ4JQ6d!~z4!}X$r!zW&sO2S6tQ4VQ4<Q6c!sP1!}\$u!#LH+<Q4<!#LH&<!#LH+<Q4<!zOGbQ6u!#>2cSQ3!#\D&3!u8$v!#LH@wQ6t!#=H~!#=HA!#D=,!#E3N!{G%x!za'!#=+N!#DY1!|=$yO!$Ya=!#kx7p+01HO!$3n0Q3EfAO3S6z!tK$!{?qX!#<6/6`!#;[%!{/%6[Q6cQ6s!ywEr!ywi!yl&TQ!#D03!yf~!yfG!#D0`x!#D06{!#D0-{!#D0Z!#K{$RO2!#D76y!#D7B<!#D7~!#5l&!#D7,CQ4Fg02DlS6|!#D<$!$98&f=!#D<;!$;x0!#D6%}O1!#D4-n!#D40Y!#D4$~!#D4+Y!#ty'!#D8C}!#D8&!$=J/!#t`$!#7e$70!#D<'1Q3nf5O6S71!sZ5Q3nO1S72O2S73!sa&4O2S75!tz&!tp'73!#DD>XO2S76f1O2S77!#CV'76Q!t$%8O2S7!$wx%!sF14fO2S7:O!sM$;Q4VQ77Q79!sL2!#NQ-fO1S7<O2S7=!#9s$77Q77!#9s%77!#9s'!s=$!#DTL78Q7=!#3%b76Q76!#9z%7!%<A+!s=$O3eQ72Q7<!#rkR!#]''S7>OBS7?!#E5'7;!#E5/76O2S7@Q1gQ78!x:&A!w;&!s<%:!#E5&7B!w1$@Q7A!sB'=!#=d'7@Q7@!vo'@!vo,@Q7@!#=dE!vh%7?!#E547B!#E5~!#E5~1P!{J&CO3S7D!#E5Y7D!#jr&!{\$E!#E@b76!#E@+!|R%!#E@~!#E@@Y2B!#6R$YQ6}f5O6Q71Q75Q4JQ75!#3~2!uv%F!zb&GO2S7HQ4VQ4>Q74!sP0!~H%I!#E@+>Q4>!#E@&>!#E@+>Q4>!zZG3Q7I!#>GcYQ3Y!#E@&YO2S7J!~8&7>!#E@67KQ7H!#E@~!#E@x!{R%L!#E@e!|H$M!#=x6Q!#D`wY!#<b/7!x+%J!zO&6[Q74Q7G!y?EF!y?i!y4%4f!y40cO<Q!y-~!y-H!#D`_7LQ7E!#D`27N!#4x,7N!#D``XO2Q4f!#D`27M!s;,!#D`8>!#D`~!#54&!#D`,DQ4EQ!#D[&!$VS&f9!#D[;!$X`0!#D[$7O!#D[?\f0O2S7P!#D[+\!#D[K7O!#D[&!$Z2/!#D[/Q!#D['0Q3nf4O6S7R!sZ3!#CQ$S!sY&TO2S7U!tr&!th'7S!#DS>[O2S7V!#DS$W!#Ce+V!t$&XO2S7Y!#@>%!sF0!#8}$Z!#@H$[Q4VQ7WQ7Y!sL2!#8y$\!#@R%WQ7W!#@R&W!#@R+WQ7W!#DCMXQ7\!#DCcVQ7V!#DC&V!#DC+VQ7V!#DC+!#Cb$]!#Cb+[!#Cb0VO2S7^Q1gQ7X!wI&_!vJ&!s<%Z!#Cb'`!v@$^Q7_!sB'\!#Cb+^Q7^!v6'^!v6,^Q7^!#<-F!v/$7]!#Cb5`!#Cb~!#Cb~1P!zY&aO3S7b!#CbZbQ!#CWeV!#CW,Z!#CW~!#CWDZ2B5!sD$ZQ7Of4O6Q7RQ7UQ4JQ7U!~z3!}X%c!zW&dO2S7eQ4VQ4?Q7T!#3L0!}\$f!#CW+?Q4?!#CW&?!#CW+?Q4?!zOGSQ7f!#=>c\Q3\!#CW&\O2S7g!#CW@hQ7e!#CW~!#CWy!{G$i!#CWe!|=$j!#CW~!#CW0Z!#CW0Q!#;#%!zO%6[Q7TQ7d!y?Ec!y?i!y4%!#CW6!y-~!y-G!#CW`i!#CW6k!#CW-k!#CW`[!#CW8j!#CWB?!#CW~!#54&!#CW$fL!$r_+f!v5$!#B`%_!$rA0_Q!$rA%`fz!$n`%2!#A1&{!#A15^O2S7l!#A1$m!#@C+lQ2LQ3lO1S7nO2S7oO2S7p!#=m%!sN1AO2S7q!#=w$rQ4VQ7mQ7p!sL2!zo-2AO1S7sO2S7t!#>9%mQ7!#y+&7!#y++!s=$!#AIMoQ7t!#AIcl!uJ$!#AI$l!#AI+lQ7lO3eQ7nQ7s!#^fRlQ2A!sz&2A!$mT17rQ!$k3%!$ik$!$g{$zQ4yQ4|Q4~Q51Q52Q54Q55Q57Q!$d]~!$d]D!#@+2^O2O3S7u!#@%Zu!%Hf&AO!#z|c7l!#@1,q!#@16!$c#&!}S-!}__!#@'5O4!s$,!sJ$Z!s+$Y!s+$X!s+$Wi2[2L!sD%[i2\2L!#3E$\i2]2L!$H|$]i2^2L!$d9$^!%7i,qfoO3ei2_2C6!t?$_i2`2C5!s2$!$wf%n20010!s#$12!s/&!sF$Gi2a2C4!s2$a!sR+1!sR;b2C!uQ%b!sREc2C!#Ne$c!sREd2C!$Y7$d!sR=Q3<Q3>Q3CQ!%IN-2G0S7vg02H_S7wQ2Ig02I?S7xQ3{Q1aO1O1!{m$IO1O3S7y!%'&$!se,J`S7zQ!s`'LTS7{Q43!s`6|!s`3N5S7}!s`+OhS7~!tB$f!s`280!s`3QIS81!s`%Q!s[$g02S:S82!s`3!{c$!s]%Q82!sX+g02Tm!xm&!sY34!%BN+!%Mr'\O2fN!so&^Q7vQ!u}1_Q7zQ!uV1_Q7}Q!u/1_Q81Q!t`-_Q82Q!t=/!sO'`!su5`!su5`!su2`!su/!u2-`O2f0!sJ&b!t$5c!t$5c!t$2c!t$1!sM'd!s`5d!s`2d!s`,!t`-d!t`-f!sk5g!sk2g!sk/!sK'h!sK2h!sK'!t6-h!t6-j!sV2k!sV'S85!%3[+k!xJ5k!vQ'S86!s<0!u,%S87!s</!t3&S88Q85O2S89O2S8:O2f@!t%%f=!#6Y,v!#?K/7v!#?K%7y!#?G+g02VLfo!#?I/d!%ON2!%1k18;f1O2S8<!#>i'8!$'X$iO1S8=O2S8>O2S8?!vo%!sN11dQ14O1S8@O2S8AO2O2S8BQ4VQ8<Q8?!sT3!#=%+8@O1S8CO2S8D!#?g$8<Q8!$2D&8!$2D+!s=$!#?gL8>Q8D!#?gb8;!uz$aQ1PQ8;O2Q8=Q8C!#?XRiQ8@!sk'@!#?X18BQ1!$|M~!$|M48;O2S8E!#>cY8E!sm'@!$z~08F!#>f'8F!#>fL8;!{3,!yM%Q8B!$`<13!zV%G!sh$!#>n$U!{r,!$yI-7v!tf%2O2!$yF786Q8:f@!}R%f9!tU,7z!|b1z!|b'|!|b0XR!|b4!%;}-!%<4-4!%]/$8HO!%9V08I!uD%J!{v,IQ!%;a%!%M:$8KO2S8LO2S8M!|y&!sS01d!%e,&8N!|v%O!|v$JQ8M!sQ3!zR-!s\&1S8PO2S8Q!|{&JQ8J!|{'J!|{,JQ8J!|{NLQ8Q!|{dI!v%$!|6%IO2Q8KQ8P!|{S!ve%!ue'!su&!vQ+O<S8R!}5/OQ!}5~!}58IO2S8S!}5[S!%,B,!xs&T!}=0U!}=,U!}=NI!}=-!$~c$8O!#H}/!}59z!}51z!w0-!}:<7Q89f@!#;P$f5!tR,7}!}:1}!}:&80!}:0ZU!#:vB!}7&L!}01O1S8!#ml$8!#l~+8V!}2$jO1S8XO2S8YO2S8Z!},&!sN04;O2S8[!}$%\!}$$WQ8Z!sL2!zL/;O1S8]O2S8^!|{&WQ8!#n+&8!#n++!s=$!|{NYQ8^!|{dV!ur$!|{%VO2Q8XQ8]!|{Sj!$]H$O<S8_!|d/\Q!|d~!|d8VO2S8`!|d[`Q61!|T0a!|T,a!|TN!#k^,!y@%Q8\!|TF}!|T1}!z&$!|O=8Q85f@!#Dc$f1!tM-1!|O081!|O'3!|O0\Z!|OF!s/%!s;3J!|a3!|m1b!|m%c!{w,bQ!|e%dO2S8e!|e&!sF0!|e%f!|e%g!|e$cQ8e!sL2!|U%h!|U&cQ8c!|U'c!|U,cQ8c!|UNdQ8h!|UdbQ8!%K0&8b!|U+!{t1g!{t~!{t9bO2S8i!{t[i!{t3j!{t,j!{tNb!{t-!xO$Q8g!{tE81!{t081!{t=f@!#NM$f!$n},82!{k12!{k'4!{k0^^!{k@!{Y%!#CC4k!{H%l!tm,k!{H&mO2S8!$_L%!sF1!{H%o!{H%p!{H$lQ8n!sL2!{H%q!{H&lQ8l!{H'l!{H,lQ8l!{HNmQ8q!{HdkQ8k!{H'k!{H:p!{H~!{H9kO2S8r!{H[r!{H3s!{H,s!{HNk!{H-!xO$Q8p!{HF2!{H12!{H=!s$'i2e2G!#b8$ei2f2G!#ap$f!#bDDg2G!sz%g!sREh2G!#ap$h!#apDi2G!#ap$i!#apA?Q3BQ1x!&DN5x!&DN1_!&DN'fMf2!%XR$Q!#^F+g02`dS8tf`f!|Y$u!#`X-Q1ig02bES8v!&n8$2ciS8wQ19g02dS!#`C+2S8x!%dU$!se-wf`g02f3S8y!$5D%!sD+x!#a]$gVS8z!&o'$O1Q7yO3!s$$4!xA$!x~$31!xw$g02i!x<$S8{!u0&a!|}$iQ8tfbf4O2S8|g02j^S8}O2Q4:g02lCS8~f1O2S90O2g02miS91fbg02oZS92fbg031CS93f4!sq$}Q90O2S9!&$p&!&28%i2j1k!z:$j!vU'!sU$u!%fr2!#Qg13OO1O1S95O!#=k296O!#d/%g032dQ3ng034EQ3n!$8#$!#d0'97!#`x2`Q8tf!&EU$98!ws2Q8vf2O1Q!wS8aQ8yf2!wN5Q8z!&G5%!wI6!w5+b!w5,cf5O2S99Q!w0$90O2Q91fcQ92fcQ93f5Q!v_3!vZ0`Q1iQ98Q!uz$!uV%g0361S9:!&'^,f4f3O5!#d[,99!uc64!uc;cQ8yf4!uc94!ucDe!uc,ff8O2!u`1fQ92ffQ93f8!u`Ac!sj&df6O2S9;!ui/!tA3f!tA,gf9O2S9<!tD1gQ92fgQ93f9!tDAd!sm&ef7O2S9=!tD,Q!w$,ffdf8f7!w$$!tU/h!tU,if;O2S9>!tU1iQ92fiQ93f;!tUAg!sm&hf:O2!tR-!#f^'gQ9>!xA6:!xA;iQ8yf:!xA9:!xA2S9?!xD5i!uR,kf=O2S9@!uR,S9AQ91fkQ92fkQ93f=!uU+S9B!uX1S9C!u[/9>!uU$S9D!uX$S9EO2f<!s=$?!#T9-8tfjf<O2S9Ff!t@$G!#B/'9F!#^Y&!v-4;!v-;jQ8y!'2&$!v-5;!{I31!#C++37cS9Hfkf1f=f<f!$\u,9@!#6'$I!#<4'9@Q2LQ3mO1S9JO2S9KO2S9L!z}%!sN11dQ4rO1S9M!vT'NQ4VQ9IQ9L!sQ3!#AE+9MO1S9OO2S9PO2Q4[Q9IO1S9Q!#BjG9KQ9P!#Bjb9@!u]$aQ1PQ9@O2S9RQ9JQ9O!#TfRmQ9!%B<&!u{$!#h`-9N!sk'!#CV1!&J2\!#BvA2sQ39!#Bk%S9S!$%'A9!#CN+2!$$@&!u;$3S9TO!$$C3!tb:!t5X1f!#ij09U!$4XGD!w_'BQ1g!&Jh$S9V!y}'f0!u5$S9W!#<+&1g!&Jz$S9XQ1`f2!$;T$!tK$!s<$Y!$4n3Df0f3Q8tfmf?O2S9Zf1O3S9[!#ES,EO!$$3$G!s+$!#55%9CQ9EQ1PQ8{f>Q9AQ9Bf!%sx%!u#+!#49+lf>O2S9\!t~$Q!&,J$3KO1S9]!t}%^O2S9!$4q09_!}M$oO1S9`!u7%Q9Hfmf1f?f>f=!$4q/1iQ9Z!t++9]!'A~$S9!&St$9b!}P,aQ9`O2S9cO2S9d!~C&!sF1]!vM'e!~;$bQ9d!sI2!~;/]O1S9fO2S9g!~;&bO1!~8IcQ9g!~8d!s%$!}H&aO2Q9`Q9f!~5SoQ9]!sk']!~53e!sn,7wQ2eg039hS9hg03:TS9iQ1Pg03;=S9jQ1PQ3iO2S9kQ!s?+fS9l!s1%<O!t0'S9mQ!sU&gO2S9nO3!s6'eO2S9oO3O3g03=8S9p!#Dv%eQ9h!s|%!sQ'hO2S9q!s:'l!s+$!s~+!#o}%2S9rO3Q!sx%Q!ss$!#4N%!s7$!#4R'4!s[$5f1!&X/%3O2S9sO4S9t!$6A|9TQ!%W?-!v8%!&Wl&!&Nr&2S9v!#>/$w!#5H/!#46L9wQ9u!$6W6!#75nrQ2sQ9v!tkH9vQ5;!#nO+!#a^'4q!#J]+xO2!u#59UO8!#69Hi2k4__x!#Qy$kQ!|i,!#3:&9WQ!#3~$y!#S[/9y!~`+Q1BQ2PQ1`f3Q!t]$!#6c&2!y4%z!sA%1if2!#6c'!#6`'!#6f1!s+$kf0f5!#6n$ofAO2f1f4O5!#6j<!t~01iQ9\!#CS$4:Q8~!#68${O2S9|!#BJ$}!#6;+|Q!#63'1Mfm!#5]$~!te-7!~4%BQ!s\1!#C$2wflg03=dQ92flQ93f>Q!#PS%{!#5|%:0!#B}0!s[+?GQ!sB<@j!sB4!#S5$3BL!s@%1!s@4D0!s@4!$6H$3ET!s@,!#Pe'!s$-!#DG'Q!uyM91flQ:0O2!sd=O4i2l2Hk!wr$l!s+$jf<Q9DQ97!#b7-!#Fz$96O2S:!#k/0:!#k/&97!t5/!#F77!#E,$!sl%!%Rx$:3!zs+:2!$c&$:4O2S:5!zg%!sF14!#>D&:6Q4VQ:3Q:5!sI27<O2S:7!#:e$:3!#:eI:4Q:!%`Ec:2Q:!&l0$PQ:2O2!$X,,!#:#':6!s}&!#E6~!#E6+!#DX26O2O3S:8!#7&Y:8!$_f9!#D:V!#D+%!x{$9!#4m/:9!xX+Q!#Cv6Q!#Cb@!#ai$m2A!#66$mi2n2A!#`i$n!#`iDo2A!#`i$o!sR'1!sR6212!sX%!#c3$6i2p2a!|T%pQ3?eQ3<Q3@Q3AQ1x!&},5x!&},1_!&},'fI!#a3'21Q1=!s%$!#\B+!#\9/wfag03GDS::!#[w2{!'G'$!#]6':;!#Y6$N!#@S$HgS:<Q8wQ1<!~'%dQ95O1S:=O2S:>g03IES:?!s|$3O2i2q2w8!uT$qO2!tg6aQ8|!tg0bQ::!'NO$O1Q!tK/Q:>Q:?!sA$3!$ow%qg03JnS:@!#\>'4f0!t,0cQ9;!t,0dQ::!'O/%!t,85!t,%!sh,dQ9=!sh0eQ::f6!vS3!#6|2!s|+!vK'1O2Q:=O2Q:?!sd$3Q:@!#ZC'4!$B@,9<!t=0gQ::f8!t=33!t=C4!t=-9O1O3g03La!wD3hQ9F!t<0jQ::!#Vq&S:A!v@7;!wG/f5!#[5;wfiQ::!#Zn2{f5!u11S:B!u455!u4-:O1O3!#Yd$:Bf!#}N&!#YQ<:A!t:,6!vE2!#Xs-M;!#9_3!#Xf4kO1S:CO2S:DO2S:E!#Xf93HQ14O1O1S:!%[1%S:G!#Xk%:E!#Xk<:FO1S:HO2S:IO2Q!#XcI:DQ:I!#Xch9RQ:CQ:H!#MIRkQ:F!#:O&F!#MI1:GQ!#:Hq!#VtW!tf$!#Vt,:J!#9k':J!#9kR!#Vv/!xR'!s?$!#Vj-!s?'!#9oSf0!#9q$r3H!#6+%ri2s1R!s1$s!#t0B!}A&!#:?512L!#9k'i2t2Hb!sR$t!s+$!t7%9Q3@e!'@GC1!'7211NQ27Q28!#5N$9O3fI!'5W$!xp$1Bg03OAS:K!#9r$1bf2O!'_:&!#E&$4!vz,3!#=V&!sE$!$#V'Q1Ng03P_S:Lg03RES:Mg03SkS:N!#k6$f!}~%URS:Of1O1O!'dX$3W8S:P!#jF'1bf6O1f3!#SM$1=Q43!t[$2dQ1=O1S:QO3S:R!#gs%gQ1a!'/V$!xC$dQ1eO1S:!$}Q$:T!#LP0i2u1v!xN$ui2v1o!s1$v!#EU%!uq$a!'b,'t!uh8r!u_&Q:LQ:MQ:N!#lB$!tP$!uK-Q!uF%!#ns$bf7!uF&!u+$!tc3!t^%!tY%g03XYfcfaf5f4O4f0!te&c!'d@'r!wO=8!wO-!tn,hf:!tn<!#mq$bf:!tnKQ3<!t`&d!uN&!tJ&7!#6J$U!tl=9!tl'S:V!to0if;!to2S:W!tr5;!tr%S:X!veHZM!wG$!tv,:Uf1fLO!#Q[$PQ:VQ:W!'=I$!{j+!t@&iQ!t2/!s>,j!tX&<O1f4!z\/3O1Q:Q!#td&!#T1&!zB%!se5=O1f5!se/4!se0!{8%4O2S:YQ1`f4!so&O2f0!sp&l!sp&>O1f6!sp/5!sp66!|&%6!t^'3<!sl&m!sl&@O1f8O2S:Z!so,7!so&S:[!sr/7!sr%7!sr&f1!sq&nQ:ZQ!sQ0!t&&AO1f9O2S:\!v$%!#P#$:!%6q,!tA+8!u2'!&h^+Q3bg03\7S:]f0!sV39!tq+^!{Z'1>g03\OS:_Q1Kfqg03]kS:`!tZ$!t]$CO1f;O2S:a!%7U+!#BH$_FS:b!t-0:!t-&f1O3O3!yz-KO2!um&o!s}&BO1f:O2Q:^!#FM$!uw$:a!ui/!sO%DO1f<O2!ut6;!ut8Q!uo7<!sQ+S:c!uo'Q!uj%tQ!ue/FO1f>O2S:d!ue0Q!u`2=!vh+e!uc8!u;2EO1f=!u;%:c!t|;:e!w[,!tj&u!tj0GO1f?O2S:f!tj@>!tj+g!tj5!wM&sQ:dQ:e!wB+iQ!s{$!tX'g!vrF@!t5+hO2S:i!u12x!u10JO1fBO2S:j!u1@A!sz+k!u15g03_dfwfv!sz&IO1fAO2S:lQ:hf:!%@;,u!sL%MfxO1Q:l!w=$iO1f_f]!#6f%1gQ:jf0O2S:m!#H2':jQ8KO!#Ga&akfzf1fLfKfBfJfI!#nL0bfKO1fCO2S:n!#ZI$o!#F}':n!sn$S:pO2S:qO2S:rQ1BQ!sI1!$Sl+:sO2S:tO2S:uQ4VQ:oQ:q!s+$tQ4[Q:oO1S:v!#G\HpQ:s!#ZHcnQ:n!#Fw&nO2S:wQ8K!$XE'!$X3/:u!v6$!{R-LO1fDO2S:x!u|&y!%6Q$:z!z$'x!ur/{!sD&|!%/b@:yQ:{!uOdxQ:!&dV&:xO2S:}!uO3!%/r,f4O4Q:|!$|t-f1Q2bO1!$|x%!s%+7!#ny1!#p$%Q9n!#nS/!sM3!#o='r!#nzJ!'H+,4O2f2Q!'G|'f1Q9sO4!#^d~!'G`&4O2S:~O3S;0!#^gY;0Q!$\H/!#nk|:~!tkH:~Q5;!#o@+!#~as9v!ud-!#oE&!'QJ&}Q2~!%#'%!#Nc;!s+$ki2w4__x!$B~$wQ!{k0!#aj'f3O2S;!$LW0;1!$^{0Q1BQ!#Aa%!#|6$Q1BQ!#oS-f!$2S%!#D\3!#oR/!s+$wf0fI!#F/%QO1O1f7Q1bfQO1f5fGO!&fI$@i2x!&fY$!%%:$x!s+$A!s2-W!s+$UQ4JQ:rQ!#5_1!#6X-PO2S;2O2Q!#5iL;2!#5ih!#5^$8P!#5Y6:zQ!#4rE!#5U$8PO2!#4zh!#4o$!t`&!%Cl,!#4j5!%2`+!s%%!#W_2!#{K~9vQ2uO3S;3!#38Z3!#38:!~b@ug03d1g03dX!sx&!}@/!#XmG!}0%!wh-!|w'2f0O2S;4!|w14!|w3NQ1Pf1g03e;S;5!#yN$!#@f/!#y41!|J'7fI!'U$1!|B=!t3%CQ;5f1!#@%%O2O3Q5HQ1Pf!#[$$!#PL,|fNO!$Wp$:OfDO1O3i2y1z!u`$yfAQ;5f2!#=`%!sN$!}y%GO9!sH$!$PN%!v&&!#Au0!#Dp+k!#Dp$!uz%Mfzf!'g}1ef5f1O<O6i2z2_!'Vv$zi2{2B!#mu${!#mu>!#[V'V!#no>212Gf0O4i2|2Hv!sV$|i2}2B!#[`$}!#\`11!sb27i2~2Hc!sR$~i302HopB013!tN%u!s+$vO4i312HB!s@$1i323HWr!s3$2!ti=i332!&t^$3!#q:$li342H!s^%!#8'$!t3%1Q3Ae!$TW,352TC!s^$5i362W!u{$36i372WA!s2$7!vUCi382DJ!sR$8!sRE92WR!sR$9!sRE:4Hres!sT$:!w]Ci3;2HW!sR$;i3<2WM!s2$<i3=2MU!s2$=i3>2S!y/$3>i3?2G!tX%?!#a_Bi3@2A!sR%@!sREA2GL!sR$A!sREB2CX!sR$B!sREC2WF!sR$C!sRED1!v%%Di3E2m'!s2$E!sC$Ni3F2s!zn$3Fi3G<CEIL_RANGE__!xw$Go").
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
Proof. ltac2:(KReplay.run1z (kr_t_RMallocKit_B ()) [] "#%Jap%1p%2p%3p%4p%5p'2g0000p,4CE__O1g001a!s4/f6S10g019BS11g00I_S12p,2m'g01UOS13g01W<S14p,4RN__p,3st'O2S15O4S16g00;JS17g00O6S18g007^S19g017aS1:O1Q15Q!se-2stO2S1;O3S1<g00P0S1=Q1=g03eXS1>g00OPS1?Q!s<$O2S1@g03eoS1A!s9%f1f0O4S1Bp,1WO3S1CQ10g00]HS1Dg00_FS1EQ13g00\jS1Fg0062S1GQ!s%'g01ZSS1H!s1$06WS1IO1O1S1JO1!s$'S1KO2S1Lf2O2Q1Df1Q13O2S1MO2S1NpB1000i202hipB1120i212lo!s2$1S1OO2S1PO2!tg$1Y4S1QQ!vu&Q1Lg01[8S1R!vi&1O4S1SQ17Q18Q19g0051S1Tg005TS1UQ!u0-!s%'!t~&VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]Q!t6,!s1$2stO1O3S1^!vl%Q!v]$Q1DQ!vS$Q1F!t91H!s+'H!tE&O1S1_!vG/`O1S1aO2S1b!vL-LO2S1cO2S1d!vL%!vF%!v@'eO2S1f!v@$Q!v;/bg01\fS1g!v;/h!v;']Q!s?,!s1$!uD+i!uDRG!uG,S1jO1S1k!uJ,!s<%lO2S1m!uI-bO2S1nO2S1o!uI7pO2S1q!xc'^SS1r!uN,mg01`1S1s!uN/t!xc+Q1TQ1UQ1W!tI%uO1S1vQ!sT,!s1$!uc+w!ucLHQ!uN5xO2S1y!uN-mO2S1zO2S1{!uN7|O2S1}!wq&!uI-yg01abS1~!uI-20!uI'vQ!s?,!s1$!u4'21!wqO_!u4222O2S23!u4-yO2S24O2S25!u4626O2S27!u4&1!u4+23g01cQS28!u4/9!wW-:O1Q!sD,!s1$!u9+:!u9@`!tx%;O2S2<!tx,23O2S2=O2S2>!tx7?O2S2@O2p,2MRg009\S2A!#7R%!#6<-p,1mO4Q17g00;e!sG+!#6V$2B!s?%=YS2C!s\43S2D!sF%?K!sC+!xn$2E!s>%AA!s[7F!sC%C5!s<,2S2Gg00Dj!s90HO2S2IO2S2JO2S2KO2S2LQ!u=53st'!wO$O4S2Mf0Q2BQ2LQ17Q2DQ2KQ!s:%D!wU$!w{%1m!w$$;O4S2N!s>$Q!s>+L!#50,4S2O!sE2b!#31,4S2P!sE$r!sE+m!|k-4S2Q!sE2y!z|-4S2R!t_-23!y,-4S2SO2S2TO2S2UO2S2VO2S2W!uE%!x_%S2Xf0Q2NQ2W!ub$OQ2VQ!s:%!s1$17Q2PQ2U!s:&!s1$17Q2QQ2T!s:&!s1$17Q2RQ2S!s:&!s1%K!s=$EQ2J!v]&!s1$17Q2FQ2I!s:&!s1$17Q2GQ2H!s:&GQ2Hg01U4S2YQ16!uv$!#:-$!#6w$t!sW$0Q29O2S2ZO2S2[O2S2\!|d&6Q1PQ16f^Q16f0i221HpB0122f0O1!sB$7Q1<Q1O!sF$Q1<g01eFS2]!|v+1;!s1,O!}]/13f1O4!#<]&31l!t#$3Q1Og01>nS2^p,1m!sR'Q1;fTg03fOS2_Q13g01:dS2`g01;DS2aQ1;!}Q%bg03h[S2c!}u02bO2S2dQ13!}i$Q2<!s1$O2!~L32d!~4%MO2!~#7e!sV+f3f2f1f0O3S2fQ1N!t='Lf!t1%f2!t;&!tT/`g01g^S2gQ!s%~!s%~!s%Yg01g?S2h!wg%iO1S2jO1S2!#:]1!#8Y-l!sA;!sI,m!sIEn!sIC!s$CS2oO1S2pO2S2qf4!xG%3!#D^$2rO2f!xb'4O2g02DAS2s!y_'qf5O2S2tQ1Df4!sY&uO2S2v!yA,!sH$wQ!s>%xg03i5S2yQ2tQ2uQ!s?$g02<AS2z!z6'DQ1=f0i241x!|>$4!s9%Q1=g02<fS2{Q1D!zV$2S2|O1i251y!sP$5!sV%S2}Q2qQ1Lg02=DS2~!t$'!s%/E!t4$!t/'!s19E!tE'1E6S30!tP%=jS31!t^+>MS32Q1E!t^%O4O2i261m!sh$6i271n!s1$7S33!~A$3Q!sn$!|G%2pQ1Kg02?1S34g01edS35!tr,2`Q2`!tj:35!so&2`f0O1O2!uq&36Q2oQ1K!t5'KO2O<S37OBf5f!sZ&!wZ$38O<Q2{Q2uO1O6S39p-0!ue+FWS3:g01G7S3;O1Q19Q3;O1g01S2S3<!sK%GcS3=Q1=f2O2S3>f!sE$PS3?Q1=O1O4S3@g01HAS3A!s8$g01H_S3Bg01ICS3C!s;'InS3Dg01JMS3EQ3Eg01JmS3Fg01L1S3GQ!sQ&Q3DQ!sG$Q!sB%US3H!tX%SnS3I!s1%NJS3J!u>$IO2S3Kg01M@S3L!v''S3MO3S3Ng01McS3OQ!sT&!#K]%2S3PO4g01NmS3QO7S3Rg01P1S3SQ3EO1g03i]S3T!tb7Q!sR$OM!sB7f4O6S3UO7O8g01PS!sJ,FO2S3Vg01Q5f0f2Q30g00c5S3Wg00e=S3XO2Q18Q3Wg01Qgf0f2O2Q3XO3dg01RS!um$0ZIS3Yf1O3O4S3Zi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!yY$;i2<4__x!yg%<i2=4__p!sB%=!y:+!#8?$f0!vr&[f1!#8V,f1!s=&\f2O2f3!#9^/;!s+$<!s+$=f0Q1Df5!{t$f6!#;v%i2>7__arith!tn$>O4!#=#,2rQ2sQ2vQ2xQ!zs-Q3:Q!zi/Q!zd$Q!zK&f1Q3>O4S3]Q!zK&Q3B!x29!z,8Q!z$$!yB'H!yB+^Q3OQ3KO4Q!yC%_Q!y>&Q!y9;UQ3_O7O8Q3VQ3Z!wg%!w[%!wR%!wJ%!wB%!w:32|Q10f3Q1Df2f1O2!vvBQ1Lf6O2!v}$!#?n$!vk3n2001000010211000!s'$i2?1o!sS$?i2@3Hi!#4q$@!s+$!#4-$1Q2eeO3!w;5!w5%!w',!vl@!}K$3YO2S3`!vg$!}\%!#On7H!#R\3!s+/J!#;-E3aO2S3b!wr&!wF;Q1DQ3YQ3aO2f0!vP%!s9&13O2eQ2s!#@z%3aQ2pO2S3cg01>Q!u,'!#TB$3d!s6$ZO1S3eO2S3f!#Br$!s^%!|'%gQ3fO2S3hQ!#;A2!#8<&DQ2}Q3cQ3gQ!#:b^33Q3a!s%$!y_$3a!#9p&Q37OBQ3f!s%$!sB%!t`$iO<g01CNQ3dQ!u5%jg00YmS3k!v:$dO2S3l!vH'eO2Q!s?&f!zP'S3m!s/'n!sN'!s\$og01D6S3pg01DR!t/%f1O3pB0!z8$A2Ha!u0$AS3qQ3oQ3p!sf'f!{U0AS3rf1Q30g01EPg01F6!t4'O2Q3leO1S3sQ3m!zbbI!s+$bQ!#9,$tQ3Og01TQ!z~-dO2Q1[O3S3u!yrC3h!yj'i2B6__sat1!s6$Bi2C!s6%!sF%C!s<%O4!z'-bO2!u{$e!y/$d!s2%O5p,2WMO7i2D2HD!vY$DQ15f0O6!~F&1f0O2!~H+0012!s/&!~f600!sC%!~f$Q2YQ1SQ2\Q10Q1SQ1fQ1Sf]Q1Sf!sb-!s=$7Q1^Q1e!sA$Q1^Q2]Q!#`J%2stO1!s3$e!#^h/L!#M0+!sr$3Q1eg02A=S3v!#M',!#Rz,fPQ2]Q35Q2nQ35g03jAS3w!sR/g026FS3x!}2$WO1S3y!#AU'S3z!#5P%7Q2_Q1LQ3xQ!sF$Q2nO1S3{O2S3|Q!#Mk/LQ3|O2S3}!#Mk/L!#Mk63}!#Mk$c!#Mk73!}u+CQ2fQ1d!t3'b!#Ma,L!#<1'3}!#HW,LO2S40!#HW'b!sA$!#HR'3}f5O2S41!#HR%!sT$2O2S43!u?1!ud$!#6Z/j!#5q'44O2S4!sn$6!su%7Q!sk%8Q2yQ41Q42Q!s:$!#4ZA}Q46!#4Zb1L!t~$!#;;$LO2Q3|Q45!s|93x!s|E!sJ$!sS$!#59$!#`O&32Q3x!#I,+!sT$!|B%7Q3y!s%$!sW%yO2Q3{Q44Q34Q!#HnK6Q2n!sZ$!sk$44O2O<OBS49!#HX&!#HN%42O1O6S4:!#@Y=@!#@D`!#4r$K!#<N&aO2S4;O3S4<Q3OQ3P!#4e'!#@JA!t3FNg02C^Q!#5t+!v[$L!uy+3S4=O3!tE2U!#AGZ!#E['!uI$>!#E[/Q3\Q45O2!#EYKL!#EY,!#Aa4Q40Q2sQ43Q48Q!ws@!#E9a!#E%$N!#E%&4?!#E%E4?!v`]f1Q3[!vV$!#E0%Q3\!#E1D46!#E1W!sN$?!sL$!#D}03~!#D}d!#Dr$t!#CgIg!#Cg4L!#Cg0g!#8L$4@!#AM$4A!s?,!#6&$B!s?&C!#5l@4@Q4B!#CHcg!s%$!#4@$g!#5l'49!#CH+iO<Q3jQ3nQ3qQ3rQ!#A5ltQ!}l+!#@rC4C!vu'!s+$B!s+$!#@^+4Ae!#:U$!#@N&g01fCS4DQ1\!#i~,2g03l2!#m40O6!#@z%!v7$D!#xi,!#@|51!#@|?1!#@|9hQ2[Q10Q1hQ1qQ1hf\Q1h!#@|0qQ17Q1iQ1p!sA$Q1i!#@|&g!#@|-p!#xf0!#@|4pQ!#@w/!#lT,fL!#@w-Q!#@r/bQ!#@V1bQ!#@C2b!zu&E!#@C/b!#@C64E!#@C$n!#@C74F!sV,2fQ1o!t3'm!#@C,b!#6q'4E!#@C,bO2S4G!#@C'm!#@C04E!#?L$H!#@C%!sT$IO2S4J!u?0!|u%K!sS%LQ!sI%MQ2yQ4HQ4IQ!s:$!}3BEQ4K!#?ycb!vu$!#63$b!}30!#=b0I!#=b$N!#=b~!#=b/lO2S4OO3S4P!#=br4<Q!#=Bw!u%$Q!#=B0!#[z$aO2S4R!#=LPb!#=LAGQ2sQ4JQ4MQ!w]@!#=Lf4<!#=L'S!#=LFS!#=L_4>!#=L/4R!#=LEK!#=Lp4F!#=Lj!#Sm&!#En$T!#=ZH!#YD%!yM$U!#=e4b!#=e/4U!#5n%V!#=L%W!s?,!#3n$X!s?&Y!#3XAVQ4X!#3Xb4U!t_$!#J:$U!#=e~!#=e44T!#=eNY!#=e@We!#7w$!#=e&Q!#=`%g!#=`-mi!#=`Ag!#=`stQ2ZQ10Q1tQ1}Q1tf[Q1t!#=`0}Q17Q1wQ1|!sA$Q1wQ2]Q!$4#%!#=`%v!sD$!$4x-!#=`4|g02DlS4Z!#=>,!$&t,fH!#=e&m!#=e3m!#WF&!#=i-mQ2`Q2mO1S4[!#=q0mQ4[O2S4\!#=q/m!#=q7\!#=q$z!#=q8]!sV,2fQ1{!t3'y!#=q,m!#=q+\!#=q,mO2S4^!#=q'y!#=q1\!#=D$_!#=q%!sT$`O2S4a!u?01FQ1YO1S4bO2S4c!s[%dQ!sQ%eQ2yQ4_Q4`Q!s:$!}GB\Q4c!#=ycmQ1m!#=y&mO2Q4[Q4b!#UHRm!sZ$!~4%bO2O<S4f!#>b2`!#>b$g!#>b~!#>b/xO2S4hO3S4i!#>bsP!#U3&!x5$j!#>mu!u4$k!#>m6lO2S4l!tI$!#>mKm!#>mA^Q2sQ4aQ4eQ!wh@!#>mg!vE'S4m!#>mFm!#>m`Q!#>m0l!#>mEc!#>mq]!#>msOO3S4n!#>mO!yM$o!#>m4m!#>m0o!#6j%p!#>T%q!s?-!{S$r!s?&s!#4LApQ4r!#>mcoQ4o!#3_&o!#4L'4f!#>m~!#>m&nQ!~7+!#>mDs!#>m@q!#>m$\!#>m/u!$?i,2g03o_!#>mAs!#>mr20Q29Q10!s/$7Q20fZQ20!#>m/27Q17Q21Q26!sA$!s1$]!$I`&!#>m'26!$JD0!#>m326Q!#>h/!$B?,fD!#>h<y!#>h6yQ!#>`2y!zt&t!#>`/y!#>`7tf2O2Q24!#>`8u!sV,2fQ25!s\&23!#>`,y!#>`+t!#>`,yO2S4v!#>`&23!#>`1t!#>'$w!#>`%!sT$xO2S4y!u?1!|t$z!sS%{Q!sI%|Q2yQ4wQ4xQ!s:$!}2BtQ4z!#>XcyQ1!#lz&!uh$!}2,!#=o0x!#=o$}!#=o~!#=o-22O2S4~O3S50!#=osiQ!#=dv!u%$51!#=d6xO2S52!#=dPy!#=dAvQ2sQ4yQ4|Q!w]@!#=dgi!#=d&53!#=dE53!#=d`k!#=d/52!#=dEz!#=dqu!#=dshO3S54!#=dO!yM$5!#=d4y!#=d/55!#5n$56!#=K$57!s?-bO2S58!s?&9!#3X@56Q58!#3Xb55Q5!$B]&55!#=d~!#=d454!#=dM59!#=d?57!#=d$t!#=d2~!#=d,41Y!#=dA~!#=do10Q29Q2@Q29fYQ29!#=[0@Q17Q2:Q2?!sA$!s1$!$T7+!$Wu'!s8,?!$^u0!#=e4?Q!$T4-!$Xb-fCQ2_!s8$`Q2a!$Xz,1O1S5:!#=O/23Q5:O2S5;!#=O-2!$T-75;!#=O$=!#=O75<!sV,2fQ2>!#=O&<!#=O+2!$S|/!tp&lO1S5=O2S5>!#=b+23O2S5?!#=b'<!#=b05>f5O2S5@!#=b$!sT%AO2S5B!t-01FQ1XO1S5CO2S5D!s[%EQ!sQ%FQ2yQ5@Q5AQ!s:$!}8B>Q5D!}8c2!s%$!}8%!v'$5=Q5C!#UDRl!sZ$!}}%CO2O<S5G!#>S15AO1O6S5H!#>S~!#>S/;O2S5I!#=Q3!#>Pc50!t0&!x2%J!#>[u;O2!#>X5!#>r$K!tF$!#>XJ23!#>X@5?Q2sQ5BQ5FQ!wb@!#>Xf50!#>X'L!#>XFL!#>X_51!#>X0K!#>XD5D!#>Xp5<!#>Xs~O3S5M!#>XN!yM%N!#>X32!$HU05NQ!#5K$OQ3!$H3+5N!{M&P!#>U%Q!#4CAOQ5P!#>UcNQ5N!#3V&N!#4C'5G!#>U~!#>U&MQ!~1+!#>UDQ!#>U?!va,:!$EI-5;!$EI1!us$D!$sl,!#>>fO4!s$'Q!$r`,!$q#+3S5ReQ5Rg043Qp,2st!sD'!#=Y%!$t-%45Yp,1Wg02H_S5SQ1@Q!%&`&Q13Q2<O4Q3:Q1@O1S5TO3S5U!#T\,=g047@S5VQ5Uf0O2!$sG$e]S5WQ1!#ER$3f1O2Q3kf1Q2<O2O2O1Q3pQ5Vp,1Wf2O2f0Q!sT/3!sT%3!sT/p,1WQ19!tT&Xg048bQ1@Q5X!tx'>!u/$Bf2O3!sq,!$w:+!sq$S5Y!#?-6ZQ5Vf1f8O2i2E3WIN!s?$E!wG$3!t-2Q5TO3Q!sn7g049DQ5VQ5Tf7O2e!se$E!s\$!%-b%Q5XQ!t;':O2!t4%!t-4SQ1@f4f3O3!t7:!t2$!sL$3f2O3f;!sq'!sQ-3f0!tB5=!tB@!xd+f5f4O!tO@2Y!ww+f4f>!wv%>f3!wu&5Vf2f>O2f0f4f3g049`Q18!t104f3O4S5[Q5[O3!tW&5[!x'$30!s3%O2!tO$!x:+!#C0+<!#DZ-!u[%SQ3;g039hS5\g03:TS5]!%32$;=S5^Q1=Q2kO2Q!s<$Q!s7&iO2S5_!s4'gQ2hO1!tD%g03=8S5`O2!t%%Q5\!sa1j!sr,!sg+h!u$&!s]$!#4X%!u9%!#4\&!$_O$!s+%!u}%O2f2!#4t&O4f1!s>&3O2O4!#=#Ag01KMS5a!#=CU!$`'$VO2S5bQ3!$_~,!#={F!#6E%bQ5IO3S5c!sa&!#BY-!t~:4::S5d!t/8!u=W!u2&P!u2IPg02@VS5eQ!u%-O6!u'+!tgn3K!tgPQ5eQ3^!tb-O8!#ALHi2F4__x3!s4$Fi2G4__x!#@[$GQ!|,/!}`%3!#7F$Df2Q1Ef3Q2;!}f$2!~#+2!~#%!sE$4!sE+g04:^S5f!~f%!sS&2!#7L'f4!sj$!sF'!s+2!#Bd0F!s+$Gf0Q13f5f@f6f1f<O6!#<Q,2f!%2U'!#7x&4O3!$|N$Q2c!#3N27f6O4!s5,2f1O4S5g!#3Z+gf5O3f0O3O!vE%@i2H3hi'!s3$Hi2I3lo!s3%IO1O4!#6Z'!#4<%f>!#7p'i2J2I!%%#$Ji2K2W!s]%K!s+$!#D?%!#=d$i2L1pi2M1zn200112L01012112M12Mi2N1!$`H$Nf0p,3WIN!ux&3i2O2_!t1%Oi2P2H!$w}$P!$]0AP!s+$4g04;;p,1WQ5UO2ep,2MU!#W%%p,2ERp,2E!s0$Ap,2EGp,2ESp,3ERsf0O>i2Q3CX'!tW$Qi2R2S!tW%Ri2S2GR!s2$S!$^aBi2T2A!sR%T!sREU2GL!s2$U!sREV2C!#Ah$Vi2W2C!$z^$W!s^EX2C!{x%X!#BHBi2Y2C!y;%Y!sREZ2C!$XW$Z!sRE[2C!$rt$[!#CtC!uFD\2WF!s2$\!sR?2!sR$]2H!vR%]i2^2H!vR%^i2_2H!v2%_i2`2H!uj%`i2a2H!uJ%ai2b2H!u&%bi2c<CEIL_RANGE__!t+$co").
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
