(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_ondemand/proofs/lib/MallocP/RMallocKit_B.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 42 lines of the source are left out. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import F_malloc_free.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Export MallocKit_B.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMallocTree.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMallocKit_B () := KReplay.lz_vm "#%1mC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t;~;!t;-I!t5n4Spec!t:&6mstate00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00!w[o3Lib5Frame3ivl!t$o7!wI%P:R!s/%Rep5rmrep!uU25Logic3and!uPq!tN6;rregions_wf!t9~cRep9!ua$_ctx!t7~cRep=!t7%globals!v_~!v_%!t;$area!t9~!t9$<!uN&roup!t:~!t:/shadow!|ly5munch!t&zwmono!t&tImage5pseg!#8Uv;!s,%Kit_B9ivs_avoidC:!xWu<R!t9-<WithCeiling08rrepfoot!#4A72eq!#72>prod!sF/!#9+3Z!#4~p!#:v-:s_reserved!|%~!|%%ef!t:+!uc>N00!#=[{!#7[$00C3!#=[$4base6lookupI!s:'gma!s'%00C!#>'%7n!ts%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%!x4{9s_!#:-%K!#>RB1C56Stdlib6ZArith6BinInt1Z2lt!#@H=Z01!u4{6r_base!tg<6modulo!tk@2!uM>e!u/{5r_len!tH<3add!tI{;round_up_pg!#7Vr7!#5+%=!sD%c!s4%!#4n<bool!#4P|;ranges_freeK!tRA1C!#D?7n!#7=:or!u,q!}D'!#5J'5lr_lo!#4}z4area!w?}4aptr!#5?'decidable;prod_!#5]%!#5v2Z!#5v;>!s]$!#5y3!#6?,Z!sD-!uIz7s!#EH$!#=<9x00C!yx;3fst!sC=snd!xT{5rki!#L@r!#6|1kindK!u5~nd03!{k|ghdr!v<}8s!#JW%I!#6cq5Cells4cell!#T6t4Step8rw_cells!#<G<of_natC!uQx:!tJ$_size!uUx>!uU'_bound!#<t<pow!#J'~!#J'4?r!ti+!sk$!#9Yu!#Lb-;munch!t9&!u|24Znat5Nat2Z9is_nonneg!vI<>pow_po!sN'!#5|74True00!sj<:pow!sf&K!#Lz:1!#?2;:comparison!t2>7!sL%!#>M=list01I4!sg&9micromega:ZM!s1';!s|%!wW$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Bg<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!uvG3!#M]C2!wk<8B!sl&C!z<@CZ!sT$Checker_sound!sXA=!sX0C!zP<4find!{5@3!sD@!wtF!wMF7!~\83and!#PWp!#Vh54RCTX!t2~cRep?rctx_head!#<R%!#;%q3Arr6u64arr!#lzF1!#L5~p7actives!t3~ep6usage!vgx5u8arr!u4~ep:unmap_seq!vD~Rep8bounces!t4~Rep>ctx_tail!{C&!~%78eq_ind_r!#:-;3nat!#Mh=6length!sF,5Lists7ListDef3seqK!t%@1!sEA!#7I+!t#%4List:!tC%_seq!tG<map!v|~ep2pw!#O3{!}`%!up?!uT~!uT%wz!uT{5usage!u4~ep2b8!u4{9!#3%'!t0{7!~{&!#6Bv<!#:'$!#N'Bmul!tLw;u8!tK,!#O3~!#O33<!#r8&_ctx!#BS5;ZifyClasses7rew_iff!sMB9and_morph!sOB6eq!suF5mkrel!#7J8iff_refl!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!t~87iff_sym!#Q}=7inj_iff!#JNH5!yC~!yC6=r!|4&!si$!uY8!xB$!#Hn7!#Gg15!veB;!z'&_rev!{y~!{y8!}D%!u[%9!tIu!#H6,6RMLOCK!#U@A2K!#3zq!#`+-2!uY~cRep;RNEED_LOCKS!u>~04!u>~cRep:RPAGE_SIZE!u=~!#PL~!#H0$RGOT_SSP!vM~!vM%SSP_GUARD!t8o1P3Rnd8rr_guar!#;s~!#;s5>!#;s'mlock!tK~!tK6;!tK+nl!#8E~!#8E6!tH'pgsz!#@-~!#@->got!x\~!x\@!z%%!#FTy4conc!#GY{a_checkC!$He?;bv_unsign!$5=p!}c%9rr_secret!u\{6a_nex!t,|8a_nslots!u6|NSLOTS!u6|AREA_HDR!t/{9META_SIZE!t0o!#Qs3:meta!#bnt!u@/<get_!t5$re!}K|4aadd!#?&~5!wM~ep5zero!$JH~cRep9rarea_rep!#;2~!#;2>area!#L55!#v`:2!#NpC5Psatz06!sOK!sxL5!sOK7!uFN!$@]|m_prev!t,~!#8Z~5m_mem!#=E{m_avail!t-~fre!#={p!~~49meta_wo!#Ai|6g_meta!#`5;4lan!tK|<g_!#hT$_id!$\b~cRep:rgroup_rep!$,D9x01!#G<~!#G<?ro!$Nqp3Lib3Mem5wr_at!$;Xz7cellva!$Ha}9cell_rea!zB|:get!$_+%K!vE~!vE$1!xQw8bytes_!$<Kp!#\k6r!vD%_re!zit!$aJ$?!zk$_transpor!$G'25Peano2lt!vdw3m!#6bp!s~'2wa!#va69nth_error!$>o~!$>o6!yD'!sk%!#5G~!#5G>known!#k_H!$3'E4!#sl<sub!wF72In!#gO<prod01C;!v9~!v948CTXFRAME;rctxW!$h$$!#:G8or0!#q6B8or!#s=$!$9xE6!#@Pu!$Dc-8!sR$_on!t6~it_B>!$3A%_!$+[%!t<~t_B=!$3J$!t;~!t;-A!$2Q+!t?~!t?-?!$2Z&!t='!#3,~!#3,3@!$y~'_frame'!#9ex<!$L<$weaken!t1y7outside!$4H;8list!#x4$!~I6!$Lp$1!~e<!$E7F7!$Mr75False!%&uz6sub_fp".
Open Scope bv_scope.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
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

Lemma rmrep_transport_unowned : forall st m m' W,
  rmrep st m -> munch W m m' -> wmono psegs m m' -> ivs_avoid W (rrepfoot st) -> rmrep st m'.
Proof. ltac2:(KReplay.run1z (kr_t_RMallocKit_B ()) [] "#+Z@p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000p,4CE__O1g001]!s4/3Dg004eS10g005HS11g005fS12Q!s%1g006KS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g0070S1;Q10Q11Q!sP%<O1S1=O1S1>pB1000S1?Q1?g007RS1@g0082!tb$9LS1A!ts&p,4RN__f3f2O4g00;1S1Bg00;LS1C!sJ&f4O2Q!s<$=7S1D!sY'4f3O3!s>%>`S1E!sq+!sT'@MS1F!sT6B8S1G!s7$2g00CdS1H!s4%!s$'g00EPS1If2!s]%g00FlS1Jg00HHS1Kf5f4!s<$IdS1Lf4g00KMS1Mf7O1O2Q!uS48f6O4!v2%!s+/f0Q!uZ,6!u+$Q!uU,7f6!u#$Q!uP,!sJ'F!sJ5G!s2$2Q1H!s/%!s$'!sz18f7!sz37!sz3!sJ,G!s2$!sz$!s/$!sx'If6!sL'JQ1Kf9f8O3Q1Lf8Q1Mf;!uz9<f:!uz;!tm+:f9!tm3:!tm3;f:!tm+;!sE%H!s/%!ug-!se+;!se3<f;!se+<!sE%H!s/%!uR':!sJ'!uR$=f<!uR%<Q1Mf?!uR9@f>!uR;!tX+=!tX3?f>!tX+?f>!tX%!s/$!u=+!sR+@f?!sR+@f?!sR%!s/$!u&%>!sH'!u&$Af@!u&%@Q1MfC!u&9DfB!u&;!tE+BfA!tE+CfB!tE%!s/$!to&GfDfC!s=%!s/&IfB!s1$!tZ'EfD!tZ%DQ1MfG!tZ9HfF!tZ;GfFfE!t0%GfF!t0%E!s1$!t0'HfG!t0%GQ1MfJO1O2fD!|g-KO!~m&MDS1NQ1@g00M^S1Og00N>S1PQ1PO2O1S1Qg00N\S1RfLO1g00P?S1SO!#3;%QkS1Tg00RIS1UQ1NQ1;Q1U!sN$SjS1VQ1TQ1Ug00T>S1WQ!sR$TRS1Xg00TkS1YQ1UO4S1Zg00UIS1[!sW$XQ!s?+\f1g00UbS1]fNO1O6g00WDS1^Q1Uf0O2S1_!tZ'WfS1`g00XBS1ag00X`S1bf1!v{%B!tk$Pg00Z?S1cQ!s@%g00Z_S1dQ!#8G3Q18!#8B$eO1!s$'S1fO2Q1a!t?'[=S1gQ!t:$[YS1h!t:-gg00]7S1i!t7,]TS1jQ!sL&1S1kO2g00_8!#:6'O2Q1Ng00`^S1lg00a>Q1S!sf&Q1kO3g00bbS1mO!#7;'S1n!y'%i201rpB1120i213rid!s3$1!t[$TQ1U!s+'!wh+Q!wc'Q1ZQ1\f3Q1]fPO1O6Q!v{%!t,$oO3!sZ>2Q1]fQ!sZ-1O2S1p!tx$cBS1q!sb$Tf5f3O3!u{$c[Q1gQ!v5%5O1Q!v0%5!v0%r!v0$d5S1sf3!v-%!sR'3!sR+!#<y%tO2Q1s!s`$2O2!u{%S1u!|7/i222r2!u~$2i234rid!s4%3i242r1!s2$4i254rid!s4%5!vN$O!u[$PO2S1vg00eXS1w!u|'w!u|&vQ1wQ1Wg00g7S1xg00hT!zz'Pg00i2S1yO4S1zg00iK!{=-PQ1yg00ilO6S1{Q1wO4S1|Q1[Q1xQ1zQ!s:+}!{a$jJS1~!{a%!w'$w!{\$20!w'$kjS21!wV$U!{I'!wp8g00lD!uL%f3O3S22!x\-_O3S2!#5#$!{4&la!sR/4O2S!v8&!wU$24Q!{o%!wV$0!wV$26!|s-Q1c!sK,!|<%Q!xz$g00m>S27g00n^S28f0O1g010=S29O3S2:O1!t2$sf0O1!xh&0O1Q24!{W'!{[$2;O2pB0120!xh'i262a!{f%6i271a!s1$7Q1vg011]S2<!v:&2<!x-+2<Q1W!w:,2<O4S2=!wN0!s:%>f1g013<S2?!wN,2<!wN%@O3Q!wI/!vg%2:!s+$!vS2dQ16O1S2AO2Q!vO%!vL-!s<$1a!~:'S2B!u[582gh!uP$8i291b!s1$9!#;`&!#952MfKO4f0!t3$QQ1RfNO1Q!#7`%!~lD1!~8-_O3Q!#3n&!#3i$!#3bWS!st%!#3XET!sP%pO3Q!~01!~&%!}z%!}t%!}l-!}H%!}\7|Q1}f1Q1~!uH&20!w{2!t^<Q!|7%S!|7-CQ!z=5!z7%!z2+Q!z,:2=Q2>f1Q2?!tW'!yT4CQ!xf5!x`%!x[1!x0JR!x0pT!x0LU!x0|R!x0YT!x0-D!x0hR!x0:D!x0F!}c5QfO!}c%!xDGT!xDpW!xDLX!xD|U!xDYW!xD-E!xDhU!xD:E!xDH!w>PX!w>LY!w>|V!w>YX!w>-F!w>hV!w>:F!w>D!|Z5UfS!|Z/!wRGZ!wRL[!wR|Y!wRY[!wR-G!wRhY!wR:G!wRF!ubJZ!ubY\!ub-H!ubhZ!ub:H!ubB!z45YfW!z4%!uvG\!uvY^!uv+!ush]!us9!tTC_!tT-!vCBPQ1@g014]S2IO1g016:S2JQ1Kf]f1f0O4S2K!sL$BQ1gf3f0O2Q1`f0Q1if3g017XS2Lg0188S2Mf2O1O1O2S2N!#6m$Mfaf1!tG07S2Og019YQ1Kf_f3f2f1O!#HT'af3O2S2PQ1gQ2Ng01;=Q!#UR%!#Pd$2Q!s6$8O1S2RO2S2SO2O2g01;Zf`f_f4f3f2g01=XS2T!#Y@&^f`f_!t[$O1f4Q2LQ2M!#Q\%2UfHfFf1g01?CS2V!s@-W!t`%Q2UO2S2Xg01?hQ2QQ!tF%YQ1`!sD$QO2S2Z!sR'R!v=$!s1$S!un'S2[!s/'\!sN'!s\$]g01@PS2^g01@l!t&%f1O3pB0000i2:2Ha!x&$:S2_Q2]Q2^!sf'S!vs0:S2`!u:$APS2ag01Ajg01BP!t9'O2S2bQ2ZeO1S2cQ2[p-0Q1Pg01C1S2dg01CQS2eO1Q1@Q2e!xv$D=S2fQ1Pf!x>$gg01D[S2hQ1P!sE$E9S2ig01E]S2j!s;'FHS2kg01FgS2lQ2lg01GGS2mg01GgS2nQ!sQ&Q2kQ!sG$Q!sB$HKS2o!sB;oS2p!tz%IZS2q!zJ$aO2S2rg01J=S2sg01JdS2t!sA$!yV$uO4g01KGS2vO7S2wg01KgS2x!t27f3O6S2yO7g01LKS2zQ2lO1Q2wO8g01Lm!sZ,mO2S2{g01MOS2|f0f2Q2aQ1lQ1!s@$}!}M$lg01NAf0f!{f$mO3dg01Nm!u,%f1O3S2~O4S30i2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x1!x~$>i2?4__p!s4%?!x<%!|R,0O2S31f!#Z=&!}9$S3!yG/>!s+$?f0!#RZ$f9!{{&!#_8$33O2!yy$f9f5O3i2@7__arith!tZ$@i2A6__sat2!s6$Ai2B!s6%1!s6$B!s<'C4cstr!s4$CQ2WQ2XQ2YQ2\Q2_Q2`Q!zH-Q1PQ2dQ!zA2OLS34!sA$!zG$2O2S35!{N$OjS36!w]$O4S37Q!zV&Q2i!xQ7Q!z89Q!y#:4O6Q!zN9Q!zI'PHS38!th$uQ!z7&!#4Q%2S39O3Q!zT$Pk!sI$!zr$2QO2Q19O3S3:O4Q!zW$3;O7Q!z/'3;O8Q2{Q30!y$%!xt%!xk%!xc'D4__x!#7u$D!xi1PQ1Bf!#_t%f0!xi$!#5q$!s9&1!zN$!#3=1!xt%D!xz0af9O2Q33!xi$4!x^%!x>%!xJ/!xB%O<fGO7i2E2H!u'%Ei2F2HP!ti$Fi2G1H!s1$Gi2H2cs!s2$Hi2I1A!s1$I!#9t$Q2IO1Q2KQ2OQ!#9p$^!#vT$!#CB3H!s+$Ig01QNS3<!#jJ,]O!#s71]f[O3S3=!s<$!#o2'[O2S3>!s:$F!sP2?!s<$G!s5$2S3@Q1H!s2'AO2S3BO2S3CO2S3DO2fVQ3<Q3=Q3DQ1B!u+&\g01QiS3Eg01SMS3!t0,O2O4Q1Bg01U<S3G!sS$Q1iQ3EQ!#iO0g01VWS3H!#;7,3I!#iP%3J!s,%KO2S3Lg01W<S3Mf]O1!t'$Q!s~?Q!sy%3H!s/$!t#&NO1S3OO!#jZ+3PO1S3QO2S3Rg01XaS3S!t-+g01ZES3T!t3G!s+&!t6&UO1S3V!t6,!s<%WO2S3Xg01[_S3Y!u=-!t0B3HQ!ss5ZO2S3[g01]GS3\!ss&!w\&!tz@O!sp3]O2S3^g01^mS3_!sp%!#c\&!yu-^f\O3fR!zn'Q3EQ!x^,_!x^&!wY&_Q3LQ3Mf`!wp1_Q3RQ3S!s=-T!s=&XQ3Y!s=6[Q3\!s=&!tE%_Q3^Q3_!s:%!ts,!t/'`!tF&a!tF1`!tF&a!t/1`!tF&!s=5!tF$a!tF-`!tF&a!tF,!v9-bf`O3f0!t<&b!tS&c!tS1c!tS&d!t<1c!tS&!s=5!tS$d!tS-c!tS&d!tS/!t,'d!t,&e!sn1d!t,&!s=5!t,$e!t,-d!t,&e!t,'!uX-ffd!uX-f!t:&g!s{1g!t:&h!s=4!t:$h!t:-g!t:&h!t:,!sU'h!sl&i!sl1h!sl&i!sl-h!sl&!s:$!t~0jfh!t~%!sb$j!sy&k!sy1k!sy&l!sy-k!sy&l!sy'!sS'l!sS&m!sS-l!sS&!s:%!tL,nfl!tL-n!s`&o!s`-o!s`&pO1O4g01`YS3`g01a7S3ag01aVS3bQ!s1$b6S3cg01bRS3dg01c1S3eQ!s%~!s%Vd!#3P$fO1S3gO1S3h!#3e+iO1S3j!#3{2k!s71O1S3l!s95m!s95n!s95oO2S3pO2S3qQ3aQ1NQ3af0Q3oO3i2J1npB012JS3rQ3`Q3aQ3oQ3rQ2a!s2%O2Q3qg01cPS3s!sB$dO2O6S3tQ3bQ1:g01coS3u!t%$:!wZ%dKS3vfrg01ekfrQ2Lf0!#xA$i2K1i!t>$KS3wQ3pO4O2g01gJS3x!sh'!s>&6!tx%!t4%Q3MfqO1O2!u,$S3yeQ3y!t~'qQ3rQ!t^'Q!tY1giS3zg01iIfs!tW,1!tR'{!tR&Q!tM,{!tM8Sfr!tM-|eQ3|!tM'b!s+$cQ3dQ3mO2S3}O2S3~!w20mO3!w,&40!s^'mQ40!w,'mO2Q3~Q3sQ3m!w$'41!tK$=!uH'=!uH%jgS42g01lGft!uH543Q3}!uH/=Q!s9'!uH/=Q3Yfs!uH%mO3S44eQ44!th'~Q40Q!tM7Q!tH$mifu!tH65!tH55!tH8\ft!tH-6eQ46g01oIS47Q1Kft!#8o%uO1fA!#U_,Q3LO2S48!#wC%3Lg020jS49Q1d!$<f$4:Q2L!yG,u!tn%O2!#Fy+!t0%u!#7G%vO1f>!t00RO2S4;!t0'RQ49Q!s{0!sZ$!s{2g021GS4<Q1Kfv!#6I%wO1f;!t$0XO2S4=!t$'X!sz'=!sT&!sz%!tu+!ss$w!#5p%xO1f8!ss0[O2S4>!ss'[!ss-!sT$!ss13<!#6T%w!#?{0yO2S4?!#<r-w!w@&yO1O4S4@!s@0!vP$!s@&A!#8G+w!uh&!s@&B!s@0!u5$!s@&C!tT,^Q3_!s='DO2S4EO2S4FO2S4GO2fLQ3EQ4?fI!#Qy+3E!#\U-Q3E!#QT$!uD-zO!#\X%!wY&2gS4Hf{f1g024bS4I!v]'!#G,<!#G9/!s;-3IO1S4J!#6V14KO1S4L!s2%M!sA1Nf1O2S4OQ1`f1Q1iQ4N!wj$e!s%~3eQ3o!tr1!s$US4PO1S4QO2S4!{r$S!#={$!uA13KO2S4TO2O2S4Ug025IS4VQ4OQ4S!sQ21Pf0i2L1xpB012LQ3!vT$WO2S4X!wn$62S4Y!sa$OQ2ap-0Q4OO2Q1N!s1%Q4OO3eO3g026XS4Z!#R9&`!t$$!s{&!s4$Q1Pg027=S4[!tO$f0O2O1i2M1y!sM$M!sS%S4\f1f1Q2a!#]`&4]Q4RQ4Xg027[S4^!t1'!s%/i!t=0!s19i!sS&!t$$g028AS4_!tg+8dS4`!#S~$0O2O4O2i2N1m!sc$N!#8j&aQ4N!yB$aQ1PQ4NO2Q4QQ4Wg029HS4bQ3a!tc,2LQ!t[<3a!sj&!#7M&!us'cQ4PQ3K!sD&3KO2O<OBO<O6f0O4Q4UQ4I!#7T2|O!vE$dQ3m!#pz%!tK$4dO1S4e!|`$7O1S4fO3S4gQ4Z!tu'NQ3aO1!tt$N!#Y0$3aQ3ag029m!sn+f1!sI$!tu$3!#;x%1f0!xa$:J!vM&3!x11hQ4dQ4e!vF'eO2Q3mQ4f!s7'fO2S4iO<f7O4S4jQ4g!uM4Yf}!uM%k!uM3kO1S4lQ!uE%m!uE@4hQ4kQ4l!tF'l!tW+!tL$9O4S4nQ4m!tL1:Q3Sf~!tL%oQ3o!tL0oO1S4p!#4U/3UO1S4qO1S4r!}[%sO3S4t!tiDoQ4p!ti'pO2Q3oQ4s!s7'sO2S4uO<f;O4S4vQ4t!tt4Mp+01@!tw%w!tw3wO1S4xQ!tZ%y!tZDwQ4x!tI'x!tZ+!tO$=O4S4zQ4yQ2V!tI0A!tI%{O1S4|!#;B%2LQ4{!s>%}!sV'=Q3Yp+01B!s>%~O1S50!sV-!w2%51!t--Sp+01C!s>%2O1S53!sV,52!s>%4!t--\p+01D!s>%5O1S56!sV-5!s>%7!#cR4Q!#cL4Q2g!#b{Z!#b`=!#b2%4NO2S58Q2sQ2u!#b3&59!saBug02:mS5:Q!#cI$58!su&3KO2S5;O3S5<!st&!#b~,!tu:!t=EQ!t85!{V%3P!{F$5=O2O3!t?+S5>!#d7B!si$BQ1gQ4N!#>h+!#:A$!#:^4!t-$2O2S5?!#d&-f0f>f<O2S5!#cf$@i2O!#i<$7!s6$Oi2P!s6%6!s6$P!s<'Q5cstr!#iq$Qi2R!s5$!#ip$Ri2S!s5$!u1%S!#dU$i2T2L!s8%T!s+5i2U3Ha!sE%U!#A7+1!uM%1!#A7%!u;,Ae!#5v%:!s+$7O4Q3<Q4@Q4Gg02;TS5Bfx!#Cc-fEQ!#ua+v!sB$1!s?$Q3L!#Fq3!#D=$2S5!|<$f`f^!#P6,a!w?,3Lf0O2S5D!#C++!ss,!$M<$S5E!u&%Q1Mf|f!s8$F!#xX-!#;N$g02=PS5GQ3aQ5C!t3$BQ!#In,!s|,0!s|%H!#Fk%S5I!#;0%Jf3Q3of7O6S5J!se;Q3oO1S5!{J$LO2S5M!sl&!|S$O!uQ&!uG'5M!#Hi$Hf|f1Q!#D~'4T!u>%P!yw,TQ!su%QO2S5R!z?%!sF1!tP%4sO2S5!t@$!#B&$5UQ4VQ5PQ5R!sW8!#=w,4sO1S5VO2S5WO2S5XO2Q4Y!sb$P!#A~%5P!#A~'!s=$O3eO3Q!#Ay<!#AO%4]Q5QQ5XQ!#A@^4a!u+$T!#8@&TO!$Fw&!s=$O3eQ5LQ5W!t3949!t3E!sJ$Q!#BM&Q!#BH&Q4`Q49!#BC+!sT$!#B>&5Y!w=$:!sZ':O2S5ZQ5KQ5VQ!#B<M4c!#:],S5[OBS5\OBS5]!#B#'5U!y9,1a!uw$S5^Q1gQ5Q!y|&_!y0&!s<%T!#Nm%S5`!xs$^Q5_!sB'X!sB$!xN$^Q5^!xN'^!xN,^Q5^!xN3g!u40g!v>'[Q1g!#GD&!sC$!#B4&5a!xg&5]Q2S!s%$!v-$!t|%b!#>9&SQ2SO3eS5c!uc$3O4Q5`!#Dd5!#<c%!#Dd25dO1S5e!#B=$5f!#>vB5dQ5!#Cn&5e!#B=45gQ5f!#Cc4!#@G+5h!tO3hO1S5i!tO&j!tODhQ5i!tO'i!tO1;O4S5kQ5j!#Cf4!#@M+5l!#Ap15lO1S5m!#Ap$5n!tODlQ5m!tO'm!#Ap45oQ5n!#CA8!#AF$5p!tO3pO1S5q!tO&r!tODpQ5q!tO'q!tO1?O4S5sQ5r!#CA2!#B9%tO1S5u!#Aa,t!s>%v!#CA2!#B9%wO1S5x!sV-w!s>%y!#CA2E!s>%zO1S5{!sV-z!s>%|!#CA2F!s>%}O1S5~!sV-!#I{$60!#CA~!#CAB5<!#C6/!#AtM<g02=lS61Q!#D0+:O2S62!s4'sO2O3S63!#B,,!#CF'!#B5OT!#B5+!#:L$Q!#As3?f=O2S6!#~a-O!#A_-!#AV$!#AM$!#AD-!#A><V2B!tj%V!s+$UQ!#@z3i2W2B!#BX$WQ5Cf7O6Q5JQ5OQ4IQ5O!#>925SO2S65!#5&$66O2S67Q4VQ48Q5N!sP1WO2S68!#6x'48Q48!#WH&8!#WH+8Q48!#6xB5aQ5MQ68!#<Ab3LQ3L!#Ti&LO2S69!#<5%5\OB!#7[%!#7>%0O4S6:Q67!#7A5!#MV$6;!#5p16;O1S6<!#5p$6=!~vC6;Q6<!t\&6<!#5p06O4S6>Q6=!#S~5!#VM$6?!tL3?O1S6@!tL&A!tLD?Q6@!tL'@!tL18O4S6BQ6A!#S~5!~O&C!#5j16CO1S6D!#5j$6E!tLDCQ6D!tL'D!#5j0:O4S6FQ6E!#7;4!#;[%6G!tL3GO1S6H!tL&I!tLDGQ6H!tL'H!tL1<O4S6JQ6IQ2V!#TS$6K!#?k&xO2S6L!#6y2!#:E$6MO1S6N!#5q+6M!s>%O!#6y2!#9L$6PO1S6Q!sV-P!s>%R!#6y2!#8Y$6SO1S6T!sV-S!s>%U!$7h;!#S?~!#S?,rQ2sQ!$6z'5;O3S6V!#SB&6WQ2yO7S6X!#65'6W!#65B!s+$!$<22Q1if0!#SX$6YO2f!us$Z!sB,1!sB&[O!$<E866Q3Ef<O3!t8$!#6]e!s+$!#6W$W!#O9/5I!#GV$!#6G$g02>OS6\Q5NQ66!#5<D5!#5<h!#51%S!#J@_!#Ig'!#I\$4sQ5[OBS6]!#6++bO<Q!#5~$!#4^$!#3>$!}v%!|V%6KQ6LQ6NQ6OQ6QQ6RQ6TQ!zu~!zu,y!zxA!zr%6VQ63O3!{'$!$>F'6^!#=~,6^!zoRf!$qH$iQ6YQ5S!$>71Q6[!s;,!zh848!zhx!$>z%!#=}&O<f_O7Q3<Q4AQ4FQ!#X3&!#tV&fA!#X3;!#w~6!#X3$6_O!#X3@Rf0O2S6`!#X3+RQ!#W|'!#Ws6Q!#Wn$6_Q!#Wn%!#yT,!#W_+6a!#W_'2Q3of6O6S6b!sV4LO2S6c!sY&dO2S6e!tj&!t`'6c!#WL7!#qn%QO2S6f!#4%$g!#V^'6f!t$&hO2S6i!#QM$!sF2!t@$jO2O2S6kQ4VQ6gQ6i!sL3WO2S6l!#Ag$6gQ6g!#Ag%6g!#Ag'!s=$!#W1L6hQ6l!#3Xb6fQ6!#m2&6f!#W1'!s=$!#W1+5\OBS6m!#Tq'6k!#Tq/6fO2S6nQ1gQ6h!wI&o!vJ&!s<%j!#Tq&6p!v@$nQ6o!sB'l!#Dw'6nQ6n!v6'n!v6,nQ6n!#DwE!v/%6m!#Ct03O4Q6pQ!#Rl$!#QI$!#O~$!#N[$5uQ5vQ5xQ5yQ5{Q5|Q5~Q!#Lc~!#LcD!#h82!zY$qO3S6r!#L|Y6rQ!#LVd6f!#LV+!{V%!#LV1Q!#LNl!s+$!#LH=X2B!#6A$XQ6_f6O6Q6bQ6eQ4IQ6e!~z4!zO$s!zW&tO2S6uQ4VQ4;Q6d!sP1!}\$v!#LH+;Q4;!#LH&;!#LH+;Q4;!zOGcQ6v!#>2cRQ3R!#LH&RO2S6w!#LH@xQ6u!#=H~!#=HA!#D=,!#E3N!{G%y!za'!#=+N!#DY1!|=$zO!$Yx=!#l:7p+01HO!$400Q3EfAO3S6{!tK$!{?qX!#<6/6!$b[$J!{/&6\Q6dQ6t!ywEs!ywi!yl&SQ!#D03!yf~!yfG!#D0`y!#D06|!#D0-|!#D0Z!#K{$QO2!#D76z!#D7B;!#D7~!#5l&!#D7,BQ4Eg02?:S6}!#D<$!$9R&f=!#D<;!$<:0!#D6%~O1!#D4-m!#D40Xf0O2S70!#D4+X!#u;'!#D8C~!#D8&!$=d/!#tz$!#7e$7!$1#&Jf1Q3mf5O6S72!sZ5Q3mO1S73O2S74!sa&5O2S76!tz&!tp'74!#DD>WO2S77f1O2S78!#CV'77Q!t$%9O2S7!%PK%!sF14fO2S7;O2O2S7<Q4VQ78Q7:!sL2!#NQ-fO1S7=O2S7>!#9s$78Q7!#_=&7!#_=+!s=$!#DTL79Q7>!#3%b77Q77!#9z%77!#DT'!s=$O3eQ73Q7=!#s,R!#]''S7?OBS7@!#E5'7<!#E5/77O2S7AQ1gQ79!x:&B!w;&!s<%;!#E5&7C!w1$AQ7!sB+>!#=d'7AQ7A!vo'A!vo,AQ7A!#=dE!vh%7@!#E547C!#E5~!#E5~1P!{J&DO3S7E!#E5Y7E!#jr&!{\$F!#E@b77!#E@+!|R%!#E@~!#E@@Y2B!t:%YQ6~f5O6Q72Q76Q4IQ76!#3~2!uv%G!zb&HO2S7IQ4VQ4=Q75!sP0!~H%J!#E@+=Q4=!#E@&=!#E@+=Q4=!zZG4Q7J!#>GcXQ3X!#E@&XO2S7K!~8&7?!#E@67LQ7I!#E@~!#E@x!{R%M!#E@e!|H$N!#=x6Q!#D`wY!#<b/7!$$2$J!zO&6\Q75Q7H!y?EG!y?i!y4%4f!y40bO<Q!y-~!y-H!#D`_7MQ7F!#D`27O!#4x,7O!#D``WO2Q4f!#D`27N!s;,!#D`8=!#D`~!#54&!#D`,CQ4DQ!#D[&!$Vm&f9!#D[;!$Xz0!#D[$7P!#D[?[!#D[$Q!#D[+[!#D[K7P!#D[&!$ZL/!#D[/R!#D['0Q3mf4O6S7S!sZ3!#CQ$!$3'$S7UO2S7V!tr&!th'7T!#DS>ZO2S7W!#DS$X!#Ce+W!t$&YO2S7Z!#@>%!sF0!#8}$[!#@H$\Q4VQ7XQ7Z!sL2!#8y$]!#@R%XQ7X!#@R&X!#@R+XQ7X!#DCMYQ7]!#DCcWQ7W!#DC&W!#DC+WQ7W!#DC+!#Cb$^!#Cb+\!#Cb0WO2S7_Q1gQ7Y!wI&`!vJ&!s<%[!#Cb'a!v@$_Q7`!sB']!#Cb+_Q7_!v6'_!v6,_Q7_!#<-F!v/$7^!#Cb5a!#Cb~!#Cb~1P!zY&bO3S7c!#CbZcQ!#CWeW!#CW,[!#CW~!#CWDZ2B5!sD$ZQ7Pf4O6Q7SQ7VQ4IQ7V!~z3!}X%d!zW&eO2S7fQ4VQ4>Q7U!#3L0!}\$g!#CW+>Q4>!#CW&>!#CW+>Q4>!zOGTQ7g!#=>c[Q3[!#CW&[O2S7h!#CW@iQ7f!#CW~!#CWy!{G$j!#CWe!|=$k!#CW~!#CW0Z!#CW0R!#;#%!zO%6\Q7UQ7e!y?Ed!y?i!y4%!#CW6!y-~!y-G!#CW`j!#CW6l!#CW-l!#CW`Z!#CW8k!#CWB>!#CW~!#54&!#CW$fL!$ry+f!v5$!#B`%^!$r[0^Q!$r[%_fz!$nw%2!#A1&{!#A15]O2S7m!#A1$n!#@C+mQ2LQ3kO1S7oO2S7pO2S7q!#=m%!sN1AO2S7r!#=w$sQ4VQ7nQ7q!sL2!zo-2AO1S7tO2S7u!#>9%nQ7!#y+&7!#y++!s=$!#AIMpQ7u!#AIcm!uJ$!#AI$m!#AI+mQ7mO3eQ7oQ7t!#^fRkQ2A!sz&2A!$mk17sQ!$kJ%!$j&$!$h:$zQ4yQ4|Q4}Q50Q51Q53Q54Q56Q!$dw~!$dwD!#@+2]O2O3S7v!#@%Zv!%H}&A!$c[/!#@1Xm!#@1,r!#@16!$cA&!}S-!}__!#@'5O4!s$,!sJ$Z!s+$Y!s+$X!s+$Wi2[2L!sD%[i2\2L!#3E$\i2]2L!$H|$]i2^2L!$dS$^!%8',qfoO3ei2_2C6!t?$_i2`2C5!s2$!$w}%n20010!s#$12!s/&!sF$Gi2a2C4!s2$a!sR+1!sR;b2C!uQ%b!sREc2C!#Ne$c!sREd2C!#XE$d!sR=Q3<Q3>Q3CQ!%Ie-2A5S7wg02B[S7xQ2Ig02C;S7yQ3zQ1aO1O1!{m$IO1O3S7z!%'D$!se,DXS7{Q!s`'FCS7|Q42!s`6}!s`3G`S7~!s`+IJS80!tB$f!s`281!s`3JgS82!s`%Q!s[$g02LOS83!s`34O!%Gi+83!sX+g02N9!xm&!sY35!%Bh+!%N1'\O2fN!so&^Q7wQ!u}1_Q7{Q!uV1_Q7~Q!u/1_Q82Q!t`-_Q83Q!t=/!sO'`!su5`!su5`!su2`!su/!u2-`O2f0!sJ&b!t$5c!t$5c!t$2c!t$1!sM'd!s`5d!s`2d!s`,!t`-d!t`-f!sk5g!sk2g!sk/!sK'h!sK2h!sK'!t6-h!t6-j!sV2k!sV'S86!%3u+k!xJ5k!vQ'S87!s<0!u,%S88!s</!t3&S89Q86O2S8:O2S8;O2f@!t%%f=!#6Y,w!#?K/7w!#?K%7z!#?G+g02OTfo!#?I/d!%2j2!%2&18<f1O2S8=!#>i'8<Q2LQ3hO1S8>O2S8?O2S8@!vo%!sN11dQ14O1S8AO2S8BO2O2S8CQ4VQ8=Q8@!sT3!#=%+8AO1S8DO2S8E!#?g$8=Q8!#l&&8!#l&+!s=$!#?gL8?Q8E!#?gb8<!uz$aQ1PQ8<O2Q8>Q8D!#?XRhQ8!#?X&8!#?X28CQ1!$|g~!$|g48<O2S8F!#>cY8F!sm'!#>c0S8G!#>f'8G!#>fL8<!{3,!yM%Q8C!$`<13!zV%H!sh$!#>n$U!{r,!$yc-7w!tf%2O2!$y`787Q8;f@!}R%f9!tU,7{!|b1{!|b'}!|b0QQ!|b4!%<<712Q4KO1S8I!|p/!|t%J!uD%K!{v,JQ!%;x%!%MT$8LO2S8MO2S8N!|y&!sS01d!%eD&8O!|v%P!|v$KQ8N!sQ3!zR-!s\&1S8QO2S8R!|{&KQ8K!|{'K!|{,KQ8K!|{NMQ8R!|{dJ!v%$!|6%JO2Q8LQ8Q!|{S!ve%!ue'!su&!vQ+O<S8S!}5/!sz%!}5~!}54JO2S8T!}5[T!%,\,!xs&U!}=0V!}=,V!}=NJ!}=-!yl$Q8P!#H}/!}59{!}51{!w0-!}:<8Q8:f@!#;P$f5!tR,7~!}:1~!}:&81!}:0SK!#:vB!s%%!%F/$!}21!#ml$8!#l~+8W!}2$iO1S8YO2S8ZO2S8[!},&!sN04:O2S8\!}$%]!}$$XQ8[!sL2!zL/:O1S8^O2S8_!|{&XQ8!#n+&8!#n++!s=$!|{NZQ8_!|{dW!ur$!|{%WO2Q8YQ8^!|{Si!$]H$O<S8`!|d/]Q!|d~!|d8WO2S8a!|d[aQ6!#:k0b!|T,b!|TN!#k^,!y@%Q8]!|TF~!|T1~!z&$!|O=9Q86f@!#Dc$f1!tM-2!|O082!|O'4!|O0UG!|O@!%o01!#:u2!%P'1!|r5c!|r%d!{|,cQ!|j%eO2S8f!|j&!sF0!|j%g!|j%h!|j$dQ8f!sL2!|Z%i!|Z&dQ8d!|Z'd!|Z,dQ8d!|ZNeQ8i!|ZdcQ8c!|Z'c!|Z+!{y1h!{y~!{y9cO2S8j!{y[j!{y3k!{y,k!{yNc!{y-!xO$Q8h!{yE82!{y082!{y=f@!#NR$f!$o&,8!&6j/Q83!{p'5!{p0WB!{pC!{[%!#CM6l!{M%m!tr,l!{M&nO2S8!$_V%!sF1!{M%p!{M%q!{M$mQ8o!sL2!{M%r!{M&mQ8m!{M'm!{M,mQ8m!{MNnQ8r!{MdlQ8!%Of&8l!{M:q!{M~!{M9lO2S8s!{M[s!{M3t!{M,t!{MNl!{M-!xO$Q8q!{MF3!{M13!{M=!s$'i2e2G!#bB$ei2f2G!#az$f!#bNDg2G!sz%g!sREh2G!#az$h!#azDi2G!#az$i!#azA?Q3BQ1x!&Do5x!&Do1_!&Do'fMf2!%Xs$Q!#^P+g02Y?S8uf`f!|Y$v!#`b-Q1ig02Z\S8w!&nY$2\<S8xQ19g02\f!#`M+2S8y!%dy$!se-vf`g02^BS8z!$5N%!sD'7y!#ag$_aS8{!&oL$O1Q7zO3!s$$4!xA$!x~$31!xw$g02a!#XW%|!u0&a!|}$iQ8ufbf4O2S8}g02baS8~O2Q49g02dBS90f1O2S91O2g02edS92fbg02gLS93!s0$i1S94f4!sq$~Q9!sT$5!yO%!&2Y&i2j1k!z:$j!vU'!sU$v!%g>2!%f~/HQ3NO1O1S96!#5I397O2!#eM'jNQ3mg02kkQ3m!$81$!#d:'98!#a&2`Q8uf!&Ev$99!ws2Q8wf2O1Q!wS8aQ8zf2!wN5Q8{!&GV%!wI6!w5+b!w5,cf5O2S9:Q!w0$91O2Q92fcQ93fcQ94f5Q!v_3!vZ0`Q1iQ99Q!uz$!uV%g02mNS9;!&+&,f4f3O5!#de,9:!uc64!uc;cQ8zf4!uc94!ucDe!uc,ff8O2!u`1fQ93ffQ94f8!u`Ac!sj&df6O2S9<!ui/!tA3f!tA,gf9O2S9=!tD1gQ93fgQ94f9!tDAd!sm&ef7O2S9>!tD,Q!w$,ffdf8f7O!#>%%!tU+h!tU,if;O2S9?!tU1iQ93fiQ94f;!tUAg!sm&hf:O2!tR-!#fh'gQ9?!xA6:!xA;iQ8zf:!xA9:!xA2S9@!xD5i!uR,kf=O2S9A!uR,S9BQ92fkQ93fkQ94f=!uU+S9C!uX1S9D!u[/9?!uU$S9E!uX$S9FO2f<!s=$@!#TC-8ufjf<O2S9Gf0O2S9H!#B4'9G!#^c&!v-4;!v-;jQ8z!'2K$!v-5;!{I31!#C1,o7S9Ifkf1f=f<f;!#C:+9A!#6'$J!#<4'9AQ2LQ3lO1S9KO2S9LO2S9M!z}%!sN11dQ4rO1S9N!vT'OQ4VQ9JQ9M!sQ3!#AE+9NO1S9PO2S9QO2Q4[Q9JO1S9R!#BjG9LQ9Q!#Bjb9A!u]$aQ1PQ9AO2S9SQ9KQ9P!#TpRlQ9!%q;&!u{$!#hj-9O!sk'!#CV1!&JS\!#BvA2sQ39!#Bk%S9T!$%5A9!#CN+2u!#D=%!u;$3S9UO!$$M3!tb:!t5X1f!#it09V!$4bGD!w_'BQ1g!&K1$S9W!y}'f0!u5$S9X!#<+&1g!&KC$S9YQ1`f2!$;^$!tK$!s<$Z!$4x3Df0f3Q8ufmf?O2S9[f1O3S9\!#ES,EO!$$=$G!s+$!#VS%9DQ9FQ1PQ8|f>Q9BQ9Cf3!#CV$!u#+!#49+lf>O2S9]!t~$Q!&,n$3!{j$^!t}%_O2S9`!#NC/9`!}M$nO1S9a!u7%Q9Ifmf1f?f>f=!$4{/1iQ9[!t++9^!'BG$S9b!vQ%c!}P,bQ9aO2S9dO2S9e!~C&!sF1^!vM'f!~;$cQ9e!sI2!~;/^O1S9gO2S9h!~;&cO1!~8IdQ9h!~8dbQ9b!}H'bO2Q9aQ9g!~5SnQ9^!sk'^!~53f!sn,7xQ2eg0313S9ig031_S9jQ1Pg032HS9kQ1PQ3hO2S9lQ!s?'31S9m!s1&Z!t0'S9nQ!sU&fO2S9oO3!s6'!w`$pO3O3g034CS9q!#Dv%eQ9i!s|%!sQ'!w=$r!s:'m!s+$!s~+!#p/%2S9sO3Q!sx%Q!ss$!#4N%!s7$!#4R'4!s[$5f1!&XP%3O2S9tO4S9u!$6K|9UQ!%WI-!v8%v!&X5%!&O>&2S9w!#>/$x!#5H/!#46L9xQ9v!$6a6!#75nrQ2sQ9w!tkH9wQ5:!#nY+!#ah'4q!#J]+yO2!u#59VO8!#69Hi2k4__x!#Qy$!y$$1!#6J+!}~$XQ!#3~$z!#S[/9z!~`+Q1BQ2PQ1`f3Q!t]$!#6c&2!y4%{!sA%1if2!#6c'!#6`'!#6f1!s+$kf0f5!#6n$ofAO2f1f4O5!#6j<!t~01iQ9]!#CS$49Q90!#68$|O2S9}!#BJ$~!#6;+}Q!#63'1Mf!$Ci$:!te/7!%AV&!s\1!#C$2vflg034oQ93flQ94f>Q!#PS%|!#5|%:!#RU0!s[,6NQ!sB<7m!sB3!#S5%39K!s@%1!s@4:k!s@3!$6R%3<!sZ-!#Pe'!s$-!#DG'Q!uyM92flQ:!tp$!sd;O4i2l2Hk!wr$l!s+$jf<Q9EQ98!#b<-!#Fz$97O2S:!#k90:!#k9&98!t5-!#F78!#E,$!sl%!$$p$:4!zs+:3!$c4$:5O2S:!'>|%!sF14!#>D&:7Q4VQ:4Q:6!sI27=O2S:8!#:e$:4!#:eI:5Q:!%`Oc:3Q:3!#9x%:3O2!$X7,!#:#':!{v%!#E6~!#E6-!#DX27O2O3S:9!#7&Y:9!$_p9!#D:V!#D+%!x{$:!#4m/::!xX+Q!#Cv6Q!#Cb@!#ai$m2A!#66$mi2n2A!#`i$n!#`iDo2A!#`i$o!sR'1!sR6212!sX%!#c3$6i2p2a!|T%pQ3?eQ3<Q3@Q3AQ1x!&}N5x!&}N1_!&}N'fI!#a3'21Q1=!s%$!#\B+!#\9/vfag03>2S:;!#[w2|!'GL$!#]6':<!#Y6$N!#@S$?QS:=Q8xQ1!$3R%dQ96O1S:>O2S:?g03?oS:@!s|$3O2i2q2w8!uT$qO2!tg6aQ8}!tg0bQ:;!'Np$O1Q!tK/Q:?Q:@!sA$3!$p%%qg03ATS:A!#\>'4f0!t,0cQ9<!t,0dQ:;!'OP%!t,85!t,%!sh,dQ9>!sh0eQ:;f6!vS3!#6|2!s|+!vK'1O2Q:>O2Q:@!sd$3Q:A!#ZC'4!$BJ,9=!t=0gQ:;f8!t=33!t=C4!t=-9O1O3g03C>!wD3hQ9G!t<0jQ:;!#Vq&S:B!v@7;!wG/f5!#[5;vfiQ:;!#Zn2|f5!u11S:C!u455!u4-:O1O3!#Yd$:Cf!#}X&!#YQ<:B!t:,6!vE2!#Xs,3CX!#9_3!#Xf4jO1S:DO2S:EO2S:F!#Xf93HQ14O1O1S:G!#9_&H!#Xk%:F!#Xk<:GO1S:IO2S:JO2Q!#XcI:EQ:J!#Xch9SQ:DQ:I!#MIRjQ:G!#:O&G!#MI1:HQ!#:Hq!#VtW!tf$!#Vt,:K!#9k':K!#9kR!#Vv/!xR'!s?$!#Vj-!s?'!#9oSf0!#9q$r3H!#6+%ri2s1!$jr$s!#t0B!}A&!#:?512L!#9k'i2t2Hb!sR$t!s+$!t7%9Q3@e!'@hC1!'7S11NQ27Q28!#5N$9O3fI!'5x$!xp$1Bg03EUS:L!#9r$1bf2O!'_[&!#E&$4!vz,3!#=V&!sE$!$0M'Q1Ng03FoS:Mg03HQS:Ng03J3S:O!#k6$f!}~%KVS:Pf1O1O!'dy$3M8S:Q!#jF'1bf6O1f3!#SM$1=Q42!t[$2dQ1=O1S:RO3S:S!#gs%gQ1a!'/w$!xC$dQ1eO1S:!&<6$:U!#LP0i2u1v!xN$ui2v1o!s1$v!#EU%!uq$a!'bN't!uh8!$`:$1NQ:MQ:NQ:O!#lB$!tP$!uK-Q!uF%!#ns$bf7!uF&!u+$!tc3!t^%!tY%g03NUfcfaf5f4O4f0!te&c!'da'r!wO=8!wO-!tn,hf:!tn<!#mq$bf:!tnKQ3<!t`&d!uN&!tJ&7!#6J$V!tl=9!tl'S:W!to0if;!to2S:X!tr5;!tr%S:Y!veHP@!wG$!tv,:Vf1fLO!#Hc&:WQ:X!'=j$!{j+!t@&iQ!t2/!s>,j!tX&<O1f4!z\/3O1Q:R!#td&!#T1&:!&K;'!se1=O1f5!se/4!se0!{8%4O2S:ZQ1`f4!so&O2f0!sp&l!sp&>O1f6!sp/5!sp66!|&%6!t^'3<!sl&m!sl&@O1f8O2S:[!so,7!so&S:\!sr/7!sr%7!sr&f1!sq&nQ:[Q!sQ0!t&&AO1f9O2S:!'0T&gQ1iQ:]Q!%6{'!tA+8!u2'!&i&+Q3ag03QfS:^f0!sV39!tq+_!{Z'1>g03R>S:`Q1Kfqg03SVS:!$#|&1bfCO1f;O2S:b!%7_+!#BH$TmS:c!t-0:!t-&f1O3O3!yz-KO2!um&o!s}&BO1f:O2Q:_!#FM$!uw$:b!ui/!sO%DO1f<O2!ut6;!ut8Q!uo7<!sQ+S:d!uo'Q!uj%tQ!ue/FO1f>O2S:e!ue0Q!u`2=!vh+f!uc8!u;2EO1f=!u;%:d!t|;:f!w[,!tj&u!tj0GO1f?O2S:g!tj@>!tj+h!tj5!wM&sQ:eQ:f!wB+iQ!s{$!tX'h!vrF@!t5+iO2S:j!u12x!u10JO1fBO2S:k!u1@A!sz+l!u15g03UKfwfv!sz&IO1fAO2S:mQ:if:!%@E,u!sL%MfxO1Q:m!w=$jO1f_f]!#6f%1gQ:kf0O2S:n!#H2':kQ8LO!#Ga&WIfzf1fLfKfBfJfI!#nL0bfKO1fCO2S:o!#ZI$p!#F}':o!sn$S:qO2S:rO2S:sQ1BQ!sI1!$Sv+:tO2S:uO2S:vQ4VQ:pQ:r!s+$uQ4[Q:pO1S:w!#G\HqQ:t!#ZHcoQ:o!#Fw&oO2S:xQ8!$[6'Q!$X=/:v!v6$!{R-LO1fDO2S:y!u|&z!%6[$:{!z$'y!ur/|!sD&}!%/l@:zQ:|!uOdyQ:y!uO'yO2S:~!uO3!%/|,f4O4Q:}!$|~-f1Q2bO1!$}&%!s%+7!#ny1!#p$%Q9o!#nS/!sM3!#o='s!#nzJ!'HM,4O2f2Q!'HE'f1Q9tO4!#^d~!'H%&4O2S;0O3S;1!#^gY;1Q!$\R/!#nk|;0!tkH;0Q5:!#o@+!#~as9w!ud-!#oE&!'Qk&}Q2~!%#5%!#Nc;!s+$ki2w4__x!$B~$wQ!{k0!#aj'f3O2S;!$L\0;2!$_,0Q1BQ!#Aa%!#|6$Q1BQ!#oS-f!$xZ%!#D\3!#oR/!s+$wf0fI!#F/%QO1O1f7Q1bfQO1f5fGO!&fm$@i2x!&f}$!%%D$x!s+$A!s2-W!s+$UQ4IQ:sQ!#5_1!#6X-QO2S;3O2Q!#5iL;3!#5ih!#5^$8Q!#5Y6:{Q!#4rE!#5U$8QO2!#4zh!#4o$!t`&!%Cv,!#4j5!%2j+!s%%!#W_2!#{K~9wQ2uO3S;4!#38Z4!#38:!~b@ug03YFg03Ym!sx&!}@/!#XmG!}0%!wh-!|w'2f0O2S;5!|w15!|w3NQ1Pf1g03ZPS;6!#yN$!#@f/!#y41!|J'7fI!'UI1!|B=!t3%CQ;6f1!#@%%O2O3Q5GQ1Pf!#[$$!#PL,|fNO!#tT$:PfDO1O3i2y1z!u`$yfAQ;6f2!#=`%!sN$!}y%GO9!sH$!$PN%!v&&!#Au0!#Dp+l!#Dp$!uz%Mfzf!'hF1ef5f1O<O6i2z2_!'W?$zi2{2B!#mu${!#mu>!#[V'V!#no>212Gf0O4i2|2Hv!sV$|i2}2B!#[`$}!#\`11!sb27i2~2Hc!sR$~i302HopB013!tN%u!s+$vO4i312HB!s@$1i323HWr!s3$2!ti=i332!&u&$3!#q:$li342H!s^%!#8'$!t3%1Q3Ae!$TW,352TC!s^$5i362W!u{$36i372WA!s2$7!vUCi382DJ!sR$8!sRE92WR!sR$9!sRE:4Hres!sT$:!w]Ci3;2HW!sR$;i3<2WM!s2$<i3=2MU!s2$=i3>2S!y/$3>i3?2G!tX%?!#a_Bi3@2A!sR%@!sREA2GL!sR$A!sREB2CX!sR$B!sREC2WF!sR$C!sRED1!v%%Di3E2m'!s2$E!sC$Ni3F2s!zn$3Fi3G<CEIL_RANGE__!xw$Go").
Qed.

Lemma rmrep_put_meta_frame : forall st m m' g mr',
  rmrep st m -> meta_slot st g ->
  munch [(conc st g, conc st g + META_SIZE)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (conc st g) (meta_cells st mr') ->
  rmrep (put_meta g mr' st) m'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m m' g mr' MR (a & ar & k & Ha & Hk & Eg) MU WM CH.
  pose proof MR as (WF & CX & GL & AR & GR & SH).
  destruct (rarea_conc st a ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  assert (HG : conc st g = conc st a + (AREA_HDR + META_SIZE * k)) by (rewrite Eg, conc_aadd by (rewrite Hra; eauto); reflexivity).
  unfold AREA_HDR, META_SIZE, NSLOTS in *.
  pose proof WF as (Hres & WR & DJ & WA & WG).
  destruct (WR (fst a) ra Hra) as (_ & _ & _ & _ & RFa). destruct (rreserved_disjoint _ _ RFa) as [_ DRa].
  pose proof (round_up_pg_ge (r_len ra)) as RU.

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

Lemma rmeta_slot_bounds : forall st m g, rmrep st m -> meta_slot st g ->
  0 < conc st g /\ conc st g + 40 <= alloc_ceiling /\ (conc st g + 40 <= 0x10000 \/ 0x60000 <= conc st g) /\ conc st g mod 4 = 0
  /\ conc st g mod 4096 >= 24.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m g MR (a & ar & k & Ha & Hk & Eg). pose proof MR as (WF & _). pose proof WF as (_ & WR & _).
  destruct (rarea_conc st a ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC).
  destruct (WR (fst a) ra Hra) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [D1 D2].
  assert (HG : conc st g = conc st a + (AREA_HDR + META_SIZE * k)) by (rewrite Eg, conc_aadd by (rewrite Hra; eauto); reflexivity).
  unfold AREA_HDR, META_SIZE, NSLOTS, OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. pose proof (round_up_pg_ge (r_len ra)).
  rewrite HG, Ca. repeat split; first [lia | Z.div_mod_to_equations; nia].
Qed.

Lemma rgroup_bounds : forall st m b gh, rmrep st m -> (s_groups st) !! b = Some gh ->
  0 <= conc st b /\ conc st b + 16 <= alloc_ceiling /\ (conc st b + 16 <= 0x10000 \/ 0x60000 <= conc st b) /\ conc st b mod 16 = 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m b gh MR Hb. pose proof MR as (WF & _). pose proof WF as (_ & WR & _).
  destruct (rgroup_conc st b gh WF Hb) as (r & Hr & Cb & Kr & Sb0 & Sb1 & SbA & RB0 & RBC).
  destruct (WR (fst b) r Hr) as (_ & RAL & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [D1 D2].
  unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. pose proof (round_up_pg_ge (r_len r)).
  rewrite Cb. repeat split; try lia. all: apply base16_mod; assumption.
Qed.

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
Proof. ltac2:(KReplay.run1z (kr_t_RMallocKit_B ()) [] "#%Jap%1p%2p%3p%4p%5p'2g0000p,4CE__O1g001]!s4/c[S10g016:S11g00HHS12p,2m'g01QiS13g01SMS14p,4RN__p,3st'O2S15O4S16g00;1S17g00MDS18g007RS19g014]S1:O1Q15Q!se-2stO2S1;O3S1<g00N>S1=Q1=g03ZmS1>g00M^S1?Q!s<$O2S1@g03[DS1A!s9%f1f0O4S1Bp,1WO3S1CQ10g00[=S1Dg00]7S1EQ13g00Z_S1Fg005fS1GQ!s%'g01VWS1H!s1$06KS1IO1O1S1JO1!s$'S1KO2S1Lf2O2Q1Df1Q13O2S1MO2S1NpB1000i202hipB1120i212lo!s2$1S1OO2S1PO2!tg$1U<S1QQ!vu&Q1Lg01W<S1R!vi&1O4S1SQ17Q18Q19g004eS1Tg005HS1UQ!u0-!s%'!t~&VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]Q!t6,!s1$2stO1O3S1^!vl%Q!v]$Q1DQ!vS$Q1F!t91H!s+'H!tE&O1S1_!vG/`O1S1aO2S1b!vL-LO2S1cO2S1d!vL%!vF%!v@'eO2S1f!v@$Q!v;/bg01XaS1g!v;/h!v;']Q!s?,!s1$!uD+i!uDRG!uG,S1jO1S1k!uJ,!s<%lO2S1m!uI-bO2S1nO2S1o!uI7pO2S1q!xc'ZES1r!uN,mg01[_S1s!uN/t!xc+Q1TQ1UQ1W!tI%uO1S1vQ!sT,!s1$!uc+w!ucLHQ!uN5xO2S1y!uN-mO2S1zO2S1{!uN7|O2S1}!wq&!uI-yg01]GS1~!uI-20!uI'vQ!s?,!s1$!u4'21!wqO_!u4222O2S23!u4-yO2S24O2S25!u4626O2S27!u4&1!u4+23g01^mS28!u4/9!wW-:O1Q!sD,!s1$!u9+:!u9@`!tx%;O2S2<!tx,23O2S2=O2S2>!tx7?O2S2@O2p,2MRg009LS2A!#7R%!#6<-p,1mO4Q17g00;L!sG+!#6V$2B!s?%=7S2C!s\43S2D!sF%>`!sC+!xn$2E!s>%@M!s[7F!sC%B8!s<,2S2Gg00Cd!s90HO2S2IO2S2JO2S2KO2S2LQ!u=53st'!wO$O4S2Mf0Q2BQ2LQ17Q2DQ2KQ!s:%D!wU$!w{%1m!w$$;O4S2N!s>$Q!s>+L!#50,4S2O!sE2b!#31,4S2P!sE$r!sE+m!|k-4S2Q!sE2y!z|-4S2R!t_-23!y,-4S2SO2S2TO2S2UO2S2VO2S2W!uE%!x_%S2Xf0Q2NQ2W!ub$OQ2VQ!s:%!s1$17Q2PQ2U!s:&!s1$17Q2QQ2T!s:&!s1$17Q2RQ2S!s:&!s1%K!s=$EQ2J!v]&!s1$17Q2FQ2I!s:&!s1$17Q2GQ2H!s:&GQ2Hg01QNS2YQ16!uv$!#:-$!#6w$t!sW$0Q29O2S2ZO2S2[O2S2\!|d&6Q1PQ16f^Q16f0i221HpB0122f0O1!sB$7Q1<Q1O!sF$Q1<g01`YS2]!|v+1;!s1,O!}]/13f1O4!#<]&31l!t#$3Q1Og01;ZS2^p,1m!sR'Q1;fTg03[dS2_Q13g017XS2`g0188S2aQ1;!}Q%bg03]gS2c!}u02bO2S2dQ13!}i$Q2<!s1$O2!~L32d!~4%MO2!~#7e!sV+f3f2f1f0O3S2fQ1N!t='Lf!t1%f2!t;&!tT/`g01c1S2gQ!s%~!s%~!s%Yg01bRS2h!wg%iO1S2jO1S2!#:]1!#8Y-l!sA;!sI,m!sIEn!sIC!s$CS2oO1S2pO2S2qf4!xG%3!#D^$2rO2f!xb'4O2g02>OS2s!y_'qf5O2S2tQ1Df4!sY&uO2S2v!yA,!sH$wQ!s>%xg03^AS2yQ2tQ2uQ!s?$g026XS2z!z6'DQ1=f0i241x!|>$4!s9%Q1=g027=S2{Q1D!zV$2S2|O1i251y!sP$5!sV%S2}Q2qQ1Lg027[S2~!t$'!s%/E!t4$!t/'!s19E!tE'1APS30!tP%8AS31!t^+8dS32Q1E!t^%O4O2i261m!sh$6i271n!s1$7S33!~A$3Q!sn$!|G%2pQ1Kg029HS34g01a7S35!tr,2`Q2`!tj:35!so&2`f0O1O2!uq&36Q2oQ1K!t5'KO2O<S37OBf5f!sZ&!wZ$38O<Q2{Q2uO1O6S39p-0!ue+C1S3:g01CQS3;O1Q19Q3;O1g01OLS3<!sK%D=S3=Q1=f2O2S3>f!sE$jS3?Q1=O1O4S3@g01D[S3A!s8$g01E9S3Bg01E]S3C!s;'FHS3Dg01FgS3EQ3Eg01GGS3Fg01HKS3GQ!sQ&Q3DQ!sG$Q!sB%oS3H!tX%PHS3I!s1%JdS3J!u>$IO2S3Kg01IZS3L!v''S3MO3S3Ng01J=S3OQ!sT&!#K]%2S3PO4g01KGS3QO7S3Rg01LKS3SQ3EO1g03^iS3T!tb7Q!sR$Kg!sB7f4O6S3UO7O8g01Lm!sJ,FO2S3Vg01MOf0f2Q30g00`^S3Wg00bbS3XO2Q18Q3Wg01NAf0f2O2Q3XO3dg01Nm!um$0XBS3Yf1O3O4S3Zi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!yY$;i2<4__x!yg%<i2=4__p!sB%=!y:+!#8?$f0!vr&[f1!#8V,f1!s=&\f2O2f3!#9^/;!s+$<!s+$=f0Q1Df5!{t$f6!#;v%i2>7__arith!tn$>O4!#=#,2rQ2sQ2vQ2xQ!zs-Q3:Q!zi/Q!zd$Q!zK&f1Q3>O4S3]Q!zK&Q3B!x29!z,8Q!z$$!yB'H!yB+^Q3OQ3KO4Q!yC%_Q!y>&Q!y9;UQ3_O7O8Q3VQ3Z!wg%!w[%!wR%!wJ%!wB%!w:32|Q10f3Q1Df2f1O2!vvBQ1Lf6O2!v}$!#?n$!vk3n2001000010211000!s'$i2?1o!sS$?i2@3Hi!#4q$@!s+$!#4-$1Q2eeO3!w;5!w5%!w',!vl@!}K$3YO2S3`!vg$!}\%!#Tq=!s2/!s;/J!#;-E3aO2S3b!wr&!wF;Q1DQ3YQ3aO2f0!vP%!s9&13O2eQ2s!#@z%3aQ2pO2S3cg01;!u,+!#TB$3d!s6$ZO1S3eO2S3f!#Br$!s^%!|'%gQ3fO2S3hQ!#;A2!#8<&DQ2}Q3cQ3gQ!#:b^33Q3a!s%$!y_$3a!#9p&Q37OBQ3f!s%$!sB%!t`$iO<g01?hQ3dQ!u5%jg00WfS3k!v:$dO2S3l!vH'eO2Q!s?&f!zP'S3m!s/'n!sN'!s\$og01@PS3pg01@l!t/%f1O3pB0!z8$A2Ha!u0$AS3qQ3oQ3p!sf'f!{U0AS3rf1Q30g01Ajg01BP!t4'O2Q3leO1S3sQ3m!zbbI!s+$bQ!#9,$tQ3Og01Pk!z~-dO2Q1[O3S3u!yrC3h!yj'i2B6__sat1!s6$Bi2C!s6%!sF%C!s<%O4!z'-bO2!u{$e!y/$d!s2%O5p,2WMO7i2D2HD!vY$DQ15f0O6!~F&1f0O2!~H+0012!s/&!~f600!sC%!~f$Q2YQ1SQ2\Q10Q1SQ1fQ1Sf]Q1Sf!sb-!s=$7Q1^Q1e!sA$Q1^Q2]Q!#`J%2stO1!s3$e!#^h/L!#M0+!sr$3Q1eg02;TS3v!#M',!#Rz,fPQ2]Q35Q2nQ35g03_MS3w!sR/g020jS3x!}2$WO1S3y!#AU'S3z!#5P%7Q2_Q1LQ3xQ!sF$Q2nO1S3{O2S3|Q!#Mk/LQ3|O2S3}!#Mk/L!#Mk63}!#Mk$c!#Mk73!}u+CQ2fQ1d!t3'b!#Ma,L!#<1'3}!#HW,LO2S40!#HW'b!sA$!#HR'3}f5O2S41!#HR%!sT$2O2S43!u?1!ud$!#6Z/j!#5q'44O2S4!sn$6!su%7Q!sk%8Q2yQ41Q42Q!s:$!#4ZA}Q46!#4Zb1L!t~$!#;;$LO2Q3|Q45!s|93x!s|E!sJ$!sS$!#59$!#`O&32Q3x!#I,+!sT$!|B%7Q3y!s%$!sW%yO2Q3{Q44Q34Q!#HnK6Q2n!sZ$!sk$44O2O<OBS49!#HX&!#HN%42O1O6S4:!#@Y=@!#@D`!#4r$K!#<N&aO2S4;O3S4<Q3OQ3P!#4e'!#@JA!t3FNg02=lQ!#5t+!v[$L!uy+3S4=O3!tE2U!#AGZ!#E['!uI$>!#E[/Q3\Q45O2!#EYKL!#EY,!#Aa4Q40Q2sQ43Q48Q!ws@!#E9a!#E%$N!#E%&4?!#E%E4?!v`]f1Q3[!vV$!#E0%Q3\!#E1D46!#E1W!sN$?!sL$!#D}03~!#D}d!#Dr$t!#CgIg!#Cg4L!#Cg0g!#8L$4@!#AM$4A!s?,!#6&$B!s?&C!#5l@4@Q4B!#CHcg!s%$!#4@$g!#5l'49!#CH+iO<Q3jQ3nQ3qQ3rQ!#A5ltQ!}l+!#@rC4C!vu'!s+$B!s+$!#@^+4Ae!#:U$!#@N&g01aVS4DQ1\!#i~,2g03a5!#m40O6!#@z%!v7$D!#xi,!#@|51!#@|?1!#@|9hQ2[Q10Q1hQ1qQ1hf\Q1h!#@|0qQ17Q1iQ1p!sA$Q1i!#@|&g!#@|-p!#xf0!#@|4pQ!#@w/!#lT,fL!#@w-Q!#@r/bQ!#@V1bQ!#@C2b!zu&E!#@C/b!#@C64E!#@C$n!#@C74F!sV,2fQ1o!t3'm!#@C,b!#6q'4E!#@C,bO2S4G!#@C'm!#@C04E!#?L$H!#@C%!sT$IO2S4J!u?0!|u%K!sS%LQ!sI%MQ2yQ4HQ4IQ!s:$!}3BEQ4K!#?ycb!vu$!#63$b!}30!#=b0I!#=b$N!#=b~!#=b/lO2S4OO3S4P!#=br4<Q!#=Bw!u%$Q!#=B0!#[z$aO2S4R!#=LPb!#=LAGQ2sQ4JQ4MQ!w]@!#=Lf4<!#=L'S!#=LFS!#=L_4>!#=L/4R!#=LEK!#=Lp4F!#=Lj!#Sm&!#En$T!#=ZH!#YD%!yM$U!#=e4b!#=e/4U!#5n%V!#=L%W!s?,!#3n$X!s?&Y!#3XAVQ4X!#3Xb4U!t_$!#J:$U!#=e~!#=e44T!#=eNY!#=e@We!#7w$!#=e&Q!#=`%g!#=`-bc!#=`Ag!#=`stQ2ZQ10Q1tQ1}Q1tf[Q1t!#=`0}Q17Q1wQ1|!sA$Q1wQ2]Q!$4#%!#=`%v!sD$!$4x-!#=`4|g02?:S4Z!#=>,!$&t,fH!#=e&m!#=e3m!#WF&!#=i-mQ2`Q2mO1S4[!#=q0mQ4[O2S4\!#=q/m!#=q7\!#=q$z!#=q8]!sV,2fQ1{!t3'y!#=q,m!#=q+\!#=q,mO2S4^!#=q'y!#=q1\!#=D$_!#=q%!sT$`O2S4a!u?01FQ1YO1S4bO2S4c!s[%dQ!sQ%eQ2yQ4_Q4`Q!s:$!}GB\Q4c!#=ycmQ1m!#=y&mO2Q4[Q4b!#UHRm!sZ$!~4%bO2O<S4f!#>b2`!#>b$g!#>b~!#>b/xO2S4hO3S4i!#>bsP!#U3&!x5$j!#>mu!u4$k!#>m6lO2S4l!tI$!#>mKm!#>mA^Q2sQ4aQ4eQ!wh@!#>mg!vE'S4m!#>mFm!#>m`Q!#>m0l!#>mEc!#>mq]!#>msOO3S4n!#>mO!yM$o!#>m4m!#>m0o!#6j%p!#>T%q!s?-!{S$r!s?&s!#4LApQ4r!#>mcoQ4o!#3_&o!#4L'4f!#>m~!#>m&nQ!~7+!#>mDs!#>m@q!#>m$\!#>m/u!$?i,2g03dP!#>mAs!#>mr20Q29Q10!s/$7Q20fZQ20!#>m/27Q17Q21Q26!sA$!s1$]!$I`&!#>m'26!$JD0!#>m326Q!#>h/!$B?,fD!#>h<y!#>h6yQ!#>`2y!zt&t!#>`/y!#>`7tf2O2Q24!#>`8u!sV,2fQ25!s\&23!#>`,y!#>`+t!#>`,yO2S4v!#>`&23!#>`1t!#>'$w!#>`%!sT$xO2S4y!u?1!|t$z!sS%{Q!sI%|Q2yQ4wQ4xQ!s:$!}2BtQ4z!#>XcyQ1!#lz&!uh$!}2,!#=o0x!#=o$}!#=o~!#=o-22O2S4~O3S50!#=osiQ!#=dv!u%$51!#=d6xO2S52!#=dPy!#=dAvQ2sQ4yQ4|Q!w]@!#=dgi!#=d&53!#=dE53!#=d`k!#=d/52!#=dEz!#=dqu!#=dshO3S54!#=dO!yM$5!#=d4y!#=d/55!#5n$56!#=K$57!s?-bO2S58!s?&9!#3X@56Q58!#3Xb55Q5!$B]&55!#=d~!#=d454!#=dM59!#=d?57!#=d$t!#=d2~!#=d-fA!#=dA~!#=do10Q29Q2@Q29fYQ29!#=[0@Q17Q2:Q2?!sA$!s1$!$T7+!$Wu'!s8,?!$^u0!#=e4?Q!$T4-!$Xb-fCQ2_!s8$`Q2a!$Xz,1O1S5:!#=O/23Q5:O2S5;!#=O-2!$T-75;!#=O$=!#=O75<!sV,2fQ2>!#=O&<!#=O+2!$S|/!tp&lO1S5=O2S5>!#=b+23O2S5?!#=b'<!#=b05>f5O2S5@!#=b$!sT%AO2S5B!t-01FQ1XO1S5CO2S5D!s[%EQ!sQ%FQ2yQ5@Q5AQ!s:$!}8B>Q5D!}8c2!s%$!}8%!v'$5=Q5C!#UDRl!sZ$!}}%CO2O<S5G!#>S15AO1O6S5H!#>S~!#>S/;O2S5I!#=Q3!#>Pc50!t0&!x2%J!#>[u;O2!#>X5!#>r$K!tF$!#>XJ23!#>X@5?Q2sQ5BQ5FQ!wb@!#>Xf50!#>X'L!#>XFL!#>X_51!#>X0K!#>XD5D!#>Xp5<!#>Xs~O3S5M!#>XN!yM%N!#>X32!$HU05NQ!#5K$OQ3!$H3+5N!{M&P!#>U%Q!#4CAOQ5P!#>UcNQ5N!#3V&N!#4C'5G!#>U~!#>U&MQ!~1+!#>UDQ!#>U?!va,:!$EI-5;!$EI1!us$D!$sl,!#>>fO4!s$'Q!$r`,!$q#+3S5ReQ5Rg03h0p,2st!sD'!#=Y%!$t-%3iop,1Wg02B[S5SQ1@Q!%&`&Q13Q2<O4Q3:Q1@O1S5TO3S5U!#T\,=g03kRS5VQ5Uf0O2!$sG$cBS5WQ1!#ER$3f1O2Q3kf1Q2<O2O2O1Q3pQ5Vp,1Wf2O2f0Q!sT/3!sT%3!sT/p,1WQ19!tT&Xg03m0Q1@Q5X!tx'>!u/$Bf2O3!sq,!$w:+!sq$S5Y!#?-6ZQ5Vf1f8O2i2E3WIN!s?$E!wG$3!t-2Q5TO3Q!sn7g03mRQ5VQ5Tf7O2e!se$E!s\$!%-b%Q5XQ!t;':O2!t4%!t-4SQ1@f4f3O3!t7:!t2$!sL$3f2O3f;!sq'!sQ-3f0!tB5=!tB@!xd+f5f4O!tO@2Y!ww+f4f>!wv%>f3!wu&5Vf2f>O2f0f4f3g03mnQ18!t104f3O4S5[Q5[O3!tW&5[!x'$3!xG%[O2!tO$!x:+!#C0+<!#DZ-!u[%SQ3;g0313S5\g031_S5]!z[%2HS5^Q1=Q2kO2Q!s<$Q!s7&iO2S5_!s4'gQ2hO1!tD%g034CS5`O2!t%%Q5\!sa1j!sr,!sg+h!u$&!s]$!#4X%!u9%!#4\&!$_O$!s+%!u}%O2f2!#4t&O4f1!s>&3O2O4!#=#Ag01GgS5a!#=CU!$`'$VO2S5bQ3!$_~,!#={F!#6E%bQ5IO3S5c!sa&!#BY-!t~:3nHS5d!t/8!u=W!u2&P!u2IPg02:mS5eQ!u%-O6!u'+!tgn3K!tgPQ5eQ3^!tb-O8!#ALHi2F4__x3!s4$Fi2G4__x!#@[$GQ!|,/!}`%3!#7F$Df2Q1Ef3Q2;!}f$2!~#+2!~#%!sE$4!sE+g03nlS5f!~f%!sS&2!#7L'f4!sj$!sF'!s+2!#Bd0F!s+$Gf0Q13f5f@f6f1f<O6!#<Q,2f!%2U'!#7x&4O3!$|N$Q2c!#3N27f6O4!s5,2f1O4S5g!#3Z+gf5O3f0O3O!vE%@i2H3hi'!s3$Hi2I3lo!s3%IO1O4!#6Z'!#4<%f>!#7p'i2J2I!%%#$Ji2K2W!s]%K!s+$!#D?%!#=d$i2L1pi2M1zn200112L01012112M12Mi2N1!$`H$Nf0p,3WIN!ux&3i2O2_!t1%Oi2P2H!$w}$P!$]0AP!s+$4g03oIp,1WQ5UO2ep,2MU!#W%%p,2ERp,2E!s0$Ap,2EGp,2ESp,3ERsf0O>i2Q3CX'!tW$Qi2R2S!tW%Ri2S2GR!s2$S!$^aBi2T2A!sR%T!sREU2GL!s2$U!sREV2C!#Ah$Vi2W2C!$z^$W!s^EX2C!{x%X!#BHBi2Y2C!y;%Y!sREZ2C!$XW$Z!sRE[2C!$rt$[!#CtC!uFD\2WF!s2$\!sR?2!sR$]2H!vR%]i2^2H!vR%^i2_2H!v2%_i2`2H!uj%`i2a2H!uJ%ai2b2H!u&%bi2c<CEIL_RANGE__!t+$co").
Qed.
End CTXFRAME.

Definition rntf_ret_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (st : mstate) (m : word -> option byte) (st' : mstate) (a0v a1v : word) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0v a1v a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ rpres_except (rfree_fp st lo (bv_unsigned sp)) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ rmrep st' m'.
End WithCeiling0.
