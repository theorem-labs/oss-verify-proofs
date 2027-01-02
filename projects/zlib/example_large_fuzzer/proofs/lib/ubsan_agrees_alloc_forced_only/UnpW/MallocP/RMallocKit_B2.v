(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Tac Image. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import SysStep SFModel. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import SrcO_zlib_example_large_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import F_malloc_free F_malloc_enframe.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Export MallocKit_B2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MallocP Require Import RMallocRep RMallocTree RMallocKit_B.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Spec Require Import Prog.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMallocKit_B2 () := KReplay.lz_vm "#$y<C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t?~lWin;!t?-I!t9r4Spec!t>&6mstate00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C:!v0rUnpW7!v0%P:R!s/%Rep5rmrep!t^25Logic3and!tW~!tW2;rregions_wf!tB~!tB09!us$_ctx!t@~!t@0=!t@%globals!vz~!vz2!tD$area!tB~!tB1<!u`&roup!tC~!tC8shadowI!~'=Z00C56Stdlib6ZArith6BinInt1Z2le!~e>Z01!s`>t!sB<3pow!s}@2!vB~cP<!vB&Kit_B8rrepfoot!~U82eq00!#8Jr3Lib3Mem2waC;!u^~=!u^/2<WithCeiling0@rgrp_!#3k$_addrC!#5K7notC4ELinuxProcessSemantics?!s<2>Riscv!sE+5wview!x5x3Lib5Image5psegsK!#96B2!#9X;4list00!sF=prod!xou!#=$-:s_reserved!~w~!~w2ef!tC+!~w>N00!#?r~6!z=%00C3!#?r$4base6lookupI!s:'gma!s'%00C!#@B%7n!tw%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%!xE~c9s!|l&!z]E1!tV~c6r_base!#71;6modulo!tQ~c5r_len!#8[<add!tM~c;round_up_pg!#7pv7!#6R%=!sD%c!s4%!#3Y<bool!#3Y~oc;ranges_freeK!tVA1!#;<8or!#Fjy!|+'!#4:'5lr_lo!#3m~4area!w7~!t1$ptr!#43'decidable;prod_!#4Q%!#4j2Z!#4j;>!s]$!#4m3!#53,Z!sD-!uM~7s!#GL$!#AP9x00C!yt;3fst!sC=snd!x`~c5rkin!#=M~!#6V$kindK!u=~!u=&3!|'~c4ghdr!vH~loc8s!#Lf%I!#6{u5Cells4cell!#Hvx4Step8rw_cells!#<5<of_natC!uY|:!tN$_size!u]|>!u]'_bound!#Kb~!#Kb@!tV+!sq$'!w<34Znat5Nat2Z9is_nonneg!wa<>pow_po!sN'!#4{74True!#Re=:pow!sf&K!#P5:1!#>1;:comparison!t2>7!sL%!#=H=list02I4!sg&9micromega:ZM!s1';!s|%!wu$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!sr76VarMap1t03!sD@!w67!sD,!w$75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!#E+<uni!t\?4kind!u~8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!z8F3Op203K!usA1!smI5!t_E3!#i,F!uOF!sIF7!x_<8B!va&!sH6!{n-CZ!sT$Checker_sound!sXA=!sX0!sR6!{D&4find!#I{~;!#8P,8!sW$_on!#6]73and01!#Xm~!#Xm-4RCTX!t;~!t;0?rctx_head!#?H%!#=su3Arr6u64arr!#O;~!#O;+7actives!t<~!t<-6usage!vX|5u8!vW~!vW1:unmap_seq!vZ~!vZ/8bounces!t=~!t=/>ctx_tail!{S~Arr<!{S%!#FE%!#\g;mul!#QZ;6length!tp{;!yk$!to&!#5I66eq_!#>/>3nat!#ZB~!#7E0>!~/&_!v4&!tE~!tE/=!~8%!tD~!tD7A!};,!tH~!tH7?!}D'!tF~!#u\8<!#u\&_ctx!#>R5;ZifyClasses7rew_iff!sMB9and_morph!sOB!{Q$!suD5mkrel!|:88iff_refl!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#SJ~!#SJ>>r!#5Y%!so$'!vU9!#3i$_r!#E}D5!u>~!u>@=r!#6#$!u=&!#Bs~!#Bs,6RMLOCKK!#]G~ll!$$ty!#<c32wz!vW~!vW0;RNEED_LOCKS!v\~!v\$4!v\~!v\/b8!v\~!v\0:RPAGE_SIZE!v[~!v[$!#Mc~!#Mc/8RGOT_SSP!vc~!vc2SSP_GUARD!#CCr1P3Rnd8rr_guard!#=4~!#=40>!#=4'mlock!tG~!tG2;!tG+nl!tD~!tD2=!tD+pgsz!#A;~!#A;:got!xL~!xL<!ym%!#rM~conc!#y%~7a_checkC!$J=?;bv_unsigned!}[y9rr_secret!#8t~!#8t,pw!#yd~6a_next!#wM~8a_nslots!u>~c6NSLOTS!u>~c8AREA_HDR!t3~c9META_SIZE!yu~!yu-:meta!#Y&x!uM/<get_!t9$re!#3,~c4aadd!#@r~ell05!wb~!wb-5zero!$NS~!$NS/9rarea_rep!#<~~!#<~:area!#v+?!#q;D!#xk%5!sOK7!#4>~6m_prev!t1~c6m!#7a~!s>$5m_mem!#=m~7m_avail!t2~c7m_freed!}l~!}l-9meta_wo!#BN~oc6g_meta!#hQ;4lan!tO~oc<g_!#f9$_id!$_~~!$_~/:rgroup_rep!$/T9x!#Q7~!#H-=ro!$Ntt!$Z+&5wr_at!$<[~7cellva!$It~loc9cell_rea!zW~oc:get!$b9%K!vQ~!vQ+1!xe{8bytes_at!|l~!|l0;r!vU%!|m%!#<33!$0z23!|w~!|w2?r!v&'!sc%!~A~!~A<known!$2$H!$0mE4!#y3<sub".
Open Scope Z_scope.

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
Lemma rimplT_guard {R} o t (c : bool) (k bail : Malloc.M R) s Q ms :
  (c = true -> rimplT o k s Q ms) -> rimplT o (guard t c k bail) s Q ms.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. unfold guard. destruct c; [apply H; reflexivity| apply rimplT_undef]. Qed.

Lemma rimplT_rd8 {R} o st q (k : Z -> Malloc.M R) s Q ms :
  rimplT o (k (rdv pans_mem o st q)) s Q ms -> rimplT o (rd8 st q k) s Q ms.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros H. unfold rd8. unfold rdv in H.
  destruct (cell_read (get_shadow st (fst q)) (snd q)) as [v|h]; [exact H|].
  apply rimplT_peek. rewrite peek_ok_pans. exact H.
Qed.

Lemma rimplT_rd16 {R} o st q (k : Z -> Malloc.M R) s Q ms :
  rimplT o (k (rdv pans_mem o st q + 256 * rdv pans_mem o st (aadd q 1))) s Q ms -> rimplT o (rd16 st q k) s Q ms.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. unfold rd16. apply rimplT_rd8, rimplT_rd8. exact H. Qed.

Lemma rimplT_rd32 {R} o st q (k : Z -> Malloc.M R) s Q ms :
  rimplT o (k (rdv pans_mem o st q + 256 * rdv pans_mem o st (aadd q 1)
             + 65536 * rdv pans_mem o st (aadd q 2) + 16777216 * rdv pans_mem o st (aadd q 3))) s Q ms ->
  rimplT o (rd32 st q k) s Q ms.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. unfold rd32. apply rimplT_rd8, rimplT_rd8, rimplT_rd8, rimplT_rd8. exact H. Qed.

(* [comment removed for export] *)
Lemma rimplT_if {R} o (c : bool) (t1 t2 : Malloc.M R) s Q ms :
  (c = true -> rimplT o t1 s Q ms) -> (c = false -> rimplT o t2 s Q ms) -> rimplT o (if c then t1 else t2) s Q ms.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H1 H2. destruct c; auto. Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma rrdv_cur : forall o st mX q r (x : byte),
  rmrep st mX ->
  (s_regions st) !! (fst q) = Some r -> r_kind r = RKGroup -> 0 <= snd q < round_up_pg (r_len r) ->
  (forall h, cell_read (get_shadow st (fst q)) (snd q) = Unknown h -> o (wa (r_base r + snd q)) = mX (wa (r_base r + snd q))) ->
  bytes_at psegs mX (r_base r + snd q) [x] ->
  rdv pans_mem o st q = bv_unsigned x.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros o st mX q r x MR Hr Hk Ho AG Hb. unfold rdv.
  destruct (cell_read (get_shadow st (fst q)) (snd q)) as [v|h] eqn:E.
  - destruct (rmrep_shadow_read st mX (fst q) r (snd q) v MR Hr Hk Ho E) as [RD Hv].
    pose proof (bytes_at_read psegs mX _ [x] 0 1 Hb ltac:(lia) ltac:(cbn; lia)) as RD'. cbn [firstn skipn Z.to_nat] in RD'.
    rewrite Z.add_0_r in RD'. rewrite RD in RD'. inversion RD'. rewrite b8_unsigned by lia. reflexivity.
  - unfold pans_mem. rewrite (conc_region' st q r Hr).
    destruct Hb as (_ & _ & HB). specialize (HB 0%nat ltac:(cbn; lia)). cbn in HB. rewrite Z.add_0_r in HB.
    unfold mrd in HB |- *. rewrite (AG h eq_refl).
    destruct (mX (wa (r_base r + snd q))) as [b|] eqn:EMX; [inversion HB; subst; reflexivity|].
    exfalso. pose proof MR as ((_ & WR & _) & _). destruct (WR _ _ Hr) as (RB0 & _ & _ & RBC & RF). unfold OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
    pose proof (rreserved_disjoint1 _ _ RF ltac:(lia)) as D.
    rewrite ref_seg_rom_none in HB; [discriminate|]. rewrite wa_unsigned by lia. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rwview_ext : forall m m' a, m' a = m a -> wview psegs m' a = wview psegs m a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros m m' a E. unfold wview. rewrite E. reflexivity. Qed.

Lemma rwr_at_agree : forall m m' A n, wr_at psegs m A n -> agree_on m m' A n -> wr_at psegs m' A n.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros m m' A n (H0 & H1 & HW) AG. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite (rwview_ext m m') by (apply AG; lia). apply HW. exact Hi.
Qed.

Lemma rrw_cells_agree' : forall m m' A cs,
  rw_cells psegs m A cs -> agree_on m m' A (Z.of_nat (cells_size cs)) -> rw_cells psegs m' A cs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros m m' A cs [[Hwf HB] HW] AG. split; [split; [exact Hwf|]|].
  - eapply rbytes_at_agree; [exact HB|]. rewrite cells_bytes_length by assumption. exact AG.
  - eapply rwr_at_agree; eauto.
Qed.

Lemma ru64arr_agree' : forall m m' A ws,
  u64arr psegs m A ws -> agree_on m m' A (8 * Z.of_nat (length ws)) -> u64arr psegs m' A ws.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros m m' A ws [HB HW] AG. split.
  - eapply rbytes_at_agree; [exact HB|]. rewrite u64s_length. replace (Z.of_nat (8 * length ws)) with (8 * Z.of_nat (length ws)) by lia. exact AG.
  - eapply rwr_at_agree; [exact HW|]. exact AG.
Qed.

Lemma ru8arr_agree' : forall m m' A bs,
  u8arr psegs m A bs -> agree_on m m' A (Z.of_nat (length bs)) -> u8arr psegs m' A bs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros m m' A bs [HB HW] AG. split; [eapply rbytes_at_agree; eauto| eapply rwr_at_agree; eauto]. Qed.

(* [comment removed for export] *)
Definition rgrp_region_addr (st : mstate) (a : Z) : Prop :=
  exists rid r, (s_regions st) !! rid = Some r /\ r_kind r = RKGroup /\ r_base r <= a < r_base r + round_up_pg (r_len r).

Lemma rmrep_transport_agree : forall st m m',
  rmrep st m ->
  (forall a, 0 <= a < 2^64 -> rrepfoot st a -> m' (wa a) = m (wa a)) ->
  (forall a, 0 <= a < 2^64 -> rgrp_region_addr st a -> wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None) ->
  rmrep st m'.
Proof. ltac2:(KReplay.run1z (kr_t_RMallocKit_B2 ()) [] "#+@up%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000p,4CE__O1g001a!s4/3Lg0051S10g005TS11g0062S12Q!s%1g006WS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g007<S1;Q10Q11Q!sP%<O1S1=O1S1>pB1000Q1:Q1>i201xpB1120g007^S1?!to&p,4RN__f2f1O4g009LS1@g009gS1A!sJ&f3O2Q!s<$;[S1B!sY'3f2O3!s>%=MS1C!sq+!sT'?CS1D!sT6A7S1E!s7$2g00BlS1F!s4%!s$'g00DaS1G!sU%E?S1Hg00E[S1If0O2S1Jg00F9S1Kf0g00FUg00G2S1L!ve$!v]&MQ1LQ!vO%NO2S1OO2O2S1Pg00GPS1Qf6f1!t9$ICS1RQ1>f5g00I]S1Sf2O1O1f6Q!s1'O3!vl%!s+%i211a!vl$1Q1GQ!sy$K8S1Tf7!sy&MAS1UQ!s|$g00MZS1Vg00NWS1Wf7!s|'3g00P<S1XQ!wx%YO3O1Q!s^'Q1VQ!sT'3O1O3Q!sG%!tW/!s++!tX$!xA36f4O4!sO/f0Q!xB,5!wl$Q!x=,6f5!wg$Q!x8,!sJ'D!sJ5E!s2$2Q1F!s/%!s$'!sz17f6!sz36!sz3!sJ,E!s2$!sz$!s/$!sx'GQ1PQ1Qf:f1O2!v<%f9!wb+f:!wm:!wh/Q1Tf;!se%!v~1;!wT+Q!wG9;!wG]:f8!wG5!v:+9f8!v:39!v:3:f9!v:+:!sE%F!s/%!w4-!se+:!se3;f:!se+;!sE%F!s/%!vw1>!vw-=!vw,>!vwJ?!vw7?!vwC?!vw]>f<!vw5!u}+<!u}3>f=!u}+>f=!u}%!s/$!vb+!sR+?f>!sR+?f>!sR%!s/$!vO/B!vO-A!vO,B!vOJC!vO7C!vOCC!vO]Bf@!vO5!uj+Af@!uj+BfA!uj%!s/$!v<&EfCfB!s=%!s/&!v#'F!v#-E!v#,F!v#JG!v#7G!v#CG!v#]FfD!v#5EfEfD!uU%FfE!uU/I!uU-H!uU,I!uUJJ!uU7J!uUCJ!uUKfC!#7v,I!wr&Rg00P^S1Zg00Q>S1[!t]$GO2O1S1\g00Q^S1]fJO1g00SES1^O!#=,%U:S1_g00UXS1`!t`$;Q1`!sN$W=S1aQ1_Q1`g00WQS1bQ!sR$WeS1cg00X>S1dQ1`O4S1eg00X\S1f!sW$cQ!s?+gf1g00Y5S1hfLO1O6g00Z[S1iQ1`!#=n$j!zF&KQ1Ig00[=S1kf1O1!uR'Q1Gg00\`S1lQ!s@%Q!#>3%!s%28!#>B$m!wj$!s$$S1nO2Q1I!t0&H!t0%]@S1o!t0-Hg00^bS1p!t,&g00_?S1qQ!sL&1S1rO2g00`gS1s!#Ck'!y;$g00bQS1tg00c1S1uQ1^!ts+rO3g00dYS1vO3!#7d&S1w!x=%i221r!xB$2i233rid!s3$!tx%_Q1`!s+'!wZ+Q!wU'Q1eQ1gf3Q1hfNO1O6Q!vm%!t,$xO3!sZ>2Q1hfO!sZ-1O2S1yO3!zO'_f5f3O3!u|$e9!vR$!v6$5O1Q!v1%5!v1%z!v1$eSS1{!zw$2!sR,3!sR+!#Bu%|O2Q1{!s`$2O2!uv%S1}!{D/i242r2!uy$4i254rid!s4%5i262r1!s2$6i274rid!s4%7!vI$[!uV$GO2S1~g00g?S20!uw&20!uw&~Q20Q1bg00hbS21g00jC!zg'Gg00jaS22O4S23g00k:!{&-GQ22g00k[O6S24Q20O4S25Q1fQ21Q23Q!s:+6!{N$l9S27!{N%Q1iQ20!{I$28!xx$m]S29!wQ$`!{@'!wk8g00n7!uL%f3O3S2:!xW-jO3S2;!{5/nT!sR/<O2S2=!sF'pQ2<Q!{k%!wV$0!wV$2>!|j-Q1l!sK,!|8'U!{A%o1S2?g010US2@f0O1g0128S2AO3S2BO1!t2${f!w,$!xh$0O1Q2<O!#IM,S2CO2pB012!xh+i282a!{a%8!#6<&~g013\S2D!x%'D!x%,DQ1b!w5-DO4S2E!wI1!s:$Ff1g015?S2G!wI-D!wI%HO3Q!wD/!vb%2B!s+$!vN2LQ16O1S2IO2Q!vJ%!vG-!s<$1I!~0'S2J!uV592gh!uP$9i2:1b!s1$!#B_'!#:=2KfIO4f!zr%\Q1]fLO1Q!#7H%!~bD1!~--jO3Q!#3d&!#3_$!#3XWQ!st%!#3NER!sP%yO3Q!~'1!}}%!}u%!}o%!}g-!}C%!}W625Q26f1Q27!uH&28!w{2!t^<Q!|2%Q!|2-KQ!z85!z22Q!z,:2EQ2Ff1Q2G!tW'!yT4KQ!xf5!x`%!x[1!x0JP!x0pR!x0LS!x0|P!x0YR!x0-L!x0hP!x0:L!x0F!}c5OfM!}c%!xDGR!xDpU!xDLV!xD|S!xDYU!xD-M!xDhS!xD:M!xDH!w>PV!w>LW!w>|T!w>YV!w>-N!w>hT!w>:N!w>D!|Z5SfQ!|Z/!wRGX!wRLY!wR|W!wRYY!wR-O!wRhW!wR:O!wRF!ubJX!ubYZ!ub-P!ubhX!ub:P!ubB!z45WfU!z4%!uvGZ!uvY\!uv+!ush[!us9!tTC]!tT-!vCBGQ1Zg016dS2QO1g018ES2RQ1Wf[f1f0O4S2S!sL$@Q1Hf3f0O2Q1Kf0Q1pf3g019gS2Tg01:GS2U!#Xt%2S2V!#6m$Qf_f1!tG01S2Wg01;lQ1Wf]f3f2f1O5!t,%Q1If3O2S2XQ1HQ2VQ!#l4$g01=Tf^f]f4f3f2!t\,5!t\05Q2TQ2Uf4!tR%O2O2fIf1g01?]Q2U!#Qt$!t4%!sP&!s8$!t-$@BQ1MQ1NO2S2Y!#W7$Q1MO2S2Z!sX&1N!t9$!s1$O!uH'S2[!s/'\!sN'!s\$]g01@jS2^g01AF!t&%f1O3pB0000i2;2Ha!w\$;S2_Q2]Q2^!sf'O!vM0;S2`!u:$AjS2ag01BDg01Bj!t9'O2Q2ZeO1S2bQ2!#[C%Q1Gg01CKS2cg01CkS2dg01DWS2eg01ECS2f!sI%ElS2g!s1%FUS2hQ!s%'g01G4S2i!#PB$jO1S2kO1S2lO2S2mQ!sf$Q!sa$Q2jO2S2n!s4'iO2S2oO3S2pO3g01GSS2qO2Q2cQ2dQ2e!sb1kO2S2r!s:1hQ!tF$2S2sQ2oO3O3S2tQ2q!wn$H?S2uQ2dO1!s?%vQ1Z!s5$g01H_S2w!uD%I=S2xQ1Gf2O2S2yf1Q!s5%!ys$zO4S2{g01I[S2|Q1G!sd$J9S2}g01J]S2~!s;'KHS30g01KgS31Q31g01LGS32g01LgS33Q!sQ&Q30Q!sG$Q!sB$MKS34!sB;oS35!tt%NZS36!wv$!#tu%2S37g01O=S38Q!sA&3O2S39O4g01OdS3:O7Q!t&9Q!s}$Q39g01PDS3;g01PkS3<!s<$7!sv%g01QNS3=!t>+>O3S3?O4Q3:O7O7Q1XQ31O1Q2}!t29!ui8!t`@g01R3S3@!uD$IO2S3AQ38Q37!tC&S3B!uHB?Q38g01RV!s4$!so%MO2Q19O3S3C!u35!ttVQ!td&9!st&!w'CQ3;Q!tI-S3DO8O8g01S9!s^,2O2S3Eg01S[S3Ff0f2Q2aQ1tQ1vO2S3GQ1RQ1tg01TMf0!#|7$vO3dg01U9!vM%f1O3S3HO4S3Ii2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x1pB012?i2@4__x!#8Y$@i2A4__x3!s4$AQ!#3<&!#6U%1f0O2S3J!#6X'1!|V$3K!#Gi'HQ1I!s:%L!#Y3$f2!#~t$O!sI'3LQ1Kf!s8'!#Bd3?!s+$@!s+$Af0!#76%:O1O1f;f6f5f7O5i2B7__arith!uI$Bi2C6__sat2!s6$Ci2D!s6%1!s6$D!s<'E4cstr!s4$Ef3!uF'MO!uf%;!s+$1g01UXS3N!#9O$!tP&3O1O1O4eO6i2F2H0!sj$Fi2G2HP!s]$Gi2H1H!s1$Hi2I2cs!s2$Ii2J1A!s1$J!vg$ZQ2QO1Q2SQ2WQ!#<>$\f3f2!#nM0!uv$I!s+$Jg01WIS3O!#lS,[!w5&!#y;'[fYO3S3P!s<$!#uX'YO2S3Q!s:$D!sP2R!s<$E!s5$2S3SQ1F!s2'TO2S3UO2S3VO2S3WO2fUQ3OQ3PQ3WQ1@!u+&Zg01WdS3Xg01YQS3Y!t0+O2O4Q1@g01[IS3Z!sS$Q1pQ3X!#kl23=!$'0,3[!s,%\O1S3]!s2%^O2S3_g01\hS3`f[O1!t%$Q!s|F3=Q!#4}&1S3aO1S3bO!#lu+3cO1S3dO2S3eg01^VS3f!t-+g01`CS3g!t3G!s+&!t6&hO1S3i!t6,!s<%jO2S3kg01aaS3l!u=-!t0B3=Q!ss5mO2S3ng01cRS3o!ss&!wZ&!tz@b!sp3pO2S3qg01eAS3r!sp%O!$#9'!ys+\fZO3fQ!zl'Q3XQ!x\,]!x\&!wY&]Q3_Q3`f^!wp1]Q3eQ3f!s=-g!s=&kQ3l!s=6nQ3o!s=&!tE%]Q3qQ3r!s:%!ts,!t/'^!tF&_!tF1^!tF&_!t/1^!tF&!s=5!tF$_!tF-^!tF&_!tF,!v9-`f^O3f0!t<&`!tS&a!tS1a!tS&b!t<1a!tS&!s=5!tS$b!tS-a!tS&b!tS/!t,'b!t,&c!sn1b!t,&!s=5!t,$c!t,-b!t,&c!t,'!uX-dfb!uX-d!t:&e!s{1e!t:&f!s=4!t:$f!t:-e!t:&f!t:,!sU'f!sl&g!sl1f!sl&g!sl-f!sl&!s:$!t~0hff!t~%!sb$h!sy&i!sy1i!sy&j!sy-i!sy&j!sy'!sS'j!sS&k!sS-j!sS&!s:%!tL,lfj!tL-l!s`&m!s`-m!s`&nO1O4g01g6S3sQ1Wfn!yS&oO1f=!#Lg,Q3_O2S3t!#nK%3_g01h[S3u!~D$5O1S3vQ2Tg01i8S3wQ1:!sl&O2!#L\$!#<k&!t5%o!x0&pO1f:!t50eO2S3x!t5'eQ3uQ!t$$Q!s{&!sZ$!s{2g01iXS3yQ1Wfp!w2&qO1f7!t$0kO2S3z!t$'k!sz'=!sT&!sz%!tu+!ss$q!vY&rO1f4!ss0nO2S3{!ss'n!ss-!sT$!ss0g01k<S3|g01kXS3}!uA'`fs!sL$3}!xU$!vz,!uk+f0!#G,$~!sr+i2K1npB012Kf3Q!#M&,!s%~!s%BlO1S40O1S41O1S42O1S43O1S44!#88145!s71O1S46!s957!s958!s959g01l7S4:!#?t&sO2O6!vg;Q49O1S4;O2S4<O2S4=!xW+|Q!wX,fft!wX/!zE/!wI,!wD+!tR$mnS4>!tR't!tR+!sa-!t?%?!t?5!z8$u!t?/!z\0!xk%!tC47g01odS4@!tC'u!tC+!{C147O1S4AO2S4B!tK8ofv!tK/!{40!tK=21^S4C!tK'v!tK+!se-!tC%D!tC+O!#3|%u!#=K0wO2S4E!#:B-u!#4+%wO1O4S4F!s@0eQ3f!s@'G!#5o+u!~O&!s@&H!s@0!}t$!s@&I!tT,qQ3r!s='JO2S4KO2S4LO2S4MO2fLQ3XQ4EfI!#K;'Q3X!#Zk-Q3X!#H`$!uD-xO!#\L%!~Q%23VS4Nfyf1g025MS4O!#3D&!#B>7=!#CQ3!#Dp-[!{f5PO1S4Q!s2%R!sA1Sf1O2S4TQ1Kf1Q1pQ4S!t|$h!s%~2h!|q$!s$aS4UO1S4VO2S4WO2S4X!#;H$!uA13^O2S4YO2O2S4Zg0264S4[Q4TQ4X!sQ21Gf0!z{$0Q3^O1S4\O2S4]!wf$6]S4^!s\$TQ2ap-0Q4TO2Q1R!s1%Q4TO3eO3g027CS4_!#Q9&K!s{/!s4$Q1Gg027hS4`!tJ$f0O2O1i2L1y!sM$L!sS%S4af1f1Q2aQ1G!wh%bQ4WQ4]g028FS4c!#RG,!s%+p!t=0!s19p!sS&!t$$g028lS4d!tg+9OS4e!#S,$0O2O4O2i2M1m!sc$M!~8%S4fQ4S!y=$aQ1GQ4SO2Q4VQ4\g02:3S4gQ3}!tc,2TQ2T!t[:3}!sj&!#3I&!us'hQ4UQ3^!sD&3^O2O<OBO<O6f0O4Q4ZQ!|0,I!xX'mO2S4iO2S4j!#3d%4i!#3d%kQ1OO2S4l!y9&!sG-1LQ17O1S4!se$n!#45%S4oQ4[Q4jQ4l!sU1!u4,4mO1S4pO2S4q!s]$Q4^!sX$j!y9'j!y9,jQ4j!y9$Q!y4,H!v50H!s=&4`Q3JO1!x|1rQ4kQ4qQ!xf_4f!v/$i!w~'iO!$21&!s=$O3eQ4AQ4pQ!x0N4hQ47Q4m!sz'mO2O<S4sOBS4tQ1OQ1O!sA&!v?$!t=%!s=$O3eS4u!xA$3O4S4vQ4o!xD7jO2S4wO2S4!#;l&4w!xD&y!xD&z!xD&!sG/!x<${!x<+|!x<$xQ4z!sM1!x+$}!x+,xQ4x!x+'x!x+,xQ4x!x+C4rQ4yQ4}!wjdwQ4w!vn'w!wj,wQ4w!wj-!w%$~!w%&!vg&5O4S50Q4|!vg7dO2S51O2S5!$@2&51!#?U$53!vg%5!#Jb%!sG/!#AJ$!#9}-3hO1S55O1S56O1O1S57O2S58O2S59!w7'5:Q4[Q52Q54!su7!uj,57O1S5;O2S5!tY$=!wR+52Q52!wR&52!wR+!s=$!wRF53Q5=!wRc51Q5!#7'%Q5!$L~&G!s=%!wR$<Q5<!t393u!t3E!sJ$Q!#73&Q!#7-&Q4eQ3u!#7%+!sT$!#6|%Q3vQ3v!#5o&vO2S5>Q4;Q5;!}mS9Q57!uQ'7!#6_$S5?OBS5@!yl17O4S5AQ5:!yl04YO2S5B!|Z'Y!ya&C!ya&D!ya&!sG-!y9%E!y9+F!y9$BQ5D!sM1!sn$G!xv,BQ5B!xv'B!xv,BQ5B!xvGCQ5G!}JdYQ4Y!wl'Y!}J,YQ4Y!xv,!v\%H!v\19O4S5IQ5FQ2YQ2\Q2_Q2`Q!#u8'!#r`%!#rY&!#r:%!}]$JQ!#r0%!#o#m!#n1%4SO2S5K!#m</S5L!#m?G<!yH$K!sp&3^O2O3S5M!#nxK!t5X!#4/$3c!#3w$NO2O3!#nn+5OO8Q3EQ3I!#me$!#mY$!#mP$!x5$?!si$!zx$4S!#Hi+!#DE$!#Db4!t-$!za$P!#lU-f0f:f!{&$Q!#l1&N!#ky$7!s6$Ni2O!s6%6!s6$O!s<'P2B!#kC$P!s+5i2Q3Ha!sE%Q!#J]+1!tr%!t`$3X!t`-Re!#lh0O4Q3OQ4FQ4Mg02:XS5Sfv!#M1-fEg02<_S5TQ3}Q49Q3}Q3Nfwfv!sJ$~O4!#3_%!vA+3_!vA-=O2O2faf1!~[,4Y!z^%U!tp%5CO2S5V!~N&!s;'E!t}%W!~B$UQ5V!sA,G!~6&UQ5U!~6'U!~6,UQ5U!~63!#Gn2!#GD%4b!~=&5H!#DJ&S5XQ5WQ!#?5$!#;R$!#4j$!}:N!}0y5M!#w;T!{k%Mg02==S5Y!}w,!#8H$Z!s4&57!};%[!{|0\!}@,D!|/NY!xl,!x4']!#8E'!xh%^!zZ&!#7o%_!|4/Q!|+'!{d%!{p/!{j;!{c&5_eQ!#Rc$Q!x3~!x3,!v?-!#3HH5]Q!~p1!ub^ReO3!~$1Q3N!}p'4<O4e!#a/+wO1O2Q!#]S+wO2O6O6!~W$GQ4LQ!~R'!#XC&fAQ!~M7e!~M9e!~M-?!~M551!xc%!#Qf$Q53O2S5a!~M&!s;'9!xx%b!~M$`Q5a!sA,=!~M&`Q5`!~M'`!~M,`Q5`!~MN3Q5=Q5@!~M,cQ5b!~M~!~M\!#;n2d!}Y%d!~c[dQ!~=2e!~=X51!~=-!w|&fQ!}yw!w_~!w_+!u{-!}yJf!}y~!}y,e!}y1f!}y'>!}y7HQ4Kg02=`S5g!se%!#c%&f=!}~'7!}~/!#fn'!~&5k!~&-B!#=Q5w!~&%h!}R%4yO2S5i!~&&!s;'{!y+%j!~&$hQ5i!sA,}!~&&hQ5h!~&'h!~&,hQ5h!~&M!#S4%~!~&,kQ5j!~&~!~&lj!~&%l!~&[l!#HU&mO2S5m!~50n!#=LXw!xg-!x/&o!~5x!wj~!wj+!u{-!~5Jo!~5~!~5,kQ4A!~5'=!#m]&2Q!#pl+!~5/IQ4JQ!~0'!#mq&f9!~08n!~0=n!xG-D!~06i!~0%p!}X&kO2S5q!~0&!s;'n!y#%r!~0$pQ5q!sA,q!~0&pQ5p!~0'p!~0,pQ5p!~0N!#c&$t!~0,sQ5r!~0~!~0lm!~0%t!~0[tQ!}}2u!}}Yi!x\-!w|&v!}}x!w_~!w_+!u{-!}}Jv!}}~!}},n!}}1o!}}'C!}}2fL!#xK+f8!}J-q!#x,0q!#x,&rfx!#tL%!$4^$!w3&!#^u+!#e`$pO2S5!#<x%xQ!#U=&5wQ2TQ45O1S5yO2S5zO2S5{!~%&!sN1IO2S5|!y6%}!~4$xQ5{!sL2!}\-2IO1S5~O2S60!~O&xQ5!#i`&5!#i`+!s=$!#H]MzQ60!#e;cw!uJ$!#bh$!#ig+!s=$O3eQ5yQ5~!#cdR5Q2I!#sc&I!#sE15}!#4A~!#4AjpO2O3S61!#4AY61!so&!uu$3!#`,4!#^tN5!#?E,!z6%!}_q!}]/O4!s$,i2R2B5!sP$Ri2S2B4!s2$Si2T2B3!s2$Ti2U2B!$Ls$U!sP%!sJ%!sD%!s>%!$:M,ofmO3ei2V2C6!t?$Vi2W2C5!s2$W!#k;$n20010!s#$12!s/&!sF$Hi2X2C!#=;$X!sR+1!sR;Y2C!uQ%Y!sREZ2C!#lW$Z!sRE[2C!#xn$[!sR=Q3OQ3QQ3VQ!$L,-2?fS6!$\p$Qg02AUS63g02C6S64Q1IO1O1!{U$QO1O3S65!$0>$!se,D_S66!se+FSS67g02H4S68!se69!se3I]S6:!se+KPS6;Q64Q1n!s`3<!s`3M1S6=!s`%Q!s[$g02NbS6>!s`3?!$J8,6>!sX+g02PU!xr&!sY3@!$E7+!$PV'ZO2fM!so&\Q62Q!v&1]Q66Q!uV1]Q6:Q!u/1]Q6=Q!t`-]Q6>Q!t=/!sO'^!su5^!su5^!su2^!su/!u2-^O2f0!sJ&`!t$5a!t$5a!t$2a!t$1!sM'b!s`5b!s`2b!s`,!t`-b!t`-d!sk5e!sk2e!sk/!sK'f!sK2f!sK'!t6-f!t6-h!sV2i!sV'S6A!$8t+i!xJ5i!vQ'S6B!s<0!u,%S6C!s<0!t3%S6DQ6AO2S6EO2S6FO2f@!t%%f=!#6F+62!#>x/62!#>x%65!#>t+g02R4fm!#>v/L!$R72!$7+16!#s9$6H!#>>'6!#;i$lO1S6IO2S6JO2S6K!vo%!sN11LQ14O1S6LO2S6MO2O2S6NQ4[Q6HQ6K!sT3!#<V+6LO1S6OO2S6P!#?<$6HQ6H!#?<%6H!#?<'!s=$!#?<L6JQ6P!#?<b6G!uz$aQ1GQ6GO2Q6IQ6O!#?,Q2lQ6L!sk'L!#?,16NQ!#>[~!#>[0@!u>'S6Q!#>PZQ!sm'L!#v>06R!#>S'6R!#>SL6G!{3,!yM%Q6N!#v/13!zV%!#<{$!#>[$Q!{r,!#u<-62!tf%2O2!#u976BQ6Ff@!}R%f9!tU-6!|b16!|b'9!|b0Sm!|b4!$A>-!$AM-4P!|c%TO!$>o06U!uD%V!u',U!$@z&!$r}$6WO2S6XO2S6Y!|y&!sS01L!$n'&6Z!|v%[!|v$VQ6Y!sQ3!zR-!s\&1S6\O2S6]!|{&VQ6V!|{'V!|{,VQ6V!|{NXQ6]!|{dU!v%$!|6%UO2Q6WQ6\!|{S!ve%!ue'!$8F&!vQ'O<S6^!}5/!#Hj~!#Hj2@!uP'S6_!}5[_!$$Z,!xs&`!}=0a!}=,a!}=NU!}=-!yl$Q6[!#Hj/!}596!}516!w0-!}:<CQ6Ef@!#;P$f5!tR-:!}:1:!}:'<!}:0Uc!#:vB!}7&Q!}01O1S6b!}2%c!u$,bQ2TQ43O1S6dO2S6eO2S6f!},&!sN03vO2S6g!}$%h!}$$cQ6f!sL2!zL-3vO1S6iO2S6j!|{&cQ6c!|{'c!|{,cQ6c!|{NeQ6j!|{db!ur$!|{%bO2Q6dQ6i!#S#R3Q3vQ5>O<S6k!|d/hQ!|d~!|d8bO2S6!#jjZ6lQ5Z!|T0m!|T,m!|TNb!|T-!y@$Q6h!|TF:!|T1:!z&$!|O=DQ6Af@!#Dc$f1!tM-=!|O1=!|O'?!|O0W[!|OF!s/%!s;3\!|a3!|m1n!|m%o!uA,nQ!|e%pO2S6!#gx%!sF1!|e%r!|e%s!|e$oQ6q!sL2!|U%t!|U&oQ6o!|U'o!|U,oQ6o!|UNpQ6t!|UdnQ6n!|U'n!|U+!{t1s!{t~!{t9nO2S6u!{t[u!{t3v!{t,v!{tN!#n4,!xO%Q6s!{tF=!{t1=!{t=f@!#NM$f0!tD->!{k1>!{k'@!{k0YR!{k@!{Y%!#CC4!#eG$6!#dQ+6w!{H&yO2S6!$Ok%!sF1!{H%!#vN$6|!{H$xQ6z!sL2!{H%!#{b%6xQ6!#e/&6!#e/+!s=$!{HNyQ6!$Opc6wQ6!#e/&6w!{H:|!{H~!{H9wO2S6~!{H[~!{H270!{H+70!{HN!#cX,!xO%Q6|!{HF>!{H1>!{H=!#cJ+\2G!#b=$\i2]2G!#au$]!#bID^2G!sz%^!sRE_2G!#au$_!#auD`2G!#au$`!#auARQ3UQ21!%IX4!s:%!%IX,]!%IX'fLf2!s}$3Q!#^F+g02[KS71f^f2O2S72!#`X-Q1pg02\lS73!%s>$2^PS74Q19g02_:!#`C+2S75!$in$!#`e-`ZS76f^g02bCS77!%t@$!sI,3!#ab$cfS78!%t6$O1Q65O3!s$$4!xF$!y'%!%7J$g02eK!~O$79!u5&_!}&$pQ71f`f4O2S7:g02fnS7;O2Q3ug02hSS7<f!tq$=O2g02j9S7>f`g02kjS7?!s0$mSS7@f4!sq$;Q7=O2S7A!yT%!%4y&i2a1k!z?$a!vZ'!sU$2!$l82!#Ql13aO1O1S7B!s,%C!#5Q/7DO!#fq+o4Q47g030UQ47O1O2!#d8,7E!#a$2^Q71f_f3O2S7F!w{2Q73f2O1Q!w[4Q76f_Q77f2!wQ5Q78!%LG%!wL6!w8+`!w8,af5O2S7GQ!w3$7=O2Q7>faQ7?faQ7@f5Q!vb3!v]0^!sm$FQ!uz$!uV%g032AS7H!%-O,f4f3O5!#dc,7G!uc64!uc;aQ77f4!uc94!ucDc!uc,df8O2!u`1dQ7?fdQ7@f8!u`Aa!sj&bf6O2S7I!ui/!tA3d!tA,ef9O2S7J!tD1eQ7?feQ7@f9!tDAb!sm&cf7O2S7K!tD,Q!w$,dfbf8f7!w$$!tU/f!tU,gf;O2S7L!tU1gQ7?fgQ7@f;!tUAe!sm&ff:O2!tR-!#ff'eQ7L!xA6:!xA;gQ77f:!xA9:!xA2S7M!xD5g!uR,if!~I$N!uR,S7OQ7>fiQ7?fiQ7@f=!uU+S7P!uX1S7Q!u[0L!uU$S7R!uX$S7SO2f<!s=$M!#TA-71fhf<O2S7Tf0O2S7U!#B7'7T!#B7%!v-5;!v-;hQ77f;!v-9;!{I31!#C4+343S7V!$&7&if1f=f<f;!#CD+7N!#65$W!#<C'7NQ2TQ46O1S7XO2S7YO2S7Z!{+%!sN11LQ5!sN$[!v['\Q4[Q7WQ7Z!sQ3!#AT+7[O1S7]O2S7^O2Q4`Q7WO1S7_!#ByG7YQ7^!#Byb7N!u]$a!yI$NO2S7`Q7XQ7]!#TuR6Q7[!sn'[!#ho17\!sk'!$a[2w!s<$yf1g035kS7aQ1GO1O4S7b!#D#w9!%Q\07c!sVB7!#Cw+39!#Df%!uU$3S7d!$$Y4!tb:!t5X1n!#j;07e!#E'B!s+$@!wy'@Q1Hf0!{:%f!z?'f!z3$2S7g!#<M&1H!%Op%7hQ!%OC$pf1!tK%!s<$i!#Eb-!s+$@f0f3Q71fkf?O2S7jf1O3S7k!#E|,FO7!#Cj$!s+$!#Vr%7QQ7S!v_$9f>Q7OQ7PQ3M!tz+!#4U+jf>O2S7l!ty$Q!%;s$3]O1S7m!tx%nO2S7o!#Nb/7o!}b$8O1S7p!u2%Q!~M,kf1f?f>f=!$4q/1pQ7j!t3+7mf3!ui%q!vS%r!}l,qQ7pO2S7sO2S7t!~_&!sF1m!vO'u!~W$rQ7t!sI2!~W/mO1S7vO2S7w!~W&rO1!~TIsQ7w!~TdqQ7q!}d'qO2Q7pQ7v!~QS8Q7!${v&!uu$!~Q0u!sn-!%a]1!%bJ%g036IS7x!s1%72!sn'S7yQ2nO3!%a_%Q!%bI7!%b>&!se$Q7yQ2s!sX3!#3r$!s7$!#3v'{!$5G|7dQ!$c_-!u@%zQ3>!#=0${!#4$/!~nM7{Q7z!$5M6!u7o!%^e$>!tkI>!tk$!#mX&!#`g'5!%@6'S7|O2!u#57eO8!#4qH!s+$!%]X2!|T$gQ!~[%}!#R\/7}!}6+Q1@Q2XQ1Kf3Q!tU$!#5;&2!#JZ$~!sA%1pf2!#5;'!#58'!#5>1!s+$Af0f5!#5F$mfAO2f1f4O5!#5B<!t~01pQ7l!#BL$3uQ7<f2O2S80O2S8!%]V$8!#4p+81Q!#4h'1Qfkf1O2S8!&Jz+121e!t'&!s\1!#Ay176fjg037[Q7?fjQ7@f>!tV$;Q80!#4R%8!#JA1!s[+9>Q!sB<:a!sB4!#R1$3<C!s@%1!s@4=g!s@4!$5I$3?K!s@-!#O^&!s$-!#C@'Q!uyM7>fjQ84!%?8-!sd3O4i2b2Hk!wr$b!s+$af<Q7RQ7E!#a8-!#Es$7DO2S8!%t?/Q8!%t@%Q7E!t5-!#E0?!#C~$!ss%6!xE%7!zz+86!%1{$88O2S8!&[D%!sF2!#9R&8:Q4[Q87Q89!sI3pO2S8;!#9B$87!#9BI88Q8;!#9Bb86Q86!#8U%86O2!%1N,!#8\'8!%z2$!#D/4!#Cmy!#C71DO2O3S8<!#7%Y8<!$Rs0!#5$/!#BqR!#Bc%!x{$!#ht08=!xX+Q!#BU6Q!#BA@!#`q$c2A!#`9$ci2d2A!#_q$d!#_qDe2A!#_q$e!sR'1!sR6212!sx%!#b;$8i2f2a!|[%fQ3ReQ3OQ3SQ3TQ21!&%?4!s:%!&%?,]!&%?'fH!#`;'29Q1=!s%$!#[B,F!#4=/_g03A;S8>!#Zw27!&K8$!#\6'8?!#X6$!&V3$3B^S8@Q74Q1<!~2%LQ7BO1S8!}7$Bg03C<S8C!&Z8$O2i2g2w8!uT$gO2!tg6_Q7:!tg0`Q8>!&R\$O1Q!tK/Q8BQ8C!&Zp$!%4v%gg03DeS8D!#[>'4f0!t,0aQ7I!t,0bQ8>!&S<%!t,85!t,%!sh,bQ7K!sh0cQ8>f6!vS3!#7'2!s|+!vK'1O2Q8AO2Q8C!sd$3Q8D!#YC'4!$AH,7J!t=0eQ8>f8!t=33!t=C4!t=-9O1O3g03FXS8E!wG3fQ7T!t?0hQ8>!#Ut&S8F!vC7;!wJ/f5!#Z8:76fgQ8>!#Yq27f5!u41S8G!u755!u7-:O1O3!#Xg$8Gf!#>^&!#XT<8!{R+7f6!vH2!#Wv-G2!#9i:!#Wi44O1S8HO2S8IO2S8J!#Wi93=Q14O1O1S8K!#9i&L!#Wn%8J!#Wn<8KO1S8MO2S8NO2Q!#WfI8IQ8N!#Wfh7`Q8HQ8M!#L0R4Q8K!#:Y&K!#L018LQ!#:Rq!#U]W!tf$!#U],8O!#9u'8O!#9uR!#U_/!xR'!s?$!#US-!s?'!#9ySf0!#9{$h3H!#66%hi2i1R!s1$i!#sBB!}H&!#:I512!#9u+i2j2H!#C@$j!s+$9!s+$:Q3Se!&DcC1!&;N11RQ2?Q2@!#5X$AO3fH!&9s$!xp$1@g03HkS8P!#9|$1kf2O!&cQ&!#E;$4!vz,!%2k'!sE$!&9f'Q1Rg03JIS8Qg03KoS8Rg03MUS8S!#j@$!'%9$3O<S8Tf1O1O!&kQ$3PbS8U!#iP'1kf6O1f3!#Ri$1=Q68!t[$2u!&~x$8VO3S8W!#f}$!&'-'LQ1mO1S8X!~&%Y!#LZ0i2k1v!xG$ki2l1o!s1$!%Up%!uj%_!&f='|!ua8z!uX&Q8QQ8RQ8S!#kE$f2O2Q!uD-Q!u?%!#mv$kf7!u?&!t}$!tc3!t^%!tY%g03RCS8Zfaf_f5f4O4f0!th&a!&hS'z!wK=!&lp$8[!tt4ff:!tt<!#lz$kf:!ttKfCf8!'$P,!&>L$!u\$!#Q3%!&ad&!s;%Q!&nC4Q1o!sU-H!vE,!u>&7!u>%\O2Q!&n/2Q1tQ!&m}'7O1Q8\O3Q!&mx-!tc08!tc78!tc<8!tc48O1Q8[!tWC!sL&!tW/Q8Zfffdf:f9!#@w$!ta':!ta7;!ta<;!ta4;!vF+;!vF%]!tmC;O1Q8]!tm1!tO2<!tO<<!tO4<!tO+<!tO%^!tOC<O1Q8^!tO-Q8Zfjfhf>f=!&f{'!tY'>!tY<?!tY4?!tY+?!tY%_!tYC?O1Q8_!tY/!t0/@!t04@!t0+@!t0%`!t0C@O1Q8`!t0+Q8ZfnflfBfA!ua%!t:'B!t:4C!t:+C!t:%a!t:CCO1Q8a!t:,!st/D!st+D!st%b!stCDO1Q8b!st&Q8ZfrfpfFfE!u-+!s~$F!s~+F!#8C$!s{AG!sU+GO!#4%%vO3Q3O!#50%sQ1kfH!sK+H!tz%c!#5<<J!#9a&S8d!#5</xfL!#5<1S8eQ!#5?'w!u6&L!#5?$S8f!#5BD!y3-!ts$!w%2HO1Q8cO!%uX$!t{&!$-M%!t{&I!uE%!#n=%!'%'0vQ1S!so&JO1f1O2O!'%72i2m1i!tY$mO2!vO&tQ1kfIO1Q8gO4fB!tn,J!tn4K!vu+K!wq'!tw;L!tw%h!tw7y!tw,M!tw:!tr+!tM/LO1Q8h!tD?M!tD%i!tD7z!tD,N!tD@!v6&x!tn&Q8i!zo1N!u|+N!u|C!$\/$8j!t^7}!t^,Q!t^A3O!w[,P!w[4PO1Q8j!tT&S8k!tW8Q!{K,l!tW>R!tW%S8m!tZ:S8nO2!#O\$8kQ8n!#NO$8lffQ8m!${|4p-0!},'!#J&$!&Qh640O2Q2pO3S8o!#nl8mQ2tO3S8p!#nY=!#{Q$!s+%xQ1Gf4O2S8qf2Q!#{\+8rf1Q2zO4!#^tZB!#KHG!&Ps$!tN$s!#n7L!#_xG8sO3!#n'0!s}`A!t~$9!srK!v48g03T7S8t!sB7f6O6!#ouD8!$^O,2!s%f!$;W/!s%I!$;p0!}l%u!s93!s$US8vO2S8w!$$yK!#snF!#R?'7O3S8x!#efG8x!xX$!&Sc+O8!s$%!#sVLi2n4__x!$F4$ni2o4__p!#c{$o!~F3!#<S+!#~S$!#4\$f1f4O!&R3%K!&RL%Q1@f7Q1Hf5Q!vJ%yO!#Ay-pf4f5O2S8z!s[%8z!%[t%!#<P1!#<\0!#t//!s+$n!s+$o!#7m%!y~~Q!#ww$!ySg!#A>0S8{!#7r%VO!yp$|!sF/f5Q1kfVO1f4f?fKp+01EO9!#Vk$i2p!%gu$!%/O$!&X$$C!s2%Q8EQ1_Q1_!&j%Hf1Q1hp+01B!#U[,!'1n&1HQ!'3z%!#9C$T!#AO&}!x&&}!s?&0O1Q2>O2S8~!#J\$O!&jl,0123fS!tf$!t]ET!t]&A!t]FSO!$0w$9!#t=$Q90Q!tN3fRQ3O!t=>S!t=&@!t=%iQ1`fRO!'YK$Q!#X['R!#X[%S91!tV,RO1Q8mO2S9!v&%m!#<`+!xE&!$}`$!tp$3O2S94O2fQQ3OQ91Q94fP!s1$2Q93!#<U>!#s#lBQ!#7y94O6!#4v-!$8>D!#4Q'!#3tM!#3X-@Q5^!#31$Hf1Q3K!#_@6!~=,Kf5Q8|O2!{x-O4!#_\,!{e1!#@@@!$;v3!$-~Z!vi:5!#;dC!#?7$>!#965!#8<E!#8w'>O3S95!wLUA!#8+6@f3!#8$$!#UO%KQ3K!#8'$3O2!wb<A!#7#/If5O2S96Q8|!wn/5!wn;!$Y<+!#b<%2O4i2q2Hi!tp$q!s+$m!#dl$r2HW!s6$ri2s2W!#:@$s!$Y0Dt2W!s2%t!$X\=!uz%8dQ8efE!#cr/!#O|%xQ!#On-!s>,y!#L_,4!#bd-3O1Q8V!$Ov&!$0J&!#bQ$!se5NO1f5!se/4!se0!vz%4O2S97Q1Kf4!so&O2f0!sp&{!sp&OO1f6!sp/5!sp66!xO$f6!t^'3O!sl&|!#L$,8O2S98!so,7!so&S99!sr/7!sr%7!sr&g03T[!#q9&}f|Q98Q99f!$1w1!#KY$9O2S9!$yQ09:Q6W!uQ&h!%M21!#8;%:O2S9;f1O2S9<!#UH%pQ9;!s_$S9=O2S9>O2S9?Q1@Q!sI1!$}2+9@O2S9AO2S9BQ4[Q9<Q9>!sT26\O2S9C!$+m$9<O1S9D!#qzG9=Q9C!#qzb9;Q9;!#q=%9;O2S9E!%&V%!%%^-S9FQ9B!#NaD!#Nd;1O2Q8p!$>O:!sJ%2O2Q8o!$>A?wQ1GQ!#NG$!#Nk,5O2f3!#Nh+!#N`\!#M\E>!#N`%3[O2S9GO3S9H!$hTY9HQ!%'B/!$>\|9G!t3&S9I!sVA9GQ3;Q!#Q0q>!#Q0+7!#Q0m>!#Q0_!#<E:7!#<EF8Q!#NU7D!#M/&!#;mSni2u4__x!$lQ$u!#<%6!#</%!#L|%2!#7O$J!#5-0J!%0N0Q1@Q96Q1Kf5f!$ej%HQ8z!#M[,!'s$$f9Q!#MQ&!sU&!#M?D!#MEBu!#=J'8{f?!#E}%X!#Ka$kfX!#Kh0f6f4f=fAfMp+01GO;!#=b,!#=\$D!s2-Qg03VU!sc&p+01Af1fTfSf9fRfQQ4OQ9?Q!#6o19AQ!#6UM@!#6Uh!#6J$!%9A&!%9//9B!t$0!'/^+!$YN,!#5F&q!#54~!#54/9Q!#5%$K!$<\Y9K!#5%g!#4TH!#FX7!$++^!#Fd+7!}y+!'+S$3GQ3H!#J$%!~,HQ!}k80f3O2S9L!$>y/9L!}k6!#B_$!#XN&@Q!$Lj&9JO!$LcC!};%f0f<!}+&UO1O1f3Q1kfUO1f1f:O6!|o-QQ!#=t$!zK,!#L$j!#<?I9O3S9M!z1[M!z1:!#<vAg03XNg03Y!sx+>!sl,!$RH_f2f0O2S9N!xU1N!xU3RQ1Gf1g03YXS9O!$RC$!'t>,!$R%3!x-'3f<f1!#QM/Q!ss&:Q9Of1!#FA%O2O3Q3|Q1Gf;!tm$!#tL+p+01CfVO!%U_$8T!$<F$i2v1z!uK$vf8Q9Of2Q!#Z#$!sN$!yH%HO:!%o64!#HO%6WO4e!s6-!&s#'99O2O1O4eO7f0O4i2w2Hv!se$wi2x2Bt!s2$x!#M|11!$F;11i2y2Hc!sR$yi2z2Ho!s2$!u%%!$FG$lO4Q8ZfufsfIfHO4ei2{3_H!#O,${i2|3RBC!s3$|!#O:D}3_H!s3%}!sSE~2_!$5[$~!sRD303RB!s3$30!$IS>!uj$312HB!sR$1i323HWr!s3$2!s_=i332r!se$3!wp%bi342H!s^%!#eW$!#^h%Q3Te!%,9,352TC!s^$5i363WG!sY%6i372WA!s2$7!$K#>!uS%82DJ!sR$8!sRE92WR!sR$9!sRE:4Hres!sT$:!vTBHi3;2WG!sR$;i3<2A!s2%<i3=2S!wm$3=i3>2G!tL%>!z8?!tL%?2A!sR%?!sRE@2GL!sR$@!sREA2CX!sR$A!sREB2WF!sR$B!sREC2m'!sR$!{T%Mi3D2s!|v$3Di3E<CEIL_RANGE__!xa$Eo").
Qed.

(* [comment removed for export] *)
Lemma rmrep_transport_agree' : forall st m m',
  rmrep st m ->
  (forall a, 0 <= a < 2^64 -> rrepfoot st a \/ rgrp_region_addr st a -> m' (wa a) = m (wa a)) ->
  rmrep st m'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m m' MR AG. eapply rmrep_transport_agree; [exact MR| |].
  - intros a Ha Hf. apply AG; auto.
  - intros a Ha Hg. rewrite (rwview_ext m m'); [tauto|]. apply AG; auto.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rpres_except_of_munch_nw : forall C W m m',
  munch W m m' -> (forall a, 0 <= a < 2^64 -> ~ C a -> outside W a) -> rpres_except C m m'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros C W m m' MU HW a Ha Hc.
  assert (E : m' (wa a) = m (wa a)) by (apply MU; rewrite wa_unsigned by lia; apply HW; assumption).
  split; [exact E|]. rewrite (rwview_ext m m' (wa a) E). tauto.
Qed.

End WithCeiling0.
