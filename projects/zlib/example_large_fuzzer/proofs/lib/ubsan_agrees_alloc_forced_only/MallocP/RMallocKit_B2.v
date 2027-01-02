(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep SFModel Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_example_large_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import F_malloc_free F_malloc_enframe.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Export MallocKit_B2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMallocTree RMallocKit_B.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad Prog.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMallocKit_B2 () := KReplay.lz_vm "#$vEC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t?~lWin;!t?-I!t9r4Spec!t>&6mstate00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!wCs7!v'%P:R!s/%Rep5rmrep!tY25Logic3and!tR~!tR,;rregions_wf!t=~!t='9!ui$_ctx!t;~!t;'=!t;%globals!vk~!vk,!t?$area!t=~!t=+<!uV&roup!t>~!t>3shadowI!}`=Z00C56Stdlib6ZArith6BinInt1Z2le!~B>Z01!s`>t!sB<3pow!s}@2!v={<!v=&Kit_B8rrepfoot!~282eq!~1u3Lib3Mem2waC:!uYy=!uY/2<WithCeiling0@rgrp_!#3H$_addrC!#4{7notC4ELinuxProcessSemantics?!s<2>Riscv!sE+5wview!vSw5Image5psegsK!#8\B2!#8~;4list00!sF=pro!#7pu!#<N-:s_reserved!~c~!~c,ef!t>+!~c>N00!#?;~6!z3%00C3!#?;$4base6lookupI!s:'gma!s'%00C!#?c%7n!tw%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%!x@~c9s!|b&!zXE1!tV~c6r_base!#6u;6modulo!tQ~c5r_len!#8G<add!tM~c;round_up_pg!#44v7!#6H%=!sD%c!s4%!#3T<bool!#3T~oc;ranges_freeK!tVA1!#;,8or!tpu!|#'!#45'5lr_lo!#3h~4area!w2~!t1$ptr!#4-'decidable;prod_!#4L%!#4e2Z!#4e;>!s]$!#4h3!#5-,Z!sD-!uM~7s!#G%$!#A<9x00C!yo;3fst!sC=snd!x`~c5rkin!#=C~!#6Q$kindK!u=~!u=&3!|'~c4ghdr!vH~loc8s!#LH%I!#6vu5Cells4cell!#Hbx4Step8rw_cells!#<0<of_natC!uY|:!tN$_size!u]|>!u]'_bound!#KN~!#KN;!tQ+!sl$'!w734Znat5Nat2Z9is_nonneg!w\<>pow_po!sN'!#4v74True!#RG=:pow!sf&K!#Ot:1!#>#;:comparison!t2>7!sL%!#=>=list02I4!sg&9micromega:ZM!s1';!s|%!wp$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!sr76VarMap1t03!sD@!w67!sD,!w$75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!#Dz<uni!t\?4kind!u~8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!z8F3Op203K!usA1!smI5!t_E3!#hDF!uOF!sIF7!x_<8B!va&!sH6!{n-CZ!sT$Checker_sound!sXA=!sX0!sR6!{D&4find!#Iqy;!#8K,8!sR$_on!#6X73and!#Rvt!#XY54RCTX!t6~!t6'?rctx_head!#?4%!#=_u3Arr6u64arr!#Nz~!uF$7actives!t7~!t7%6usage!vN|5u8!vM~!vM+:unmap_seq!vP~!vP&8bounces!t8~!t8&>ctx_tail!{:~Arr<!{:%!#Ep%!#\5;mul!#Q,;6length!tp{;!y\$!to&!#4~66eq_!#=_>3nat!#Yh{!#6u->!}n&_!v/y!t@6=!}w%!t?~!t?2A!|z,!tC~!tC2?!}''!tAz!#tZ7<!#tZ&_ctx!#=i5;ZifyClasses7rew_iff!sMB9and_morph!sOB!{8$!suD5mkrel!{y88iff_refl!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#R\~!#R\9>r!#5;%!sj$'!vP9!#3K$_r!#E7D5!u9~!u9;=r!#5\$!u8&!#B2~!#B2$6RMLOCKK!#7{u!#\J-2!#<6~!u?$2wz!vM~!vM';RNEED_LOCKS!vR~!vR$4!vR~!vR&b8!vR~!vR':RPAGE_SIZE!vQ~!vQ$!#L\~!#L\&8RGOT_SSP!vY~!vY,SSP_GUARD!t<s1P3Rnd8rr_guard!#<Z~!#<Z'>!#<Z'mlock!tB~!tB,;!tB+nl!t?~!t?,=!t?+pgsz!#@R~!#@R5got!x8~!x87!yTx!#pq/conc!t/~c7a_checkC!$G}?;bv_unsign!$2}t!}B%9rr_secret!#8G~!#8G$pw!vp~c6a_next!t1~c8a_nslots!u>~c6NSLOTS!u>~c8AREA_HDR!t3~c9META_SIZE!yp~!yp%:meta!#Wqx!uH/<get_!t9$re!~{~oc4aadd!#@E~ell05!w]~!w]%5zero!$LJ~!$LJ&9rarea_rep!#9~~!#9~'!#<[+area!#t<?!#oKD!#v{%5!sOK7!#4&~6m_prev!t1~c6m!#7M~!s>$5m_mem!t0~c7m_avail!t2~c7m_freed!}]~!}]%9meta_wo!#B0~oc6g_meta!#g+;4lan!tO~oc<g_!#dq$_id!$]W~!$]W&:rgroup_rep!$,Z9x!#PI|!#G^:ro!$Lkt!$Wl&5wr_at!$:W~7cellva!$Gk~loc9cell_rea!zM~oc:get!$_t%K!vQ~!vQ+1!xe{8bytes_at!|b~!|b';r!vP%!|c%!#;w3!$-v23!|m~!|m,?r!ux'!s^%!~2~!~27known!$/rH!$-_E4!#wM<sub".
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
Proof. ltac2:(KReplay.run1z (kr_t_RMallocKit_B2 ()) [] "#+@up%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000p,4CE__O1g001a!s4/3Lg0051S10g005TS11g0062S12Q!s%1g006WS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g007<S1;Q10Q11Q!sP%<O1S1=O1S1>pB1000Q1:Q1>i201xpB1120g007^S1?!to&p,4RN__f2f1O4g009GS1@g009bS1A!sJ&f3O2Q!s<$;QS1B!sY'3f2O3!s>%=>S1C!sq+!sT'>oS1D!sT6@^S1E!s7$2g00BNS1F!s4%!s$'g00D>S1G!sU%D\S1Hg00E8S1If0O2S1Jg00EVS1Kf0g00F2g00FOS1L!ve$!v]&MQ1LQ!vO%NO2S1OO2O2S1Pg00FmS1Qf6f1!t9$H[S1RQ1>f5g00I5S1Sf2O1O1f6Q!s1'O3!vl%!s+%i211a!vl$1Q1GQ!sy$JPS1Tf7!sy&LTS1UQ!s|$g00LmS1Vg00MjS1Wf7!s|'3g00OJS1XQ!wx%YO3O1Q!s^'Q1VQ!sT'3O1O3Q!sG%!tW/!s++!tX$!xA36f4O4!sO/f0Q!xB,5!wl$Q!x=,6f5!wg$Q!x8,!sJ'D!sJ5E!s2$2Q1F!s/%!s$'!sz17f6!sz36!sz3!sJ,E!s2$!sz$!s/$!sx'GQ1PQ1Qf:f1O2!v<%f9!wb+f:!wm:!wh/Q1Tf;!se%!v~1;!wT+Q!wG9;!wG]:f8!wG5!v:+9f8!v:39!v:3:f9!v:+:!sE%F!s/%!w4-!se+:!se3;f:!se+;!sE%F!s/%!vw1>!vw-=!vw,>!vwJ?!vw7?!vwC?!vw]>f<!vw5!u}+<!u}3>f=!u}+>f=!u}%!s/$!vb+!sR+?f>!sR+?f>!sR%!s/$!vO/B!vO-A!vO,B!vOJC!vO7C!vOCC!vO]Bf@!vO5!uj+Af@!uj+BfA!uj%!s/$!v<&EfCfB!s=%!s/&!v#'F!v#-E!v#,F!v#JG!v#7G!v#CG!v#]FfD!v#5EfEfD!uU%FfE!uU/I!uU-H!uU,I!uUJJ!uU7J!uUCJ!uUKfC!#7v,I!wr&Rg00OlS1Zg00PLS1[!t]$GO2O1S1\g00PlS1]fJO1g00RSS1^O!#=,%TCS1_g00TaS1`!t`$;Q1`!sN$VFS1aQ1_Q1`g00VZS1bQ!sR$VnS1cg00WGS1dQ1`O4S1eg00WeS1f!sW$cQ!s?+gf1g00X>S1hfLO1O6g00YdS1iQ1`!#=n$j!zF&KQ1Ig00ZFS1kf1O1!uR'Q1Gg00[iS1lQ!s@%Q!#>3%!s%28!#>B$m!wj$!s$$S1nO2Q1I!t0&H!t0%\IS1o!t0-Hg00]kS1p!t,&g00^HS1qQ!sL&1S1rO2g00`0S1s!#Ck'!y;$g00aZS1tg00b:S1uQ1^!ts+rO3g00cbS1vO3!#7d&S1w!x=%i221r!xB$2i233rid!s3$!tx%_Q1`!s+'!wZ+Q!wU'Q1eQ1gf3Q1hfNO1O6Q!vm%!t,$xO3!sZ>2Q1hfO!sZ-1O2S1yO3!zO'_f5f3O3!u|$dB!vR$!v6$5O1Q!v1%5!v1%z!v1$d\S1{!zw$2!sR,3!sR+!#Bu%|O2Q1{!s`$2O2!uv%S1}!{D/i242r2!uy$4i254rid!s4%5i262r1!s2$6i274rid!s4%7!vI$[!uV$GO2S1~g00fCS20!uw&20!uw&~Q20Q1bg00gfS21g00iG!zg'Gg00ieS22O4S23g00j>!{&-GQ22g00j_O6S24Q20O4S25Q1fQ21Q23Q!s:+6!{N$k=S27!{N%Q1iQ20!{I$28!xx$laS29!wQ$`!{@'!wk8g00m;!uL%f3O3S2:!xW-jO3S2;!{5/mX!sR/<O2S2=!sF'pQ2<Q!{k%!wV$0!wV$2>!|j-Q1l!sK,!|8'U!{A%n5S2?g00oYS2@f0O1g011<S2AO3S2BO1!t2${f!w,$!xh$0O1Q2<O!#IM,S2CO2pB012!xh+i282a!{a%8!#6<&~g012`S2D!x%'D!x%,DQ1b!w5-DO4S2E!wI1!s:$Ff1g014CS2G!wI-D!wI%HO3Q!wD/!vb%2B!s+$!vN2LQ16O1S2IO2Q!vJ%!vG-!s<$1I!~0'S2J!uV592gh!uP$9i2:1b!s1$!#B_'!#:=2KfIO4f!zr%\Q1]fLO1Q!#7H%!~bD1!~--jO3Q!#3d&!#3_$!#3XWQ!st%!#3NER!sP%yO3Q!~'1!}}%!}u%!}o%!}g-!}C%!}W625Q26f1Q27!uH&28!w{2!t^<Q!|2%Q!|2-KQ!z85!z22Q!z,:2EQ2Ff1Q2G!tW'!yT4KQ!xf5!x`%!x[1!x0JP!x0pR!x0LS!x0|P!x0YR!x0-L!x0hP!x0:L!x0F!}c5OfM!}c%!xDGR!xDpU!xDLV!xD|S!xDYU!xD-M!xDhS!xD:M!xDH!w>PV!w>LW!w>|T!w>YV!w>-N!w>hT!w>:N!w>D!|Z5SfQ!|Z/!wRGX!wRLY!wR|W!wRYY!wR-O!wRhW!wR:O!wRF!ubJX!ubYZ!ub-P!ubhX!ub:P!ubB!z45WfU!z4%!uvGZ!uvY\!uv+!ush[!us9!tTC]!tT-!vCBGQ1Zg015hS2QO1g017IS2RQ1Wf[f1f0O4S2S!sL$@Q1Hf3f0O2Q1Kf0Q1pf3g018kS2Tg019KS2U!#Xt%2S2V!#6m$Qf_f1!tG01S2Wg01;0Q1Wf]f3f2f1O5!t,%Q1If3O2S2XQ1HQ2VQ!#l4$g01<Xf^f]f4f3f2!t\,5!t\05Q2TQ2Uf4!tR%O2O2fIf1g01>\Q2U!#Qt$!t4%!sP&!s8$!t-$?AQ1MQ1NO2S2Y!#W7$Q1MO2S2Z!sX&1N!t9$!s1$O!uH'S2[!s/'\!sN'!s\$]g01?iS2^g01@E!t&%f1O3pB0000i2;2Ha!w\$;S2_Q2]Q2^!sf'O!vM0;S2`!u:$@iS2ag01ACg01Ai!t9'O2Q2ZeO1S2bQ2!#[C%Q1Gg01BJS2cg01BjS2dg01CVS2eg01DBS2f!sI%DkS2g!s1%ETS2hQ!s%'g01F3S2i!#PB$jO1S2kO1S2lO2S2mQ!sf$Q!sa$Q2jO2S2n!s4'iO2S2oO3S2pO3g01FRS2qO2Q2cQ2dQ2e!sb1kO2S2r!s:1hQ!tF$2S2sQ2oO3O3S2tQ2q!wn$G>S2uQ2dO1!s?%vQ1Z!s5$g01G^S2w!uD%H<S2xQ1Gf2O2S2yf1Q!s5%!ys$zO4S2{g01HZS2|Q1G!sd$I8S2}g01I\S2~!s;'JGS30g01JfS31Q31g01KFS32g01KfS33Q!sQ&Q30Q!sG$Q!sB$LJS34!sB;nS35!tt%MYS36!wv$!#tu%2S37g01N<S38Q!sA&3O2S39O4g01NcS3:O7Q!t&9Q!s}$Q39g01OCS3;g01OjS3<!s<$7!sv%g01PMS3=!t>+>O3S3?O4Q3:O7O7Q1XQ31O1Q2}!t29!ui8!t`@g01Q2S3@!uD$IO2S3AQ38Q37!tC&S3B!uHB?Q38g01QU!s4$!so%MO2Q19O3S3C!u35!ttVQ!td&9!st&!w'CQ3;Q!tI-S3DO8O8g01R8!s^,2O2S3Eg01RZS3Ff0f2Q2aQ1tQ1vO2S3GQ1RQ1tg01SLf0!#|7$vO3dg01T8!vM%f1O3S3HO4S3Ii2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x1pB012?i2@4__x!#8Y$@i2A4__x3!s4$AQ!#3<&!#6U%1f0O2S3J!#6X'1!|V$3K!#Gi'HQ1I!s:%L!#Y3$f2!#~t$O!sI'3LQ1Kf!s8'!#Bd3?!s+$@!s+$Af0!#76%:O1O1f;f6f5f7O5i2B7__arith!uI$Bi2C6__sat2!s6$Ci2D!s6%1!s6$D!s<'E4cstr!s4$Ef3!uF'MO!uf%;!s+$1g01TWS3N!#9O$!tP&3O1O1O4eO6i2F2H0!sj$Fi2G2HP!s]$Gi2H1H!s1$Hi2I2cs!s2$Ii2J1A!s1$J!vg$ZQ2QO1Q2SQ2WQ!#<>$\f3f2!#nM0!uv$I!s+$Jg01VCS3O!#lS,[!w5&!#y;'[fYO3S3P!s<$!#uX'YO2S3Q!s:$D!sP2R!s<$E!s5$2S3SQ1F!s2'TO2S3UO2S3VO2S3WO2fUQ3OQ3PQ3WQ1@!u+&Zg01V^S3Xg01XFS3Y!t0+O2O4Q1@g01Z9S3Z!sS$Q1pQ3X!#kl23=!$'0,3[!s,%\O1S3]!s2%^O2S3_g01[XS3`f[O1!t%$Q!s|F3=Q!#4}&1S3aO1S3bO!#lu+3cO1S3dO2S3eg01]AS3f!t-+g01^iS3g!t3G!s+&!t6&hO1S3i!t6,!s<%jO2S3kg01`GS3l!u=-!t0B3=Q!ss5mO2S3ng01b3S3o!ss&!wZ&!tz@b!sp3pO2S3qg01c]S3r!sp%O!$#9'!ys+\fZO3fQ!zl'Q3XQ!x\,]!x\&!wY&]Q3_Q3`f^!wp1]Q3eQ3f!s=-g!s=&kQ3l!s=6nQ3o!s=&!tE%]Q3qQ3r!s:%!ts,!t/'^!tF&_!tF1^!tF&_!t/1^!tF&!s=5!tF$_!tF-^!tF&_!tF,!v9-`f^O3f0!t<&`!tS&a!tS1a!tS&b!t<1a!tS&!s=5!tS$b!tS-a!tS&b!tS/!t,'b!t,&c!sn1b!t,&!s=5!t,$c!t,-b!t,&c!t,'!uX-dfb!uX-d!t:&e!s{1e!t:&f!s=4!t:$f!t:-e!t:&f!t:,!sU'f!sl&g!sl1f!sl&g!sl-f!sl&!s:$!t~0hff!t~%!sb$h!sy&i!sy1i!sy&j!sy-i!sy&j!sy'!sS'j!sS&k!sS-j!sS&!s:%!tL,lfj!tL-l!s`&m!s`-m!s`&nO1O4g01eMS3sQ1Wfn!yS&oO1f=!#Lg,Q3_O2S3t!#nK%3_g01g2S3u!~D$5O1S3vQ2Tg01gOS3wQ1:!sl&O2!#L\$!#<k&!t5%o!x0&pO1f:!t50eO2S3x!t5'eQ3uQ!t$$Q!s{&!sZ$!s{2g01goS3yQ1Wfp!w2&qO1f7!t$0kO2S3z!t$'k!sz'=!sT&!sz%!tu+!ss$q!vY&rO1f4!ss0nO2S3{!ss'n!ss-!sT$!ss0g01iSS3|g01ioS3}!uA'`fs!sL$3}!xU$!vz,!uk+f0!#G,$~!sr+i2K1npB012Kf3Q!#M&,!s%~!s%BlO1S40O1S41O1S42O1S43O1S44!#88145!s71O1S46!s957!s958!s959g01jNS4:!#?t&sO2O6!vg;Q49O1S4;O2S4<O2S4=!xW+|Q!wX,fft!wX/!zE/!wI,!wD+!tR$l@S4>!tR't!tR+!sa-!t?%?!t?5!z8$u!t?/!z\0!xk%!tC47g01n1S4@!tC'u!tC+!{C147O1S4AO2S4B!tK8ofv!tK/!{40!tK>ofS4C!tK'v!tK+!se-!tC%D!tC+O!#3|%u!#=K0wO2S4E!#:B-u!#4+%wO1O4S4F!s@0eQ3f!s@'G!#5o+u!~O&!s@&H!s@0!}t$!s@&I!tT,qQ3r!s='JO2S4KO2S4LO2S4MO2fLQ3XQ4EfI!#K;'Q3X!#Zk-Q3X!#H`$!uD-xO!#\L%!~Q%21YS4Nfyf1g023KS4O!#3D&!#B>6!#CQ5!#Dp-[!{f5P!s/'Q!s>1Rf1O2S4SQ1Kf1Q1pQ4R!ty$h!s%~2h!|n$!s$aS4TO1S4UO2S4VO2S4W!#;E$!uA13^O2S4XO2O2S4Yg0242S4ZQ4SQ4W!sQ21Gf0!zx$0Q3^O1S4[O2S4\!wc$4[S4]!s\$SQ2ap-0Q4SO2Q1R!s1%Q4SO3eO3g025AS4^!#Q6&K!s{/!s4$Q1Gg025fS4_!tJ$f0O2O1i2L1y!sM$L!sS%S4`f1f1Q2aQ1G!wh%aQ4VQ4\g026DS4b!#RD,!s%+p!t=0!s19p!sS&!t$$g026jS4c!tg+7MS4d!#S&$0O2O4O2i2M1m!sc$M!~5%S4eQ4R!y=$aQ1GQ4RO2Q4UQ4[g0281S4fQ3}!tc,2TQ2T!t[:3}!sj&!#3F&!us'gQ4TQ3^!sD&3^O2O<OBO<O6f0O4Q4YQ!|,,I!xX'mO2S4hO2S4i!#3a%4h!#3a%jQ1OO2S4k!y9&!sG-1LQ17O1S4lO2S4m!#42%S4nQ4ZQ4iQ4k!sU1!u4,4lO1S4oO2S4p!s]$Q4]!sX$i!y9'i!y9,iQ4i!y9$Q!y4,H!v50H!s=&4_Q3JO1!x|1qQ4jQ4pQ!xf_4e!v/$h!w~'hO!$2-&!s=$O3eQ4AQ4oQ!x0N4gQ47Q4l!sz'lO2O<S4rOBS4sQ1OQ1O!sA&!v?$!t=%!s=$O3eS4t!xA$3O4S4uQ4n!xD7jO2S4vO2S4w!wL'v!xD&x!xD&y!xD&!sG/!x<$z!x<+{!x<$wQ4y!sM1!x+$|!x+,wQ4w!x+'w!x+,wQ4w!x+C4qQ4xQ4|!wjdvQ4v!vn'v!wj,vQ4v!wj-!w%$}!w%&!vg&5O4S4~Q4{!vg7dO2S50O2S5!#mL$pQ50!#?R$5!#=N$S5!$^$$Q!sG/!#AG$!#9z-3hO1S54O1S5!$A7$56O2S57O2S58!w7'59Q4ZQ51Q53!su7!uj,56O1S5:O2S5;O2S5<!wR+51Q51!wR&51!wR+!s=$!wRF52Q5<!wRc50Q50!wR&50!wR+!s=$!wR$<Q5;!t393u!t3E!sJ$Q!#73&Q!#7-&Q4dQ3u!#7%+!sT$!#6|%Q3vQ3!y5'3vO2S5=Q4;Q5:!}mS9Q56!uQ'6!#6_$S5>OBS5?!yl17O4S5@Q59!yl04XO2S5A!|Z'X!ya&!#Dh$S5C!ya&!sG-!y9%!#Cl&S5E!y9$AQ5C!sM1!xv$F!xv,AQ5A!xv'A!xv,AQ5A!xvGBQ5F!}JdXQ4X!wl'X!}J,XQ4X!xv,!v\%G!v\19O4S5HQ5EQ2YQ2\Q2_Q2`Q!#u5'!#r]%!#rV&!#r7%1O2S5IQ!#r,%!#n|m!#n-%4RO2S5J!#m9/S5K!#m<G<!yH$J!sp&3^O2O3S5L!#nuK!t5X!#4/$3c!#3w$MO2O3!#nk+5NO8Q3EQ3I!#mb$!#mV$!#mM$!x5$?!si$!zx$4R!#Hf+!#DE$!#Db4!t-$!za$O!#lR-f0f:f8O2S5P!#l-&N!#kv$7!s6$Ni2O!s6%6!s6$O!s<'P2B!#k@$P!s+5i2Q3Ha!sE%Q!#JZ+1!tr%!t`$3X!t`-Qe!#le0O4Q3OQ4FQ4Mg028VS5Rfv!#M--fEg02:XS5SQ3}Q49Q3}Q3Nfwfv!sJ$~O4!#3_%!vA+3_!vA-=O2O2faf1!~[,4!tm$S5T!tp%5BO2S5U!~N&!s;'D!t}%V!~B$TQ5U!sA,F!~6&TQ5T!~6'T!~6,TQ5T!~63!#Gn2!#GD%4a!~=&5G!#DJ&S5WQ5VQ!#?5%~Q4{Q!#4j$!}:N!}0y5L!#w8T!{k%Lg02;6S5X!}w,!#8H$Y!s4&56!};%Z!{|0[!}@,D!|/N!#Qo,!x4'\!#8E'!xh%]!zZ&!#7o%^!|4/Q!|+'!{d%!{p/!{j;!{c&5^eQ!#R`$Q!x3~!x3,!v?-!#3HH5\Q!~p1!ub^QeO3!~$1Q3N!}p'4<O4e!#a++wO1O2Q!#]P+wO2O6O6!~W$GQ4LQ!~R'!#X@&fAQ!~M7e!~M9e!~M-?!~M550!xc%!#Qf$Q5!xa$`!~M&!s;'8!xx%a!~M$_Q5`!sA,<!~M&_Q5_!~M'_!~M,_Q5_!~MN2Q5<Q5?!~M,bQ5a!~M~!~M\!#;n2d!}Y%c!~c[cQ!~=2d!~=X50!~=-!w|&eQ!}yw!w_~!w_+!u{-!}yJe!}y~!}y,e!}y1f!}y'>!}y7HQ4Kg02;YS5f!se%!#b~&f=!}~'7!}~/!#fk'!~&5k!~&-B!#=Q5v!~&%g!}R%4xO2S5h!~&&!s;'z!y+%i!~&$gQ5h!sA,|!~&&gQ5g!~&'g!~&,gQ5g!~&M!#S4%}!~&,jQ5i!~&~!~&lj!~&%k!~&[k!#HU&lO2S5l!~50m!#=LXv!xg-!x/&n!~5x!wj~!wj+!u{-!~5Jn!~5~!~5,kQ4A!~5'=!#mZ&2Q!#pi+!~5/IQ4JQ!~0'!#mn&f9!~08n!~0=n!xG-D!~06h!~0%o!}X&jO2S5p!~0&!s;'m!y#%q!~0$oQ5p!sA,p!~0&oQ5o!~0'o!~0,oQ5o!~0N!#c&$s!~0,rQ5q!~0~!~0lm!~0%s!~0[sQ!}}2t!}}Yh!x\-!w|&u!}}x!w_~!w_+!u{-!}}Ju!}}~!}},n!}}1o!}}'C!}}2fL!#xH+f8!}J-q!#x&0q!#x&&rfx!#tL%!$4[$!w3&!#^u+!#e`$pO2S5!#<x%wQ!#U=&5!$#^$5O1S5xO2S5yO2S5z!~%&!sN1IO2S5{!y6%|!~4$wQ5z!sL2!}\-2IO1S5}O2S5~!~O&wQ5!#i`&5!#i`+!s=$!#H]MyQ5~!#e;cv!uJ$!#bh$!#ig+!s=$O3eQ5xQ5}!#cdR5Q2I!#sc&I!#sE15|!#4A~!#4AjpO2O3S60!#4AY60!so&!uu$3!#`,4!#^tN5!#?E,!z6%!}_q!}]/O4!s$,i2R2B5!sP$Ri2S2B4!s2$Si2T2B3!s2$Ti2U2B!$Lp$U!sP%!sJ%!sD%!s>%!$:J,ofmO3ei2V2C6!t?$Vi2W2C5!s2$W!#k;$n20010!s#$12!s/&!sF$Hi2X2C!#=;$X!sR+1!sR;Y2C!uQ%Y!sREZ2C!#lW$Z!sRE[2C!#xn$[!sR=Q3OQ3QQ3VQ!$L&-2=ZS61Q2cQ2Qg02?DS62g02@eS63Q1IO1O1!{U$QO1O3S64!$0;$!se,BIS65!se+D8S66g02EYS67!se68!se3G=S69!se+HkS6:Q63Q1n!s`3;!s`3JLS6<!s`%Q!s[$g02L8S6=!s`3>!$J5,6=!sX+g02Mf!xr&!sY3?!$E4+!$PS'ZO2fM!so&\Q61Q!v&1]Q65Q!uV1]Q69Q!u/1]Q6<Q!t`-]Q6=Q!t=/!sO'^!su5^!su5^!su2^!su/!u2-^O2f0!sJ&`!t$5a!t$5a!t$2a!t$1!sM'b!s`5b!s`2b!s`,!t`-b!t`-d!sk5e!sk2e!sk/!sK'f!sK2f!sK'!t6-f!t6-h!sV2i!sV'S6@!$8q+i!xJ5i!vQ'S6A!s<0!u,%S6B!s<0!t3%S6CQ6@O2S6DO2S6EO2f@!t%%f=!#6F+61!#>x/61!#>x%6!$kk,g02OEfm!#>v/!#|m-=Q12Q!$7+16Ff1O2S6G!#>>'6F!t%$lO1S6HO2S6IO2S6J!vo%!sN11LQ14O1S6KO2S6LO2O2S6MQ4ZQ6GQ6J!sT3!#<V+6KO1S6NO2S6!#wR%6GQ6G!#?<%6G!#?<'!s=$!#?<L6IQ6O!#?<b6F!uz$aQ1GQ6FO2Q6HQ6N!#?,Q2lQ6K!sk'K!#?,16MQ!#>[~!#>[0@!u>'S6P!#>PZP!sm'K!#v>06Q!#>S'6Q!#>SL6F!{3,!yM%Q6M!#v/13!zV%!#=%$!#>[$Q!{r,!#u<-61!tf%2O2!#u976AQ6Ef@!}R%f9!tU-!$uM/Q6!$uN%Q68!|b0Q9!|b4!$AA-!s2+12Q4PO1S6SO1S6TO!$>r06U!uG%V!u-,U!$@}&!$r}$6WO2S6XO2S6Y!||&!sS01L!$n'&6Z!|y%[!|y$VQ6Y!sQ3!zU-!s\&1S6\O2S6]!|~&VQ6V!|~'V!|~,VQ6V!|~NXQ6]!|~dU!v%$!|9%UO2Q6WQ6\!|~S!ve%!ue'!$8I&!vQ'O<S6^!}8/!#Hm~!#Hm2@!uP'S6_!}8[_!$$],!xs&`!}@0a!}@,a!}@NU!}@-!yl$Q6[!#Hm/!}895!}815!w0-!}=<BQ6Df@!#;S$f5!tR-9!}=19!}=';!}=0Rj!#:yB!}@%6S!}01O1S6b!}2%c!u$,bQ2TQ43O1S6dO2S6eO2S6f!},&!sN03vO2S6g!}$%h!}$$cQ6f!sL2!zL-3vO1S6iO2S6j!|{&cQ6c!|{'c!|{,cQ6c!|{NeQ6j!|{db!ur$!|{%bO2Q6dQ6i!#S&R3Q3vQ5=O<S6k!|d/hQ!|d~!|d8bO2S6l!|d[lQ5Y!|T0!#ge+6m!|TNb!|T-!y@$Q6h!|TF9!|T19!z&$!|O=CQ6@f@!#Df$f1!tM-<!|O1<!|O'>!|O0T]!|O=!|U/!|d6\!|a3!|m1n!|m%o!uA,nQ!|e%pO2S6q!|e&!sF0!|e%r!|e%s!|e$oQ6q!sL2!|U%t!|U&oQ6!#h9&6!#h9+!s=$!|UNpQ6t!|UdnQ6n!|U'n!|U+!{t1s!{t~!{t9nO2S6u!{t[u!{t3v!{t,v!{tN!#n7,!xO%Q6s!{tF<!{t1<!{t=f@!#NP$f0!tD-=!{k1=!{k'?!{k0VO!#9<?!{Y%!#CC4w!{H%x!tm,w!{H&yO2S6!#eB%!sF1!{H%!#eB$6|!{H$xQ6z!sL2!{H%}!{H&xQ6x!{H'x!{H,xQ6x!{HNyQ6}!{HdwQ6w!{H'w!{H:|!{H~!{H9wO2S6~!{H[~!{H270!{H+70!{HNw!{H-!#c[$6|!{HF=!{H1=!{H=!#cM+\2G!#b@$\i2]2G!#ax$]!#bLD^2G!sz%^!sRE_2G!#ax$_!#axD`2G!#ax$`!#axARQ3UQ21!%IX4!s:%!%IX,]!%IX'fLf2!s}$3Q!#^I+g02XCS71f^f2O2S72!#`[-Q1pg02YdS73!%s>$2[HS74Q19g02\2!#`F+2S75!$in$!#`h-]RS76f^g02_6S77!%t@$!sI,2!#ae$`YS78!%t6$O1Q64O3!s$$4!xF$!y'%!%7J$g02b>!~O$79!u5&_!}&$pQ71f`f4O2S7:g02caS7;O2Q3ug02eFS7<f!tq$=O2g02flS7>f`g02hXS7?!s0$jAS7@f4!sq$;Q7=O2S7A!yT%!%4y&i2a1k!z?$a!vZ'!sU$2!#>%8!s%,aO1O1S7B!s,%C!#5Q/7D!%Dc%Qg02kbQ47g02mCQ47O1O2!#d;,7E!#a'2^Q71f_f3O2S7F!w{2Q73f2O1Q!w[4Q76f_Q77f2!wQ5Q78!%LG%!wL6!w8+`!w8,af5O2S7GQ!w3$7=O2Q7>faQ7?faQ7@f5Q!vb3!v]0^!sm$FQ!uz$!uV%g02njS7H!%-O,f4f3O5!#df,7G!uc64!uc;aQ77f4!uc94!ucDc!uc,df8O2!u`1dQ7?fdQ7@f8!u`Aa!sj&bf6O2S7I!ui/!tA3d!tA,ef9O2S7J!tD1eQ7?feQ7@f9!tDAb!sm&cf7O2S7K!tD,Q!w$,dfbf8f7!w$$!tU/f!tU,gf;O2S7L!tU1gQ7?fgQ7@f;!tUAe!sm&ff:O2!tR-!#fi'eQ7L!xA6:!xA;gQ77f:!xA9:!xA2S7M!xD5g!uR,if!~I$N!uR,S7OQ7>fiQ7?fiQ7@f=!uU+S7P!uX1S7Q!u[0L!uU$S7R!uX$S7SO2f<!s=$M!#TA-71fhf<O2S7Tf0O2S7U!#B7'7T!#B7%!v-5;!v-;hQ77f;!v-9;!{I31!#C4+30WS7V!$&:&if1f=f<f;!#CD+7N!#65$W!#<C'7NQ2TQ46O1S7XO2S7YO2S7Z!{+%!sN11LQ55O1S7[!v['\Q4ZQ7WQ7Z!sQ3!#AT+7[O1S7]O2S7^O2Q4_Q7WO1S7_!#ByG7YQ7^!#Byb7N!u]$a!yI$NO2S7`Q7XQ7]!#TuR6Q7[!sn'[!#hr17\!sk'!$a^2w!s<$yf1g032JS7aQ1GO1O4S7b!#D#w9!%Q\07c!sVB7!#Cw+39!#Df%!uU$3S7d!$$\4!tb:!t5X1n!#j>07e!#E'B!s+$@!wy'@Q1Hf!$RT$7f!z?'f!z3$2S7g!#<M&1H!%Op%7hQ!%OC$pf1!tK%!s<$i!#Eb-!s+$@f0f3Q71fkf?O2S7jf1O3S7k!#E|,FO7!#Cj$!s+$!#Vr%7QQ7S!v_$9f>Q7OQ7PQ3M!tz+!#4U+jf>O2S7l!ty$Q!%;s$3]O1S7m!tx%nO2S7o!#Nb/7o!}b$8O1S7p!u2%Q!~M,kf1f?f>f=!$4t/1pQ7j!t3+7mf3!ui%q!vS%r!}l,qQ7pO2S7sO2S7t!~_&!sF1m!vO'u!~W$rQ7t!sI2!~W/mO1S7vO2S7w!~W&rO1!~TIsQ7w!~TdqQ7q!}d'qO2Q7pQ7v!~QS8Q7m!sk'm!~Q3u!sn-!%a]1!%bJ%g032hS7x!s1%3Q!sn'S7yQ2nO3!%a_%Q!%bI7!%b>&!se$Q7yQ2s!sX3!#3r$!s7$!#3v'{!$5J|7dQ!$cb-!u@%zQ3>!#=0${!#4$/!~nM7{Q7z!$5P6!u7o!%^e$>!tkI>!tk$!#mX&!#`g'5!%@G'S7|O2!u#57eO8!#4qH!s+$!%]X2!|T$gQ!~[%}!#R\/7}!}6+Q1@Q2XQ1Kf3Q!tU$!#5;&2!#JZ$~!sA%1pf2!#5;'!#58'!#5>1!s+$Af0f5!#5F$mfAO2f1f4O5!#5B<!t~01pQ7l!#BL$3uQ7<f2O2S80O2S8!%]V$8!#4p+81Q!#4h'1Qfkf1O2S8!&Jz+121e!t'&!s\1!#Ay176fjg034:Q7?fjQ7@f>!tV$;Q80!#4R%8!#JA1!s[+5]Q!sB<7@!sB4!#R1$38b!s@%1!s@4:F!s@4!$5L$3;j!s@-!#O^&!s$-!#C@'Q!uyM7>f!s|$2!sd=O4i2b2Hk!wr$b!s+$af<Q7RQ7E!#a8-!#Es$7DO2S8!#}p08!#}p&7E!t5-!#E0?!#C~$!ss%6!xE%7!zz+86!%1~$88O2S8!&[D%!sF2l!w~':Q4ZQ87Q89!sI3oO2S8;!#9B$87!#9BI88Q8;!#9Bb86Q8!%&a&86O2!%1Q,!#8\'8!%z2$!#D/4!#Cmy!#C71DO2O3S8<!#7%Y8<!$Rv0!#5$/!#BqR!#Bc%!x{$!#`R08=!xX+Q!#BU6Q!#BA@!#`q$c2A!#`9$ci2d2A!#_q$d!#_qDe2A!#_q$e!sR'1!sR6212!sx%!#b;$8i2f2a!|[%fQ3ReQ3OQ3SQ3TQ21!&%?4!s:%!&%?,]!&%?'fH!#`;'29Q1=!s%$!#[B,F!#4=/_g03=US8>!#Zw26!&K8$!#\6'8?!#X6$!&V3$3?8S8@Q74Q1!#u<%LQ7BO1S8!}7$Bg03?VS8C!&Z8$O2i2g2w8!uT$gO2!tg6_Q7:!tg0`Q8>!&R\$O1Q!tK/Q8BQ8C!&Zp$!%4y%gg03A?S8D!#[>'4f0!t,0aQ7I!t,0bQ8>!&S<%!t,85!t,%!sh,bQ7K!sh0cQ8>f6!vS3!#7'2!s|+!vK'1O2Q8AO2Q8C!sd$3Q8D!#YC'4!$AK,7J!t=0eQ8>f8!t=33!t=C4!t=-9O1O3g03BmS8E!wG3fQ7T!t?0hQ8>!#Ut&S8F!vC7;!wJ/f5!#Z8:76fgQ8>!#Yq26f5!u41S8G!u755!u7-:O1O3!#Xg$8Gf!#>^&!#XT<8!{R+6f6!vH2!#Wv-CG!#9i:!#Wi44O1S8HO2S8IO2S8J!#Wi93=Q14O1O1S8!$:c%S8L!#Wn%8J!#Wn<8KO1S8MO2S8NO2Q!#WfI8IQ8N!#Wfh7`Q8HQ8M!#L0R4Q8!$AO&8!$AO28LQ!#:Rq!#U]W8!$@u18O!#9u'8O!#9uR!#U_/!xR'!s?$!#US-!s?'!#9ySf0!#9{$h3H!#66%hi2i1R!s1$i!#sBB!}H&!#:I512!#9u+i2j2H!#C@$j!s+$9!s+$:Q3Se!&DcC1!&;N11RQ2?Q2@!#5X$AO3fH!&9s$!xp$1@g03E;S8P!#9|$1kf2O!&cQ&!#E;$4!vz,!%2n'!sE$!$Ly'Q1Rg03FYS8Qg03H?S8Rg03IeS8S!#j@$!'%9$3KLS8Tf1O1O!&kQ$3M2S8U!#iP'1kf6O1f3!#Ri$1=Q67!t[$2u!&~x$8VO3S8W!#f}$!&'-'LQ1mO1S8!%[@$8Y!#LZ0i2k1v!xG$ki2l1o!s1$l!#EX%!uj$_!&f='|!ua8z!uX&Q8QQ8RQ8S!#kE$f2O2Q!uD-Q!u?%!#mv$kf7!u?&!t}$!tc3!t^%!tY%g03NSS8Zfaf_f5f4O4f0!th&a!&hS'z!wK=!&lp$8[!tt4ff:!tt<!#lz$kf:!ttKfCf8!'$P,!&>L$!u\$!#Q3%!&ad&!s;%Q!&nC4Q1o!sU-H!vE,!u>&7!u>%\O2Q!&n/2Q1tQ!&m}'7O1Q8\O3Q!&mx-!tc08!tc78!tc<8!tc48O1Q8[!tWC!sL&!tW/Q8Zfffdf:f9!#@w$!ta':!ta7;!ta<;!ta4;!vF+;!vF%]!tmC;O1Q8]!tm1!tO2<!tO<<!tO4<!tO+<!tO%^!tOC<O1Q8^!tO-Q8Zfjfhf>f=!&f{'!tY'>!tY<?!tY4?!tY+?!tY%_!tYC?O1Q8_!tY/!t0/@!t04@!t0+@!t0%`!t0C@O1Q8`!t0+Q8ZfnflfBfA!ua%!t:'B!t:4C!t:+C!t:%a!t:CCO1Q8a!t:,!st/D!st+D!st%b!stCDO1Q8b!st&Q8ZfrfpfFfE!u-+!s~$F!s~+F!#8C$!s{AG!sU+GO!#4%%vO3Q3O!#50%sQ1kfH!sK+H!tz%c!#5<<J!#9a&S8d!#5</xfL!#5<1S8eQ!#5?'w!u6&L!#5?$S8f!#5BD!y3-!ts$!w%2HO1Q8cO!%_0$!t{&!$-M%!t{&I!uE%!#n=%!'%'0vQ1S!so&JO1f1O2O!'%72i2m1i!tY$mO2!vO&tQ1kfIO1Q8gO4fB!tn,J!tn4K!vu+K!wq'!tw;L!tw%h!tw7y!tw,M!tw:!tr+!tM/LO1Q8h!tD?M!tD%i!tD7z!tD,N!tD@!v6&x!tn&Q8i!zo1N!u|+N!u|CP!t^%j!t^7}!t^,Q!t^A3O!w[,P!w[4PO1Q8j!tT&S8k!tW8Q!{K,l!tW>R!tW%S8m!tZ:S8nO2!#O\$8kQ8n!#NO$8lffQ8m!$|#4p-0!},'!#J&$!&Qh640O2Q2pO3S8o!#nl8mQ2tO3S8p!#nY=!#{Q$!s+%xQ1Gf4O2S8qf2Q!#{\+8rf1Q2zO4!#^tZB!#KHG!&Ps$!tN$s!#n7L!#_xG8sO3!#n'0!s}`A!t~$9!srK!v48g03PBS8t!sB7f6O6!#ouD8!$^O,2!s%f!$;W/!s%I!$;p0!}l%u!s93!s$US8vO2S8w!$$yK!#snF!#R?'7O3S8x!#efG8x!xX$!&Sc+O8!s$%!#sVLi2n4__x!$F4$ni2o4__p!#c{$o!~F3!#<S+!#~S$!#4\$f1f4O!&R3%K!&RL%Q1@f7Q1Hf5Q!vJ%yO!#Ay-pf4f5O2S8z!s[%8!%w4&!#<P1!#<\0!#t//!s+$n!s+$o!#7m%!y~~Q!#ww$!ySg!#A>0S8{!#7r%VO!yp$|!sF/f5Q1kfVO1f4f?fKp+01EO9!#Vk$i2p!%gx$!%/R$!&X$$C!s2%Q8EQ1_Q1_!&j%Hf1Q1hp+01B!#U[,!'1n&1HQ!'3z%!#9C$T!#AO&}!x&&}!s?&0O1Q2>O2S8~!#J\$O!&jl,0123fS!tf$!t]ET!t]&A!t]FSO!$0w$9!#t=$Q90Q!tN3fRQ3O!t=>S!t=&@!t=%iQ1`fRO!'YK$Q!#X['R!#X[%S91!tV,RO1Q8mO2S9!v&%m!#<`+!xE&R!xd$!tp$3O2S94O2fQQ3OQ91Q94fP!s1$2Q93!#<U>!#s#lBQ!#7y94O6!#4v-!$8>D!#4Q'!#3tM!#3X-@Q5]!#31$Hf1Q3K!#_@6!~=,Kf5Q8|O2!{x-O4!#_\,!{e1!#@@@!$;v3!$-~Z!vi:5!#;dC!#?7$>!#965!#8<E!#8w'>O3S95!wLUA!#8+6@f3!#8$$!#UO%KQ3K!#8'$3O2!wb<A!#7#/If5O2S96Q8|!wn/5!wn;!$Y<+!#b<%2O4i2q2Hi!tp$q!s+$m!#dl$r2HW!s6$ri2s2W!#:@$s!$Y0Dt2W!s2%t!$X\=!uz%8dQ8efE!#cr/!#O|%xQ!#On-!s>,y!#L_,4!#bd-3O1Q8V!$Ov&!$0J&8!%yL'!se1NO1f5!se/4!se0!vz%4O2S97Q1Kf4!so&O2f0!sp&{!sp&OO1f6!sp/5!sp66!xO$f6!t^'3O!sl&|!#L$,8O2S98!so,7!so&S99!sr/7!sr%7!sr&g03Pf!#q9&}f|Q98Q99f!$1w1!#KY$9O2S9:!$+v/9:Q6W!uQ&h!%M51!#8;%:O2S9;f1O2S9<!#UH%pQ9;!s_$S9=O2S9>O2S9?Q1@Q!sI1!$}2+9@O2S9AO2S9BQ4ZQ9<Q9>!sT26\O2S9C!$+m$9<O1S9D!#qzG9=Q9C!#qzb9;Q9;!#q=%9;O2S9E!%&V%!%%^-S9FQ9B!#NaD!#Nd;1O2Q8p!$>O:!sJ%2O2Q8o!$>A?wQ1GQ!#NG$!#Nk,5O2f3!#Nh+!#N`\!#M\E>!#N`%3[O2S9GO3S9H!$hTY9HQ!%'B/!$>\|9G!t3&S9I!sVA9GQ3;Q!#Q0q>!#Q0+7!#Q0m>!#Q0_!#<E:7!#<EF8Q!#NU7D!#M/&!#;mSni2u4__x!$lQ$u!#<%6!#</%!#L|%2!#7O$J!#5-0J!%0N0Q1@Q96Q1Kf5f!$ej%HQ8z!#M[,!'s$$f9Q!#MQ&!sU&!#M?D!#MEBu!#=J'8{f?!#E}%X!#Ka$kfX!#Kh0f6f4f=fAfMp+01GO;!#=b,!#=\$D!s2-Qg03R[!sc&p+01Af1fTfSf9fRfQQ4OQ9?Q!#6o19AQ!#6UM@!#6Uh!#6J$!%9A&!%9//9B!t$0!'/^+!$YN,!#5F&q!#54~!#54/9Q!#5%$K!$<\Y9K!#5%g!#4TH!#FX7!$++^!#Fd+7!}y+!'+S$3GQ3H!#J$%!~,HQ!}k80f3O2S9L!$>y/9L!}k6!#B_$!#XN&@Q!$Lj&9JO!$LcC!};%f0f<!}+&UO1O1f3Q1kfUO1f1f:O6!|o-QQ!#=t$!zK,!#L$j!#<?I9O3S9M!z1[M!z1:!#<vAg03TOg03U6!sx'>!sl,!$RH_f2f0O2S9N!xU1N!xU3RQ1Gf1g03UYS9O!$RC$!'t>,!$R%3!x-'3f<f1!#QM/Q!ss&:Q9Of1!#FA%O2O3Q3|Q1Gf;!tm$!#tL+p+01CfVO!tw$Q8T!$<F$i2v1z!uK$vf8Q9Of2Q!#Z#$!sN$!yH%HO:!%o94!#HO%6WO4e!s6-!&s#'99O2O1O4eO7f0O4i2w2Hv!se$wi2x2Bt!s2$x!#M|11!$F;11i2y2Hc!sR$yi2z2Ho!s2$!u%%!$FG$lO4Q8ZfufsfIfHO4ei2{3_H!#O,${i2|3RBC!s3$|!#O:D}3_H!s3%}!sSE~2_!$5[$~!sRD303RB!s3$30!$IS>!uj$312HB!sR$1i323HWr!s3$2!s_=i332r!se$3!wp%bi342H!s^%!#eW$!#^h%Q3Te!%,9,352TC!s^$5i363WG!sY%6i372WA!s2$7!$K#>!uS%82DJ!sR$8!sRE92WR!sR$9!sRE:4Hres!sT$:!vTBHi3;2WG!sR$;i3<2A!s2%<i3=2S!wm$3=i3>2G!tL%>!z8?!tL%?2A!sR%?!sRE@2GL!sR$@!sREA2CX!sR$A!sREB2WF!sR$B!sREC2m'!sR$!{T%Mi3D2s!|v$3Di3E<CEIL_RANGE__!xa$Eo").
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
