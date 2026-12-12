(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep Walk Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import F_malloc_free F_malloc_enframe.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Export MallocKit_B2.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import RMallocRep RMallocTree RMallocKit_B.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Plain Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMallocKit_B2 () := KReplay.lz_vm "#${<I99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec6M!s>$6mstate00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C:!v7yUnpW5Plain:R!v>%Rep5rmrep!tc25Logic3and!t\~!t\7;rregions_wf!tG~!tG59!u}$_ctx!tE~!tE5=!tE%globals!w1~!w17!tI$area!tG~!tG6<!uj&roup!tH~!tH=shadowI!~N=Z00C56Stdlib6ZArith6BinInt1Z2le!#30=Z01!s`>t!sB<3pow!s}@2!vG~!vG&<!vG&Kit_B8rrepfoot!~x82eq00C!#7fx3Lib3Mem2waC;!uj~!uj$=!uj/27CANSEC1@rgrp_!#48$_addrC!#5u7notC4ELinuxProcessSemantics?!s<2>Riscv!sE+5wview!xA~!xA&4PImg5psegsK!#9mB2!}A~!}A58rstatics!}=>N00!#>b~!#>b&!xV%00C3!#>b$4base6lookupI!s:'gma!s'%00C!#?2%7n!t~%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%C!uZ~!uZ&9s!{4&!xuE1!t]~!t]'6r_base!#5d;6modulo!tX~!tX'5r_len!#7=<add!tT~!tT';round_up_pg!#6T}8RunConst4ATOP!#E^;4bool!#8,{!un1anges_free!#>G~!#>G5ef_reservedK!v#A1!#;H8or!vA|!}k'!t}+5lr_lo!ww=prod!#6&~!#6&'4area!y1~!y1,4aptr!#6O'decidable;prod_!#6m%!#7-2Z!#7-;>!s]$!#713!#7O,Z!sD-!uT~!uT&7s!#HF$!#B;9x00C!x[;3fst!sC=snd!xu~!xu'5rkind!xv~!xv,6r_kindK!uK~!uK13!|U~!|U+ghdr!v]~!v],8s!#M~%!#3C<list!#3C{3Lib5Cells4cell!#JS~b4Step8rw_cells!#?C<of_natC!ug~!ug$:!tU$_size!uk~!uk$>!uk'_bound!#MM~!#MM@!tV+!sj$'!#;fzCommon7RunDraw:atop_range!#_gF!#TO34Znat5Nat2Z9is_nonnegK!|>A2I4!sk&9micromega:ZM!s1';!t$%!ui$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!sr76VarMap1t03!sD@!w67!sD,!w$75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!#6J<uni!t\?4kind!u~8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!z8F3Op203K!usA1!smI5!t_E3!sIE!uMF7!x:<8B!v<&!sH6!{I-CZ!sT$Checker_soun!#JP2!#^R+1!srA=!sr0!sR6!{9&4find!#J{~oc;!#7g,8!sR$_on!uN83and01!#N]~!#N]34RCTX!t@~!t@5?rctx_head!#>|%!#=H|3Arr6u64arr!#PN~!#PN-7actives!t>~!t>06usage!vc~!vc$5u8!vb~!vb3:unmap_seq!ve~!ve18bounces!t?~!t?1>ctx_tail!{k~!{k,<!{k%!#F2%!#_i;mul!#RN;6length!tw~3Arr;!z#$!tv&!#5y66eq_!#>V>3nat!#[t~l!#7w1>!~N&_!v=~!tG8=!~W%!tF~!tF9A!}S,!tJ~!tJ9?!}\'!tH'!#wO~!#wO4<!#wO&_ctx!#?95;ZifyClasses7rew_iff!sMB9and_morph!sOB!{^$!suD5mkrel!|G88iff_refl!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#SK~!#SK>>r!#5m%!sh$'!vU9!#3v$_r!#F~D5!u>~!u>@=r!#64$!u=&!#CS~!#CS26RMLOCKK!#8d|!#]i-2!#=4~!#=4-2wz!$2?~!$2?4RNEED_LOCKS!vj~!vj/4!vj~!vj1b8!$&\~!$&\,:RPAGE_SIZE!vc~!vc/!#Nj~!#Nj48RGOT_SSP!tD~!tD5:RSSP_GUARD!#D'}!#{w'3CAN!#=n~!#=n5>!#=n'mlock!tL~!tL7;!tL+nl!tI~!tI7=!tI+pgsz!#B+~!#B+?got!x`~!x`Aguar!$,N~!$,N&4conc!|N~!|N+6SECRET!#8+~!#8+/pw!v\~!v\'6a_next!t8~!t8'8a_nslots!uL~!uL+NSLOTS!uL~!uL+AREA_HDR!t:~!t:'9META_SIZE!zB~!zB0:meta!#Y>~!uV0<get_!t@$rec!#3@~!#3@&aadd!#@^~!#@^,5!wy~!wy05zero!$P`~!$P`49rarea_rep!#<T~!#<T?area!#vz?!#r1D!#ya%5!sOK7!#4v~!#4v&m_prev!t8~!t8-!#8V~!#8V,5m_mem!t7~!t7'7m_avail!t9~!t9-freed!~C~!~C09meta_wo!#B?~!#B?'6g_meta!#iS;4landC!$h&?;bv_unsigne!u$~!u$+<g_!#gc$_id!$cQ~!$cQ4:rgroup_rep!#|N9x!#R9~!#R9&!#Ha:ro!$Sp{!$]H&5wr_at!$>~~!$>~%7cellva!$Nc~!$Nc+9cell_rea!z}~!z}+:get!$ev%K!vf~!vf31!y0~3Mem8bytes_at!#a7~!#a74r!vh%!}I%!#=q3!$3V23!}S~!}S7?r!v4'!sa%!~z~!~zAknown!$4fH!$3xE4!#{Q<sub".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.


(* [comment removed for export] *)
(* [comment removed for export] *)

Section CANSEC1. Context {rc : runConstT}.
Lemma rimplT_guard {R} o t (c : bool) (k bail : Malloc.M R) s Q ms :
  (c = true -> rimplT o k s Q ms) -> rimplT o (guard t c k bail) s Q ms.
Proof. intros H. unfold guard. destruct c; [apply H; reflexivity| apply rimplT_undef]. Qed.

Lemma rimplT_rd8 {R} o st q (k : Z -> Malloc.M R) s Q ms :
  rimplT o (k (rdv pans_mem o st q)) s Q ms -> rimplT o (rd8 st q k) s Q ms.
Proof.
  intros H. unfold rd8. unfold rdv in H.
  destruct (cell_read (get_shadow st (fst q)) (snd q)) as [v|h]; [exact H|].
  apply rimplT_peek. rewrite peek_ok_pans. exact H.
Qed.

Lemma rimplT_rd16 {R} o st q (k : Z -> Malloc.M R) s Q ms :
  rimplT o (k (rdv pans_mem o st q + 256 * rdv pans_mem o st (aadd q 1))) s Q ms -> rimplT o (rd16 st q k) s Q ms.
Proof. intros H. unfold rd16. apply rimplT_rd8, rimplT_rd8. exact H. Qed.

Lemma rimplT_rd32 {R} o st q (k : Z -> Malloc.M R) s Q ms :
  rimplT o (k (rdv pans_mem o st q + 256 * rdv pans_mem o st (aadd q 1)
             + 65536 * rdv pans_mem o st (aadd q 2) + 16777216 * rdv pans_mem o st (aadd q 3))) s Q ms ->
  rimplT o (rd32 st q k) s Q ms.
Proof. intros H. unfold rd32. apply rimplT_rd8, rimplT_rd8, rimplT_rd8, rimplT_rd8. exact H. Qed.

(* [comment removed for export] *)
Lemma rimplT_if {R} o (c : bool) (t1 t2 : Malloc.M R) s Q ms :
  (c = true -> rimplT o t1 s Q ms) -> (c = false -> rimplT o t2 s Q ms) -> rimplT o (if c then t1 else t2) s Q ms.
Proof. intros H1 H2. destruct c; auto. Qed.

(* [comment removed for export] *)
Lemma rrdv_range : forall o st m q r,
  rmrep st m -> (s_regions st) !! (fst q) = Some r -> r_kind r = RKGroup -> 0 <= snd q < round_up_pg (r_len r) ->
  0 <= rdv pans_mem o st q < 256.
Proof.
  intros o st m q r MR Hr Hk Ho. unfold rdv.
  destruct (cell_read (get_shadow st (fst q)) (snd q)) as [v|h] eqn:E.
  - exact (proj2 (rmrep_shadow_read st m (fst q) r (snd q) v MR Hr Hk Ho E)).
  - apply pans_mem_range.
Qed.

(* [comment removed for export] *)
Lemma rrdv_cur : forall o st mX q r (x : byte),
  rmrep st mX ->
  (s_regions st) !! (fst q) = Some r -> r_kind r = RKGroup -> 0 <= snd q < round_up_pg (r_len r) ->
  (forall h, cell_read (get_shadow st (fst q)) (snd q) = Unknown h -> o (wa (r_base r + snd q)) = mX (wa (r_base r + snd q))) ->
  bytes_at psegs mX (r_base r + snd q) [x] ->
  rdv pans_mem o st q = bv_unsigned x.
Proof.
  intros o st mX q r x MR Hr Hk Ho AG Hb. unfold rdv.
  destruct (cell_read (get_shadow st (fst q)) (snd q)) as [v|h] eqn:E.
  - destruct (rmrep_shadow_read st mX (fst q) r (snd q) v MR Hr Hk Ho E) as [RD Hv].
    pose proof (bytes_at_read psegs mX _ [x] 0 1 Hb ltac:(lia) ltac:(cbn; lia)) as RD'. cbn [firstn skipn Z.to_nat] in RD'.
    rewrite Z.add_0_r in RD'. rewrite RD in RD'. inversion RD'. rewrite b8_unsigned by lia. reflexivity.
  - unfold pans_mem. rewrite (conc_region' st q r Hr).
    destruct Hb as (_ & _ & HB). specialize (HB 0%nat ltac:(cbn; lia)). cbn in HB. rewrite Z.add_0_r in HB.
    unfold mrd in HB |- *. rewrite (AG h eq_refl).
    destruct (mX (wa (r_base r + snd q))) as [b|] eqn:EMX; [inversion HB; subst; reflexivity|].
    exfalso. pose proof MR as ((_ & WR & _) & _). destruct (WR _ _ Hr) as (RB0 & _ & _ & RBC & RF). atop_facts.
    pose proof (rreserved_disjoint1 _ _ RF ltac:(lia)) as D.
    rewrite ref_seg_rom_none in HB; [discriminate|]. rewrite wa_unsigned by lia. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rwview_ext : forall m m' a, m' a = m a -> wview psegs m' a = wview psegs m a.
Proof. intros m m' a E. unfold wview. rewrite E. reflexivity. Qed.

Lemma rwr_at_agree : forall m m' A n, wr_at psegs m A n -> agree_on m m' A n -> wr_at psegs m' A n.
Proof.
  intros m m' A n (H0 & H1 & HW) AG. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite (rwview_ext m m') by (apply AG; lia). apply HW. exact Hi.
Qed.

Lemma rrw_cells_agree' : forall m m' A cs,
  rw_cells psegs m A cs -> agree_on m m' A (Z.of_nat (cells_size cs)) -> rw_cells psegs m' A cs.
Proof.
  intros m m' A cs [[Hwf HB] HW] AG. split; [split; [exact Hwf|]|].
  - eapply rbytes_at_agree; [exact HB|]. rewrite cells_bytes_length by assumption. exact AG.
  - eapply rwr_at_agree; eauto.
Qed.

Lemma ru64arr_agree' : forall m m' A ws,
  u64arr psegs m A ws -> agree_on m m' A (8 * Z.of_nat (length ws)) -> u64arr psegs m' A ws.
Proof.
  intros m m' A ws [HB HW] AG. split.
  - eapply rbytes_at_agree; [exact HB|]. rewrite u64s_length. replace (Z.of_nat (8 * length ws)) with (8 * Z.of_nat (length ws)) by lia. exact AG.
  - eapply rwr_at_agree; [exact HW|]. exact AG.
Qed.

Lemma ru8arr_agree' : forall m m' A bs,
  u8arr psegs m A bs -> agree_on m m' A (Z.of_nat (length bs)) -> u8arr psegs m' A bs.
Proof. intros m m' A bs [HB HW] AG. split; [eapply rbytes_at_agree; eauto| eapply rwr_at_agree; eauto]. Qed.

Lemma rstk_agree : forall m m' lo hi, stk psegs m lo hi -> agree_on m m' lo (hi - lo) -> stk psegs m' lo hi.
Proof.
  intros m m' lo hi (H0 & H1 & HS) AG. split; [exact H0|]. split; [exact H1|].
  intros a Ha. rewrite (rwview_ext m m') by (apply AG; lia). unfold mrd. rewrite (AG a) by lia. apply HS. exact Ha.
Qed.



(* [comment removed for export] *)
Definition rgrp_region_addr (st : mstate) (a : Z) : Prop :=
  exists rid r, (s_regions st) !! rid = Some r /\ r_kind r = RKGroup /\ r_base r <= a < r_base r + round_up_pg (r_len r).

Lemma rmrep_transport_agree : forall st m m',
  rmrep st m ->
  (forall a, 0 <= a < 2^64 -> rrepfoot st a -> m' (wa a) = m (wa a)) ->
  (forall a, 0 <= a < 2^64 -> rgrp_region_addr st a -> wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None) ->
  rmrep st m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_RMallocKit_B2 ()) [] "#+$Zp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g001\S10g002?S11g002]S12Q!s%1g003BS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g003gS1;Q10Q11Q!sP%<O1S1=O1S1>pB1000Q1:Q1>i201xpB1120g004IS1?p,2rcf2f1O3g006<S1@g006WS1A!sA%3O2Q!s:$8PS1B!s:&f2O3!s<%:GS1C!sk&!sP'<BS1D!sP4>;S1E!s7$2g00@5S1F!s4%!s$'g00AoS1G!sU%BMS1Hg00BiS1If0O2S1Jg00CGS1Kf0g00Ccg00D@S1L!vT$!vL&MQ1LQ18O1O2S1NO2O2S1Og00D^S1Pf6f1!t6$FVS1QQ1>f5g00G0S1Rf2O1O1f6Q!s1'O3!vX%!s+%i211a!vX$1Q1GQ!sy$HRS1Sf7!sy&J[S1TQ!s|$g00K4S1Ug00L1S1Vf7!s|'3g00M^S1WQ!wd%XO3O1Q!s^'Q1UQ!sT'3O1O3Q!sG%!tW/!s++!tX$!x,&6f4!t}1f0Q!x-'5!w\$Q!x%'6f5!wW$Q!w|'!sF'D!sF3E!s2$2Q1F!s/%!s$'!st/7f6!st16!st1!sF,E!s2$!st$!s/$!sr'GQ1OQ1Pf:f1O2!u}%f9!wK+f:!wV:!wQ/Q1Sf;!se%!vg1;!w=+Q!w09;!w0T:f8!w05!v'&9f8!v'19!v'1:f9!v'+:!sC%F!s/%!vw-!sa&:!sa1;f:!sa+;!sC%F!s/%!vd1>!vd-=!vd,>!vdJ?!vd7?!vdC?!vdT>f<!vd5!up&<!up1>f=!up+>f=!up%!s/$!vQ+!sP&?f>!sP+?f>!sP%!s/$!v@/B!v@-A!v@,B!v@JC!v@7C!v@CC!v@TBf@!v@5!u_&Af@!u_+BfA!u_%!s/$!v/&EfCfB!s=%!s/&!ut'F!ut-E!ut,F!utJG!ut7G!utCG!utTFfD!ut5EfEfD!uL%FfE!uL/I!uL-H!uL,I!uLJJ!uL7J!uLCJ!uLKfC!#72'IO!#;h%N@S1Y!s:%J!s:'P6S1Zg00PTS1[!t9$;Q1[O1g00R@S1\Q1ZQ1[g00RTS1]Q!sR$RhS1^g00SAS1_Q1[O4S1`g00S_S1a!sW$^Q!s?+bf1g00T8S1cfLO1O6g00UeS1dQ1[!#<O$e!yn&KQ1Ig00VGS1ff1O1!yn&QQ1Gg00X1S1gQ!s@%Q!#<l%!s%28!#<{$h!wC$!s$$S1iO2Q1I!t0&H!t0%XQS1j!t0-Hg00Z:S1k!t,&g00ZWS1lQ!sL&1S1mO2g00\FS1n!v_$!sb%Qg00]oS1og00^OS1pg00`>S1q!tv+mO3g00b8S1rO3!#6q&S1s!wq%i221r!wv$2i233rid!s3$!t{%ZQ1[!s+'!w]+Q!wX'Q1`Q1bf3Q1cfNO1O6Q!vp%!t,$tO3!sZ>2Q1cfO!sZ-1O2S1uO3!z''Zf5f3O3!v#$bX!vU$!v9$5O1Q!v4%5!v4%v!v4$c2S1w!zS$2!sR,3!sR+!#AY%xO2Q1w!s`$2O2!uv%S1y!zx/i242r2!uy$4i254rid!s4%5i262r1!s2$6i274rid!s4%7!{+%d`!uX$GO2S1zg00e@S1{!uy'{!uy&zQ1{Q1]g00fjS1|g00hR!zl'Gg00i0S1}O4S1~g00iI!{/-GQ1}g00ijO6S20Q1{O4S21Q1aQ1|Q1~Q!s:+2!{S$jHS23!{S%!w$${!{N$24!xz$l3S25!wS$[!{E'!wm8g00lM!uL%f3O3S26!xY-eO3S!ur$!{:+lj!sR/8O2S29!sF'kQ28Q!{p%!wX$0!wX$2:!|o-Q1g!sK,!|='T!{H%mGS2;g00o2S2<f0O1g010\S2=O3S2>O1!t2$wf0O1!xj&0O1Q28O!#H3,S2?O2pB012!xj+i282a!{c%8!#5r&zg012GS2!v5'2@!x%+2@Q1]!w5,2@O4S2A!wI0!s:%Bf1g0141S2C!wI,2@!wI%DO3Q!wD/!vb%2>!s+$!vN2LQ16O1S2EO2Q!vJ%!vG-!s<$1I!~2'S2F!uV592gh!uP$9i2:1b!s1$!#Ar'!#9j%KfIO3f0Q!#7>&L!wZ&!~UB1!}y-eO3Q!#3W&!#3R$!#3KWQ!st%!#3AER!sP%uO3Q!}v1!}p%!}h%!}b%!}Z+!}4'!}H621Q22f1Q23!uH&24!wl2!t^<Q!{{%Q!{{-GQ!z%5!y{2Q!yv:2AQ2Bf1Q2C!tW'!yE4GQ!xW5!xQ%!xL1!x0JP!x0pR!x0LS!x0|P!x0YR!x0-H!x0hP!x0:H!x0F!}T+OfM!}T%!x;GR!x;pU!x;LV!x;|S!x;YU!x;-I!x;hS!x;:I!x;H!w>PV!w>LW!w>|T!w>YV!w>-J!w>hT!w>:J!w>D!|Q+SfQ!|Q/!wIGX!wILY!wI|W!wIYY!wI-K!wIhW!wI:K!wIF!ubJX!ubYZ!ub-L!ubhX!ub:L!ubB!z'+WfU!z'%!umGZ!umY\!um+!ujh[!uj9!tTC]!tT-!v:BGg015]S2Mg016=S2NO1g017eS2OQ1Vf[f1f0O4S2PQ1G!tI$Hf3f0O2Q1Kf0Q1kf3g019NS2Qg019nS2!#X,&2S2S!#6`$Pf_f1!tL01S2Tg01;ZQ1Vf]f3f2f1O5!t,%Q1If3O2S2UQ1HQ2SQ!#jP$g01=If^f]f4f3f2!t\,5!t\05Q2QQ2Rf4!tR%O2O2fIf1g01?RS2V!#TL%!t8'!#U~7!s%Tg01ACS2WQ!s%812Q!sA;!sS6!#Rm$2X!s,%Y!s,%Z!#WY+!#W_%2[!s93!s$UQ!#WS,S2\!v/$!s8'!v9k!ue@!u:fS2]!#Mw$^g01AhQ2Rf6O!uR$HQ1I!xz&!s8$O!yI%G!{X%BMS2_g01BmS2`g01CYS2ag01DES2b!sI%DnS2c!s1%EWS2dQ!s%'g01F6S2e!tN%fO1S2gO1S2hO2S2iQ!sf$Q!sa$Q2fO2S2j!s4'eO2S2kO3S2lO3g01FUS2mO2Q2_Q2`Q2a!sb1gO2S2n!s:1dQ!tF$2S2oQ!sp%pO3Q2m!|-$GAS2qQ2`O1O3O3S2rQ2M!s5$g01GaS2s!uD%H?S2tQ1Gf!vW$uf1Q!s5%!}'$vO4S2wg01H]S2xQ1G!sd$I;S2yg01I_S2z!s;'JJS2{g01JiS2|Q2|g01KIS2}g01KiS2~Q!sQ&Q2{Q!sG$Q!sB$LMS30!sB:M1S31!tt%M\S3!wy%!#vF%2S33g01N?S34Q!sA&3O2S35O4g01NfS36O7Q!t&9Q!s}$Q35g01OFS37g01OmS38!s<$3!sv&!}7'2S39O3S3:O4Q36O7O7Q1WQ2|O1Q2y!t,8!ud9!t[@g01PPS3;!u?$IO2S3<Q34Q33!tC&S3=!uCB:Q34g01Q3!s4$!so%MO2Q1!u3$>!u36!ttUQ!td&5!st&!v~CQ37Q!tI-S3?O8O8g01QV!s^,}O2S3@g01R8S3Af0f2g01RjS3BQ1oQ1rO2S3CQ1QQ1og01SDf0!#}^$rO3dg01T0!vR%f1O3S3DO4S3Ei2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x1pB012>i2?4__x!#;n$?i2@4__x3!s4$@Q!#3<&!#9e%1!#9e/1!|S$3F!#Ji'HQ1I!s:%G!#[s$f2!$$<$N!sI'3GQ1Kf!s8'!#Em3>!s+$?!s+$@f0!#4q%8O1O1f9f4f3f5O5i2A7__arith!uF$Ai2B4cstr!s4$Bi2C5ATOPR!s5$Cf3!u+%S3HO3i2D2Ha!uR$D!s+$1g01TOS3!#<K%!t?&3O1O1O4eO6i2E2H0!sp$Ei2F2HP!s]$Fi2G1H!s1$Gi2H2cs!s2$Hi2I1A!s1$I!|a$MQ2NO1Q2PQ2TQ!#?:$\f3f2O4!uq4H!s+$Ig01VBS3J!#n`'[!vz&!#zq%[fYO3S3K!s:$!#wG%YO2S3L!s8$D!sL0M!s:$E!s5$2S3NQ1F!s2'OO2S3PO2S3QO2S3RO2fUQ3JQ3KQ3RQ1@!t|&Zg01V]S3Sg01XOS3T!tc+O4Q1@g01ZLS3U!sQ$Q1kQ3S!#<'2!#>C$!#=q%3V!#:X%3W!s,%XO2S3Yg01\2S3Zf[O1!s~$Q!syF2XO1S3!#<5,S3\O1S3]O2S3^g01]bS3_!sy+g01_QS3`!s~E!s++!u&&aO1S3bO!#<i03cO2S!}G$a6S3e!u0-!t0B2WQ!ss5fO2S3gg01biS3h!ss&!wH&!tz?3!#?+1S3iO2S3jg01dZS3k!sp%O!$$]'!y[&\fZO3fQ!zP'Q3SQ!xH']!xH&!wH&]Q3YQ3Zf^!w_1]Q3^Q3_!s=-`!s=&dQ3e!s=6gQ3h!s=&!tC%]Q3jQ3k!s:%!to,!t/'^!tF&_!tF1^!tF&_!t/1^!tF&!s=5!tF$_!tF-^!tF&_!tF,!v5+`f^O3f0!t:&`!tQ&a!tQ1a!tQ&b!t:1a!tQ&!s=5!tQ$b!tQ-a!tQ&b!tQ/!t,'b!t,&c!sn1b!t,&!s=5!t,$c!t,-b!t,&c!t,'!uV+dfb!uV-d!t8&e!sy1e!t8&f!s=4!t8$f!t8-e!t8&f!t8,!sU'f!sl&g!sl1f!sl&g!sl-f!sl&!s:$!t|-hff!t|%!s`$h!sw&i!sw1i!sw&j!sw-i!sw&j!sw'!sS'j!sS&k!sS-j!sS&!s:%!tJ'lfj!tJ-l!s^&m!s^-m!s^&nO1O4g01fQS3lQ1Vfn!yM&oO1f=!#O=,Q3YO2S3m!#pT%3Yg01h=S3n!~8$5O1S3oQ2Qg01hZS3pQ1:!sl&O2!#O2$!#<4&!t5%o!x+&pO1f:!t50^O2S3q!t5'^Q3nQ!t$$Q!s{&!sZ$!s{2g01i:S3rQ1Vfp!w0&qO1f7!t$0dO2S3s!t$'d!sz'=!sT&!sz%!tu+!ss$q!vY&rO1f4!ss0gO2S3t!ss'g!ss-!sT$!ss0g01jeS3ug01kAS3v!uA'Zfs!sL$3v!xS$!vz,!uk+f0!#FP$w!sr+i2J1npB012Jf3Q!#LH,!s%~!s%BhO1S3xO1S3yO1S3zO1S3{O1S3|!#8+2}!s71O1S3~!s9440!s951!s952g01k`S43!vc$6!v`;Q42O1S44O2S45O2S46!xP+uQ!wQ,_ft!wQ/!z>/!wB,!w=+!tK$mYS47!s]$6!sZ3!t8%8!t85!z&$u!t8/!zN0!x]%!t<40g01oQS49!sa$6!s^5Q40O1S4:O2S4;!tD8hfv!tD/!zw0!tD=21MS4<!sa$6!s^3!t<%=!t<+J!#3`%u!#<}-wO2S4>!#9v-u!#3f%wO1O4S4?!s@0!~q$!s@&@!#5O+u!~1&!s@&A!s@0!}V$!s@&B!tR,jQ3k!s='CO2S4DO2S4EO2S4FO2fLQ3SQ4>fI!#J;'Q3S!#J<-Q3S!#Gt$!uB+xO!#^Z%!~1%23GS4Gfyf1Q!#]1+2^g025CS4HQ!#]<7!#[o%!#C20!s>/!s;&4O1S4I!{[5J!s/'K!s>1Lf2O2S4M!#Kd%kQ4L!u4$d!s%~2d!|j$!s$aS4NO1S4OO2S4PO2S4Q!#;8$!uA13XO2S4RO!u[$Sg025jS4TQ4MQ4Q!sQ21Gf0!{&$0Q3XO1S4UO2S4V!wx$6SS4W!s\$MQ3Bp-0Q4MO2Q1Q!s1%Q4MO3eO3g0279S4X!#PI&K!s{/!s4$Q1Gg027^S4YQ1K!#N_$O1i2K1y!sM$K!sS%S4Zf2f2Q3B!#ZP&4[Q4PQ4Vg028<S4\!#QW,!s%+k!t=0!s19k!sS&!t$$g028bS4]!tg+9ES4^!#R@$0O2O4O2i2L1m!sc$L!~?%S4_Q4L!vz$BQ1GQ4LO2Q4OQ4Ug029iS4`Q3v!tc,2QQ2Q!t[:3v!sj&!#3P&!us'aQ4NQ3X!sD&3XO2O<OBO<O6f1O4Q4S!s[$!#^3$!#^+&!#]e%1O2S4bQ!#][%!#ZWm!#Ya%4LO2S4c!#Xl/S4d!#XoG8!sg$c!sp&!uM$3S4e!#ZPK!t5X!#3N$3\!|B%fO2O3!#ZF+4gO8Q3@Q3E!#Y8$!#Y+$!#X{$!wS$>Q!#5<'4L!#5<+!|`%!s?,1!s?%1!|Y&!t5$!zt$h!#X2-f0f4!wg%i!#Wf&M3Ha!#Vd$M!#W\$!#6Q+!sz/3S!sz-jeO!#ZD$!#Wp%O4Q3JQ4?Q4Fg02:NS4kfv!#8}-fEg02<US4lQ3vQ42!z7$Ifwfv!sJ$wO4!{A%!ub,3Y!ub-6O2O2fa!#7U1Q!#7P'4R!}X%m!#3T+R!#=_%nO2S4o!#4G%!sF0!#?L$!#83-3aO1S4pO1S4q!ws%rO2S4sO2S4t!up%uQ4TQ4mQ4o!st9!|i,4rO1S4vO2S4wO2S4xO2Q4W!sb$m!#4p&m!#4p+mQ4mO3eO3Q!#4k<!#4A%4[Q4nQ4xQ!#42^4_!vB$R!#3J&RO!$;P&!s=$O3eQ45Q4w!t393n!t3E!sJ$Q!#5?&Q!#5:&Q4^Q3n!#55+!sT$!#50%Q3o!s%$!#3{$oO2S4yQ44Q4vQ!#5'M4aQ42Q4r!tG'r!#4k$S4z!#4p+S4{Q4uQ!#4s5!#4ix4e!#fLT!#3L$eg02=3S4|Q!#5X'!v8%}!#5f&r!#4t$~!#3]-50!#4y'3?!#3hMR!}+-!{Y%5!#w['If1O2S5!~r'!$d>$53!#3f-Q!#3^&!#3W/53eQ!#BM5Q!wJ^!uV-!#6@H51Q!#5a0!ty94jeO3!#530Q3I!#4{&45O4e!#Oh+wO1O2Q43!s/$6O6Q3JQ4@Q4EQ!#5V&!#G;&fAQ!#5Q6^!#5Q8^!wK-8!#5QA!#BC%]O2S54f!wX$5!#4F'54!#5\$56O2S57!#5\$!sF2sO2S5!t4$S59Q4TQ55Q57!sL3wO2S5:!#4q$55Q55!#4q%55!#4q'!s=$!#4qL56Q5:!#4qb54Q54!~F&54!#4q'!s=$!#4q,!~W/5;Q59Q!~W~!~W1!#?Y2]!}c$5<!~mZ5<Q!~G2=!~GX54!yz,!xl'>Q!~'_!vv^!u:-!~'J>!~'d^!~'1_!~''7!~'0AQ4Dg02=VS5?!s^%!#R'&f=!~0'0!~0/!#U`'!~45d!~4-;!~4IcO2S5@!~4%A!}F,@!#To$5BO2S5C!~4&!sF01LQ17O1S5DO2S5E!xN%F!~<$AQ5C!sT3!|e,5DO1S5GO2S5H!~L&AQ5A!~L'A!~L,AQ5A!~LNBQ5H!~Ld@Q5@!~L'@!~L,@Q5@!~L$:Q5G!#>hR0Q5D!sz'DO2O<S5I!#35-JQ5FQ!#35~!#35?c!#35$K!#35ZK!so&!xw%L!#3@/M!#3@X@!#3@,!yp&N!#3@`!w%]!u:-!#3@IN!#3@cdQ4:!#3@&=!#]q&2Q49!#3@/BQ4CQ!#3;&!#]~&f9!#3;7g!#3;<g!#3;,=!#3;HfO2S5O!#3;$P!~E,O!#3;%QO2S5R!#3;%!sF0!y:%S!xA%TQ4TQ5PQ5R!sL3!~{$U!~{&PQ5P!~{'P!~{,PQ5P!~{NQQ5U!~{dOQ5O!~#'O!~{,OQ5O!~{,!~:1VQ5TQ!~:~!~:Af!~:%W!~:[WQ!~/2X!~/YO!~/-!xl&Y!~/a!vv]!u:-!~/JY!~/dg!~/1h!~/'<!~/'fL!#hb+f8!vX,3j!#hD0j!#hD&kfx!#dS%!#|Q$!#Lk7!}m2iO2S5Z!}m%[!}#,ZQ2QQ3}O1S5\O2S5]O2S5^!}u&!sN1EO2S5_!x/%`!}u$[Q5^!sL2!|F-2EO1S5aO2S5b!~,&[Q5[!~,'[!~,,[Q5[!~,N]Q5b!~,dZQ5Z!~,'Z!~,,ZQ5ZO3eQ5\Q5a!#>&Q3}Q2E!#cw&E!#cY15`Q!~h~!~hAi!~h%c!~h[!so'!uK$3!#cT4!#bCN5Z!~m-!yd$!|oM!|m/O4!s$,i2N2B5!sP$Ni2O2B4!s2$Oi2P2B3!s2$Pi2Q2B2!s2$Q!sP%!sJ%!sD%!s>%!$%['ofmO3ei2R2C6!t=$Ri2S2C5!s2$S!#\K$n20010!s#$12!s/&!sF$Gi2T2C!#<Z$T!sR+1!sR;U2C!uO%U!sREV2C!#]g$V!sREW2C!$@U$W!sR=Q3JQ3LQ3QQ!$:u-2?\S5dQ2_Q2Ng02APS5eg02C8S5fQ1IO1O1!{/$NO1O3S5g!#wj$!se,DcS5h!se+F\S5ig02HDS5j!se6k!se3IoS5l!se+KaS5mQ5fQ1i!s`3n!s`3MIS5o!s`%Q!s[$g02O?S5p!s`3q!$9:,5p!sX+g02Q7!#6B%!sW1r!$4=+!$?@%ZO2fM!sk&\Q5dQ!u~1]Q5hQ!uR1]Q5lQ!u'1]Q5oQ!t\-]Q5pQ!t;/!sO'^!su5^!su5^!su2^!su/!u0+^O2f0!sH&`!s~5a!s~5a!s~2a!s~1!sM'b!s`5b!s`2b!s`,!t^+b!t^-d!si5e!si2e!si/!sK'f!sK2f!sK'!t4+f!t4-h!sT2i!sT'S5s!$$<+i!xD5i!vM'S5t!s<0!u'%S5u!s<0!t3%S5vQ5sO2S5wO2S5xO2f@!t%%f=!#5n,d!#>'/5d!#>'%5g!#>#+g02R_fm!#>%<LQ!$A<1!#~K15y!#>?$z!#=I+y!t6$hO1S5{O2S5|O2S5}!#>?%!sN01L!$#c$5~O2S60O2O2S61Q4TQ5zQ5}!sT3!#;a+5~O1S6!sU$3!#>G%zQ5z!#>G&z!#>G+zQ5z!#>GM|Q63!#>GcyQ5y!#>G&yO2Q5{Q62!#>8Q2hQ5~!sk'~!#>8161Q!#>8~!#>80;!u>'S64!#>,Y64!sm'~!#yB065!#>0'65!#>0My!{@,!yM%!s?,!#xQ'!s?%!#>FD!|;+!#y3-5d!tz%2O2!#y075tQ5xf@!}s%f9!ti-h!}'1h!}''k!}'0T]!}'A!$11-!$0}-4JO1S66O1S67O!$-Z068!}@$69!|B+68!$0e&!$ax$6:O2S6;O2S6!%JE%!sS11L!$]'&6=!}B%>Q4TQ69Q6<!sQ3!zv-!s\&1S6?O2S6@!}G%69Q69!}G&69!}G+!s=$!}GM6;Q6@!}Gc68Q68!|Z&68O2Q6:Q6?!}GS!ve%!ue'!su&!vQ+O<S6A!}Y/!zm$!}Y~!}Y468O2S6B!}Y[B!$+&,!xs&C!}a0D!}a,D!}aM68!}a-=!}a-68!}a-=!}aPh!}a1h!wL-!}f<uQ5wf@!#<E$f5!tn,5l!}f1l!}f'n!}f0VX!#;kO!}i%66!}Y1O1S6E!}[%F!|[,EQ2QQ3{O1S6GO2S6HO2S6!%LY$Q!sN13oO2S6J!}Q%K!}Q$FQ6I!sL2!zu-3oO1S6LO2S6M!}L&FQ6F!}L'F!}L,FQ6F!}LNHQ6M!}LdE!uJ$!}L%EO2Q6GQ6L!#S#R{Q3oQ4yO<S6N!}5/KQ!}5~!}58EO2S6O!}5[OQ4}!|}0P!|},P!|}NE!|}-J!|}/E!|}-J!|}Pl!|}1l!zF$!|x=vQ5sf@!#F%$f1!ti,5o!|x1o!|x'q!|x0XU!|xJ!$E_1!s8/2WQ1!}24!}>1Q!}>%R!|H,QQ!}6%SO2S6T!}6&!sF0!}6%U!}6%V!}6$RQ6T!sL2!|~%W!|~&RQ6R!|~'R!|~,RQ6R!|~NSQ6W!|~dQ!u:$!|~%Q!|~+!|E1V!|E~!|E9QO2S6X!|E[X!|E3Y!|E,Y!|ENQ!|E-U!|E/Q!|E-U!|EPo!|E1o!|E=f@!#P<$f0!|<-p!|<1p!|<'r!|<0ZQ!#:6L!|9%!#Df4!#fA$6!#eK+6Z!{q&\O2S6]!{q&!sF0!{q%^!{q%_!{q$[Q6]!sL2!{q%`!{q&[Q6!#f%&6!#f%+!s=$!{qN\Q6`!{qdZ!u:$!{q%Z!{q:_!{q~!{q9ZO2S6a!{q[a!{q3b!{q,b!{qN!#d|,!xO%!s?,!{q,^!{qPp!{q1p!{q=!#eV+X2G!#dK$Xi2Y2G!#d'$Y!#dWDZ2G!sz%Z!sRE[2G!#d'$[!#d'D\2G!#d'$\!#d'AMQ3PQ1|!%=O5|!%=O1]!%=O'fLf2!s}$3Q!#`X+g02\OS6cf^!}W%d!#bf1^!#b7+O1S6e!#bS-_bS6ff^g02aMS6g!%gJ$O1!sI'e!sh%c7S6h!%g@$O1Q5gO3!s$$4!w~$!y#%J!xx$g02dc!~K%i!tm&_!|~$kQ6cf`f4O2S6jg02fMS6kO2Q3ng02h9S6lf1O2S6mO2g02ifS6nf`g02kYS6o!s0$mIS6pf4!sq$kQ6mO2S6q!y4%!$}O&i2]1k!y}$]!v:'!sU$d!#>N212Q!%9x0S6r!%4c%Ng02o1Q40g030YQ4!$a|$!#ef+6s!#bZ2^Q6cf_f3O2S6t!vW&!w'-Q6ff_Q6gf2!vy5Q6h!%?A%!vt6!v`+`!v`,af5O2S6uQ!v[$6mO2Q6nfaQ6ofaQ6pf5Q!v23!v,0^!sm$tQ!ud$!u@%g032GS6v!#c1$`f^f4f3O5!#e},6u!uK9aQ6gf4!uK94!uKDc!uK,df8O2!uH1dQ6ofdQ6pf8!uHAa!sj&bf6O2S6w!uQ/!tA3d!tA,ef9O2S6x!tD1eQ6ofeQ6pf9!tDAb!sm&cf7O2S6y!tD,Q!vh'dfbf8f7!vh$!tS/f!tS,gf;O2S6z!tS1gQ6ofgQ6pf;!tSAe!sm&ff:O2!tP-!#gl'eQ6z!x%9gQ6gf:!x%9:!x%2S6{!x+5g!u<,if=!x+/S6|Q6nfiQ6ofiQ6pf=!u<+S6}!u?1S6~!uB0z!u<$S70!u?$S71O2f<!s=${!#T9-6cfhf<O2S72f0O2S73!#A5'72!#A5%!um8hQ6gf;!um9;!zp31!#At+34>S74fif1f=f<f;!#A}96cfjf>O2S75f2O2S76!#@r'75Q2QQ3~O1S77O2S78O2S7!&-7%!sN11LQ4qO1S7:O2S7;!vW$7<Q4TQ76Q79!sT3!#@A+7:O1S7=O2S7>O2Q4YQ76O1S7?!#AfG78Q7>!#Afb75Q75!#Af%75O2S7@Q77Q7=!#T\R~Q7:!sn':!#iK17<!sk'!$e;2s!s<$uf1g036;S7AQ1GO1O4S7B!#Blw5!%@l07C!sVB3!#Bd+35!#CS%!uU$3S7D!$$j4!tb:!t5X1i!#jo07E!#CpB!s+$?!wy'@Q1Hf0f1O2S7F!#C$&f!z3$2S7G!#;X&1H!%>~%7H!zd'f1!tK%!s<$I!#D9-!s+$?f0f4Q6cflf@O2S7Jf1O3S7K!#DS,!tq%CO!$%F$G!s+$!#VC%6~Q7!uk$6if>Q6|Q6}Q3H!u$+!|3$;Q!%'U$3WO1S7!$sZ$7MO2S7N!#MQ/7NQ2QQ41O1S7O!u#%Q74fkf1f?f>f=!$4S<1kQ7J!v%$Q3nQ7Lf4!ud%P!t:%Q!}g,PQ7OO2S7RO2S7S!~]&!sF1L!vJ'T!~R$QQ7S!sI2!~R/LO1S7UO2S7V!~R&QO1!~OIRQ7V!~OdPQ7P!}_'PO2Q7OQ7U!$K/R1Q7!$qh&!uu$!~L0T!sn-!%Pc1!%QP%g036YS7W!s1%7!sn+S7XQ2jO3Q2kO3!%Pb%!sj4!%QD&!se$Q7XQ2o!sX3!#3m$!s7%!#3q&w!$5S|7DQ!$cY-!u@%YQ39O3O3S7Z!#3{/!~iM7ZQ7Y!$5Y6!u7o!$Z[$9!tkI9!tk$!#mc&!#j/'4p!#Hd'7!%Ei$!u#27EO8!#4lH!s+$!%L^2!|T$GQ!~a%\!#Q$/7\!}6+Q1@Q2UQ1Kf3Q!tU$!#56&2f3O2S7]!sA%1kf2!#56'!#53'!#591!s+$@f0f6!#5A$nfBO2f1f5O5!#5=B!u+0!#>1$!#MN%Q6l!#3e$^O2S7_!#A@$`!#4|+_Q!#4t'1Pfk!#7a$a!tk-1e!t'&!s\1!#Av-!#Am$jg037kQ6ofjQ6pf>Q!#NA$7^!#4X&b!#B10!s[+9UQ!sB<;?!sB4!#P{$3<h!s@%1!s@4>S!s@4!#RA$3@>!s@-!#Nj&!s$-!#CS'Q!uyM6nfjQ7b!%/F-!sd3O4i2^2Hk!wr$^!s+$]f<Q70Q6s!#`3-!#Ep$!#F[$c!#9k0c!t<'s!t5/!#ECD!xz&!sy$d!xw%e!#8s+d!$R1$7fO2S7g!#9^%!sF05D!x+'hQ4TQ7eQ7g!sI3GO2S7i!#9N%e!#9NJfQ7i!#9NcdQ7d!#8a&dO2!$QZ5Q7h!s}&!#D62!#Cty!#B/06!$sb$7j!#75Zj!$QZ0!#54/!#BxR!#Bj$!x{%k!#5$0k!xX+Q!#B\6Q!#BHF!#_O$_2A!#^o$_i2`2A!#^O$`!#^ODa2A!#^O$a!sR?212!sx%!#`q$8i2b2a!|g%bQ3MeQ3JQ3NQ3OQ1|!%sl5|!%sl1]!%sl'fH!#^q'25Q1=!s%$!#ZZ,t!#4I/_g03B0S7l!#ZM2i!&=;$!#[N'7m!#W|$Q!#?\$CZS7ng03D8S7oQ1<!~C%LQ2YO1S7pO2S7qg03DbS7r!&Kv$O2i2c2w8!uY$cO2!tl6_Q6j!tl0`Q7l!&Df$O1Q!tP/Q7qQ7r!&LV$!$~w%cg03FRS7s!#Zs'4f0!t,0aQ6w!t,0bQ7l!&EF%!t,85!t,%!sh,bQ6y!sh0cQ7lf6!vX3!#7<2!s|+nQ!vK%1O2Q7pO2Q7r!sd$3Q7s!#Y8'4!$BA,6x!t=0eQ7lf8!t=33!t=C4!t=-9O1O3g03HJS7t!wG3fQ72!t?0hQ7l!#V@&S7u!vC7;!wJ/f5!#Z,7!#Y|&7l!#Y|2if5!u41S7v!u755!u7-:O1O3!#Xu$7v!#|6'!#Xb<7u!t:,6!vH2!#XB-Hd!#9z@!#X+4|O1S7wO2S7xO2S7y!#X+:IO1S7z!#9u&{!#X%&y!#X%=zO1S7|O2S7}O2Q!#WyJxQ7}!#Wyh7@Q7wQ7|!#WnR|Q7z!#:e&z!#LH2{Q!#:^q!#W#Xz!#Up1~!#:%+~!#:%R!#Ur0!xR&!s?$!#Uf-!s?'!#:,Yf0!#:/$d3H!#6=%di2e1R!s1$e!#r+B!}O&!#:%512!#:%+i2f2Hb!sR$f!s+$9!s+$:Q3Ne!&7;C1!&-/11QQ2;Q2<!#5_$=O3fH!&+O$f0O4Q1@g03JbS80!#:0$1ff2O!&Ub&!#ES$4!w$,!%3''!sE$!&+B'Q1Qg03LGS81g03N4S82g03OaS83!#j:$f!~4%QOS84f1O1O3!tG%S<S85!#iJ'1ff6O1f3!#S/$1=Q5!tQ$Q2q!&op$86O3S87!#g7$!%rU'LQ1hO1S8!%%d$89!#Lx0i2g1v!xM$gi2h1o!s1$h!y,%!uj%_!&XN'x!ua8v!uX&Q81Q82Q83!#k?$f2O2Q!uD-Q!u?%!#mp$ff7!u?&!t}$!tc3!t^%!tY%g03TdS8:faf_f5f4O4f0!th&a!&Zd'v!wK=!&_+$8;!tt4ff:!tt<!#lv$ff:!ttKfCf8!&q_,KQ1I!u\&!#QQ%Q!tk$g!s;&Q!&`W4Q1j!sU-H!vE,!u>&7!u>%<O2Q!&`C0Q1oQ1pQ!&`4$7O1Q8<O3Q!&`/-!ta08!ta78!ta<8!ta48O1Q8;!tUA!sJ&!tU/Q8:fffdf:f9!#@z$!t_':!t_7;!t_<;!t_4;!vB+;!vB%=!tkA;O1Q8=!tk1!tM2<!tM<<!tM4<!tM+<!tM%>!tMA<O1Q8>!tM-Q8:fjfhf>f=!v8%!tW->!tW<?!tW4?!tW+?!tW%?!tWA?O1Q8?!tW/!t-/@!t-4@!t-+@!t-%@!t-A@O1Q8@!t-+Q8:fnflfBfA!u]%!t8'B!t84C!t8+C!t8%A!t8ACO1Q8A!t8,!sr/D!sr+D!sr%B!srADO1Q8B!sr&Q8:frfpfFfE!u&+!s|$F!s|+F!#83$!sy?G!sS+GO!#3o%rO3!#C=03J!#5'%tQ1ffI!sX+I!u'%C!#57<K!#9\&S8D!#57/yfM!#571S8EQ!#5:'x!uA&M!#5:$S8F!#5=D!y8-!ts$!w22IO1Q8CO!%en$!t{&!$,R%!t{&J!uE%!#nQ%!&rk0wQ1R!so&KO1f1O!&s@-!#:L&i1i!tY$iO2!vO&uQ1ffJO1Q8GO4fC!tn,K!tn4L!vu+L!w|'!tw;M!tw%H!tw7z!tw,N!tw:!tr+!tM/MO1Q8H!tD?N!tD%I!tD7{!tD,O!tD@!v6&y!tn&Q8I!zz1O!u|+O!u|CQ!t^%J!t^7~!t^,R!t^A3J!w[,Q!w[4QO1Q8J!tT&S8K!tW8R!{K,L!tW>S!tW%S8M!tZ:S8NO2!#O^$8KQ8N!#NQ$8LfgQ8Mp-0!|s'!#Iq$!&@u63xO2Q2pO3S8O!#ns8i!#n|,lO3O3S8P!#nk=!#{^$!s+%tQ1Gf4O2S8Qf2Q!#{i+8Rf1Q2vO4!#^zZ=!#KBG!#m1&S8S!#nAZg03V]S8T!sB7f6O6!tVB!zE%!ux$UQ3!$gW&2]!#n$'S8V!tiE!#aaI9O3S8WQ34Q8U!#aY&!t$`<!vd$5!sr4!#qc\!tz+!y]$X!#cOG8X!tU$!&@c+O8!s$%!#qKLi2j4__x!$BM$ji2k4__p!#a^$k!|43!#:/+f!}V$Y!~>$f5Q1Hf4!x%%!&|7%f2!{B%Z!':q$K!&S@%!#9K,kf4f5O2S8[!sG%8[!%x1'!#://!#:;0!#r#/!s+$j!s+$kf0Q2\!&P3-lQ1jfT!#5'$\f2Q1ffTO1f1f;f=fIO9!#R=$Q7tQ1ZQ1Z!&WjHf1Q1cp+01C!#Pc,!&w,&1HQ!&y9%!#4P$U!#<\&]!uX&]!s?&0O1Q2:O2S8!#qp%O!&XU,0123fT!tf$!t]EU!t]&B!t]FTO!w|&_!t]&_Q!tN3fSQ3J!t=>T!t=&A!t=%dQ1[fSO!'EH$Q!#Sc'SO!#Sc$S8`!tV,SO1Q8MO2S8a!tK$M!#7m+!wr&S!#8F+bO2S8cO2fRQ3JQ8`Q8cfQ!s1$aQ8b!zT,!#n/l=Q!#4v94O!~=/!$3ME!}p+!};N!|w/@Q5!#CP$1Hf1Q3F!#Z<6!{Y+1Kf2Q8\O2!{G-O!%4$$A!}s0!$6a3!$%nZ!vE:5O6Q!#9@/!#4eE8W!vHU@!#4G6@f3Q!#4:$KQ3F!%yP$3O2!vX<@!v^+3GQ!~{0!#~F&!$QN+!#[d%2O4i2l2Hi!tN$l!s+$i!#^<$m2HW!s6$mi2n2W!#69$n!$QBDo2W!s2%o!$Pn=!uX%8DQ8EfF!#]B/!#IQ%yQ!#IC-!s>,z!#F4,4!#\4-3O1Q86!$I@&!$&8&!#[y$!se5OO1f5!se/4!se01HQ1I!#88$dQ1Kf4!so&O2f0!sp&|!sp&PO1f6!sp/5!sp66!x3$f6!t^'3J!sl&}!#EU,8O2S8e!so,7!so&S8f!sr/7!sr%7!sr&g03WAf~f}Q8eQ8ff!$'X1!#E#$9O2S8g!#~W/8gQ6!'%T%fif1!$8~0!yM%:O2S8h!#Ed$i!#Nn%kQ8h!s_$S8jO2S8kO2S8l!w#$!sI0!$v|+8mO2S8nO2S8oQ4TQ8iQ8k!sT26?O2S8p!#~H$8iO1S8q!#kI@1f!$zX%!tm%rQ8jQ8p!#kSb8hQ8h!#jn%8hO2S8s!$|R%!${Z'0O4S8tQ8o!#?'3!#H<:yO2Q8P!$8-:!sJ%zO2Q8O!$7x?s!tc$Rf1!#H8/5O2f3!#H5+!#H,\!#EFE!&`B&3VO2S8uO3S8v!$`sY8vQ!$}+/!$8;|8u!#EHHu!#J]/O7S8w!tcZ!#9A97O6Q!#Ipd:!#Ibs3!sr3!&av$!#H>R!s+$ji2p4__x!$cw$p!#:s6!#:y%!#Gu%1!#6c$x!#4I0x!%%?0!#5R+5O2S8yQ1Kf5f!#`~&f7Q1Hf5!#Hu,8[!#6o%!sY&Q1@Q!s\&!#HZD!#H`Bp!#Hf,f<!#Hh3V!#Hh$zQ1ffVO1f3f1f:f=f?fKO!v`%!$h#%g03Y@p+01Bf1fUfTf9fSfRQ4HQ8lQ!#6$18nQ!#5fF!#5\%m!#5\h!#5Q$!%2D&!#5V-Q8o!t$0!&o\+!$RA,!#4_&Q!#4M~!#4M/5Q!#4B${!$5HY8{!#4BP!#3#-!#{v^!#D^+7!}%+Af0f2Q3CQ3D!#Fv%!}5HQ!|s80!#Nm$|!$6w/8|!|s5!#@{%!|i+Q!$Dt&8ZO!$DmC!|2%f0f<Q8zf3!{g'1f:O6!{_/Q8t!yW0!#I9k!y:G9Q35O3S8}!y:[}!y::!#;@Ag03[>g03[e!sx'9!sl,!$JI_f!$bB$8~!xL1~!xL3QQ1Gf1g03\HS90!$JD$O3!x;;f0!#4o+<!#N:,!x0%!ss%:Q90f1!#D[%O2O3Q3uQ1Gf!$MG$!#l4+p+01DfWO!tw$Q84!$40$i2q1z!uK$qf8Q90!#Kt$UO1!sN$!yH%GO9!%fw4!#Fi%6!%fw$!s6+!&Zh'8fO2O!&pV$f0O4i2r2Hv!se$ri2s2Bt!s2$s!#L711!$>&11i2t2Hc!sR$ti2u2Ho!s2$u!s+$g!s+$h!v5&Ci2v3_H!#M8$vi2w3RBC!s3$w!#MEDx3_H!s3%x!sSEy2_!&r^$y!sREz3RB!s3%z!$@fA1i2{2HB!sR${i2|3HWr!s3$|!s_=i2}2r!se%}!sR$^i2~2H!s^%~!s+$!#[;%Q3Oe!${V,302TCpB2130i313WG!sY$31i322WA!s2$!#QQ%n21!$C::332DJ!sR$3!sRE42WR!sR$4!sRE54Hres!sT$5!vTBGi362WG!sR$6i372A!s2%7i382S!wm$38i392G!tL%9!z0?!tL%:2A!sR%:!sRE;2GL!sR$;!sRE<2CX!sR$<!sRE=2WF!sR$=!sRE>2m'!sR$!#4R$Li3?2s!|n$3?o").
Qed.

(* [comment removed for export] *)
Lemma rmrep_transport_agree' : forall st m m',
  rmrep st m ->
  (forall a, 0 <= a < 2^64 -> rrepfoot st a \/ rgrp_region_addr st a -> m' (wa a) = m (wa a)) ->
  rmrep st m'.
Proof.
  intros st m m' MR AG. eapply rmrep_transport_agree; [exact MR| |].
  - intros a Ha Hf. apply AG; auto.
  - intros a Ha Hg. rewrite (rwview_ext m m'); [tauto|]. apply AG; auto.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rpres_except_of_munch_nw : forall C W m m',
  munch W m m' -> (forall a, 0 <= a < 2^64 -> ~ C a -> outside W a) -> rpres_except C m m'.
Proof.
  intros C W m m' MU HW a Ha Hc.
  assert (E : m' (wa a) = m (wa a)) by (apply MU; rewrite wa_unsigned by lia; apply HW; assumption).
  split; [exact E|]. rewrite (rwview_ext m m' (wa a) E). tauto.
Qed.

Lemma rpres_except_agree : forall C m m' A n,
  rpres_except C m m' -> 0 <= A -> A + n <= 2^64 -> (forall a, A <= a < A + n -> ~ C a) -> agree_on m m' A n.
Proof. intros C m m' A n HP HA HB HC a Ha. apply (HP a); [lia| apply HC; exact Ha]. Qed.

Lemma ru64arr_pres : forall C m m' A ws,
  rpres_except C m m' -> u64arr psegs m A ws -> (forall a, A <= a < A + 8 * Z.of_nat (length ws) -> ~ C a) -> u64arr psegs m' A ws.
Proof.
  intros C m m' A ws HP H HC. pose proof (u64arr_bound psegs m A ws H).
  eapply ru64arr_agree'; [exact H|]. eapply rpres_except_agree; eauto; lia.
Qed.

Lemma ru8arr_pres : forall C m m' A bs,
  rpres_except C m m' -> u8arr psegs m A bs -> (forall a, A <= a < A + Z.of_nat (length bs) -> ~ C a) -> u8arr psegs m' A bs.
Proof.
  intros C m m' A bs HP H HC. pose proof (u8arr_bound psegs m A bs H).
  eapply ru8arr_agree'; [exact H|]. eapply rpres_except_agree; eauto; lia.
Qed.

End CANSEC1.
