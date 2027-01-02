(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA StepF SysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import BImg AProto ABase ABytes ASecFacts AMalloc_iface ADepot_iface ARep ALayout AHeapP ARepKit ARepFrame ARepExt ARepExt2 AKit AKit2. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import AModelFacts APrimFacts. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import F_apoison F_aalloc1 F_aalloc2 F_aalloc F_amalloc_icpt F_amalloc_pre F_aalloc2g F_aalloc3g F_amalloc_tailg F_amalloc_arep ARepStore ARepStoreG ARefill_iface ARefillP ACallocG.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AMallocPG () := KReplay.lz_vm "##Q-I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?1!s`<3add!sa@2!sD=8positive!sKI3!uS,4Init5Logic2or!uO>3mulC<9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW5BothW9AM!sE$PG7CANSEC14Pres7pfactsG!u-83and00!uI9eq00C9!u+x3Lib8RunConst4ATOP!vZ=sub!sC=pow!w{G!yP=6modulo!u^~5Frame=disjoint_fromK!w719Datatypes4list02I!sF<prod00K!sFA1C:!z'~!z'$5ABase9AINSTANCE!v_z4Spec9AsanEmbed4shad!v[B1C!{478eq_ind_r!yb=div!u<~!u<-6ASHOFF!}+84True!xO4!}c-!{1=7div_mod!uv83not!s`<=mod_pos_bound!#7F=!siBneg!si25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL+!wZy6Common7RunDraw:atop_range!uZ<>pow!vE$nonneg!sN<:pow!sJ&I4!sJ&9micr!u]$:ZM!s1';!s_%!uK$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!|d<3nat!sEC1!u2N1I!}vA!u~76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!w88!t|35!sJF3!sJF4K!ulL!te77EnvRing5PExpr!t@8!sI22!sIE1!tbD3Op203K!w,A1!sF<6option!tZG4!vbF6!x}<8B!sJ&!sH6!|R-CZ!sT$Checker_soundK!#C>:!|r>bool!#?#>!sF$1!tZA=!tZ0!sR6!|d&4find!~yN3!xCD!#4\%5!sOK7!sOK4!xU>3Pol!y@/!#J~5!|UG7!zqI!|QF5!#>y75False!#3@7!t565K!#?e<!#Dn~!#Dn%9ARepFrame8shad_div!unE7!wJ>N02".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
(* [comment removed for export] *)
Local Lemma ablk_int : forall lo hi, ablk lo hi ->
  exists k, 0 <= k <= 1 /\ 6811648 <= lo /\ 17594333495296 * k <= lo /\ hi <= 2147446784 + k * 18446744073709551616 /\ hi <= ATOP.
Proof. intros lo hi H. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; lia. Qed.
Local Lemma aobj_int : forall a n, aobj a n -> 0x10000 <= n ->
  6811648 <= a /\ a + n <= ATOP /\ exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof.
  intros a n H Hn. unfold aobj, sclr, iclr, KLS, AIMG_LO, AIMG_HI in H. pose proof atop_range. destruct H as (H1 & H2 & H3 & H4 & H5).
  split; [lia|]. split; [lia|]. destruct H4; [exists 0 | exists 1]; lia.
Qed.
Local Lemma aobj4_int : forall a, aobj a 4096 ->
  4096 <= a /\ a + 4096 <= ATOP
  /\ (exists k, 0 <= k <= 1 /\ a + 4096 <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a)
  /\ (exists j, 0 <= j <= 1 /\ a + 4096 <= 65536 + j * 18446744073709551616 /\ 6811648 * j <= a).
Proof.
  intros a H. unfold aobj, sclr, iclr, KLS, AIMG_LO, AIMG_HI in H. pose proof atop_range. destruct H as (H1 & H2 & H3 & H4 & H5).
  split; [lia|]. split; [lia|]. split; [destruct H4; [exists 0 | exists 1]; lia | destruct H5 as [_ [H5|H5]]; [exists 0 | exists 1]; lia].
Qed.
(* [comment removed for export] *)
Local Ltac dlia := repeat match goal with |- _ /\ _ => split end; first [exact I | lia].
Lemma amalloc_prim_eq : forall RESV st n c,
  1 <= n -> is_primary n = true -> class_id (needed_size n) = c ->
  amalloc ATOP RESV st n =
    cache_alloc st c (fun st1 (ok : bool) =>
      if ok then SRet (set_next (N.succ (a_next st1)) (set_live (<[ a_next st1 := CPrim c n ]> (a_live st1)) st1), Some (a_next st1))
      else SRet (st1, None)).
Proof.
  intros RESV st n c N PRIM HC. pose proof (prim_facts n N PRIM) as (NS & RZR & RZE & RZM & RLR & RSR & RSM & NSR).
  unfold amalloc.
  replace (2 ^ 40 <? n) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (2 ^ 40 <? needed_size n) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].
  rewrite PRIM, HC. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma slot_carveG : forall m AB S n rz,
  junk_at m AB S -> (rz = 16 \/ 32 <= rz) -> 0 <= n -> rz + n <= S ->
  exists b0 b1 szh szl ctxj uj (j1 j2 : word),
       rw_cells bsegs m (AB + rz + -16) [C1 (Z_to_bv 8 b0); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 szh); C4 (Z_to_bv 64 szl); C8 (Z_to_bv 64 ctxj)]
    /\ 0 <= b1 < 256
    /\ rw_cells bsegs m (AB + rz) [CB (Z.to_nat n) uj]
    /\ (16 < rz -> rw_cells bsegs m AB [C8 j1; C8 j2] /\ junk_at m (AB + 16) (rz - 32))
    /\ junk_at m (AB + rz + n) (S - rz - n).
Proof.
  intros m AB S n rz JK RZ N FIT.
  destruct (Z.eq_dec rz 16) as [->|NE].
  - destruct (junk_split m AB 16 (S - 16) ltac:(replace (16 + (S - 16)) with S by lia; exact JK) ltac:(lia) ltac:(lia)) as [HJ R1].
    destruct (junk_split m (AB + 16) n (S - 16 - n) ltac:(replace (n + (S - 16 - n)) with (S - 16) by lia; exact R1) ltac:(lia) ltac:(lia)) as [[uj UJ] TL].
    destruct (hdr_of_junk m AB HJ) as (b0 & b1 & szh & szl & ctxj & HDR & B0 & B1).
    exists b0, b1, szh, szl, ctxj, uj, w0, w0.
    replace (AB + 16 + -16) with AB by lia. split; [exact HDR|]. split; [exact B1|]. split; [exact UJ|].
    split; [intros; exfalso; lia|]. exact TL.
  - assert (RZ2 : 32 <= rz) by lia.
    destruct (junk_split m AB 16 (S - 16) ltac:(replace (16 + (S - 16)) with S by lia; exact JK) ltac:(lia) ltac:(lia)) as [LHJ R1].
    destruct (junk_split m (AB + 16) (rz - 32) (S - rz + 16) ltac:(replace (rz - 32 + (S - rz + 16)) with (S - 16) by lia; exact R1) ltac:(lia) ltac:(lia)) as [MID R2].
    destruct (junk_split m (AB + 16 + (rz - 32)) 16 (S - rz) ltac:(replace (16 + (S - rz)) with (S - rz + 16) by lia; exact R2) ltac:(lia) ltac:(lia)) as [HJ R3].
    destruct (junk_split m (AB + 16 + (rz - 32) + 16) n (S - rz - n) ltac:(replace (n + (S - rz - n)) with (S - rz) by lia; exact R3) ltac:(lia) ltac:(lia)) as [[uj UJ] TL].
    destruct (hdr_of_junk m _ HJ) as (b0 & b1 & szh & szl & ctxj & HDR & B0 & B1).
    destruct (c8c8_of_junk m AB LHJ) as (j1 & j2 & LH).
    exists b0, b1, szh, szl, ctxj, uj, j1, j2.
    replace (AB + 16 + (rz - 32)) with (AB + rz + -16) in HDR by lia.
    replace (AB + 16 + (rz - 32) + 16) with (AB + rz) in UJ, TL by lia.
    split; [exact HDR|]. split; [exact B1|]. split; [exact UJ|]. split; [intros _; split; [exact LH| exact MID]|]. exact TL.
Qed.

(* [comment removed for export] *)
Lemma malloc_post_gen_shift : forall DI L ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc n t c cnt AB UB PG pgw lo b1 maxc csz uj m0 m1 ms',
  malloc_post_gen DI L ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc n t c cnt AB UB PG pgw lo b1 maxc csz uj m1 ms' ->
  munch [(bv_unsigned sp - 4096, bv_unsigned sp); (t + 208 + c * 80, t + 208 + c * 80 + 4); (t + 2784, t + 2792)]%Z m0 m1 -> wmono bsegs m0 m1 ->
  malloc_post_gen DI L ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc n t c cnt AB UB PG pgw lo b1 maxc csz uj m0 ms'.
Proof.
  intros until ms'. intros PM MU0 WM0. unfold malloc_post_gen in *.
  destruct PM as (id & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & sj' & stj' & E & MU & REST).
  exists id, t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m', sj', stj'. split; [exact E|]. split; [| split; [eapply wmono_trans; [exact WM0 | exact (proj1 REST)] | exact (proj2 REST)]].
  eapply munch_trans; [eapply munch_weaken; [| exact MU0] | exact MU]. unfold sub_fp. cbn [outside]. intros q Hq. lia.
Qed.

(* [comment removed for export] *)
Lemma amalloc_post_shiftG : forall CI AHEAP L RNG RNG1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st st' LB n lo m m_pre r RNG2 ms',
  amalloc_post CI AHEAP L RNG1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st' LB n lo m_pre r RNG2 ms' ->
  fp_le RNG RNG1 -> aheap_pres CI LB (bv_unsigned sp) m m_pre ->
  amalloc_post CI AHEAP L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB n lo m r RNG2 ms'.
Proof.
  intros until ms'. intros PM LE PRES. unfold amalloc_post in *.
  destruct PM as (FP & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & E & MI & ST & PR & REST).
  split; [eapply fp_le_trans; [exact LE | exact FP]|].
  exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m'. split; [exact E|]. split; [exact MI|]. split; [exact ST|].
  split; [eapply aheap_pres_trans; [exact PRES | exact PR] | exact REST].
Qed.

Lemma ablocks_xbusyG : forall L st st' X X' LB, ablocks L st X LB -> x_busy X' = x_busy X -> a_live st' = a_live st -> ablocks L st' X' LB.
Proof. intros. eapply ablocks_same; eassumption. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section Pres.
Variables (sp t SB c mu ACL lo : Z).
(* [comment removed for export] *)
Notation Wp := ([(sp - 4096, sp); (t + 208, t + 3169); (AINSTANCE, AINSTANCE + 728); (SB + 137438953472 + c * 128, SB + 137438953472 + c * 128 + 128);
                 (SB + c * 4294967296 + mu, SB + c * 4294967296 + 4294967296);
                 (shad (SB + c * 4294967296 + mu), shad (SB + c * 4294967296) + 536870912)]%Z) (only parsing).
Definition pfactsG : Prop :=
     (ACL = ATOP /\ ACL <= lo /\ lo <= sp - 4096 /\ sp <= 2^47)
  /\ (4096 <= t /\ t + 4096 <= ACL /\ (t + 4096 <= 2147446784 \/ 17594333495296 <= t) /\ (t + 4096 <= 65536 \/ 6811648 <= t))   (* [comment removed for export] *)
  /\ (17594333495296 <= SB /\ SB + 137438957568 <= ACL /\ SB mod 65536 = 0 /\ 1 <= c <= 31 /\ 0 <= mu <= 3758096384 /\ mu mod 8 = 0)
  /\ (t + 4096 <= SB \/ SB + 137438957568 <= t).
Hypothesis PF : pfactsG.

Lemma Q_stack : forall A k, sp <= A -> 0 <= k -> disjoint_from Wp A k.
Proof. intros. pose proof PF as (F1 & F2 & F3 & F4). unfold AINSTANCE in *. cbn [disjoint_from]. rewrite !shad_div. unfold ASHOFF. repeat split; try exact I; Z.div_mod_to_equations; lia. Qed.
Lemma Q_img : forall A k, 0x10000 <= A -> 0 <= k -> A + k <= 6811648 -> (A + k <= AINSTANCE \/ AINSTANCE + 728 <= A) -> disjoint_from Wp A k.   (* [comment removed for export] *)
Proof. intros. pose proof PF as (F1 & F2 & F3 & F4). unfold AINSTANCE in *. cbn [disjoint_from]. rewrite !shad_div. unfold ASHOFF. repeat split; try exact I; Z.div_mod_to_equations; lia. Qed.
(* [comment removed for export] *)
Lemma Q_slot : forall A k, SB <= A -> 0 <= k -> A + k <= SB + 137438953472 ->
  (A + k <= SB + c * 4294967296 + mu \/ SB + c * 4294967296 + 4294967296 <= A) -> disjoint_from Wp A k.
Proof. ltac2:(KReplay.run1z (kr_t_AMallocPG ()) [] "#%=;p%1p%2p%3p%4p'2g0000S10Q10g000NS11p,2SBf1O2Q11g000jS12!s5,1HS13f3f2O2Q13!sR$g001eS14g002CS15Q!s%~!s%3g002hS16O1O1S17O1S18O1S19O1!s9%:!s/%!s3%;O1S1<!s4'=!sA,!s9'>!s3/?!s/'@!sK1AO2S1BO2g003MS1CQ11Q13f4f3!v2$!v5-3gS1Dp,1cQ14Q1@O1S1EO2O2S1Fp,2muO2S1G!vx$!s^$FQ1EO2S1Hf4O2O2p,2PFg004Dg006ES1IQ1Ig006`S1JQ10p,3ACLg007:S1Kp,2rcO1O3S1LQ1IQ11!sF%p,2loO2!s9'2log008cS1Mp,2sp!th$!v6$NO2S1O!t\$!s@$g009@!sE$5Q!w#'PQ!xU$9]S1QQ!s%,!sG,RO1S1S!vH'TO2S1UO2S1VO2!uo%W!tW$I!ui$Np,1tO2S1X!s8'3p,1tQ!tY%Y!u6%O2S1Z!sF$!w/%Y!ta'!s%D!tm/Q!s%L!u?&[O1S1\O1S1]O1!s$5S1^!s1,_!sH7!sC'`!xN&!u'J!u45!s%J<!tS=!s$IS1a!wV%O2!w21=O1S1b!u=Q!tq8!sA+!w&&cO1S1dO1!s$I!tk'S1e!yc'f!yc-a!}'$O2S1g!yd-2SB!u&O>!tO?S1hO2S1i!zV,j!t8$J!#6;$:BS1k!t@&bO2S1lQ12O3!tq-4!up$p,1cO2S1m!|w$!~z&]O1S1nO2S1oO2S1p!s\-2!#31%!}N%mu!yaU!s%M!{\$q!u{?O1S1r!sG@!w`$s!v5%Q!v0$!u&&8O1S!~N%u!v8$!x4%!sV%v!z1+!x5&!s3$i!xb,wO2S1xO2S1yg00:bS1zg00<QS1{g00=1!t;$0O2S1|g00=QS1}!s9%Q1Op,2spO4S1~Q1{Q1|Q!sB,!#3w%!vp2QQ!zZ$20O1S2!uo,22O2S23!s\/Q!s_4!s8%!{<6S24O2S25O4S26!tW2g00>1S27Q13Q27!t^1!sz+S!sv38O2O4!uI5Q1BQ!#9m,:O1S29!vd$2:!t/$:Q29O2S2;!sd6GQ1H!s=4g00?cS2<Q1GO1S2=!sl$<Q1FO1S2>!t4$?O1S2?O2S2@O4g00ANS2AQ1|O1O3O3O3S2B!s/'Cf7f6O3f0Q1WQ1y!{N$fQ1xQ1zQ2Cf;f:!sC%!s:%IQ1vQ1w!sC&?f>!sC%vQ1wg00AnS2D!um%g00BLS2E!u:$tO2S2Fg00BiS2GO2S2H!sL$!#9='3fCfBO2S2IQ!#;;-fC!vG%J!sQ,2IQ23!zO%25!sF'K!sF0!wv9!s5+5!#5T0QQ2!y34!s$3S2L!#>V'2LQ28O2S2M!tL'N!tl1:!tl&;!sF'O!tl1!#?I&H!sF'P!sF/f0!se&@!sE%g00DVS2Q!}U,O2i201zpB0120Q!w6'Q2EQ1F!w1&RQ!w+%S!w+&!v_%!vE%!t}%!tc%!tI1Q2H!u\'f0Q2?O2!tQ%Q!tL1!tG%g00E2S2T!x0,BfAO2S2U!x01B!uZ%V!t7-U!x0/!sF&W!sF1!w5&2M!sF'X!sF1!w&,!sF&Y!sF0!w&-!sF&Z!sF13Q2F!#>CW^O1S2[!yFE\!vW$!yH%13Q2RQ2\O2!vs%!ta&]!vv$S2^O2S2_O2S2`O2S2a!xb$EMS2b!#:],2cg00EnS2d!#7q&bQ12O3S2eO1!s9%!sT&3Q1DQ1bQ2E!se/fO2Q1lO2O3pB1000S2gg00FGS2h!sM/ig00FnS2jQ12!s9$Q!#;=&!sd$Q2jQ1l!s?$O2!so'kg00GJS2l!so/m!sQ$!tr$!sj$!s4&l!v3&l!s?$!sj,ng00H1S2o!sj/pQ2e!ud&2f!ud$!sU'qg00HWS2r!sU/s!sU,1!tZ%!sW,t!sh$0!tG$0Q!vx$mu!|;&uQ!vs,t!vs&vO1S2w!vv+mu!vv't!vv%!sc+xO2Q1u!vv/yQ!vq$!sH+zQ!vl&!s4${!vo-u!vo&!sP%!v',|Q!vj$!sh+}!sL$!ti$2S2~!vm't!sh%11!sh$!vm/30Q!vh$!sh'31Q2v!vh'x!vh/32Q!vc$!sP+3!sP,1u!#@y$!sR+4!sc$0!t=$0g00I=S35!#LW%!uM'!#ACj!#F&1_!}$C!s$=Q!#NK+!vK%!s5'!t{|!s%'!#3-D!s$D2O2S36g00JnQ1PQ1TO2S37!yh'P!uH&2!s?$!s<'U!xv'!w~'8!sK'PO2S39Q2Qg00KV!sw%f1O3pB0000i212HapB0121S3:Q!sP$!sa'!s{/!sF$;p-0!s%/!#@@&!s%/{g00L:S3<g00LfS3=g00MRS3>!yV%N;S3?!s1&dS3@Q!s%'g00OCS3AO1O1S3BO1S3CO1S3DO2Q!sc$Q!s^$Q3CO2S3E!s:1BO2S3F!s:1@Q!ss$2S3G!s9'AO2S3HO3S3IO3S3JO3O3g00ObS3KO2Q2AQ3<O1!s:$PNS3L!s5$g00PnS3M!sh$M!u1%QLS3NQ10f4O2f2g00QjS3OQ10O1O4S3Pf1!sQ%Q!sL%5O2S3Qf3!s5&6O2S3RO4O4g00RHS3S!s`$g00RfS3Tg00SJS3U!s;'T5S3Vg00TTS3WQ3Wg00U4S3Xg00UTS3YQ!sQ&Q3VQ!sG$Q!sB$V8S3Z!sB7f8O6S3[Q!s`=\S3\!sB:W@S3]!u{%WkS3^!s1%XNS3_!xm$7O2S3`g00Y1S3a!s9$hO2S3bO3S3cg00YTS3dQ!sT&RO2S3e!u~$Z;S3fO7Q!u&:9O6S3gO7O7g00Z[S3hQ3WO1Q3T!sU7!uR:!t';:O6S3i!s[<!v&8Q!u}$Q3eQ!uE,[O2S3jO4Q!u@%!suWjQ3dg00[=!s4$!s}%!#T]%2S3kQ!vr&NO2S3lO3S3m!t=+!uR9;O6S3nO7O7O7Q!vTC!ti@^!ta-!{%$o!s4'!#\k%2O3S3p!v-$!sR%`!t}'!}/$qO3!tz&S3r!tY'g00[`S3s!t^V!t8%!uvC<O6S3tO7O8O8O8g00\D!sN,XO2S3ug00\ff0!~#$]Xg00^2S3vg00^RS3wO2Q1JQ!s6$_2f0f2O2Q3wO!wm$_!u^$12f1O3O4S3xi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x!#H;$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__p!sz%;i2<4__p!sz%<i2=4__p!sz%=i2>4__p!sz%>i2?4__p!sz%?!#88EIf6!#>@&3f3!~F$f4O2f7!#G,$If9!sE%f5f6!#E'&f6Q1Mf3!{#$O2f:!#J|$!sj&2f3O2S3yQ13f5!yK$O!#^F'3f3f4O2Q1Mf5!sd'=!#;;0!#:J,5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?f0!#L7'TO2Q1VQ!#fM%JQ10f;!#D\$3z!s9$!#[l$!#Ya%f4!#YK%S3{O2S3|O2S3}Q1gp,2lo!#g2'SB!t'%SfTfCfKfPO>i2@7__arith!y/$@i2A7__sat14!s7$Ai2B!s7&5!s7$Bi2C3H13!s3$Ci2D2r0!s2$Di2E2q!s2%Ei2F3H12!s3$Fi2G3H11!s3$Gi2H3H1!sM%Hi2I2H9!s2$Ii2J2H8!s2$Ji2K1r!s1$Ki2L1q!s1$Li2M2H7!s2$Mi2N2H6!s2$Ni2O2H!tl%Oi2P2H!u1%Pi2Q2H!tw%QQ2TQ2WQ2aQ2cQ2gQ2iQ2kQ2mQ2nQ2pQ2qQ2sQ!#I02uQ2yQ2zQ2|Q2}Q30Q31Q32Q33Q!#Eu0Q!#Ep+36Q37Q38Q3:Q!#@EHQ3<Q3=!#?%3!s%%DO1S3~O1S40O1S41O2S4!#?}'FQ3HO3O3Q3KO2S43!ss&!s/+!s|+!sY,EQ3GO3S44!s\&!sP%g00`=S45!tS341O1S46O2S47!sB040O2S48!sP'~O2S49!tY%!tB&g00`iS4:!s1%aRS4;!ue$bO2!u+$!sL+b;S4<!s1&dS4=!s1%cES4>!#9t&4?!ta-6O1S4@O2S4A!sl'Q!sg$Q4?Q48!s:,9Q44!#\e$!ub&!#BG-!s='!#BH$!#Aj&!#Au,!s+%!#B8$f6Q3RO4f3!s='Qf6!sB'O4O4O4Q!#B$%!#:~;!s=8g00ccS4B!#9yUa!vk'S4Cg00dGS4D!s<'2O2S4E!#:<%O6S4F!#<m+!s{@`Q4DQ!#B8&dnS4G!vg$C!#<\%2!xc$!x&$!#<l$SO2S4I!#<K'O8!#=}Cs!#><[kQ3lO3S4JQ3dQ3`!#<j'!sa@c!sS$k!tn'!#?mDY!wQ\aO2S4K!tk2!su:[!t7X4IQ4DQ!xG+Q!#Ek$!uK]!#EM<n!s@<!x-V!wx&!vD%`O2S4L!x'H!vk&!x''S4MO7Q3t!ujJr!#EH``!tJ$o!tw+!sr'!#D\\!{++!v#$22O2!|F+!{fK!s`%4O2O3!tm0!#E9&!s$%Q3uQ3xpB212!#<m$!#;G$!#BJ$!#BB$!#C6$7!#CX$!#CP$!#CH$!#C@$!#C8$!#C0$!#C$$!#BxJ2eg00eQS4N!#Ud%4O!#@/+!#aa%f6O2f5!#]Z+!#BF,Q1N!#CP$!s7&4!#Ca$3!#C]%!s<$af5O2S4PQ1If8!#AS+6Q12O3f9!#C]&If;Q1If<!#e_+!#Ca$NO2!zD$Q4P!#CN$!#D4,4f5O2Q13f7!#D1'1f8!s;%!si'6f7!sJ%8!x2%!sb'8!w_$f6!#^V+!s+D!#D[eeQ1ZQ1XQ3|Q1jf<f;!#Ck%1tfSfTfAfBfCfGfPfROA!xt$@!s+$!s2%B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$!#BK$XQ2`!#BK~!#BK9Q!#B62JQ!#YZ0!#>32!#=z%1!#Xr%2O2!#=fE!#5v84M!#Os:4O6!#Rdbk!#4BP!tV95O6!#3uG!#3r$LO2!s1'8!#3}9!#3uK!#3]&!wk0!~2'1O2!$8d$1f!$8~%Cf5Q!#qJ$2!|b6!|J1!|2&f0!}C&TfSO2!#r5%IQ1jQ3}O2!|%$fTfCfRO!#JV$!{s~!{s4YQ2_!#K@~!#K@B!#7V3!#J?1:!s+$;!tJ$9O2Q3FO3Q3I!#JD&!|K<P!|F+3!|F^!zk:6O6!sXR7!sX>!#BT<!#C|\!$1L$O2!#C~1gO7Q3i!#@9$!~Uc!#>}1qO3S4Q!#@#r4QQ!#Ic$!#^x'29O2O3!#@2,n!~NR!#?E-!#?9;i2R4__p!sX%R!zrCIf4Q1If5!#[H+!$5r-f3!#[I$f8!#=l$!#=2'1f2O2S4R!#?J%!#Z|-3y!#{y$f4!s>$Q1Df5!uq%2O2f;!#3~A!#=J-!#=>;!s+$R!#4J$2;fTO2Q3{Q1oQ3zQ1jQ1gp,1c!#4K$!#Z6$PO<!vq$!#4M~!#4M2ZQ2^!#4M~!#4M3!xG10!#3g&!#T?=Qf3!#Sz-!#3pC!#Hyb!}$'!{~21EO2S4SO3O3S4TQ3e!#I=O4TQ4S!#<63S4U!~$+4U!#I9Z!vq3!#F2'0!#<@$!{N$!{I$3Q!$Ji%4V!$JL$!sO%Q4V!s?$f0!|0-!|E$!|H&Df4!s`+Wf5!s`/W!s`%1!#=B/!#F`=f!$$w$!{b1O!#=/~!#=/9]Q2QQ2b!$8G&Q!$&f&!s7$!$&d'FO2Q1k!$8l'4X!#L-,2h!sc,!$&O,4X!#{k$4X!$&O/Q2l!sU,!$&<,!sU$11!sU$!#A$,Q2o!sU,!$&4'F!$&4,Q2r!sH54XQ1G!sH,F!s:'0!ua$F!ua3F!ua-R!ua&!$7D%4Y!ua2F!ua6Y!ua&Y!ua5F!ua6Y!ua&Y!ua5F!ua3R!ua3!sH34YQ1F!sH,R!s:'0!#BM~!#BME!#:_6!s%A!#f;$5!#g09!s%'4@O1S4Z!$'9$S4[O1S4\O1S4]O2S4^!#CW&AQ47!#eg/!#Cj/14Q1r!#@G$H!#dt2=!s+$>Q1[!#eS$_!#eS,]!#vk$!sW'^!#eV2!#gD%\O2S4`!t#3_Q!#f1-!t\/EO2S4a!u$$!sE7!zF$bQ3EO3!s?'bQ3G!#fD&!#fc1S4c!vj'!s/=!v4,`!u::[!u_/!vY2!v8&d!sR'Z!sR5aQ4!s:4dQ49!s:3b!#H9$!s4,H!uK6S4e!u7'e!uI6!#iL1!sa,!#<;0!s+5NQ10f<O2f>!#<I+f4!s>&8O2O4f2!sX6>!sX26!s>&:O2O4O4f1!t:<=!s`25!s>&9!t:$3!#TA17!sD&;!s~%O!#k,YQ!#k$]!z9$f!#eO/O6S4g!#jpIj!#jp'!#?-%4f!$$I,QQ17!$67%!#jr'qO2S4h!#jrN!uj:!#lcJe!tq4C!$+,,8!tl&4H!tae!#fm@Eg00enS4iQ4f!t8&S4j!t9,!#jPVEQ3!$/I'9O2S4!#gt&!#PN:@O6!w:_!y,K^!w@'!#E2$!to%cO2S4lQ!#E2&m!yQ7`O3Q4k!y4f!vwE!v?9A!#\-C!uC%\O2S4nQ!x</!vw~!vw14mQ3jO3S4o!va7kO3Q4n!#tc~!#tc+!v&%dO2S4p!#tn%q!zQ$e!#JRM3eQ3b!#JR$4p!vj+!u+D!|>WK!tk2!y1PB!#Yr=!tD@H!#u-1!#ZDP!t[9C!zfC4l!#tE,n!#]R$!vw&!t7PD!t7Dh!#9407!#[]K!tVPE!#^jSF!sX>!#x6V!{@$!#x'O!{50!ts9GO6!vLJ!#UF[4o!}CN4m!#To6!tkD!tTE!~J,!$?T+!s}aeQ!#zb~0Q2\O2S4r!#zeP!s+%`Q4rO3!sn'?!#zpA!#z|ji2S4__x!s@%Si2T4__x!sH%Ti2U4__x!sP%Ui2V5__x10!s5$Vi2W!s5$!$@$$Wi2X!s5$!$@%$Xi2Y!s5$!$@&$Yi2Z!s5$!ta%Z!s+$!#|A<B012Ri2[4__p!tg%[i2\4__p!tg%\!#Pge2vQ!#}#+!$>0&7!#UI'f>!$@^%!#SJ&!#}K'6!#}K+!sJ3!#UU,!sB$A!#Tt'!t0'!#{\$1Df9!#[z%!t?,7O2f?!ss3fDQ2jf?!#V@0!ss-Q13f:Q1Df;!sv&f<!sz/8O2f@!$#<6=!$#<$:!#g5':!$#<$=O!$#</;!s3$fG!$#9+?Q!$w%+fHQ11f<!#8x$!sO$!sL'@Q!$t=0Q1IfKQ1IfL!$#a/?!$#a,!t?%?!u:$M!s\'!sO'9!tx%3!u1&Df>!#_Y't!sZ%!#_Y&t!#_Y$9!s:,f:!u=%3f>!$$P,?!s;%!t/'<f=!sJ'!$fv1f?!$fu,<O!$$XL!s+G!$$|HS!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$!#k<A!s+$[!s+$\!$%f-1sQ1mQ1j!{#&IO2Q2jfB!z:$f5f<fBfIf4f;p,1t!#c-1CfJfafbf:fAfGfHfNfOfPfQfUf]f^f`ORpB!$G,$]!$Ft$2!$Dz$]i2^!s7&!$E?$^i2_3H!#4m%_i2`2r!#5#$`i2a2q!s2%ai2b3H!#5@%bi2c3H2!$G,$ci2d3H2!$G,$di2e3H1!$G-$ei2f3H1!$G/$fi2g2r!sY%gi2h2q!s2%hi2i3H1!$G2$ii2j3H1!#eR$ji2k3H!$Hz%ki2l3H!$I@%l!s+$!#e`wg00fU!#U9$!#U?%1IQ!$q<$!$pz$!$p`$!$pF$!$p+1!$re+Q2S!$nq,!$rf1eQ2>g00g1S4uQ1FO1O6Q2=Q4uQ1G!s3$1z!$zW&!$~$&!$|X3Q2LQ2MO4Q!$z-&fBfAO3e!$yV%!s3%i2m2F!#8K$mi2n2F!#8f$nf1f0O2n211100001012!s/$0!#9[$Qi2o2F!#9I$o!sREp2F!#:+$p!sR?212Q!$d]$!s+5i2q1k!si$qi2r1A!s1$ro").
Qed.
Lemma Q_obj : forall A k, ((6811648 <= A /\ A + k <= 2147446784) \/ 17594333495296 <= A) -> 0 <= k -> A + k <= ACL ->   (* [comment removed for export] *) (A + k <= t \/ t + 4096 <= A) -> (A + k <= SB \/ SB + 137438957568 <= A) -> disjoint_from Wp A k.
Proof. ltac2:(KReplay.run1z (kr_t_AMallocPG ()) [] "#%s;p%1p%2p%3p%4p%5p'2g0000S10Q10g003MS11g006ES1!sA$NS13g001eS14g002CS15Q!s%Cg009]S16Q!s%6!sI%6g002hS17O1O1S18O1S19O1!s$IS1:f1O2Q!th%HS1;f1f0O2Q14Q!tlF!t[16!s%L!tz&<O1S1=O1S1>!tk9?!s1,@!sH7!sC'AO2!u;$!u,L!u65!s%J!s}J!uW&BO1S1CO1S1D!ty'E!u-/FO1S1GO1!s$aS1Hf1!ux&g000jS1I!xD&Q1;f3f2O2p,3ACLO2Q11!s=&4f3O2p,1t!sO'p,1t!v_$!td$JO2S1Kf4!s~%!s['5f4O2p,2SB!s\,2SB!yEO!sJD!v-&S1L!u_5MO1!s$=S1NO2S1Of5O!uh$2PFg004DQ12Q!}9$6`S1PQ10!v'%g007:S1Qp,2rcO1O3S1R!sQ$3!sF%p,2loO2!s9'2log008cS1Sp,2spQ!vA%TO!sE&spg009@!v%'!xp&U!s6$!yX2!sB&VO1S1W!u2'XO2S1YO2S1ZO2O2S1[O2S1\!u3%!w2$J!wt'!s5%K!xB'S1]!s:$!wk%KQ1A!wc&H!sW%O!sB/4Q1LO1S1^!sJ&:!sJ'!s$%S1_!t@-H!xY+!s6%O!tA,`!s:$P!#5B$:BS1a!xx&^O2S1bQ1IO3!sp-4!ul$p,1c!vN&1c!s;$>O1S1c!tr%!sS+Ip,2mu!vw'mu!~5U!s%M<O1S1d!yk=!s$D2S1eO2S1f!v+%Q!v#$!u&&!~Y$gO2S1h!v/$!w-/i!w[+!|^/O!wU'S1jO2S1kO2S1lg00:bS1mg00<QS1ng00=1!t;$0O2S1og00=QS1p!s9%Q1T!zN$O4S1qQ1nQ1oQ!sB,!~F,!u}/6Q!#90$rO1S1s!uS'S1tO2S1u!s\/6!s_4!s8%!#9j5S1vO2S1wO4S1x!tW2g00>1S1yQ1;Q1y!t^1!sz+W!sv3zO2O4!uI5!#46S5Q!#3Q-S1{!s/'|!t>1}O2g003gS1~!zq+EO1S20!wj$21Q1;Q21Q20O2S2!tjB!si,|O1S2!x|$S24!{S&S25!ss$4Q23O2S26!ss4g00?cS27Q25O1S28!sU$7Q24O1S29!t#${O1S2:O2S2;O4g00ANS2<Q1oO1O3O3O3S2=!s/'>f8f7O3f0Q1\Q1l!}2$_Q1kQ1mQ2>f<f;!sC%!s:%2Q1iQ1j!sC&@f?!sC%iQ1jg00AnS2?!ue%g00BLS2@Q25Q!{a$2Ag00BiS2BO2S2C!sL$!#9H,DfCO2S2DQ!#6H-fD!v:%E!sQ,2DQ1!~q%Q1w!sF'F!sF1!yZ8!s5+!#9u-!sD%s!x[/!s$7S2G!#;-&Q2GQ1zO2S2H!tL'I!tL02!#<`%22!sF'J!sF15!sF&6!sF'K!sF/!#BT$3Q2;!sE%g00DVS2L!#39+O2i201zpB0120Q!w6'Q2@Q24!w1&MQ!w+%N!w+&!v_%!vE%!t}%!tc%!tI1Q2C!u\'f0Q2:O!u8&Q!tL1!tG%g00E2S2O!x0,Cf!tB$P!x01C!uZ%Q!t7-P!x0/!sF&R!sF0!w5'2H!sF'S!sF1!w&,!sF&T!sF1!w&,!sF&U!tN1;Q2A!#9DT6Q1?O1S2V!yFEWO!#E`&;!t<$MQ2WO2!vs%!ta&X!vv$S2YO2S2ZO2S2[O2S2\!xb$EMS2]!#<8,2^g00EnS2_!#9U&^Q1IO3S2`O1!s9%!sT&;Q1~Q1^Q2@!se/aO2Q1bO2O3pB1000S2bg00FGS2c!sM/dg00FnS2eQ1I!s9$Q!#<y&!sd$Q2eQ1b!s?$O2!so'fg00GJS2g!so/h!sQ$!tr$!sj$!s4&b!v3&b!s?$!sj,ig00H1S2j!sj/kQ2`!ud&2a!ud$!sU'lg00HWS2m!sU/n!sU,1b!#<:$!sW+o!sh$0!tG$0Q!vx$mu!|;&pQ!vs,g!vs&qO1S2r!vv+mu!vv'g!vv%!sc+sO2Q1h!vv/tQ!vq$!sH+uQ!vl&!s4$v!vo-h!vo&h!sB$!v',wQ!vj$!sh+x!sL$!ti$2S2y!vm'g!sh%13!sh$!vm0zQ!vh$!sh+{Q2q!vh's!vh0|Q!vc$!sP+}!sP,1h!#:0$!sR+~!sc$0!t=$0g00I=S30!#G\%!uM'!#C#j!#N,1@!}$C!s$=Q!#IP+2S3!#4[$!s8'!t~|!s%'!#31D!s$CS3!#DV$33g00JnQ1UQ1XO2S34!yn'UO!yh+X!yh&IQ1Y!x|'!x+&35!sK'UO2S36Q2Lg00KV!sw%f1O3pB0000i212HapB0121S37Q!sP$!sa'!s{/!sF$8p-0!s%%!#@v&!s%+ng00L:S39g00LfS3:g00MRS3;!yS%N;S3<!s1&dS3=Q!s%$g00OCS3>!up%?O1S3@O2S3AQ!s^$Q!sY$Q3?O2S3B!s:1=Q!s]$2S3C!s9'>O2S3D!#@w$g00ObS3EO2Q2<Q39O1!s:$PNS3F!s5$g00PnS3G!s`$G!th%QLS3HQ10f4O2S3If2Q!s5%5O2O4f1!s4&3O2S3JO4g00RHS3KQ10!su$RfS3Lg00SJS3M!s;'T5S3Ng00TTS3OQ3Og00U4S3Pg00UTS3QQ!sQ&Q3NQ!sG$Q!sB$V8S3R!sB7f7O6Q!s]=\S3S!sB:W@S3T!u^%XNS3U!w|$BO2S3Vg00YTS3WQ!s<&8O2S3X!uX$Z;S3YO7!tA:Q!t<9Q!t7$Q3XQ3Wg00[=!s4$!t&%!#[M%2S3Zg00Y1S3[!s>$JO2S3\O3S3]O4Q!tB%!ux98O6O7O7O7g00Z[S3^Q3OO1Q3L!tpTg00WkS3_!tm-7O2S3`!s4'5!t{+aO3S3bQ3WQ3V!tn+!tH%g00[`S3c!v?V!sw%!ugC9O6S3dO7O8O8g00\D!sL,PO2S3eg00\ff0f2g00]Xg00^2S3fg00^RS3gO2Q1PQ!s6$_2f0f2O2Q3gO3dg00_^!u^$If1O3O4S3hi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x!#Da$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__p!sl%:i2;4__p!sl%;i2<4__p!sl%<!#4-<2f5!#:3$f3f4!#@W&f4Q1Sf2!yt$O2f6!#FP$!#C-$f1f2O2S3i!sU%!#FU&2f3O2Q1Sf4!s\'9!#6Y0pB1125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<f0!#GC'UO2Q1ZQ1Rp,2lo!#\]'spfTfUfKfQO:i2=7__arith!w$$=i2>7__sat15!s7$>i2?!s7&6!s7$?i2@3H14!s3$@i2A2r0!s2$Ai2B2q!s2%Bi2C3H13!s3$Ci2D3H12!s3$Di2E3H11!s3$Ei2F3H1!sZ%Fi2G2H9!s2$Gi2H1r!s1$Hi2I1q!s1$Ii2J2H8!s2$Ji2K2H7!s2$Ki2L2H!tm%Li2M2H!u2%Mi2N2H!tx%NQ2OQ2RQ2\Q2^Q2bQ2dQ2fQ2hQ2iQ2kQ2lQ2nQ!#CP2pQ2tQ2uQ2wQ2xQ2zQ2{Q2|Q2}Q!#@=0Q!#@8+33Q34Q35Q37Q38!yH,!#8e%Q!#8^%!#8S$!#81%2O2f1Q3JO4Q!#8-%!#3e;!~U]Z!~U&S3j!sVB!#4O$ZQ3\O3!sa$`!sa&!#43+!tW_!t,+!#70$tO2O3!#4A'!tgI!s`%vO2!to4O8Q3eQ3!{4%!z1%!zD%!~h%!~`%6!#3&$!wc,!}E+0f1O2f!}k,!~&%f0O!#ce+3iQ1;f3Q!#cz&!#it$!t\$!#j>$!}n;f0p,1t!}2$PO!zT%=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$!{b%SQ2[!{b~!{b5!#68+!{b4!{\$1O2!{U[!#>\V!yJ%:O2S3k!yK0S3l!#;Q:3O6!zSD!s~%HO2S3m!s~2n!|?F!tG94O6!{rH!tK$2GO2!tV'z!{z[:!#;F$!#;5,!#N4':f0!{B%!s4$H!{t+f3Q!#Y<$!{]9!#:5%f0!|2&UfTO2S3o!#Yv'3oQ1AO2fUfS!{v~!{v;TQ2Z!{v~!{v;!#?36!s%%nQ39Q3:Q!#L2&`iS3p!s1%aRS3q!tT$0O2S3r!#K\,!s%5@O1S3sO1S3tO1S3uO1S3vO1S3wO1S3xO1S3yO2S3zO3S3{!#LU0uO2S3|Q3DO3S3}O3Q3EO2S3~!tl2Q!tg$Q!tW,xO2S40O3!st1tO2S41!st%42!st'43!st4!uD2yO1S44O1S45O1S46O2S47!sR'!u$2sO2S48Q3CO3S49O3!t4+:!t4<46O1S4;O2S4<!uF944O2S4=O3S4>!sH&41!t2&?!t2-@!t23!sU+3|!sU&A!sS+B!t_4{Q4?!sE+C!sE&!s/,B!u8:wO2S4D!tf-!s/%8Q3B!#QD$!sx&E!so'!w7'!v25!uw+!u^,!t#'3B!u8$O3S4F!s{+!ti3!u+>!sJH@!th3!y3,~!s/3!u=,!sJ4!t^k!t:>!vl,!sna3~!#Ux+!s$~!ww$!#EA0!s+%If2!#ER/6O2f5g00QjS4GQ10O1O4!#V|$!s\-!s@&f7!s[&7O2S4HO4f3Q!s[-!#=dC!s=8g00ccS4I!#=i[^O2S4Jg00dGS4K!s<'IO2S4L!#;J&6S4M!#<y+!s{@ZQ4K!#<M$g00dnS4N!ux$J!#TS&rO2S4OO3S4P!#Tf,VO1O2S4Q!#FI'O8Q!#V%B!#GiV!#>5$XQ3\O3S4R!#IP/!#GdPNO2S4SO3S4T!sl$X!#I[5!u/:!#B]Vm!#KK04U!sm<d!t/X4QQ4KQ!x`+!sj<!#Di\4!#Z<&4V!#Z71!sc@!sS%!si%cO2S4W!w/+S4X!#D/::O6S4!#CD$!wX{\!xe0S4Z!sm<!tq9;O6S4[!s[<!{DV!{6&!vJ%AO2S4\!w&Im!{$4!tL\4J!tAIk!tA2O7S4]!wrH!ti:!#TDA!}\&!#IL+S4^!#3hwb!uO0!wwH!tc/_Q!#dP]Q4L!sw$a!zS+`!uZ[!zT:l!utG!z5+O7Q3nO7S4a!#XGl!#7,1}O2O3Q!#9[$3V!#O8&0O2S4bO3O3S4c!#8,M4cQ4b!#Og5!s$1!#XqL!#dm$!#de&O4__x!s@%Oi2P4__x!sH%P!#PQ/!#diA!#Ui$`g00eQS4d!#sH%4e!#xg$f3!$#K'f7!#ds%!#xr%!#ZE+5!#Z5$3!#Yv-NO2S4f!$B4$!#Qp&Hf4O2S4gQ12f9!s;$!t1$7!$>68f!$'^$f5Q!$>&$S4hf:!#fB$!sy,Jf7!s3$f<!$'z+1;f7!#mi$4i!$@f,!#A]$j!#\$'4iQ!$@_+!sC%k!t,,!sp'4f5!um%!s6&6!uQ$!$Fa$S4l!u{-f6O2S4mf9!sR+9!v6%5!#]0'I!t5%n!#T|%4k!t}'f8O2Q!$KX%4jO2S4o!t$,8f9O2S4p!$,5$f:!zd$Q1~f;Q!$9I%4q!tB'Q4q!s;$f8!#U[/!s+M!#iTBO!s+$P!#i`8!$E%$!$@c%f4!$&>$4rO2Q1`f<f;p,1tp,1!$,\$fTfUfAfBfCfGfOfPfRfSO!#VS$!#Vw~!#Vw2UQ2Y!#Vw~!#Vw<!#Vz<!#V}2!#Ro&!#Vs$3O2S4sQ!#Ro$tQ!#Uo+4u!s^94sQ3zO3Q!#UK,v!sP3!#Q1+t!s/'0Q!#Tp$!s[+w!t,4!#Tr';O1S4xO2S4y!tI4!#Tr$5O2S4zO3S4!#V1'zQ!#Tm$!t/+|!td4!sR/A!sP-}!sP4!u,/!#Uk-!#Ob'!s/+!sb'!#PR+!v+'!uX5!uE+!tX0F!u+-!s|4!t?>!sJG|!tZ3!tl,u!s/4v!sJ=!t^k!t:>E!snju!#T2~!#T2H!#S>'!#Sq95!#Sq%8O2O4f3!sD'Hf6!#Sy-O!#S{YQ!#RmUQ!#RO+WO2S50!#RJ~!#RJ+!t@%<O2S51!#RU$52Q!#RUL!#G^$51!#CX,!#MbW!#Qg<4Y!#N>W50!#Qg/S53!t/<X!#R+n!#H1%!vu%VO2S54!vg'4[O!$+D;<!$/,&!#QF~!wo-!#QCQ=!$3n;!z:X!yy%!#Q5O!u0+S55!#Q8Y!tD&!#Q8N!{?-!waI!#PD~!uy-6!u`G!$#?7!u,:!#OoC!#Nbv!#NU23O2S57O3O3S58Q54!$$GO58Q57!#NZy!#NR$!#NJ$i2Q4__x!s@%Q!#NX4i2R4__p!sx%R!#DKG!#N[68O2f7!#N[66!#N[/4f!$4v$Q12Q!#NG$:!#NG+8!#NG'4h!#NM,If6O2f;O2f<!#M6&!#N?-8!#N?$>!#N?/8!#N?$59!#N?-8!#Mq,59!#N<-8!t#-!#Mk'4mf:!#Mb':!#Mb-4nQ!#M7'!#M--~f;Q!$^a%5:!t|%!#M,%5:!s?$!#M,~!#M,'Q!#M34!s+$R!#M9$4rQ1e!#M#/2mu!#M+@!#LT$!#M+~!#M+2XQ2LQ2]!$_w&Q!$R>&!s7$!$R<'!xI$a!$`D'5;!z?-2c!sc,!$R#,5;!$K=$5;!$R#/Q2g!sU,!$Ql,!sU$13!sU$!$Ql,Q2j!sU,!$Qd'A!$Qd,Q2m!sH55;Q25!sH,A!s:&10!ua$4!ua34!ua-M!ua&!$^t%5<!ua24!ua6<!ua&<!ua54!ua6<!ua&<!ua54!ua3M!ua3!sH35<Q24!sH,M!s:&10!#RJ~!#RJ?!#RM?!s%;nQ3!$$$=!s%:4xO1S5=O1S5!$P'$5?O1S5@O1S5AO1S5BO1S5CO1S5DO1S5EO1S5FO2S5G!t705CO2!s7%g00b;S5H!s1&d!s-%cE!#nB&5I!sY'BO2S5JO!$&Y05>O2S5K!#Rx24<!sN,!#U7,!yw%LQ!$'H4v!t^'!sV&5LQ41O3!s4,3DO3S5M!#Lf4EO2S5N!vn95!sC$O!s:&5J!s/'H!s+$!uP+AO2S5PO3S5Q!se1=O2S5R!uS47O3S5S!t~4D!uK,|!sC48O3S5TQ!u8<U!u83!u,6!tl'!ta+!tS,!t?43BO3S5V!t?4!t=&W!t=%g00`=S5X!v735O!uB+!vK3D!$7_$!sB%P!vN1@O2S5Y!ss4RO3!s4,4z!t]/S5Z!ui-M!s/'G!u{4!s|+!z&4!t,$!s:%!#[1+!$1<'z!v74AO3S5[Q5V!v71!v=-O2S5\!wV&!s/,!vQ&Q!wq+!z4+5XQ5ZQ!vd,O!v41?O2S5]Q5K!t/%:!t`4C!|;9^O2!{]$!st03=Q5FO1!|=24s!t,$!ut'y!v-35TQ5[!u`8O2S5^!uY4!s/+^!zU4]!tG'!z1'41!{D$!sz+S5_!svE!tB?_!sJF^!sJ~!sJ`!y&+U!snO!yi-!#[w~!#[wC!s+/HQ10f>O2f8!#\2,4!s>&:O2O4!$1X+!sX-@O2f@!sX-6!s>&<O2!$1g5!s`/?!s`2!#]0&;!#]0/!s:%9O2!$2C'=!t$%!#]9E!#U@OB!$FYC!#X%$CO2S5`Q!$#7'32O2!#[KL!#Pr9!$3l\gO2S5a!#[9/O6S5b!#_mH4O!#_m,NQ10Q5a!$3D,6Q1BO1O1!#8R$!s=%dO2S5c!#`2N!#a``51!tq3!$5J+6Q1C!tl&!#amPL!w6U4Lg00enS5dQ5!$#-'5e!t9,!#^rbDO2S5f!#UO'!zd9CO6!uW^!y,K!#VW%1!#WO&!to%9O2S5gQ!#WO&h!yQ7VO3Q5f!wQe!vwF!v?9D!}}J=O2S5iQ!x</!vw~!vw2hQ4OO3!v^7ZO3Q5i!#ix~1!$0,&!#dA,!xzISO3S5jQ3!$='f55!#iSX!tM$!#h$+!t+;3!#iPoV!tC$g!vMH5gQ3WQ!$<;,!#k&t4O!#3'AE!$[eD5c!#9%0!#kIb!$=<=!zHF!#m@+]!#luz54Q4KQ5`!vYBF!vY%!}&X!#hkCj!#hkR!$:SC!#i5~!#i54!$8k&2WO2S5k!$j=P!s+%VQ5kO3!sn':!$aL7!s$?!#i=d!#i5$i2S4__x!s@%Si2T5__x10!s5$Ti2U!s5$!$w0$Ui2V!s5$!$w1$Vi2W!s5$!$w2$Wi2X!s5$!tQ%Xi2Y!s5$!tZ%Yi2Z!s5$!tc%Z!s+$!$:-0B012Ri2[4__p!s[%[!#\[c2f@Q13f7!#Es$2Q2qQ!$:o'5l!#jC%<!#aK'fAO2f=!#a>,!#k^'9!#k^+A!#jY$!#_p+!#aW+!sB$E!#`v'!t0'Q1;f;Q1~f>!#iB%!t?,8O2fB!ss3fHQ2efB!#FR%m!sv7Q1;f=Q1~f@!sy&fA!s}/9!%>f%!#mR3<!#k;$=!#kL'=!$:\$!#jx%!#lF&>O2S5n!s6';f>!sL+!#mr+@!$=;9!#m4$fAQ!%T?4fBO2fKO!sh'CQ!%R+0!#n@+>!s3,!tK$JO2S5o!u,%!#n-'!$hl$Q5nO!s9/!#nA+!u;$p!t'0!tE$>fAO3fNO!#oC,;f<!va'!s6$A!uf%;O!$>8/<f=!sL3J!vZ,!uW$>!sV&2Q5p!u5'f?O!$=a'!t{-1;f?f@O2!sp%!%Cy1fB!%Cx,?O!#oIX!#os~S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$!#pK5!s+$[f0Q1[Q1e!v_&IO2Q5mQ31f5f<fBfIf4!#p]'f;!%<j+p,2SB!#p{$3ACLfCfJfbfcf3f:fAfGfHfNfOfPfQfUfYf]f^f`faOTpB!%%{$\!%%j$2!%#o$\i2]!s7&!%$4$]i2^3H2!$o[$^i2_2r!#6d$_i2`2q!s2%`i2a3H!#6w%ai2b3H!#72%bi2c3H2!%%{$ci2d3H2!%%{$di2e3H1!%%|$ei2f2r!sL%fi2g2q!s2%gi2h3H1!%&#$hi2i3H1!%&$$ii2j3H!%'p%ji2k3H!%+6%k!s+$!#sEwg00fU!#Vh$!#Vn%12Q!%NQ$!%N7$!%Mu$!%M[$!%MA1!%Oz+Q2N!%L-,!%O{1eQ29g00g1S5qQ24O1O6Q28Q5qQ25!s3$1mQ!%Wl%!%\y'!%[Q2Q2GQ2HO4Q!%WC&fCfBO3e!%Vk%!s3%i2l2F!#:@$li2m2F!#:[$m!%nn$n211100001012!s/$0!#;P$Ni2n2F!#;>$n!sREo2F!#;y$o!sR?212N!%Al$!s+;i2p1k!so$pi2q1A!s1$qo").
Qed.
(* [comment removed for export] *)
Lemma Q_shad_hi : forall a, ACL <= a < 2^47 -> disjoint_from Wp (shad a) 1.
Proof. ltac2:(KReplay.run1z (kr_t_AMallocPG ()) [] "#%z]p%1p%2p%3p%4p%5p'2g0000S10g006ES11g000NS12p,3ACLf0O2g00FnS13f0g009@g001eS14g002CS15g002hS16O1O1S17Q!s@$9]S18Q!s%,5Q!sG'9O1S1:!s2%;O1S1<O2S1=O2O2p,2PFg004DQ11Q!tY$6`S1>Q10!t\%g007:S1?p,2rcO1O3!sN$!ty&p,2loO2!s9'2log008cS1@p,2spQ14!tU$!s%D!tv&AO1S1BO1!s$%S1C!s/'D!s,%EO1S1FO2S1GO2!t@%spQ1=O2S1HO2O2S1IO2S1J!uB%Q12Q1Fp,1tO2S1K!s8%g001HS1Lp,1tQ!ss%M!uC%O2S1N!uy%3MS1O!se$M!u:L!w>/8!s%L!up&PO1S1QO1S1R!uu'!s$/S1S!s1,T!sH7!sC'U!v7$!u'L!u45!s%J5Q!wT%V!t[=!s$IS1W!wh%O2Q!w:9!t1&S1XO1S1Y!uWQ!u3;!sA%!wD&ZO1S1[O1!s$I!t}'S1\O2!s/%]!z/-Wp,2SB!{{'Q1L!s6$!u#O!sA;X!tN%S1^!t[,S1_O!tz>S1`O2S1a!{H,b!tf$>Q10g00:BS1c!tn&YO2S1dg000jS1e!~F&1!w2'6!un$cO2S1f!}0$1c!s>$RO1S1gO2S1hO2S1i!s\-ep,2mu!}_'mu!zSU!s%M!|N$j!v$?!s$B2S1kO2S1l!v:%Q!v5$!u&&BO1S1mO2S1nQ1eO3!xd%!xh%o!zs+!xe+2Q1a!y:,pO2S1qO2S1rg00:bS1sg00<QS1tg00=1!t;$0O2S1ug00=QS1v!s9%Q1Gp,2spO4S1wQ1tQ1uQ!sB,!#4n%!vp28Q!{2%xO1S1y!uS'S1zO2S1{!s\/8!s_4!s8%!{l6S1|O2S1}O4S1~!tW2g00>1S20Q1LQ20!t^1!sz+:!sv221O2O4!uI5!|:T5Q!{d/S22!s/'3!s/'4!s/'5O2g003gS26!zz+CO1S27!wm$28!u8$8Q27O2S29!tm@!si,23O1S2:!si%;!{V&S2<!ss$;Q2:O2S2=!ss4g00?cS2>Q2<O1S2?!sU$>Q2;O1S2@!t#$2O1S2AO2S2BO4g00ANS2CQ1uO1O3O3O3S2D!s/'EQ2>f3O1!}^'O3f0Q1JQ1r!}@$]Q1qQ1sQ!sN%7!sN3!sE%1Q1oQ1p!sN,;!sN3oQ1pg00AnS2F!v-%g00BLS2Gf>Q!|+$2Hg00BiS2IO2S2J!sK$1!|,'Lf0!sv+2S2KQ!#=Y-f0!#8M$!sT'2KQ1{!|Y&}!sC7!y}8!s5+5!#8308Q!{q,!s$;S2L!t>&LQ2LQ2!ts$M!tI628!sN%29!sC7<!sC&=!sC7?!sC&B!sC%g00DVS2N!#3T+O2i201zpB0120Q!w,'Q2GQ2<!w%&OQ!v|%P!v|2!sN%f?!sM&Q!sM&R!w:/S!w:0Q2R!zu%T!tt-S!w>-!sG+U!sG0!vG'2M!sG+V!sG1!v@+!sG+W!sG1!vD+!sG+X!sG/f0!vG'!sF&Q!vC1!v>7;!uo&Y!uo&Z!v>&!uT%!u9%!tv%!t[%!t@1Q2P!xl'f0Q2AO2!tH?g00E2S2[!wC1H!#:}T8Q1SO1S2\!z\E]O2S2^!x</_!x<2^O!z/1_!x90!sD$S2`!sG0!x9/!sG&a!sG1!x9-!sG&b!sG1!x9-!sG&c!tR1LQ2OQ2]!tk%!vK+Y!s9$!w0&!s_&d!w3$S2eO2S2fO2S2gO2S2h!|8$EMS2i!#3o'jg00EnS2k!#=C&mQ1eO3S2lO1S2m!s<%f!#6U$6Q1mQ2QO2Q1c!|-&O2O3pB1000S2ng00FGS2o!|J+pQ13Q1e!s4&!#5r$2!s7$cf@!s<&rO2Q13Q2r!sv&!st'sg00GJS2t!sP+u!st$!tn$2S2v!st$!s7%cfA!sJ&w!vc&w!sL$!st,xg00H1S2y!sP+zQ2!#@/&2GfB!s<$!uq$!sY'{g00HWS2|!sC&S2}!sY,1cfC!s<$fC!sX,~Q2G!s=&S3!#;0$cfD!s6&1!t8$i!#DP,32Q!w=,Y!w=%33O!#E%%!sO&!w=%YQ2G!s`/4O2Q1d!wC-35Q2o!sH/6!wA'YO2!w>-d!w4%1d!s?$!v>+37Q2t!se/8!sL$!tc$2!w/'Y!se&2!se$!v}/39Q2y!se/:Q33!uP&34!vt/3;Q2|!sP/<!sP,1d!#C~$!sR+=!sc$0!t=$!vZ&mu!vm&>Q!z['!s<&!z^+G!sM/?O2Q1n!vG/@!vG%!sH+AQ!zW0n!v?&n!zM13B!v?%!s]+CQ!z@0n!v7&n!v72D!v7%!s]+E!yY,3?!v70F!v7%!sP+G!z'-n!#AE$!sR+H!sc$0!t=$0g00I=S3I!#VT%!uB'!#J?j!#OV1T!#6_B!s$=S3JQ!#XK+!vN%!s5'!t~|!s%'!#8hD!s$D2S3KO2S3Lg00JnQ17Q1<O2S3M!|y'7!uK&e!s?$!s<'=!x|'!x+'N!sK'7O2S3OQ2Ng00KV!sw%f1O3pB0000i212HapB0121S3PQ!sP$!sa'!s{/!sF$Qp-0!s%/!y5$!s%5tg00L:S3Rg00LfS3Sg00MRS3T!y_%`iS3U!s1%aRS3V!sZ$!zM$Wg00N;S3X!sD%NdS3YQ!s%4g00OCS3ZO!x]$[O1S3\O1S3]O1S3^O1S3_O1S3`O2S3aO3S3bQ!tI$Q!s~$Q3_O2S3cQ!t]'b;S3d!s1&dS3e!s1%cES3f!#=S&3g!sb'^O2S3hO3!sx'd!s+$e!s+$fQ1B!sU%i!sU']O2S3j!sU,U!s+$W!sE'\O2S3k!sE<[O2S3lO3S3m!u81YQ!ut$2S3n!s[4ZO2S3oO3S3pO3S3qO3O3S3r!#KC$O3g00ObS3sO2Q2CQ3RO1!s:$PNS3t!s5$g00PnS3u!ss$u!v'%QLS3vQ10f4O2S3wf2Q!s5%6O2S3xO4f1Q!sW2jS3yQ10O1f5!sR&!zF$zO4f3Q!sA&O4O4g00RHS3{!s7$g00RfS3|g00SJS3}!s;'T5S3~g00TTS40Q40g00U4S41g00UTS42Q!sQ&Q3~Q!sG$Q!sB$V\S43!sB:W@S44!tz%Y1S45!u3$JO2S46g00YTS47g00XNS48Q10Q19O2S49!t~$Z;S4:O7S4;g00V8S4<!t27f9O6S4=O7g00Z[S4>Q4!sH$|!sS7!s=;!u59Q!u0$Q!u'%1eO2S4?g00enS4@!s<'mO2S4AO4Q!ty%BQ!tO'!vL9!t8B?Q47Q!v$&xO2S4C!t$+DQ!uv::O6S4EO7O8Q!usXg00ccS4F!t}VAg00dGS4GQ4?!tw&O6S4H!u{,!se@!u^%AO2S4IQ4Gg00WkS4J!yD%dnS4K!t4%!sP'6O2S4LO3S4MQ4CO3S4N!tD'8S4O!uuC!wXX!tH%!#d@%2S4PQ4GQ49!w]+Q!s}YP!xW-ZO2S4R!sx&!suYRQ!|U$[=!u&-5!u&+S!zk'FO2S4TO3S4U!t=+!yk9;O6S4VO7O7O7!vv[!t$9<O6S4W!uFBIQ4@g00hfQ!}6,7O2g00iIQ1;O1O3S4X!wK+Y!ts,g00[`S4Z!vcVJ!s+-L!tD&2]O2S4[O3S4\!tW'!#Py'4]O3S4^!x9$!voC=O6S4_O7O8!s$'g00\D!sR+4!sw$`g00\ff0f2g00]Xg00^2S4ag00^RS4bO2Q1>Q!s6$_2f0f2O2Q4bO3dg00_^!tk$ef1O3O4S4ci224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x!#U/$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__p!t0%<i2=4__p!t0%=i2>4__p!t0%>i2?4__p!t0%?i2@4__p!t0%@!#APH1Q12Q3Jf4O2S4df7O2!#J7-f8O2f:!#BS&Q2lg00eQS4e!#C[%4f!#S0%6!#KP'f3O2S4gf9!#KD+!su$!sM$5f7!#xM&f5f8!#Nb&f8Q1@f4!}-$O2f<O2!#W1%f>Q13f7Q!#y`$!#X}-f5!z1&h!y~,Q1@f6!sk'@!#EV0!s+8125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@f0!#y>+LfC!te&iO2!#{&'fWO2S4jQ1HQ13!#S]&4kQ3KfBp,2lo!#J/+fW!#{]'spfCf3fGfHfRfVOAi2A7__arith!zG$Ai2B7__sat16!s7$Bi2C!s7&7!s7$Ci2D3H15!s3$Di2E2r1!s2$Ei2F2q!s2%Fi2G3H14!s3$Gi2H3H13!s3$Hi2I3H12!s3$Ii2J3H1!sZ%Ji2K3H10!s3$Ki2L2r!s2%Li2M2q!s2%Mi2N2H9!s2$Ni2O2H8!s2$Oi2P2H!tp%Pi2Q2H!u5%Qi2R2H!t{%Ri2S1r!s1$Si2T1q!s1$Ti2U2H!tx%Ui2V2H!tw%Vi2W2H!tv%Wi2X2H!tu%Xi2Y2H!t\%YQ2[Q2`Q2hQ2jQ2nQ2pQ2sQ2uQ2xQ2zQ2{Q2}Q2~Q!#Wh$!#W^$32Q35Q36Q37Q38Q39Q3:Q3;Q3<Q!#TT13>Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3GQ!#Qm0Q!#Qh+3LQ3MQ3NQ3PQ!#L73!}k@!s%%tQ3RQ3S!#HW3!s%/`O1S4lO1S4mO1S4nO1S4oO1S4pO2S4q!sb04!zU$r!s:1lO2S4s!#J,3hO3S4t!#K:0gQ!#Jw-kQ3p!#IY&O3O3Q3sO2!u'94nO2S4u!st34sO3S4v!s=&!t<,l!tV-nO3O3S4wO3S4x!t5,!#Jg'O3Q!#Jd%!#J--!s+'xf4!#Iq+f2!s='!#JF%9!#JF%9O2S4yO4!#Jt2Q3z!#Jj'8O2S4!#Jj3Q!#Je%!#>OR;Q4V!#?5D!s{;!#EwV!#=G$YO2S4{Q!#E}2|!#E}OBO2S4}!sk$!#>a$!#Es${!sF'jO2O3S4~!#Da,AO1S50O2S51O3!#F$'!uv[!#JyDD!u?BCQ4@Q!#Ks+52O7O8S53!#CgC!#H%x!wc%WO2S54Q47Q4}!#G&BW!t7X51!xi0Q4_!#FVv>O6S55!s[R?O6S56!s[<!#FD\SQ4TO3!vt$!w,%UO2S57!uy+!vN@!wT%S!y>+8!#FU<@O6S59!vnaQ!t';AO6S5:!t#]!#N@EI!v0+!#Jb,!w?Y!#I~$!wE+!w=%zO2!~Y+!x#K!s`%|O2!x/&\!#3A&!#J[,!s$%Q4`Q4cpB212!#>e$!#>w$!#G^$!#GV$!#HX$!#HP$8!#Hr$!#Hj$!#Hb&Z4__x!s@%Zi2[4__x!sH%[!#Hv$!#Hn$!#Hf$!#H^$!#HV$i2\4__p!t-%\i2]4__p!t6%]!#>3T1Q4df9O2Q33Q!#HU'5;!#H-%7!#pH'f:O2f8!#HR,!#IL-:O2Q13f:!#l[/Q!#IC'!sl+mf4O2S5<f;!#IC12Q1W!tT$!#Hq$!#IU&:!#r+$5=f?!#I9+AQ11fBQ!#wz'1L!#Hs%Q!$>i'Wf6O2S5>O2fC!s_+!sz&8f:O3fE!#JI'9f:O2S5?!u7&=O2S5@!#J:18!#HS$5A!#J:-Lf9!y}%!#}>&9!yR$Q5A!uz,!s+P!#J\NZ!s+$[!#Jh@!s+$\!s+$]f0Q1IQ1\Q1NQ!$Dg%!$:x$!#p+%f!#sf$S5BO2S5CO2Q1bQ3Kf<fBf;!#sp%!#Js41tfCf3fAfGfHfJfNfRfVOH!{r$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!sV%I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$!#I#$aQ2g!#I#~!#I#l!}`4!#Fh1h!s/'j!#GH,!#Ge1lO3Q!#j>$!#FI5!#FG8wf2!#FA,!sC2!#ig15O2!#Exj!#7G?6!#9$1!#:S87O6!#Fb\!#CjD!tC98O6Q!#CU$!tH[!#f2J!#d-$N!#FLK!w0XS!t3$!w0,=!#>ByS!x@$P!t6+E!#>BEV!#=]G!#as$LO2!s1'1!#=e?!#=_]!#=7;!~#C!#^a&3O2f5!#^^&f8Q13f6!#<095Q1LQ4gf7!#^C64f6O3!#<r$!#^G%6!#^3$Q1Of>Q!$5e$4h!#:4G!#9zB!#]L@!tt$i!#;k,!$76$3fWQ1=O2Q1I!#>o%BO2Q3Kf!#9J5!#]:/?!wS$!#9@~!#9@\bQ2f!#[A~!#[A~!#[A3!#9U%g00`=S5D!#[I54pO1S5EO1S5FO2S5G!#Y=&rQ4s!#9T$S!#Zt0!$%+$4Q1^!xy$3oO3S5H!#:B0!$#,'YQ5FO!}a%!sG%!t/+!#Z]+q!$#{2iQ4r!$#A2!tD+DO1O2S5I!tm$!#;i,m!#\3-!#;[%O2S5J!#<P%!s/+!#\C15EO2!#<O3!#\]$oO2S5K!$$s44u!s:25IQ3aO3Q!#\I$!#]\25J!#\V-!#\Z<w!#\H'4zf6!#<z%:O2S5L!#\C:4y!#=?~!#=?1!#vP+W!#=#\!#[jJS!#[_,~!#w$,9!xm%M!#[FM!#Z-D!#=Zb9!#=ZR!#W-[51Q4TO3S5N!#VQ/!#RhP`O2S5OO3S5PQ47Q51!#</'!#>SY58!yn<_!#\PXM!#\P12!t]O!v'A]!#@2/S5Q!#W~G!vX%gO2S5R!vM,55!#ZH$!vX]!#]B;59!#]\n!yF%!#]FO!y,-S5SQ5:!#]'`!w&@I!x]$R!#J$ABO6S5T!tQ}7!$,^,5U!~RE@Q!$%i'O!#^&m!}d125!#Fg$K!zK'!s<%7O2S5VO3O3S5W!~dN5WQ5V!#^FC!#^Hf!s+$Z!s+$[i2^5__x10!s5$^!#H6AB012\!s+$]!#A%W!#HW&5!$#{$Q!#^5'3!#^5+;O2S5X!$#d/!#^8-!sE$YQ13f;!#I198Q1LQ5<f<O2S5Z!#I4+!#]R&:!$2<$5[f5!#\8'5Q1`!tb%!#IK$5>Q11f@!#Ii+<Q!$o67f!$Fy$f7Q1gO2O2fA!#^<$!sl$fCQ11fD!#^w/<!#^w3<!s^$E!#^t2:f<O3fG!#K&';!#J~$3f<!$&&69!#^n%\!#^n/!ud%25O2Q26f;Q!$hw%5]!un'Q5]!s;$Q5\!#_%Y!#_/`^!#LQ@!s+$!#_585C!#^m01t!#^l7!$tG$!#^q,I!#^s'!#Ku$!#LY~!#LY\cQ2e!#LY~!#LYr!~_I!#HB$!#LZ&!#~m+cQ3h!#L?0!#K|4!#Id,!$#N5r!#Ko43c!#Ko:24!#F$$^Q!$ML-!$#w'jO3Q4w!#Kz9_!#Kq2!$&L'!$$u'!$OA+!#KH$^!$&3%r!#KH7_!s/,!#KQQ3x!#K,%!#al;9Q!$$_&!#K^&9!#KW-!#KYD!#JIw:O2S5`!#~d~!#~d-V!#a`~!#a`&R!#K+~!#K+0M!#K+%a!#K+M!#Jk%M!#Jk}!$$=Y`!#Jk/S5b!#JnQ5QQ4_!#KLq?!#ir055O7Q56!#Jl&!v[]!#JT;5:!#Jnoa!#JnT!y0'S5cO7Q5TO!$+cuCO6S5d!|WE!#I1~4S!#H|3:O2S5eO3O3Q4I!$$N,!u;9DO6S5f!#Hd2!#H`p!#HQLi2_4__p!sv%_i2`4__p!s~%`i2a5__p!#IN%a!#=L\!#Hq'2!#Hq+9O2!#j7/!#Hn-9O2f;!$#x94gf:!#jn-!#G;&8Q1FO2f4!#H]'4!#H]$8!#G9'2Q1W!#H}$!$$=%5=!#HZ46O2f?!sW&!t]'7!$J#$!#Hf+!#Hh85[!#Ha-!y'$gO2S5h!#Hg,fGQ!$$637!$y{$!#HC28Q26f9!yt$!#Jt&fI!#H-Q!$$'~]!s+$_!s+$`!s+$a!#me$2=Q4iO2Q4j!#H9,BQ1kQ1hQ1bQ4k!#H?+fWp,2mu!#H4-!#H2-!#H0~!#H0ddQ2N!#H0M2i!%/f&!$v}'Q!%6a%!$v{$OO2Q1c!%03'5i!|,/o!sc,!$vq,5iO2Q13Q5i!#R#02t!sU,!$vi,!sU%2!sU$!$vi,Q2y!sU,!$}o'O!$va,Q2|!sH55iQ2<!sH,O!s:&!ua&;!ua3;!ua-Y!ua&!%/V%5j!ua2;!ua6j!ua&j!ua5;!ua6j!ua&j!ua5;!ua3Y!ua3!sH35jQ2;!sH,Y!s:&1!#MN~!#MNLQ1!s%D!#K805K!#Lm3!#o\+!#KU+s!#Mt,!#Lt32:O2!#K]%q!#LV3S5k!#K[&k!$M^J!#K8%3!#K8$;!sC1vQ10f;O2f6!$-g,;!#KQ-f!s{75Lf5!sW-!$Ng7zf;!#Lr%!#L<~!#Ab$M!$L@<5Q50!#vK%!#LI~!#LI,!#FAE!$Ms'!$xP$5l!#@k'_!#M'~!#M'&!#Kv'!vJ%!t\%[O2S5mQ!#BP&!vn2AQ4PO3Q5l!va~!va+55!u7B!u$%QO2S5n!$Ou/!v\~!v\+9!v;-MQ5n!v0N!uf;c!ycY!x6'5O!#hk%!$3s+!t7:!#O+S6!}0BmQ47Q!#r</9!#NLb:!v'X!#x'%!uxDS!#M[b5UQ5d!#LnD5f!x'G!s+&PQ4[O3!#Lg&A!$MK~!$MK'!s+$!#LG-^i2b5__x1!$oB$b!s+$!#n/HB012_!#<5\!#L7'6Q1LQ5X!#L055Yf=!#L%3!#IF':!#IF%Q!#mk,!$8X$@!#k^%!#nM<!$Mb$5O2f=!$8_05g!#A\&Lf:!#Ld$7O!#lu,;!#n6,fBQ12f<!#n%&C!#L?-E!sm&5[!$pc&5hfF!sF+Q5?fHO2Q1OfJ!#L+%5\!%Fz$!$Ll~!$Ll7!#lc$b!s+$!#KsM!$:N'1LfQ!#N54fJ!%IY'3f!%87$Q1\!#mA&f!#Ou%PO2!#L2&Pp,1c!$M@%p,1tfe!$:n'Q!#L7%UfVfXf\fdO!#KO$Ai2c!$pn$2!$np$ci2d!s7&!$o5$di2e3H2!$o&$ei2f2r!|B%fi2g2q!s2%gi2h3H2!$o,$hi2i3H!|h&ii2j3H!|{&ji2k3H2!$o0$ki2l3H2!$o1$li2m2r!sL%mi2n2q!s2%ni2o3H1!$q$$oi2p3H1!$q%$pi2q3H!$rt%qi2r3H!$s:%!$pr$!#NQ~!#NQEg00fU!#CL$!#CR%1!%VV,2J!%#0,5o!%Q'1J!{I'!#Tx%o!%Q'/!sD5!%Q$-!sD6!%P},!sD6!%Pz,!sD6!%Tp'Q2Z!%Pg%!sL%!%Tq0eQ2@g00g1S5pQ2;O1O6Q2?Q5pQ2<!s3%>f>O1Q5pf>!s6$1s!%`K&!%e['!%d32Q2LQ2MO4Q!%_z&!sk'!vX'3e!%_?+!s>1i2s2F!#7z$si2t2F!%#A$tf1f0O2n211100001012!s/$0!#\B$Yi2u2F!%#{$u!sREv2F!#8A$v!sR?212Y!%CL&w1!%CK$wo").
Qed.
Lemma Q_shad_img : forall a, 0x10000 <= a < 6811648 -> disjoint_from Wp (shad a) 1.   (* [comment removed for export] *)
Proof. intros. pose proof PF as (F1 & F2 & F3 & F4). unfold AINSTANCE in *. cbn [disjoint_from]. rewrite !shad_div. unfold ASHOFF. repeat split; try exact I; Z.div_mod_to_equations; lia. Qed.
Lemma Q_shad_obj : forall a, ((6811648 <= a /\ a + 1 <= 2147446784) \/ 17594333495296 <= a) -> a < ACL -> (a + 1 <= SB \/ SB + 137438957568 <= a) -> disjoint_from Wp (shad a) 1.   (* [comment removed for export] *)
Proof. ltac2:(KReplay.run1z (kr_t_AMallocPG ()) [] "#&{|p%1p%2p%3p%4p%5p%6p%7p'2g0000S10g003MS11g006ES1!s>$NS13g001eS14g002CS15Q!s%Cg009]S16Q!s%6!sI%6g002hS17O1O1S18O1S19O1!s$IS1:f0O2Q!th%HS1;f0Q14Q!st$2S1<!s3$!tuE!td16!s%L!u'&=O1S1>O1S1?!tt9@!s1,A!sH7!sC'BO2!uD$!u,L!u65!s%J!s}J!uW&CO1S1DO1S1E!ty'F!s/'G!s,%HO1S1IO1!s$aS1Jf0O2O2g00FnS1Kf1p,3ACLO2Q11!v8$;f2!xQ,p,2SB!vQ&;!s3$!x`O!sJD!uF&S1L!s/'M!tz/NO!u?<O1S1OO2S1Pf2O2!tw$PFg004DQ12Q!|`$6`S1QQ10!uW%g007:S1Rp,2rcO1O3!sN$3!sC%p,2loO2!s9'2log008cS1Sp,2sp!uj$!wG$TO2S1UO!sM&spg009@!v1'!x;&V!s6$!x{2!sB&WO1S1X!u7'YO2S1ZO2S1[O2O2S1\O2S1]!u8%!w:$Tp,1tO2S1^!s8';p,1tQ!tW%_!x&'S1`!sF$!x0%_Q1!wz'J!sf%O!sB/4Q1LO1S1a!sJ&:!sJ'S1bO!vk$S1c!tR-J!xs&S1d!s9'P!tG,e!s:$QQ10g00:BS1f!y=&aO2S1gg000jS1h!w6&!}3+7O1p,1c!vh&1c!s;$?O1S1iO2S1jO2S1k!sY-hp,2mu!w?'mu!}xU!s%M=O1S1l!z8=!s$D2S1mO2S1n!v7%Q!v2$!u&&!~D$oO2S1pQ1hO3!w8%!w<%q!wl+!}-/P!wf,rO2S1sO2S1tg00:bS1ug00<QS1vg00=1!t;$0O2S1wg00=QS1x!s9%Q1U!zn$O4S1yQ1vQ1wQ!sB,!yj&!vp26Q!#8|$zO1S1{!uS'S1|O2S1}!s\/6!s_4!s8%!#9^5S1~O2S20O4S21!tW2g00>1S22Q1;Q22!t^1!sz+X!sv223O2O4!uI5!#4^S5Q!#3v-S24!s/'5!s/'6!s/'7O2g003gS28!zz+FO1S29!wm$2:!u8$:Q29O2S2;!tm@!si,25O1S2<!si%=!{V&S2>!ss$=Q2<O2S2?!ss4g00?cS2@Q2>O1S2A!sU$@Q2=O1S2!uu$24O1S2CO2S2DO4g00ANS2EQ1wO1O3O3O3S2F!s/'GQ2@f5O1!}['O3f0Q1]Q1t!}@$cQ1sQ1uQ!sN%9!sN3!sE%2Q1qQ1r!sN,=!sN3qQ1rg00AnS2H!v-%g00BLS2If@Q!|+$2Jg00BiS2KO2S2L!sK$!#4s'<Q!#7&-!#:o$!sE1}!|J%20!sC7!yn8!s5+!#:Y-!sD%{!z11!s$5S2M!#;j&Q2MQ23O2S2N!tI62:!tf&;!sC7>!sC&?!sC7A!sC&D!#=V'DVS2O!#3E+O2i201zpB0120Q!vv'Q2IQ2>!vr&PQ!vm%Q!vm1;!sN%fA!sM&R!sM&S!w{+2S2T!w:0Q2S!zf%U!sn,2T!w>-!sG+V!sG0!vG'2N!sG+W!sG1!v@+!sG+X!sG1!vD+!sG+Y!sG/!#F-%Q2D!sF&Q!vC1!v>7=!uo&Z!uo&[!v>&!uT%!u9%!tv%!t[%!t@1Q2Q!xl'f0Q2CO2!tH?g00E2S2\!wC1J!#:nT6Q1@O1S2]!z\E^O2S2_!x</`!x<2_O!z/02`!x90!sD$S2a!sG0!x9/!sG&b!sG1!x9-!sG&c!sG1!x9-!sG&d!tR1;Q2PQ2^O!#I+&!vK%Z!s9$!w0&!s_&e!w3$S2fO2S2gO2S2hO2S2i!|8$EMS2j!#3`'kg00EnS2l!#=4&oQ1hO3S2mO1S2!#=J%f!#6F$8Q1oQ2RO2Q1f!|-&O2O3pB1000S2og00FGS2p!|J+qQ1KQ1h!s4&r!uE$3!s7$ffB!s<&sO2Q1KQ2s!sv&!st'tg00GJS2u!sP+v!st$!tn$2S2w!st$!s7%ffC!sJ&x!vc&x!sL$!st,yg00H1S2z!sP+{Q2m!uj&2IfD!s<$!uq$!sY'|g00HWS2}!sC&S2~!sY,1ffE!s<$fE!sX+3!sp$!s=%S3!#?e$ffF!s6&2!t8$j!#D>,33Q!w=,a!w=%34O1!s9%!sO&!w=%aQ2I!s`/5O2Q1g!wC-36Q2p!sH/7!wA'aO!#De+!sZ$!s?$g!s?$!v>+38Q2u!se/9!sL$!tc$2!w/'a!se&3!se$!v}/3:Q2z!se/;Q34!uP&35!vt/3<Q2}!sP/=!sP,1g!#Co$!sR+>!sc$0!t=$!vZ&mu!vm&?Q!z['!s<&!z^+I!sM/@O2Q1p!vG/A!vG%!sH+BQ!zW0p!v?&p!zM13C!v?%!s]+DQ!z@0p!v7&p!v72E!v7%!s]+F!yY,3@!v70G!v7%!sP+H!z'-!u#%!sR,I!sc$0!t=$0g00I=S3J!#O2%!uB'!#J0j!#Ty1A!#6_B!s$=S3KQ!#Q%+2S3L!tw$!s8'!u%|!s%'!#8kD!s$CS3MO2S3NO2S3Og00JnQ1VQ1YO2S3P!}#'VO!yc+Y!yc&hQ1Z!y&'!x2'Q!sK'VO2S3RQ2Og00KV!sw%f1O3pB0000i212HapB0121S3SQ!sP$!sa'!s{/!sF$Tp-0!s%8!yD$!s%;vg00L:S3Ug00LfS3Vg00MRS3W!yt%`iS3X!s1%aRS3Y!sZ$4Q1=!x4%Zg00N;S3[!sI%NdS3\Q!s%=g00OCS3!wR$S3^O1S3_O1S3`O1S3aO1S3bO1S3cO1S3dO1S3eO1S3fO2S3gO3Q!tc$Q!t;$Q3eO2S3hQ!tw'b;S3i!s1&dS3j!s1%cES3k!#>&&3l!sb'dO2S3mO3S3n!s{'i!s+$j!s+$k!uV&!sU'`O2S3o!tO,X!s+$!v&%!}f$p!sP'_O2S3qO3S3r!sS1!sH+^O2S3sO3S3t!uF1\Q!v6$2S3u!s[4]O2S3vO3S3wO3S3x!#Kj$!s$%g00ObS3yO2S3zQ1vQ3UQ3zQ2EQ3U!#LE$g00PNS3{!s7$g00PnS3|!s~$!s+,g00QLS3}Q10f8O2S3~f4g00QjS40Q10O1O4f2Q!sF%6O2O4f1!se/Q!sL&f5!sJ&9O2S41O4f3!s7&7O2S42O4O4g00RHS43!sW$g00RfS44g00SJS45!s;'T5S46g00TTS47Q47g00U4S48g00UTS49Q!sQ&Q46Q!sG$Q!sB$V\S4:!sB:W@S4;!ua%Y1S4<!u3$KO2g00YTS4=g00XNS4>!xE$8O2S4?!t{$Z;S4@O7g00V8S4A!t+7f;O6S4B!sK$Z[S4CQ47O1Q44!sS7!s=<!u/8Q!u&$Q!t}%1hO2S4Dg00enS4E!s<'oO2S4FO4Q4@O7S4GQ!tO+9!t8VDQ4=Q!u}&zO2S4H!t$+IQ!uv:<O6S4JO7O8Q!usXg00ccS4K!t}VFg00dGS4LQ4D!tw&O6S4M!tW,!se@!u^%!#k$%2S4NQ4Lg00WkS4O!yC%dnS4P!t9%!sU'!{3$QO3S4RQ4HO3S4S!tI'8S4T!uzD!w]:!vz9=O6S4U!x:YO!uZ-WO2S4V!yJ'OO2S4WO3S4X!x^-CO2S4Y!x^+Z!tb;>O6S4[O7O7!ubq?O6S4\!ubeDO2S4]!ub'TO2S4^O3S4_!ub$!uW,`Q!#3Q;[`S4a!tUV!t1%!tG%BO2S4b!t<&!~?HJO2S4c!si$]!yi'7S4d!vO;@O6S4eO7!wQ_!te@YQ4LQ4?!vP+f!sm\!y{+=O2S4g!v4+!suWgQ4=g00[=!xb-5!}z+hQ!x\%i!t2+!v[9AO6S4j!v[J!t^@NQ4E!yn/k!su,!yZWO!s+-Q!y1&2^O2S4lO3S4m!yD'!#Wm'4nO3S4o!w'$!ulCBO6S4pO7O8!s$/g00\D!sV,8O2S4qg00\ff0f2g00]Xg00^2S4rg00^RS4sO2Q1QQ!s6$_2f0f2O2Q4sO3dg00_^!to$hf1O3O4S4ti224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x!#\#$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__x8!s4$<i2=4__x9!s4$=i2>4__p!tL%>i2?4__p!tL%?i2@4__p!tL%@i2A4__p!tL%Ai2B4__p!tL%Bi2C4__p!tL%Ci2D4__p!tL%Di2E4__p!tL%E!#I0W2Q13Q3Kf5O2f9O2!#R%-f:O2S4uf<!#JB&Q2mg00eQS4v!#KJ%4w!#Z}%5!#SE'f3O2f;!#S6+Q12f>!sz';f7Q1OO2f6O2f?!#^c%fA!sE,;!#6f%xf7O!#_#,4x!#w&,!t+$2fBO2!sg&!tR&8f:!#y}&f8f;!#W\&f;Q1Sf6!t#$O2fD!s]'Kf8!uh$!#ao,f7!#^I$!{y+Q1Sf8!s`'G!#N?0!s+D125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$Ef0!#bR'1;fC!~=&yO2Q1[Q1bQ!#{-%!v=$;!#[f$4z!s9$!#x[$!#`+&4!sB&{O2S4|O2S4}O2Q1dQ1K!#^{&4~Q3NfBp,1tp,2lo!#S}+p,2SB!#z`$fY!#mY$Cf3fGfHfJfNfRfWOHi2F7__arith!}Q$Fi2G7__sat18!s7$Gi2H!s7&9!s7$Hi2I3H17!s3$Ii2J2r1!s2$Ji2K2q!s2%Ki2L3H16!s3$Li2M3H15!s3$Mi2N3H14!s3$Ni2O3H13!s3$Oi2P3H12!s3$Pi2Q2r0!s2$Qi2R2q!s2%Ri2S3H1!t4%Si2T3H1!s@%Ti2U2H!tr%Ui2V2H!u7%Vi2W2H!t}%Wi2X1r!s1$Xi2Y1q!s1$Yi2Z2H!tz%Zi2[2H!ty%[i2\2H!tx%\i2]2H!tw%]i2^2H!tv%^Q2\Q2aQ2iQ2kQ2oQ2qQ2tQ2vQ2yQ2{Q2|Q2~Q30Q!#al$!#ab$33Q36Q37Q38Q39Q3:Q3;Q3<Q3=Q!#^X13?Q3AQ3BQ3CQ3DQ3EQ3FQ3GQ3HQ!#[q0Q!#[l+3OQ3PQ3QQ3SQ!#V56!#3}?!#Po$V!#Qs3!s%%fO1S50O1S51O1S52O2S5!#Tg051O2S54!#R}9cO2S55O3S56!sH'qQ3wO3S57!#RN$Q3yO2S58!tX3!sy,!t5%0O2S59!t5:bO2S5:O3S5;!sH's!t5&<!t50=!t5&!s/,8!uy<52O1S5>O2S5?!#VU0lQ54O3S5@!tz'6!tD-!ti+uO3S5AO3S5B!tR0C!t@=>O1S5DO2S5E!t%'3!tI49O3S5F!sF';!sk1aO2S5G!w2,5AO3O3S5H!#V^&!tS&I!w64!t@4!t2+3m!t;3!t0,o!t0&!s$,!t/&J!w#'C!s/4!sA+I!sA3!t\,!tS+!yp459!#ZX2pQ5GO3S5K!s=1ZQ3sO3S5L!xx$!tm0!xt4!x}-!#Y`,!s$?Q!#Yw%!#Y,/!#Xj$4O2S5Mf2!#YB16Q41O4!#Ya42f5Q3~O4f3!sQ'O4O4Q!#YH%!#ItRB!#EbA?!#L>+3MO2S5N!#Fd&5O!#G]E!s=:!#U@V!#Fr$!zo$PQ!#UF15Q!#UFIV!s`$!#H%$PQ10Q5P!#J_&lO2S5RO3S5S!#Un,CO1S5TO2S5UO3!#U<'!un[!#Z:DI!u7BHQ4EQ!#[4+5VO7O8S5W!t`D!#W=D!#Kq\!#N0%5!#VJ$V!#RPH!sS%h!#RE'!#Qvwc!t`0S5Y!sm<Z!t/X5U!zI0Q4J!#T;`!#[/<[!s@<!w~V!wp&!#WBIc!wp0S5ZO7Q4\!u_afQ4e!sdF!zR]NQ4nO3S5[!zRUN!zRMk!u8[!{3W!#5X$:O2S5\!tw0!x[B[!x[0!x]J!u{7!wTW!#W<$!#3-'!u:%|O2!#6L'!#3hJ!s`%~O2O3!sy$m!to+!#Wq0!s$'Q4qQ4!#VN$!#HY$!#Hk$!#TZ$!#TR$!#TJ$!#TB$!#T:$!#UX$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!#TpRf9Q13f5!#<G%]O2Q34Q!#TQ'5^!#OJ%6!$+9'f:O2f8!#TQ,!#UK$4uQ1Kf:!$$E/Q!#U8'!se+o!#?P$_!#U;0!#SK%f5!#To$5`f8!#T^%;f8!#UJ$5!#T]'3Q1J!#T&$!sI'9!#gr$5a!s]%2Q4z!#Uv$!#Ux+fB!#Uf+!#VG$TO2!#Um-7O2O2fC!#Um2:f<O3fE!#U@,f:!#U8+f<!tu+<!tR&bf:!#Ux&;!sE%!$%I':f<O2S5c!sX,!#^{'5dQ!$Wv,J!sO%eO!#V^0;!#TP$5f!s_/g!sq&|!sd+!s5$~O2Q5f!wQ,!s+b!#W4yf0Q1\Q1bQ1`Q1^Q4}Q3Lf<fBf;!#Uw;1tfCf3fAfGfHfI!#Uz%VfWfXOJ!|j$F!s+$G!s+$H!s+$I!s+$!sD%K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$!#T'$bQ2h!#T'~!#T'f!~{4!#OY1!#Mi'5Q!#~>$!#MM%h!sP4h!sY,!#R'$!sP&i!#Ky&!s/+h!s/4!sJ~!sJl!#N-I!s$3!#N>8!s+$5M!#Ma-f2!s2-!$$t@5O2O4f5!#NEO!#J7[!#l<87O6Q!#Iz$!#KYZ!#{pJhQ4LQ!#{/,!#A/Z`!#>-GYQ4WO3S5j!#ub1!#JCw^!t30!wHR8O6!sX<dQ!#y:\5P!#CcH\!v@2!#HeI!#OS_nO3S5k!tG$Y!ttIj!#OSR!#G]l!v@&h!twIk!#GR2!#L\$!#G$A!y199O6!vpH!#x/$MO2!s1'3!#FcA!#FY]!#FA0!#9u:2rQ12f6Q1Kf5!#E,93!#E,+2!#rv$!#E&15`f4!#AM'4!#Dx5Tf6!#DS$9!#DN/!#rO$S5l!#DQ-6O2S5m!#Bs'5lQ!$k=+!sC%n!#Dm$!#D\-5!#D\,6!tY+6!tY01Q12Q5n!sB,!#sH+!#DC$!tD&f=Q!$TR$!sL$!$SQ$!#CgK!#CIB!#C1/f0!#EM%4y!t\-!$U|$`!sA$hfBO2!#r0'SBfYfC!#Br%NfVfXO>!x}$!#Bl~!#Bl\cQ2g!#oq~!#oql!{{3!#C%A!#oq,5DO1S5oO1S5pO2S5q!sJ'!#k['EO3S5!$Ck1!$GD'G!#J}$s!#l&%!$Cp&!#i#5qO3!#jo/!#Cr%u!tk95oO2S5v!t[4?O3S5w!t'05sQ3gO3S5x!#jZ2!$FH,5L!tK7y!tK%g00`=S5z!sR'!uz'54!uM&{O3!to-!uy2M!$Gg$vO3S5|!w$7pO1S5}O1S5~O2S60!uK1!$HW'D!vi$61!ux'}O2S62!u8,!td+r!sg061!#qi$6!sO+!wK+:!sO'oQ3tO3S64!#EA4yO2O2S65!#F4&!u{'62!sl'3!t-$!ux/!u]55~O1S66O2S67!tl360!u:+!s{+!x?,vO3S68!uH43!#op15s!tT$!tO'5!s/'G!uP&9!uP<:!uP'!z$'!xd'Q!uk+!sJ+!s/,5!sS3!se,!snF!vH,!w{5!#r7'?O!wx4!zx,mO3S6;Q!#v^&!uH+S6<!t23!wp,!|='!|/23p!vn$S6=!sF'!|8'56Q!#v=+O!#sI2!uV+<!v=H!#L\n!#sj,3~f6!#L3%:O2S6>!#so:!$NC%!#soeJQ!#s7]!#r>Kh!#r>+!#q}+5Q1W!~f%?!#qzM!#pbE!#MiaY!#Mii!#E9D5U!#qX$6@!#G2M!#If+WO3S6AQ4=Q5U!#NIb5Z!#ocU!tu?6?!#q919!t]O!uxAn!#j%/S6!#{tBN!sV$!#hx$iO2S6C!vM-[!#N[K!#Q{[!we+!sj<\!#sMn!ye&!#sMN!yW0!tA\!#R{O!tA-!wF~V!$LX/!#u4~!#3A%nO3S6D!~-N!}x%!#T`'!tnF!#4lBE!#vW-!#U#~!#U#6!#VxH!v@&!#uSQ!vB,S6E!#UTC!sw@!#uV-!#tz027!#U=$!$[d$N!s<'9O2S6FO3O3S6G!|hI!s~$6GQ6F!#ur~!#ur;i2_5__x10!s5$_!#Vf5B!#v%,!#M{P2f:Q5]O2Q!#ue'!#Vw'af;!$L&$!#ue1!#S%$;O!#rg$!#We97Q1;Q5_f<!#ub6:Q1T!#Uy$!#VH+OO2S6H!#sh&2Q5mQ12f@!#t]+<Q!%B<7f7O2S6IQ13f7Q1iO2O2fA!#WR+!#XY&<!#XY$C!#XY/<!#XY$6J!#XY$!#tD,6J!#XO$5c!sq0!$If$!#v64;!#XX,9!uL%5!v]$!vC%<f=O!#v+0=O2S6K!sd&=!#Xd4!#Z4$!sL$!%Ky+5g!#v+%<!{B$Q28f=Q!%<z%6!%7@+6M!s;$!#uz~!#uzJ_!#Yu4!s+$!#v$%!#uz%`Q4|Q1e!#uw'!%BN$!#u{+!#uv'c!#Z,$!#u{~!#u{zdQ2f!$K$~!$K$o!#3DK!#ZD&!#W,+vQ!#Vw0!#S}+!#S,'q!#PR+v!#Px26!$wl74Q26!#K#$N!$D^73gO3!#Q,/O!#SS-O!#R?3!$Iv43O3S6P!s~06NQ3hO3S6Q!tj'!$Hj'!#Rv1ZQ3uO3!$Em/!#RX'R!v@4!$Hg'9!u-$!vK8!#]h161Q5v!vT,!sh+w!sL4!v;36N!#\V$6S!vR4!uR$T!#SR1!vW0U!#S@&O!s/4!uM'!sJ?U!sS4!snO!$L85!ue'!#Uj'!uL+6T!sJ'6Q!$|n0!wM&V!s|4!z9+!x{'!xm23p!#Z[-!xs5!$Nh+o!#~G%!tE4!tB4!t9;Z!t9A!sL,:O3Q!$Sp&!t75!u\+!wJA!#XB~!#XB$;O2S6W!#XB60Q1!#}x$6>!%#d$!s=%1f7!#XR-O!#XT[U!#CPAgQ4=Q5!$?#M!#X~vXO2S6X!$Ku~!$Ku-[!$$L~!$$L&V!#Ya~!#Ya/6?!#Ya%Y!#NYS6?!xfM!#YSS!${]X6X!#YS/S6Z!#YVQ6B!#Ri%!#Z4mD!#Of1jO7Q4p!#U6~!#YV&!wh+S6!$Mf<!#~K8CO6S6!#YtpY!#YtS!yx0!tA\!#YtO!tA-O7S6]!wg|!#a=$!$~W+!wM9DO6S6^O!#Z:~V!#Z:%_!#Z:TV!~_M!#5EBE!#\{-!#Z:~!#Z:6!$S5H!v@&!$0;-YO7!#Yeu!#YX1<O2S6`O3O3Q4Y!$PV,!yH9EO6S6a!$P4~!$P41_i2`5__x1!%##$`!#YFAB012C!s+$D!s+$Ei2a4__p!t3%a!#MT`2f;Q13f6Q3MO2!#Y|9<O2f:!#Y|9<!$~,$!#Yt28!#Yt%=!#Yt34x!#Ym&6H!#WG&!#Yc&B!#X2+=!#Yc-6IfC!#XO%!tF'8!$~/$fE!#Xm&O!#Yb,=!s3$fG!#Yb/=!#Yb%b!#Yb$!#W},6b!#Yb$6K!#Yb4<f=O3fI!#XQ+d!#YV,<!#YV&=f>O!#YV0!%_X%1;f>!$Ox,6c!#YV0>O!$4>+!#YS-8f!%nE%6dO2!sL%fN!#YA~!#YAK`!#YG@!s+$!%$W/!s+$a!$4b$2?Q!%$Q$!#Yj${Q1mQ1jQ1eQ4~!#YsC2mu!#YxD!#Y<$!#Yx~!#Yx\eQ2O!#YxM2j!%mf&!%\}'Q!%tR%!%\{$PO2Q1f!%n3'6e!}Y/p!sc,!%\q,6e!zn$Q6e!#dd02u!sU,!%\i,!sU%3!sU$!%\i,Q2z!sU,!%co'P!%\a,Q2}!sH56eQ2>!sH,P!s:&!ua&=!ua3=!ua-Z!ua&!%mV%6f!ua2=!ua6f!ua&f!ua5=!ua6f!ua&f!ua5=!ua3Z!ua3!sH36fQ2=!sH,Z!s:&1!$:M~!$:Mc!s%2!#V90!$3h13l!$3h-!#Xp+?!#V00YQ!#<}'gQ3h!#V;1!#Xi%!$WI4!$57&66O1S6iO2S6j!tM47O!#`T4E!tM06gQ!%Zv-o!#^_8k!tM&!#^_'!t1+!$9F-6iO1S6lO1S6mO2S6n!s~,!sU16lO2S6oO3S6p!vZ'!$9s&!$3;+@Q3n!tX,S6q!ut-w!u}4m!#93$!#c&'n!sv3!$7r'5!#_d1g!$:E%s!s='g!s/'hQ!$7e4!#_a,t!v43!uD+!wH,jO!$9Y3!$6y+F!#cc,5!t11!u`4!uG,o!sn4!uk'!%'?16g!#bJ/!$]k,!$<^4!uM-!$9=&!z3+!xm+!uh+!sJ,u!sA4k!se4!snO5zQ!xW8!xGH!%/u3!xB8!sJ&!$=@&3qQ3t!v,5!v32v!tw'v!uL4!uy@!$_Pt!s+&}Q10!#E0$!$_Q,4!%-S$2!sQ6>O2f6!sQ-!#`l$!#a33!sY/=!t+2?!$:h&!sQ5?O2!#aT-f?Q!#b9$O!$`[[!#]kJH!%,c2!%[i+6Q5TO1O2O3Q5R!#`Xd!#b-K?!%/F<5!ta,!#b;~!#b;,!#\3E!%0v'!$I_%w!#\C-!#bu~!#bu$O!vS'!x,%!t\%9O2S6xQ!#QX$S6y!xT7NO3Q6w!vd~!vd,p!u:B!u'%EO2S6z!%2{/!v_~!v_16yQ4HO3!vF7hO3Q6z!z+~!z+V>O2S6{!#XpH{!vp~!vp9Y!ve-RQ6{!vZO!#cK\?!v,H!|>,WO3S6|!#jSh!tAAc!tn2!#i]9!#fX;!#jPS!t]An!uj$x!yTIx!sS$!$Dr-!tXQIQ!#dY$!t3?5R!#m8/!#kLc!#jw<6aQ!#geI!zFWD!zFN!z8%!$A@M!$>CnhQ4l!%4kP!s+%N!s^$!#d2&C!%4vK!#clz!s+$`i2b5__x1!%ce$bi2c!s5$!%cf$ci2d!s5$!t7%di2e!s5$!t@%e!s+$!$>gj!s%1!#c0'9!$ne+?!#cn1!%5w6?!%5w7!#br$?!%bZ$!s@&!t0'Q1;f8Q28f;Q!&PB$!t?,6O2f@!ss3fEQ1K!&A:%!ss7!$?f$!#aO&!ss,7!$>v%!th7AO2S6}Q1K!&AQ'!s~2f;!so,8!%dq%!#f606b!%5g&5bf=!#dS&6LQ12fJ!#d^+?!$@s9@!sb$f@!$@p%!sG&6}fKO!sa'BQ!&Y]0!#fN+?!s3$fM!#fN/?!#fN%~!$re-?O2S70O!#fX'~!$re-!sC$1O!$re06c!t,%!sz'O!#eG&!#fM%7!t>-!$@s2!t8-!w^%=!%7l$7!%gO/;f>!&GA2f?!&G@,7!$s0N!#ff~!#ff4b!s+$c!s+$d!s+$e!s+$!$AG?`Q1mQ1e!z9&IO2Q4~f5f<fBfIfPf4!#fI'!#fj$!#fO$gfCfJfQf:!#fU%NfOfU!#fS$f\fdffO!#ei$Fi2f!%g4$2!%e4$fi2g!s7&!%eQ$gi2h3H2!%eF$hi2i2r!#4{$ii2j2q!s2%ji2k3H2!%eI$ki2l3H2!%eJ$li2m3H2!%eK$mi2n3H!#5c%ni2o3H!#5v%oi2p2r!s2%pi2q2q!s2%qi2r3H2!%gE$ri2s3H2!%gE$si2t3H!%i:%ti2u3H!%iX%u!s+$!#hq~!#hqEg00fU!#R5$!#R;%!|{-Q2L!#o+,73!&QK1L!}e+!sV$73!&QK/!sD5!&QH-!sD6!&QE,!sD6!&QB,!sD6!&U8'Q2[!&Q/%!sL%!&U90eQ2Bg00g1S74Q2=O1O6Q2AQ74Q2>!s3%@f@O1Q74f@!s6$1uQ!&`\%!&el&!&dD3Q2MQ2NO4Q!&`3&!sk'!vX'3e!&_P+!s>1i2v2F!#;J$vi2w2F!#;e$wf1f0O2n211100001012!s/$0!$SP$^i2x2F!#<H$x!sREy2F!#yh$y!sR?212^!&Cf$!s+/i2z1!&Cq$zo").
Qed.
End Pres.

Section S.
Variable DI : ADepotIface.
Variables (AQ ASEC : alayout -> astate -> aconc -> amem -> Prop) (AFK : alayout -> list ablock -> amem -> Prop).
Hypothesis HL : ahole_laws (AH DI AQ ASEC AFK).
Variable CI : list (Z * Z).
Hypothesis CI_OK : Forall (fun iv => 0x10000 <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI) CI.
(* [comment removed for export] *)
Hypothesis CI_OK2 : Forall (fun iv => snd iv <= AINSTANCE \/ AINSTANCE + 728 <= fst iv) CI.

Theorem amalloc_prim : forall (L : alayout) (RNG : footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (LB : list ablock) (n lo : Z) (tr : list Z) (RESV : list (Z * Z)),
  (* [comment removed for export] *)
  is_primary n = true ->
  (* [comment removed for export] *)
  AHEAP_P (AH DI AQ ASEC AFK) L RNG st LB m ->
  mem_inv bsegs m ->
  stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AMALLOC_STACK ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 n -> 1 <= n <= AREQMAX ->
  aunw m L RNG lo AMALLOC_PC sp s0 ra tr ->
  bv_unsigned s0 <> bv_unsigned sp + 8 -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AMALLOC_PC ->
  bv_unsigned sp mod 16 = 0 ->
  rng RNG lo (bv_unsigned sp - lo) ->
  aresv_ok L RESV ->
  implS bsegs RNG (aembed ATOP (amalloc ATOP RESV st n))
        (epostF (amalloc_post CI (AHEAP_P (AH DI AQ ASEC AFK)) L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB n lo m))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AMALLOC_SYM) fc None m (seg_rom bsegs)).
Proof.
  intros until RESV. intros PRIM AHP MI ST BOT LO TP Ha0 NR AUNW S0NE RA4 RANE SP16 RSTK ROK.
  assert (N : 1 <= n <= AREQMAX) by exact NR. assert (N1 : 1 <= n) by (clear -NR; lia).
  (* [comment removed for export] *)
  assert (EXARM : exists trc,
      ((bv_unsigned sp + 16 < al_top L /\ uchain m (al_top L) AMALLOC_PC (bv_unsigned sp) (bv_unsigned s0) 28%nat tr /\ (length tr <= 28)%nat /\ trc = bv_unsigned ra :: tr
        /\ rng RNG lo (al_top L - lo))
       \/ (al_top L <= bv_unsigned sp + 16 /\ bv_unsigned sp < 2^47 /\ trc = []))
      /\ In (AMALLOC_PC :: trc) (al_U L) /\ (length trc <= 29)%nat /\ bv_unsigned sp < 2^47).
  { pose proof (alayout_stack L (proj1 AHP)) as (K1 & K2 & K3).
    destruct AUNW as [(T1 & U1 & L1 & I1 & R1)|(T1 & T2 & I1)].
    - exists (bv_unsigned ra :: tr). split; [left; split; [exact T1|]; split; [exact U1|]; split; [exact L1|]; split; [reflexivity| exact R1]|].
      split; [exact I1|]. split; [cbn [length]; clear -L1; lia | clear -T1 K2; lia].
    - exists (@nil Z). split; [right; split; [exact T1|]; split; [exact T2| reflexivity]|]. split; [exact I1|]. split; [cbn [length]; clear; lia | exact T2]. }
  destruct EXARM as (trc & ARM & TRU & LTRC & SP47).
  destruct AHP as (ALO & ARNG & [X [AR BL]] & HFK).
  remember (class_id (needed_size n)) as c eqn:HC0. symmetry in HC0.
  pose proof (prim_facts n N1 PRIM) as (NS & RZR & RZE & RZM & RLR & RSR & RSM & NSR).
  pose proof (prim_class_facts n c N1 PRIM HC0) as (C16 & NSZ & SM16 & SMALL & MCB). clear SMALL.
  pose proof (cls_facts c C16) as (SZB & _ & _ & _).
  assert (HCK : 1 <= c < K_NUM_CLASSES) by (unfold K_NUM_CLASSES; clear -C16; lia).
  assert (NM8 : needed_size n mod 8 = 0) by (rewrite NS; clear -RSM RZM; Z.div_mod_to_equations; lia).
  (* [comment removed for export] *)
  pose proof AR as AR0. destruct AR0 as (WF & RT & INST & THR & CLS & HQ & HS & HD & HRO & RT2 & AVL & RT3).
  destruct THR as (T0 & T40 & CACHES & CSTATS & [sj [STATS LSJ]] & UNW).
  pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ).
  destruct (PERC c HCK) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & LENF & LENC & CNTB & ND & RANGE).
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (alayout_t L ALO) as (TL1 & TL2 & TL3 & TL4).
  pose proof (alayout_ctx L ALO) as (CL1 & CL2 & CL3 & CL4 & CL5).
  pose proof (alayout_depot L ALO) as (DL1 & DL2 & DL3 & DL4 & DL5 & DL6 & DL7 & DL8 & DL9 & DL10).
  pose proof (aobj4_int _ (ao_t L ALO)) as (_ & _ & (kT & TBND & TBNDa & TBNDb) & (jT & TIMG & TIMGa & TIMGb)).   (* [comment removed for export] *)
  pose proof (aobj_int _ _ (ao_ctx L ALO) ltac:(clear; lia)) as (CTXi & _ & (kC & CBND & CBNDa & CBNDb)).
  pose proof (aobj_int _ _ (ao_nodes L ALO) ltac:(clear; lia)) as (NODi & _ & (kN & NBND & NBNDa & NBNDb)).
  pose proof (aobj_int _ _ (ao_store L ALO) ltac:(clear; lia)) as (STOi & _ & (kR & SBND & SBNDa & SBNDb)).
  pose proof (aobj_int _ _ (ao_fake L ALO) ltac:(clear; lia)) as (OFKi & _ & (kF & OFKs & OFKsa & OFKsb)).
  pose proof (aobj4_int _ (ao_dtls L ALO)) as (_ & _ & (kD & DBND & DBNDa & DBNDb) & (jD & DIMG & DIMGa & DIMGb)).
  pose proof (alayout_stack L ALO) as (STK1 & STK2 & STK3).
  pose proof (alayout_res_disj L ALO) as [SCX TSP].
  pose proof RT as RT0.
  destruct RT0 as (GPG & GOT & GOT80 & RIC & LS1 & REAL & IMAX4 & FLG5 & FLG & HPP & SHB & CANP & TI & TK & INI2 & LAY & MCS & OOM3
                    & PGC & HK2 & CF8 & CF34 & CSMT & T88 & TSD & LS2 & CT8 & CT).
  pose proof INI2 as INI. rw_split INI 1%nat INI1 INIx. clear INIx.
  pose proof OOM3 as OOM. rw_split OOM 2%nat OOMx RSS. clear OOMx.
  pose proof IMAX4 as IMAX. rw_split IMAX 3%nat IMAX3 IMAXx. clear IMAXx.
  pose proof T0 as TT0. rw_split TT0 1%nat TTctx TT.
  pose proof ARNG as ARNG0. destruct ARNG as (RIMG & RT4 & RCTX & RNO & RSTO & RRI & RFK & RSFK & RDTLS & RCLS).
  assert (RCTX4 : rng RNG (al_ctx L) 4096) by (eapply rng_sub'; [exact RCTX|]; clear; lia).
  word_range sp SPR.
  box CL5. box DL7. box DL8. box DL9. box DL10. box TSP. box SCX.
  (* [comment removed for export] *)
  rewrite (amalloc_prim_eq RESV st n c N1 PRIM HC0).
  (* [comment removed for export] *)
  iprefix. eapply evtF_cut.
  { eapply (malloc_pre_spec L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n (al_t L) lo (al_top L) (al_bot L) tr trc).
    all: try lazymatch goal with
         | |- stk _ _ _ _ => exact ST
         | |- mem_inv _ _ => exact MI
         | |- allocA_cells _ _ _ => unfold allocA_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => idtac | |- _ /\ _ => split end)
         | |- poison_cells _ => unfold poison_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => idtac | |- _ /\ _ => split end)
         | |- u64arr _ _ _ _ => exact STATS
         | |- (_ /\ _) \/ (_ /\ _) => exact ARM
         | |- _ \/ _ => unboxed CL5
         | |- @eq word _ _ => first [exact TP | exact Ha0]
         | |- is_primary _ = _ => exact PRIM
         end.
    all: try lazymatch goal with
         | |- rw_cells _ _ _ _ => assumption
         | |- rng _ _ _ => assumption
         end.
    all: try assumption.
    all: try (generalize N NR LO BOT SP47 STK1 STK2 STK3 SP1 SP2 SP4 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 LTRC RA4 SP16;
              clear; intros; unfold AIMG_HI, AMALLOC_STACK, AREQMAX, UDEPTH in *; lia).
    all: match goal with |- ?G => idtac "REMPRE" G end. }
  cbv beta. intros ms4 P4. unfold malloc_pre_post in P4.
  destruct P4 as (spA & t0c & t1c & t2c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & s0A & s1A & s2A & s3A & s4A & s5A & s0i & fr0 & junk2 & tb & m4
                  & -> & HspA & MU4 & WM4 & MI4 & ST4 & FRa & FR16 & SS & TB & LTB & TRF & FRS & UW4).
  apply evtF_done.
  assert (AR4 : AREP (AH DI AQ ASEC AFK) L st X m4).
  { eapply (AREP_frame_pre _ HL L st X m m4); [exact ALO | exact AR | exact MU4 | exact WM4 | | exact UW4].
    apply Forall_cons; [unfold apre; cbn [fst snd]; intros _; left; unfold AMALLOC_STACK in *; clear -LO BOT STK3; lia|].
    apply Forall_cons; [unfold apre; cbn [fst snd]; intros _; right; split; reflexivity| apply Forall_nil]. }
  (* [comment removed for export] *)
  eapply (@calloc_arep_gen _ _ HL _ _ _ L RNG _ _ gp tp t0c t1c t2c _ _ _ _ _ _ a4c a5c a6c a7c _ _ _ _ _ _ _ _ _ _ t3c t4c t5c t6c F fc m4 st X c lo (needed_size n)
            ALO ARNG0 AR4 MI4).
  all: try lazymatch goal with
       | |- arng _ _ _ => exact ARNG0
       | |- stk _ _ _ _ => rewrite unsigned_lit by (clear -SPR HspA LO BOT STK3; unfold AMALLOC_STACK in *; lia);
                           replace (bv_unsigned spA + -128) with (bv_unsigned sp - 2272) by (clear -HspA; lia); exact ST4
       | |- ATOP <= _ => clear -LO BOT STK3; unfold AMALLOC_STACK in *; lia
       | |- _ <= bv_unsigned _ - _ => rewrite unsigned_lit by (clear -SPR HspA LO BOT STK3; unfold AMALLOC_STACK in *; lia);
                                    clear -LO HspA BOT STK3; unfold AMALLOC_STACK in *; lia
       | |- @eq word _ _ => first [exact TP | reflexivity]
       | |- 16 <= _ <= 65536 => clear -NSR; lia
       | |- _ mod 8 = 0 => exact NM8
       | |- class_id _ = _ => exact HC0
       | |- rng _ _ _ => rewrite unsigned_lit by (clear -SPR HspA LO BOT STK3; unfold AMALLOC_STACK in *; lia);
                         eapply rng_sub'; [exact RSTK|]; clear -LO HspA SP47 BOT STK3; unfold AMALLOC_STACK in *; lia
       end.
  (* [comment removed for export] *)
  intros st_pre X_pre RNG1 m_pre cnt k ms1 CRET. unfold calloc_retG in CRET.
  destruct CRET as (FPLE & ARp & ARNGp & HCNT & POS & NK & NB & KR & XB & L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & MUc & WMc & MIp
                    & t0d & t1d & t2d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & m1 & stj1 & -> & MU1 & WM1 & MI1 & ST1 & CR1 & STS1).
  rewrite ?unsigned_lit in MUc by (clear -SPR HspA LO BOT STK3; unfold AMALLOC_STACK in *; lia).
  rewrite ?unsigned_lit in MU1 by (clear -SPR HspA LO BOT STK3; unfold AMALLOC_STACK in *; lia).
  rewrite ?unsigned_lit in ST1 by (clear -SPR HspA LO BOT STK3; unfold AMALLOC_STACK in *; lia).
  replace (bv_unsigned spA + -128) with (bv_unsigned sp - 2272) in ST1 by (clear -HspA; lia).
  cbn beta iota. apply implS_ret.
  replace (ret_pc (Z_to_bv 64 0x3d3f8)) with (Z_to_bv 64 0x3d3f8) by (symmetry; apply ret_pc_even; [lia|reflexivity]).
  (* [comment removed for export] *)
  pose proof ARp as AR0. destruct AR0 as (WF' & RT' & INST' & THR' & CLS' & HQ' & HS' & HD' & HRO' & RT2' & AVL' & RT3').
  destruct THR' as (T0' & T40' & CACHES' & CSTATS' & [sj' [STATS' LSJ']] & UNW').
  pose proof WF' as WF0. destruct WF0 as (SBE' & PAE' & SAL' & SLO' & SHI' & PERC' & OUTC' & BUSY' & LIVE' & FRESH' & UNIQ').
  destruct (PERC' c HCK) as (B1' & B2' & B3' & B4' & B5' & B6' & B7' & LENF' & LENC' & CNTB' & ND' & RANGE').
  destruct (kit_cache_pop _ L st_pre X_pre m_pre c cnt ARp HCK HCNT POS) as (k' & chunks & NK' & _ & _ & CR & CH & LCH & NTH & JK & FSH).
  assert (EK : k' = k) by (rewrite NK in NK'; injection NK'; intros E; symmetry; exact E). subst k'.
  (* [comment removed for export] *)
  set (S := size_of_class c) in *.
  set (AB := aslot_addr L c k) in *.
  assert (KSF : 0 <= k * S /\ k * S + S <= c_allocated_user (get_cls st_pre c) /\ (k * S) mod 16 = 0).
  { unfold ndist in KR. fold S in KR. fold S in SZB. fold S in SM16.
    assert (P0 : 0 <= k * S) by (clear -KR SZB; apply Z.mul_nonneg_nonneg; lia).
    assert (Q1 : k + 1 <= c_allocated_user (get_cls st_pre c) / S) by (clear -KR; lia).
    assert (M1 : (k + 1) * S <= c_allocated_user (get_cls st_pre c) / S * S) by (apply Z.mul_le_mono_nonneg_r; clear -Q1 SZB; lia).
    pose proof (Z.mul_div_le (c_allocated_user (get_cls st_pre c)) S ltac:(clear -SZB; lia)) as M2.
    split; [exact P0|]. split.
    - rewrite Z.mul_add_distr_r, Z.mul_1_l in M1. rewrite (Z.mul_comm S) in M2. clear -M1 M2 P0 SZB. lia.
    - destruct (proj1 (Z.mod_divide S 16 ltac:(clear; lia)) SM16) as [q Hq]. rewrite Hq.
      replace (k * (q * 16)) with ((k * q) * 16) by (clear; lia). apply Z_mod_mult. }
  destruct KSF as (KS0 & KS1 & KS2).
  assert (GEO : al_space_beg L <= AB /\ AB + S <= al_space_beg L + K_SPACE_SIZE /\ AB mod 16 = 0
                /\ AB + S <= aregion L c + c_allocated_user (get_cls st_pre c) /\ aregion L c <= AB).
  { subst AB. unfold aslot_addr, aregion, K_REGION, K_SPACE_SIZE, K_FREEARR_OFF, K_ALIGN in *. fold S.
    remember (k * S) as KS eqn:HKS. clear HKS.
    change (2^37) with 137438953472. change (2^32) with 4294967296 in *.
    split; [clear -KS0 C16; lia|]. split; [clear -KS1 B1' B2' C16 NSZ; lia|]. split; [| clear -KS0 KS1 B1'; lia].
    clear -SP3 C16 KS2. Z.div_mod_to_equations; lia. }
  destruct GEO as (G1 & G2 & G3 & G4 & G5). unfold K_SPACE_SIZE in G2. change (2^37) with 137438953472 in G2.
  assert (EAB : AB = aslot_addr L c k) by reflexivity. clearbody AB.
  assert (ES : S = size_of_class c) by reflexivity.
  (* [comment removed for export] *)
  assert (RZC : rz_size n = 16 \/ 32 <= rz_size n) by (clear -RZR RZM; Z.div_mod_to_equations; lia).
  destruct (slot_carveG m_pre AB S n (rz_size n) JK RZC ltac:(clear -N; lia) ltac:(fold S in NSZ; clear -NSZ NS RSR; lia))
    as (b0 & b1 & szh & szl & ctxj & uj & j1 & j2 & HDR & B1 & UJ & LH & TL).
  set (UB := AB + rz_size n) in *. assert (EUB : UB = AB + rz_size n) by reflexivity. clearbody UB.
  (* [comment removed for export] *)
  set (grz := shlen (rz_size n)). set (g := shlen (n - n mod 8)). set (room := if n mod 8 =? 0 then 0 else 1).
  assert (GR12 : grz = rz_size n / 8 /\ g = (n - n mod 8) / 8).
  { subst grz g. unfold shlen. rewrite !Z.shiftr_div_pow2 by lia. split; reflexivity. }
  destruct GR12 as [GR1 GR2].
  assert (GR3 : 2 <= grz) by (rewrite GR1; generalize RZR; clear; intros; Z.div_mod_to_equations; lia).
  assert (GR4 : 0 <= g) by (rewrite GR2; generalize N; clear; intros; Z.div_mod_to_equations; lia).
  assert (GR5 : 0 <= room <= 1) by (subst room; clear; destruct (n mod 8 =? 0); lia).
  assert (GR6 : grz + g + room <= shlen S).
  { rewrite GR1, GR2. subst room. unfold shlen. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    fold S in NSZ. fold S in SM16. generalize NSZ NS RSR RSM SM16 RZM RZR N. clear. intros.
    destruct (Z.eqb_spec (n mod 8) 0) as [M0|M0]; Z.div_mod_to_equations; lia. }
  assert (GR7 : shad UB = shad AB + grz).
  { rewrite GR1, EUB. unfold shad, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    generalize G3 RZM RZR. clear. intros. Z.div_mod_to_equations. lia. }
  assert (GR89 : 0x2008fff7000 <= shad AB /\ shad AB + shlen S <= 0x10007fef8000).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    unfold K_SPACE_SIZE, K_SPACE_EXTRA in *. generalize G1 G2 SP1 SP2. clear. intros. Z.div_mod_to_equations. lia. }
  destruct GR89 as [GR8 GR9].
  destruct (shadow_carve m_pre (shad AB) (shlen S) grz g room FSH GR3 GR4 GR6 GR5) as (SHA & SHpre & [sjunk SHU] & SHP & SHsuf).
  rewrite <- GR7 in SHU, SHP, SHsuf.
  set (PG := shad UB + g) in *.
  (* [comment removed for export] *)
  pose proof RT' as RT0.
  destruct RT0 as (GPG' & GOT' & GOT80' & RIC' & LS1' & REAL' & IMAX4' & FLG5' & FLG' & HPP' & SHB' & CANP' & TI' & TK' & INI2' & LAY' & MCS' & OOM3'
                    & PGC' & HK2' & CF8' & CF34' & CSMT' & T88' & TSD' & LS2' & CT8' & CT').
  pose proof INI2' as INI'. rw_split INI' 1%nat INI1' INIx. clear INIx.
  pose proof OOM3' as OOM'. rw_split OOM' 2%nat OOMx RSS'. clear OOMx.
  pose proof IMAX4' as IMAX'. rw_split IMAX' 3%nat IMAX3' IMAXx. clear IMAXx.
  pose proof HK2' as HK'. rw_split HK' 1%nat HK1' HKx. clear HKx.
  pose proof T0' as TT0'. rw_split TT0' 1%nat TTctx' TT'.
  destruct (junk_split m_pre (al_t L + 2768) 16 16 CSTATS' ltac:(lia) ltac:(lia)) as [CSa CSb].
  destruct (junk_split m_pre (al_t L + 2768 + 16) 8 8 CSb ltac:(lia) ltac:(lia)) as [CS8 CSc].
  replace (al_t L + 2768 + 16) with (al_t L + 2784) in CS8 by lia.
  replace (al_t L + 2768 + 16 + 8) with (al_t L + 2792) in CSc by lia.
  destruct INST' as (I32' & I48' & I64' & I72' & I112' & I680' & I984' & I40' & I56').
  pose proof ARNGp as ARNGp0. destruct ARNGp as (RIMG' & RT4' & RCTX' & RNO' & RST' & RRI' & RFK' & RSFK' & RDTLS' & RCLS' & RPA' & RSECS' & RPSH').
  destruct (RCLS' c HCK) as (RREG & RSREG & RFA & RSFA).
  (* [comment removed for export] *)
  destruct (alayout_slot_disj L AB 65536 ALO G1 ltac:(unfold K_SPACE_SIZE, K_FREEARR_OFF, aregion, K_REGION in *; generalize G4 B1' B2' C16 SP1 SZB; clear; intros; change (2^37) with 137438953472; lia) ltac:(clear; lia))
    as (DJT & DJC & DJN & DJS & DJF).
  assert (RUf : rng RNG1 (UB - 16) (n + 16)) by (eapply rng_sub'; [exact RREG|]; generalize G4 G5 B1' RZR N EUB KS0 NSZ NS RSR; clear; intros; lia).
  assert (RABf : rng RNG1 AB 16) by (eapply rng_sub'; [exact RREG|]; generalize G4 G5 B1' RZR N NSZ NS RSR; clear; intros; lia).
  assert (REG8 : aregion L c mod 8 = 0 /\ c_mapped_user (get_cls st_pre c) mod 8 = 0).
  { unfold aregion, K_REGION, K_USER_MAP, K_ALIGN in *. generalize SP3 B4'; clear; intros. Z.div_mod_to_equations; lia. }
  assert (SHM : shad (aregion L c) <= shad AB /\ shad UB + g + room <= shad (aregion L c) + shlen (c_mapped_user (get_cls st_pre c))).
  { rewrite GR7, GR2, GR1. unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    fold S in NSZ. fold S in SM16. subst room. generalize G4 G5 B1' N NSZ RSR RSM NS RZR RZM SM16 G3 EUB REG8; clear; intros.
    destruct (Z.eqb_spec (n mod 8) 0); Z.div_mod_to_equations; lia. }
  destruct SHM as [SHM1 SHM2].
  assert (RSAf : rng RNG1 (shad AB) 1) by (eapply rng_sub'; [exact RSREG|]; generalize SHM1 SHM2 GR3 GR4 GR5 GR7; clear; intros; lia).
  assert (RSUf : rng RNG1 (shad UB) (shlen (n - n mod 8))).
  { eapply rng_sub'; [exact RSREG|]. fold g. generalize SHM1 SHM2 GR3 GR4 GR5 GR7. clear. intros. lia. }
  assert (RSPf : n mod 8 <> 0 -> rng RNG1 PG 1).
  { intros NE. eapply rng_sub'; [exact RSREG|]. subst PG.
    assert (R1 : room = 1) by (subst room; generalize NE; clear; intros NE; destruct (Z.eqb_spec (n mod 8) 0); [exfalso; exact (NE ltac:(assumption)) | reflexivity]).
    rewrite R1 in SHM2. generalize SHM1 SHM2 GR3 GR4 GR7; clear; intros. lia. }
  assert (SLS : shlen S <= 8192) by (fold S in NSZ; unfold shlen; rewrite Z.shiftr_div_pow2 by (clear; lia); change (2^3) with 8; clear -NSZ; Z.div_mod_to_equations; lia).
  assert (SB34 : 0 <= shlen (n - n mod 8) <= 8192 /\ PG + 1 <= 0x10007fff8000).
  { subst PG. fold g. rewrite GR7. generalize GR4 GR6 GR9 GR3 GR5 SLS; clear; intros; lia. }
  destruct SB34 as [SB3 SB4].
  assert (RCTX4' : rng RNG1 (al_ctx L) 4096) by (eapply rng_sub'; [exact RCTX'|]; clear; lia).
  assert (DJC4 : al_ctx L + 4096 <= AB \/ AB + 65536 <= al_ctx L) by (generalize DJC; clear; intros; lia).
  assert (CNT16 : 0 < cnt <= 16).
  { unfold max_count in CNTB'. generalize POS HCNT CNTB' MCB; clear. destruct (a_cinit st_pre); intros; lia. }
  assert (PGE : PG = shad UB + shlen (n - n mod 8)) by reflexivity.
  assert (RSTK1 : rng RNG1 lo (bv_unsigned sp - lo)) by (eapply rng_fp_le; [exact FPLE | exact RSTK]).
  (* [comment removed for export] *)
  set (mu0 := c_mapped_user (get_cls st c)) in *.
  assert (OBJ : aregion_info L c = al_space_beg L + 137438953472 + c * 128 /\ aregion L c = al_space_beg L + c * 4294967296
                /\ shad (al_space_beg L + c * 4294967296) + 536870912 <= 17594333495296).
  { unfold aregion_info, aregion, K_REGION, K_SPACE_SIZE, ARI_STRIDE. change (2^37) with 137438953472. change (2^32) with 4294967296.
    split; [reflexivity|]. split; [reflexivity|]. rewrite shad_div. clear -SP1 SP2 C16. unfold ASHOFF, K_SPACE_SIZE, K_SPACE_EXTRA in *. change (2^37) with 137438953472 in *.
    Z.div_mod_to_equations. lia. }
  destruct OBJ as (RIE & RBE & SHHI).
  assert (MU41 : munch [(bv_unsigned sp - 3856, bv_unsigned sp - 2272); (al_t L + 208, al_t L + 3168); (AINSTANCE, AINSTANCE + 728);
                        (al_space_beg L + 137438953472 + c * 128, al_space_beg L + 137438953472 + c * 128 + 128);
                        (al_space_beg L + c * 4294967296 + mu0, al_space_beg L + c * 4294967296 + 4294967296);
                        (shad (al_space_beg L + c * 4294967296 + mu0), shad (al_space_beg L + c * 4294967296) + 536870912)]%Z m4 m1).
  { eapply munch_trans; [eapply munch_weaken; [| exact MUc] | eapply munch_weaken; [| exact MU1]];
      unfold sub_fp; cbn [outside]; intros q Hq; rewrite ?RIE, ?RBE in *; unfold K_REGION, acache_addr in *; change (2^32) with 4294967296 in *;
      rewrite ?shlen_div in *; change (4294967296 / 8) with 536870912 in *; clear -Hq HspA C16; lia. }
  assert (WM41 : wmono bsegs m4 m1) by (eapply wmono_trans; [exact WMc | exact WM1]).
  unfold K_SPACE_SIZE, K_SPACE_EXTRA in SP2. change (2^37) with 137438953472 in SP2.
  xport FRa MU41 WM41 ltac:(clear -SPR LO BOT STK3 TL1 TL2 SP1 SP2 C16 SHHI TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold AMALLOC_STACK, AINSTANCE in *; lia).
  xport FR16 MU41 WM41 ltac:(clear -SPR LO BOT STK3 TL1 TL2 SP1 SP2 C16 SHHI TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold AMALLOC_STACK, AINSTANCE in *; lia).
  xport SS MU41 WM41 ltac:(clear -SPR LO BOT STK3 TL1 TL2 SP1 SP2 C16 SHHI TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold AMALLOC_STACK, AINSTANCE in *; lia).
  xport TB MU41 WM41 ltac:(rewrite LTB; clear -SPR LO BOT STK3 TL1 TL2 SP1 SP2 C16 SHHI TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold AMALLOC_STACK, AINSTANCE in *; lia).
  xport FRS MU41 WM41 ltac:(clear -SPR LO BOT STK3 TL1 TL2 SP1 SP2 C16 SHHI TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold AMALLOC_STACK, AINSTANCE in *; lia).
  (* [comment removed for export] *)
  xport HDR MU1 WM1 ltac:(clear -HspA DJT SPR SP2 G1 G2 EUB RZR N NSZ NS RSR LO BOT STK3 C16; unfold acache_addr, AMALLOC_STACK, K_SPACE_SIZE in *; lia).
  xport UJ MU1 WM1 ltac:(clear -HspA DJT SPR SP2 G1 G2 EUB RZR N NSZ NS RSR LO BOT STK3 C16; unfold acache_addr, AMALLOC_STACK, K_SPACE_SIZE in *; lia).
  xport SHA MU1 WM1 ltac:(cbv delta [g grz room PG] in *; clear -HspA SPR GR1 GR2 GR3 GR4 GR5 GR6 GR7 GR8 GR9 LO BOT STK3 TL1 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia).
  xport SHU MU1 WM1 ltac:(cbv delta [g grz room PG] in *; clear -HspA SPR GR1 GR2 GR3 GR4 GR5 GR6 GR7 GR8 GR9 SB3 LO BOT STK3 TL1 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia).
  assert (SHP1 : n mod 8 <> 0 -> rw_cells bsegs m1 PG [C1 (Z_to_bv 8 250)]).
  { intros NE. specialize (SHP ltac:(subst room; generalize NE; clear; intros NE; destruct (Z.eqb_spec (n mod 8) 0); [exfalso; exact (NE ltac:(assumption)) | reflexivity])).
    xport SHP MU1 WM1 ltac:(cbv delta [g grz room PG] in *; clear -HspA SPR GR1 GR2 GR3 GR4 GR5 GR6 GR7 GR8 GR9 SB3 SB4 LO BOT STK3 TL1 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia). exact SHP. }
  assert (LH1 : 16 < rz_size n -> rw_cells bsegs m1 AB [C8 j1; C8 j2]).
  { intros R16. pose proof (proj1 (LH R16)) as LH0.
    xport LH0 MU1 WM1 ltac:(clear -HspA DJT SPR SP2 G1 G2 EUB RZR N NSZ NS RSR LO BOT STK3 C16; unfold acache_addr, AMALLOC_STACK, K_SPACE_SIZE in *; lia). exact LH0. }
  xport GOT' MU1 WM1 ltac:(clear -HspA SPR TL1 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia).
  xport GOT80' MU1 WM1 ltac:(clear -HspA SPR TL1 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia).
  xport REAL' MU1 WM1 ltac:(clear -HspA SPR TL1 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia).
  xport SHB' MU1 WM1 ltac:(clear -HspA SPR TL1 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia).
  xport CANP' MU1 WM1 ltac:(clear -HspA SPR TL1 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia).
  xport HPP' MU1 WM1 ltac:(clear -HspA SPR TL1 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia).
  xport CSMT' MU1 WM1 ltac:(clear -HspA SPR TL1 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia).
  xport FLG5' MU1 WM1 ltac:(clear -HspA SPR TL1 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia).
  xport FLG' MU1 WM1 ltac:(clear -HspA SPR TL1 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia).
  xport HK1' MU1 WM1 ltac:(clear -HspA SPR TL1 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia).
  xport LS1' MU1 WM1 ltac:(clear -HspA SPR TL1 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia).
  xport LS2' MU1 WM1 ltac:(clear -HspA SPR TL1 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia).
  xport LAY' MU1 WM1 ltac:(clear -HspA SPR TL1 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia).
  xport MCS' MU1 WM1 ltac:(clear -HspA SPR TL1 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia).
  xport CF34' MU1 WM1 ltac:(clear -HspA SPR TL1 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia).
  xport INI1' MU1 WM1 ltac:(clear -HspA SPR TL1 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia).
  xport RSS' MU1 WM1 ltac:(clear -HspA SPR TL1 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia).
  xport IMAX3' MU1 WM1 ltac:(clear -HspA SPR TL1 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia).
  xport TI' MU1 WM1 ltac:(clear -HspA SPR TL1 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia).
  xport TK' MU1 WM1 ltac:(clear -HspA SPR TL1 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia).
  xport T88' MU1 WM1 ltac:(clear -HspA SPR TL1 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, ATP88, AMALLOC_STACK in *; lia).
  xport TSD' MU1 WM1 ltac:(clear -HspA SPR TL1 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, ATSD, AMALLOC_STACK in *; lia).
  xport CT' MU1 WM1 ltac:(ub CL5; clear -HspA Y SPR TL1 CL1 CL2 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb CTXi CBND CBNDa CBNDb; unfold acache_addr, AMALLOC_STACK, AIMG_HI in *; lia).
  xport CT8' MU1 WM1 ltac:(ub CL5; clear -HspA Y SPR TL1 CL1 CL2 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb CTXi CBND CBNDa CBNDb; unfold acache_addr, AMALLOC_STACK, AIMG_HI in *; lia).
  xport TTctx' MU1 WM1 ltac:(clear -HspA SPR TL1 TL2 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia).
  xport UNW' MU1 WM1 ltac:(clear -HspA SPR TL1 TL2 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, AMALLOC_STACK in *; lia).
  xport STATS' MU1 WM1 ltac:(rewrite LSJ'; clear -HspA SPR TL1 TL2 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb; unfold acache_addr, ASTATS_WORDS, AMALLOC_STACK in *; lia).
  assert (DEP1 : ADEPOT DI L m1).
  { eapply (adi_frame DI); [exact HD' | exact MU1 | exact WM1 |]. unfold acache_addr.
    repeat (apply Forall_cons; [cbn [fst snd]; intros q Hq; ub DL7; ub DL8; clear -Hq Y Y0 HspA SPR TL1 TL2 DL1 DL2 DL3 DL4 DL5 DL6 LO BOT STK3 C16 TBND TBNDa TBNDb TIMG TIMGa TIMGb NODi NBND NBNDa NBNDb STOi SBND SBNDa SBNDb; unfold AMALLOC_STACK, AIMG_HI in *; lia|]).
    apply Forall_nil. }
  (* [comment removed for export] *)
  assert (PF : pfactsG (bv_unsigned sp) (al_t L) (al_space_beg L) c mu0 ATOP lo).
  { unfold pfactsG. pose proof (ao_t L ALO) as OT. unfold aobj, sclr, iclr, KLS, AIMG_LO, AIMG_HI in OT.   (* [comment removed for export] *)
    unfold AMALLOC_STACK, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN, K_FREEARR_OFF, K_USER_MAP in *. change (2^37) with 137438953472 in *.
    ub TSP. generalize LO BOT SP47 STK2 STK3 OT SP1 SP2 SAL C16 A1 A2 A4 Y. clear. intros.
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
    repeat split; first [reflexivity | assumption | lia | Z.div_mod_to_equations; lia]. }
  assert (MUall : munch [(bv_unsigned sp - 4096, bv_unsigned sp); (al_t L + 208, al_t L + 3169); (AINSTANCE, AINSTANCE + 728);
                         (al_space_beg L + 137438953472 + c * 128, al_space_beg L + 137438953472 + c * 128 + 128);
                         (al_space_beg L + c * 4294967296 + mu0, al_space_beg L + c * 4294967296 + 4294967296);
                         (shad (al_space_beg L + c * 4294967296 + mu0), shad (al_space_beg L + c * 4294967296) + 536870912)]%Z m m_pre).
  { eapply munch_trans; [eapply munch_weaken; [| exact MU4] | eapply munch_weaken; [| exact MUc]];
      unfold sub_fp; cbn [outside]; intros q Hq; rewrite ?RIE, ?RBE in *; unfold K_REGION in *; change (2^32) with 4294967296 in *;
      rewrite ?shlen_div in *; change (4294967296 / 8) with 536870912 in *; clear -Hq HspA; lia. }
  assert (WMall : wmono bsegs m m_pre) by (eapply wmono_trans; [exact WM4 | exact WMc]).
  (* [comment removed for export] *)
  assert (BB : forall b, In b (x_busy X) ->
      al_space_beg L <= xb_alloc L b /\ xb_alloc L b + size_of_class (xb_class b) <= al_space_beg L + 137438953472
      /\ (xb_alloc L b + size_of_class (xb_class b) <= al_space_beg L + c * 4294967296 + mu0 \/ al_space_beg L + c * 4294967296 + 4294967296 <= xb_alloc L b)).
  { intros b Hb. destruct (BUSY b Hb) as [CLB _].
    destruct (PERC (xb_class b) CLB) as (Q1 & Q2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & QR).
    pose proof (size_of_class_facts (xb_class b) CLB) as [QS _].
    assert (KB : 0 <= xb_slot b < ndist st (xb_class b)).
    { apply QR. apply in_app_iff. right. apply in_app_iff. right. unfold busy_slots. apply in_map_iff. exists b. split; [reflexivity|].
      apply filter_In. split; [exact Hb| apply Z.eqb_refl]. }
    pose proof (slot_in_region L st (xb_class b) (xb_slot b) ltac:(clear -QS; lia) (proj1 Q1) KB) as (P5 & P4 & P0).
    unfold xb_alloc. unfold K_NUM_CLASSES in CLB. unfold K_FREEARR_OFF in Q2.
    destruct (Z.eq_dec (xb_class b) c) as [EC|NC].
    - rewrite EC in P5, P4, Q1, Q2 |- *. rewrite RBE in P5, P4. change (c_mapped_user (get_cls st c)) with mu0 in Q1, Q2.
      clear -P5 P4 Q1 Q2 A1 A2 C16. unfold K_FREEARR_OFF in *. lia.
    - pose proof (region_other_geo L c (xb_class b) ALO ltac:(clear -C16; lia) CLB NC) as (R1 & R2 & R3 & _). rewrite RBE in R2.
      clear -P5 P4 Q1 Q2 R1 R2 R3 A1. lia. }
  pose proof (ao_fake L ALO) as FKO. unfold aobj in FKO. pose proof (ao_res L ALO) as ORS. unfold aobj in ORS. pose proof (ao_space L ALO) as RSP.
  pose proof (ad_fake_res L ALO) as D_f_res. pose proof (ad_t_fake L ALO) as D_t_f. pose proof (ad_dtls_res L ALO) as D_d_res. pose proof (ad_t_dtls L ALO) as D_t_d.
  pose proof (ao_dtls L ALO) as ODT. unfold aobj in ODT. unfold adisj in D_f_res, D_t_f, D_d_res, D_t_d.
  assert (FKD : forall cls FA sz, In (mkABlock (ABFake cls) FA sz) LB -> al_fake L <= FA /\ 0 <= sz /\ FA + sz <= al_fake L + 11571200)
    by (intros cls FA sz Hin; exact (proj1 (proj2 BL) cls FA sz Hin)).
  assert (PRES : aheap_pres CI LB (bv_unsigned sp) m m_pre).
  { intros a Ha CL. split; [| intros Hw; apply WMall; exact Hw].
    apply MUall. rewrite wa_unsigned by exact Ha.
    destruct CL as [STa | [CIa | [BLK | SH]]].
    - eapply disjoint_outside; [eapply (Q_stack _ _ _ _ _ _ _ PF a 1); clear -STa; lia | clear; lia].
    - destruct CIa as (iv & Hiv & R). pose proof (proj1 (Forall_forall _ _) CI_OK iv Hiv) as (Q1 & Q2 & Q3).
      pose proof (proj1 (Forall_forall _ _) CI_OK2 iv Hiv) as Q4. cbn [fst snd] in *.
      eapply disjoint_outside; [eapply (Q_img _ _ _ _ _ _ _ PF a 1); unfold AIMG_HI in *; clear -R Q1 Q3 Q4; lia | clear; lia].
    - destruct BLK as (b & Hb & R). destruct b as [[p|cls] A n']; cbn [ab_addr ab_size] in R.
      + destruct (proj1 BL p A n' Hb) as [(xb & Hxb & Sb & Ub & Nb)|(mb0 & ms0 & Lp & EUA & Gs)].
        * destruct (BB xb Hxb) as (Bb1 & Bb2 & Bb3).
          pose proof (awf_fits L st X xb WF Hxb) as FIT. unfold xb_fits in FIT. rewrite Sb in FIT. unfold xb_user in Ub. subst A n'.
          eapply disjoint_outside; [eapply (Q_slot _ _ _ _ _ _ _ PF a 1) | clear; lia]; clear -R Bb1 Bb2 Bb3 FIT; lia.
        * (* [comment removed for export] *)
          cbn [sec_wf1] in Gs. destruct Gs as (Gs1 & Gs2 & Gs3 & Gs4 & Gs5 & Gs6 & (Ct & Cc & Cr & Cp & Cn & Cs & Cf & Cd)).
          pose proof (sec_facts n' ltac:(clear -Gs5; lia) Gs6) as SF. subst A. unfold SEC_UOFF, K_HIGH_MEM in *.
          unfold ablk, KLS, AIMG_HI in Gs2.   (* [comment removed for export] *)
          eapply disjoint_outside; [eapply (Q_obj _ _ _ _ _ _ _ PF a 1) | clear; lia]; clear -R Gs2 Gs3 Gs4 Gs5 SF Ct Cr RSP ORS; lia.
      + destruct (FKD cls A n' Hb) as (K1 & K2 & K3). atop_facts.
        eapply disjoint_outside; [eapply (Q_obj _ _ _ _ _ _ _ PF a 1) | clear; lia];
          clear -R K1 K3 FKO D_t_f D_f_res RSP OFKi OFKs OFKsa OFKsb; lia.   (* [comment removed for export] *)
    - destruct SH as (a' & Ha' & ->).
      destruct Ha' as [STa | [CIa | FK]].
      + eapply disjoint_outside; [eapply (Q_shad_hi _ _ _ _ _ _ _ PF a'); unfold AMALLOC_STACK in *; clear -STa LO BOT STK3; lia | clear; lia].
      + destruct CIa as (iv & Hiv & R). pose proof (proj1 (Forall_forall _ _) CI_OK iv Hiv) as (Q1 & Q2 & Q3). cbn [fst snd] in *.
        eapply disjoint_outside; [eapply (Q_shad_img _ _ _ _ _ _ _ PF a'); unfold AIMG_HI in *; clear -R Q1 Q3; lia | clear; lia].
      + destruct FK as (cls & FA & sz & Hin & R). destruct (FKD cls FA sz Hin) as (K1 & K2 & K3). atop_facts.
        eapply disjoint_outside; [eapply (Q_shad_obj _ _ _ _ _ _ _ PF a') | clear; lia]; clear -R K1 K3 FKO D_f_res RSP OFKi OFKs OFKsa OFKsb; lia. }
  assert (HFKp : AFK L LB m_pre).
  { eapply (hf_frame _ HL L LB m m_pre); [exact HFK | exact MUall | exact WMall |].
    unfold fake_untouched. pose proof (ao_t L ALO) as OT. unfold aobj in OT.
    assert (SHF : 2148302336 <= shad (al_fake L) /\ shad (al_fake L) + shlen 11571200 <= 17594332446720   (* [comment removed for export] *)
                  /\ (shad (al_space_beg L + c * 4294967296) + 536870912 <= shad (al_fake L)
                      \/ shad (al_fake L) + shlen 11571200 <= shad (al_space_beg L + c * 4294967296 + mu0))
                  /\ shad (al_space_beg L + c * 4294967296) <= shad (al_space_beg L + c * 4294967296 + mu0)
                  /\ 2201439137792 <= shad (al_space_beg L + c * 4294967296)).
    { rewrite !shad_div, !shlen_div. unfold ASHOFF in *. destruct PF as (_ & _ & (F1 & F2 & F3 & F4 & F5 & F6) & _).
      clear -FKO F1 F2 F3 F4 F5 F6 D_f_res RSP OFKi OFKs OFKsa OFKsb. Z.div_mod_to_equations. dlia. }
    destruct SHF as (SF1 & SF2 & SF3 & SF4 & SF5).
    unfold AMALLOC_STACK, AINSTANCE in *. destruct PF as (PF1 & PF2 & PF3 & PF4).
    repeat (apply Forall_cons; [cbn [fst snd];
      clear -LO BOT STK3 SP47 STK2 OT FKO ORS RSP ODT D_f_res D_t_f D_d_res D_t_d C16 PF3 PF4 SF1 SF2 SF3 SF4 SF5 SHHI TL1 TBND TBNDa TBNDb TIMG TIMGa TIMGb OFKi OFKs OFKsa OFKsb DBND DBNDa DBNDb DIMG DIMGa DIMGb;
      repeat (split; [lia|]); lia |]).   (* [comment removed for export] *)
    apply Forall_nil. }
  (* [comment removed for export] *)
  eapply evtF_mono.
  { eapply (malloc_tail_gen DI L RNG1 ra sp gp tp spA t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d
              s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s0A s1A s2A s3A s4A s5A s0i F fc m1
              n (al_t L) c cnt AB UB PG room lo b0 b1 szh szl ctxj (1 + Z.of_nat (length trc))
              (Z_to_bv 64 (max_count st_pre c)) (Z_to_bv 64 S) stj1 j1 j2 (Z_to_bv 8 250) sj' sjunk uj fr0 junk2 tb trc).
    all: try lazymatch goal with
         | |- stk _ _ _ _ => exact ST1
         | |- mem_inv _ _ => exact MI1
         | |- allocA_cells _ _ _ => unfold allocA_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => idtac | |- _ /\ _ => split end)
         | |- poison_cells _ => unfold poison_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => idtac | |- _ /\ _ => split end)
         | |- ADEPOT _ _ _ => exact DEP1
         | |- In _ _ => exact TRU
         | |- u64arr _ _ (_ + 2800) _ => exact STATS'
         | |- u64arr _ _ _ _ => exact TB
         | |- map _ _ = _ => exact TRF
         | |- (16 < _) -> _ => exact LH1
         | |- ~ _ -> rng _ _ _ => exact RSPf
         | |- ~ _ -> _ => exact SHP1
         | |- is_primary _ = _ => exact PRIM
         end.
    all: try lazymatch goal with
         | |- rw_cells _ _ (_ + -16) _ => exact HDR
         | |- rw_cells _ _ (shad _) [C1 _] => exact SHA
         | |- rw_cells _ _ (shad _) [CB _ _] => exact SHU
         | |- rw_cells _ _ _ [CB _ _] => exact UJ
         | |- rw_cells _ _ (_ + 2784) _ => exact STS1
         | |- rw_cells _ _ (_ + 208 + _ * 80) _ => exact CR1
         | |- rw_cells _ _ _ _ => assumption
         | |- rng _ _ _ => assumption
         | |- _ \/ _ => first [exact DJT | exact DJN | exact DJS | exact DJC4 | unboxed CL5 | unboxed DL7 | unboxed DL8 | unboxed DL9 | unboxed DL10]
         | |- @eq Z _ _ => first [assumption | reflexivity | exact PGE | subst room; reflexivity]
         | |- @eq word _ _ => first [assumption | reflexivity]
         | |- @eq nat _ _ => first [exact LSJ' | exact LTB | assumption]
         end.
    all: try assumption.
    all: try (generalize N NR LO BOT SP47 STK1 STK2 STK3 SP1 SP2 SP4 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 DL1 DL2 DL3 DL4 DL5 DL6
                         G1 G2 G3 G4 G5 EUB ES SM16 NSZ NS RSR RZR GR3 GR7 GR8 GR9 SB3 SB4 B1 POS HCNT CNT16 KS0 KS1 HC0 C16 LTRC RA4 HspA;
              clear; intros; rewrite ?HC0 in *; unfold AIMG_HI, AMALLOC_STACK, AREQMAX, UDEPTH, K_SPACE_SIZE, K_SPACE_EXTRA in *; lia).
    all: try (eapply rng_sub'; [exact RSTK1|]; clear -LO SP47 BOT STK3 SPR; unfold AMALLOC_STACK in *; lia).
    all: try (clear -LTRC; lia).
    all: match goal with |- ?G => idtac "REMT" G end. }
  (* [comment removed for export] *)
  cbv beta. intros ms' PM.
  unfold apop. rewrite HCNT, !a_next_put_cls, !a_live_put_cls.
  apply (malloc_post_gen_shift DI L ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc n (al_t L) c cnt AB UB PG room lo b1 _ _ uj m_pre m1 ms') in PM;
    [| eapply munch_weaken; [| exact MU1]; unfold sub_fp, acache_addr; cbn [outside]; intros q Hq; clear -Hq HspA; lia | exact WM1].
  cbv delta [PG g grz room] in PM, SHpre, SHsuf. subst UB. subst AB.
  eapply (amalloc_post_shiftG CI _ L RNG RNG1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st st_pre LB n lo m m_pre); [| exact FPLE |].
  { eapply (store_prim DI AQ ASEC AFK HL CI CI_OK L RNG1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m_pre st_pre LB X_pre n lo c cnt k b1
              (Z_to_bv 64 (max_count st_pre c)) (Z_to_bv 64 (size_of_class c)) uj).
    all: try exact PM.
    all: try lazymatch goal with
         | |- is_primary _ = _ => exact PRIM
         | |- alayout_ok _ => exact ALO
         | |- arng _ _ _ => exact ARNGp0
         | |- AFK _ _ _ => idtac
         | |- AREP _ _ _ _ _ => exact ARp
         | |- ablocks _ _ _ _ => eapply ablocks_xbusyG; [exact BL | exact XB | exact L1]
         | |- nth_error _ _ = _ => exact NK
         | |- busy_of _ _ _ = _ => exact NB
         | |- (16 < _) -> _ => let R16 := fresh in intros R16; exact (proj2 (LH R16))
         | |- junk_at _ (_ + 2768) _ => exact CSa
         | |- junk_at _ (_ + 2792) _ => exact CSc
         | |- junk_at _ _ _ => first [exact TL | rewrite ES; exact TL]
         | |- fill_at _ (_ + 1) _ _ => exact SHpre
         | |- fill_at _ _ _ _ => first [exact SHsuf | rewrite ES; exact SHsuf]
         end.
    all: try assumption.
    all: try reflexivity.
    all: try (generalize N KR B1 LO BOT STK3 POS; clear; intros; unfold AMALLOC_STACK in *; lia).
    all: try exact HFKp.
    all: match goal with |- ?G => idtac "REMS" G end. }
  exact PRES.
Qed.
End S.
End CANSEC1.
