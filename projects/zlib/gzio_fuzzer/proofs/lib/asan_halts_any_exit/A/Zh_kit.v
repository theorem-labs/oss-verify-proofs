(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zh_kit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 150 of its 215 lines of code are new or changed and 192 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Bytes Tac ImageA RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_iface D_defs D_kit D_libiface D_clx I_lkit I_lift Zlib_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zh_kit () := KReplay.lz_vm "##[;C99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1A8RT_iface3rtsI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf23nat00!vSkART!t825Logic2eq!tR>4list!sF?prod!tsl9rt_framesK!t_A2K!t_A1!t_j7rt_live!suj6rt_sp0C56Stdlib6ZArith6BinInt1Z2le!sB<3sub!w,kSTACK_WIN!vEkaclientC!yw78eq_ind_rC4!uQ&5Lists4List2InK!zT8or01K!zn;!xMk?af!z-&_range!|/83and0!wz?t!#3p=Z01!x@=add!wGkfs_siz!u792or!#5d?Z02!tUj8SEGTOP_A!xw83not!t7a6Shadow4sha!vXk@af_fs!s}$_apart!s~j<af_sp0!yn%!szj:U!}o%TOP!sxk!tt&win!#;2F1!xF86!~?%!{N<6shiftl!sF<=!sF%_nonneg!sm=of_nat!#8hA1I!#3l&9micromega:ZM!s1';!s{%!vP$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#<o<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool!#5^-!sF81!t@A=!t@0C!y7<4f!{w?Bdiv_le_upper_bou!sR>3pow!w5I5!sj<>pow_pos!|p&!#8s74True!#;,=:pow!sf9!va,:comparison!sp>7!sL%eK!}_M2!uxD5Psatz06!sOK!#Do<3nat!sEC1!u2N1!#3k?3!sD@2!#3kE8!sJF5!sJF3!~VE!v4=!#LY&2!skE!t6F4!sIE5!sIE7!|b=mu!#:+<3div!~769SatDivModCZ_div!{r&!#:S&!#@ef3SHB!|D=div_pos!sG<;!#3[%mono!#>\i=!#IL$_static!#F%jin!#Min9in_ffram!swk@!sw+_!#DE$!#KL73a!#<D9!|e37!#6l75False!#S>b5D_clxC!wl0!#L7=2ex!#TXk>!#MP+disj!#O&;2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma land_m32 : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551584 = 32 * (x / 32).
Proof.
  intros x Hx. change 18446744073709551584 with (Z.ldiff (Z.ones 64) (Z.ones 5)).
  rewrite Z.ldiff_land, Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_small by lia.
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia. rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
  change (2^5) with 32. lia.
Qed.

Lemma le1_lit : forall z, le1 (Z_to_bv 64 z) = [Z_to_bv 8 z].
Proof.
  intros z. unfold le1. cbn [Z_to_le_bytes]. f_equal. apply Z_to_bv8_mod. rewrite Z_to_bv_unsigned. unfold bv_wrap.
  change (bv_modulus 64) with (2^64). rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^56); reflexivity].
Qed.

Lemma wr_at_app : forall (m : mem) a n1 n2, 0 <= n1 -> 0 <= n2 ->
  wr_at asegs m a (n1 + n2) <-> wr_at asegs m a n1 /\ wr_at asegs m (a + n1) n2.
Proof.
  intros m a n1 n2 H1 H2. unfold wr_at. split.
  - intros (Ha & Hb & H). repeat split; try lia.
    + intros i Hi. apply H. lia.
    + intros i Hi. replace (a + n1 + i) with (a + (n1 + i)) by lia. apply H. lia.
  - intros ((Ha & Hb & HA) & (Ha' & Hb' & HB)). repeat split; try lia.
    intros i Hi. destruct (Z.lt_ge_cases i n1).
    + apply HA. lia.
    + replace (a + i) with (a + n1 + (i - n1)) by lia. apply HB. lia.
Qed.

Lemma rw_cells_app : forall (m : mem) A cs1 cs2,
  rw_cells asegs m A (cs1 ++ cs2) <-> rw_cells asegs m A cs1 /\ rw_cells asegs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, Nat2Z.inj_add.
  rewrite wr_at_app by lia. rewrite bytes_at_app.
  split.
  - intros (((W1 & W2) & (B1 & B2)) & (R1 & R2)).
    rewrite (cells_bytes_length cs1 W1) in B2. tauto.
  - intros (((W1 & B1) & R1) & ((W2 & B2) & R2)).
    rewrite <- (cells_bytes_length cs1 W1) in B2. tauto.
Qed.

Lemma wr_at_sub : forall (m : mem) a n a' n', wr_at asegs m a n -> a <= a' -> a' + n' <= a + n -> 0 <= n' -> wr_at asegs m a' n'.
Proof.
  intros m a n a' n' (W1 & W2 & W3) H1 H2 H3. split; [lia| split; [lia|]].
  intros i Hi. replace (a' + i) with (a + (a' - a + i)) by lia. apply W3. lia.
Qed.

Lemma rw_cells_recast : forall (m : mem) A cs cs', rw_cells asegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells asegs m A cs'.
Proof.
  intros m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

Lemma rw_C8_CB : forall (m : mem) a w, rw_cells asegs m a [C8 w] -> rw_cells asegs m a [CB 8 (cells_bytes [C8 w])].
Proof.
  intros m a w H. apply (rw_cells_recast m a _ _ H); [| reflexivity]. split; [| exact I]. cbn [cell_wf].
  exact (cells_bytes_length [C8 w] (conj I I)).
Qed.

Lemma rw_cells_bytes : forall (m : mem) A cs, rw_cells asegs m A cs -> bytes_at asegs m A (cells_bytes cs).
Proof. intros m A cs [[_ B] _]. exact B. Qed.

Lemma Z_to_le_bytes_inv : forall (bs : list byte), Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Rb. change (bv_modulus 8) with 256 in Rb.
  assert (R0 : 0 <= bytes_le_to_Z bs).
  { clear. induction bs as [|c cs IHc]; cbn [bytes_le_to_Z]; [lia|]. pose proof (bv_unsigned_in_range 8 c) as Rc. change (bv_modulus 8) with 256 in Rc.
    rewrite lor_shiftl8_add by lia. lia. }
  rewrite lor_shiftl8_add by lia. f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256.
    symmetry. apply (Z.mod_unique_pos _ _ (bytes_le_to_Z bs)); lia.
  - rewrite Z.shiftr_div_pow2 by lia. change (2^8) with 256.
    replace ((bv_unsigned b + 256 * bytes_le_to_Z bs) / 256) with (bytes_le_to_Z bs); [exact IH|].
    apply (Z.div_unique_pos _ _ _ (bv_unsigned b)); lia.
Qed.

Lemma le8_of_bytes : forall bs : list byte, length bs = 8%nat -> exists z, 0 <= z < 2^64 /\ le8 (Z_to_bv 64 z) = bs.
Proof.
  intros bs L. exists (bytes_le_to_Z bs mod 2^64). split; [apply Z.mod_pos_bound; lia|].
  unfold le8, word_to_le_bytes. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). rewrite Z.mod_mod by lia.
  rewrite <- (Z_to_le_bytes_inv bs) at 2. rewrite L.
  rewrite <- (Z_to_le_bytes_mod 8 (bytes_le_to_Z bs) 64) by lia. reflexivity.
Qed.

Lemma le4_of_bytes : forall bs : list byte, length bs = 4%nat -> exists z, 0 <= z < 2^32 /\ le4 (Z_to_bv 64 z) = bs.
Proof.
  intros bs L. exists (bytes_le_to_Z bs mod 2^32). assert (R : 0 <= bytes_le_to_Z bs mod 2^32 < 2^32) by (apply Z.mod_pos_bound; lia).
  split; [exact R|].
  unfold le4. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). rewrite (Z.mod_small _ (2^64)) by lia.
  rewrite <- (Z_to_le_bytes_inv bs) at 2. rewrite L.
  rewrite <- (Z_to_le_bytes_mod 4 (bytes_le_to_Z bs) 32) by lia. reflexivity.
Qed.

Lemma bytes_at_inj : forall (m : mem) a (l1 l2 : list byte), bytes_at asegs m a l1 -> bytes_at asegs m a l2 -> length l1 = length l2 -> l1 = l2.
Proof.
  intros m a l1 l2 (_ & _ & H1) (_ & _ & H2) L. apply nth_error_ext. intros i.
  destruct (Nat.lt_ge_cases i (length l1)) as [Hi|Hi].
  - rewrite <- (H1 i Hi). rewrite <- (H2 i ltac:(lia)). reflexivity.
  - rewrite (proj2 (nth_error_None l1 i) Hi), (proj2 (nth_error_None l2 i) ltac:(lia)). reflexivity.
Qed.

Lemma wr_at_wmono' : forall (m m' : mem) a n, wr_at asegs m a n -> wmono asegs m m' -> wr_at asegs m' a n.
Proof. intros m m' a n (H0 & H1 & H) W. split; [exact H0|]. split; [exact H1|]. intros i Hi. exact (W _ (H i Hi)). Qed.

Lemma zs_pub_of_bytes : forall bs : list byte, length bs = 48%nat ->
  exists ni ai ti no ao to p1 p2,
    cells_bytes (zs_pub ni ai ti no ao to p1 p2) = bs /\ cells_wf (zs_pub ni ai ti no ao to p1 p2).
Proof.
  intros bs L.
  pose proof (mk_CB_cells_bytes [8; 4; 4; 8; 8; 4; 4; 8]%nat bs L) as EB.
  pose proof (mk_CB_cells_wf [8; 4; 4; 8; 8; 4; 4; 8]%nat bs L) as WF.
  cbn [mk_CB_cells] in EB, WF. cbn [cells_wf cell_wf] in WF.
  destruct WF as (L0 & L1 & L2 & L3 & L4 & L5 & L6 & L7 & _).
  set (c0 := firstn 8 bs) in *. set (r0 := skipn 8 bs) in *.
  set (c1 := firstn 4 r0) in *. set (r1 := skipn 4 r0) in *.
  set (c2 := firstn 4 r1) in *. set (r2 := skipn 4 r1) in *.
  set (c3 := firstn 8 r2) in *. set (r3 := skipn 8 r2) in *.
  set (c4 := firstn 8 r3) in *. set (r4 := skipn 8 r3) in *.
  set (c5 := firstn 4 r4) in *. set (r5 := skipn 4 r4) in *.
  set (c6 := firstn 4 r5) in *. set (r6 := skipn 4 r5) in *.
  set (c7 := firstn 8 r6) in *.
  destruct (le8_of_bytes c0 L0) as (ni & Rni & Eni). destruct (le4_of_bytes c1 L1) as (ai & Rai & Eai).
  destruct (le8_of_bytes c3 L3) as (ti & Rti & Eti). destruct (le8_of_bytes c4 L4) as (no & Rno & Eno).
  destruct (le4_of_bytes c5 L5) as (ao & Rao & Eao). destruct (le8_of_bytes c7 L7) as (to & Rto & Eto).
  exists ni, ai, ti, no, ao, to, c2, c6. split.
  - unfold zs_pub. cbn [cells_bytes cbytes] in EB |- *. rewrite Eni, Eai, Eti, Eno, Eao, Eto. exact EB.
  - unfold zs_pub. cbn [cells_wf cell_wf]. repeat split; assumption.
Qed.


Lemma shad_add : forall f k, f mod 8 = 0 -> k mod 8 = 0 -> shad (f + k) = shad f + k / 8.
Proof. intros f k Hf Hk. unfold shad. Z.div_mod_to_equations. lia. Qed.



Section Kit.
Variable RT : rt_sig.

Lemma aclient_mono : forall live frames sp live' frames' sp' a,
  aclient live frames sp a -> (forall e, In e live -> In e live') -> (forall e, In e frames -> In e frames') -> sp' <= sp ->
  aclient live' frames' sp' a.
Proof.
  intros live frames sp live' frames' sp' a H HL HF Hsp. destruct H as [H|[H|[H|[H|H]]]].
  - left. lia.
  - right; left. exact H.
  - right; right; left. destruct H as (p & n & Hin & Hp). exists p, n. split; [apply HL; exact Hin| exact Hp].
  - right; right; right; left. destruct H as (f & k & Hin & Hf). exists f, k. split; [apply HF; exact Hin| exact Hf].
  - right; right; right; right. destruct H as (f & k & Hin & Hf). exists f, k. split; [apply HF; exact Hin| exact Hf].
Qed.

Lemma stk_wmono' : forall (m m' : mem) lo hi, stk asegs m lo hi -> wmono asegs m m' -> stk asegs m' lo hi.
Proof.
  intros m m' lo hi (H0 & H1 & H) W. split; [exact H0|]. split; [exact H1|]. intros a Ha.
  destruct (H a Ha) as [Hw _]. pose proof (W _ Hw) as Hw'. split; [exact Hw'| exact (wview_mrd_A m' _ Hw')].
Qed.

Hypothesis AF : art_facts RT.
Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Lemma ASTA_switch : forall (Σ Σ' : rts RT) PMc Pm c, ASTA RT Σ PMc Pm c -> rt_allow RT Σ' = rt_allow RT Σ ->
  (forall mo, ARTM RT Σ mo -> ARTM RT Σ' mo) -> ASTA RT Σ' PMc Pm c.
Proof.
  intros Σ Σ' PMc Pm c H HA HM. unfold ASTA in *. rewrite HA.
  eapply AST_conseq; [exact H| auto|]. intros mo [H1 H2]. split; [apply HM; exact H1| exact H2].
Qed.

Lemma newframe_apart : forall (Σ Σ1 : rts RT) (m1 : mem) Fr k usp a,
  ART RT Σ1 m1 -> rt_frames RT Σ1 = (Fr, k) :: rt_frames RT Σ -> rt_live RT Σ1 = rt_live RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  rt_sp0 RT Σ - STACK_WIN <= usp -> aclient (rt_live RT Σ) (rt_frames RT Σ) usp a ->
  ~ (Fr <= a < Fr + fs_size k) /\ ~ (shad Fr <= a < shad (Fr + fs_size k)).
Proof using AF.
  ltac2:(KReplay.run1z (kr_t_Zh_kit ()) [] "#&Wep%1p%2p%3p%4p%5p%6p'2g0000S10p,2RTO1Q!s0+g001;S1!s-$^S12g002<S13Q!s%1g002aS14O1O1S15O1S16O1!s4%7O1!sn$3FQ11Q12Q!sA'pB1000g003hS18g004FS19Q18Q!s4%e!tR$f5f4O3g0060S1:g006JS1;g006jS1<!sT$9O2S1=O1S1>g007JS1?!sa%6O2g008[S1@Q1=g009;S1A!sZ%f4f3O4Q!sQ'7O2O3O3Q1:Q1;Q!t#&8O2S1BO1S1Cg009[S1D!sT+Q!s2'8O2!s^&8g00:jS1E!s?+Q!s2'9O2!u;$<8S1Fg00<TS1G!sD+:!tv$=1S1HO2f5!s4$>B!t0+;O2!tv+;O2S1If6f5O4g00?QS1JQ1>Q!uX$Q!uS+9f8O4S1K!s^+<O2S1LO3Q!vB$?oS1M!sW0:f9O4f0O3i201lpB0120g00@F!uP$=Q1KQ1KO3Q!s]&KQ1L!uG$@`S1N!s9%!u~%If4O6!sM-I!sM$A:!tU$p,2AFf<f;f:f9f6f0O8g00BQS1Og00BlS1Pg00CHS1Qf:O2Q1OQ!vM$CfS1Rf:g00DCS1Sf9O1O2S1TQ!vc-<O2Q1HO2!s]$g00ERS1UQ1FQ1Tg00ElS1VQ!zw4!s%1!zi$!s$3S1WO1S1XO2!tZ%FJS1Yf:!t7%8!s%$MQ1B!vi'8f1f0O4S1Z!x-+>!v8%!t[%Rf=Q1Sf<O1O2f!sj$!s;$2f!uH$[f=O2O2!|%%i211npB1121i221p!s1$2O2!uZ&Q1PQ1Q!y4%O!sm&;Q1Sf:!v<%\!v</=!v</!tZ'\Q!uM&Q1Yf;!uH5!u9,?!u91>Q1Sf=!t5%]!u<+[!u`$!u3&!u-%!u%,!w[%GZS1^!t}%f<f9O2Q1Pf9Q1Rf<Q1Sf;!sy%_!uZ$1Q!sQ'g00H3S1`f<O1!s[-`Q1_O1!sR%O2f0!v/&=!v/,]!uy/@!uy7]!uy/>!uy?B!uy1AQ1Sf@!t~%a!uy-A!uy@!sc&?Q1Sf>!sc%b!tr/A!tr7b!tr/?!tr?C!tr1BQ1SfA!t5%c!tr-B!tr;!tC$!wf'@!vh%Pf=Q1Rf@Q1Sf?!sr%d!wf2Q1`f@O1!sV-`Q1d!wa1FQ1a!u`/C!u`7c!u`/B!u`?F!u`1EQ1SfD!tl%e!u`-E!u`@!sd'CQ1SfBO1O2!tN/C!tN?G!tN1FQ1SfE!~20[!tr$!tK6!w'0D!xa%PfAQ1RfDQ1SfC!u=%f!w'6DO1!sV-`Q1f!w'1!t]%e!u</E!u<?J!u<1IQ1SfH!tM%g!u?-I!u?9g00I=S1h!#8%,IfHfGfFfCf=O8!u-$!tG9K!tG/[Q1`fJ!wE%F!uM$RfJQ1SfI!uT$1f2O2S1i!vj98Q19Q!#:k1!#7$%j!#;D'!t=0Rf2Q1Sf1!u^%k!tK-!t1+i232k'!t1$3i242f!s2%4!yN&!uJ9L!uJ4K!uJ1KQ1S!t9%!uJ'l!uJE!u;,!t-0k!t--!sl13!ty%!y|0IfF!yL%FQ1g!yn6IO1!sH-`Q1g!yn1!ug9N!ug4M!ug1MQ1SfL!ug,!udOO!ud4N!t'1NQ1S!t?%S1m!t-6!u~&g00JU!z`-NfMfHO5!#72'Q1YQ1HO2S1n!#4J'NO2S1o!t;&og00KiS1pO2O2g00M;!st-OfNfIO5!sO$!#?EC!s%`g00NMS1qQ!s%N4!#@P&r!#@g6!s$ES1s!sKGt!vW+O!vB&O2S1u!xH$!s?&P!#42%!}5$OQ1S!x<'Gf0!#8U%i251zpB0125f<!s_+QO2S1vfGO6!sc$mQ1GQ1v!#90'!t3%v!s+$!x?%nf0!x#$f0Q!wy%!sy&!#HZ+RO2S1wfHO6!sZ+Q1w!x\&w!s\&!t%'w!u,'tf0!sr6SO2S1xfI!tm&tQ1xO!#6l'!t'%Qg00ONS1yf1f0O!#6S&Q!~_%z!zo%!s9&!{2${!s3%Q1y!#DC$!{;'S1|Q1z!sC,3!{X/g00On!t/%f0n20010!s#$12!s-%0!u0$1i261a!s1$6S1}!tv'|!}F-6S1~f0!{3$7O1S20g00PUS21fQO1g00Q5S22g00QUS23O1Q1;Q23!s@$RAS24Q18!s3%_S25!s3'S=S26g00SaS27!s;'TLS28g00TkS29Q29g00UKS2:g00UkS2;!#Me$VVS2!#NJ$QO2S2=g00W9S2>Q!s<%20O2O4g00W`S2?O7g00X@Q!t3&Q2:O2S2@g00Xbf0f2Q1Ng00YTS2Ag00Z4S2BO2Q1:Q!s6%Tf0f2O2Q2BO3dg00[@!tG%f1O3O4S2Ci274__ffpB2127i288__varmap!s8$8i295__wit!s5$9!wq&2!wZ$i2:7__arith!sD$:S2DO3i2;1H!s6$;!xG'SfPO1O2S2EeQ2Eg00[_Q1RfRQ1SfQ!s@%!#3r$6O1S2Gg00\K!#4&&!#T-$2H!#4:,!~g%!sB,IO1S2J!s2%KO1S2LO2S2MQ22Q!x>/Q!x9&Q!x4&Q26!vu,8Q!wx$Q2:Q!wn$Q!w^$\hS2N!w^'GO2S2OO4Q2?O7Q2@Q2C!vT%!vH%!v?'P!v?$!sS$Pf0!v7'QQ2Peg00]OQ2HQ!tp%R!sS'HO2S2S!vz'LO2!s?'M!|7+2T!s/'U!sN'!s\$Vg00^7S2Wg00^S!t&%f1O3pB0000i2<2H!|'%<S2XQ2VQ2W!sf'M!#9Q/<S2Yf1!ye%_7g00_]!t4'O2Q2SeS2ZO1S2[Q2Tp-!#<-'8Q1@Q23g00`>S2\g00`jS2]!{P%aSS2^!s1%b<S2_Q2_g00b[S2`!wt%aO2S2bQ!sV$Q!sQ$Q2_Q!sD$2S2c!s9'`O2S2dO3S2eO3S2fg00c:S2gO2!xR'O3S2h!}o-cfS2i!sb$i!tN%dDS2jQ18f3O2S2kf2!x|'O4S2lf!y3+O4Q!~C,dbS2m!y:7g00eFS2n!sB;jS2o!sB7f5O6S2p!z8@g00fNS2q!vz$5O2S2rQ!~{+!#=#~!s%$W!#;O12!#;tE!s$3S2tO2!|6&O7g00g1S2uQ29O1Q!vn9!v/CgSS2v!x=$!v5%4O2S2w!s4'!~h&2S2xO3S2yQ2>g00h6S2z!sZ$r!v[,2sO1S2{O2S2|O3!~&+!tk'!~o@!s~'Y!s4$Og00i!~w%!s+%HO2Q12Q2K!zL%}!t,+O8O8!#35:i2=4__x1!}Y$=i2>4__x!#=%$>i2?4__x3!s4$?i2@4__p!sP%@!}81Of3Q1Ff2Q!w?$!#<{$Rf!#H^$2~Q1Gf3Q!uk$30!sD+2!{p$31g00i_Q2G!~n$S3!#EF-!~y'=!s+$>!s+$?!s+$@!#R\%R!zORq!s/43!#C[+S33O1S34O1!s$IS35!uL$!#@G'YO2S36O2Q36Q1SfUO1fVf6f7O6!#7+$i2A6__sat3!s6$Ai2B!s6%2!s6$B!s<%Q1FQ2FQ32O2eO5!#ZH$j<S37Q2FQ2GO2!vH$g00jYS38Q1RfSQ1SfR!z@$39!sI%!#6a$39!s1+2GO2S3:!s?'7Q1RfUQ1SfT!s^%;!sH$!wC1Q2RQ2UQ2XQ2YQ2[Q2T!x_&!#:w3!#5A$jQ18!xb$3<!#5#-S3=!#;9+!}5UQ2wQ2>Q2}!|<UQ!}k&}Q2x!{u-!{s;!{k%!{c%!{A'Ff0!w6$!w\$~Q1RQ2M!#M,3!z_&f0g00kJS3>!w#&XQ1SfW!w#%?!w#$f5O!xk%:!x[%!xg/i2C!x}%4!s6$!to%!#@R$`Q2FO1!tL%Q3>O!w'$@eQ3@g00lSfS!|O$!wt7!wq4!wk$1O2!wYa=Q2NQ2w!vq&S3A!w\J=!w\$w!wQJ!wH$PQ1Q!#KF${!w9/f0fWfIO2!vl;!v,62Q!sM5S3BO4!{|+!vg$!#?W$!sd-38fV!|e-fVO2Q!|Y-fX!|J6f2Q2ZO1S3C!|E=!{~c!vk%x!wK+D!wKJw!|%-xQ2w!|%Z{Q1Ff1Q1[!{r9Q37fY!vU%3>!{^2C!wI/!s8-!{T$3>Q1`fS!|E%EeQ3Eg00m4S3FfTQ1RfTQ1S!sE'GQ2GQ3B!#4XK!w9E!vdRy!vY_2~!vY:!#3=$fXf6!#35<!#Xp$37fT!w'&7Q!v,$!z}$38Q!#7y%!ze';!zs1Q1RfWQ1SfV!vg%H!#8NB38!{N&!{k&X!{k2Z!sg7!{d/!#9-;!#8|$kO4S3I!#8wf!#Bs$!#=l%2S3J!#9/[3J!#9/T!#Ad$!uj,1F!#Ra%!#97&!#Vc0!#@o4!|H$Q1Rf[Q1SfZ!u:%K!|W'Q37f[!#9A$6O4!|aAi2D!#9G$5!s6$D!s+$!#9G%fTO1Q1`Q3G!t/%LeQ3LQ1U!#cc%SfRO2Q1PfR!#ZZ'Ug00mYS3MfRO1!s5%nnS3N!#cA'XO2!s\%Ug010=S3O!#bW'XO2S3PfRO2g011NS3QQ!s5%O!#q{+!#e-&VfS!tI%SQ1RfV!#B$%O2S3!sV%!#e<0VO1!sV-`Q3RO!#e<+L!sy&T!sI-!#bQ%12fS3S!tD,WfT!sI%TQ3H!sg%S3T!t90WO1!sK,1`Q3H!t9'S3U!#404p-0!#GL0!#Qd+Q2\!#Q&3aO1S3VO2Q2fO3S3WQ!#Pm0!#BJ2!s+%!#BA$f2!#=m%5O2S3XO4f!#Bq04O2S3Yf3!#Bq+!#Pt+!|wY!#92$wQ3JO3S3Z!|@$!#LZ$!}3$2IO2S3[Q2|O3S3\!}64!tA:n!tXV!t>$33O2S3]!#;U1^Q!#Rc97O6S3_!t_F!tH?3\Q2>Q3]!t=+`!su'g013AS3a!u[P!tx98O6S3b!uyBxQ2NQ3Z!tW+cO7O6O8!#O]>!#4_4i2E4__x4!s4$Ei2F4__x5!s4$F!#OY$i2G4__p!#P'$G!{D:FQ1R!#5F$S3dQ!#OU$!|n$5f2O2f6O2S3e!sM$Gf!#MT$!s:%fQ1Of9Q1Pf4!#5y$5!#Fb$g!}b$3eS3h!#O}1!#P1BE!s+$F!#P=$!s+$Gf0Q1Ff[!#4<$iQ1PfXQ2tO2S3jfY!#O+'^O2S3k!#6z%fXf[f<f4fSO:!#6k,!#E@03Te!s&$!~aH!~^:3VO1S3lO2S3mQ3WO3!~^O1Q3YO4f4Q2l!~8b3J!#MM0!#[;'sO1S3nO2S3o!#W^5!#3JV!t%%tO2!|V$[!#3'`!~K=6O6S3p!t#E!}v,Q!}qQ3_!}VH!#?l&S3q!}V,!}XO!}P%!}B%!}:=Ff!#P5'nO!#Z&&tf3O2Q3eQ!|v/!|q%Q!|g@!|mC!|g/Q1`f[O1!#DG$jfYQ3kQ1`Q3K!|T$8f:!|TCUeQ3UeO!#41$;f0O1Q1UQ3MfS!s0&!#?Q+YO2!#=i$UQ!#?L,YO2S3r!s?$3QQ!s0%!#?G&!so$T!so4ZO2!#=j$!so0ZO2S3s!s?$3QQ!s0%!#@63XfU!#>K$UQ3?!#@$5XO1!sH,1`Q3?!#@$,0Q3MfUO1g014BfVf!#6#'Q1XfV!s\%VQ1Y!wi%!#@6,ZfW!sD%WQ1RfZQ1SfY!#AT$t!#?r&u!tU0ZO1!sY-`Q3t!#@D+v!#~J%3t!$-\-ZO2!sh&!#5{&3K!sX%fD!sT$K!sT%!#5EC!#j0+Q!#IPEn!#3J[XO2S3w!#></Q2p!#=vbZQ2>Q3w!#4F2!~{RpQ!#<~+!~JR!~D;!y='1O2!~6$!#<c$1!#d~$x!x8&Of6Q1Pf3!#eA$4!#<<$y!~N=!#e<7!#;}-`f]O2S3zQ1Pf]Q35O2Q1Sf_O1f]f`f6f4O7!~9<!z|+\fY!zI%YQ1Rf\Q1Sf[!z|%{!zR'|ei2H2H!#h6$H!~d%!zU$[!z1D!z-/=!z-[!#9<84O6!#84F!zO%35O2S3!#c6&O7S3~!zIa}!#^t/!zIZ!#SAF!#Gc'40!|P$O6S41!zyP!zs8Of!xc$1!v8$O2S4!zs$35f1!#5M&!#l}%43f5!zb-S44!ze@!z_-Pf]Q1Rf`!zS&O2S45O2S4!$+r$Xf]O2!zg+6!#9z<|e!z6,!$'y,211000!s'$!zBo!y-co!y-9!wyf!wh&n!wh$!wLO[!$8X%^Q1Sf]!wO%7!s,%!#J=$Xf[O2!sM$f^O1f4f:!wV?veO4i2I2H!$$W$I!#>Z1!#=_+[O2!#<\$!#=_/[O2S49!s?$3QQ!s0%!#>N'!sc,\O2!#<c$!sc0\O2S4:!#fl$QQ!s0%!zn%3uQ3v!#=\$!sk,]O2fWO2g015ZS4;!vg'!s/'1O!$=C4`!$<>$!{g$1!#<f$PfZ!#7t$0O2S4<!t}%!ul$1!s-&!tP%|!#={/\O1!#6X,`Q3{!#?R+S4=!$>m$!tY@b!tY0!uq$>Q1Pf\Q!tS3!sn7!$Sm&2f0O4!sz+c!sz-2f]!tn%!}]$2!$6t$!s},Q!#B8'3zQ46!#B'3`O1!sg-`Q45O!$AC2!t[44!t[0e!t[-4f_!sr%_Q1R!sN$!#DV'!sl45f1!sl-f!sl-5f`!sl%!{W$5!$8f$O!#DS0dfa!sJ%aQ1RfdQ1Sfc!w[%!#Da6dO1!sV-`Q4!#Da0!th27!$^k$!th&h!th-8fc!sl%cQ1Rf8!#>=$O2Q1JQ1C!sX+jO2!s5$!s|1:f6!$\c$!w_$0f1!sV+iO2S4@fa!$\9%!sZ-9f5O4Q4@O3fQf:f6f0!$IP-hQ1Sfg!u:$:O!#@=&:f6O2!u'$2!sP,iQ1Sfh!v>%A!$Y;$!s>$;f7O2fi!vz2jfg!u\%gQ1RfjQ1Sfi!sb%B!vz6jO1!sV-`Q4B!vz1FQ4Bf<O2fPf=f9f3O3S4C!ti,=!$X2$`fkO!$Fp/kQ1Sfj!tE%DO1S4E!$[t$S4F!sc,>!uo%`fl!sO%G!sf,lQ1S!sz%S4HO1S4If>O2S4J!ua0m!ws%PfjQ1RfmQ1S!sq'K!ua6mO1!sV-`Q4KO1S4L!ud'S4M!$%u&f?!w+%!sZ$O2S4N!#K3/nfk!sm%kQ1RfnQ1S!sN'O!ss%S4P!tH0nO1!sY-`Q4OO1S4Q!sS'R!#XqG!#<1,!#X;/!#mC$Yf4!$#A,4S!$5`-!#m^%!#XP`Z!#m[,6O2S4T!#cF}4T!#BV1UQ!#WS/!#W1S!#K4[!#VX/S4V!#V[7Q3d!#K9$!#6E%2!$j9$Q1Of7Q!#J}R!#VA/S4W!#K-$rfo!yW%oQ1RfDf@!|\%X!$Y~$qO1fofrf7f;O8!#>u:S4Y!z#e2k!z#/!y|3!sI$4S!sI/O4S4Z!#jue4T!#tq,5!|}%[O3S4\!#Ct/S4]!#^jZp!#L9F4!#k}&!zL\40Q3_!#Jb$^!zOe_!zO:!#A`%`Q1Of5Q1Pf2Q1Rf3f4O2S4a!#=#&43f7!#Jw/b!z_Uc!#F`$o!#7`%r!zN&O2S4dO1S4eO2Q1FfDfoO2S4ff@fD!sS$frO1f4!zoAg!#^5%I!#RO&4Lf?O2S4hQ3SQ4PQ4RQ!{<G!{9C3!{,1!s2+3Q3<!#gag!#6+b4U!#ZY0!#YeTq!#Ye`S4i!z$4F!$?r$!#5M%3f1O2f!$bV$!#Y\$2f3O2!#YRWS4j!#dk'rO1foO2Q4XfDQ4efo!yK$!#YL;S4k!yK/!#Qd8i2J1o!sV$J!sQ$;!#YG'Rf<f8O2fjO2Q4CQ!#@=$4GQ4JQ4Mf0Q!#>I$!z8%!$0+44_Q!{v,4dO2Q!{W'!#7CDlQ!{U2!{K0lQ!uNG!uI3!sL?i2K3Hin!s3$Ki2L2Hp!s_$L!s+$K!#N&$!$Z>/!s/&!t,%!s+$1!sL%i2M1x!sQ112M!sQ12!sw7!sL/!#Qt'!#Py+]O2S4mfW!#Py%!s0$O!#QF2^O2S4n!#j~$QQ!s0&4=f0!sK/_O2S4ofY!#Nf-4;Q19!s%$O!$fR4bO2O3S4pQ1OQ!#OY&1GQ1Rf1Q1Sf0!#57$q!$D/$4r!#Jh$i2N1k!uD$NO2i2O1f!s3$O!#F3/^f[!#=`$[Q47!#E}5^O1!sH$48!#En&s!#Q_+!t~<d!t~%t!t3&1f^!t3%^Q!tk'!tf'!sn7!$nL&!#Q_%?!#P&,S4u!sz&2!#P,,!v$$2!v$-v!$4V%!t8,!uk0b!#Pi/bQ1Sfa!s_%w!uy6bO1!sV-`Q4w!#K[+S4xf0!u494!u40g!u4%y!#Bt'!#PQ+!u4$4!u4-z!u4-!t#6!#RK%?!#Pa,S4{!t#&5fb!t#%!${d$Rf5Q!$qi'4|!t#+!v,0f!#Q@/fQ1Sfe!sW%}!v,6fO1!sV-`Q4}!v,/~!#Ra%!t~-7!%2N/j!t~$50!tJ&8fe!sr%e!t~&8Q1Sf!$7{$51!t~+g0164S52!sj$!$mX$kfjfifhf9f5Q22Q1=O1S53!t6+lO2S54fefdf1O=!#OM%4Af!$MD&Rf9Q1Sf5O1!#Ql$O!#RA&4B!#R`-Q1Sf6!sJ$j!vT2kfh!u0%hQ4D!vF6kO1!sH-E!vA'!#Q}%Df;O2fPf<f8Q!%3O7lfkO4S55!uG+oO2S56O3!sR$!w$1=!%3J&!{R$0g017JS57!%3H%55!sP,<f8O4S58O!%3W&58Q56O3f4O!vY,nO2S59fgO6O3S5:!#S%+<Q1Sf8O1O!#S-+!uC$If<O2O2S5;!#T:,Q!%35'5<!#Qs+5=!#Ao%=O2S5>Q1O!#9J$O2S5?!#RP'>Q!%0\'5@!#Qj%O2S5A!#RX/ofl!v~%lQ1RfoQ1S!sN'!#VZ%S5C!wY0oO1!sY-`Q5!#V]'S5D!#</6VQ!#L`&sfp!s_%p!zf&CQ!%']'5E!zf&S5F!s>%rO1fpfsf7f:!#<S=5G!#LpR!#L&D!#K7~2N!$8O%4\Q2O!$Ai+!#iK,!#Jbd5H!uy6!#JX0GQ4a!#4x+!#JDU5I!#AL$p!#JD%s!wz&O2S5JO1S5K!{?$fCfpO2S5L!xY&fC!sX$fs!#j1%!xH>MO4i2P1!uQ%P!#JN'Qf>O2S5NQ3SQ5CQ5DQ!xr7Q4iQ!#EI,sO1!z;$!ys$5Kfp!tK$!#EI<5O!#By%P!#BSDQ1D!sQ$Q!#EI,;Q1Sf7O1O2fkO2Q5:Q!~6%5=Q5>Q!}\$!}?%!u8%!u555HQ!w$,5JO2Q!va0!{~EPQ5M!u:/Q!vP0PQ!uXM!uS,!u~AR2H!#AT$R!s+$!#EFH3!#DsB!s+$O!#EAG3QQ!#D@>!#D%$!x~%1O1f\!#4;$\Q1`Q4qO1S5!#`N$!#B6'!tI%Q!#C46!#Bu&!sr'!#Bz'!sj3!s\1u!s\,2!#AH2v!#6F%!#BK&!#AL,!#A%&Q1`f4!#jY2zO!#kV,!#@R&Q1`f5O1!#@W,`Q4|!sP%Q4~f0Q!#>|&Q1`f8O1!#?%,`Q51!sP&!#<D7ifhO4S5RQ54!#<87!#jw1Q!#<3+R!sK,9f5O4S5S!#<3+S!sv$f1!#<3,kO2S5Tfd!%Hb'5SQ5TO3Q!%7]/lfkf:f6fff0!%7]?n!%2P3=O!#iY+5<!%5-%5UO!%2HE59O!%2?0!sr%!sc2!%1}%!wb%!te:o!te4>!te/@!te'V!teH6!te2!sr%!sc2!%6d6l!#n5$PfiQ4!$O>%!#>6/lO1!sH-IO!#Bi,!uN9q!uN4@O!#mh/@Q!%Ji&S5W!%6bTrO2S5X!ue2A!t11AQ!%Ia'5Y!%6e<Q!#G;/qfpfofnf?f;Q53Q5Xfkfjf7!#G#'5Bf?!t3&!%G3%;!v$$oO!#rB/pQ1Sfo!s@$@!sU%5W!#A7$!w<-qfn!vr%nQ1RfqQ1Sfp!t}%Z!wJ6qO1!sV-`Q5ZO!#r915ZfAO2Q3FQ4dfB!$a&$f0!$^@&Q4d!$^A&!sC$O2O2f4fsfrfi!vg+5JQ1`!%CN$!zB'EO1fs!uT1tQ1Sfs!sK%`!%F;%5[!w@,DQ!%K$&O1ftO2S5\!uo0ufr!u?%rQ1RfuQ1Sft!sk%]!uo6uO1!sV-`Q5]!uo4]Q1`!%FC$S5^!#Fa/vfs!sa%sQ1RfvQ1Sfu!sN%!%Ni%S5`!t<0v!ue%!sY&`Q5!%Ng'S5aQ38Q5_!#U|$5b!sX$QQ5_O!$ak3xQ1Sfw!v@$!$a#4S5c!$ak2I!sz&d!sl%fI!sy1fK!sm8eQ!$u1$JQ1SfF!uM%f!sp&g!tl'f!tl5LQ!%GT&!s}8hQ38f{!sn&i!t`&{!t`2}!sa8jf4!$l@$5k!%,X3!s%+!$Z{:_Q3lO1S5!#xC$5m!sG'bQ2dO3S5n!$OVI!#vA&6!#vA,5o!#oC7!sR&X!sR1pf3!$PJ16!$[k%6O2S5qO4S5r!$[fc!#w&$!#n@'S5s!$Bie!#pc%rO2S5t!t$+u!t$`!$pQ$!$NZ+5v!suC!$u@-!#y=m\!#y=05wQ3b!#qo_cO7O6S5x!$Pv&!#N9YFi2S4__x6!s4$S!s+$@!{c:FQ3dQ4aO2S5y!s4$x!yk%!%AV%f4O2S5{!$ww%3O2S5|!#4K&Rf7f8!#z&$!%bB+f5f6!#4]$6Q1Rf5f!#bc$!#rd,5}!}Z/!s+8!#OX<!$[a$S!s+$@!#KY${Q1R!#3O%NQ!%O~&!#34%~!$|f&60fN!$kO%N!sB%61Q1Sf}O1f{f~f8f<f\fpfEO<!#L5$i2T!$kM$!$;-$T!#L?-!s+$!w[%!$ke$Ti2U!sT%!wk%UQ5`eQ5bQ!#6X15dQ5eQ5gQ5hQ5iQ5jQ!#4F&!wd:!#4L95lO2Q2e!#4-N!#3@&3Q5q!#t517!#4W27!#|q0!#4B&7!#3{%7O2O4!$h]drQ2>Q4!$\1K!#}ZD!$i=%JO2S62!$h3&4O2S63O3Q2>Q!#40'!#4,e6!#X|&S64!sudNQ6!%:Y&S65!#4Zv!$$t%[Q2x!v&%!$v_,!$MS89O6S66!$L#\!s|9:!$NQB3JQ2N!x?'r!$wp/!$_g,!#5oZ!#5g$i2V4__x7!s4$V!#5u%B!$j?=!s%$43!#5L%5f6O2S67!%tk$FQ1Q!s0%P!s0+!#5v+4!#5v%!%mr$f=!#5o'7!$`X$O!$`ZG!#5lNV!#5r$!s+$!$`r&RQ37f~!#5N%8Q3>O2f{O2Q60!#61$}O1f~Q61!#6E%~!s:&!#6E%f{Q3>f;!#5x'>!#5x$!#5nF!#5d&aeS69!#[H/1!#Hk&EQ!%jy&O1fuO2S6:Q3SQ5`Q5a!#6AOQ!#6;C!#CI/cO3S6;!$kyP2Q5p!#C4,5of3Q!#BXe!%E</3Q2IO1O2S6<Q4[O3S6!%6=0S6>!#3#B!#B>D!#Ai}!$uPH6=!uE+!#76-!#A1d!~@%!~2&!#A%:1Rf4f3O2f0O2S6@Q5zQ5{Q5|Q1Of:Q1Pf5Q1Rf8!#@J'!#@Ap!}G$61!}=+fNQ5~Q3>!#?v?!||O`eQ!||1!#e$@2!#c`&!#g['5YfqO2Q1}Q1~f0Q20Q21f?O1!#gB5!tJ&!#fo/!%4m%!%Z$,!%wH$6AeQ6AQ3FQ5Efs!#Ug%1!#Ug'!#q,%Q37!sC$O2O2f5ftfsfj!#Ug$5[Q5\!#UO$5^Q6:Q1O!#3-$!#T#'_Q1`!#Q0$!#S|/wft!#Ej$tQ1RfwQ1Sfv!t`%!#s_&6!#s_0w!#V#$!sY&`Q6!#s_+6DQ38Q6!#WY$S6E!u[&6B!#R64yQ1Sfx!#R6:6F!#S|2J!sz&!$K0$QfJ!#RB1L!sm8H!#S|%KQ1Sf!%27$6!#Tn%6J!tl'I!tl5MQ!%rw&!s}8KQ38f!$#G$S6L!t`&|!sm/68!sZ3M!#73<!#7003mQ!#SES5!#Rq,6N!#SE@!sR0O!%/kP!#RVD!#5r[5wQ!%-A/!#5E&!#5A]!#5;65y!#?s%!xz$P!{=&67f3O2!#@/+!$BM$Q3g!#N[-6Q!#54W!#NI%|!#NI+OQ1S!%vU%!yY%R!#NI%!#ND%O!s=&SQ1Sf~O1f|p+01@f8fqfFO9!uv$!#5KN6CeQ6EQ!|c26GQ6HQ6JQ6KQ6LQ!z_-!#>oG3m!#M|K5rf2Q5o!zK/!#N0+p!#>ac6<!$g\8!sr:!#KZD!#K,[!#=vB!#I7-6<!#I70!#JjZ!#?6?y!#L=066!%'0c!#?'0B!#J7@Ff3f!%]w&Q!#XJ%!s0+!%'=%5Q1Rf6!$``+!#J>&4f5!%5b$f;O!%'[a!#?L/!s+$G!}J3!|o$!|}&!}M&!}J'!#?z%S!#?z$|O2S6T!sP&!s\%6Rf|!}p%!s6%2GO2f;f]!}d$!#@1T6DeS6U!#J/8FQ!&2b&O1fv!#=`$6CQ6D!~>PQ!~8D!#IsT6O!~=-6N!#9MP!#I,D!#HA\_Q!#Gl7!#9Mq6@Q6P!$[|$!%$3&6!#Q|'!#9/]6TQ6R!#F~%!#8XjU!#F}Pi2W4FSZ'!s4$W!s`$!$,;EX3SF'!sS$Xi2Y2_H!s2$Y!$,B>!t;%Z3IN!%{C$Z!sY$!$,{~!$,{=!uT;!$O+B!sFai2[3SHM!uu$[i2\3S!$xv%\i2]3SH1!s3$]i2^3FSZ!s3$^i2_3SPW!s3$_i2`3SPR!s3$`i2a2R!sY%a!sE%!s>'b2S!{2%bi2c2S!$PG$c!wcEd2R!$+\$di2e2R!$/%$e!wbHa!sL+1!sL9i2f2R!s2%f!sR?!tX%g3INF!s3$g!sY$<i2h2LU!s2$hi2i3SP!sr%ii2j2L!#]`$ji2k3FR!#:\$ki2l4ART!%0g$!&P\$6i2m3us!$SU$m!s+$Ni2n2Fr!s2$ni2o2m!sW%oi2p3Σ!s3%pi2q2Σ!s2$qo").
Qed.

End Kit.

Definition zal (k x r : Z) : Prop := (x mod k = r)%Z.
Lemma zal_ex : forall k x r : Z, (0 < k)%Z -> (x mod k = r)%Z -> exists q, x = (k * q + r)%Z.
Proof. intros k x r Hk H. exists (x / k)%Z. rewrite <- H. apply Z.div_mod. lia. Qed.
Ltac zlit x := lazymatch x with Zpos _ => idtac | Z0 => idtac | Zneg _ => idtac end.
Ltac zget_mod t :=
  lazymatch type of t with
  | (?x mod ?k = ?r)%Z => let H' := fresh "Hzm" in pose proof t as H'
  | ?A /\ ?B => first [ zget_mod constr:(proj1 t) | zget_mod constr:(proj2 t) ]
  end.
Ltac zhide :=
  repeat match goal with
  | H : context [(?x mod ?k)%Z] |- _ => zlit x; zlit k; let v := eval cbv in (x mod k)%Z in change (x mod k)%Z with v in H
  end;
  repeat match goal with
  | H : (?x mod ?k = ?r)%Z |- _ =>
      let q := fresh "zq" in let Hq := fresh "Hzq" in
      destruct (zal_ex k x r (eq_refl : (0 < k)%Z) H) as [q Hq]; change (zal k x r) in H
  | H : context [(?x mod ?k = ?r)%Z] |- _ =>
      lazymatch type of H with (_ mod _ = _)%Z => fail | _ => idtac end;
      (try zget_mod H); change (x mod k = r)%Z with (zal k x r) in H
  end;
  repeat match goal with
  | H : context [(2 ^ ?k)%Z] |- _ => let T := type of H in zify_arith_prop T;
      let v := eval cbv in (2 ^ k)%Z in lazymatch v with Zpos _ => change (2 ^ k)%Z with v in H end
  end.

Ltac to_cps RT AF W c Hc Σ MST :=
  lazymatch type of W with evt asegs _ ?X =>
    let W' := fresh "W'" in
    assert (W' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W);
    clear W; apply (cps_realizes asegs _ _ _ c (asta_evt' RT AF Σ _ _ _ MST W') Hc); clear W' end.
