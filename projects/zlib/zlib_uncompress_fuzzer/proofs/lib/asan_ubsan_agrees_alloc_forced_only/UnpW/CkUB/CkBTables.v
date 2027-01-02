(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr Image.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.cks Require Import CkTables.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.CkUB Require Import CkBImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_CkBTables () := KReplay.lz_vm "##KZI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib3Mem7mem_invC:!t5x4UnpW4CkUB6CkBImg5asegs!uK~3Mem;ro_bytes_at!uO~!uO%9CkBTables7ACRCTAB!uT~3Arr4u32s!uM~!uM32zw!uH{cks8Ck!t5%9crc_tableK!{{;4list01I46Stdlib9micromega:ZM!s1';ZArith!tt$00I!srA0K!sr56VarMap1!t8$!~e<Z00I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr01!#6==Z!t:F3Op203!sk@!#6]G1K!v4A1!vs<8B!ue&C!z&@CZ!sT$Checker_sound!tB25Logic2eq!yd/!t\3bool!#9k-!sF8!sf3!t$,0!ttA=!tt0C!zt<4findC5!sE&6!|V%6BinInt1Z2leC!tO78eq_ind_r!uU<3nat00!sc23Nat3mulK!s\@2!sEA1C!sE;6length!uD<3ad!ua=6of_nat!sc=pow!{lE3!sIE7!#7m~!#7m19zw_!v3&!#:>~rr;u32s!t9~!t9&5Image@!#>%'b!}5%!t@~!t@%:!t@,!x+~!x+36ABRAID!#<w~!#<w&Acrc_braid!#<}$_0!tD~!tD=1!tD~!tD=2!tD~!tD=3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ACRCTAB   : Z := 0x22da0.
Definition ABRAID    : Z := 0x232a0.
Definition AX2N      : Z := 0x228c0.
Definition AADLMAGIC : Z := 0x10318.

(* [comment removed for export] *)
Definition zw (l : list Z) : list word := map (Z_to_bv 64) l.
Lemma zw_length : forall l, length (zw l) = length l.
Proof. intros. unfold zw. apply length_map. Qed.

Lemma zw_nth : forall l i, (i < length l)%nat -> nth_error (zw l) i = Some (Z_to_bv 64 (nth i l 0)).
Proof.
  intros l i Hi. unfold zw. rewrite nth_error_map.
  rewrite (nth_error_nth' l 0 Hi). reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section WithSegs.
Variable segs : list Segment.

Lemma u32ro_read : forall m A ws (i : Z) w a,
  bytes_at segs m A (u32s ws) -> nth_error ws (Z.to_nat i) = Some w -> (0 <= i)%Z -> a = wa (A + 4 * i) ->
  ov_read_bytes segs m a 4 = Some (le4 w).
Proof.
  intros m A ws i w a Hb Hn Hi ->.
  destruct (u32s_split _ _ _ Hn) as (pre & post & E & Hlen & Eu & Hlu).
  replace (4 * i)%Z with (Z.of_nat (4 * Z.to_nat i))%Z by lia.
  rewrite (bytes_at_ov_read segs m A (u32s ws) (4 * Z.to_nat i) 4 Hb).
  2:{ rewrite Eu, !length_app, length_le4, Hlu. lia. }
  rewrite Eu, skipn_app, skipn_all2, Hlu, Nat.sub_diag by lia. rewrite skipn_O, app_nil_l.
  rewrite firstn_app, firstn_all2 by (rewrite length_le4; lia).
  rewrite length_le4, Nat.sub_diag, firstn_O, app_nil_r. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma zw_read : forall m A l (i : Z) a,
  bytes_at segs m A (u32s (zw l)) -> 0 <= i < Z.of_nat (length l) -> a = wa (A + 4 * i) ->
  ov_read_bytes segs m a 4 = Some (le4 (Z_to_bv 64 (nth (Z.to_nat i) l 0))).
Proof.
  intros m A l i a Hb Hi Ha.
  apply (u32ro_read m A (zw l) i (Z_to_bv 64 (nth (Z.to_nat i) l 0)) a Hb); [apply zw_nth; lia | lia | exact Ha].
Qed.
End WithSegs.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma crc_table_bytesA : forall m, mem_inv asegs m -> bytes_at asegs m ACRCTAB (u32s (zw crc_table)).
Proof.
  ltac2:(KReplay.run1z (kr_t_CkBTables ()) [] "##4{p%1p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14!s/'5O1S16O1S17g002;Q10Q11Q!sG%S18O1pB1000g002]g004DS19f0O2g0062Q19f1g007]S1:g009Pg00;4S1;g00<bS1<!sm%=f0g00>PS1>g00?0S1?O1g00?\S1@Q!s3&@<S1Ag00@ZS1B!s8$A8S1CQ!s3'VS1Dg00B:S1E!s;'BeS1Fg00CDS1GQ1Gg00CdS1Hg00DDS1IQ1Bg00DoS1J!s1%ERS1K!u4$F0S1LQ!s>'FWS1M!vS5G5S1N!s4$NQ!s/6!ve&!s$;S1OO2S1PO4g00GZS1QO7g00H:Q!u8&Q1HO2S1Rg00H\f0f2g00INg00IhS1Sg00JHS1TO2S1Ug00JhS1VQ!s>$KBf0f2O2Q1TO3dg00KnQ1BQ1Kf1O3O4S1Wi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00LMS1XQ1KQ1OO2f0i237__arith!sI$3Q!sD&:O2eg00LiS1Yg00MGS1Zg00MfS1[g00N=S1\Q!s%'g00N\!v-,]g00O;S1^Q17Q1;Q!y7$2S1_O2Q1ZQ1Xg00O[S1`Q!yf$P8S1af0O1!wx$PXQ!wj&!{-$S1b!s6$5!si%cO2i241npB0124Q1Y!sw$^!v5$<O2S1d!t0%Q!t'$Q1aQ1[Q1]f0O2O1O2Q1cO2!sb'>!zR$Q!zZ&Q1A!wt&!zK%Q1D!x/,FQ!z7$Q1HQ!z,'Q5!tC$P!ys%Q!yn35!y7/eO2O3Q1Lg00QX!sT$!sZ%bO2Q16O3O4Q1QO7Q1RQ1W!x:%!x-%!w}%!uF'OQ1e!u:&f0!wu-!sA%!ua&Q1dO2O1S1f!sQ&e!v,-!s:-_g00R!wb&6!va$8Q1=!wI$T0!w|+1O6g00U[Q19Q1=!sj$UQ!z^'WM!s=$:Q1=O3!zc%O4O8i252MI!w+$5i261m!s1$6o").
Qed.

Lemma braid_table_bytesA_0 : forall m, mem_inv asegs m -> bytes_at asegs m ABRAID (u32s (zw crc_braid_table_0)).
Proof.
  ltac2:(KReplay.run1z (kr_t_CkBTables ()) [] "##4{p%1p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14!s/'5O1S16O1S17g002;Q10Q11Q!sG%S18O1pB1000g002]g004DS19f0O2g0062Q19f1g00Y9S1:g009Pg00;4S1;g00ZkS1<!sm%=f0g00>PS1>g00?0S1?O1g00?\S1@Q!s3&@<S1Ag00@ZS1B!s8$A8S1CQ!s3'VS1Dg00B:S1E!s;'BeS1Fg00CDS1GQ1Gg00CdS1Hg00DDS1IQ1Bg00DoS1J!s1%ERS1K!u4$F0S1LQ!s>'FWS1M!vS5G5S1N!s4$!s+/!s/%N!vD&!s$=S1OO2S1PO4g00GZS1QO7g00H:Q!u8&Q1HO2S1Rg00H\f0f2g00INg00IhS1Sg00JHS1TO2S1Ug00JhS1VQ!s>$KBf0f2O2Q1TO3dg00KnQ1BQ1Kf1O3O4S1Wi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00LMS1XQ1KQ1OO2f0i237__arith!sI$3Q!sD&:O2eg00LiS1Yg00MGS1Zg00MfS1[g00N=S1\Q!s%'g00N\!v-,]g00O;S1^Q17Q1;Q!y7$2S1_O2Q1ZQ1Xg00O[S1`Q!yf$P8S1af0O1!wx$PXQ!wj&!{-$S1b!s6$5!si%cO2i241npB0124Q1Y!sw$^!v5$<O2S1d!t0%Q!t'$Q1aQ1[Q1]f0O2O1O2Q1cO2!sb'>!zR$Q!zZ&Q1A!wt&!zK%Q1D!x/,FQ!z7$Q1HQ!z,'Q5!tC$P!ys%Q!yn35!y7/eO2O3Q1Lg00QX!sT$!sZ%bO2Q16O3O4Q1QO7Q1RQ1W!x:%!x-%!w}%!uF'OQ1e!u:&f0!wu-!sA%!ua&Q1dO2O1S1f!sQ&e!v,-!s:-_g00R!wb&6!va$8Q1=!wI$T0!w|+1O6g00U[Q19Q1=!sj$UQ!z^'WM!s=$:Q1=O3!zc%O4O8i252MI!w+$5i261m!s1$6o").
Qed.
Lemma braid_table_bytesA_1 : forall m, mem_inv asegs m -> bytes_at asegs m (ABRAID + 1024) (u32s (zw crc_braid_table_1)).
Proof.
  ltac2:(KReplay.run1z (kr_t_CkBTables ()) [] "##5Gp%1p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14!s/'5O1S16O1S17g002;Q10Q11Q!sG%S18O1pB1000g002]g004DS19f0O2g0062Q19f1g00O[S1:g00Y9g00FWS1;!tN15!t=%!sz%<O2S1=g009Pg00;4S1>g00\aS1?!sG%@f0g00>PS1Ag00?0S1BO1g00?\S1CQ!s3&@<S1Dg00@ZS1E!s8$A8S1FQ!s3'VS1Gg00B:S1H!s;'BeS1Ig00CDS1JQ1Jg00CdS1Kg00DDS1LQ1Eg00DoS1M!s1%ERS1N!ub$F0S1Og00Q5S1PQ1EQ!sI$Q!u_32g00G5S1Q!s4$!s+/!s/%Q!vx&!s$=S1RO2!t+'!vI$SO3S1TO4g00GZS1UO7g00H:Q!uN&Q1KO2S1Vg00H\f0f2g00INg00IhS1Wg00JHS1XO2S1Yg00JhS1ZQ!s>$KBf0f2O2Q1XO3dg00Kn!tC$Nf1O3O4S1[i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00LMS1\Q1NQ1:Q1R!u7&]O2f0i237__arith!sT$3Q!sO&=O2eg00LiS1^g00MGS1_g00MfS1`g00N=S1aQ!s%'g00N\!vI,bg00O;S1cQ17Q1>Q!yX$2S1dO2Q1_!t0$:Q!z&$P8S1ef0O1!x<$PX!x$'!{x$S1f!s6$5!sd%gO2i241npB0124Q1^!sr$c!v;$?O2S1h!t'/Q1eQ1`Q1bf0O2O1O2Q1gO2!sb'A!zn$Q!zv&Q1D!wz&!zg%Q1G!x5,IQ!zS$Q1KQ!zI$Q!z#&TQ1SO3Q!z=%X!z:-fO2Q16O3O4Q1UO7Q1VQ1[!wr%!wf%!w]%!tx']!wU$!tl$f0!wJ-!sA%!u;&Q1hO2O1S1i!sQ&e!u_-!s:-dg00R;!w7%6!v;$8Q1@!v{$T0!wQ+1O6g00U[Q19Q1@!sj$YQ!z>'WM!s=$=Q1@O3!zC%O4O8i252MI!v^$5i261m!s1$6o").
Qed.
Lemma braid_table_bytesA_2 : forall m, mem_inv asegs m -> bytes_at asegs m (ABRAID + 2048) (u32s (zw crc_braid_table_2)).
Proof.
  ltac2:(KReplay.run1z (kr_t_CkBTables ()) [] "##5\p%1p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14!s/'5O1S16O1S17g002;Q10Q11Q!sG%S18O1pB1000g002]g004DS19f0O2g0062Q19f1g00O[S1:g00Y9g00FWS1;!tN2Q15!t@%O1S1<!s,%=O2S1>g009Pg00;4S1?g00^WS1@!sG%Af0g00>PS1Bg00?0S1CO1g00?\S1DQ!s3&@<S1Eg00@ZS1F!s8$A8S1GQ!s3'VS1Hg00B:S1I!s;'BeS1Jg00CDS1KQ1Kg00CdS1Lg00DDS1MQ1Fg00DoS1N!s1%ERS1O!uj$F0S1Pg00Q5S1QQ1FQ!sI$Q!ug4g00G5S1R!s4$!s+/!s/%R!w$&!s$=S1SO2!t+'=O2O3S1TO4g00GZS1UO7g00H:Q!uK&Q1LO2S1Vg00H\f0f2g00INg00IhS1Wg00JHS1XO2S1Yg00JhS1ZQ!s>$KBf0f2O2Q1XO3dg00Kn!t@$Of1O3O4S1[i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00LMS1\Q1OQ1:Q1S!u4$S1]O2f0i237__arith!sT$3Q!sO&>O2eg00LiS1^g00MGS1_g00MfS1`g00N=S1aQ!s%'g00N\!vF,bg00O;S1cQ17Q1?Q!yU$2S1dO2Q1_!t0$:Q!z#$P8S1ef0O1!x9$PX!w}'!{}$S1f!s6$5!sd%gO2i241npB0124Q1^!sr$c!v;$@O2S1h!t'/Q1eQ1`Q1bf0O2O1O2Q1gO2!sb'B!zk$Q!zs&Q1E!wz&!zd%Q1H!x5,JQ!zP$Q1LQ!zF$Q!y|&T!z#-<O1S1iO2O3Q!zJ%X!zG-fO2Q16O3O4Q1UO7Q1VQ1[!x&%!wv%!wm%!u0']Q1i!t|&f0!wZ-!sA%!uK&Q1hO2O1S1j!sQ&e!uo-!s:-dg00R;!wG%6!vK$8Q1A!w3$T0!wa+1O6g00U[Q19Q1A!sj$YQ!zN'WM!s=$>Q1AO3!zS%O4O8i252MI!vn$5i261m!s1$6o").
Qed.
Lemma braid_table_bytesA_3 : forall m, mem_inv asegs m -> bytes_at asegs m (ABRAID + 3072) (u32s (zw crc_braid_table_3)).
Proof.
  ltac2:(KReplay.run1z (kr_t_CkBTables ()) [] "##63p%1p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14!s/'5O1S16O1S17g002;Q10Q11Q!sG%S18O1pB1000g002]g004DS19f0O2g0062Q19f1g00O[S1:g00Y9g00FWS1;Q!tQ4!t]2G5S1<Q!t`'!s$5S1=O2S1>g009Pg00;4S1?g00`MS1@!sG%Af0g00>PS1Bg00?0S1CO1g00?\S1DQ!s3&@<S1Eg00@ZS1F!s8$A8S1GQ!s3'VS1Hg00B:S1I!s;'BeS1Jg00CDS1KQ1Kg00CdS1Lg00DDS1MQ1Fg00DoS1N!s1%ERS1O!v2$F0S1Pg00Q5S1QQ1FQ!sI$Q!v/6<!s+4!s/%<!wC&!s$=S1RO2!t#'=O2O3S1SO4g00GZS1TO7g00H:Q!uF&Q1LO2S1Ug00H\f0f2g00INg00IhS1Vg00JHS1WO2S1Xg00JhS1YQ!s>$KBf0f2O2Q1WO3dg00Kn!t@$Of1O3O4S1Zi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00LMS1[Q1OQ1:Q1R!u4$S1\O2f0i237__arith!sT$3Q!sO&>O2eg00LiS1]g00MGS1^g00MfS1_g00N=S1`Q!s%'g00N\!vF,ag00O;S1bQ17Q1?Q!yP$2S1cO2Q1^!t0$:Q!yz$P8S1df0O1!x4$PX!wx'!z^$S1e!s6$5!sd%fO2i241npB0124Q1]!sr$b!v;$@O2S1g!t'/Q1dQ1_Q1af0O2O1O2Q1fO2!sb'B!zf$Q!zn&Q1E!wz&!z_%Q1H!x5,JQ!zK$Q1LQ!zA$Q!yw&S!yz:5!yH/hO2O3Q!zY%X!zV-eO2Q16O3O4Q1TO7Q1UQ1Z!x>%!x2%!x%%!uD'\Q1h!u8&f0!wn-!sA%!u_&Q1gO2O1S1i!sQ&e!v'-!s:-cg00R;!w[%6!v_$8Q1A!wG$T0!wu+1O6g00U[Q19Q1A!sj$XQ!zb'WM!s=$>Q1AO3!zg%O4O8i252MI!w&$5i261m!s1$6o").
Qed.


Lemma adl_magic_bytesA : forall m, mem_inv asegs m -> bytes_at asegs m AADLMAGIC (le8 (Z_to_bv 64 AMAGIC)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI | unfold AADLMAGIC; lia | unfold AADLMAGIC; cbn; lia |].
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma ctab_read : forall m i a, mem_inv asegs m -> 0 <= i < 256 -> a = wa (ACRCTAB + 4 * i) ->
  ov_read_bytes asegs m a 4 = Some (le4 (Z_to_bv 64 (ctab i))).
Proof.
  intros m i a MI Hi Ha. unfold ctab.
  apply (zw_read asegs m ACRCTAB crc_table i a (crc_table_bytesA m MI)); [rewrite crc_table_length; lia | exact Ha].
Qed.

(* [comment removed for export] *)
Lemma btab_read : forall m k i a, mem_inv asegs m -> 0 <= k < 4 -> 0 <= i < 256 -> a = wa (ABRAID + 1024 * k + 4 * i) ->
  ov_read_bytes asegs m a 4 = Some (le4 (Z_to_bv 64 (btab k i))).
Proof.
  intros m k i a MI Hk Hi Ha. unfold btab.
  assert (K : k = 0 \/ k = 1 \/ k = 2 \/ k = 3) by lia.
  destruct K as [-> | [-> | [-> | ->]]]; cbn [Z.to_nat Pos.to_nat Pos.iter_op Nat.add nth crc_braid_table].
  - apply (zw_read asegs m ABRAID crc_braid_table_0 i a (braid_table_bytesA_0 m MI)); [change (length crc_braid_table_0) with 256%nat; lia|].
    rewrite Ha. apply f_equal. lia.
  - apply (zw_read asegs m (ABRAID + 1024) crc_braid_table_1 i a (braid_table_bytesA_1 m MI)); [change (length crc_braid_table_1) with 256%nat; lia|].
    rewrite Ha. apply f_equal. lia.
  - apply (zw_read asegs m (ABRAID + 2048) crc_braid_table_2 i a (braid_table_bytesA_2 m MI)); [change (length crc_braid_table_2) with 256%nat; lia|].
    rewrite Ha. apply f_equal. lia.
  - apply (zw_read asegs m (ABRAID + 3072) crc_braid_table_3 i a (braid_table_bytesA_3 m MI)); [change (length crc_braid_table_3) with 256%nat; lia|].
    rewrite Ha. apply f_equal. lia.
Qed.


(* [comment removed for export] *)
Lemma adl_magic_read : forall m a, mem_inv asegs m -> a = wa AADLMAGIC ->
  ov_read_bytes asegs m a 8 = Some (le8 (Z_to_bv 64 AMAGIC)).
Proof.
  intros m a MI ->. pose proof (adl_magic_bytesA m MI) as B.
  pose proof (bytes_at_ov_read asegs m AADLMAGIC _ 0 8 B ltac:(cbn; lia)) as R.
  rewrite Z.add_0_r in R. exact R.
Qed.

(* [comment removed for export] *)
Lemma forallb_u32_nth : forall (l : list Z) i,
  forallb (fun z => (0 <=? z) && (z <? 2^32)) l = true -> 0 <= nth i l 0 < 2^32.
Proof.
  intros l i C. destruct (Nat.lt_ge_cases i (length l)) as [L|L].
  - rewrite forallb_forall in C. specialize (C _ (nth_In l 0 L)).
    apply andb_prop in C as [A B]. apply Z.leb_le in A. apply Z.ltb_lt in B. lia.
  - rewrite nth_overflow by exact L. lia.
Qed.

Lemma ctab_range : forall i, 0 <= ctab i < 2^32.
Proof. intros i. unfold ctab. apply forallb_u32_nth. vm_compute. reflexivity. Qed.

Lemma x2n_range : forall i, 0 <= x2n i < 2^32.
Proof. intros i. unfold x2n. apply forallb_u32_nth. vm_compute. reflexivity. Qed.

Lemma btab_range : forall k i, 0 <= btab k i < 2^32.
Proof.
  intros k i. unfold btab.
  assert (C : forallb (fun l => forallb (fun z => (0 <=? z) && (z <? 2^32)) l) crc_braid_table = true) by (vm_compute; reflexivity).
  destruct (Nat.lt_ge_cases (Z.to_nat k) (length crc_braid_table)) as [Lk|Lk].
  - rewrite forallb_forall in C. apply forallb_u32_nth. apply C. apply nth_In. exact Lk.
  - rewrite (nth_overflow crc_braid_table [] Lk). destruct (Z.to_nat i); cbn; lia.
Qed.
