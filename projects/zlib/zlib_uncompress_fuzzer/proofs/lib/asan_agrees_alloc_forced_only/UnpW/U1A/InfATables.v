(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr Image.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel Require Import ZIface InflateState Inftrees.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.U2A Require Import U2AArr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_InfATables () := KReplay.lz_vm "##Y<I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invC:!t/r4UnpW5AsanW4AImg5asegs!u>|;ro_bytes_at!w}>Z!wXI1!tvyArr4u32s!w3y3U1A:InfATables2zw!t6t5zspec6zmodel<InflateState8lenfix_lK!{2;4list01I46Stdlib9micromega:ZM!s1';ZArith!tz$00I!srA0K!sr56VarMap1!t8$!xu>0I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr01!|M@!t:E3Op203K!uIA1!v0<8B!tz&C!y?@CZ!sT$Checker_sound!tB25Logic2eq!xy/!t\3bool!#87-!sF8!sf3!t$,0!ttA=!tt0C!z1<4findC5!sE&6!{k%6BinInt1Z2leC!tO78eq_ind_r!uU<3nat00!sc23Nat3mu!}`=!s\$2!sEA1C!sE;6length!uD<3ad!ua=6of_nat!sc=pow!{%E3!sIE7!#7&~!#7&'9zw_!v,&!#9Gz;u32s!t3~b5Image@!#<N'b!|{%!t:~:!t:,!}/83and00!|=>tC;!xK~!xK'7CANSEC1:!#;A%nth!{{,5Lists7ListDef3n!{w>6to!{Z$!#=C~l6ZIface7arr_get!#>X~!#>X9aC4ELinuxProcessSemantics?!s<2>Riscv!sE+=ov_read!y%%C!#I+?7Z_to_bv!#3F<!#5N>!#H<&1!#@RA2!v\~!v\37code_op!#8O76!#8O$!#4y~!#4y'<!tW$!wO$op!|n~!|n5<!yW&!xn%!ub~!ub+6zw_nth!#E5?2!#DQE8!sJF5!#:JD2!#BRH5!{?D!u&G3!{C~!{C39!yj$bit!xE~!xE->!{%,!tB$!#QBz3le!#3%~!#3%28!uM$val!vc~!vc,=!vc,val".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition A_LBASE : Z := 0x246e0.  Definition A_LEXT : Z := 0x24740.
Definition A_DBASE : Z := 0x247a0.  Definition A_DEXT : Z := 0x24800.

Definition zw (l : list Z) : list word := map (Z_to_bv 64) l.
Lemma zw_length : forall l, length (zw l) = length l.
Proof. intros. unfold zw. apply length_map. Qed.

(* [comment removed for export] *)
Section WithSegs.
Variable segs : list Segment.

(* [comment removed for export] *)
Lemma u32s_read_sub : forall m A ws (i : Z) w (k len : nat),
  bytes_at segs m A (u32s ws) -> nth_error ws (Z.to_nat i) = Some w -> 0 <= i -> (k + len <= 4)%nat ->
  ov_read_bytes segs m (Z_to_bv 64 (A + 4 * i + Z.of_nat k)) len = Some (firstn len (skipn k (le4 w))).
Proof.
  intros m A ws i w k len Hb Hn Hi Hk.
  destruct (u32s_split _ _ _ Hn) as (pre & post & E & Hlen & Eu & Hlu).
  replace (A + 4 * i + Z.of_nat k) with (A + Z.of_nat (4 * Z.to_nat i + k)) by lia.
  change (Z_to_bv 64 (A + Z.of_nat (4 * Z.to_nat i + k))) with (wa (A + Z.of_nat (4 * Z.to_nat i + k))).
  rewrite (bytes_at_ov_read segs m A (u32s ws) (4 * Z.to_nat i + k) len Hb).
  2:{ rewrite Eu, !length_app, length_le4, Hlu. lia. }
  rewrite Eu. f_equal.
  rewrite skipn_app. rewrite (skipn_all2 (u32s pre)) by lia. rewrite Hlu.
  replace (4 * Z.to_nat i + k - 4 * Z.to_nat i)%nat with k by lia. rewrite app_nil_l.
  rewrite skipn_app, length_le4. replace (k - 4)%nat with 0%nat by lia. rewrite skipn_O.
  rewrite firstn_app, length_skipn, length_le4. replace (len - (4 - k))%nat with 0%nat by lia. rewrite firstn_O, app_nil_r. reflexivity.
Qed.

Lemma le4_bytes : forall c, le4 (Z_to_bv 64 c) =
  [Z_to_bv 8 (bv_unsigned (Z_to_bv 64 c)); Z_to_bv 8 (Z.shiftr (bv_unsigned (Z_to_bv 64 c)) 8);
   Z_to_bv 8 (Z.shiftr (Z.shiftr (bv_unsigned (Z_to_bv 64 c)) 8) 8); Z_to_bv 8 (Z.shiftr (Z.shiftr (Z.shiftr (bv_unsigned (Z_to_bv 64 c)) 8) 8) 8)].
Proof. intros c. reflexivity. Qed.

Lemma bv8_land : forall z, Z_to_bv 8 z = Z_to_bv 8 (Z.land z 255).
Proof.
  intros z. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2^8) with 256. rewrite Z.mod_mod by lia. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma code_read_op : forall m A ws (i c : Z),
  bytes_at segs m A (u32s ws) -> nth_error ws (Z.to_nat i) = Some (Z_to_bv 64 c) -> 0 <= i -> 0 <= c < 4294967296 ->
  ov_read_bytes segs m (Z_to_bv 64 (A + 4 * i)) 1 = Some [Z_to_bv 8 (code_op c)].
Proof.
  intros m A ws i c Hb Hn Hi Hc. pose proof (u32s_read_sub m A ws i _ 0 1 Hb Hn Hi ltac:(lia)) as R.
  rewrite Z.add_0_r in R. rewrite R, le4_bytes. cbn [firstn skipn]. rewrite unsigned_lit by lia. unfold code_op. rewrite <- bv8_land. reflexivity.
Qed.
Lemma code_read_bits : forall m A ws (i c : Z),
  bytes_at segs m A (u32s ws) -> nth_error ws (Z.to_nat i) = Some (Z_to_bv 64 c) -> 0 <= i -> 0 <= c < 4294967296 ->
  ov_read_bytes segs m (Z_to_bv 64 (A + 4 * i + 1)) 1 = Some [Z_to_bv 8 (code_bits c)].
Proof.
  intros m A ws i c Hb Hn Hi Hc. pose proof (u32s_read_sub m A ws i _ 1 1 Hb Hn Hi ltac:(lia)) as R.
  change (Z.of_nat 1) with 1 in R. rewrite R, le4_bytes. cbn [firstn skipn]. rewrite unsigned_lit by lia. unfold code_bits. rewrite <- bv8_land. reflexivity.
Qed.
Lemma code_read_val : forall m A ws (i c : Z),
  bytes_at segs m A (u32s ws) -> nth_error ws (Z.to_nat i) = Some (Z_to_bv 64 c) -> 0 <= i -> 0 <= c < 4294967296 ->
  ov_read_bytes segs m (Z_to_bv 64 (A + 4 * i + 2)) 2 = Some (le2 (Z_to_bv 64 (code_val c))).
Proof.
  intros m A ws i c Hb Hn Hi Hc. pose proof (u32s_read_sub m A ws i _ 2 2 Hb Hn Hi ltac:(lia)) as R.
  change (Z.of_nat 2) with 2 in R. rewrite R, le4_bytes. cbn [firstn skipn]. rewrite unsigned_lit by lia.
  unfold le2. assert (V : 0 <= code_val c < 65536).
  { unfold code_val. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  rewrite unsigned_lit by lia. cbn [Z_to_le_bytes]. unfold code_val.
  f_equal. f_equal; [| f_equal]; apply bv_eq; rewrite !Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 8) with 256;
    change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; rewrite !Z.shiftr_div_pow2 by lia; change (2^8) with 256; change (2^16) with 65536;
    Z.div_mod_to_equations; lia.
Qed.

(* [comment removed for export] *)
Lemma f32arr_nth : forall f n (i : Z), 0 <= i < Z.of_nat n -> nth_error (fws f n) (Z.to_nat i) = Some (Z_to_bv 64 (f i)).
Proof. intros f n i Hi. rewrite fws_nth by lia. rewrite Z2Nat.id by lia. reflexivity. Qed.
End WithSegs.

Lemma zw_nth : forall l (i : Z), 0 <= i < Z.of_nat (length l) -> nth_error (zw l) (Z.to_nat i) = Some (Z_to_bv 64 (nth (Z.to_nat i) l 0)).
Proof. intros l i Hi. unfold zw. rewrite nth_error_map. rewrite (nth_error_nth' l 0) by lia. reflexivity. Qed.

Section CANSEC1. Context {rc : runConstT}.

(* [comment removed for export] *)
Lemma lenfix_bytes : forall m, mem_inv asegs m -> bytes_at asegs m 0x24860 (u32s (zw lenfix_l)).
Proof. ltac2:(KReplay.run1z (kr_t_InfATables ()) [] "##4`p%1p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1S18g002;Q10Q11Q!sG%S19O1pB1000g002]g004>S1:f0O2g005eQ1:f1g007JS1;!tD57hS1<Q1<!s@1<!s/-4!tV%!s$=S1=g008Mg009kS1>g00;SS1?!sB%@f0g00=GS1Ag00=gS1BO1g00>SS1CQ!s3&?3S1Dg00?QS1E!s8%oS1FQ!s3&@MS1Gg00A1S1H!s;'A\S1Ig00B;S1JQ1Jg00B[S1Kg00C;S1LQ1Eg00CfS1M!s1%DIS1N!v4$DgS1OQ!s>$Q1=O2S1PO4g00ENS1QO7g00EnQ!t8&Q1KO2S1Rg00FPf0f2g00GBg00G\S1Sg00H<S1TO2S1Ug00H\S1VQ!s>$I6f0f2O2Q1TO3dg00Ib!t>$Nf1O3O4S1Wi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00JAS1XQ1N!u+$f0i237__arith!sI$3g00J]S1Yg00K;S1Zg00KZS1[g00L1S1\Q!s%'g00LP!x/,]g00LoS1^Q18Q1>Q!x'$2S1_O2Q1ZQ1Xg00MOS1`Q!xZ$MlS1af0O1!vl$NLQ!yp&!z}&b!s6$6!si%cO2i241npB0124Q1Y!sw$^!v%$?O2S1d!t0%Q!t'$Q1aQ1[Q1]f0O2O1O2Q1cO2!sb'A!yF$Q!yN&Q1D!wh&!y?%Q1G!w{,IQ!y'$Q1KQ!xy'Ni!tC$P!xg'!{t3!u%%!{=-eO2O3Q1Og00OL!sY$!s_%bO2Q17O3O4Q1QO7Q1RQ1W!x3%!x#%!wv%!uK-e!u?&f!sG%3!uf5Q1d!ug-eQ1_g00Oo!wP%6!vO$9Q1@!w7$Q^!wj+1O6g00SCQ1:Q1@!sw$UQ!z@'To!s=$=Q1@O3!zE%O4O8i252MI!vr$5i261m!s1$6o").
Qed.
Lemma distfix_bytes : forall m, mem_inv asegs m -> bytes_at asegs m 0x25260 (u32s (zw distfix_l)).
Proof. intros m MI. apply ro_bytes_at; [exact MI| lia| rewrite u32s_length, zw_length; cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.
Lemma order_bytes : forall m, mem_inv asegs m -> bytes_at asegs m 0x22840 (u16s (zw order_l)).
Proof. intros m MI. apply ro_bytes_at; [exact MI| lia| rewrite u16s_length, zw_length; cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.
Lemma lbase_bytes : forall m, mem_inv asegs m -> bytes_at asegs m A_LBASE (u16s (zw lbase_l)).
Proof. intros m MI. apply ro_bytes_at; [exact MI| unfold A_LBASE; lia| rewrite u16s_length, zw_length; unfold A_LBASE; cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.
Lemma lext_bytes : forall m, mem_inv asegs m -> bytes_at asegs m A_LEXT (u16s (zw lext_l)).
Proof. intros m MI. apply ro_bytes_at; [exact MI| unfold A_LEXT; lia| rewrite u16s_length, zw_length; unfold A_LEXT; cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.
Lemma dbase_bytes : forall m, mem_inv asegs m -> bytes_at asegs m A_DBASE (u16s (zw dbase_l)).
Proof. intros m MI. apply ro_bytes_at; [exact MI| unfold A_DBASE; lia| rewrite u16s_length, zw_length; unfold A_DBASE; cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.
Lemma dext_bytes : forall m, mem_inv asegs m -> bytes_at asegs m A_DEXT (u16s (zw dext_l)).
Proof. intros m MI. apply ro_bytes_at; [exact MI| unfold A_DEXT; lia| rewrite u16s_length, zw_length; unfold A_DEXT; cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.


(* [comment removed for export] *)
Fixpoint allb (f : Z -> bool) (i : Z) (n : nat) : bool :=
  match n with O => true | S n' => f i && allb f (i + 1) n' end.
Lemma allb_spec : forall f n i, allb f i n = true -> forall j, i <= j < i + Z.of_nat n -> f j = true.
Proof.
  intros f n. induction n as [|n IH]; intros i H j Hj; [lia|].
  cbn [allb] in H. apply andb_prop in H as [H1 H2].
  destruct (Z.eq_dec j i) as [->|Hne]; [exact H1|]. apply (IH (i + 1) H2). lia.
Qed.
Local Ltac tab_nth N := intros i Hi;
  match goal with |- ?l = ?r /\ _ =>
    pose proof (allb_spec (fun i => let c := nth (Z.to_nat i) _ 0 in (c =? arr_get _ i) && (0 <=? c) && (c <? 4294967296)) N 0
                  ltac:(vm_compute; reflexivity) i ltac:(lia)) as E end.
Lemma lenfix_nth : forall i, 0 <= i < 512 -> nth (Z.to_nat i) lenfix_l 0 = arr_get lenfix_a i /\ 0 <= arr_get lenfix_a i < 4294967296.
Proof.
  intros i Hi.
  pose proof (allb_spec (fun i => let c := nth (Z.to_nat i) lenfix_l 0 in (c =? arr_get lenfix_a i) && (0 <=? c) && (c <? 4294967296)) 512 0
                ltac:(vm_compute; reflexivity) i ltac:(lia)) as E.
  cbv zeta in E. apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2]. apply Z.eqb_eq in E1. apply Z.leb_le in E2. apply Z.ltb_lt in E3. lia.
Qed.
Lemma distfix_nth : forall i, 0 <= i < 32 -> nth (Z.to_nat i) distfix_l 0 = arr_get distfix_a i /\ 0 <= arr_get distfix_a i < 4294967296.
Proof.
  intros i Hi.
  pose proof (allb_spec (fun i => let c := nth (Z.to_nat i) distfix_l 0 in (c =? arr_get distfix_a i) && (0 <=? c) && (c <? 4294967296)) 32 0
                ltac:(vm_compute; reflexivity) i ltac:(lia)) as E.
  cbv zeta in E. apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2]. apply Z.eqb_eq in E1. apply Z.leb_le in E2. apply Z.ltb_lt in E3. lia.
Qed.

(* [comment removed for export] *)
Lemma lenfix_read_op : forall m i, mem_inv asegs m -> 0 <= i < 512 ->
  ov_read_bytes asegs m (Z_to_bv 64 (149600 + 4 * i)) 1 = Some [Z_to_bv 8 (code_op (arr_get lenfix_a i))].
Proof.
  ltac2:(KReplay.run1z (kr_t_InfATables ()) [] "##>xp%1p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1g002;S18Q10Q11Q15O1S19O1S1:O1pB1000g00?QS1;g002]g004>S1<f1O2g00VUS1=g00JAS1>g00DIS1?f1O2S1@g00W0S1Af1g007JS1B!tk-6!tW'CO1S1DO2O2S1Eg00WLf2f0O2Q!s~$H\S1FQ!tJ$YDS1G!s1&`S1Hf2!u4$;SS1IQ1?O4g00Z@S1J!sJ%[mS1Kf2O3S1LO3Q1=Q1>Q1?Q1LO2Q1AQ1LQ!t_0!s%_C!uC%!s$MS1MO2O2!u\$Q!uW$Q!uR$Q1Hf3O1Q!uH&Q!uC$Q1Kf3O3S1N!u>0N!u>&NQ!ss%!sn$8g00>SS1OQ1:O1S1PO1S1Qg00]aS1RQ1<f5g00^fS1SQ17g00MOS1T!v$5g007hS1UQ1U!s@1U!s/-4!u]EVg00_LS1W!t1$!zA$Xf4!ur%g00L1S1Yg00LPS1ZO1!x2$_iS1[Q1Pg00`KS1\Q1:Q1SQ19g00`kS1]!v4,4O3O!zF%=GS1^!uj&_O3O2O3f0!vx35!vx75O3!vu0!s>'6O3S1`!w&&`!w&&g00b^!sz07!sz,S1a!s;$FQ1QQ!w3%9!u0$7Q1TQ1VQ1WQ1Xf8!xh'YQ!uj%Q!ue$Q!u`-Q1]f0O1O2Q!uC'i201zpB0120g00J]!t7$!ty'7O3S1b!s3$!u=&f0O2S1cQ1Af0!u1&!sc%f0Q1af1O6!uh-a!u[&a!u[,c:!u4&Vg009kQ1IO1f8!ul,8!ul,g00dlf9f7!s_$ffQ1If8!sM$^g00=gS1dO1Q1OQ1d!}f$hRQ1;!#3$$eg00?oS1fQ1;!sB$i0S1gg00A1S1h!s;'A\S1ig00B;S1jQ1jg00B[S1kg00iTS1lQ!sQ&Q1iQ!sG$Q!sB$@MS1m!sB:C;S1n!#3,$CfS1o!t}$?!u7$Dgg00j!u7%3O2S1p!uY$ENS1qO7S1rQ!s|9Q!sw$Q1pg00j[Q!sz&DO2O4Q1qO7O7S1sg00kBS1tQ1jO1Q1sO8g00En!sv,kO2S1ug00FPf0f2g00GBg00G\S1vg00H<S1w!~H&vg00I6f0f!yb$wO3dg00I!xt%?f1O3O4S1xi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!yC$4!yh'!y^'D!zv%E!#8e$pB1124f0!xj%i257__arith!sq$5!zJ,8!yv$f8g00Mlg00L!v:%IO2O1O2O2eO3p-0!yI%Q!yD/Q1eQ!y3&Q1g!w<9!xm8Q1rg00kd!sB7f3O6O7Q!wK+rO8Q1uQ1x!vA%!v5%!v+%!u|%i264__p!v2%6!tx'=Q1cf!}X$@!v,/!s+$6f0Q1Af9!vP$!v=$3!v2%f0O:i271R!s5$7Q1bf1O6!t#$7i281E!s1$8f1f0O2n201100001012!s/$00i291a!sc$9i2:2Hi!sW$:i2;2MI!s2$;i2<1!s=%<i2=1m!s1$=o").
Qed.
Lemma lenfix_read_bits : forall m i, mem_inv asegs m -> 0 <= i < 512 ->
  ov_read_bytes asegs m (Z_to_bv 64 (149600 + 4 * i + 1)) 1 = Some [Z_to_bv 8 (code_bits (arr_get lenfix_a i))].
Proof.
  ltac2:(KReplay.run1z (kr_t_InfATables ()) [] "##?:p%1p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1g002;S18Q10Q11Q15O1S19O1S1:O1pB1000g00?QS1;g002]g004>S1<f1O2g00VUS1=g00JAS1>g00DIS1?f1O2S1@g00W0S1Af1g007JS1B!tk-6!tW'CO1S1DO2O2S1Eg00WLf2f0O2Q!s~$H\S1FQ!tJ$YDS1G!s1&`S1Hf2!u4$;SS1IQ1?O4g00Z@S1J!sJ%[mS1Kf2O3S1LO3Q1=Q1>Q1?Q1LO2Q1AQ1LQ!t_0!s%_C!uC%!s$MS1MO2O2!u\$Q!uW$Q!uR$Q1Hf3O1Q!uH&Q!uC$Q1Kf3O3S1N!u>0N!u>&NQ!ss%!sn$8g00>SS1OQ1:O1S1PO1S1Qg00]aS1RQ1<f5g00^fS1SQ17g00MOS1TQ1T!v'5g007hS1UQ1U!s@1U!s/-4!u`EVg00_LS1W!t1$!zD$Xf4!u$%BQ!z\$2!yb$L1S1Yg00LPS1ZO1!x?$_iS1[Q1Pg00`KS1\Q1:Q1SQ19g00lHS1]!vA,4O!sq$g00=GS1^!uw&_O3O2O3f0!w,35!w,75O3!w&0!s>'6O3S1`!w7&`!w7&g00b^!sz07!sz,S1a!s;$FQ1QQ!w@%9!u0$7Q!w6&VQ1WQ1Xf8!v%3Q1YQ!uw%Q!ur$Q!um-Q1]f0O1O2Q!uP'i201zpB0120g00J]!tD$!u-'7O3S1b!s3$!uJ&f0O2S1cQ1Af0!u>&!sc%f0Q1af1O6!uu-a!uh&a!uh,n=!uA&Vg009kQ1IO1f8!uy,8!uy,g00dlf9f7!s_$ffQ1If8!sM$^g00=gS1dO1Q1OQ1d!~$$hRQ1;!#3B$eg00?oS1fQ1;!sB$i0S1gg00A1S1h!s;'A\S1ig00B;S1jQ1jg00B[S1kg00iTS1lQ!sQ&Q1iQ!sG$Q!sB$@MS1m!sB:C;S1n!#3G$CfS1o!t}$?!u7$Dgg00j!u7%3O2S1p!uY$ENS1qO7S1rQ!s|9Q!sw$Q1pg00j[Q!sz&DO2O4Q1qO7O7S1sg00kBS1tQ1jO1Q1sO8g00En!sv,kO2S1ug00FPf0f2g00GBg00G\S1vg00H<S1w!~b&vg00I6f0f!yb$wO3dg00I!xt%?f1O3O4S1xi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!yC$4!yh'!y^'D!zv%E!#9#$pB1124f0!xj%i257__arith!sq$5!zJ,8!yv$f8g00Mlg00L!v:%IO2!{p%eO3p-0!yI%Q!yD/Q1eQ!y3&Q1g!w<9!xm8Q1rg00kd!sB7f3O6O7Q!wK+rO8Q1uQ1x!vA%!v5%!v+%!u|%i264__p!v2%6!tx'=Q1cf!}X$@!v,/!s+$6f0Q1Af9!vP$!v=$3!v2%f0O:i271R!s5$7Q1bf1O6!t#$7i281E!s1$8f1f0O2n201100001012!s/$00i291a!sc$9i2:2Hi!sW$:i2;2MI!s2$;i2<1!s=%<i2=1m!s1$=o").
Qed.
Lemma lenfix_read_val : forall m i, mem_inv asegs m -> 0 <= i < 512 ->
  ov_read_bytes asegs m (Z_to_bv 64 (149600 + 4 * i + 2)) 2 = Some (le2 (Z_to_bv 64 (code_val (arr_get lenfix_a i)))).
Proof.
  ltac2:(KReplay.run1z (kr_t_InfATables ()) [] "##>~p%1p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1g002;S18Q10Q11Q!sG%S19O1pB1000g00?QS1:g002]g004>S1;f1O2g00VUS1<g00JAS1=g00DIS1>f1O2S1?g00W0S1@f1g007JS1A!th-6!tT'BO1S1CO2O2S1Dg00WLf2f0O2Q!s~$H\S1EQ!tJ$YDS1F!s1&`S1Gf2!u1$;SS1HQ1>O4g00Z@S1I!sJ%[mS1Jf2O3S1KO3Q1<Q1=Q1>Q1KO2Q1@Q1KQ!t_0!s%_B!uC%!s$MS1LO2O2!u\$Q!uW$Q!uR$Q1Gf3O1Q!uH&Q!uC$Q1Jf3O3S1M!u>0M!u>&MQ!ss%!sn$8g00>SS1NQ19O1S1OO1S1Pg00]aS1QQ1;f5g00^fS1RQ17g00MOS1SQ1S!v'5g007hS1TQ1T!s@1T!s/-4!u`EUg00_LS1V!t1$!zA$Wf4!u$%!tB%!z\&XO2!yj$L1S1YQ1Yg00LP!sA%Z!xL$_iS1[Q1Og0101S1\Q!u;&11NS1]!vK,4O3O1O2!s&$3f0!w#35!w#75O3!v|0!s>'6O3S1^!w1&^!w1&g00b^!sz07!sz,S1_!s;$EQ1PQ!w:%9!tx%Q!w0&UQ1VQ1Wf8!u{%!un$Q1ZO4Q!uU$Q!uP'Q1]f0!u@,i201zpB0120g00J]!t4$!tv'7O3S1`!s3$!u:&f0O2S1aQ1@f0!u-&!sc%f0Q1_f1O6!ue-_!uX&_!uX+13B!u1&Ug009kQ1HO1f8!ui,8!ui,g00dlf9f7!v9$ffQ1Hf8!}=%=GS1bg00=gS1cO1Q1NQ1c!}o$hRQ1:!#31$dg00?oS1eQ1:!sB$i0S1fg00A1S1g!s;'A\S1hg00B;S1iQ1ig00B[S1jg00iTS1kQ!sQ&Q1hQ!sG$Q!sB$@MS1l!sB:C;S1m!tw%CfS1n!uQ$>!u<$Dgg00j8!s8$3O2S1o!u^$ENS1pO7S1qQ!s|9Q!sw$Q1og00j[Q!sz&CO2O4Q1pO7O7S1rg00kBS1sQ1iO1Q1rO8g00En!sv,jO2S1tg00FPf0f2g00GBg00G\S1ug00H<S1v!~Q&ug00I6f0f!y\$vO3dg00Ib!uA%f1O3O4S1wi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!yH$4!ym'!yc'C!zp%D!#8n$pB1124f0!xo%i257__arith!sq$5!zO,8!y{$f8g00Mlg00Lo!t#$H!{G&2eO3p-0!s:$bQ!yD/Q1dQ!y3&Q1f!w<9!xm8Q1qg00kd!sB7f3O6O7Q!wK+qO8Q1tQ1w!vA%!v5%!v+%!u|%i264__p!v2%6!tx'<Q1af1O2Q1?!v,/!s+$6f0Q1@f9!vP$!v=$3!v2%f0O:i271R!s5$7Q1`f1O6!t#$7i281E!s1$8f1f0O2n201100001012!s/$00i291a!sc$9i2:2Hi!sW$:i2;2MI!s2$;i2<1!s=%<i2=1m!s1$=o").
Qed.
Lemma distfix_read_op : forall m i, mem_inv asegs m -> 0 <= i < 32 ->
  ov_read_bytes asegs m (Z_to_bv 64 (152160 + 4 * i)) 1 = Some [Z_to_bv 8 (code_op (arr_get distfix_a i))].
Proof.
  intros m i MI Hi. destruct (distfix_nth i Hi) as [E R]. rewrite <- E in *.
  apply (code_read_op asegs m 152160 (zw distfix_l) i); [exact (distfix_bytes m MI)| apply zw_nth; cbn; lia| lia| exact R].
Qed.
Lemma distfix_read_bits : forall m i, mem_inv asegs m -> 0 <= i < 32 ->
  ov_read_bytes asegs m (Z_to_bv 64 (152160 + 4 * i + 1)) 1 = Some [Z_to_bv 8 (code_bits (arr_get distfix_a i))].
Proof.
  intros m i MI Hi. destruct (distfix_nth i Hi) as [E R]. rewrite <- E in *.
  apply (code_read_bits asegs m 152160 (zw distfix_l) i); [exact (distfix_bytes m MI)| apply zw_nth; cbn; lia| lia| exact R].
Qed.
Lemma distfix_read_val : forall m i, mem_inv asegs m -> 0 <= i < 32 ->
  ov_read_bytes asegs m (Z_to_bv 64 (152160 + 4 * i + 2)) 2 = Some (le2 (Z_to_bv 64 (code_val (arr_get distfix_a i)))).
Proof.
  intros m i MI Hi. destruct (distfix_nth i Hi) as [E R]. rewrite <- E in *.
  apply (code_read_val asegs m 152160 (zw distfix_l) i); [exact (distfix_bytes m MI)| apply zw_nth; cbn; lia| lia| exact R].
Qed.

(* [comment removed for export] *)
Lemma codes_read_op : forall m A n cf i, f32arr asegs m A n cf -> 0 <= i < Z.of_nat n -> 0 <= cf i < 4294967296 ->
  ov_read_bytes asegs m (Z_to_bv 64 (A + 4 * i)) 1 = Some [Z_to_bv 8 (code_op (cf i))].
Proof. intros m A n cf i [HB _] Hi R. apply (code_read_op asegs m A (fws cf n) i); [exact HB| apply f32arr_nth; exact Hi| lia| exact R]. Qed.
Lemma codes_read_bits : forall m A n cf i, f32arr asegs m A n cf -> 0 <= i < Z.of_nat n -> 0 <= cf i < 4294967296 ->
  ov_read_bytes asegs m (Z_to_bv 64 (A + 4 * i + 1)) 1 = Some [Z_to_bv 8 (code_bits (cf i))].
Proof. intros m A n cf i [HB _] Hi R. apply (code_read_bits asegs m A (fws cf n) i); [exact HB| apply f32arr_nth; exact Hi| lia| exact R]. Qed.
Lemma codes_read_val : forall m A n cf i, f32arr asegs m A n cf -> 0 <= i < Z.of_nat n -> 0 <= cf i < 4294967296 ->
  ov_read_bytes asegs m (Z_to_bv 64 (A + 4 * i + 2)) 2 = Some (le2 (Z_to_bv 64 (code_val (cf i)))).
Proof. intros m A n cf i [HB _] Hi R. apply (code_read_val asegs m A (fws cf n) i); [exact HB| apply f32arr_nth; exact Hi| lia| exact R]. Qed.

End CANSEC1.
