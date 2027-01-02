(* reloc-zl14c *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Tac Image. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U Require Import Z_ikit Zh_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inftrees.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_itab_kit () := KReplay.lz_vm "##NmI47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!tm>Z01!s`>t!sB<3pow!s}@2!tz82eq!ty>6moduloC!w7@;bv_unsignedC!t278eq_ind_r!tP29Datatypes4list!w|/!sF82!tVA7Z_to_bv!vA=div!t1B1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only3Lib3Mem3le4C:!t&q4UnpW1U:Z_itab_kit6put_h1C!u[;3app!sC,5Lists7ListDef6firstn!v?<3nat!{|/!sE7!v]~e2!u/;5skipn!uj23Nat3add!v%<6lengthC3!yi%7tactics<f_equal_help!y`=add!sC=mulK!|z;1!xs~!xs&7Z8_eqm'!to<7div_mo!}c93no!#3k<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'I4!sL&9micr!sP$:ZM!s1';!tV%!vt$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!#7S?!t_L2!u\N2!s{K5!sOK7!tLN1!sR66VarMap1t!ug8!sD,2I!sD?!xX75Tauto8GFormula08I!uIC7!sQ'0C!su;5eKind!#:d<uni!t\?4kind!u~8!t|37!sJF4K!uHL1!zK>5PExpr!sI8!st13Op2!zt/!us8!sF=6option!zC8!tZ2!#BYG!uJF3!sIE5!umI5!wVF!sqJ3!yt<8B!sq&!sH6!|c-CZ!sT$Checker_sou!zQ?bool!#B7>!sF$1!t@A=!t@0!sR6!}A&4f!|+5!#9K$5False!|%8!}},!x@7!#3S:!#6]C2!sGC3!#<w~!#<w$9le2_bytes!t:~!t:&<le4_wz!t=~!t=1!#E?$_range".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition it_codes_ok (ty : codetype) (codes : Z) : Prop :=
  match ty with CODES => codes <= 19 | LENS => codes <= 286 | DISTS => True end.
Lemma upd_app_mid : forall {X} (pre : list X) y post x, upd (pre ++ y :: post) (length pre) x = pre ++ x :: post.
Proof. induction pre as [|p pre IH]; intros; cbn [app length upd]; [reflexivity| rewrite IH; reflexivity]. Qed.
Lemma upd_upd : forall {X} (l : list X) i x y, upd (upd l i x) i y = upd l i y.
Proof. induction l as [|a l IH]; intros [|i] x y; cbn [upd]; try reflexivity. rewrite IH. reflexivity. Qed.
Lemma u32arr_write_part : forall m A ws (i : Z) (w w' : word) (k : nat) (xs : list byte),
  u32arr usegs m A ws -> nth_error ws (Z.to_nat i) = Some w -> 0 <= i ->
  (k + length xs <= 4)%nat ->
  le4 w' = firstn k (le4 w) ++ xs ++ skipn (k + length xs) (le4 w) ->
  u32arr usegs (write_to_mem m (wa (A + (4 * i + Z.of_nat k))) xs) A (upd ws (Z.to_nat i) w').
Proof.
  intros m A ws i w w' k xs [Hb Hw] Hn Hi Hk E.
  pose proof (nth_error_lt _ _ _ Hn) as Hlt.
  destruct (u32s_split _ _ _ Hn) as (pre & post & Ews & Hlen & Eu & Hlu).
  split.
  - eapply bytes_at_ext.
    { apply (bytes_at_write_inside usegs m A (u32s ws) (4 * i + Z.of_nat k) xs Hb); [lia|]. rewrite u32s_length. lia. }
    rewrite Ews at 2. rewrite <- Hlen, upd_app_mid, u32s_app. cbn [u32s]. rewrite E, Eu.
    pose proof (length_le4 w) as L4.
    set (b1 := firstn k (le4 w)). set (b3 := skipn (k + length xs) (le4 w)).
    set (b2 := firstn (length xs) (skipn k (le4 w))).
    assert (E4 : le4 w = b1 ++ b2 ++ b3).
    { subst b1 b2 b3. rewrite <- (firstn_skipn k (le4 w)) at 1. f_equal.
      rewrite <- (firstn_skipn (length xs) (skipn k (le4 w))) at 1. f_equal. rewrite skipn_skipn. f_equal. lia. }
    assert (L1 : length b1 = k) by (subst b1; rewrite length_firstn; lia).
    assert (L2 : length b2 = length xs) by (subst b2; rewrite length_firstn, length_skipn; lia).
    rewrite E4. replace (Z.to_nat (4 * i + Z.of_nat k)) with (length (u32s pre ++ b1)) by (rewrite length_app; lia).
    replace (u32s pre ++ (b1 ++ b2 ++ b3) ++ u32s post) with ((u32s pre ++ b1) ++ b2 ++ (b3 ++ u32s post)) by (rewrite <- !app_assoc; reflexivity).
    rewrite upd_bytes_mid by (symmetry; exact L2). rewrite <- !app_assoc. reflexivity.
  - rewrite upd_length. apply wr_at_write. exact Hw.
Qed.
Definition put_b0 (c v : Z) : Z := c - c mod 256 + v mod 256.
Definition put_b1 (c v : Z) : Z := c - (c / 256 mod 256) * 256 + (v mod 256) * 256.
Definition put_h1 (c v : Z) : Z := c mod 65536 + (v mod 65536) * 65536.
Definition put_h0 (c v : Z) : Z := c - c mod 65536 + v mod 65536.
Lemma put_b0_range : forall c v, 0 <= c < 2^32 -> 0 <= put_b0 c v < 2^32.
Proof. intros c v H. unfold put_b0. change (2^32) with 4294967296 in *. Z.div_mod_to_equations. lia. Qed.
Lemma put_b1_range : forall c v, 0 <= c < 2^32 -> 0 <= put_b1 c v < 2^32.
Proof. intros c v H. unfold put_b1. change (2^32) with 4294967296 in *. Z.div_mod_to_equations. lia. Qed.
Lemma put_h1_range : forall c v, 0 <= put_h1 c v < 2^32.
Proof. intros c v. unfold put_h1. change (2^32) with 4294967296 in *. Z.div_mod_to_equations. lia. Qed.
Lemma put_h0_range : forall c v, 0 <= c < 2^32 -> 0 <= put_h0 c v < 2^32.
Proof. intros c v H. unfold put_h0. change (2^32) with 4294967296 in *. Z.div_mod_to_equations. lia. Qed.
Lemma put3_pack : forall c op bits val, put_h1 (put_b1 (put_b0 c op) bits) val = code_pack op bits val.
Proof.
  intros. unfold put_h1, put_b1, put_b0, code_pack. rewrite !wrap8_mod, wrap16_mod.
  change (2^8) with 256. change (2^16) with 65536. Z.div_mod_to_equations. lia.
Qed.
Lemma put2_pack : forall c lo val, 0 <= lo < 65536 -> put_h1 (put_h0 c lo) val = code_pack (lo mod 256) (lo / 256) val.
Proof.
  intros. unfold put_h1, put_h0, code_pack. rewrite !wrap8_mod, wrap16_mod.
  change (2^8) with 256. change (2^16) with 65536. Z.div_mod_to_equations. lia.
Qed.
Lemma Z8_eqm' : forall x y, x mod 256 = y mod 256 -> Z_to_bv 8 x = Z_to_bv 8 y.
Proof. intros x y H. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. exact H. Qed.
Lemma le4_wz_bytes : forall c, 0 <= c < 2^32 ->
  le4 (wz c) = [Z_to_bv 8 c; Z_to_bv 8 (c / 256); Z_to_bv 8 (c / 65536); Z_to_bv 8 (c / 16777216)].
Proof.
  intros c Hc. unfold le4. rewrite unsigned_lit by lia. cbn [Z_to_le_bytes].
  rewrite !Z.shiftr_shiftr by lia. rewrite !Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
Lemma le1_bytes : forall w : word, le1 w = [Z_to_bv 8 (bv_unsigned w)].
Proof. reflexivity. Qed.
Lemma le2_bytes : forall w : word, le2 w = [Z_to_bv 8 (bv_unsigned w); Z_to_bv 8 (bv_unsigned w / 256)].
Proof. intros. unfold le2. cbn [Z_to_le_bytes]. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.
Lemma le4_put_b0 : forall c v (w : word), 0 <= c < 2^32 -> bv_unsigned w mod 256 = v mod 256 ->
  le4 (wz (put_b0 c v)) = firstn 0 (le4 (wz c)) ++ le1 w ++ skipn (0 + length (le1 w)) (le4 (wz c)).
Proof.
  intros c v w Hc E. rewrite (le4_wz_bytes c Hc), (le4_wz_bytes _ (put_b0_range c v Hc)), le1_bytes. cbn [firstn skipn app length Nat.add].
  unfold put_b0. change (2^32) with 4294967296 in Hc.
  f_equal; [|f_equal; [|f_equal; [|f_equal]]]; apply Z8_eqm'; rewrite ?E; Z.div_mod_to_equations; lia.
Qed.
Lemma le4_put_b1 : forall c v (w : word), 0 <= c < 2^32 -> bv_unsigned w mod 256 = v mod 256 ->
  le4 (wz (put_b1 c v)) = firstn 1 (le4 (wz c)) ++ le1 w ++ skipn (1 + length (le1 w)) (le4 (wz c)).
Proof.
  intros c v w Hc E. rewrite (le4_wz_bytes c Hc), (le4_wz_bytes _ (put_b1_range c v Hc)), le1_bytes. cbn [firstn skipn app length Nat.add].
  unfold put_b1. change (2^32) with 4294967296 in Hc.
  f_equal; [|f_equal; [|f_equal; [|f_equal]]]; apply Z8_eqm'; rewrite ?E; Z.div_mod_to_equations; lia.
Qed.
Lemma le4_put_h1 : forall c v (w : word), 0 <= c < 2^32 -> bv_unsigned w mod 65536 = v mod 65536 ->
  le4 (wz (put_h1 c v)) = firstn 2 (le4 (wz c)) ++ le2 w ++ skipn (2 + length (le2 w)) (le4 (wz c)).
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_itab_kit ()) [] "#%x|p%1p%2p%3p%4p%5p%6p'2g0000S10Q10g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1g002YS1;g0034S1<g003PS1=f2O2g003nS1>f2g004Jg004gS1?!t1$!t%$Q1?Q18O1O2O!sU%5ES1@!tu%5_S1Ag006?S1BQ1:f1O2Q!sc&!s%>9!u%%CO1!s$1S1DO1S1EO2Q1Af2Q1EO2O3g006iS1Fg007GS1GQ11Q12Q!uc%HO1S1IO1S1Jg007gS1KQ1Ig008GS1LQ1Hf4O2S1MQ!s>$Q!s9$g008mS1Nf4!tz$CO1S1OO2S1PO2S1Q!sQ/Q!sL%EO2O2!s>6!u`>D!uS3O1S1R!va&9JS1SQ!u-%TO3!s$%S1UQ1JQ1@Q!uB$9jS1V!t<$:g00;FS1Wf5!uD%XO2!xC$<oS1Y!ue%=LS1Z!s1&kS1[Q1[g00>JS1\!tI%]f0O3Q!sU'>iS1^f3!sl$@ES1_!s=%@cS1`Q1]g00A:S1a!uf$!sN$O2O2S1bf0!t|'i201lpB0120Q1F!u/$!v=/Wf4f3O2S1c!vW4Q1cQ1O!vp6!s?$E!s?;!vZ$Q!vM/d!vM+f0!uP%Q!uz$Q1]!sg/f5!x&55!tP$S1e!sA8!x]85!tQ7fO3S1g!tK'!vH$Q!vk$Q1bQ1f!sO'!vF=!|D$!vz$hO2S1i!up4h!tx&jO2S1k!tK$S1lO3S1m!uu+!s[1X!v^6X!w8;X!w8;X!ue5!u]'!uf&f0!ua'`!w8$a!s:$!sZ%!up2g00AZS1n!tz$!t}0g00B7S1oQ1A!|w&S1pg00BTS1qQ1Af3!s;$!tt&S1rO2S1s!t~,M!u16r!vQ&tO2S1u!sE7!t5$vO2S1w!sE7RO2S1xO2S1y!w7&zO3S1{O3!sT'QQ1mO3S1|Q1n!s7$JQ1JpB1000S1}!sL%O1S1~Q1~Q1sQ1Mg00C1S20!sT$}!sQ%Q1~O2S21g00CKS22Q1rf4g00E5S23!u>+2!s9$VS25!x\$0Q1OQ1=O3S26O1S27!s<'!vb$!z|%S28Q1qQ1p!vV'29!sF$q!sb$NQ29!x~+A!s3,O3!u8&2:g00EoS2;!sC'S2<Q1>Q1=!s4&=Q1;Q1<!s7$A!tI&6!tI&>Q1qQ28!tI+?!sZ&@O2Q1>Q2@!t=&!t;'Ag00FVS2BQ!sQ+C!t;$!u]$2S2D!t;$!s7%!t;'7!t;&E!t;$>!t;+F!sh&GO2Q1<Q2G!sj$!t;,Hg00G=S2IQ!sQ+JQ26!vb'N!t,&!u4%S2K!t,$E!t,+L!sZ$!wE$!sx'Mg00GcS2NQ!sD&S2O!sx-!u#'9!sx&P!sx$K!sx+Q!sx%2Q!sx,R!wi$!s?%S2S!sm0:!{u&qQ2P!sj+T!sQ&UQ10Q23f;!s6&VQ!y4'f<!xn/f<!sG&W!xp$!s5&!xo/XQ2;!sL+YQ!x^1f!xt'Z!x@&Z!x@2[Q2B!sK+\Q!x/1f>!s?&]!wi&]!wi2^Q2I!sK+_!wc/f?!wE5`Q2!s>'S2a!w?/f!z#%f@!sS,bQ1N!s=&S2c!sM&A!s6&d!v\&B!w%%!|},E!|}&eO1S2f!vo&C!vo'EQ1NfC!wR&Q1A!s2+!tE'Q2;!s:&!|Q'!xw$g!vq0D!s<&h!vq&h!sk&!si'B!sH&!si$E!|#&i!vv'EQ1Af!zd%S2j!vv&j!vv0Q2I!sH&Q2e!vp,F!s|&!vp+Q2!s;+!sN,AfG!s9$fG!sM+1N!s:&!sG&H!s3+23!s3'!vK+I!vK0I!vK-I!vK6!s:%Q!v@2J!uU&k!v@&k!v@4!sH%Q!v52!|y%S2l!v5&l!v54K!v55L!v57L!v55M!v5%M!v5/!s:%S2m!sJ&N!s6&n!v;%!#>2%NO2!vC1!s>&!zI$o!vN/Q2o!vO,!s3,!vP-!s;'!vQ2!sx&PO2S2!#8X$S2q!v\&q!v\3Q!sI&!v]2!sj&QO2S2!#<#%2s!vh&s!vh3Q!sI&!vi/!sg&RO2S2t!vt6Q!s<'!vu-!sZ&SO2S2u!sD&u!w%-Q!s<'!sT/T!vo'10!s%FKg00HIS2vg00I5S2wg00IaS2x!#LG$JJS2y!s1%K3S2z!s1&TS2{!#IQ$2S2|g00L2S2}!sw$[!s%7]O1S2~O1S30O1S31O1S32O1S33O1S34O1S35O2S36O3Q!tI$Q!tD$Q!t?$Q2{!#NA$2S37Q!t5%34O2S38O3S39!sX'!s?%!sM$:!sl0!s\+1]O2S3;O3S3<!t61|Q!u5,\!t9%=O3!s;'\O2S3>!#CQ&O3g00L[S3?Q!vE'MGS3@!s1%N0S3A!s\$OO2S3BQ3>O3S3C!t>&!sM$Q!sH&EO2S3D!tI,35O1S3!s<$F!v$+36!s/'8!uL932O2S3GO3S3H!v&10O2S3I!s:02~O2S3J!tV'DQ!v,%K!uS,!uW&NYS3L!|{%KQ2vQ2w!u81DQ36O3S3M!tl<3:O3S3N!sF';!sf4=O3S3OQ!vx/Q!vs'Q!vP+!wh+!v2-!t2,!yH-!uj%3O2S3P!sk'G!s/'!y$43JO3!t&-;!uw1O3Q!ut'SQ2vO1!s9$1G!s2$g00OES3Q!sp$!s+,g00OcS3RQ10f8O2S3Sf4Q!s5%:O2S3TO4f2!s7&6O2O4f1!se/!s@&9O2S3Uf5!s5&;O2S3VO4f3!s7&7O2S3WO4O4g00PAS3XQ10!tb$P_S3Yg00QCS3Z!s;'QnS3[g00RMS3\Q3\g00RmS3]Q3YQ!sL&Q3[Q!sB$Q3]g00SMS3^!sB:T1S3_!sB;US3`!u}%U@S3aQ!{H+bg00UcS3cQ!s<&=O2S3d!u8$VJS3eO7O6S3fg00VjS3gQ3\O1Q!t79Q!t2'WLS3h!st$3!#[J$WoS3i!#ZJ%S3j!}{%kQ3cg00XTS3l!s^%Y7S3m!w5$bQ!sg%3iQ!sU'nO3S3o!s>&15O2S3pO3O4Q!tr$8Q!tj+!v[8!s=<fQ!uKG!t],!#5D&qQ3cQ!u/$Q!u&515!sK%rO3!s;'jO2S3s!u#f!tt@dg00YZS3t!x='OO2S3u!tC&S3v!tD'g00ZAS3w!t2ZZeS3xQ!xS,!v3&y!t7&!shByQ3tQ!td+O7O8S3z!v-[^!u9Vu!x'$d!tO'6S3{!xuJ!xe5u!u}'6O2S3|O3Q3y!xUf!wp+Q!wkYQ!wf,4O2S3}!waI}!wa6~!u:[!vsK!vm%s!vp'!|T+!#f]&S40O2S41Q3bO3O3S42!wL<3i!}[+1S43O2S44O3S45Q3}!w\O!t~@pQ3cQ41!vp+!u[H}!u&$!|0'O8S46O8!s$,g00[L!sf,]O2S47g00[nf0f2Q20g00\`S48g00]@S49O2Q1@Q!s6%`f0f2O2Q49O!}U$^L!xg$=f1O3O4S4:i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x!#^t$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:i2;4__x8!s4$;i2<4__x9!s4$<i2=5__x10!s5$=i2>!s5$!t\%>!uP$!s%@2eg00^kS4;!#SZ%4<!#OJ%:!#Kz'f;O2f4!#Kh,!sJ+4!sJ,:O2f7!#L4-!#Va+f4O2Q1>f4!#VU/Q26Q!tD,=!sx&6!#W~'!tD$5!sx:5!sx%5!#WO04>Q!so'Q1of;Q1q!#YW%O2!s~,<O2f6!s~-!tG%9f:O3!s2&7f8!sD'!s+J124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!zu$!#Le$VO2S4?f@fGfNf?f8f1fXfFfMf7fEfKfLfRfSfTOBi2?7__arith!zF$?i2@2r3!s2$@i2A2q!s2%Ai2B3H2!s3%Bi2C3H22!s3$Ci2D3H21!s3$Di2E3H20!s3$Ei2F3H19!s3$Fi2G2r!sY%Gi2H2q!s2%Hi2I3H18!s3$Ii2J3H17!s3$Ji2K3H16!s3$Ki2L3H15!s3$Li2M3H14!s3$Mi2N2r!tM%Ni2O2q!s2%Oi2P3H1!u$%Pi2Q3H1!tA%Qi2R3H1!sM%Ri2S3H1!u$%Si2T2H!u#%Ti2U2r!s>%Ui2V2q!s2%Vi2W2H!t~%Wi2X2H!t}%Xi2Y2H!t|%Yi2Z2H!t{%Zi2[2H!tz%[i2\1r!s1$\i2]1q!s1$]i2^2H!tw%^i2_2H!tv%_i2`2H!tu%`i2a2H!tP%ai2b1H!s1$bO3O8Q!#j`2uO!#it'QO2Q1{Q1m!#h`&}Q!#hL%uQ1QQ21Q22Q1tQ1PQ24Q2:Q2<Q2AQ2CQ2HQ2JQ2MQ2OQ2RQ!#bO$!#b&%VQ2XQ2YQ2[Q2\Q2^Q2_Q2`Q2aQ2bQ!#_$$!#^v'8!#AH$4@!#bT+!#hD/f!#hC,f!#hB34AQ2;!s=&S4B!#bQ2:!s?&C!#Wf$4C!~$2DQ2B!sK+E!#bQ2!#d?%4F!#W`$4F!#bQ04GQ2I!sK+H!#a{+2W!#bJ-4IQ2!#dj'4!#g],2Zf!sL-KQ1N!#d+&4L!sF$]Q10Q4@Q4AQ4BQ4DQ4EQ4GQ4HQ4IQ4JQ4KQ!sP/23f!#f[$S4M!#_'+Q!#_'/Q!#4V'A!s2&S4N!vn/OQ2;!s@+P!#_42R!s?&Q!vn&!su'!sd'RQ2B!sK+S!#_:2S!s?&T!vn&T!vn2UQ2I!sK+V!#_@/T!s<&!vx1XQ2!sA,Y!#_I/U!s<&ZfU!sV,[Q1N!s@+\!sP&V!s6&!vb'!s6'^!vb,W!vb0W!vb-!s2'!t2,_Q2;!s=&S4`!v_3!#v7$S4a!v_&a!v_2bQ2B!sK+c!v_3Y!s?&d!v_&d!v_2eQ2I!sK+f!v_0Z!s<$!v\0gQ2!s>'S4h!v\0[!s<$f[!sS,iQ1N!s=&S4j!sM&\!s6&k!vY%!#9R%\O!#_9$S4l!#c,2]O2S4m!#c,/4m!vm,!s3,!tG,nQ2;!s>'S4o!#c38^O2S4!#c3%4!#c3%4!#c30S4rQ2BQ!sL+s!#c98_O2S4!#b:$S4u!w-&u!w-2vQ2IQ!sL+w!#c?5`O2S4x!w:5yQ2NQ!s?&S4z!#cE5aO2S4{!s`%4{!s`,|!vK$!s?%S4}!sZ0b!w8+~Q10!s%R!#]F9!#c#=3EO1S50O1S51O1S52O1S53O1S54O1S55O1S56O2S57O3S58!#\`/53O2S5!#bd&!#\i+!#^7'J!#^@+3O!#\Q/!tr,>!#]52!t&&1O2S5:O3S5!#^}'6Q3=!sf,3>!#^q,!u`'3>O3S5!#ci=!s%$56O1S5=O1S5>O1S5?O2S5@!#_J4!uk%A!t31B!tp'4O2S5BO3S5!#ci1BQ59O3S5D!s_:2O2S5E!#fo;CO!ur$F!sU'0O2S5G!#dD=!w@0!#`f'I!#`f2O!#`n0O!#ch55B!s/'!xD-3N!w{<59Q5;!wW-!sH+!u1&>O2S5!#eq&!vg,6Q38!x70!s^,!v&23!s%Q!#R5$!#Q\$!s%/4!{G$I!$6E'5J!s/'K!$6[,5LO1!s$:2S5M!y\05?O1S5NO1S5OO2S5P!x=;!t0$2S5QQ5H!x2,!y$%!#j&$!$8Q<!u,%R!tZ1S5S!sx%T!w+'5O2S5U!tO<!sU$Q!z/-!tL2!tp'VQ!y|/!sJ$5V!#hJ-!s:,!#nl25QQ3!ux35MQ3GO3!s\'TQ3:!zL8!xp2!#4c75OO1S5WO1S5XO2S5YO!#ir05NO2S5Z!zT,!s/&!#3A'F!z9-!#32'8O3S5[!t[3!sO&!{I'!#4s'57Q5U!u&0!#4,2!vo+L!vo%\Q3>!v[,J!vd1\!vP/!sg3J!sg%]Q5Z!xE<!sJ$!uv'=O2S5^!w4,]!w~$!uO-!~R,!s$1!#lT6Q!#lO3!#kn/!~3$_f8g00_HS5`Q10O1O4!#la'<O2S5a!#la$!s]%Tf6Q!sN+!#ll4!t&-?O2S5bf9!sU,!#l~'!uY$c!#l~$!sX%Vf7!s}/O4Q!#m%%!#ht~Q17O2S5d!#ho?6O1O2O3Q3pO3S5e!#hd~Q3dQ3tQ3b!#hT&5f!#cbfs!#cWHs!tJ0O7O8S5g!#mC~1!#gL1oQ!#lePz!#eD~10Q3r!#dk6kO3S5h!#i1Q!#g?~Q10Q44!#ff;5IO2S5iO3S5j!#fYQ!s=:!#k7l5RO2S5k!z^H5k!#k73!xn~!xn$!#o%7rO3S5lQ5k!vh~!vhP|!#34'm!sVB|!v`~!v`8!#n=-45Q3|!vR7!#lL0!s$,Q47Q4:pB21!#c+%!#_E$!#jm$!#je$!#j]$!#jU$!#jM$!#jE$!#j=$:!#jQ$!#jI$!#j@$!#j7$i2c5__x1!#kn$ci2d!s5$!t$%di2e!s5$!t1%ei2f!s5$!t:%fQ1!#O+N!#jJ'>!#jJ+?O2S5n!#jq/!#SC,f7O2S5oQ1>!$FT%!#R='5p!su,5Q1oQ5nf8!#k^-!#iv+f=!#ig+@!#ig1!#jg-6O2Q1>f6!#_e05q!so8AO2S5r!tn%s!su8!sH$tQ1>!$A|%!sx,u!sx,;!u1$rfBO2S5v!sn+!sI-Q1of@Q1qf?!uw&S5wQ!sQ-!vp&f?O3S5x!s5&<!#`C+!s+h!#lBa!s+$c!s+$d!s+$e!s+$f!#lZ,dO2S5y!#lZ%TfUf[f\!#lb%f!#lb%D!#ld,YfZf`fafbOK!{n$?i2g2r!#h{$gi2h2q!s2%hi2i3H3!#hf$ii2j3H3!|H%ji2k3H3!|[%ki2l3H3!#hi$li2m3H2!#j`$mi2n2r!#ip$ni2o2q!s2%oi2p3H2!#ja$pi2q3H2!#jb$qi2r3H2!#jc$ri2s3H2!t[%si2t3H2!sg%!#v1$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#jP$I!s+$J!s+$!uv%L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$!#l68wO!#l6'iO2Q1zQ1l!#l63wQ1i!#l6&vQ1hQ!$U:%!$D3/!$TW+E!$TW&!$D%+9!#_z1Q!$TO%!$D%52!|X%S5z!#_j$5z!#3a/Q!$St%!$Cw52!$It$S5{!#_Z$5{!$Cm4!$J?3!$R[$!$Cc5!$GZ4Q2!#hz$!$RQ,!$RN&!$CY+2T!s4+23f1Q1OO2!#nU+2!#nU/2!#nU,2!#nU1Q2;!s:&!#nO23!#lO$5|!v>&|!#4n/Q2B!sH&!#nI2!#zs$S5}!v<&}!$Jm3!sH%!$Q@,e!$Jf15!sG3A!#76%f6!v0-!s:&!sG&7!s3+!#f\'@O2!v61!s>&AO2S5~!vA/Q5~!vB,!s3,!y]/!s;&!vD2!sx&BO2S6!$5G%61!vO%61!vO3Q!sI&!vP2!sj&CO2S6!u#%S63!v[%63!yq4!sI&!$Z10!sg$DO2S6!vz&!y{16!w84!tC'EO2S6!w5&65!z,/!s<'!sT/F!vo'!z4%I!}Q1fJ!#n:/J!}O'2k!z,1J!}F5!$Q2$>Q2l!};3!$Q2'!#mu0!|D%S66!vF&6!y{4!|f32m!y{2M!sG3nfN!yt/N!|}-fO!||/O!un2P!un0!$\d&Q1A!s2+!uu/P!uu54N!uu%4N!uu4Q!uu5!#u%$<Q4Q!uk4R!uJ21N!#tS%!ur2S!sN3A!#tJ%fT!sM+4WQ10Q4Z!|a0UO!$TC24?!#p20?!uu,!s3,!|W/!s;&!#p+8WO2S6!$cA%68!|W&8!v43Q!sI&!#o~8XO2S6!$b+%6:!y7&:!|W59!vK4!sg&YO2S6;!vV6Q!s<'!#or4ZO2S6<!sD%6<!|W0!s<&!sT/[O!$T9N!s%%!#oc95EO3S6=!#`T&:!#_v+3;O3S6>O!#hV<|Q5B!#_g'5E!sa'G!$L{,IO3S6?!#au;!#ik'5U!tP35!$My'!#b|'9Q!sq'O3!#bI9!#n&'!#bv'H!u&037Q5^O3S6@!s=4!v#$A!tC4G!$P~$6B!#ag=!v|3!v>,!#g}+!uF,IQ3<O3S6CO!#rJA!v|/!#n0'!#oF'!uO'3<!#rW'!v3:!xZ%!#dm$RO2!#eN-!#tb'!#oB'!xz+!u;,!#in,!$TD&5[!s8'!$Rh,!#gb+!#pl7!#ph/!#e-HWf3!#cr,!#d`'Uf5Q5a!#d[6Sf4Q3VO4f=!#e4/cO4S6D!#d3~!#d3%5k!#d$>43O1O2S6E!#d'%!#X<c!#aJJn!td<13!td&O3Q41!taN!#cOE!#b+~!w335j!#av~!#ava5l!#a]g!#i2D!#]FIb!#]Fef!#]FT!z9+44O3!#]QM!#]M|!#]D$!#];$Q!#<8I!#[x'!#PX+f=O2S6Ff3!#\&-!sM'<Q1oQ6F!$Ga/5p!#\J:>O2S6G!#\M/!#\'-!ss%G!$IP0!#^%,>O2Q1>f>!#A%0!tZ'Q1of=Q1qf<!#BD'!u8'>O2f?!s{-!t=%;f<!$HS':f;!sD'!s+\!#[Imf0f2f9f^fGQ4m!#[5%!#[1$!#[/$>fD!#[//[O!#XK$?!s+$n!s+$o!s+$!$PU$!$Dp$!$E%$s!s+$!#YS~!#YS~!#YSRyO!#YS'kO2Q1T!s%$!#YS1yQ1k!#YS&xQ1j!#YS&RO!$}`-RQ1=O3S6HO1!#M,&!|4+R!#Yf&!%4e%A!s3,!#IV-!s;&Q!$}a%RO2S6I!#Yq3!s=$J!#IW%J!sm&!sk'B!sI'!sk$!tb$2!#I_&R!#Yy&!sh$K!#IU%K!#Yy7RO2Q6H!#IU+2L!s|&!#Yy3!sP1!#Yy$!v8$!#Yy3RO!#Yy-!s4&!#M6'9O!#Vq8:O2S6L!#Vq/6L!#Vq,!s3+!vh/!s;&!#Vq8;O2S6M!#V,%!#PN%6N!#Vq4M!#Vq=<O2S6O!sj&P!vi&P!#M@4O!#Vq:=O2S6Q!#Vq7Q!#Vq:>O2S6R!#Vq%R!#M@/R!#Vq4?O!#Vq+!$J>L!sPNMQ4OQ4PQ4RQ4SQ4UQ4VQ4XQ4YQ4[Q!$G`$!$GV$4^Q4_Q4`Q4bQ4cQ4eQ4fQ4gQ4hQ4iQ!$DW$!$DM$4lQ4nQ4oQ4rQ4sQ4vQ4wQ4yQ4zQ4|Q!$@_$!$@Mm!$52,5BQ!#OW8!sS,@!$0d2DQ5HO3S6S!#JA,!$;l'P!#KZ-!sF&!#Ob'U!#LX,9!#L%-g00_fg00`R!sN$Ig00a3!sy$z!u?$!x>$4!s4'?!$l0%O4!t5/!#L++!$2f+5!#O[&3FQ3!t@'!#M=+!$4B'O!s/'K!ss037Q!$5q4WO2S6T!v11BQ5^O!$7U1F!#S27!#Sv+9!sc,3PO3S6UO!#MY<!u',!$Bk'!$|}11[Q5X!$4q$!u82!v,-!#S3&5D!wp-!t5,3O!#R?E!yS-9Q!#R1;!#Su'57!sA'!$|9,3<!tI-!z82!yn+5^Q!#T2$!zZ4;!t&3!#VK+BQ6A!t$2!vY6!sg+Y!uU037Q6T!x66^!v`6!$;Z48Q!x17!$8x5!$8rO5_!$7<-f3!#RK$!#Rw0!sD'!$8Y95bf8!si-4Q5aO4f?Q!#R~_!$5mhp!$-5G3p!#L3~!#L36!$3}$!$9`e!t>J6E!#MK55d!#TQ~!#TQ~!#TQ%!$1g+n!$y_S!#T\~!#T\3h!$7;~!$7;P5i!{yH5i!$70~!$707!$<x65kO3Q5iO!%+W~!$Bq'!%+R$RO2S6V!vC+!w7A!#XmH!su+!u7_!%'`U6V!vq$!%'`+!zyJ!#YX36V!#YXR!#Y^~!#Y^2!s+$e!s+$!$7aQ!#X7-3O2Q1>!%\l%!#X73!#Z:-@O2S6W!${v8?Q1oQ6W!$740!t4-!#sI$f!#sH1!#Z/->Q!$6x3!$8y'!#Mb-!#[26BO2S6X!$9$/!$7b-B!tK%B!so:A!u2$XfC!se-!#S0$!$8?'!#Rt-6H!$}t'!#Mi%5w!#TI'fAO2fB!#\b-!$7k&=f>!#[<c!#[N~!$7q3f9fe!$7f&Q5y!$7i,FfMf6!#[`5!$7i$!#Z>$!#[d$g!s+$!$}^$i!s+$j!s+$k!s+$l!s+$m!s+$!#\6~!#\6~!#\6f20Q1JQ1TO2!#3G'1!%id$d!#\>&MQ1|O3O3e!s@-!%lv1U!%i-+m!%h~4Q1m!#GJ$!#Gr'eQ1^f!%pm$aTf2O1O6Q!%q>&Q1c!%q0%c@S6YQ1cg00do!%oQ$O2!sP-!~m$1Q6Yf4f1O2O6i2u1EpB012ui2v2H!#4[$vi2w1w!s1$wi2x1v!s1$xi2y1!sG%yo").
Qed.
Lemma le4_put_h0 : forall c v (w : word), 0 <= c < 2^32 -> bv_unsigned w mod 65536 = v mod 65536 ->
  le4 (wz (put_h0 c v)) = firstn 0 (le4 (wz c)) ++ le2 w ++ skipn (0 + length (le2 w)) (le4 (wz c)).
Proof.
  intros c v w Hc E. rewrite (le4_wz_bytes c Hc), (le4_wz_bytes _ (put_h0_range c v Hc)), le2_bytes. cbn [firstn skipn app length Nat.add].
  unfold put_h0. change (2^32) with 4294967296 in Hc.
  f_equal; [|f_equal; [|f_equal; [|f_equal]]]; apply Z8_eqm'; Z.div_mod_to_equations; lia.
Qed.
Lemma av32_put_first : forall m A a n i (k : nat) (xs : list byte) c',
  u32arr usegs m A (av32 a n) -> 0 <= i < n -> n <= arr_len a -> (k + length xs <= 4)%nat ->
  le4 (wz c') = firstn k (le4 (wz (arr_get a i))) ++ xs ++ skipn (k + length xs) (le4 (wz (arr_get a i))) ->
  u32arr usegs (write_to_mem m (wa (A + (4 * i + Z.of_nat k))) xs) A (av32 (arr_set a i c') n).
Proof.
  intros m A a n i k xs c' ARR Hi Hn Hk E. rewrite <- av32_upd by assumption.
  eapply u32arr_write_part; [exact ARR| apply av32_nth; exact Hi| lia| exact Hk| exact E].
Qed.
Lemma av32_put_next : forall m A a n i c (k : nat) (xs : list byte) c',
  u32arr usegs m A (av32 (arr_set a i c) n) -> 0 <= i < n -> n <= arr_len a -> (k + length xs <= 4)%nat ->
  le4 (wz c') = firstn k (le4 (wz c)) ++ xs ++ skipn (k + length xs) (le4 (wz c)) ->
  u32arr usegs (write_to_mem m (wa (A + (4 * i + Z.of_nat k))) xs) A (av32 (arr_set a i c') n).
Proof.
  intros m A a n i c k xs c' ARR Hi Hn Hk E.
  rewrite <- (av32_upd a n i c') by assumption. rewrite <- (upd_upd (av32 a n) (Z.to_nat i) (wz c) (wz c')).
  rewrite <- (av32_upd a n i c) in ARR by assumption.
  eapply u32arr_write_part; [exact ARR| apply nth_error_upd_same; rewrite av32_length; lia| lia| exact Hk| exact E].
Qed.
Lemma av32_put_b0 : forall m A a n i (w : word) v,
  u32arr usegs m A (av32 a n) -> 0 <= i < n -> n <= arr_len a -> 0 <= arr_get a i < 2^32 -> bv_unsigned w mod 256 = v mod 256 ->
  u32arr usegs (write_to_mem m (wa (A + 4 * i)) (le1 w)) A (av32 (arr_set a i (put_b0 (arr_get a i) v)) n).
Proof.
  intros m A a n i w v ARR Hi Hn Hc E. replace (A + 4 * i) with (A + (4 * i + Z.of_nat 0)) by lia.
  apply av32_put_first; [exact ARR| exact Hi| exact Hn| cbn; lia| apply le4_put_b0; assumption].
Qed.
Lemma av32_put_h0 : forall m A a n i (w : word) v,
  u32arr usegs m A (av32 a n) -> 0 <= i < n -> n <= arr_len a -> 0 <= arr_get a i < 2^32 -> bv_unsigned w mod 65536 = v mod 65536 ->
  u32arr usegs (write_to_mem m (wa (A + 4 * i)) (le2 w)) A (av32 (arr_set a i (put_h0 (arr_get a i) v)) n).
Proof.
  intros m A a n i w v ARR Hi Hn Hc E. replace (A + 4 * i) with (A + (4 * i + Z.of_nat 0)) by lia.
  apply av32_put_first; [exact ARR| exact Hi| exact Hn| cbn; lia| apply le4_put_h0; assumption].
Qed.
Lemma av32_put_b1 : forall m A a n i c (w : word) v,
  u32arr usegs m A (av32 (arr_set a i c) n) -> 0 <= i < n -> n <= arr_len a -> 0 <= c < 2^32 -> bv_unsigned w mod 256 = v mod 256 ->
  u32arr usegs (write_to_mem m (wa (A + 4 * i + 1)) (le1 w)) A (av32 (arr_set a i (put_b1 c v)) n).
Proof.
  intros m A a n i c w v ARR Hi Hn Hc E. replace (A + 4 * i + 1) with (A + (4 * i + Z.of_nat 1)) by lia.
  eapply av32_put_next; [exact ARR| exact Hi| exact Hn| cbn; lia| apply le4_put_b1; assumption].
Qed.
Lemma av32_put_h1 : forall m A a n i c (w : word) v,
  u32arr usegs m A (av32 (arr_set a i c) n) -> 0 <= i < n -> n <= arr_len a -> 0 <= c < 2^32 -> bv_unsigned w mod 65536 = v mod 65536 ->
  u32arr usegs (write_to_mem m (wa (A + 4 * i + 2)) (le2 w)) A (av32 (arr_set a i (put_h1 c v)) n).
Proof.
  intros m A a n i c w v ARR Hi Hn Hc E. replace (A + 4 * i + 2) with (A + (4 * i + Z.of_nat 2)) by lia.
  eapply av32_put_next; [exact ARR| exact Hi| exact Hn| cbn; lia| apply le4_put_h1; assumption].
Qed.
Lemma u16ro_read : forall m A ws (i : Z) w a,
  bytes_at usegs m A (u16s ws) -> nth_error ws (Z.to_nat i) = Some w -> 0 <= i -> a = wa (A + 2 * i) ->
  ov_read_bytes usegs m a 2 = Some (le2 w).
Proof.
  intros m A ws i w a Hb Hn Hi ->.
  destruct (u16s_split _ _ _ Hn) as (pre & post & E & Hlen & Eu & Hlu).
  replace (2 * i) with (Z.of_nat (2 * Z.to_nat i)) by lia.
  rewrite (bytes_at_ov_read usegs m A _ (2 * Z.to_nat i) 2 Hb).
  2:{ rewrite Eu, !length_app, length_le2, Hlu. lia. }
  rewrite Eu, skipn_app, skipn_all2, Hlu, Nat.sub_diag by lia. rewrite skipn_O, app_nil_l.
  rewrite firstn_app, firstn_all2 by (rewrite length_le2; lia).
  rewrite length_le2, Nat.sub_diag, firstn_O, app_nil_r. reflexivity.
Qed.
Lemma u16_lo_read : forall m A ws (i : Z) w a,
  bytes_at usegs m A (u16s ws) -> nth_error ws (Z.to_nat i) = Some w -> 0 <= i -> a = wa (A + 2 * i) ->
  ov_read_bytes usegs m a 1 = Some [Z_to_bv 8 (bv_unsigned w)].
Proof.
  intros m A ws i w a Hb Hn Hi ->.
  destruct (u16s_split _ _ _ Hn) as (pre & post & E & Hlen & Eu & Hlu).
  replace (2 * i) with (Z.of_nat (2 * Z.to_nat i)) by lia.
  rewrite (bytes_at_ov_read usegs m A _ (2 * Z.to_nat i) 1 Hb).
  2:{ rewrite Eu, !length_app, length_le2, Hlu. lia. }
  rewrite Eu, skipn_app, skipn_all2, Hlu, Nat.sub_diag by lia. rewrite skipn_O, app_nil_l.
  rewrite le2_bytes. reflexivity.
Qed.
Definition av16s (a : arr) (k n : Z) : list word := map (fun i => wz (arr_get a (k + i))) (zseq n).
Lemma av16s_length : forall a k n, length (av16s a k n) = Z.to_nat n.
Proof. intros. unfold av16s. rewrite length_map. apply zseq_length. Qed.
Lemma av16s_zlength : forall a k n, 0 <= n -> Z.of_nat (length (u16s (av16s a k n))) = 2 * n.
Proof. intros. rewrite u16s_length, av16s_length. lia. Qed.
Lemma av16s_nth : forall a k n i, 0 <= i < n -> nth_error (av16s a k n) (Z.to_nat i) = Some (wz (arr_get a (k + i))).
Proof. intros. unfold av16s. apply (map_zseq_nth (fun i => wz (arr_get a (k + i)))). assumption. Qed.
Lemma av16s_upd : forall a k n i v, 0 <= i < n -> 0 <= k -> k + n <= arr_len a ->
  upd (av16s a k n) (Z.to_nat i) (wz v) = av16s (arr_set a (k + i) v) k n.
Proof.
  intros a k n i v Hi Hk Hn. unfold av16s. apply upd_map_zseq; [exact Hi| |].
  - rewrite arr_get_set_same by lia. reflexivity.
  - intros j Hj Hne. rewrite arr_get_set_other by lia. reflexivity.
Qed.
Lemma av16s_write : forall m A a k n i (w : word) v,
  u16arr usegs m A (av16s a k n) -> 0 <= i < n -> 0 <= k -> k + n <= arr_len a -> le2 w = le2 (wz v) ->
  u16arr usegs (write_to_mem m (wa (A + 2 * i)) (le2 w)) A (av16s (arr_set a (k + i) v) k n).
Proof.
  intros m A a k n i w v ARR Hi Hk Hn E. rewrite <- av16s_upd by assumption.
  unfold u16arr. rewrite <- (u16s_upd_le2 _ _ w (wz v) E).
  apply (u16arr_write usegs); [exact ARR|]. rewrite av16s_length. lia.
Qed.
Definition cnt_cells (c : arr) : list cell :=
  [C2 (wz (arr_get c 0)); C2 (wz (arr_get c 1)); C2 (wz (arr_get c 2)); C2 (wz (arr_get c 3)); C2 (wz (arr_get c 4));
   C2 (wz (arr_get c 5)); C2 (wz (arr_get c 6)); C2 (wz (arr_get c 7)); C2 (wz (arr_get c 8)); C2 (wz (arr_get c 9));
   C2 (wz (arr_get c 10)); C2 (wz (arr_get c 11)); C2 (wz (arr_get c 12)); C2 (wz (arr_get c 13)); C2 (wz (arr_get c 14));
   C2 (wz (arr_get c 15))].
Definition ofs_cells (o : arr) : list cell :=
  [C2 (wz (arr_get o 1)); C2 (wz (arr_get o 2)); C2 (wz (arr_get o 3)); C2 (wz (arr_get o 4));
   C2 (wz (arr_get o 5)); C2 (wz (arr_get o 6)); C2 (wz (arr_get o 7)); C2 (wz (arr_get o 8)); C2 (wz (arr_get o 9));
   C2 (wz (arr_get o 10)); C2 (wz (arr_get o 11)); C2 (wz (arr_get o 12)); C2 (wz (arr_get o 13)); C2 (wz (arr_get o 14));
   C2 (wz (arr_get o 15))].
Lemma cnt_cells_bytes : forall c, cells_bytes (cnt_cells c) = u16s (av16 c 16).
Proof. intros. reflexivity. Qed.
Lemma ofs_cells_bytes : forall o, cells_bytes (ofs_cells o) = u16s (av16s o 1 15).
Proof. intros. reflexivity. Qed.
Lemma cnt_cells_of_arr : forall m A c, u8arr usegs m A (u16s (av16 c 16)) -> rw_cells usegs m A (cnt_cells c).
Proof.
  intros m A c H. apply rw_cells_of_u8arr in H.
  apply (rw_cells_recast m A _ _ H); [cbn; tauto| cbn [cells_bytes cbytes]; rewrite app_nil_r; apply cnt_cells_bytes].
Qed.
Lemma ofs_arr_of_cells : forall m A o, rw_cells usegs m A (ofs_cells o) -> u8arr usegs m A (u16s (av16s o 1 15)).
Proof.
  intros m A o H. apply (u8arr_of_rw_cells usegs m A 30).
  apply (rw_cells_recast m A _ _ H); [cbn; split; [reflexivity| exact I]| cbn [cells_bytes cbytes]; rewrite app_nil_r; symmetry; apply ofs_cells_bytes].
Qed.
Definition Z_LBASE : Z := 0x125e2.
Definition Z_LEXT : Z := 0x12620.
Definition Z_DBASE : Z := 0x1265e.
Definition Z_DEXT : Z := 0x1269e.
Lemma rod_lbase : forall m, mem_inv usegs m -> bytes_at usegs m Z_LBASE (u16s (av16 lbase_a 31)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI| unfold Z_LBASE; lia | vm_compute; intros; discriminate | apply ro_bytes_b_sound; vm_compute; reflexivity].
Qed.
Lemma rod_lext : forall m, mem_inv usegs m -> bytes_at usegs m Z_LEXT (u16s (av16 lext_a 29)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI| unfold Z_LEXT; lia | vm_compute; intros; discriminate | apply ro_bytes_b_sound; vm_compute; reflexivity].
Qed.
Lemma rod_dbase : forall m, mem_inv usegs m -> bytes_at usegs m Z_DBASE (u16s (av16 dbase_a 32)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI| unfold Z_DBASE; lia | vm_compute; intros; discriminate | apply ro_bytes_b_sound; vm_compute; reflexivity].
Qed.
Lemma rod_dext : forall m, mem_inv usegs m -> bytes_at usegs m Z_DEXT (u16s (av16 dext_a 32)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI| unfold Z_DEXT; lia | vm_compute; intros; discriminate | apply ro_bytes_b_sound; vm_compute; reflexivity].
Qed.
