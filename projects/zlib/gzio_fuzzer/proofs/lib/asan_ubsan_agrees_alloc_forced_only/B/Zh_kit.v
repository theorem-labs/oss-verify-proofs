(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zh_kit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 150 of its 215 lines of code are new or changed and 192 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zh_kit.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Bytes Tac ImageA RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_iface D_defs D_kit D_libiface D_clx I_lkit I_lift Zlib_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zh_kit () := KReplay.lz_vm "##@2I47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3!ty25Logic2eq00!u;<3nat00C!sE;6lengthK!se@2!sEA1C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib3TacAmk_CB_cells_bytesK!wnA2!sFB!ttt5Cells;!tp-!u~w;!u~-!t-w>!w-/wf!vCy8!t,'!{#83and!za/5Lists7ListDef6firstn!sE;5skipn!s~84True!|%4!|C'x!s@/!}m4Z00!v%o1B:Zlib_iface6zs_pub!t-q6Zh_kit<le8_of!zN&56Stdlib6ZArith6BinInt1Z2le!#4a=Z01!s`>t!sB<3pow!s}@2!{#tMem3le8C!#7I?7Z_to_bv!w7{4!w7,!uVy4K!{%;1K!|_<1C!sA78eq_ind_r!#8`;3appI!~dx4cell00K!t'~1!t'~02!t'~05K!#4q<1".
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
  wr_at bsegs m a (n1 + n2) <-> wr_at bsegs m a n1 /\ wr_at bsegs m (a + n1) n2.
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
  rw_cells bsegs m A (cs1 ++ cs2) <-> rw_cells bsegs m A cs1 /\ rw_cells bsegs m (A + Z.of_nat (cells_size cs1)) cs2.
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

Lemma wr_at_sub : forall (m : mem) a n a' n', wr_at bsegs m a n -> a <= a' -> a' + n' <= a + n -> 0 <= n' -> wr_at bsegs m a' n'.
Proof.
  intros m a n a' n' (W1 & W2 & W3) H1 H2 H3. split; [lia| split; [lia|]].
  intros i Hi. replace (a' + i) with (a + (a' - a + i)) by lia. apply W3. lia.
Qed.

Lemma rw_cells_recast : forall (m : mem) A cs cs', rw_cells bsegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells bsegs m A cs'.
Proof.
  intros m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

Lemma rw_C8_CB : forall (m : mem) a w, rw_cells bsegs m a [C8 w] -> rw_cells bsegs m a [CB 8 (cells_bytes [C8 w])].
Proof.
  intros m a w H. apply (rw_cells_recast m a _ _ H); [| reflexivity]. split; [| exact I]. cbn [cell_wf].
  exact (cells_bytes_length [C8 w] (conj I I)).
Qed.

Lemma rw_cells_bytes : forall (m : mem) A cs, rw_cells bsegs m A cs -> bytes_at bsegs m A (cells_bytes cs).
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

Lemma bytes_at_inj : forall (m : mem) a (l1 l2 : list byte), bytes_at bsegs m a l1 -> bytes_at bsegs m a l2 -> length l1 = length l2 -> l1 = l2.
Proof.
  intros m a l1 l2 (_ & _ & H1) (_ & _ & H2) L. apply nth_error_ext. intros i.
  destruct (Nat.lt_ge_cases i (length l1)) as [Hi|Hi].
  - rewrite <- (H1 i Hi). rewrite <- (H2 i ltac:(lia)). reflexivity.
  - rewrite (proj2 (nth_error_None l1 i) Hi), (proj2 (nth_error_None l2 i) ltac:(lia)). reflexivity.
Qed.

Lemma wr_at_wmono' : forall (m m' : mem) a n, wr_at bsegs m a n -> wmono bsegs m m' -> wr_at bsegs m' a n.
Proof. intros m m' a n (H0 & H1 & H) W. split; [exact H0|]. split; [exact H1|]. intros i Hi. exact (W _ (H i Hi)). Qed.

Lemma zs_pub_of_bytes : forall bs : list byte, length bs = 48%nat ->
  exists ni ai ti no ao to p1 p2,
    cells_bytes (zs_pub ni ai ti no ao to p1 p2) = bs /\ cells_wf (zs_pub ni ai ti no ao to p1 p2).
Proof.
  ltac2:(KReplay.run1z (kr_t_Zh_kit ()) [] "#$c$p%1p%2p'2g0000g000Pg0013S10g001QS11Q!s%$g0026S12O1O1O1S13!s,%4O1S15g002[S16g0035S17g003TS18Q14f0O2g0044S19Q!s%~!s%Tg004S!uD%O1S1:!s1,;!s1'!s$l3g0052g006XS1<Q17Q1;Q!s/&:!s/4;Q!sJFg0078S1=Q17O1O3!s$1S1>f1f0O3Q16Q!we$7XS1?g009:S1@Q1>f1O2O1f!ti%:ZQ1>f2!s4&<=S1AQ!sL%2O2O1g00=\S1B!ss$7Q!xE$g00>7S1CQ14Q1;f3O3O2Q1;O3Q!sN1Q!sI&:g00>VS1D!sW,S1E!s\%:!s\=Q!sW&:Q1EO3S1F!sXC;!sX-FO3S1G!thC!sX+;Q1GO3S1H!uBD!sX-HO3S1I!u>OIO3S1J!u>OJO!v},g00?4S1KO2!s$/g00?PS1Lg00?jS1MQ1MQ1LQ!s/Q5!s%$!s/+!te%5Q!yM$@HS1Nf7f6f5f4f3f2!yu$8S1OO1S1Pf<O3Q1AQ!s5%QO2i202p2pB0120O2i212p1!s4$1O2i222to!s4$2O2i232a!s4%3O2i242n!s4%4O2i252ti!s4$5O2i262a!s4%6O2i272n!s4%7O2f0!vc8f5!x:Mf6O3S1R!x9ORO3S1S!x9OSO3S1T!zQOTO3S1U!zQOUO3S1V!u>OVO3S1W!u>OW!zQ-Q!zL3!w1E7O3S1X!tqOXO3S1Y!tqOYO3S1Z!w1OZO3S1[!w1O[O3S1\!u>O\O3S1]!u>O]!w1=!~BU!~KDPf@O3Q1QO!}s+!}m'!}g'!}a'!}['!}U'!}O'!}IA!xs-9!uO'!vXI!s]':!#;#$^!vbO^O3S1_!xzO_O3S1`!xzO`O3S1a!uHOaO3S1b!u>Ob!xz?!v`L;!v`%c!tHOcO3S1d!v`OdO3S1e!v`OeO3S1f!v`OfO3S1g!u>Og!v`;!|ZxD!|Z~!|Z-!xJ-=!#D1%!v/L!sh4>!#Dq&h!x\OhO3S1i!x\OiO3S1j!x\OjO3S1k!uSOk!x\=!v7U?!v7'l!v7OlO3S1m!v7OmO3S1n!v7OnO3S1o!v7Oo!v79!{kxH!{k~!wyBA!{t&!wvN!ss=B!ss'S1p!x>OpO3S1q!x>OqO3S1r!x>Or!x>;!uf^C!uf,s!ufOsO3S1t!ufOtO3S1u!ufOu!uf7!z|xL!z|~!z|-!wP@E!{,+!wMN!s~FF!s~,S1v!wxOvO3S1w!wxOw!wx9!u=gG!u=/x!u=OxO3S1y!u=Oy!u=5!z5xPO!#HT~!#HT+!w#HI!z>-!v|N!t1OJ!t1/S1z!wZOz!wZ7!tlpK!tl1{!tlO{!tl3!yFxTO!#E@~!#E@5!vVHM!vV/!vSO!t<XN!t<2!w<2!tCyO!tC=!xWxXO!#B+~!#B+>!v,HQ!v,?!t2&fSO3!uD$!s['T!s6&!z'&f0O3S1|!sI-:f1O3S1}!s9$!s?%}!sX-;!sX%~!s{01O3S20!s9$!s?$!s2&!sd/!s2/~!#jF$AhS21f>f\!}^0BQ1Bg00CJS22g00CfS23f0O2S24g00DDS25f0g00D`S26g00E=S27Q11Q!#p>$S28Q!s6&!s%%!#pK$29O1S2:O1O2S2;O2O2S2<!xX%g00E[S2=g00G3S2>Q10Q2:O1S2?!tF%@O1S2Af?O3O2i281z!xF$8!u+2!su'Q2Af@O!y+'8!zWxl!zWn!u34B!y_%B!s>$2Q23f!vS$BQ25f1Q!v['C!sW'=Q2>Q2?!sK%DO1S2EfCO3!unxp!unn!uS'3O2S2FQ25f3!uS+G!uS34O2S2HO1S2IfFO3g00GYS2JfEfa!z{4Q24Q25f0Q26Q!zK%29!z6%K!t+%L!z6+I;S2MQ!yw%NfF!yL,!yr3!sY&Q2NfG!yr~Q1Pfu!yrt!u3-I!yr/!yh'!v5&O!sM'MQ!y^%PfJ!y^zy!y^q!yT'!u?&Q!u?-!yJ$RfMO3Q21fJfb!#3<=K!xn=!sL-L!xn~Q1Pf~!#3b~N!xn'!#3F+EfO!xTyp+01C!uCm!~s,IfR!x=%Qfg!wo>R!x=HS!x=~!u{&H!x@~fU!x@7V!x@}L!x@yYO3Q2JfXfl!#6y=Y!#7GGZ!x@~!x@&Q!#7J~\!x@+!#78'Pf]!x@}U!x@n!#6y'Rf`!}Z%]fm!}4>^!}ZH_!x@~!x@&Z!}Z~fa!}Z7b!x@}^!}ZyeO3g00JSS2S!u,xa!u,hfbQ!tnT!te;?Q1Nfi!$2$32TO1p+01`O3Q1AQ2TO1!u+[fY!t|L!ts@hf_!ts3U!ts%_!ts&U!tsUfP!tkC!tb@gf^fU!tb1V!tb%^!tb&V!tbMfG!tZ:!tQ@ff]fTfK!tQ/W!tQ%]!tQ&W!tQEf>!tI1!t@@ef\fSfJfA!t@,X!t@%\!t@&X!t@=f5!t8$!t/@df[fRfIf@f7!t/'Y!t/%[!t/&Y!t/5fp!t#-!sv1cfZfQfHf?f6fq!sv%Z!sv%Z!sv&Z!sv,fhg00JmS2[!sj0bfYfPfGf>f5fpfhO8S2\!sj%YO3S2]!sm$\O1S2^g00KHS2_Q15ft!sh$6!#NJ$KfS2`Q14f0Q!s-$Q2M!#Oc%ZO2O1!s;%fq!sC'!#P$&Q!sC,!s;,H!s;/!sm'?!sm-i!sX36!sC$1=Q14O1S2aO3O3S2bO3S2cO3S2d!s7%eO3O3!v:&i291l!v5$9Q!uF%r!uF+!t5&uQ!uI+!s`/!s[0n!s[;s!ui1f0Q!tT%!so;l!soKo!sw,c!#]S+!sy7j!sySm!t%,b!#^X-!t'7f!t'[k!s-&i!t;,aO!#_q1!t?0p+01W!xZ,5O2S2fO1f0O6!y5,>O2S2gO1f9O6!sR,GO2S2hO1fB!s</PO2S2iO1fK!sh/YO2S2jO1fT!sR/bO2S2kO1f]O6!|C-<g00LCS2lg00M`S2mQ2kO1Q1<Q!s9$O=S2nQ2j!s9-PZS2oQ1:fpO2!s;%Q2mQ2i!sI'!s4$h!s4,nQ2g!s4,!s`$h!s`0f!{X%2l!$M'52p!}v+eQ2]eQ2[Q1KQ1B!s+'!#d~+!t^%:O3S2q!sG-!sS:h!sS+r!sG'KO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2g00R7S2y!tS&2xQ!s2%2qQ2wp+01K!s@'vQ!sL,u!s2-t!sX'rQ2sfz!uD'K!s=$yO4!s$1Q1AQ2pO1eQ2^e!sC3O4i2:3E!$Hd%:i2;3R!s3&;f1f0O2n200100001012!s/$00i2<1H!sK$<!#89%!sQ$i2=1xn201!sV,12=!sV$>1epB212>i2?3E!$Im%?i2@3R!s3&@!t==!t8-3!sL+!t34!t-'A3E!$Jg%Ai2B3R!s3&B!t-H4!t-EC3E!$Ka%Ci2D3R!s3&D!t-H5!t-EE3E!$L[%Ei2F3R!s3&F!t-H6!t-EG3E!$MU%Gi2H3R!s3&H!t-H7!t-EI2c7!s2$Ii2J2r6!s2$Ji2K2c!s2%Ki2L2r5!s2$Li2M2c!s2%Mi2N2r4!s2$Ni2O2c!s2%Oi2P2r3!s2$Pi2Q2c!s2%Qi2R2r2!s2$Ri2S2c!s2%Si2T2r1!s2$Ti2U2c!s2%Ui2V2r!tv%Vi2W2c!s2%Wi2X2_!{6%Xi2Y2L7!s2$Y!ub'1!v0:i2Z2L6!s2$Z!sR+1!sR;[2L5!s2$[!sRE\2L4!s2$\!sRE]2L!#8h$]!sRE^2L!#A2$^!sRE_2L!$Th$_!sRE`2L!s2%`!sR=i2a2WF!w8$ai2b2EB!s2$bi2c1L!sc$ci2d2bs!s2$do").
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

Lemma stk_wmono' : forall (m m' : mem) lo hi, stk bsegs m lo hi -> wmono bsegs m m' -> stk bsegs m' lo hi.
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
  intros Σ Σ1 m1 Fr k usp a ART1 FRS LV SP0 LU Ha.
  assert (INF : In (Fr, k) (rt_frames RT Σ1)) by (rewrite FRS; left; reflexivity).
  pose proof (af_frames_range RT AF Σ1 m1 Fr k ART1 INF) as (R0 & R1 & R2 & R3).
  pose proof (af_fshadow_apart RT AF Σ1 m1 Fr k ART1 INF) as (SL & SF).
  pose proof (af_sp0_range RT AF Σ1 m1 ART1) as SPR. pose proof (af_sp0_win RT AF Σ1 m1 ART1) as SPW.
  rewrite SP0 in R1, SPR, SPW.
  assert (FSZ : 0 <= fs_size k) by (unfold fs_size; apply Z.shiftl_nonneg; lia).
  assert (SH1 : shad (Fr + fs_size k) <= 2^44 + SHB).
  { unfold shad. assert ((Fr + fs_size k) / 8 <= 2^44) by (apply Z.div_le_upper_bound; ul). lia. }
  assert (SH0 : SHB <= shad Fr) by (unfold shad; assert (0 <= Fr / 8) by (apply Z.div_pos; lia); lia).
  assert (SHM : shad Fr <= shad (Fr + fs_size k)) by (unfold shad; pose proof (Z.div_le_mono Fr (Fr + fs_size k) 8 ltac:(lia) ltac:(lia)); lia).
  destruct Ha as [H|[H|[H|[H|H]]]].
  - split; unfold SHB in *; ul.
  - pose proof (client_static_range a H). split; [destruct R2; unfold SEGTOP_A in *; lia|]. unfold SHB, SEGTOP_A in *. lia.
  - destruct H as (p & n & Hin & Hp). rewrite <- LV in Hin. destruct (R3 p n Hin); destruct (SL p n Hin); split; lia.
  - destruct H as (f & k' & Hin & Hf).
    destruct (af_frames_disj RT AF Σ1 m1 Fr k f k' [] (rt_frames RT Σ) ART1 FRS Hin) as [D|D];
      (destruct (SF f k' ltac:(rewrite FRS; right; exact Hin)) as [E|E]); split; lia.
  - destruct H as (f & k' & Hin & Hf).
    assert (INf : In (f, k') (rt_frames RT Σ1)) by (rewrite FRS; right; exact Hin).
    pose proof (af_fshadow_apart RT AF Σ1 m1 f k' ART1 INf) as (_ & SF').
    destruct (af_frames_disj RT AF Σ1 m1 Fr k f k' [] (rt_frames RT Σ) ART1 FRS Hin) as [D|D].
    + pose proof (Z.div_le_mono (Fr + fs_size k) f 8 ltac:(lia) D). destruct (SF' Fr k INF) as [E|E]; split; unfold shad in *; lia.
    + assert (FSZ' : 0 <= fs_size k') by (unfold fs_size; apply Z.shiftl_nonneg; lia).
      pose proof (Z.div_le_mono (f + fs_size k') Fr 8 ltac:(lia) D). destruct (SF' Fr k INF) as [E|E]; split; unfold shad in *; lia.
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
  lazymatch type of W with evt bsegs _ ?X =>
    let W' := fresh "W'" in
    assert (W' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W);
    clear W; apply (cps_realizes bsegs _ _ _ c (asta_evt' RT AF Σ _ _ _ MST W') Hc); clear W' end.
