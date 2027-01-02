(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/simdjson/fuzz_minifyimpl/lib/Lib/ZBridge.v, with its module paths changed; 1 of its 410 lines of code is new or changed and 2 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/libreac/fuzz_ctrl/proofs/lib/A/Tk/UL/ZBridge.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.S13.Lib Require Import PropExec MState Mem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ZBridge () := KReplay.lz_vm "##MGI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C!sK+4Init5Logic8eq_ind_rI!tT=Z00I!sb19Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3ltbC!uz@;bv_unsigned!sm=pow!vF>Z!uyI1!t-=subI!v>72eq00!u7A9bv_!u5B4lxor!slAD!u}-_in_range!ta83and!w8>2le!vH@!u{=2lt!trA:bv_modulus!sk<6!sG$o!w0=ad!vF=9ltb_spec!z/=7reflect00C4!sl&4Bool!s'$>eq_true_iff_eq!{X83iffK!{5A1!s_,7Classes9MorphismsMtrans_co_!|I$v_impl_m!sE&!s`5?Relation!s6&>iff_Tran!zS%!t9??eq_proper_proxy!w;=ltb_lt!sr?N!u,%sym_co!u-W?Equivalence_PER!sXF!wL%!s\+!w<=list01I!x?'9micromega:ZM!s1';!uj%Proof!#4?>!sr$0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula09!sh6=Ring!ua+7!sQ'!{J,!su35eKind!u|=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op205K!uOA!t8F3!sIE7!sIE1!wG<8B!um&!sH6!zt-CZ!sT$Checker_soundK!#9_:1!srA=!sr0C!zF<4fin!#6b=mod_small!xlF8!wO<6option!x@8!sl35!xdI3!sqF!#@T83not!s?86!#@m$!#:+<mul!#;t?!y]F4!sIE5!tO<>pow_pos_nonneg!#>/74True!#>0=:pow!sf9!wu,:comparison!sp>7!sL%e!wOF7!ty85Fals!tz?7mod_add!y$I1C;9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only7PlainE03S133Lib7ZBridge<zb_lxor_sign!t?~!t?+9zb!#D_&4ELinuxProcessSemantics5Riscv7Prelude6bv_lts!#Bz@7Z_to_bv!{Q=b2z!|289!wz$_i!#4G3!#AM22C9!v;m6Common8PropExec6v_slti".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.





Definition inr64 (e : Z) : Prop := (0 <= e < 2^64)%Z.

Lemma zr_word : forall x : word, inr64 (bv_unsigned x).
Proof. intros x. pose proof (bv_unsigned_in_range 64 x). unfold bv_modulus in *. exact H. Qed.
Lemma zr_bv : forall n (x : bv n), (n <= 64)%N -> inr64 (bv_unsigned x).
Proof.
  intros n x Hn. pose proof (bv_unsigned_in_range n x) as H. unfold bv_modulus, inr64 in *.
  split; [lia|]. apply Z.lt_le_trans with (2 ^ Z.of_N n)%Z; [lia|]. apply Z.pow_le_mono_r; lia.
Qed.
Lemma zr_lit : forall z, (0 <= z < 2^64)%Z -> inr64 z.
Proof. intros; assumption. Qed.
Lemma zr_mod64 : forall e, inr64 (e mod 2^64).
Proof. intros. unfold inr64. apply Z.mod_pos_bound. lia. Qed.
Lemma zr_mod : forall e k, (0 <= k <= 64)%Z -> inr64 (e mod 2^k).
Proof.
  intros e k Hk. unfold inr64. pose proof (Z.mod_pos_bound e (2^k) ltac:(apply Z.pow_pos_nonneg; lia)).
  split; [lia|]. apply Z.lt_le_trans with (2^k)%Z; [lia|]. apply Z.pow_le_mono_r; lia.
Qed.
Lemma zr_mod_any : forall e p, (0 < p <= 2^64)%Z -> inr64 (e mod p).
Proof. intros e p Hp. unfold inr64. pose proof (Z.mod_pos_bound e p ltac:(lia)). lia. Qed.
Lemma zr_land_l : forall a b, inr64 a -> (0 <= b)%Z -> inr64 (Z.land a b).
Proof.
  intros a b [Ha Ha'] Hb. unfold inr64. pose proof (Z.land_nonneg a b) as Hn.
  split; [lia|].
  destruct (Z.eq_dec (Z.land a b) 0) as [->|Hnz]; [lia|].
  destruct (Z.eq_dec a 0) as [->|Haz]. { rewrite Z.land_0_l. lia. }
  apply Z.log2_lt_pow2; [lia|].
  pose proof (Z.log2_land a b ltac:(lia) Hb).
  assert (Z.log2 a < 64)%Z by (apply Z.log2_lt_pow2; lia). lia.
Qed.
Lemma zr_land_r : forall a b, (0 <= a)%Z -> inr64 b -> inr64 (Z.land a b).
Proof. intros. rewrite Z.land_comm. apply zr_land_l; assumption. Qed.

Lemma land_mask_mod : forall e m, (0 <= m < 2^64)%Z -> Z.land e m = Z.land (e mod 2^64) m.
Proof.
  intros e m Hm. apply Z.bits_inj'. intros i Hi. rewrite !Z.land_spec.
  destruct (Z.lt_ge_cases i 64).
  - rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - replace (Z.testbit m i) with false. { rewrite !andb_false_r. reflexivity. }
    symmetry. destruct (Z.eq_dec m 0) as [->|]; [apply Z.bits_0|].
    apply Z.bits_above_log2; [lia|]. apply Z.lt_le_trans with 64%Z; [apply Z.log2_lt_pow2; lia|lia].
Qed.
Lemma zr_land_lit : forall e m, (0 <= m < 2^64)%Z -> inr64 (Z.land e m).
Proof.
  intros e m Hm. rewrite land_mask_mod by exact Hm. apply zr_land_r; [|exact Hm].
  apply Z.mod_pos_bound. lia.
Qed.
Lemma zr_lor : forall a b, inr64 a -> inr64 b -> inr64 (Z.lor a b).
Proof. intros a b Ha Hb. unfold inr64 in *. apply Z_lor_range; lia. Qed.
Lemma zr_lxor : forall a b, inr64 a -> inr64 b -> inr64 (Z.lxor a b).
Proof. intros a b Ha Hb. unfold inr64 in *. apply Z_lxor_range; lia. Qed.
Lemma zr_shiftr : forall a k, inr64 a -> (0 <= k)%Z -> inr64 (Z.shiftr a k).
Proof. intros a k Ha Hk. unfold inr64 in *. apply Z_shiftr_range; lia. Qed.
Lemma zr_div : forall a k, inr64 a -> (0 < k)%Z -> inr64 (a / k).
Proof.
  intros a k [Ha Ha'] Hk. unfold inr64. split. { apply Z.div_pos; lia. }
  apply Z.le_lt_trans with a; [|lia]. apply Z.div_le_upper_bound; [lia|]. nia.
Qed.
Lemma zr_b2z : forall b, inr64 (Z.b2z b).
Proof. intros [|]; cbv; split; congruence. Qed.
Lemma zr_ite : forall (b : bool) x y, inr64 x -> inr64 y -> inr64 (if b then x else y).
Proof. intros [|]; auto. Qed.

Lemma inr64_unsigned_lit : forall e, inr64 e -> bv_unsigned (Z_to_bv 64 e) = e.
Proof. intros e H. apply unsigned_lit. exact H. Qed.

Ltac is_Zlit_zb a := lazymatch a with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end.


Ltac slim := repeat match goal with x := _ : Z |- _ => clearbody x end.

Ltac sassumption := match goal with H : ?T |- ?T => exact H end.
Ltac flia := first [ sassumption | slim; lia | lia | assumption ].


Ltac zrange :=
  lazymatch goal with
  | |- inr64 ?e =>
      lazymatch e with
      | bv_unsigned _ => first [ apply zr_word | apply zr_bv; vm_compute; congruence ]
      | Z.land _ ?mk => first [ is_Zlit_zb mk; apply zr_land_lit; flia
                              | apply zr_land_l; [zrange | zrange_nonneg] | apply zr_land_r; [zrange_nonneg | zrange] ]
      | Z.lor _ _ => apply zr_lor; [zrange | zrange]
      | Z.lxor _ _ => apply zr_lxor; [zrange | zrange]
      | Z.shiftr _ _ => apply zr_shiftr; [zrange | flia]
      | Z.modulo _ (2^64)%Z => apply zr_mod64
      | Z.modulo _ _ => first [ apply zr_mod_any; flia | apply zr_mod; flia ]
      | Z.div _ _ => apply zr_div; [zrange | flia]
      | Z.b2z _ => apply zr_b2z
      | (if _ then _ else _) => apply zr_ite; [zrange | zrange]
      | _ => first [ apply zr_lit; flia
                   | is_var e; progress (unfold e); zrange ]
      end
  | |- (0 <= ?e < _)%Z => change (inr64 e); zrange
  end
with zrange_nonneg :=
  lazymatch goal with
  | |- (0 <= ?e)%Z =>
      first [ apply (proj1 (A:=(0 <= e)%Z) (B:=(e < 2^64)%Z)); change (inr64 e); zrange
            | apply Z.land_nonneg; left; zrange_nonneg
            | apply Z.lor_nonneg; split; zrange_nonneg
            | apply Z.lxor_nonneg; split; zrange_nonneg
            | apply Z.shiftr_nonneg; zrange_nonneg
            | apply Z.shiftl_nonneg; zrange_nonneg
            | flia
            | is_var e; progress (unfold e); zrange_nonneg ]
  end.





Lemma Z_to_bv_mod64 : forall e, Z_to_bv 64 (e mod 2^64) = Z_to_bv 64 e.
Proof.
  intros e. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64)%Z.
  apply Z.mod_mod. lia.
Qed.



Lemma zb_land_pow2_small : forall y k, (0 <= y < 2^k)%Z -> (0 <= k)%Z -> Z.land y (2^k) = 0%Z.
Proof.
  intros y k Hy Hk. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.eq_dec i k) as [->|Hne].
  - rewrite Z.pow2_bits_true by lia. rewrite andb_true_r.
    apply Z.testbit_false; [lia|]. rewrite Z.div_small by lia. reflexivity.
  - rewrite Z.pow2_bits_eqb by lia. replace (k =? i)%Z with false by (symmetry; apply Z.eqb_neq; lia). apply andb_false_r.
Qed.
Lemma zb_lxor_pow2_small : forall y k, (0 <= y < 2^k)%Z -> (0 <= k)%Z -> Z.lxor y (2^k) = (y + 2^k)%Z.
Proof. intros. symmetry. apply Z.add_nocarry_lxor. apply zb_land_pow2_small; assumption. Qed.

Lemma zb_lxor_sign : forall x, (0 <= x < 2^64)%Z -> Z.lxor x (2^63) = ((x + 2^63) mod 2^64)%Z.
Proof.
  intros x Hx. destruct (Z.lt_ge_cases x (2^63)).
  - rewrite zb_lxor_pow2_small by lia. rewrite Z.mod_small by lia. reflexivity.
  - set (y := (x - 2^63)%Z). replace x with (y + 2^63)%Z by lia.
    rewrite <- (zb_lxor_pow2_small y 63) at 1 by lia. rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r.
    replace (y + 2^63 + 2^63)%Z with (y + 1 * 2^64)%Z by lia. rewrite Z.mod_add, Z.mod_small by lia. reflexivity.
Qed.


Lemma zb_signed : forall x : word,
  bv_signed x = (if bv_unsigned x <? 2^63 then bv_unsigned x else bv_unsigned x - 2^64)%Z.
Proof.
  intros x. pose proof (bv_unsigned_in_range 64 x) as Hr. unfold bv_modulus in Hr.
  unfold bv_signed, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64)%Z with (2^64)%Z in *. change (2^64 / 2)%Z with (2^63)%Z.
  destruct (Z.ltb_spec0 (bv_unsigned x) (2^63)).
  - rewrite Z.mod_small by lia. lia.
  - rewrite <- (Z.mod_add _ (-1)) by lia. rewrite Z.mod_small by lia. lia.
Qed.

Lemma bv_eqb_Z : forall x y : word, bv_eqb x y = (bv_unsigned x =? bv_unsigned y)%Z.
Proof. reflexivity. Qed.
Lemma bv_ltu_Z : forall x y : word, bv_ltu x y = (bv_unsigned x <? bv_unsigned y)%Z.
Proof. reflexivity. Qed.

Lemma bv_lts_lxor : forall x y : word,
  bv_lts x y = (Z.lxor (bv_unsigned x) (2^63) <? Z.lxor (bv_unsigned y) (2^63))%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZBridge ()) [] "##yWp%1p%2p%3p'2g0000g000SS10g0011S11Q!s%1g001VS12O1!s$,S13O1S14O1S15Q15g002;S16g002YS17g0037S18Q!s1%WS19g0044S1:Q14f1O2S1;g004^S1<g005;S1=!t=$!t5$S1>Q1=g005YS1?Q!s%0!tV-S1@O1S1AO2S1BO2Q!sy$6>S1CQ1;Q1<Q!sm$Q!tz%DO2S1EO2n010!s#$20000!to%6[S1FQ18Q19f0g0075S1G!tw+HO2Q!u6$7]S1IQ!u9%2O2S1JQ1BO2S1KQ1I!tA$!s4$LO2S1MO3i201zpB0120Q16Q17!t0$7Q19!sj&0O2S1N!s\$Q1NQ1C!s+$!tr7Q!tm'!si-!tK%!s-$C!s+$!s_4S1Of0O2Q1MO3!tV%g008;!uO+Pg008nS1Qg009IS1Rg009eS1SQ1;O2g00:CS1T!vu%:_Q14O1O!un$UQ1PQ1U!uL%g00;HS1Vg00;hS1W!uS&3O2S1X!tr&EO2!u<:!sR$4O2S1Y!v]&ZQ1Y!uI$Y!v&8!s`+!t&%S1[!s1$C!s+$!uy6\O2S1]!xH$!wl$!s]'^O2!v4'!wd'VQ1W!vv,!u&1]!tB$!sH%Y!sH,f0!sm,g00<ES1_!t2'g00<hS1`Q1T!s9'Q1[O2Q1Z!sy$!s?%!uw$5O2!sF&!v@0f1!sF&7O2S1a!u\$a!v4A!sU$6O2S1b!u_&cQ1b!s`$b!s`6!{A$!uN'a!up/!s9%b!s9,O2O3f1!u&$!t%'dQ1_!s4,e!uI$dQ1cO2S1f!t#$!sy%S1g!uh38!uh&S1h!uk-!sA$;O2S1i!ux2:O2S1j!u>$j!t]$S1k!xY3l!uD0i!t-&m!sU&n!s?'j!s?&o!s?&pO2S1q!uS+!t=$9!tm+r!y4'm!{$1!sM$<O2S1sQ1iO2S1t!y{&nO2S1u!ys3o!se-t!sh$WQ1s!t3&v!~j%w!ya-=KS1x!sN$iQ1jO2S1y!s4$mQ1oO2S1zg00=mS1{!s{'yg00>FS1|O3!u>$!s]%!zE$>fS1}p-0Q1{g00?`S1~!tY-!sW'!u>&20f0!u^-vQ1mO2!sL$S21Q21g00@QS22p-0Q21O2O9i215lemma!u3$1g00A=S23!tQ'Q!tr,z!t<,!u>%!tm$A]S24!tm+BX!s1+CJO3S25Q20Q2!wc%!t\%f0O7!t:%Q23!sq'!v~$7g00D<S26g00D\S27O1g00EHS28Q!s3'h!sM%FFS29Q17f2O2f1g00FdS2:Q17O1O4S2;g00GBS2<!s8$g00G`S2=g00HDS2>!s;'HoS2?g00INS2@Q2@g00InS2Ag00JNS2BQ!sQ&Q2?Q!sG$Q!sB$K2S2C!tU%K]S2D!u2$2O2S2Eg00L@S2FQ!s<&!#;Z%2S2GO4g00LgS2HO7Q!t&9Q!s}'MGS2IQ17Q!sx$MjS2J!s?%NMS2K!t$$>O2S2LQ10Q1@O1O3S2MO3S2NQ2FQ!sb&GQ!s:%OO4Q2HO7O7g00O0!tH,AO2S2Pg00ORf0f2g00PDS2Q!x[$|!#4~&g00P^f0f2!y^&dg00QJ!tR$Sf1O3O4S2Ri224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!xu$5i264__x2!s4$!|~%7!z5$Tf0f1O2!yR$Wf0!|}%2SQ1Wf1!s3&TO2O2pB1125!s+$6f0!zx$sO2S2Ui277__arith!tG$7!#5_$Q1pg00QiS2V!~9$E!zr$7Q26!y}$Q!z,&Q!yx%!x,$WQ!yb,RLS2X!x-9!xE>Q2E!wb$M!wT&S2Yg00S0S2ZQ2@O1Q!sz9g00SRS2[!t>V!y?%SO2S2\g00T6S2]Q2E!tN+^g00T]!sh7f3O6S2_O7Q!tk+!tOW\Q2]Q2N!t?&!sSB!zx%!yo$2LQ14O3S2`!zx+O8O8Q2PQ2R!yy%!ym%!yd%!y\'84__p!yj%8S2a!xC&1T!yP+bQ1QQ1R!zw%2S2c!{;%!s:&Q1Wf!#9-%2d!z4%2d!#<'%pB1000!s++!z+'8S2ef0!#7W&EO2Q1if1f9O4!z,&3S2fO6Q1nQ2VQ1mQ1EQ2aQ!s[+s!s[&sf5f:!s[/gO6i292l0!uD$9f0!z7$UAS2hQ1rO1S2i!#:x9sQ1C!t\'S2jO2S2kQ!#:o+g00UZS2l!s[$!#<@$og00V6g00VSS2mQ12O1!sd&nO2S2!#<W%2p!t6,2kQ!#;4+S2q!tY&2oQ2qQ!#;>+kO2S2r!#;>%2oO2S2s!#9E+2rQ!#;4-kO!wR$!#;/%Q!#;&'2k!#;&-!uG%t!#;&2W!t0$!t}$u!#;5'vQ2vQ!#;0%vO2O9!#9k,!t?%!t[-s!#:z-2o!t[$!#:u&Q25Q2tQ2v!#:c%2u!#:c52!#:c'!#3M4;!#3C&Q2=!#3>Yg00W1S2wQ!#8#%`O3S2x!|hO!#8b$Og00WTQ!~}+!x_&O2!sy&yO3S2z!},+!}%A!#7W6Q1Cf!yV'{!|T&SQ1WQ2T!wh&|!#7Y2Q2U!#7D/2pQ2VQ!z7$g00X7S2}Q1>Q1AO2S2~!wK$S!#;G$30!}q'A!#8u%S!}w$!}_%S31!s/'2!sN'!s\$3g00X_S34g00Y;S35!t,%f1!{:$000i2:2H!#AG$:S36Q33Q34!si'B!~m-!sF$7Q!to&DO2S38Q!td,D!td,E!td,9!s/':!t#&!tO&D!tO,!tI';!tI1E!tI3<f1Q2Qg00Y_g00ZE!uZ'O2Q30eS3=O1S3>Q39f4Q!s3%?Q31!#;5:!#;''!#:&<ZfS3@!z'9YO6Q!#:j@!#9<;_!#<$G!#8\&S3A!#:8hI!|,'yO3S3B!|\H3B!tZ0!#:8F!#:0%3C!w>'bg00[JS3D!x;%Q1Qf2Q1T!|F'3E!#:40Q2d!|I%3F!yf%3F!#:5B3Gf!zC+:Q14fAO2S3HO2Q3Hf7f?!#9b&S3Ii2;6__sat!u&%;i2<!s6%1!s6$<i2=!s6%0!s6$=!s<'>!s<%!uf%>!sb%O3O6!#B;$[gS3JQ1oQ!#9H+!z-5!#H~$!z3+!yo;!x8@`g00\HQ2\!wW'6!wS;Q1FQ17Q1EQ1SO3Q!wD'f0!v%'KO4S3L!#=E%gO6i2?1n!x'$?f0O1i2@1bi2A1ri2B1ln10212@12A01021112B1112?!st$@!s+$A!sc$Bf0O1Q2hQ1dO1Q1eQ1fQ!#SY+!#SG,2jQ!#Rd$!#R,%r!#Q469Q1C!#>w&S3M!#O\$3N!#SA&v!s?$!#X#-Q!#>''2u!s\&O!sv,!s`$f0Q1m!sX,S3P!#=h&uQ3P!#=h%2j!#R$$3Q!s4$u!#R$$3R!#<3+3Q!#<3'!sS&!#=h73N!sM+!u6+S!#=h/WQ1v!{X&T!#Qw,3UQ3U!#=h%3U!#=h0!t?&!t[-R!t[,!tz%!#=h13SQ3U!tS$T!#QM5!sZ&Q!#=hxw!#5+&`O3S3VQ2FQ2G!#4,NO!#=8[Q1Cf0!xv&W!#Mt+Q2S!w8&XQ!#Mk4!#=823OQ2!yf&Q2~Q32Q36Q37Q38Q3:Q3;Q3<Q3>Q39Q3?Q31Q3CQ!#4@3BO2S3YO2Q3Yf;f@!#4@+Z!#3R$!#3n$!s+$=!s2-!#3p/nQ3JQ1m!#3k-!}|%[O6Q1pQ2fO6!}:/i!{s&!{h/19Q3M!#E/$3\!#GP,S3]!{l-]!s`&!#G,-3\!sc$T!||/S3^!#G4+3^!|J-kO2S3_!|J&2!|J$`!zm-_!|J0!#G4:3\!|J/!u'%a!|J/3TQ!#G%+3bQ3b!|?'b!|?5!#G%/3`!|?/!#G%53aQ3b!|?&!#G%4!sZ&!|?y!|1&x!|1O!#FC\Q3WQ!#F:&3XQ!#F/O!{uIIi2C!#<,$!{\%C!{A-!{M0!sD%!#<E%Q3LO6!}2UZ!t1MnQ3[O6i2D2n!#EY$Df0O1!#;0K?!sTKQ1Kg00\oS3cQ1JQ!#EbV!#C~;^Q3AO7S3d!#DP'3d!#C$BS3e!xl$!#Ut&0!xk$!#5~%!#Bk$2cQ3!#HM05S3ff0Q1Xf1O!sz%7O2O6Q1^Q3cQ1XQ3eQ!sH%Yf2!sH1!#;0'\Q1OO!#in$^Q1KO2O3ei2E2Hy!sU$Ei2F2Hx!s2$FQ!#u+$0O2g00^`S3gf0O1O6Q1HQ3gf1!s2%F!#`A$`NQ14f1f0O3!t+$LQ1IQ!#t]%!t4&G1y!ut$Gi2H1x!s1$Ho").
Qed.


Lemma bv_lts_zero_r : forall x : word, bv_lts x (Z_to_bv 64 0) = (2^63 <=? bv_unsigned x)%Z.
Proof.
  intros x. unfold bv_lts. rewrite (zb_signed x). change (bv_signed (Z_to_bv 64 0)) with 0%Z.
  pose proof (bv_unsigned_in_range 64 x) as Hx. unfold bv_modulus in Hx. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Hx.
  destruct (Z.ltb_spec0 (bv_unsigned x) (2^63)); apply eq_true_iff_eq; rewrite Z.ltb_lt, Z.leb_le; lia.
Qed.

Lemma bv_lts_zero_l : forall x : word,
  bv_lts (Z_to_bv 64 0) x = ((0 <? bv_unsigned x) && (bv_unsigned x <? 2^63))%Z.
Proof.
  intros x. unfold bv_lts. rewrite (zb_signed x). change (bv_signed (Z_to_bv 64 0)) with 0%Z.
  pose proof (bv_unsigned_in_range 64 x) as Hx. unfold bv_modulus in Hx. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Hx.
  destruct (Z.ltb_spec0 (bv_unsigned x) (2^63)); apply eq_true_iff_eq; rewrite andb_true_iff, !Z.ltb_lt; lia.
Qed.


Lemma v_sltu_b2z : forall x y : word, v_sltu x y = Z_to_bv 64 (Z.b2z (bv_unsigned x <? bv_unsigned y)%Z).
Proof. intros. unfold v_sltu, c_ltu, bv_ltu. destruct (Z.ltb _ _); reflexivity. Qed.
Lemma v_slt_b2z : forall x y : word,
  v_slt x y = Z_to_bv 64 (Z.b2z (Z.lxor (bv_unsigned x) (2^63) <? Z.lxor (bv_unsigned y) (2^63))%Z).
Proof. intros. unfold v_slt, c_lts. rewrite bv_lts_lxor. destruct (Z.ltb _ _); reflexivity. Qed.
Lemma v_sltiu_b2z : forall (x : word) imm, v_sltiu x imm = Z_to_bv 64 (Z.b2z (bv_unsigned x <? bv_wrap 64 imm)%Z).
Proof. intros. unfold v_sltiu. destruct (Z.ltb _ _); reflexivity. Qed.
Lemma v_slti_b2z : forall (x : word) imm,
  v_slti x imm = Z_to_bv 64 (Z.b2z (Z.lxor (bv_unsigned x) (2^63) <? imm + 2^63)%Z).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZBridge ()) [] "##pmp%1p%2p%3p'2g0000g000SS10g0011S11Q!s%1g001VS12O1!s$,S13O1S14O1S15g002YS16g002;S17Q!s1$37S18!s1&WS19g0044S1:Q14f1O2S1;g004^S1<g005;S1=!t=$!t5$S1>Q1=g005YS1?Q!s%0!tV-S1@O1S1AO2S1BO2Q!sy$6>S1CQ1;Q1<Q!sm$Q!tz%DO2S1EO2n010!s#$20000!to%6[S1FQ15Q18!s+$9f0f1O2g00a;S1GQ14!sn$2O!u/$HQ!s9$g009eS1IO2S1J!s|3!sG&aaS1KQ!us$7]S1LQ!uv%2O2S1MQ1BO2S1Ng00;hS1Of1!s8&PO!t8$O3i201zpB0120g008;!vZ&g008nS1Qg009IS1RQ1IQ1;!s>$:CS1S!v#%:_Q14!sn$2Q!w[';HS1TQ1OQ!tL&Q1EO2Q16Q!uu1!s/$6!s/$!t~$3O2S1U!tl&VQ1UQ1C!s+$!vn4f!t<$HQ!v09Q!v'$f0Q1Of2!su&W!uc'!u^+<ES1X!tp'g00<hS1YQ1S!u',9!s1'O2Q1V!t|$!sG%!t|$4O!t&%!uK8f1!sL&6O2S1Z!u?$Z!u?$S1[!uB25!uBEQ!vm&Z!uD&\!sq&]Q1Of5!tr&!uV%f1!tq,5!tq&S1^!wb%Q1\!wM7!sS$7O2S1_!u#%`!v{I6!tH-S1a!v{'Q1XQ1Z!tL%!vO%!s3&9!s0&O2Q1`!vn38O2S1bf7!vp1f1!tY7S1c!v=1O!sk&:!uh+dQ1Of9!s3&eO2S1f!v?59O2S1g!tI%h!u,$dQ!sS%i!tj'!s7%Q1fO2S1j!t;0;!t;+kQ1Of:!s3&lO2S1m!uU-!sV'<!sV+nQ1Of;!s3&oO2S1p!uk'H!uO+f1!vv%qO3S1r!u,&!sr'=O2S1s!sh&tQ1Of<!s3&uO2S1vg00PDS1w!sz$!sw&g00>FS1x!s}%yO2S1zi212l1!w~$1f0O1g00UAS1{Q1vO1S1|g00b>S1}!tm5g00b]!sq%~O3S!|b$X7S21Q1>Q1AO2S22!u%$IQ1>O2S23Q!#3J%AO!s?+BO2pB1000S24!s/'5!sN'!s\$6g00X_S27g00Y;S28!t,%f1!z+$000i222Ha!u8$2S29Q26Q27!si'!t-+pB1!sF$:Q!to&DO2S2;Q!td,D!td,E!td,<!s/'=!t#&!tO&D!tO,!tI'>!tI1E!tI3?f1Q1wg00Y_g00ZE!uZ'O2Q23eS2@O1S2AQ2<f4Q!s3%BQ24p-0!}i$6g00D<S2Cg00D\S2D!wr$EHS2EQ!s3'h!sM%FFS2FQ16f2O2f1g00FdS2GQ16O1O4S2Hg00GBS2I!s8$g00RLS2Jg00HDS2K!s;'HoS2Lg00INS2MQ2Mg00InS2Ng00ZfS2OQ!sQ&Q2LQ!sG$Q!sB$JNS2P!sB:K2S2Q!tq%MGS2R!s1%K]S2S!uY$2O2S2Tg00MjS2U!sD%NMS2V!sD$!x|$WQ10Q1@O1O3S2XO3S2Yg00L@S2ZQ!sw$Q!sr&!#=z%2S2[Q!sO%\O4g00LgS2]O7S2^O6g00S0S2_Q2MO1Q2J!u,7Q!uD9Q!u?$Q2TQ2ZQ2[O4Q!s|%`Q!su&g00T]S2a!sc7f4O6S2bO8O8g00O0!sJ,NO2S2cg00ORf0f2Q1wQ18Q1x!#5j%8g00P^f!#;E%xO3dg00QJ!ug$If1O3O4S2di234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x!~b%6i274__x2!s4$7i284__p!sB%8!zI+!#48$f0!#3x$2eQ1PO2S2fg00[JS2g!{^%Q1Sf1f!xC$hf4!{r+!{x'6!s+$7!s+$8f0Q2gfD!#53%EO2f7f;O5S2ii297__arith!t~$9i2:6__sat4!s6$:i2;!s6%2!s6$;i2<!s6%1!s6$<!s<'=!s<%3!s6$=!sb%O2i2>1n!uU$>f0O1i2?1bi2@1ri2A1ln11212?12@00021112A1112>!sd$?!s+$@i2B2l!~c%Bf0O1Q1{Q1hO1Q1iQ1jQ!#8X+!#81'JQ1qO3S2jf1Q1vQ!#6[+JQ1yO3S2kQ22Q25Q29Q2:Q2;Q2=Q2>Q2?Q!~~$Q!~w1Q2C!~`$Q!~h&Q2HQ!~;&!{;<^Q!{]C!~?8Q2`O6!sa,!{%$Q2cQ2d!z'%!yw%!yn%!yf%!y^%!yV32fQ2hQ!y?'!y3CQ2i!xi%!w{%!x?%!xK/!xA1!wQ/|Q!#;I%~O2S2li2C2n!wr%Cf0O1!xNG!y3,n10!sT'1!sT;Q1]g00QiS2mQ1\Q1E!uk&!wj4FQ16f1O2S2n!wtD!#41EX!#41'o!xIBg00SRS2p!t9V!#7/$IO2S2qg00T6S2rQ2T!tI+sQ!#5G93O6S2tO7!ti,!tMWqQ2rQ2Y!t=&!sSBY!v5$U!s2$WQ14O3S2u!sa&O7!zwJ!zq+S!#5C'vQ1Q!#=y$!x+%w!#73$!s:&Q1W!#?,%WQ1EO2!#>B,!{A18f0!sM$_!#M2%_f1f5O!tP%9O3O!tN%A!#3W'^!#By$Z!t\$!#J'$\g00V6g00VSS2xQ12O1!#J5$2yO2S2z!s3&{Q!#Ih5C!tH'f6O2S2|!#If8!#IH'S2}!#J_%2zQ2}Q1XQ1[!#IW-[!#IW'[!#IW%2|!#G$,CQ1b!t=%!#IU,!#I94dQ!u1%~!#HS$30!#I$/CQ1g!sk%8O2S31Q1XQ!sQ+!tX'!s7&Q30O2S33!t$'k!t$$Q1lO2S34!#Hj0n!sB&oO2S35Q!#H9-t!sA&uO2S36Q!#S+%!#85'36O1S37Q1}Q20!#7Z~!#78>!{l@!#AI$Yg00WT!}y,!yD&O2Q2uO3O3S38!|<$\!~$'39!#85-!#4DTg00W1!#4L&uO3!#A\03:!#99e!wh%2e!wh&PO2S3;Q!#?b,Q1Cf!{w%f2O2S3<!#9]v!#9<P!~,+31O1Q32Q33Q!zL+35Q2jf1Q36!yf$!#>B~!wo$39!#>BY3:!#>Bg3;Q3<!#>B~!w5&37Q2li2D2n!#FE$D!wyPC!#>7K2{Q2mQ2zQ1E!x%N!w~4n!~f[o!}iF!#<d9t!#?IG!#<+&S3=!#=`g38!#=`G!#4J%!#=R[2v!~t-Qf2Q1S!~v&S3>!#=Q/OQ1W!#9x$3?!#=\$3?!#=\E!sc%sO2Q1sf7f;!#=\&!zP-<i2E!#KE$0!s6$E!zx5O3O6!#Dk$[gQ1\Q!#=h+!y:5!#Tz$!y?,!#8hVug00\HQ2q!vv'6!vr;Q1F!}i$EQ1IO3!}h,!uA%9O4!#@;%!#GJMNg00\oQ1M!{iZ!z2:sQ3=O7S3@!z\+3@!yBC!uQ$!#CX&0!xe$f0!xd&Q1QQ2wQ3>!#Zi/6f0Q1Uf1O!#Q#$9O2O6i2F2Hx!s6$Fg0075!#jb+^`f1O1O!#Bb%g00c=f1!t8%!#A5-LQ1!#aG$Q2e!#fJ&ei2G3imm!tx$Gi2H1x!s1$Ho").
Qed.


Lemma zb_b2z_if : forall b, Z.b2z b = (if b then 1 else 0)%Z.
Proof. intros [|]; reflexivity. Qed.
Lemma zb_b2z_nonzero : forall b, Z.b2z b <> 0%Z <-> b = true.
Proof. intros [|]; cbv; split; congruence. Qed.
Lemma zb_b2z_zero : forall b, Z.b2z b = 0%Z <-> b = false.
Proof. intros [|]; cbv; split; congruence. Qed.
Lemma zb_b2z_eqb0 : forall b, (Z.b2z b =? 0)%Z = negb b.
Proof. intros [|]; reflexivity. Qed.
Lemma zb_b2z_range : forall b, (0 <= Z.b2z b <= 1)%Z.
Proof. intros [|]; cbv; split; congruence. Qed.






Lemma zb_land_mask : forall x k, (0 <= k)%Z -> Z.land x (2^k - 1) = (x mod 2^k)%Z.
Proof. intros. rewrite <- Z.land_ones by lia. unfold Z.ones. rewrite Z.shiftl_1_l. f_equal. Qed.
Lemma zb_land_mask_l : forall x k, (0 <= k)%Z -> Z.land (2^k - 1) x = (x mod 2^k)%Z.
Proof. intros. rewrite Z.land_comm. apply zb_land_mask. assumption. Qed.

Lemma zb_shiftl_mul : forall x k, (0 <= k)%Z -> Z.shiftl x k = (x * 2^k)%Z.
Proof. intros. apply Z.shiftl_mul_pow2. assumption. Qed.
Lemma zb_shiftr_div : forall x k, (0 <= k)%Z -> Z.shiftr x k = (x / 2^k)%Z.
Proof. intros. apply Z.shiftr_div_pow2. assumption. Qed.


Lemma zb_shl_shr : forall x k, (0 <= x)%Z -> (0 < k < 64)%Z ->
  Z.shiftr ((Z.shiftl x k) mod 2^64) k = (x mod 2^(64 - k))%Z.
Proof.
  intros x k Hx Hk. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  replace (2^64)%Z with (2^(64-k) * 2^k)%Z by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  rewrite Z.mul_mod_distr_r by lia. apply Z.div_mul. lia.
Qed.

Lemma zb_shr_shl : forall x k, (0 <= x)%Z -> (0 <= k)%Z ->
  Z.shiftl (Z.shiftr x k) k = (x - x mod 2^k)%Z.
Proof.
  intros x k Hx Hk. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  pose proof (Z.div_mod x (2^k) ltac:(lia)). lia.
Qed.

Lemma zb_lor_eq0 : forall a b, (Z.lor a b = 0)%Z <-> (a = 0 /\ b = 0)%Z.
Proof. intros. apply Z.lor_eq_0_iff. Qed.
Lemma zb_lor_eqb0 : forall a b, (0 <= a)%Z -> (0 <= b)%Z -> (Z.lor a b =? 0)%Z = ((a =? 0) && (b =? 0))%Z.
Proof.
  intros a b Ha Hb. apply eq_true_iff_eq. rewrite andb_true_iff, !Z.eqb_eq. apply Z.lor_eq_0_iff.
Qed.
Lemma zb_lxor_eq0 : forall a b, (Z.lxor a b = 0)%Z <-> a = b.
Proof. intros. apply Z.lxor_eq_0_iff. Qed.
Lemma zb_lxor_eqb0 : forall a b, (Z.lxor a b =? 0)%Z = (a =? b)%Z.
Proof.
  intros. apply eq_true_iff_eq. rewrite !Z.eqb_eq. apply Z.lxor_eq_0_iff.
Qed.
Lemma zb_land_lor_distr_l : forall a b m, Z.land (Z.lor a b) m = Z.lor (Z.land a m) (Z.land b m).
Proof. intros. apply Z.land_lor_distr_l. Qed.


Lemma zb_lxor_ones : forall x, (0 <= x < 2^64)%Z -> Z.lxor x 18446744073709551615 = (18446744073709551615 - x)%Z.
Proof.
  intros x Hx. change 18446744073709551615%Z with (Z.ones 64).
  pose proof (Z.add_lnot_diag x).
  assert (E : Z.lxor x (Z.ones 64) = ((Z.lnot x) mod 2^64)%Z).
  { rewrite <- Z.land_ones by lia. apply Z.bits_inj'. intros i Hi.
    rewrite Z.lxor_spec, Z.land_spec, Z.lnot_spec by lia.
    destruct (Z.lt_ge_cases i 64).
    - rewrite Z.ones_spec_low by lia. rewrite xorb_true_r, andb_true_r. reflexivity.
    - rewrite Z.ones_spec_high by lia. rewrite xorb_false_r, andb_false_r.
      destruct (Z.eq_dec x 0) as [->|]; [apply Z.bits_0|].
      apply Z.bits_above_log2; [lia|]. apply Z.lt_le_trans with 64%Z; [apply Z.log2_lt_pow2; lia|lia]. }
  rewrite E. unfold Z.ones. rewrite Z.shiftl_1_l. change (Z.pred (2^64)) with (2^64 - 1)%Z.
  replace (Z.lnot x) with (-x - 1)%Z by lia.
  rewrite <- (Z.mod_add _ 1) by lia. rewrite Z.mod_small by lia. lia.
Qed.

Ltac mlia := Z.div_mod_to_equations; lia.






Ltac zb_fold_lits :=
  repeat match goal with
  | |- context [Z.shiftr ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.shiftr a b) in change (Z.shiftr a b) with v
  | |- context [Z.shiftl ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.shiftl a b) in change (Z.shiftl a b) with v
  | |- context [Z.land ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.land a b) in change (Z.land a b) with v
  | |- context [Z.lor ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.lor a b) in change (Z.lor a b) with v
  | |- context [Z.lxor ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.lxor a b) in change (Z.lxor a b) with v
  | |- context [Z.modulo ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.modulo a b) in change (Z.modulo a b) with v
  | |- context [Z.pow ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.pow a b) in change (Z.pow a b) with v
  | |- context [Z.sub ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.sub a b) in change (Z.sub a b) with v
  | |- context [bv_wrap ?n ?z] => is_Zlit_zb z; let v := eval vm_compute in (bv_wrap n z) in
        replace (bv_wrap n z) with v by (vm_compute; reflexivity)
  | |- context [Z_to_bv 64 ?z] => is_Zlit_zb z;
        lazymatch eval vm_compute in (Z.leb 18446744073709551616 z) with true => idtac end;
        let v := eval vm_compute in (z mod 18446744073709551616)%Z in
        replace (Z_to_bv 64 z) with (Z_to_bv 64 v) by (apply bv_eq; vm_compute; reflexivity)
  end.


Lemma unsigned_lit_land : forall e, bv_unsigned (Z_to_bv 64 e) = Z.land e 18446744073709551615.
Proof. intros. rewrite unsigned_lit_wrap. change 18446744073709551615%Z with (Z.ones 64). symmetry. apply Z.land_ones. lia. Qed.
Lemma Z_to_bv_land64 : forall e, Z_to_bv 64 (Z.land e 18446744073709551615) = Z_to_bv 64 e.
Proof. intros. rewrite <- unsigned_lit_land. apply Z_to_bv_bv_unsigned. Qed.
Lemma zb_shl_shr_land : forall x k, (0 <= x)%Z -> (0 < k < 64)%Z ->
  Z.shiftr (Z.land (Z.shiftl x k) 18446744073709551615) k = Z.land x (2^(64 - k) - 1).
Proof.
  intros x k Hx Hk. change 18446744073709551615%Z with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite zb_shl_shr, <- zb_land_mask by lia. reflexivity.
Qed.

Ltac zs_wrap e := rewrite (unsigned_lit_wrap e).
Ltac zs_wrap_in e H := rewrite (unsigned_lit_wrap e) in H.
Ltac zs_idioms :=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
Ltac zs_idioms_in H :=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.

Ltac zs_wrap_land e := rewrite (unsigned_lit_land e).
Ltac zs_wrap_land_in e H := rewrite (unsigned_lit_land e) in H.
Ltac zs_idioms_land :=
  match goal with
  | |- context [Z.shiftr (Z.land (Z.shiftl ?x ?k) 18446744073709551615) ?k] =>
      rewrite (zb_shl_shr_land x k) by (first [lia | zrange_nonneg])
  end.
Ltac zs_idioms_land_in H :=
  match type of H with
  | context [Z.shiftr (Z.land (Z.shiftl ?x ?k) 18446744073709551615) ?k] =>
      rewrite (zb_shl_shr_land x k) in H by (first [lia | zrange_nonneg])
  end.


Ltac zsimp :=
  rewrite ?v_sltu_b2z, ?v_slt_b2z, ?v_sltiu_b2z, ?v_slti_b2z;
  cbv delta [zxb];
  zb_fold_lits;
  repeat match goal with
  | |- context [bv_unsigned (Z_to_bv 64 ?e)] =>
      first [ rewrite (inr64_unsigned_lit e) by zrange
            | zs_wrap e ]
  | |- _ => progress zs_idioms
  end; zb_fold_lits.

Ltac zb_fold_lits_in H :=
  repeat match type of H with
  | context [Z.shiftr ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.shiftr a b) in change (Z.shiftr a b) with v in H
  | context [Z.shiftl ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.shiftl a b) in change (Z.shiftl a b) with v in H
  | context [Z.land ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.land a b) in change (Z.land a b) with v in H
  | context [Z.lor ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.lor a b) in change (Z.lor a b) with v in H
  | context [Z.lxor ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.lxor a b) in change (Z.lxor a b) with v in H
  | context [Z.pow ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.pow a b) in change (Z.pow a b) with v in H
  | context [Z.sub ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.sub a b) in change (Z.sub a b) with v in H
  | context [bv_wrap ?n ?z] => is_Zlit_zb z; let v := eval vm_compute in (bv_wrap n z) in
        replace (bv_wrap n z) with v in H by (vm_compute; reflexivity)
  end.

Ltac zsimp_in H :=
  rewrite ?v_sltu_b2z, ?v_slt_b2z, ?v_sltiu_b2z, ?v_slti_b2z in H;
  cbv delta [zxb] in H;
  zb_fold_lits_in H;
  repeat match type of H with
  | context [bv_unsigned (Z_to_bv 64 ?e)] =>
      first [ rewrite (inr64_unsigned_lit e) in H by zrange
            | zs_wrap_in e H ]
  | _ => progress (zs_idioms_in H)
  end; zb_fold_lits_in H.


Ltac decide_tests :=
  repeat match goal with
  | |- context [Z.eqb ?x ?y] =>
      first [ rewrite (proj2 (Z.eqb_eq x y)) by mlia | rewrite (proj2 (Z.eqb_neq x y)) by mlia ]
  | |- context [Z.ltb ?x ?y] =>
      first [ rewrite (proj2 (Z.ltb_lt x y)) by mlia | rewrite (proj2 (Z.ltb_ge x y)) by mlia ]
  | |- context [Z.leb ?x ?y] =>
      first [ rewrite (proj2 (Z.leb_le x y)) by mlia | rewrite (proj2 (Z.leb_gt x y)) by mlia ]
  end; cbn [andb orb negb].


Lemma b2z_word_nez : forall b, negb (bv_eqb (Z_to_bv 64 (Z.b2z b)) (Z_to_bv 64 0)) = b.
Proof. intros [|]; reflexivity. Qed.
Lemma b2z_word_eqz : forall b, bv_eqb (Z_to_bv 64 (Z.b2z b)) (Z_to_bv 64 0) = negb b.
Proof. intros [|]; reflexivity. Qed.


Ltac zr_pose e := let H := fresh "R" in assert (H : inr64 e) by zrange; unfold inr64 in H.


Ltac zb_masks :=
  repeat match goal with
  | |- context [Z.land ?x ?m] =>
      is_Zlit_zb m;
      let k := eval vm_compute in (Z.log2 (m + 1)) in
      let m' := eval vm_compute in (2 ^ k - 1)%Z in
      constr_eq m m';
      let p := eval vm_compute in (2 ^ k)%Z in
      replace (Z.land x m) with (x mod p)%Z by (symmetry; change m with (2^k - 1)%Z; change p with (2^k)%Z; apply zb_land_mask; lia)
  | H : context [Z.land ?x ?m] |- _ =>
      is_Zlit_zb m;
      let k := eval vm_compute in (Z.log2 (m + 1)) in
      let m' := eval vm_compute in (2 ^ k - 1)%Z in
      constr_eq m m';
      let p := eval vm_compute in (2 ^ k)%Z in
      replace (Z.land x m) with (x mod p)%Z in H by (symmetry; change m with (2^k - 1)%Z; change p with (2^k)%Z; apply zb_land_mask; lia)
  end.


Ltac pose_word_ranges :=
  repeat match goal with
  | |- context [bv_unsigned ?x] =>
      lazymatch goal with
      | _ : (0 <= bv_unsigned x < _)%Z |- _ => fail
      | _ => pose proof (zr_word x : (0 <= bv_unsigned x < 2^64)%Z)
      end
  | _ : context [bv_unsigned ?x] |- _ =>
      lazymatch goal with
      | _ : (0 <= bv_unsigned x < _)%Z |- _ => fail
      | _ => pose proof (zr_word x : (0 <= bv_unsigned x < 2^64)%Z)
      end
  end.


Ltac zb_bits_norm :=
  intros;
  rewrite ?Z.land_lor_distr_l in *;
  rewrite ?Z.lor_eq_0_iff in *;
  rewrite ?zb_lxor_eq0 in *;
  zb_masks;
  rewrite ?Z.shiftr_div_pow2 in * by lia;
  zb_fold_lits.

Ltac blia := zb_bits_norm; pose_word_ranges; mlia.


Ltac decide_tests_b :=
  repeat match goal with
  | |- context [Z.eqb ?x ?y] =>
      first [ rewrite (proj2 (Z.eqb_eq x y)) by blia | rewrite (proj2 (Z.eqb_neq x y)) by blia ]
  | |- context [Z.ltb ?x ?y] =>
      first [ rewrite (proj2 (Z.ltb_lt x y)) by blia | rewrite (proj2 (Z.ltb_ge x y)) by blia ]
  | |- context [Z.leb ?x ?y] =>
      first [ rewrite (proj2 (Z.leb_le x y)) by blia | rewrite (proj2 (Z.leb_gt x y)) by blia ]
  end; cbn [andb orb negb].

Lemma zb_negb_eqb0 : forall x, (0 <= x)%Z -> negb (x =? 0)%Z = (0 <? x)%Z.
Proof. intros x Hx. destruct (Z.eqb_spec x 0); destruct (Z.ltb_spec0 0 x); cbn; try reflexivity; exfalso; lia. Qed.


Lemma Z_to_bv_eqm : forall e1 e2, (e1 mod 2^64 = e2 mod 2^64)%Z -> Z_to_bv 64 e1 = Z_to_bv 64 e2.
Proof. intros e1 e2 H. rewrite <- (Z_to_bv_mod64 e1), <- (Z_to_bv_mod64 e2), H. reflexivity. Qed.

Ltac word_eq_tac :=
  first [ exact eq_refl
        | f_equal; lia
        | apply Z_to_bv_eqm; Z.div_mod_to_equations; lia
        | apply bv_eq; rewrite ?Z_to_bv_unsigned; cbn; lia ].
