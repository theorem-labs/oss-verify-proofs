(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/AS/AsanPopFree.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 17 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: its instruction words PW0-PW7 and their decode facts PD0-PD7 are moved to AS/AsanPopFree_code.v, which it requires; PW0-PW7 and PD0-PD7 here are names for them. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import PropExec CatExec CatSim SeqExec StoreOk SymExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AxSymExec3Sound.
From Stdlib Require Import FunctionalExtensionality.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import LiaFastAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AsanPopFree () := KReplay.lz_vm "#$+bC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH/!uH4Z!sf45Logic2eq00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS8PropExec4getrK!uPD!ve>1Z!v^/!u--4True01C!t'@4BvWf!sIA7Z_to_bvC56Stdlib6ZArith6BinInt1Z2le!tm@1!s`<3add!sC=mul!tB>t!s_=pow!xx<4bool00!{l;?!s<2>!{|$!sE+8store_ok!tK=subK!tK;3nat!wt4!sE21K!u1A1!zc83and!z~<x00I!z~q6CatSim6msteps!|,~mkst!t'r;AsanPopFree>asanreflect_fx!xD=ltb!tUr7CatExec6wbytes!zOZ@word_to_le_!sn%!u9<divC!yQ8not!s?88eq_ind_r!sz<6shiftr!#3F@;bv_unsignedK!#6_:!#3&<?!t2%_div_pow2!sO<>pow_pos_nonnegI!#5j<0!sj<:pow!sf9!}=,:comparison!sp>7!sL%e!~+=list01I4!sg&9micromega:ZM!s1';!s|%!z+$!#:}=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!sXA=!sX0C!xO<4findC:!#6E{;!s-&Loop8u64_of_Z!{`B2K!{`M2!whD5Psatz06!sOK!tLO1!|f@3!sD@2!|fF8!zaE3!sIE2!{+I5!spE7!x$<!#Gm&!uLG5!#>Rz6v_srli!#6x;4lxo!#:1A7bv_wrap!sLA9bv_!#:U$!|Ir?AxSymExec3Sound4AX2S;lxor_ones64!~$69SatDivModCZ_div!#:D%!s,&!#9}<div_mo!#H4<6modulo!sF<=mod_pos_boundK!#;[F2!xhr9LiaFastAS9zify_done!~FK5!sOK7!{~E!{8~_xori!#E7r!yz&:v_addi_lit!u7~addi!#DVAl!#T'=N00!}CA5bv_eqC3!sJ%7tactics<f_equal_help!x0E4!#5zH!#S:A@!#Ro%!#FT'!#F:Al_mul!#F:$!#5i}lli!#I<76!#I<$!#3Y'!tr&4Zdiv?Z_!~=$lus_ful!#Su<?add!sQ$idemp_r!#8NE7!#HO75False!#P?|5!zH$!#K,9x01!wH|regup!tG93and01K!#T0~02!#`eH6!|T$b!u|{9step!#=4$!#Tb|3PW0!#XrA2!tM~3PD0!v^~ep!#8Zv!v^21!v>~3PD1!v>~ep!#9a$!v>~PW!yV~e3PD2!}6~ep!#8Y$!v>~PW3!v>~3PD3!v>{8!yV'!v=~3PW4!v=~3PD!t,s!#DW&;!yT%w_val!v?~3PW5!v?~3PD!#Hw{9getr_same!#BI79False_in!yv~e3PW6!v]~3PD6!v]{4btg!#KJ{<!z|$bltu_tk!wF~3PW7!wF~3PD7!vA{5c_ltu!#I2E:!sJ<!#eV$!#[FF!#>C{:!};$other!#P_<!#~v+0!#z:?3!#He~s!u{t!#7Q&8btgt!#U$~!|\-ft".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.

Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.

Local Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require AsanPopFree_code.
Definition PW0 : bv 32 := AsanPopFree_code.PW0.
Definition PW1 : bv 32 := AsanPopFree_code.PW1.
Definition PW2 : bv 32 := AsanPopFree_code.PW2.
Definition PW3 : bv 32 := AsanPopFree_code.PW3.
Definition PW4 : bv 32 := AsanPopFree_code.PW4.
Definition PW5 : bv 32 := AsanPopFree_code.PW5.
Definition PW6 : bv 32 := AsanPopFree_code.PW6.
Definition PW7 : bv 32 := AsanPopFree_code.PW7.

Definition PD0 := AsanPopFree_code.PD0.
Definition PD1 := AsanPopFree_code.PD1.
Definition PD2 := AsanPopFree_code.PD2.
Definition PD3 := AsanPopFree_code.PD3.
Definition PD4 := AsanPopFree_code.PD4.
Definition PD5 := AsanPopFree_code.PD5.
Definition PD6 := AsanPopFree_code.PD6.
Definition PD7 := AsanPopFree_code.PD7.

Fixpoint pf_mem (mem : word -> option byte) (e c s i : Z) (k : nat) : word -> option byte :=
  match k with
  | O => mem
  | S k' => pf_mem (wbytes mem (Z_to_bv 64 (e - 4 * (i + 1))) (word_to_le_bytes 4 (Z_to_bv 64 (c / 16))))
                   e (c + s) s (i + 1) k'
  end.

Fixpoint pf_bytes (c s : Z) (k : nat) : list byte :=
  match k with
  | O => []
  | S k' => Z_to_le_bytes 4 ((c + Z.of_nat k' * s) / 16) ++ pf_bytes c s k'
  end.

Lemma pf_bytes_length : forall c s k, length (pf_bytes c s k) = (4 * k)%nat.
Proof. intros c s k. induction k as [|k IH]; cbn [pf_bytes length]; [reflexivity|]. rewrite length_app, length_Z_to_le_bytes, IH. lia. Qed.

Lemma pf_bytes_nth : forall c s k j t,
  (0 <= j < Z.of_nat k)%Z -> (t < 4)%nat ->
  nth (Z.to_nat (4 * j) + t) (pf_bytes c s k) (Z_to_bv 8 0) = nth t (Z_to_le_bytes 4 ((c + (Z.of_nat k - 1 - j) * s) / 16)) (Z_to_bv 8 0).
Proof.
  intros c s k. induction k as [|k IH]; intros j t Hj Ht; [lia|].
  cbn [pf_bytes]. rewrite Nat2Z.inj_succ in *.
  destruct (Z.eq_dec j 0) as [->|Hj0].
  - rewrite app_nth1 by (rewrite length_Z_to_le_bytes; lia). replace (Z.to_nat (4 * 0) + t)%nat with t by lia. f_equal. f_equal. f_equal. lia.
  - rewrite app_nth2 by (rewrite length_Z_to_le_bytes; lia). rewrite length_Z_to_le_bytes.
    replace (Z.to_nat (4 * j) + t - 4)%nat with (Z.to_nat (4 * (j - 1)) + t)%nat by lia.
    rewrite IH by lia. f_equal. f_equal. f_equal. lia.
Qed.

Lemma pf_bytes_cell : forall c s k j,
  (0 <= j < Z.of_nat k)%Z ->
  firstn 4 (skipn (Z.to_nat (4 * j)) (pf_bytes c s k)) = Z_to_le_bytes 4 ((c + (Z.of_nat k - 1 - j) * s) / 16).
Proof.
  intros c s k. induction k as [|k IH]; intros j Hj; [lia|].
  cbn [pf_bytes]. rewrite Nat2Z.inj_succ in *.
  destruct (Z.eq_dec j 0) as [->|Hj0].
  - replace (Z.to_nat (4 * 0)) with 0%nat by lia. rewrite skipn_O. rewrite firstn_app, length_Z_to_le_bytes, Nat.sub_diag, firstn_O, app_nil_r.
    rewrite firstn_all2 by (rewrite length_Z_to_le_bytes; lia). f_equal. f_equal. lia.
  - rewrite skipn_app, length_Z_to_le_bytes. rewrite skipn_all2 by (rewrite length_Z_to_le_bytes; lia). cbn [app].
    replace (Z.to_nat (4 * j) - 4)%nat with (Z.to_nat (4 * (j - 1)))%nat by lia.
    rewrite IH by lia. f_equal. f_equal. lia.
Qed.

Definition popfree_spec (SEGS : list Segment) (p : Z) : Prop :=
  forall regs mem (i e c s n : Z),
    getr regs 10%bv = Z_to_bv 64 i -> getr regs 11%bv = Z_to_bv 64 e -> getr regs 12%bv = Z_to_bv 64 c ->
    getr regs 21%bv = Z_to_bv 64 s -> getr regs 19%bv = Z_to_bv 64 n ->
    (0 <= i < n)%Z -> (4 * n <= e < 2 ^ 64)%Z -> (0 <= c)%Z -> (0 <= s)%Z -> (c + (n - i) * s < 2 ^ 64)%Z ->
    store_ok SEGS mem (Z_to_bv 64 (e - 4 * n)) (Z.to_nat (4 * (n - i))) = true ->
    exists regs',
      msteps SEGS (mkst regs (Z_to_bv 64 p) mem (seg_rom SEGS))
                  (mkst regs' (Z_to_bv 64 (p + 32)) (wbytes mem (Z_to_bv 64 (e - 4 * n)) (pf_bytes c s (Z.to_nat (n - i)))) (seg_rom SEGS))
      /\ getr regs' 10%bv = Z_to_bv 64 n /\ getr regs' 12%bv = Z_to_bv 64 (c + (n - i) * s)
      /\ getr regs' 14%bv = Z_to_bv 64 ((c + (n - i - 1) * s) / 16) /\ getr regs' 15%bv = Z_to_bv 64 (e - 4 * n)
      /\ (forall r : bv 5, r <> 10%bv -> r <> 12%bv -> r <> 14%bv -> r <> 15%bv -> getr regs' r = getr regs r).

Section PopFreeLoop.
Variable segs : list Segment.
Variable p : Z.
Hypothesis Hp : (28 <= p)%Z /\ (p + 32 < 2 ^ 64)%Z.
Hypothesis HF0 : fetch_word segs (Z_to_bv 64 p) = Some PW0.
Hypothesis HF1 : fetch_word segs (Z_to_bv 64 (p + 4)) = Some PW1.
Hypothesis HF2 : fetch_word segs (Z_to_bv 64 (p + 8)) = Some PW2.
Hypothesis HF3 : fetch_word segs (Z_to_bv 64 (p + 12)) = Some PW3.
Hypothesis HF4 : fetch_word segs (Z_to_bv 64 (p + 16)) = Some PW4.
Hypothesis HF5 : fetch_word segs (Z_to_bv 64 (p + 20)) = Some PW5.
Hypothesis HF6 : fetch_word segs (Z_to_bv 64 (p + 24)) = Some PW6.
Hypothesis HF7 : fetch_word segs (Z_to_bv 64 (p + 28)) = Some PW7.

Definition iter_regs (regs : bvmap 5 word) (i e c s : Z) : bvmap 5 word :=
  regupd (regupd (regupd (regupd regs 14 (Z_to_bv 64 (c / 16))) 10 (Z_to_bv 64 (i + 1)))
                 15 (Z_to_bv 64 (e - 4 * (i + 1)))) 12 (Z_to_bv 64 (c + s)).

Ltac red_if :=
  repeat match goal with
  | |- context [if bv_eqb ?a ?b then ?x else ?y] =>
      let v := eval vm_compute in (bv_eqb a b) in
      lazymatch v with
      | true => change (if bv_eqb a b then x else y) with x
      | false => change (if bv_eqb a b then x else y) with y
      end
  end.

Lemma u64_of_Z : forall z, (0 <= z < 2 ^ 64)%Z -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. intros z Hz. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus. lia. Qed.

Ltac gr := repeat first [ rewrite getr_same by reg_neq_tac | rewrite getr_other by reg_neq_tac ].

Lemma pf_iter : forall regs mem rom i e c s n,
  getr regs 10 = Z_to_bv 64 i -> getr regs 11 = Z_to_bv 64 e -> getr regs 12 = Z_to_bv 64 c ->
  getr regs 21 = Z_to_bv 64 s -> getr regs 19 = Z_to_bv 64 n ->
  (0 <= i)%Z -> (i + 1 <= n)%Z -> (4 * n <= e)%Z -> (e < 2 ^ 64)%Z ->
  (0 <= c)%Z -> (0 <= s)%Z -> (c + s < 2 ^ 64)%Z ->
  RiscvSemantics.store_ok segs mem (Z_to_bv 64 (e - 4 * (i + 1))) 4 = true ->
  exists regs',
    msteps segs (mkst regs (Z_to_bv 64 p) mem rom)
                (mkst regs' (Z_to_bv 64 (if (i + 1 <? n)%Z then p else p + 32))
                      (wbytes mem (Z_to_bv 64 (e - 4 * (i + 1))) (word_to_le_bytes 4 (Z_to_bv 64 (c / 16)))) rom)
    /\ getr regs' 10 = Z_to_bv 64 (i + 1) /\ getr regs' 11 = Z_to_bv 64 e /\ getr regs' 12 = Z_to_bv 64 (c + s)
    /\ getr regs' 21 = Z_to_bv 64 s /\ getr regs' 19 = Z_to_bv 64 n
    /\ getr regs' 14 = Z_to_bv 64 (c / 16) /\ getr regs' 15 = Z_to_bv 64 (e - 4 * (i + 1))
    /\ (forall r : reg, r <> 10 -> r <> 12 -> r <> 14 -> r <> 15 -> getr regs' r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_AsanPopFree ()) [] "#'xyp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8O1O1O1pB1000S1@Q1@g003nS1AQ!s%-g004LS1B!sh%4fS1Cf7g006CS1DQ!tr$6fS1E!t`$!u,$FO1S1Gg007DS1Hg007`S1IQ15Q1GO2dO3S1JO2g008CS1KQ1<f4O2S1LO3Q!t5$Q1Cf8Q!t'$Q1EQ11!s~$O1S1MQ1HQ!sq&M!sq&NO2Q!sb19!sb-!vG%1!vJ+OO1S1PO1S1Q!sr-Q!sr&R!sr4:!tV1F!sl%S!sb-S!sb&T!sb4;!sb11Q17!w9%S1U!sg-U!sg&V!sg&g008iS1Wg009ES1Xf9O2Q!s5%cS1Yf:!sw$3O1O2f6!sA':@S1Z!s?$!x|$[f7O2f:!w+$:]S1\f;g00;9S1]!v5'!v/&^!s6$!yE$_O2S1`!sx$Q1Xf;O2S1aQ1aQ1\Q1Yf=f<O2Q!sG%Bg00;VS1bg00<6S1cp,4segsfBQ!x@$g00=6S1df?Q1ZQ1[Q1Yf@!u-,!s$%g00=SS1eQ!s%'g00>2S1f!th%gO1S1hO1S1iO4g00>QS1jO3p,2Hpg00?1S1k!ty$!xU/!xX,lO1S1mO1S1nO1S1op,1pO2S1p!uE%p,1p!sa$!|=$qO2S1r!uS$S1sO2Q1kQ1pQ1sg00?LQ1>!s%$kg00?fS1t!ud&g00AES1ug00BbS1vfG!ut%!t9'wfFfEO5Q1uQ1vf0!sC%Q1b!|d%DLS1xQ1YfD!v7,S1yf@O2!tk%rn010!s#$20000!vO$DiS1zfF!sq'dfC!w#'y!vs%S1{g00FGS1|Q1i!wT+GOS1}fB!t8$9O1S1~!sS$20O2O3fEO5O3!uj$!zz'0!zz'GQ1HO3S21O2S22!tF'yO2!sW;M!sW&3O2S24!sW%fC!sV=Q!sV&5O2S26!t/'YfBfA!uH$!s]:S!s]&7O2S28!t5&A!sV=U!sV&9O2S2:!sV&@!sV=EQ!yS$2;!s^&<O2S2=Q20!sW>1Q!z4$2>O1S2?!s_&@O2S2AQ1{O3Q16Q15O1S2Bg00GlS2CQ1BQ2Bf0Q21O3O1S2DQ!s;+1Q25!s;%E!s;,2Q2<!s;%F!s;,3Q2@!s;%G!th,5f4O2S2HQ1CfLf4O2O3!#8:$!s+5i201rpB11!x~$!s$0i215regs'pB0121O2f0!|$+HES2IQ1AfDQ1A!tG'!z/&HcS2Jf0g00ICS2KQ10Q1OO1S2LQ1DQ2L!zr$HO!y<$MO2O!yq+}fEQ!z\'NO3i221z!tJ$2Q!t;$Q1}fDQ1]Q1^Q1[!s`%!tK0f0O2S2OQ2NO3!s_%g00ImS2P!sI+!sj&!t4&QO2Q2JfD!su$g00JG!s2$g00K0S2R!t7$_O2S2SQ1\Q1XQ1^O2S2T!#5~$!sB$!s?'`O2!#<>%2U!s/'V!sN'!s\$Wg00KXS2Xg00L4S2Y!t,%f1!t{$!wR$32Ha!u/$3S2ZQ2WQ2X!si'`O2S2[!x%+!sI$\f1Q2Pg00LXS2]g00M>!t='O2Q2TeS2^O1S2_Q2Ug00M_S2`g00N?S2aO1g00NkS2bQ!s3&OKS2cQ1A!s3%iS2d!s3'PGS2eg00PkS2f!s;'QVS2gg00R5S2hQ2hg00RUS2ig00S5S2j!#5A$S`S2k!wm$XO2S2lg00TCS2mQ!s<&[O2S2nO4g00TjS2oO7g00UJQ!t6&Q2iO2S2pg00Ulf0f2Q2PQ1bQ1jO2!xh$bg00V^f0f!x|$jO3dg00WJ!t@%f1O3O4S2qi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6!w:'[O2f0i277__arith!sD$7i287__sat23!s7$8i29!s7&2!s7$9!s=%O3O6Q2!z3%!z\$DO2S2r!z#$WiS2sfDQ2SQ2VQ2ZQ2\Q!wm$!#BX'YYS2tQ2ag00Z9S2ug00ZeS2v!sD%[NS2w!sR$hO2S2xQ!s?$Q!s:&gO2S2y!s4'fO2S2zO3O3g00\7S2{O2Q2`!xe$O3Q!xo,\cS2|!sm$!s+%!x{%f2g00]AS2}Q1Af!|E$~O4f1!sF'O4S30Q!yC,]_S31!x-,gQ!y4$Q2iQ2e!s=9!yA&^CS32!s1&fS33!u3$3O2S34Q!s4&OO2S35!u?$_IS36g00`0S37!t}$!yg%^O2S38Q1<O3S39O4Q!yj&`SS3:Q2hO1Q!tmVQ2lQ2mQ35!sw&S3;Q!suf4!su+<!su'g00a5S3=!sc83<!s}A34Q36Q!um+S3>O7S3?O8S3@O8O8Q2pQ2q!{l%!{`%!{W%i2:4__x1pB012:i2;4__x2!s4$;S3!#J0'\Q1Yf0f1!#D;'WQ1X!y%$3BQ3BQ!#Bt%Xf!w|$CQ1\f3!#4h$3DO2S3E!#9|712:!s+$;S3Ff0fGfHf:f;f<O!tk%7!|\%!|h02O6Q!#K^&aYS3GQ2rQ2MO2Q2QO3e!#8b%!s=&KQ!#9p0Q1I!s2%!#HL$3HQ16Q2LO1S3Ie!#68$QO3!#9i$fGQ!#:~3c8S3!#:~$cVS3!s;&d<S3LQ10Q1PO1S3MQ1DQ3M!#Iw,!s%42>!#J1$O1S3N!s1'O1S3O!#;d&3P!#<w$!#Cy'!s%$`!#Db,3QfHO!wF$R!#;8&!#;q&dQ3QfGO2S3S!u9,2OQ!sP/!#;],3SO2S3TO2Q3JfGQ3QO2g00ddfGg00fTS3UfEQ1~f9O3!#5t&~O2S3!#;%'}fF!#<E%!xG%!#51-g00gES3WfH!sI$!#@L%1AQ1~Q1XO3O1S3X!s9%fIQ1YQ1Z!sA$}fI!t5&Y!t]$gfS3Z!s:+[!#@f+g00hFS3\!sB$Q2PQ2]g00hm!#=5+~O2eS3]!#CI%!u%$3[!sE%3[!u/&Q1Hg00iSS3^fJ!t3&_eQ3_f0Q2XQ2Wf5!{d%i2<1!#=>$<S3`Q2WQ2[!{%$<S3af6Q2^O1S3b!#7u'!~P$tQ2aQ2u!#7P0iO2S3c!s:'!#7m%g00k6S3d!s1&_!sP$[O2S3eQ2yO3S3fQ!sD$Q3eQ2zO3S3gO3O3O3Q!#8&0S3h!#8,&Q!#8$/}Q1Af3O2f3!#7l+f1Q2~O4S3i!#7s&!#50W!#7P%7O2S3j!#4<1k!#62^g00lHS3l!u7$n!t6'1!{q+mO3Q2mQ3j!t=+n!#7I_32!s+$4!#9O&!}',oO3S3p!t;$m!t;+q!t;,@O8!#6k>!#6c$!#6[$i2=4__x!}H%=Q!yD+1\f!#6b$S3r!zm$ZQ1[!#6h$s!#6\$t!s=$Yf2!#Uj,!s?$uQ3C!#70+4O2S3vQ1\f4!sv$O2S3w!#J':!#73-!s+$=f0fPfMfQfDfEfFfGO7!#7:4i2>2z!#AR$>!tG,M!|k$fM!tD&ei2?2H1!sL$?i2@2H0!s2$@i2A1H!s1$A!#81-i2B!#B2%!vZ%BS3xO2!#B/1GO2S3yO2Q2sfGQ!sG&!#8f&lkS3zQ3yQ3PO2Q3T!#8f,!s=%LQ!#7M'3O!#8f%!s2$!#8f%{Q16Q3MO1S3|!#8f$3TO3g00nJS3}fH!w?,!tB+olS3~!tk&HO2!t20!sT&!t7,!se+dO3S40Q!t4'!#Rf'H!#Y,/3!#8$/IO2S41Q!#:;211KS42f0!#;<0^!#9H&43!#9F4!#Me$E!#Y=&9O1O1S44O1S45O2S46!#4&$47!zC&J!y[$48O2S49!#9l2ZQ41!sy'^O2S4:!#Nc-2OQ!sY,g011kS4;Q16f0O1Q16f1O1!#Sh&6f2O1f1f0!#_=%AQ2Kf3f2O2!s/%1O2O3S4<!#N%%4=!sL,2f1!sL%2f0!#U<$!sv$3O1!sA$3S4>!s\'?Q4<!sE&4O1!t-$!#9H'12If2!tP%S4@f0n20!#Z3&12!s-%0i2C2b!#A^$Ci2D2b!#Ax$Di2E1n!s1$ES4AQ!u[44?!|m$C!s+$D!s+$ES4Bf0!{B+!w3$!xX$JO2Q4:O2S4CO2S4DQ49!w4&3!sO$4C!w%,A!xh%!sk,dQ!w~+K!w~%E!s,%F!x$2!sr&8!sr-!s:&!tW+K!tW&O2f0!x3-2mS4!#A\$!sX&O1S4HQ4HQ4CQ48Q2P!sC%!#>U%4!{~$UfHQ1~f<O3S4IQ!#?+'3Y!#SL'4JQ!#T/%^O2Q2TQ2W!#=b%4:!sK,K!#?S&WQ2XQ!#SY%^!#SY+!#SS$!#SP/!vj%L!#5H,3!#NE0!tD$!{b%MQ!#UB'45!#?3'46!tO,N!s/'O!tR045!tR3S4P!tU16O2S4Q!tU/S4RQ3WfO!#?a$4SQ!#AK'P!#AK/P!sG&TO2Q3Z!s5+U!#AF+S4VQ3\!s@$Q3]O3S4W!#A-+4U!u@%4U!#XV&4XQ1HQ3^fQ!sq&YeS4ZQ4Y!#A/$!#@q$!tz$12<S4[Q3bQ4Nf3!#AL%:!#AL$!#AG%4\Q3af;!#A;$4]Q2Uf6!sO&?!sO/!sz$L!sz%f@!sU$Q4K!}z$!#@N$!#@I+}Q1Af1O2S4^!#@&'!#=R@lQ1Ag013JS4_Q1AQ!s+%39Q3oO3Q34O3S4`Q!#PG$38!#ps&3O1O1!#S/$13mS4aQ!sd0!sT-44!#SB$nO3S4bQ!#?|+!t$$cO3!#>V%!#>B@!|y,!|s+0!|s&!}q0!#`%$3!#=5$f0f^O!#<7$7i2F!#;l%!#=$$Fi2G!s7&6!s7$G!#=,$i2H!s=&!tN%!#<_$B!sC%!#<_$!#<k,>!tc3TO2S4d!tf5T!yT%eO3e!s_$?!s+$@!s+$!#=d/!t=-H!tf-Fi2I!tf&!sI%IO8!#4n%49O2g014TS4f!#4H&!#><'4DO2Q!s>&CO2O6O!v{%AQ42Q41Q1^!sc$5C!s3%Q3UfGQ1~f;O3S4gQ!#K{-H!#K{/S4h!~j03W!#J#&4i!}D,K!}D0K!sG&j!}D%!s5'k!}D/lQ3\!s@$!}D&m!}D-k!}D&k!}D+n!}D&L!sq&oeS4pQ4o!}D+3aQ!#J|$!|84!#IC$!|3I!#W&%8!ziBQ2Wf!#C2$!#T84>Q2W!xiH!#^J2Q4!~,$qO2Q2sQ41Q4gQ!wB24iQ4lQ4mQ4nQ!uu:!#GU'!#LV,!#L,D!#KMD!#JXD!#Ie-!sH:!#Zp'Q!#Zk9!wcF4`!wc+!sS?4`!#N#/O7!#KG$!#KIH!#KA23rQ3tQ!#Je0!~f&4O2S4r!zn&!#v2$!|H'!s+8!#Jk4RfOfSfFfGfHfI!#Jk6!ym&!tG2OO2S4s!tG&s!#Jq&!z7H!#J1,15lS4tQ4qQ43!#G+-!#4~'IO!#vG$4u!#JK+!sW%!#Gu3!#\3&^!#I5%vQ!#\'&4u!#\''IQ!#Hn0Q1Yf0Q4F!#HS/fJ!#{o+K!#{o0S4wO2S4x!#C2'4AQ!#DT1YfJ!sw$S4yO2S4zQ4x!#CX0y!#DL>fK!tJ,L!tJ3{O2S4|O2S4}!#D[8EO2S4~Q!#D^2YfKf0O2S50O2Q!sb;wO2S51!sb7!s1'!w^-L!t_$5!#tF%!#ET+!sy'Z!u~&EO2S5!#bP$!uj/3ZQ4{!#ST$54!sb+3UfIQ1~f=O3S55!#8c/J!#8c056!#4G0MQ4OQ4PQ!#C5$N!#7L$57!#8o+O!#8o/!#CV%58!#8o$!s5'9!#8o,5:Q3\!s@$!#8o$5;!{h,59!{^%59!#8o&5<!#8o%!#D$%5=eS5>Q5=!#5x'!#C%04\Q3aQ4]!#61+!#9-3!#[]$~!#lD/5?!#BKI!w3$!#AZ%4!#AB,!#Y7$!#ZF$!#B<%2S5@Q3o!#]D$S5A!sT-9O3O3Q4a!#Yo+!#B[%!#B=,5@!s`%!#B<G!#55$!uh&!#@`%YQ1df0!{[,1!#Zv,5B!v|%!$&6'!yG$DO2!}m%!zO/!sU$EO!#Bt,!#5>$f0fZfYO2S5F!#51,!#BLI!tj$R!tj,S!tj/G!tj%HQ!t_'R!t_0S!sE%IO2!#BjU!tO,4w!t-%5!#G&$7KS5J!sA'{!sA$S5K!vm,3Zf0!||%3ZQ1dfL!u3,!#X,,S5!}v&!#[R$S5N!}v254Q!}d-!sE/P!sE%!t/%5K!sf$g017g!~/$!wi$3O6!#3=$5!~y%!#Fv$!~s,3ZQ4E!#9$%!sf'8LfJ!s<%Q55Q!~=>57Q5:Q5;Q5<Q!|pK!#BrAg0195!#blU9Q4aQ2l!#=y&6!#C5;!x;&`Q1XO3S5Og019YS5P!#3q$!#CQ/!zWC2CQ5OO1!ygTO4!#<c%!#7~,JQ4!#k'$51O3e!#I?&x!#I?+wO2O6Q4F!s6'E!#Ig-z!sN,y!#Ig/!#aE-IO2S5QO2S5RQ2sfIQ4IQ4J!#7b>MQ1~O2!#7_+N!#7_/!#8$&S!#7_$!s5'T!#7_+Q3\!s=$Q!#mp05T!#7Y%T!#7Y%!#7V%!#8I&UeQ5U!#7SK1!#mS4!#~-&3f!s/'!#l}'!#mn$eQ1f!}2%VO3Q!#~<$!#m53!#GZN>!#jj`!#84'j!#kl%!#{@&!#kifmQ3oO3S5W!#ln/!#}6fm!sr4?O8S5X!#H+\1\!#61&!#lD'3O2S5Y!#|D$WQ1Yf3!#6:-Zf4O2Q3vQ!#k}&S5[!#H;IUfYfXfLfMfNfO!#H;/!#:0C!#l4&Q!{/$fQ!#mR&5\!~kU!#HP-:6S5]Q5QQ49!#G%-I!#9/+J!#E]0O2O3S5^eQ5^Q2I!#Gp-Q4w!$2s$5_O2!s?$BQ1=f0Q4|O3i2J1b!wB$JQ!#b|%!s`&O1S5`Q5`Q5_Q4w!#b|&=!~-&5`O2!#8bu1!#BT7!#B?P5AQ2l!#AX$5A!#A7]5C!vU$Q5C!#@J0Q!#@BX5H!su&H!#?`UO8Q3~Q4x!si%3}!xB'!yH'!sD&!#pU/X!#pP,X!#N<$5a!#pK'4x!#N<'J!um'!#N</!#9#-JO2S5bO2S5cO!#q0/K!#oL%5d!#@90!#O8450O2Q!sM/!$>i-YfJ!#Pb$S5eO2Q!#:5&3UfJQ1~f>O3S5f!#K@+4j!#K9+g!z><4SQ4VQ4WQ4XQ!#e{0!z>D!#9<95V!$#+$5h!#8q=0!#~T`!#7P$5Q34O3!#WS/!#Y>N!sH:;!#7E/!#7@J!{~'\Q1Yf1f0O!$4C/1O2Q3CQ!$3yBf0fYfXfKfLfM!$3v/!|NC!#6GZ5cQ2sfJQ5fQ!y:r3AQ3Ff0fXfY!uFV!#9$'R!#9$$R!#ZCN!u\4!|p%5]Q5bQ5QO2Q5eO3S5ieQ5ig01;T!$S^'Q!$SY'!$S2%QQ1wfPfO!$SC8Q!$S>$N!#<P-jfJ!$S>;S5kQ1zfP!#:I+M!#:I%5j!#:=$S5lQ!$S7,Q1}!#f6&5mO2S5n!#:`$ofO!$S00!$Rp'5jO2S5p!sB0!$R[&MO2S5q!sA0!$RF,L!#wz%5r!sH0!$R1&KO2S5s!sA0:Q5b!s70=Q5n!s70AQ5lO3Q2BQ2DQ2EQ2FQ!$P$'!$Ow$Vf4O2S5tO!$Oz;!|%$!$Ou3!}+$1g01;nS5uQ!s%1fPQ2!#gA'!v/$vO3S5wQ2@!wA+Q3QfM!ug%xO3S5yQ21!vb'LO2S5zO3S5{!sY0!#S#'M!wt'|O3S5}!sK,5!w&$~O3S60Q25Q5dO3S61g01=MS62!yv4PQ1wfOfNO5S63!s:%Q61!yz35LfI!yk<Q1zfOQ5~!yN&5vO2O3!sx%4!$Uz0Q61Q21O2S65Q5z!sB63O2S6!y%&fLO2S67!sL65O2S68!uQ$!sB47O2S69!y-2!sB&9O2S6:Q5Q!sB6<O2S6;Q5v!sB6@O2S6<Q5~!y`;1CQ!xq5U!xq-TO2S6=O3S6>!xq3R!x6$6?O3S6@!xq,!#Xa$!~4+6AO2S6BO3S6C!y$9R!y$&6DO3S6E!sK/fQ!~C&6A!sK'FO3S6GQ25!t=,PfO!sB%HO3S6I!{}$6JQ1CfU!s2%K!|1CS6L!|21g01=hS6M!z1'!yx+1bQ1>g01?GS6NQ15!$\%%2;!$g4+2;!#AC$6O!$\F&X!$\6$6PO3fP!|s%6OQ3GQ1CfPQ1RO2!#iN%3H!tM$3!zg01Q3~Q1w!$1t$6Q!{Z%Q64Q2PQ1?Q1=O1Q3:!s-$O2S6Rg01@4Q1v!$fN&!|7'g01AVQ6OQ1RQ3Hp,3HF0!$T4$g01C5S6SO2S6Tg01CUO=!#I[1!|P%!tP$UO2S6V!sC$!}I1Q5ufQQ2<!uP&Q!{V$Q2M!|d$0!#8Z-!z36!s_$5nO3S6W!z$3N!xM%XO3S6YQ21Q5pO3!yc9N!x0&!sE$!#6@$5Q5rO3S6ZQ5kQ!#8N$S6[!#DW%J!u^&5s!uGAf0!u?&Q6V!u@&!sj5v!sj>f0!sb:!y{,!sV&wQ6V!xS&!z2-Q!z,0?!z,-?!z,&\Q6PO3S6]Q5w!vs$wQ6\Q3z!~C$wQ1J!$:f'3{!y};6V!xS&^!y},!yh$E!yh-!tq,g01FVQ6\Q1JQ3{!yi$1Q!yY$H5!yY4Q6U!t'&!#P6&!vH4Q!xj%!u&%6W!#6q%`Q3P!yZ0!v\-3UfKQ1~f?O3!#I6+5m!$L'6!#\b2P!#\b1Q!#\b/!$0P%6a!#\b$!s5'b!#\b0Q!#\b46b!#\b$6b!#\b0R!sh&ceQ6c!#JIH!#Q^2!$0DK!$Fp48O1S6dO2O3S6e!#lK,!sP+n!$/l%!$/VRYf0Q6dO2S6f!v^$Yf0!xT$!$fW$!$/Q'p,1p!$/S&!#E<,!#R6Dp,1p!t/&gQ6_O3S6h!#jwT6hQ!#j_$6g!s}$!z855ufR!#;>+1}!#bq%S6iO2S6jO3S6k!zZ-k!zZ&l!zZ&Q2OfQfP!#57:!sb%!#<B%sO2S6mO3S6n!#;}/O!#;}-oO2S6pO3S6q!#5@8O!#5@-!#;w'N!#;w&o!sE%S6r!#5Z$!t4+M!#wl$O3!s9'!#Aa&6ofK!#Aa?QQ6r!#Aa%6j!}G$PO5S6s!#TI/=!#8I%!u;$t!~E;!vi&f0!v]'!tZ%6gO2S6u!vh&!t$+JS6v!#3S-fNO2S6wQ!s<+6X!t7?!#6y$!s|5!#6y36YQ6u!#:F/!#6y/JQ6PO3Q6Y!t$$YQ1JQ3~!x|$Y!#6\-40!#6\31!#6\%u!#5W%x!#4w'!#6\$IT!#6\,!tT+g01K6Q1JQ1JQ40p,3HF2!#6\$L!#=74!{@$!t'$y!#6\<!z-$!u&&n!wj&z!$LK9O3O2S6{!#6w%!vZ43UfLQ1~f@!#6w-6i!#6wFQ!#6w1R!#6w/!#5~&|!#6w$!s5'}!#6w0R!#6w5}!#6w%}!#6w0S!sh&~eQ6~!#6w~!#6w4QO2O3S70!#6o+6e!#6d[1QO2S71!xZ$f!#6]o!t$%2Q6yO3S7!#zVU73!#6]%72!#6];Q5ufS!#6`+5SO2S74O3S75!#Cv2PO2O2S76O3S77!zq,!s2$O2Q!zS%Q2OfRfQ!#6p7!s\%!#5I'P!#6W,78O2S79O3S7:!#6W8!$f'%S7;O3S7<!#6]/O!#6]%78!sK'=!#6]1N!#R@%!#6]378fL!#6]?RQ7=!#6]%74!},$QO5S7>!#6]16l!~<:!vI'f0!v@'!tP%7!tv$?!vK&!sv+JS7@!#7X+R!~l%7AQ!s<,KQ1<fOO2S7B!s<,6p!tM?f0O3Q!t:6!#6i4qQ7?!#;x/!#6i%]Q6qQ5uQ6qQ6\Q4tQ1C!s2%!#M;'4v!#6^:7?!#5Y$7C!#4^'!#6^$N!#F<-!tI+g01OVQ6\!t7$vp,3HF3!#6^$Q!#F<57!#@a$S7D!#6^;!yh%!u&%!s2$O2S7EQ43!#6C%!v443UfMQ1~fA!#F</S!#6CFR!#6C1S!#6C/S!#5Y&3Z!#5V&7F!#6@0S!#6@47F!#6@$7F!#6@0!#|+$S7GeQ7G!#6@~!#6@4~!#6@$H!#6@+70!#6@\!u<$I!x<$1!#6@p!t$$JQ7DO3S7K!#6@UK!#6@&J!#6@>Q5ufT!#6C,8O2S7LO3S7M!#6C2Q!#4N$NO3S7O!#5e/Q!#5e-PO2S7QO3S7R!z{-R!z{$!zx&Q2OfSfR!#6h4!sY%!#6@4Q!#5s&SO3S7T!#6@/P!#6@&!#6e'UO3S7V!#6C/O!#Tv%!#6C4PfM!#6C?SQ7U!#6C&L!},$RO5S7W!#Ez3Q77!}W&!#Dj:!v/'f0!u~'!#6N%JO2S7Y!v1&!t%+JS7Z!t+&76Q!s2,;!t,?!#6-$!sr5!#6-37<Q7Y!#;6/!#6-'7<!su$<Q6\Q5]!uQ$<Q!%G:$!s1$6\!#6-;Y!#5%%[!#4I'!#6-$RTS7\!#61,!tL+g01T5Q6\Q1NQ6\p,3HF4!#61$UT!#615J!t-&]!#61<!y4$!u,&T!#dv$7^!s4'!wf$_!#6<%!vB43UfNQ1~fB!#6</8!#6<FS!#6<1T!#6</!#5F&!$;W$!s5+a!#6?0T!#6?5a!#6?%a!#6?0!$`/$S7beQ7b!#UR~!#UR72!%K{&7c!#6L$d!#6L,H!#6L[7cO2S7e!xW$I!#6Lo!t$%fQ7]O3S7g!#6LUg!#6L&f!#6L9!#h6$!z6%6E!z6&h!s4'@!#4+%2OfTfS!}%+6I!#4>26AfN!#4>?TQ6F!#S:&=!wD%ifSO5S7j!#4A17S!|1:!ty+7h!$on&!#46$fO2S7k!tp&!sv+J!#59,R!uO&l!t%Bf0Q6D!t%$!sv6S7m!sy-O!sy&nQ!s=0M!s=&o!s=/f!~/'p!s<-KQ1<fPO2S7q!s<,7U!tp?!#5|$!u`6!#5|3VQ7k!#:J/7VQ3~Q7k!#47%r!#8r$!#Jn%V!#E,$!#R^$5a!}g%!#y9$!sD%!#YZ$3!#4#%!#5r$W3!#5o-!t?'g01X!#Dz$OQ5ap,3HF5!#5o$Z5!uZ1B!yT$!%S4'T!#I$$!$0$3O!vW$sO2S7tQ1iO4Q1!xP3!sw:f0!sV3f@!u{$UQ7sO2f5O6!uV&2@O2g01[TS7!#70&7UQ1BQ2BQ2@!#gu$7vQ!$x%64=Q4?Q4!}o'2Kf4f3!$wT$4f2!#6#,4@f1!$vp6!th$C!s+$D!s+$ES7w!$v_5=pB!$v_37xf0Q15!tr%f1O4!tT+!s<%O2S7y!s4&6!z%$zO!#QX&2?!}q$Ap-0f0Q5PQ2XQ5Pn011220003!tx&!s'$i2K2e!tx%KS7{Q1HQ1Xf0O6Q5Pg01]6Q5Pf0O2S7|!#4E$i2L3Hc!$Hh$L!#4X&012LQ2CQ7vO1eS7}O4O6O>!#;r3!#U%$S7~!#;r86Gf0!#3W$!#Z^%G!u_%80!xD$!zv,6G!#xb$81!zy$!|@23UfOQ1~fC!#;z-4T!#;zFT!#;z1U!#;z/!#;%%8!#K;%!s5'3!#;z0U!#;z483!#;z$83!#;z0V!sh&4eQ84!#;z~!#;z:PO1O1S85O2O3S86!#;z,d!#;z[85O2S87!x_$e!#;zo!t$%8Q7~O3S89!#;zT89!|0&88Q!#KH@Q5ufV!#KK+6aO2S8:O3S8;!#KK2!$Wu$8<O3S8=!$+U,GO2S8>O3S8?!sY,5IO2S8@O3S8A!s<-HO2S8BO3S8CQ2OQ1zfU!{j&8C!#Km$!{g18C!{g$O2S8DO3fT!#K~-8C!#K-/!#\Y&8EO3S8F!#=t25GfOO2S8G!#=w=UQ8B!tJ&8:O2S8HO3S8IfTO5S8J!#=z16F!~978C!tG&88O2S8K!s}%7tQ!u6+!so+!#=s,6E!~F&L!sz:!so'3~Q8B!vB-!#?'$!s~2S8M!t%-!v`%S8NQ!s=0@!s=&O!s=1>!s=&P!s=,6=!s2-F!toAf0Q8H!u_5!#[x3GQ8KQ!#At$!#Lq0!#kd$R!#kd%GQ5uQ6GQ1R!#Ce&G!$&A$!s1&T!#L|:8K!#7$$8Q!t4'7jQ6RQ!#Lx/!tT,g01]UQ1R!s%$Tp,3HF6!#>0$_4!#Ly488!t'&R!#Ly;!zZ%!u&%!s2$O2S8S!s4'7O2S8T!#Ly$Q!yv%!vL/3UfPQ1~fD!#kU/a!#7~FU!#7~1V!#7~/!#7,&U!#7~$!s5'V!#7~0V!#7~5V!#7~%V!#7~0W!sh&WeQ8W!#7~~!#7~4o!#7q$X!#7q+86!#\;\oO2S8Y!xK$7!#\;p!t$$ZQ8RO3S8[!#7qU[!#7q&Z!#7qDQ5ufW!#7t,|O2S8\!#yM-4d!#L{$!#\1,T!#\1,8]O!#y|/4eO!#z42S!#[;%!sQ$2O2S8^O3S8_!{W-_!$2L$!s1&!{T$`!sn%OQ1zfVQ8^!#6e&\!x5%afU!#8%/_!#8%/R!#\t%!#\138]fPO2S8b!#7{:!t#%S8cO!#[z38A!}M&d!}z;!uI&f0Q!u5&!#8$%ZO2S8e!t&&Q!t&+JS8f!t,-?!t,&gQ!s=0=!s=&h!s=1;!s=&i!s=/fV!s<&j!sS1A!vs&k!u0BQ1CfW!si$!#P{%!u+9l!u+1!t%$mQ!s=0=!s=&n!s=1;!s=&o!s=/fV!s<&p!s<-KQ1<fQO2S8q!w5E!u,%7!xb&!u'7!s}&7!ssC!tG&RO2S8r!u{>!sv&8E!sv?f0!sd;8GQ1b!$<-$!$Qj$BQ1bQ8b!%Fh$b!#O>&xQ1YfV!|}/sfR!$|&$!~7FZ!~7,8!}-$t!$;?13QfW!#X;&!~>-W!t?/uO2S8vO!$;x9!se%!~P3V!~P'u!~P'w!#v#1U!%9+$O3S8xQ8eQ1zfYQ8w!~C't!sA%yfX!~C+8x!~&/f1!}w<!s[$O3i2M3HltpB112Mf1!vp0U!uW,!yy%zQ1jO3!$<<4!vq4Y!vq,7`O2S8{O3S8|!vt3V!ul%}O3S8~!vz,8sO2S90O3S91!vn9V!vO&92O3S9!vt1U!vt's!sK'4O3S95!vw0T!#HD%96O3S97!vz&XQ94!vz'{!vz$98fWO5S99!ua&97g01`SS9:Q8eQ!%cK%1Q1OO1O1S9;Q1DQ9;!#M4&!%P3$!s/$!%c<-O1S9<!$?C%9;Q9<!$?C$9=O2O2Q!tA%!t>+Q1w!s9'6Rg01b0!#BH,!u0%98fWg01cUS9>Q1JQ1VQ9=p,3HF7!#BK$e4S9?!#3e+95!#zg$9@!s7$!%rw$1fSS9Af0Q1CQ8xQ29!v>%B!#Xq,S9C!sk-3!sk&DQ!s=0!$O&%9E!s=,90!sI15!$N'$9F!tM+Q9AQ8vf0O2S9G!t@0H!t@1!s^$IQ!s=0!$Nz%9J!s=08~!s=&K!s=1|!s=&L!s=/fY!s<&M!s<,8r!s2'AQ8s!#@g&bQ1x!$e/1S!y~'N!u0,!$dq&R!s^/Q8u!uY%O!sO-!ss+8rO2S9PQ2sfRQ3UfTQ1~fHO3S9Q!#F++8!%0w+9R!#F/>Y!#Dp$9!%M-,Z!#F2/Z!#EH&3Z!s2&S9!$x;,S9UQ3\!s@$!%0t$9V!#F5+9!$xA%9!$xA&S9W!#F8%!%gE$S9XeS9YQ9X!$xG]3cQ!$e{,!$fM92yQ!%fN$S9Z!$fM1O!$xBMg01h1S9[!sB6!#Gc4g01hUS9\!#Gh%5WQ36!$x3+g01i!%%&59\O5S9]O6!$f`C!%fw_Q4c!%fW09^!su+!$wq_!{&'5B!#<x$jO3Q3DQ1WQ3sf4O2Q!$wPKdfefaf?fXfYf[!$wPXZ!z>$fZ!$wP&9_!$eQX!}0%9!}K$`Q2sQ8sQ9QQ!|i>9SQ9UQ9VQ9WQ!{Gd!%$V&3cO3Q9ZO!%$B]!zyJQ!zt+3p!zt$!$~3'!zYi!%J'E!%Iaf3p!#QD'!#R:?p!%Ia3S9a!{kf!#R;$!#AS'1!{w15Y!%$U$!%J1-Yf4!#D],9!$Qv%9b!%J6/S9c!|RLafe!|R`Q1Yf^!ta/d!ta&d!|c+e!$o6\bQ9AQ90!#:s%f!v<$eQ9MfMO6Q9Lg01iYS9g!#DW$8{Q29Q!#pa%9Q2<O3S9hQ7wQ!#o''9Q2<!#o'49O2S9i!s4'<O2S9j!#o''1!}/&!#o'&g01k<S9k!s6%2XQ5PQ5Pi2N1pn0112N000310!#o>&00S9l!#o\312N!s'$!y0$KS9mQ1HQ2;!#oV%Q!#oJ&!s+$!#oC39hO1eS9nO5S9oO6Q9KQ9gQ!#G=$8}!uz1@O3S9p!uz3@!uz-9iQ7y!ud<Q!u_'!s-3!#r+/!uj6q!v6%!sE/!uk'00S9r!sE?!vMDs!vM$?!vMJp!vM$tO5S9uO6Q9J!vM$~Q21Q90!vM11O3S9v!vM31!vM1!y>&!{T$w!vX/!x5%1G!tfJv!tf$xO5S9yO6Q9IQ9gQ!#Kq$92Q29Q!u&%zO6Q9F!sB$3!sB$4!sB,{!#yV$97!{'&|!sM$5Q25Q96!uQ15O3S9}!uQ35!uQ85O2S9~!uQ6Q!uQJ}O1eS:0O5S:1O6Q9EQ7u!w9,!tc&1!#{<$:2!tc01!#y^09wQ!#yH,1GQ!#xj1!tXB:2!tX$3O4S:4O6Q9D!w'11!t[,!|:$:5!t[2!|:1w!|:0G!|:3q!zxC:6!zxO:5!u3$7O5S:8O6Q9@!xt11Q!sB%9!xt,1O2S::!xt1!uZ/5O3S:;!uZ3!xt0wQ!xi/G!~n:5PQ!#5-+!}xT:<!yeO:;!u~$=O5S:>!#}g68ZQ3LQ!#S='9<!$'[&:?O2!#ls88xf0!#Wd%S:@!#XD,w!s<+A!#\-'!#CRw!#k0[4!#jr,X!#k6$g01kaQ1nO1S:BO2!#k+Rf0!vd$YQ!sc%!#jy`!#[q$!w[$:BO2S:CO3S:D!#jyT:D!zC%!sw%!#jzF[!#_i,UO2S:E!#_i4XO!#_i4X!#@O,:F!#_G2!#[v+!sb%!#_f2!%E&%Q!s`$2O2S:G!#_f1VfU!s^%S:H!#k'%ZQ:G!#[j%:E!sA%IfYO5S:J!uU&:HQ1wQ!s<%!#U<&g01l?S:K!v#':AO2Q:C!%T1,!#\@$:?O2g01m^!wL$?O2O6O7!si$M!wk$bQ8zQ6S!#_k/!#]3,Q3~Q8!$%j$S:L!#\94!uN%rO2S:M!#\D/o>!#\D7Q!#\?6Q!#\:'!#\/,Q9B!tf$!}/%S:N!sI'DQ!s2,E!s2-0!s2-!#[O-G!sm0O!sI'IQ!s2,J!s2-K!s2-L!s2-M!s2,8r!s2'!#Zg09N!t9,!#ZN59O!sE-f0Q!#Z9&!#P-~!#P-02y!#XO<!&@V-!#XO$!#XL]!#O?E!#VE,!#W<V!%P}%!%R#3!#W9^!&=C$5Ef3O2!s0$Zf2!#W-TXfYfZ!#MZQ!#VmZ!#Vb~!#Vb&!%x+~!%x+B!#Sb^!%vH'!#RbQ!x-X!#R8`f!~w$!#R,,Q!#O5'!#Kn&!#J6&!#Iz&{O6Q9|Q!#G{&!#FQ&!#DL&:9O6Q::Q!#A\;!#7x$P!#AI2!#A7-:M!#A7'Q!#A7~!#A7]!$,A1qO2!%o'-8X!$,>\qO2!#A@%!$,;hrQ:PO3S:R!#A4UR!#HQ&rQ!#A3/!#>_-:M!#>_1Q!#>Z,QO2Q:P!#>Z,:LQ3}!xu'!#>P+n0112J01!$6]$f0!u_&M!s+$JQ5]Q8qQ7qO2f6O6Q8pfKO6Q8jfLO6Q8oQ9g!$?H$8:Q27!#K1&7!#Yu$:S!#K1/7!#Yu77O2S:TQ!#Yj-SQ!#XaP:SO1eS:UO5O6Q8nQ9gQ!$@o$8<!tc1@O3S:V!tc3!#OJ-:T!#OJ/!&Z#$!#Ln,r!#LJA!#OGOV!u,$W!u,%m!u,$=Q21Q8>!u,11O3S:X!u,31!u,1!#W3-S!#W3Q:X!tX$Y!tX%k!tX$?!v_$@Q27Q!tq'T!s?$A!s?$B!s?/i!xu05!u1'5!xu&Z!u105!xu19~!xj0Q!w83k!#Sg5!#Q$T[!yfPZO1e!uP%h!yc1!uQ/!yc$\!uQ3!#V//~!yc0QQ!#UWQ\!w\$]!tX%g!y61!tX/!y6$^!tX31!w'2w!tX0[!y6P^!v/+d!y315Q!tn'S!y31!s?,R!#42,8QQ3}!$BA&O6O7Q3~Q6F!$X=$6O6Q8PQ7!%K^%6=!uY'<!#[q%_!uY0<!#[q1j!#[q-2;!#[qR_!w3$`O4O6Q8OQ9gQ!%Lw$6?Q2<!tX,!xe%a!tX2!xe1j!xe/2;!xeSa!tX$b!v\%N!tX$@Q21Q6B!tX1!xe$c!tX3!xe0j!xe/!%_g&!|j8!#f_&lQ!#eqE!}6S!z&Pc!uu$d!uu%L!uu$C!wO$DQ2<Q!v6'1!s?$E!s?$F!s?/0Q7u!s?,!$Zc$Q7~!zC-7rQ3}!$Ze&!zC$5]Q7qQ7S!zC&7!#;'$7oQ9g!$wk$7LQ23!wA'3!#5,%e!wA03!#:|73O2S:f!#58/M!#:|Re!v/$g!uU$7nQ9gQ!$y:$7N!tc1!zX$h!tc3!#:|/f!#4?/MQ!#jjP:h!tX$i!tX%l!tX$OQ21Q7Q!tX1!zX$j!tX3!#:O/f!#4?/M!#:ORj!tX$k!tX%^!tX$R!v2$SQ23Q!tq'_Q7u!s?,!xz']!xz/[!xz$J!xz,4tQ76Q43!xz'X!sj$5!sj$6!sj+E!tA$7!us$9Q2@!us'@!us&l!us0@!us17y!}M0?!usSl!#74&7D!uA/C!uA$2!#6Z/7BQ6{!uA'AfJO6Q6lQ9g!%G%$6j!#gF0!{=$m!#gF2<!#gF1j!#gFHr!#34^!|'Lm!xw$n!v,$6z!~s$k!~Z$m!#j@&O6Q6y!vF-6xQ3}!%A{&!vF%zQ6wQ3P!vF&6tfIO6Q6`Q9g!%WT&!ss$!t4&_!ss/^!ss$U!ss-GQ5sQ2M!ss&1CfP!$Hs$FO6Q6QQ3}p!%YX&!sV$!#Ne$5!$Kn$!%`d-Z!%;J$!%hv0!s?&3O2Q5qO3S:o!sB+f0Q!%he0!sR&7O2Q!%hc0!s?&9O2!%bc5ZQ2<O2!%hs1!s?&@O2!%h{=1CQ8F!$1<$!%hyCS:pO2S:qO2S:rO2S:sO2S:t!#dq$!xM$!$_#-0!#oA%u!vC/f0!v:+!u|-Q5r!%[L$:vQ:tO2S:w!sy,S:x!s|,5}!s|&yQ!s=0{!s=&z!s=,5z!sI060!#8#%{!w{05p!t_$S:|!tr0!wm$}Q!tV1~!tV13O2S;0Q!s=0{!s=&1!s=1y!s=&2!s=1w!s=&3!s=/fP!s<&4!sS060!#N5$;5!u6&!u$-!%O;%!yw+;6!sG$v!uI0sO3S;7Q:!$F[%!uM+;8!uM1!t3$9Q!s=0{!s=&:!s=1y!s=&;!s=1w!s=&<!s=/fP!s<&=!sS060!#{N$;>!uM0!u84!uY&!{~'S;?!uS0bO3S;@Q:r!uS'!uU,A!uU1!t;$BQ!s=0{!s=&C!s=1y!s=&D!s=1w!s=&E!s=/fP!s<&F!sS060!$,t$;G!uU<!u@-!u[&!~B'S;H!u[0nO3Q:q!uX,!uZ,I!uZ1!t@$JQ!s=0{!s=&K!s=1y!s=&L!s=1w!s=&M!s=,5v!sI060!$ux$;N!uPB!u;-Q5n!%gk$;O!uO0lO3Q:p!uO/!uQ,P!tM'~Q!s2+67!tB0:}!tB9!t4-Q5l!t5/S;QO2S;R!t;1!t8'b!t+0!sf&q!|i&S!t:-7Q!si;Q!v31!s[-!su&s!#8,';@Q;Q!un3Q6!&{4%Q5z!%u%167Q67O3S;T!su-d!%w7$;U!s:-b!y[&V!s:-QQ5QO3S;W!s:-vQ5vO3S;X!s:-~Q5~O3S;YQ6LO2S;ZO2S;[O2S;\O2S;]O2S;^O!&1>&5zO2Q62Q;TQ;^!s:&67!s:&UQ;]!sN'd!s:&VQ;\!s:'b!s:&WQ;[!s:'Q!s:&XQ;Z!s:'v!s:&YQ6L!s:'~O2!#:u2!z_,Gf4O2S;_!s6$!z%&1CfVf5!#a^$!yv%`!sX-E!sX%aQ!s<0C!s<%b!s<1@!s<%c!s<1>!s<%d!s<,6K!s2$!v2%KO2Q;dQ9g!#S4&f4f1O5O6Q;c!#Qt-f4f0!s=%b!#PY-f4f3!s=%a!#My-!sT,_!#Mw-!s=+6J!s=$GQ25Q6Hf4f2O5O6i2O4Hr15!v#$Oi2P4Hr14!s4$Pi2Q4Hr1!zK%Qi2R4Hr1!%'1$R!s+$0O4!s$/Q;FfDO6Q;=fEO6Q;4fGO6Q;NQ7uQ!&#+$5~!#HU&6<!t\$!&#+%!#HU05O3S;e!#HU25!#HU1~!#HU5!$,nI;e!#HU&;MQ7!&&-%5vQ!#VB%;LQ9gQ!&&-$5x!#QX,;K!s?$yQ21Q5z!s?$!#RK$;!vz$!&&,$5|!sX/G!s?$!us'!s?,6;!uv1!#Ut-!uv$f!#Ut25!#Ut1~!#WN/!$0fO;f!uv+EQ9g!uv+29Q9!#GP$;D!uy1!$9n$O6Q;C!uy19Q9x!s?%B!uy1!sX,>!uy1!s?+6:!uy19Q:!{#&<!tc07Q!#gF%;;!tc1!#cL';:!tc17Q!#d?%;9!tc1!sX,5!tc1!s?+69!tc1!#fK-!w^$g!#fK25!#fK1~!#fK5!w^Kg!w^+3!uy03Q!#VC%;2!uy1!#S7';1!uy13Q!#Si%;0!uy1!sX+:{!uy1!s?+66!uy1!#Uu-!uy$!#WO35!#Uu1~!#Uu5!uyKh!uy':zQ7u!uH,:3!}R$:y!uE1!#P7':u!uE1!#PP+5!uE11Q:=!s?%8Q7u!s?,!#ek'6PO3S;i!#ek1!#c80~!$@'/Q!#c8Q;iO1eO4O6O4O4i2S3V1!'W3$Si2T3Vs!'X$$Ti2U4V15c!s4$Ui2V4V15b!s4$Vi2W3V1!%:d$Wi2X4V15a!s4$Xi2Y3V1!#v3$Yi2Z3Hp!'5@$Zi2[3Hp!#7h$[!&Be$!%>5'1012!$I;%!s`$<i2\3Hok!sS$\i2]3Hcs!s3$]i2^2H!s2%^i2_2Hc!s2$_i2`2He!s2$`i2a3Hn!s3%ai2b3Hi!'6b$bi2c2Hi!s2$ci2d3H19!s3$di2e3H2!ty%ei2f3H!#9q%fi2g3H1!s@%gi2h3H!#9}%h!s+$Ei2i1!t^%ii2j1!t]%ji2k1!tO%ki2l1!tA%li2m3rom!s3$mi2n3me!s3%ni2o4reg!so%oo").
Qed.

Lemma pf_loop : forall k regs mem rom i e c s n,
  n = (i + Z.of_nat (S k))%Z ->
  getr regs 10 = Z_to_bv 64 i -> getr regs 11 = Z_to_bv 64 e -> getr regs 12 = Z_to_bv 64 c ->
  getr regs 21 = Z_to_bv 64 s -> getr regs 19 = Z_to_bv 64 n ->
  (0 <= i)%Z -> (4 * n <= e)%Z -> (e < 2 ^ 64)%Z ->
  (0 <= c)%Z -> (0 <= s)%Z -> (c + Z.of_nat (S k) * s < 2 ^ 64)%Z ->
  (forall j, (i <= j < n)%Z -> RiscvSemantics.store_ok segs mem (Z_to_bv 64 (e - 4 * (j + 1))) 4 = true) ->
  exists regs',
    msteps segs (mkst regs (Z_to_bv 64 p) mem rom)
                (mkst regs' (Z_to_bv 64 (p + 32)) (pf_mem mem e c s i (S k)) rom)
    /\ getr regs' 10 = Z_to_bv 64 n /\ getr regs' 11 = Z_to_bv 64 e
    /\ getr regs' 12 = Z_to_bv 64 (c + Z.of_nat (S k) * s)
    /\ getr regs' 21 = Z_to_bv 64 s /\ getr regs' 19 = Z_to_bv 64 n
    /\ getr regs' 14 = Z_to_bv 64 ((c + Z.of_nat k * s) / 16) /\ getr regs' 15 = Z_to_bv 64 (e - 4 * n)
    /\ (forall r : reg, r <> 10 -> r <> 12 -> r <> 14 -> r <> 15 -> getr regs' r = getr regs r).
Proof.
  induction k as [|k IH]; intros regs mem rom i e c s n Hn H10 H11 H12 H21 H19 Hi Hne He Hc Hs Hcs Hok.
  -
    change (Z.of_nat 1) with 1%Z in *. change (Z.of_nat 0) with 0%Z. rewrite Z.mul_1_l in *. rewrite Z.mul_0_l, Z.add_0_r.
    assert (Hs1 : (c + s < 2 ^ 64)%Z) by lia.
    destruct (pf_iter regs mem rom i e c s n H10 H11 H12 H21 H19 Hi ltac:(lia) Hne He Hc Hs Hs1
                (Hok i ltac:(lia))) as (regs' & Hms & R10 & R11 & R12 & R21 & R19 & R14 & R15 & Rothers).
    exists regs'. destruct (Z.ltb_spec (i + 1) n); [lia|].
    cbn [pf_mem].
    split; [exact Hms|]. rewrite R10, R11, R12, R21, R19, R14, R15. subst n.
    repeat (split; [reflexivity|]). exact Rothers.
  -
    rewrite Nat2Z.inj_succ in Hn, Hcs |- *. rewrite Nat2Z.inj_succ in Hcs |- *.
    assert (Hks : (0 <= Z.of_nat k * s)%Z) by (apply Z.mul_nonneg_nonneg; lia).
    assert (Hs1 : (c + s < 2 ^ 64)%Z) by lia.
    destruct (pf_iter regs mem rom i e c s n H10 H11 H12 H21 H19 Hi ltac:(lia) Hne He Hc Hs Hs1
                (Hok i ltac:(lia))) as (regs1 & Hms1 & R10 & R11 & R12 & R21 & R19 & R14 & R15 & Rothers).
    destruct (Z.ltb_spec (i + 1) n); [|lia].
    destruct (IH regs1 (wbytes mem (Z_to_bv 64 (e - 4 * (i + 1))) (word_to_le_bytes 4 (Z_to_bv 64 (c / 16)))) rom
                 (i + 1)%Z e (c + s)%Z s n ltac:(rewrite Nat2Z.inj_succ; lia) R10 R11 R12 R21 R19 ltac:(lia) Hne He ltac:(lia) Hs
                 ltac:(rewrite Nat2Z.inj_succ; lia))
      as (regs2 & Hms2 & S10 & S11 & S12 & S21 & S19 & S14 & S15 & Sothers).
    { intros j Hj. eapply store_ok_mono; [apply wbytes_grows | apply Hok; lia]. }
    exists regs2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    rewrite S10, S11, S12, S21, S19, S14, S15.
    split; [reflexivity|]. split; [reflexivity|]. split; [f_equal; lia|]. split; [reflexivity|]. split; [reflexivity|].
    split; [f_equal; f_equal; lia|]. split; [reflexivity|].
    intros r A B C D. rewrite (Sothers r A B C D). apply Rothers; assumption.
Qed.

Lemma pf_wbytes_inside : forall bs m (a x : word),
  (bv_unsigned a + Z.of_nat (length bs) <= 2^64)%Z ->
  (bv_unsigned a <= bv_unsigned x < bv_unsigned a + Z.of_nat (length bs))%Z ->
  wbytes m a bs x = Some (nth (Z.to_nat (bv_unsigned x - bv_unsigned a)) bs (Z_to_bv 8 0)).
Proof.
  induction bs as [|b rest IH]; intros m a x Hnw Hx; [cbn in Hx; lia|].
  cbn [wbytes length] in *.
  destruct (Z.eq_dec (bv_unsigned x) (bv_unsigned a)) as [Heq|Hne].
  - assert (x = a) by (apply bv_eq; exact Heq). subst x.
    rewrite Z.sub_diag. cbn [Z.to_nat nth].
    destruct rest as [|b' rest'].
    + cbn [wbytes]. rewrite bv_eqb_refl. reflexivity.
    + cbn [length] in Hnw. rewrite wbytes_below.
      * rewrite bv_eqb_refl. reflexivity.
      * rewrite u_add1 by lia. cbn [length]. lia.
      * rewrite u_add1 by lia. lia.
  - assert (Hu1 : bv_unsigned (a + 1) = (bv_unsigned a + 1)%Z) by (apply u_add1; lia).
    rewrite (IH _ (a + 1)%bv) by (rewrite Hu1; lia).
    rewrite Hu1.
    replace (Z.to_nat (bv_unsigned x - bv_unsigned a))
      with (S (Z.to_nat (bv_unsigned x - (bv_unsigned a + 1)))) by lia.
    reflexivity.
Qed.

Lemma pf_wbytes_outside : forall bs m (a x : word),
  (bv_unsigned a + Z.of_nat (length bs) <= 2^64)%Z ->
  (bv_unsigned x < bv_unsigned a \/ bv_unsigned a + Z.of_nat (length bs) <= bv_unsigned x)%Z ->
  wbytes m a bs x = m x.
Proof.
  intros bs m a x Hnw [Hlt|Hge].
  - apply wbytes_below; assumption.
  - apply wbytes_above; assumption.
Qed.

Lemma pf_mem_frame : forall k mem e c s i (a : word),
  (0 <= i)%Z -> (4 * (i + Z.of_nat k) <= e)%Z -> (e < 2 ^ 64)%Z ->
  (bv_unsigned a < e - 4 * (i + Z.of_nat k) \/ e - 4 * i <= bv_unsigned a)%Z ->
  pf_mem mem e c s i k a = mem a.
Proof.
  induction k as [|k IH]; intros mem e c s i a Hi Hk He Ha; [reflexivity|].
  cbn [pf_mem]. rewrite IH by lia.
  apply pf_wbytes_outside; rewrite length_N_to_le_bytes, u64_of_Z by lia; cbn [Z.of_nat]; lia.
Qed.

Lemma word_to_le_bytes4_Z : forall v, word_to_le_bytes 4 (Z_to_bv 64 v) = Z_to_le_bytes 4 v.
Proof. intros v. unfold word_to_le_bytes. rewrite Z_to_bv_unsigned. apply Z_to_le_bytes_wrap. cbn; lia. Qed.

Lemma pf_mem_cell : forall k mem e c s i j t,
  (0 <= i)%Z -> (4 * (i + Z.of_nat k) <= e)%Z -> (e < 2 ^ 64)%Z ->
  (0 <= j < Z.of_nat k)%Z -> (t < 4)%nat ->
  pf_mem mem e c s i k (Z_to_bv 64 (e - 4 * (i + Z.of_nat k) + 4 * j + Z.of_nat t))
  = Some (nth t (Z_to_le_bytes 4 ((c + (Z.of_nat k - 1 - j) * s) / 16)) (Z_to_bv 8 0)).
Proof.
  induction k as [|k IH]; intros mem e c s i j t Hi Hk He Hj Ht; [lia|].
  rewrite Nat2Z.inj_succ in *.
  cbn [pf_mem].
  destruct (Z.eq_dec j (Z.of_nat k)) as [->|Hne].
  -
    rewrite pf_mem_frame; [| lia | lia | lia | rewrite u64_of_Z by lia; lia].
    rewrite pf_wbytes_inside; rewrite ?length_N_to_le_bytes, ?u64_of_Z by lia; [| cbn [Z.of_nat]; lia | cbn [Z.of_nat]; lia].
    rewrite word_to_le_bytes4_Z. f_equal. f_equal; [lia|]. f_equal. f_equal. lia.
  - replace (e - 4 * (i + Z.succ (Z.of_nat k)) + 4 * j + Z.of_nat t)%Z
      with (e - 4 * ((i + 1) + Z.of_nat k) + 4 * j + Z.of_nat t)%Z by lia.
    rewrite (IH _ e (c + s)%Z s (i + 1)%Z j t) by lia.
    f_equal. f_equal. f_equal. f_equal. lia.
Qed.

Theorem popfree_loop_run : forall regs mem rom i e c s n,
  getr regs 10 = Z_to_bv 64 i -> getr regs 11 = Z_to_bv 64 e -> getr regs 12 = Z_to_bv 64 c ->
  getr regs 21 = Z_to_bv 64 s -> getr regs 19 = Z_to_bv 64 n ->
  (0 <= i)%Z -> (i < n)%Z -> (4 * n <= e)%Z -> (e < 2 ^ 64)%Z ->
  (0 <= c)%Z -> (0 <= s)%Z -> (c + (n - i) * s < 2 ^ 64)%Z ->
  (forall d (m : nat), (0 <= d)%Z -> (d + Z.of_nat m <= 4 * (n - i))%Z ->
     RiscvSemantics.store_ok segs mem (Z_to_bv 64 (e - 4 * n + d)) m = true) ->
  exists regs',
    msteps segs (mkst regs (Z_to_bv 64 p) mem rom)
                (mkst regs' (Z_to_bv 64 (p + 32)) (pf_mem mem e c s i (Z.to_nat (n - i))) rom)
    /\ getr regs' 10 = Z_to_bv 64 n /\ getr regs' 11 = Z_to_bv 64 e
    /\ getr regs' 12 = Z_to_bv 64 (c + (n - i) * s)
    /\ getr regs' 21 = Z_to_bv 64 s /\ getr regs' 19 = Z_to_bv 64 n
    /\ getr regs' 14 = Z_to_bv 64 ((c + (n - i - 1) * s) / 16) /\ getr regs' 15 = Z_to_bv 64 (e - 4 * n)
    /\ (forall r : reg, r <> 10 -> r <> 12 -> r <> 14 -> r <> 15 -> getr regs' r = getr regs r).
Proof.
  intros regs mem rom i e c s n H10 H11 H12 H21 H19 Hi Hin Hne He Hc Hs Hcs Hwr.
  destruct (Z.to_nat (n - i)) as [|k] eqn:Hk; [lia|].
  assert (Hkz : (Z.of_nat (S k) = n - i)%Z) by lia.
  destruct (pf_loop k regs mem rom i e c s n ltac:(lia) H10 H11 H12 H21 H19 Hi Hne He Hc Hs ltac:(rewrite Hkz; exact Hcs))
    as (regs' & Hms & R10 & R11 & R12 & R21 & R19 & R14 & R15 & Ro).
  { intros j Hj. replace (e - 4 * (j + 1))%Z with (e - 4 * n + 4 * (n - j - 1))%Z by lia. apply Hwr; lia. }
  exists regs'. rewrite R10, R11, R12, R21, R19, R14, R15, Hkz.
  replace (Z.of_nat k) with (n - i - 1)%Z by lia.
  repeat (split; [first [exact Hms | reflexivity]|]). exact Ro.
Qed.

Lemma pf_mem_wbytes : forall k mem e c s i,
  (0 <= i)%Z -> (4 * (i + Z.of_nat k) <= e)%Z -> (e < 2 ^ 64)%Z ->
  pf_mem mem e c s i k = wbytes mem (Z_to_bv 64 (e - 4 * (i + Z.of_nat k))) (pf_bytes c s k).
Proof.
  intros k mem e c s i Hi Hk He. apply functional_extensionality. intros a.
  pose proof (u64_range a) as Ra. pose proof (pf_bytes_length c s k) as L.
  destruct (Z_lt_le_dec (bv_unsigned a) (e - 4 * (i + Z.of_nat k))) as [Hlt|Hge];
    [|destruct (Z_lt_le_dec (bv_unsigned a) (e - 4 * i)) as [Hlt2|Hge2]].
  - rewrite pf_mem_frame by lia. symmetry. apply pf_wbytes_outside; rewrite L, u64_of_Z by lia; lia.
  - set (base := (e - 4 * (i + Z.of_nat k))%Z) in *.
    set (j := ((bv_unsigned a - base) / 4)%Z). set (t := Z.to_nat ((bv_unsigned a - base) mod 4)).
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
    assert (Hj : (0 <= j < Z.of_nat k)%Z) by (subst j base; lia).
    assert (Ht : (t < 4)%nat) by (subst t; lia).
    assert (Ha : a = Z_to_bv 64 (base + 4 * j + Z.of_nat t)).
    { apply bv_eq. rewrite u64_of_Z by (subst j t base; lia). subst j t base. lia. }
    rewrite Ha. subst base. rewrite (pf_mem_cell k mem e c s i j t Hi Hk He Hj Ht).
    rewrite pf_wbytes_inside; rewrite ?L, ?u64_of_Z by lia; [|lia|lia].
    replace (Z.to_nat (e - 4 * (i + Z.of_nat k) + 4 * j + Z.of_nat t - (e - 4 * (i + Z.of_nat k)))) with (Z.to_nat (4 * j) + t)%nat by lia.
    symmetry. f_equal. apply pf_bytes_nth; assumption.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
  - rewrite pf_mem_frame by lia. symmetry. apply pf_wbytes_outside; rewrite L, u64_of_Z by lia; lia.
Qed.

Theorem popfree_spec_of_code : popfree_spec segs p.
Proof.
  intros regs mem i e c s n H10 H11 H12 H21 H19 Hin He Hc Hs Hcs Hok.
  destruct (popfree_loop_run regs mem (seg_rom segs) i e c s n H10 H11 H12 H21 H19
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hc Hs Hcs) as (regs' & Hms & R10 & R11 & R12 & R21 & R19 & R14 & R15 & Ro).
  { intros d m Hd Hdm. eapply (store_ok_sub segs mem _ _ (Z.to_nat (4 * (n - i))) m); [| exact Hok | |]; rewrite !u64_of_Z by lia; lia. }
  exists regs'. rewrite (pf_mem_wbytes (Z.to_nat (n - i)) mem e c s i) in Hms by lia.
  replace (i + Z.of_nat (Z.to_nat (n - i)))%Z with n in Hms by lia.
  split; [exact Hms|]. split; [exact R10|]. split; [exact R12|]. split; [exact R14|]. split; [exact R15|]. exact Ro.
Qed.

End PopFreeLoop.
