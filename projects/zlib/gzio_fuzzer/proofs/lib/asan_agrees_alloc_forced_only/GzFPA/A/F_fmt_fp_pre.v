(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/BA/F_fmt_fp_pre.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 3 of its 318 lines of code are new or changed and 5 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.SF Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.P Require Import FmtFp_split.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import F_memset F_memcpy F_fwritex F_pad F_frexpl FmtFp_facts F_fmt_fp_lib F_fmt_fp_calls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Lib Require Import ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_fmt_fp_pre () := KReplay.lz_vm "##bVI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!t6=Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!u3>Z02C!s{78eq_ind_r!s~<3pow!t^82eq!t]>4pred!s{=sub!sC<>pow_pos_nonneg!uh>t!uh@1!u,84True!u/>:pow!tH&K!um;!t$39Datatypes:comparison!t2>7!sL%eK!sm;4list01I4!sg&9micromega:ZM!s1';!s|%Proof!yJ4!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE2!sIE!tbE3Op201K!uqA1!vX<8B!uJ&C!yI@CZ!sT$Checker_sou!w5?bool!#5i-!sF81!t@A=!t@0C!y}<4fin!#36<6shiftl!}k=!sF%_1_!sJ=4ones!#5[76!#5[$!s`=landC!#93?;bv_unsignedC:9OSSVerify6!}T$s4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only4GzFP3Lib3Mem4sx32!v<=modulo!#4]9x01!#7-<mu!vO=3addC3!ul%7tactics<f_equal_help!{^E3!t'<9pow_add_r!#3cE8!sJF5!sJF3!}=I3!{Y<6option0!wR>divide!yDA8bv_swrap!sMAD!yk-_in_rang!t$B:bv_!x|$us!#9t<di!sK$!{r83not!y$=div!sC<=mod_pos_bou!|[>!sM$neg!sM25!wE$8PreOmega1Z;div_0_r_ext!sL>mod!sLE:!w[%_alt!#@Y9x!#5>>list!#847!#<{:!y~E5Psatz06!sOK!#9}>3Pol!#91-!#AA5!t_L2!u|<3nat!sEC1!vBN2!taK5!sOK7!tLN!tx7!#A#+3!sD@1!#3pE7!#I|F!#?eE5!#4`H5!{=85False00!#:/m2SF;SFW1_lemmas:swrap32_eq!#4F@7Z_to_bv!#;bq6MStateA!#5|'lit_wrap!#4,24Zdiv1Z>mod_mod_!#7L%!#:<;land_ones!u#r7ZBridge;!v-&_eqm!#9B<shiftr!vxA9bv_!#?^%!sn;;lt_ge_cases!#5V8or!#M$>mod_unique!{`F6!vs=mod_smal!#?Y<?!uh%_div_pow2!sOBl_mul!sO%!wmrSFModel;!ym&of_Z!}cE6!sIE7!#<J<opp!u<z8!{4$W64!t-i5GzFPA1A<F_fmt_fp_pre;lor32!#@1%!uZ<lo!#Vg=eq!#Uj<3b2z!s}>tb!vYn1P;FmtFp_split5ffp_j!tJ<8eqb_spec!#M];7reflec!#SMH:!sJF!#9v<!#R_$2!#NpA2!t2F!#[t2!sj-negb!sD=and!x4=9lt!vK%!#3s<!zj%0!#]#=!sH'!#3L<7!#84%!tV>and_comm!{x~8seqz_b2z".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Record midK := MidK { K_pad : list byte; K_jk40 : list byte; K_jk8 : list byte; K_jk3 : list byte; K_jk12 : list byte; K_jk37 : list byte;
                      K_p1 : Z; K_prefix : Z; K_pl : Z; K_plz : Z; K_pfx : Z; K_Ft : bvmap 5 word }.

Lemma wfile_frame_below : forall m Fp fl0 j1 j2 lbfw B c jk (a : Z) bs,
  wfile m Fp fl0 j1 j2 lbfw B c jk -> (0 <= a)%Z -> (a + Z.of_nat (length bs) <= Fp)%Z -> (a + Z.of_nat (length bs) <= B)%Z ->
  wfile (write_to_mem m (wa a) bs) Fp fl0 j1 j2 lbfw B c jk.
Proof.
  intros m Fp fl0 j1 j2 lbfw B c jk a bs (FC & BUF & REST) Ha HF HB.
  pose proof (rw_cells_bound _ _ _ _ FC) as B1. pose proof (rw_cells_bound _ _ _ _ BUF) as B2.
  split; [|split; [|exact REST]].
  - apply rw_cells_frame; [exact FC | lia | lia | right; lia].
  - apply rw_cells_frame; [exact BUF | lia | lia | right; lia].
Qed.
Lemma wfile_transport_below : forall W m m' Fp fl0 j1 j2 lbfw B c jk,
  wfile m Fp fl0 j1 j2 lbfw B c jk -> munch W m m' -> wmono asegs m m' ->
  (forall iv, In iv W -> (snd iv <= Fp /\ snd iv <= B)%Z) ->
  wfile m' Fp fl0 j1 j2 lbfw B c jk.
Proof.
  intros W m m' Fp fl0 j1 j2 lbfw B c jk (FC & BUF & REST) MU WM HW.
  assert (D : forall A n, (Fp <= A)%Z \/ (B <= A)%Z -> disjoint_from W A n).
  { intros A n HA. clear -HW HA. induction W as [|[lo hi] W IH]; [exact I|]. cbn. split.
    - specialize (HW (lo, hi) (or_introl eq_refl)). cbn in HW. lia.
    - apply IH. intros iv Hiv. apply HW. right. exact Hiv. }
  split; [|split; [|exact REST]].
  - eapply rw_cells_transport; [exact FC | exact MU | exact WM | apply D; left; lia].
  - eapply rw_cells_transport; [exact BUF | exact MU | exact WM | apply D; right; lia].
Qed.

Ltac transport_chunks segs m a bs ::=
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_write_other segs m a bs A2 bs2) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_write segs m A2 n2 (wa a) bs) in H
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_frame segs m A2 cs2 a bs) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : wfile m ?Fp ?fl0 ?j1 ?j2 ?lbfw ?B ?c ?jk |- _ =>
      first [ apply (wfile_frame_below m Fp fl0 j1 j2 lbfw B c jk a bs) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_frame segs m A2 cs2 a bs) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_frame segs m A2 xs a bs) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_frame segs m A2 xs a bs) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_frame segs m A2 xs a bs) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_frame segs m A2 xs a bs) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  end.

Ltac transport_after_call segs m m' MU WM ::=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wfile m ?Fp ?fl0 ?j1 ?j2 ?lbfw ?B ?c ?jk |- _ =>
      first [ apply (wfile_transport_below W m m' Fp fl0 j1 j2 lbfw B c jk) in H;
              [ | exact MU | exact WM | let iv := fresh "iv" in let Hiv := fresh "Hiv" in
                                       intros iv Hiv; cbn [In] in Hiv; decompose [or] Hiv; try subst iv; cbn [snd]; first [lia | contradiction] ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; slia ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ unfold sub_fp; cbn [outside]; intros; slia | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end.

Ltac transport_chunks_extra_wfile m a bs n Hn Ha Hl :=
  repeat match goal with
  | H : wfile m ?Fp ?fl0 ?j1 ?j2 ?lbfw ?B ?c ?jk |- _ =>
      first [ apply (wfile_frame_below m Fp fl0 j1 j2 lbfw B c jk a bs) in H;
              [ | exact Ha | rewrite Hn; tslia | rewrite Hn; tslia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  end.
Ltac transport_call_extra_wfile segs W m m' MU WM :=
  repeat match goal with
  | H : wfile m ?Fp ?fl0 ?j1 ?j2 ?lbfw ?B ?c ?jk |- _ =>
      first [ apply (wfile_transport_below W m m' Fp fl0 j1 j2 lbfw B c jk) in H;
              [ | exact MU | exact WM | let iv := fresh "iv" in let Hiv := fresh "Hiv" in
                                       intros iv Hiv; cbn [In] in Hiv; decompose [or] Hiv; try subst iv; cbn [snd]; first [lia | contradiction] ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  end.

Lemma div9_magic : forall x, (0 <= x < 2^33)%Z -> (x * 954437177 / 2^33 = x / 9)%Z.
Proof.
  intros x Hx. symmetry.
  apply (Z.div_unique _ _ _ (x * 954437177 - 2^33 * (x / 9))%Z); [|lia].
  left. pose proof (Z.div_mod x 9 ltac:(lia)) as E. pose proof (Z.mod_pos_bound x 9 ltac:(lia)) as R.
  set (q := (x / 9)%Z) in *. set (rr := (x mod 9)%Z) in *. clearbody q rr. subst x. lia.
Qed.

Lemma need_magic : forall x, (0 <= x < 2^31)%Z ->
  (Z.shiftr (Z.land (Z.shiftr (Z.land (Z.shiftl x 32) 18446744073709551615 * 4099276461301563392) 64) 18446744073709551615) 33 = x / 9)%Z.
Proof.
  intros x Hx. rewrite Z.shiftl_mul_pow2, !Z.shiftr_div_pow2 by lia.
  change (2^32)%Z with 4294967296%Z. change (2^64)%Z with 18446744073709551616%Z.
  rewrite (land_W64_small (x * 4294967296)) by lia.
  replace (x * 4294967296 * 4099276461301563392)%Z with ((x * 954437177) * 18446744073709551616)%Z by lia.
  rewrite Z.div_mul by lia. rewrite land_W64_small by lia. apply div9_magic. lia.
Qed.

Lemma dn_mask_eq : forall sh, (1 <= sh <= 9)%Z ->
  Z.lxor (Z.land (bv_swrap 32 (Z.shiftl 18446744073709551615 sh)) 18446744073709551615) 18446744073709551615 = (2^sh - 1)%Z.
Proof.
  intros sh Hsh.
  assert (C : (sh = 1 \/ sh = 2 \/ sh = 3 \/ sh = 4 \/ sh = 5 \/ sh = 6 \/ sh = 7 \/ sh = 8 \/ sh = 9)%Z) by lia.
  destruct C as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | -> ]]]]]]]]; reflexivity.
Qed.

Lemma dn_q9_eq : forall sh, (1 <= sh <= 9)%Z -> bv_swrap 32 (Z.shiftr 1000000000 sh) = Z.shiftr 1000000000 sh.
Proof.
  intros sh Hsh.
  assert (C : (sh = 1 \/ sh = 2 \/ sh = 3 \/ sh = 4 \/ sh = 5 \/ sh = 6 \/ sh = 7 \/ sh = 8 \/ sh = 9)%Z) by lia.
  destruct C as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | -> ]]]]]]]]; reflexivity.
Qed.

Lemma pow2_sh_range : forall sh, (1 <= sh <= 9)%Z -> (2 <= 2^sh <= 512)%Z.
Proof.
  intros sh Hsh. split.
  - change 2%Z with (2^1)%Z at 1. apply Z.pow_le_mono_r; lia.
  - change 512%Z with (2^9)%Z. apply Z.pow_le_mono_r; lia.
Qed.

Lemma q9_range : forall sh, (1 <= sh <= 9)%Z ->
  (0 < Z.shiftr 1000000000 sh /\ Z.shiftr 1000000000 sh * 2^sh <= 1000000000)%Z.
Proof.
  intros sh Hsh. rewrite Z.shiftr_div_pow2 by lia. pose proof (pow2_sh_range sh Hsh). split.
  - apply Z.div_str_pos. lia.
  - rewrite Z.mul_comm. apply Z.mul_div_le. lia.
Qed.

Lemma wrap32_sx32 : forall ww : word, bv_wrap 32 (bv_unsigned (sx32 ww)) = (bv_unsigned ww mod 4294967296)%Z.
Proof.
  intros ww. unfold sx32. rewrite unsigned_lit_wrap, swrap32_eq. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with 4294967296%Z. change (2^64)%Z with 18446744073709551616%Z.
  pose proof (bv_unsigned_in_range 64 ww) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 64)%Z with 18446744073709551616%Z in R.
  Z.div_mod_to_equations. lia.
Qed.

Lemma swrap32_shr_small : forall v sh, (0 <= v < 4294967296)%Z -> (1 <= sh <= 9)%Z ->
  bv_swrap 32 (Z.shiftr v sh) = Z.shiftr v sh.
Proof.
  intros v sh Hv Hsh. rewrite Z.shiftr_div_pow2 by lia. pose proof (pow2_sh_range sh Hsh).
  assert (R : (0 <= v / 2^sh < 2147483648)%Z).
  { split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. nia. }
  set (X := (v / 2^sh)%Z) in *. clearbody X. rewrite swrap32_eq. Z.div_mod_to_equations. lia.
Qed.

Lemma shr_small_range : forall v sh, (0 <= v < 4294967296)%Z -> (1 <= sh <= 9)%Z -> (0 <= Z.shiftr v sh < 2147483648)%Z.
Proof.
  intros v sh Hv Hsh. rewrite Z.shiftr_div_pow2 by lia. pose proof (pow2_sh_range sh Hsh).
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. nia.
Qed.

Lemma land_sx32_mask : forall (ww : word) sh, (1 <= sh <= 32)%Z ->
  Z.land (bv_unsigned (sx32 ww)) (2^sh - 1) = ((bv_unsigned ww mod 4294967296) mod 2^sh)%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre ()) [] "#$4ap%1p%2p%3p'2g0000g000SS10g0011S11Q!s%1g001VS12O1O1S13O1S14!s2%5O1S16O1S17O1g002;S18g002YS19g0034S1:g003PS1;Q12O1f0O2S1<Q1:f0Q1;Q!si%=O2S1>O2g003nS1?Q!sl$4LS1@!sK$1Q!tL'Af1O2S1B!sH&iS1C!s1%5Cf0!tR$5aS1DQ1@Q1Af2O2S1EQ!tJ&O2S1FO3i201zpB0120g006>S1GQ!s~%g006fS1Hg007BS1IQ1AO2S1JQ1:Q1If2O2Q1HQ1I!t+&3O2S1KO2pB1000!s+%!sQ%!s_&Lg007`S1Mg008<S1NQ1Af4f1O3pB0000i212Ha!tY$1Q1LQ1M!se'!t-$4O2S1O!t--121f1g008`S1Pg009:S1Qg009`S1R!tE'O2Q1JeS1SO1!u-&!tv$T!u1'!sw+!vV%:AS1Ug00:aS1V!v_$;MS1WQ!s3'mS1XQ18!w=%Yg00<KS1ZQ18!sE$<iS1[g00=MS1\!s;'>8S1]g00>WS1^Q1^g00?7S1_g00?WS1`!tG%@BS1a!s1&eS1bQ18Q1!ww$cg00AHS1d!s9$!x&,eO3S1fg00AkS1gQ1fO4g00BRS1hO7g00C2Q!tS&Q1_O2S1ig00CTf0f2Q!vN$DFS1jg00DfS1kO2Q1CQ!s6$EFf0!xL%kO3dg00F2!tI$If1O3O4S1li224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!xI$5!sr$C!s+$D!{\&!uH&mQ1mO3!xH$5f0!xe&5O2O1i267__arith!sy$6i276__sat1!s6$7i28!s6%0!s6$8!s<%g00FQ!t0'!{9&G1f1O1O6Q!|9'GUS1nf1O1Q1DQ1B!t_,O3S1oeQ1og00H3S1p!u&$nf2O1!u:+g00HOS1qg00HmS1rQ17g00IWS1sf4!uL%tf0!tG$JoS1uQ1uQ!sL$!{5%v!~-'!s%n6O1!s$SS1wO1S1xO1S1yO2S1zQ1KO2S1{!}R$120Q1?!uj$!u4&Q1sf3!uU%|Q1EO2!v/+f0Q!s\,g00KO!sA$!xa+yg00KiS1}f0!t2$!t/,@Q1A!wI$=!#4W$~O2S20Q!w=&@Q1Ag00LFS21Q1~!sI$22!tG-!sg'=O2f0!tO-LcS23!tR'@Q1AO1S24Q24Q1=Q22Q1P!sC%!~d&24!sz&U!~R$Q!~Z&Q1YQ!~F&Q1[!|g,]Q!~2$Q1_Q!~$$Q!}]&=O2S25Q1gg00M@S26!s<$aQ18Q25Q1cO3S27!s-$O4Q1hO7Q1iQ1l!|_%!|S%!|J%!|B4=Q2!zh%=f0!ua$2!|A,f3O!{v%6O8Q1}Q20!wc$g00Mc!v;$~f2p-0!uVAg00NFS28!u[7g00NjS29!sB:ONS2:!sB7f3O6S2;!vYBcg00P2S2<Q25!v5&O7g00PYS2=Q1^!wBJIO2S2>Q2<Q27!sm'8!v~Ai294__p!#4P$9!vA'9f1Q1>O2!#9}&!w;$1O2!#9z/5!s+$9f!#;2$!#3q%3O2f3f!w`$2126!w:DQ!w59Q!w09!u|BeQ2<Q1c!yo'2;O7Q!v^H!vS%!s`+S2?!vVC!vN2Q1<f1!vN'f1!vF<f3!}^%!vA-S2@O5O6O4g00Q;Q1EQ1yO2!~\'!#66$t!s:$S2AQ1K!#3y1!#6W,5O2S2B!sQ&CQ1O!#3k,!~h,uQ2AO1!s\$zO1Q1KQ1K!sE-!~m'!t#%2AQ1z!#30'!sD+!sJ+O2!#5v'g00Q[Q10Q15O1Q1vO2S2!#B^%!y4$6O1O2S2!#61-Q1uf0!ue%2C!#6o2D!tN$1Q!#8y%wO1S2FO2!sU&F!sm1!sp%!t'%!su1g00RB!#9m%!wo$!{8%vO!#CJ$vg00S5Q17O!{E$g00S^S2G!sy$!tP'2BQ!tH3!#:Zs!s%5x!#:\D!s$CS2H!u,&g00T?S2I!#:''Q1IO3S2JO1S2K!ve-!w<+!yh$6!ug+!uq+2HO2S2L!sJ$}!#:t$TXS2MQ2L!sL$O2!sh$!s3'O3!yB%g00U5S2N!s@'!#E\&!zj$O!w_-u!tU67!tU;P!sg&Q!sw%2Q!tD&!tB,\S2RQ!sN&!tB$y!#5}%S!tB$!s7%!tB78!tB;T!tB&UO!~M$2U!sw$!tB-VCS2VQ!sN&Q2J!v|&2M!t469!t4;W!u$&I!v_-ViS2XQ!sA'!t#+!u58:!t#;Y!s8&Y!t#'Q2MQ!s<'!st;;!st9!s[+2G!sO&<!sJ+!yk+!s>$=O2S2Z!yK+!tB$Z!ws&!t8$!s3'!td,N!s;'Q!y63!sx$>O2S2[!wR&\!xn&\!sl&!sj'RQ!sI&Q!x^3!sj$?O2S2]!sj&^!x>&^!x>0Q2VQ!sI&!x91!sg$@O2S2_!wq3Q2XQ!s<'!wl0!sZ$AO2S2`!sD&`!wL0`!wL0!sT$B!w+2!w^1C!w^:!~G+2H!~G&aO1!tW'!si1D!si4S2b!wo&2H!te$b!s{$!wo&!s3'!wo0!s;%!~2&!y~%c!wz1!tC1E!tC6d!s_&e!x:&e!t7&!x:-d!t5+!uN%!#7w$!s4%!t24F!t26f!t2&g!xZ&g!xZ5!sI%Q2a!xZ-!t#1G!t#6h!th&!xr1h!sr2!ts5H!sr6i!s\&i!y20!s<&!sl8IO!}U:!yJ$!sM+J!sM1!}X'!sF+K!tQ+j!}`1j!sX$!xo&!s3'!xo0!s;%!}`3!t$+L!t$+k!sO$S2l!x6&l!st&!xT-!sI%!}h3!sr+M!sr+m!sr&n!x<&n!x<5!sI%!}p0!so+N!so+o!sL%!x+2o!sb2!tS/O!sb+p!sL&p!wt0!s<&!s\2P!wG018f5Q1PQ1QQ!#ZT%!w'%2OeS2qO1!vi+f0!vK$!#Aa%O2f=!s]0!}S&2ce!sZ/8!sZ%8!sE&fEQ!sz1@!sF%@!sz'M!sF2!|w%fH!xi+GQ1AfTO2Q!#^F'UO!#^F0VO2S2r!#^F2!#]e$NQ1AfW!#^1+!#^';WO2S2s!#^'0g00WOQ2rQ1yfSO3g00X4S2t!v}$!#Sf+Q1}Q2s!#O~&0120O2Q!sL8!t8%X!#PS+!#EN$CQ18fMfFO3f0!sY9Z!sY'f6Q!#_?,[!v#2\!zD,!#J@&!s%<g00XNS2uQ1Vg00XnS2vg00YZS2w!sD%ZCS2x!s1&l!s-%[M!#\$&2yg00[kS2z!s@%\TS2{Q!s%:g00]3S2|!#DI$}O1S2~O1S30O1S31O1S32O1S33O1S34O1S35O2S36O3S37Q!t]$Q!tX$Q2yQ!t?$Q34O2S38O3!sE'!s<%1O2S39!sY92}O2S3:O3!s6'|O2S3;O3!s$%g00]RS3<Q!uu'^>!s-&g!vN$yO2Q3;O3S3=!tB02{Q35!v1$3>!s?&36!s/'8!u4:2O2S3?!u43!yM$!s{%~O2S3@!tj'!tn&_PS3!#e6$!w|$Q2v!t?E39!t4+3:Q!ue,Q!u`'Q!uF,!sZ+>!sZ,7!tq13O2!s@'?!s/'9!s`-!u%0O3Q!t~&!#T5%!s9$!#fY+`<S3B!si$!s+-!#fk$6O2f:!s2&:O2O4f2!sF08O2f4g00`ZS3CQ18O1O4O4f1!sq67!sq$!sL+f3!sD09O2f5!sD,O4O4!#UxC!#ZF:a8S3D!#V<U!#Y:$yO2S3EQ1gQ2>!#Y:&6S3F!#VGI!#^,$!#i;$1g00a\S3G!#nt&3HO2S3I!t9&2FO2S3JO3!t;$6!{M%bAS3K!vZ$E!sm+Q3H!#el$!s8-GQ1!#os'3L!{_%M!#_:'O8!t}+!v\PQ!vW]2!uR$N!vW2!vTI!#aU$3MQ!v+0Q!v#&N!um&3GQ!u`%!v#+3GQ!v{+O2S3O!uwO!#\OU!#[m%!wK'!#7&%3P!#cP'!sc?3Pg00bdS3QQ3E!#`s'!wn[!zNJ3I!vm4E!v[,13!vm&3P!vXe2?!#ckBQ!uq~!uq6O!uq<14!y[%c!yF~!t6$e!yF,!zg'2!#b|'!#gV8<O6!#c<J1cQ1gQ!z=+O8!s$/!#fuB:4__x2!s4$:i2;4__x!#A?$;i2<4__x!sP%<i2=4__x!#cw$=i2>4__x6!s4$>i2?4__x7!s4$?i2@4__x8!s4$@i2A4__x9!s4$Ai2B5__x1!#C~$B!s+$9!#ARCQ2Jg00cKS3R!#B+$S3S!#K{'f4!#LX%!#Kp%f:O2S3Tf8!#Ka-aQ!sa'!#R\'f9!s^/2Hf:O2f6!s[-19Q1TQ1Hf3!#Fz&!tD'f7Q21Q3Tf5!sU2:Q1I!#b?$Hf4!s\4:!tr,;!t:6!#j[+8O2!#Hf$!t;%f8!sN'!s+J!#h:&:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!#hp-]!#hp$>fEf=fLfSfD!#L+%^O2f]fKfRfCfJf:fQf9fXf\OB!#i>$i2C7__sat2!#z$$Ci2D3H1!xo%Di2E1x!s1$Ef1f0O2n20110!s#$12112E000i2F1D!sc$Fi2G!st%19!s7$G!sz'H2H!t-%Hi2I2H5!s2$Ii2J3H1!s?%Ji2K3H1!s@%Ki2L2r!{h%Li2M2q!s2%Mi2N3H1!#{u$Ni2O3H17!s3$Oi2P3H16!s3$P!sk'Q3H14!s3$Qi2R2r!#st$Ri2S2q!s2%Si2T3H1!|u%Ti2U3H1!t:%Ui2V3H1!sM%V!tr'W2H!uQ%Wi2X2r!u2%Xi2Y2q!s2%Yi2Z2H!tp%Zi2[2H!to%[i2\2H!tn%\!s+$Ii2]2H!tm%]i2^1r!s1$^i2_1q!s1$_i2`2H!tj%`i2a2H!ti%ai2b2H!th%b!s+$Hi2c1H!s1$ci2d1R!s1$dQ2Dg00chQ1v!$#&$r!#~/$eMQ17Q2DO!#j[$f3Q2D!$#K+!#mV$O3eO8!#m[&KO2O!#Wj$t!s3$g00g[!#oH$Q1Kf0O4O!uQ%FQ1qQ1|!$#^%!sO$hAQ1|f2Q2@O3O6Q1Ff0!sS&ci2e3Hsh!yx$ei2f2!s2&fi2g2ww!s2$go").
Qed.

Lemma rm_q9_small : forall v sh, (0 <= v)%Z -> (1 <= sh <= 9)%Z ->
  (0 <= (v mod 2^sh) * Z.shiftr 1000000000 sh < 1000000000)%Z.
Proof.
  intros v sh Hv Hsh. pose proof (q9_range sh Hsh) as [Q1 Q2]. pose proof (pow2_sh_range sh Hsh).
  pose proof (Z.mod_pos_bound v (2^sh) ltac:(lia)) as R.
  set (P := (2^sh)%Z) in *. set (q := Z.shiftr 1000000000 sh) in *. clearbody P q. nia.
Qed.

Lemma dn_carry_eq : forall v sh, (0 <= v)%Z -> (1 <= sh <= 9)%Z ->
  u32 (Z.shiftr 1000000000 sh * Z.land v (Z.shiftl 1 sh - 1)) = ((v mod 2^sh) * Z.shiftr 1000000000 sh)%Z
  /\ (0 <= (v mod 2^sh) * Z.shiftr 1000000000 sh < 1000000000)%Z.
Proof.
  intros v sh Hv Hsh. pose proof (rm_q9_small v sh Hv Hsh) as R.
  rewrite Z.shiftl_1_l. replace (2^sh - 1)%Z with (Z.ones sh) by (unfold Z.ones; rewrite Z.shiftl_1_l; lia).
  rewrite Z.land_ones by lia. split; [|exact R]. unfold u32. rewrite Z.mul_comm. apply Z.mod_small. lia.
Qed.


Lemma seqz4_eq : forall ws i v, wval ws i = v ->
  Z.shiftl (Z.b2z (bv_unsigned (sx32 (wnth ws i)) <? 1)) 2 = (if v =? 0 then 4 else 0)%Z.
Proof.
  intros ws i v Hv. pose proof (zr_word (sx32 (wnth ws i)) : (0 <= _ < 2^64)%Z) as R. unfold wval in Hv.
  destruct (Z.eqb_spec v 0) as [E|E].
  - subst v. rewrite (proj2 (sx32_zero (wnth ws i)) E). reflexivity.
  - assert (bv_unsigned (sx32 (wnth ws i)) <> 0%Z) by (apply (proj2 (sx32_nonzero _)); lia).
    destruct (Z.ltb_spec0 (bv_unsigned (sx32 (wnth ws i))) 1); [lia | reflexivity].
Qed.

Lemma e9_eq : forall k, (-1000 <= k <= 1000)%Z ->
  bv_swrap 32 (Z.land (Z.shiftl (Z.land (4 * k) 18446744073709551615) 1) 18446744073709551615
               + Z.shiftr (Z.land (4 * k) 18446744073709551615) 2) = (9 * k)%Z.
Proof.
  intros k Hk. rewrite !land_W64. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  change (2^1)%Z with 2%Z. change (2^2)%Z with 4%Z. change (2^64)%Z with 18446744073709551616%Z.
  rewrite swrap32_eq.
  destruct (Z.lt_ge_cases k 0).
  - rewrite <- (Z.mod_unique (4 * k) 18446744073709551616 (-1) (18446744073709551616 + 4 * k)) by lia.
    rewrite <- (Z.mod_unique ((18446744073709551616 + 4 * k) * 2) 18446744073709551616 1 (18446744073709551616 + 8 * k)) by lia.
    replace ((18446744073709551616 + 4 * k) / 4)%Z with (4611686018427387904 + k)%Z by mlia.
    mlia.
  - rewrite (Z.mod_small (4 * k)) by lia. rewrite (Z.mod_small (4 * k * 2)) by lia.
    replace (4 * k / 4)%Z with k by mlia. mlia.
Qed.

Lemma sx32_wval : forall ws i, (wval ws i < 2147483648)%Z -> sx32 (wnth ws i) = Z_to_bv 64 (wval ws i).
Proof.
  intros ws i Hv. unfold sx32, wval in *. f_equal. rewrite swrap32_eq.
  pose proof (zr_word (wnth ws i) : (0 <= _ < 2^64)%Z) as R. Z.div_mod_to_equations. lia.
Qed.

Lemma pow10_small : forall n v, (1 <= n)%Z -> (10 ^ n <= v)%Z -> (v < 1000000000)%Z -> (10 <= 10 ^ n <= 100000000)%Z.
Proof.
  intros n v Hn Hle Hv.
  assert (n < 9)%Z.
  { destruct (Z.lt_ge_cases n 9) as [|Hge]; [assumption|]. exfalso.
    assert (10 ^ 9 <= 10 ^ n)%Z by (apply Z.pow_le_mono_r; lia). change (10^9)%Z with 1000000000%Z in *. lia. }
  split.
  - change 10%Z with (10^1)%Z at 1. apply Z.pow_le_mono_r; lia.
  - change 100000000%Z with (10^8)%Z. apply Z.pow_le_mono_r; lia.
Qed.

Lemma fmt_fp_cnt_step : forall k v i e,
  fmt_fp_cnt (S k) v (i, e) = (if i <=? v then fmt_fp_cnt k v (i * 10, e + 1)%Z else Some (i, e)).
Proof. reflexivity. Qed.

Lemma seqz_b2z : forall x, (-2^63 <= x < 2^63)%Z ->
  Z.b2z (Z.land x 18446744073709551615 <? 1) = (if x =? 0 then 1 else 0)%Z.
Proof.
  intros x Hx. rewrite land_W64. destruct (Z.eqb_spec x 0) as [->|Hne]; [reflexivity|].
  destruct (Z.lt_ge_cases x 0).
  - rewrite <- (Z.mod_unique x (2^64) (-1) (x + 2^64)) by lia.
    destruct (Z.ltb_spec0 (x + 2^64) 1); [exfalso; lia | reflexivity].
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec0 x 1); [exfalso; lia | reflexivity].
Qed.

Lemma lor32_range : forall t, (0 <= t < 256)%Z -> (0 <= Z.lor t 32 < 288)%Z.
Proof.
  intros t Ht. pose proof (Z.add_lor_land t 32) as E.
  assert (0 <= Z.land t 32)%Z by (apply Z.land_nonneg; lia).
  assert (0 <= Z.lor t 32)%Z by (apply Z.lor_nonneg; lia). lia.
Qed.

Lemma a9_eq : forall k, (-1000 <= k <= 1000)%Z ->
  Z_to_bv 64 (Z.shiftl (Z.land (4 * k) 18446744073709551615) 1 + Z.shiftr (bv_signed (Z_to_bv 64 (4 * k))) 2 + -9)
  = Z_to_bv 64 (9 * (k - 1)).
Proof.
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre ()) [] "#$K%p%1p%2p%3p'2g002;S10g002YS11g0034S12g00[MS13g0011S14Q!s%$g00a\S15!s4$5!s%+g001VS16O1!s$%S17!s1'O1S18O1S19f0O2Q12f0g003PS1:Q!s?%;O2O2S1<g00hdg00LFS1=Q1=g00FQS1>g00HOg00KiS1?Q1:!tX%Q!t<%S1@O1S1Af1O2S1B!sE$5!s%~!s%x7O1S1C!vP,!s$~!s$52S1D!vU$6O1O2g00jGS1Eg00jgS1Fg000SS1G!w;'!s%%@!sd'S1HO1S1Ig00eMS1JQ1IQ1B!x?%K!wr'!wo&LO2O2Q13!ui$!w|$MO1S1NO2Q!xF&!s6$Og005aS1Pf1!te,!tg$3nS1QQ!zi$JoS1RQ1Bg004LS1SQ1L!sS$H!uG%TO2S1U!sQ%4iS1VQ10Q1RQ!yn$Q1>f0!t%,Q1EQ1F!u/$!u5%?Q1Af!u8$W!u$%!u/&!tw$TO2!so$?Q1OQ1Pf2!tr/!sE$S1XO3i201zpB0120Q!u&$Q1B!s+$!tX3!s2$W!s_&Y!td0f0!tI6XO3!s}1?Q1UQ!uw,!sc$S1ZO2!t=5f0!ub$W!s}Eg00TXS1[!u+$!t&%!sY&!u95?Q1YQ1ZO2!~>%!sz6g00S^S1\!st$A!x9$T?S1]!sq'Ag007BS1^O3S1_O1!s>'W!t-'AQ1[!s5$AO2S1`!wI&!s6%O2O3pB1000g00U5S1a!s@'g006fS1bQ1^!s`&cQ11Q12!s7$!x2%Af3O2S1d!sG&eO2Q1bQ1e!t%&!t#,\S1fQ!sN&!sI$AQ1^O2!sw$!s4%!sw'4O2S1g!sw&hO2!t?$h!sT$!sw-VCS1iQ!sN&Q1_!uj'[!sl&5O2S1j!sD&^!uY-ViS1kQ!sA+_!wV-!s_$6O2S1l!sD&l!s_'!t#$!s<'!sT-7O2S1m!s>'f5g008`S1ng009:S1og009`S1p!vb'O2Q1ceO1!vg+f0O2S1qQ1bf0!sH+0!s%%g00XNS1rg00:aS1sg00]RS1tg00YZS1u!sI%[kS1v!s1%\TS1wQ!s%$g00]3S1x!#3A$yO1S1zO2S1{Q!s^'ZCS1|!s1&l!t?$3!{e+}Q!sy$!sq$x!s9%~O3S!zI$^>S21!s^%^gS2!t}%AO2S23!s\'xO2S24O3O3O3g00_PS25O2Q1rQ!u;$XnS26!tV%!sX'yO2S27Q1~O3Q1t!sB&24!s7%25!#4o%:AS28Q1sO1!t$&;MS29!s7$g00`<S2:!tg%;mS2;Q10f2O2f1Q!s2%3O2O4g00<KS2<Q10!s[$NFS2=g00=MS2>!s;'>8S2?g00>WS2@Q2@g00?7S2Ag00NjS2BQ!sQ&Q2?Q!sG$Q!sB$<iS2C!sB:?WS2D!tk%AHS2E!ul$^O2S2Fg00P2S2Gg00@eS2H!sA$5!wR'2I!u'$BRS2JO7Q!t/9Q!t&$Q2Ig00bdS2KQ!t0&!w^$LO4Q2JO7O7g00PYS2MQ2@O1Q2=!sr9=!u::a8S2N!sY9!td@Lg00AkS2OQ2F!tY'6Q!tT+!sb>g00bAS2P!sm%Q!v:&6O2S2QO3S2RQ2Og00M@S2S!sJ$!sP24!vd+TO3Q2IO3!tN'8!tNHQ2QQ2OQ2T!s]&S2UO8O8g00C2!s\,!w'$Vg00CTf0f2Q!~]$DFS2Wg00DfS2XO2Q1VQ!s6$EFf!zU$Q2XO3dg00F!|P%^f1O3O4S2Yi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x!#9>$6Q!#3_&!#4++2O2S2ZQ1bf2!#4+'_g00cKS2[!#5Q&!#9D-df4!#9$+!sA%f2f3!s8'!s++124!s+$5!s+$6f!sL$f:f1f8O5i277__arith!u:$7i282H0!s2$8i291r!s1$9i2:1q!s1$:i2;2H3!s2$;i2<2H2!s2$<i2=2H1!s2$=!sf'>1H!s1$>!tn&1Q!#<x%AO2O3g00H3S2\!u0$!uP$!#=#4RQ1d!#GP,!s%~!s%pHO1!s$~!s$<S2]O!#Cm$!#@Q+!s9%!#Co,3!#Co/2]!y\%!#@m%kOf2Q1^O2g00l4S2^!zP&^O2Q2ZO2Q!s8%3!#>r%!zy$3!|c%!x%6gQ!t_,4!t_<4!t_/S2_!tb&f0Q1bf4!tJ&\!t-$=Q2]Q1jO2S2`!yH8!#EA%f6!t<<6!uu<S2aQ1\!u8,2`!sr%5!sr1!#Ct&2]Q1^O3S2bO1S2c!tZ'!uv+!tz%lO2S2d!tc1S2e!t1']Q1[Q2e!tV%!tw$!s3+!~:,a!s;'Q!#D2$2]O2S2f!#D20!tF2m!w>'7!tC+!wT%S2h!so%2h!t7&!t5'fQ!sI&!sD$]!#;\%i!#DH%2]!t57?Q1Af8O2S2j!t?'8!t?+k!t?&lO!yA$2l!#Dj/Q1iQ!sI&Q2b!#De,!t179O2S2!uJ+9!t1+n!u#&!#E/'Q1kQ!s<'!s|,!u/::O2S2o!s|':!s|+p!sf&p!#EL-!s<'!sv>;O2S2q!sv';O!yN00!ys$!zE'<!zE4S2rQ!y],!sN'=!|'1s!yO1s!yO/s!yO2S2t!yR$!s>%S2uQ!yJ3!t3'>!t31v!sW&w!xy&w!y?0S2x!yB$!sL'yQ!y:3!s}'?!s}1z!sW&{!x}&{!x}0S2|!y$$!sL'}!y'1!sz'@!sz1~!xn3S3!xq%!s?%S31!xt1!sm'A!sm03!wj&3!vZ,33Q1[Q!s?&S34!sg3B!x-535Q10f5Q1nQ1oQ!#K1$!we&2feS36O1S37!vI$!#K,%!sD%S38f=Q!sE%9!#>P+!|V$bf8!sL+:p-!#>u'!s%+rQ1sQ!#I;+|!s+$!#JT-!s%%zO1S3;O1S3<O1S3=O2S3>O3!s]'{Q!#JD$!#Ii,1!s+$!zv$!uT%?!sJ$S3@!#JO0!t-$3=O1S3AO1S3BO2S3C!sJ03AO2S3D!s:&3>!tu33;O2S3EO3S3F!#Kr$!#K2'!uW33E!u%-!tq-1OO2S3GQ27O3S3H!sh%6!#L,+3H!s7/!tn,!tW2<O2S3IO3S3J!sq$!v053?!#M2%!so%!v'71wQ3BO1S3KO1!#XP$!t:8KO2O3!s|'GQ3I!uq'!us+!yQ%!#M~+Q!#My%Q2:!t_$!s+%;Q10f4O2f2g00`ZS3LQ10O1O4f1!sI05O2f3Q!sD+O4S3MQ!#N>%!#KH;B!#K+UFQ2G!#Hx+!sSBTQ!#M:'!y}%N!#M:'S3OQ!#M8WQ!#M3V3NQ!#M-0S3P!#KaI!#LZ$!#ON$OO2g00@B!s9$I!s<'!#]f'3Q!x7%OQ!#M>-3NQ!#P|+!#bF&!y5%T!#M@,S3R!v/D!ww]Q!#Mq&3S!#NIDKQ!wo0T!woZ!w%LS!s+-P!s2,3N!#Px,!}n$UO3!w;'LO2S3V!#P}%!s;'NO2S3W!wI?@!w?%QO3S3X!#Q\5=!w$VI!{L$!yr'!x3x!uU%9O2S3Y!x>$I!t<&g00ONS3Z!sc7f7O6!t^/UO8!s$,Q2VQ2Y!#R[$!#RO$!#RF$!#R>$!#R6$!#R-$i2?4__x!s:%?i2@4__x!sB%@i2A4__p!#Rt$A!#:a6!#;7&1!#;7$1!#;7'[Q2bQ!#R\&S3\!#HG&_!#A;'f6O2f3!#A%,3]Q11Q!#SO&!so'^Q!sc,!#HI+f7!#K]$S3_!#Cn+bf6!#d>+2Q19!sL$:O!#LQ%f6f7!#Si3!s+;!#T%1!s+$?!s+$@!s+$Af0Q12fFQ1;O2f4f;fFf3f:f2f9f1f@fAfEO<!#TF$!#S^$i2B2H6!s2$Bi2C2r!#TX$Ci2D2q!s2%Di2E2H9!s2$Ei2F2H8!s2$Fi2G2H!sn%G!sh'H2H5!s2$!#TU$!s\%:i2I2H4!s2$I!s+$;!s+$!tX%!#U2%Q1RQ1j!#7Y%`g00lN!s6%!#cC&Q2`p-0!x]'!#=[&24!#b3/27!#>#2!#?f23!sJ&4!sO&!#;U8;Q10f1O2S3a!#:pC!#50D!}^~0Q!}S&!#6k+bQ!}Q:3O6S3c!tT,g00m2!#36l!#8C$!#6D'RO3S3d!#=JG3d!#8N1!u8;4O6O7!#3PIAi2J4__p!#^n$J!yR-bf0!}H21O2!#`G$^!#L=,!#NE$WO2S3!#oc%3!#SP&f4!#K'&!}Q4A!s+$Jf0!#L0+2d!#Kf%d!#Kf%Q12f6!}Z%6f1f5O!|B%7!ve$!zM%!zI+!z?/!wE@R!#9w6!#7j$!#ll&O3Q3d!#>='!vbA!s_$!#PH'Af0O2S3f!#P;,!s{'!vG&3fO!#P8&124f0f6O!s|%7O6O6!sz$>f0O!#7A&4O2!#wM&jQ!#Xu11j!#Xu6!#X_5l!#XT13g!#R'/3g!#MD&1R!s3,!#XT-!s;&Q!#XI;m!#XA13!#X1$S3i!y$&i!s|&!sz'fQ!sI&Q!#X6:2j!#W|13!#5L&k!y=%3k!#W|3!sI&!#W|82m!#Wj13l!sT%!#Wj0!s<'!#Wj72o!#WX13m!sT%3m!#WX-!s<'!sd3q!#WF92rQ2tQ2uQ2xQ2yQ2|Q2}Q30Q31Q33Q!#Rb$35!s+$7Q38Q39Q3:Q1!#QH?3F!#Lm&~!#Pr3!#MT'3>!s/'I!#ON,!#MF&!#NG$!#O}H20!t4>!#Q8'J!tb'{!t'-!t%'!#9X6!#M@D!#KrD!#I3D!#Gm~!#Gm93UQ!#GI+!#G>&!#Fu7U!#DET!#D=$!#D5$Q!y=23[Q3]Q!#Bx-3gQ!#Bg-VQ10f4f5!#BL?!#B@=f0!#B04O!#@p$7!#@X,B!s+$C!s+$D!s+$E!s+$F!s+$G!sJ-!#AZ/!s+$!#AT<3`g00mV!#AI$!#A;A1{!z:+S3n!#A>;!#|o$!#A>&S3o!zg9!#A7C3S!#@eY3c!#AsDG!#:b&;O2!#@p'p!#B$-!#@9\R!#VOHR!#@'1!#?fJ!wl'qQ11f2Q12f1!u=%2!#9c,W!#9>$1W!#9>/!#?<4f0!#@9%6!#>s'!#Gw$7O3!#<M-n2001000010211000!s'$i2K1o!sU$KQ1`f0O!#Ii$>Q1EQ1BQ1LO2g00n9!s3%!#?j4!#[%$!#?oI!v{$3V!#?LA!uw'LO2S3qf0!uC,Q1>Q1U!#X1+g00nb!s8-!tmhQ!tmJ!tS'!to1Kg00oK!$;k$6>!$8o&CO1S3r!x?&!uQ's!sp&!s?/SQ1L!s7$S3t!#h|'3u!#4W%3qg007`S3vg008<!sR%f1O3pB0!x:$L2Ha!x`$LQ3qQ3v!t0't!yU-12Lf1!#g_/1!$9]$3seO1Q3u!#3G+3o!s/'n!~`Z!~>;bQ!}acg010n!s-%!#D\$3VQ1G!w1$O3S3wO2!~$Uw!~$-!#G&E<!}d%g!s7$3tO1Q1B!x9&B!w:$!w<04f0f5!#J=$!$%4$M6__sat!t+%Mi2N!s6%!ye%N!s<%O2O6Q1Dg012QQ1BO1O6O3i2O2Hk!tW$Oi2P1!s1%Po").
Qed.

Lemma j_eq : forall t p1 e, (0 <= t < 256)%Z -> (0 <= p1 < 2^20)%Z -> (-100000 <= e <= 99996)%Z ->
  bv_swrap 32 (Z.land (bv_swrap 32 (p1 - Z.land (Z.b2z (0 <? p1)) (Z.b2z (Z.land (Z.lor t 32 + -103) 18446744073709551615 <? 1)))) 18446744073709551615
               - Z.land (Z.land (Z.b2z (Z.land (Z.lor t 32 + -102) 18446744073709551615 <? 1) + -1) 18446744073709551615) (Z.land e 18446744073709551615))
  = ffp_j t p1 e.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre ()) [] "#%oMp%1p%2p%3p%4p%5p%6p'2g002;S10Q!s%$g002YS11g0034S12g007BS13f2O2S14g006fS15f2g003PS16g0011S17Q!s%7g001VS18O1O1S19O1S1:!s2%;O1S1<!s2%=O1O2O2Q11Q14Q!t'&4LS1>Q16!so$!sg&?!s6'7g00a\S1@!sD/AO1S1BO1S1CO1S1DO2S1E!t#+2g00[MS1F!tt4@!s+1@!sD4!t-&GO1S1HO1!s$/S1I!s73Jf!tA$2f2!t|+!s~'!t%%!sX4KO2O2g0141f5f!t~+Q13g015XS1Lf5!sq$!vR$MO2S1NO2Q15Q1N!t1-!u$/!w0$O!t41P!t4%03nS1Q!xX%DFS1R!s1$165S1Sg00LFS1TQ1Lf6Q!t9%UQ1F!u6-!uv$S1VO1S1WO1S1XO2S1YQ13O2S1Z!t^$8O1Q13n010!s#$20000S1[!tB%4iS1\!s1%Q[S1]g000SS1^!uU&_g005aS1`g00HOS1aQ1]Q1_Q1`f6Q1ag016RS1bg016oS1cQ13f6O2O1S1df0O2!x]%6!u#-!s%~!s%|!z/&e!x%'f!yH1!s$~!s$0S1gO2Q1a!s%$TQ1bQ1c!s2'Lf7!y7&hQ!|b&!y&$iO1S1jO2S1kQ!se%!y#%O2O1!sO$!s2$!sA&af5!s0$S1l!x%%g017LS1mf7f6f5O3S1nO3i201zpB0120Q!zx$Q!zs$Q1S!tX$UQ!t>%o!zB$!z?>p!s[$\!s+$!yj&Q!yv3Q1d!t+1hQ1XO2!{E&q!t+<!z8'!vO/f0!ug4!u]&Q1nO3!uH%g018kS1r!u>$6Q!|b%s!v$$9MS1t!u#'UQ1sO3!td$!s1$2S1uO2!s6$h!s6&v!u0$!sX+Lf8!wh&w!sb&\Q1Rf1!uP'Lf:!sF&x!uZ$S1y!u]&zO3f1!sm,9!sM&{!sm$S1|Q1rQ!sS+}!tA-!s:$3Q1zO2S1~!t7,;!sh%20!vk-21!t}1!sO$<!sO&2!sO+3S2!u0&g00DfS24f1O3S25!tp,!s`$=!s`&6!s`/7g00:AS28g00:aS29O1g00;MS2:Q!s3&`ZS2;Q10!s3$<KS2<!s3&1:0S2=g00=MS2>!sH'>8S2?g00>WS2@Q2@g01:TQ!sF&Q2?Q!s<';8S2AO5S2BQ2BO6g00C2Q!sn,?7S2CO2S2Dg00CTf0f2g008`S2EQ1RQ24O2!ul+EFf0f2O2Q24O3dg00F2!un$3f1O3O4S2Fi214__ffpB2121i228__varmap!s8$2i235__wit!s5$!vn&Q24!sx$f0i247__arith!sG$4S2Gi252e1!zb$5f!u&%T?S2HQ27O1S2Ig006>S2JQ1?Q1DO2S2KQ15Q13Q1?O2S2L!#:`$!sB$!s?'EO2pB1000S2M!s/'N!sN'!s\$Og007`S2Pg008<S2Q!t,%f1!|=$000i262Ha!te$6S2RQ2OQ2P!si'!t-+pB1!sF$Sf1Q2Eg009:S2Tg009`S2U!t='O2Q2LeS2VO1S2WQ2Mp-!#A8%XNS2XQ29g00]RS2Yg00YZS2Z!sD%[kS2!#:k%\TS2\g00]3S2]O1O2S2^g00ZCS2_!sH%Zl!wr$!~f'S2`Q!sc$Q2]O2S2aO3O3g00_PS2bO2Q28!zW$O3S2cQ!zd-<S2d!s\$d!s}%;mS2eQ10f!sz$ff1Q!{+&O4!s2/S2gQ!{8+0NFS2h!zk4Q2Cg00a8S2i!sB:<iS2j!sB:?WS2k!tb%M@S2l!s1%@eS2m!uo$9O2S2ng00AHS2o!s9$XO2S2p!um$AkS2qQ!s>&!~t$rO4g00BRS2sO7S2t!|I$PYS2uQ2@O1Q!u79Q!tn9Q!ti$Q2nQ!t4,sO2O4Q!t+%vQ!s}&g00ONS2w!sk7f3O6S2xO8O8Q2DQ2F!|t%!|h%!|_%i274__x!|=%7i284__p!s4%8!yk%!#4Z'f0!#4O-yg00cKS2z!zv%!sL%f1!#6g$2{f3!{6+!{<'7!s+$8f0!}{+g01;XS2|O3S2}Q1LfB!#5a%~f4f8O4!~1%i296__sat3!s6$9i2:!s6%!u9%:!s<';1n!u-$;f0O1i2<1bi2=1ri2>1en10212<12=00021112>1112;!sb$<!s+$=i2?2e0!si$?f!vh$HQ1|O1Q1}Q1~Q!#8D'!#44+|f1O3S30f1Q27Q2KQ2NQ2RQ2SQ!}K-Q!}F$Q2YQ!}<$Q!|m$Q2`Q2^O3Q2aO3Q!|N231!|N'Q!{k,!yU<tQ!ywC!|'8Q2vO6!sa,!y;@!y3%!y'02yQ2{Q!xl'!x\G|Q24O3S32Q!xM1!x,%!x9/!wI/I!v6'!v1,!#3$$!v6,=!#:c6<8!uk6AO5S33Q33O6!ua;!t|-|O3f0!tr%S34i2@2n!y4%@f0O1!yhG!zM,!sTG!tI&1uQ1ZO3g00H3S35!s9$!#AV$!#D-<7!s4$!#Fc$3f7O2O1S36!#D=$f0!#E/<37!#D+6!#Du0wQ1j!#A0&38!sr<!#GH56!s0$!t0'`!tw$g00KiS39Q!#N|&<\S3:!t:$w!t&$iO1S3;O2S3<O1!t<<f6!s{%!sk&=:S3=!sk'sO2S3>Q!s|$f7!u/$!te%!#G#<!{H%<Q1rQ1hQ3;O2!#Ce,!s7$!#F>$!sB%S3?O2Q3<!#D40{!sM&!#F%/20!#IY$3@!v_&A!#Ew-x!sY$S3BQ1rQ!sI+C!s{,!s:%3Q3AO2S3D!s{'2!wY/E!#Ec226!sE+3S3FQ!#EG3>!#6d$3G!sN/HQ2G!#Aj+Q2HQ3HO1S3I!#5-<c!#4UNi!#;CUlQ!#;I%!#;F$!vg$JO3Q2qQ2r!#;Q&3K!#4v-!#<Ra3;!#<R+3L!#5u\!#;z-!w&,MQ!#;u3!xo%N!#6??!#;b$C!w|&O!#6;E;!#4PO!#;4'3BO1Q3CQ3DQ!ym+3FQ3!tw$H!xw<!#:NO3K!#:NY3L!#:N^3MQ3N!#:NH32Q!w'H!vU%3IQ34!#8e~!#8e%3?!~\$k!#4~$3Q!#8h$!#43%!#8h<8!#8h/8O2S3PO1!#80,{!#6/%Q!#UwOQ37!#8?1S3RQ1af7!#8B48Q!#8=&!#7:$!#6%%2!#8,>7!#8,+Q3=Q3Q!#7u%8!#7uDS3S!#7x-aQ!#;O&Q3>!uZ>!#9?%X!vE&Q1t!#Ob$!s3$3PO2!va&9!tf&!sE':O!#c{$!wI%aQ1bf1!w#/26!w#&T!tK>S3U!uc-T!uc&<!#:ZE3!#eH'Q3UO2Q12Q3Uf<!wG%f1!ts&;O2S3VQ3!#=q$R!u#2Q24O1Q37O2S3W!tV+f!wu&f>!#9_%X!w=BY!t[0W!t[&Wf>!t[&0Q1rf=!ss&Z!#:Q'!s9%3Q1S!sC+[O2S3\Q3X!#:y-f?!#6D%]!u58!#`;'S3^!vj,24Q3:f1!u0B_!u00^!u0&^fAO2O2S3`!vh%!tS$!#=#$S3a!#;]<!#F-2f!#;bC!#:<?!#QC$!}p$b!#;@1c!#;>`rg00bdS3dQ3b!sz+e!#;;af0!v@&f!z:&!wY$g!#J@@!x>+!wi+!wX/!xI-h!s9$!s6%fE!yo&Ef4f9!#7S<!t,,!y04!yQ$!y1@iO3Q3`O2e!#;p1aO1S3j!xs5!xpY!w<,g00NjS3k!x=Vo!v`-O2S3lQ2qQ3l!xH&Q!szXrg00P2S3m!so-!sX@3lQ3m!yf,!s$$!yZB!u,$!yA$0!#6J/!wZ'!uH&!y#$!xo11!xo%!yj/f0fEf9O2!x{X|!x{Bn!x{0!#=XL3ZQ!#4}-!#4p:3O2S3o!td-|!#4kFp!#4k/o!#4k%o!#4k&qO2f1Q3a!#n>&3!s+$1Q3f!s\+f0O2S3rQ12f0fB!s]%sO2!u[$0S3t!#5Am!zCY!yi0S3uQ2xO7S3!#^B'!s}[!#6L-!ti^!sj-u!{WG!#6301Q3rf1!{`03!#5W2!y0$w!wt&!~;$x!{_3!#6K+5fEQ1EO2S3yfEfBO3!{r;S3z!z>$!#6s+2g01>;!}%+1O6S3{!|A-!z[3!#6>D|O3Q3q!#6>03jQ!s|B!}?C}!s|0!}?Ln0112<0102010!w_%<i2A1l!sm$A!#8''VO1!#Ab<|!#Ab'~Q!#A&1~!}3&~!#A&,!~ZE|!#@L/40Q!#?v040!s|%40!~1&41!~143tQ!x:&!#;t-4!x=$]S4!s;,1S44O6!tQ,40Q3iO3Q41!wi4!#361!#=s'!#75'!#3&+!#3#7!#AE\!#Of9c!#U>E!sa:e!saE!#3T,!#jk94O6O8!#AIJi2B4__p!v?%B!v,,3f!#UZ+3g!#Uf,1Q14f3O2f5!#A_1!~@2!s+$B!#Ak/3!#;j1!#3/&!#AV%Q!~f$4f9fBO6!~j;Q42Q!y15n!y10@!#;7m|!#;7&45Q!#:a045!{V&5!{V'6!{VA3O2Q4!s-$1O6S47!u9-5Q3|O3Q46!{D4!sM3}!sM0@!#3X^!#4B71!sh%A!#U55!|j,3S!x0&!#<z%8!x/&!sI+1!#6$+1SQ1xQ1sO2!#Ne%9!#P<J3xQ12f1f9!t&%!w\%!#V:6:f!#gC?2!#^m$S4!#g;O9!#Uw4:!#Uw/4!#C{,!#Uo4!u'&!u|-20!u|/:Q!#fnG!#nU%0f3!sr12!sr/;Q!#T-Nf4!zv$f4!#T+$Q35Q10f5!vK$!w&=>!#i@&!#kG9Lf?Q1MO2!w1&9!w1O=!w15>!w119!w1?=O2O2f!#j=+0!tn63G!#jL%!tdM<!td&!}0$9!#<S&!~z'!#\4$?!sJ+R!#Pa&g00JoS4:f?Q1>Q!$AF%<O1S4!v7$<O2S4=!wc3f0Q2E!#3:$O2!#4/,!u;%!u&'!tq4>!#]h$4>O!#f8$e!#4$&aQ4!sB'?!xG+f0Q4=!vB'S4@!sS&4:Q4>Q4<O2Q!s:-f!s9%S4A!y/,4:f0!s<&B!sq-g01??!sV$Q!$-'$4;O2Q!$,u'!s4$!$,u$4<!$,u'4C!#9G%!$,5$!$,]$4;!$,]+!t&$6!$,T/!se,pB1!sC$WQ4C!#vwD!#lATg011QS4DQ!#Qf+?O2S4EQ1^!x<$!#lK1!#wNA0Q4<!#GQ$!#fW'!#wW%i2C!#~b$!s[%Ci2D!s6%!sF%D!s<%O3Q4>g012QS4Ff>O1O6Q4?Q4FQ4!s3%1aQ1gQ4>O2g01?`!s3'O6!#8F6!#AY+R!{B'3Q4:f=!w#$!#3>4!$=f1Lf@!~H/G!sd$A!#Fx14HQ!#3V@@f8O2S4I!{4&!$DG$!~[&@!#e_3LfA!tB/J!~m??!~m$!t+$KO3i2E2f!#@l$E!{W,!tU+?f7O2S4LO2S4M!{B&N!u15!vK,J!ue$!}w2S4O!u5$4K!#41+!vT%`!t<$T!s/$NQ4HO2S4P!u2$7!s%g=!$DL@!s$3S4QO1S4R!#5_%7Q!s6%SO1S4TO2Q!s@%!#35,!uF<4L!sS%!s]5!uj1BQ4O!sH'!sR,!s~-4G!#6X0!sc/:!s5/fAf9!sp5!vhl!s%=4S!vwE!s$CS4UO2S4V!#8v,Q4:f@Q!s>%W!ye01!u]6!{~$A!{~/f0!{k?@!{k$9!#?%$g00S^S4X!vv64I!wb4!t`$!$P<$!s8$S4Z!sE%2H!#4{&T!#di$4[O1S4\!x%'!t'%V!s`/]Q1TQ39Q4Tg00TXS4^Q4]!st$O2Q4:!s3,O!#eM%g00U5S4_!s@'!#9/&TO2S4`!#HK,!y;:Bf:!z,6!uI$a!tg/b!sy&c!t1%4c!tV&!tT,\S4dQ!sN&!sI$T!#I~%e!tT$!s7$!tT;Cf;!tT;f!tT/g!tT&hO!#Jh$h!#CO$!tT,VCS4iQ!sN&Q4[!wG'^!tF9Df<!tF;j!tF/k!uL&3!w=-ViS4lQ!sA'!t9,!uY:Ef=!t9;m!t9/n!sE&n!t9'Q4^Q!s<'!t->Ff>!t-;o!t-,!sm,X!sd0Gf?!sd;p!{--U!{-&qO1S4r!#414fHf@!sn4S4s!{<'U!uC$s!t$$O!{7%!s3'!ue'S4tQ4_!s>'S4u!{8'!s4$v!{81!tH-IfA!tH6w!s^&x!zR&x!t<&!t:'yQ4dQ!sL+z!sJ$U!zv&{!zv'U!t:3JfB!t:6|!sl&}!z[&}!z[0S4~Q4iQ!sL'50Q4q!z\-!t+-KfC!t+551!s^$!zA-S52Q4lQ!s?&S53!sw-!t}1LfD!sw64!sw%54!sw,5Q4^Q!s?&S56!sq6MfEO!y>957!ym'!sO$NfF!sO/S58Q!#5O0fOfG!tZ+9!y7'T!tP$9!sZ$O!y7$!s3+!tu,:Q4_!s>'S5;Q!#5>6fPfH!t,+<!sQ&=!xt%5=!sy&!sw'>Q4dQ!sL+?Q!#4a6fQfI!sw+@!sQ&A!xY%5A!xY15BQ4iQ!sL+C!#474fRfJ!st+D!vj%!xI/E!xI$!s?%S5F!#3e4fSfK!sg+G!sg%5G!sg,H!vg$!s?%S5I!sa0TfL!wb1J!#R/$2EQ2TQ!$P[$!wG'`eS5KO1!#Wc&5f0!sA&f=!sV1!~0&veS5L!sV%!#SC$8O2S5MQ15f8!sK&fEQ!sy'!sI%@O2S5NQ15f@!tF'!#nW:!s%;!$R9&XnS5O!$Gv&!$QJ$\!s%:]O1O1S5PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO2S5W!sw05!{T$X!s:1!wM$YQ!$RZ$O3!$IK'g00^>!s-&g!wK$TO2!sM$S5Z!$In3!u#'5VO1S5[O2S5\O3S5]!sP35WO3S5^!s=&!t[,!sp15SO2S5_O3!sN'Y!s?'PO2O3S5`!t|%!u$%b!w?%XQ29Q!vb+!t2+!tI,XO3S5a!s=4Y!$Kz%!uu0Q!u[+5\!s/'!vl2!z?$b!sC'_!s='Q!tp%c!tn4!$L{&O3!#Qv+!$VE+!s+'e!{8$O2f4!s2&9O2O4S5df2!sI07O2S5ef9!$V]+!$Vk$!sr46O2S5f!sO/f3!sG0!{N$g!sp1O4!#j1C!$AKmoQ!yv&S5h!#Ss1S5i!#i{+!$B8Cg00@BS5j!s7$!$,|$!$t@%2S5kQ2nO3!t<'!{^$lO3S5m!tA$!se&bAS5n!x6$h!sh'HO2S5oO3!s6'BO2S5pO3!tr'8!#lqC!vIt!~#$q!vI4r!vII!v>%5pQ5l!#X'%l!s7$!un%q!u^'@Q1A!vX%s!us,:O2S5t!usN!#zb93u!$';AbQ3dQ5h!$';'S5u!w-Z!yXP!v;'tQ2rO3!v@9!y0+OO2S5vO3Q3b!v0e!#}lFn!$-oG2nQ3mQ5k!vZ-w!tc[!#s~8;O6!yyBkQ3dQ!#_<$!#_1%CO1!vC+S5xO7!zkO3b!wQ$S5yQ2q!wj'!s+%k!w]&2r!zw-!~Q&z!#6l$n!wd-!s$,!#v2@i2F4__x!#\>$Fi2G4__x!sB%Gi2H4__x!$GJ$Hi2I4__x5!s4$Ii2J4__x6!s4$Ji2K4__x!#w$$Ki2L4__x8!s4$Li2M4__x!$HH$M!s+$8!#>kA4[!#b5'S5{!#Ek/2f4!#AQ&!#Eh&f9O2S5|f7!#EY+Q4q!sh-}!#Lv'f8!#5h%~!#L_'f9O2f6!sa-1!%+?'!#@z&!tQ28!#Nl,1TQ5|f4!se22!$Zj%Q12f7f5!sk$11f>Q15f6Q!%+N&!tb'6!sq&!$Y]$Q39!#Bt%!#X=&!t#%!s+D!#zF&F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!$-8+!u$$\O2f8f?f7fFf>fTf[f\fEf=fDf4fKfOfYO@!#fb&N7!#fb$5!s7$Ni2O!s7&!#{#$O!s='P2H!#fv$Pi2Q2H!sU%Qi2R3H1!s?%Ri2S2r!zX%Si2T2q!s2%Ti2U3H1!$/i$Ui2V3H1!zx%Vi2W3H1!sM%W!sk'X2H!#|E$Xi2Y2r!t'%Yi2Z2q!s2%Zi2[2H8!s2$[i2\2H7!s2$\i2]2H!#}5$]!tn'^2H!u@%^!s+$=i2_1q!s1$_i2`2H!te%`i2a2H!td%ai2b2H!tc%b!s+$Pi2c1H!s1$c!#T8/!#\m&!xe-!#gG0!$G=-!#g5=O3e!#O6'Q4YQ4:f?!#I^'RO2S6!#FM%!#]h44W!sJ+1!#OA/61!#Jx':!s3,!|f,_!s;'!#O;7Q4aQ4:fA!tT1!#L4%63!#OD$6!#L'&!sz'dQ!sI&!#O>7Q4fQ4:fB!sz14!sz&!$$A%65!#OG/Q4iQ!sI&!#\R6jQ4:fC!sw16!sT%!#OJ+Q4lQ!s<'!#\'5mQ4:fD!sj17!sT%67!#[a-!s<'!sd0oQ4:fE!sd/!sK,pQ4tQ4uQ4yQ4zQ4~Q50Q52Q53Q55Q!#UK$!#Tz$58Q5:Q5;Q5>Q5?Q5BQ5CQ5EQ5FQ5HQ!#Pb$5J!sz$XfT!#VL$!#[[&fUQ!#[9,fU!tY+:!s2+!xc-!s:&Q!#Z}0fV!#C%$68!xG&!#PO&!xG+!sH&Q!#ZI0fW!s^&9!x'&9!x'3!sH&!#Yx-fX!s9%!wg0!s;'!#YO,fY!s9$fY!wJ-!s:&!sG&Z!s3'f5Q!#Ri&!#SA'!#R_$=!#R_'!#Rx'!#SZ$E!sX+!#Rn'!sX%M!#S91H!v1$fH!|\'!#S6R!s%%!#OS1!#Q?42\Q5[O1S6:O1S6;O2S6<O3S6=!#O&/6:O2S6>!#OP3b!#Ow'!#Oy7!t4+6;O1O2S6?!s?&!t,,!t_'6>O3S6@!t04a!t9,!#R'-!#R/=6<!s/'!st+!#Sd4b!#R&,!u19!tg+?!#Sd'!t$,!v$+!#RI&5XQ!#R$+O!#R+M!#Qf,5ef;!#Py%;O2!#Q^55f!sG+:O2!#QV,5gf;!#QLg!#M0Kz!#L}<7Q1eO1O2O3Q5v!#Odd!#K\J!#QU,!#KF3@Q1G!ta's!taf!#PNPs!#PN:5oO3Q!#P3O!#OB~!#OB65v!#OB<5p!#O7R!#Mt\!#UAD1JO2Q3mQ5z!#OaG5zQ3m!sa'K!$rW'!#N'-!#Off=O6Q!#O%M!#Ns<3lQ!#Nc@!$EsIF!#NW$!#NO$!#NG$!#N?$!#N7$!#N/$!#N#$i2d5__x1!$3=$di2e!s5$!%2?$e!#NEG!s%%!#MU&f3!#MJ+;O2S6A!#MM/!#M;13f5O!#Nf2!s\$B!#LC-Q!#NZ-:!sU+6A!#O3/!#<C'!#Do$f!#is'!tB29!#{q+1TQ6Bf5!sk15MQ12f8!$=N&!s|%J!$mJ$2f8!y`%2Q11fB!#>3$!#Nh/5~!#Hz%9Q3!$=c'f:O2O2f;!#NfM!#Nrfd!s+$e!#N~1dO2f9f@fGf?fNf8fFf\fcfdfMf>fEfLf4fSfWf`faO!$6D$4i2f!#Nu$2!#M9$fi2g!#O-%!#Mb$g!s=%!#L=$!s+$Q!s+$Ri2h3H!#Od%hi2i2r!zk%ii2j2q!s2%ji2k3H1!#N0$ki2l3H1!#N1$li2m3H1!#N2$m!sk'n3H!#PM%n!s+$S!s+$T!s+$U!s+$V!s+$!#OY%!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!#O5%!s+$!#O/%!s+$_!s+$`!s+$a!s+$!#Np%!s+$!#Nk0!#MZ'!#Nk;|!#NkJ!$9q74Mg00chS6CQ4L!$:Y$]Q1_Q4PO2Q6CQ4P!$:n&4M!$@u$4FQ4MO1O6f1f0O6i2o2H!wi%o!s+$E!tj'=!$Cn%!$G?&3[!$G8?f1O6i2p2Rg!~|$pi2q2H!s2%q!t9$2n20!sX%1012!sa&!tA$qi2r1!yC%rQ38f0!$Qe%cQ1q!s3/!vv%!$;D65!s4$!${4&5!$yZ$[O!$L57p!$D#54!$GX/mf6f5f4O!$D0$!%UY'o!sU&!$Sz%2O1g01@CS6DQ1o!$C1%16Q1fO1S6EO2S6F!$C<+6EO!%J3'>Q1?!s7$S6G!#yK'6H!s/'I!$CJ/6E!$CJ2S6J!$CM/!sk,!~0$6S6K!#JO4f4Q2VO1S6LQ6HQ1!$fBm!#hsH!#<\%P!#<\,S6M!#;a'!#>:Ug010nQ10!#do0fO1O3S6NO2S6OQ3m!#@G%3bQ3JO3S6P!#>`G6PQ3dQ6N!tz+!$o2G!#Oo+!%bX$S6Q!#8v$g0124Q6GO1S6RQ1Tf1!%4C$6S!y'%6S!x3$!$fW0f0Q26f7O2S6!#4t$4i2s!$FK$!#68$s!s+$!$Zl/i2t!sH%!#5`$!%R[$sO2O6!{--Y!{-4Q6DQ1YQ6FQ6IQ6JQ!yW7Q!yP^!xWaQ!x722pO3S6U!x7IU!x7V!w}'Q!ws+XO2S6V!ws&V!ws6Q!wj'!w`;!wV3i2u2R!s6%ui2v2H!#B3$vi2w2Hp!s2$wi2x2Ht!s2$x!s+$>i2y2!%M|%yi2z1!sC%zo").
Qed.

Lemma fmt_fp_cnt_res : forall k v i e i' e',
  fmt_fp_cnt k v (i, e) = Some (i', e') -> (e <= e' <= e + Z.of_nat k)%Z.
Proof.
  induction k as [|k IH]; intros v i e i' e' H; [discriminate H|].
  rewrite fmt_fp_cnt_step in H. destruct (i <=? v).
  - apply IH in H. rewrite Nat2Z.inj_succ. lia.
  - injection H as <- <-. lia.
Qed.
