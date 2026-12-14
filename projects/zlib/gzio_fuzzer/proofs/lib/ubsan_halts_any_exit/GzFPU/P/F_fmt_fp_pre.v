(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/U/F_fmt_fp_pre.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 3 of its 317 lines of code are new or changed and 5 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 6 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzFP.Spec Require Import Prelim SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzFP.SF Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzFPU.P Require Import F_memset F_memcpy F_fwritex F_pad F_frexpl FmtFp_facts F_fmt_fp_lib F_fmt_fp_calls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzFP.P Require Import FmtFp_split.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_fmt_fp_pre () := KReplay.lz_vm "##bII47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?2!sD=8positive03!sKG1!sKG!t=-!u:$9Datatypes4list01I4!u?&9micromega:ZM!s1';!uT%Proof!v-4!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!yL>!v>$1!sF<6option02!utF6!t~I1!x:<8B!sq&C!{'@CZ!sT$Checker_soundK!~972eq01!y1=bool00K!sFA1I!t$;0!ttA=!tt0C!|;<4fi!u5/!#3i5!tQ:or!#4e=4lxor!sD>andC45stdpp9bitvector;definitions8bv_swrap!ti>N02!t1<6shiftl!sF<3sub!sC=powC!uk78eq_ind_rI!u3@2bv!v:>6modulo!uvA;bv_unsigne!vHB7bv_wrap!uD=ad!siBD!t;-_in_range!#:1=t!suA:bv_!uZ$us!sk<7di!sK$!w,83not!uE=mu!xE>div!sC<=mod_pos_bound!sMAneg!sM25!|D$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!~j<:comparison!yO>7!sL%e!#<rA!#6&6!#<r:3!#62C5Psatz!#6[E!sO&!#8:<3nat!sEC1!t5K4!#9l=3Pol!#@]>1Z!un8!vB;2!tbK5!sOK7!tLN!v07!#@v+3!sD@!#?>F7!#=UD!#=xE5!sIE4!#=5H5!#9d75False00C:9OSSVerify6!v?$s4zlib;gzio_fuzzer3libDubsan_halts_any_exit4GzFP2SF;SFW1_lemmas:swrap32_eq!#6eAZ_to_bv!tPe3Lib6MStateA!#6t'lit!#7l$!t,h3Mem4sx3!#;f<4pre!#5Y<>pow_pos_nonneg!wY84True!#4\=:pow!sf&!sJ=!#=<$_1_!#7y<4ones!#8u76!#<|$!#BZ9x01C3!x@%7tactics<f_equal_hel!#;v<9pow_add_r!|MF3!sm<6divide!#8h<:!sG%_alt!#Ck9x!v}54Zdiv1Z>mod_mod_!t32!uB4land_!v`$!tv<!wJ$!#C3<;lt_ge_cas!sk>:mod_uniqu!tZ>mod_smal!xZ=?!tZ%_div_pow2!sOBl_mul!sO%!|Eh7SFModel8!vT$W64!s}jZBridge;!#3I%_eqm!#3s@9bv_!#D&%!uOp;!#3t%of_Z!#7XD6!sIE7!wh<3op!#4{`5GzFPU1P<F_fmt_fp_pre;lor32!#EwA3l!#KB=3eq!#Io=b2z!s}>tb!wUe1P;FmtFp_split5ffp_j!tA<8eqb_spec!#Dh;7reflec!#X@H:!sJF!#>r<!#WR$2!#QgA!#TXF2C!sj<negb!sD=and!x'=9lt!vK%!#:2<!~7%0_r!sHD!#4R<7!#6y%!tV>and_comm!{fu8seqz_b2z".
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
  wfile m Fp fl0 j1 j2 lbfw B c jk -> munch W m m' -> wmono usegs m m' ->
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
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre ()) [] "##a}p%1p'2g0000S10g000NS11g000iS12g001ES13g001cS14O1f0O2Q12f0Q!s<$2HS15g002mS16Q16Q14O1O1S17!s,%8O2O2S19Q!t&$3Rg0042S1:O1g004^Q!s0&5>Q10f1O2g005\Q10!s<$6:g006^S1;!s8'7IS1<g007hS1=Q1=g008HS1>g008hQ!sN&Q1<Q!sD$Q!s?$9LS1?!sB::0S1@!tj%:[S1AQ10Q13!u;%2S1Bg00;>S1Cg00;e!sC$4O2S1DO4g00<HS1EO7Q!t+9Q!t#$Q1DQ1CQ!t$&8O2S1FO4Q1EO7O7g00<hQ1=!uQ$=JS1G!so9!t-Ag00=nS1HQ1B!t$&Q!soYQ1HQ!uy,!x9,IO2!t#o5!t#+J!t#q7O1S1K!t{t!v#'O1S1L!t+q6!v+,O1S1M!u2t!w2,NO1S1O!u5t!w:$PO1S1Q!t&-!skF!{l,!s$28g00>U!sg,>!~s$?7f0f!s/$iS1Rg00@CS1Sg00@cS1T!sI$ACS1UQ!s;$A]f0f2O2Q1TO3dg00BI!~C%Bhf1O3O4i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123!u<$9g00CFS1VQ1UQ10f1!#3>'3Q!s;/I!s62J!s62K!s62L!s62M!s62O!s62QO3!s3,8O3O2!s$1S1WpB1000pB1123f0f2f1O2i247__arith!uY$4Q1W!s~,2!uC72!uC22!uC22!uC22!uC22!uC22!uC22!uC/2!uC6!sA%g00C`S1Xg00D>S1Yg00D\S1Zg00ECQ!#9{%P!|a'[g00EaS1\!{x-!s%~!s%yN!uD%!s$~!s$>S1]f!wO$Q1]!s'&g00FAS1^g00F^S1_Q1If3O!yK,2O3f0!x7&3!ya,g00G;S1`!#3E&4O1!|Y%!sQ%Q1XQ1YQ1ZQ1[Q1\Q1]f1!tF1Q1^Q!t<%1!t<1i253Hsh!{I$5i262sh!}a$6S1aQ11Q1!sT+!s\,!s;08O2S1bO2Q1R!tX$!t6&!sT/!t<+2!t%$5f4f0f3O7i271H!s9$7f0O1!{6,3!|>23!|>23!|>23!|>23!|>23!|>23!|>/3!|>8!sQ'4!tY24!tY24!tY24!tY24!tY24!tY24!tY/4!tY4!s?%!xN65!xN;5!yd:5!u?&!yZ%IQ!xM5I!xH&I!xC$!x@6I!x;86f0f5O7!x675!vK25!vK25!vK25!vK25!vK25!vK/5!vK6!sO'6!tG26!tG26!tG26!tG26!tG26!tG/6!tG2!wj<7!wj;7!wj:7!u,&!wj%J!wj6J!wj&J!wj;J!wj88f0f7!wj97!v927!v927!v927!v927!v9/7!v94!sM'8!t528!t528!t528!t528!t5/8!t50!wF<9!wF;9!wF:9!ts&!wF%K!wF6K!wF&K!wF;K!wF8:f0f9!wF99!v#29!v#29!v#29!v#/9!v#2!sK':!s{2:!s{2:!s{2:!s{/:!s{-!vz<;!vz;;!vz:;!ta&!vz%L!vz6L!vz&L!vz;L!vz8<f0f;!vz9;!um2;!um2;!um/;!um0!sI'<!si2<!si2<!si/<!si+!vV<=!vV;=!vV:=!tO&!vV%M!vV6M!vV&M!vV;M!vV8>f0f=!vV9=!u[2=!u[/=!u[-!sG'>!sW2>!sW/>!sW&!v2<?!v2;?!v2:?!t=&!v2%O!v26O!v2&O!v2;O!v28@f0f?!v29?!uI/?!uI+!sE'@!sE/@!sE$!uf<A!uf;A!uf:A!t'&!uf%Q!uf6Q!uf&Q!uf;Q!uf8Bf0fA!uf1!t?'8!t?,8!t?'b!t2$8!t2;8!t2In2001000010211000!s'$!sF~!sF51!sF~!sF:i281CpB2128!v7%!s+$6o").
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
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre ()) [] "##mcp%1p%2p'2g00GYg00ECS10g002mS11Q!s%1g001cS12O1O1S13O1S14!s2%5O1S16O1S17O1g00G;S18g0000S19g00H<S1:g00D\Q10Q!sU%;g00H\S1<Q17f0O2S1=O2S1>g00F^g001ES1?!tG$!t?$Q1?Q16O1O2S1@O2Q!s~$ACS1A!s1%IFS1BQ1;f0O2Q1:Q!s~%!sU$CQ!so&!s%n6O1!s$SS1DO1S1EO1S1FO2S1GO3i201zpB0120Q18!u@%FAS1HQ!vN$IlS1IQ1=!u7$!sd$JO2Q1FO2Q1JO2S1KQ19Q!uy$Q!ut$Q1:f0Q1@O2O2Q1GO3!t&%g00JI!w-&g000NS1Lg000iS1Mg00BhS1NQ1=!sC$K<S1OQ1=g00KXQ17O1O2!s?$LAS1P!vy$H!s+$IQ1CQ!t_1!w/v!s%5E!w1E!s$CS1Q!u,&g00LbS1R!vc'FQ1NO3S1SO1S1T!s<'!uj/!yn$2!ug+!uq,QO2S1UQ1Ig00M;S1VQ1Fg00MXS1WQ1U!sQ$!zZ&!s3'O3pB1000g00N5S1X!s@'Q1OQ1N!s1$S1YQ1LQ1M!s7$:!tZ63!tZ;Z!sg&[!sw&[!tD&!tB,\S1\Q!sN&!sI$!uu$2S1]!tB$!s7%!tB74!tB;^!tB&_O2!u&$_!sw$!tB-OCS1`Q!sN&Q1S!w%'W!t465!t4;a!s8&N!v_-OiS1bQ!sA+S!x&-!t#46!t#;c!s8&c!t#'!tg$!s<'!st:7!st9!s[,P!sO&8!s;+!yp+!s>$9O2S1d!sw$V!w9$WQ1d!ws&!t8$!s3'!td,X!s;'Q!y63!sx$:O2S1e!wR&fO!xK%f!sl&!sj'\Q!sI&Q!x^3!sj$;O2S1g!sj&hO!x>%h!x>0Q1`Q!sI&!x91!sg$<O2S1i!wq3Q1bQ!s<+!wl/!sZ$=O2S1j!sD&j!wL0j!wL0!sT$>!w+2!w^1?O!w^:!~L+Q!~L&kO1!s9'!si1@!si4S1l!wo'Q!te$l!s{$O!wo%!s3'!wo0!s;%!~2'!y~$m!wz1!tC1A!tC6n!s_&o!so&o!t7&!x:-n!t5,!uN$2!xB'Q!t26B!t26p!t2&qO!xZ%q!xZ5!sI%Q1k!xZ-!t#1C!t#6r!s\&!xr1r!sr3!ts4D!sr6s!s\&s!y20!s<'!sl7EO!xu:!yJ%!sM'F!sM1!}X+!sF'G!tQ+t!}`1t!sX$O!xo%!s3'!xo0!s;%!}`4!t$'H!t$+u!sO$S1vO!x6%v!st&!xT-!sI%!}h4!sr'I!sr+w!sr&xO!x<%x!x<5!sI%!}p1!so'J!so+y!sL&!x+1y!sb3!tS-K!sb+z!sL&z!wt0!s<'!s\1LO!wG09f5g00?iS1{g00POS1|g00Q5S1}!#;b&!vr$eS1~O1!vx+!#D-$Of0!sH&f=Q1{Q1|Q!s]&!}b&me!sZ/8!sZ%8!sE&fEQ!sz1!~e$Of@!sz'M!sF2!x0$OfH!td+9!s%;g00QVS20g0042S21g00R6S22g00RbS23!sI%SKS24!s1%T4S25Q!s%7g00TSS26O1O1S27O1S28O1S29O1S2:O1S2;O1S2<O1S2=O2S2>Q!t-$Q!t%$Q2<O2S2?Q!tB'U2S2@!s1&[!s-%V<!#HK$2S2A!s\'9O2S2BO3!sr15Q!tV$2S2C!s9'6O2S2DO3!s$%g00VZS2E!t=+WF!s-&o!v7$FO2Q2DO3S2F!t$'@!s+$A!t1-=!t1%G!tL,!sJ+>O3S2H!tc1;O2!s71:O2S2I!s:'B!t147O2S2J!u%'!u/+XXS2K!xF$20Q21Q2!s}+H!tV4?!tj,B!sC4CO3Q!v1,Q!v+'Q!uj,G!s/'!wr+?!sl4I!wC38O2Q!u,1Q!t~%g003RQ21O1!u@&4^!s4$g00YDS2L!sd$!s+,g005>S2MQ19f8O2f4g00YbS2NQ19O1O4f2Q!sC%6O2O4f1!sb/!s@&9O2f5Q!sX,3!s>&7O2O4O4g005\!sB$g006:S2Og006^S2P!s;'7IS2Qg007hS2RQ2Rg008HS2SQ2OQ!sL&Q2QQ!sB$Q2Sg00Z@S2T!sB:9LS2U!sB::0S2V!ul%:[S2WQ!zE&S2Xg00=nS2YQ!s<&NO2S2Z!u5$<HS2[O7O6S2\g00<hS2]Q2RO1Q!t79Q!t2'ZdS2^!s1%;eS2_!s1%2HS2`!|s+a!t?'JO2S2bO3Q2YQ!s\'[GS2c!w0$XQ!se$Q2`Q13O1O2O3!s8,!su'!sw$dO3O4Q!u#$8Q!tw+!vh8!s=<!vz8!ud@!u<'QO2S2e!u:$Z!tU'6Q!vNJ[j!sp$dQ!u~0Q!uy&e!ug&14!ut-13O2S2f!ujMg008hS2g!uXVZg00;>S2h!tJ'1!x4+i!tM&!shBig00\MS2jQ2X!u#'7!wk[\!vuHQ2a!vh4X!u7,!yQ-O3Q2i!ySO!vbXQ!v],2O2S2k!vXIkQ!vS~!vS6f!vS<2`!xg+!vS&k!vS8!uECYQ!yL+O8!s$,g00>!sa-SO2g00?7f0f2Q1{g00@CS2lg00@cS2mO2Q1AQ!s6$A]f0f2O2Q2mO3dg00BI!w+$Nf1O3O4i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x!#\V$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:i2;4__x8!s4$;i2<4__x9!s4$<Q1!#B';Q1Sg00]4S2n!#E4$S2o!#I,'f3!#D|%!#Hz%f9O2S2pf7!#Hk-kQ!sa'!#Of'f8!s^0Q!#:r$!s[/!#C|&3!#C|$3!#C|&!tK'f6Q1IQ2p!s\94!s\%4!s\49!ty,:O2f6!sc/!s}%f7!s8'!s+D124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<f0f6f=f5fDfKf<!#Hc%RO2fCfJf;fBf2fIf1fPO?i2=7__arith!y8$=i2>2H0!s2$>i2?2H5!s2$?i2@3H1!s?%@i2A3H1!s@%Ai2B2r2!s2$Bi2C2q!s2%Ci2D3H18!s3$Di2E3H17!s3$Ei2F3H16!s3$F!sk'G3H14!s3$Gi2H2r1!s2$Hi2I2q!s2%Ii2J3H13!s3$Ji2K3H1!t:%Ki2L3H1!sM%L!tr'M2H9!s2$Mi2N2r!u2%Ni2O2q!s2%Oi2P2H!tp%Pi2Q2H!to%Qi2R2H!tn%R!s+$?i2S2H!tm%Si2T1r!s1$Ti2U1q!s1$Ui2V2H!tj%Vi2W2H!ti%Wi2X2H!th%X!s+$>i2Y1H!s1$Yi2Z1!t0%Z!zt'!#fz%Q1K!#f{':Q1=!#@_%qO3eQ1>g00]QQ1=O1O6!xM%g00^mQ17Q1>!#D^%_SQ1>!sG%!t$/!sS&a2f0!#g6$Q!s{$i2[2ww!}^$[o").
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
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre ()) [] "#$4ap%1p%2p%3p'2g00GYg00ECS10g002mS11Q!s%1g001cS12O1O1S13O1S14!s2%5O1S16O1S17O1g0000S18g000NS19g000iS1:g001ES1;Q12O1f0O2S1<Q1:f0Q1;Q!si%=O2S1>O!t\$;S1?Q!sl$F^S1@!sK$1Q!tL'Af1O2S1B!sH%ACS1C!s1%bAf0!tR$FAS1DQ1@Q1Af2O2S1EQ!tJ&O2S1FO3i201zpB0120g00b_S1GQ!s~%g00K<S1Hg00BhS1IQ1AO2S1JQ1:Q1If2O2Q1HQ1I!t+&3O2S1KO2pB1000!s+%!sQ%!s_&Lg00cGS1Mg00ccS1NQ1Af4f1O3pB0000i212Ha!tY$1Q1LQ1M!se'!t-$4O2S1O!t--121f1g00?iS1Pg00POS1Qg00Q5S1R!tE'O2Q1JeS1SO1!u-&!tv$T!u1'!sw+!vV%3RS1Ug0042S1V!v_$4^S1WQ!s3&5>S1XQ18!w=%Yg005\S1ZQ18!sE$9LS1[g006^S1\!s;'7IS1]g007hS1^Q1^g008HS1_g00:0S1`!tG%[jS1a!s1%;eS1bQ18Q1!ww$cg00:[S1d!s9$!x&,eO3S1fg00=nS1gQ1fO4g00<HS1hO7g00>UQ!tS&Q1_O2S1ig00?7f0f2Q!vN$@CS1jg00@cS1kO2Q1CQ!s6$A]f0!xL%kO3dg00BI!tI$If1O3O4S1li224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!xI$5!sr$C!s+$D!{\&!uH&mQ1mO3!xH$5f0!xe&5O2O1i267__arith!sy$6i276__sat1!s6$7i28!s6%0!s6$8!s<%g00Ea!t0'!{9&dGf1O1O6Q!|9'dkS1nf1O1Q1DQ1B!t_,O3S1oeQ1og00eIS1p!u&$nf2O1!u:+g00D>S1qg00H\S1rQ17g00a2S1sf4!uL%tf0!tG$H<S1uQ1uQ!sL$!{5%v!~-'!s%n6O1!s$SS1wO1S1xO1S1yO2S1zQ1KO2S1{!}R$120Q1?!uj$!u4&Q1sf3!uU%|Q1EO2!v/+f0Q!s\,g00ee!sA$!xa+yg00M;S1}f0!t2$!t/,@Q1A!wI$=!#4W$~O2S20Q!w=&@Q1Ag00IlS21Q1~!sI$22!tG-!sg'=O2f0!tO-f?S23!tR'@Q1AO1S24Q24Q1=Q22Q1P!sC%!~d&24!sz&U!~R$Q!~Z&Q1YQ!~F&Q1[!|g,]Q!~2$Q1_Q!~$$Q!}]&=O2S25Q1gg00ZdS26!s<$aQ18Q25Q1cO3S27!s-$O4Q1hO7Q1iQ1l!|_%!|S%!|J%!|B4=Q2!zh%=f0!ua$2!|A,f3O!{v%6O8Q1}Q20!wc$g00f\!v;$~f2p-0!uVAg006:S28!u[7g008hS29!sB:g?S2:!sB7f3O6S2;!vYBcg00;>S2<Q25!v5&O7g00<hS2=Q1^!wBJIO2S2>Q2<Q27!sm'8!v~Ai294__p!#4P$9!vA'9f1Q1>O2!#9}&!w;$1O2!#9z/5!s+$9f!#;2$!#3q%3O2f3f!w`$2126!w:DQ!w59Q!w09!u|BeQ2<Q1c!yo'2;O7Q!v^H!vS%!s`+S2?!vVC!vN2Q1<f1!vN'f1!vF<f3!}^%!vA-S2@O5O6O4g00gcQ1EQ1yO2!~\'!#66$t!s:$S2AQ1K!#3y1!#6W,5O2S2B!sQ&CQ1O!#3k,!~h,uQ2AO1!s\$zO1Q1KQ1K!sE-!~m'!t#%2AQ1z!#30'!sD+!sJ+O2!#5v'g00D\Q10Q15O1Q1vO2S2!#B^%!y4$6O1O2S2!#61-Q1uf0!ue%2C!#6o2D!tN$1Q!#8y%wO1S2FO2!sU&F!sm1!sp%!t'%!su1g00JI!#9m%!wo$!{8%vO!#CJ$vg00KXQ17O!{E$g00LAS2G!sy$!tP'2BQ!tH3!#:Zs!s%5x!#:\D!s$CS2H!u,&g00LbS2I!#:''Q1IO3S2JO1S2K!ve-!w<+!yh$6!ug+!uq+2HO2S2L!sJ$}!#:t%XS2MQ2L!sL$O2!sh$!s3'O3!yB%g00N5S2N!s@'!#E\&!zj$O!w_-u!tU67!tU;P!sg&Q!sw%2Q!tD&!tB,\S2RQ!sN&!tB$y!#5}%S!tB$!s7%!tB78!tB;T!tB&UO!~M$2U!sw$!tB-OCS2VQ!sN&Q2J!v|&2M!t469!t4;W!u$&I!v_-OiS2XQ!sA'!t#+!u58:!t#;Y!s8&Y!t#'Q2MQ!s<'!st;;!st9!s[+2G!sO&<!sJ+!yk+!s>$=O2S2Z!yK+!tB$Z!ws&!t8$!s3'!td,N!s;'Q!y63!sx$>O2S2[!wR&\!xn&\!sl&!sj'RQ!sI&Q!x^3!sj$?O2S2]!sj&^!x>&^!x>0Q2VQ!sI&!x91!sg$@O2S2_!wq3Q2XQ!s<'!wl0!sZ$AO2S2`!sD&`!wL0`!wL0!sT$B!w+2!w^1C!w^:!~G+2H!~G&aO1!tW'!si1D!si4S2b!wo&2H!te$b!s{$!wo&!s3'!wo0!s;%!~2&!y~%c!wz1!tC1E!tC6d!s_&e!x:&e!t7&!x:-d!t5+!uN%!#7w$!s4%!t24F!t26f!t2&g!xZ&g!xZ5!sI%Q2a!xZ-!t#1G!t#6h!th&!xr1h!sr2!ts5H!sr6i!s\&i!y20!s<&!sl8IO!}U:!yJ$!sM+J!sM1!}X'!sF+K!tQ+j!}`1j!sX$!xo&!s3'!xo0!s;%!}`3!t$+L!t$+k!sO$S2l!x6&l!st&!xT-!sI%!}h3!sr+M!sr+m!sr&n!x<&n!x<5!sI%!}p0!so+N!so+o!sL%!x+2o!sb2!tS/O!sb+p!sL&p!wt0!s<&!s\2P!wG018f5Q1PQ1QQ!#ZT%!w'%2OeS2qO1!vi+f0!vK$!#Aa%O2f=!s]0!}S&2ce!sZ/8!sZ%8!sE&fEQ!sz1@!sF%@!sz'M!sF2!|w%fH!xi+GQ1AfTO2Q!#^F'UO!#^F0VO2S2r!#^F2!#]e$NQ1AfW!#^1+!#^';WO2S2s!#^'0g00hCQ2rQ1yfSO3g00hhS2t!v}$!#Sf+Q1}Q2s!#O~&0120O2Q!sL8!t8%X!#PS+!#EN$CQ18fMfFO3f0!sY9Z!sY'f6Q!#_?,[!v#2\!zD,!#J@&!s%<g00QVS2uQ1Vg00R6S2vg00RbS2w!sD%U2S2x!s1&[!s-%V<!#\$&2yg00SKS2z!s@%T4S2{Q!s%:g00TSS2|!#DI$}O1S2~O1S30O1S31O1S32O1S33O1S34O1S35O2S36O3S37Q!t]$Q!tX$Q2yQ!t?$Q34O2S38O3!sE'!s<%1O2S39!sY92}O2S3:O3!s6'|O2S3;O3!s$%g00VZS3<Q!uu'WF!s-&o!vN$yO2Q3;O3S3=!tB02{Q35!v1$3>!s?&36!s/'8!u4:2O2S3?!u43!yM$!s{%~O2S3@!tj'!tn&XXS3!#e6$!w|$Q2v!t?E39!t4+3:Q!ue,Q!u`'Q!uF,!sZ+>!sZ,7!tq13O2!s@'?!s/'9!s`-!u%0O3Q!t~&!#T5%!s9$!#fY+YDS3B!si$!s+-!#fk$6O2f:!s2&:O2O4f2!sF08O2f4g00YbS3CQ18O1O4O4f1!sq67!sq$!sL+f3!sD09O2f5!sD,O4O4!#UxC!#ZF:Z@S3D!#V<U!#Y:$yO2S3EQ1gQ2>!#Y:&6S3F!#VGI!#^,$!#i;$1g002HS3G!#nt&3HO2S3I!t9&2FO2S3JO3!t;$6!#j+%GS3K!vZ$E!sm+Q3H!#el$!s8-GQ1!#os'3L!{_%M!#_:'O8!t}+!v\PQ!vW]2!uR$N!vW2!vTI!#aU$3MQ!v+0Q!v#&N!um&3GQ!u`%!v#+3GQ!v{+O2S3O!uwO!#\OU!#[m%!wK'!#7&%3P!#cP'!sc?3Pg00\MS3QQ3E!#`s'!wn[!zNJ3I!vm4E!v[,13!vm&3P!vXe2?!#ckBQ!uq~!uq6O!uq<14!y[%c!yF~!t6$e!yF,!zg'2!#b|'!#gV8<O6!#c<J1cQ1gQ!z=+O8!s$/!#fuB:4__x2!s4$:i2;4__x!#A?$;i2<4__x!sP%<i2=4__x!#cw$=i2>4__x6!s4$>i2?4__x7!s4$?i2@4__x8!s4$@i2A4__x9!s4$Ai2B5__x1!#C~$B!s+$9!#ARCQ2Jg00]4S3R!#B+$S3S!#K{'f4!#LX%!#Kp%f:O2S3Tf8!#Ka-aQ!sa'!#R\'f9!s^/2Hf:O2f6!s[-19Q1TQ1Hf3!#Fz&!tD'f7Q21Q3Tf5!sU2:Q1I!#b?$Hf4!s\4:!tr,;!t:6!#j[+8O2!#Hf$!t;%f8!sN'!s+J!#h:&:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!#hp-]!#hp$>fEf=fLfSfD!#L+%^O2f]fKfRfCfJf:fQf9fXf\OB!#i>$i2C7__sat2!#z$$Ci2D3H1!xo%Di2E1x!s1$Ef1f0O2n20110!s#$12112E000i2F1D!sc$Fi2G!st%19!s7$G!sz'H2H!t-%Hi2I2H5!s2$Ii2J3H1!s?%Ji2K3H1!s@%Ki2L2r!{h%Li2M2q!s2%Mi2N3H1!#{u$Ni2O3H17!s3$Oi2P3H16!s3$P!sk'Q3H14!s3$Qi2R2r!#st$Ri2S2q!s2%Si2T3H1!|u%Ti2U3H1!t:%Ui2V3H1!sM%V!tr'W2H!uQ%Wi2X2r!u2%Xi2Y2q!s2%Yi2Z2H!tp%Zi2[2H!to%[i2\2H!tn%\!s+$Ii2]2H!tm%]i2^1r!s1$^i2_1q!s1$_i2`2H!tj%`i2a2H!ti%ai2b2H!th%b!s+$Hi2c1H!s1$ci2d1R!s1$dQ2Dg00]QQ1v!$#&$r!#~/$^mQ17Q2DO!#j[$_SQ2D!$#K+!#mV$O3eO8!#m[&KO2O!#Wj$t!s3$g00iB!#oH$Q1Kf0O4O!uQ%FQ1qQ1|!$#^%!sO%hQ1|f2Q2@O3O6Q1Ff0!sS&ci2e3Hsh!yx$ei2f2!s2&fi2g2ww!s2$go").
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
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre ()) [] "#$Q<p%1p%2p%3p%4p'2g0000S10g000NS11g000iS12g00V<S13g002mS14Q!s%$g002HS15!s4$5!s%+g001cS16O1!s$%S17!s1'O1S18O1S19f0O2Q12f0g001ES1:Q!s?%;O2O2g00G;S1<Q!tX$H<S1=g00EaS1>g00D>S1?g00M;S1@Q1:!t[%Q!t?%S1AO1S1Bf1O2S1C!sE$5!s%~!s%x!vN-!s$~!s$6S1DO2S1E!vU$6O!vb$Fg00F^S1G!w1'!w-&H!wA-!s%%!w@$I!sD%JO1S1K!sh%LO2!x8%ACS1M!s1%D\S1Ng00ECQ!sR%Og00IlS1P!y%$jKS1QQ1?Q1@Q1Bf2O2S1RQ1DO2Q1HO2O2O2Q!xk&5!tG$O1S1S!sN%TO3i201zpB0120Q!y]$Q1=Q1CQ1LO2S1U!s7$M!s+$NQ1OQ1P!sF$>f0!uo,!sR$Q1Qf0!t@-TO3!s|1@Q1UQ1GQ!v+&!vQ&V!ug$!t15f0!s|'!t>$R!t^&W!t0=g00MXS1X!t5-!sQ$!u8:@Q1WQ!tM%LO2f0!sz;FAS1Y!sX$P!sa-!vA%!xC2!s%~!s%jKO1!s$SS1ZO1S1[!sPE!s$=S1\!s/']O2S1^!wa$Q1]O2Q1XQ1^Q1BO!zO$_!vs$!t@$`O2!s3$[O1S1aO2Q!s8%!x;&f0!ws-g00jkf1g00BhS1bO2g00CFS1cg00K<S1df1Q1bO2Q12Q1bf1!xZ%cQ1df2!s?/!tQ$e!yD'!xd8!|r$3O2S1f!u6$S1g!uC2g!uC&!t~&!u0,@Q1Sf3O2O3f0Q1df3!tI$S1hg00eIS1i!tD$PQ1]!t5&4O2S1jO2S1k!{'-!te3!}+&!tO'f0!tN@5O2S1l!vW'S1mQ!tF3:Q1IO1S1nf4!wZ%o!tK8f0!ud$!t}-!t%$pO2S1q!tQ$S1r!tT6l!w{-LAS1sQ1k!sU$g00LbS1t!t9'BQ1bO3S1uO1S1v!s<'q!tA$@!sE$!t,$=Q!t=&O2O3pB1000g00N5S1w!s@'Q1dQ1b!tb&xQ11!x]%!uA'!u6'6O2S1yO2S1z!sR&{!sb&{!t/&!t,,\S1|Q!sN&!sI$B!x;&}!t,$!s7%!t,17O2S1~O2S2!wh%S21O!z7$2!z[%!t,-OCS22Q!sN&Q1u!us'!w618O2S23O2S24!sO&b!ux-OiS25Q!sA+!sj+!tc19O2S26O2S27!sO%27!sj'Q1XQ!s<'!s_5:O2S28O2!sF'f5g00?iS29g00POS2:g00Q5S2;!wA'O2Q1xeO1S2<!wI+f0O2S2=Q1d!zu+S2>!t=$0!#6}$QVS2?g0042S2@g00VZS2Ag00RbS2B!sI%SKS2C!s1%T4S2DQ!s%$g00TSS2EO1O1S2FO1S2GO2S2HQ!s^'U2S2I!s1&[!t?$3!#:5&2JQ!sy$!sq$E!s9%KO3g00WFS2L!s[%WoS2!zi&O2S2N!sY'EO2S2OO3O3!sX$XXS2PO2Q2?Q!u8$R6S2Q!tS%!sX'FO2S2RQ2KO3Q2A!sB'O!s7&PO!#Cn$3RS2SQ2@O1O3O3S2Tg004^S2U!s:$g00YD!tg%5>S2VQ10f2O2f1Q!s2%3O2O4S2Wg005\S2XQ10!s[$6:S2Yg006^S2Z!s;'7IS2[g007hS2\Q2\g008HS2]g008hS2^Q!sQ&Q2[Q!sG$Q!sB$9LS2_!sB::0S2`!tn%:[S2a!vW$bO2S2bg00;>S2cg00;eS2d!sA$5!wR+eO4g00<HS2fO7Q!t/9Q!t&$Q2eg00\MS2gQ!t0&!wa$hO4Q2fO7O7S2ig00<hS2jQ2\O1Q2Y!su9Y!u=:Z@S2k!sY9!tg@hg00=nS2lQ2b!t\'6S2mQ!tW+!se>g00ZdS2n!sp$!uN%]O2S2og00[GS2p!t1%Q!vY&!~-$qO3S2rO3S2sQ2lQ!sc&!sP24!w'+tO3S2uQ2eO3S2v!tp'8!tmHQ!th0:Q1\O1S2wO2S2xQ2qO3!tO$t!s{+O8g00>U!sw,!uC$yg00?7f0f2Q29g00@CS2zg00@cS2{O2Q1MQ!s6$A]f!{@$Q2{O3dg00BI!yb%f1O3O4S2|i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x!#:Q$6Q!#4G&Q11Q1e!#>~%!#4e%}Q1ug00]4S2~!#6@$S3!#;~'!#68$RO2S31!s4$ff4O2S3!#:R'!sO,2w!}n$3!s@'!s++124!s+$5!s+$6f0f2f3f=f1f8O5S33i277__arith!uO$7i282H1!s2$8i291r!s1$9i2:1q!s1$:i2;2H4!s2$;i2<2H3!s2$<i2=2H2!s2$=!sf'>2H0!s2$>!tz04O!#A,$!#=[$O3!#?6+2wf5O2S34!s6$!#@K4!#9D'nf6!va$35!#RI$!#@F66O2S36!#Hl+s!sl65!sl%7Q34!sm1!#?:'a!#?:$38O1S39!wc-PQ35!u&&6!#As'S3:Q!#?T%aQ1XQ3:!sv$O2Q1=!s3,!x0,w!s;'!#?W&aO2S3;!#?W3!u+17!sx%!tJ$7!tJ-<!sf&=!sv%3=!t>&!t<'|Q!sI&!t<$!uP$2S3>!#?f&a!t<98!t<-8!t<-?!t<&@O2Q12Q3@!#?z/Q22Q!sI&Q38!#?u0!t-19!t--9!t--A!ty&!#@1'Q25Q!s<'!sy,!u%7:!sy-:!sy-B!sc&B!#@@-!s<'!ss;;!ss-;O!#GM10f5Q29Q2:Q!#@E%!x\%3;eO1S3CQ11Q!#@;'!sA$S3Dp-!~r+0!#=z$Q!#=u+HQ2OO3S3E!s:-L!s+$!zN&O2!sH&F!#>P0!#@S%Q2GO1S3!s'$HO1O2Q2I!sF$!#@-&3GO2S3I!#?S$S3J!#>}/3I!#>}'!#?f&!tV-!so+HO3!tS&KQ!#@$13HO2S3L!s:&3I!u41SO2S3MQ2R!tM%!tJ-K!sw$!tJ-!#@F+Q!#@>%Q2WQ!#?l%!#<s;^!#<WUbQ2cQ2q!#9c%S3N!sVBqQ!#>k+!{h$O!#>k+3PQ!#>fWQ!#>aV3OQ!#>\13Q!#<mO!s+/o!#>%&!uO%nO2S3RQ2t!wH%!sJ%x!s6+!sK%!|c$S!#=D%!#>m,3OQ2eO3Q2qO3S3T!#>Z5Y!wnVt!w>$!ud'!srD!xyW!uM%9O2S3U!y+$!#?i&g00g?S3V!sc7f5O6S3W!ta/!#Bx@[j!y^&!vZ+!w@/SO2!w,%!zN'XO8!s$%Q2yQ2|!#@2$!#?~$!#?u$!#?m$!#?e$!#?]$i2?4__p!#@/$?!#3w/3DQ38Q!#?W+Y!#:r/!#5O-3!#5O,3!#5O,!#:~%f4O2f2O2S3Z!#6M+h!#:Y&9!sE$6O2!#=^'f4!#T~+S3[!#@91!#@E=!s+$?f0Q12f>Q1;O2f3f>f2f1f8f:f=O8!#@K$!#?]$!#@@$!#@;$!#@5$!#@/$!#@%-!#?{&rf0O6!s3'!#ZI$kQ1HO2S3\Q1]O2g00kPS3]Q!s6$!#bd&Q1op-0!vt&!#5{+O!#NH0R!#4}'S3^!sM'A!#7z6!|z$_!sX&!#5\&!#5X8VQ10f1O2S3`!#5bC!#4sE!|['S3a!|^w!|S&!#6Y&Q!|N:3O6S3bO7S3c!tT'g00=JS3d!~9m!#84$!#5B03RQ2q!#;N$e!#3]'!uG@e!vU$o!#8?'!uI;4O6S3!#L%%!}mF?i2@4__p!#Jb$@!yt,!#>x$bO2S3g!|i,1!}0'hQ1c!#D[,!}s-2!z7%iO!#D9$i!{5$O2f4!#C#&!||4?!s+$@f0!#D>&]Q37O!#Cb$7!#Cb%Q12f5!}9$S3jf5f1f4O5!}4%!vw$!zq%!zm+!zc/!wc@!#5V$s!#5Y&!}8$k!#9N42o!#PA,!#Q=$3lO3Q3e!#6,'!w3A!sb$!}'%@!vM-Bf0O2S3mO2S3n!#dJ%!#5<$]!#nr-!v}-0!#@5$O3!v_%f0f5O!t>%7O6O6Q1=Q1j!#Sz$3oQ3]!s4%!#[v&Q1k!#3G2!#3%;N!~vG!~lE!~?E!}3,Q!}-us!|mH2s!|m4!|RN!|J33gQ!|/231!{u&1!{uX1q!{u%1q!{u'!{kpr!{U=!#bE&O3Q2s!{RT3m!{5-!sq'Q3n!z~=i2A1H!sm$Af0O!#eQ&3O2S3p!#wD&jQ1m!#wP,j!}m&q!tF,!#lj4p!#_E$3!#lU?Q1s!su$BO2Q!#l5+p!u:'BQ3!#l5&!su%!#SW0!s;&Q!#k}2y!tI&s!xq&s!sb&!#R{+!sI&Q!#kX2~!s`&t!#5c%t!#RG3!sI&!#k>/23!s:&!#Qv/!s<+!#j|,26!s:%26!#jg/!s<&!sJ&8!s4+2<Q!#ig,Q2T!#M6Ni!#KeZ!#bUH!{''!#aESq!#a#3!#FkL!v&-}Q!#_#+RQ!#^j2f!#^bEQ3!#]g$!#D|U!t1$4!{N$j!#]q/f5!{z8!{4$y!|E&u!#]_6!#]U7@!{I$HO2f5!sX0!#]42u!#HL$`O2S3v!#I+'Q1XQ3v!#WN&1=!s3,!#]+/!s;%Q!#\y8@!{W$HO2f7!t0+w!#Rj%x!|m&x!s|&!|m,!sI&Q!#\_8@!|%$HO2f8!sz+y!sz&z!}/&z!#\P4!sI%!#\P6@!|P$HO2f9!sw+{!vz&!#\A0{!sj3!tc/8!sj%:!sj+|!sT&|!#\2/!s<&!sd2!#?B$;O!$/~$!s/%!#\&,Q3CQ!#[U:!#[G$!#Z=1!#Yo$PO2S3}O!#Z@/3K!sO,!#[`'!#Y}43M!sj$!#Yt&PO!#Ya\!#X8[!#WJW!#;V$uQ!#DD$tO3!#SB'!#V]kb!#UG/!#L}Y3W!#WkDc!#=l&;O2S3~!#@{+!#B]'!#UHU!#A9%!#U@2!#U41@Q1f!zJ%3!zJ'!#Tl,3pQ11f6Q12f4!tl$O2Q!#TWYQ19f>!#TWk3!#TW13q!#TL&l4S40!s6%!#T>53}O2S41!#H$83_!#{t%!#H$bN!yB[b!#;[DcQ!y7-S42!t9,!#HZ\!|Z%r!|Z$S43!#HhG43!#Hh1!#HcK!w\&=Q11f2Q12f1!yq&S44!#9S,@Q1R!#;Q$45!#99$45!#Hs%!z3:!z#,5O2!#HU%4S4!y=%7O3O6Q3oQ4!#F$$!y41!y%;2N!y%~!y%0!x8ir!#MlHr!x&d!wq0R!wf%1R!wfBQ!wR/!#Jk+n2001000010211000!s'$i2B1o!sU$B!$Al&_!~@$]QQ1_O1O6Q1QQ1U!y:$g00lW!s3%!#N,2g00YbS47!v'&!#N7G!vk$3k!#MlA!uu'HO2f0!y{-1>!tX$!#U}&g00m@!s8-!#Ov3!tjWl!tjJ!tS'!to1Eg00miS48Q1C!vh%?Q1F!$I#$48Q1FO1O6i2C2Hk!wm$Ci2D1!s1%Do").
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
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre ()) [] "#$K%p%1p%2p%3p'2g0000S10g000NS11g000iS12g00V<S13g002mS14Q!s%$g002HS15!s4$5!s%+g001cS16O1!s$%S17!s1'O1S18O1S19f0O2Q12f0g001ES1:Q!s?%;O2O2S1<g00o@g00IlS1=Q1=g00EaS1>g00D>g00M;S1?Q1:!tX%Q!t<%S1@O1S1Af1O2S1B!sE$5!s%~!s%x7O1S1C!vP,!s$~!s$52S1D!vU$6O1O2g00jKS1Eg010ZS1Fg00ECS1G!w;'!s%%@!sd'S1HO1S1Ig00^mS1JQ1IQ1B!x?%K!wr'!wo&LO2O2Q13!ui$!w|$MO1S1NO2Q!xF&!s6$Og00FAS1Pf1!te,!tg$G;S1QQ!zi$H<S1RQ1Bg00F^S1SQ1L!sS$H!uG%TO2S1U!sQ%ACS1VQ10Q1RQ!yn$Q1>f0!t%,Q1EQ1F!u/$!u5%?Q1Af!u8$W!u$%!u/&!tw$TO2!so$?Q1OQ1Pf2!tr/!sE$S1XO3i201zpB0120Q!u&$Q1B!s+$!tX3!s2$W!s_&Y!td0f0!tI6XO3!s}1?Q1UQ!uw,!sc$S1ZO2!t=5f0!ub$W!s}Eg00MXS1[!u+$!t&%!sY&!u95?Q1YQ1ZO2!~>%!sz6g00LAS1\!st$A!x9$LbS1]!sq'Ag00BhS1^O3S1_O1!s>'W!t-'AQ1[!s5$AO2S1`!wI&!s6%O2O3pB1000g00N5S1a!s@'g00K<S1bQ1^!s`&cQ11Q12!s7$!x2%Af3O2S1d!sG&eO2Q1bQ1e!t%&!t#,\S1fQ!sN&!sI$AQ1^O2!sw$!s4%!sw'4O2S1g!sw&hO2!t?$h!sT$!sw-OCS1iQ!sN&Q1_!uj'[!sl&5O2S1j!sD&^!uY-OiS1kQ!sA+_!wV-!s_$6O2S1l!sD&l!s_'!t#$!s<'!sT-7O2S1m!s>'f5g00?iS1ng00POS1og00Q5S1p!vb'O2Q1ceO1!vg+f0O2S1qQ1bf0!sH+0!s%%g00QVS1rg0042S1sg00VZS1tg00RbS1u!sI%SKS1v!s1%T4S1wQ!s%$g00TSS1x!#3A$yO1S1zO2S1{Q!s^'U2S1|!s1&[!t?$3!{e+}Q!sy$!sq$x!s9%~O3S!zI$WFS21!s^%WoS2!t}%AO2S23!s\'xO2S24O3O3O3g00XXS25O2Q1rQ!u;$R6S26!tV%!sX'yO2S27Q1~O3Q1t!sB&24!s7%25!#4o%3RS28Q1sO1!t$&4^S29!s7$g00YDS2:!tg%5>S2;Q10f2O2f1Q!s2%3O2O4g005\S2<Q10!s[$6:S2=g006^S2>!s;'7IS2?g007hS2@Q2@g008HS2Ag008hS2BQ!sQ&Q2?Q!sG$Q!sB$9LS2C!sB::0S2D!tk%:[S2E!ul$^O2S2Fg00;>S2Gg00;eS2H!sA$5!wR'2I!u'$<HS2JO7Q!t/9Q!t&$Q2Ig00\MS2KQ!t0&!w^$LO4Q2JO7O7g00<hS2MQ2@O1Q2=!sr9=!u::Z@S2N!sY9!td@Lg00=nS2OQ2F!tY'6Q!tT+!sb>g00[GS2P!sm%Q!v:&6O2S2QO3S2RQ2Og00ZdS2S!sJ$!sP24!vd+TO3Q2IO3!tN'8!tNHQ2QQ2OQ2T!s]&S2UO8O8g00>U!s\,!w'$Vg00?7f0f2Q!~]$@CS2Wg00@cS2XO2Q1VQ!s6$A]f!zU$Q2XO3dg00BI!xz%f1O3O4S2Yi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x!#9>$6Q!#3_&!#4++2O2S2ZQ1bf2!#4+'_g00]4S2[!#5Q&!#9D-df4!#9$+!sA%f2f3!s8'!s++124!s+$5!s+$6f!sL$f:f1f8O5i277__arith!u:$7i282H0!s2$8i291r!s1$9i2:1q!s1$:i2;2H3!s2$;i2<2H2!s2$<i2=2H1!s2$=!sf'>1H!s1$>!tn&1Q!#<x%AO2O3g00eIS2\!u0$!uP$!#=#4RQ1d!#GP,!s%~!s%pHO1!s$~!s$<S2]O!#Cm$!#@Q+!s9%!#Co,3!#Co/2]!y\%!#@m%jkf2Q1^O2g00CFS2^!zP&^O2Q2ZO2Q!s8%3!#>r%!zy$3!|c%!x%6gQ!t_,4!t_<4!t_/S2_!tb&f0Q1bf4!tJ&\!t-$=Q2]Q1jO2S2`!yH8!#EA%f6!t<<6!uu<S2aQ1\!u8,2`!sr%5!sr1!#Ct&2]Q1^O3S2bO1S2c!tZ'!uv+!tz%lO2S2d!tc1S2e!t1']Q1[Q2e!tV%!tw$!s3+!~:,a!s;'Q!#D2$2]O2S2f!#D20!tF2m!w>'7!tC+!wT%S2h!so%2h!t7&!t5'fQ!sI&!sD$]!#;\%i!#DH%2]!t57?Q1Af8O2S2j!t?'8!t?+k!t?&lO!yA$2l!#Dj/Q1iQ!sI&Q2b!#De,!t179O2S2!uJ+9!t1+n!u#&!#E/'Q1kQ!s<'!s|,!u/::O2S2o!s|':!s|+p!sf&p!#EL-!s<'!sv>;O2S2q!sv';O!yN00!ys$!zE'<!zE4S2rQ!y],!sN'=!|'1s!yO1s!yO/s!yO2S2t!yR$!s>%S2uQ!yJ3!t3'>!t31v!sW&w!xy&w!y?0S2x!yB$!sL'yQ!y:3!s}'?!s}1z!sW&{!x}&{!x}0S2|!y$$!sL'}!y'1!sz'@!sz1~!xn3S3!xq%!s?%S31!xt1!sm'A!sm03!wj&3!vZ,33Q1[Q!s?&S34!sg3B!x-535Q10f5Q1nQ1oQ!#K1$!we&2feS36O1S37!vI$!#K,%!sD%S38f=Q!sE%9!#>P+!|V$bf8!sL+:p-!#>u'!s%+rQ1sQ!#I;+|!s+$!#JT-!s%%zO1S3;O1S3<O1S3=O2S3>O3!s]'{Q!#JD$!#Ii,1!s+$!zv$!uT%?!sJ$S3@!#JO0!t-$3=O1S3AO1S3BO2S3C!sJ03AO2S3D!s:&3>!tu33;O2S3EO3S3F!#Kr$!#K2'!uW33E!u%-!tq-1OO2S3GQ27O3S3H!sh%6!#L,+3H!s7/!tn,!tW2<O2S3IO3S3J!sq$!v053?!#M2%!so%!v'71wQ3BO1S3KO1!#XP$!t:8KO2O3!s|'GQ3I!uq'!us+!yQ%!#M~+Q!#My%Q2:!t_$!s+%;Q10f4O2f2g00YbS3LQ10O1O4f1!sI05O2f3Q!sD+O4S3MQ!#N>%!#KH;B!#K+UFQ2G!#Hx+!sSBTQ!#M:'!y}%N!#M:'S3OQ!#M8WQ!#M3V3NQ!#M-0S3P!#KaI!#LZ$!#ON$OO2g00[j!s9$I!s<'!#]f'3Q!x7%OQ!#M>-3NQ!#P|+!#bF&!y5%T!#M@,S3R!v/D!ww]Q!#Mq&3S!#NIDKQ!wo0T!woZ!w%LS!s+-P!s2,3N!#Px,!}n$UO3!w;'LO2S3V!#P}%!s;'NO2S3W!wI?@!w?%QO3S3X!#Q\5=!w$VI!{L$!yr'!x3x!uU%9O2S3Y!x>$I!t<&g00g?S3Z!sc7f7O6!t^/UO8!s$,Q2VQ2Y!#R[$!#RO$!#RF$!#R>$!#R6$!#R-$i2?4__x!s:%?i2@4__x!sB%@i2A4__p!#Rt$A!#:a6!#;7&1!#;7$1!#;7'[Q2bQ!#R\&S3\!#HG&_!#A;'f6O2f3!#A%,3]Q11Q!#SO&!so'^Q!sc,!#HI+f7!#K]$S3_!#Cn+bf6!#d>+2Q19!sL$:O!#LQ%f6f7!#Si3!s+;!#T%1!s+$?!s+$@!s+$Af0Q12fFQ1;O2f4f;fFf3f:f2f9f1f@fAfEO<!#TF$!#S^$i2B2H6!s2$Bi2C2r!#TX$Ci2D2q!s2%Di2E2H9!s2$Ei2F2H8!s2$Fi2G2H!sn%G!sh'H2H5!s2$!#TU$!s\%:i2I2H4!s2$I!s+$;!s+$!tX%!#U2%Q1RQ1j!#7Y%`g00kP!s6%!#cC&Q2`p-0!x]'!#=[&24!#b3/27!#>#2!#?f23!sJ&4!sO&!#;U8;Q10f1O2S3a!#:pC!#50D!}^~0Q!}S&!#6k+bQ!}Q:3O6S3c!tT,g00=J!#36l!#8C$!#6D'RO3S3d!#=JG3d!#8N1!u8;4O6O7!#3PIAi2J4__p!#^n$J!yR-bf0!}H21O2!#`G$^!#L=,!#NE$WO2S3!#oc%3!#SP&f4!#K'&!}Q4A!s+$Jf0!#L0+2d!#Kf%d!#Kf%Q12f6!}Z%6f1f5O!|B%7!ve$!zM%!zI+!z?/!wE@R!#9w6!#7j$!#ll&O3Q3d!#>='!vbA!s_$!#PH'Af0O2S3f!#P;,!s{'!vG&3fO!#P8&124f0f6O!s|%7O6O6!sz$>f0O!#7A&4O2!#wM&jQ!#Xu11j!#Xu6!#X_5l!#XT13g!#R'/3g!#MD&1R!s3,!#XT-!s;&Q!#XI;m!#XA13!#X1$S3i!y$&i!s|&!sz'fQ!sI&Q!#X6:2j!#W|13!#5L&k!y=%3k!#W|3!sI&!#W|82m!#Wj13l!sT%!#Wj0!s<'!#Wj72o!#WX13m!sT%3m!#WX-!s<'!sd3q!#WF92rQ2tQ2uQ2xQ2yQ2|Q2}Q30Q31Q33Q!#Rb$35!s+$7Q38Q39Q3:Q1!#QH?3F!#Lm&~!#Pr3!#MT'3>!s/'I!#ON,!#MF&!#NG$!#O}H20!t4>!#Q8'J!tb'{!t'-!t%'!#9X6!#M@D!#KrD!#I3D!#Gm~!#Gm93UQ!#GI+!#G>&!#Fu7U!#DET!#D=$!#D5$Q!y=23[Q3]Q!#Bx-3gQ!#Bg-VQ10f4f5!#BL?!#B@=f0!#B04O!#@p$7!#@X,B!s+$C!s+$D!s+$E!s+$F!s+$G!sJ-!#AZ/!s+$!#AT<3`g00l4!#AI$!#A;A1{!z:+S3n!#A>;!#|o$!#A>&S3o!zg9!#A7C3S!#@eY3c!#AsDG!#:b&;O2!#@p'p!#B$-!#@9\R!#VOHR!#@'1!#?fJ!wl'qQ11f2Q12f1!u=%2!#9c,W!#9>$1W!#9>/!#?<4f0!#@9%6!#>s'!#Gw$7O3!#<M-n2001000010211000!s'$i2K1o!sU$KQ1`f0O!#Ii$>Q1EQ1BQ1LO2g00lW!s3%!#?j4!#[%$!#?oI!v{$3V!#?LA!uw'LO2S3qf0!uC,Q1>Q1U!#X1+g00m@!s8-!tmhQ!tmJ!tS'!to1Kg011B!$;k$b_!$8o&CO1S3r!x?&!uQ's!sp&!s?/SQ1L!s7$S3t!#h|'3u!#4W%3qg00cGS3vg00cc!sR%f1O3pB0!x:$L2Ha!x`$LQ3qQ3v!t0't!yU-12Lf1!#g_/1!$9]$3seO1Q3u!#3G+3o!s/'n!~`Z!~>;bQ!}acg012\!s-%3?Q10Q3VQ1G!w1$O3S3wO2!~$Uw!~$-!#G&E<!}d%g013bQ3tO1Q1B!x9&B!w:$!w<04f0f5!#J=$!$%4$M6__sat!t+%Mi2N!s6%!ye%N!s<%O2O6Q1Dg00miQ1BO1O6O3i2O2Hk!tW$Oi2P1!s1%Po").
Qed.

Lemma j_eq : forall t p1 e, (0 <= t < 256)%Z -> (0 <= p1 < 2^20)%Z -> (-100044 <= e <= 100652)%Z ->
  bv_swrap 32 (Z.land (bv_swrap 32 (p1 - Z.land (Z.b2z (0 <? p1)) (Z.b2z (Z.land (Z.lor t 32 + -103) 18446744073709551615 <? 1)))) 18446744073709551615
               - Z.land (Z.land (Z.b2z (Z.land (Z.lor t 32 + -102) 18446744073709551615 <? 1) + -1) 18446744073709551615) (Z.land e 18446744073709551615))
  = ffp_j t p1 e.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre ()) [] "#%pkp%1p%2p%3p%4p%5p%6p'2g0000S10Q!s%$g000NS11g000iS12g00BhS13f2O2S14g00K<S15f2g001ES16g002mS17Q!s%7g001cS18O1O1S19O1S1:!s2%;O1S1<!s2%=O1O2O2Q11Q14Q!t'&F^S1>Q16!so$!sg&?!s6'7g002HS1@!sD/AO1S1BO1S1CO1S1DO2S1E!t#+2g00V<S1F!tk'@Q!se&!s2/!s;/!sA+!t-&GO1S1HO1S1IO1!s$;S1Jf!tA$2f2!t|+!t/17!s/4!sv@KO2O2g014?f5f!uD+Q13g015]S1Lf5!t7$!vp$MO2S1NO2Q15Q1N!tO-!uF/!wN$O!t41P!t4%0G;S1Q!xv%@CS1R!s1$16:S1Sg00IlS1TQ1Lf6Q!t9%UQ1F!uT'@Q1H!ss%VO1S1WO1S1XO2S1YQ13O2S1Z!t^$8O1Q13n010!s#$2!z=%[!tB%ACS1\!s1%D\S1]g00ECS1^!uU&_g00FAS1`g00D>S1aQ1]Q1_Q1`f6Q1ag016WS1bg0174S1cQ13f6O2O1S1df0O2!x{%6!u#-!s%~!s%|!zM&e!x%'fO1!s$~!s$<S1gO2Q1a!s%$TQ1bQ1c!s2'Lf7!y7&hQ!}$&!y&$iO1S1jO2S1kQ!se%!y#%O2O1!sO$!s2$!sA&af5!s0$S1l!x%%g017QS1mf7f6f5O3S1nO3i201zpB0120Q!zx$Q!zs$Q1S!tX$UQ!t>%o!zB$!z?>p!s[$\!s+$!yj&Q!yv3Q1d!t+1hQ1XO2!{E&q!t+<!z8'!vO/f0!ug4!u]&Q1nO3!uH%g018gS1r!u>$6Q!|b%s!v$$9IS1t!u#'UQ1sO3!td$!s1$2S1uO2!s6$h!s6&v!u0$!sX+Lf8!wh&w!sb&\Q1Rf1!uP'Lf:!sF&x!uZ$S1y!u]&zO3f1!sm,9!sM&{!sm$S1|Q1rQ!sS+}!tA-!s:$3Q1zO2S1~!t7,;!sh%20!vk-21!t}1!sO$<!sO&2!sO+3S2!u0&g00@cS24f1O3S25!tp,!s`$=!s`&6!s`/7g00b_S28Q1?Q1DO2S29Q15Q13Q1?O2S2:!#6f$!sB$!s?'EO2pB1000S2;!s/'<!sN'!s\$=g00cGS2>g00ccS2?!t,%f1!xC$000i212Ha!xO$1S2@Q2=Q2>!si'!t-+pB1!sF$Af1g00?iS2Bg00POS2Cg00Q5S2D!tB'O2Q2:eS2EO1S2FQ2;g003RS2Gg0042S2HO1g004^S2IQ!s3&YbS2JQ10!s3$5\S2K!s3&19lS2Lg006^S2M!sH'7IS2Ng007hS2OQ2Og01:PQ!sF&Q2NQ!s<';4S2PO5S2QQ2QO6g00>UQ!sn,8HS2RO2S2Sg00?7f0f2Q2BQ1RQ24O2!x8+A]f0f!uM$4O3dg00BI!x:$3f1O3O4S2Ti224__ffpB2122i238__varmap!s8$3i245__wit!s5$4!t$%Q24!sx$f0i257__arith!sG$5i266__sat3!s6$6i27!s6%2!s6$7!s<%S2Ui282e1!x'$8f!uK%LbS2VQ27O1S2WQ29Q2<Q2@Q2AQ!wS$p-!#B6%QVS2XQ2Hg00VZS2Yg00RbS2Z!sD%SKS2!#;K%T4S2\g00TSS2]O1O2S2^g00U2S2_!sH%U[!v-$!#3F&S2`Q!sc$Q2]O2S2aO3O3g00XXS2bO2Q2G!xf$O3S2cQ!xs-DS2d!s\$d!s}%5>S2eQ10f!sz$ff1Q!y;&O4!s2/S2gQ!yG+06:S2h!xz4Q2Rg00Z@S2i!sB:9LS2j!sB::0S2k!tb%ZdS2l!s1%;eS2m!uo$9O2S2ng00:[S2o!s9$XO2S2p!um$=nS2qQ!s>&3O2S2rO4g00<HS2sO7S2t!zX$<hS2uQ2OO1Q!u79Q!tn9Q!ti$Q2nQ!t4,sO2O4Q!t+%vQ!s}&g00g?S2w!sk7f3O6S2xO8O8Q2SQ2T!{0%!z|%!zs%i294__x!z'%9i2:4__p!s4%:!yk%!#5:'f0!#5/-yg00]4S2z!#3P$!sL%f1!#7G$2{f3!#3h'!#3n&9!s+$:f0!|7+g01;TS2|O3S2}Q1LfB!#6A%~f4f8O4!|E%!{}%!|1/i2;1n!tr$;f0O1i2<1bi2=1ri2>1en10212<12=00021112>1112;!sb$<!s+$=i2?2e0!si$?f!vT$VQ1|O1Q1}Q1~Q!#8h'!#8H&Q2|f1O3S30f1Q27!}7;Q!}2$Q2YQ!}$$Q!|Y$Q2`Q2^O3Q2aO3Q!|:231!|:'Q!{W,!yA<tQ!ycC!{o8Q2vO6!sa,!y#@!xw%!xo02yQ2{Q!xX'!xHG|Q24O3S32Q!x9C!wI/!#5-5!vH'!vC,!~~%!vH,L!#8p6<4!u}6PO5S33Q33O6!us;!u6-|O3f0!u+;S34i2@2n!yX%@f0O1!z4G!zq,!sTG!t[&1uQ1ZO3g00eIS35!s9$!#BF$!#Dv<7!s4$!#GS$3f7O2O1S36!#E,$f0!#Ew<37!#Dt6!#Ee0wQ1j!#Ax&38!sr<!#H856!s0$!t0'`!tw$g00M;S39Q!#Ol&<XS3:!t:$w!t&$iO1S3;O2S3<O1!t<<f6!s{%!sk&=6S3=!sk'sO2S3>Q!s|$f7!u/$!te%!#Go<!#G@$<Q1rQ1hQ3;O2!#DU,!s7$!#G-$!sB%S3?O2Q3<!#D|0{!sM&!#Fq/20!#JI$3@!v_&A!#Fg-x!sY$S3BQ1rQ!sI+C!s{,!s:%3Q3AO2S3D!s{'2!wY/E!#FS226!sE+3S3FQ!#F73>!#6t$3G!sN/HQ2U!#?h+Q2VQ3HO1S3I!#5R<c!#4yNi!#;SUlQ!#;Y%!#;V$!vg$JO3Q2qQ2r!#;a&3K!#5B-!#<ba3;!#<b+3L!#6A\!#<2-!w&,MQ!#<,3!xo%N!#6c?!#;r$C!w|&O!#6_E;!#4PO!#;X'3BO1Q3CQ3DQ!ym+3FQ3!tw$H!xw<!#:rO3K!#:rY3L!#:r^3MQ3N!#:rH32Q!w'H!vU%3IQ34!#8e~!#8e%3?!~\$k!#4~$3Q!#8h$!#43%!#8h<8!#8h/8O2S3PO1!#80,{!#6/%Q!#VgOQ37!#8?1S3RQ1af7!#8B48Q!#8=&!#7:$!#6%%2!#8,>7!#8,+Q3=Q3Q!#7u%8!#7uDS3S!#7x-aQ!#;O&Q3>!uZ>!#9?%T!vE&Q1t!#TL$!s3$3PO2!va&9!tf&!sE':O!#dk$!wI%aQ1bf1!w#/26!w#&T!tK>S3U!uc-T!uc&<!#:ZE3!#f8'Q3UO2Q12Q3Uf<!wG%f1!ts&;O2S3VQ3!#=q$R!u#2Q24O1Q37O2S3W!tV+f!wu&f>!#9_%X!w=BY!t[0W!t[&Wf>!t[&0Q1rf=!ss&Z!#:Q'!s9%3Q1S!sC+[O2S3\Q3X!#:y-f?!#6D%]!u58!#a''S3^!vj,24Q3:f1!u0B_!u00^!u0&^fAO2O2S3`!vh%!tS$!#=#$S3a!#;]<!#F@2f!#;bC!#:<?!#QS$!}p$b!#;@1c!#;>`rg00\MS3dQ3b!sz+e!#;;af0!v@&f!z:&!wY$g!#Jd@!x>+!wi+!wX/!xI-h!s9$!s6%fE!yo&Ef4f9!#7S<!t,,!y04!yQ$!y1@iO3Q3`O2e!#;p1aO1S3j!#L/5!xpX!w<,g008hS3k!x=Vo!v`-O2S3lQ2qQ3l!xH&Q!szXrg00;>S3m!so-!sX@3lQ3m!yf,!s$$!yZB!u,$!yA$0!#6J/!wZ'!uH&!y#$!xo11!xo%!yj/f0fEf9O2!x{X|!x{Bn!x{0!#=XL3ZQ!#4}-!#4p:3O2S3o!td-|!#4kFp!#4k/o!#4k%o!#4k&qO2f1Q3a!#o-&3!s+$1Q3f!s\+f0O2S3rQ12f0fB!s]%sO2!u[$0S3t!#5Am!zCY!yi0S3uQ2xO7S3!#^R'!s}[!#6L-!ti^!sj-u!{WG!#6301Q3rf1!{`03!#5W2!y0$w!wt&!~;$x!{_3!#6K+5fEQ1EO2S3yfEfBO3!{r;S3z!z>$!#6s+2g01>7!}%+1O6S3{!|A-!z[3!#6>D|O3Q3q!#6>03jQ!s|B!}?C}!s|0!}?Ln0112<01020101!s@%i2A1l!sm$A!#8''VO1!#Ab<|!#Ab'~Q!#A&1~!}3&~!#A&,!~ZE|!#@L/40Q!#?v040!s|%40!~1&41!~143tQ!x:&!#;t-4!x=$YS4!s;,1S44O!#5[,40Q3iO3Q41!wi4!#361!#=s'!#75'!#3&+!#3#7!#AE\!#Of9c!#U>E!sa:e!saE!#3T,!#j{94O6O8!#AIJi2B4__p!v?%B!v,,3f!#UZ+3g!#Uf,1Q14f3O2f5!#A_1!~@2!s+$B!#Ak/3!#;j1!#3/&!#AV%Q!~f$4f9fBO6!~j;Q42Q!y15n!y10@!#;7m|!#;7&45Q!#:a045!{V&5!{V'6!{VA3O2Q4!s-$1O6S47!u9-5Q3|O3Q46!{D4!sM3}!sM0@!#3X^!#4B71!sh%A!#U55!|j,3S!x0&!#<z%8!x/&!sI+1!#6$+1SQ1xQ1sO2!#Ne%9!#P<J3xQ12f1f9!t&%!w\%!#V:6:f!#gC?2!#^m$S4!#g;O9!#Uw4:!#Uw/4!#C{,!#Uo4!u'&!u|-20!u|/:Q!#fnG!#ny%0f3!sr12!sr/;Q!#T-Nf4!zv$f4!#T+$Q35Q10f5!vK$!w&=>!#i@&!#kG9Lf?Q1MO2!w1&9!w1O=!w15>!w119!w1?=O2O2f!#j=+0!tn63G!#jL%!tdM<!td&!}0$9!#<S&!~z'!#\4$?!sJ+R!#Pa&g00H<S4:f?Q1>Q!$BT%<O1S4!v7$<O2S4=!wc3f0Q2B!#3:$O2!#4/,!u;%!u&'!tq4>!#]h$4>O!#f8$e!#4$&aQ4!sB'?!xG+f0Q4=!vB'S4@!sS&4:Q4>Q4<O2Q!s:-f!s9%S4A!y/,4:f0!s<&B!sq-g01?;!sV$!#<N08Q1?Q4;O2Q!$2k'!s4$!$2k$4<!$2k'4C!#9S%!$2'$!$2S$4;!$2S+!t6$1!$2J/!se,pB1!sC$FQ4Cf4Q2EO1S4D!#wJG!#lZTg013?S4EQ!#R#+?O2S4FQ1^!xU$!#ld1!#wyA0Q4<!#Gj$!#fp'!#x&%i2C!$0R$!#;J$C!#;P4i2D!sH%!#VO$D!sN%O3Q4>g00miS4Gf>O1O6Q4?Q4GQ4!s3%1aQ1gQ4>O2g01?\!s3'O6!#8q6!#B++R!{m'3Q4:f=!wF$!#3i4!$?%1Lf@!~s/H!sd$A!#GK14IQ!#4%@@f8O2S4J!{_&!$Eb$!#3-%@!#f23LfA!tB/K!#3@>?O2O2!t+%LO3i2E2f!#A?$E!|&,!tU+?f7O2S4MO2S4N!{m&O!u15!vK,K!ue$!~J2S4P!u5$4L!#4\+!vT%`!t<$T!s/$OQ4IO2S4!#ic$7!s%g=!$Eg@!s$3S4RO1S4S!#62%7Q!s6%TO1S4UO2Q!s@%!#3`,!uF<4M!sS%!s]5!uj1BQ4P!sH'!sR,!s~-4H!#7'0!sc/:!s5/fAf9!sp5!vhl!s%=4T!vwE!s$CS4VO2S4W!#9I,Q4:f@Q!s>%X!ye01!u]6!{~$A!{~/f0!{k?@!{k$9!#?T$g00LAS4Y!vv64J!wb4!t`$Z!#FX%SO2S4[!sE%2V!#55&U!#e<$4\O1S4]!x%'!t'%W!s`/^Q1TQ39Q4Ug00MXS4_Q4^!st$O2Q4:!s3,O!#ex%g00N5S4`!s@'!#9N&UO2S4a!#Hv,!y;:Bf:!z,6!uI$b!tg/c!sy&d!t1%4d!tV&!tT,\S4eQ!sN&!sI$U!#JQ%!#]Q$!s7$!tT;Cf;!tT;g!tT/h!tT&iO!#K;$i!#Cz$!tT,OCS4jQ!sN&Q4\!wG'_!tF9Df<!tF;k!tF/l!uL&3!w=-OiS4mQ!sA'!t9,!uY:Ef=!t9;n!t9/o!sE&o!t9'Q4_Q!s<'!t->Ff>!t-;p!t-,!sm,Y!sd0Gf?!sd;q!{--V!{-&rO1S4s!#414fHf@!sn4S4t!{<'V!uC$t!t$$O!{7%!s3'!ue'S4uQ4`!s>'S4v!{8'!s4$w!{81!tH-IfA!tH6x!s^&y!zR&y!t<&!t:'zQ4eQ!sL+{!sJ$V!zv&|!zv'V!t:3JfB!t:6}!sl&!#\F%4~!z[0S50Q4jQ!sL'51Q4r!z\-!t+-KfC!t+55!wU%!zA-S53Q4mQ!s?&S54!sw-!t}1LfD!sw65!sw%55!sw,6Q4_Q!s?&S57!sq6MfEO!y>958!ym'!sO$NfF!sO/S59Q!#5O0fOfG!tZ+:!y7'U!tP$:!sZ$O!y7$!s3+!tu,;Q4`!s>'S5<Q!#5>6fPfH!t,+=!sQ&>!xt%5>!sy&!sw'?Q4eQ!sL+@Q!#4a6fQfI!sw+A!sQ&B!xY%5B!xY2CQ4jQ!sL+D!#474fRfJ!st+E!vj%!xI/F!xI$!s?%S5G!#3e4fSfK!sg+H!sg%5H!sg,I!vg$!s?%S5J!sa0TfL!wb1K!#RZ$2BQ2CQ!$Uk$!wG'aeS5LO1!#X6&5f0!sA&f=!sV1!~0&weS5M!sV%!#Sn$8O2S5NQ15f8!sK&fEQ!sy'!sI%@O2S5OQ15f@!tF'!#o&:!s%;!$Rt&R6S5P!$Hm&!$R,$\!s%:]O1O1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO2S5X!sw05!{T$Y!s:1!wM$ZQ!$S=$O3!$JB'g00WF!s-&o!wK$UO2!sM$S5[!$Je3!u#'5WO1S5\O2S5]O3S5^!sP35XO3S5_!s=&5Y!sp95TO2S5`O3!sN'Z!s?'QO2O3S5!t|&!u$%b!w?%XQ2HQ!vb+!t2+!tI,YO3S5b!s=4Z!$Lq%!uu0Q!u[+5]!s/'!vl2!z?$c!sC'!u1+R!tp%d!tn4!$Mr&O3!#R0+!$W$+!s+'e!{8$O2f4!s2&9O2O4S5ef2!sI07O2S5ff9!$W@+!$WN$!sr46O2S5g!sO/f3!sG0!{N$h!sp1O4!#j\C!$Avm!yv+S5i!#T,1S5j!#jN+!$BcCg00[jS5!$-O-!$uy%2S5lQ2nO3!t<'!{^$mO3S5!$B5$!se'GS5!sG$5i!sh'HO2S5pO3!s6'BO2S5qO3!tr'8!#mDC!vIt!~#$r!vI4s!vII!v>%5qQ5m!#X=%l!s7$!un%r!u^'@Q1A!vX%t!us,:O2S5u!usN!#{593u!$'fAbQ3dQ5i!$'f'S5v!w-Z!yXP!v;'uQ2rO3!v@9!y0+OO2S5wO3Q3b!v0e!#~?Fn!$/BG2nQ3mQ5l!vZ-x!tc[!#tQ8;O6!yyBlQ3dQ!#_N$!#_C%CO1!vC+S5yO7!zkO3b!wQ$S5zQ2q!wj'!t8'!w]%2!zw/!~Q&{!#6l$n!wd-!s$,!#v]@i2F4__x!#\>$Fi2G4__x!#Wq$Gi2H4__x!sP%Hi2I4__x5!s4$Ii2J4__x!$HI$Ji2K4__x7!s4$Ki2L4__x8!s4$Li2M4__x!#wo$M!s+$:!#>kA4\!#bG'S5|!#Ek/2f4!#AQ&!#Eh&f9O2S5}f7!#EY+Q4r!sh-~!#Lv'f8!#5h$60!#L_'f9O2f6!sa-1!%,x'!#@z&!tQ28!#Nl,1TQ5}f4!se22!$[=%Q12f7f5!sk$11f>Q15f6Q!%-/&!tb'6!sq&!$Z0$Q39!#Bt%!#X=&!t#%!s+D!#zq&F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!$-c+!u$$\O2f8f?f7fFf>fTf[f\fEf=fDf4fKfOfYO@!#ft&N7__sat1!#fu$Ni2O!s7&!#fd$O!s='P2H!#gP$Pi2Q2H!sU%Qi2R3H1!s?%Ri2S2r!#fG$Si2T2q!s2%Ti2U3H1!zk%Ui2V3H1!z~%Vi2W3H1!sM%W!sk'X2H9!s2$Xi2Y2r!t'%Yi2Z2q!s2%Zi2[2H8!s2$[i2\2H!#hp$\i2]2H!#i&$]!tn'^2H!u@%^!s+$=i2_1q!s1$_i2`2H!te%`i2a2H!td%ai2b2H!tc%b!s+$Pi2c1H!s1$c!#T8/!#\m&!xe-!#gG0!$Gh-!#g5=O3e!#O6'Q4ZQ4:f?!#I^'!{M$1!t7&!#]h34X!sJ+2!#OA/6!{\+4:!s3,!|f,`!s;'!#O;7Q4bQ4:fA!tT1!#^+%64!#OD$64!s|&!sz'eQ!sI&!#O>7Q4gQ4:fB!sz15!sz&6!#OG$66!#OG/Q4jQ!sI&!#\R6kQ4:fC!sw17!sT%!#OJ+Q4mQ!s<'!#\'5nQ4:fD!sj18!sT%68!#[a-!s<'!sd0pQ4:fE!sd/!sK,qQ4uQ4vQ4zQ4{Q50Q51Q53Q54Q56Q!#UK$!#Tz$59Q5;Q5<Q5?Q5@Q5CQ5DQ5FQ5GQ5IQ!#Pb$5K!sz$YfT!#VL$!#[[&fUQ!#[9,fU!tY+:!s2+!xc-!s:&Q!#Z}0fV!#C%$69!xG&9!s`&!xG+!sH&Q!#ZI0fW!s^&:!x'&:!x'3!sH&!#Yx-fX!s9%!wg0!s;'!#YO,fY!s9$fY!wJ-!s:&!sG&Z!s3'f5Q!#Ri&!#SA'!#R_$=!#R_'!#Rx'!#SZ$E!sX+!#Rn'!sX%M!#S91H!v1$fH!|\'!#S6R!s%%!#OS1!#Q?42\Q5\O1S6;O1S6<O2S6=O3S6>!#O&/6;O2S6?!#OP3c!#Ow'!#Oy7!t4+6<O1O2S6@!s?&!t,,!t_'6?O3S6A!t04b!t9,!#R'-!#R/=6=!s/'!st+!#Sd4c!#R&,!u19!tg+@!#Sd'!t$,!v$+!#RI&5YQ!#R$+O!#R+M!#Qf,5ff;!#Py%;O2!#Q^55g!sG+:O2!#QV,5hf;!#QLg!#M0K{!#L}<7Q1eO1O2O3Q5w!#Odd!#K\J!#QU,!#KF3@Q1G!ta't!taf!#PNPt!#PN:5pO3Q!#P3O!#OB~!#OB65w!#OB<5q!#O7R!#Mt\!#UAD1JO2Q3mQ5{!#OaG5{Q3m!sa'K!$s&'!#N'-!#Off=O6Q!#O%M!#Ns<3lQ!#Nc@!$FFIF!#NW$!#NO$!#NG$!#N?$!#N7$!#N/$!#N#$i2d5__x1!$3\$di2e!s5$!%2z$e!#NEG!s%%!#MU&f3!#MJ+;O2S6B!#MM/!#M;13f5O!#Nf2!s\$C!#LC-Q!#NZ-:!sU+6B!#O3/!#<C'3!#<C$!#is'!tB29!#{q+1TQ6Cf5!sk15NQ12f8!$=y&!s|%J!$mu$2f8!y`%2Q11fB!#>3$!#Nh/60!#Hz%9Q3!$>6'f:O2O2f;!#NfM!#Nrfd!s+$e!#N~1dO2f9f@fGf?fNf8fFf\fcfdfMf>fEfLf4fSfWf`faO!$6D$5i2f!#Nu$2!#M9$fi2g!#O-%!#Mb$g!s=%!#L=$!s+$Q!s+$Ri2h3H!#Od%hi2i2r!zq%ii2j2q!s2%ji2k3H1!#N0$ki2l3H1!#N1$li2m3H1!#N2$m!sk'n3H!#PM%n!s+$S!s+$!{w%U!s+$V!s+$!#OY%!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!#O5%!s+$!#O/%!s+$_!s+$`!s+$a!s+$!#Np%!s+$!#Nk0!#MZ'!#Nk;|!#NkJ!$9q74Ng00]QS6DQ4M!$:Y$]Q1_Q4QO2Q6DQ4Q!$:n&4N!$AH$4GQ4NO1O6f1f0O6i2o2H!wi%o!s+$E!tj'=!$DA%!$Gj&3[!$Gc?f1O6i2p2Rg!~|$pi2q2H!s2%q!t9$2n20!sX%1012!sa&!tA$qi2r1!yC%rQ38f0!$R8%cQ1q!s3/!vv%!$;D65!s4$!${_&5!$z,$[O!$L`7p!$DR54!$H'/mf6f5f4O!$D[$!%Vt'o!sU&!$TM%2O1g01@?S6EQ1o!$CP%16Q1fO1S6FO2S6G!$C[+6FO!%OH'>Q1?!s7$S6H!#yK'6I!s/'J!$Ci/6F!$Ci2S6K!$Cl/!sk,!~0$1S6L!$o154DQ6IQ1!$ffm!#hlH!#<U%P!#<U,S6M!#;Z'!#>3Ug012!#Nm$!#dh-fO1O3S6NO2S6OQ3m!#@@%3bQ3JO3S6P!#>YG6PQ3dQ6N!tz+!$oVG!#Oh+!%cl$S6Q!#8o$g013bQ6HO1S6RQ1Tf1!%4g$6!~m$5Q6S!x+$!$f{0f0Q26f7O2S6!tE%!$F\;!s+$!$FR&2O6!zk-Y!zk4Q6EQ1YQ6GQ6JQ6KQ!y<s!xCaQ!w{22pO3S6U!w{IU!w{V!wi'Q!w_+XO2S6V!w_&V!w_6Q!wVSi2s2R!%Uw$si2t2H!#Ap$ti2u2Hp!s2$ui2v2Ht!s2$v!s+$>i2w2!%ND%wi2x1!sC%xo").
Qed.

Lemma fmt_fp_cnt_res : forall k v i e i' e',
  fmt_fp_cnt k v (i, e) = Some (i', e') -> (e <= e' <= e + Z.of_nat k)%Z.
Proof.
  induction k as [|k IH]; intros v i e i' e' H; [discriminate H|].
  rewrite fmt_fp_cnt_step in H. destruct (i <=? v).
  - apply IH in H. rewrite Nat2Z.inj_succ. lia.
  - injection H as <- <-. lia.
Qed.
