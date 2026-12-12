(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/P/F_fmt_fp_pre.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 4 of its 318 lines of code are new or changed and 5 lines of the source are left out. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.SF Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P Require Import F_memset F_memcpy F_fwritex F_pad F_frexpl.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.P Require Import FmtFp_split.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P Require Import FmtFp_facts F_fmt_fp_lib F_fmt_fp_calls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_fmt_fp_pre () := KReplay.lz_vm "##]bI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C!sK+4Init5Logic8eq_ind_rI!tT=Z00C56Stdlib6ZArith6BinInt1Z6moduloC!u]@8bv_swrap!sMA;bv_unsigned!t?<3pow!vP>Z02I!u^72eq00!tMA7bv_!ts$!tI<sub!sC=add!t-AD!uU-_in_range!t{83and!w:>2le!ux@1!s`>t!trA:bv_!x@$us!sk<7di!sK$!yf83not!vB=mul!sC=div!sC<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!yk;1!x029Datatypes:comparison!x;>7!sL%eK!sm;4list02I4!sg&9micr!ty$:ZM!s1';!s|%Proof00K!sRM3!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K4!sO67EnvRing3Pol01!|2@3!vBN2!tbK5!sOK7!tLN1!y0B!z?=!sF%!x|76VarMap1t!u~8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!z68!t|37!sJF4K!uHL1!{$>5PExpr!{tF3Op2!y9?!us$!sF=6option!xW8!tZ23!sIE!#?nG!umF5!sIE4!wRF5!v\I3!sMI5!z?<8B!t@&!sH6!~4-CZ!sT$Checker_sou!zt?bool!#DJ-!sF81!t@A=!t@0!sR6!}d&4f!|O5!#;$$5False00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4GzFP2SF;SFW1_lemmas:swrap32_eq!#C'AZ_to_bv!t_t3Lib6MStateA!#C+'lit!#DA$!t<w3Mem4sx32!#>Z;4pr!#G0=>pow_pos_nonneg!x-84True!#?d=:pow!sf&!sJ<6shift!#C?<:!sF%_1_!sJ=4ones!#D_76!#KG$!s`=land!#B\9x01C3!yD%7tactics<f_equal_hel!#I@<9pow_add_r!#3ME3!v8=divide!#Dp<:!sG%_alt!#K\9x!wc54Zdiv1Z>mod_mod_!t32!uB4land_!v~$;!zdm7PlainE0!zl$1P<F_fmt_fp_pre;lor32!#L-$!te<3lor!sC=eq!#M`=b2z!s}>tb!}Dt1P;FmtFp_split5ffp_j!tP<8eqb_spec!#7b;7reflec!#A9H:!sJF1!#@KA2!#8uA2!t2F2C!sj<negb!sD=and!x:=9lt!vK%!#41<8!z~$0_r!sHD!#3e<7!|:&!#>vD7!#7qw7SFModel!tx%W64!}dBcomm!}d~!}d08seqz_b2z!v;E6!},=opp".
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
  wfile m Fp fl0 j1 j2 lbfw B c jk -> munch W m m' -> wmono psegs m m' ->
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
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre ()) [] "##mcp%1p%2p'2g0000g000SS10g0011S11Q!s%1g001VS12O1O1S13O1S14!s2%5O1S16O1S17O1g002;S18g002YS19g0037S1:g003WQ10Q!sU%;g004>S1<Q17f0O2S1=O2S1>g004hg005ES1?!tG$!t?$Q1?Q16O1O2S1@O2Q!s~$5cS1A!s1%6=S1BQ1;f0O2Q1:Q!s~%!sU$CQ!so&!s%n6O1!s$SS1DO1S1EO1S1FO2S1GO3i201zpB0120Q18!u@&cS1HQ!vN$7@S1IQ1=!u7$!sd$JO2Q1FO2Q1JO2S1KQ19Q!uy$Q!ut$Q1:f0Q1@O2O2Q1GO3!t&%g007]!w-&g008PS1Lg008kS1Mg009GS1NQ1=!sC$9eS1OQ1=g00:AQ17O1O2!s?$:jS1P!vy$H!s+$IQ1CQ!t_1!w/v!s%5E!w1E!s$CS1Q!u,&g00;KS1R!vc'FQ1NO3S1SO1S1T!s<'!uj/!yn$2!ug+!uq,QO2S1UQ1Ig00;dS1VQ1Fg00<AS1WQ1U!sQ$!zZ&!s3'O3pB1!}/%<^S1X!s@'Q1OQ1N!s1$S1YQ1LQ1M!s7$:!tZ63!tZ;Z!sg&[!sw&[!tD&!tB+=ES1\Q!sN&!sI$!uu$2S1]!tB$!s7%!tB74!tB;^!tB&_O2!u&$_!sw$!tB/lS1`Q!sN&Q1S!w%'W!t465!t4;a!s8&N!v_->RS1bQ!sA+S!x&-!t#46!t#;c!s8&c!t#'!tg$!s<'!st:7!st9!s[,P!sO&8!s;+!yp+!s>$9O2S1d!sw$V!w9$WQ1d!ws&!t8$!s3'!td,X!s;'Q!y63!sx$:O2S1e!wR&fO!xK%f!sl&!sj'\Q!sI&Q!x^3!sj$;O2S1g!sj&hO!x>%h!x>0Q1`Q!sI&!x91!sg$<O2S1i!wq3Q1bQ!s<+!wl/!sZ$=O2S1j!sD&j!wL0j!wL0!sT$>!w+2!w^1?O!w^:!~L+Q!~L&kO1!s9'!si1@!si4S1l!wo'Q!te$l!s{$O!wo%!s3'!wo0!s;%!~2'!y~$m!wz1!tC1A!tC6n!s_&o!so&o!t7&!x:-n!t5,!uN$2!xB'Q!t26B!t26p!t2&qO!xZ%q!xZ5!sI%Q1k!xZ-!t#1C!t#6r!s\&!xr1r!sr3!ts4D!sr6s!s\&s!y20!s<'!sl7EO!xu:!yJ%!sM'F!sM1!}X+!sF'G!tQ+t!}`1t!sX$O!xo%!s3'!xo0!s;%!}`4!t$'H!t$+u!sO$S1vO!x6%v!st&!xT-!sI%!}h4!sr'I!sr+w!sr&xO!x<%x!x<5!sI%!}p1!so'J!so+y!sL&!x+1y!sb3!tS-K!sb+z!sL&z!wt0!s<'!s\1LO!wG09f5g00?8S1{g00?RS1|g00@8S1}!#;b&!vr$eS1~O1!vx+!#D-$Of0!sH&f=Q1{Q1|Q!s]&!}b&me!sZ/8!sZ%8!sE&fEQ!sz1!~e$Of@!sz'M!sF2!x0$OfH!td+9!s%;g00@YS20g00A9S21g00AeS22g00BQS23!sI%C:S24!s1&cS25Q!s%7g00DBS26O1O1S27O1S28O1S29O1S2:O1S2;O1S2<O1S2=O2S2>Q!t-$Q!t%$Q2<O2S2?Q!tB'DaS2@!s1%EJ!s-&k!#HK$2S2A!s\'9O2S2BO3!sr15Q!tV$2S2C!s9'6O2S2DO3!s$%g00FIS2E!t=+G5!s-&^!v7$FO2Q2DO3S2F!t$'@!s+$A!t1-=!t1%G!tL,!sJ+>O3S2H!tc1;O2!s71:O2S2I!s:'B!t147O2S2J!u%'!u/+HGS2K!xF$20Q21Q2!s}+H!tV4?!tj,B!sC4CO3Q!v1,Q!v+'Q!uj,G!s/'!wr+?!sl4I!wC38O2Q!u,1Q!t~%g00I3Q21O1!u@&IS!s4$g00J3S2L!sd$!s+,g00JQS2MQ19f8O2f4g00JoS2NQ19O1O4f2Q!sC%6O2O4f1!sb/!s@&9O2f5Q!sX,3!s>&7O2O4O4g00KM!sB$g00KkS2Og00LOS2P!s;'M:S2Qg00MYS2RQ2Rg00N9S2SQ2OQ!sL&Q2QQ!sB$Q2Sg00NYS2T!sB:O=S2U!sB;aS2V!ul%PLS2WQ!zE&S2Xg00PoS2YQ!s<&NO2S2Z!u5$QVS2[O7O6S2\g00R6S2]Q2RO1Q!t79Q!t2'RXS2^!s1%S;S2_!s1&^S2`!|s+a!t?'JO2S2bO3Q2YQ!s\'TCS2c!w0$XQ!se$Q2`Q13O1O2O3!s8,!su'!sw$dO3O4Q!u#$8Q!tw+!vh8!s=<!vz8!ud@!u<'QO2S2e!u:$Z!tU'6Q!vNJTf!sp$dQ!u~0Q!uy&e!ug&14!ut-13O2S2f!ujMg00UIS2g!uXVZg00UmS2h!tJ'1!x4+i!tM&!shBig00VTS2jQ2X!u#'7!wk[\!vuHQ2a!vh4X!u7,!yQ-O3Q2i!ySO!vbXQ!v],2O2S2k!vXIkQ!vS~!vS6f!vS<2`!xg+!vS&k!vS8!uECYQ!yL+O8!s$,g00W;!sa,SO2g00W]f0f2Q1{g00XOS2lg00XoS2mO2Q1AQ!s6$YOf0f2O2Q2mO3dg00Z;!w+$Nf1O3O4i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x!#\V$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:i2;4__x8!s4$;i2<4__x9!s4$<Q1!#B';Q1Sg00ZZS2n!#E4$S2o!#I,'f3!#D|%!#Hz%f9O2S2pf7!#Hk-kQ!sa'!#Of'f8!s^0Q!#:r$!s[/!#C|&3!#C|$3!#C|&!tK'f6Q1IQ2p!s\94!s\%4!s\49!ty,:O2f6!sc/!s}%f7!s8'!s+D124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<f0f6f=f5fDfKf<!#Hc%RO2fCfJf;fBf2fIf1fPO?i2=7__arith!y8$=i2>2H0!s2$>i2?2H5!s2$?i2@3H1!s?%@i2A3H1!s@%Ai2B2r2!s2$Bi2C2q!s2%Ci2D3H18!s3$Di2E3H17!s3$Ei2F3H16!s3$F!sk'G3H14!s3$Gi2H2r1!s2$Hi2I2q!s2%Ii2J3H13!s3$Ji2K3H1!t:%Ki2L3H1!sM%L!tr'M2H9!s2$Mi2N2r!u2%Ni2O2q!s2%Oi2P2H!tp%Pi2Q2H!to%Qi2R2H!tn%R!s+$?i2S2H!tm%Si2T1r!s1$Ti2U1q!s1$Ui2V2H!tj%Vi2W2H!ti%Wi2X2H!th%X!s+$>i2Y1H!s1$Yi2Z1!t0%Z!zt'!#fz%Q1K!#f{':Q1=!#@_%qO3eQ1>g00[7Q1=O1O6!xM%g00\bQ17Q1>!#D^%]HQ1>!sG%!t$/!sS&_6f0!#g6$Q!s{$i2[2ww!}^$[o").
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
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre ()) [] "#$4ap%1p%2p%3p'2g0000g000SS10g0011S11Q!s%1g001VS12O1O1S13O1S14!s2%5O1S16O1S17O1g002YS18g008PS19g008kS1:g005ES1;Q12O1f0O2S1<Q1:f0Q1;Q!si%=O2S1>O2g002;S1?Q!sl$4hS1@!sK$1Q!tL'Af1O2S1B!sH%5cS1C!s1%`Tf0!tR$6cS1DQ1@Q1Af2O2S1EQ!tJ&O2S1FO3i201zpB0120g00a2S1GQ!s~%g009eS1Hg009GS1IQ1AO2S1JQ1:Q1If2O2Q1HQ1I!t+&3O2S1KO2pB1000!s+%!sQ%!s_&Lg00aZS1Mg00b6S1NQ1Af4f1O3pB0000i212Ha!tY$1Q1LQ1M!se'!t-$4O2S1O!t--121f1g00?8S1Pg00?RS1Qg00@8S1R!tE'O2Q1JeS1SO1!u-&!tv$T!u1'!sw+!vV%I3S1Ug00A9S1V!v_$ISS1WQ!s3&JQS1XQ18!w=%Yg00KMS1ZQ18!sE$O=S1[g00LOS1\!s;'M:S1]g00MYS1^Q1^g00N9S1_g00OaS1`!tG%TfS1a!s1%S;S1bQ18Q1!ww$cg00PLS1d!s9$!x&,eO3S1fg00PoS1gQ1fO4g00QVS1hO7g00W;Q!tS&Q1_O2S1ig00W]f0f2Q!vN$XOS1jg00XoS1kO2Q1CQ!s6$YOf0!xL%kO3dg00Z;!tI$If1O3O4S1li224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!xI$5!sr$C!s+$D!{\&!uH&mQ1mO3!xH$5f0!xe&5O2O1i267__arith!sy$6i276__sat1!s6$7i28!s6%0!s6$8!s<%g00bZ!t0'!{9&c:f1O1O6Q!|9'c^S1nf1O1Q1DQ1B!t_,O3S1oeQ1og00d<S1p!u&$nf2O1!u:+g00dXS1qg004>S1rQ17g00_6S1sf4!uL%tf0!tG$37S1uQ1uQ!sL$!{5%v!~-'!s%n6O1!s$SS1wO1S1xO1S1yO2S1zQ1KO2S1{!}R$120Q1?!uj$!u4&Q1sf3!uU%|Q1EO2!v/+f0Q!s\,g00e6!sA$!xa+yg00;dS1}f0!t2$!t/,@Q1A!wI$=!#4W$~O2S20Q!w=&@Q1Ag007@S21Q1~!sI$22!tG-!sg'=O2f0!tO/PS23!tR'@Q1AO1S24Q24Q1=Q22Q1P!sC%!~d&24!sz&U!~R$Q!~Z&Q1YQ!~F&Q1[!|g,]Q!~2$Q1_Q!~$$Q!}]&=O2S25Q1gg00RXS2!u|%aQ18Q25Q1cO3S27!s-$O4Q1hO7Q1iQ1l!|_%!|S%!|J%!|B4=Q2!zh%=f0!ua$2!|A,f3O!{v%6O8Q1}Q20!wc$g00em!v;$~f2p-0!uVAg00KkS28!u[7g00UIS29!sB:fPS2:!sB7f3O6S2;!vYBcg00UmS2<Q25!v5&O7g00R6S2=Q1^!wBJIO2S2>Q2<Q27!sm'8!v~Ai294__p!#4P$9!vA'9f1Q1>O2!#9}&!w;$1O2!#9z/5!s+$9f!#;2$!#3q%3O2f3f!w`$2126!w:DQ!w59Q!w09!u|BeQ2<Q1c!yo'2;O7Q!v^H!vS%!s`+S2?!vVC!vN2Q1<f1!vN'f1!vF<f3!}^%!vA-S2@O5O6O4g00g4Q1EQ1yO2!~\'!#66$t!s:$S2AQ1K!#3y1!#6W,5O2S2B!sQ&CQ1O!#3k,!~h,uQ2AO1!s\$zO1Q1KQ1K!sE-!~m'!t#%2AQ1z!#30'!sD+!sJ+O2!#5v'g003WQ10Q15O1Q1vO2S2!#B^%!y4$6O1O2S2!#61-Q1uf0!ue%2C!#6o2D!tN$1Q!#8y%wO1S2FO2!sU&F!sm1!sp%!t'%!su1g007]!#9m%!wo$!{8%vO!#CJ$vg00:AQ17O!{E$g00:jS2G!sy$!tP'2BQ!tH3!#:Zs!s%5x!#:\D!s$CS2H!u,&g00;KS2I!#:''Q1IO3S2JO1S2K!ve-!w<+!yh$6!ug+!uq+2HO2S2L!sJ$}!#:t$<AS2MQ2L!sL$O2!sh$!s3'O3!yB%g00<^S2N!s@'!#E\&!zj$O!w_-u!tU67!tU;P!sg&Q!sw%2Q!tD&!tB+=ES2RQ!sN&!tB$y!#5}%S!tB$!s7%!tB78!tB;T!tB&UO!~M$2U!sw$!tB/lS2VQ!sN&Q2J!v|&2M!t469!t4;W!u$&I!v_->RS2XQ!sA'!t#+!u58:!t#;Y!s8&Y!t#'Q2MQ!s<'!st;;!st9!s[+2G!sO&<!sJ+!yk+!s>$=O2S2Z!yK+!tB$Z!ws&!t8$!s3'!td,N!s;'Q!y63!sx$>O2S2[!wR&\!xn&\!sl&!sj'RQ!sI&Q!x^3!sj$?O2S2]!sj&^!x>&^!x>0Q2VQ!sI&!x91!sg$@O2S2_!wq3Q2XQ!s<'!wl0!sZ$AO2S2`!sD&`!wL0`!wL0!sT$B!w+2!w^1C!w^:!~G+2H!~G&aO1!tW'!si1D!si4S2b!wo&2H!te$b!s{$!wo&!s3'!wo0!s;%!~2&!y~%c!wz1!tC1E!tC6d!s_&e!x:&e!t7&!x:-d!t5+!uN%!#7w$!s4%!t24F!t26f!t2&g!xZ&g!xZ5!sI%Q2a!xZ-!t#1G!t#6h!th&!xr1h!sr2!ts5H!sr6i!s\&i!y20!s<&!sl8IO!}U:!yJ$!sM+J!sM1!}X'!sF+K!tQ+j!}`1j!sX$!xo&!s3'!xo0!s;%!}`3!t$+L!t$+k!sO$S2l!x6&l!st&!xT-!sI%!}h3!sr+M!sr+m!sr&n!x<&n!x<5!sI%!}p0!so+N!so+o!sL%!x+2o!sb2!tS/O!sb+p!sL&p!wt0!s<&!s\2P!wG018f5Q1PQ1QQ!#ZT%!w'%2OeS2qO1!vi+f0!vK$!#Aa%O2f=!s]0!}S&2ce!sZ/8!sZ%8!sE&fEQ!sz1@!sF%@!sz'M!sF2!|w%fH!xi+GQ1AfTO2Q!#^F'UO!#^F0VO2S2r!#^F2!#]e$NQ1AfW!#^1+!#^';WO2S2s!#^'0g00gTQ2rQ1yfSO3g00h9S2t!v}$!#Sf+Q1}Q2s!#O~&0120O2Q!sL8!t8%X!#PS+!#EN$CQ18fMfFO3f0!sY9Z!sY'f6Q!#_?,[!v#2\!zD,!#J@&!s%<g00@YS2uQ1Vg00AeS2vg00BQS2w!sD%DaS2x!s1%EJ!s-&k!#\$&2yg00C:S2z!s@%CcS2{Q!s%:g00DBS2|!#DI$}O1S2~O1S30O1S31O1S32O1S33O1S34O1S35O2S36O3S37Q!t]$Q!tX$Q2yQ!t?$Q34O2S38O3!sE'!s<%1O2S39!sY92}O2S3:O3!s6'|O2S3;O3!s$%g00FIS3<Q!uu'G5!s-&^!vN$yO2Q3;O3S3=!tB02{Q35!v1$3>!s?&36!s/'8!u4:2O2S3?!u43!yM$!s{%~O2S3@!tj'!tn&HGS3!#e6$!w|$Q2v!t?E39!t4+3:Q!ue,Q!u`'Q!uF,!sZ+>!sZ,7!tq13O2!s@'?!s/'9!s`-!u%0O3Q!t~&!#T5%!s9$!#fY,3S3B!si$!s+-!#fk$6O2f:!s2&:O2O4f2!sF08O2f4g00JoS3CQ18O1O4O4f1!sq67!sq$!sL+f3!sD09O2f5!sD,O4O4!#UxC!#ZF:NYS3D!#V<U!#Y:$yO2S3EQ1gQ2>!#Y:&6S3F!#VGI!#^,$!#i;$1g00S^S3G!#nt&3HO2S3I!t9&2FO2S3JO3!t;$6!#j+%CS3K!vZ$E!sm+Q3H!#el$!s8-GQ1!#os'3L!{_%M!#_:'O8!t}+!v\PQ!vW]2!uR$N!vW2!vTI!#aU$3MQ!v+0Q!v#&N!um&3GQ!u`%!v#+3GQ!v{+O2S3O!uwO!#\OU!#[m%!wK'!#7&%3P!#cP'!sc?3Pg00VTS3QQ3E!#`s'!wn[!zNJ3I!vm4E!v[,13!vm&3P!vXe2?!#ckBQ!uq~!uq6O!uq<14!y[%c!yF~!t6$e!yF,!zg'2!#b|'!#gV8<O6!#c<J1cQ1gQ!z=+O8!s$/!#fuB:4__x2!s4$:i2;4__x!#A?$;i2<4__x!sP%<i2=4__x!#cw$=i2>4__x6!s4$>i2?4__x7!s4$?i2@4__x8!s4$@i2A4__x9!s4$Ai2B5__x1!#C~$B!s+$9!#ARCQ2Jg00ZZS3R!#B+$S3S!#K{'f4!#LX%!#Kp%f:O2S3Tf8!#Ka-aQ!sa'!#R\'f9!s^/2Hf:O2f6!s[-19Q1TQ1Hf3!#Fz&!tD'f7Q21Q3Tf5!sU2:Q1I!#b?$Hf4!s\4:!tr,;!t:6!#j[+8O2!#Hf$!t;%f8!sN'!s+J!#h:&:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!#hp-]!#hp$>fEf=fLfSfD!#L+%^O2f]fKfRfCfJf:fQf9fXf\OB!#i>$i2C7__sat2!#z$$Ci2D3H1!xo%Di2E1x!s1$Ef1f0O2n20110!s#$12112E000i2F1D!sc$Fi2G!st%19!s7$G!sz'H2H!t-%Hi2I2H5!s2$Ii2J3H1!s?%Ji2K3H1!s@%Ki2L2r!{h%Li2M2q!s2%Mi2N3H1!#{u$Ni2O3H17!s3$Oi2P3H16!s3$P!sk'Q3H14!s3$Qi2R2r!#st$Ri2S2q!s2%Si2T3H1!|u%Ti2U3H1!t:%Ui2V3H1!sM%V!tr'W2H!uQ%Wi2X2r!u2%Xi2Y2q!s2%Yi2Z2H!tp%Zi2[2H!to%[i2\2H!tn%\!s+$Ii2]2H!tm%]i2^1r!s1$^i2_1q!s1$_i2`2H!tj%`i2a2H!ti%ai2b2H!th%b!s+$Hi2c1H!s1$ci2d1R!s1$dQ2Dg00[7Q1v!$#&$r!#~/$\bQ17Q2DO!#j[$]HQ2D!$#K+!#mV$O3eO8!#m[&KO2O!#Wj$t!s3$g00hS!#oH$Q1Kf0O4O!uQ%FQ1qQ1|!$#^%!sO$i9Q1|f2Q2@O3O6Q1Ff0!sS&ci2e3Hsh!yx$ei2f2!s2&fi2g2ww!s2$go").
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
  intros k Hk. apply Z_to_bv_eqm. rewrite land_W64, signed_of_Z by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. change (2^1)%Z with 2%Z. change (2^2)%Z with 4%Z.
  change (2^64)%Z with 18446744073709551616%Z.
  replace (4 * k / 4)%Z with k by mlia.
  destruct (Z.lt_ge_cases k 0).
  - rewrite <- (Z.mod_unique (4 * k) 18446744073709551616 (-1) (18446744073709551616 + 4 * k)) by lia. mlia.
  - rewrite (Z.mod_small (4 * k)) by lia. mlia.
Qed.

Lemma j_eq : forall t p1 e, (0 <= t < 256)%Z -> (0 <= p1 < 2^20)%Z -> (-100260 <= e <= 100280)%Z ->
  bv_swrap 32 (Z.land (bv_swrap 32 (p1 - Z.land (Z.b2z (0 <? p1)) (Z.b2z (Z.land (Z.lor t 32 + -103) 18446744073709551615 <? 1)))) 18446744073709551615
               - Z.land (Z.land (Z.b2z (Z.land (Z.lor t 32 + -102) 18446744073709551615 <? 1) + -1) 18446744073709551615) (Z.land e 18446744073709551615))
  = ffp_j t p1 e.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre ()) [] "#%pHp%1p%2p%3p%4p%5p%6p'2g002YS10Q!s%$g008PS11g008kS12g009GS13f2O2S14g009eS15f2g005ES16g0011S17Q!s%7g001VS18O1O1S19O1S1:!s2%;O1S1<!s2%=O1O2O2Q11Q14Q!t'&4hS1>Q16!so$!sg&?!s6'7g00S^S1@!sD/AO1S1BO1S1CO1S1DO2S1E!t#+2g00EkS1F!tk'@!s/1@!s%-!u:/@!t-+GO1S1HO1!s$1S1I!s51Jf!tA$2f2!t|+!t/-!sS2KO2O2g00i\f5f!ty+Q13g00kPS1Lf5!sl$!vM$MO2S1NO2Q15Q1N!t+1!t2+!w'$O!t41P!t4&2;S1Q!xS%XOS1R!s1%kmS1Sg007@S1TQ1Lf6Q!t9%UQ1F!v4-!uq$S1VO1S1WO1S1XO2S1YQ13O2S1Z!t^$8O1Q13n010!s#$20000S1[!t7%5cS1\!s1%3WS1]g000SS1^!uU&_g006cS1`g00dXS1aQ1]Q1_Q1`f6Q1ag00lJS1bg00lgS1cQ13f6O2O1S1df0O2!xX%6!x81!s%~!s%y!z&&e!x%'f!x8/!s$~!s$2S1gO2Q1a!s%$TQ1bQ1c!s2'Lf7!y7&hQ!|]&!y&$iO1S1jO2S1kQ!se%!y#%O2O1!sO$!s2$!sA&af5!s0$S1l!x%%g00mDS1mf7f6f5O3S1nO3i201zpB0120Q!zx$Q!zs$Q1S!tX$UQ!t>%o!zB$!z?>p!s[$\!s+$!yj&Q!yv3Q1d!t+1hQ1XO2!{E&q!t+<!z8'!vO/f0!ug4!u]&Q1nO3!uH%g00niS1r!u>$6Q!|b%s!v$$oKS1t!u#'UQ1sO3!td$!s1$2S1uO2!s6$h!s6&v!u0$!sX+Lf8!wh&w!sb&\Q1Rf1!uP'Lf:!sF&x!uZ$S1y!u]&zO3f1!sm,9!sM&{!sm$S1|Q1rQ!sS+}!tA-!s:$3Q1zO2S1~!t7,;!sh%20!vk-21!t}1!sO$<!sO&2!sO+3S2!u0&g00XoS24f1O3S25!tp,!s`$=!s`&6!s`/7g00a2S28Q1?Q1DO2S29Q15Q13Q1?O2S2:!#6f$!sB$!s?'EO2pB1000S2;!s/'<!sN'!s\$=g00aZS2>g00b6S2?!t,%f1!xC$000i212Ha!xO$1S2@Q2=Q2>!si'!t-+pB1!sF$Af1g00?8S2Bg00?RS2Cg00@8S2D!tB'O2Q2:eS2EO1S2FQ2;g00I3S2Gg00A9S2HO1g00ISS2IQ!s3&JoS2JQ10!s3$KMS2K!s3'onS2Lg00LOS2M!s;'M:S2Ng00MYS2OQ2Og010RQ!sF&Q2NQ!s<'16S2PO5S2QQ2QO6g00W;Q!sn,N9S2RO2S2Sg00W]f0f2Q2BQ1RQ24O2!x8+YOf0f!uM$4O3dg00Z;!x:$3f1O3O4S2Ti224__ffpB2122i238__varmap!s8$3i245__wit!s5$4!t$%Q24!sx$f0i257__arith!sG$5i266__sat3!s6$6i27!s6%2!s6$7!s<%S2Ui282e1!x'$8f!uK%;KS2VQ27O1S2WQ29Q2<Q2@Q2AQ!wS$p-!#Ak%@YS2XQ2Hg00FIS2Yg00BQS2Z!sD%C:S2!#;K%CcS2\g00DBS2]O1O2S2^g00DaS2_!sH%EJ!v-$!#3F&S2`Q!sc$Q2]O2S2aO3O3g00HGS2bO2Q2G!xf$O3S2cQ!xs-3S2d!s\$d!s}%JQS2eQ10f!sz$ff1Q!y;&O4!s2/S2gQ!yG,KkS2h!xz4Q2Rg00NYS2i!sB:O=S2j!sB;aS2k!tb%RXS2l!s1%S;S2m!uo$9O2S2ng00PLS2o!s9$XO2S2p!um$PoS2qQ!s>&3O2S2rO4g00QVS2sO7S2t!zX$R6S2uQ2OO1Q!u79Q!tn9Q!ti$Q2nQ!t4,sO2O4Q!t+%vQ!s}&g00fPS2w!sk7f3O6S2xO8O8Q2SQ2T!{0%!z|%!zs%i294__x!z'%9i2:4__p!s4%:!yk%!#5:'f0!#5/-yg00ZZS2z!#3P$!sL%f1!#7G$2{f3!#3h'!#3n&9!s+$:f0!|7+g011VS2|O3S2}Q1LfB!#6A%~f4f8O4!|E%!{}%!|1/i2;1n!tr$;f0O1i2<1bi2=1ri2>1en10212<12=00021112>1112;!sb$<!s+$=i2?2e0!si$?f!vT$VQ1|O1Q1}Q1~Q!#8h'!#8H&Q2|f1O3S30f1Q27!}7;Q!}2$Q2YQ!}$$Q!|Y$Q2`Q2^O3Q2aO3Q!|:231!|:'Q!{W,!yA<tQ!ycC!{o8Q2vO6!sa,!y#@!xw%!xo02yQ2{Q!xX'!xHG|Q24O3S32Q!x9C!wI/!#5-5!vH'!vC,!~~%!vH,L!#8p626!u}6PO5S33Q33O6!us;!u6-|O3f0!u+;S34i2@2n!yX%@f0O1!z4G!zq,!sTG!t[&1uQ1ZO3g00d<S35!s9$!#BF$!#Dv<7!s4$!#GS$3f7O2O1S36!#E,$f0!#Ew<37!#Dt6!#Ee0wQ1j!#Ax&38!sr<!#H856!s0$!t0'`!tw$g00;dS39!t2%g012ZS3:!t:$w!t&$iO1S3;O2S3<O1!t<<f6!s{%!sk&38S3=!sk'sO2S3>Q!s|$f7!u/$!te%!#Go<!#G@$<Q1rQ1hQ3;O2!#DU,!s7$!#G-$!sB%S3?O2Q3<!#D|0{!sM&!#Fq/20!#JI$3@!v_&A!#Fg-x!sY$S3BQ1rQ!sI+C!s{,!s:%3Q3AO2S3D!s{'2!wY/E!#FS226!sE+3S3FQ!#F73>!#6t$3G!sN/HQ2U!#?h+Q2VQ3HO1S3I!#5R<c!#4yNi!#;SUlQ!#;Y%!#;V$!vg$JO3Q2qQ2r!#;a&3K!#5B-!#<ba3;!#<b+3L!#6A\!#<2-!w&,MQ!#<,3!xo%N!#6c?!#;r$C!w|&O!#6_E;!#4PO!#;X'3BO1Q3CQ3DQ!ym+3FQ3!tw$H!xw<!#:rO3K!#:rY3L!#:r^3MQ3N!#:rH32Q!w'H!vU%3IQ34!#8e~!#8e%3?!~\$k!#4~$3Q!#8h$!#43%!#8h<8!#8h/8O2S3PO1!#80,{!#6/%Q!#VgOQ37!#8?1S3RQ1af7!#8B48Q!#8=&!#7:$!#6%%2!#8,>7!#8,+Q3=Q3Q!#7u%8!#7uDS3S!#7x-aQ!#;O&Q3>!uZ>!#9?%V!vE&Q1t!#TL$!s3$3PO2!va&9!tf&!sE':O!#dk$!wI%aQ1bf1!w#/26!w#&T!tK>S3U!uc-T!uc&<!#:ZE3!#f8'Q3UO2Q12Q3Uf<!wG%f1!ts&;O2S3VQ3!#=q$R!u#2Q24O1Q37O2S3W!tV+f!wu&f>!#9_%X!w=BY!t[0W!t[&Wf>!t[&0Q1rf=!ss&Z!#:Q'!s9%3Q1S!sC+[O2S3\Q3X!#:y-f?!#6D%]!u58!#a''S3^!vj,24Q3:f1!u0B_!u00^!u0&^fAO2O2S3`!vh%!tS$!#=#$S3a!#;]<!#F@2f!#;bC!#:<?!#QS$!}p$b!#;@1c!#;>`rg00VTS3dQ3b!sz+e!#;;af0!v@&f!z:&!wY$g!#Jd@!x>+!wi+!wX/!xI-h!s9$!s6%fE!yo&Ef4f9!#7S<!t,,!y04!yQ$!y1@iO3Q3`O2e!#;p1aO1S3j!#L/5!xpX!w<,g00UIS3k!x=Vo!v`-O2S3lQ2qQ3l!xH&Q!szXrg00UmS3m!so-!sX@3lQ3m!yf,!s$$!yZB!u,$!yA$0!#6J/!wZ'!uH&!y#$!xo11!xo%!yj/f0fEf9O2!x{X|!x{Bn!x{0!#=XL3ZQ!#4}-!#4p:3O2S3o!td-|!#4kFp!#4k/o!#4k%o!#4k&qO2f1Q3a!#o-&3!s+$1Q3f!s\+f0O2S3rQ12f0fB!s]%sO2!u[$0S3t!#5Am!zCY!yi0S3uQ2xO7S3!#^R'!s}[!#6L-!ti^!sj-u!{WG!#6301Q3rf1!{`03!#5W2!y0$w!wt&!~;$x!{_3!#6K+5fEQ1EO2S3yfEfBO3!{r;S3z!z>$!#6s+2g0149!}%+1O6S3{!|A-!z[3!#6>D|O3Q3q!#6>03jQ!s|B!}?C}!s|0!}?Ln0112<01020101!s@%i2A1l!sm$A!#8''VO1!#Ab<|!#Ab'~Q!#A&1~!}3&~!#A&,!~ZE|!#@L/40Q!#?v040!s|%40!~1&41!~143tQ!x:&!#;t-4!x=$[S4!s;,1S44O!#5[,40Q3iO3Q41!wi4!#361!#=s'!#75'!#3&+!#3#7!#AE\!#Of9c!#U>E!sa:e!saE!#3T,!#j{94O6O8!#AIJi2B4__p!v?%B!v,,3f!#UZ+3g!#Uf,1Q14f3O2f5!#A_1!~@2!s+$B!#Ak/3!#;j1!#3/&!#AV%Q!~f$4f9fBO6!~j;Q42Q!y15n!y10@!#;7m|!#;7&45Q!#:a045!{V&5!{V'6!{VA3O2Q4!s-$1O6S47!u9-5Q3|O3Q46!{D4!sM3}!sM0@!#3X^!#4B71!sh%A!#U55!|j,3S!x0&!#<z%8!x/&!sI+1!#6$+1SQ1xQ1sO2!#Ne%9!#P<J3xQ12f1f9!t&%!w\%!#V:6:f!#gC?2!#^m$S4!#g;O9!#Uw4:!#Uw/4!#C{,!#Uo4!u'&!u|-20!u|/:Q!#fnG!#ny%0f3!sr12!sr/;Q!#T-Nf4!zv$f4!#T+$Q35Q10f5!vK$!w&=>!#i@&!#kG9Lf?Q1MO2!w1&9!w1O=!w15>!w119!w1?=O2O2f!#j=+0!tn63G!#jL%!tdM<!td&!}0$9!#<S&!~z'!#\4$?!sJ+R!#Pa&g0037S4:f?Q1>Q!$B1%<O1S4!v7$<O2S4=!wc3f0Q2B!#3:$O2!#4/,!u;%!u&'!tq4>!#]h$4>O!#f8$e!#4$&aQ4!sB'?!xG+f0Q4=!vB'S4@!sS&4:Q4>Q4<O2Q!s:-f!s9%S4A!y/,4:f0!s<&B!sq-g015=!sV$!#<N08Q1?Q4;O2Q!$2k'!s4$!$2k$4<!$2k'4C!#9S%!$2'$!$2S$4;!$2S+!t6$1!$2J/!se,pB1!sC$FQ4Cf4Q2EO1S4D!#wJG!#lZTg015^S4EQ!#R#+?O2S4FQ1^!xU$!#ld1!#wyA0Q4<!#Gj$!#fp'!#x&%i2C!$0R$!#;J$C!#;P4i2D!sH%!#VO$D!sN%O3Q4>g016AS4Gf>O1O6Q4?Q4GQ4!s3%1aQ1gQ4>O2g017g!s3'O6!#8q6!#B++R!{m'3Q4:f=!wF$!#3i4!$?%1Lf@!~s/H!sd$A!#GK14IQ!#4%@@f8O2S4J!{_&!$Eb$!#3-%@!#f23LfA!tB/K!#3@>?O2O2!t+%LO3i2E2f!#A?$E!|&,!tU+?f7O2S4MO2S4N!{m&O!u15!vK,K!ue$!~J2S4P!u5$4L!#4\+!vT%`!t<$T!s/$OQ4IO2S4!#ic$7!s%g=!$Eg@!s$3S4RO1S4S!#62%7Q!s6%TO1S4UO2Q!s@%!#3`,!uF<4M!sS%!s]5!uj1BQ4P!sH'!sR,!s~-4H!#7'0!sc/:!s5/fAf9!sp5!vhl!s%=4T!vwE!s$CS4VO2S4W!#9I,Q4:f@Q!s>%X!ye01!u]6!{~$A!{~/f0!{k?@!{k$9!#?T$g00:jS4Y!vv64J!wb4!t`$Z!#FX%SO2S4[!sE%2V!#55&U!#e<$4\O1S4]!x%'!t'%W!s`/^Q1TQ39Q4Ug00<AS4_Q4^!st$O2Q4:!s3,O!#ex%g00<^S4`!s@'!#9N&UO2S4a!#Hv,!y;:Bf:!z,6!uI$b!tg/c!sy&d!t1%4d!tV&!tT+=ES4eQ!sN&!sI$U!#JQ%!#]Q$!s7$!tT;Cf;!tT;g!tT/h!tT&iO!#K;$i!#Cz$!tT-lS4jQ!sN&Q4\!wG'_!tF9Df<!tF;k!tF/l!uL&3!w=->RS4mQ!sA'!t9,!uY:Ef=!t9;n!t9/o!sE&o!t9'Q4_Q!s<'!t->Ff>!t-;p!t-,!sm,Y!sd0Gf?!sd;q!{--V!{-&rO1S4s!#414fHf@!sn4S4t!{<'V!uC$t!t$$O!{7%!s3'!ue'S4uQ4`!s>'S4v!{8'!s4$w!{81!tH-IfA!tH6x!s^&y!zR&y!t<&!t:'zQ4eQ!sL+{!sJ$V!zv&|!zv'V!t:3JfB!t:6}!sl&!#\F%4~!z[0S50Q4jQ!sL'51Q4r!z\-!t+-KfC!t+55!wU%!zA-S53Q4mQ!s?&S54!sw-!t}1LfD!sw65!sw%55!sw,6Q4_Q!s?&S57!sq6MfEO!y>958!ym'!sO$NfF!sO/S59Q!#5O0fOfG!tZ+:!y7'U!tP$:!sZ$O!y7$!s3+!tu,;Q4`!s>'S5<Q!#5>6fPfH!t,+=!sQ&>!xt%5>!sy&!sw'?Q4eQ!sL+@Q!#4a6fQfI!sw+A!sQ&B!xY%5B!xY2CQ4jQ!sL+D!#474fRfJ!st+E!vj%!xI/F!xI$!s?%S5G!#3e4fSfK!sg+H!sg%5H!sg,I!vg$!s?%S5J!sa0TfL!wb1K!#RZ$2BQ2CQ!$Uk$!wG'aeS5LO1!#X6&5f0!sA&f=!sV1!~0&weS5M!sV%!#Sn$8O2S5NQ15f8!sK&fEQ!sy'!sI%@O2S5OQ15f@!tF'!#o&:!s%;!$Rt&AeS5P!$Hm&!$R,$\!s%:]O1O1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO2S5X!sw05!{T$Y!s:1!wM$ZQ!$S=$O3!$JB'g00G5!s-&^!wK$UO2!sM$S5[!$Je3!u#'5WO1S5\O2S5]O3S5^!sP35XO3S5_!s=&5Y!sp95TO2S5`O3!sN'Z!s?'QO2O3S5!t|&!u$%b!w?%XQ2HQ!vb+!t2+!tI,YO3S5b!s=4Z!$Lq%!uu0Q!u[+5]!s/'!vl2!z?$c!sC'!u1+R!tp%d!tn4!$Mr&O3!#R0+!$W$+!s+'e!{8$O2f4!s2&9O2O4S5ef2!sI07O2S5ff9!$W@+!$WN$!sr46O2S5g!sO/f3!sG0!{N$h!sp1O4!#j\C!$AvmoQ!yv&S5i!#T,1S5j!#jN+!$BcCg00TfS5!$-O-!$uV%2S5lQ2nO3!t<'!{^$mO3S5!$B5$!se'CS5!sG$5i!sh'HO2S5pO3!s6'BO2S5qO3!tr'8!#mDC!vIt!~#$r!vI4s!vII!v>%5qQ5m!#X=%l!s7$!un%r!u^'@Q1A!vX%t!us,:O2S5u!usN!#{593u!$'fAbQ3dQ5i!$'f'S5v!w-Z!yXP!v;'uQ2rO3!v@9!y0+OO2S5wO3Q3b!v0e!#~?Fn!$/BG2nQ3mQ5l!vZ-x!tc[!#tQ8;O6!yyBlQ3dQ!#_N$!#_C%CO1!vC+S5yO7!zkO3b!wQ$S5zQ2q!wj'!t8'!w]%2!zw/!~Q&{!#6l$n!wd-!s$,!#v]@i2F4__x!#\>$Fi2G4__x!#Wq$Gi2H4__x!sP%Hi2I4__x5!s4$Ii2J4__x!$HI$Ji2K4__x7!s4$Ki2L4__x8!s4$Li2M4__x!#wo$M!s+$:!#>kA4\!#bG'S5|!#Ek/2f4!#AQ&!#Eh&f9O2S5}f7!#EY+Q4r!sh-~!#Lv'f8!#5h$60!#L_'f9O2f6!sa-1!%,U'!#@z&!tQ28!#Nl,1TQ5}f4!se22!$[=%Q12f7f5!sk$11f>Q15f6Q!%,d&!tb'6!sq&!$Z0$Q39!#Bt%!#X=&!t#%!s+D!#zq&F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!$-c+!u$$\O2f8f?f7fFf>fTf[f\fEf=fDf4fKfOfYO@!#ft&N7__sat1!#fu$Ni2O!s7&!#fd$O!s='P2H!#gP$Pi2Q2H!sU%Qi2R3H1!s?%Ri2S2r!#fG$Si2T2q!s2%Ti2U3H1!zk%Ui2V3H1!z~%Vi2W3H1!sM%W!sk'X2H9!s2$Xi2Y2r!t'%Yi2Z2q!s2%Zi2[2H8!s2$[i2\2H!#hp$\i2]2H!#i&$]!tn'^2H!u@%^!s+$=i2_1q!s1$_i2`2H!te%`i2a2H!td%ai2b2H!tc%b!s+$Pi2c1H!s1$c!#T8/!#\m&!xe-!#gG0!$Gh-!#g5=O3e!#O6'Q4ZQ4:f?!#I^'!{M$1!t7&!#]h34X!sJ+2!#OA/6!{\+4:!s3,!|f,`!s;'!#O;7Q4bQ4:fA!tT1!#^+%64!#OD$64!s|&!sz'eQ!sI&!#O>7Q4gQ4:fB!sz15!sz&6!#OG$66!#OG/Q4jQ!sI&!#\R6kQ4:fC!sw17!sT%!#OJ+Q4mQ!s<'!#\'5nQ4:fD!sj18!sT%68!#[a-!s<'!sd0pQ4:fE!sd/!sK,qQ4uQ4vQ4zQ4{Q50Q51Q53Q54Q56Q!#UK$!#Tz$59Q5;Q5<Q5?Q5@Q5CQ5DQ5FQ5GQ5IQ!#Pb$5K!sz$YfT!#VL$!#[[&fUQ!#[9,fU!tY+:!s2+!xc-!s:&Q!#Z}0fV!#C%$69!xG&9!s`&!xG+!sH&Q!#ZI0fW!s^&:!x'&:!x'3!sH&!#Yx-fX!s9%!wg0!s;'!#YO,fY!s9$fY!wJ-!s:&!sG&Z!s3'f5Q!#Ri&!#SA'!#R_$=!#R_'!#Rx'!#SZ$E!sX+!#Rn'!sX%M!#S91H!v1$fH!|\'!#S6R!s%%!#OS1!#Q?42\Q5\O1S6;O1S6<O2S6=O3S6>!#O&/6;O2S6?!#OP3c!#Ow'!#Oy7!t4+6<O1O2S6@!s?&!t,,!t_'6?O3S6A!t04b!t9,!#R'-!#R/=6=!s/'!st+!#Sd4c!#R&,!u19!tg+@!#Sd'!t$,!v$+!#RI&5YQ!#R$+O!#R+M!#Qf,5ff;!#Py%;O2!#Q^55g!sG+:O2!#QV,5hf;!#QLg!#M0K{!#L}<7Q1eO1O2O3Q5w!#Odd!#K\J!#QU,!#KF3@Q1G!ta't!taf!#PNPt!#PN:5pO3Q!#P3O!#OB~!#OB65w!#OB<5q!#O7R!#Mt\!#UAD1JO2Q3mQ5{!#OaG5{Q3m!sa'K!$s&'!#N'-!#Off=O6Q!#O%M!#Ns<3lQ!#Nc@!$FFIF!#NW$!#NO$!#NG$!#N?$!#N7$!#N/$!#N#$i2d5__x1!$3\$di2e!s5$!%2z$e!#NEG!s%%!#MU&f3!#MJ+;O2S6B!#MM/!#M;13f5O!#Nf2!s\$C!#LC-Q!#NZ-:!sU+6B!#O3/!#<C'3!#<C$!#is'!tB29!#{q+1TQ6Cf5!sk15NQ12f8!$=y&!s|%J!$mu$2f8!y`%2Q11fB!#>3$!#Nh/60!#Hz%9Q3!$>6'f:O2O2f;!#NfM!#Nrfd!s+$e!#N~1dO2f9f@fGf?fNf8fFf\fcfdfMf>fEfLf4fSfWf`faO!$6D$5i2f!#Nu$2!#M9$fi2g!#O-%!#Mb$g!s=%!#L=$!s+$Q!s+$Ri2h3H!#Od%hi2i2r!zq%ii2j2q!s2%ji2k3H1!#N0$ki2l3H1!#N1$li2m3H1!#N2$m!sk'n3H!#PM%n!s+$S!s+$!{w%U!s+$V!s+$!#OY%!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!#O5%!s+$!#O/%!s+$_!s+$`!s+$a!s+$!#Np%!s+$!#Nk0!#MZ'!#Nk;|!#NkJ!$9q74Ng00[7S6DQ4M!$:Y$]Q1_Q4QO2Q6DQ4Q!$:n&4N!$AH$4GQ4NO1O6f1f0O6i2o2H!wi%o!s+$E!tj'=!$DA%!$Gj&3[!$Gc?f1O6i2p2Rg!~|$pi2q2H!s2%q!t9$2n20!sX%1012!sa&!tA$qi2r1!yC%rQ38f0!$R8%cQ1q!s3/!vv%!$;D65!s4$!${_&5!$z,$[O!$L`7p!$DR54!$H'/mf6f5f4O!$D[$!%Vt'o!sU&!$TM%2O1g018JS6EQ1o!$CP%16Q1fO1S6FO2S6G!$C[+6FO!%OH'>Q1?!s7$S6H!#yK'6I!s/'J!$Ci/6F!$Ci2S6K!$Cl/!sk,!~0$1S6L!$o154DQ6IQ1!$ffm!#hlH!#<U%P!#<U,S6M!#;Z'!#>3Ug01:;Q10!#dh0fO1O3S6NO2S6OQ3m!#@@%3bQ3JO3S6P!#>YG6PQ3dQ6N!tz+!$oVG!#Oh+!%cl$S6Q!#8o$g01:^Q6HO1S6RQ1Tf1!%4g$6!~m$5Q6S!x+$!$f{0f0Q26f7O2S6!tE%!$F\;!s+$!$FR&2O6!zk-Y!zk4Q6EQ1YQ6GQ6JQ6KQ!y<s!xCaQ!w{22pO3S6U!w{IU!w{V!wi'Q!w_+XO2S6V!w_&V!w_6Q!wVSi2s2R!%Uw$si2t2H!#Ap$ti2u2Hp!s2$ui2v2Ht!s2$v!s+$>i2w2!%ND%wi2x1!sC%xo").
Qed.

Lemma fmt_fp_cnt_res : forall k v i e i' e',
  fmt_fp_cnt k v (i, e) = Some (i', e') -> (e <= e' <= e + Z.of_nat k)%Z.
Proof.
  induction k as [|k IH]; intros v i e i' e' H; [discriminate H|].
  rewrite fmt_fp_cnt_step in H. destruct (i <=? v).
  - apply IH in H. rewrite Nat2Z.inj_succ. lia.
  - injection H as <- <-. lia.
Qed.
