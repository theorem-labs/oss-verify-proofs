(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/simdjson/fuzz_dump/proofs/lib/AS/AsanIMemset.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import SumsLib Sums_code.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AsanIMemset () := KReplay.lz_vm "#$h{C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only2AS7SumsLib7code_atK47Corelib7Numbers7BinNums1Z01!tEl;AsanIMemset=im!s-$_wordsI!tO+4Init5Logic3and00!sA82eq!s@49Datatypes6option00I45stdpp9bitvector;definitions2bv00!uq>N02!sD=8positive!sKI3C4ELinuxProcessSemantics?!s<2>Riscv!sE+:fetch!vC$!wMl5Hoare3at_K!v`C!xjm9Sums_code7W_649e4C56Stdlib6ZArith6BinInt1Z3add!zP@2!td}8!t%}c!t%|f0!t%}4!t%}!w2}f!w2|a0!w2|a0!w2|a0!w2|a0!w2}1!w2}1!w2}1!w2}1!w2}2!w2}2!w2}2!w2}2!w2}3!w2}3!w2}3!w2}3!w2}4!#Do84True00!#Bt:5Riscv7Prelude5bvmap!#CmF!#Afl!#C'$6ret_ok!s|l8PropExec4getrK!#GEC1K!v[=1C!se@7Z_to_bv!#I69x00I!uLk6CatSim6msteps!#=8m!vM,mkst!s}l!#Lv->asanreflect_fx!t2l7CatExec6wbytesC!wL+5Lists7ListDef6repea!uQy6cbyte_!#I^;6to_n!tJn!|A%:regs!sM%C4!tH&!uj%4List2In!ucx<!#R-&clob!z?u9u64_range!vm<2le!}HA;bv_unsigned!sl>t!#NW<pow!v[x=align15!uX&!t1w7!t1&!t'l<RefMemcpyLib:runs_trans!}xmS!#ZC$5msetkK!#6E:1!z'u6regupd!#6Euv_orK!#[2;1K!#8`y2!#[q;4bool!#>FJ6bv_eqb!|tA4BvWf!wZvv_addi!xu:q!#=@3!#Zj42!tcu7step_or!#]sY8is_ecall!thl!#D+,D!#\T%!vO78eq_ind_r!}cneqExec<!v0$andi!#e,/!z482!um}8!z?yndi!{cA9bv_!#9W%!w>76!w>%I!#`k>0!s`<sym!tLAC!#EI%_!#;/-!#9Cv9u_!#9E&!#;r:>pow_pos_nonneg!sN<:pow!sJ&!yE=list02I!#@]&9micromega:ZM!s1';!t#%!uY$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@!wV7!sD,!t$75Tauto8GFormula08I!voC7!sQ'0C!su;5eK!|a0!u^3uni!t\?4kind!w:8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!wm8!sp2!z1=!v>%!uvG!t5F3!u#I5!spE7!x^<8B!t_&!sH6!|5-CZ!sT$Checker_sound!#:-A1!sxA=!sx0!sR6!{c&4fin!#Dju9getr_same!#95=N00!#8q@5bv_eq!#W:75False!#9v99!sC$_in!#:w83not!#F;z!#\Br7at_addi!wiu:!wi$other!wj=!#^k+0!uOr>!#UP+_upd!#GQ8or!#J+3!s@,0!sZ<!wKs?!tz-refl!#Xs<eq_dec!u%26Specif7sum!#L/%!#Njtbtgt!s}u;step_beq_tk!#F~|c!v-vc_eq!#Xi<eqb!x2?b_eq!#8kH!z$m7StepTac6u_Z2bv!#@[?1!#Lxs!#7V$zero!xU{!#yqn!u+'6v_jal!#O~zjalr_x0!v/|40!#L]w;!#`,&n16!{K=modulo!tOx5cpat!#go<3mul!#?v59SatDivModCZ_mod!#M}%!#NP&!#51}f!#dr<7eqb_n!~k8!#EG27!zDt!tp%add_!#k=m!zC31!#:'u5v_ad!#E'l!#e1&8v!v's!~N1slli!w1~!$-Dn!#[--slli!w2t:!s~%_mul!t&t!#vC{!u2'!#cn%!x:~a18C3!#L$$7tactics<f_equal_help!#PAD5!|,wor_shl!#@HC!#[?%5!sOK7!ve}cK!#Q|?!#\,/3!tU|2!#={|!$5exD!$5eq!#Tf+!#9j&i!u,}!#Ieu!#8i$i_!#Q[r4at!szt@!#P[,!#yzp!#Qc4mono!#@k<div_mo!$#D<3div!#C0Bdiv!#C00!#3[J4!#5z=3Pol!#gT-!#n753I!#he?0!#Fx<of_na!$%m=sub!uk6;ZifyClasses;rew_iff_rev!#Fe=ax!snB5mkrel!#uJ8!t,%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!so?@!v{%_!$2J$!#T1>8max_spec!#H%E6!#<=D4C:!|Sj!$,]/IMEMSET7al_loop!uD34Znat5Nat2Z9is!#Kqr!#Xv2f!#:D{!$UOy!t%%8!wa~ET7b!wa&!t3h5WorldDTgt_!s^-_asan1M?loaded_segment!#7^l!uN/B!sS$!$9U&entry!#E@&9decidableEbool_!s5$e_eq_true_1!sN'4base:!sD&rel!s>'!$,1%=!s,%_!#c1$!#~`D!sN&!tS4;!tS-".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition imemset_words : list (bv 32) :=
  [W_649e4; W_649e8; W_649ec; W_649f0; W_649f4; W_649f8; W_649fc; W_64a00;
   W_64a04; W_64a08; W_64a0c; W_64a10; W_64a14; W_64a18; W_64a1c; W_64a20;
   W_64a24; W_64a28; W_64a2c; W_64a30; W_64a34; W_64a38; W_64a3c; W_64a40].

Definition imemset_clob : list reg := [11; 12; 13].

Definition align15 (n : Z) (s : word) : Z := Z.land (Z.lor n (bv_unsigned s)) 15.

Lemma land15_range : forall x, (0 <= x)%Z -> (0 <= Z.land x 15 < 16)%Z.
Proof.
  intros x Hx. change 15%Z with (Z.ones 4). rewrite Z.land_ones by lia.
  apply Z.mod_pos_bound. lia.
Qed.

Lemma align15_range : forall n s, (0 <= n)%Z -> (0 <= align15 n s < 16)%Z.
Proof.
  intros n s Hn. unfold align15. apply land15_range. apply Z.lor_nonneg. pose proof (u64_range s). lia.
Qed.

Lemma u_align15 : forall n (s : word), (0 <= n < 2 ^ 64)%Z ->
  bv_unsigned (v_andi (v_or (Z_to_bv 64 n) s) 15) = align15 n s.
Proof.
  intros n s Hn. pose proof (u64_range s) as Hs.
  pose proof (Z_lor_range n (bv_unsigned s) Hn Hs) as Hl.
  unfold v_andi, v_or, align15. rewrite (u_Z2bv n) by lia.
  rewrite (u_Z2bv (Z.lor n (bv_unsigned s))) by lia.
  change (bv_wrap 64 15) with 15%Z.
  pose proof (land15_range (Z.lor n (bv_unsigned s)) ltac:(lia)).
  apply u_Z2bv; lia.
Qed.

Lemma align15_n16 : forall n s, (0 <= n)%Z -> align15 n s = 0%Z -> (n mod 16 = 0)%Z.
Proof.
  intros n s Hn H. unfold align15 in H. pose proof (u64_range s).
  rewrite Z.land_lor_distr_l in H. apply Z.lor_eq_0_iff in H as [H _].
  change 15%Z with (Z.ones 4) in H. rewrite Z.land_ones in H by lia. exact H.
Qed.

Definition cbyte_ (c : word) : byte := Z_to_bv 8 (bv_unsigned c).
Definition cpat_ (c : word) : word := Z_to_bv 64 (bv_unsigned c * M8).

Lemma cpat_bytes : forall c : word, (bv_unsigned c < 256)%Z ->
  word_to_le_bytes 8 (cpat_ c) = repeat (cbyte_ c) 8.
Proof. intros c Hc. pose proof (u64_range c). apply rep8_bytes. lia. Qed.

Section IMEMSET.
  Variable segs : list Segment.
  Variable base : word.
  Variable mem0 : word -> option byte.
  Variables s c : word.
  Variable n : Z.
  Variable rom : word -> option byte.
  Hypothesis HCODE : code_at segs base 0 imemset_words.
  Hypothesis Hn : (0 <= n)%Z.
  Hypothesis Hnw : (bv_unsigned s + n < 2 ^ 64)%Z.
  Hypothesis Hok : store_ok segs mem0 s (Z.to_nat n) = true.

  Hypothesis HC256 : align15 n s = 0%Z -> n <> 0%Z -> (bv_unsigned c < 256)%Z.

  #[local] Abbreviation cbyte := (cbyte_ c).
  #[local] Abbreviation cpat := (cpat_ c).
  #[local] Abbreviation MS := (msetk mem0 s (cbyte_ c)).
  #[local] Abbreviation CL := (fun r => In r imemset_clob).

  Ltac get_code :=
    let HC := fresh "HC" in
    pose proof HCODE as HC; cbn [code_at imemset_words Z.add Pos.add Pos.succ] in HC;
    destruct HC as (C0 & C4 & C8 & C12 & C16 & C20 & C24 & C28 & C32 & C36 & C40 & C44 & C48 & C52 & C56 & C60 & C64 & C68 & C72 & C76 & C80 & C84 & C88 & C92 & _).

  Ltac msb F D kk :=
    chain_step; [reflexivity
      | eapply MmapSim.step_sb_at with (a := at_ s kk) (v := c) (b := cbyte);
        [exact F | reflexivity | exact D
        | gres; rwH; imm_norm; rewrite ?at_addi; first [reflexivity | f_equal; lia]
        | gres; rwH; reflexivity | reflexivity
        | apply (wr_s segs mem0 s n cbyte Hn Hnw Hok); cbn; lia ]
      | step_simpl];
    rewrite (msetk_extend1 mem0 s cbyte kk) by lia; vn.

  Ltac msd F D kk :=
    chain_step; [reflexivity
      | eapply step_sd_at with (a := at_ s kk) (v := cpat);
        [exact F | reflexivity | exact D
        | gres; rwH; imm_norm; rewrite ?at_addi; first [reflexivity | f_equal; lia]
        | gres; rwH; reflexivity
        | apply (wr_s segs mem0 s n cbyte Hn Hnw Hok); cbn; lia ]
      | step_simpl];
    rewrite (cpat_bytes c) by lia;
    rewrite (msetk_extend mem0 s cbyte kk 8) by lia; change (Z.of_nat 8) with 8%Z; zlit_at; vn.

  Lemma bl_loop : forall (i : nat) regs (ret : word) k,
    ret_ok ret -> getr regs 1 = ret ->
    getr regs 11 = c -> getr regs 13 = at_ s k -> getr regs 12 = at_ s n ->
    (0 <= k < n)%Z -> Z.of_nat i = (n - 1 - k)%Z ->
    exists regs',
      msteps segs (mkst regs (at_ base 24) (MS k) rom) (mkst regs' ret (MS n) rom)
      /\ regs_agree CL regs regs'.
  Proof.
    get_code. pose proof (u64_range s) as Hs.
    induction i as [|i IH]; intros regs ret k Hret H1 H11 H13 H12 Hk Hi.
    - eexists. split.
      + msb C24 D_649fc k.
        an C28 D_64a00.
        ab_ft C32 D_64a04 ltac:(condz).
        an C36 D_64a08.
        aret C92 D_64a40 ret.
        replace (k + 1)%Z with n by lia. apply mst_refl.
      + unfold imemset_clob. solve_regs_agree.
    - eapply (runs_trans segs _ (fun r => mkst r (at_ base 24) (MS (k + 1)) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = c /\ getr r 13 = at_ s (k + 1)
                         /\ getr r 12 = at_ s n /\ regs_agree CL regs r)).
      + eexists. split.
        * msb C24 D_649fc k.
          an C28 D_64a00.
          ab_tk C32 D_64a04 ltac:(condz).
          apply mst_refl.
        * post. unfold imemset_clob. solve_regs_agree.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & AG).
        destruct (IH r1 ret (k + 1)%Z Hret R1 R11 R13 R12 ltac:(lia) ltac:(lia)) as (r2 & RUN & AG2).
        exists r2. split; [exact RUN | eapply regs_agree_trans; eassumption].
  Qed.

  Lemma al_loop : forall (i : nat) regs (ret : word) k,
    ret_ok ret -> getr regs 1 = ret ->
    getr regs 11 = cpat -> getr regs 13 = at_ s k -> getr regs 12 = at_ s n ->
    (0 <= k)%Z -> (k + 16 <= n)%Z -> (Z.of_nat i * 16 = n - k - 16)%Z ->
    (bv_unsigned c < 256)%Z ->
    exists regs',
      msteps segs (mkst regs (at_ base 76) (MS k) rom) (mkst regs' ret (MS n) rom)
      /\ regs_agree CL regs regs'.
  Proof.
    get_code. pose proof (u64_range s) as Hs. pose proof (u64_range c) as Hc.
    induction i as [|i IH]; intros regs ret k Hret H1 H11 H13 H12 Hk Hk16 Hi Hc256.
    - eexists. split.
      + msd C76 D_64a30 k.
        msd C80 D_64a34 (k + 8)%Z.
        an C84 D_64a38.
        ab_ft C88 D_64a3c ltac:(condz).
        aret C92 D_64a40 ret.
        replace (k + 8 + 8)%Z with n by lia. apply mst_refl.
      + unfold imemset_clob. solve_regs_agree.
    - eapply (runs_trans segs _ (fun r => mkst r (at_ base 76) (MS (k + 16)) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = cpat /\ getr r 13 = at_ s (k + 16)
                         /\ getr r 12 = at_ s n /\ regs_agree CL regs r)).
      + eexists. split.
        * msd C76 D_64a30 k.
          msd C80 D_64a34 (k + 8)%Z.
          an C84 D_64a38.
          ab_tk C88 D_64a3c ltac:(condz).
          replace (k + 8 + 8)%Z with (k + 16)%Z by lia. apply mst_refl.
        * post. unfold imemset_clob. solve_regs_agree.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & AG).
        destruct (IH r1 ret (k + 16)%Z Hret R1 R11 R13 R12 ltac:(lia) ltac:(lia) ltac:(lia) Hc256) as (r2 & RUN & AG2).
        exists r2. split; [exact RUN | eapply regs_agree_trans; eassumption].
  Qed.

  Theorem imemset_run : forall regs (ret : word),
    ret_ok ret -> getr regs 1 = ret ->
    getr regs 10 = s -> getr regs 11 = c -> getr regs 12 = Z_to_bv 64 n ->
    exists regs',
      msteps segs (mkst regs (at_ base 0) mem0 rom)
                  (mkst regs' ret (wbytes mem0 s (repeat (cbyte_ c) (Z.to_nat n))) rom)
      /\ regs_agree CL regs regs'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AsanIMemset ()) [] "#,Wgp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3p,5HCODEg0000p,4segsp,4baseg001IS10g001gO4g003JS11g003eS12g004?S13g004aS14g005DS15g005bS16Q!s%-g006GS17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g006lS1?!t\&g007nS1@!td&Q10O2S1AO2g009AS1BQ1=g009cS1CO2O3S1DQ11Q12Q1>Q!sl+Q!sg+g00;>S1EQ!uP$;[S1FQ!ta%GO2S1HO2S1IO2Q!t#'<9S1J!t#%K!t#@Q1EQ1HQ!sm%LO2!sj-=TS1M!sj%N!sjEL!sj&O!sj0>oS1P!sj%Q!sjEO!sj&R!sj0@JS1S!sj%T!sjER!sj&UO2S1V!sm-AeS1W!sm%X!smEU!sm&YO2S1Z!sm-C@!sj%[!sjEY!sj&\!uE0D[!sg%]!sgE\!sg&^!sg0F6!sg%_!sgE^!sg&`!sg0GQ!sg%a!sgE`!sg&b!sg0HlS1c!sj%d!sjEb!sj&e!sj0JGS1f!sj%g!sjEe!sj&h!sj0KbS1i!sj%j!sjEh!sj&k!sj0M=S1l!sj%m!sjEk!sj&n!sj0NXS1o!sj%p!sjEn!sj&q!sj0P3S1r!sj%s!sjEq!sj&t!sj0QNS1u!sj%v!sjEt!sj&w!sj0RiS1x!sj%y!sjEw!sj&zO2S1{!sm-TDS1|!sm%}!smEz!sm&~O2S20!sm-U_!sj$21!sjE~!sj%22!uE0W:!sg%3!sgD22!sg&4!sg0XU!sg%5!sgE4!sg&6!sg0Z0!sg%7!sgE6!sg$!sd0[KS28!sg%9g00\fS2:O2S2;O2S2<O2S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2EO2S2FO2S2!ts$HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2Qg00]BQ15g00]nS2RQ16Q!#;`%2SO1S2TQ14Q15!s>$;O1S2UO1S2VO1S2WO2S2XQ2Wg00^SS2Yf0O!v$$!s8$_iS2Zf2g00a@S2[Q2TQ1F!t&$g00acS2\O3S2]O2f1O3S2^!s_%Q2Zf3Q!sU,6Q!tU%_O1S2`Q!s[%aO2p,1sO3S2b!s],4!s],2R!s]&cO1S2d!s]&eO2S2fp,1cO3S2g!s`,5!t?016Q2R!u{+hO1S2iO1S2j!sm&kO2S2lg00b?S2mQ2Vp,1nO2S2nO3S2og00beS2pQ2XQ2XQ11g00c?S2q!y1&g00dXS2rg00eoS2sf7Q1Ap,4mem0p,3romO5Q2rQ2sf0f6g00gS!sD+1sg00hk!wY'9O1S2t!vo$iJS2u!uQ$1g00jfS2v!te$1O3O3!s}'O3g00kFS2wQ14Q2TO1S2xg00l`S2yQ2xf0g00m7O3i201rpB0120S2zf7f0O3O2i215regs'!s@$1O2pB1000!s+;i223retpB1122i234regs!s4$3S2{f0Q1DQ2!#>{$KQ2PQ!s:%!s1$11Q1NQ2O!s:&!s1$11Q1QQ2N!s:&!s1$11Q1TQ2M!s:&!s1$11Q1XQ2L!s:&!s1$11Q1[Q2K!s:&!s1$11Q1]Q2J!s:&!s1$11Q1_Q2I!s:&!s1$11Q1aQ2H!s:&!s1$11Q1dQ2G!s:&!s1$11Q1gQ2F!s:&!s1$11Q1jQ2E!s:&!s1$11Q1mQ2D!s:&!s1$11Q1pQ2C!s:&!s1$11Q1sQ2B!s:&!s1$11Q1vQ2A!s:&!s1$11Q1yQ2@!s:&!s1$11Q1}Q2?!s:&!s1$11Q21Q2>!s:%!s1%11Q23Q2=!s:&!s1$11Q25Q2<!s:&!s1$11Q27Q2;!s:&!s1$11Q29Q2:!s:&!s1%X!|`$!~g%2^Q2bQ2gQ!{z$nYS2|!}l$1!{z$105S2}Q10g010QS2~!|W%sO2S30O2g011;S31Q30g011WS32!}U'!}O%33!~G$UO1S34O2S35O2S36O2Q!t5$c!t5$Q!t0$Q!t''cO2S37O2Q31Q37Q!sY%8!t;$24p,1np,1sp,2HnO3!sd+g013W!sC'O2S39O2S3:!sj$9!tb$:O1S3;O2S3<!sr$54S3=!#8W&!~$%9Q1Ag016US3>!~+-Q!}j'Q10O4S3?!}`'S3@!vk$!~e%!#9D-F!~U%3AO2S3BQ!sY/C!}h%!#3|$!#54+0Q2]O2S3Df9O3!s@3!#6I'!s?3eO2S3E!#6'%3F!sE3kO2S3GQ2n!s`5!#7'-hO1S3HO1S3I!#6<$3JO2S3KQ2mQ2VQ!vj%LO3Q2wQ2zf:!#3o$!s$'S3M!uI,!#5i&9Q3>!um$!v]-p,1nO4S3N!v''i242r2!sc$4!t&&9!wb$7lS3O!#7A'Q!#7<'!t,&:Q1A!vr-Q3CO3Q3MO2i252r1!sw$5g018FS3PQ3Pf9Q3Jg019_S3QQ2!y:+RO3S3SQ3JQ3LO3S3Tg01;6S3U!t@-3@!tC%Q3TQ!x82V!vt1Q3T!x2&Wf8O3S3X!sD4aO2S3Y!#;\%3Z!sF4!x=$[!x='\!sF4!x>$]!x>$S3^!sE3!w|%_!uC&`!vp'Q3TO3S3!tJ$bO2S3!|o$dO2S3e!w4$;QS3f!uf3g01<jS3gQ2Xg01=JQ2T!yK&!y;$g01>7S3h!s7%O2dO3S3i!ym'0Q2\Q!sC%10!sC&jO3S3kf9!wV&iQ3QQ2Zf9!sZ&2j!sZ,2j!sZ&lO2!sJ0`!sJ-`!sJ&m!zD$3n010!s#$20001g01>ZS3nQ1A!#DD$3o!yG0Vg01@3S3pQ13Q2WO1g01@MS3q!s3$O2S3rg01@oQ2s!v7&!~{$!sj+Q1C!u9$lQ3mp+01XQ3pQ3gg01BIS3sQ1CO1!vz$CIO=g01DdS3t!wp$n!s+$!{71Q3Pf:!zE$Qf0Q2Zf:!yA$O2O3Q!u/1!sU'!sX,!{&$u!{&,v!zd3wO3i261b!{|$6Q!tU$!}M%!tV?Q2nf0!tO63wO3!sp/Q1I!so8uf0!s];f!sQ2S!#67-!wr$x!ui9S!w9$LO3Q3nQ3x!sS&y!ud0zQ3VQ!x'$EB!x',!sb$!s|,Q1J!sq$!zn$15Q2iO1S3{!#5e&R!#E0,3|O1S3}O1S3~!z;&3{Q3~!z;$Q3Lp+01T!xk+F`S40O2S41g01G@Q41!vD&3R!vJ$!#HC$1H[S42f0g01J4S43Q3{Q2[!s~%Q2\!#6Z$!u_$!vQ%g01J\S44g01K8S45!#;p$Q42Q3R!tY$S46O2S47Q45!~o&46!#7b$!x2%i271z!sr$7g01KV!wx$m!sj$7O2Q46g01L2!s6$6O2O4Q39g01Ld!#<>&g01NCS48Q33Q34O2S49Q31Q10Q33O2S4:!#=X%34!#=L$10!#=L$4;!#E@-S4<!sN'!s\$=Q2:g01NkS4>!t$%f1!ui$000i282Ha!u%$8S4?Q!sS$!sd'5!#FR,!sF$@p-0p-0Q45!s%%g01OOS4Ag01OoS4Bg01P[S4Cg01QGS4D!sI%R0S4E!s1&YS4FQ!s%$g01S8S4G!xl$4HO1S4IO2S4JQ!s^$Q!sY$Q4HO2S4K!s4'GO2S4LO3O3g01SWS4M!~[$TCS4NQ4BO1O3S4Og01TcS4P!s8$g01UCS4Q!tO%UaS4RQ45f2O2S4Sf1Q!s5%!vG$TO4S4Ug01V?S4VQ45!sd$V]S4Wg01WAS4X!s;'WlS4Yg01XKS4ZQ4Zg01XkS4[g01YKS4\Q!sQ&Q4YQ!sG$Q!sB%oS4]!sB:ZSS4^!tt%[>S4_!y{$!{K$`g01[aS4ag01\HS4bQ45!|I+2S4cO4g01\kS4dO7S4eg01]KS4f!t77f5O6S4gO7S4hQ3qQ4ZO1Q4W!sQ7Q!u=9Q!u89Q!u3$Q4`Q4aQ!tq%!#Eu&2S4iO4Q!tl%jQ!tg:6O6S4kO7S4l!tgD!tP>g01]oS4m!t[$i!tX'7O2S4n!yM$^RS4og01_9S4p!sL$!w1$!|:%qQ2VO3S4r!t~+s!t[_!v,'n!su+t!su,!v|:t!sxBnQ4oQ!to-uO7O8!s$%S4vg01_!t#-[O2S4wg01`>f0f2!#6?'a0S4xO2Q12!s6&Pf0f2O2Q4xO3dg01b<!z>%f1O3O4S4yi294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!#DR$<i2=4__x!#EY$=i2>4__x!#6t$>i2?4__p!sP%?i2@4__p!sP%!#3v2!#KL'!}u%zf3O2Q11Q4zf5!#5h%Ef3!u>$35O2!sR&!xG${!sb,4O2S4|Q31f4!sM$!#Th?12<!s+$=!s+$>!s+$?!s+$@f0Q36Q3<Q39Q30p,1nf3f5p,3Hnw!#MM$9i2A7__arith!v5$Ai2B8__sat257!s8$Bi2C!s8'8!s8$CO3O6Q2ZQ3SQ3JO2g01b[S4}f9!#?n$Q12Q2xQ3J!#D3-O3S4~O3S50g01d7S51Q14!#\o$4f1O!#b6'4f2O1f1f0O3Q12Q45Q2~!vP&!s/$1O2O3!#9=%52!sI,2f1!sI%2!#@<%!ss%3O1!sA$3S5!s\&Q5!t#-4!wg$!s/$2!t#,g01dUf2!tT%f1n20!#E%&12!s-%0i2D2b!xr%Di2E2b!y4%Ei2F1n!s1$FS54Q!u\452!wa$D!s+$E!s+$FS55f0Q2TQ3JQ4~f1O4!to+!s<%O2S56!s4&4~O2S57O3Q44!~t$I!z8%p-0f0g01e9S58Q2:Q58n011270003!u6&!s'$i2G1e!tp$GS59Q2\Q10f0O6Q58g01eVQ58f0O2S5:i2H1H!x`$Hi2I3Hc0!s3$I!s9%!si$Ig01f5S5;Q50O1eS5<O4O6O@!#DA&!#g?/G!#e+%!#DU7v!#DU:g01fNS5!#TO'3VO2Q3yg01ggS5>!#D^+Q1G!zW%!#Np+zQ3VO3eO7Q3oQ!sR-0!sR5!#EY'!#J>2O3e!#K@%aO2S5?f5!{c$f9!#NC$5@f3O6O7Q3UQ3XQ3e!uq&!|,%2]O2S5A!#Cy'f0f9!uO'S5B!sR+f9!sQ&CQ!s<'f8!s1$p!s1$O2Q5Cf6O6Q5Ag01i>S5D!|}+2]!}$&2]Q3JO3S5EQ54Q!yl'!s<$!yl4!t=%FQ56!ya+!#fm%!yf-!y&%j[S5G!s6'Q!yt$i2J1p!yv$J0003!yt,00!z7412J!s'$!z2'HQ2\Q3I!z2&Q5:!yf'!yr3Q5;Q5E!ym$IO5O6Q3WQ5DQ!#TV&Q2]Q!s?'UQ3ZQ3d!wB1!wv$J!wB-!#Su$!wD'K!sT&5?Q!s2'p,1s!s3$p!s3&O2S5LQ!xc&5JQ!w</a!w<'a!w<&M!w<0a!w<8!tb$N!w</2`!w71Q!w2-!}},!w,UO!w,PM!w,$P!vl%Y!w,1aQ!s?'UQ3\Q3c!w,1eO2S5Q!w,1c!w,,R!{K0!sS$SQ!s<'p,1c!s3$!w7&cO2S5TQ5Sf4O6Q5Q!w70e!w7'e!w7&U!w70e!w78!t?$V!w70d!w7;!s-&!w<$!w?<S5W!sE5!wC'!w^D!w[PU!w[$X!wB%[!w[1eQ!s?'UQ3^Q3b!w[1kO2S5Y!w[-Q2n!wZ,Z!{a'@Q!s2+2n!s2$p!s2%O2Q!#50$Q5Y!wK0k!wK'k!wK&[!wK0k!wK8!t\$\!wK0jQ!z`R[!v'$]!uj%]!v'1kQ!s?'UQ3`Q3a!#Ss&L!ux/!#SN+!u]&3LO2Q3_Q4}!sr,!#:`$g01k@S5^!u`$!#py$Q4A!z;&!s/&k!s/&3JQ4NQ2xO1S5_O3S5`O3S5aO3S5b!t?&0S5cf9!t3+g01l^S5dQ5Ug01m8S5eQ5[Q5!{G'3J!vz&fQ58O2S5gO2Q5d!sJ$gg01mRS5hQ!sD$!u@$xQ3JO2O3O3O3!t}%Q3JQ5bO3eS5iQ5^Q5cf9!x2+5ig01mlS5j!s>$O2O7O7Q3aeO4!s$/Q2XQ3M!#gT/1!#9,%kf:!#gn11!#hi:1!}9&l!#cR%5m!sE3!y3$n!#hi41!#A0%oQ!#h@,;f1!#h@+Q!#w\,!#gA33!#^=0!#h^'<Q!#hE+!s}+=!#i?$!ws$4O2f0!tU,3!uj&pf<!to24!uj22g!sE3!uQ$q!uQ54!uQ&r!uQ/>f4!uQ-!sU/5!v{;5!v{&s!v{'t!tV$o!sK2!t;%u!t;/?f5!t;'!vd@7!vd:@!vd7A!vd=7!u9;8!u9$!u6%!s?3!v]$v!v]58!uH&w!uH/Bf8!uH+!sS+5S!t$35@!sv59!sv&x!sv/Cf9!#_f%!v>?;!v>:D!v>7Ef0O3S5y!vA9;!v$;<!v$&z!u05<!u0$!u,/Ff<!u,&!sN/=!si&{!si5=!si4Gf=O3!unB?!un:H!un7I!un%|!un9?!tj&}!tj5@!tj4Jf@O3!uS2A!sL4KfAO3!u6@C!u6:L!u67M!{>=C!tJ4NfDO3g01oKS5~Q39Q1!#{e$okS6!s_$45!s<&3S61Q5;Q61O1S62O2Q60Q61Q6!wAAH!u1:Q!u17R!u1461Q5~p,1n!#`J$63Q!te'!s;'3S64!tf$4O1S65O2S66!ti$4Q65!ti@K!#n1167!tl+T!tl7U!tl1S68f!t5$!#xA>L!t239!t2+U!t2-S6:!t5+V!z>$6;!t8'S6<fKQ!#x'/!tx+K!tx0S6=O3S6>!t~+KO3S6?!#ny,!s_,g020KS6@Q3BQ43Q15Q3HO1S6AQ2[Q6AQ1F!$6P$6B!#mU%6AQ6B!#tj$6CO2O2S6D!xG/6=Q3rg021bS6E!#t-,!w+0Q1MQ3iQ3jQ6Cp+01lQ41g023@S6F!#C`&mQ2V!x\&GQ!#AG$3gg024[S6HQ2ZfL!{+$f!sH$IQ4x!#r81!#A}'3gQ6Hf0Q6GO2S6J!sP-S6KQ3t!{B&!#n;$!t1$62S6Lf!$'Y%!s^&MO2S6N!sc,7S6O!sc&10!sc+Q6LQ39!tb%P!sS0QQ!#_R'!sP'f1!sO%R!sO$!{5%!#[>%6S!#[>%!s;%1!xz%T!sa,2f1O2S6U!t2&1000S6VQ6S!sI,3f!wd$W!sI-g026O!tE%f0!#[h8K1m!u%$K!s+$FS6X!u/&6VpB1!s>$1!s>$Yf0!~q%Q49Q4<Q4?Q4@!#b5&!#mM$Q!#mC%!#l|%!u$$ZQ!#lr%!#fwXng026oS6[Q4`!#f&&6\!#k9Zt!#jT:3O6S6]O7S6^!t&+6\O8O8Q4wQ4ypB2129!s+$!#Iw$;!vM$<!s+$?S6_!v#&!x,%0!#4O%`Q!#d\'!v&$a!wh%b!xi'!sM&c!#d[9?S6df0!#dI$f7fPO4S6e!tL$A!s+$B!s+$CO3!#KM$Q6Mg027VS6f!wl2!wf3g028nS6g!u~&!wf'!#kHE!wJ,h!v7;!#uM%!~$%if!#_u$AS6j!u&/!tl?Q!tgT!#l7,!td<4;!tY,k!v]1S6lO!#c@$VQ3LO2S6mQ6fQ39!{PF!{FE!yh-4t!yfKn!yf'!yV'!vl$of1O2Q6a!y@7p!y@+O!y#&A!w7;!uA\!|e:6]!#pzG!#r~$;O2S6q!wt&O7!v:,u!v:Kr!v:+f1Q31f0!s{$O2Q3!s7$!#|]0!v>+sf0Q3:!v><O3S6tO6!#96'Q3L!#8W%uQ4xO3S6veQ2ZfK!#HT$6wf7!#e8$K!#ic$6xg029LS6yfKO1O6O>Q!#h+53!#<;$O2S6zQ2!#h/3fL!#h-/S6{!s>+!#>t-!#:m+|!$,u2fK!$=,1!$JX$_O1S6}O1S6~O1S70O2S71!#B}4KQ6@Q71Q43Q!#>O/!sk$3HO1O1O1S72!#>Y+72!#>Y$7!$+3%!#>V1Q!#>Q1!tC-Q1cQ3lQ3jQ73p+01L!#>Q$:gS74!vY&!#>F,Q!#>A&2kO2S75!{v$76!#=r-77!#[j+!#=~&p,1nQ!#=N9p,1n!sm%8!#=O-79Q6XQ6Yf0!#E@%!|H7!#;85QQ45!#4h&f1Q4SO4S7:!~{D\!#{^`cQ!#;`/7;!#;`Ze!#;`:4O6O7S7<!t#Dt!#<#1S7=!#<-I=!~8%!v{,6`Q6cQ11Q4{f4O2S7>Q4{!#;{%4!#;{$7?!#;{-S7@!#yg??!#5s&!xc$4f7fP!#yQ$7S7A!~k7!s-$HQ6MQ!#8j,2nO2S7BQ6f!y1$!#:a/!#6MWt!#8hM!v6$o!#8K1!zc%!uA%2!u>%S7C!uA/S7D!{#I!zjg!z=E!y^/uO8S7E!y:a7>Q31f3!#8D,S7F!xyN3f6fOO6S7G!xt7!#8^-2n!#8^$7H!#8^$7I!#8^%!#4@$Jf;O6Q6xQ!#8O@70Q7!#[D$!#7bKRQ2c!#6x$O1O2S7K!#7^5g02<BS7LfTQ!$<N-!$Eo'!s2$!#7P%MO2S7N!#7S5g02=Z!#7U0!t:,Q28Q!$^n/!$Fq,!s7%!$>a$7MfTfW!#7r$?8!uy%fTQ!#yQ,U!#7X+O!#y0%T!$Fv$K!#cK$7PfGO6S7Q!va'fT!vL$!#7j,!#;~4U!v45!s;$!$NT3f0O4!#<71FQ5!$Rx1KfT!sa6Q1!sb/2!#97%6Q!w>$10O2fS!#6'$RQ3nQ71!xY$!#}h,!xk%!#}h5!#<g'7!#<33!#~W%nQ3BQ6BO2S7S!sx-!#?6$3S7T!s{;!s]+U!s~6f6O4O4i2L2H!$Af$Lf0O1Q65p,5HC256f3f0!$W@'!zQ,UO1S7V!#>K$WO2g02@S!$WP/f4!#pk&g02B4p,1n!#D$$7XQ10O3Q!$W12M!#X~17YQ!$Vh;!{}+R!$z3$7Z!|,/[!sm0\!uM$!$V|03DfW!#`Q-3Eg02BTS7]!xU%!sB0!}J%1s!#L>$7^O3S7_!sF-G!sF&p!$eE$7`O3S7a!#Z$%Xf0O3S7b!#jN&S7c!t^,!#[V&W!#Zh-7d!sG$!$Uu&WO2!#\U?N!#_L17\O3Q7c!#\1%5!$MP$!s%5fMQ2kQ!tz%eQ3J!#Ys$g02CoS7fQ37Q32Q33Q3AO2S7gO2S7hO2S7iO3S7jQ2e!#ZL%!sR%!$Je$7VO1S7kO1S7lO2S7mO2S7nO3S7o!t0+Q7fQ7m!t''!x~$pO2S7qO2S7rO3S7s!t'9!%%a0!xq,!s>87k!x~+!s$:S7tO1S7uO2S7vO2S7wO3S7x!tv1v!tv&!|M%yO2S7zO2S7{O3S7|Q2eQ!yG,S7}Q3J!$X7%7~!#`D07Y!wt%Q7~Q!z]180!#gq0Q7~!#5Y$81fVO3S82!sD4eO2S83!tI/84!sK33JO2S85Q!zl$86!sj4kO2S87!xn%88!z%'Q7~O3S89O2S8:O2S8;O2S8<O2!#:F,!uA'fMQ!#a<080!#Id3M!#a7>nQ41Q!#a2'!#I_4N!#`z'!#`w7!#`V-!#IU-6Q!#I3&!#]A4g02DL!#48%!$d}%S8=!$M{&!uc$>!s4&7X!#?4'8?Q6_Q!#Y~,:fSO4!#>k4i2M!$>~&!#@Q$M!#Ds/!#Z038=Q8?Q!#Xc0!s^%!sM7k!sM5O3S8@O6Q!#WR6!s]'nQ!#Um,R!#RU6!tA=rQ!#S9,!sb>O3O6Q!#R{%M!w|%9!#Rx$M!#Rx$8AQ6yfM!#AJ/!#R\8N!$;d0!|C%!#4q:N!#4q'8BQ3JQ7iO3S8C!}N$!xI$D!s<$rO3S8E!s<$wO3S8F!s<${O3S8G!}z28H!}z+!}^3I!#@B'8J!#C=3MQ!#SR6M!#>B%1GO2S8!#C;-S8L!|>%g02E=S8M!|C0!#S%=NQ41Q!#R|=N!~9&N!|F%0!|F2!$_r$!sW&J!sF-S8O!#S5,!#S%+N!sJ,7S8P!#SL578!sI0!#ij4R!sF$Q5;Q6SO1S8R!#i]%5;Q6TO!sM+U!sm&!}%%SQ8R!s@'W!s@-g02F[!#iD@N1y!t[$Ni2O1x!s1$OS8T!tf&8SpB112N!s+$OS8U!#U;7!{h%!#M@]g02G<S8V!#M\9O6S8W!#Map!#PnC8WO8O8S8X!#N,]58!wg'Y!#N9%4{Q7?!s>-Z!#TB/8[!#NGM7f:fS!#TB%!#3q<!s-$HQ6MQ8@O6Q!#T:8!#4o$!#Re0!#5>:!$R824AQ4BQ4C!$^<&K!$^E0FQ4GO1O2S8\Q4LO3S8]O3Q4MO2Q!$^8+8^!#[\+U!#S[B!xxg!$\1E!$ZjDs!#TG/!yD%_!yDP>!yJ&B!$V168YQ!#Z^$3!#Z^$8`Q11Q4|f5O2S8a!s3&7O2S8b!$V@%5f4!$V@%S8cQ31f5!#f[0!z$-d!z$@!$V,B6f9fRfT!$V1$O:!z==!#Uf'7HQ4!u<$e!#;>%!#6w$ff=O6Q!#;76!#U[2!$P2%!#9D7!#L\6!#UX%S8gO2S8h!#;m6fMQ3lQ7`!$mF$8!%>~%8i!#9p/j!#9p'G`S8k!#9p/!s}-Q1f!$rK$!sy%p+01J!#U&$I=!$lT'!$pd&12Q2Wg02JXS8lf0Q8NO2!tV$!#9t82WQ8lp,1sf0!sN0S8mg02L0S8!#PV%!~57!}f4O!|z|v!{cp8`Q8aQ8bQ8c!#r0%!{>$o!#r@+6O2S8pQ31f6!$^NAS8q!{Vm!#6r$;!{[=Q!{=&!{N%aO2S8rfE!$XN:8g!$XN=8B!#Ch0!#B6+!$u}37e!{n8iO1S8s!{q%tO2S8u!#D`77eQ3iQ7i!{r&u!{r&v!{r0w!{r+MJS8x!$v=,7eQ!t#-Q1!$v:&2TQ2d!$}&,d!#_9$8y!$vW&hO1S8zQ3A!sK&!s2$!#^W%ip+01F!|T%Nh!$v&+!vv%eO2S8{!|]/PCS8|!$,k$8zQ2[Q!t#'!$;@%7i!|H,}!}H+cQ8}g02Q\S8~!s5$3A!#;c5!#|`ca!#wu&AO2!#|hB!#Mx%AO2S90!#|s&!z$5S91O3Q8{fA!$eN$7e!v4%92Q5D!#WX&!$R~/2kO3S93!$R~12k!$NY,5VQ5\!$Rs=W!$R$E2j!$N{H93O1eS94O5S95!|-<t!|-?C!|-Mj!s~-72O2S96!{q1g02S8S97!{v$jQ8yQ7n!{v%9!%I0$S98!{v/99!{v+TXS9:!{s+jQ!t%-Q1lQ8yQ3i!sw%p+01B!{:%V4!{:,7i!#8;+!%'k%Q8C!x>$O2!tV$!#8j/92!sU/Q7i!#8i$!$Tz+9;!sP&8{Q!s2'!{D$!s?+!$8M%EQ7hQ37O2S9<O!s|,f0!st-g02WOS9=!y$$!s`&O1S9>Q9>Q9<Q7mQ3p!sC%!#6_$Q9>O2S9?Q!$~Q%!{0$@Q4:Q90!$~>%7g!#7U0S9A!$}[%!$~'%A!$~'+!tT$8S9B!$}}/!sh0!sF$C!}o7!#sn@!}m@m!#ee$WlS9!#FR$nQ!$vx%qQ2tO3S9EO3S9FQ4nO3Q6[Q!sM,!~J$7!%Vw$9G!~OB!#;b$Q!$4|&!w[$ff!uX%!xG%!s4$lO2S9HO3!#:]$f0Q37O1S9I!~~;i2P!#YX%6!#3J$Pi2Q!s8'1!s8$QO8!yV%!$_K$g02XOS9J!#5^$7!#5a8!#Xs'8Q37fSO!#Xs<91Q9@Q9AQ9BQ!wc7!#Jg=g02YiS9K!s1%ZRS9L!vp$WO2!#Jy,FQ4IO1S9MO1S9NO2S9OO3Q4L!#K%3!$#\1!s+&Tf2!#7o&O4S9Pf1!s5/Q!$<6a!$19+7W!#8B'S9R!#B1B!#Re9!t<Ai!$$e/O6S9S!#L/C!sw@!%#e$8O2S9T!$%i09U!t$D!%&^[9T!t4+VQ4gO7S9!#EYC4j!sH,!t0?9F!$:V/!%#b&!#F1U!zu/31f0!xO$S9XQ6c!#U2+9YQ7?Q11Q8of6O2S9ZQ8oQ31Q7ff5!~9$!#N[9!#F$F!#U`-Q37f7f8f;fT!$}T%S9[!}J;!~f%!~Z%!}SO!#6A1!|'E!z>E!y^E!xjF!t%\!tm,9R!xs$!y|j!~V%9E!y|q!$Kk%!#xY$!yy,\!#M<%!sE%5!#V#$9]Q9]!sK+!#U]$7W!z$1!zI%!zF&!zAi!z?&!#{M$!zG&!zDGO7O6!#FC&92Q9!$|6$Q7jQ2eO2Q5DQ!#vp$7i!$oD,!sG%3JO2Q4}!sG,!%#N%?!#VB72!#Dv:97Q8D!#DvH97Q7o!#M~616Q3|!#v+'9^O2S9_!#N$1!#E0%oQ3iQ7r!#E0%_!#E0%`!#E0/a!#r~%8xQ97!#E-'oQ!sz-Q1o!#E'%!#LX%;!#MY,;!#MY%rf}!#EB$[;!#EB,!#VW-!#MG3;!#MG,r!#W92!#x:&!$7E$7nO2S9bQ7p!vv'!#Dj'!s`045Q7m!{,&!sl-f0!s`'!sU+7!$q9%7rO2Q9bQ6f!s`$!#bcGg02\VS9cQ4L!#bn,LQ4J!#>M%!#bR/9d!#4{~!#4{X!$SJ<kO7S9e!#4Rk!#<Z$G!#4RdB!#Z[6!#4E+1Q4{f7O2S9fQ8o!#I-&ff!#GA$S9!#4'[!#ZH+8!#440!#ZH$!#j6%:S9h!#41:S9i!#EgG!yf6!#EU&9NO1S9jO2S9k!yy8l!yyOR!#:QM!zC~!#B+KG!#B+v9XQ!#An$!#Ad'9g!#A]m5!y6%!#A]'m!y4;O3S9nO6Q8|Q7!$6G$Q8~!s1%!#[cx!$TO'!#[[;8>!#[P>o!%As&7o!#[K%pQ4}!#<4$Q7n!#[I+4~O3S9q!#[I1!%>^/5VQ!%>H,2dQ!%=f1!#ZtBqO1eS9rO4S9s!#Zt:9^!#<|>E!#<|Ls!#<|63}!#<w&tO2S9u!#<w8sQ8yQ7w!#<w%!#cy%9!#cy/9!#cy%Q!#Z|,sQ!sw-Q1r!#Z|,wfy!#<]$]B!#<],rQ!#Zy4E!#Zy'!%^-29p!sU/Q7r!#UX$!sM+S9x!#=^+!s2+!#Zl+qQ9b!#<}3w!#<}C!sa$f0!tb17Q!#[;'!#[3$!t/%7mO2Q7vQ!#[#+;O2S9yQ4:Q8>!#[#&p!#[#2z!#[#0;!#[#4{!#[#0p!#[#2|!#[#u!#ZS%9G!#Zz+15Q1:!#7i$}O3S9~Q9G!#[#8!&0\$:0!#[#VQ9H!uY$Q9H!#[%'uO2S:1!#[%&Q!#Zz<!s+$!#Gh&8Q9bQ9nO6!yG%Q7nO2Q9JQ7nQ7mQ3;Q9iQ9oQ9yQ9zQ9{Q!vf7!#7,0!#:X~!#:X~!#:XG~!#:X~!#:X+7fQ9g!xP%!#:`\Q!#TyI!~5/!#W9$p!$Ej%7!xf~!xf~!xfvGQ4oQ9}!#@@~!#@@%!#5R2!x^u!~O&O7O6Q9pQ9s!#><%s!#S<+o!$<}$!#S<1s!#S<+!sG'!#S<>9t!#=>>F!#=>Lx!s~-34O2S:2!#=+8xQ3iQ7{!#=+$:!&<c%:3!#=+-:4!#R}7xQ!sz-Q1u!#R}/!%&='!s2$!#R}%{fu!#=F$^]!#=F,wQ!#R}<!sm$!#R}&{!#R}AwO2S:5Q7y!#<~3{!#<~2vQ!#R}7y!t71!#R}'{O2Q:5Q6f!s`$!#R}B!#RJ~!#RJY!#R'r!#<q'!#R'{!#Qy4uO2S:6!#Qy`Q!#QX=:7!#7U~!#7U~!#7Uf:0!#==~!#==+:6!#=5_!#PQ>:8!#PQ%wQ6B!#PQ%wQ6B!$,6~6B!$,6J6BO2S:9!#Pd=::!#Pd'x!#Pd$:;Q4}!#9\$Q7wQ9rO4S:<!#OK:34!#93>G!#93L|!$bo919!#eI':=O2S:>!#9J8|Q8y!$Q/,Q3nQ:>!#9P%?!#9P/@!#OV4|Q!s}-Q1x!#OV,!sx&fq!#9<$`8!#9<,!$3a+!#O\+G!#O\'!tZ+!#97/:;!s[/Q7{!#Ob$!sS2S:A!#:I+!s2+!#O,+zQ:5O2O2S:B!#9k/!sm4C!#9t;!sm$!#Ot%!$aSa!$b'StO1!s$cS:DO2S:E!%q2$!#R#:zQ7vO2Q:E!#R#+!{z%FQ4:Q:!&,Y&7y!#R#1:G!#R#/6B!#R#3:H!#R#0y!#R#1:I!#R#|:0!#R#,<O3S:JO3S:KQ:0!#Qz7:DO2O3!#QwW:1!uQ$Q:1!#Qw&!ss%!#6+$!#QtL:5Q:8!$Ia$2WQ:B!zi-e!{n%Q7w!#R1%wQ7vQ6BQ:7Q::Q:FQ:GQ:HQ!vp7!#;r~!#;r~!#;rUK!#R1~!#R1/:6!xb%!#R1~!#R1/vQ!#R1'!%X0&7!xf~!xf~!xfv0Q4oQ:J!#AZ~!#AZ%!#5\2!x^u!~d&O7O6Q:;Q:<!#?a%|!#R1+x!$gr$!#R11|!#R1+!sG'!#R1>:=!#?|>H!#?|L}!#~G9!${e-!#?v5gQ2XQ3kQ7}Q3P!s+$iQ3n!u@$}Q3mO2Q7N!&JO1101Q3nQ1{!#@B%L!tq0!$Dr%aSS:M!#Rn-}Q1{!#@G,|!t7$mQ7Mfm!&4~$Q3sQ1|!&J#$2boO=!#?1&!w<%aO2S:N!vD73PQ8HQ3JQ3nf0!%/#4!#R~$S:OO3Q!tz2!$lF+:P!t<-x!t<&QQ!s=0s!s=&R!s=1o!s=&S!s=1j!s=&T!s=1e!s=&U!s=,8r!s2+p,1s!sV-0!ueB!%$$+:VO3!yB=t!&L3:!su-f0O3Q2!si;!%/H+80O2Q:Vg02dJS:!&##$1O6Q:L!&,S-zQ!&,S6!#G#%}Q3JQ:V!wV50O3eQ!$V]$Q:U!$O^/!&#o,2kO3S:X!&#o1!$O^0N!$O^/!&#d=!$Oi+!%{+V!$P&J:XO1eS:YO5O6Q:T!$2f0!&#a':S!s?$!#u|&!uj0eO3S:Z!uj3e!uj2V!uj/!%yr$2d!tqJZ!tq$[!tX%R!#`C0!tq,Q!s?$!#N1&2aQ!sX'N!#5j0!sX+!#3P$2a!#63%!%%p/!sf,O7Q:?!yW-!#5m$!yW1:@!y8%O7Q:3!%4t-4!sR64!sR+9v!sR-!#ax$!sR19w!sR,`!sR/^!sR6a!sR,8!%7B-2!sR69!sR+8!tR/8!tR68!tR,8i!sR/g!sR6j!sR,K!%8n0!sR5L!sR+7SQ!%867MQ!%8'0!sV'3UQ82Q8<!#4k,}!%,u$:\Q!#O0+fW!#6C+]!#7Y0!sR$^Q!s=0x!s=&_!s=1s!s=&`!s=1o!s=&a!s=1j!s=&b!s=1e!s=&c!s=/fM!s<&d!s<+fV!s1$p!s1$O2Q:dfIO6Q:c!#3x/!&9#,!#3x$e!&9#1!#3x0F!#3x-!%@s&!&7n$!#3+Ke!}9$f!|_%b!#3+0!&7n':a!#3+0!tv/eO3S:g!tv3e!tv2V!tv;!#31Jg!tv$h!t]%`!#310!tv,_!#310]Q!sX'^!#310!sX,\!#3%6!s^+81!sE$!%6%&!&:y084Q8;!zi1eO2S:iQ!#VW$2W!sy,:C!#i0&!#O@&2Q:iQ4}!tJ39rO4O6Q83!tG2!&3^-86Q8:!#<Q0!#X2'^!|%,j!sI6!$ol%!#<R'LQ7^g02ee!#<C&S:kQ85!tg$!tK+!#D{$!tH$8Q89!ui1kO2S:l!tR0!$po+:m!}U1!sS$nQ!s=0x!s=&o!s=1s!s=&p!s=1o!s=&q!s=1j!s=&r!s=1e!s=&s!s=,7`!s2$!wS%`O2S:tQ:sQ4}!}=+!{B&k!$2I$:u!&6G1!$2I0\!$2I/j!$2IQ:u!{=$v!v~$:r!}51!&6<':q!}51!&8:,!}5%w!tq2!}51\!#=;/j!#=;Rw!tq$x!tX%p!}01!tq,o!}01kQ!sX'n!}01!sX,l!}07!s^+87!{g2!s_+!&65$W!z^/i!s;,!sv15h!vI'e!vI$Q5eQ:w!&7x/!s=%8O2O2!&7[%2eO2O!&7W&2e!&7W%:y!t3,!#M|'!tG-!uq'!sN/!#yW'!sN-!x4'!sN/!$N='!sN+!zK+5dQ93!u#,2k!#8h%z!u;1k!u;&S:{O2Q5hQ:zQ:{!uG'k!&9|$!uI'k!uI'|g02g9S:}!tB%WfMQ!&9s$!%M9$hYS:~Q2z!t`+xQ2zf0O1!t^-ef1!t#'f1Q5a!s3+2!t3$!&'Z%!sO$2!zC%!vs&cQ:yf3f0O6!z&$H!'$z$!sa'aO!uk0f!u4+f3Q5`!s3+4!t32kf4!t3,k!t3$|f5!t384!sn%!vd-f5!s~+5Q5_!s3+6!t313Jf6!t3+3JQ5cQ5if7!t386!sn%58!s6&8!sq&n!&UO'i2R2H!'2B$Rf0O!&W{+10211000!s'$!sFP1!sF;!s+$0S;0f8O6O6O7!s$1Q89e!&?O27c!%HZ+5kfX!&7Y/l!#mi-!s=,o!%I=$;1!s:-n!%A/$;2!%I2%Y!&>n+!&>lA!%@f/!s<&0fZ!&-u6[!&2n95pfZ!%K}/f!u/9r!u/&!s:/q!u/&!%R>&\!&>L+!sL-s!sw9u!sw&5!tJ-!%/W$S;6!sw&]!&>0&!&>-A!u~9^!u~7_!&>-?eO2S;7!u#9w!u#&8!s:-v!u#&9!t+&`!&=g&!sJ-x!s^&:!s:-@!s^&;!s^&a!&=O$!&=MA!u]9b!u]7c!u]=;!#^P$!tc%<!tc-z!tc&=!sj&d!&=,$!sH-{!sH&!&3b&ef=O!&:R@?!u':f!u'7g!zb;}!tF&?!sO&hf@O3g02j8!%Oh%!#{{U!$opV6q!$op1!#|4;!#?E$3;!$e'0!#|=<!&2_&!%F?$EQ7fQ3;g02jY!%_T+;@O2S;AQ7XO2O3!ui5g02k6!%Rq1;BQ!%Rf';@!#e|&S;C!$W40!%Aa39k!s/'O!%AQ$;D!$uN'!$vJ2kgS;!&z%$2lPS;F!s1%m1S;G!&tY&;HQ!$Wm$!sz$!sT$Q;HQ!$vP'S;IO!$vU2O!$vW=!&3X$4O2S;JO4!$vY-!$vVb6[!#v//6qQ4iO3S;K!$td%2hO2S;L!#uk+!#ktB!t>?;L!yf0!srC!%;8D!$v=[9V!$a>$;M!sgDt!#n=H!vj%;K!#n=3!#n?Ni2S4__x4!s4$S!s+$!$_-1!&6c,!|D&f1O2f3!|1$7?Q9YQ9]Q11Q8pf8O2Q8o!sW&6!sT&7!&pR+!#o%W!%Q;$!$[T%7XQ39Q;@p,1nf5fHfJfMff!%='A!s+$!#oO$H!~d-;AO3Q3Og02mOS;NQ;N!#3\%7fg02mnS;Of0O1!~z$g02nNS;PQ;P!%Ra%O2!#3;%QO3S;Ri2T1i!v^$TS;SQ2vQ;PQ;@!%rL+S;TO1S;Ug02nkS;V!t:+Q;OQ;UO1S;W!sx&XQ;Q!#4^&!t[%oVS;YQ10Q;TO2S;Z!sO&[!sO$g0303S;\!wu/O1!wz$!t_$O!s9-Q45g030XQ6TO!&tL$N!sJ%S;]Q;XQ;[g0316!xn0!s%%7f!sx/!s19!sJ$Q45!%2o$g031\!tB+2?Q7f!%W4$O4!#9z%!&A;%Q;WQ;Zg032cS;^Q;N!tD,;OQ;!t<;;N!%4#%!wn%!sz&OS;_Q;UQ;ZQ;!~b%!su'2v!sd0O!sC$Y!&8<%!sb'`g033HS;aQ;TQ;T!t0'TO2O<O<Q3;!s%$!s;$3;O2OBQ;QQ;Q!sN'QO2O<g0345S;b!ww'Q5eQ11!$-O%!x0%c!xL&;ZQ;T!#>C&2}Q;!%up$!sD,1!'G3%Q;Z!u=$!#<u3;BQ;C!$pa3!$iw-!#8a-F!s+$G!$Xp$2!#9&$;DO3S;d!$jE84FQ9j!#vL$O!$jD+!t&19K!s+$L!v3'S;e!t$&IO3S;f!sP-kQ9OO3S;gQ4CQ8]!sw&!#;;-;f!#;L1;d!#:V3!#:Z59Pf!&2t24Q;JO4!#:PCg034WS;h!#7tN4k!#7BEg035;S;i!s7$b!v;$|O2S;j!$1r%!~y-kO3S;l!#7p&7!%0RW;l!&Da/Q6\!&>/0!#=EVi!$3y+6qQ;j!#=+K!$'0f!#<8=!&6:87!&|b$!$'dh!$6g'6q!$6x$!x7%!x=&iQ4`O3!sB$!#<n_!s+$!#<f&B!$L1645!#3E$f4!#<w';Pf3!yT/m!#3G-m!#3G$6!'rt%!sY$2!#<y%4!}{$8!%bz,;n!#=T+9O2Q8p!#9m'f6!$pI$;PQ;Pf7!#;9+!#=df!s+$@!#=j$;cQ;@!%c_&5f6f7fLfOfh!#=l$<!#=l,!$-75i2U4z!'3]&Ui2V4H!s4'V!#VF$pQ;NQ;S!#Oc$!s1$!#Mg?E!#Mg9l!#Mg6m!#Mg3;NQ;Rg035^f1fGfnQ10fmfCf?f;f7g037CS;of1O!'],&;Of1!x4%p!#8':!%uM7!uz%i2W4cstr!s4$WQ!t$&!sq=!yp1!#7l&;I!s+$g!#Kd,K!{R$eQ8\O3!s4,!'E[$!#7[,!%B@?!#7-&3Q4TO4!&C'%!#J]e!#4>+!#JDL!%g^~!%g^,!#I1J!'C-$`!#3b$!'Aa-!$8Si!#30&!~U%!'UA$!$XZ$!%g_$6O2Q4|!zA$EQ!%}f%f!$}?a!}z,;fPfSfl!%8ULWf0fIO=!&iXA!}N9oQ!'d|8p!'aE$;q!}k4H!}k-1!#[ZAI!tD:pQ!t#0!&o,'1!st@J!st:q!#3b6r!#3b3!&j~:!s{9rQ!ur6K!s{%!sn7L!sn81fs!sn7L!#k@$!ub>N!%~S1;r!th+u!ue7v!ue5!sx+!sb+3fu!t\7Of4O3!&7`?Q!vC:x!tY7y!tY/f5!&3e0!s`%P!sv85fw!sv7xf5O3f1Q:}!s4%Pf5f?f0O!&>M%X3AG!t;%Xi2Y3RU!#NQ$Y!#MC$!#k:,12!s/$0!#L1$!#u}$4!sL+1!sL,12O!sL$212Gi2Z2H!#QP$Z!s+$T!s~7!sX-Zi2[4Hdiv!s4$[i2\3AG!#P:$\i2]3S1!t{%]!tnCi2^3S1!#||$^!tu7!sS1_3S1!t5%_!sSE`2S!sR%`!sRC!s+$5Q!#me$!zo?2!y9:Y!xA7Z!zl1!#5v,5eO8i2a4Hn16!v`$ai2b5Hc25!s5%bi2c3Hn!&D/$cf0O1i2d1s!ve$12d!#pI$12G1112Fi2e2s!w]%ei2f3HA!uL%f!&Dg$2Q63Q!&w--!&v&0!&u$&6>Q!&tM9!&Fh%1GO2S;s!}e0t!&\A%!&0>/!&slC!&9[9I!&0,43LQ!&/n&Q39Q!&/V76P!&/V,Q8TQ8Uf!&o|L!&UhD!#>TD!&gt,!&+B$!#=,E!#<y&8YQ6bQ9Y!#<19?Q!&mtA!&XZ$6mQ!&dX-u!v0$eQ!&d@%!&R`/S;u!v{&!$fG0!'nc$O2S;v!&RfB2jO2S;w!xx0x!sN+6@Q;w!&c556~O1O1S;y!&c0+;y!%rK$;z!$$k$!|f,!&c07!tA-Q1P!&7,%;zp+01hQ41g037hS;{!yr,!&b]G!&b;Y!&Z:f!#od97;O6S;|!sd+!&`C_9YQ!&_oBQ!&_VG!&27+!&]U~!&]U2!u}/E!u}b!&\sAQ!&\_;7IeQ!&\<J2j!{=$!&\<$!&Vt$;w!s9$!$E+,!sK%!&Vt;!sW'!{w0!$Do$;s!&Vi01GO3S;}!sp0;t!&VK0!v,$!&VE&!&U=,67Q!&U#:8s!#P~$~!~C/<!#9N$!&Th3U!#}8$!++&$!&T8$7aQ6;O!&Si&<1!s_,6:!#;V$!#;j%U!&ST;69Q<0O3Q<!#f3&!&SA%fKQ!&E<&<2!&OH+<3!'0f8Q<3Q!u=24!&OH1<!'BH%<5fTO3S<6!sD4eO2S<7p,1cO3S<8!sF33JO2S<9!#}d$<:!se4kO2S<;!u&&<!up'Q<3O3S<=O2S<>O2S<?O2S<@!&OC/67Q;tQ<4Q3rQ!#7_';v!t&$!ua,!&tA%!v>&L!v>,A!&Gd+!uz2B!$@P'<C!t>-!#7n,!zw%1GO2S<!&Pf-S<E!t_&!#>41!#7EAQ!#7@-!#>4'76!&G;7!&F|/!#>5-8Q!#=y&!#7Tq!#=}D!#49,!&C:\8YQ9YQ!&BeB!#78c!#U?/!&A3q!u~/!&?tp;nQ!&>ua3f6fOfQ!&>u<O3O6Q8e!#7vO!$gr%!|70!#AL43;O2S<F!#J<3!#4a$!&>E,<F!|d&G!|d0H!|d'!&>@-KQ!sx-Q1S!&>@2d!#A-$9C!&>@8Q8lf0Q75O!&>;88mQ!&=o8!&=i~!yX1!&=iq;nQ!&<wa!yX0!#~r;O3!yW'!&p2$aO2S<IfC!%/N;;Q1!&3i;<A!$h40!#7C+!&3i3<2!#=>06}!$nA52s!$nA+<2Q3P!s+$!$nA&<2!$nA90!$nA%V!z]&J!tb0!zZ$:!#8@,!tZ$V!z[-W!$n<'p+01`!$n?,W!$n?$3:^!$n?'<!+6r8PQ<AQ3JQ:OO3Q!tP2!#:Q,!'jT-!s3'Q1Z!syA!$l<3!w-/t!+9I?!si%f0O3Q1Z!si:!$l<+<4O2Q:VQ!$l7,<J!$l7-UQ!'rd:!wq%!$l7%!wH3O3eQ!y{%!x6&!$g#%!#AH&Q2aQ!$j,$O7Q<G!#DW-;!t@5<H!sy%O7Q<D!#Er0!sR5E!sR+;sQ!#EE4!sC'3UQ<6Q<!{i'!tt&]O2S<LQ7O!s=&7PQ7OQ7QQ<L!u40]Q!$`5%<5Q5DQ!#Cd'!$]'0<8Q<?!t/1eO2S<MQ!'l`-K!s<&N!'l`35TQ<Nf?O6Q<M!tM0eQ94!tM%7!tM2!$]1-<:Q<>!yF-:jQ:kQ<9Q4}!sY-!$\?+<<Q<=!t}1kO2S<O!$ZO2:tQ<OQ4}!t_+!$Y'%<;!t\2!$U~1U!tE/!$Se&U!sl,|Q!$R\$U!s;$!$R\$UO2Q!$RW'UfKQ;0f6!$MH&Q<=!$M<3<!$LY-kf!+JU%!'e%$!$Lu$!$Lg'W!$LgK!#Ei/!#KN&fX!#_16Y!$Lg<!$Np%!'d2$!$LH$!$L:'Z!$L:0!'c+$!$Ks$!$Ke'[!$KeI!t|9\!t|7]!t|:;!#Ja%!tN$8!s+$!$K:&^!$K:-!$K+$!$Jv'_!$JvG!tn9`!tn7a!#z04<!t@$!$JS&b!$JS+!$JE'c!$JEE!tR9d!tR7e!tR5!$J7&f!$J7$3<9!$;%$!#I`$!$$Y'<PO1S<QfAffQ10fef=f9f5f1!#J$~!#J$;!sH:!&g/O!'HQ:h!%IJDo!#xd,7!#xdS!#K^3!'='%1Q6i!$9@$f4O!+7kN!&gf0EfHfa!&gf;Q!$@,';OQ<QO1S<RQ;PQ<P!%&\$<S!$@,'!$?}$<PO2S<TQ!s?$!$?pF;]Q<RQ<TQ!$>-N_Q<Q!sZ&!$=n?;`Q;aQ<!t~$!$=-$<P!$=V%<SQ<S!s;'SO2O<Q!$=>$<P!$=>1!uI%U!u]&<TQ<P!#vx'}!v$'!sD,!$=>'<!&pL$!#I#=!$Oo3!$NZ,!sB2O!&jn/9!sI$!$'J+!$;j,I!$;j5!%<%M!$;DQg!$K`G!$6$&;kO3S<V!$:|`<V!$:|V!$9}D!#ff99UO6!#3qC!$O1D!&>uL!vO+<VQ4`!$9L5!#NFh!$9A$!'d;&0Q;Pf1!#7f-W!{J/W!$9A/9YQ8ZQ!&FQ$7!$OO-5!$8q%6!so,!s_$!$8vE!#OfA<Q<U!'Di+4fGfJfc!&2<%!#4d,!$,g-U!s+$VO4O;!#;W?B!#;W9g!$$-6B!$,HMC!t#:h!t#7C!t#/!s}@D!s}:i!#=W6j!$,QIE!s{:j!$/D1y!$,H8F!se81fk!ua7F!$,HCH!#d72!'=K+m!u\7n!$,H=!sb+3fm!t\7I!$,HCK!v::p!tY7q!$,HDJ!sv85fo!sv7p!$,H/pfJf5f9!$,H&!t4$X!s+$!$,:i!sL$!'CB$]!sxH^!$'<G_!sLH!$+0M<!|2A2!w%27dO3Q7b!$'m;!s=$c!$u/'!$'D3!v;$!+LE$f!sLCi2g3AG!u$%gi2h3R!$/`%h!$05Di3R!$0b%i!$/`Dj3R!$05%j!sSEk3R1!s3%k!sSEl2R!t#%l!sREm2r!s2%mQ!+7x$!w^A!+$'8;!{a7<!$0hAn2H!#8D$ni2o2Hc!s2$oi2p2Hs!s2$pi2q3H!vo&qi2r3H!vO&ri2s3H!v/&si2t2H!s?%ti2u4Hret!s4$u!s+$!sf%3i2v2_!zA%vi2w3C9!s?%w!vB'1!xE<x3C8!yz%x!sS+!vo<y3C8!~8%y!sSEz3C8!s3%z!sSE{3C7!$~[${!sSE|3C7!uW%|!sSE}3C6!uW%}!sSE~3C6!uW%~!sSD303C6!s3$30!sSE13C5!uW$31!sSE23C5!uW$32!sSE33C4!uW$33!sSE43C4!uW$34!sSE53C4!uW%5!sSE63C3!uW%6!sSE73C3!uW%7!sSE83C2!uW%8!sSE93C2!uW%9!sSE:3C2!uW%:!sSE;3C1!uW%;!sSE<3C!~;%3<!sSE=2C!uV%=!sR'!#5&;3>2C!uU%>!sRE?2C!uT%?!sR=i3@2HCpB213@o").
Qed.
End IMEMSET.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_asan.

Definition asan_imemset_entry : word := 0x698a4.

Lemma asan_imemset_code :
  code_at Tgt_gzio_fuzzer_asan.M.loaded_segments asan_imemset_entry 0 imemset_words.
Proof. ltac2:(KReplay.run1z (kr_t_AsanIMemset ()) [] "##SMp%1p%2p%3g01;6S10g003eS11g004?g004ag005Dg005bS12Q!s%-g006GO1O1S13O1!s$%S14O1S15O1S16g006lS17g03=^S18g007nS19g03?QS1:g001IS1;O2O2S1<g009AS1=Q15g009cS1>O2S1?O3S1@g003JS1AQ11Q16Q17Q18Q19Q!sl$;>S1BQ1;g00;[Q13O1S1CO2S1D!t%%EQ!s|'<9S1FO2S1GO3S1HQ!sw7Q1BQ1DQ!sh%I!sh%J!sh+=TS1KO2S1LO3S1M!sh=I!sh&N!sh%O!sh+>oS1PO2S1QO3S1R!sh=N!sh&S!sh%T!sh+@JS1UO2S1VO3S1W!sh=S!sh&X!sh%Y!sh+AeS1ZO2S1[O3S1\!sh=X!sh&]!sh%^!sh+C@S1_O2S1`O3S1a!sh=]!sh&b!sh%c!sh+D[S1dO2S1eO3S1f!sh=b!sh&g!sh%h!sh+F6S1iO2S1jO3S1k!sh=g!sh&l!sh%m!sh+GQS1nO2S1oO3S1p!sh=l!sh&q!sh%r!sh+HlS1sO2S1tO3S1u!sh=q!sh&v!sh%w!sh+JGS1xO2S1yO3S1z!sh=v!sh&{!sh%|!sh+KbS1}O2S1~O3S20!sh={!sh%21!sh$22!sh+M=S23O2S24O3S25!sh<21!sh&6!sh%7!sh+NXS28O2S29O3S2:!sh=6!sh&!~U%2<!sh+P3S2=O2S2>O3S2?!sh=;!sh&@!sh%A!sh+QNS2BO2S2CO3S2D!sh=@!sh&E!sh%F!sh+RiS2GO2S2HO3S2I!sh=E!sh&J!sh%K!sh+TDS2LO2S2MO3S2N!sh=J!sh&O!sh%P!sh+U_S2QO2S2RO3S2S!sh=O!sh&T!sh%U!sh+W:S2VO2S2WO3S2X!sh=T!sh&Y!sh%Z!sh+XUS2[O2S2\O3S2]!sh=Y!sh&^!sh%_!sh+Z0S2`O2S2aO3S2b!sh=^!sh$!se%!~{,[KS2dO2S2eO3S2fg00\fS2gO2S2hO2S2iO2S2jO2S2kO2S2lO2S2mO2S2nO2S2oO2S2pO2S2qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2g03A9S2~Q1@g03AaS30!u:$6!uC%O1S31g03B9!u+$3BVQ14O1O2S32Q1<Q1?O6S33g01@3g01<jS34g01a0S35O2S3!sm$34g03C>S37Q1@Q33O2Q35O3dO3Q10Q1HQ2}Q2~Q1HQ!tK+31Q32Q1EQ1GO6S38Q!sp'Q37!sO$8!sk2MQ2|!sk$M!sk4JQ1LO6S39!sk1MQ39!sk2RQ2{!sk$R!sk4OQ1QO6S3:!sk1RQ3:!sk2WQ2z!sk$W!sk4TQ1VO6S3;!sk1WQ3;!sk2\Q2y!sk$\!sk4YQ1[O6S3<!sk1\Q3<!sk2aQ2x!sk$a!sk4^Q1`O6S3=!sk1aQ3=!sk2fQ2w!sk$f!sk4cQ1eO6S3>!sk1fQ3>!sk2kQ2v!sk$k!sk4hQ1jO6S3?!sk1kQ3?!sk2pQ2u!sk$p!sk4mQ1oO6S3@!sk1pQ3@!sk2uQ2t!sk$u!sk4rQ1tO6S3A!sk1uQ3A!sk2zQ2s!sk$z!sk4wQ1yO6S3B!sk1zQ3B!sk120Q2rQ2~Q20!sk4|Q1~O6S3C!sk020Q3C!sk25Q2q!sk$5!sk322Q24O6S3D!sk15Q3D!sk2:Q2p!sk$:!sk47Q29O6S3E!sk1:Q3E!sk2?Q2o!sk$?!sk4<Q2>O6S3F!sk1?Q3F!sk2DQ2n!sk$D!sk4AQ2CO6S3G!sk1DQ3G!sk2IQ2m!sk$I!sk4FQ2HO6S3H!sk1IQ3H!sk2NQ2l!sk$N!sk4KQ2MO6S3I!sk1NQ3I!sk2SQ2k!sk$S!sk4PQ2RO6S3J!sk1SQ3J!sk2XQ2j!sk$X!sk4UQ2WO6S3K!sk1XQ3K!sk2]Q2i!sk$]!sk4ZQ2\O6S3L!sk1]Q3L!sk2bQ2h!sk$b!sk4_Q2aO6S3M!sk1bQ3M!sk2fQ2g!sk$!#3V32cQ2eO6S3N!sk1fQ3N!sk,g00acO4!s$Qg0000S3OQ18Q1:Q1;g01OOS3PQ15Q1>Q!s/&F!s/'K!s/'P!s/'U!s/'Z!s/'_!s/'d!s/'i!s/'n!s/'s!s/'x!s/'}!s/&23!s/'8!s/'=!s/'B!s/'G!s/'L!s/'Q!s/'V!s/'[!s/'`!s/'dg01TCQ15O1O3!s$R4eQ!vD001gO4eo").
Qed.

Theorem asan_imemset : forall mem0 (s c : word) n rom regs (ret : word),
  (0 <= n)%Z -> (bv_unsigned s + n < 2 ^ 64)%Z ->
  store_ok Tgt_gzio_fuzzer_asan.M.loaded_segments mem0 s (Z.to_nat n) = true ->
  (align15 n s = 0%Z -> n <> 0%Z -> (bv_unsigned c < 256)%Z) ->
  ret_ok ret -> getr regs 1 = ret ->
  getr regs 10 = s -> getr regs 11 = c -> getr regs 12 = Z_to_bv 64 n ->
  exists regs',
    msteps Tgt_gzio_fuzzer_asan.M.loaded_segments
           (mkst regs asan_imemset_entry mem0 rom)
           (mkst regs' ret (wbytes mem0 s (repeat (Z_to_bv 8 (bv_unsigned c)) (Z.to_nat n))) rom)
    /\ regs_agree (fun r => In r imemset_clob) regs regs'.
Proof.
  intros mem0 s c n rom regs ret Hn Hnw Hok HC256.
  rewrite <- (at_0 asan_imemset_entry).
  apply (imemset_run _ _ mem0 s c n rom asan_imemset_code Hn Hnw Hok HC256).
Qed.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
