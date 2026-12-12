(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/AS/AsanIStrncpy.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 4 lines of the source are left out. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import SumsLib Sums2_code AsanIMemset.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AsanIStrncpy () := KReplay.lz_vm "#$xFC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS7SumsLib7code_atK47Corelib7Numbers7BinNums1Z01!tKr<AsanIStrncpy>is!s/%_wordsI!tW+4Init5Logic3and00!sA82eq!s@49Datatypes6option00I45stdpp9bitvector;definitions2bv00!uy>N02!sD=8positive!sKI3C4ELinuxProcessSemantics?!s<2>Riscv!sE+:fetch!vC$!wUr5Hoare3at_K!vfC!xxs:Sums2_code7W_64e10C56Stdlib6ZArith6BinInt1Z3add!ze@2!tk~!tk%4!t0~!t0%8!t0~!t0%c!t0~!t0$20!t0~!t0%!wN~!wN%2!wN~!wN%2!wN~!wN%3!wN~!wN%3!wN~!wN%3!wN~!wN%3!wN~!wN%4!wN~!wN%4!wN~!wN%4!wN~!wN%4!wN~!wN%5!wN~!wN%5!wN~!wN%5!wN~!wN%5!wN~!wN%6!wN~!wN%6!wN~!wN%6!wN~!wN%6!wN~!wN%7!wN~!wN%7!wN~!wN%7!wN~!wN%7c!#K=74True00!#IB:5Riscv7Prelude5bvmap!#J;F1I!#F_>!wws8PropExec4getrK!#M9C1K!v%=1C!se@7Z_to_bv!#IT;2le!sB>t!#Ob9x00I!v2q6CatSim6msteps!w9~mkst!t'r!#S^0asanreflect_fx!t9r!#V>&4memk!u=~y7sealed!~Fs!#RR$:regs!sM%C4!z;&5Lists4List2In!uQ~y=!#XH'clob!z#{9u64_range!}XA;bv_unsigned!#T2<powK!}A;1!u9{6regupd!{%z2b_!u/|v_addiK!#]j;1K!#4l~02!xaA4BvWf!x=:q!#8<3!#[T4!#Ygr7SeqExec;step_add_at!#`i;4bool!#`D-!sF8!#[Z~D_!#ZP$!v_78eq_ind_r!yq{5!yq$!{yz8v!wD&!~g<>pow_pos_nonneg!sN<:pow!sJ&!wp=list01I!#7$&9micromega:ZM!s1';!t#%!uZ$!#fo=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t8J5!t8E7!wo<8B!uq&C!z`@CZ!sT$Checker_sound!#4LA1!sxA=!sx0C!zt<4fin!~i{!#Du2!#L_G6bv_eqb!taz6mc_lbuC:!#By|8ISTRNCPY3HMC!#99~_!#kYv!#D&+getr_same!#Pf=N00!#>e@5!x<$!#;,76!#;,$!#N\75False00!s_89!sC$_ind!sE83not!}iE3!~[I!#5zF3!wI{!#@Z$beq_ft!y_~!y_$2!#Qd|c_eq!#J4<eqb!sC<7eqb_neq!ti{8u8!#LM%9!~n}:!#Q<%_nz!#5'stepTac6u_Z2bv!#@G?1!#H>y!#3,$zero!wk{:!t0$other!{k~!{k%4!#5B<!#_O+!#5IA9bv_!#Ri%!#7Az!#LR&i!$+>Y8is_ecall!vo~!vo%8!#=^y5mc_sb!u5~!u5%c!u5z8sb_val_!#ZX{4btgt!#:6~p_bne_tk!wI~!wI$3!#MjF7!$1R?3!#Xw~s!#6Xs!#b=$7at!~@%!t'w>!#cB+_upd!#SdA2!#[,8or02I!s@;0!sZ<!vMy?!uH-refl!t3x6ret_o!{Ys7CatExec6wbytes!t+r!#?q/D!#g[&!#?y$_!t?%!#Lz~!#Lz&2MZ!uOsRefMemcpyLib:runs_trans!#4?~_!$>d$!t0~!t0$4!#7_z!#`&$i_0!xb~!xb,5copy8!#;${v_o!#D?r;!u>$Memset7align15!wR|step_lbu!t/{3rdn!#8$;3nat!#^_=!sE$1!#5?y>rdn_!#5C$_ou!#gN<6of_nat!#]R5;ZifyClasses;rew_iff_rev!sQB8or_morph!sNB5mkrel!#kb8!t8%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!x;@!#iM@3!#BCE6!#7g~4at_!{p|!#Y>+tk!z+=eqb_!#Vis!#FN4!#5g{6v_subw!t,{!#Q'$!t0v!vA5!#cZ{7!u:$o!#VF~!u8$!$HEs!#Yd&<!#UP$ndi_a!#aI~!u<%4!zi~andi!#g=;sym!#YZ@C!$7y%_!$,O-!#>J|9u_!#>Lx!#Ao/<!t2&_4087!uD~=!t6'!#d%v!y\58!t0~!t0%c!t0~!t0$!$N}s!#P^$@!#Qk,!#L&v!#Ry4mono!#Ir~!#Ir'9fill_loop!#<_<to_n!$+U=3su!#m0<3max!#Ap>@!#Dj$_!t2%!#n?>8max_spec!#A95!$+r:2!#sCC5Psatz06!sOK4!#t`=3Pol!$$;E!sp&2!u>N!$&mE4!yE~!yE,8MZ_final!t<o5WorldDTgt_!sd-_asan1M?loaded_segment!#Ym~yC!sZ$!$BP'entryC3!#:~%decidableEbool_!s5$e_eq_true_1!sN'4base:!sD&rel!s>'!$;V%=!s,%_eq_dec!#n_D!sN&!tS4;!tS-".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition istrncpy_words : list (bv 32) :=
  [W_64e10; W_64e14; W_64e18; W_64e1c; W_64e20; W_64e24; W_64e28; W_64e2c;
   W_64e30; W_64e34; W_64e38; W_64e3c; W_64e40; W_64e44; W_64e48; W_64e4c;
   W_64e50; W_64e54; W_64e58; W_64e5c; W_64e60; W_64e64; W_64e68; W_64e6c;
   W_64e70; W_64e74; W_64e78; W_64e7c].

Definition istrncpy_clob : list reg := [11; 12; 13; 14; 15].

Definition sealed8 : list byte :=
  [Z_to_bv 8 0x3c; Z_to_bv 8 0x73; Z_to_bv 8 0x65; Z_to_bv 8 0x61; Z_to_bv 8 0x6c; Z_to_bv 8 0x65; Z_to_bv 8 0x64; Z_to_bv 8 0x3e].
Definition strncpy_sealed_bytes : list byte := sealed8 ++ zeros 4087.

Lemma sealed8_nz : forall j, (0 <= j < 8)%Z -> bv_unsigned (b_ sealed8 j) <> 0%Z.
Proof.
  intros j Hj.
  assert (E : (j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7)%Z) by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst j; cbv; discriminate.
Qed.

Lemma align15_4087 : forall d : word, align15 4087 d <> 0%Z.
Proof.
  intros d H. unfold align15 in H. rewrite Z.land_lor_distr_l in H.
  apply Z.lor_eq_0_iff in H as [H _]. cbv in H. discriminate.
Qed.

Section ISTRNCPY.
  Variable segs : list Segment.
  Variable base : word.
  Variable mem0 : word -> option byte.
  Variables dst src : word.
  Variable rom : word -> option byte.
  Hypothesis HCODE : code_at segs base 0 istrncpy_words.

  Hypothesis Hsrc : rdn segs mem0 src 8%nat = Some sealed8.
  Hypothesis Hnul : rdn segs mem0 (at_ src 8) 1%nat = Some [Z_to_bv 8 0].
  Hypothesis Hsnw : (bv_unsigned src + 9 < 2 ^ 64)%Z.

  Hypothesis Hok : store_ok segs mem0 dst 4095%nat = true.
  Hypothesis Hnw : (bv_unsigned dst + 4095 < 2 ^ 64)%Z.
  Hypothesis Hdisj : (bv_unsigned dst + 4095 <= bv_unsigned src \/ bv_unsigned src + 9 <= bv_unsigned dst)%Z.

  #[local] Abbreviation CL := (fun r => In r istrncpy_clob).

  Ltac condv :=
    rwH; rewrite ?at_addi; unfold at_, v_addi, v_add, c_eq, c_ltu, bv_eqb, bv_ltu; imm_norm; unorm;
    first [apply Z.eqb_eq | apply Z.eqb_neq | apply Z.ltb_lt | apply Z.ltb_ge]; unorm; lia.

  Lemma HMC : cpyH segs mem0 dst src 8 sealed8.
  Proof.
    pose proof (u64_range dst). pose proof (u64_range src).
    apply CPYH.
    - lia.
    - reflexivity.
    - exact Hsrc.
    - cbn [length]. eapply (store_ok_sub segs mem0 dst dst 4095%nat 8%nat); [lia | exact Hok | lia | cbn; lia].
    - lia.
    - lia.
    - lia.
  Qed.

  #[local] Abbreviation MK := (memk mem0 dst sealed8).

  Definition MZ (k : Z) : word -> option byte := msetk (MK 8) (at_ dst 8) (Z_to_bv 8 0) k.

  Lemma MZ_final : MZ 4087 = wbytes mem0 dst strncpy_sealed_bytes.
  Proof.
    unfold MZ, msetk, strncpy_sealed_bytes, zeros. rewrite (memk_n _ _ _ _ _ _ HMC).
    rewrite wbytes_app. reflexivity.
  Qed.

  Lemma MK8_ok : store_ok segs (MK 8) (at_ dst 8) (Z.to_nat 4087) = true.
  Proof.
    unfold memk. pose proof (u64_range dst).
    apply (store_ok_at segs mem0 dst 4095%nat); [lia | exact Hok | lia | cbn; lia].
  Qed.

  Lemma at8_nw : (bv_unsigned (at_ dst 8) + 4087 < 2 ^ 64)%Z.
  Proof. pose proof (u64_range dst). rewrite at_u by lia. lia. Qed.

  Ltac get_code :=
    let HC := fresh "HC" in
    pose proof HCODE as HC; cbn [code_at istrncpy_words Z.add Pos.add Pos.succ] in HC;
    destruct HC as (C0 & C4 & C8 & C12 & C16 & C20 & C24 & C28 & C32 & C36 & C40 & C44 & C48 & C52 & C56 & C60
                    & C64 & C68 & C72 & C76 & C80 & C84 & C88 & C92 & C96 & C100 & C104 & C108 & _).

  Ltac mlbu F D jj :=
    chain_step; [reflexivity
      | eapply (mc_lbu _ _ _ _ _ _ HMC) with (j := jj);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; first [reflexivity | f_equal; lia] | imm_norm; lia | lia | lia | lia]
      | step_simpl]; vn.
  Ltac mk_at kk := match goal with |- msteps _ (mkst _ _ (memk _ _ _ ?a) _) _ =>
                     first [constr_eq a kk | replace (memk mem0 dst sealed8 a) with (memk mem0 dst sealed8 kk) by (f_equal; lia)] end.
  Ltac msb F D kk :=
    mk_at kk;
    chain_step; [reflexivity
      | eapply (mc_sb _ _ _ _ _ _ HMC) with (k := kk);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; first [reflexivity | f_equal; lia] | imm_norm; lia
        | gres; rwH; reflexivity | apply sb_val_b | lia | lia]
      | step_simpl]; vn.

  Ltac mz_at kk := match goal with |- msteps _ (mkst _ _ (MZ ?a) _) _ =>
                     first [constr_eq a kk | replace (MZ a) with (MZ kk) by (f_equal; lia)] end.
  Ltac mzsb F D kk :=
    mz_at kk; unfold MZ;
    chain_step; [reflexivity
      | eapply MmapSim.step_sb_at with (a := at_ (at_ dst 8) kk) (v := Z_to_bv 64 0) (b := Z_to_bv 8 0);
        [exact F | reflexivity | exact D
        | gres; rwH; imm_norm; rewrite ?at_addi, ?at_at; first [reflexivity | f_equal; lia]
        | gres; rwH; reflexivity | reflexivity
        | apply (wr_s segs (MK 8) (at_ dst 8) 4087 (Z_to_bv 8 0) ltac:(lia) at8_nw MK8_ok); cbn; lia ]
      | step_simpl];
    rewrite (msetk_extend1 (MK 8) (at_ dst 8) (Z_to_bv 8 0) kk) by lia; fold (MZ (kk + 1)); vn.

  Lemma fill_loop : forall (i : nat) regs (ret : word) k,
    ret_ok ret -> getr regs 1 = ret ->
    getr regs 11 = at_ dst (8 + k) -> getr regs 12 = at_ dst 4095 ->
    (0 <= k)%Z -> (8 + k < 4095)%Z -> (Z.of_nat i = 4095 - 8 - k - 1)%Z ->
    exists regs',
      msteps segs (mkst regs (at_ base 68) (MZ k) rom) (mkst regs' ret (MZ 4087) rom)
      /\ regs_agree CL regs regs'.
  Proof.
    get_code. pose proof (u64_range dst) as Hd.
    induction i as [|i IH]; intros regs ret k Hret H1 H11 H12 Hk Hkn Hi.
    - eexists. split.
      + mzsb C68 D_64e54 k.
        an C72 D_64e58.
        ab_ft C76 D_64e5c ltac:(condz).
        an C80 D_64e60.
        aret C108 D_64e7c ret.
        mz_at 4087%Z. apply mst_refl.
      + unfold istrncpy_clob. solve_regs_agree.
    - eapply (runs_trans segs _ (fun r => mkst r (at_ base 68) (MZ (k + 1)) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ dst (8 + (k + 1)) /\ getr r 12 = at_ dst 4095 /\ regs_agree CL regs r)).
      + eexists. split.
        * mzsb C68 D_64e54 k.
          an C72 D_64e58.
          ab_tk C76 D_64e5c ltac:(condz).
          mz_at (k + 1)%Z. apply mst_refl.
        * post. unfold istrncpy_clob. solve_regs_agree.
      + cbv beta. intros r1 (R1 & R11 & R12 & AG).
        destruct (IH r1 ret (k + 1)%Z Hret R1 R11 R12 ltac:(lia) ltac:(lia) ltac:(lia)) as (r2 & RUN & AG2).
        exists r2. split; [exact RUN | eapply regs_agree_trans; eassumption].
  Qed.

  Lemma copy_iter : forall regs (j : Z),
    getr regs 10 = dst -> getr regs 11 = src -> getr regs 12 = Z_to_bv 64 4095 ->
    getr regs 13 = Z_to_bv 64 j -> (0 <= j < 8)%Z ->
    exists regs',
      msteps segs (mkst regs (at_ base 8) (MK j) rom) (mkst regs' (at_ base 8) (MK (j + 1)) rom)
      /\ getr regs' 10 = dst /\ getr regs' 11 = src /\ getr regs' 12 = Z_to_bv 64 4095
      /\ getr regs' 13 = Z_to_bv 64 (j + 1) /\ regs_agree CL regs regs'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AsanIStrncpy ()) [] "#%RBp%1p%2p%3p%4p%5p%6p'2p,5HCODEg0000p,4segsp,4baseg001OS10g001mO4g003XS11g0043S12g004MS13g004oS14g005RS15g0060S16Q!s%-g006US17O1O1S18O1S19O1S1:O1S1;!s<%<O1S1=g007:S1>!tY&g008<S1?!ta&Q10O2O2g009US1@Q1<g00:7O2O3S1AQ11Q12Q1=Q!sf+Q!sa+g00;YS1BQ!uG$<6S1CQ!tX%DO2S1EO2O2Q!sy'<T!sy%F!sy@Q1BQ1EQ!sg%G!sg0>6S1H!sj%I!sjEG!sj&J!sj0?XS1K!sj%L!sjEJ!sj&M!sj0A:S1N!sj%O!sjEM!sj&P!sj0B\S1Q!sj%R!sjEP!sj&SO2S1T!sm-D>S1U!sm%V!smES!sm&WO2S1X!sm-E`S1Y!sm%Z!smEW!sm&[O2S1\!sm-GBS1]!sm%^!smE[!sm&_!v70Hd!sg%`!sgE_!sg&a!sg0JF!sg%b!sgEa!sg&c!sg0Kh!sg%d!sgEc!sg&e!sg0MJ!sg%f!sgEe!sg&g!sg0Nl!sg%h!sgEg!sg&i!sg0P!z]&j!sgEi!sg&k!sg0R0!sg%l!sgEk!sg&m!sg0SR!sg%n!sgEm!sg&o!sg0U4!sg%p!sgEo!sg&q!sg0VV!sg%r!sgEq!sg&s!sg0X8!sg%t!sgEs!sg&u!sg0YZ!sg%v!sgEu!sg&w!sg0[<!sg%x!sgEw!sg&y!sg0\^!sg%z!sgEy!sg&{!sg0^@!sg%|!sgE{!sg&}!sg0_b!sg%~!sgE}!sg%20!sg0aD!sg$21!sgD20!sg&2!sg0bf!sg%3!sgE2!sg$!sd0d!#9g$24g00ejS25O2S26O2S27O2S28O2S29O2S2:O2S2;O2S2<O2S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2!tz$EO2S2FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2Pg00fFQ15g00g2S2QQ16Q!#>I%2RO1S2SQ14Q15!s>$;O1S2TO1S2UO1S2VO2S2Wg00gWS2XQ12Q2Vg00h5S2Yf1g00iRS2ZQ2SQ1CQ16Q!sw%[O1S2\g00j5S2]O3S2^O2p,3dstO3S2_!sn%Q2Yf2Q!sd+2Q!sd$O1S2`Q!s\%a!s\$srcO3S2b!s\,3Q!tB/16Q2Q!uH+cO1S2dO1S2e!sl&fO2g00jQS2gQ2U!t9'!s%@!ss'hO1S2iO1!s$%S2j!s1'O1S2kO2S2lO3S2m!ti,4!uG1!t\$nO1S2o!t\&pO2Q!tW$f3!yE%qQ11g00k7S2rQ10f4!t}$kSS2sf4!uY$9O1S2tO2O2S2ug00koQ2WQ2W!s_%lIS2v!zc&g00mhS2wg00oES2xf7!zu-2tO2S2yg0110S2zp,4mem0!w]%g012LS2{f6O4p,3romO5Q2wQ2xf0Q2yQ!sU2Q2{Q1Bf6!tm$7O1O2S2|!s`,O!|O'!v2%0Q!xn1}!sD3!xV0~!sD3fO2Q!w-$30!sA3pO2S31!vn%Q2|O2O3g0140S32Q14Q2SO1S33g015PS34Q33f0g015gO3i201rpB0120S35f7f0O3!~-%O2O2i215regs'!sH$1O2pB1000!s+;i221jpB1122i234regs!s4$3S36f0Q1AQ2P!u1$FQ2OQ!s:%!s1$11Q1IQ2N!s:&!s1$11Q1LQ2M!s:&!s1$11Q1OQ2L!s:&!s1$11Q1RQ2K!s:&!s1$11Q1VQ2J!s:&!s1$11Q1ZQ2I!s:&!s1$11Q1^Q2H!s:&!s1$11Q1`Q2G!s:&!s1$11Q1bQ2F!s:&!s1$11Q1dQ2E!s:&!s1$11Q1fQ2D!s:&!s1$11Q1hQ2C!s:&!s1$11Q1jQ2B!s:&!s1$11Q1lQ2A!s:&!s1$11Q1nQ2@!s:&!s1$11Q1pQ2?!s:&!s1$11Q1rQ2>!s:&!s1$11Q1tQ2=!s:&!s1$11Q1vQ2<!s:&!s1$11Q1xQ2;!s:&!s1$11Q1zQ2:!s:&!s1$11Q1|Q29!s:&!s1$11Q1~Q28!s:&!s1$11Q21Q27!s:%!s1%11Q23Q26!s:&!s1$11Q24Q25!s:&!s1$2WQ2XQ2_Q2bQ2mQ2qQ2ug017QS37!|F&1!s_$rQ10g0193S38Q2U!sB&2S39O2Q2sQ39g019]!#5p&!#4u$3:Q1CQ2TO1S3;O2S3<O2O2Q!t%$src!t%-Q!s|'srcO2S3=!s|&=Q!sZ%g01::!#4''Q!#3~'!#31%9!#318f8O4S3>!#3^L8!#3^,3?O4S3@!#3a0!#3I$!#31$!~t/!~j+3?O2S3AO3Q32Q35f9!~>1!~5%g01:TS3BQ!s%'f8!#9O/2h!v]%C!#7a$3DQ1?!v:%f7O2S3EO3S3FQ3D!tC'8Q15!#7U$3Gg01<3S3HQ2{f7!tD%S3IO3S3J!#8q,iO1S3K!t-&L!t-%dst!t-%MO3S3NQ2pg01=MS3O!#9/%!sC$P!vB/QO3S3Rg01>lS3S!w^48!w^:7O4S3T!vy'S3U!sV%Q3R!wb=7!tF/VO4S3W!sg,X!#8H0!so$^O2S3Y!#8L'3Z!sH4aO2S3[!#8P'3\!sH4fO2S3]!#8T%^!sE4pO2S3_!wL'VO2S3`O3S3a!xl&8Q3RO3S3bO2S3!{?$dO2S3e!{7$?GS3f!vN'!uy,!x{,!xn$g01@fS3g!s7%O2dO3S3hQ3EO3Q3OQ2!#G:%3iQ!vo/jQ3Xg01AIS3kQ13Q2VO1g01AcS3l!s3$O2S3mg01BES3nQ2x!tV&!wx%!sp'Q1HQ3h!t\&2`Q2]Q!tW%2`!tW$!s@'o!s@-o!tq&oQ3Ep+01_Q3kg01ChS3pg01DHS3qO2S3rg01DhQ!s-$FJS3sQ2V!wP%Q2V!#Cv&1FhS3tf0Q2Yf9!w5$O2S3u!{u,8O2S3vO3i241b!|k$4Q!sq$Q3P!sn+Q3t!sU&0O2Q3vO3!sP%g01HFS3w!|i'g01IfQ3:Q!#4[$xQ2sQ10Q3:O2!#4T&;!#4F$10Q3<O2S3y!#<|-S3z!sN':O2S3{Q25g01JN!sz%f1!tG$000i252Ha!tS$5S3|Q!sP$!sa'<!#>3,!sF$}Q2Xg01K2S3~g01KRS40!x<$L>S41Q!s3'^Q2Xf1O2S42g01M<S43Q2X!sB$MZS44g01N>S45!s;'NiS46g01OHS47Q47g01OhS48g01PHS49Q!sQ&Q46Q!sG$Q!sB%lS4:!sB:QPS4;!t|%R;S4<Q2XQ10O2S4=g01R^S4>g01SE!s>$7O2S4?O4g01ShS4@O7S4AQ!t&9Q!s}$Q4?g01THS4BQ!t'%2tO2S4CO4Q!sf%DO7S4EQ3lQ47O1Q!u;9Q!t5EQ4Bg01To!s4$!t8$!xs%UO3S4F!t=+GO7O8g01UR!st,8O2S4Hg01V4f0f2Q3kQ!{_$VfS4IO2Q12!s6%WFf0f2O2Q4IO3dg01X2!vM%f1O3O4S4Ji264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!ym$9!sr$!#<K%f!wI$KQ2sf0!vQ&LO2S4M!sH,!yN$NQ2sf1!{@%4O!zE09f0f:f5O2S4Pi2:7__arith!tH$:i2;8__sat109!s8$;i2<!s8&10!s8$<S4QO3Q2Yf8!#64$4Rf3O6!s7&aO2S4Sf5O6O@!}u&!#RS0t!#RS%Q2V!#9Z2Q3Bf9Q3D!~6$S4Tf0Q!#>02!#<U'Q4T!#;{/3GQ!#;n$!w{$UO2S4VO2S4WO3S4XQ!#;^-!sH$YO3S4ZQ2pQ!#;Y'!s>$[!#:9,4\O3S4]Q2yQ!#>{+S4^!#3{&Q!#8B+!tk&F!#MA-eO2S4_!#7r,Q2wg01XQS4`Q3pQ2Wg01Z7S4aQ2S!#7C+10!#=a$4bO3Q3F!ue$FQ3hQ3IO3S4cn010!s#$20001Q3OQ4!#bx%4d!t;/3XQ3mg01Zd!ts&!#<x/!#7F&tQ2{g01\BS4eQ3FQ4_!#8~&K!tB$!td$15Q2dO1S4f!tl%Q3gQ!s2$!#8o$4gf7f7f7p+01[!#8U$]k!#7b&E!#7b'f0!#7W,Q3k!sE%O2Q2Y!uX$DO2g01_MS4hf8!xu$E!|q$3Q3DQ4bO3S4ig01`oS4jQ14f0O1Q14f1O!#ZJ'4f2O1f1f0O3!tA$XQ38f3!}Q$!s/$1O2O3!#8/%4k!sI,2f1!sI%2f0O2!sc%14f3O1!sA$3S4l!s\%Q4l!s\,4f3!s\%4f2!t#,g01aMf2!tT%f1n20!wv'12!s-%0i2=2b!#Dn$=i2>2b!~G%>i2?1n!s1$?S4mQ!u\44k!}w$=!s+$>!s+$?S4nf0!yV$DQ4bf1O4!to+!s<%O2S4o!s4&4bO2S4pO3g01b1S4q!sO$CQ2XQ2Xp-0f0g01bMS4rQ25Q4ri2@1zn0112@0003!u@&!s'$i2A1e!tz$AS4sQ2]!#4K$6Q4rg01bjQ4r!#4Z$ti2B2H1pB212Bi2C2Hc!s2$C!s8%!si$Cg01cIS4uQ4iO1eS4vO4O6Q3xQ3zQ3|Q3}!tw$~Q40O1Q!#;o%Q42Q!#;^%!#8R?g01cbS4w!#8]&=!uu$dES4xQ4?!#8O%Q4HQ4J!#7E$!#79$!#70$!#7$,!#7z$Bf0!{^$f0!x_$!#6M%O!uV%:!#61$!#5}&y!u8O4!u89!#;Hg>Q!#<G'O7O8!ucE!#9F$4NQ2rf1Q!#[~$!#99-Q4P!ug5!ud/p-0!ugZ!u\;g01dl!sB7f3O6S4zO7S4{!vK,A!u]Ci2D4__p!}1%DS4|!u%&11Q4K!#<3$}Q4N!ul/!s+$DS4~f0Q2sf:!v7$f:f5O3S50!xp651!v2~Q4zQ4DO7S52!um,!xx@!{i+!#CT$!#;-&O3S53!y;1!vZB!vR%!vO+f1Q4LO2S54Q2rQ1Bf1!#<3,55!vE$!vf5f0!#@?%:!vc,6!vc77OI!#?07e!#?0:4`Q4X!#>{0!#=K+S58!#=N04`Q3J!t%/CQ1:O1S59O2S5:!#=V0!sT&3OQ5:!#<c$5;!#Nl-5<!#<f'ePQ4`!#Oz'JQ!sq-Q1N!#>-1!#N1%!#<@&5=!#<e&nO1S5>!#VK&dO1S5?O1S5@!s[&5>Q5@!s[$p+01W!#<l$g!#MP'I!#<l%3pg01hVS5Af0Q2YQ4XQ4b!#Z`$q!#=%+s!#Rn&F!#8y$5B!se+Q5AQ4W!#N4$!sX+S5C!s[+f8!sZ&DQ!s<,!#jK$0O2S5EQ5!#9_%!#=D%!ta$j3S5Ff1!s~+Q4u!#6h$!#<g$O1S5G!#<i&!s@'1f0O3O!sj&Q5F!#=U&q!#=r'5HQ5G!sF,!#>@%q!#=9,jP!tC%f0!#=78E1y!uY$Ei2F1x!s1$FS5I!u7&5H!{%$E!s+$FS5Jf!#^4%Q4WO2!s1&5EO2S5Kg01k1Q4U!#^`-4V!#Q2$4VQ!#n=+T!#m&%5L!w^%sQ!#=\$!#FX'9O2O2S5M!}|$!v''0Q5KO3O!#4u$!#H@$X!yi$!sJ,!sk0:O2!#:[$!sY'g01lRf9!#:IpE!#9[Ps!#9[7f0f<f7O2!~r5O2Q!vw$n9S5NQ10!u30!u02g01oWS5O!u#&!#>oEQ4=Q4>Q4=!#>ZA!x;&!#>L$!ts5!tc?Q!t^TBQ!#Qc'!t^<3y!tV7O3O6!zQ&!}F%5!$2}$5NQ5M!ts04|Q!#:z%!yI0<!z6%PQ5LO2Q5Pf3O3!ueA!#;0v!#U<C!#:u%!|M$!#@z&!zP,G!#:rT2sf0!su%2Q4O!#:_<Q5P!v6>O3O!t<%B!sD&B!#6O+3IQ5E!#4I%eQ5Dg0205f8O1O6Q5Bg021VS5Q!#L{'4b!sa$3Q4bQ3DO3S5RQ4mQ!#Ix&!s<$!#Ix,4pQ4oO3Q!#I]$!~r%!#I]%!#IU$Q4r!#IS8!v&$AQ2]Q3C!#IK%Q4!#WB$B!s+$!#I3/Q4uQ5RO1eS5SO5O6Q2YQ3JQ4bO2Q5Q!#OA$Q3IQ4bQ!sG03DO2S5TQ4h!sJ-vO4S5UO6O>!#>2659!#>2&!#=\F6Q2[!#6Q$VO2S5W!#=a5BQ!#ji'3K!#<v+3K!#<v%XQ3M!#et$5!$9=%5Y!#>-/Z!#>-$Q3n!#>+1!t<,Q1QQ5X!#e7&\!#e7,\!#eQ$3oQ3Mp+01SQ3rg0239Q3r!#<|/2^O2S5[Q!#d5,!#=^'!#dy$Q4Y!#=++\!#=+-!sb%]Q!s<-!sy$pO2S5^!sy/!#eq%^O2f0!sx2_!sb&4RQ!s2'!#l@&!sf+u!sX-!#f8:dst!t&2Q3w!#nn&Q4QO3Q!#\=%5]f6O6Q5^Q!{h-2p!{h&2p!{h&`!{h/!s<$!#Rb3!u`%a!{s/2o!{s/4rg024[S5b!|'1i2G1p!|0$G0003!|-,00S5c!|L412G!s'$!|L%S5d!|OP`!|O$eO5S5f!|1+!u1%g!|U02pQ!sM%hO6Q5[!v=0^!v='^!v=&i!v=0^!v=8!y6$j!v=0\!v=1Q!v8'!s1-!s9-!vN$!vF;k!#3o,!sE&!vG'00S5l!sB<!v~B!v{Pi!v{$!}g$n!v{,!uo$o!v{1^Q!sM%p!#cG:5V!#K=>Z!#K=:!#4\4N!s~-5@O2!#4L5pQ2WQ!#aU%oQ5=O3Q3NQ3B!s+$oQ3O!u@$NQ3oO2g025@S5qQ4fQ2ZQ4f!#NB&!#`>,!#NS&dO3S5rO2O2O3!#b,,1!#b,$1T!#5@%s!#b,525h!#5?-NQ1T!#5?,U!te$oQ5rp+01O!#jP&27JQ1UO1!tt$8JO=!vw&5g!vc73BQ!#ep&f0Q!uH9!#|w%3Q5s!#OM:t!t3'^Q!s2+4R!s2,3P!s2,1X!x<8]!x<MRQ1X!x06R!vo$X!vo&uQ!#{/,5v!vr+9l!#eyBQ4e!t2%!w0'YQ5XQ3hQ!#eR$Q3Ip+01K!#96$;I!#88,NQ3LO2S5wQ!#e^,!#8%-x!v-'MQ5x!#em&MO2Q5wQ4hQ3JQ3LQ3M!#3`%3L!#ea$5y!#3`-!s<$!#b[4!tG$zQ4p!#3`'3KQ!#ad1!}qCyO1eO4!}k&R!sz$!}h$N!y8$QQ3L!th,2pO3S5{!th22p!th-5zQ5a!t]/!#5?85c!#4e>!#8IC|Q2]Q2o!uYJ{O1eO5O6Q4y!x#1!yK$}!x#0W!x#,~!{G'TQ!s2+3I!s2$!x3%IO2!sC$UO6Q5}!vT$!x;'3D!vT'DQ3LO3S60!vT0DQ3L!#Dy-oQ5z!vT,C!vT3k!v0C6!#45$K!v0I60!v0'!xc&D!xc3!u5-!xc$62!u52!xc04o!xc0CQ!t]%!wgK62!t]&g02<k!$0[%Q51Q57OJ!#3H&\!#3H<@!#4N663!#3K7\!#3%,!s=+g02>KS64Q1\Q5qQ5>Q2ZQ!#[\'!$EU+6Q!$DL-O1S65!#[m+65!#8G$66!#V^$W!#8%3?!#8%/!t[0Q1]!#F?&e!#F?,e!#F?'66p+01G!#4/$AL!zM'QQ!#\/-2YQ4]Q2f!#E7%!#\i7N!$0x$67!s`/f0Q4\!#\i068!s[-J!s[&9Q!s=0F!s=&:!s=/f8!s<&;!s<-l!s2'XQ2kQ!#l]$!#\'$0!#SB/1B!#[/&[O2!#dq,2!#_20!#Z#%f7!sq/Q2k!sr2f0!si/S6<!sl8Q3V!sm2!v\1@Q5IQ5Jf0!t/$?!#T7g!#gz+g02Bn!#T&8!#TA?!$'[$kO2S6=Q4xQ53!#TD&6!#T9O5!}{'2kQ55O3Q4r!$0w-!#gx7;O2f;f6O!#T=7!~<%!wP&3`!#XX$3V!#Wfh{!#kQI=Q4>!v1-!v/O4}!#Vu&5!#ju6Q5!#\zA!y&f!uSA53!#]E/!x\S2sQ55!$5R2!uS+!#m85!#]w,3PO2S6>Q5Nf7Q!#q4i!um/G!uCS!#[~6!u;:S6?!#`7+l!zU%2k!#a|p>Q6!#c\I2k!#c\~Q2XQ6!#c\I2s!u}$<!t^9!xk$!#9W+lQ3Q!#_7'6;f4O6Q6:!#S&/f!#>y%2f!#S&$6@!#S&/f!#S&7fO2S6A!#S&/eQ!#S&<k!#R4~!#R4&6@O1eS6BO5S6CO6Q69!#R%0fQ!sB%DO6Q67!#D,/!u{0LO3S6E!u{3!#D,-6A!#D,-2eQ!#CUQEO1eO5S6FO6Q3]!#CP/!tX/!#CP$G!tX2!#CP/6A!#CP-!tX+!#CPKG!tX&HO6Q3_Q4h!tX,!#\G'4bO3S6I!#\G1!#LN/5a!#LC-2o!#LCQ6IO1eO4S6J!#co:1[g02CRQ5?O1S6KO2O2Q63g02D!$}7&Q3XO2Q3OQ1\Q6KO2g02EOS6L!sk+[Q6K!|+$!#Sf3RQ!#Dy$6K!#D62O3eO7Q5uQ!sn-WQ1D!sn25v!sR,s!sR/S!sR5!tB+!#VM2O3e!#`z'^Q5fO6Q5gQ5h!#Il%NQ2p!#Il%!zt+!#a4-!zt$M!#a42L!wk1!zt/!#a%1Q!#\i+!}B?!{IKM!#JA%O7Q5Y!v1-!#[u$!v]2Z!v],;!sR/9!sR6<!sR+4d!sR-!$%4$!w174cQ!$=_2!sf%3i!sf/t!sf53j!sR,SQ3ZQ3e!#Hg0^O2S6N!#QF,!$SX&!v#$4S6O!#QI&oQ!s2,[!s2-]!s2+!#ge%6O!#Qd$!$\4&!#fv'[Q5nO6Q5oQ5pO6Q6N!xy1!#cp-!xy$P!#cp2!xy0j!xy0\!#4oRP!#QF&3Y!#4l0!tU-!#4l$Q!tU2!#V{0j!#4l/\!#4lRQ!tU+SQ3\Q3d!we1aO2S6R!we1src!we,S!#MI0!sV$TQ!s=0F!s=&U!s=,4S!s2+!#]%%6S!w{+srcO2Q!$I$$Q6U!#<X/a!v;'a!#<X%V!v;0a!#<X7!tL$W!#<X/`Q!#jjP6VO1eS6X!vI$6T!#;\0aQ!s?'R!yh1!t|/!yh$Y!t|3!#;Y/W!yh0`Q!#\69lQ!#\6\!zaPY!y2+[!za1!uN-!za%Z!uN2!#<O0W!za0`Q!#]bP6Z!za/^Q3c!y[&!#T~'2Vf0Q2l!zS,[!sH'9Q!s2,:!s2-;!s2,2l!s2$k!s2%O2!#Ci,!#A9&!#@}&!#?S&!#>%$SQ3aQ3b!sm&!#W='!$Js$A!#W,/!#Td+2VQ6<!sE,@!#_>&`O2Q6>Q6?!#EQ$!sw%3`O3eQ3_Q6JO6g02FlS6\Q33Q!$rR'2HPS6]!wQ&!s/&f!s/'p!s/&3D!s/'LQ3~Q33O1O3!s$'S6!#\-&0S6_f8!xT+g02I0S6`Q6Zg02IJS6aQ6GQ6!xj+p!xj&bQ6aQ62Q6aQ5{Q4r!#Vv$cO2S6dO2Q6`!s]$dg02IdS6eQ6bQ6cQ3k!sk%O2!tV%!uJ%!u'$^O3eQ6\Q!t]%!|['6`Q6Y!t9$E!s+$M!s+$0!t_,3L!|s&f!tS$S6gO2S6hO2S6i!tV&EQ6i!s/$MQ6h!s/$0Q6gQ6eQ!s[$!tc&3L!tc'!tg-3L!tg3!~]'6`Q6V!t[$@!uz$`!ta-D!#4T%j!tu1DO3!tr&kO2S6lO2S6m!tr&@Q6mQ6`!sn$l!ti$jQ6k!ti'D!ti,!tg'D!tg%S6n!tj'!#6,'6ng02J>!s;$O2O7!s$%Q3beO4!s$,i2H2H!#Lv$Hi2I1H!s1$Ii2J2Hj!y1$Ji2K3H1!y>%Ki2L3H1!$P;$Li2M3H1!$7_$Mi2N3H1!$'r$N!s+$!sL%3i2O2_H!s2$Oi2P4C10!#R<$!$;:%n21!$+Z&12!#sC%!sF$Ii2Q4C104!s4$Q!sT+1!sT;R4C1!s4&R!sTES3C96!s3$S!sSET3C9!uF%T!sSEU3C8!uY%U!sSEV3C8!uX%V!sSEW3C8!s3%W!sSEX3C7!uW%X!sSEY3C7!uW%Y!sSEZ3C6!uW%Z!sSE[3C6!uW%[!sSE\3C6!s3%\!sSE]3C5!uW%]!sSE^3C5!uW%^!sSE_3C4!uW%_!sSE`3C4!uW%`!sSEa3C4!s3%a!sSEb3C3!uW%b!sSEc3C3!uW%c!sSEd3C!#\R%d!sSEe3C2!uW%e!sSEf3C2!s3%f!sSEg3C1!uW%g!sSEh3C!#4$%h!sSEi2C!uV%i!sR'0!sR<j2C!uU%j!sREk2C!s2%k!sR=i2l2H!#@Z$lo").
Qed.

  Lemma copy8 : forall regs0 rr,
    regs_agree CL regs0 rr ->
    getr rr 10 = dst -> getr rr 11 = src -> getr rr 12 = Z_to_bv 64 4095 ->
    getr rr 13 = Z_to_bv 64 0 ->
    exists regs',
      msteps segs (mkst rr (at_ base 8) (MK 0) rom) (mkst regs' (at_ base 8) (MK 8) rom)
      /\ getr regs' 10 = dst /\ getr regs' 11 = src /\ getr regs' 12 = Z_to_bv 64 4095
      /\ getr regs' 13 = Z_to_bv 64 8 /\ regs_agree CL regs0 regs'.
  Proof.
    intros regs0 rr K A B C D.
    Ltac cp_iter :=
      match goal with
      | K : regs_agree _ ?regs0 ?rr, A : getr ?rr 10 = _, B : getr ?rr 11 = _, C : getr ?rr 12 = _, D : getr ?rr 13 = Z_to_bv 64 ?v |- _ =>
        let jj := eval vm_compute in v in
        let jj1 := eval vm_compute in (v + 1)%Z in
        change (Z_to_bv 64 v) with (Z_to_bv 64 jj) in D;
        try change (memk mem0 dst sealed8 v) with (memk mem0 dst sealed8 jj);
        eapply (runs_trans segs _ (fun r => mkst r (at_ base 8) (MK jj1) rom)
                 (fun r => getr r 10 = dst /\ getr r 11 = src /\ getr r 12 = Z_to_bv 64 4095
                           /\ getr r 13 = Z_to_bv 64 jj1 /\ regs_agree CL regs0 r));
        [ destruct (copy_iter rr jj A B C D ltac:(lia)) as (r' & RUN & B10 & B11 & B12 & B13 & K');
          exists r'; split; [exact RUN | repeat split; try assumption; eapply regs_agree_trans; [exact K | exact K']]
        | cbv beta; clear rr K A B C D; intros rr (A & B & C & D & K) ]
      end.
    do 8 cp_iter.
    exists rr. split; [apply mst_refl | repeat split; assumption].
  Qed.

  Theorem istrncpy_run : forall regs (ret : word),
    ret_ok ret -> getr regs 1 = ret ->
    getr regs 10 = dst -> getr regs 11 = src -> getr regs 12 = Z_to_bv 64 4095 ->
    exists regs',
      msteps segs (mkst regs (at_ base 0) mem0 rom)
                  (mkst regs' ret (wbytes mem0 dst strncpy_sealed_bytes) rom)
      /\ regs_agree CL regs regs'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AsanIStrncpy ()) [] "#'|&p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3p,5HCODEg0000p,4segsp,4baseg001OS10g001mO4g003XS11g0043S12g004MS13g004oS14g005RS15g0060S16Q!s%-g006US17O1O1S18O1S19O1S1:O1S1;!s<%<O1S1=g007:S1>!tY&g008<S1?!ta&Q10O2S1@O2g009US1AQ1<g00:7S1BO2O3S1CQ11Q12Q1=Q!sl+Q!sg+g00;YS1DQ!uM$<6S1EQ!t^%FO2S1GO2S1HO2Q!t#'<TS1I!t#%J!t#@Q1DQ1GQ!sm%KO2S1L!sm->6S1M!sm%N!smEK!sm&OO2!sj-?XS1P!sj%Q!sjEO!sj&R!sj0A:S1S!sj%T!sjER!sj&U!sj0B\!sg%V!sgEU!sg&W!sg0D>!sg%X!sgEW!sg&Y!sg0E`!sg%Z!sgEY!sg&[!sg0G!yB&\!sgE[!sg&]!sg0Hd!sg%^!sgE]!sg&_!sg0JFS1!u<&a!sjE_!sj&bO2S1c!sm-KhS1!tY&e!smEb!sm&fO2S1g!sm-MJS1h!sm%i!smEf!sm&jO2S1k!sm-NlS1l!sm%m!smEj!sm&nO2S1o!sm-PNS1p!sm%q!smEn!sm&rO2S1s!sm-R0S1t!sm%u!smEr!sm&vO2S1w!sm-SRS1x!sm%y!smEv!sm&zO2S1{!sm-U4!sj%|!sjEz!sj&}!yH0VV!sg%~!sgE}!sg%20!sg0X8!sg$21!sgD20!sg&2!sg0YZ!sg%3!sgE2!sg&4!sg0[<!sg%5!sgE4!sg&6!sg0\^!sg%7!sgE6!sg&8!sg0^@!sg%9!sgE8!sg&:!sg0_b!sg%;!sgE:!sg&<!sg0aD!sg%=!sgE<!sg&>!sg0bf!sg%?!sgE>!sg$!sd0dH!sd%@g00ejS2AO2S2BO2S2CO2S2DO2S2EO2S2!tH$GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\g00fFQ15g00g2S2]Q16Q!#>m%2^O1S2_Q14Q15!s>$;O1S2`O1S2aO1S2bO2S2cQ2bg02KcS2df0O!v9$2bg00h5S2ef2g00iRS2fQ2_Q1E!t&$g00j5S2gO3S2hO2f1O3S2i!s_%Q2ef3Q!sU,6Q!tU%jO1S2kQ!s[%lO2p,3dstO3S2m!s_,4!s_,2]!s_&nO1S2o!s_&pO2S2qp,3srcO3S2r!sb,5!tC016Q2]!v#+sO1S2tO1S2u!so&vO2S2wg00jQS2xQ2a!tB'!s%@!sv'yO1S2zO1!s$%S2{!s1'O1S2|O2S2}O3S2~g00koS30Q2cQ2cQ11g00lIS31!z5&g00mhS32g00oES33f7Q1@p,4mem0p,3romO5Q32Q33f0f6g02M?S34!sG,dstg02N]O3S35!sW'O3g0140S36Q14Q2_O1S37g015PS38Q37f0g015gS39O3i201rpB0120S3:f7f0O3O2i215regs'!s@$1O2pB1000!s+;i223retpB1122i234regs!s4$3S3;f0Q1CQ2!#>p$JQ2[Q!s:%!s1$11Q1NQ2Z!s:&!s1$11Q1QQ2Y!s:&!s1$11Q1TQ2X!s:&!s1$11Q1VQ2W!s:&!s1$11Q1XQ2V!s:&!s1$11Q1ZQ2U!s:&!s1$11Q1\Q2T!s:&!s1$11Q1^Q2S!s:&!s1$11Q1aQ2R!s:&!s1$11Q1eQ2Q!s:&!s1$11Q1iQ2P!s:&!s1$11Q1mQ2O!s:&!s1$11Q1qQ2N!s:&!s1$11Q1uQ2M!s:&!s1$11Q1yQ2L!s:&!s1$11Q1|Q2K!s:&!s1$11Q1~Q2J!s:&!s1$11Q21Q2I!s:%!s1%11Q23Q2H!s:&!s1$11Q25Q2G!s:&!s1$11Q27Q2F!s:&!s1$11Q29Q2E!s:&!s1$11Q2;Q2D!s:&!s1$11Q2=Q2C!s:&!s1$11Q2?Q2B!s:&!s1$11Q2@Q2A!s:&!s1$2c!}|$!#4/$2iQ2mQ2rQ2~g017QS3<!#34%1!|Q%k7S3=Q10g0193S3>Q2a!sG&2S3?O2g00kSS3@Q3?g019]!~r'!}t%3A!~J$`O1S3BO2S3CO2O2Q!t3$src!t3$Q!t-$Q!t%'srcO2S3DO2Q3@Q3DQ3CO2S3EO2g01b1S3FQ2bQ13!#6i&9O1S3GO1S3HO1!|3%S3Ig02PNS3J!#3q/16Q!#3E&S3K!s,%LO1S3MQ3IQ!#3A,Q!#3<'!~p&:!#32=9f1!~m,Q36Q3:f:!~;%!~2'i241o!s3$4g02R6S3N!t-18Q1@g0110S3O!#3y112LS3PQ10O4S3Q!t8'S3RQ2c!tR'!#<A-E!v1&SO2S3TQ!sY/U!#4+$!uZ&!#7t'0Q!#8s/3V!sD3pO2S3W!#8X'3X!sG3vO2S3YQ2}O3S3Z!sD3!#9]-sO1S3[O1S3\!#8l$3]O2S3^Q!#8g%0O2S3_!vf+9!vf%!s$%S3`!u7,!wD'8Q3M!uX'i252r!w;%5!sg&8!yM$::S3a!xL=9Q1@!vG-Q3UO3Q3`O2i262r1!sw$6g01:TS3bf8Q3]Q3_O3S3cg01>lS3d!sy/R!s|%Q3cQ!wF2eO3!v:/Q3c!w@$S3f!wC,g!sH4!wD$h!wD,i!sH4!wE$j!wE&k!sE3!w$%l!u%&m!v7'Q3!st$nO2S3oO2S3!t6$q!vN$?GS3r!uG3f8g01=MS3sQ1@!#C|$3t!uV0uQ3eg01AIS3vQ13Q2bO1g01AcS3w!s3$O2S3xg01ePS3yQ33!t1&!{e$!sp+Q1B!yJ&2uQ2gg01@fS3z!s7%O2dO3S3{!yl'0Q2gQ!sC%10!sC&|Q2fQ15Q!y~%}!#@4/3[!#>{'3~!sb&3}Q3~!sb$p+01gQ3vg01ChS40g01DHS41O2S42g02S]g01FJS43Q2bQ3_Q2bQ12Q!sO$hVS44Q2ef9!wW%45f0O2Q41O3i271b!y\$7Q!sa%2}!sa+Q44f0Q3_!sR&!sM+g00gWS46Q2|Q46!t5+j3S47f!#6,%!s]$S48!t6+81z!sg$8Q43!s\$0!sb+Q47Q2|!tb+!sM%S49Q46!sJ$1!sM+f1f0O2S4:!sO$g01cIS4;!sE$6f!#EX$4<O1S4=!#6m$Q!sC+1f0O3S4>O!ss-2f!v]$?!tD&1000S4@Q4=!sI,3f2O2S4A!sI-g01jP!tW%f0n20010!s#$12!s-%0i291y!u;$9i2:1x!s1$:S4B!uF&4@pB1129!s+$:S4Cf0Q2|!#:g$IfQ3AQ3BO2S4DQ3@Q10Q3AO2!#:$&B!#9r$10!#9r$4E!#B`-S4F!sN'AO2S4GQ2Ag01JN!sz%f!vz%!tp$;2Ha!tf$;S4HQ!sP$!sa'C!#Co,!sF$Ig01K2S4Jg01KRS4K!|I$L>S4LQ!s3&oWS4MQ46!s3$M<S4N!s3&2BnS4Og01N>S4P!sH'NiS4Qg01OHS4RQ4Rg01OhS4Sg01PlS4TQ!sQ&Q4QQ!sG$Q!sB$QPS4UQ46g01R;S4VQ!zA$O2S4Wg01dES4XQ!s<%1!y<$YO4g01ShS4ZO7O6g01UR!t%,SO2S4[g01V4f0f2Q3v!{,%VfS4\O2!{=+WFf0f2O2Q4\O3dg01X2!t1%f1O3O4S4]i2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>!zP%!xa%!{'$bMS4^!w:%f0i2?7__arith!sU$?i2@8__sat109!s8$@i2A!s8&10!s8$AO3i2B1H!s3$BQ48g01n9S4_!|t$DQ4FQ4HQ4IQ4J!wx$Q!x$&Q!w{&Q!wv&Q!wA9Q!w<$Q4Yg01R^S4`Q4YO4Q4ZO7Q4[Q4]!uo%!uc%!uZ&!yc%1!|3$!u>%!u2%!t~%S4a!tfrTHS4bg01To!s9$!xt$!|G$2aO3S4c!t~C4E!tv7O3S4dO6!#5%%2}O2S4eQ4_Q2|!u6oQ4`Q4W!tq&S4f!vtB!{Z%g!u#7!tdnWQ4bQ!vW+S4h!td=@Q2|!#4?%i!ve;jO!#8<'4Q2}!#9M+eQ2ef8!#:8%kf2O6!s7&!#<5+O3S4lO2S4mg0205S4nf8O1O6O>!#:S%1HQ2b!#As4f0!#Ar/!#A2$bf9!#A]&!#A<14o!#;''!#?J,!#G+&!#FF+FO2!s~540Q2cg01Z7S4pQ2_!u6&3\!#>E+3\!#>E$4qQ3|O3f8Q3bf8Q4qQ3s!uj%3|O2g025@S4rQ15Q2tO1S4sQ2fQ4s!#?9+!s2$!sr&tO2O2O3n!#9}&20001Q3sQ1H!#A@$4u!t{0eQ3xg025h!#@s0H!#@s,I!ta$|Q4tp+01c!#5p&27JS4vQ1IO1!tt$U?O=Q!#?V-!wF2!w1,sf0Q4rQ!u?1!#Gd$S4wO3Q!tr1!wN-!xM&L!t,AQ3!#BB$S4xO3!xc1!sr4!ty@f0O3Q1L!sg9g02D0S4y!s`+eO2Q4xg02VaQ3_O1O6Q4ug02EOS4z!yD+GQ1FO3O6!tB78Q3]Q4x!ux43eO3eQ4mQ!{P+7Q3tQ!s|-0!s|6u!s^%O7Q3dQ3gQ3q!#CZ&!|^$!|P${!#Cd%2bf!#O-%!uU'S4|!sU%!s=%Q4|Q3v!s5+O2Q4{f4O6Q3fg021VS4}!#K6&Q2lQ12Q37Q2lQ3]O3S4~g01`oS50Q14!#b,$4f1O!#jY'4f2O1!#Br$!#;T%3>!#BJ$!s/%1O2O3S5!#S;&52!sL,2f1!sL%2f0O2!sf%14f3O1!#D/%5!#CQ&54Q5!t,-4f3!s_%4f!|@$!#CT'aMf2!#DN%55f1!#CY8C2b!#N}$Ci2D2b!#N8$Di2E1n!s1$ES56Q!ue452pB112C!s+$D!s+$ES57f0Q2!vT$3]f1O4!tr+!s<%O2S58!s4&3]O2S59O3Q3FQ46Q2kQ46Q46p-0f0Q4^g024[S5:!s6'Q2AQ4^i2F1pn0112F0003!uD$!uI&S5;Q4^!sB$80003001012F!s'$i2G1e!uD$GS5<Q2gQ3\f0O6!t6$1bjQ4^f0O2S5!#8G$Bi2H2Hc!s2$!#?a%!sc$HQ4;Q4~O1eO5O6!zJ$iQ3p!zJ0pO2S5>!zJ1src!zJ+5?!zJ+srcQ5?!zJ+srcO2Q5>f!{c$hQ!zE/p!zE'p!zE%5@Q56Q!w6+p!w68!tY$AQ!w'/o!w'1Q!v~'!s-'!w'$!ve'!w%6B!sE5!w&'00!wE<!w@%!w=0Q!w1'!w'95@!w'/kQ3o!w'&4k!vy-Q2}!vv,C!#OM+5C!vs%Q2}O2Q!#<i%3j!vp0v!vp'v!vp&D!vp0v!vp8vO2S5E!vp0uQ!yg2!uPCD!uP/mQ3nQ!#R81!uP$3_!#=H+!uA$3_O2Q3lg01_MS5F!u?+!u<%3]Q4lO3S5G!u</!s<$!u<-59!u?&4!}A$H!u<+3\!y-2!xv$!x;1!xu'!|U'IQ2gQ10!ulJGO1eO4O6g02FlS5J!u'$!#kt&2HPS5K!{F&!s/&v!s/&3]!s8'!#q%-yO1S5LO1S5M!#A|$5N!sM32zO1S5O!sE&PQ4JQ37O1O3!s$'S5Q!w&&0S5Rf8!vq'g02I0S5SQ5@g02IJS5TQ5DQ5T!w2,!yH%U!s:,5N!s:$!s7-P!s7%4^O2O2S5VO2S5WO2Q5S!ss$Wg02IdS5XQ5UQ5VQ3v!t%%O2!tk%!v;%!ut$QO3eS5Yg02J>S5ZQ5Rf8O2O7Q3neO4!s$,Q2cQ3`!#a?/1!#bD05[!sD3pO2S5\!#]~'5]!sG3!{X$^!#]}$5_!sD2!#7j$`Q!#as,:f1!#as&!#f[?!#Ex1!#b9';!#b9,!s{+<!#fX,5O2f0Q2mQ11Q2r!t_04!t}&a!t}&b!sD2!t}%c!t}/=f4!t}+!sS/5!v9&d!v9,e!t@$~!sM2!sz%f!sz/>f5!sz%!uw@7!uw:?!uw7@!uw4!tQ+7!tx&g!tx,h!tr,4k!v&&!#cG/!{P$O2S5j!u-/Af8!u-&!se,5!se&!#cg/f9!se&l!se/Bf9O3!ukB;!uk:C!uk7D!uk=;!xX&m!tm&n!tm0<!tm&o!tm/Ef<!tm$!sO/=!sO&p!sO/Ff=O3!u<@?!u<:G!u<7H!u<=?!tM&q!tM/If@O3g02XBfJfAf0f=f9f5f1O7!tb@B!tb9!s<$!#oD0Q3PQ3SO4S5r!sT'S5s!#jD0!#mX'2k!#OK+2k!#NW$5t!#3Y+!s[9o!s[-o!s[&u!s[$!z`$!s[23{O2!x6$!s>24qO2!#na%3SO2S5v!vC+K!#na-!#rQ+!v@@C!v@2!uj'!#q1$!#pn$!#pV-3^Q5vO3S5w!tC&L!tC7!tA@D!y?:L!y?7M!#5;4!s{8E!u>L!u0+N!u01!s|7F!ty81Q3TQ!y>,!t7%!#9<$!#8y$!#8a-5`!vO&x!tE&O!#8Z+!wbBH!#WV15y!vJ+P!vJ7Q!vJ4!sx,!sb+3!u31S5z!yy24!#;d/Q!#9G'!#9/-5c!uK&{!tI&R!#9$+!#9&4!su2!#9&45f!su&|!su&S!#8{&!v@BL!ya:T!v=7U!#8}?l!}u75>!}T/!#8}-5j!u%&}!t+&V!#8v&!uv29Q2p!~C1!#9,-5l!sm&~!sm&W!#8~$!unBP!un:X!un7Y!#9$?p!#409<Q2v!#4035o!t}%60!t&&Z!#96$!#983!sb7p!sb&1!sb&[f=O!#;aBT!u_:\!u_7]!#9K>!t`62ef@Q3]O2Q!#6C,^f@O!#;X2A!#:1$6!sO0_fA!#;XAX!u3:`!u37a!u3=C!tM&3!tM/bfDO3Q!$'D2Z!#39164Q2cQ5s!#IG$!tv'!#5j<d!#5j-S65!s^,!u3'c!u3-!t{%!sa&cO2Q!$$i>[!#7H665!ui&6fEQ!$$K/64!s^&E!#6l6!v:+E!#Y7$66!#IE'67!sG3!{I-S68!sD3vO2S69!#Ai$6:!sD2!w?%;!zx&<!ua'fEO3S6=O2S6>O2S6?O2S6@O2fAQ3dQ67Q6@f=!s1$8Q6?f9!s1$:Q6>f5!s1$<Q6=f1f0!#Ko265Q!#9A7!#93'e!#JgC5z!wq+f!y~7g!#JT?!#83$!#7}'h!#J#0!#7`-!#7R'i!#IOL!x4,!tr+j!tr7k!tr4!#I4$!#7#$!#6q'l!#Hi-!#6T$!#6F'm!#HFJ!tb6n!tb7o!tb5nQ11Q!#5a'p!#Gq+!#59'q!#G\H!tR6r!tR7s!#3&95q!~x/tf@!~x6A!#>616AQ!$6t;!$G/'9!$Ex'2S6BQ3JQ10O!$8r'S6C!#3^/!|F+0Q2hO2fu!}b/3W!t3$3dstQ1DQ3S!#l0$6DO2S6E!sP0Y!sP,2|O2S6F!uR+v!#4N+S6G!#4L4u!#4L:u!#4LAB!wN26CO3Q6G!#4L&Q3b!s%5fAQ5N!tz%src!#H]$6HO3S6IQ5N!$4T$6JQ2p!uF,!sJ%KO3S6LQ5N!#I?&LO2S6MO3S6NQ5Ng02YmS6OQ6MQ6KO2S6PO3S6Q!sW+g02[JQ3L!sD&RO2S6SO3S6TQ2vQ6FO3S6U!#6M1A!u_%Q6UQ!x87V!#6V0Q6U!x2$S6WftO3S6X!sD4pO2S6YQ6EO3S6Z!sE4vO2S6[!t[&\!wL'Q6UO3S6]O2S6^O2S6_O2!#v{,!tt+!v{$!#MN$5M!#MN+5M!#MN$6`Q6HO3Q3sQ3T!#uM$6a!{D0bQ6VQ3xg01BES6c!#uS,!{o0Q1MQ6`Q5uQ4qQ6Hp+02\Q42g01DhQ42!#hc/!#bf&g01FhS6df0Q2efB!#8r%eO2!tb$!yF$!#t'&5v!s\+Q6!#Y+%f0!sP0g01HFS6f!y[+!#}iNg01PHS6g!#}n8!$#kE!$%n$!zS$h!#~8&6i!saA6h!#~h06j!$&F=1!$G;'!t3$kQ3@Q3S!#~{$6l!$+\96mO3Q62f1!#~Z$A!z'$f9O6O@!#xp&!$Yo-3S!$Yo%Q!#x88BQ5N!w8$S6nf0!#6l3!~:66n!}w,oQ2pQ!}i%p!so$MO3!s-$P!s-&SO3!},'!|i8q!$#L:Q6I!u?-2uO2S6r!tm540Q2cQ!$#K$6`Q4lO!s`$3bQ6IQ6`!#3J&>Q3GQ2xQ3G!#6X%s!#5|$!}u$u!#~n46!$eY%6v!#5N/!|D%2\m!|A,!t6$!tg,Q1PQ6`!tY$tQ6sp+02X!|B%]k!we&6H!{^&13Q4LQ3HO1S6wO1S6xg02^NS6!#|D'5rQ4wg02_jS6zg02`IS6{O1O4Q1AQ6wQ5KQ3HQ6sQ4J!sn$O3O2S6|!#~p2!#7'&!#9F$!$?z&6xQ!t8/f0Q6zQ!t,&!sj,S6~!#me%6}!$7o$!u9%6}O3Q!$Nc$6HQ6~Q43!sx0!#\/%!sC$!s},x!tG%f0!t0,4p,4Hnul!t[-!$Z-1Q3PO3!so0g02`h!sT+P!sT1!sO,Q!$AT%DQ3D!|r%70Q46Q5T!}-$Df0g02bNS71!t%+1S72O2S73Q3?O!$>h$DQ3?Q!sI&!s%8!$]A,!$EJ%74O1S75O2S76f0O!#[A&8g02bnS77!tP+Q70Q!t?%8!t?$S79Q3=Q76Q70O2S7:O2S7;!sU0!$ag%O2S7<!sZ&=!tv,!u\%>!se&?O2g02cYQ79Q7:Q7=Q7?g02dAS7@!#qu$Q3=Q46f!#qY$:!s4%Q46g02dfS7AQ3!#HY$2O!#}{$9!sN%S7BQ78Q7<g02eDS7C!ss&!s%/1D!t#/!s19!sJ$!tT$v!tC%ej!tN+fMQ1D!tK&4O2i2I1m!s]$I!s+$ES7!v\%0!sc%!uh&EQ72!$e&+2g1S7Fg02gVS7G!tj,71Q71!tb:7G!sw'1f0O1!x%&:S7!ym,!t-&!sN&!wW+O<OBS7I!wM$?!sC&!wg%JO<Q!w8=7B!x_$>Q!vf_7!xm%?Q7JQ75Q3SQ7FQ!ujLHQ74Q3S!u''S!uC'K!w%&7EO<O6!#<l0!t#%!#<r0g02h5!$E+$L^S7LQ46f2O2f!#=3'O4!#=5,MZS7M!$Ev82hSS7N!#=QSg01cbS7O!s1%SES7P!vb$6!|B+QQ4WO3Q4`Q!sA&7O2S7R!$@a'!#=s>!s~$Q7R!$G?&EQ2]Q18!~Q%!%$Y$7T!t%$Q!sv&O7Q3wQ4RO1Q!uDV!t?'!tE'6hO3S7U!tM,!uK'VO3S7W!tH0!t#HQ!sy$!s^$U!u$+O8!#@?:i2J4__x!~i%Ji2K4__x!|-%K!x~&!#6Y'1Q2|O2f0!#6C&f0Q7SO2S7Xf1O2O2!#5&+!sS$!#4f$Y!uK/Z!$4q$!sc$2!sG$Q7Y!#6J$!$Mh'J!s+$Kf0!{c$Dp,5HdisjO3!#Ao4O4Q7;e!$ET%6HO2S7[g02i7!#E37p-0!{E6Q!{8%!tm$\!$D%'!{&9Q!#EP\!zM+S7]g01dlS7^!s[7f3O6S7_O7S7`!y~+!t-G!x[+!xY<!xQ'L4__p!x_%L!v2&!#F4&f0O!$UK$7a!#FE%7Y!wc6Lf0Q3EQ3Dfq!w]7!#3Z3!w83!w-D!{OAT!#H^07b!vGI7U!s^0!vGCQ46Q3@Q7X!#I3$7c!s4$Y!$UW2Jf0!zd$4HsnwO2S7d!zf7S7eO6!#@J%!#@?$3=Q73!ss&0128Q77!s:$8!t=&f!s4$<!s4$!#9_A8Q7<Q7IQ3C!s%$!#8>$!sk$gO<!wSe!v~LWQ4`!v~Q7c!u:$Z!vs4Q!ve9Q7feQ7[Q!vl$!vO&!ub'h!s4$>!vOG!#=0$K!vO&!vDi!#9\IWO3!zD0!zyM`!zyT1Df!$Rk$!v2%3=!z};?p,3HnwO2!w:9heO9!$QT$!#J~1!#J$1|O3eQ6}f0O6!sc$BQ3sQ6HQ10O2Q4z!#7;+10O3O6Q2eQ6IQ5NO2Q5F!#\K$6HQ!$5a'4lO3S7i!$:%-!s<$!$<?35NO2S7jQ!$:%,5MQ!$9QP7iO1eS7kO4O6O?!#S|62u!#S|?!#SJ%6tO3!#Sz0!#Rn,!$Ie652Q54Q51Q!$Hv$4O1f3f!$HM'Q55!$ds8!sx$!#bm$D!s+$ES7l!$H/54!$H/57mf0!$hQ$Q6t!#Fp&0!$`a%6Q48!#<@&tO2O3dO4!x<&!#c5%_!u[$!#P7%!$P=:Q3bfC!#W-'7nQ5Nf0O3!#eO1:O1S7oO2S7p!#WMF7!#WM+7q!#WM'7r!#WM&S7s!#WP&S7t!#WSF7u!#WS<oQ!td76og02>KS7vQ7pQ4rQ3}Q2fQ!$nk'2tO1S7wO1S7x!$nd+7x!#`W$7y!#A_$!y5/!#W#$jX!#W#-!tJ0Q1SQ6`Q3|Q7yp+02U!#V|$g4!$Cz2!$nQ&2eQ7qQ4l!t:$4\!#V:12eQ6n!$CC$7z!s`/Q3_!$m{$!sX+S7{!$K]+B!sZ&|Q!s<+3_!s2&!$no3f0!sq18!#76%!#de$40Q4:!sC$Q4<!$nI&>!s@'?!s]&1000S7}Q4<!s@'A!s@-g02l<!$m~>!tF$!#Ph%!tL&7}!{i$I!{o%f0!$eZ$!$c1pX!$f|E!|w%!$g#$3!$aH8!}&&48Q4d!$aQ-3_!$aQ%\O3eQ7|Q4nfBO1O6Q7zQ4}!#a3&Q4!$Vr&4lQ5NO3S7~!#6H-!s<$!$IK-HQ7j!#6='!x:%!$I@&!$O5/!$I@:80Q2gQ5M!#6mI~O1eS81O5!#8V%o!ys$Q4}!#bj'Q4lQ!sG0!#8w%!sG,!#7T%>!#7T67o!}&$!#7T87q!#7I0!~dA!#s26j!#[\%82O2S83!#3^2!#8d,oQ5uQ6K!#l'$83!#bb$84!#4838!~i&Q!#l'-Q6oQ!t+3Q1`Q5uQ5tQ4qQ6Kp+02=!~o$2l\!#l1'!~C&2lO2S86Q!#k[,!~}+3!%PA$6K!~K+87!~K/!sb%8Q8!#3>03]O2S89!sy/!$':$2l!#P&%!sx/:!#dO&eQ!s2'!#u@&!ta063!s_0Q!#me9dstf0O2S8;!sS/6f!#st'Q!#ji$ef2O6Q88f>O6Q89!{~/3]Q!$N?'!{~$8<!$RK1!{~19!{~/!$R@35B!$WUAS8=!{~O8<!{~$>O5S8?!{`+!w:%@!|+03]Q!sM%AO6Q86!uY/!$bM-!uY%B!$W</!~Y38!uY/!$_$2Q!$^{,!$[-';!$Z_>S8C!$Z{^!vILB!vI$D!#3$,2!#3I22lQ!sG%!#pW882!#CY=7rf0!~64!#30>p!#307n!$#7&!#3&9!#oT13|O3S8EQ6pQ3bQ6pQ6`g02n>S8F!u[$p!$Fg%!s1$4qO2!$oC11!$oC%c!#3o%G!tE4!#?W&o]!#3n-pQ1c!#3n2d!t_${Q4qp+029!$oN$Q4vQ1d!$oI$31!$oI+!wH&vO2S8!$st6Q3bQ!#C0$8F!#42%r!#42%O3Q!tv6!w1,S8I!#5+0!t3$JQ!s=-fB!s<&K!s<,8@!tUB!#4f%vO!$jI&!tTBL!t#'9Q!s2+6e!s2,!%29$!unA63!t8E!#5T/!u6@}!u/G!{`'g!suEQ5!vc$M!$s+$!sx=7lQ!#Jc&6MQ8M!#Vs&L!#Jc'!#J`%MO2!s1&8M!#Jk6!sd$!#s|+M!tq:!$,X'D!#59$!#z$$3_O3!#I|'8N!#K%'g!#<}<!s%+!sU$!#JS$8OQ!#JS&8PQ!#JS%S8Q!#JV>8R!~f<7s!tP=!~K%8EQ7s!w@$sQ6`Q6O!{t$sQ6`!~8%7sQ5u!~8<g!~8&S!wg6!~8$32a!~8-!t]6Q1h!#zo%5up+026!~8-h!~8&4A!~8+!w\<!vW&O!~,%8OQ2p!~,'!tk5!vP-!~&+7r!$/}$8T!t0BQ6M!{P'!t$?S8U!u&'KQ!s2+1k!t+78P!{I6!xE?tQ1k!yo=7t!vq$S!#Cn$1k!wk&V!yP5W!wn+5!#Cp-!t-6Q1l!wn&!$~U$5O!%$n+5OO2dO3Q6Sp+022Q42g037G!#D/+6PQ!#Ar&g038iS8X!%#L1!$iL%!#D4$S!uo,F!}v,8XQ6P!t:$S8YO2S8ZQ!#OJ$2bQ8Y!$&h$!w_%!sc$8g03:H!xK$x!se$ZO2Q8Yg03:d!s6$YO2O4Q6Rg03;V!$77$!#N;O!$1pcLO2S8[!#g`&8\!saA8[!#gX0!$1mF!t0$]Q3@Q3LQ3CO2!$1j8!#^?&7t!#LF'!#Wc&!#LF&!#@A'o!z~8Q!z~@g03=;Q6!vc$!%C&%Q6RQ10O3O1g03>d!wEV8\!uw<8]!u\9!v8,6RO2S8^Q3@Q6RQ7oO2S8!$:l0!#7L4!#8C$E!#8C&S8`!#8F&S8a!#8I+b!#7r+c!#7r+d!#7r+eQ1o!}r:8e!}g$o!}g&f!}g5g!#4>,e!#8c?hQ3xQ!%LM-Q!tH6Q1p!#Zl%!#[}-5L!#P^$i!#[z+8i!%K`&20!~>%@M!~;'SQ!#[83!vV5F!#;s:!vM'!vJ'!vG,j!#[|'1!#7U48d!#[H$8k!tL/Q6Sf!%Jy/7S8l!s[-c!s[&mQ!s=0b!s=&n!s=1a!s=&o!s=1`!s=&p!s=/fE!s<&q!s<,3_!s2$BQ4C!%MA'6SO2S8rQ4!%M2&6R!~w$!%L&&0Q48O3!$/5%!%MV0!|J-f0!sJ,f2!#Z7'8rQ4_!sx$!#y`D!#pyD!#xB+!#m}:O!#n<UR!#]+/O6S8s!t6,]O8!#mfB!s+$!#xz&7a!vU&1Q10O3Q!%H%&S8t!#y;%!#}f-!#y/48_Q6Rf4f5!#D9%!#y1;!vd\!#8t97_!vEEb!#8w%7oO2!$'v5!t>9!vl-!t/G!#q|+!w>P11f1Q3@f0!tk%2Q8tQ3@f2!#r00!w66^!w6>O3O6O!#bJ&!~0-Q!%Dm,8qQ4nfEO1O6Q8pQ4}!#77&!#`0,8oQ4}Q!#7E&!s?/n!s?$!#7S%!#bt/2pO3S8u!#bt12p!#bt05A!#bt-!#bD$2o!#UyIu!%/L&8m!tU$!#8w%!tn/k!s?$!#9,%!#bR08e!#bs'!#9C&!sG4!#=S&!sG+!#bs2s!#=S7j!#=S5!#9\+j!$QM'8v!#9_7w!#6i+x!#</38eQ1s!#;4@s!#;4%y!t%5zQ!#:e9!sy2Q1t!#Ur$!#:e/7w!#:e${!#:e,{!%_G'l!#:e$Ao!#9J/!#Tg$|!#:p48j!#c'&!#9R-}!#9R/!sc%~Q!s=0b!s=%90!s=1a!s=&1!s=1`!s=&2!s=,69!sI1d!#_i$93!ts/Q2efF!sb&4!#;I295!tu0!se%6Q!s=0b!s=&7!s=1a!s=&8!s=1`!s=&9!s=,6;!sI-!%b62!tl$!v^4!sT&!#e0'!%P>&!u62!#;K%!%b_,Q!%bZ,5!uj$:!sX/!#;}&3SQ49!#<n'2|!$TOQ!#:~W4WQ4XQ!$T?'O6!#q-A!td$!#:X,!#q7?9:Q4_!u<S6i!tQ<6kf!%VVb6j!t+=l!#K3;4eQ!%U{35v!#84'6;f5O6Q69f9O6Q99!#86-!#h:%O6Q98!#86/!s?-7!#86/!#k+-2pO3S9;!#k+1!#8609!#86-!#k+3!#gw+!#g^=!#8cJ9;O1eS9<!u,%6!#8f/!uF-3!#8f/!s?,!#8E$3]!#8f1!s`-2!vY/!%Ch-5NO3S9=!%Ch1!#kR0E!#kR/uQ!#kR<;!#k'~!#k'&9=!vK$>O5S9?O6Q91!xn02vQ!sB%@O6Q90!xq0!up/!xq%A!up2!xq1E!xq/!%FO'!xDLA!tw$BO5S9CO6Q8~!xG0!tw+DO6Q8|!xJ0!sB+E!xM+!#7{$F!xP0!sM+G!#=u-wQ!#<p9w!#=v=eQ3{!#PT$3sQ1w!#<{$9H!#<{39I!#<{%!#xb/!t+6Q1xQ3{Q5t!t#%p+01h!#<Z$CQ!#xb/8d!#w~$9JQ2!#xb28j!un$O2!ti$!#:f&K!#:f/!sc%LQ!s=0b!s=&M!s=1a!s=&N!s=1`!s=&O!s=,66!s2,!#>G'!#yQ'F!#yQ,!tg-P!sW'~Q!s2+90!s2-1!s2-2!s2,69!s2+!#z%794!t70Q!#<M12bQ8;!sF/!#yt'!%i&Q!#]b:fQ4h!#\X@4gQ4i!#\E:!#7h&66fA!#4<$!}o'!}['!|-'!{r'!{^$9FQ9GO6Q9O!#4l/!#v>&Q9N!~W1!s?,M!~T1!#yr,!~T%Q!#yr1!~T18!~T0k!~TSQ!#IW&9L!~N1!tn,J!~K1!s?+!~H&!#IW2!#y%5{Q!#I96v!#_f6!#Hg'Q!%cN+8hO2Q9H!%b<-v!%b<4!~J$!%b<$8y!sR/r!sR58z!sR,f!sR/n!sR6g!sR'i2M3HAR!vb$Mi2N2HA!s2$NQ8V!sk/j!sk6WQ7u!t?&S!sR/fQ!%eS97t!#kq6!sk$Q8TQ5FQ!$<p&!yF'p!$C7$9R!%\B1!%V:0A!$C+-2o!$C+Q9RO1eS9SO4!#eT%sQ2p!xo%!$>D&Q!%]|-!#=H$T!t`2!#=H0A!#=H/oQ!$'wP9T!t`$U!zQ'7s!#g6+!t`'!#Pa%7Q8M!$GB,8G!wO/b!wO;!$#+$5N!#vf$!#~N7O3e!$/Y'Kf6!$/Y$8?O6Q8@Q8A!$&=%p!#A''!$rA&Q3]Q!#A~%8J!$,W/!#;q$O6Q8HQ!$&n/!s?+!sx%2v!sx22vQ9B!}4$7Q84!uW-!$'1$!zT2!u3&O7Q3sQ7pQ7xO2!sZ-!$7j$!v376oQ!$B^$!sX$!$H;1eO7Q6t!w0-6v!s{-!$I=$!s{8uQ!$rz2!ss&a!sf-!$v{$!sf16b!sR+3dQ6XQ6_!#;w+6T!%#@$9V!#9x'f0f!$#}+9W!sR-Q!sR&XQ!s=0N!s=&Y!s=1L!s=&Z!s=1J!s=&[!s=1I!s=&\!s=/fA!s<$Q9W!#}Z%2efu!s9%!#;v'!$&}$hO2f0!u+&2f0Q2h!%]>+2pQ2hO3S9]!s:-v!s:&^!%^3/!s:%_!%^3/!s:%`!%^6/!s:%aQ4^O2S9bO2S9cO2S9dO2S9eO2S9fQ5TQ9]Q9eQ4^f0Q9]Q3F!t\&37!&NT$!#H=%6p-0f1!$7WAi2O;bv_unsignedi2P8bv_is_wfn101127!$E4$12O12P!#HZ$S9gQ2gQ2h!#342i2Q1X!sJ$Qf0O1Q9e!t|$^Q9d!t|&^!t|'v!t|>!%nK<!ta>h!ta9!t\/d!t\$_Q9c!t\&_!t\&3]Q!uI;!sf/c!sf$`Q9b!sf&`!sf&5NQ!tNGb!sf$aQ4^!sf&a!sf'P!tNG!s]$!s`$!$&?'!$E^$Bf0O!%tP-211!$E~/!sF:1!sF31!sF{Q4;Q9fO1eQ4;!%et%2hQ5QO3!s:339!s:$O2ftfrO6Q9\Q4}!$Xt'2h!|u'h!#;+%!$Xw/!s<$!%n84!~^$j!$I`/!$uN%!#Q^;4^Q2A!%r#8!$A1B9k!#<8OiO1eS9l!#C|$[Q4}Q!%8f&Q2hQ!s?'Z!s?$J!#9f&!u}-!#F,$m!u}2!#F,/9j!#h^/!ur&!tv%!#F2Km!#F2'Y!tZ$L!#?_&!ts,X!s?$N!#F2&!s?,V!s?$Q!#F&&!s?+6W!s?$!%:-%!uM1vO3S9n!uM3v!uM2E!uM;u!uMJn!%sX,6ZQ6^!#:a0pO2S9o!#:a,Q6E!#:b+p!#:b0!sS$qQ!s=0N!s=&r!s=1L!s=&s!s=,6KQ9p!%,x&EO2Q9sQ5F!xc,!#D-%9r!wE1pQ!#Be%9q!wE1!s?,o!wE1!s?+6Y!wE1!#Dq,!wE%t!#Dq1!wE05A!wE/!#Dq'!w@Lt!w@/\Q6]!u~'F!w50!#Qi+!v9&FO2Q6[!v9$!u0'!#<i'!#HZ$u!#ZP1!#HZ0E!#HZ/u!#HZRu!%w3%Q5JQ5Rfu!tT,5SQ9t!#>H0!vd$v!#>H0v!%uA/N!s73P!s7%!%uR$O2S9wO2Q5XQ9vQ9w!%uA%2v!%uA$!#65&v!%u?%9x!td,!x]'5SQ9TQ5TQ9=Q5TQ8<!tK0!#6C$y!tN05N!tN&S9zO2S9{O2S9|!%v}$9=Q9|Q5SQ8<Q9{!tf$yQ9z!tf&5N!%w%&!tj+5N!tj'}!tj,!zb'!s:/!{7'!s:/!{a'5X!zX-p!vM%9A!s+$;!vj1p!vj3p!vj-O2!v^'pO2!v\,p!tp'~!tH,!#7%&!t\,!#9z'9}g03E3S:0!s>%!s@$Z!s2$O2g03FYQ5R!sY'37Q5Rf0O1!y--pf1!tt/!|c$!s6-3]!s615N!s62P!s6$!uK/8Q37f2!u=$!%OT$!t5%!uZ$!#DJ&5RQ9~f3!#J?$!#=J&!tT02!tT22!tT2!s61P!s6$!tT-!sq/3!sq23!sq2!s61P!s6$!sq'!uE&4!uE2vf4!uE,v!uE$xf5!uE;3]!sU$!tB/!s61P!s6$!tB+!s_/5!s_2!s61P!s6$!s_%!ty&6!ty13]f6!ty+3]!x|$Yf7!ty;5N!sU$!t0/6!t0,!sM/7!sM27!sM&!tU&8!tU15Nf8!tU+5N!vP$}f9!tU<P!sU$!sv$!s;/9!s;$!t1&:!t12Pf:!t1,P!u`$S!ww'pQ5P!{N1!s7$S:!wm0!s:&!u_0!s:&!uc0!s:&4!#4G$:5O2S:6O2S:7!#4G$:1Q:7!s/$2Q:6!s/$3Q:5Q5XQ!s[$!#4P&P!#4P+!#4R+P!~`%f;!v;2!#D7$!uq%<!uq&n!$g''i2R2H!&u7$R!#H//1!#G#3!sFK1!sF{!s+$0f0O6O6O7!s$/Q6]e!%b=1G!%ZE/1!#Rc$v!%kl/\Q!%Z+05^Q!%Yv,w!%b^&!&-EA!$+S4!sA&0fx!%]p6y!%it<3!tt%x!%WG/q!tt3a!tt/z!%c=&!sG-d!sX22w!sX/{!%cK$!%cIA!uL>|!uL7}!%`>:g!t[24k!t[/~!%c^$!sE-5!sE-p+01@!}s$!%cb@!t{=p+01A!t~6p+01B!u%;m!tQ2Cf<O3g03H>g03ImS:8!$0A%!&t=%:9O1S::f=!sS$Q1!tD$B!&'<$Q!&Zmn!%,b$6hQ4Y!%,b%W!$t]B3@Q6D!%=S%!s9$!$%2077Q!#E$$71Q::O1S:;g03JMS:<Q!s%%!$'8$2Q!%#L$!%=f':=O!&J_%g03JjS:>Q10Q:9O2S:?Q!sD$!%1?'!sM$O!%F+/!s9,!tK$AQ4>!%KZ0Q:;Q:?!%FtQ::!sZ&46!s],:8!sL0!tB$!t|$f0!%J+&g03KGQ:9Q:!$dX$6!u?$O<O<Q:=Q:=!s;'=O2O<g03L4!uc'Q5T!zQ$@!ut,@!vp&:?Q:9!{C'3=Q:9!vb$S:A!sG,1!%fa%Q:?!t|$!$Ax/!$>{%5KQ4Kg03LVg03MB!w8%Mk!s-%NT!%Mu$CR!w_&g03O5S:BQ46!%1V'2O3Q!s8&{O2!{1$O^O2!zJ'O3!$FeNN!$C>r!&hg&!v\%C!$CA+!$V0V:CQ!&eZ/!%BH94!#97$!$D&LXg03PJS:D!t3$!s+-4W!%HC%YO3Q7VO3!%7NI!s+$Li2S4__p!zE%S!xb-T!$Db$!y?$f0!y_-:Af!%tR%!sA$1!|y$!$Dk4!s+$S!#5%$46f3!z$$Q:@f3f4!$D{/Ai2T!&jP&1!s8$Ti2U4z!&jp&Ui2V4H!s4'VO4O;!#73?>!#73AD!#936>!#70,!&7+B?!t/BE!t/7?!t//!t,@@!t,BF!#9C9G!%yb4!t-8A!t-B!&>A7A!t'%!sv7B!sv=1p+01H!sv7Bf1!#<BAD!$F:6:E!tx/J!v$:K!v$4!t',!sh+3!sh;fE!#M9$!%tn=G!vaBM!tg:N!tg/!&$+$!t%3F!t%=5p+01L!t%:Mf5O3f1Q:0!s7+Ff5!#Kn$O4O4i2W3K1!#9z$Wi2X3RUN!s3$X!%4t$!#G|,12!s/$!#hC&i2Y3r!s`&Y!sS+1!sS,12:!sS$212Gi2Z2K!#</$Zi2[3M1!ud%[!s_'1!t4<\3M1!#<o$\!t47!sS1]2M!sR%]!sRE^2r!t`%^Q!#He$!z5?2!#EN>w!yE7x!z+1!#5`,6eO8i2_2K8!sC$_i2`3L1!#_n$`!v/Ea3L!v\&a!sS+!u[<b3L!v\&b!v0Ec3L!x?&c!sSEd2r!u6%d!v]$5!v]B!&&@8e!vX7f!vX@!vR%!vKI!vDI!v=I!v6Ke4RUN!tt%e!szHd!|KEf2K!sX%fi2g3A!yB&g!}YEh3A!yB&h!yBEi3A!yB&i!u]Ej3A!yB&j!sSEk2r!s2%kQ!&Zh$!yBD!&<`5:!yB7;!yB@Q35g03PmO6i2l2Hs!vn$li2m2H!%Ty$mi2n3H!vA&ni2o3H!uy&oi2p3H!uY&pi2q2H!s?%qi2r4Hret!s4$!#WG$!sf%3i2s2_H!s2$si2t4C10!xw%t!~4Eu4C104!s4$u!wqEv4C1!s4&v!sTEw3C9!#Yo$w!sSEx3C9!uF%x!sSEy3C8!uY%y!sSEz3C8!uX%z!sSE{3C8!s3%{!sSE|3C7!uW%|!sSE}3C7!uW%}!sSE~3C6!uW%~!sSD303C6!uW$30!sSE13C6!s3$31!sSE23C5!uW$32!sSE33C5!uW$33!sSE43C4!uW$34!sSE53C4!uW%5!sSE63C4!uW%6!sSE73C3!uW%7!sSE83C3!uW%8!sSE93C2!uW%9!sSE:3C2!uW%:!sSE;3C2!uW%;!sSE<3C1!uW%<!sSE=3C!#4B$!%{]&!sS?>2C!uV%>!sR'!#7/;3?2C!uU%?!sRE@2C!uT%@!sR=i3A2HCpB213Ao").
Qed.
End ISTRNCPY.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_asan.

Definition asan_istrncpy_entry : word := 0x69cd0.
Definition asan_sealed_src : Z := 0x11835.

Lemma asan_istrncpy_code :
  code_at Tgt_gzio_fuzzer_asan.M.loaded_segments asan_istrncpy_entry 0 istrncpy_words.
Proof. ltac2:(KReplay.run1z (kr_t_AsanIStrncpy ()) [] "##ZIp%1p%2p%3g01>lS10g0043S11g004Mg004og005Rg0060S12Q!s%-g006UO1O1S13O1!s$%S14O1S15O1S16g007:S17g03R[S18g008<S19g03TTS1:g001OS1;O2O2S1<g009US1=Q15g00:7S1>O2S1?O3S1@g003XS1AQ11Q16Q17Q18Q19Q!sl$;YS1BQ1;g00<6Q13O1S1CO2S1D!t%%EQ!s|'<TS1FO2S1GO3S1HQ!sw7Q1BQ1DQ!sh%I!sh%J!sh+>6S1KO2S1LO3S1M!sh=I!sh&N!sh%O!sh+?XS1PO2S1QO3S1R!sh=N!sh&S!sh%T!sh+A:S1UO2S1VO3S1W!sh=S!sh&X!sh%Y!sh+B\S1ZO2S1[O3S1\!sh=X!sh&]!sh%^!sh+D>S1_O2S1`O3S1a!sh=]!sh&b!sh%c!sh+E`S1dO2S1eO3S1f!sh=b!sh&g!sh%h!sh+GBS1iO2S1jO3S1k!sh=g!sh&l!sh%m!sh+HdS1nO2S1oO3S1p!sh=l!sh&q!sh%r!sh+JFS1sO2S1tO3S1u!sh=q!sh&v!sh%w!sh+KhS1xO2S1yO3S1z!sh=v!sh&{!sh%|!sh+MJS1}O2S1~O3S20!sh={!sh%21!sh$22!sh+NlS23O2S24O3S25!sh<21!sh&6!sh%7!sh+PNS28O2S29O3S2:!sh=6!sh&!~U%2<!sh+R0S2=O2S2>O3S2?!sh=;!sh&@!sh%A!sh+SRS2BO2S2CO3S2D!sh=@!sh&E!sh%F!sh+U4S2GO2S2HO3S2I!sh=E!sh&J!sh%K!sh+VVS2LO2S2MO3S2N!sh=J!sh&O!sh%P!sh+X8S2QO2S2RO3S2S!sh=O!sh&T!sh%U!sh+YZS2VO2S2WO3S2X!sh=T!sh&Y!sh%Z!sh+[<S2[O2S2\O3S2]!sh=Y!sh&^!sh%_!sh+\^S2`O2S2aO3S2b!sh=^!sh&c!sh%d!sh+^@S2eO2S2fO3S2g!sh=c!sh&h!sh%i!sh+_bS2jO2S2kO3S2l!sh=h!sh&m!sh%n!sh+aDS2oO2S2pO3S2q!sh=m!sh&r!sh%s!sh+bfS2tO2S2uO3S2v!sh=r!sh$!se%!~{,dHS2xO2S2yO3S2zg00ejS2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2S3FO2g03VDS3GQ1@g03VlS3H!uN$6!uW%O1S3Ig03WD!u@$3WaQ14O!to$JQ1<Q1?O6S3Kg01AIg01ChS3Lg01VfS3MO2S3NQ11Q3Lg03XIS3OQ1@Q3KO2Q3MO3dO3Q10Q1HQ3FQ3G!s/$!tK'3IQ3JQ1EQ1GO6S3PQ!sp'Q3O!sO$P!sk2MQ3E!sk$M!sk4JQ1LO6S3Q!sk1MQ3Q!sk2RQ3D!sk$R!sk4OQ1QO6S3R!sk1RQ3R!sk2WQ3C!sk$W!sk4TQ1VO6S3S!sk1WQ3S!sk2\Q3B!sk$\!sk4YQ1[O6S3T!sk1\Q3T!sk2aQ3A!sk$a!sk4^Q1`O6S3U!sk1aQ3U!sk2fQ3@!sk$f!sk4cQ1eO6S3V!sk1fQ3V!sk2kQ3?!sk$k!sk4hQ1jO6S3W!sk1kQ3W!sk2pQ3>!sk$p!sk4mQ1oO6S3X!sk1pQ3X!sk2uQ3=!sk$u!sk4rQ1tO6S3Y!sk1uQ3Y!sk2zQ3<!sk$z!sk4wQ1yO6S3Z!sk1zQ3Z!sk120Q3;Q3G!s/$!sk2|Q1~O6S3[!sk020Q3[!sk25Q3:!sk$5!sk322Q24O6S3\!sk15Q3\!sk2:Q39!sk$:!sk47Q29O6S3]!sk1:Q3]!sk2?Q38!sk$?!sk4<Q2>O6S3^!sk1?Q3^!sk2DQ37!sk$D!sk4AQ2CO6S3_!sk1DQ3_!sk2IQ36!sk$I!sk4FQ2HO6S3`!sk1IQ3`!sk2NQ35!sk$N!sk4KQ2MO6S3a!sk1NQ3a!sk2SQ34!sk$S!sk4PQ2RO6S3b!sk1SQ3b!sk2XQ33!sk$X!sk4UQ2WO6S3c!sk1XQ3c!sk2]Q32!sk$]!sk4ZQ2\O6S3d!sk1]Q3d!sk2bQ31!sk$b!sk4_Q2aO6S3e!sk1bQ3e!sk2gQ30!sk$g!sk4dQ2fO6S3f!sk1gQ3f!sk2lQ2~!sk$l!sk4iQ2kO6S3g!sk1lQ3g!sk2qQ2}!sk$q!sk4nQ2pO6S3h!sk1qQ3h!sk2vQ2|!sk$v!sk4sQ2uO6S3i!sk1vQ3i!sk2zQ2{!sk$!#3V32wQ2yO6S3j!sk1zQ3j!sk,g00j5O4!s$Yg0000S3kQ18Q1:Q1;g02HPS3lQ15Q1>Q!s/&F!s/'K!s/'P!s/'U!s/'Z!s/'_!s/'d!s/'i!s/'n!s/'s!s/'x!s/'}!s/&23!s/'8!s/'=!s/'B!s/'G!s/'L!s/'Q!s/'V!s/'[!s/'`!s/'e!s/'j!s/'o!s/'t!s/'xg01K2Q15O1O3!s$Z4eQ!vp001mO4eo").
Qed.

Lemma asan_sealed_src_img : forall mem,
  (forall i, (asan_sealed_src <= i < asan_sealed_src + 9)%Z -> mem (Z_to_bv 64 i) = None) ->
  rdn Tgt_gzio_fuzzer_asan.M.loaded_segments mem (Z_to_bv 64 asan_sealed_src) 8 = Some sealed8
  /\ rdn Tgt_gzio_fuzzer_asan.M.loaded_segments mem (at_ (Z_to_bv 64 asan_sealed_src) 8) 1 = Some [Z_to_bv 8 0].
Proof.
  intros mem Hnone. unfold asan_sealed_src in *. split.
  - rewrite (rdn_ext _ 8 mem (fun _ => None)); [vm_compute; reflexivity | u_norm; cbn; lia |].
    intros x Hx. rewrite <- (Z_to_bv_bv_unsigned 64 x). apply Hnone. revert Hx. u_norm. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
  - rewrite (rdn_ext _ 1 mem (fun _ => None)); [vm_compute; reflexivity | rewrite at_u by (u_norm; lia); u_norm; cbn; lia |].
    intros x Hx. rewrite <- (Z_to_bv_bv_unsigned 64 x). apply Hnone. revert Hx. rewrite at_u by (u_norm; lia). u_norm. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
Qed.

Theorem asan_istrncpy_sealed : forall mem0 (dst : word) rom regs (ret : word),
  (forall i, (asan_sealed_src <= i < asan_sealed_src + 9)%Z -> mem0 (Z_to_bv 64 i) = None) ->
  store_ok Tgt_gzio_fuzzer_asan.M.loaded_segments mem0 dst 4095%nat = true ->
  (bv_unsigned dst + 4095 < 2 ^ 64)%Z ->
  (bv_unsigned dst + 4095 <= asan_sealed_src \/ asan_sealed_src + 9 <= bv_unsigned dst)%Z ->
  ret_ok ret -> getr regs 1 = ret ->
  getr regs 10 = dst -> getr regs 11 = Z_to_bv 64 asan_sealed_src -> getr regs 12 = Z_to_bv 64 4095 ->
  exists regs',
    msteps Tgt_gzio_fuzzer_asan.M.loaded_segments
           (mkst regs asan_istrncpy_entry mem0 rom) (mkst regs' ret (wbytes mem0 dst strncpy_sealed_bytes) rom)
    /\ regs_agree (fun r => In r istrncpy_clob) regs regs'.
Proof.
  intros mem0 dst rom regs ret Hnone Hok Hnw Hdisj Hret H1 H10 H11 H12.
  destruct (asan_sealed_src_img mem0 Hnone) as [Hs Hn].
  rewrite <- (at_0 asan_istrncpy_entry).
  apply (istrncpy_run _ _ mem0 dst (Z_to_bv 64 asan_sealed_src) rom asan_istrncpy_code Hs Hn); try assumption;
    unfold asan_sealed_src in *; u_norm; lia.
Qed.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
