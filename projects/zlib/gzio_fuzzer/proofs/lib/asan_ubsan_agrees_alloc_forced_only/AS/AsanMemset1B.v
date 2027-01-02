(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/simdjson/fuzz_dump/proofs/lib/AS/AsanMemset1.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/AS/AsanMemset1B.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import
  PropExec CatExec CatSim SeqExec StepTac Hoare StoreOk WalkTac MmapSim RefMemcpyLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import MemsetLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AsanMemset1B () := KReplay.lz_vm "#$ahC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init5Logic2eq00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS8PropExec4getrK!thD!u}>1Z!uv/!u--4True01C!t'@4BvWf!uSr5Hoare3at_!u+@!thB7Z_to_bvC56Stdlib6ZArith6BinInt1Z2le!sB>t!wx{9u64_range!yD83and00!uQA;bv_unsigned!u9<3powI!|N?0!sD>Z!tQC5bv_eq!tK=add!v_r@AsanMemset_codeB7ms_baseK!}';1C!s@76eq_ind!}a:x00I!u-q6CatSim6msteps00C:!t,m5WorldDTgt_!sd-_both1M?loaded_segments!#41{mks!|<s<!x[,1B>asanreflect_fx!t9r9!t5%Lib5cfill!t,~byte!xmo!vG34Walk2L8C;!t2~Walk7Aligned2LB!vM|8ms!sO%!~>:x01!{8{6regupd!t,|v_subw!t,~slli!#7B<sub!w||3c3!#?483and01K!#6Z~02!#7{19Datatypes4bool00!#ERH6bv_eqb!wf~addi!tz<6option00K!sHC2!#@2{step!zcw!#=[4W_933b8!t6~!t6$6Fo_04!xo<?!s<2>!y#$!sE+8is_eca!#8ks!tu5D!tu&!|P68!#@G$_r!xd~ep!#3B$!xd~!xd-c!xd~!xd-4!w|~!w|-4!w^{5v_lu!#7v<6shiftl!#H~@9bv_!#JO%!ttz8!yT$lu!yS~!yS/c0!yS~!yS-8!yS~!yS-!t5s7SeqExec<!w\$andi_at!w`~!w`/4!w`~!w`-cK!#>+@2!x$~!x$-c!|_{6v!w~$!t,r!#YS$4at_!#]&{9getr_sam!#X085False!#^k9!#\c$!#;G89!s_$_ind!sE83no!#ZS{:!uI$other!#Y+<!#ab+0!|x~!|x/!#Am~!#Am+50!|X~!|X,!t5t!#5Z&;!#FL&!#5Y~!#5Y0!#@h~!#@h+5!#@h~!#@h+5!#@h~!#QC~;ms_!t0$_ZZ!#Au;>pow_pos_nonneg!sN<:pow!sJ&!#9o<list02I4!sj&9micromega:ZM!s1';!t#%!u_$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eK!#hd4!u|-uni!t\?4kind!wX8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wg8!sp2!z'=!ur%!uRG5!v}<8B!sJ&C!zr@CZ!sT$Checker_sound!#E=A1!sxA=!sx0C!z&<4find!vkI5!vkE4!vKF!wZF7!#=$~_add!#=$~!#=$/d!#P=~!#P=+5!#P=~!#P=+!t5t!#=$-!#wat!#=$+=ms_v!xg&_Z!u;{9!yu'!#W2~!#W2,d!#RP~!#RP+5c!ys~!ys-c!vT~!vT/!#L+~!#L++6!#L+~!#L++!t5t!|C,!#{F~!#{F-@ms_!|H$mulhu!#7A~!#7A0!#MC~!#MC+6!#MC~!#MC+6!#MC{7v!w_%!xn|9!xf%c3!#^xr7StepTac6u_Z2bv!#Fc<prod!#uN=!sF%1!uw|5cf_s!#uI~!#uI,e!#?w~!#?w+6!#?w~!#?w+68!#D{D3!#F\H!xM}9wleb4!{Fv!xQ;!#>U~!#>U+6!#>U~!#>U+6!#>U~!#>U,e!#>U~!#>U+7!#>U~!#>U+70!$EZ?3!#8{z4btg!#j+{!#s[$bltu_tk!y+~!y+/!#>c~!#>c+7!#>c~!#>c+7!#e$|c_ltu!$7b<ltb!$#/<ltb_!$L#s!#UJ&6v_jalr!t+z!zQ%jalr_x!#q4~!#q4+46!zQ~!zQ-f!zQ~!zQ-f4!$<J~s!#=ms!xg'!#yc$zero!t/r!#>v+<!$Dx&_!$C[t!#Xi0!t4%refl!$F38or!$@23!s@,0!sZ<!#c%+5Lists4List2In!uB|7ms_clob!#9w~!#9w%ft!#4~@ge".
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanMemset_codeB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Set Keyed Unification.

Import ListNotations.
Open Scope bv_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

#[local] Ltac rwH :=
  repeat match goal with
         | H : getr ?rg ?i = _ |- context [getr ?rg ?i] => rewrite !H
         end.

#[local] Ltac unorm :=
  repeat match goal with
         | |- context [bv_unsigned (Z_to_bv 64 ?z)] =>
             lazymatch z with context [Z_to_bv 64 _] => fail | _ => rewrite (u_Z2bv z) by lia end
         end.

#[local] Ltac cond :=
  rwH; unfold c_eq, c_ltu, bv_eqb, bv_ltu; imm_norm; unorm;
  first [apply Z.eqb_eq | apply Z.eqb_neq | apply Z.ltb_lt | apply Z.ltb_ge]; lia.

#[local] Ltac pclits :=
  repeat match goal with
         | |- context [Z_to_bv 64 (ms_base + ?o)%Z] => wlit_replace (Z_to_bv 64 (ms_base + o)%Z)
         end.

#[local] Ltac stepat L F D vv tac :=
  chain_step; [reflexivity | eapply L with (v := vv); [exact F | reflexivity | exact D | reflexivity | tac] | step_simpl].

Section Walk.
  Variable mem0 : word -> option byte.
  Variables d cv ret : word.
  Variable n : Z.
  Variable rom : word -> option byte.
  Hypothesis Hn : (0 <= n)%Z.
  Hypothesis Hnw : (bv_unsigned d + n < 2 ^ 64)%Z.
  Hypothesis Hok : store_ok MSEGS mem0 d (Z.to_nat n) = true.
  Hypothesis Hret : ret_ok ret.

  #[local] Abbreviation CF := (cfill mem0 d n (cbyte cv)).
  #[local] Abbreviation PC o := (Z_to_bv 64 (ms_base + o)).

  #[local] Ltac msb F D oo :=
    chain_step; [reflexivity
      | eapply (cf_sb MSEGS mem0 d n cv Hnw Hok) with (o := oo);
        [exact F | reflexivity | exact D
        | gres; rwH; rewrite ?at_addi; reflexivity
        | imm_norm; lia
        | gres; rwH; reflexivity
        | lia | lia]
      | step_simpl].
  #[local] Ltac msw F D oo :=
    chain_step; [reflexivity
      | eapply (cf_sw MSEGS mem0 d n cv Hnw Hok) with (o := oo);
        [exact F | reflexivity | exact D
        | gres; rwH; rewrite ?at_addi; reflexivity
        | imm_norm; lia
        | gres; rwH; reflexivity
        | apply wleb4_c32
        | lia | lia]
      | step_simpl].
  #[local] Ltac msd F D oo :=
    chain_step; [reflexivity
      | eapply (cf_sd MSEGS mem0 d n cv Hnw Hok) with (o := oo);
        [exact F | reflexivity | exact D
        | gres; rwH; rewrite ?at_addi; reflexivity
        | imm_norm; lia
        | gres; rwH; reflexivity
        | apply wleb8_c64
        | lia | lia]
      | step_simpl].

  #[local] Ltac mret := stepret Fo_0f4 Do_0f4 ret ltac:(rwH; reflexivity).

  #[local] Ltac post := repeat split; gres; rwH; try reflexivity; solve_ms_agree.

  Definition L2 : list (Z * Z) := [(n-1,1); (0,1)]%Z.
  Definition L6 : list (Z * Z) := [(n-2,1); (n-3,1); (2,1); (1,1); (n-1,1); (0,1)]%Z.
  Definition L8 : list (Z * Z) := [(n-4,1); (3,1); (n-2,1); (n-3,1); (2,1); (1,1); (n-1,1); (0,1)]%Z.

  Lemma A_exit0 : forall regs,
    getr regs 10 = at_ d 0 -> getr regs 11 = cv -> getr regs 12 = Z_to_bv 64 n -> getr regs 1 = ret ->
    (n = 0)%Z ->
    exists regs',
      msteps MSEGS (mkst regs (PC 0) (CF []) rom) (mkst regs' ret (CF []) rom)
      /\ getr regs' 10 = at_ d 0 /\ ms_agree regs regs'.
  Proof.
    intros regs H10 H11 H12 H1 Hc. pose proof (u64_range d) as Hd. pclits.
    eexists. split.
    - stepb_tk Fo_000 Do_000 ltac:(cond).
      mret.
      apply mst_refl.
    - post.
  Qed.

  Lemma A_exit2 : forall regs,
    getr regs 10 = at_ d 0 -> getr regs 11 = cv -> getr regs 12 = Z_to_bv 64 n -> getr regs 1 = ret ->
    (1 <= n <= 2)%Z ->
    exists regs',
      msteps MSEGS (mkst regs (PC 0) (CF []) rom) (mkst regs' ret (CF L2) rom)
      /\ getr regs' 10 = at_ d 0 /\ ms_agree regs regs'.
  Proof.
    intros regs H10 H11 H12 H1 Hc. pose proof (u64_range d) as Hd. pclits.
    eexists. split.
    - stepb_ft Fo_000 Do_000 ltac:(cond).
      msb Fo_004 Do_004 0%Z.
      stepiv Fo_008 Do_008 (at_ d n) ltac:(gres; rwH; rewrite ms_v_add_at_Z by lia; f_equal; lia).
      stepn Fo_00c Do_00c.
      msb Fo_010 Do_010 (n-1)%Z.
      stepb_tk Fo_014 Do_014 ltac:(cond).
      mret.
      apply mst_refl.
    - post.
  Qed.

  Lemma A_exit6 : forall regs,
    getr regs 10 = at_ d 0 -> getr regs 11 = cv -> getr regs 12 = Z_to_bv 64 n -> getr regs 1 = ret ->
    (3 <= n <= 6)%Z ->
    exists regs',
      msteps MSEGS (mkst regs (PC 0) (CF []) rom) (mkst regs' ret (CF L6) rom)
      /\ getr regs' 10 = at_ d 0 /\ ms_agree regs regs'.
  Proof.
    intros regs H10 H11 H12 H1 Hc. pose proof (u64_range d) as Hd. pclits.
    eexists. split.
    - stepb_ft Fo_000 Do_000 ltac:(cond).
      msb Fo_004 Do_004 0%Z.
      stepiv Fo_008 Do_008 (at_ d n) ltac:(gres; rwH; rewrite ms_v_add_at_Z by lia; f_equal; lia).
      stepn Fo_00c Do_00c.
      msb Fo_010 Do_010 (n-1)%Z.
      stepb_ft Fo_014 Do_014 ltac:(cond).
      msb Fo_018 Do_018 1%Z.
      msb Fo_01c Do_01c 2%Z.
      stepn Fo_020 Do_020.
      msb Fo_024 Do_024 (n-3)%Z.
      msb Fo_028 Do_028 (n-2)%Z.
      stepb_tk Fo_02c Do_02c ltac:(cond).
      mret.
      apply mst_refl.
    - post.
  Qed.

  Lemma A_exit8 : forall regs,
    getr regs 10 = at_ d 0 -> getr regs 11 = cv -> getr regs 12 = Z_to_bv 64 n -> getr regs 1 = ret ->
    (7 <= n <= 8)%Z ->
    exists regs',
      msteps MSEGS (mkst regs (PC 0) (CF []) rom) (mkst regs' ret (CF L8) rom)
      /\ getr regs' 10 = at_ d 0 /\ ms_agree regs regs'.
  Proof.
    intros regs H10 H11 H12 H1 Hc. pose proof (u64_range d) as Hd. pclits.
    eexists. split.
    - stepb_ft Fo_000 Do_000 ltac:(cond).
      msb Fo_004 Do_004 0%Z.
      stepiv Fo_008 Do_008 (at_ d n) ltac:(gres; rwH; rewrite ms_v_add_at_Z by lia; f_equal; lia).
      stepn Fo_00c Do_00c.
      msb Fo_010 Do_010 (n-1)%Z.
      stepb_ft Fo_014 Do_014 ltac:(cond).
      msb Fo_018 Do_018 1%Z.
      msb Fo_01c Do_01c 2%Z.
      stepn Fo_020 Do_020.
      msb Fo_024 Do_024 (n-3)%Z.
      msb Fo_028 Do_028 (n-2)%Z.
      stepb_ft Fo_02c Do_02c ltac:(cond).
      msb Fo_030 Do_030 3%Z.
      stepn Fo_034 Do_034.
      msb Fo_038 Do_038 (n-4)%Z.
      stepb_tk Fo_03c Do_03c ltac:(cond).
      mret.
      apply mst_refl.
    - post.
  Qed.

  Lemma A_cont : forall regs,
    getr regs 10 = at_ d 0 -> getr regs 11 = cv -> getr regs 12 = Z_to_bv 64 n -> getr regs 1 = ret ->
    (9 <= n)%Z ->
    exists regs',
      msteps MSEGS (mkst regs (PC 0) (CF []) rom) (mkst regs' (PC 0x40) (CF L8) rom)
      /\ getr regs' 10 = at_ d 0 /\ getr regs' 11 = cv /\ getr regs' 12 = Z_to_bv 64 n
      /\ getr regs' 13 = at_ d n /\ getr regs' 15 = Z_to_bv 64 9 /\ getr regs' 1 = ret
      /\ ms_agree regs regs'.
  Proof.
    intros regs H10 H11 H12 H1 Hc. pose proof (u64_range d) as Hd. pclits.
    eexists. split.
    - stepb_ft Fo_000 Do_000 ltac:(cond).
      msb Fo_004 Do_004 0%Z.
      stepiv Fo_008 Do_008 (at_ d n) ltac:(gres; rwH; rewrite ms_v_add_at_Z by lia; f_equal; lia).
      stepn Fo_00c Do_00c.
      msb Fo_010 Do_010 (n-1)%Z.
      stepb_ft Fo_014 Do_014 ltac:(cond).
      msb Fo_018 Do_018 1%Z.
      msb Fo_01c Do_01c 2%Z.
      stepn Fo_020 Do_020.
      msb Fo_024 Do_024 (n-3)%Z.
      msb Fo_028 Do_028 (n-2)%Z.
      stepb_ft Fo_02c Do_02c ltac:(cond).
      msb Fo_030 Do_030 3%Z.
      stepn Fo_034 Do_034.
      msb Fo_038 Do_038 (n-4)%Z.
      stepb_ft Fo_03c Do_03c ltac:(cond).
      apply mst_refl.
    - post.
  Qed.

  Section Aligned.
    Variables k n1 : Z.
    Hypothesis Hk : (0 <= k <= 3)%Z.
    Hypothesis Hn1 : (n - k - 3 <= n1 <= n - k)%Z.
    Hypothesis Hkv : v_andi (v_subw (Z_to_bv 64 0) d) 3 = Z_to_bv 64 k.
    Hypothesis Hn1v : v_andi (Z_to_bv 64 (n - k)) (-4) = Z_to_bv 64 n1.

    Definition LB : list (Z * Z) := ((k+n1-4,4) :: (k,4) :: L8)%Z.
    Definition LC : list (Z * Z) := ((k+n1-8,4) :: (k+n1-12,4) :: (k+8,4) :: (k+4,4) :: LB)%Z.
    Definition LD (s4 : Z) : list (Z * Z) :=
      ((k+n1-16,4) :: (k+n1-20,4) :: (k+n1-24,4) :: (k+n1-28,4)
        :: (k+24,4) :: (k+20,4) :: (k+16,4) :: (k+12,4) :: LC)%Z.

    #[local] Ltac blockB :=
      stepn Fo_040 Do_040;
      stepn Fo_044 Do_044;
      stepn Fo_048 Do_048;
      stepiv Fo_04c Do_04c (Z_to_bv 64 k) ltac:(gres; rwH; imm_norm; rewrite at_0; exact Hkv);
      stepn Fo_050 Do_050;
      stepiv Fo_054 Do_054 (Z_to_bv 64 (n - k)) ltac:(gres; rwH; apply ms_v_sub_ZZ; lia);
      stepiv Fo_058 Do_058 (at_ d k) ltac:(gres; rwH; rewrite ms_v_add_at_Z by lia; f_equal; lia);
      stepn Fo_05c Do_05c;
      stepiv Fo_060 Do_060 (Z_to_bv 64 n1) ltac:(gres; rwH; imm_norm; exact Hn1v);
      stepat ms_step_mulhu_at Fo_064 Do_064 (c32 cv) ltac:(gres; rwH; apply mulhu_c32; unorm; reflexivity);
      msw Fo_068 Do_068 k;
      stepiv Fo_06c Do_06c (at_ d (k + n1)) ltac:(gres; rwH; rewrite ms_v_add_at_Z by lia; reflexivity);
      msw Fo_070 Do_070 (k + n1 - 4)%Z.

    Lemma B_exit : forall regs,
      getr regs 10 = at_ d 0 -> getr regs 11 = cv -> getr regs 12 = Z_to_bv 64 n ->
      getr regs 13 = at_ d n -> getr regs 15 = Z_to_bv 64 9 -> getr regs 1 = ret ->
      (9 <= n)%Z -> (n1 < 9)%Z ->
      exists regs',
        msteps MSEGS (mkst regs (PC 0x40) (CF L8) rom) (mkst regs' ret (CF LB) rom)
        /\ getr regs' 10 = at_ d 0 /\ ms_agree regs regs'.
    Proof.
      ltac2:(KReplay.run1z (kr_t_AsanMemset1B ()) [] "#';Dp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7!s,%8!s,%9O1S1:O1S1;O2S1<g003LS1=Q1;g003fS1>f0g005CS1?Q!t2$5fS1@!sx$!tE$AO1S1Bg006DS1Cg006`S1DQ15Q1BO2dO3S1EO2g007CS1Fp,1dg008\S1GO2S1HO3Q!t<$Q1>f1Q!t2$Q1@Q11!t,$O1S1IQ1CQ!sx&I!sx&JO2p,2cv!sd/2!sd-!uh%1!uk+KO1S1LO1S1M!st-M!st&N!tn$9:S1OQ1:p,1nO2S1P!t'/3!ti1!sv$QO1S1R!sv-R!sv&SO2Q!ua%!sr%!so/4!so11!tt/TO1S1UO1S1V!s|-V!s|&WO2Q!to$!sb'!x8&XO2S1Y!t2/5!t2-3O1!sr-!s7%!sw&ZO2p,3retO3g009`S1[Q1X!u%%g00:<S1\p,2n1Q1X!s8%Xp,1dO1g00<:S1]Q1[Q1Gg00<US1^!vY%dO2S1_O2Q1\Q1_g00=?!wX'!u\&`!s6$!z7$aO2S1bO2!t+$=\S1cQ16f0O1Q16f1O1Q1]!uL$6f2O1f1f0!u\$g00>:S1dQ1^f3f2O2!s/%1O2O3S1epB1000S1f!sa$!sL$2f1!sL%2f0!wU+6f3O1!sA$3S1g!s\'hQ1e!sE&4O1!t-$3!sB%g00>Xf2!tU%S1if0n20010!s#$12!s-%0i202b2pB0120i212b1!s2$1i221n!s1$2S1jQ!u`5hpB1120!s+$1!s+$2S1kf0!x_$?!xe'!{?+1!s2-2!ya-!sA/2Q1L!w:%lO1!s$,S1m!s,%nO1S1o!sA1pQ1CO3S1q!z&%g00?<S1rg00?YQ1aO2O2S1sg00AAS1t!v~$pO2!w1+!tv$q!w3$!s1$sO2O3dO4i231HpB212!zf+!uJ%p!z\':!so$!zW$uQ1s!zR$A[S1v!sS$q!#4?$B7Q1<!s%$]g00BQS1wg00D0S1xg00EiS1yg00GFS1zf<f1g00I1S1{p,4mem0!}H'g00JPS1|!#3I$1g00KoS1}O5S1~p,3romO5Q1yQ1zf0!|0%Q!sj4Q!se/MSO5S20!sb'S21O3!zz'!}H$0!}H'B!v}%2!zt$HO3S23g00O?S24f<!z[$2O2i245regs'!yF$4O2i251b!s3$5g00Pa!u{+Q1wQ1x!tz&!vE%!u8,!tT'23Q24f;!t+'!s{%g00Q;S25Q!s%@f:!u/'R!u/&6g00RZS27!#4:&GO2S28Q1>f:Q22O2S29O2S2:O3S2;!#47,8O1S2<!sl&=g00T9S2>!s^%!sL&I!sD&?O2S2@!{V-2Q1TO1S2A!zd&2BO2S2!sR$DQ2?!#5m,2!s%F1!s>@9O1S2E!{{/!tC'F!s73G!s3/HO1S2IO2S2JO3S2KQ26Q!#9F&kO2S2LO3S2M!v0,2AO1S2N!uj&O!u;92H!t2/PO2S2QO3S2R!sn'M!sf&S!}f+UXS2Tp,1n!tG'UO2S2VO3S2W!vK$!#:8&!sC$XO3S2Y!t{+!vc@1Q!ui/!tg/ZO2S2[O3S2\Q!uA'p,2n1O2S2]O3S2^Q2Sg00V5S2_!|G&O3S2`!tH$!t`$Q1rp,1k!s]+aO2S2bO3S2cg00WRS2d!{U0:!{U1S2e!s?%Q2c!}k&!}H/f!}H1Q2c!zl&g!}>&hQ24f:Q2cO2S2iO2g00WmS2jQ1xQ!t%'g00YLS2kQ1<g00YlS2l!wK$S!wT'G!#<Z,G!#4|$2mO3S2nf:!|]&SQ27!|<&mO2!{f&E!}Q$3n!#9E&20001g00ZYS2oQ1u!w]$7O1S2pO2S2!~E1fQ1tg00\8Q1;O1g00\ZS2r!s3$O2S2sg00]<Q1zQ1xf:!ss$!sc&g00^^S2t!tc$mQ1Eg00`FQ1tQ2kg00amS2uQ2tO1!v+$bmO=Q1jQ!#:3:!|S+oO1S2vO1S2w!y8,x!zf&yQ2oQ1qQ!u?%zQ!#9:$2x!#9:12y!#9:'2z!#9:%!#955!s}$!#95%2x!w7&{Q2qO3Q!#90$2y!sT$!yN,Q25f<Q26!wM&<!x%/O3S2|!w[%<!y5&}O2O3f0Q!#8h2Q!#69C!t3'28Q2}O2S2~O3S30Q2=Q!#5N$<Q2?O2S31Q2BO2O3S32Q2?Q2JO3!sa$LO3Q2OQ2QO3Q2SQ2VO3!sF$X!sF&[!sF&]!sF&!|f,!sE$bO3!{n533O3!#9?'dTS34!vC$8!vC=f0!u5$O3!vi$!u|,!sp,Q!|3%!s_+;!uo,1>f;!vg$!uV%5!sj2!sY&kQ1<Q!|Y&!wS$2<!|V,2<!xE%36Q2mO3Q3!v~$35Q36!vf%Q35Q1J!yE&0!#Hj$37Q1?Q37Q2B!sp&!s2$!sp&8!||4101Q2oQ2{!zV%39!x^S35!xF,;!xF$!t=$S3:!w{&!xC~Q!~A$e2S3;!~D%!t\${!~E/fTS3<Q36Q1JQ38g00h<!~E%Q2uQ3<!~@&ic!~@A1Q!~0-3=!|?%3>!vX$y!vX&?!~0&3=!~023>!~0+3?!~0=!s}$!~0&3=!ww&@Q39!~0+3>!zk5Q25f=!z50=!z5-A!wb+Q3A!wc%1^Q!y:1O3O2S3B!~LY!t0-f=!xl,!xi~!xi&S3C!}<+!~%%31!v<6!tn'f0Q!uY%!vc$!~&-C!~&832!sN2!}f6J!}L&2!t6$2Q1Jg00kJS3Dg00lhS3Eg00mHS3F!#W=&A!yU%G!wD$GQ1@Q2FO1S3H!}`'GQ3H!xg&IO2Q1MO2O1!}e73@!z3&J!#4G0!{w%n0!{t'2Q3@!{t/oQS3K!{q$Ig0119!{q-K!{q%12`O<!#;3A1Q2vO1S3L!{y,!#Bk%3N!tl$>!tl&O!{y'M!{y3N!{y,O!{y>M!{y-!#WZ$Q3J!{v,N!{v8Q25f>!{y0>!#:q$3PO2S3QO3S3R!zu,>!#4c-SO3S3TQ2?Q3DQ3EQ3FQ!wv+!wn$O3!w_-!|>R!t#%2JO3S3U!|#}V!{9+!x5-2J!uH'H!u5&S3W!#?j&I!#?j2J!we,W!we72JQ3W!#?P+J!wN<?!wN0?!#4I'!wE,?!#3<-S3XQ2?f0O3!xK$!vzOX!#3x2S3Y!vzuZ!#358U!t};3UQ1S!xV&oQ3N!|#&[!}m0V!}m$14GS3\!}p'!sx0g015kQ1S!#H>&0Q1LO1S3]Q!#^O%!#\O$3^!#3O&]Q3^!|=%2Lg017S!#FY&19:O2S3_g019ZQ3_!#6:%1>!z[$6O2S3`!s7$!#d6$1;AS3af0!{n$]!{n$]Q!t5$!#9+$bO2!uS$!v2%S3c!sv-R!sv&dQ!s=+3Q!s2,1H!t6+Q3a!y:%f0O2S3eQ!s~2!sX%!#M@$!sY-3e!u\$!sO-p,3HkvQ1Hg01<`!#`A$O6Q3Pf=O6Q3dg01>:S3f!~}%3Q!#^,$Q15O1S3g!xe$|O3S3hQ!#_v7fQ1hQ1g!|9+f4f!~l$^f4f!{<$!#^m$Q1if1!#^`6!#^Z$!#^T$!#^O%3i!t96f!#^O53jf0Q15!tr%f1O4!}g-5!w0&k!s4'|O2S3l!}V&dQ1R!s+$dp-0f0g01?\S3mg01@9S3nQ3mi261zn011260003!u/&!s'$i271e!tz$7S3o!yu$Gf0O6Q!sg%UQ3m!w{%p!~~%i283Hc0!s3$8!s9%!sd$8g01A4S3qQ3hO1eS3rO4O6Q3`g01AMS3s!yF$=Q3SQ26Q1=Q!wU&=O3S3tQ3iQ!uw/=!uw-!ul,=O2S3u!ul9!t~%C0S3v!s6&nQ3m!ur$91p!ur$90003!up,00S3wQ3m!v61129!s'$!v1'xQ1CQ2<!v1&Q!u}'!uv5Q3qQ3tO1eO5O6!|-$U!w|$Q3s!#8f'!uq1?O3S3y!uq3?!uq8?O2S3z!uq<Q!ul+v!s9,n!uS'!uo6{!v;%!sE/!up'00S3|!v6B!y>$I!v3Jy!v3&O@!#HP@!#?U-}!#?U%~Q3[!#?J&}!#?J2~!#:c+[!#?J=}!#?J,}!#B\$40Q3[!#?M+~!#:}:Q25f@!#;$/@!#;$5@!#;$/41!#>C'42!#:J'4!#?2L4!#>qs!#:r8Y!uo$!#QiEN!#Qi,N!v_&4!#GC%YQ25Q3YQ44!#KM&Y!#Qi'!#KM+p!#Qa,!#j%%45!#Qa:40!#<3$46!#<3/ZQ2sQ!#On+YQ40!#<--CUS47Q44Q1JQ45g01E=!#F{+47!#F{%Fd!#[0F!#[3$nO1S48O1S49O1S4:!z\+4;!z\%4<Q2oQ3~!t}&=!zg&4;!zg24<!zg+4=!zg=!s}$!zg&4;!#=t$46!zd+4<!zd>Q25fA!zg0A!zg&S4>O3S4?!zm,A!#G6,4@O3S4A!zp,B!zp,C!y}$!xC$4C!#Pj5p!#>d&4D!#PjO!t#&QO3S4E!#C@k4F!#P=11>Q42!#68$4G!vY6!uV'f0Q!u7%!w$$!u8,!sw,S4H!sz&2JQ4H!#HD/QQ2>Q2J!xq&I!#H?&P!#H?2Q!xq,I!#H?7QQ4I!#H?+Q!xZBB!xZ0B!#Lm$4JO2S4KO3S4L!x],B!x]/MO3S4N!x],O!x],PQ2Of0!u}4!x7?P!x7,Q!x7'S4R!x:eS!#4`74E!tj;4EQ1N!y^&oQ4<!wU&T!x>1!#HT$HK!#3I%!su1g01InQ1N!s%$SQ2Vg01KVQ3_g01M=!#Gp/4CQ2SO2S4UQ!#Gp,NdS4Vf0!sG$Q!#C7$4WO2!td$!y^'X!sk-B!sk&YQ!s=0A!s=&Z!s=1?!s=&[!s=/f!sS'\!sS1C!tM&]!tn+Q4V!xz&SO2f0!te2^!{E'LQ!s2+1P!sc/f0Q2L!s\0g01PB!#qB&g01QgQ1`Q1aO2S4_Q1\Q1GQ1`O2!$&$$!s?$!s<'bO2!#Go$!$$$%4`!sK'`O2S4aQ3ng01RO!sw%f1!tA$000i2:2Ha!tM$:S4bQ!sP$!sa'!s{/!sF$c!#AY$g01S3S4!s-$SS4eg01T?S4fg01TkS4g!sI%UTS4h!s1%V=S4iQ!s%$g01V\S4j!#8D$kO1O2S4lQ!s[$Q!sV$!sN$jO1O2!s6'j!#>C$mO3g01W;S4nO2g01WgS4oQ4eO1!s?$XGS4p!s5$g01XgS4q!tK%YES4rQ1df!~-$sf1g01YcS4tQ1dO1O4S4ug01ZAS4v!s8$g01Z_S4wg01[CS4x!s;'[nS4yg01\MS4zQ4zg01\mS4{g01]MS4|Q!sQ&Q4yQ!sG$Q!sB$^1S4}!tX%^\S4~!va$XO2S50g01_?S51g01_fS52!sA$!$-y%2S53O4g01`IS54O7S55Q2rQ4zO1Q4w!t::`iS56!sB7Q!tm9Q!th$Q!tc&GO2S57Q51Q!tY&3O2S58O4Q!tO%9!slA58Q51!sr&3^O2S5:!sa+;O7S5<!u7+!ts:!t0I53!s}&O7O8O8g01aM!s[,{O2S5=g01aof0f2!#Tr'baS5>!#98$!s6$cAf0f2O2Q5>O3dg01cm!u{%f1O3O4S5?i2;4__ffpB212;i2<8__varma!#Hi$<i2=5__wit!s5$=i2>4__x!#Q[$>i2?4__x!$%u$?!|E%!|e$Xf!xJ$@Q!$5#&!s6%AQ1[f1!vV&BO2!sE,2!~N$f2f3!$&m$!~C,!}L$>!s+$?f0!#3>&f=p,2HkO4i2@7__arith!tp$@i2A7__sat16!s7$Ai2B!s7&7!s7$BQ4_Q4`Q4bQ4cp-0p-0!u0'dQ4dQ4eQ4f!}a'!}j2kO2Q4mO3S5CO3Q4nO2Q!}S+S5DQ!}Q&Q!}L$!s+'!}M$!y|$Ef3Q!}H+f1Q4sO4Q!}G&!{V:!yBB!{%%7O2S5Fg01dLS5GQ50!yR&!|ZBQ!|UVg01e3S5H!tL$H!zn'!tU%1!~3+IO3Q5:O3!{0$F!t\&g01eVS5J!t'7f5O6S5K!u%\!s|:6O6S5L!vbBI!tt$!}}'!tQ/!}]CGg01f:Q!#3c+`O2Q1:O3S5M!~t+NO8O8O8Q5=Q5?!|u%!|i%!|`%!|X%!|P%i2C4__x!#;o$Ci2D4__p!|z%Di2E4__p!|z%E!zv31\f2Q1X!|a+2TQ2Tf1!|f$3^O!|f$f4!sE$f6Q1[f3!s=$O2Q1\f3!#<H3!}15!s+$C!s+$D!s+$Ef0!}r%!$/\%5OQ1[!$@i$2UO2S5P!s3$!$-=$1nf<p,3Hn1!}m%!#UB$@!}W%!}L%O4Q4\f>O6Q4]Q3fQ!#Jo&Q!#[W%1>Q4E!#Xg'!#J%&!#Xg0OO3S5Q!#Xg2O!#Xg7OO2S5R!#Xg-!#ZQ%N!#WDH5QO1eS5SO5O6Q4[Q3s!#M^$4>Q2S!tb'SQ26O3S5T!tb0SQ26!#`74SO2S5UQ3k!tb,M!xL%!#Z8+{!#\eB5!$Fd$R!u:JT!u:$W!u:%Z!vw$?Q2=Q4@!u;1=O3S5X!u;3!#_S-5UQ!#_H-!u04v!s18w!#\9<5Y!sB<!#\RE!#__J5X!#__&4Y!uu$!#R0%!uu1?O3S5Z!uu3?!uu2!#_L,MQ!wO&!#^%I5Z!wO$[!tX%U!tX$!{f'2SQ!wh&!{i&S!{i3!ty/!{i$\!ty3O!ty1!{^/!wp?{!we>]!zID^!|]P\!#`{I!#YE,5_!#YE$5`Q4T!#SG%5_!#SG15`!#SG+T!#Y:<!sr$!#Y:%5_!#Y:%T!#S^'5`!#S^@Q25fC!#Sa/C!#Sa$5a!#a%0C!$%ANS5b!#XkE5b!#S>&S5c!#SA[5d!#SA8R!ur$!#SA6RQ1J!#T]%oQ5`!#SA$5e!#SA/S!#SA$f]S5f!#SD&!sx0g01h@Q1JQ1EQ1SQ2Xg01ih!#SD$kO!#SD0Q!vq&g!#SD-m6S5h!#SD$5bQ26O2O2!td$!uC%S5i!sh-P!sh&jQ!s=0O!s=&k!s=1N!s=&l!s=1L!s=&m!s=,4J!s2-W!#R^+5hQ5a!#S<$!t`-n!t`16O2S5oQ!s=+2L!s2,!#ub-!u]$!#SS$X!#]I2!$Ct&!#<~'O2!s_+f0!tL0p!|8$;Q2XO2S5qQ5hQ1H!s~$g01nTS5r!sr%!so$!#GR-Q1d!#Fl&!#Fg+rQ1d!#IS$s!#FHB!#M1G5NO7S5t!#AfB!~>$!#J[&0O2S5uQ1[f0!#@d']Q5AQ1\f1Q1bO2S5v!#U</>f0!$G>%HkO2!t#$!#?s1O6Q4JfAO6Q5oQ3fQ!#^/&!#?u&4WQ3s!#]_'Q26Q!#>I%1>Q4R!#@6+!#]u%!#@60SO3S5w!#@62S!#@605U!#@'41M!#6LIw!#:u&5mQ3s!#a+$4KQ22!tT'2!#@$%x!tT02!#@$7!{T$y!#@$/BQ!#?PQxO1eS5z!tb%l!v9$LQ2=Q4M!tc1=O3S5{!tc3!#?P/y!#?P/B!#:^1!#>v+!#:7;|!#>`O{!u0$}!u0%k!u0$!#d6%!u01?O3S5~!u03?!u02z!vb6!#>cJ~O1eS60!tX%j!tX$!zT'22Q!v{'g!zW1!tq/OO3S61!tq3!#>[/y!#>[/B!#>[=|!#B~_!#>UI61!uj$2!|i/2!|i3!uY/SO3S63!uY3S!uY2U!wL0|!|iO63!t`$4!#@:D!#@=$9O1S65!#@B'66!#@B$67Q5e!#@B%66!#@B167!#@B'5e!#@B<!sr$!#@B%66!#ut$68Q5e!#@E'67Q!#@EBQ25fD!#@H/D!#zH5D!#@E>S69!#l>'6:!#@K'6;!#?~'6<!#@VB6<!#@HZ!#@E75c!ur$!#zB9nQ5cQ25Q5cQ1SQ2oQ1>Q5cQ44O2!$4>/!x:%!$]P$S6!$Gl&3]Q6!$Gl%6>!#z&:68!#AF$6?!tT/5dQ2sg020!#z+&5cQ68!#AC,21]S6@Q1SQ44Q6>g023E!#z++6@!#z+$24l!$JtB!z1/A!z1&B!tg$!#|8$S6C!z<'A!z<3B!z<+6C!z<>A!z<-A!#GX$6?!z9,B!z9GQ25fE!z<0E!z<6E!#G[FS6D!z9,E!z9,F!sO$!xR$6FQ2O!xR2!xE$O3O2S6G!#z+F!sv&[O3S6H!#H4S6I!#yc46;!#W4$6!$@{6!u5'f0Q!tn%!vw$!to,!sw,S6K!sz-:!sz&LQ!s=+2QQ6K!#yz/[Q2o!s=$=O2S6M!#yz&ZO2S6N!y&02[O2S6O!y,'M!#z$7[Q6M!#z$+[!xnKF!xn0F!$Ps+6P!xq,F!#}#$6Q!#z-$6RO3S6S!#z-'6T!#4;+U!y$,V!y$,W!y$,XQ26f0!vi4!xZ6X!xZ,Y!xZ'S6Z!x]M[!#4L76H!tI;6HQ44!yi&oQ6B!}b&\!xa1Q2sQ!$CW'!ss1g026SQ44Q1N!#4s/1!$u#41Q1U!#3'&!s$,S6]!#5>,]!#5>%^Q2]g028;Q3_g029b!#NX/6F!#]U$6_!#K;'Q!$Cc3!s~$O3!#N^$]!zt,`!sn-!#X+$S6aQ!s=+2VQ6`p,4Hn1vQ6aQ3fQ!~G'Q!#XE+|O3S6b!#XE2|!#Z@1!$@G,MQ!$?[1!#>5BbO1eS6cO4O6Q6_Q3sQ!#3k&Q2SQ!#ZY%1>Q6H!#Z@'!#31&Q!#Za'!#>oC!#>r$8O1S6dO1S6e!w],f!#7l%gQ6\!#7a&f!#7a2g!#7a+\!#7a=f!#7a,f!#7a%\!#7a+g!}qJQ25fG!}t0G!#7d5G!$+v,6hO!#XDD6i!}b,j!}8,k!}8,l!#7L<6l!}T2S6m!}W>n!}W9Z!u{$!t0/g02;IS6o!t2$ZQ1N!~`1oQ6g!}c&p!}c0[!#>0$=1!}b$!s~0g02>[Q1NQ36Q1!u&-g02@C!|w%Aj!|w1Y!$Ec$6q!|w+g02CQS6r!#XQ$6l!#XQ'!tl,!|x's!so-X!so&tQ!s=0W!s=&u!s=1V!s=&v!s=1U!s=&w!s=1T!s=&x!s=1S!s=&y!s=,6R!sI1Y!#X\$6z!uU+Q6rQ6h!#Y9$!uH5{!#3'&[Q!s2'!sJ$!se02>f0!z<&|Q2[!sp7g02E1!s`%2[!sn$dQ2Z!|f$=Q1df0Q2!$TN&6Q6NQ6Og02FTS6}Q2Z!#Xr/!#Xo3!#x=$!#Xj+!#sZ?7!$#C+!#<t$~!#wp&!#X\9!$-C%2ZO2f!$M2$!#Wn/!tim6~Q5GQ!#u,'!t^=\!vW$b!t^9O3O6O3Q6QfDO6Q6zQ3f!#<S'!#rG,6Z!#Y7'!#<f&Q!#YX+6y!s]$PQ2=Q6R!#8S&=!#8S$70!#8S/=!#8S03u!#8S-2<!#8SQ70O1e!#8P$x!tk$!#?g%Q2=!tU-?O3S71!tU3?!tU2z!tU/!#U_P71O1eS7!#Rs$6w!tX$!#A6%!tX16O3S73!tX36!tX2k!tX6!#ZuI73!tX$4!tX%v!tX$!#B]%!tX1OO3S75!tX3!#w@/u!#Vx-2<Q!#mVP75!tX$6!tX%u!tX$!#D+%!tX1SO3S77!tX3S!tX2U!tX/!#XR;!#ok+!#XRV!#VpJ77!#`[&6t!uN$!#FI%Q2=Q!xs'q!s?$!|X'2=Q!wZ&!|[&=!|[3=Q!vI%O?!#PUA!#?g+78!#?g$79Q6!#gj$dQ78!#?g179!#?g+p!#?g<!sr$!#?g%78!#?g%p!#?g'79Q!#?g-!#<c$!#?j=H!#?j/H!#?j5H!#q,O7:!#?g'7;!#?g'7<!#?g'7=!#?K27>!#?y97>!#?d<7?!#?d46oQ6m!ux$!ss0!s=%2oQ79!#?M$7@!%;G>Q4dg02H!$0f$dO2S7Ag02HRS7!#`a&,1kQ2pO4Q1}O3S7CO5S7D!#@E+n!#@E$I2S7EQ1x!t72!t4$p,3Hnwp,3Hok!u&%!#@e'JQQ1J!#KI,G!#Jq+!%1:&7FQ1}!$+L%k!#A2/L9!#A2$M!#J8-l!#Of$7GQ5p!s=-k!s=&H!s=1j!s=&I!s=,2XQ5pQ5qQ7IQ3fQ!#E:&!~x'?!#95%J!~x0?!#951z!#Jb/I!#95RJO1eS7KO4O6Q7H!}H$!#F^%Q2?!tX-6O3S7L!tX36!tX2!#kU,I!#4R:w!s4$!#}[:7M!#jJB7N!#8]OL!uW$OO5O6Q7G!uW$!#I+%!uW1OO3S7P!uW3!#8]/z!#hW/I!$0lQ7P!tX$Q!#5['m!~_%3s!#J?2!tg1SO3S7R!tg3S!tg2U!tg5!#7sKR!tg$!$2U%!#v[@!#vQ-!$<A?2OGS7TQ!$9L%7O3g02OjS7UQ!$Eo'!#vME!#7m$rf0!}Z$f0O3!#v&-O1!sW$!#E50!|i&!vj+1!#yi,!#H|37V!#yp&!sA+2S7W!we'SO2!}O$!we2!#Sy$g02PQS7X!#55'!$Ba/!v[C!$>IP9!$>L:3O6!$=t,59!$='GD!$<V&]Q5uf1O2Q5A!$;e3Df0Q1[p,1kQ3^O2!#z:+3!w;6!ur5!$EO-5C!$E-27Y!#Ii+u!v3D5!$Axp4O6Q5;!$AKJ!{'+!#Lr%pO2S7Z!$D6%!$L@'!$ADI!wE1dQ5@Q1]f3Q!$JX$[Q1rf2!t1$f3!$JQ<!we+5O!$JZ'C!wb%5!wb5OK!#roC6dO1S7[!#B5+\!#B5%]Q7@!#B5&\!#B52]!#B5'7@!#B5=\!#B5,\!#B5$7@!#B5+]!#B5PI!#B5/I!#B55I!#B5N!#B2&!#B/&!#B++^!#B+3_f0Q!#?u,!#B++_!#B+&S7`!#B/5a!#B/77>Q7]!sv2!ut%7>Q1S!sv$Q2oQ7]!z1&b!sS/7?Q2sQ5fQ6oQ1x!ss2g02R4Q1SQ1JQ44Q2bg02S\!#@O$UC!#Z[/7!%9}$S7c!#WE+!$4%&7_Q2O!#ZV$b!#6/+d!sc-!%Ep%7eQ!s=0!%@g$S7f!s=,2X!sI1=!#ly$7g!tE/Q2X!#YK$!t=-h!sg']Q!s2,b!#7{/!sT-i!#7t&bO2S7j!sz%Q2]O2Q!$2a$!%PH'!$S7>!$RS95Ef2!$RI0!$\w'7k!$RQ`8Q!$RA-S7l!#5GC5!$RfuQ!$Ra/3Q5F!$RQ-!#=L+KO7S7m!#7:Z!$QqBF!$Qq1S7n!#:~+t!$Q/$!#6kMC!#6q%B!$Pq90!$`b$7o!$['%2O2S7p!$Q%/3f4!$Q%&2O2f5O2Q1]f7Q1[f5!$7C,!$7_$4O2Q1\f4Q!%i#$!$Q87!$Q>F5OQ5P!$Px&!zq$fCfD!$Q#-9!#8:54O6Q7gQ3fQ!#P$&!#Dw&O!#Jk%q!#Dw/O!#nO1R!#\z/N!#JkRqO1eS7!#^r'7>!#zz%sQ!#QT1Q2O!tg-SO3S7s!tg3!$/G/R!#XN/N!$/GQ7s!tg$t!#I{$f!v>$!#SV%Q!#Lj&e!tu$;!#Lj+!#JR&c!s?$<!#JR+!#I9+7>!#I9'!uW4?Q!#Gx$!$IsB!#<f-u!#<f%vQ7b!#<f&u!#<f2v!#<f+b!#<f=u!#<f,u!#<f%b!#<f+v!#<fOQ25fJ!#<i/J!$|A&7wO3S7x!#<o+J!#pj,7yO3S7z!#<u&S7{!#<x&S7|!#<{&S7}!#X5+~!#=%&S80!#X5'81!#=/'82!#=/28!#{3'S84!#=:684!#=+485!#=+8`Q7v!#=+47`Q2oQ7v!#<y$86!#X5AQ7AQ!#W{&Q2TQ2a!s_&7!#X,$7CO3O5S88!#=f+aQ2sQ!#W}H!tr$!#>$'VjQ1SQ1NQ6^Q7CQ2aQ87!#Wa/XR!#>8$Z9!#<,+7iQ7j!{#$`!#iL%f!#@U'!$D<'!#Oo0!$GO6u!#knH!#Gh$!#Os+3O3S89!#Gv$g02[`!%c:$8:O2O3Q7U!#9x%89Q7ZO3S8;!#P>G!#8B$!#8#&!#PG%Q1rf0f1O2S8<Q8:O2Q2TQ8!${Y$!#PZ&!#7'$f0!$`j'!$Gd6!#@J,_!#~O$8=Q7V!#P|37VQ7WQ8=!vp$^!#PE6!w='!#}#%!w=+!$Xb+!#Pa>!s%%!#MU-!#@0$sf1Q5EO4S8>!#?q`0Q51Q5I!$k4|!#?L0IQ58O3S8?!#?O+3!#?O-!$i/I7Q51Q!y?+!#>_W!v~0!#>?21!#>?-4!#Nj%GQ2TQ1r!$r@$!yi%2!#=zFf0!#=q$n!z0+fE!#=o$O6!z86!xs;!}E3!xhE!#Bq:K!v|B!w^$8?!$mdQ!~O%8;Q!#S4'!yl'!wdb1]f3!$vt$2T!&'1%2!#SE&!wY&!$m<$2pO!#ST5!wZ;!x]&U!#X=%2n1O2!wl0!wj&!#SjV!$/s0!&&7$!s$1S8@!#>;$8AQ86!#>;%8@!#>;18A!#>;'86!#>;<!sr$!#>;%8@!#>;$8!%;D+8A!#>;SK!#>;/K!#>;&8BO3S8C!#>;+K!#>;,8DO3S8E!#>;'8F!#>;'8G!#>;'8H!#>;'8I!#>;+J!#>;+K!#>;+L!#>;3M!#>;+Nf0Q!#<B,!#>;%N!#>;5O!#>;784Q8A!sh2!s=$g02\>S8PQ8AQ!%c#%QO1S8QQ1?Q8QQ1@Q2EO1S8!&7L&8QQ8!&7L%8S!vG%T!t#/8!%kS$2][!#To%!tI1g02_@Q44Q1WQ8Sg02`!$at$2bO!#9~+83!#SJ$8!%67&2kg02d6S8!%67%8N!x|$5Q1V!yp&WO!%%n&!ut%S8!%5?,82!sv&YQ!s=+2]Q!sI03Q8WO2S8Z!tA+Q8VQ2]f0!s~2[!s~0!s[%\Q!s=01!s=&]!s=10!s=&^!s=07~!s=&_!s=1}!s=&`!s=1|!s=&a!s=1{!s=&b!s=1z!s=&c!s=1x!s=&d!s=/fJ!s<&e!s<-Y!s2'd!&:f%d!wV+eTS8ff0!}j&1YO2S8g!vK/6!s_%Q1X!s]+Q8f!#OW$!vt06!#5T'!sL+f!sI,Q1\!&9u$S8h!#5@$Q1\!sF&!sU+!&:>$!sx%1000S8iQ8h!sF,3!%/~'!sF%g02f!&;V$2!&9|:F1m!tl$F!s+$!#x&%Q8ipB1!s;$1122!#B9%Q1X!#mtN!#:a8!#Xi,7l!$e$F7o!$da%X!$d\42n1fF!$dZ7!#PV$3Q8gQ6}!u/3!$5fe!%-M+!$5[@1X!$5[~Q!#Cw%!$5[I1X!$5[?!$Mm&]O2Q6}!#_LN!#^}D!#^-D!#]#D!#\6-9!#\4n!%7z'!#D\$!#D=$3^O!|}$!%,x/4!#[u'[Q1G!#lR5!#[`YF!%,_A!}-p5N!}-J5v!}#7E!}#9O6!#9G-Q1Y!#48%eQ8efEO6Q8dQ3s!#W'$7wQ8W!#\-%8W!$$&$8j!#\--!s<$!#\-,1^!s<%O2S8k!$$5/VQ!$#6P8jO1eS8lO5O6Q8!#[b$xQ2=Q7y!tc1=O3S8m!tc3!$ld-8k!$ld/VQ!%dOP8m!$6B&8b!tU$!#Y]%!tU1?O3S8n!tU3?!tU2!$l1,V!{<%!$'>37M!$'>>!%cjm8n!w$$o!uQ%a!uQ$!#[}%Q8WQ!wA'`!s?$!#\3%!uj1OO3S8p!uj3O!uj1!$'Q-V!$'QQ8p!tq$q!tX%_!tX$!#]Z%!tX1SO3S8r!tX3S!tX2U!tX5!#c`J8r!tX$s!tX%^!tX$!#_%%!vK$!vd&]Q3sQ!#_7&!vd/\!s?$!#_E%!s?$!uK&Z!s?$!#_S0!sF$s!#d'&84!|_$!sN$!#_i%!t$/YQ3f!t$,!#g;%8U!s}72OQ!#er%!s}%!#g[&!s}+!#gT/!~L$t!#gT26!#i=1k!#gT/!$D0O8!%n8&O>!#O=M!#OO7l!#OO4!#O[0!#fp%8vQ!#J}'!#Ju'8R!$\L'S8w!#Oy&!#g628!#g6+8w!#Oy=!#g6,8!#g6%8!%2'+8!#g6TL!#Oy/L!#|y5L!#|yf!#OX1!#OU+x!#OU7xp!$p[:S8y!#OU0NQ8v!#OU5Ng02fQS8z!sp&!$a#$7FO2O2!#O'/O!#O'$go!#O'&!sw0g02iSQ1ZQ7F!so%g02k!$bJ%lb!#L`,!&Nj,!&_,%O3S8{O2S8|!#M~%1;!&Ux&!uC,}!si-LQ!sV%~Q!s=0K!s=%90!s=1J!s=&1!s=1I!s=&2!s=1H!s=&3!s=1G!s=&4!s=1F!s=&5!s=1E!s=&6!s=1C!s=&7!s=/f!u,'8!s<+!wP&8}!#}v$!v%&2Q98fEO6Q97Q3s!#WI$8BQ8{!#7#&{!#33$99!#7#/{!#>Y7!t@$:!#>Y/!wV'd!$~m:mQ3n!#;U-!%xc+!$?jB9;!#4?N99O1eS9<O5O6Q96Q3sQ!#Yj$8D!ud1=O3S9=!ud3!#?Z-9:!#?Z/!uY&!t]%!#?_J9=!#?_&95!tZ$!#[%%!tZ1?O3S9>!tZ3?!tZ2z!tZ:!#>kJ9>!v9$?!t]%4!t]$!#\U%Q8{Q!vR'3!s?$!#\c%!tv1OO3S9@!tv3O!tv1!#>k-!vR1!#>pI9@!tv$A!t]%!#:|$!#^7%!t]1SO3S9B!t]3S!t]2U!vU;!#>uI9B!t]$C!t]%1!t]$!#_c%!vU$!vn&0!s?$!#_q%!vn-8~!s?$!#`#%!s?$!uP%8|!s?$!#`50!sF$C!#=v'N!|{$!sN$!#`K%!t$,O>!~O1yg02nIQ1xQ8OO2Q!#7:'1GO2p,4HretO6O7Q8wf0!#j[%3O7Q86!s507b!s51@!s506p!s51\!s51M!s5,Q6LQ3fQ!%+I&!#@c&6JQ3sQ!%+T&!#@\06<!#@\'!%+j&!#@\0!|5$D!#@\2?!#@\1z!#@\5!|0KD!$Ya'C!uP05e!s504T!s51I!un-4GQ3fQ!&&k&!$%i&1>Q43!$%7'!&&~&!$%q,4=!sy03[!s51W!t0-3O!sB01>Q30!t%'!&Uy%~!t$-3?!sU2f;Q2|O2g02ohf;O1O6Q2z!sJ02dQ2hQ2!%F4,2`!%=^$9E!#<U,Q1H!#<R'9F!sS-^!sS&GQ!s=0\!s=&H!s=1Y!s=&I!s=1W!s=&J!s=1!%7h$S9K!s=1M!s=&L!s=1!#kD$S9M!s=1!%4R$S9N!s=1!&Xg$S9O!s=,29!sI-!u/$!$;=$1HO2Q29f9O6Q9OQ3sf:!w@$:!%<:,9NQ3s!s|$=Q2C!s?$!%>F$9M!s?$D!y:&22Q!%=,%9L!s?$K!y5'!sq,K!s?$M!|\&22Q!%:s%9!|_$2R!|_'2Q!%9R$Q9I!s?$!$ac'!t2,H!s?$Y!#4X%!t2-G!s?$\!#4X%!t2-E!s?$!#}91!t9,2g!sF$`!#KH&!sx+!vU+1;Q24f;!#GOD;Q26Q3e!#G@$!&ZHu!&pz%!&C@'!$s3%!tkN!#I<%HO2S9P!tv%6|!tv|g031IS9Qf:!tjB!z<$9PO3S9!&PQ%!uS%2BO2S9SO3S9!&OK+9!&OK'S9V!tx'S9W!#sd'9X!t~'S9!y?&O3S9Z!u+'S9[!u/8Q!tx$!sC2!s;&!sc&!s4&!z='!s4%!t=&!s4&!tV&!s4&!to&!s4&!u0&!s4&!&@-&!s4%!uo$9S!s4$!v/'g032of:O1g034VS9\Q7Lg0350S9]Q5TQ9!$=L'6!#G$%^Q9]Q8t!s+$jQ9]Q73Q3m!#|#$S9_O2S9`O2Q9\!se$`g035JS9aQ9^Q9_Q1t!ss%O2O3O3O3g035dS9b!s<%g036;S9cO3eS9dO6Q9\Q!$\l+=O3Q9]Q5XQ9]Q3t!tj-O!#F-%e!td$m!s@-=!s@&f!tr$S9gO2S9hO2S9iO2S9j!tx&XQ9jQ9\!s|$iQ9\Q9eQ9hQ9\!st$gQ9aQ!si$!u6'=!u6'!s$%Q!u7&=Q!u2$O6Q9a!u/-?!u/&Z!u/$yQ9]Q9D!ty$n!v_$1!v_+!#fP$!t2%?O2!t$,?!t$%S9kO6Q!v9'7P!s}$\!s+$Q!v-1OO3S9l!t3$p!t3$5!t3&S9!v#$nO2S9o!uu&\Q9o!s/$QQ9n!uc$lQ9!uc+O!uc,!t]'O!t]'p!tX&R!tL-S!#EQ%q!tf$w!tL$s!tX$r!s2$7!ue-S9rO2!t@$qQ9r!t@'S!t@%!t<'S!t<'sO6Q!ux-!tK$s!s5'2@f8O6!#9k%O4O4O4Q1s!#=O+i2G2Hd!s2$Gi2H2HcpB012Hi2I3Hn!#Me$Ii2J2H!%rr$Ji2K3H15!s3$Ki2L3H1!#=e$Li2M3H1!#42$Mi2N3H1!sZ%Ni2O3H1!&P:$Oi2P4regs!s4$Po").
Qed.

    Lemma B_cont : forall regs,
      getr regs 10 = at_ d 0 -> getr regs 11 = cv -> getr regs 12 = Z_to_bv 64 n ->
      getr regs 13 = at_ d n -> getr regs 15 = Z_to_bv 64 9 -> getr regs 1 = ret ->
      (9 <= n)%Z -> (9 <= n1)%Z ->
      exists regs',
        msteps MSEGS (mkst regs (PC 0x40) (CF L8) rom) (mkst regs' (PC 0x78) (CF LB) rom)
        /\ getr regs' 10 = at_ d 0 /\ getr regs' 11 = at_ d k /\ getr regs' 12 = c32 cv
        /\ getr regs' 13 = at_ d (k + n1) /\ getr regs' 14 = Z_to_bv 64 n1 /\ getr regs' 1 = ret
        /\ ms_agree regs regs'.
    Proof.
      ltac2:(KReplay.run1z (kr_t_AsanMemset1B ()) [] "#'IGp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7!s,%8!s,%9O1S1:O1S1;O2S1<g003LS1=Q1;g003fS1>f0g005CS1?Q!t2$5fS1@!sx$!tE$AO1S1Bg006DS1Cg006`S1DQ15Q1BO2dO3S1EO2g007CS1Fp,1dg008\S1GO2S1HO3Q!t<$Q1>f1Q!t2$Q1@Q11!t,$O1S1IQ1CQ!sx&I!sx&JO2p,2cv!sd/2!sd-!uh%1!uk+KO1S1LO1S1M!st-M!st&N!tn$9:S1OQ1:p,1nO2S1P!t'/3!ti1!sv$QO1S1R!sv-R!sv&SO2Q!ua%!sr%!so/4!so11!tt/TO1S1UO1S1V!s|-V!s|&WO2Q!to$!sb'!x8&XO2S1Y!t2/5!t2-3O1!sr-!s7%!sw$O2p,3retO3g009`S1ZQ1X!t~%Q!s2&2n1!v8$:Xp,1dO1g00<:S1[!sF$Gg00<US1\!vQ%dO2S1]!sU%<S1^Q1]g00=?!wU'!uY&_!s6$!z4$`O2S1aO2S1b!s]$=\S1cQ16f0O1Q16f1O1Q1[!uL$6f2O1f1f0!u\$g00>:S1dQ1\f3f2O2!s/%1O2O3S1epB1000S1f!sa$!sL$2f1!sL%2f0!wU+6f3O1!sA$3S1g!s\'hQ1e!sE&4O1!t-$3!sB%g00>Xf2!tU%S1if0n20010!s#$12!s-%0i202b2pB0120i212b1!s2$1i221n!s1$2S1jQ!u`5hpB1120!s+$1!s+$2S1kf0!x_$?!xe'!{?+1!s2-2!ya-!sA/2Q1LO1!s$1S1l!s,%mO1S1n!sA1oQ1CO3S1p!z#%g00?<S1qg00?YS1rQ1`O2O2S1sg00AAS1t!v~$oO2!w1+!tv$p!w3$!s1$sO2O3dO4i231HpB212!zf+!uJ%o!z\':!so$!{P$uQ1s!zU$A[S1v!sS$p!#4?$B7S1wQ1<!s%$[g00BQS1xg00D0S1yg00EiS1zg00GFS1{f<f1g00I1S1|p,4mem0!}K'g00JPS1}!#3L$1g00KoS1~O5S20p,3romO5Q1zQ1{f0!}+'qQ1r!wK-2Q1U!v[+2O2S21Q!t64Q!t1/MSO5S22!t-'O3!{F'!}l$0!}l'B!wL%23O2Q1HO3S24!sO9I!sO&5!#3v-kO2S26O3S27!s\9M!s\&8!}+$V5S29!tq&O3S2:!s[9R!s[&;!t9+Q1qp,1k!#3+%S2<O2S2=O3S2>!si9!vW%TO1S2?O1S2@!sy&A!#5-&!sq+BO3S2C!sl<!#5%$O3S2D!#4s+S2Eg00O?S2Ff<!~D$!s$-S2GO2i245regs'!}<$4O2i251b!s3$5Q1jQ!|{>!#<5-1Q!|P%!|B&2H!s1,!wV'JQ21Q!|'%2IO2S2K!|-02JO2S2L!s4'1!|1&!|+62!#;B':!sp$dO3S2MQ21O3Q!|#%2J!sT$!{z,Q1xQ1y!zy&=Q1pQ!{75f1Q!zD3!yy%!yI%!xr%!x5%!wM%2EQ2Ff=!vu3O2!vi'!vd%g00Pa!tX9<!tX9Q2J!tY12G!s{'g00Q;S2NQ!s%@f;Q2;g00RZS2O!}_'GO2S2PQ1>f;Q23O2S2QO2S2RO3S2S!y_-8O1S2T!w{&Ug00T9S2V!s^&5O2S2W!xv,2?!xU'XO2S2YO3S2ZQ25!#=&,2!s%F1!s>@9O1S2[!yu,!yr,\!s73]!s3/^O1S2_O2S2`O3S2aQ2;!|b'!~o%bO3S2cQ2A!t}92^!st/dO2S2eO3S2fQ28!#8Z'UXS2gp,1n!s{'hO2S2iO3S2jQ25Q!#3|$k!tJ+!v2@1Q!u8/!tL/lO2S2mO3S2nQ2AQ!~l%oQ28Q!#4W/pQ2;Q!#3w$qg00WRS2r!z10;!z11S2s!s?%Q2q!z51S2t!#710!sH$!yN$u!#7#%v!sE4!y5$w!uj&x!sE48O2S2y!u$1z!sL4;O2S2{!u<&|!sE4AO2S2}!ux&~!sE4DO2S30!#5W'31Q2Ff;Q2qO2S32O2S33O2S34O2S35O2S36O2S37O2g00WmS38Q1yQ!v4'g00YLS39Q1<g00YlS3:!|5$!|>+G!#Du,G!#49$3;O3S3<f;!}?%1SQ2O!|L%3;O2!s0%1EO2O2O3n!#A`&20001g00ZYS3=Q1u!y<$7O1S3>O2S3?!#3+-2tQ1tg00\8Q1;O1g00\ZS3@!s3$O2S3Ag00]<Q1{Q1yf;Q1u!sc+g00^^S3BQ1SQ3;Q1Eg00`FQ1tQ39g00amS3CQ3BO!#F_$bmO=!#8Q>!}Y+nO1S3DO1S3E!zo+3F!#3H$3GQ3=Q1pQ!u?%H!#8P%3F!#AU13G!#AU'3H!#8J<!s}$!#8J%3F!w7&IQ3?!#8J'3G!sT$!{Y,Q2Nf=!{}$!wM$=!x%/O3S3J!w[%=!{C%3KO2O3f0!#7=3Q!#6sC!t3'2PQ3KO2S3LO3S3MQ2UQ!#6>$=!|/%3NQ2XO2O3S3OQ25Q2`O3!sa$bO3!~:$eO3!~7$iO3!#3H&!sF$m!sF&B!sF&!|U,!~T'!}y23PO3!#9{'dTS3QQ1;Q2P!v@=f0!u2$O3Q3G!uy/!sp,Q!|0%!s_+<!ul,1>f<!vd$!uS%R!sj2!sY%!|[$Q!|V&!wP$2T!|S,2T!xB&SQ3;O3Q3RQ2NQ3RQ3S!vc%Q3RQ1J!yB&0!#Q&$3TQ1?Q3TQ2X!sp&!s2$!sp&U!|y4101Q3=Q3I!zS&V!x[S3R!xC,<!xC$!t=$S3W!wx&!x@{Q!~;$e2S3X!~>%!v9$I!~?/fTS3YQ3SQ1JQ3Ug00h<!~?%Q3CQ3Y!~:&ic!~:A1Q!~&/Z!|9&[!vU$G!vU&\!~&'Z!~&3[!~&,\!~&>Z!~&-Z!wt&]Q3V!~&,[!zh5Q2Nf>!z20>!z2-^!w_+Q3^!w`%1\Q!y71O!~F$_!~FY!t0-f>!xi,!xf~!~$%`!}6,!}{$3N!v96!tk'f0Q!uV%Q3[!}|0`!}|83O!sN2!}`6J!}F&O!t6$OQ1Jg00kJS3ag00lhS3bg00mHS3c!#_O&A!yR%d!wA$dQ1@Q2\O1S3e!}Z'dQ3e!xd&fO2Q1MO2O1!}_8]!z0&g!#4A0!{t%n0!{q'OQ3]!{q/oQS3h!u1$fg0119!{n-h!{n%12`O<!#;&A1Q!#:z$i!{v,j!{v&k!tl$[!tl&l!{v'j!{v3k!{v,l!{v>j!{v-j!v8$Q3g!{s,k!{s8Q2Nf?!{v0?!#:h%mO2S3nO3S3o!zr,?!#4]-pO3S3qQ25Q3aQ3bQ3cQ!wv+!wn$O3!w_-!|;R!t#%2`O3S3r!{|zs!{6+!x2-2`!uE'e!u2&S3t!#Q0&_!wb22`!wb,t!wb72`Q3t!#Ph+`!wK<@!wK0@!#4C'!wB,@!#36-S3uQ25f0O3Q3k!vwQu!#3r2S3v!vwrw!#3/8r!tz;3rQ1S!xP%3=Q3k!{y&x!}g0s!}g$14GS3y!}j'!sx0g015kQ1S!#H/&0Q1LO1S3z!}H$!#g9'3{!#3I&zQ3{!|7%2bg017S!#FJ&19:S3|O2S3}g019ZQ3}!#67%1>!zX$;O2S3~!s7$=Q1;g01;AS40f0!{k$z!{k$zQ!t8$O3O2S41O2!uV$!v5%S42!sv-o!sv%43Q!s=+3n!s2,1H!t6+Q40!y:%f0O2S44Q!s~2!sX%!#\8$!sY-44!u_$!sO-p,3HkvQ1Hg01<`!#hX$O6Q3mf>O6Q43g01>:S45!~z%3n!sr$6Q15O1S46!s:$JO3S47Q!#h,7fQ1hQ1g!|9+f4f!~i$\f4f!{<$!#f|$Q1if1!#fo6!ts$!s+%!#fi$2S48!t96f!#f^549f0Q15!tr%f1O4!}g-5!w0&:!s4&3JO2S4;!}V&dQ1R!s+$dp-0f0g01?\S4<g01@9S4=Q4<i261zn011260003!u/&!s'$i271e!tz$7S4>!yx$Gf0O6Q!sg%UQ4<!w{%?!~~%i283Hc0!s3$8!s9%!sd$8g01A4S4@Q47O1eS4AO4O6Q3~g01AMS4B!yF$UQ3pQ2!xQ$!wU%2UO3S4CQ48Q!uw-2U!uw-!ul+2UO2S4D!ul9!t~%C0S4E!s6&=Q4<!ur$91p!ur$90003!up,00S4FQ4<!v61129!s'$!v1'GQ1CQ2T!v1&Q!u}'!uv5Q4@Q4CO1eO5O6!|-$r!w|$Q4B!#8c'!uq15O3S4H!uq35!uq85O2S4I!uq<Q!ul+E!s9,=!uS'!uo6J!v;%!sE/!up'00S4K!v6B!y>$I!v3JH!v3&O@!#HJA!#?R+4L!#?R$4MQ3x!#:c%4L!#:c14M!#:c+x!#?G<!sr$!#?G%4L!#BY$4NQ3x!#:}'4M!#:}:Q2NfA!#;$/A!#;$5A!#;$/4!#R='S4P!#:J'4Q!#?/K4Q!#:uo!#:r8vQ4M!#Q]G@!#Q],@!v\&R!#G=%vQ2N!sq$R!#KD&v!#Q]'!#KD'3>!#QU+3>!sh&S!#QU:4N!#<3$4T!#<3/wQ3AQ!#Oe+vQ4N!#<--CUS4UQ4RQ1JQ4Sg01E=!#Fu+4U!#Fu%Fd!#ZyF!#Z|$mO1S4VO1S4WO1S4X!zY,Y!zY&Z!t}$M!t}&[!zd'Y!zd3Z!zd+4[!zd>Y!zd-Y!#=t$4T!za,Z!za>Q2NfB!zd0B!zd&S4\O3S4]!zj,B!#G0,4^O3S4_!zm,`!zm,a!yz$!xC$4a!#Pa4!xC$!#>a$b!#PaO!t#&eO3S4c!#C=h4d!#P411>Q4P!#62%e!vV6!uS'f0Q!u4%Q4Z!u5/!sw,S4f!sz&2`Q4f!#H>/eQ2VQ2`!xn&g!#H9&d!#H92e!xn,g!#H97eQ4!#L^+2e!xWBC!xW0C!#Ld$4hO2S4iO3S4j!xZ,C!xZ/kO3S4l!xZ,m!xZ,nQ2Af0!u}4!x4?n!x4,o!x4'S4p!x7bq!#4Z74c!tg;4cQ1N!yX%3=Q4Z!wR&r!x;1!#HN$HK!#3C%!su1g01InQ1N!s%$SQ2ig01KVQ3}g01M=!#Gg/4a!#l:$4sQ!#Gg,NdS4tf0!sG$!#G8&uO2!td$!y['v!sk-`!sk&wQ!s=0_!s=&x!s=1]!s=&y!s=/fB!s<&z!sS1a!tM&{!tn+Q4t!xw&8O2f0!te2|!{B'bQ!s2+1P!sc/f0Q2b!s\0g01PB!#rW&g01QgQ1_Q1`O2S4}Q1^Q1GQ1_O!$2V$G!s?$!s<'aO2!#Gf$!$0-%4~!sK'_O2S50Q4=g01RO!sw%f1!tA$000i2:2Ha!tM$:S51Q!sP$!sa'!s{/!sF$2p-0p-0!#AV$Q1dg01S3S53g01SSS54g01T?S55g01TkS56!sI%UTS57!s1%V=S58Q!s%$g01V\S59O1O1S5:O1S5;O2S5<Q!s^$Q!sY$Q5:O2S5=!s4'9O2S5>O3O3g01W;S5?O2g01WgS5@Q54O1!s?$XGS5A!s5$g01XgS5B!sc$B!tR%YES5CQ1df3O2S5Df2g01YcS5EQ1dO1O4f1Q!s2+S5Fg01ZAS5G!s8$g01Z_S5Hg01[CS5I!s;'[nS5Jg01\MS5KQ5Kg01\mS5Lg01]MS5MQ!sQ&Q5JQ!sG$Q!sB$^1S5N!td%^\S5O!vt$XO2S5Pg01_?S5Qg01_fS5!#Ej$7O2S5SO4g01`IS5TO7S5UQ3@Q5KO1Q5H!t5:`iS5V!sB:eVS5W!sB7f5O6S5XQ!u39Q!u-$Q5SQ!tq$e3S5Y!s7$!tw%!$9?%2S5Z!s9'!w4$[O3O4Q5TO7O7S5\!u1BQ!u+9!taB!vd%GO2S5]Q5QQ5[!tA&S5^Q!ub:6O6S5_O7!t_,!tH:^!tKB[!t@$Z!u[+O8O8O8g01a!s]-LO2S5`g01aof0f2!#V`'baS5a!#;%$!s6$cAf0f2O2Q5aO3dg01cm!uR%f1O3O4S5bi2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x!#SF$>i2?4__x!$+6$?i2@4__x!#49$@i2A4__p!sP%Ai2B4__p!sP%B!~c2!$?l$f2O2S5cQ1[f4Q1Zf3Q2g!$=f$O!s@$dQ1!$?v%!sP%ef6O2!s:,3O2!s\$f4!$-m$!#4y+!#40,>!s+$?!s+$@!s+$A!s+$Bf0Q1Zp,1kQ3{O2S5fQ1ZQ2gQ2h!s7$!$4_&5g!s0$!#6`&f=p,3Hn1p,2HkO8i2C7__arith!vL$Ci2D7__sat16!s7$Di2E!s7&7!s7$EQ4}Q4~Q51Q52!v1,53Q54Q55!#4w&=!#5$08Q59O1O2Q!#4w$S5hQ5?O2Q!#4p'S5iQ!#4n%!#4c$Q!#4^$!vV$j!#4M0kQ!#4H%!|Qp]!{+0!|C;4O6S5l!|C/H!t:Tg02OGS5!{>$5ZQ5[O3g01dLS5ng01f:!~0-_O2Q1:O3S5o!tg'!tG+!}JCnQ!s[+S5pO8O8Q5`Q5b!|F%!|:%!|1%!|%%!{y%!{c%!{R-!zl'!yc$q!$FQ$^Q1q!$F7&!}s$^f2!#<~3!z}4Af0Q1bQ1]p,1nf<!zG$wO5!z7%!z+%!yy%O4Q4zf?O6Q4{Q45Q!#Jf&Q!#[K%1>Q4c!#X['!#Ix&!#X[0AO3S5r!#X[2A!#X[7AO2S5s!#X[-!#ZE%@!#W8H5rO1eS5tO5O6Q4yQ4B!#MU$4\Q28!tb'8Q2;O3S5u!tb08Q2;!#`'48O2S5vQ4:!tb,M!wV%!#Z++J!#\YB5wQ1CQ1R!u:Ju!u:$x!u:%x!vw$]Q2UQ4^!u;1UO3S5y!u;3!#_G-5vQ!#_<-!u04E!s18F!#\,<5z!sB<!#\FE!#_SJ5y!#_S&4w!uu$!#R#%!uu15O3S5{!uu35!uu2!#_@,MQ!wO&!#]uI5{!wO$|!tX%s!tX$!{f'28Q!wh&!{i&8!{i3!ty/!{i$}!ty3A!ty1!{^/!wp?J!we>~!zIC60!|]P}!#`oI!#Y<,6!$HE%62Q4r!#SA%61!#SA162!#SA+r!#Y1<6!$W<':!sj$dO3Q4r!#SX'62!#SX@Q2NfD!#S[/D!#S[$63!#`u0D!$%/NS64!#XbE64!#S8&S65!#S;X66!#S;8pQ62!#S;8pQ1J!#TT$3=Q62!#S;$67!#S;/q!#S;$f]S68!#S>&!sx0g01h@Q1JQ1EQ1SQ26g01ih!#S>$kO!#S>0o!vn&9!#S>-m6S6:!#S>$64Q2;O2O2!td$!uC%S6;!sh-n!sh&<Q!s=0m!s=&=!s=1l!s=&>!s=1j!s=&?!s=,4h!s2-u!#RX+6:Q63!#S6$!t`-@!t`1;O2S6AQ!s=+2b!s2,!#uS-!u]$!#SM$6!#]@2!$R]&Q1G!$G0$O2!s_+f0!tL0B!|5$;Q26O2S6CQ6:Q1H!s~$g01nTS6D!sr%!so$!#C|-Q1d!#C?&!#C:+CQ1df1O2S6E!#B}Z!#K-HOQ1dQ3{O2!#K6'!#L/FpO7S6F!#A9BQ!#A#-0O2S6GQ1Zf0!t>%2Q1[Q5qQ1^f1Q1a!#I'/12>f0!$Vr%HkO2!s|$!#@c1O6Q4hfBO6Q6AQ45Q!#^q&!#@e&4uQ4B!#^I'Q2;Q!#?9%1>Q4p!#@~+!#^_%!#@~08O3S6!#r[38!#@~05v!#@s41M!#7<H6!#q,&Q6?Q4B!#an$4iQ!#6;$46Q23!#@p$6I!tT03!#@p7!|G$J!#@p/BQ!#@@P6IO1eS6K!tb%>!v9$jQ2UQ4k!tc1UO3S6L!tc3!#@@-6J!#@@/B!#;N1!#?f+!#;#;M!#?PN6L!u0$N!u0%=!u0$!#dx%!u015O3S6O!u035!u02I!vb6!#?SI6O!tX$P!tX%<!tX$!zT'23Q!v{'9!zW1!tq/AO3S6Q!tq3A!tq1!#?K-!v{3!#?K-K!#Cn_!#?EI6Q!uj$R!|i/3!|i3!uY/!|i$S!uY38!uY2!|i-BQ!x~%!|iLS!t`$T!#A&D!#A,$WO1S6!$f^'S6V!#A2%WQ67!#A2&V!#A22W!#A2'67!#A2=V!#A2,!$r<%6XQ67!#A5+WQ!#A5BQ2NfE!#A8/E!#{+5E!#A5>S6Y!#m$'6Z!#A;+[!#@n+\!#AFB6\!#A8W!#A5765Q6W!#z~;<Q65!t@$5Q1SQ3=Q1>Q65Q4RO2!$4w/!x7%!$_'$S6]!#zf&zQ6]!w1&^!#zf:6X!#B6%_!tT/66Q3Ag020;!#B3%65Q6X!#B3,21]S6`Q1SQ4RQ6^g023E!#zh+6`!#zh$24l!$KOB!z-/a!z-&b!tg$W!tg&c!z9'a!z93b!z9,c!z9>a!z9-a!#HE$6_!z6,b!z6GQ2NfF!z90F!z96F!#HHFS6d!z6,e!z6,fQ2;!xR'fQ2A!xR2!xE$O3O2S6g!#zhF!sv%2mO3S6h!#HyQi!#zG46[!#Wv$6j!vM6!u2'f0Q!tk%Q6b!ye0!#r'+6k!sz-Z!sz&lQ!s=+2eQ6k!#z^/mQ3=!s=$]O2S6m!#z^&lO2S6n!y#02mO2S6o!y&'m!#zd7mQ6m!#zd+m!xkKG!xk0G!$QK+6p!xn,G!#}c$6q!#zj$6rO3S6s!#zj'6t!#45+u!x},v!x},w!x},xQ2;f0!vi4!xW6x!xW,y!xW'S6z!xZJ{!#4F8h!tF;6hQ4R!yc%3=Q6b!}\&|!x^1Q3AQ!$D5'!ss1g026SQ4RQ1N!#4m/1!$}i41!$ye-!s$+S6}!#58,}!#58%~Q2Bg028;Q3}g029b!#OB/6f!#^<$70!#K}'Q!$D>3!s~$O!xG$!uW$!zq&71!sn-e!sn&2Q!s=+2iQ71p,4Hn1vQ72Q45Q!~A'!#>+&8!$Bn$73!#Y+1!$A8/5vQ!$@z-MQ!$@61!#>+A73O1eS74O4O6Q70Q4BQ!#3e&Q28Q!#[@%1>Q6h!#[#'!#3'&Q!#[H'!#>fC!#>i$VO1S75O1S76!w]+77!#7f$78Q6|!}]&77!#7[178!#7[+|!#7[<!sr$!#7[%77!#7[%|!}n+78!}nJQ2NfH!}q0H!#7^5H!$,W,79O!#Y'D7:!}_+7;!}5+7<!}5+7=!#7F<7=!}Q2S7>!}T:7?!}T9zQ78!t,1g02;IS7@!}Y$zQ1N!~Z03=Q78!}`%7A!}`0{!#>#$=1!}_$!s~0g02>[Q1NQ3SQ1S!sv,g02@C!|t%Aj!|t1y!$F;$7B!|t+g02CQS7C!#Y8$7=!#Y8'!tl,!|u'D!so-x!so&EQ!s=0w!s=&F!s=1v!s=&G!s=1u!s=&H!s=1t!s=&I!s=1s!s=&J!s=,6r!sI1y!#YC$7K!uU+Q7CQ79!#Yx$!uH5L!#3$&mQ!s2'!sJ$!se02Vf0!z9&MQ2m!sp7g02E1!s`%2m!sn$dQ2l!|c$=Q1df0Q2l!sR&6Q6nQ6og02FTS7NQ2l!#YY/!#YV3!#uU$!#YQ+!#tzEO!#<n'7O!#u,'!#XM8!$-|%2lO2f!$Mb$!#Wb/!tim7O!#tG/!t^=^!vW$a!t^9O3O6O3Q6qfEO6Q7KQ45!#<M'!#s',6z!#Y''!#<`&Q!#YL+7J!s]$pQ2UQ6r!#8P&U!#8P%P!#8P/U!#8P04D!#8P-2T!#8PRPO1e!#8M$I!tk$!#?a%Q2U!tU,25O3S7!#S`0U!$NM1D!#US-2T!#USQ7QO1eS7!#Rg$7H!tX$!#A0%!tX1;O3S7S!tX3;!tX2:!tX6!#ZiI7S!tX$T!tX%G!tX$!#BW%!tX1AO3S7U!tX3!#w|/D!#Vl-2TQ!#n:P7U!tX$V!tX%F!tX$!#C~%!tX18O3S7W!tX38!tX2v!tX/!#XF;!#pO+!#XFV!#VdJ7W!#`O&7E!uN$!#FC%Q2UQ!xs'B!s?$!|X'2UQ!wZ&!|[&U!|[3UQ!vI%O?!#PL@!#?d-!$r[$S7YQ7A!#?d&X!#?d2Y!#?d'7A!#?d=X!#?d,!$y`$Q7A!#?d+YQ!#?d-!#<c$!#?g=I!#?g/I!#?g5I!#qiO7Z!#?d+[!#?d+\!#?d+]!#?H3^!#?v97^!#?a:_!#?a47@Q7>Q7Y!sp2!s=%3=Q7Y!#?J%`!%C\>Q53g02H2!zw%O2S7ag02HRS7b!{2&,1kQ3>O4Q1~O3S7cO5S7d!t@+7?!#@B$I2S7eQ1y!t72!t4$!$+3$p,3Hok!u&%!#@b'JQQ1J!#KC,G!#Jk+!%1[%Q1~!#k9$1k!#A+/L9!#A+$M`!#>R+7!%'}%7fQ6B!s=-!$~w$S7g!s=1!%;k%7h!s=,26Q6BQ6CQ7hQ45Q!#E1&!~r'5!#9/%i!~r05!#9/1I!#JY/I!#9/RiO1eS7j!#92$gQ4BQ!#FU&Q25!tX,!#7X$k!tX2!#7X0I!#kC/I!#4L:F!s4$!#~9:7l!#j8B7m!#8WOk!uW$n!#4<$f!uW$!#H{%!uW1AO3S7o!uW3!#8W/I!#hE/I!$1JQ7o!tX$p!#5U&7!%#M%4B!#J62!tg18O3S7q!tg38!tg2v!tg5!#7mKq!tg$r!tg$!#w<A!#w2-!#D_?!$9B$[Q5]O3g02OjS7s!$D3+!#v3E!#7b$qf0!}R$f0O3!#uk-O1!sW$!#E&0!|d&!ve+1!#zE,!#Hq4t!#zL&!sA+2S7u!w`'8O2!}J$!w`2!#Sk$g02PQS7v!s<'!$?g4!vV?!#zbS!$>783O6!#zH-^!$<<G!$<6'[Q6Gf1O2Q5q!$;c3Af0Q5f!#yr+3!w26!$BR71dQ!$Al-F!ujD!$MMBQ!$Kd-!z-I!#}d$>O2S7wO3!$J#0!$?XN@!vN1!uS%cQ5!$H8$qf!$,l$f3!$?IA@!vp,!$Fv1C!$Fv$O6!v|5OK!#qiC!#Yy$x!#A;+y!#A;%zQ7`!#A;&y!#A;2z!#A;+`!#A;=y!#A;,y!#A;%`!#A;+z!#A;PJ!#A;/J!#A;5J!#A;N!#A8&!#A5&!#A2+{!#A23|f0Q!#>~,!#A2+|!#A2&S7}!#A52~!#A58^Q7z!ss2!uq%7^Q1S!#B#$3=Q7z!z<%8!tH07_Q3AQ68Q7@Q1y!ss2g02R4Q1SQ1JQ4RQ2=g02S\!#?X$UC!#Y^/7]!#?,$8!#54+Q!$3k&7|Q2A!#YY$=!#5='8!%$^,7\!sc&3Q!s=0[!s=&4!s=,26!sI1]!#kv$85!tE/Q26!#XN$!t=-6!sg'BQ!s2,=!#71/!sT-7!#7&&=O2S88!sz%Q2BO2Q!$2K$!%^s'!#3w1!$R\3!$OW4!$ON'8Q5;O1S8!$OV%!sD%<Q5hO3S8:O3!$O_1!$O\2!$Ob,4O2f2Q!$]:/DO4S8;!$Of}!$ZV$!%/J%2S8<!#<1'_O7S8=!$O^^Q5P!$Z:08>!$[SZ!#:B87O6!$6AG!$]L$ZQ5S!$]1-8?!$]1w!vv%S!$S^A8O6O7S8@!v~amQ1dQ8<Q5ZO3!$R_08A!t$+6F!$]7$!#:>Pi2F4__x4!s4$F!#:L%B012Bi2G4__p!|t%G!|<91[Q5ef4O2S8B!$\&%!yu$CQ1[f7Q1Zf2Q2gf3f5O2!$9`&!$9|$6O2f9O!$Sz&6f5O!$Sz&!sH'5O2S8DQ1^f5!$:42!s+;!#;{6F!#<%$!s+$B!s+$Gf0Q5fQ5gQ1bp,1k!$Th%p,2n1fCfD!$\8,!$Tz%<!#<K54O6Q85Q45Q!#S?&!#H<&A!#N0$8E!#H</A!#qc1s!#`9/@!#N0Q8EO1eS8F!#b1&7^!#~0$4BQ!#Tk1Q2A!tg,28O3S8G!tg2!#I}/5s!#[e/@!$2RQ8G!tg$HO5O6Q84!v>$!#Vm%Q!#P/%83!tu$[!#P/+!#Mo%81!s?$\!#Mo+!#LV,^!#LV+!uW35Q!#K=$!$MnB!#@w,8!%mN%8JQ80!#@w%8I!#@w18!%U`&:Q80!#@w<8!%mH,8!%mH$Q80!#@w'8J!#@wOQ2NfK!#@z/K!%$3&8KO3S8L!#A$+K!#s~,8MO3S8N!#A-&S8O!#A1&S8P!#A4&S8Q!#[L'8R!#A:&S8S!#[L'8T!#A@'8U!#A@28V!#A#'8W!#AK68W!#A=18X!#A=8}Q8J!#A=47}Q3=Q8J!#A2%Y!#[LAQ7aQ!#[:&Q2gQ2<!s_&Z!#[D$7cO3O5S8[!#Aw+~Q3AQ!#[<I}Q8J!#B9'VjQ1SQ1NQ6~Q7cQ2<Q8Z!#Z{/XR!#BI$Z9!#@>+87Q88!z|$}!#l`%5!#Dc'!$GD'!#S101!$KJ5k!#S4O!#L2'ZO3S8\!#L:$g02[`!%fr$8]O2O3Q7s!#;w%8\Q7wO3S8^!#S]G!#93$!#8N&!#Sf%Q1qf0!#8I$_Q8]O2Q2gQ8_!wU$!#Sy&!#7@$f0!#L-&!$Jl7!#D[,|!$%`$8`Q7t!#TC37tQ7uQ8`!vp${!#Sd6!w='!$$8%!w=+!$\Z+!#T$>1!#Q:0!$kaD!#AVEZ!$ia3!#TrSl!$jGK]Q5QQ!xA+!$jDZ8C!$P&$!$r2%Q1GQ2g!$jC$3O!#Qr$!$j;E5f!xb+fE!#Uc$!$j<5!#Uc<!{v3!#Gr$j!#G_%!#G\Z!${UBZ!#E&+8<Q!${5/!#VLN8^Q!#VA&!#HD'!#V?a1[f3Q1Zf1!$w>$!%~`%!#VP$!wf&1f2!wf&!#V_4!#VY>!#A=%!#MG$3Hn1!$o-7!#VWA!&&~,8!$B2%8bQ8Y!#<V&!$B#28!$B#+8Y!#<V=!$B#,8!$B#%8Y!#<V+b!#<VSL!#<V/L!#VR5L!#VRf!#<51!#<2+cf0Q!#:<,!#<2%c!#<22d!#<278WQ8b!se2!s=%3=Q8!$;^%8e!sH/8XQ3Ag037\!#V@%!sj1g02_@Q4RQ1W!w9$0Q1QO1S8fQ1@Q2[O1S8g!wI&8fQ8g!wI$g02`!$cV$2bO!#7e+8V!#UB%h!#Td%39g02d6S8i!#Vf$8c!t2$5Q1!$OM%8j!{+$3|!#U/+!$C2,8U!sv&lQ!s=+2BQ!sI0VQ8jO2S8m!tA+Q8iQ2Bf0!s~2n!s~0!s[%oQ!s=0T!s=&p!s=1S!s=&q!s=1R!s=&r!s=1Q!s=&s!s=1P!s=&t!s=1O!s=&u!s=1N!s=&v!s=1L!s=&w!s=/fK!s<&x!s<-Y!s2'd!#XR$!#=N$!wV$eTS8yf0!}3&1YO2S8z!vK/!#Ys$dQ1X!s]+Q8y!#MA$!vt06!#4J'!sL+f!sI,Q1Z!#4A$S8{!#46$Q1Z!#>p$!sU,!$|g$!sx%1000S8|Q8{!sF,!&Df$!sF,g039A!t3%!&C^:H1y!tl$Hi2I1x!s1$I!tw&8|pB112H!s+$I!#?}%Q1X!#nzN!#9g8!#XM,8>!$eqGZQ1Xf0O2S8}Q8C!$eS22n1fG!$eQ7!#NB$3Q8zQ7N!u23!$6ifP!$6^H1X!$6^~Q!#Ay%!$6^I1X!$6^?!$Nj&BO2Q7N!#aL3!xad!#pQD!z<$}!#pA1!xW'F!#G<7!#c=X89O2Q!#bz>!#bQD!#aPD!#_ED!#^<D!#]\,!%1H$!#prU!#]R/!s+$!#]J98BQ1[f6!#Aw,4!#]3+8Df8!#]+'5f4!#]+'^f4!%2$6!#\lqE!#\j4;!{,;!#:~+Q1Y!#5o%eQ8xfFO6Q8wQ4B!#VF$8KQ8j!#[I%8j!$&b$8~!#[I-!s<$!#[I,1\!s<%O2S90!$&m/VQ!$%nP8~O1eS91!#Z}$vQ4BQ!#Wf$8M!tc1UO3S92!tc3!$o2-90!$o2/VQ!%gYP92!$8t&8u!tU$!#Xx%!tU15O3S93!tU35!tU2!$nW,V!yk%!$,v37l!$,v>!%ftm93!w$$4!uQ%t!uQ$!#[@%Q8jQ!wA's!s?$!#[N%!uj1AO3S95!uj3A!uj1!$-1-V!$-1Q95!tq$6!tX%r!tX$!#\u%!tX18O3S97!tX38!tX2v!tX5!#b{J97!tX$8!tX%q!tX$!#^D%!vK$!vd&p!s?$!#^R%!vd/o!s?$!#^`%!s?$!uK&m!s?$!#^n0!sF$8!#cF&8W!|_$!sN$!#_+%!t$/lQ45!t$-!#fV$8h!s}72AQ!#e5%!s}%!#fv&!s}+!#fo/;O3S99!#fo2;!#hX1!$Fb,@!$FbQ99!vr$:O5O6O>!$dh/JQ8eQ!&SO'!&SD'8e!$dG7MQ8e!#O3'2!#dcTM!#O3/M!#O35M!#O3~9;!#O369;!$q;8g02nIQ1yQ8dO2Q8ef0!$'H%3O7Q8Y!s510!s507`!s51A!s506|!s51m!s5,Q6!y|$!$t0&!y|'6jQ4BQ!$t;&!yu16\!yu+!$tQ&!yu15O3S9<!yu35!yu2I!yu6!#56J<!%&}'c!uP17!s504r!s51g!un-4eQ45Q!%s6&!#nE&1>Q4Q!#mk'!%sI&!#nM,4[!sy03x!s51t!t0-3l!sB01>Q3!z'&4B!&F;$3L!t$-3\!sU2f<Q3JO2g02ohf<!&&J$H!sJ02rQ2vQ37!#Oh+2!$}v$S9!$%N/1H!#RE'9>!sS-!%8j%9?Q!s=0!%8?%9@!s=1k!s=&A!s=1!%8$%9B!s=1f!s=&C!s=1c!s=&D!s=1a!s=&E!s=1Z!s=&F!s=1S!s=&G!s=,2Q!sI-HQ9>!$+,%1HO2Q2Qf:O6Q9GQ4Bf!$Dr$R!%'y,9FQ4B!s|$UQ2Y!s?$!%-,$9E!s?$!#tY$`!s?$!%+l$9D!s?$a!y5'!sq,C!s?$c!|\&23Q!%&Z%9B!s?$f!|_'3Q!%%9$Q9A!s?$!&Yo%!t2/@!s?$k!#9h%!t2-?!s?$!&YK%!t2/=!s?$!&YY0!t9-2u!sF$!&Yg%!sx-2rQ2xQ36!y^15O2S9H!$JI/2o!s=&I!s=1n!s=&J!s=1k!s=&K!$Jw59KQ45!un,!}6&9J!uk1!|++9I!uk1!#xU'9H!uk8!#xM&Q2w!uk1!sx+2rQ2zQ35!uk18O2S9L!#mt<9L!u,$o!#mt72y!t:1!#ml'2rQ2|Q34!s{'!#rd&2{!st$!sW'!#r\%2rQ2~Q33!th1AO2S9!&%c$!$4]&!$rm+9N!wk1!sS$OQ!s=+2BQ9N!$5$&BO2Q9O!tH$n!#?C09M!vk8!#8L'2}!uW1AQ!#=z$Q2rQ31Q32!u%1DO2S9!%o:+f0p!&]z%!u+'Q!u+1!sV$RQ!s=0n!s=&S!s=1k!s=&T!s=1j!s=&U!s=1f!s=&V!s=1c!s=&W!s=1a!s=&X!s=1Z!s=&Y!s=1S!s=&Z!s=/f;!s<&[!s<+!ur%Q9Q!wM%!v%&2Q9[f!{-$Z!#4K/D!#<>&D!#C5%\!#<>/D!%>g7!t@$]!#N[/!&pu&d!%9=:<Q4=!#KW-!&3o+!$RLB9^!#DAO\O1eS9_!}k%Y!y^$!#6p'!ud/UO3S9`!ud3!#O\/]!#O\/!uY&!t]%!#OaK`!#?%&9X!tZ$!#83'!tZ/5O3S9a!tZ35!tZ2I!tZ:!#@]Ka!v9$b!t]%W!t]$!#9Q'DQ!vR'V!s?$!#9Q'!tv/AO3S9c!tv3!#Nm/]!#Nm/!vR1!#NrJc!tv$d!t]%U!t]$!#:o'!t]/8O3S9e!t]38!t]2v!vU;!#NwJe!t]$f!t]%T!t]$!#<5'DQ!vn'S!#9H0!vn,R!#9H0DQ!uP'P!#5[7DQ!t9&30!#5[0!sx+!~[&HQ1;Q2Ff<!#KeD<Q2;Q44!#KV$!&_qu!&ww&!#40&!$x5%!tkN!#MR%HO2S9g!tv%7M!tv|g031IS9hf;!tjB;Q2;Q9gO3S9i!#O2$!uS%2XO2S9jO3S9k!tr'S9l!tu'S9m!tx'S9n!t{'S9o!t~'S9p!u%'S9q!u+'S9r!u/8Q!tx$!sC2!s;&!sc&!s4&!s|&!s4&!t=&!s4&!tV&!s4&!to&!s4&!u0&!s4&!uI&!s4&!uo$9j!s4$!v/'g032of;O1g034VS9sQ7kg0350S9tQ5uQ9t!}]';!#9N%!s:$99Q9tQ8~Q9tQ7SQ4<!#d'$S9vO2S9wO2Q9s!se$wg035JS9xQ9uQ9vQ1t!ss%O2O3!&&T$35dS9y!s<%g036;S9zO3eS9{O6Q9sQ!$at+UO3Q9tQ5yQ9tQ4C!tj-A!#8T%|!tj$2!s@-U!s@&}!tr$S9~O2S:0O2S:1O2S:2!tx&yQ:!s/$4CQ:1Q9sQ9|Q:0!s/$2Q9~Q9xQ!si$!u6'U!u6'!s$%Q!u7&UQ!u2$O6Q9x!u/-5!u/&{!u/$H!ts$<!s+$!s>$7Q!v_+!#gh$!t2%5O2!t$,5!t$%S:3O6Q!v9'7o!s}$}!s+$r!v-1AO3S:4!t3$5!t3$U!t3&S:5O2S:6O2S:7!uu&}Q:7!s/$rQ:!u2$:4Q:5!tW'A!uc,!t]'A!t]'8!tX&q!tL-8!#7w$:!y:$6!ue$8G!tX$7!tX$W!ue-S::O2!t@$9Q::!t@'8!t@%!t<'8!t<';O6Q!ux,!tK$!s:$!s5$2Wf9O6!#Nz%O4!s$1Q21!#Sp,1s!s3,i2J2Hd!s2$Ji2K2HcpB012Ki2L3Hn!#@J$Li2M2H!&$J$Mi2N3H15!s3$Ni2O3H1!#9[$Oi2P3H1!#4I$Pi2Q3H1!sZ%Qi2R3H1!&V'$Ri2S4regs!s4$So").
Qed.

    #[local] Ltac blockC :=
      msw Fo_078 Do_078 (k + 4)%Z;
      msw Fo_07c Do_07c (k + 8)%Z;
      stepn Fo_080 Do_080;
      msw Fo_084 Do_084 (k + n1 - 12)%Z;
      msw Fo_088 Do_088 (k + n1 - 8)%Z.

    Lemma C_exit : forall regs,
      getr regs 10 = at_ d 0 -> getr regs 11 = at_ d k -> getr regs 12 = c32 cv ->
      getr regs 13 = at_ d (k + n1) -> getr regs 14 = Z_to_bv 64 n1 -> getr regs 1 = ret ->
      (9 <= n)%Z -> (12 <= n1)%Z -> (n1 < 25)%Z ->
      exists regs',
        msteps MSEGS (mkst regs (PC 0x78) (CF LB) rom) (mkst regs' ret (CF LC) rom)
        /\ getr regs' 10 = at_ d 0 /\ ms_agree regs regs'.
    Proof.
      intros regs H10 H11 H12 H13 H14 H1 Hn9 Hn1' Hc. pose proof (u64_range d) as Hd. pclits.
      eexists. split.
      - blockC.
        stepb_tk Fo_08c Do_08c ltac:(cond).
        mret.
        apply mst_refl.
      - post.
    Qed.

    Lemma C_cont : forall regs,
      getr regs 10 = at_ d 0 -> getr regs 11 = at_ d k -> getr regs 12 = c32 cv ->
      getr regs 13 = at_ d (k + n1) -> getr regs 14 = Z_to_bv 64 n1 -> getr regs 1 = ret ->
      (9 <= n)%Z -> (25 <= n1)%Z ->
      exists regs',
        msteps MSEGS (mkst regs (PC 0x78) (CF LB) rom) (mkst regs' (PC 0x90) (CF LC) rom)
        /\ getr regs' 10 = at_ d 0 /\ getr regs' 11 = at_ d k /\ getr regs' 12 = c32 cv
        /\ getr regs' 13 = at_ d (k + n1) /\ getr regs' 14 = Z_to_bv 64 n1 /\ getr regs' 1 = ret
        /\ ms_agree regs regs'.
    Proof.
      intros regs H10 H11 H12 H13 H14 H1 Hn9 Hc. pose proof (u64_range d) as Hd. pclits.
      eexists. split.
      - blockC.
        stepb_ft Fo_08c Do_08c ltac:(cond).
        apply mst_refl.
      - post.
    Qed.

    Section D.
      Variable s4 : Z.
      Hypothesis Hs4 : (s4 = 0 \/ s4 = 4)%Z.
      Hypothesis Hs4v : v_andi (at_ d k) 4 = Z_to_bv 64 s4.

      #[local] Ltac blockD :=
        msw Fo_090 Do_090 (k + 12)%Z;
        msw Fo_094 Do_094 (k + 16)%Z;
        msw Fo_098 Do_098 (k + 20)%Z;
        msw Fo_09c Do_09c (k + 24)%Z;
        stepiv Fo_0a0 Do_0a0 (Z_to_bv 64 s4) ltac:(gres; rwH; imm_norm; exact Hs4v);
        stepn Fo_0a4 Do_0a4;
        stepiv Fo_0a8 Do_0a8 (Z_to_bv 64 (s4 + 24)) ltac:(gres; rwH; imm_norm; apply ms_v_addi_Z; lia);
        stepiv Fo_0ac Do_0ac (Z_to_bv 64 (n1 - s4 - 24)) ltac:(gres; rwH; rewrite ms_v_sub_ZZ by lia; f_equal; lia);
        msw Fo_0b0 Do_0b0 (k + n1 - 28)%Z;
        msw Fo_0b4 Do_0b4 (k + n1 - 24)%Z;
        msw Fo_0b8 Do_0b8 (k + n1 - 20)%Z;
        msw Fo_0bc Do_0bc (k + n1 - 16)%Z.

      Lemma D_exit : forall regs,
        getr regs 10 = at_ d 0 -> getr regs 11 = at_ d k -> getr regs 12 = c32 cv ->
        getr regs 13 = at_ d (k + n1) -> getr regs 14 = Z_to_bv 64 n1 -> getr regs 1 = ret ->
        (9 <= n)%Z -> (28 <= n1)%Z -> (n1 - s4 - 24 < 32)%Z ->
        exists regs',
          msteps MSEGS (mkst regs (PC 0x90) (CF LC) rom) (mkst regs' ret (CF (LD s4)) rom)
          /\ getr regs' 10 = at_ d 0 /\ ms_agree regs regs'.
      Proof.
        intros regs H10 H11 H12 H13 H14 H1 Hn9 Hn1' Hc. pose proof (u64_range d) as Hd. pclits.
        eexists. split.
        - blockD.
          stepb_tk Fo_0c0 Do_0c0 ltac:(cond).
          mret.
          apply mst_refl.
        - post.
      Qed.

      Lemma D_cont : forall regs,
        getr regs 10 = at_ d 0 -> getr regs 11 = at_ d k -> getr regs 12 = c32 cv ->
        getr regs 13 = at_ d (k + n1) -> getr regs 14 = Z_to_bv 64 n1 -> getr regs 1 = ret ->
        (9 <= n)%Z -> (28 <= n1)%Z -> (32 <= n1 - s4 - 24)%Z ->
        exists regs',
          msteps MSEGS (mkst regs (PC 0x90) (CF LC) rom) (mkst regs' (PC 0xc4) (CF (LD s4)) rom)
          /\ getr regs' 10 = at_ d 0 /\ getr regs' 11 = at_ d k /\ getr regs' 12 = c32 cv
          /\ getr regs' 14 = Z_to_bv 64 (n1 - s4 - 24) /\ getr regs' 15 = Z_to_bv 64 (s4 + 24)
          /\ getr regs' 1 = ret /\ ms_agree regs regs'.
      Proof.
        intros regs H10 H11 H12 H13 H14 H1 Hn9 Hn1' Hc. pose proof (u64_range d) as Hd. pclits.
        eexists. split.
        - blockD.
          stepb_ft Fo_0c0 Do_0c0 ltac:(cond).
          apply mst_refl.
        - post.
      Qed.

      Lemma E_run : forall regs L,
        getr regs 10 = at_ d 0 -> getr regs 11 = at_ d k -> getr regs 12 = c32 cv ->
        getr regs 14 = Z_to_bv 64 (n1 - s4 - 24) -> getr regs 15 = Z_to_bv 64 (s4 + 24) -> getr regs 1 = ret ->
        (9 <= n)%Z -> (28 <= n1)%Z ->
        exists regs',
          msteps MSEGS (mkst regs (PC 0xc4) (CF L) rom) (mkst regs' (PC 0xd8) (CF L) rom)
          /\ getr regs' 10 = at_ d 0 /\ getr regs' 11 = at_ d (k + s4 + 24) /\ getr regs' 12 = c64 cv
          /\ getr regs' 13 = Z_to_bv 64 31 /\ getr regs' 14 = Z_to_bv 64 (n1 - s4 - 24)
          /\ getr regs' 1 = ret /\ ms_agree regs regs'.
      Proof.
        intros regs L H10 H11 H12 H14 H15 H1 Hn9 Hn1'. pose proof (u64_range d) as Hd. pclits.
        eexists. split.
        - stepiv Fo_0c4 Do_0c4 (c32h cv) ltac:(gres; rwH; imm_norm; apply slli32_c32).
          stepiv Fo_0c8 Do_0c8 (at_ d (k + s4 + 24)) ltac:(gres; rwH; rewrite ms_v_add_at_Z by lia; f_equal; lia).
          stepiv Fo_0cc Do_0cc (c32 cv) ltac:(gres; rwH; imm_norm; apply srli32_c32h);
          stepat ms_step_or_at Fo_0d0 Do_0d0 (c64 cv) ltac:(gres; rwH; apply or_c64).
          stepn Fo_0d4 Do_0d4.
          apply mst_refl.
        - post.
      Qed.
    End D.
  End Aligned.

  #[local] Ltac ms_cov_eq :=
    intros i Hi; rewrite !ms_cov_cons;
    match goal with |- _ = ?rhs => match rhs with context [ms_cov ?L i] => destruct (ms_cov L i) end end;
    rewrite ?orb_true_r, ?orb_false_r; [reflexivity|];
    apply eq_true_iff_eq; rewrite !orb_true_iff, !ms_inb_true; lia.

  Lemma loop_run : forall (q : nat) regs L a r,
    getr regs 10 = at_ d 0 -> getr regs 11 = at_ d a -> getr regs 12 = c64 cv ->
    getr regs 13 = Z_to_bv 64 31 -> getr regs 14 = Z_to_bv 64 r -> getr regs 1 = ret ->
    (0 <= a)%Z -> (a + r <= n)%Z ->
    (32 * (Z.of_nat q + 1) <= r < 32 * (Z.of_nat q + 1) + 32)%Z ->
    exists regs',
      msteps MSEGS (mkst regs (PC 0xd8) (CF L) rom)
                   (mkst regs' (PC 0xf4) (CF ((a, 32 * (Z.of_nat q + 1))%Z :: L)) rom)
      /\ getr regs' 10 = at_ d 0 /\ getr regs' 1 = ret /\ ms_agree regs regs'.
  Proof.
    induction q as [|q IH]; intros regs L a r H10 H11 H12 H13 H14 H1 Ha Har Hq;
      pose proof (u64_range d) as Hd; pclits.
    -
      eexists. split.
      + msd Fo_0d8 Do_0d8 a.
        msd Fo_0dc Do_0dc (a + 8)%Z.
        msd Fo_0e0 Do_0e0 (a + 16)%Z.
        msd Fo_0e4 Do_0e4 (a + 24)%Z.
        stepiv Fo_0e8 Do_0e8 (Z_to_bv 64 (r - 32)) ltac:(gres; rwH; imm_norm; rewrite ms_v_addi_Z by lia; f_equal; lia).
        stepiv Fo_0ec Do_0ec (at_ d (a + 32)) ltac:(gres; rwH; imm_norm; rewrite at_addi; reflexivity).
        stepb_ft Fo_0f0 Do_0f0 ltac:(cond).
        replace (CF ((a + 24, 8) :: (a + 16, 8) :: (a + 8, 8) :: (a, 8) :: L))%Z
          with (CF ((a, 32 * (Z.of_nat 0 + 1))%Z :: L)) by (apply cfill_ext; ms_cov_eq).
        apply mst_refl.
      + post.
    - eapply (runs_trans MSEGS _
                (fun rg => mkst rg (PC 0xd8) (CF ((a + 24, 8) :: (a + 16, 8) :: (a + 8, 8) :: (a, 8) :: L))%Z rom)
                (fun rg => getr rg 10 = at_ d 0 /\ getr rg 11 = at_ d (a + 32) /\ getr rg 12 = c64 cv
                           /\ getr rg 13 = Z_to_bv 64 31 /\ getr rg 14 = Z_to_bv 64 (r - 32) /\ getr rg 1 = ret
                           /\ ms_agree regs rg)).
      + cbv beta. pclits. eexists. split.
        * msd Fo_0d8 Do_0d8 a.
          msd Fo_0dc Do_0dc (a + 8)%Z.
          msd Fo_0e0 Do_0e0 (a + 16)%Z.
          msd Fo_0e4 Do_0e4 (a + 24)%Z.
          stepiv Fo_0e8 Do_0e8 (Z_to_bv 64 (r - 32)) ltac:(gres; rwH; imm_norm; rewrite ms_v_addi_Z by lia; f_equal; lia).
          stepiv Fo_0ec Do_0ec (at_ d (a + 32)) ltac:(gres; rwH; imm_norm; rewrite at_addi; reflexivity).
          stepb_tk Fo_0f0 Do_0f0 ltac:(cond).
          apply mst_refl.
        * post.
      + cbv beta. intros r1 (R10 & R11 & R12 & R13 & R14 & R1 & AG).
        destruct (IH r1 ((a + 24, 8) :: (a + 16, 8) :: (a + 8, 8) :: (a, 8) :: L)%Z (a + 32)%Z (r - 32)%Z
                    R10 R11 R12 R13 R14 R1 ltac:(lia) ltac:(lia) ltac:(lia)) as (r2 & RUN & P10 & P1 & AG2).
        exists r2. split.
        * replace (CF ((a, 32 * (Z.of_nat (S q) + 1))%Z :: L))
            with (CF ((a + 32, 32 * (Z.of_nat q + 1))%Z :: ((a + 24, 8) :: (a + 16, 8) :: (a + 8, 8) :: (a, 8) :: L)%Z))
            by (apply cfill_ext; ms_cov_eq).
          revert RUN. pclits. intros RUN. exact RUN.
        * repeat split; try assumption. eapply ms_agree_trans; eassumption.
  Qed.

  Lemma ret_run : forall regs (M : word -> option byte),
    getr regs 1 = ret ->
    exists regs',
      msteps MSEGS (mkst regs (PC 0xf4) M rom) (mkst regs' ret M rom)
      /\ regs' = regs.
  Proof.
    intros regs M H1. pclits. eexists. split.
    - mret. apply mst_refl.
    - reflexivity.
  Qed.

End Walk.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
