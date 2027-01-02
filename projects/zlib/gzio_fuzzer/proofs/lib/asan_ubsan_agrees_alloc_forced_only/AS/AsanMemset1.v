(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/simdjson/fuzz_dump/proofs/lib/AS/AsanMemset1.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import
  PropExec CatExec CatSim SeqExec StepTac Hoare StoreOk WalkTac MmapSim RefMemcpyLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import MemsetLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AsanMemset1 () := KReplay.lz_vm "#$a7C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init5Logic2eq00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS8PropExec4getrK!thD!u}>1Z!uv/!u--4True01C!t'@4BvWf!uSr5Hoare3at_!u+@!thB7Z_to_bvC56Stdlib6ZArith6BinInt1Z2le!sB>t!wx{9u64_range!yD83and00!uQA;bv_unsigned!u9<3powI!|N?0!sD>Z!tQC5bv_eq!tK=add!v_r?AsanMemset_code7ms_baseK!}&;1C!s@76eq_ind!}`:x00I!u,q6CatSim6msteps00C:!t,m5WorldDTgt_!sd-_asan1M?loaded_segments!#40{mks!|;s;!xZ,1>asanreflect_fx!t8r9!t4%Lib5cfill!t,~byte!xlo!vF24Walk2L8C;!t1~alk7Aligned2LB!vK|8ms!sO%!~;:x01!{5{6regupd!t,|v_subw!t,~slli!#7><sub!w||3c3!#?083and01K!#6W~02!#7x19Datatypes4bool00!#ENH6bv_eqb!wf~addi!tz<6option00K!sHC2!#@-{step!zcw!#=W3W_933b8!t5~code6Fo_04!xm<?!s<2>!x}$!sE+8is_eca!#8gs!tt4D!tt&!|M68!#@A$_r!xa~ep!#3?$!xa~!xa,c!xa~!xa,4!wy~!wy,4!w[{5v_lu!#7p<6shiftl!#Ht@9bv_!#JE%!ttz8!yQ$lu!yP~!yP-c0!yP~!yP,8!yP~!yP,!t4s7SeqExec<!wY$andi_at!w]~!w]-4!w]~!w],cK!#=y@2!w}~!w},c!|Y{6v!w{$!t,r!#YC$4at_!#\r{9getr_sam!#Wx85False!#^[9!#\S$!#;>89!s_$_ind!sE83no!#ZC{:!uI$other!#Xt<!#aR+0!|u~!|u-!#Aa~!#Aa'50!|U~!|U+!t4t!#5T&;!#F=&!#5S~!#5S/!#@\~!#@\'5!#@\~!#@\'5!#@\~!#Q1~;ms_!t0$_ZZ!#Ai;>pow_pos_nonneg!sN<:pow!sJ&!#9h<list02I4!sj&9micromega:ZM!s1';!t#%!u_$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eK!#hO4!u|-uni!t\?4kind!wX8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wg8!sp2!z'=!ur%!uRG5!v}<8B!sJ&C!zr@CZ!sT$Checker_sound!#E6A1!sxA=!sx0C!z&<4find!vkI5!vkE4!vKF!wZF7!#<}~_add!#<}~!#<}-d!#P1~!#P1'5!#P1~!#P1'!t4t!#<}-!#wHt!#<}+=ms_v!xd&_Z!u;{9!yr'!#V{~!#V{+d!#RD~!#RD'5c!yp~!yp,c!vQ~!vQ-!#Kx~!#Kx'6!#Kx~!#Kx'!t4t!|=,!#{%~!#{%-@ms_!|B$mulhu!#78~!#78/!#M7~!#M7'6!#M7~!#M7'6!#M7{7v!w\%!xk|9!xc%c3!#^er7StepTac6u_Z2bv!#FW<prod!#u0=!sF%1!uw|5cf_s!#u'~!#u'+e!#?k~!#?k'6!#?k~!#?k'68!#DlD3!#FMH!xJ}9wleb4!{Cv!xN:!#>I~!#>I'6!#>I~!#>I'6!#>I~!#>I+e!#>I~!#>I'7!#>I~!#>I'70!$E/?3!#8rz4btg!#ii{!#s=$bltu_tk!y%~!y%-!#>W~!#>W'7!#>W~!#>W'7!#dh|c_ltu!$78<ltb!#~c<ltb_!$KQs!#U2&6v_jalr!t+z!zN%jalr_x!#pn~!#pn'46!zN~!zN,f!zN~!zN,f4!$;u~s!#=as!xd'!#yB$zero!t/r!#>j+<!$DK&_!$C-t!#XQ0!t4%refl!$E^8or!$?]3!s@,0!sZ<!#bf+5Lists4List2In!uB|7ms_clob!#9q~!#9q%ft!#4{@ge".
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanMemset_code.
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
      ltac2:(KReplay.run1z (kr_t_AsanMemset1 ()) [] "#':mp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7!s,%8!s,%9O1S1:O1S1;O2S1<g003LS1=Q1;g003fS1>f0g005CS1?Q!t2$5fS1@!sx$!tE$AO1S1Bg006DS1Cg006`S1DQ15Q1BO2dO3S1EO2g007CS1Fp,1dg008\S1GO2S1HO3Q!t<$Q1>f1Q!t2$Q1@Q11!t,&IO1S1JQ1CQ!s{&J!s{&KO2p,2cv!sg/2!sg-!uk%1!un+LO1S1MO1S1N!st-N!st&O!tq$9:S1PQ1:p,1nO2S1Q!t'/3!tl1!sv$RO1S1S!sv-S!sv&TO2Q!ud%!sr%!so/4!so11!tt/UO1S1VO1S1W!s|-W!s|&XO2Q!to$!sb'!x;&YO2S1Z!t2/5!t2-3O1!sr-!s7%!sw&[O2p,3retO3g009`S1\Q1Y!u%%g00:<S1]p,2n1Q1Y!s8%Xp,1dO1g00<:S1^Q1\Q1Gg00<US1_!vY%dO2S1`O2Q1]Q1`g00=?!wX'!u\&a!s6$!z:$bO2S1cO2!t+$=\S1dQ16f0O1Q16f1O1Q1^!uL$6f2O1f1f0!u\$g00>:S1eQ1_f3f2O2!s/%1O2O3S1fpB1000S1g!sa$!sL$2f1!sL%2f0!wU+6f3O1!sA$3S1h!s\'iQ1f!sE&4O1!t-$3!sB%g00>Xf2!tU%S1jf0n20010!s#$12!s-%0i202b2pB0120i212b1!s2$1i221n!s1$2S1kQ!u`5ipB1120!s+$1!s+$2S1lf0!x_$?!xe'!{?+2!s241!s2'1!s%-IO1!s$1S1m!s,%nO1S1oO1S1p!sD/qQ1CO3S1r!z&%g00?<S1sg00?YQ1bO2O2S1tg00A@S1u!v~$qO2!w1+!tv$r!w3$!s1$tO2O3dO4i231HpB212!zf+!uJ%q!z\':!so$!zW$vQ1!zR%AZS1w!sS$r!#4B$B6Q1<!s%$^g00BPS1xg00CoS1yg00EhS1zg00GES1{f<f1g00HoS1|p,4mem0!}H'g00JNS1}!#3I$1g00KmS1~O5S20p,3romO5Q1zQ1{f!s6$etQ!sj4Q!se/MPO5S21!sb'S2!yz$^!}H,0!}H'B!v}%23O2Q1HO3S24g00O;S25f<!z[$2O2i245regs'!yF$4O2i251b!s3$5g00P]!u{+Q1xQ1y!tz&!vE$!u8-!tT'24Q25f;!t+'!s{%g00Q7S26Q!s%@f:!u/'S!u/&7g00RVS28!#4:&GO2S29Q1>f:Q23O2S2:O2S2;O3S2<!#47,8O1S2=!sl&>g00T5S2?!s^%!sL&J!sD&@O2S2A!{V-2Q1UO1S2B!zd&2CO2S2DO3S2EQ2@!#5m,2!s%F1!s>@9O1S2F!|E3O1S2G!s73H!s3/IO1S2JO2S2KO3S2LQ27Q!#9F&kO2S2MO3S2N!v0,2BO1S2O!uj&P!u;92!}w-S2QO2S2RO3S2S!sn'N!sf&T!}f+UTS2Up,1n!tG'VO2S2WO3S2X!vK$!#:8&!sC$YO3S2Z!t{+!vc@1Q!ui/!tg/[O2S2\O3S2]Q!uA'p,2n1O2S2^O3S2_Q2Tg00V1S2`!|G&O3S2a!tH$!t`$Q1sp,1k!s]+bO2S2cO3S2dg00WNS2e!{U0:!{U1S2f!s?%Q2d!}k&!}H/g!}H1Q2d!zl&h!}>&iQ25f:Q2dO2S2jO2g00WiS2kQ1yQ!t%'g00YHS2lQ1<g00YhS2m!wK$T!wT'G!#<Z,G!#4|$2nO3S2of:!|]&TQ28!|<&nO2!{f&E!}Q$3n!#9E&20001g00ZUS2pQ1v!w]$7O1S2qO2S2!~E1gQ1ug00\4Q1;O1g00\VS2s!s3$O2S2tg00]8Q1{Q1yf:Q1v!sc+g00^ZS2u!tc$nQ1Eg00`AQ1uQ2lg00agS2vQ2uO1!v+$bgO=Q1kQ!#:3:!|P%pO1S2w!y0,x!z^&yQ2p!ww$!u7$zQ!#92$2x!#9212y!#92'2z!#92%!#9,5!s}$!#9,%2x!w/&{Q2rO3Q!#9$$2y!sT$!yF,Q26f<Q27!wE&<!wy/O3S2|!wS%<!y,&}O2O3f0Q!#8`2Q!#61C!t3'29Q2}O2S2~O3S30Q2>Q!#5F$<Q2@O2S31Q2CO2O3S32Q2@Q2KO3!sa$MO3Q2PQ2RO3Q2TQ2WO3!sF$Y!sF&\!sF&^!sF&!|^,!sE$cO3!{f533O3!#97'dMS34!vC$9!vC=f0!u5$O3Q2y!u|/!sp,Q!|'%!s_+;!uo,1>f;!vg$!uV%5!sj2!sY&lQ1<Q!|Q&!wS$2=!|N,2=!xE%36Q2nO3Q35Q26Q35Q36!vf%Q35Q1K!yE&0!#Hb$37Q1?Q37Q2C!sp&!s2$!sp&8!|t4101Q2pQ2{!zV%39!x^S35!xF,;!xF$!t=$S3:!w{&!xC~Q!~9$dkS3;!~<%!t\${!~=/fMS3<Q36Q1KQ38g00h4!~=%Q2vQ3<!~8&iZ!~8A1Q!~0-3!#=Z%3>!vX$y!vX&?!~0&3=!~023>!~0+3?!~0=3!xi+:!sj$!ww$@Q39!~0+3>!zk5Q26f=!z50=!z5-A!wb+Q3A!wc%1_Q!y:1O3O2S3B!~LY!t0-f=!xl,!xi~!xi&S3C!}<+!~%%31!v<6!tn'f0Q!uY%Q3>!~&0C!~&832!sN2!}f6K!}L&2!t6$2Q1Kg00k@S3Dg00l^S3Eg00m>S3F!#W8&A!yU%G!wD$GQ1@Q2GO1S3H!}`'GQ3H!xg&IO2Q1NO2O1!}e73@!z3&J!#4G0!{w%mf!{t'2!sP$!{t,oGS3K!{q$Ig010n!{q-K!{q%12TO<!#;'A!#;-$oO1S3LO1S3M!|%,!#Bk%3O!tt$>!tt&P!|%'N!|%3O!|%,P!|%>N!|%-!#WZ$Q3J!{~,O!{~8Q26f>!|%0>!#:y$3QO2S3RO3S3S!z},>!#4k-TO3S3UQ2@Q3DQ3EQ3FQ!w~+!wv$O3!wg-!|FR!t#%2KO3S3V!|/}W!{A+!x=-2K!uH'H!u5&S3X!#?r&J!#?r2K!we,X!we72KQ3X!#?X+K!wN<?!wN0?!#4Q'!wE,?!#3D-S3YQ2@f0O3Q3O!vzQY!#4$2S3Z!vzu[!#3=8V!t};3VQ1T!xV&p!sK$!|#$\!}u0W!}u$14:S3]!}x'!sx0g015^Q1T!#H>&0Q1MO1S3^Q!#^O%!#\O$3_!#3W&^Q3_!|=%2Mg017E!#FY&18kO2S3`g019KQ3`!#6B%1>!z[$7O2S3a!s7$!#d9$1;1S3bf0!{n$^!{n$^Q!t5$!#94$cO2!uS$!v2%S3d!sv-S!sv&eQ!s=+3R!s2,1H!t6+Q3b!y:%f0O2S3fQ!s~2!sX%!#M@$!sY-3f!u\$!sO-p,3HkvQ1Hg01<P!#`A$O6Q3Qf=O6Q3eg01=jS3g!~}%3R!#^,$Q15O1S3h!xe$|O3S3iQ!#_v7gQ1iQ1h!|9+f4f!~l$_f4f!{<$!#^m$Q1jf1!#^`6!#^Z$!#^T$!#^O%3j!t96g!#^O53kf0Q15!tr%f1O4!}g-5!w0&l!s4'|O2S3m!}V&eQ1S!s+$ep-0f0g01?LS3ng01?iS3oQ3ni261zn011260003!u/&!s'$i271e!tz$7S3p!yu$Gf0O6Q!sg$@EQ3n!w{%q!~~%i283Hc0!s3$8!s9%!sd$8g01@dS3rQ3iO1eS3sO4O6Q3ag01A=S3t!yF$>Q3TQ27Q1=Q!wU&>O3S3uQ3jQ!uw/>!uw-!ul,>O2S3v!ul9!t~%B`S3w!s6&oQ3n!ur$91p!ur$90003!up,00S3xQ3n!v61129!s'$!v1'yQ1CQ2=!v1&Q!u}'!uv5Q3rQ3uO1eO5O6!|-$V!w|$Q3t!#8f'!uq1@O3S3z!uq3@!uq8@O2S3{!uq<Q!ul+w!s9,o!uS'!uo6|!v;%!sE/!up'00S3}!v6B!y>$J!v3Jz!v3&O@!#HX@!#?U-~!#?U$40Q3\!#?J&~!#:c140!#:c+\!#?J=~!#?J,~!#Bd$41Q3\!#:}'40!#:}:Q26f@!#;$/@!#;$5@!#;$/4!#RQ'S4!#:J+44!#?2K44!#:ur!#:r8ZQ40!#QqGO!#Qq,O!v_&5!#GK%ZQ26!sq$5!#KU&Z!#Qq'!#KU+q!#Qi,!#j%%46!#Qi:41!#<3$47!#<3/[Q2tQ!#Ov+Z!sN$!#<-+CES48Q45Q1KQ46g01Dl!#G'+48!#G'%FR!#[0E3LO1S49!zL+4:!zL&;!tm$0!tm&<!zW&4:!zW3;!zW+4<!zW=!s}$!zW&4:!#=d$47!zT,;!zT>Q26fA!zW0A!zW&S4=O3S4>!z],A!#F~,4?O3S4@!z`,A!z`,B!ym$!x3$4B!#Pb5q!#>T&4C!#PbO!t#&RO3S4D!#C0k4E!#P511>Q43!#6$$4F!vY6!uV'f0Q!u7%Q4;!u8/!sw,S4G!sz&2KQ4G!#H4/RQ2?Q2K!xq&H!#H/&Q!#H/2R!xq,H!#H/7RQ4H!#H/+R!xZBB!xZ0B!#L]$4IO2S4JO3S4K!x],B!x]/LO3S4M!x],N!x],OQ2Pf0!u}4!x7?O!x7,P!x7'S4Q!x:eR!#4P74D!tj;4DQ1O!y^&p!sK$!wU$S!x>1!#HD$H!#gG%!su2g01I[Q1O!s%$TQ2Wg01KBQ3`g01Lh!#G`/4BQ2TO2S4TQ!#G`,NNS4Uf0!sG$P!#C#$4VO2!td$!y^'W!sk-A!sk&XQ!s=0@!s=&Y!s=1>!s=&Z!s=/f!sj'[!sS1B!tM&\!tn+Q4U!xz&TO2f0!te2]!{E'MQ!s2+1Q!sc/f0Q2M!s\0g01Ol!#q2&g01QQQ1aQ1bO2S4^Q1]Q1GQ1aO2!$%p$!s?$!s<'cO2!#G_$!$#p%4_!sK'aO2S4`Q3og01R9!sw%f1!tA$000i2:2Ha!tM$:S4aQ!sP$!sa'!s{/!sF$b!#AI$g01R]S4cg01S=S4dg01SiS4eg01TUS4f!sI%U>S4g!s1&gS4hQ!s%$g01VFS4i!#8D$jO1O2S4kQ!s[$Q!sV$!sN$iO1O2!s6'i!#>3$lO3g01VeS4mO2g01WQS4nQ4dO1!s?$X1S4o!s5$g01XQS4p!tK%XoS4qQ1ef2O2S4rf1g01YMS4sQ1eO1O4S4tg01YkS4u!s8$g01ZIS4vg01ZmS4w!s;'[XS4xg01\7S4yQ4yg01\WS4zg01]7S4{Q!sQ&Q4xQ!sG$Q!sB%[S4|!tX%^FS4}!va$YO2S4~g01^iS50g01_PS51!sA$!$-i%2S52O4g01`3S53O7S54Q2sQ4yO1Q4v!t::`SS55!sB7Q!tm9Q!th$Q!tc&GO2S56Q50Q!tY&3O2S57O4Q!tO%8!slA57Q50!sr&3_O2S59!sa+:O7S5;!u7+!ts:!t0I52!s}&O7O8O8g01a7!s[,zO2S5<g01aYf0f2!#Tb'bKS5!#h'%!s6%kf0f2O2Q5=O3dg01cW!u{%f1O3O4S5>i2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x!#QK$>i2?4__x!$%e$?!|E%!|e$Yf!xJ$?Q!$4o&!s6%@Q1\f1!vV&AO2!sE,2!~N$f2f3!$&]$!~C,!}L$>!s+$?f0!#3>&f=p,2HkO4i2@7__arith!tp$@i2A7__sat16!s7$Ai2B!s7&7!s7$BQ4^Q4_Q4aQ4bp-0p-0!u0'eQ4cQ4dQ4e!}a'!}j2jO2Q4lO3S5BO3Q4mO2Q!}S+S5CQ!}Q&Q!}L$!s+'!}M$!y|$Df3Q!}H+f1Q4rO4Q!}G&!{V:!yBB!{%%7O2S5Eg01d6S5FQ4~!yR&!|ZBQ!|UVg01d]S5G!tL$G!zn'!tU%1!~3+HO3Q59O3!{0$E!t\&g01e@S5I!t'7f5O6S5J!u%\!s|:6O6S5K!vbBH!tt$!}}'!tQ/!}]CFg01edQ!#3c+aO2Q1:O3S5L!~t+MO8O8O8Q5<Q5>!|u%!|i%!|`%!|X%!|P%i2C4__x!#;o$Ci2D4__p!|z%Di2E4__p!|z%E!zv31]f2Q1Y!|a+2UQ2Uf1!|f$3_O!|f$f4!sE$f6Q1\f3!s=$O2Q1]f3!#<H3!}15!s+$C!s+$D!s+$Ef0!}r%!$/L%5NQ1\!$@Y$2VO2S5O!s3$!$-,$1nf<p,3Hn1!}m%!#U2$@!}W%!}L%O4Q4[f>O6Q4\Q3gQ!#Jo&Q!#[G%1>Q4D!#XW'!#J%&!#XW0PO3S5P!#XW2P!#XW7PO2S5Q!#XW-!#ZA%O!#W4H5PO1eS5RO5O6Q4ZQ3t!#M^$4=Q2T!tb'TQ27O3S5S!tb0TQ27!#`#4TO2S5TQ3l!tb,N!xL%!#Z$+|!#\UB5UQ1CQ1S!u:JS!u:$V!u:%Y!vw$>Q2>Q4?!u;1>O3S5W!u;3!#_C-5TQ!#_8-!u04w!s18x!#\%<5X!sB<!#\BE!#_OJ5W!#_O&4X!uu$!#R0%!uu1@O3S5Y!uu3@!uu2!#_<,NQ!wO&!#]qI5Y!wO$Z!tX%T!tX$!{f'2TQ!wh&!{i&T!{i3!ty/!{i$[!ty3P!ty1!{^/!wp?|!we>\!zID]!|]P[!#`kI!#YE,5^!#YE$5_Q4S!#SG%5^!#SG15_!#SG+S!#Y:<!sr$!#Y:%5^!#Y:%S!#S^'5_!#S^@Q26fC!#Sa/C!#Sa$5`!#`q0C!$%9NS5a!#XkE5a!#S>&S5b!#SA[5c!#SA8QQ5_!#SA8QQ1K!#T]%p!sK$qO2S5d!#SA/R!#SA$fGS5e!#SD&!sx0g01gjQ1KQ1EQ1TQ2Yg01iQ!#SD$k7!#SD0P!vq&f!#SD-l]S5g!#SD$5aQ27O2O2!td$!uC%S5h!sh-O!sh&iQ!s=0N!s=&j!s=1M!s=&k!s=1K!s=&l!s=,4I!s2-V!#R^+5gQ5`!#S<$!t`-m!t`17O2S5nQ!s=+2M!s2,!#uR-!u]$!#SS$Y!#]I2!$Cd&!#<~'O2!s_+f0!tL0o!|8$;Q2YO2S5pQ5gQ1H!s~$g01n;S5q!sr%!so$!#GR-Q1e!#Fl&!#Fg+qQ1e!#IS$r!#FHB!#M1G5MO7S5s!#AfB!~>$!#J[&0O2S5tQ1\f0!#@d'^Q5@Q1]f1Q1cO2S5u!#U</>f0!$G-%HkO2!t#$!#?s1O6Q4IfAO6Q5nQ3gQ!#^/&!#?u&4VQ3t!#]_'Q27Q!#>I%1>Q4Q!#@6+!#]u%!#@60TO3S5v!#@62T!#@605T!#@'41N!#6LIv!#:u&5lQ3t!#a+$4JQ!#5K$3hQ23!#@$%w!tT03!#@$7!{T$x!#@$/BQ!#?PQwO1eS5y!tb%k!v9$KQ2>Q4L!tc1>O3S5z!tc3!#?P/x!#?P/B!#:^1!#>v+!#:7;{!#>`Oz!u0$|!u0%j!u0$!#d6%!u01@O3S5}!u03@!u02{!vb6!#>cJ}!tX$~!tX%i!tX$!zT'23Q!v{'f!zW1!tq/PO3S60!tq3!#>[/x!#>[/B!#>[=}!#B~_!#>UI60O1eS61!|i/3!|i3!uY/TO3S62!uY3T!uY2T!wL0{!|iO62!t`$3!#@:D!$:i-nO1S64O1S65O1S66!#@R'67!#@R$68Q5d!#@R%67!#@R168!#@R'5d!#@R<!sr$!#@R%67!#ut$69Q5d!#@U'68Q!#@UBQ26fD!#@X/D!#zH5D!#@U>S6:!#lN'6;!#@['6<!#@6'6=!#@fB6=!#@XZ!#@U75bQ68!#zB;oQ5bQ26Q5bQ1TQ2pQ1>Q5bQ45O2!$4>/!xJ%!$]P$S6>!#z&&^Q6>!w4&?!#z&:69!#AV$6@!tT/5c!#AV$ob!#AS%5b!sP$!#AS'21DS6AQ1TQ45Q6?g022k!#z++6A!#z+$24Q!$J|B!z1/!$dO%6C!tg$8!tg&D!z<'B!z<3C!z<+6D!z<>B!z<-!$tH$Q6@!z9,C!z9GQ26fE!z<0E!z<6E!#GkFS6E!z9,F!z9,G!sO$!xR$6GQ2P!xR2!xE$O3O2S6H!#z<F!sv&\O3S6I!#HDS6J!#ys46<!#WD$6!$@{6!u5'f0Q!tn%Q6C!to/!sw,S6L!sz-;!sz&MQ!s=+2RQ6L!#z2/\Q2p!s=$>O2S6N!#z2&[O2S6O!y&02\O2S6P!y,'N!#z87\Q6N!#z8+\!xnKF!xn0F!$P{+6Q!xq,F!#}7$6R!#z>$6SO3S6T!#z>'6U!#4;+V!y$,W!y$,X!y$,YQ27f0!vi4!xZ6Y!xZ,Z!xZ'S6[!x]M\!#4L76I!tI;6IQ45!yi&p!sK$!}b$]!xa1Q2tQ!$CW'!ss1g0267Q45Q1O!#4s/1!$ts1!s%%V!#3'&!s$,S6^!#5>,!#Rx$S6_Q2^g027^Q3`g029D!#Nh/6G!#]e$6`!#KK'Q!$Cc3!s~$O!xJ$!uW$!zt'a!sn-F!sn&bQ!s=+2WQ6ap,4Hn1vQ6bQ3gQ!~G'Q!#XU+|O3S6c!#XU2|!#ZP1!$@G,NQ!$?[1!#>EBcO1eS6dO4O6Q6`Q3tQ!#3k&Q2TQ!#Zi%1>Q6I!#ZP'!#31&Q!#Zq'!#?#C1Q!#>o$e!wU,f!#7d%gQ6]!#7Y&f!#7Y2g!#7Y+]!#7Y=f!#7Y,f!#7Y%]!#7Y+g!}iJQ26fG!}l0G!#7\5G!$+~,6hO!#XLD6i!}Z,j!}0,k!}0,l!#7D<6l!}L2S6m!}O>n!}O9[Q6g!t01g02:jS6o!t2$[Q1O!~X1p!sW$!}[$p!}[0\Q2tg02<R!}Z$!s~0g02><Q1OQ36Q1!u&-g02?c!|o%AI!|o1Z!$E[$6q!|o+g02BoS6r!#XY$6l!#XY'!tl,!|p's!so-Y!so&tQ!s=0X!s=&u!s=1W!s=&v!s=1V!s=&w!s=1U!s=&x!s=1T!s=&y!s=,6S!sI1Z!#Xd$6z!uU+Q6rQ6h!#YA$!uH5{!~{'\Q!s2'!sJ$!se02?f0!z<&|Q2\!sp7g02DO!s`%2\!sn$eQ2[!|f$=Q1ef0Q2!$TF&6Q6OQ6Pg02F2S6}Q2[!#Xz/!#Xw3!#xE$!#Xr+!#sb?6!$#K+!#<l$!#wx'!#Xd9!$-K%2[O2f!$M&$!#Wv/!tim6~Q5FQ!#u5'!t^=]!vW$c!t^9O3O6O3Q6RfDO6Q6zQ3g!#<K'!#rO,6[!#Y?'!#<^&Q!#Y`+6y!s]$QQ2>Q6S!#8K&>!#8K$7!#RE0>!#8K03v!#8K-2=!#8KQ70O1e!#8H$x!tk$!#?_%Q2>!tU-@O3S71!tU3@!tU2{!tU/!#UgP71O1eS72!v+%w!tX$!#A-%!tX17O3S73!tX37!tX2l!tX6!#Z}I73!tX$4!tX%v!tX$!#BU%!tX1PO3S75!tX3!#wH/v!#W$-2=Q!#m^P75!tX$6!tX%u!tX$!#C|%!tX1TO3S77!tX3T!tX2T!tX/!#XZ;!#os+!#XZV!#VxJ77!#`c&6t!uN$!#FA%Q2>Q!xs'q!s?$!|X'2>Q!wZ&!|[&>!|[3>Q!vI%O?!#PMA!#?g+78!#?g$79Q6p!#?g%78!#?g179!#?g+p!#?g<!sr$!#?g%78!#?g%p!#?g'7!$|&0!#<c$!#?j=H!#?j/H!#?j5H!#q5O7:!#?g'7;!#?g'7<!#?g'7=!#?K27>!#?y97>!#?d<7?!#?d46oQ6mQ7!${t2!s=%2p!s@$qO2S7@!%;?>Q4cg02GP!zz%O2S7Ag02H0S7!#`i&,1kQ2qO4Q1~O3S7CO5S7D!#@E+n!#@E$HPS7EQ1y!t72!t4$p,3Hnwp,3Hok!u&%!#@e'IoQ1K!#KA,G!#Ji+!%12&7FQ1~!$+T%k!#A2/KV!#A2$M<!#>X,l!#O^$7GQ5o!s=-k!s=&H!s=1j!s=&I!s=,2YQ5oQ5pQ7IQ3gQ!#E:&!~x'@!#95%J!~x0@!#951{!#JZ/J!#95RJO1eS7KO4O6Q7H!}H$!#F^%Q2@!tX-7O3S7L!tX37!tX2!#k],J!#4R:x!s4$!#}c:7M!#jRB7N!#8]OL!uW$OO5O6Q7G!uW$!#I+%!uW1PO3S7P!uW3!#8]/{!#h_/J!$0tQ7P!tX$Q!#5['m!~_%3t!#J?2!tg1TO3S7R!tg3T!tg2T!tg5!#7sKR!tg$S!tg$!#vcA!#vY-!$<I?2NbS7TQ!$9T%6O3g02OES7UQ!$Ew'!#vUE!#7m$sf0!}Z$f0O3!#v2-O1!sW$!#E50!|i&!vj+1!#yq,!#H|37V!#yx&!sA+2S7W!we'TO2!}O$!we2!#Sq$g02OlS7X!#55'!$Bi/!v[C!$>QP8!$>T:3O6!$=|,5!$=3HD!$<^&^Q5tf1O2Q5@!$;m3Df0Q1\p,1kQ3_O2!#zB+3!w;6!ur5!$EW-5B!$E627Y!#Ii+t!v3D4!$B$p4O6Q5:!$ASJ!{'+!#Lr%qO2S7Z!$D>%!$LH'!$ALI!wE1eQ5?Q1^f3Q!$J`$\Q1sf2!t1$f3!$JY<!we+5N!$Jb'C!wb%5!wb5OK!%-_F64O1S7[O1S7\!#B=+]!#B=%^Q7@!#B=&]!#B=2^!#B='7@!#B==]!#B=,]!#B=$7!#kY+7^!#B=PI!#B=/I!#B=5I!#B=N!#B:&!#B7&!#B4+_!#B43`f0Q!#?},!#B4+`!#B4&S7a!#B75b!#B777>Q7^!sv2!ut%7>Q1T!sv$Q2pQ7^!z9&c!sS/7?Q2tQ5eQ6oQ1y!ss2g02QOQ1TQ1KQ45Q2cg02S6!#@W$T\!#Zc/7!%:,$S7!%#S,!$49&7`Q2P!#Z^$!$6V'S7e!sc-!%Ex%7fQ!s=0!%@o$S7g!s=,2Y!sI1=!#ly$7h!tE/Q2Y!#YS$!t=-i!sg'^Q!s2,c!#8'/!sT-j!#7|&cO2S7k!sz%Q2^O2Q!$2q$!%PH'!$SG>!$Rc95Df2!$RY0!$]/'7l!$Ra`7Q!$RQ-S7m!#5OC4!$RvuQ!$Rq/2Q5E!$Ra-!#=T+JO7S7n!#7BZ!$R%BE!$R%1S7o!#;-+s!$Q?$!#6sMC!#6y%B!$Q%90!$`r$7p!$[;%2O2S7q!$Q9/3f4!$Q9&2O2f5O2Q1^f7Q1\f5!$7S,!$7o$4O2Q1]f4Q!%i#$!$QH7!$QNF5NQ5O!$Q0&!zq$fCfD!$Q7-9!#8B54O6Q7hQ3gQ!#P0&!#E#&P!#Js%r!#E#/P!#nO1Q!#]&/O!#JsRrO1eS7!#^z'7>!#zz%tQ!#Q\1Q2P!tg-TO3S7t!tg3!$/W/Q!#XV/O!$/WQ7t!tg$u!#J'$g!v>$!#S^%Q!#Lr&f!tu$;!#Lr+!#JZ&d!s?$<!#JZ+!#IA+7>!#IA'!uW4@Q!#H$$!$J'B!#<f-v!#<f%wQ7c!#<f&v!#<f2w!#<f+c!#<f=v!#<f,v!#<f%c!#<f+w!#<fOQ26fJ!#<i/J!$|Q&7xO3S7y!#<o+J!#pr,7zO3S7{!#<u&S7|!#<x&S7}!#<{&S7~!#X='80!#=%&S81!#X='82!#=/'8!$$g2S84!#<n'85!#=:685!#=+486!#=+8aQ7w!#=+47aQ2pQ7w!#<y$87!#X=AQ7AQ!#X'&Q2UQ2b!s_&8!#X5$7CO3O5S89!#=f+bQ2tQ!#X,H!tr$!#>$'VBQ1TQ1OQ6_Q7CQ2bQ88!#Wi/Wi!#>8$YO!#<,+7jQ7k!{#$!$K5$!{w$!#@U%!$DL'!#Ow0!$G_6t!#kvH!#Gp$!#O{+2O3S8:!#G~$g02[5!%c:$8;O2O3Q7U!#9x%8:Q7ZO3S8<!#PFG!#8B$!#8#&!#PO%Q1sf0f1O2S8=Q8;O2Q2UQ8=!wU$!#Pb&!#7'$f0!$`z'!$Gt6!#@J,`!#~O$8>Q7V!#Q+37VQ7WQ8>!vp$_!#PM6!w='!#}#%!w=+!$Xr+!#Pi>!s%%!#M]-!#@0$rf1Q5DO4S8?!#?q_4~Q50Q5H!$kD|!#?L0HQ57O3S8@!#?O+2!#?O-!$i?I6Q50Q!y?+!#>_W!v~0!#>?21!#>?-4!#Nr%GQ2UQ1s!$rP$!yi%2!#=zFf0!#=q$n!z0+fE!#=o$O6!z86!xs;!}E3!xhE!#Bq:J!v|B2!v|$@!$mtQ!~O%8<Q!#S<'!yl'!wdb1^f3!$w+$2U!&'1%2!#SM&!wY&!$mL$2qO!#S\5!wZ;!x]&V!#XE%2n1O2!wl0!wj&!#SrV1Q7[!$4>,8A!#>#$8BQ87!#>#%8A!#>#18B!#>#'87!#>#<!sr$!#>#%8A!#>#$8!%;@+8B!#>#SK!#>#/K!#>#&8!u$$D!#>#+K!#>#,8EO3S8F!#>#'8G!#>#'8H!#>#'8I!#>#+J!#>#+K!#>#+L!#>#+M!#>#3N!#>#+Of0Q!#<-,!#>#%O!#>#5P!#>#785Q8B!sh2!s=$g02[SS8QQ8BQ!%bs%RO1S8RQ1?Q8RQ1@Q2FO1S8!&78&8RQ8!&78%8T!vG%U!t#/86!#n}$]0!#T[%!tI1g02^UQ45Q1XQ8Tg02`<!#=F$ab!#9j+84!#S6$8!$_~&2lg02cHS8W!#TZ$8O!x|$5Q1W!yp&XO!%%j&!ut%S8Y!sv-3!sv&ZQ!s=+2^Q!sI04Q8XO2S8[!tA+Q8WQ2^f0!s~2\!s~0!s[%]Q!s=02!s=&^!s=11!s=&_!s=10!s=&`!s=07~!s=&a!s=1}!s=&b!s=1|!s=&c!s=1{!s=&d!s=1y!s=&e!s=/fJ!s<&f!s<-Z!s2'e!&:R%e!wV+dfS8gf0!}j&1ZO2S8h!vK/6!s_%Q1Y!s]+Q8g!#OC$!vt06!#5@'!sL+f!sI,Q1]!&9a$S8i!#5+$Q1]!sF&!sU+!&:&$!sx%1000S8jQ8i!sF,3!%/z'!sF%g02eC!sk%!&9h:F1m!tl$F!s+$2!tr&8jpB1!s;$1122!#A}%Q1Y!#mhN!#:M8!#XU,7m!$d|F7p!$d]%Y!$dX42n1fF!$dV7!#PB$3Q8hQ6}!u/3!$5Zf!$5OI1Y!$5O~Q!#Cc%!$5OI1Y!$5O?!$MY&^O2Q6}!#_8N!#^iD!#]rD!#\kD!#[z-!#[xo!%7v'!#DH$!#D%$3_O!|}$!%,t/4!#[a'\Q1G!#lF5!#[LYF!%,[A!}-p5M!}-J5u!}#7E!}#9O6!#9G-Q1Z!#48%eQ8ffEO6Q8eQ3t!#Vo$7xQ8X!#[r%8X!$#v$8k!#[r-!s<$!#[r,1_!s<%O2S8l!$$%/WQ!$#&P8kO1eS8mO5O6Q8!#[N$yQ2>Q7z!tc1>O3S8n!tc3!$l`-8l!$l`/WQ!%d;P8n!$66&8c!tU$!#YI%!tU1@O3S8o!tU3@!tU2!$l,,!%A@$!$'247M!$'2>!%cVm8o!w$$p!uQ%b!uQ$!#[i%Q8XQ!wA'a!s?$!#[w%!uj1PO3S8q!uj3P!uj1!$'E-W!$'EQ8q!tq$r!tX%`!tX$!#]F%!tX1TO3S8s!tX3T!tX2T!tX5!#cLJ8s!tX$t!tX%_Q3tQ!#^m&!vK$!vd&^!s?$!#^{%!vd/]!s?$!#_1%!s?$!uK&[!s?$!#_?0!sF$t!#co&8!|_%!sN$!#_U%!t$/ZQ3g!t$,!#g#%8V!s}72PQ!#e^%!s}%!#gG&!s}+!#g@/!~L$u!#g@27!#i%1l!#g@/!$C|O8!%m|&O>!&?[D!s%/mO1!s$3S8!#f>%8wQ!#J_'!#JW'8S!$[r'S8x!#O[&!#f\28!#f\+8x!#O[=!#f\,8!#f\%8U!#O[+!#f\TL!#O[/L!#|G5L!#|Gf!#O:1!#O7+y!#O77yp!$p%:S8z!#O70OQ8w!#O75Og02ecS8{!sp&!$`M$7FO2O2!#Ne/P!#Ne$gA!#Ne&!sw0g02heQ1[Q7F!so%g02jL!#Nh$l2!#L',!&N8,!&^S%O3S8|O2S8}!#M`%1;!&UF&!uC,~!si-MQ!sV$90Q!s=0L!s=&1!s=1K!s=&2!s=1J!s=&3!s=1I!s=&4!s=1H!s=&5!s=1G!s=&6!s=1F!s=&7!s=1D!s=&8!s=/f!tn'9!s<+!wP&8~!#}D$!v%&2Q99fEO6Q98Q3t!#W'$8CQ8|!#6a&|!~m%9:!#6a/|!#>;7!t@$;!#>;/!wV'e!$~K:nQ3o!#;7-!%x1+!$?@B9<!#3yN9:O1eS9=O5O6Q97Q3tQ!#YL$8E!ud1>O3S9>!ud3!#?<-9;!#?</!uY&!t]%!#?AJ9>!#?A&96!tZ$!#Zc%!tZ1@O3S9?!tZ3@!tZ2{!tZ:!#>MJ9?!v9$@!t]%5!t]$!#\7%Q8|Q!vR'4!s?$!#\E%!tv1PO3S9A!tv3P!tv1!#>M-!vR1!#>RI9A!tv$B!t]%3!t]$!#]q%!t]1TO3S9C!t]3T!t]2T!vU;!#>WI9C!t]$D!t]%!#<=$!#_E%!vU$!vn&1!s?$!#_S%!vn/0!s?$!#_a%!s?$!uP%8}!s?$!#_o0!sF$D!#=X'O!|{$!sN$!#`,%!t$,O>!~O1zg02mXQ1yQ8PO2Q!#7:'1GO2p,4HretO6O7Q8xf0!#j%%3O7Q87!s507c!s51@!s506p!s51]!s51N!s5,Q6MQ3gQ!%'o&!#@E&6KQ3tQ!%'z&!#@>06=!#@>'!%+8&!#@>0!|5$E!#@>2@!#@>1{!#@>5!|0KE!$Y7'D!uP05d!s504S!s51H!un-4FQ3gQ!&&9&!$%7&1>Q44!$$]'!&&L&!$%?,4<!sy03\!s51X!t0-3P!sB01>Q30!t%'!&UO%~!t$-3?!sU2f;Q2|O2g02o7f;O1O6Q2z!sJ02eQ2iQ2j!#9u+2a!%=<$9F!#<U,Q1H!#<R'9G!sS-_!sS&HQ!s=0]!s=&I!s=1Z!s=&J!s=1X!s=&K!s=1S!s=&L!s=1!%H0%9M!s=1!#BI$S9N!s=1!%+b$S9O!s=1!&[~%9P!s=,2:!sI-!uF$!$:c$1HO2Q2:f9O6Q9PQ3tf:!w@$;!%;p,9OQ3t!s|$>Q2D!s?$!%=|$9N!s?$E!y:&23Q!%<c%9M!s?$L!y5'!sq,L!s?$N!|\&23Q!%:Q%9!|_$2S!|_'3Q!%90$Q9J!s?$!$a9'!t2,I!s?$Z!#4X%!t2-H!s?$]!#4X%!t2-F!s?$!#|_1!t9,2h!sF$a!#K&&!sx+!vU+1;Q25f;!#GOD;Q27Q3f!#G@$!&Yvu!&pH%!&Bf'!$ra%!tkN!#I<%HO2S9Q!tv%6|!tv|g030XS9Rf:!tjB!z<$9QO3S9!&Ow%!uS%2CO2S9TO3S9!&Nq+9!&Nq'S9W!tx'S9X!#sF'9Y!t~'S9!y?&O3S9[!u+'S9\!u/8Q!tx$!sC2!s;&!sc&!s4&!z='!s4%!t=&!s4&!tV&!s4&!to&!s4&!u0&!s4&!&?T&!s4%!uo$9T!s4$!v/'g032>f:O1g033eS9]Q7Lg034?S9^Q5SQ9!$<r'7!#G$%_Q9^Q8u!s+$kQ9^Q73Q3n!#{M$S9`O2S9aO2Q9]!se$ag034YS9bQ9_Q9`Q1u!ss%O2O3O3O3g0353S9c!s<%g035JS9dO3eS9eO6Q9]Q!$\B+>O3Q9^Q5WQ9^Q3u!tj-P!#F-%f!td$n!s@->!s@&g!tr$S9hO2S9iO2S9jO2S9k!tx&WQ9kQ9]!s|$jQ9]Q9fQ9iQ9]!st$hQ9bQ!si$!u6'>!u6'!s$%Q!u7&>Q!u2$O6Q9b!u/-@!u/&Y!u/$zQ9^Q9E!ty$o!v_$1!v_+!#f2$!t2%@O2!t$,@!t$%S9lO6Q!v9'7P!s}$[!s+$P!v-1PO3S9m!t3$q!t3$5!t3&S9!v#$oO2S9p!uu&[Q9p!s/$PQ9o!uc$mQ9!uc+P!uc,!t]'P!t]'q!tX&R!tL-T!#EQ%r!tf$v!tL$t!tX$s!s2$7!ue-S9sO2!t@$rQ9s!t@'T!t@%!t<'T!t<'tO6Q!ux-!tK$t!s5'2Af8O6!#9k%O4O4O4Q1t!#=O+i2G2Hd!s2$Gi2H2HcpB012Hi2I3Hn!#Me$Ii2J2H!%rP$Ji2K3H15!s3$Ki2L3H1!#=e$Li2M3H1!#42$Mi2N3H1!sZ%Ni2O3H1!&O`$Oi2P4regs!s4$Po").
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
      ltac2:(KReplay.run1z (kr_t_AsanMemset1 ()) [] "#'I6p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7!s,%8!s,%9O1S1:O1S1;O2S1<g003LS1=Q1;g003fS1>f0g005CS1?Q!t2$5fS1@!sx$!tE$AO1S1Bg006DS1Cg006`S1DQ15Q1BO2dO3S1EO2g007CS1Fp,1dg008\S1GO2S1HO3Q!t<$Q1>f1Q!t2$Q1@Q11!t,&IO1S1JQ1CQ!s{&J!s{&KO2p,2cv!sg/2!sg-!uk%1!un+LO1S1MO1S1N!st-N!st&O!tq$9:S1PQ1:p,1nO2S1Q!t'/3!tl1!sv$RO1S1S!sv-S!sv&TO2Q!ud%!sr%!so/4!so11!tt/UO1S1VO1S1W!s|-W!s|&XO2Q!to$!sb'!x;&YO2S1Z!t2/5!t2-3O1!sr-!s7%!sw$O2p,3retO3g009`S1[Q1Y!t~%Q!s2&2n1!v8$:Xp,1dO1g00<:S1\!sF$Gg00<US1]!vQ%dO2S1^!sU%<S1_Q1^g00=?!wU'!uY&`!s6$!z7$aO2S1bO2S1c!s]$=\S1dQ16f0O1Q16f1O1Q1\!uL$6f2O1f1f0!u\$g00>:S1eQ1]f3f2O2!s/%1O2O3S1fpB1000S1g!sa$!sL$2f1!sL%2f0!wU+6f3O1!sA$3S1h!s\'iQ1f!sE&4O1!t-$3!sB%g00>Xf2!tU%S1jf0n20010!s#$12!s-%0i202b2pB0120i212b1!s2$1i221n!s1$2S1kQ!u`5ipB1120!s+$1!s+$2S1lf0!x_$?!xe'!{?+2!s241!s2'1!s%-IO1!s$5S1mO1S1nO1S1o!s=/pQ1CO3S1q!z#%g00?<S1rg00?YS1sQ1aO2O2S1tg00A@S1u!v~$pO2!w1+!tv$q!w3$!s1$tO2O3dO4i231HpB212!zf+!uJ%p!z\':!so$!{P$vQ1!zU%AZS1w!sS$q!#4B$B6S1xQ1<!s%$\g00BPS1yg00CoS1zg00EhS1{g00GES1|f<f1g00HoS1}p,4mem0!}K'g00JNS1~!#3L$1g00KmS20O5S21p,3romO5Q1{Q1|f0!}+'rQ1s!wK-2Q1V!v[+2O2S22Q!t64Q!t1/MPO5S23!t-'O3!{F'!}l$0!}l'B!wL%24O2Q1HO3S25!sO9J!sO&6!#3v-kO2S27O3S28!s\9N!s\&9!}+$V1S2:!tq&O3S2;!s[9S!s[&<!t9+Q1rp,1k!#3+%S2=O2S2>O3S2?!si9!vW%UO1S2@O1S2A!sy&B!#5-&!sq+!s=$D!sl<!#5%$O3S2E!#4s+S2Fg00O;S2Gf<!~D$!s$-S2HO2i245regs'!}<$4O2i251b!s3$5Q1kQ!|{>!s%+mO1S2IO1S2JO1S2K!|I+2L!ta&MQ22Q!|#%2LO2S2N!|&02MO2S2O!s4'2!|,&!|$6!sx$!|$&2L!|$%2PQ22O3Q!{{%2M!sT$!{v,Q1yQ1z!zu&=Q1qQ!{35f1Q!z@3!yu%!yE%!xn%!x1%!wI%2FQ2Gf=!vq3O2!ve'!v`%g00P]!tX9<!tX9Q2M!tY12H!s{'g00Q7S2QQ!s%@f;Q2<g00RVS2R!}['GO2S2SQ1>f;Q24O2S2TO2S2UO3S2V!y[-8O1S2W!w{&Xg00T5S2Y!s^&6O2S2Z!xr,2@!xU'[O2S2\O3S2]Q26!#<~,2!s%F1!s>@9O1S2^O!#7T42_!s73`!s3/aO1S2bO2S2cO3S2dQ2<!|^'!~k%eO3S2fQ2B!t}92a!st/gO2S2hO3S2iQ29!#8V'UTS2jp,1n!s{'!s'$lO3S2mQ26Q!#3x$n!tJ+!v2@1Q!u8/!tL/oO2S2pO3S2qQ2BQ!~h%rQ29Q!#4S/sQ2<Q!#3s$tg00WNS2u!z10;!z11S2v!s?%Q2t!z51S2w!#7,0!sH$!yN$x!#6{%y!sE4!y5$z!uj&{!sE49O2S2|!u$1}!sL4<O2S2~!u<%30!sE4BO2S31!ux%32!sE4EO2S33!#5S'34Q2Gf;Q2tO2S35O2S36O2S37O2S38O2S39O2S3:O2g00WiS3;Q1zQ!v4'g00YHS3<Q1<g00YhS3=!|5$T!|>'G!#Dq,G!#49$3!u-$?f;!}?%1TQ2R!|L%3>O2!s0%1EO2O2O3n!#A\&20001g00ZUS3@Q1v!y<$7O1S3AO2S3B!#3+-2wQ1ug00\4Q1;O1g00\VS3C!s3$O2S3Dg00]8Q1|Q1zf;Q1v!sc+g00^ZS3EQ1TQ3>Q1Eg00`AQ1uQ3<g00agS3FQ3EO!#F[$bgO=!#8M>!}V%oO1S3G!zg+3H!#3@$3IQ3@Q1qQ!u7%J!#8H%3H!#AI13I!#AI'3J!#8B<!s}$!#8B%3H!w/&KQ3B!#8B'3I!sT$!{Q,Q2Qf=!{u$!wE$=!wy/O3S3L!wS%=!{;%3MO2O3f0!#753Q!#6kC!t3'2SQ3MO2S3NO3S3OQ2XQ!#66$=!|#%3PQ2[O2O3S3Q!~x$cO3!sa$eO3!~2$hO3!~/$lO3!#3@&!sF$p!sF&C!sF&!|M,!~L'!}q23RO3!#9s'dMS3SQ1;Q2S!v@=f0!u2$O3Q3I!uy/!sp,Q!|$%!s_+<!ul,1>f<!vd$!uS%T!sj2!sY%!|S$Q!|N&!wP$2!#O2,2!#O2%3UQ3>O3Q3TQ2QQ3TQ3U!vc%Q3TQ1K!yB&0!#Pv$3VQ1?Q3VQ2[!sp&!s2$!sp&W!|q4101Q3@Q3K!zS&X!x[S3T!xC,<!xC$!t=$S3Y!wx&!x@{Q!~3$dkS3Z!~6%!v9$K!~7/fMS3[Q3UQ1KQ3Wg00h4!~7%Q3FQ3[!~2&iZ!~2A1Q!~&/\!|9&]!vU$I!vU&^!~&'\!~&3]!~&,^!~&>\!~&-\!wt&_Q3X!~&,]!zh5Q2Qf>!z20>!z2-`!w_+Q3`!w`%1]Q!y71O3O2S3a!~FY!t0-f>!xi,!xf~!~$%b!}6,!}u$3P!v96!tk'f0Q!uV%Q3]!}|0b!}|83Q!sN2!}`6K!}F&!u{%QQ1Kg00k@S3cg00l^S3dg00m>S3e!#_F&A!yR%f!wA$fQ1@Q2_O1S3g!}Z'fQ3g!xd&hO2Q1NO2O1!}_8_!z0&i!#4A0!{t%mf!{q'QQ3_!{q/oGS3j!u1$hg010n!{n-j!{n%12TO<!#:zA!#:}$nO1S3kO1S3l!{~,m!{~&n!tt$]!tt&o!{~'m!{~3n!{~,o!{~>m!{~-m!v@$Q3i!{{,n!{{8Q2Qf?!{~0?!#:p%pO2S3qO3S3r!zz,?!#4e-sO3S3tQ26Q3cQ3dQ3eQ!w~+!wv$O3!wg-!|CR!t#%2cO3S3u!|+zv!{>+!x:-2c!uE'g!u2&S3w!#Q0&b!wb22c!wb,w!wb72cQ3w!#Ph+c!wK<@!wK0@!#4K'!wB,@!#3>-S3xQ26f0O3Q3n!vwQx!#3z2S3y!vwrz!#378u!tz;3uQ1T!xP%3@Q3n!{y&{!}o0v!}o$14:S3|!}r'!sx0g015^Q1T!#H/&0Q1MO1S3}!}P$!#g5'3~!#3Q&}Q3~!|7%2eg017E!#FJ&18kS40O2S41g019KQ41!#6?%1>!zX$<O2S42!s7$=Q1;g01;1S43f0!{k$}!{k$}Q!t8$O3O2S44O2!uV$!v5%S45!sv-r!sv&6Q!s=+3q!s2,1H!t6+Q43!y:%f!tk$7Q!s~2!sX%!#\4$!sY-47!u_$!sO-p,3HkvQ1Hg01<P!#hT$O6Q3pf>O6Q46g01=jS48!~z%3q!sr$6Q15O1S49!s:$LO3S4:Q!#h%7gQ1iQ1h!|9+f4f!~i$]f4f!{<$!#fx$Q1jf1!#fk6!ts$!s+%!#fe$2S4;!t96g!#fZ54<f0Q15!tr%f1O4!}g-5!w0&=!s4&3LO2S4>!}V&eQ1S!s+$ep-0f0g01?LS4?g01?iS4@Q4?i261zn011260003!u/&!s'$i271e!tz$7S4A!yx$Gf0O6Q!sg$@EQ4?!w{%B!~~%i283Hc0!s3$8!s9%!sd$8g01@dS4CQ4:O1eS4DO4O6Q42g01A=S4E!yF$XQ3sQ2<Q1=Q!wU%2XO3S4FQ4;Q!uw-2X!uw-!ul+2XO2S4G!ul9!t~%B`S4H!s6&@Q4?!ur$91p!ur$90003!up,00S4IQ4?!v61129!s'$!v1'JQ1CQ2W!v1&Q!u}'!uv5Q4CQ4FO1eO5O6!|-$u!w|$Q4E!#8c'!uq16O3S4K!uq36!uq86O2S4L!uq<Q!ul+H!s9,@!uS'!uo6M!v;%!sE/!up'00S4N!v6B!y>$J!v3JK!v3&O@!#HRA!#?R+4O!#?R$4PQ3{!#:c%4O!#:c14P!#:c+{!#?G<!sr$!#?G%4O!#Ba$4QQ3{!#:}'4P!#:}:Q2QfA!#;$/A!#;$5A!#;$/4R!#>@'4S!#:J'4T!#?/K4T!#:uo!#:r8yQ4P!#QeGA!#Qe,A!v\&!#Qe&yQ2Q!sq$!#Qe'y!#Qe'!#KL'3A!#Q]+3!sh'V!#Q]:4Q!#<3$4W!#<3/zQ3DQ!#Om+yQ4Q!#<--CES4XQ4UQ1KQ4Vg01Dl!#F}+4X!#F}%FR!#ZyE3kO1S4Y!zI,Z!zI&[!tm$P!tm&\!zT'Z!zT3[!zT+4\!zT>Z!zT-Z!#=d$4W!zQ,[!zQ>Q2QfB!zT0B!zT&S4]O3S4^!zZ,B!#Fx,4_O3S4`!z],a!z],b!yj$!x3$4b!#PY4!x3$!#>Q$c!#PYO!t#&hO3S4d!#C,h4!#>v1!u&$S!#5z%f!vV6!uS'f0Q!u4%Q4[!u5/!sw,S4g!sz&2cQ4g!#H-/hQ2YQ2c!xn&h!#H%&g!#H%2h!xn,h!#H%7hQ4h!#H%+h!xWBC!xW0C!#LT$4iO2S4jO3S4k!xZ,C!xZ/lO3S4m!xZ,n!xZ,oQ2Bf0!u}4!x4?o!x4,p!x4'S4q!x7br!#4J74d!tg;4dQ1O!yX%3@Q4[!wR&s!x;1!#H>$H!#g2%!su2g01I[Q1O!s%$TQ2lg01KBQ41g01Lh!#GW/4b!#l&$4tQ!#GW,NNS4uf0!sG$p!#Bv%vO2!td$!y['w!sk-a!sk&xQ!s=0`!s=&y!s=1^!s=&z!s=/fB!s<&{!sS1b!tM&|!tn+Q4u!xw&9O2f0!te2}!{B'eQ!s2+1Q!sc/f0Q2e!s\0g01Ol!#rG&g01QQQ1`Q1aO2S4~Q1_Q1GQ1`O!$2B$G!s?$!s<'bO2!#GV$!$/r%50!sK'`O2S51Q4@g01R9!sw%f1!tA$000i2:2Ha!tM$:S52Q!sP$!sa'!s{/!sF$3p-0p-0!#AF$Q1eg01R]S54g01S=S55g01SiS56g01TUS57!sI%U>S58!s1&gS59Q!s%$g01VFS5:O1O1S5;O1S5<O2S5=Q!s^$Q!sY$Q5;O2S5>!s4':O2S5?O3O3g01VeS5@O2g01WQS5AQ55O1!s?$X1S5B!s5$g01XQS5C!sc$C!tR%XoS5DQ1ef3O2S5Ef2g01YMS5FQ1eO1O4f1Q!s2+S5Gg01YkS5H!s8$g01ZIS5Ig01ZmS5J!s;'[XS5Kg01\7S5LQ5Lg01\WS5Mg01]7S5NQ!sQ&Q5KQ!sG$Q!sB%[S5O!td%^FS5P!vt$YO2S5Qg01^iS5Rg01_PS5!#EZ$7O2S5TO4g01`3S5UO7S5VQ3CQ5LO1Q5I!t5:`SS5W!sB:e@S5X!sB7f5O6S5YQ!u39Q!u-$Q5TQ!tq$d]S5Z!s7$!tw%!$9'%2S5[!s9'!w4$\O3O4Q5UO7O7S5]!u1BQ!u+9!taB!vd%GO2S5^Q5RQ5\!tA&S5_Q!ub:6O6S5`O7!t_,!tH:_!tKB\!t@$[!u[+O8O8O8g01a7!s],MO2S5ag01aYf0f2!#VP'bKS5!#\+%!s6%kf0f2O2Q5bO3dg01cW!uR%f1O3O4S5ci2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x!#S6$>i2?4__x!$'~$?i2@4__x!#49$@i2A4__p!sP%Ai2B4__p!sP%B!~c2!$?X$f2O2S5dQ1\f4Q1[f3Q2j!$=R$O!s@$eQ1!$?b%!sP%ff6O2!s:,3O2!s\$f4!$-]$!#4y+!#40,>!s+$?!s+$@!s+$A!s+$Bf0Q1[p,1kQ3~O2S5gQ1[Q2jQ2!s7%!$4K&5h!s0$!#6`&f=p,3Hn1p,2HkO8i2C7__arith!vL$Ci2D7__sat16!s7$Di2E!s7&7!s7$EQ4~Q50Q52Q53!v1,54Q55Q56!#4w&>!#5$09Q5:O1O2Q!#4w$S5iQ5@O2Q!#4p'S5jQ!#4n%!#4c$Q!#4^$!vV$k!#4M0lQ!#4H%!|Qp^!{+0!|C;4O6S5m!|C/I!t:Tg02NbS5n!tE$[Q5\O3g01d6S5og01ed!~0-`O2Q1:O3S5p!tg'!tG+!}JCoQ!s[+S5qO8O8Q5aQ5c!|F%!|:%!|1%!|%%!{y%!{c%!{R-!zl'!yc$r!$F=$_Q1r!$E{&!}s$_f2!#<~3!z}4Af0Q1cQ1^p,1nf<!zG$wO5!z7%!z+%!yy%O4Q4{f?O6Q4|Q48Q!#Jf&Q!#[;%1>Q4d!#XK'!#Ix&!#XK0BO3S5s!#XK2B!#XK7BO2S5t!#XK-!#Z5%A!#W$H5sO1eS5uO5O6Q4zQ4E!#MU$4]Q29!tb'9Q2<O3S5v!tb09Q2<!#_s49O2S5wQ4=!tb,N!wV%!#Yt+M!#\IB5xQ1CQ1S!u:Jv!u:$y!u:%y!vw$^Q2XQ4_!u;1XO3S5z!u;3!#_7-5wQ!#_+-!u04H!s18I!#[u<5{!sB<!#\6E!#_CJ5z!#_C&4x!uu$!#R#%!uu16O3S5|!uu36!uu2!#_0,NQ!wO&!#]eI5|!wO$}!tX%t!tX$!{f'29Q!wh&!{i&9!{i3!ty/!{i$~!ty3B!ty1!{^/!wp?M!we=6!wLCS61!|]P~!#`_I!#Y<,62!#Y<$63Q4s!#SA%62!#SA163!#SA+s!#Y1<!sr$!#Y1%62!#Y1%s!#SX'63!#SX@Q2QfD!#S[/D!#S[$64!#`e0D!$%#NS65!#XbE65!#S8&S66!#S;X67!#S;8qQ63!#S;8qQ1K!#TT$3@Q63!#S;$68!#S;/r!#S;$fGS69!#S>&!sx0g01gjQ1KQ1EQ1TQ27g01iQ!#S>$k7!#S>0p!vn&:!#S>-l]S6;!#S>$6!#o6$O2!td$!uC%S6<!sh-o!sh&=Q!s=0n!s=&>!s=1m!s=&?!s=1k!s=&@!s=,4i!s2-v!#RX+6;Q64!#S6$!t`-A!t`1<O2S6BQ!s=+2e!s2,!#uC-!u]$!#SM$7!#]@2!$RI&Q1G!$Fx$O!#w4+f0!tL0C!|5$;Q27O2S6DQ6!t4$2eO2g01n;S6E!sr%!so$!#C|-Q1e!#C?&!#C:+DQ1ef1O2S6F!#B}Z!#K-HPQ1eQ3~O2!#K6'!#L/FqO7S6G!#A9BQ!#A#-0O2S6HQ1[f0!t>%2Q1\Q5rQ1_f1Q1b!#I'/12>f0!$V^%HkO2!s|$!#@c1O6Q4ifBO6Q6BQ48Q!#^q&!#@e&4vQ4E!#^I'Q2<Q!#?9%1>Q4q!#@~+!#^_%!#@~09O3S6I!#@~29!#@~05w!#@s41N!#7<H6I!#;e&6@Q4E!#an$4jQ24!tT'4!#@p$6J!tT04!#@p7!|G$K!#@p/BQ!#@@P6JO1eS6L!tb%?!v9$kQ2XQ4l!tc1XO3S6M!tc3!#@@-6K!#@@/B!#;N1!#?f+!#;#;N!#?PN6M!u0$O!u0%>!u0$!#dx%!u016O3S6P!u036!u02L!vb6!#?SI6P!tX$Q!tX%=!tX$!zT'24Q!v{':!zW1!tq/BO3S6R!tq3B!tq1!#?K-!v{3!#?K-N!#Cn_!#?EI6R!uj$S!|i/4!|i3!uY/!|i$T!uY39!uY2!|i-BQ!x~%!|iLT!t`$U!#A&D!s%'2IO1S6VO1S6W!#A:+X!#A:%YQ68!#A:&X!#A:2Y!#A:'68!#A:=X!#A:,X!#vS$6ZQ68!#A=+YQ!#A=BQ2QfE!#A@/E!#z|5E!#A=>S6[!#m0'6\!#AC+]!#@v+^!#ANB6^!#A@W!#A=766Q6Y!#zv;?Q66!t@$6Q1TQ3@Q1>Q66Q4UO2!$4o/!x?%!$^{$S6_!#z^&}Q6_!w1&`!#z^:6Z!#B>%a!tT/67!#B>$ob!#B;%66Q6Z!#B;,21DS6bQ1TQ4UQ6`g022k!#z`+6b!#z`$24Q!$KOB!z-/c!z-&d!tg$Y!tg&e!z9'c!z93d!z9,e!z9>c!z9-c!#HM$6a!z6,d!z6GQ2QfF!z90F!z96F!#HPFS6f!z6,g!z6,hQ2<!xR'hQ2B!xR2!xE$O3O2S6i!#zpF!sv%2pO3S6j!#I%Qk!#zO46]!#W~$6l!vM6!u2'f0Q!tk%Q6d!ye0!sw+S6m!sz-\!sz&nQ!s=+2hQ6m!#zf/pQ3@!s=$_O2S6!$HM&2oO2S6p!y#02pO2S6q!y&'!$HS72pQ6o!#zl+p!xkKG!xk0G!$QK+6!$HE,G!#}k$6s!#zr$6tO3S6u!#zr'6v!#45+w!x},x!x},y!x},zQ2<f0!vi4!xW6z!xW,{!xW'S6|!xZJ}!#4F8j!tF;6jQ4U!yc%3@Q6d!}\&~!x^1Q3DQ!$D,'!ss1g0267Q4UQ1O!#4m/1!$sr1!s%%!$yY+!s$+S70!#58+70!#58$71Q2Cg027^Q41g029D!#OJ/6h!#^D$7!#L,+Q!$D63!s~$O3!#OP$C!zq+73!sn-g!sn&4Q!s=+2lQ73p,4Hn1vQ74Q48Q!~A'!#>4&9!$Bf$75!#Y41!$A0/5wQ!$@r-NQ!$@-1!#>4A75O1eS76O4O6Q72Q4EQ!#3e&Q29Q!#[H%1>Q6j!#[/'!#3'&Q!#[P'!#>nC1Q6VO1S77!wU,8!#7^$79Q6~!}U&78!#7S179!#7S+~!#7S<!sr$!#7S%78!#7S%~!}f+79!}fJQ2QfH!}i0H!#7V5H!$,W,7:O!#Y'D7;!}W+7<!},+7=!},+7>!#7><7>!}I2S7?!}L:7@!}L9|Q79!t,1g02:jS7A!}Q$|Q1O!~R03@Q79!}X%7!$mt/6}Q3Dg02<R!}W$!s~0g02><Q1OQ3UQ1T!sv,g02?c!|l%AI!|l1{!$F'$7C!|l+g02BoS7D!#Y8$7>!#Y8'!tl,!|m'E!so-z!so&FQ!s=0y!s=&G!s=1x!s=&H!s=1w!s=&I!s=1v!s=&J!s=1u!s=&K!s=,6t!sI1{!#YC$7L!uU+Q7DQ7:!#Yx$!uH5M!~x'pQ!s2'!sJ$!se02Yf0!z9&NQ2p!sp7g02DO!s`%2p!sn$eQ2o!|c$=Q1ef0Q2o!sR&6Q6pQ6qg02F2S7OQ2o!#YY/!#YV3!#uU$!#YQ+!#tzEP!#<f'7P!#u,'!#XM8!$-|%2oO2f!$MR$!#Wb/!tim7P!#tG/!t^=_!vW$b!t^9O3O6O3Q6sfEO6Q7LQ48!#<E'!#s',6|!#Y''!#<X&Q!#YL+7K!s]$rQ2XQ6t!#8H&X!#8H%Q!#8H/X!#8H04G!#8H-2W!#8HRQO1e!#8E$J!tk$!#?Y%Q2X!tU,26O3S7!#S`0X!$N=1G!#US-2W!#USQ7RO1eS7!#Rg$7I!tX$!#A$%!tX1<O3S7T!tX3<!tX2=!tX6!#ZiI7T!tX$U!tX%H!tX$!#BO%!tX1BO3S7V!tX3!#w|/G!#Vl-2WQ!#n:P7V!tX$W!tX%G!tX$!#Cv%!tX19O3S7X!tX39!tX2w!tX/!#XF;!#pO+!#XFV!#VdJ7X!#`O&7F!uN$!#F;%Q2XQ!xs'C!s?$!|X'2XQ!wZ&!|[&X!|[3XQ!vI%O?!#PD@!#?d-Y!#?d%ZQ7B!#?d&Y!#?d2Z!#?d'7B!#?d=Y!#?d,Y!#?d$7!%#c+7ZQ!#?d-!#<c$!#?g=I!#?g/I!#?g5I!#qiO7[!#?d+\!#?d+]!#?d+^!#?H3_!#?v97_!#?a:`!#?a47AQ7?Q7Z!sp2!s=%3@Q7!#VC%7a!%CH>Q54g02G!$,`$eO2S7bg02H0S7c!{2&,1kQ3AO4Q20O3S7dO5S7e!t@+7@!#@B$HPS7fQ1z!t72!t4$!$+3$p,3Hok!u&%!#@b'IoQ1K!#K;,G!#Jc+!%1K%Q2!#k9%1k!#A+/KV!#A+$M!#qd,7!$xm$S7gQ6C!s=-!%+4%7h!s=1!%#-$S7i!s=,27Q6CQ6DQ7iQ48Q!#E1&!~r'6!#9/%j!~r06!#9/1L!#JQ/J!#9/RjO1eS7k!#92$hQ4EQ!#FU&Q26!tX,!#7X$l!tX2!#7X0L!#kC/J!#4L:I!s4$!#~9:7m!#j8B7n!#8WOl!uW$o!#4<$g!uW$!#H{%!uW1BO3S7p!uW3!#8W/L!#hE/J!$1JQ7p!tX$q!#5U&7!$wI%4E!#J62!tg19O3S7r!tg39!tg2w!tg5!#7mKr!tg$s!tg$!#w<A!#w2-!#D_?!$9B$\Q5^O3g02OES7t!$D3+!#v3E!#7b$rf0!}R$f0O3!#uk-O1!sW$!#E&0!|d&!ve+1!#zE,!#Hq4u!#zL&!sA+2S7v!w`'9O2!}J$!w`2!#Sc$g02OlS7w!s<'!$?g4!vV?!#zbS!$>783O6!#zH-_!$<<G!$<6'\Q6Hf1O2Q5r!$;c3Af0Q5g!#yr+3!w26!$BR71eQ!$Al-G!ujD!$MMBQ!$Kd-!z-I!#}d$AO2S7xO3!$J#0!$?XN@!vN1!uS%dQ5!$H8$rf2!t3$f3!$?IA@!vp,!$Fv1C!$Fv$O6!v|5OK!#qiC2JO1S7y!#A;+z!#A;%{Q7a!#A;&z!#A;2{!#A;+a!#A;=z!#A;,z!#A;%!#jN+7{!#A;PJ!#A;/J!#A;5J!#A;N!#A8&!#A5&!#A2+!#cw2S7}f0Q!#>~,!#A2+}!#A2&S7~!#A5180!#A58_Q7{!ss2!uq%7_Q1T!#B#$3@Q7{!z<%81!sS/7`Q3DQ69Q7AQ1z!ss2g02QOQ1TQ1KQ4UQ2>g02S6!#?X$T\!#Y^/7^!#?,$8!#cL,!$3k&7}Q2B!#YY$>!#5='8!#cA,7]!sc&4Q!s=0\!s=&5!s=,27!sI1^!#kn$86!tE/Q27!#XN$!t=-7!sg'CQ!s2,>!#71/!sT-8!#7&&>O2S89!sz%Q2CO2Q!$2K$!%^_'!#3w1!$R\3!$OW4!$ON'9Q5<O1S8!$OV%!sD%=Q5iO3S8;O3!$O_1!$O\2!$Ob,4O2f2Q!$]:/EO4S8<!$Of}!$ZV$!%/:%2S8=!#<1'`O7S8>!$O^^Q5Q!$Z:08?!$[SZ!#:B87O6!$6AG!$]L$[Q5T!$]1-8@!$]1w!vv%T!$S^A8O6O7S8A!v~anQ1eQ8=Q5[O3!$R_08B!t$+6G!$]7$!#:>Pi2F4__x4!s4$F!#:L%B012Bi2G4__p!|t%G!|<91\Q5ff4O2S8C!$\&%!yu$DQ1\f7Q1[f2Q2jf3f5O2!$9`&!$9|$6O2f9O!$Sz&6f5O!$Sz&!sH'5O2S8EQ1_f5!$:42!s+;!#;{6F!#<%$!s+$B!s+$Gf0Q5gQ5hQ1cp,1k!$Th%p,2n1fCfD!$\8,!$Tz%<!#<K54O6Q86Q48Q!#S?&!#H<&B!#N0$8!%0l0B!#q[1t!#`9/A!#N0Q8FO1eS8G!#b1&7_!#~$$4EQ!#Tk1Q2B!tg,29O3S8H!tg2!#I}/5t!#[e/A!$2RQ8H!tg$IO5O6Q85!v>$!#Vm%Q!#P/%84!tu$\!#P/+!#Mo%8!u6%]!#Mo+!#LV,_!#LV+!uW36Q!#K=$!$MnB!#@w,8!%qj%8KQ81!#@w%8J!#@w18!%UX&:Q81!#@w<8!&%P':!sj$dO3Q81!#@w'8K!#@wOQ2QfK!#@z/K!%$3&8!ym$M!#A$+K!#s~,8NO3S8O!#A-&S8P!#A1&S8Q!#A4&S8R!#[L'8S!#A:&S8T!#[L'8U!#A@'8V!#A@28W!#A#'8X!#AK68X!#A=2Y!#A=8~Q8K!#A=47~Q3@Q8!%Y$%8Z!#[LAQ7bQ!#[:&Q2jQ2=!s_&[!#[D$7dO3O5S8\!t5+80Q3DQ!#[<I~Q8K!#B9'VBQ1TQ1OQ71Q7dQ2=Q8[!#Z{/Wi!#BI$YO!#@>+88Q89!z|$~!#l`%8!#Dc'!$GD'!#S101!$KJ5l!#S4O!#L2'[O3S8]!#L:$g02[5!%fb$8^O2O3Q7t!#;w%8]Q7xO3S8_!#S]G!#93$!#8N&!#Sf%Q1rf0!#8I$`Q8^O2Q2jQ8`!wU$!#Sy&!#7@$f0!#L-&!$Jl7!#D[,}!$%X$8aQ7u!#TC37uQ7vQ8a!vp$|!#Sd6!w='!$$0%!w=+!$\Z+!#T$>1!#Q:0!$kaD!#AVE[!$ia3!#TrSm!$jGK^Q5RQ!xA+!$jDZ8D!$P&$!$r2%Q1GQ2j!$jC$3O!#Qr$!$j;E5g!xb+fE!#Uc$!$j<5!#Uc<!{v3!#Gr$k!#G_%!#G\Z!${UB[!#E&+8=Q!${5/!#VLN8_Q!#VA&!#HD'!#V?a1\f3Q1[f1!$w>$!%~P%!#VP$!wf&1f2!wf&!#V_4!#VY>!#A=%!#MG$3Hn1!$o-7!#VWA!&&n,8b!#<V%cQ8Z!#<V&!%Xd28!%Xd+8Z!#<V=b!#<V,b!#<V%Z!#<V+c!#<VSL!#<V/L!#VR5L!#VRf!#<51!#<2+df0Q!#:<,!#<2%d!#<22e!#<278XQ8c!se2!s=%3@Q8!%;v%8f!sH/8YQ3Dg036k!#V@%!sj1g02^UQ4UQ1X!w9$0Q1RO1S8gQ1@Q2^O1S8h!wI&8gQ8h!wI$g02`<!#;A$ab!#7e+8W!#UB%i!#Td%3<g02cHS8j!#Vf$8d!t2$5Q1!&++%8!$`d$4!#Y/'S8l!sv-V!sv&mQ!s=+2CQ!sI0WQ8kO2S8n!tA+Q8jQ2Cf0!s~2o!s~0!s[%pQ!s=0U!s=&q!s=1T!s=&r!s=1S!s=&s!s=1R!s=&t!s=1Q!s=&u!s=1P!s=&v!s=1O!s=&w!s=1M!s=&x!s=/fK!s<&y!s<-Z!s2'e!#XR$!#=N$!wV$dfS8zf0!}3&1ZO2S8{!vK/6!s_%Q1Y!s]+Q8z!#MA$!vt06!#4J'!sL+f!sI,Q1[!#4A$S8|!#46$Q1[!#>p$!sU,!$|g$!sx%1000S8}Q8|!sF,!&DR$!sF,g038P!t3%!&CJ:H1y!tl$Hi2I1x!s1$I!tw&8}pB112H!s+$I!#?}%Q1Y!#nzN!#9g8!#XM,8?!$eqG[Q1Yf0O2S8~Q8D!$eS22n1fG!$eQ7!#NB$3Q8{Q7O!u23!$6ifQ!$6^H1Y!$6^~Q!#Ay%!$6^I1Y!$6^?!$Nb&CO2Q7O!#aL3!xad!#pQD!z<$~!#pA1!xW'F!#G<7!#c=X8:O2Q!#bz>!#bQD!#aPD!#_ED!#^<D!#]\,!%1H$!#prU!#]R/!s+$!#]J98CQ1\f6!#Aw,4!#]3+8Ef8!#]+'5f4!#]+'_f4!%2$6!#\lqE!#\j4;!{,;!#:~+Q1Z!#5o%eQ8yfFO6Q8xQ4E!#VF$8LQ8k!#[I%8k!$&b$90!#[I-!s<$!#[I,1]!s<%O2S91!$&m/WQ!$%nP90O1eS92!#Z}$wQ4EQ!#Wf$8N!tc1XO3S93!tc3!$o2-91!$o2/WQ!%gIP93!$8t&8v!tU$!#Xx%!tU16O3S94!tU36!tU2!$nW,!$;D:7m!$,v>!%fdm94!w$$5!uQ%u!uQ$!#[@%Q8kQ!wA't!s?$!#[N%!uj1BO3S96!uj3B!uj1!$-1-W!$-1Q96!tq$7!tX%s!tX$!#\u%!tX19O3S98!tX39!tX2w!tX5!#b{J98!tX$9!tX%r!tX$!#^D%!vK$!vd&q!s?$!#^R%!vd/p!s?$!#^`%!s?$!uK&n!s?$!#^n0!sF$9!#cF&8X!|_$!sN$!#_+%!t$/mQ48!t$-!#fV$8i!s}72BQ!#e5%!s}%!#fv&!s}+!#fo/!~L$:!#fo2<!#hX1!$Fb,A!$FbQ9:!vr$;O5O6O>!$d`/MQ8fQ!&S?'!&S4'8f!$d?7PQ8f!#O3'!&Rr%!#O3NM!#O3/M!#O35M!#O3~9<!#O369<!$q38g02mXQ1zQ8eO2Q8ff0!$'H%3O7Q8Z!s511!s507a!s51B!s506~!s51o!s5,Q6nQ48Q!$t$&!y|'6lQ4EQ!$t3&!yu16^!yu+!$tI&!yu16O3S9=!yu36!yu2L!yu6!#56J=!%&}'e!uP18!s504s!s51h!un-4fQ48Q!%r~&!#nE&1>Q4T!#mk'!%s9&!#nM,4\!sy03{!s51w!t0-3o!sB01>Q3O!t%'!&F3$3N!t$-3^!sU2f<Q3LO2g02o7f<!&&:$J!sJ02uQ2yQ3:!#Oh+2s!%,E$9!$%N/1H!#RE'9?!sS-r!sS&@Q!s=0!$~b$S9A!s=1!%8?%9B!s=1!%8?%9C!s=1i!s=&D!s=1f!s=&E!s=1d!s=&F!s=1]!s=&G!s=1V!s=&H!s=,2T!sI-!s>$!$+,$1HO2Q2Tf:O6Q9HQ4Ef;!xB$U!%'y,9GQ4E!s|$XQ2\!s?$!%-,$9F!s?$!{K%c!s?$!%+l$9E!s?$d!y5'!sq,D!s?$f!|\&24Q!%&Z%9C!s?$i!|_'4Q!%%9$Q9B!s?$!&Y_%!t2/A!s?$!%,x$p!t2/@!s?$!&Y;%!t2/>!s?$!&YI0!t9-2x!sF$!&YW%!sx-2uQ2{Q39!y^16O2S9I!$JI/2r!s=&J!s=1q!s=&K!s=1n!s=&L!$Jw59LQ48!un,!}6&9K!uk1!|++9J!uk1!#xU'9I!uk8!#xM&Q2z!uk1!sx+2uQ2}Q38!uk19O2S9M!#mt<9M!u,$r!#mt72|!t:1!#ml'2uQ30Q3!$3|,!#rd$2~!st$!sW'!#r\%2uQ32Q36!th1BO2S9N!s7$!$4]&!$re+9O!wk1!sS$PQ!s=+2CQ9O!$5$&CO2Q9P!tH$q!#?C09N!vk8!#8L'31!uW1BQ!#=z$!u%$4Q35!u%1EO2S9!%o:+f0p!&]j%!u+'R!u+1!sV$SQ!s=0q!s=&T!s=1n!s=&U!s=1m!s=&V!s=1i!s=&W!s=1f!s=&X!s=1d!s=&Y!s=1]!s=&Z!s=1V!s=&[!s=/f;!s<&\!s<+!ur%Q9R!wM%!v%&2Q9\f!{-$[!#4K/E!#<>&E!#C5%]!#<>/E!%>g7!t@$^!#N[/!&pa&e!%9=:?Q4@!#KW-!&3_+!$RLB9_!#DAO]O1eS9`!}k%Z!y^$!#6p'!ud/XO3S9a!ud3!#O\/^!#O\/!uY&!t]%!#OaKa!#?%&9Y!tZ$!#83'!tZ/6O3S9b!tZ36!tZ2L!tZ:!#@]Kb!v9$c!t]%X!t]$!#9Q'EQ!vR'W!s?$!#9Q'!tv/BO3S9d!tv3!#Nm/^!#Nm/!vR1!#NrJd!tv$!vU&V!t]$!#:o'!t]/9O3S9f!t]39!t]2w!vU;!#NwJf!t]$g!t]%U!t]$!#<5'EQ!vn'T!#9H0!vn,S!#9H0EQ!uP'Q!#5[7EQ!t9&33!#5[0!sx+!~[&HQ1;Q2Gf<!#KeD<Q2<Q47!#KV$!&_iu!&wg&!#40&!$x5%!tkN!#MR%HO2S9!tV$XQ7N!tv|g030XS9if;!tjB;Q2<Q9hO3S9j!#O2$!uS%2[O2S9kO3S9l!tr'S9m!tu'S9n!tx'S9o!t{'S9p!t~'S9q!u%'S9r!u+'S9s!u/8Q!tx$!sC2!s;&!sc&!s4&!s|&!s4&!t=&!s4&!tV&!s4&!to&!s4&!u0&!s4&!uI&!s4&!uo$9k!s4$!v/'g032>f;O1g033eS9tQ7lg034?S9uQ5vQ9u!}]'<!#9N%!s:$9:!s+$0Q9uQ7TQ4?!#d'$S9wO2S9xO2Q9t!se$xg034YS9yQ9vQ9wQ1u!ss%O2O3!&&T$353S9z!s<%g035JS9{O3eS9|O6Q9!$yq'6Q2XO3Q9uQ5zQ9uQ4F!tj-B!#8T%}!td$3!s@-X!s@&~!tr$S:0O2S:1O2S:2O2S:3!tx&zQ:3Q9tQ4FQ:!s8$9}Q:1!s/$3Q:0Q9yQ!si$!u6'X!u6'!s$%Q!u7&XQ!u2$O6Q9y!u/-6!u/&|!u/$K!ts$=!s+$4!v_$R!v_+!#gh$!t2%6O2!t$,6!t$%S:4O6Q!v9'7p!s}$~!s+$s!v-1BO3S:5!t3$6!t3$V!t3&S:6O2S:7O2S:8!uu&~Q:8!s/$sQ:7Q9yQ:5Q:6!tW'B!uc,!t]'B!t]'9!tX&r!tL-9!#7w$:!y:$6IQ9uQ8H!tX$8!tX$X!ue-S:;O2!t@$:Q:;!t@'9!t@%!t<'9!t<'<O6Q!ux,!tK$!s:$!s5$2Zf9O6!#Nz%O4!s$1Q22!#Sp,1t!s3,i2J2Hd!s2$Ji2K2HcpB012Ki2L3Hn!#@J$Li2M2H!&$J$Mi2N3H15!s3$Ni2O3H1!#9[$Oi2P3H1!#4I$Pi2Q3H1!sZ%Qi2R3H1!&Us$Ri2S4regs!s4$So").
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
