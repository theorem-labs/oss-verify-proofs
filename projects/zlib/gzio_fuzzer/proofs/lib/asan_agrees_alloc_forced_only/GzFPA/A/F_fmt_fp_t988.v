(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/BA/F_fmt_fp_t988.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 48 of its 409 lines of code are new or changed and 49 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzFPA/A/F_fmt_fp_t988.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.SF Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.P Require Import FmtFp_split FmtFp_splitR FmtFp_splitH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import F_memset F_memcpy F_fwritex F_pad F_frexpl F_divtf3_main FmtFp_facts FmtFp_facts2 F_fmt_fp_lib F_fmt_fp_calls F_fmt_fp_pre F_fmt_fp_pre2 F_fmt_fp_pre3 F_fmt_fp_pre4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Lib Require Import ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import R_m2s I_consts I_qck F_achk F_fpA_kit F_ifrexpl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_fmt_fp_t988 () := KReplay.lz_vm "#$k3I47Corelib4Init9Datatypes3nat00C!sE;7nat_indI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I45stdpp9bitvector;definitions2bv00K!tY+7Numbers7BinNums1N02!sD=8positive!sKI3!v0<6option00C!uj:5!uZ$7Prelude5bvmap!tAG1I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only5GzFPA3Lib5Fcsr05fcsr000!uG<4list!sF/!vw4Z00C!tjh4GzFP3Lib3Mem7mem_invC!umr6ImageA5asegs!u-sArr6u32arrC56Stdlib6ZArith6BinInt1Z3addC!{/@;bv_unsigned!{6>Z!zD45Logic2eq!}I>6lengthK!~0@2!sEA1!tF83and00!un<2le!sB>t!wPn4Spec6Prelim4znth!yYo1A<F_fmt_fp_lib4wval!wk@1!sD@2!uns5FmtFp<!tp&stripK!#4ZB1!{mr4Exec3evt!s~r6MState2MS!t#r5Frame3mkR!}PA7Z_to_bv!~;=mul!sC=subC!#7kw3fcv!xTD2C9!tJg6Common8PropExec7seg_romC!~r76eq!#>>$!sB65False!#9p3!sC%4True!#=e-!sB41!t?89!s{$_ind!y9r7ZBridge7zr_word!xT=pow!#<;<bool!#7D=4andb!t%=lt!sC>eq!ytp1A;FmtFp_factsA!#3W-_step!wE88!x^%_r!z&y6v_addi!}[A9bv_!#<'&!#D^B1!sqAD!~N&_obligation_1!zR82eq01!wb<7add_0_r!#6frStepD!#>i&_!t{'add!#ES@3Sem5alu64K!sN@5Instr5aluop01!#FOH4sext!xly8alu!xn%!veq8StepFast;sf_evt!{E$!v8Hinstr08K!v8Itree02!sSO!w:<!#MOA:fetch_wordK!#49@2!t0Z8is_ecall!#5A<prod00I!vfM0K!srA!z@CDecodeC:d!s-$_any!y?{8sf_congTK!v\Y>!#R7&result01!z+N5!sRG;branch_cond06!#9e<negb!~6I6bv_ltu!vp~!vp$!#77A6!#55%!tTz<sf_!vX&pc!|HB1!#?GyBinr64!#Og'_lit!t8z6zr!t+$4!#:T%9micromega;ZifyClasses7rew_iff!#:{;6of_na!smC5mkrel!#>s77iff_sym!t034Znat5Nat2Z7inj!tS$!sf2Peano2lt!sa>6inj_!sH@9is_nonneg!uZ<>pow_po!sND:pow!sJ&!yU=list02I!vN5:ZM!vY,!t#$!x[$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK5!sOK7!sOK2!uFN1!vfB1!sr66VarMap1t03!sD@!sbA!wh7!sD,!wZ75Tauto8GFormula08I!v/C7!sQ'0C!su;5eK!#MX4!u|-uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!zFF3Op2!wg8!sp2!xp>!ur$!uRG5!t5E4!u#I!spF7!sIE!umF5!y$<8B!uM&!sH6!|U-CZ!sT$Checker_sound!sXA=!sX0!sR6!{e&4find!#7q75proj1!s`+4Bool!s'$=negb_true!#9B@ltb_ge!t&=2!#988f_equal!x1I!tn7>!tn$f!#V;$!toCltK!vf@!#4o/3!#b\}:wval_range!#>bq3Arr;!#i@$_read!u;~4w!#eyk!#mW/2wa!u+~>nth_error_!u6$!y#5!#A4-;!#A{%_re!#as<6to_nat!#b;=ax!#BDDapp!sK68ZifyInst@!#C4$_!t:%_eq!t=<8max_spec!#m|8or!#9l7!#>/74!#5E=3Pol!#7jG6!sJF3!#R,Y=ov!{M$_bytes!zKv3le4!#LI@:bv_extract!#mH=N!#UjL6BvBase@le!uL%_to!#c@$!uTu4sx32C3!uU%7tactics<!#7;%_help!tCv@sext!vQ'_le4!#\dx9b_addsext!#Q+~load_goal!#U`M6!sRHmsize!#9|j!u35?sf_install!u;$!#[6@3Sem4core00K!sOJ!#bVI9bvmap_se!wm|7sf_refl!#YvS1!#YXLeqb!#f9D2w!#|T<6eqb!#7{>6modulo!#;_}9sx32_zero!#9}59SatDivModCZ_mod!#S2%!#S]B7div_mo!#EJ83no!#;z=di!#<_<=mod_pos_bou!#My=:comparison!#c&=!sL/2!zBr9LiaTuning9zify_don!$&'<7eqb_neq!xR~<!xR$nonzero!#=,E7I!tZzpre4midK00C;!t0o=!t0+t988!$&2$4midw!z#=opp!tR~!tR&6prov_RC!vm~K_p1!t-~8K_prefix!u:~4K_pl!}9n1P!#{Q%split5ffp_H!z-~!z-'f!$:\q!vD25K_pa!#D<r2FP4frm0!#:dD7reg_g!#=Ej!xv;F!#>Mr4Step8rw_cellsI!t'q5Cells4cell00K!t&}1!t&~5!x?~6K_jk40!{{~5K_jk8!}+~5K_plz!t/~5K_pfx!#4M~!#4M$2Fp!y\~2!xR~!xR$3!ze~!ze$12!t0~!t0$37!t0q9F_fwritex5wfile!u6{lib2zb!#7>q!$Ba$5munch!{c~!{c&3Wfp!u7ywmono!u7~!u7&8hi!#:`$!u<x3stk!#<fxo!u+o!{_,X_Layout7got_ssp!t-{9ssp_gua!#_lo!$Nv,8BIG_FUEL!t,n1P<!#F|,H6ffp_H2!t/}8!t/$_eq!{l~!{l&;!#6P&os!#VA=lo!$Eey5v_sub!$AzM!$NAzalu!tXL!#bZ$:!#4Q~!#4Q%L!$JL$!z%~!$K\0last!}My5CHR_f!#:5~!#:5%AZR".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Section FmtFp.
  Variables (ra sp gp tp : word) (s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e : word)
            (ya yb fw : word)
            (F : bvmap 5 word) (m0 : word -> option byte)
            (fl0 : byte) (j1 j2 : list byte) (lbfw : word) (B : Z) (junk0 : list byte) (canary : word)
            (w p fl t : Z) (o0 o1 : list Z) (ret : Z).
  Definition yv : Z := (bv_unsigned ya + 2^64 * bv_unsigned yb)%Z.
  Definition Fp : Z := bv_unsigned fw.
  Definition usp : Z := bv_unsigned sp.

  Hypothesis HM : fmt_fp o0 yv w p fl t = Some (o1, ret).
  Hypothesis SPLO : (5152 <= bv_unsigned sp)%Z.
  Hypothesis SPHI : (bv_unsigned sp < 2^63)%Z.
  Hypothesis GLO : (6438912 <= bv_unsigned sp - 4640)%Z.
  Hypothesis AF : (bv_unsigned sp <= Fp)%Z.
  Hypothesis AB : (bv_unsigned sp <= B)%Z.
  Hypothesis Hw : (-2^31 <= w <= 1)%Z.
  Hypothesis Hp : (-2^31 <= p < 2^20)%Z.
  Hypothesis Hfl : (0 <= fl < 2^32)%Z.
  Hypothesis Ht : (0 <= t < 256)%Z.
  Hypothesis Hta : Z.lor t 32 <> 97%Z.
  Hypothesis YN0 : Z.land (Z.shiftr (hi64 yv) 48) 0x7fff <> 0%Z \/ f128_le yv F128_ZERO = 0%Z.
  Hypothesis YN1 : Z.land (Z.shiftr (hi64 (Z.lxor yv F128_SIGNBIT)) 48) 0x7fff <> 0%Z \/ f128_le (Z.lxor yv F128_SIGNBIT) F128_ZERO = 0%Z.
  Hypothesis DIGB : dig_words_fact yv fl.
  Hypothesis E2B : e2_range_fact yv fl.
  Hypothesis DNB0 : dn_phase_fact yv fl p t.
  Hypothesis WBA0 : words_all_fact yv fl p t.
  Hypothesis CAR0 : carry_fact yv fl p t.
  Hypothesis AZR0 : azr_fact yv fl p t.
  Hypothesis BLA0 : below_a_fact yv fl p t.
  Lemma WB0 : forall y1 fr e0 y e2 b' z' y' s big a z e2',
    fst (fst (ffp_sign yv fl)) = y1 ->
    frexpl FREXPL_FUEL y1 0 = Some (fr, e0) ->
    (let y2 := f128_mul fr (f128_of_i32 2) in
     let ynz := negb (f128_le y2 F128_ZERO =? 0) in
     y = (if ynz then f128_mul y2 (f128_of_d D_0x1p28) else y2) /\ e2 = (if ynz then e0 - 1 - 28 else e0)%Z) ->
    fmt_fp_dig DIG_FUEL (zrepeat 0 128, (if e2 <? 0 then 0 else 122)%Z, y) = Some (b', z', y') ->
    fmt_fp_up UP_FUEL (b', (if e2 <? 0 then 0 else 122)%Z, z', e2) = Some s ->
    fmt_fp_dn DN_FUEL (if p <? 0 then 6 else p)%Z t (if e2 <? 0 then 0 else 122)%Z s = Some (big, a, z, e2') ->
    forall i, (a <= i < z)%Z -> (0 <= znth big i < 1000000000)%Z.
  Proof.
    intros y1 fr e0 y e2 b' z' y' s big a z e2' HY HFR HD HDG HU HDN i _.
    apply (WBA0 (if p <? 0 then 6 else p)%Z (if e2 <? 0 then 0 else 122)%Z big a z).
    exists y1, fr, e0, y, e2, b', z', y', s, e2'.
    split; [exact HY|]. split; [exact HFR|]. split; [exact HD|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact HDG|]. split; [exact HU|]. exact HDN.
  Qed.
  Hypothesis ROOM : (Z.of_nat (length o1) <= Z.of_nat (length o0) + Z.of_nat (length junk0))%Z.
  Hypothesis J256 : (length junk0 < 256)%nat.
  Hypothesis RIP : rip_stmt.
  Hypothesis IFX : ifrexpl_stmt.
  Hypothesis CTX0 : fpA_ctx m0 (bv_unsigned sp - 4640) (bv_unsigned sp).
  Hypothesis CKB0 : chkr m0 B (Z.of_nat (length o0) + Z.of_nat (length junk0)).

  Definition prov_C2 (y2 e0 : Z) : Prop :=
    exists y1 fr, fst (fst (ffp_sign yv fl)) = y1 /\ frexpl FREXPL_FUEL y1 0 = Some (fr, e0) /\ y2 = f128_mul fr (f128_of_i32 2).
  Definition prov_D (y e2 p1 : Z) : Prop :=
    exists y2 e0, prov_C2 y2 e0 /\
      (let ynz := negb (f128_le y2 F128_ZERO =? 0) in
       y = (if ynz then f128_mul y2 (f128_of_d D_0x1p28) else y2) /\ e2 = (if ynz then e0 - 1 - 28 else e0)%Z
       /\ p1 = (if p <? 0 then 6 else p)%Z).
  Definition prov_E (p1 : Z) (big : list Z) (r z e2 : Z) : Prop :=
    exists y y', prov_D y e2 p1 /\ r = (if e2 <? 0 then 0 else 122)%Z /\ fmt_fp_dig DIG_FUEL (zrepeat 0 128, r, y) = Some (big, z, y').
  Definition prov_F (p1 r : Z) (s : list Z * Z * Z * Z) : Prop :=
    exists big z e2, prov_E p1 big r z e2 /\ fmt_fp_up UP_FUEL (big, r, z, e2) = Some s.
  Definition prov_G (p1 r : Z) (s : list Z * Z * Z * Z) : Prop :=
    exists s0, prov_F p1 r s0 /\ fmt_fp_dn DN_FUEL p1 t r s0 = Some s.

  Definition prov_R (p1 prefix pl r : Z) (big : list Z) (a z e : Z) : Prop :=
    exists big0 a0 z0 e2' e0, prov_G p1 r (big0, a0, z0, e2') /\ ffp_e big0 a0 r z0 = Some e0 /\
      ffp_R t p1 prefix pl big0 a0 r z0 e0 (ffp_j t p1 e0) = Some (big, a, z, e).

  Lemma WB : forall p1 r big a z e2, prov_G p1 r (big, a, z, e2) -> forall i, (a <= i < z)%Z -> (0 <= znth big i < 1000000000)%Z.
  Proof.
    intros p1 r big a z e2' (s0 & (bg & zz & e2 & (y & y' & (y2 & e0 & (y1 & fr & HY & HFR & Hy2) & HD) & Hr & HDG) & HU) & HDN).
    cbv zeta in HD. destruct HD as (Hy & He2 & Hp1). subst y2. subst p1 r.
    exact (WB0 y1 fr e0 y e2 bg zz y' s0 big a z e2' HY HFR (conj Hy He2) HDG HU HDN).
  Qed.

  Lemma provG_run : forall p1 r big a z e2, prov_G p1 r (big, a, z, e2) -> run_to_dn yv fl p t p1 r big a z.
  Proof.
    intros p1 r big a z e2' (s0 & (bg & zz & e2 & (y & y' & (y2 & e0 & (y1 & fr & HY & HFR & Hy2) & HD) & Hr & HDG) & HU) & HDN).
    cbv zeta in HD. destruct HD as (Hy & He2 & Hp1). subst y2.
    exists y1, fr, e0, y, e2, bg, zz, y', s0, e2'.
    split; [exact HY|]. split; [exact HFR|]. split; [split; [exact Hy | exact He2]|]. split; [exact Hp1|]. split; [exact Hr|].
    subst r. split; [exact HDG|]. split; [exact HU|]. subst p1. exact HDN.
  Qed.
  Lemma WBA : forall p1 r big a z e2, prov_G p1 r (big, a, z, e2) -> forall i, (0 <= znth big i < 1000000000)%Z.
  Proof. intros p1 r big a z e2 PG. exact (WBA0 _ _ _ _ _ (provG_run _ _ _ _ _ _ PG)). Qed.
  Lemma CAR : forall p1 prefix pl r big a z e, prov_R p1 prefix pl r big a z e -> (0 <= a)%Z.
  Proof.
    intros p1 prefix pl r big a z e (big0 & a0 & z0 & e2' & e0 & PG & He & HR).
    exact (CAR0 _ _ _ _ _ (provG_run _ _ _ _ _ _ PG) _ _ _ _ _ _ _ He HR).
  Qed.
  Lemma AZR : forall p1 prefix pl r big a z e zS, prov_R p1 prefix pl r big a z e ->
    fmt_fp_strip BIG_FUEL big a z = Some zS -> Z.lor t 32 <> CHR_f -> (zS <= a)%Z -> a = r.
  Proof.
    intros p1 prefix pl r big a z e zS (big0 & a0 & z0 & e2' & e0 & PG & He & HR) HS Htf Hza.
    exact (AZR0 _ _ _ _ _ (provG_run _ _ _ _ _ _ PG) _ _ _ _ _ _ _ _ He HR HS Htf Hza).
  Qed.

  Lemma BLA : forall p1 r big a z e2, prov_G p1 r (big, a, z, e2) -> forall k, (0 <= k < a)%Z -> znth big k = 0%Z.
  Proof. intros p1 r big a z e2 PG. exact (BLA0 _ _ _ _ _ (provG_run _ _ _ _ _ _ PG)). Qed.

  Lemma DNB : forall p1 r s, prov_F p1 r s -> dn_good p1 t r s.
  Proof.
    intros p1 r s (big & z & e2 & (y & y' & (y2 & e0 & (y1 & fr & HY & HFR & Hy2) & HD) & Hr & HDG) & HU).
    cbv zeta in HD. destruct HD as (Hy & He2 & Hp1). subst y2. subst p1 r.
    exact (DNB0 y1 fr e0 y e2 big z y' s HY HFR (conj Hy He2) HDG HU).
  Qed.

  Definition ctx_all : unit :=
    let _ := (ra, sp, gp, tp, s0e, s1e, s2e, s3e, s4e, s5e, s6e, s7e, s8e, s9e, s10e, s11e, ya, yb, fw, F, m0,
              fl0, j1, j2, lbfw, B, junk0, canary, w, p, fl, t, o0, o1, ret) in tt.

  Definition Wfp : list (Z * Z) :=
    [(bv_unsigned sp - 4640, bv_unsigned sp);
     (B + Z.of_nat (length o0), B + Z.of_nat (length o1));
     (Fp + 40, Fp + 48)]%Z.

  Definition fmt_fp_post (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Ft (fc' : fcsr0) m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0e s1e (Z_to_bv 64 ret) a1 a2 a3 a4 a5 a6 a7 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom asegs)
      /\ munch Wfp m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ frm0 fc'
      /\ stk asegs m' (bv_unsigned sp - 4640) (bv_unsigned sp)
      /\ wfile m' Fp fl0 j1 j2 lbfw B (zb o1) (skipn (length o1 - length o0) junk0)
      /\ ssp_cells m' canary
      /\ (forall k : reg, bv_unsigned k <> 10%Z -> reg_get Ft k = reg_get F k).

  Definition hi_cells (pad256 : list byte) : list cell :=
    [CB 256 pad256; C8 canary; C8 s11e; C8 s10e; C8 s9e; C8 s8e; C8 s7e; C8 s6e; C8 s5e; C8 s4e; C8 s3e; C8 s2e; C8 s1e; C8 s0e; C8 ra].

  Definition finv (m : word -> option byte) (pad256 : list byte) : Prop :=
    mem_inv asegs m /\ munch Wfp m0 m /\ wmono asegs m0 m
    /\ rw_cells asegs m (bv_unsigned sp + -368) (hi_cells pad256)
    /\ stk asegs m (bv_unsigned sp - 4640) (bv_unsigned sp + -1056)
    /\ ro_cells asegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ ro_cells asegs m ssp_guard [C8 canary].
  Ltac dest_finv H := let MI := fresh "MI" in let MU := fresh "MU" in let WM := fresh "WM" in let FRhi := fresh "FRhi" in
    let ST := fresh "ST" in let GOT := fresh "GOT" in let SSP := fresh "SSP" in
    destruct H as (MI & MU & WM & FRhi & ST & GOT & SSP); unfold Wfp in MU; unfold hi_cells in FRhi; unfold got_ssp, ssp_guard in GOT, SSP.
  Ltac mk_finv := unfold finv, Wfp, hi_cells, got_ssp, ssp_guard;
    split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [first [hyp | idtac]|]; split; hyp.

  Lemma fpA_cur : forall m, munch Wfp m0 m -> wmono asegs m0 m ->
    fpA_ctx m (bv_unsigned sp - 4640) (bv_unsigned sp) /\ chkr m B (Z.of_nat (length o0) + Z.of_nat (length junk0)).
  Proof using AB AF CTX0 CKB0.
    intros m MU WM. pose proof CTX0 as (HSH0 & _). unfold Wfp in MU.
    assert (AB1 : above (bv_unsigned sp - 4640) [(bv_unsigned sp - 4640, bv_unsigned sp); (B + Z.of_nat (length o0), B + Z.of_nat (length o1)); (Fp + 40, Fp + 48)]%Z)
      by (clear - AB AF; cbn [above]; unfold Fp in *; lia).
    split.
    - exact (fpA_ctx_munch _ m0 m _ _ CTX0 MU WM AB1).
    - exact (chkr_above _ m0 m (bv_unsigned sp - 4640) _ _ CKB0 MU AB1 HSH0).
  Qed.
  Ltac fpA_get :=
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      match goal with MUx : munch _ m0 mm, WMx : wmono _ m0 mm |- _ =>
        let C := fresh "CUR" in pose proof (fpA_cur mm MUx WMx) as C;
        let C2 := fresh "CTXc" in pose proof (proj1 C) as C2;
        let h1 := fresh "HSHc" in let h2 := fresh "ICc" in let h3 := fresh "CKSc" in let h4 := fresh "RODc" in let h5 := fresh "FRXc" in let h6 := fresh "CKBc" in
        destruct C as ((h1 & h2 & h3 & h4 & h5) & h6) end end.
  Ltac fpA_len := repeat match goal with H : length ?x = _ |- context [length ?x] => rewrite H end.
  Ltac fpA_hsh := match goal with H : (kHighShadowEnd + 8 <= _)%Z |- _ => unfold kHighShadowEnd in *; lia end.
  Ltac fpA_src := lazymatch goal with |- chkr ?mm ?S ?L =>
    first [ match goal with H : forall p n : Z, _ -> _ -> chkr mm p n |- _ => apply H; [lia | lia] end
          | match goal with H : forall mm', rod_chk_fp mm' -> chkr mm' S _, R : rod_chk_fp mm |- _ => exact (H mm R) end
          | match goal with H : rod_chk_fp mm |- _ => apply (rod_fp_pfx mm _ _ H); lia end
          | match goal with H : rod_chk_fp mm |- _ => first [ exact (proj1 (proj2 H)) | exact (proj1 (proj2 (proj2 H))) | exact (proj1 (proj2 (proj2 (proj2 H))))
                                                         | exact (proj1 (proj2 (proj2 (proj2 (proj2 H))))) | exact (proj2 (proj2 (proj2 (proj2 (proj2 H))))) ] end ] end.
  Ltac fpA_dst := lazymatch goal with |- chkr ?mm B _ =>
    match goal with H : chkr mm B _ |- _ => eapply chkr_sub; [exact H | lia | fpA_len; lia | lia] end end.
  Ltac fpA_ictx := lazymatch goal with |- ictx ?mm => match goal with H : ictx mm |- _ => exact H end end.
  Ltac fpA_frx := lazymatch goal with |- frx_cell ?mm => match goal with H : frx_cell mm |- _ => exact H end end.

  Ltac dest_wfile H := let FC := fresh "FC" in let BUF := fresh "BUF" in let FLG := fresh "FLG" in let LBF := fresh "LBF" in
    let Bpos := fresh "Bpos" in let Bhi := fresh "Bhi" in let SEPfb := fresh "SEPfb" in
    destruct H as (FC & BUF & FLG & LBF & Bpos & Bhi & SEPfb); unfold FILE_cells in FC; idtac; idtac.
  Ltac mk_wfile := unfold wfile, FILE_cells; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [lia|]; split; lia.

  Definition midv (K : midK) (m : word -> option byte) (fc : fcsr0) (e2m : Z) : Prop :=
    finv m (K_pad K) /\ frm0 fc /\ (forall k : reg, bv_unsigned k <> 10%Z -> reg_get (K_Ft K) k = reg_get F k)
    /\ rw_cells asegs m (bv_unsigned sp + -544)
         [C8 (Z_to_bv 64 0); CB 40 (K_jk40 K); C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 t); CB 8 (K_jk8 K); C8 (Z_to_bv 64 fl); C8 (Z_to_bv 64 6431832);
          C8 (Z_to_bv 64 (K_plz K)); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 (K_pl K)); C8 (Z_to_bv 64 Fp)]
    /\ rw_cells asegs m (bv_unsigned sp + -424) [C4 (Z_to_bv 64 e2m); CB 3 (K_jk3 K)]
    /\ rw_cells asegs m (bv_unsigned sp + -417) [CB 12 (K_jk12 K)]
    /\ rw_cells asegs m (bv_unsigned sp + -405) [CB 37 (K_jk37 K)]
    /\ wfile m Fp fl0 j1 j2 lbfw B (zb o0) junk0
    /\ (0 <= K_prefix K <= 6)%Z /\ (0 <= K_pl K <= 1)%Z /\ K_plz K = Z.b2z (K_pl K =? 0)%Z /\ K_pfx K = (79898 + K_prefix K)%Z
    /\ (0 <= K_p1 K < 2^20)%Z.
  Ltac dest_midv H :=
    let FI := fresh "FI" in let FRM := fresh "FRM" in let HFt := fresh "HFt" in let FRs := fresh "FRs" in let E2 := fresh "E2" in
    let EB := fresh "EB" in let BF := fresh "BF" in let WF := fresh "WF" in
    let Hpre := fresh "Hpre" in let Hpl := fresh "Hpl" in let Hplz := fresh "Hplz" in let Hpfx := fresh "Hpfx" in let Hp1 := fresh "Hp1" in
    destruct H as (FI & FRM & HFt & FRs & E2 & EB & BF & WF & Hpre & Hpl & Hplz & Hpfx & Hp1);
    cbn [K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft] in *;
    dest_finv FI; dest_wfile WF.
  Ltac mk_midv := unfold midv; cbn [K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft];
    split; [mk_finv|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [first [hyp | mk_wfile]|];
    split; [dlia|]; split; [dlia|]; split; [hyp|]; split; [hyp|]; dlia.
  Ltac dest_midv2 H :=
    let FI := fresh "FI" in let FRM := fresh "FRM" in let HFt := fresh "HFt" in let FRs := fresh "FRs" in let E2 := fresh "E2" in
    let EB := fresh "EB" in let BF := fresh "BF" in let WF := fresh "WF" in
    let Hpre := fresh "Hpre" in let Hpl := fresh "Hpl" in let Hplz := fresh "Hplz" in let Hpfx := fresh "Hpfx" in let Hp1 := fresh "Hp1" in
    destruct H as (FI & FRM & HFt & FRs & E2 & EB & BF & WF & Hpre & Hpl & Hplz & Hpfx & Hp1);
    cbn [K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft] in *;
    dest_finv FI.
  Definition midw (K : midK) (m : word -> option byte) (fc : fcsr0) (e2m : Z) : Prop :=
    finv m (K_pad K) /\ frm0 fc /\ (forall k : reg, bv_unsigned k <> 10%Z -> reg_get (K_Ft K) k = reg_get F k)
    /\ rw_cells asegs m (bv_unsigned sp + -544)
         [C8 (Z_to_bv 64 0); CB 40 (K_jk40 K); C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 t); CB 8 (K_jk8 K); C8 (Z_to_bv 64 fl); C8 (Z_to_bv 64 6431832);
          C8 (Z_to_bv 64 (K_plz K)); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 (K_pl K)); C8 (Z_to_bv 64 Fp)]
    /\ rw_cells asegs m (bv_unsigned sp + -424) [C4 (Z_to_bv 64 e2m); CB 3 (K_jk3 K)]
    /\ rw_cells asegs m (bv_unsigned sp + -417) [CB 12 (K_jk12 K)]
    /\ rw_cells asegs m (bv_unsigned sp + -405) [CB 37 (K_jk37 K)]
    /\ wfile m Fp fl0 j1 j2 lbfw B (zb o0) junk0
    /\ (0 <= K_prefix K <= 6)%Z /\ (0 <= K_pl K <= 1)%Z /\ (0 <= K_plz K < 2^64)%Z /\ K_pfx K = (79898 + K_prefix K)%Z
    /\ (0 <= K_p1 K < 2^20)%Z.
  Lemma midv_w : forall K m (fc : fcsr0) e2m, midv K m fc e2m -> midw K m fc e2m.
  Proof.
    intros K m fc e2m H. destruct H as (FI & FRM & HFt & FRs & E2 & EB & BF & WF & Hpre & Hpl & Hplz & Hpfx & Hp1).
    unfold midw. split; [exact FI|]. split; [exact FRM|]. split; [exact HFt|]. split; [exact FRs|]. split; [exact E2|].
    split; [exact EB|]. split; [exact BF|]. split; [exact WF|]. split; [exact Hpre|]. split; [exact Hpl|].
    split. { rewrite Hplz. destruct (K_pl K =? 0); cbn; lia. } split; [exact Hpfx | exact Hp1].
  Qed.
  Ltac dest_midw2 H :=
    let FI := fresh "FI" in let FRM := fresh "FRM" in let HFt := fresh "HFt" in let FRs := fresh "FRs" in let E2 := fresh "E2" in
    let EB := fresh "EB" in let BF := fresh "BF" in let WF := fresh "WF" in
    let Hpre := fresh "Hpre" in let Hpl := fresh "Hpl" in let Hplz := fresh "Hplz" in let Hpfx := fresh "Hpfx" in let Hp1 := fresh "Hp1" in
    destruct H as (FI & FRM & HFt & FRs & E2 & EB & BF & WF & Hpre & Hpl & Hplz & Hpfx & Hp1);
    cbn [K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft] in *;
    dest_finv FI.
  Ltac dest_midw H := dest_midw2 H; match goal with WF : wfile _ _ _ _ _ _ _ _ _ |- _ => dest_wfile WF end.
  Ltac mk_midw := first [ apply midv_w; mk_midv |
    unfold midw; cbn [K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft];
    split; [mk_finv|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [first [hyp | mk_wfile]|];
    split; [dlia|]; split; [dlia|]; split; [dlia|]; split; [hyp|]; dlia ].

  Definition midq (K : midK) (cs5 : list cell) (z456 : Z) (m : word -> option byte) (fc : fcsr0) : Prop :=
    finv m (K_pad K) /\ frm0 fc /\ (forall k : reg, bv_unsigned k <> 10%Z -> reg_get (K_Ft K) k = reg_get F k)
    /\ rw_cells asegs m (bv_unsigned sp + -544)
         ([C8 (Z_to_bv 64 0)] ++ cs5 ++ [C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 t); C8 (Z_to_bv 64 (K_p1 K)); C8 (Z_to_bv 64 fl); C8 (Z_to_bv 64 6431832);
          C8 (Z_to_bv 64 z456); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 (K_pl K)); C8 (Z_to_bv 64 Fp)])
    /\ rw_cells asegs m (bv_unsigned sp + -424) [C4 (Z_to_bv 64 0); CB 3 (K_jk3 K)]
    /\ rw_cells asegs m (bv_unsigned sp + -417) [CB 12 (K_jk12 K)]
    /\ rw_cells asegs m (bv_unsigned sp + -405) [CB 37 (K_jk37 K)]
    /\ wfile m Fp fl0 j1 j2 lbfw B (zb o0) junk0
    /\ (0 <= K_prefix K <= 6)%Z /\ (0 <= K_pl K <= 1)%Z /\ (0 <= z456 < 2^64)%Z /\ K_pfx K = (79898 + K_prefix K)%Z
    /\ (0 <= K_p1 K < 2^20)%Z.
  Ltac dest_midq2 H :=
    let FI := fresh "FI" in let FRM := fresh "FRM" in let HFt := fresh "HFt" in let FRs := fresh "FRs" in let E2 := fresh "E2" in
    let EB := fresh "EB" in let BF := fresh "BF" in let WF := fresh "WF" in
    let Hpre := fresh "Hpre" in let Hpl := fresh "Hpl" in let Hplz := fresh "H456" in let Hpfx := fresh "Hpfx" in let Hp1 := fresh "Hp1" in
    destruct H as (FI & FRM & HFt & FRs & E2 & EB & BF & WF & Hpre & Hpl & Hplz & Hpfx & Hp1);
    cbn [app K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft] in *;
    dest_finv FI.
  Ltac dest_midq H := dest_midq2 H; match goal with WF : wfile _ _ _ _ _ _ _ _ _ |- _ => dest_wfile WF end.
  Ltac mk_midq :=
    unfold midq; cbn [app K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft];
    split; [mk_finv|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [first [hyp | mk_wfile]|];
    split; [dlia|]; split; [dlia|]; split; [dlia|]; split; [hyp|]; dlia.
  Definition midq_K (K : midK) (cs5 : list cell) (z456 : Z) : midK :=
    MidK (K_pad K) (cells_bytes cs5) (le8 (Z_to_bv 64 (K_p1 K))) (K_jk3 K) (K_jk12 K) (K_jk37 K) (K_p1 K) (K_prefix K) (K_pl K) z456 (K_pfx K) (K_Ft K).
  Lemma midq_w : forall K cs5 z456 m (fc : fcsr0), midq K cs5 z456 m fc -> cells_size cs5 = 40%nat -> midw (midq_K K cs5 z456) m fc 0%Z.
  Proof.
    intros K cs5 z456 m fc H Hsz. destruct H as (FI & FRM & HFt & FRs & E2 & EB & BF & WF & Hpre & Hpl & Hplz & Hpfx & Hp1).
    unfold midw, midq_K. cbn [K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft].
    split; [exact FI|]. split; [exact FRM|]. split; [exact HFt|]. split.
    { apply (rw_cells_merge asegs m _ [C8 (Z_to_bv 64 0)] cs5) in FRs. rewrite Hsz in FRs.
      apply (rw_cells_merge asegs m _ [C8 (Z_to_bv 64 0); CB 40 (cells_bytes cs5); C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 t)] [C8 (Z_to_bv 64 (K_p1 K))]
               [C8 (Z_to_bv 64 fl); C8 (Z_to_bv 64 6431832); C8 (Z_to_bv 64 z456); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 (K_pl K)); C8 (Z_to_bv 64 Fp)]) in FRs.
      cbn [cells_size csize cells_bytes cbytes app Nat.add] in FRs. rewrite app_nil_r in FRs. exact FRs. }
    split; [exact E2|]. split; [exact EB|]. split; [exact BF|]. split; [exact WF|].
    split; [exact Hpre|]. split; [exact Hpl|]. split; [exact Hplz|]. split; [exact Hpfx|]. exact Hp1.
  Qed.

  Definition emw (K : midK) (estrp ppl fl2 a8v v440 : Z) (oc : list Z) (m : word -> option byte) (fc : fcsr0) : Prop :=
    finv m (K_pad K) /\ frm0 fc /\ (forall k : reg, bv_unsigned k <> 10%Z -> reg_get (K_Ft K) k = reg_get F k)
    /\ rw_cells asegs m (bv_unsigned sp + -544)
         [C8 (Z_to_bv 64 0); CB 40 (K_jk40 K); C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 estrp); C8 (Z_to_bv 64 ppl); C8 (Z_to_bv 64 fl2); C8 (Z_to_bv 64 6431832);
          C8 (Z_to_bv 64 a8v); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 v440); C8 (Z_to_bv 64 Fp)]
    /\ rw_cells asegs m (bv_unsigned sp + -424) [C4 (Z_to_bv 64 0); CB 3 (K_jk3 K)]
    /\ rw_cells asegs m (bv_unsigned sp + -417) [CB 12 (K_jk12 K)]
    /\ rw_cells asegs m (bv_unsigned sp + -405) [CB 37 (K_jk37 K)]
    /\ wfile m Fp fl0 j1 j2 lbfw B (zb oc) (skipn (length oc - length o0) junk0)
    /\ (length o0 <= length oc)%nat
    /\ (0 <= K_prefix K <= 6)%Z /\ (0 <= K_pl K <= 1)%Z /\ K_pfx K = (79898 + K_prefix K)%Z /\ (0 <= K_p1 K < 2^20)%Z.
  Ltac dest_emw2 H :=
    let FI := fresh "FI" in let FRM := fresh "FRM" in let HFt := fresh "HFt" in let FRs := fresh "FRs" in let E2 := fresh "E2" in
    let EB := fresh "EB" in let BF := fresh "BF" in let WF := fresh "WF" in let LOC := fresh "LOC" in
    let Hpre := fresh "Hpre" in let Hpl := fresh "Hpl" in let Hpfx := fresh "Hpfx" in let Hp1 := fresh "Hp1" in
    destruct H as (FI & FRM & HFt & FRs & E2 & EB & BF & WF & LOC & Hpre & Hpl & Hpfx & Hp1);
    cbn [K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft] in *;
    dest_finv FI.
  Ltac dest_emw H := dest_emw2 H; match goal with WF : wfile _ _ _ _ _ _ _ _ _ |- _ => dest_wfile WF end.
  Ltac mk_emw :=
    unfold emw; cbn [K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft];
    split; [mk_finv|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [first [hyp | mk_wfile]|];
    split; [first [hyp | dlia | rewrite ?app_length; dlia]|]; split; [dlia|]; split; [dlia|]; split; [first [hyp|dlia]|]; dlia.

  Ltac prune := try clear HM; try clear YN0; try clear YN1.
  Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
  Ltac clear_fat :=
    repeat match goal with
           | H : evt _ _ _ |- _ => clear H
           | H : forall _, _ |- _ => clear H
           | H : _ = Some _ |- _ => clear H
           | H : Some _ = _ |- _ => clear H
           | H : u32arr _ _ _ _ |- _ => clear H
           | H : rw_cells _ _ _ _ |- _ => clear H
           | H : wfile _ _ _ _ _ _ _ _ _ |- _ => clear H
           end.
  Ltac clear_logic :=
    repeat match goal with
           | H : _ \/ _ |- _ => clear H
           | H : _ <-> _ |- _ => clear H
           | H : ~ _ |- _ => clear H
           | H : zboxed _ _ |- _ => clear H
           end.
  Local Ltac slia ::= first [ exact I | solve [clear_fat; clear_logic; lia] | solve [clear_fat; lia] | lia | split; [lia|exact I] ].

  Notation POST := (fmt_fp_post m0).
  Notation SPv := (Z_to_bv 64 (bv_unsigned sp + -1056)).
  Notation S0v := (Z_to_bv 64 (bv_unsigned sp)).

  Hypothesis L_9a8 :
    forall m (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x24 x25 x26 x27 x28 x30 x31 : word) (fc : fcsr0) K
      (ws : list word) (big : list Z) (lo a r rp z zm e : Z),
    midw K m fc 0%Z ->
    u32arr asegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    length big = 128%nat -> (forall i, (lo <= i < zm)%Z -> znth big i = wval ws i) ->
    (forall i, (zm <= i)%Z -> znth big i = 0%Z) ->
    (0 <= lo <= a)%Z -> (lo <= r)%Z -> (a <= zm)%Z -> (0 <= z <= zm)%Z -> (zm <= 128)%Z -> (r < zm)%Z -> (r = 0 \/ r = 122)%Z -> rp = (bv_unsigned sp + -1056 + 4 * r)%Z ->
    (forall i, (0 <= znth big i < 1000000000)%Z) ->
    (-2^20 <= e < 2^20)%Z ->
    (a < z -> znth big (z - 1) <> 0)%Z -> (Z.lor t 32 <> CHR_f -> z <= a -> a = r)%Z ->
    ffp_H2 o0 w fl t (K_p1 K) (K_prefix K) (K_pl K) big a r z e = Some (o1, ret) ->
    evt asegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) (Z_to_bv 64 (4 * (z - r))) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 (K_p1 K)) x19 (Z_to_bv 64 (Z.lor t 32)) (Z_to_bv 64 e) (Z_to_bv 64 rp)
               (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) x24 x25 x26 x27 x28 (Z_to_bv 64 t) x30 x31)
          (K_Ft K) (Z_to_bv 64 0xbdacc) fc None m (seg_rom asegs)).

  Lemma L_strip2 : forall (k : nat) Q m (x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word) Ft (fc : fcsr0)
      (ws : list word) (big : list Z) (lo a r zc zm zS : Z),
    mem_inv asegs m ->
    u32arr asegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    (forall i, (lo <= i < zm)%Z -> znth big i = wval ws i) ->
    (0 <= lo <= a)%Z -> (a <= zm)%Z -> (0 <= zc <= zm)%Z -> (zm <= 128)%Z -> (0 <= r <= 122)%Z ->
    fmt_fp_strip k big a zc = Some zS ->
    (forall (x11' x12' x27' : word),
       (zS <= zc)%Z -> (a <= zc -> a <= zS)%Z -> (zc < a -> zS = zc)%Z ->
       evt asegs Q
         (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) (Z_to_bv 64 (4 * (zS - r))) x11' x12' x13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * zS)) x24 x25 x26 x27' x28 x29 x30 x31)
             Ft (Z_to_bv 64 0xbdacc) fc None m (seg_rom asegs))) ->
    evt asegs Q
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) x10 (Z_to_bv 64 (4 * (zc - r))) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * zc)) x28 x29 x30 x31)
          Ft (Z_to_bv 64 0xbdab0) fc None m (seg_rom asegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_fmt_fp_t988 ()) [] "#,48p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10g000OQ!s-$10S11p-0pB1000g0027S12g002ZS13g0038S14Q!s%1g003]S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g004BS1=Q12Q13Q17!s\%>O1!tB%S1?Q1<!s%hg004dQ!u,$5PS1@!t|$!tt&AO1S1BQ1<O2S1Cg0065S1Dg007SS1EQ1<O1S1FQ1Eg0083S1GO1Q1G!s%2g008Qg009lS1HfRO2S1Ig00;IQ1HfSg00<cS1Jg00=@S1KQ1;p,2spO2S1Lg00=jS1M!vi2Q1@Q18O1!s$/S1NO2S1Of8O4S1Pg00>HS1Q!ww%>bS1RQ1<f9O2g00?BS1SQ!s%~!s%~!s%~!s%~!s%3g00?aS1T!x$%UO1S1VO1S1WO1S1XO1S1Y!xM1!s$~!s$~!s$SS1ZO3S1[!|D%@@S1\g00@[S1]f9f0!z{$A7S1^f0f5O2O2Q1Q!sR%ASS1_f;f1!sJ$BoS1`f<f1O2O3!#38$i201ipB1120S1aQ1\Q1]g00DOS1bf9O2Q!t1$8O2O2S1c!s4%6O2S1d!sR%Q1bf8!sM%8f7!sM%e!s4$g00DmS1f!}O$:O1S1gO1S1hO2S1i!sc,;!sc%;Q!sP&@!s+'!s%%5!ux'j!v',k!t5%l!u\$=Q1GO1g00EKS1mf]f?f=f;O4g00FnS1nQ1Gf9O2S1oO3!#56,]f=f?!tI%Bf@!s/%Cf?O2!v5%Q1^fAfC!vh'f@fB!vP'g00GPS1pQ1Hfcg00HhS1qg00JAS1rfag00KZS1sQ1;Q1OO2S1tp,2gpp,2tpf`f_f^p,2spQ!sI&JQ1Og00L@S1u!uz$6O1S1vfDO2!u]%w!sP'uQ1vg00L]S1xf@fC!sG%f5f4f[fZfYfXfWfVfUfTfSfR!t-/!sb%f@!sy'yfPfOfNf3fMfLfKfJOOfI!sW'f!#6K,@!s24@!s54!s%%AO1S1zO1S1{!z|5|!s/'}O1S1~!s?+20O2S21g00M:S22fH!x7$NTS23!#9;$24fbg00O6S25Q1HO1O7!wM'!s+/i214x27'!{-$1i224x12!s4%2i234x11!s4%3S26Q!x%%^Q1qQ1rf\Q!wg0!vh$!wg4!v_&?!v]$27O2S28fX!w_/Q1xf=f>!wZ&!wN-fQ!w3&!w1&!w/,!t#-=!s^&HfGfFfEOOfD!wU4!wO2!vr'29O1S2:!vr,;O2S2<Q22fCO1Q24f]Q!v[@!s+Si242zS!vm$4i252zm!s2$5i262zc!s2$6i271r!s1$7i281a!s1$8i292lo!s2$9i2:3big!s3$:i2;2ws!s2$;i2<2f!sm%<i2=2Ft!s2$=i2>3x31!s3$>i2?3x30!s3$?i2@3x29!s3$@i2A3x28!s3$Ai2B3x26!s3$Bi2C3x25!s3$Ci2D3x24!s3$Di2E3x23!s3$Ei2F3x22!s3$Fi2G3x2!tC%Gi2H3x2!tC%Hi2I3x1!tC%Ii2J3x1!tC%Ji2K3x17!s3$Ki2L3x1!tP%Li2M3x1!tP%Mi2N3x1!tP%Ni2O3x1!tP%Oi2P3x1!tP%Pi2Q3x1!tC%Qi2R2x!t$%Ri2S2x!t#%Si2T2x!s~%Ti2U2x!u$%Ui2V1!wd%Vi2W1Q!s1$WS2=i2X1kpB012XQ!#F1,Q!#DmlQ1CQ1DQ1FQ1EQ!#D/8Q1IQ1PQ1[Q1aQ1cQ1dQ1eQ1iQ!#8$/Q1mQ1T!#7|&Q1oO3Q26g00PTS2>!sL2Af?f=O4!s<,=Q1Gp-0f0g00Q0S2?g00QMS2@i2Y1on10112Y000210!s#$i2Z1e!v7$Zg00QiS2AQ!#9:$;O2f1O6Q!si$RE!#3L%_!#3L%]!#3L0\f[fZ!#3L%yfY!#3/2>!#3P$O2!#7Y0!#312!#3/5!#3g&I!#31$OOfEQ!~K%D!~K%^!~K/f0O2i2[1HpB212[i2\4CONT!uV$\i2]2HS!s2$]i2^2Hr!s2$^i2_3Hzm!s3$_i2`3Hzc!s3$`i2a2Ha!s2$ai2b3Hlo!s3$bi2c3REL!s3$ci2d2LW!s2$di2e3BIG!s3$ei2f2MI!s2$f!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$!tX%H!s+$!tX%J!s+$K!s+$!u7%M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!vU%!vg%U!s+$V!s+$WQ10Q2=!|b~!|bmSf^O1!|f6Rd!#N#$1!#C&'Q1LO2Q1^Q1Lg00TCS2B!#:6&!#Ow$2C!s6$:O1S2DO2S2E!#;o$FeQ2FQ!}\2SfaO1fBf@f>!}`/!tk+f0!}$&=!#E|$012Yf2g00T`S2G!#Cw,U@S2Hg00U^S2I!su$2g00V;S2JQ1_fB!|x$!tg$5O1O2S2KO2Q1bO2O2Q1mfafBf@Q2KO4!t>&>O2n0!~f&20000S2Lg00VX!sQ%f>O4O6!vd/2L!s`&<O2O3g00XDS2M!#SB$XbS2NQ28g00Z?S2OQ13!#=Y,!vU&PO1S2QO1S2Rg00ZgS2SQ2RQ1bg00[JS2T!s4%O2O3S2UO2S2VO2S2W!xz$QQ1<f0Q1yO3i2g1b!vH$gS2XQ!tR$!#3C+27Q2V!ul$!sB&GQ27!yB$Q!sN+f0O2S2Y!st&h1z!st$hg00\=S2ZQ1<Q28!#G4%<Q28Q28O3e!t+&1b!w@$\WS2[Q27O1O6!#4i,KQ1;!sc%!tT%g00]8S2\!tf+6!s|'W!s|%g00^aS2]g00_IS2^!vd%`5S2_!v-$;Q2UO3S2`O3S2ag00``S2b!tc$R!sA$!sx,aQ28Q1<e!wd$b?S2cQ1HfaQ1rf_!#7X0^f]f\!#C~:B!#G_%2df[!#7r2@fA!sB%eO2S2f!#HW4!#7|-Q1y!#D2$fHOOfG!#7a%F!#7a$`!#7a&Q2S!yE$9O1S2g!{$$!#HZ14!#HK0!s;/!s>'!ys%hO1S2iO1S2!#MV'!#DV&k!s71O1S2lQ2TQ2gQ2l!z1%mg00ccS2nQ2^!tc$!~V%{O1S2oQ2T!s7&!sq$2O3!sI,!tA%p!sI&2p!su%qQ2UO4S2r!vY$qg00dOS2s!wp$!s+?g00e<!#J/%t!}%$<fHO2Q2t!}r&<fWO2S2u!s8/\O2S2v!sm'!s]&Q1y!s^&S2w!sQ'!xt$O2S2x!tI1!t9'S!sY+y!sl&2fO2Q2wO4!t<+_O2S2z!u77!sl'U!sl+{!sl'dO2S2|!sO3M!sO+}!t,+^O2S2~!t#9Q!sV'3!#67$<fYO2S31!sN3J!sN+2O4S33!u4$24!wA=!s_'V!s_+!vO,spO2S35!sQ3N!sQ+6!v|-t!sS$7!t+9R!sY+8!s8&ZO2S39!sN3K!sN&O4S3:!t''Q1tO2S3;!u5?T!t/+<!s8&[O2S3=!sN3L!sN+>!w>+]O2S3?!s~9P!sV+@!s8&XO2S3A!sN3I!sN+BO4!s$%fG!#Ss5!#O&+O2S3C!~w7O7Q2ZQ!#f}$2gO1S3DO1S3EQ1nQ3DQ2mO2S3F!#7M$3Eg00eiS3GQ1HQ2<O2Q3FO3dQ2ZQ2Gg00fkS3HO2S3IQ1Q!s9%gKS3JQ2mO1Q3H!sR&1=g00hKS3Kg00hkS3LQ1GO2S3MO1S3N!tI$Mg00iWS3OQ!sD$Q!~@$O4O2S3P!t\&Ng00j7S3Q!t,&PO3dg00jhS3R!x7$<g00lIS3SQ11Q1q!zU=!s+$3BQ3A!vu&TQ!wi,!w;'0O2S3U!sG&VO4Q!~;+!xt'!#7n2A!#84'3WO2S3X!sy2!#8e5A!sW'Y!xQ+ZO4S3[!yV+`O2S3\!u014!sv<!#Zp%S3]O2Q!|P$2zQ3:O4S3^!}bD!#5T%S3_Q!}N5O!to+`O4Q!}A,yQ3=Q3>O4S3aO4S3bQ!|Z3{Q2vQ2}O4Q2~Q!#3;$S3cO4fHQ!zb%G!zb%a!#K>,2i2i1tpB012iQ2]Q2^Q1yQ2`O3Q1yf0O5!#@0%2NQ2fQ2VO2S3dQ!#@b,3W!#D#%gS3e!#@]3e!#@]&!sB&GQ2e!#@]+2Y!se,hQ!#@I%f!#@I+fQ2f!#@I&eQ1bO2Q2[Q2e!#@D7fO!#@D&Q2\!tH+!#?E&3d!sr&!uZ%2f!uZ$S3fQ2b!s4$!#?u13fQ2f!#?u$Q!#?p$b!x@<!{<%3Z!zy%!yi$3\Q3^O4S3gQ24Q!wK@Q2SQ!#>x>4!#>u64Q1zO1S3h!#>U13i!#>h33j!#>h%3jO2O3S3kQ!#>c24!#aJ$3lO1S3m!#>k+!st$!#>k/!tD%n!sI&3n!sD%UO4S3o!#>h$!v2'g!{j,!zi83X!zi2O4S3pfH!#_26@Q29O1S3q!uK,rO2S3s!{;9Q2ZQ!#6g'3kO2S3t!#6g&Q!#6b$3CO2Q3tO3dQ!#6R&Q3JQ3k!#6M-!#60&Q!#6''!u[$!#6'$u!#6'&Q3Q!s^&u!su$!#5y%Q!#5tJ2Q31!~O$Q!#>t+tQ2|!~c&v!#5g-!#?v'!#5g1B!#4>&O2S3wQ3v!#@},aO2S3!#Ae03_!sm'wO2Q!#3n$\Q3a!wK%y!#4lA!#7s'zQ35Q3@!#4T-3<!#42&O4S3{!xf334Q3U!#6,/O4O4fIQ!x9%!{t$4fb!#4N-!#4I/3W!#4I$3W!#4I$!}O&!yN$!x|9!|l:4!|{7@!s%1!z:+!#o5+3|!|m3!s$3S3}!|}'}!|}%~g00mQS40g00n=!|Y-@!#mV$41O1!}%-|!}%'q!#Jy%2hO1S42!{x&!}Z$43O1S44Q2TQ42Q44!t7$45O4S46!}<&!v1$2G!#=B$noS47g00oMS48Q1;Q3]Q3YO!sl$9Q21!#@p5!|z-4:O2S4;!#Sv14<!}3G~O2S4=!}33sO2Q4=!}34~!}3A!uR$!}3$4>!}30~O1Q4>O3dg010:S4?Q!}55!{</!zV9w!zV6f0!zU;i2j1y!zZ$j!w,%Q49g011[S4@!w$$sQ2_Q42Q1;Q45O3O3Q!s?+!w4&vO2S4AO3!vw-101Q4<g012@S4BQ49Q3rQ20Q4:Q1v!xZ$5Q2ZQ1GQ20O2S4C!s4&4:O2O9O4Q49Q2G!#De$f!sH$D!v~&47Q!xi%1wQ2dO3O1f0O3!u1$!sF2!#@y3FO2O2S4EO2S4FQ1w!sc+!#e,$f!#5:D2}!~t$tO4Q!#48+!#C2<!#]$$4GO2S4!#PJ&S4I!#DH/z!#5_8E!t|%!sg%JQ4I!#5_,dO2S4K!tm7tQ39!t4&L!td<G!s{%M!#@]$8!s}+cO2S4N!y_,2~Q3`!yW%!#6GB=!tC&OQ35Q2y!#6G/_!zH$@!sm$!#MK:!#9/%S4PQ4JQ30!tb+bO2S4Q!sO'{Q3?!{C$!{=&L!zp%f1Q21Q!~73Q22fK!{W%e!#hn-i2k3KazpB112kf1!yM34HQ3]!#3X$Rg013eS4SO3Q2>Q1G!#C$%4FO2S4T!#D,%!sc%2If0!sE'HO2S4UO2O1S4VQ4S!#DG&f0Q4Eg014ES4W!s1%5oS4X!s1%7MS4YQ1QQ10Q!$2?$IO2S4ZQ1ZO3!s>$Gg0184S4[Q4ZO1S4\Q1hO3S4]g018TS4^!sa$!#Ej$0O1Q4[!s]%O1!s?$0g0199!s9%Q4[f1!sI$f0O1!t-&0f!{u$g019V!s1$!#d9&ji2l1x!s1$lS4_Q4ZQ4\!}h'\O2Q1ZQ1!#Fv$GQ1hO2S4`O<f?O4Q4]Q4Yg01:9S4a!uN$>p,5junk!~4$b!$0~U!s%~!s%~!s%~!s%aZO1!s$~!s$~!s$kS4c!#n$$4[Q4bO1S4d!#?$&gO1S4eO1S4fO2S4gQ!|r+4a!|m$^g01:QS4hQ4bQ4d!{z'dO2Q4cQ4f!s7'fO2O<p,4J256O4S4iQ4gg01;3S4j!{|$Gp,2o1O2S4kO1S4l!#ok%4[Q4kO!s>$mQ!sQ/!|L$nO1S4o!sQ-n!sQ%p!sQ'<fMO2S4qO1!sK-qO1O2Q4j!uc&r!sA'dO2S4sg01;XS4tQ!#pn%!#Dq$jO1S4uO1S4vO1S4wO2S4xQ1^Q1bQ2CO2S4y!sm'w!#qm%bQ2BQ2C!s7$S4z!$4S&!s+%S4{!sV&!sd%|Q2@g01<@S4}!s[%f1O3pB0!sX$012aS4~Q!sM$!t6'!sx/12aS50Q!u+,9O1S51O2S52Q!ti+51!ti2!sH%3O2S54!tl055!t:&!t\%51!t\456!t\0!sk%7!t_18!t_&44O2S59!tW,44!vB3!sH$:!vB25;!tT044!tT5<!tT1:!v23=!tQ&2DO2S5>!tQ,2D!tQ,E!tF3?!tF02D!tF5@!tF0!sh0!sF$A!wR,!yM$5BO2S5C!wR-B!wR3!sH$D!tY3E!wO1B!tY5F!uy1D!tY3!$I611<dS5Hg01=DS5Ig01>0S5Jg01>\S5K!sI%?ES5L!s1&n!s_$vO2S5Mg01@WS5N!s9$YO2S5OO3Q!s\$Q!sW$Q5MQ!sE&XO2O3S5P!sE'!s<%SQ1T!}Z$5Q!s9'TO2S5RO3S5SO3O3g01A@S5TO2Q5HQ5IQ5J!t0:WO2S5UO3S5V!sH:VO2S5WO3S5X!tU1UO2S5YQ!tE%ZO3O3Q5TO2g01AlS5[Q5IO1!s<$1E!s2$g01BLS5\!si$\!v8%BjS5]!#|'$2Q!sA1CHS5^Q1Gf!{=$_f4Q!sP&O4S5`!s51aO4f1!sf/!s+'!sg$!|e$b!sX1c!s5/!s2/O4S5dg01CfS5e!#}G%1DDS5fg01DhS5g!s;'ESS5hg01F2S5iQ5ig01FRS5jg01G2S5kQ!sQ&Q5hQ!sG$Q!sB%VS5l!uY%HAS5m!vj$4Q41O1S5nO2S5og01HdS5pg01IKS5qQ!#AH&5rO4g01InS5sO7Q23Q5iO1Q5f!t:7Q!tQ9Q!tL$Q!tG+!$#J%5tQ5pQ5oO4Q!t&Fg01JNS5u!tFV!uD%bO2S5v!tA$!tW%@!$U&$2S5w!tQ&S5x!sqBw!sf$t!sV&!v/c!tg%!$?\1!s%A!#Y%02Q!#>fD!s$%S5yO2Q!xO$K2S5z!wW-5O2S5{!t\=!tA'5n!s}7|O2O3!x1I!v+B{g01KUS5}g01L<S5~!vB,2CO2S60Q13Q4v!~B$!t?3!y-Wv!v-%L_S61Q1GQ!s+%!v%,NO2S62O3S63g01MBS64!w}-vO2S65Q5tO3S66O3S67!td'!tE@67Q5}Q!uT%60Q1;!uD+O7O8O8S68O!s$$g01Me!so,jO2S69g01NGf0f2!#Vc$Q4S!#Z%$2Gg01O9f0f2O2Q4S!#Z+$O!#l[$bf!vQ$S6:i2m4__ffpB212mi2n8__varmap!s8$ni2o5__wit!s5$oi2p4__x1pB012pi2q4__x!#aI$qi2r4__x!#N%$ri2s4__x!$9]$s!tD$!s%+]f3Q1hO2Q1]f2f4O2!$QH+!s3$]f4f3O2!s1$Q5yQ1xf3Q!yo$2Q1^f4Q4z!sZ-Q1JQ1Jf5!wf&!#V{%f6O2S6<O2S6=!#=9$6=Q!$5r$!#=0-!s+812p!s+$q!s+$!$Gr$sf0fTfXfWQ1LfKfMfNp,3GLOp,4SPHIO9i2t7__arith!vJ$ti2u8__sat257!s8$ui2v!s8'8!s8$vi2w!s8'9!s8$wi2x!s8&60!s8$xi2y!s8'1!s8$yi2z!s8'2!s8$zi2{!s8'3!s8${i2|!s8'4!s8$|i2}!s8'5!s8$}i2~!s8'6!s8$~i305cstr!s}$30i31!s5$!tF$31i32!s5$!tg$32i334cstr!s4$3i342J!s@%4i353LW!s3%5O2O2S6>!#r$$!#Vd&Q4E!#Ve%1wO2O2O1S6?Q!#WI,4U!yA$!sX-!#[B-H!s{%@f0!sa%A!#WE1GQ4W!s+$X!s+$!#W60JO2S6B!#W6,Q4[Q6BO1S6C!#W1$6DQ!#W+>4_Q6BQ6!#`{&6C!#V9'4`O<f@O4Q6DQ4iQ4gQ4lQ4mQ4oQ!#L<-!zg$E!#L<-6EO1S6FO2Q4rQ4sQ4xQ4{Q4~Q50Q52Q55Q56Q58Q59Q5;Q5<Q5=Q5>Q5?Q5@Q5AQ5CQ5EQ5FQ!#DV-!#BW2VQ5Z!#AY%!sB4!#Cg'XQ!#CG$!sM&!#A{4!#@g/!wM$G!#A0+!#B$%3!#A:0bf3!#@y,!s2-O4O4Q!#@s%!#?&^@Q41O1O2S6HQ5pQ5r!#9wJ!#8uZ!#>2+!sSBtQ5pQ6H!#>_4!#7|$Q69Q6:!}3$m!s+$n!s+$!$IR$p!#6W$!#6O$Q!#6>-2!#6>%!#65&2!#6K&3O2S6I!#68-2!#68,3!#6874Q1NO2!|h&5O2S6!|0$K!#65%K!#65D!#6/1f0fUfVQ1LfLfM!#5}0!#5`$!#9D$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB213!#3b$!#4F$!#4[$3!s+$4p!#3z,L!#3z2MQ4G!#37$MQ4SO3g01PDS6N!sL06@Q4EO2S6OO1S6P!#4C$!sG%!#441I!vv$4MO2S6QQ3H!$[$&!sT&6O!s:$S6R!t-,6QO1S6S!#4]%1000g01P_Q6OO1f0O4Q6R!xT'\!tC+!#cK$S6T!sv$Q1]f1!}/%U!#Pm%6VQ1]f0f!{h$W!s^,2!s8%X!tV&Y!tm&6YQ6I!tL+Q@S6Z!t1%f1n20!#hL&12!s-%!#QX$j!#de$!tk&6V!xX$j!s+$lf0!v50J!wD%[Q6@f1O3S6!z,$6@Q6[O2Q2>!tk&KfIO2S6]!#oZ%!$IO'!$K,'Q2Hf0Q!$Jo$NQ1xfJQ1!$Jo'6^O!$Jo-mfNfLQ6^!$Jo'!{%$_!#ji1!sA%HO2S6`!$/L'6af:Q3Hg01Q`S6b!x'']!w3+JfL!$hi+]fIf!|$$!w&'L!t9%c!xn/6Z!uT%!#9p+6E!#9f-6F!#9^%d!#9^CEQ6F!#9^&F!#9^0DO4S6eQ6d!#9a>RO2S6fO1S6g!#9d,!s7$hO2S6i!#9g~Q!#Ty,R!#9K5!#9I1!#9?$bO4S6j!#8d_!#I5/!#OC'!yO&kQ!#I:$lQ!#I5$65Q5{O3S6mO3S6nQ5p!sf'lQ!#I>$!#QH4!#K~@!#8n/S6p!#85Z!#7F%2!#FX%q!|n&!~j$rO2S6sQ1JQ!s>+!uT$tO2S6uO2Q!~{'!#7E6Q1Lf\fZfAO!#DJ$!#76~!#76$!$Tl2!~C/Q3H!~D&MQ1xfI!~D/v!~D&S6w!~G%lfMfKQ6vO4S6x!~/&IO2S6y!~J8GO2S6zO3g01R;S6{!$XB+G!$c/0Q1Gf0f0fK!$bv/12h!#5V%ZQ6_Q6`f0!u?&GfJfH!~/'!~L$!#F8%f!{X$1!$[}']f3fP!#=5$SfQO2S6|Q1]fTf5!$uF-RfTO!$uF&6f!#8k'!#}i%t!$cp%r!$S>0qfpfo!$S>:U!#|d%6}!#}&26fTO!$tm+lfkfjfifhfgfffefdfc!st06<!sm%~faf`f_f3!$T]$f[OOfZQ21Q22fY!#z>$s!$oSC1!$l>%!$k#$!$$@&o!$6TE!#|8&eO2S70!$$J$!s8%jO2S7!$N02!v/6N!u>$7!s'$3!$$T&74O4S75Q!$Q643x!sH&6!$$h8NfO!sw%7O2S78O2S79Q74!$$n,mO2S7:!#~h84N!t+&;!t~<P!t,%!wE%7=Q4O!t$+lO2S7>!sz32z!sz&?!sM&gO2S7@Q3zO4S7AO4S7BO4S7C!$%=A4K!sn&D!$FL/!$+`%S7EO4S7FQ!$Pc43\!sH&G!tO&hO2S7HQ4PO4S7I!$%o=4Q!s`&JQ79Q4L!u`+kO2S7K!u`4~!sU&!$+L%ffO2S7MQ3_O4S7NO4S7OO!xH$PfU!zb&T!zb%n!zb212\!~>$4Q!}i/OfO!}i%R!}r$6|!}`,QfS!}`+RfR!}`2s!}`&q!}`1pfofn!}`;!}D&!yw3RfS!}]-!}[4fb!sq6R!~S&7Q!%$|$f3!}b%fZOOfY!v$&X!v$%r!}dSf0!tq3M!|c%O2S7Rfg!t^6M!sC%SO2S7T!#AD,f!#AD/h!#AD$7U!#ADCfQ6!$&~&6h!#AD0HO4Q7U!#AA>VO2S7V!#S|-7V!#y:$!#A8f!#@c%!#@a+^Q1Gf1O2S7W!#@[+!#>wE{!#?T&!#>r?S7X!#>c$f0f0O!wh%pS7Yf0f^O!#[n$!#=l~B2135!|8%M!#Ff-!w0%!x^$Z!#YX17ZO1S7[!xZ&\!xZC7ZQ7[!xZ&7[!xZ1IO4S7]Q7\!x]?WO2S7^O1S7_!x`-^O!wY$`!#Fuk!xf4!#FI,!#rK'7a!#FNB6p!#Up+!#D_IS7b!tR&6W!#Cu7S7cf0f_fafAO!#aM$!y%~!y%%!#zr$Q1^fMfOO2Q!wl;7_Q!wJk!wG3!|}Mg01RXS7d!}&M!$X:'G!},$3!},'ff0f_!},~!},0!w&%O!$}L$\fJf0f?O!$}T$[f0!tT&[!s+$]!s+$k!s8-k!s+1012kQ!#WD%R!#RP$!#eV%!$=n-V!#R;%!$=T'Q!#fN,6?!s^0!#f6,6A!s^2GQ!#Z2,6M!s^%!#Yu'6P!#Sy%!s4%Q!#Xs,!s:'O!s:$S7g!s7'S!#S},g01S?!#Y@+7g!|+&!#Y@'6T!#Zk%^!#Xh$!s]%S7hQ1^!#XO$!sO'X!t6&i!tM&7iQ1^f3f!#^E'g01SaS7j!#Y-CVi361npB0136!t^&7h!yM$VpB1136Q6\Q1^Q6[Q6@!#Xm'6]Q6af:Q4SQ!#W8-!u4'LfJ!#J[-!#Vj$!sL&c!vU/7j!sC&!#U~:6gQ!#UYug01TAS7kQ5Q!#Ud,RQ5Q!#UY%!#U[7!#UKbnQ5}Q!#T[U}!#T[,7l!#T[Y^Q6sQ6uO2!yb%!#d^-!#T,7Zf\!#T,~!#T,N4SQ6wO2Q6xQ!#SL3!#SB%TmfOQ!#_Y$!#gb'`!s9&S7m!ul$Q7m!$$JQ!s%@4e!$#D4!s$CS7nO2O2g01VSQ1HfkQ1OfPQ1xfK!#VS,7og01X2S7pfPQ7oO2S7qg01YR!#F9-!s?$O2O1S7rfGg01Zh!sT$!#@y2PO2S7s!#@y2sO1S7t!#@y%u!#@yCsQ7t!#@y&tO2S7v!#@|-FO4S7wQ7u!#@|>TO2S7xO1S7y!#@|,x!ug%z!~@o!#`v'7kQ5W!~>1!s/%W!s/'Y!~P$S7{!#a2'S7|!#a78d!#a#lt!#`o$7}!#`o,o!tP%}!sJ&7}Q6m!$,}L!#s+9!$2;Ho!$2;5!#sfE!$0`$!$0U-!z|&~O3S80!#4_&81!#sMP!s+$!$&n1^!#bG%1!#bG$8!#rj&3O2S83O2Q1JQ82Q6r!#Q]$!#s{&!s@$]f3f4!s>%!~u%xf2!t|-84!#s?3!$&<:^f_!#bv$CfUO!$#v$!#5o~B2135S85g01\RQ4ag01]=S86Q7oO1S87Q7sO2!$LH$]]S88Q1b!#33$89!}[$!$Lr4Q4hQ87Q89g01^:!vx$!~S%GQ86Q1Gf!#>P$l!sT$GQ!sy$!#Nz$012lg01^_Q7oQ7o!~i'oO2O<!~|&7vO<Q!~d;7yQ!~B'g01_L!wO&Q!wO/:O2g01_nS8;!x1$^Q1bQ8:!#Wr&!t]%!s7$S8<Q8:O3!xZ+8:!$wR$!sO&<Q1bO!$0n$!s[%1xfR!t9/=O2!v6$!#3t\p-0!s%%Q!#3}4!#3w+UQ!$F$&`H!s-%a!#fW$M!tY&Q5WO3S8>!#n<0!sl9Q8>!#4e,SO3!$%;G!s+/!$%2%4Q5cO4f2!$%$,1!sO;`O4S8?!$CC0!#5_Ag01aR!#4UMg01b6S8@!sB7f6O6!#AVC7dQ!$=u/@Q3l!xV%AQ7~!$9c,!#5~:!tJ:7O6S8B!tMHv!$:o+!$>Rat!sv$!$+MK!$,QD43O2S8C!$,Lf!vF:8O6S8D!tZA8AQ5pQ8C!#9a47l!$>;$!#8rTi374__p1pB0137i384__p2!s4$8i394__p3!s4$9!}d98;Q1\f4!#3<$f0!$<t$!#3+,E!#3h%f5!sI,bO3S8F!#9E$!s:$2Q1h!#|t$4!$-q&f9Q1]f6!%jK&^f4!#pY+!#cM9!#9g5pB1137!s+$8!s+$9f0!#:v%^!#:k%xf^!t~/!$Ii$!#67&GO2f^f]Q4[!#B_%cO2S8HO1S8If;f<fBfTfUO;p!#:f+!#:`Si3:!$<N&7pB213:i3;4z!$>N%3;i3<4H!s4'<p!#J#H4Q8!$sz$<Q7rO2O;!#J7&EQ1>O1S8JO1S8Kg01bZS8L!#Gm$7rQ1W!#k[$8Jg01c_S8MQ7qO!$zz%!%2q&!#g$4LO2O2S8NO2S8OQ2OQ2RQ!%M@%!%h{1!s%$4vO1S8PO1S8!$KQ'S8RO1S8SQ!%Mj$8SO2O3S8TO2S8UO2S8VQ1<!u<'<O1S8WQ1=Q8JQ8WQ!u8%mf0!u7+1<Q2_Q2gQ1;g01e6S8X!s1&_S8YQ2gg01f=S8Zf0O1O4O3S8[O2S8\Q24i3=2bs!#xq$l00021113=!#yd%<g01g=S8]Q7pfRQ1xfM!yV,O2S8^O1S8_O2S8!$,T+8a!%5z28NQ8U!#<L$aQ2>Q8K!u;&l!v}5Q1xfL!zc/b!t8%!zK$d!ui%8KQ1QQ8Kf0!v''!sn,7SQ1M!%$E$8e!sa%f!s\$S8g!tq&Yg01hUS8hQ10!tZ/8dO3!tg58NQ8eO2S8iO2S8jO3Q1WQ1WQ8h!uZ$0Q8K!#Yl%8k!sd'O2S8lQ8lQ8dQ8j!zZ&8k!#Wi%8lO2!se$G!vD+O1S8mQ8mQ8cQ8i!$p~&<!sW'mO2S8n!#Ng2QO2S8o!#Ng18oO1S8p!#Ng$8q!#NgB8oQ8p!t>&8pO!#hb/GO4Q8q!#Na>!zj$r!#n>-8r!#n>l1!#d85a!#d8H!#MT%3!#MF,!#>/$tQ!#K4$sO3O3Q7d!sP'7!#K\%!xY%t!#M_+!#i+F8u!#8r&!wL$!#KA$0!#KA%v!{>,1!{>/w!#8;$J!yz$vQ6tO2!tL$!#eY&!#8/$S8xf0f]Q1LO!$LG$!#YP~!#YP$8O8!y#$0Q1WO2O8!#5y$Q8MQ7pfQQ8bO2S8y!u;%z!$+l&8KQ8z!|X,j!}%$!#dq$8K!sh,!#37${O2!}z'!#5-+f0Q8\Q24!#49:Q!#44$SQ1xfN!#44-!tX%|!~;'!#4'%8_!#6A%8WQ3UQ!sF+gQ2ZQ8WQ8`!#=$$!s1$Q8`O3e!#6C'Q8X!s+$YQ2gQ8ZQ8{!#65&}g01i2!u=$!un&W!tl'}O2!sm&8gf0!#OU%[!#57,K!sz$OO2!#5c&2\!#5p'6!v'2!vh,V!#5I%!v9C!wX'~O3e!%1>%8OQ!%]:'8TO3S90O3S91g01jV!sD$R!s>$!tL'g01l6!tE%91Q1W!tY$[pB013=S92O5S93Q!t/%!t|%!s5$Q8W!%Dp+n!$&d<!s+%{!$&j&!$$u%iO2S9!$'B'!$-i&7!%S+'95!%/z-!$&e&Q7RO2S96Q9!#>>$!$+h17JQ!$,Y:!$-`$9!&+I$98!$&w$7KQ7NO4O4S99!$+x87;Q35Q4OO4S9:Q37Q7A!$+&476Q96Q4PO4Q!$14+!uO'3?!uG&;Q70Q3!%D<$9<O4O4fTQ4;Q22fS!$$U$m!%=pD!s%/!%=|=!s2$8R!#b,,9=O1S9>!#bC19?O!#bV29@!%={%9@O2O3S9Ag01m[g01nGQ4S!%_C,QO1S9B!%=v+!ss$!sY$C!sL&!%`+-9=!sD'DQ8TO5S9E!%G|/!wH5!w7%!w%&?Q8`Q3z!%3:&!v_+!xX&!#f'1}O1S9F!uL+2S9G!w-7O7S9HQ!%=l-9AO2S9!#nB%!%=l'4;O2Q9I!%=l29A!%=l@!uX$O4O2S9JO!%=l,!s^$9J!$bf$o3Q1H!t_'fm!}y&7TQ90!#?Y$92!#5&%3SQ3Kg020[S9KQ1?O2Q3OQ!s1$g021Dg021m!w4$<Q9Cf0Q7PO5fU!sx&4;Q4AO3!$2^+O5fnO4!#ZR&!%?;%9HO2S9Lf0g022]Q9LO1O;!#G;+7TQ8UO2S9!#Cn$!%lj&!#Bb'!#:h%2S9N!#DE'9O!#DE27S!#5`&9O!#AZ&!%Ry+8fQ8!%Ry$!#6@0!~z$!#6@+!sk'!%R4&9M!s]&!%Gu$!v_&S9PQ2bQ7T!#5J01<Q9PQ8!%Rd0o!z&'!$8d3!$81-7GQ8|!~K$!zH%7!~z$QO4fUQ!y|%!$6]2!%RdB@!}u1!s;$!}`5R!}`5S!}`'!#Je$9T!%R\/!%in'1fQ!sd$2O3Q!}3%4S9U!}30!uc0!$>A,76Q7!%d12Q9!%e5&!#7%$:Q7B!%>N$!u|&!}I3@Q!}A1V!$9z8!}>1TO2S9W!}>29GO2Q9W!}>4T!}>BU!}>+X!}>0TO1Q9X!%R9W_Q7M!#:n$!$=&+tQ98!v7&S9Y!vd-!#:51!#DE&O!$@g%9ZO2S9[O2S9\Q3V!$An,nO2S9]!we1D!#;&;QO!%DN%Q7E!w`&IO4S9!%`DD!$Du%S9_Q35Q9;!%C5-!$C|'!#Bf$T!u0$!#Bf0S9`O2Q4LO!%CX57;Q9\!$C8$7>Q7A!v<%aO4fVQ!xy%U!xy%o!%Ry;73!#5c$9N!%`D078!#4<%bQ!#4<69Z!#4<'c!#4<+d!#4<37!#4<'!%7T$!sB2!si&e!#4O'9eQ9e!#4O68!#4O07!#4O1b!s]&!uK&8!#4O%fQ2bQ78!#4O4fQ9e!#4O/p!x'6!y~29!%fd'!$It39!uB'!#BA'g!wv$9]Q!y8'!w]@!#4uN!#@84!s+'!#?{0h!#5'4!%`t49!%`t&9!%`t$9!%`t0!%`A'1fQ9!%`d0!%a#-!t:$2O3!#5V%l!#5V;!}p89cO2Q!vO9S9mfV!#?n6!&DO+9!}~$o!{S9!#5N0kO2S9p!#5N2VO2Q9p!#5N3!%`aA!u[$!#5N$q!#5N/kO1Q9q!#5NWzQ7@!#5N%!#HJ'tQ7=!#5N'r!v\-;Q3U!zN<7<!zN3s!#5P,oO2S9t!w_1!%`i&7QO2!#4S$!#5r'76Q94!#40%S9u!#5GD!#7c$S9vQ35Q7L!#5G/J!#5G/UQ1xfP!#5G2wO2Q4O!#5G7D!#8<8P!#7F$S9x!#7I3O4S9yO4fWQ!y;%V!y;%p!#5h;9[!#5h%c!%ac,pQ!zH$!y~9!%acB!~-54!sJ4!s>48P!}]/z!s3/!&MU3!s$3S9|!~5'|!~5%}Q40g024!%b#&!#Jz/{!~701b!sA-z!sA,!%b&'!uC/8!%2$/S9~!%b;%9~!tF$:0O4S:1!~n&!va$!%b;%24oS:2Q1;Q9`!x<'bO2S:3O3S:4Q2<Q21!%ar1:5!~DG}O2S:6!~D3oO2Q:6!~D4}!~DA!u1$!~D$:7!~D0}O1Q:7O3dQ!%am7!|i0!}l1!#902x!}`,!}[&9tQ!|t'!zx%!%b,$!zw<!%b$&!vm'g025\!%ao'9o!%b0+:0!%b0,9oQ!%a}5:5Q4BQ:4Q9nQ2;Q20!%ax%:0!#cW%2;O2Q4CO9O4Q:4Q2GQ!%ac'!tO&wQ:3O3!%a^0!sA%!~S%WQ8=O2O1!sM,!$b],!#3^;!s+$4OQ7!%o\%!#4o+!$_r<S!~s$:8!#5^'!#XF-9v!s^4!#3U&S!$X{$S:9!#6E,!t;::8!#6i0!#6f,rO2S:!$`$97H!#5{$:!y$'6}O2Q7G!sc+qO2S:!#5N,7>Q9;O!%aVF94!t%&=Q35Q76!#6~-!#86'!wQ%X!ud$!#6~1:>O2Q7!#EG7!u5,!#:G$S:?!v-0:9!#6~$?!u=+pO2S:@!u=';Q7KQ7EO!%b1&ZQ!%b1'!~N5!$fq:i3>2KzpB113>!%b0'!yw/VQ8:!yw+S:!%1+$!#ln&!$,x+1b!#E3%:3O2S:BO3S:CdS:DQ:C!&#\%:B!#hP%2GQ2!#bM'!t3$YQ1xfT!vY1O2f0O2S:E!%2F-1!$16$6!sm3!w,$!#5J$F!$HA%!#if$!$}$'J!$}$%:G!$~\'1Gf2f1O3S:H!#p/%:I!s>&1f0O3S:J!sd,!$}-$:K!$K+$:L!#o`%:L!sX&3f2O3S:M!$K2&26A!$K/Dp!$K&-:Ip!$K&,!%ej'!v@%ZQ1xfU!v@3S:N!%=p%S:O!wP&!s9$O3S:P!ya$\!wg'!ss&f0O1!vJ%3S:Q!sC%g026aS:R!sK%f1O2Q7n!sK+S!v;'T!t0'!sO'0!sO1U!t931!t9-V!vO'V!sl32!sl1W!v`+7Af0O1f1n211!v^$1!v^,i3?1w!v]$?Q1<Q:T!vT$?f0Q7pf\Q1xfW!vK/S:X!x-%Y!tL2Q:X!tM1Z!zl&1`f]Q1xfX!sm,S:[O2S:\Q1GQ8!&R?$hf0!sw'\!sg&]eQ1_f\Q!sS%^fRQ:[!#uo2]O2S:_!#uo1:_O1S:`!#uo$:a!#uoB:_Q:`!}?&:`O!#uo/SO4S:bQ:a!#ur>aO2S:cO1S:d!#uu+!s7%eO2S:f!#u{@g028fS:g!#Pc&pfgQ1xfb!vN/h!wB%i!%\S$:j!t6&:iO2Q57!s4'R!si,iQ1xfd!{M02S:k!sf$!$,G0S:l!#wMFg029WS:m!t1,nQ1xfi!t13n!tq&og02:8S:p!w^&53!$<$$1S:q!{E07pfoQ1xfj!sp3r!#;D%53g02:QS:sQ:r!u7&Q:R!s3'S:tO!&rt'S:ug02:nS:v!sF%Q2Zg02;Ug02<;O2Q54eS:wO3S:x!$O5+:tO2S:yQ1^Q:t!t0&S:zQ2Ag02<aS:{!tz,pQ1xfk!tz3|!tY&}eS:~Q:}!$2q51!$JY<7{!$Uq5S;0!$<_8_!$<M8!%>|8^Q1Gf5O2S;1f5!s]-5!%Y%/;2O4!%,Kr6O2!$KR$;!#}2,6HO3S;4!$KU-;3Q66!#|t'S;5!$98Z!$<=B!%?4$k!t7+6!$:K\D!$o3F!%@G'S;7!%Sdb!sw$8s!sw+8!$;YAs!v~$!ub'O7S;9!$;OZ@4__x5pB013@!s+$7!s+$8!{I9!$Mf'3!$%K$;:!#Ft%4O2S;;O2S;<Q1JQ;:Q6tO2S;=O2Q1\f6Q!%BX$\f8!%Bk$6!{t$!}Y$f3Q1xf4!#5f,;>O2S;?Q1^Q;>!$;S$!$;DQ@!$;J-!$;D'pO2S;!%gm%fmO2S;AfoQ1LflfmfpfTfdffO!v\%t!tj&oQ1xfl!tj/!%iL%;Bf!&~-$;Cei3A2H!$&f$Ai3B2H!$&x$B!#~x$p!$'nb!t`$!%C]E!%14%Q:^!#<Q$;D!&$b&_!#=:$Y!u>/EO2S;FQ1!%?H;J!$@D$2Q1mf}f^!#>l$Z!si/GO4S;HQ1nQ1GfZO2S;I!%3p7XO2S;J!#Es'?!#Es,!tG8Q1b!tH+|f]f[Q;E!%@L'YO2S;K!t68WO2S;LO3!$6R+!$6J$!$9L-;!&/B$;M!{/%!#Nv+Z!zP$8eO2S;NQ!$6c4_O2S;O!#?r1;OO1S;P!#?r$;Q!#?rB;OQ;P!#?r%;P!#?r0UO4Q;Q!#?o88H!$6Y'8I!$6TC:gQ!#>I%!#;G&k!#?-:kQ1xff!#;51;R!#?-5!$7RG:mQ!#;r%Q!#>E4qQ;B!t-%S!#>9'Q:sQ;S!#>4,!s3&S;T!#>4+Q:v!s>%Q:wO3!#=n+;T!}A&T!sg'2AQ!#=c-rQ1xfm!uT3U!t0&VeQ;VQ8uQ8xf0!~f$!$6X&!u0'!$?s0n!{a/W!#4n$!yY1n!yY+O3e!}M$Ap!~g~!~g:8!u5$!#R|&;MO!%0M&;N!#_=$>Q!#W_6Q1xf[!uY/X!vO%!sS$pQ1Hf}!#XzD!#dZ&fsO2S;Y!#Y+$!s8%x!#Wv=!v`+\!wk'Z!#Y35!#Vk+t!#U_$;[!#YD;\f]!so%\!#rO&;]O2!#w30{O2S;^!#Vj8:<!t1&_!tz<^!s}%`!s,%aQ:=!t$+zO2S;b!#Wf3:!v-/uO2S;cQ9vO4S;d!#YYE:!se%S;e!%9r/!#]2%S;f!#Yj-!vJ,]!sE&g!#Y{/a!vC$!x]/hO2O1S;iO2Q:?!#Y~?:!#Y~%;j!v:0;\O2S;kO2Q:;!u\+yO2S;l!v$4>!sh&m!sM&tO2S;nQ9_!#ZD'c!&nC%b!#Z'$|!%780012g!#843!xj&Q;X!y^%S;o!y&0[!s=%!#82%p!#825`O2S;q!#822qO1S;r!#82%s!#82CqQ;r!#82&r!#820VO4Q;s!#P{>dO2S;t!$Go-;tO1!#8AF!#5L'jQ1xfe!#5L2u!#8_-;u!#8_:lQ1xfg!sc3v!#8_]!#7x%!#8_+;U!#8M0U!#8M-!#7C&w!#8M1U!#8M5!&3M%;w!sZ&x!#8P4sQ!#7P$S;y!sK&zeQ;z!#FL%!$Js[!$Jj080Q5t!$Je1!$K41{!sH'!$JpQ!tw&!#:-%!{G'1xf0!wi,f!wm$!{P00!s:&!$Je4f0fqfp!#;/2!t#-o!~r/{fp!t&4o!s:&!#;,~!#;,Uo!#;,+p!#;,4!~y+h!#8f$!#:u-~!#:uD9_Q;n!#7c$!#4{+!#:d<!#9q%!%h&$!#:d2;j!#|3>!#<|-]!wQ/}!u,%!#l_4|O2S;!&w&0;e!ti<_!sm+;fO4Q!#;E'!#8m&fv!#8N%S<0!#:2E!#=y%S<1!#:20!%M=%<2!#:2-!#=E'!#9y$bQ!uK$1S<3!#9&%!#9j4!#<m2!v9+!#<l%<!$wF$:=O4Q;bQ!#<6$O4fd!#94%c!#94$}!#944f~f}f|f{fzfyfxQ;kQ;ifuftfsfr!%V<$fnfmflQ;Z!%J}4!%UF%^f]Q;h!'Kl-!#9G+:c!#9=-:e!#95$<5!#c5CcQ:e!#c5&e!#950WO4S<6Q<5!#98>eO2S<7O1S<8!#9;+<!&14$<9!#9>D!#It%S<:!#6f&R!#8{:mQ1xfh!#8{1<;!#8{5S<<!#8~K!#8Q%<=!#9%,y!#9%0y!#9%-!#8$%<>!#a^,<?Q:v!sA%Q:wO3S<@!#9/+<>O2S<AQ1^Q<>!sp&S<B!#922tQ;{!sA%C!t0&DeS<EQ<D!#95E!%vRs!%Be&S<FQ6pO7S<G!#\b'<G!#[@H!#9D&!%$t&0O2S<HQ6WO!%%1,!y>$IQ6U!%7M6f0fsftfjO!%GZ%!s],sO2Q1]fsfrO2O2!#8e~!#8e?Q!|-;<8Q!{dD<:Q!zfJ<=Q<?Q<@Q<BQ!y%%7bQ7cf0fpfsfi!v=,]frfo!v-~!v-~!v-`!#j=?UQ!%5A:!%#152!#j=2!#i^;f1Q!#i`jlQ;4O3S<JQ5}Q6n!${CaB!}h$!&&O}!%C_'!sSAo!&&O:!u/;!#G-A80!%r,/!&<B$!#hST!#hK/!#hB:6qQ;;O2Q6sO!#gx&U!#4e-5O2S<KQ1]f5!#h'-Q1bQ8E!#Lg$8E!%75$!#grX!#gl'qO2S<LfsftQ1LfpfqfXfhfjO!&9\$!#5i+Q1xfp!#CI,<M!tU%<Mfo!#5z~!#5z~!#5z`1!%W8@!%-#V{!%,t/S<N!#;[+N!zHC!ys$]f0!&Ag'1!s0$!y%/f0fpfg!#ME+]fo!sJ$!x&~!x&~!x&~!x&:!#3^8<F!xDH!#@>$kO2!#u>+<O!xN,O!xNH\Q<H!xT&k!~u'<I!x\&kO2!x^4rff!x^,\Q<LQ1]fq!sR&!xf~!xfAf!#Qg$!%q;&]Q1xf_!#HH-Q1]fbQ1xf`!s<3cf_O!%X`+Q1xfa!#V;,cO!%3V&`Q:h!#Gg&fUf5f4f3!#^_2gO2S<P!#^_1<PO1S<Q!#LP%R!#LPB<PQ<Q!#LP%<Q!#LP0]O4Q<R!#LM>kO2S<S!#^_-<S!#^_H!#\w&!#LD%S!#LD$<A!#]kV!#JC'xQ1xfs!#Lq0!#^-1!sR+yQ1xft!#ME2T!#LI/<T!#LI,!s3&S<U!#^L0!s>$!#^L1<UO2Q1^Q<!#_5'!#L=1zQ1xfu!tL3V!t0&WeQ<W!#<_%!#LFT;8!}M+!%khJ!#=s&]f0Q8w!&0c9f0fwfufG!#Gv-tfvO2ei3C2H!|&%Cp!}D~!}D9Q1]fdfb!%r<4hO2S<X!|-3XO1S<Y!|-&Z!|-DXQ<Y!|-'Y!|-1^O4S<[Q<Z!|1?lO2S<\O1S<]!|4-\!#?k$^!|7F!#T0&!%r{&;U!#UX1!#Rp'`O2S<a!#U@0b!|SK!{E+c!|;,<V!{u1V!{u/!zk'd!#U@-e!{x$V!#U@+f!{{-d!{{&d!#U='g!{~3{Q1xfv!}x6S<heS<iQ<hQ1!#L57!%f?1W!%f?>!#L2-8?!$7I2b!#K|E!#AT\!#hs$C!%KX-!}e1!%Ia^!%h%%!&=l'!#io&8CO3!t=9!%Z1b]f0!#II$!#38&Q1^Q;=Q;<O2!&HK'!#IN@f0fxQ1LfvfzfGf_!%YI&Q1]fyfuO2ei3D2H5!~K$Dp!#3k2!#3e~B!%xx0bfdO2S<jQ!~S;<]Q!~1D<_Q!}KJ<cQ<eQ<fQ<gQ!{`NO!{`+S<k!sM&<k!%Ur=!&W}8aO4!#Tla5t!zK$H!#T^J!t1V!$<&%!t15!}?B7d!$=7+!}%F!}@WH!$>D/!thI!&Zs%{!thL;!#35`!#YH%o!v]V!#Vf+8!%TfZ!{501^f1!%f#$^Q84!&j=$Q!%S_$8E!#BM'1]f5!#V@&f6f3!#Gq'!$?F$1JQ1Jf6!$@\$<l!#pt%7!#HJ$JQ<lQ6J!s3%!t%$5f6O!&8_8!#4bFzQ1LfxfvfEfFfGfHf_!#Vs+!t,$ufw!#w9&!#4e~!#4e?O6i3E2H!%XN$Ei3F2H!%Xh$F!s+$!+$]$!&oL$!$g1$3O_Q;]!%@x7!#tg,[!vd$!$1B$!sR,!s+$]i3G2E!u7$3G!s+$>!sD,!s29013>Q!$_k%!&&h$Q!$_%::E!&'0-!$^W1:F!&&v%!yh%!$^D&:G!sz&pQ:H!+Q;'<m!s7$JO!$a6'K!sM$S<n!yj&<n!sH$M!sY'g02>DS<o!&\1Q<!+53$!&\1%Q:O!s|$PO1Q1<Q1\!s4$QO1!s-$S!tm,p!s7$U!s?&VO1S<q!tg'q!s:$W!tg/e!$[|<p!$[w'<!{0$3?Q:Y!sh$ZO1!w&'\!s+$pQ8FO!x}%hf0!sJ$]O1eQ!$Zp&!$YU::dQ!$Y0BQ:jQ!$WdHQ:oQ:uQ:xQ:zQ!$TP,!#bl6GQ!$T$?!#:s/6!$Sn/6O2f6!&kg0!$TNA;1!sW/!sc3!#st}mQ1GQ3hO2S<!%f8'8D!#<@Cg02@M!#8cUr!%iA06!#9{C!$U\[!%gn89O6Q!$UG^!s|9:O6Q!$U2/!$Sl&!#jC\i3H4__x6!s4$Hp!$Sv-B!%h=<!#4L'<Kf6!#:&'6Q1bO3Q2?!#Gl+6=Q1JQ6;Q8!#N3$1\f:Q1]!%gm$!s6%<!s6%!$tM$!$RB$5Q1xf6!#i`-!%xm$Q<s!#;P$!#;7Xp!#kC+Hp!%ha6;@Q;AQ;xQ;w!$T5-2fE!$T9%!#8=$tQ;C!$3m~!$3m@2O6Q:pQ;DO1!&kf&JQ;F!$pS$<tQ!&kh:f0Q;HQ!$Ro3!$Re'gf?Q3H!&:a+<t!#9i'!#\e%_f^Q;GO2S<u!$e2%!xW&!sI+!tU%3!#:-'2JQ!sR%2!&>9,Q<o!t~'f0!&5D2;KQ;LO3Q!&a4E[!&a4;;IQ;J!&a4,ZfX!$s?'[fY!&A6&f\!st$!&a4/`!#Bv$cfaO2S<v!#Z6$!&a4+<j!{R'fc!#CX+pQ1Hp+01E!&VO$p+01C!&VR/p+01Bp+01Ap+01@!&V[:!$|0&!$3b16fd!s?%f5f4!$3%+fwfv!$3#$Q6~!$3$%3!$3&$fkOOfj!&VA%iO1Q24p+01D!&VDR!uQ,@!$:2EvQ;c!$:2%b!$78,a!$9h4_!$M=;^!$8_$S<w!%#[D;`!%#[;}!s],!s+$<1!$9w;`O!$9w&<2O4Q!$:X'!$8k&fw!$8['!$9tD!$=&%35Q;m!$9`/j!$9`/cQ8G!$xW$Q:=!$9]7!$;w0<!%ei$!$;h&!$;P$O4fe!xQ&d!$9L$~!xN2!&^n8_f_!{K%b!{T$<v!#7U'fa!#l+,bfb!{H5D!{H,B!{H4!{C%f~!{E;d!{E9bfc!{E-!{C4fr!sq6b!sX&!$;\$3!{Z%fjOOfi!v1&h!{\+C!{\S!%Hq-<4!yz&Q<3!z8-|!s<'!#f,1bO2S<x!#f,2xO1S<y!#f,%z!#f,CxQ<y!#f,&yO!#f,/XO4Q<z!#f&>fO2S<{!#o5/{!#o5Iv!#o5/v!#ey1!$vh%!$N2Yy!#o&1<C!#em0C!#em&<`!#nY1C!#nY-<aQ1^Q<`!#nQ9uQ<!&cL$<!$uw%<}eQ<}Q7XQ7Yf0fr!&UM&Q1]fqfq!#|f~!#|fB!}@$]!yY/8H!yO/8I!yG&~!%v$CHQ8I!yG&8I!yG1YO4S=0Q<~!yJ9<PO1S=!yC'<QO2S=!yAF!$B1%S=3!s`';!yD%:y!y4/S=4!#l%K!#lo%=5!y:-|!y:1|!#l%-!xO&=6!#l%,=7!yH$|!#l%'=8!#l%+=6!#Dr$=6!#l%&=9!yV3vQ1xfq!#l%6=:eS=;Q=:!$<F'sfufE!#sN0r!yf'Fp!yl3!#fa~!#fa1]f_O2Q!xc;=1Q!xPD=3Q!x$J=5Q=7Q=8Q=9Q!v=&eQ7ff0fs!|y,QQ1Gfrfr!#\8&!v<~!v<A!&_m'Zf0fO!&_m>!#[=Nn0112g01!%D&$!st'!sJ&gOBOBi3I3sfE!s=$IOB!s-1i3J2R!#_C$Ji3K2R!u}$3K!t[,!&aJB!tO9!sJ&!tO$!t@1!t$%i3L3Rsp!s9$!+_w$!#>k$]!s+$^!s+$_!s+$`!s+$!+bn$!+XL$!+c-$d!s+$!+fD$!+bG~!+bG~!+bGCi3M2I!#Rw$!sn%Xf0O!u^%Xo").
Qed.
  Lemma L_988 : forall m (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x23 x24 x25 x26 x28 x30 x31 : word) (fc : fcsr0) K
      (ws : list word) (big : list Z) (lo a r rp z zm e : Z),
    midw K m fc 0%Z ->
    u32arr asegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    length big = 128%nat -> (forall i, (lo <= i < zm)%Z -> znth big i = wval ws i) ->
    (forall i, (zm <= i)%Z -> znth big i = 0%Z) ->
    (0 <= lo <= a)%Z -> (lo <= r)%Z -> (a <= zm)%Z -> (0 <= z <= zm)%Z -> (zm <= 128)%Z -> (r < zm)%Z -> (r = 0 \/ r = 122)%Z -> rp = (bv_unsigned sp + -1056 + 4 * r)%Z ->
    (forall i, (0 <= znth big i < 1000000000)%Z) ->
    (-2^20 <= e < 2^20)%Z ->
    prov_R (K_p1 K) (K_prefix K) (K_pl K) r big a z e ->
    ffp_H o0 w fl t (K_p1 K) (K_prefix K) (K_pl K) big a r z e = Some (o1, ret) ->
    evt asegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 (K_p1 K)) x19 (Z_to_bv 64 (Z.lor t 32)) (Z_to_bv 64 e) (Z_to_bv 64 rp)
               x23 x24 x25 x26 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) x28 (Z_to_bv 64 t) x30 x31)
          (K_Ft K) (Z_to_bv 64 0xbdaac) fc None m (seg_rom asegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_fmt_fp_t988 ()) [] "#%~:p%1p%2p%3p%4p%5p%6p'2p'3g0027S10g002ZS11g0038S12Q!s%1g003]S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g004BS1;Q10Q11Q15!s\%<O1pB1000Q1:!s%\g0065g02A1g007SS1=Q1:O1Q1=g0083S1>O1Q1>!s%5g02BSf9fOf:g00DOS1?O4g00;Ig009lS1@fPg00<cS1Ag00=@S1BQ19p,2spO2S1Cg00=jS1D!v855PS1EQ16O1!s$/S1FO2S1Gf9!t6$>HS1Hg0000S1Ig00>bS1JQ1:f:O2g00?BS1KQ!s%~!s%~!s%~!s%~!s%3g00?aS1L!x&%MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1S!xS,T!xd1!s$GS1U!s/'VO1!s$~!s$vS1WO3Q1HQ1IQ1JQ1>f:O2Q!s;%>g00@@S1Xg00@[S1Yf;f0!{D$A7S1Zf0f6O2O2!sd$>g00ASS1[f=f1!sJ$Bof>f1O2O3!#3+$i201ipB1120!}x$Yf7f0!sd'Q1[!sT%Q1?!sW'!sR'XQ1YQ1?f<O2Q1Yf<f;!tD%Yf=f;!s/'9O2!sP,!s<&;f:!sP';g00DmS1\!~C$8O1S1]O1S1^O2Q1Zf!t'$g01_nS1_!t`%f@!tY$!s3,!sa%E!s+'!s%%!#6?%`O1S1a!vr,bO3!uP'f@Q1AQ1Gg00L@S1c!so$4O1S1dfAO2O2!w0$!u2+Q1[fFf0O2S1e!tj$Q1e!tJ'!s%;E!s+-!tk+!tz22!u-12Q1`O1!s$Z2O2!wb/g02D:g00TCS1f!tz'!v7&g!u2-E!s?/hO1S1iO1S1jO1S1kO2S1lO1f?!wW&Q1lO2O2g02DWg02F@S1mfIO1g02G`S1n!s2&IDS1ofIO1fDfGfEfBf@O8!w?$;g00hKS1pQ1=Q!#9<%O2S1qO1S1rg02JdS1sp,2o0p,1wp,2flp,1tQ1mfJO1Q1n!s,%ofJO1fHfFfEfCfAO<g00FnS1tQ1qg00iWS1u!t1-p,2o1p,3retO4O2S1vO3g00Rd!#9o$1!xW-C!xN&CQ1fQ!vH&!zX$wO2S1xO2O2S1yeQ1yQ1Xg02LCS1zfbg02MjS1{fLO!|>$Xg02OKS1|g00M:S1}fMO1!t7&!#=F$!w2$~O1S20g02:8S21!}+'BQ1~!}<%\Q1iO1O3O1S2!zy%:g02PbS23g02QLS24fNO1!}Z$23p,1Ff1O2S25!~>,11k!y-$1!tc%RlS26Q1@fb!{h$CQ!#<Z3!y&$5!yt3S27g01<dS28g02TIS29g02UeS2:g00KZS2;Q19Q1?O2S2<O1S2=Q28Q!sL$WAS2>Q1Vg02X]S2?!vC&!sE$Q2:Q!sa$p,1wO2O1S2@!s@5tO2S2AO1S2B!sC'>Q1Sg02Z?S2C!sw:2fl!sx%D!sA2!}r1E!}c4!}o22!s2:!|D%2EO1S2F!vI'S2GO1!s$B!tc$H!tc2g02[`S2I!uC%O1!sE5]AS2J!sE:Q1o!s_=^bS2KO2O1g01AlS2LQ29O1O3S2MO3!s$64Q1XQ!y=>!vM'!uq%NO1S2O!uU/S2P!xk+`GQ!x~%Q!x$-Ng02acS2R!x$'!t`'!tK=!wB-!t;3S!t$-Tg02cDS2T!t$4!s~@!uH+F!wo1S2U!t'-Ug02dfS2V!t'8g02fHS2WfbQ2Kp,3fl0p,2j1p,2j2p,4lbfwp,1Bg02gfS2Xp,2o0O1p,5junk0O9!~|$!#48'n!#3R&Y!s2&Q1\!w8&Y!#<0$!sT/o!sT-o!sT'!z`$!sQ3!yx'Q1Z!s2&Q!#5-$!sI$HQ1>Q!y|%!vC$!#<O42!s%4!#:_'4O1S2ZO1S2[!ve0!s$0S2\!uS+O3!u9-m!tf,!s2%!#9e%!s$9g008QS2]Q1@fcO2fBQ1zfdQ1{fN!sl%XQ!sC%e!#76&iDS2^g02j_S2_p,2m0fe!tO$g02lES2`Q1@!s=/!yC&e!#6#9!ui%hO1S2aO1S2b!yN1cg02m`S2!ta$!zo%!y;&oKS2e!t$$g00L]S2f!t,$\!vv7!{Y+!vt$g!vl7hO2S2iQ1G!t-&30dS2j!t-&32AS2k!~p433aS2l!#33$!~k,mO4Q!s`&Q2l!s[+p,6canary!sT1nO4!wT,!x5$|Q1}fQO!#;-%20Q!#:R&Q23Q24fR!#:H&5!#D|/1!w2,fQ27!tF'=!}/-VQ2?fPO!#83,!#8s'!#8_/Q2C!sM1!#8H'!#6l2Q2I!sP%!#6H42J!s@;1o!s@,!#68CfQ!#5\&Q!#5R0Q2R!ts'!#5M8fQ!#5%0Q2T!sW4!sU1!#4S/Q2V!sU:Wff!#4I@Q!#4DEP!#4D,PO1Q!#4<8!sL,!s2$!#4<>P!#4<,P!#4<8!s=$AQ!#3@$P!#3@5P!#3@,P!#3@A!~v&gO2S2o!zF%f0Q2o!vA$^Q!~z'h!~c&!~u,h!~u/hQ2cQ!~<%R!~<+Q!~7%hQ!}G,!|`&hQ2kQ!|p-h!|p$!|R:T!|R=U!|RDi!|R?S!|RIS!|RLS!|R<S!|R<S!|RLi!|R?S!|R?i!|R6S!|R=i!|R6!sU9Wfi!|ReS!|R-S!|R<!sL,!s2$!|R?S!|R-S!|R9S!|R/S!|R6S!|R-S!|RBf2i223_H0pB0122i232_H!s2$3i242MI!s2$4f1f0O2n201100001012!s/$00i251!sW%5!sK20!sK,!}`&bO2g00PTS2pQ1rQ!#P/:MO1Q1n!s,%ofMO1fKfIfHfFfDO<!s_$HQ1rf0Q1vO3i261o!tN$6f2Q1;Q1>Q1rg00EKS2qg035CS2r!sh$FO4g036bS2!tG:N!tG%!s,$ofNO1fLfJfIf0fEO<g00NTS2tQ1qO1S2ui271xi281zn10112700021012800S2vg038C!uVVO6!uU%Q2v!uV$Q2qQ2r!tW$GO4!uW%O1g00\=S2w!s6'!#[2'!s5%!s[&MfKfHO4f0O3!v8'!sI3OfMfJ!sI'!tF$!va'f1Q!vF;!yk$!{W%!{8%fQfOfNf0fJO<Q2u!v/5Q!#TX%GPS2xQ1@g039fS2yp,2m0!uE$HhS2zg00JAS2{fh!#3k&GO2S2|p,2gpp,2tpfgfffep,2sp!sI'AQ1GQ1cQ1dfOO2O2S2}O2S2~fdfcfbfaf`f_f^f]!sV'!|/&f\!#A{';T!uP%\Q17O1S30O2S31O2S32!sJ%fJO!s0'MO2S33f[fZfYfX!tR6L!|g&WQ2AfVfUOOQ24!~{%;!#Qi0!#\94!#Hp4EQ!#Ef/!#D]+34!s702S35!#9h%Q2tQ1:O1S36fig00O6S37Q1@O1O7O3S38i292HHpB1129i2:2HS!s2$:f1!y98PfNfKO4Q1tQ1>f0!#3u$!za%!y6R1!y6$!xy&XDS39Q1:g03<1!vf6M!x:$3:O2S3;!wC&NO2S3<O2S3=Q1:!#<>$f0!#:I&f!sf0N!sf%>fOO2S3?O2S3@O3i2;1bpB012;Q39Q1>Q3:!ul'!#;:'ff0Q1B!s1$!tE$!sh$!#b,$2Q3@O3!sg$8!sg%fN!sf5Q3!vG%!sT02w!sI1:!tq'BO2!t=&!uR%Cg014ES3DfNg015oS3E!s0$7MS3F!t8$!#gt&RO2S3GQ!#h4'>g0184S3HQ3GO1S3IQ1^O3S3Jg018TS3K!sa$!t|%IO1Q3H!s]%O1!s?$Ig0199!#9`%3Hf1!sI$f0O1!#i<&f1f0O3g019V!#8<$O3i2<1y!uY$<!s+$7S3LQ3GQ3I!uh$>Q3IO2Q1WQ1^!s7&1^O2S3MO<fGO4S3NQ3JQ!uO0:fTO2S3O!uO-Q3HQ3OO1S3P!uJ&QQ!uE?3LQ3OQ3P!tR'P!tR+!tG$IO4S3RQ3QQ3Fg01:9S3S!tI$<!#>&'2S3T!#p#U!s%~!s%~!s%~!s%aW!#5S6!s$~!s$~!s$YS3U!#CS$3HQ3TO1S3V!#99&]!sF%WO2S3X!{t,3S!{o$Zg01:QQ3TQ3V!{l'VO2Q3UQ3W!s7'WO2O<p,4J256O4S3YQ3Xg01;3S3Z!#3j%UO2S3[O1S3\!#E9%3HQ3[!#9j$]Q!sN'p,2o!s9$^O1S3_!sQ-^!sQ%`!sQ0!|n$aO1S3b!sQ-a!sQ%c!sQ':fYO2S3dO1S3e!sN-d!sN%fQ3Z!v3&g!sD'VO2S3hg01;XS3i!#lh&!#<>$!t>$jO1S3kO1S3lO2S3mQ1ZQ1?Q1gO2S3n!sm'l!#Gh%?!#mU%!sS%oO2!#Nj'000S3p!#HD&!sd$qg00QMS3rg01<@S3s!s`%f1O3pB!#GS$=2HapB012=S3tQ3qQ3r!tA'!t'/!sF$uQ!u7%!#?v$vQ!tl,0!tl3!sH$w!tl3x!t/&!tW&0!tW,!tQ'y!tQ1w!tQ3z!tQ&1kO2S3{!tQ,1k!tQ,l!tF3|!tF01k!tF5}!tF0!sh0!sF$~!tF'wO2S40!tF-w!tF,x!tF241!tF1w!tF442!tF1x!tF243!tF'\Q!y?$44O2S45!tN,44!wA2!sH%6!tY37!tY044!tY58!tY0!sh0!sF$9Q!$0^'28g01=DS4:g01>0S4;g01>\S4<!#>1$`HS4=!s1%a1S4!s]%D!#Pr%S4?g01@WS4@!s>$OO2S4AO3Q!sd$Q!s_$Q!sZ,4O1O2Q!sR&NO2S4B!sR,!s<%MO2S4C!s4'LO2S4DO3S4EO3O3g01A@S4FO2S4GQ28Q4:Q4;!sg'AQ!u&'?ES4!#@@%?n!so$dO2S4IQ!t>5KQ1L!u@%JQ!t8%KO3S4LO3Q!t6%M!t6'!s/+GQ2LQ4:!#VM%3O3Q1=!s6$g01BLS4N!tH%CHS4OQ1>f2O2S4Pf1Q!s@'BjS4Q!#Mq$3!s;%!s+'!sV$3O2S4Rf3Q!sK&O4S4S!s5/O4O4g01CfS4T!#Np%1DDS4Ug01DhS4V!s;'ESS4Wg01F2S4XQ4Xg01FRS4Yg01G2S4ZQ!sQ&Q4WQ!sG$Q!sB%VS4[!ty%HAS4\!vG$!td$]g01RXS4^g01L_S4_!u+$!s+%!sM%2!y0+`g01IKS4a!s>$!vj$b!x1$MBS4c!sY$a!wb,d!sg&2[O2S4e!#ZH$g01InS4fO7Q2tQ4XO1Q4U!u':aRS4g!sB7Q!u^9Q!uY$Q4eQ4^!tX'?O2S4hO4Q!tA$!s^MbO2S4i!s^&!t{D!t#B!sy%!$+f@!#lr3!#yFDS4jO2S4kg01HdS4lg01K2S4m!tB$`!tE&2hO2S4nO3!uz'!u@``g01KUS4og01L<S4p!uV-gO2S4qQ11Q3kO1O3S4r!tB2g01JNS4s!tGVhQ4lQ4]!sw&S4t!sVB]Q4oQ!tm&qQ19O3S4u!x=+O8!s$%g01Me!sm,YO2S4vg01NGf0f2Q2wg00T`S4wg013eS4x!#Y,$!s6$O9f0f2O2Q4xO3dg01Oe!z0%f1O3O4S4yi2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1pB012Ai2B4__x2!s4$Bi2C4__x!#P&$C!t6$!s%%HQ1>f0Q1AQ1Af1!}K$!#R/%!#`@$3Q!$5Z'3!$5Z-3Q!$5-&YQ4jQ2ff3!yA$O2Q1Zf4Q3oO!$7&,4!s='!#b>$!#:Z-!s+212A!s+$B!s+$Cf0fbQ1CfafPfQp,3GLOp,4SPHIO7i2D7__arith!uw$Di2E8__sat257!s8$Ei2F!s8'8!s8$Fi2G!s8'9!s8$Gi2H!s8&60!s8$Hi2I!s8'1!s8$Ii2J!s8'2!s8$Ji2K!s8'3!s8$Ki2L!s8'4!s8$Li2M!s8'5!s8$Mi2N!s8'6!s8$Ni2O5cstr!sk%Oi2P!s5$!t4%Pi2Q!s5$!tU%Qi2R!s5$!tv%Ri2S4cstr!s4$Si2T2J!s@%Ti2U3LW!s3%Ui2V3LB!s3%V!xC$6!#UV&;O2S4zQ3DQ3:Q3E!s+$!#R~$!#Qc$YQ3XQ3\Q3]Q3_Q3`Q3bQ3cQ3eQ3fQ3gQ3hQ3mQ3pQ3tQ3uQ3vQ3xQ3yQ3zQ3{Q3|Q3}Q3~Q40Q41Q42Q43Q45Q47Q48Q!#?X0!#=N0H!s+$IQ!#>w$E!#<h%!sM=!#=O$PO2S4{O3Q!#=B'!#=,-!#=%&!#<M0!s+%!#<i+SO4f2!#<F+f1!s2,Q!#<I%!#5PX!#;R$jO2S4|Q4l!#5K&^O2S4}!#6ZJ!#5P\`!#:aH`!sS$|!#:Vik!st$!#9F$]Q!#9;k!#7B$!#8k2!v<_!#@C-]Q4bO3Q!#?v%dQ4`O3S4~O3S50!vcH50!tn$!#8|4Q4vQ4y!}>$>!s+$?!s+$@!#7W$!#7O$!#7G3Yf2!y<$!#6K+2O2!s=$f3!#6m$!#7#&2!#7#,3!#7#0!#8-%4!#8--5O2O2S5!#qr%51!#7BV_f`Q1CfSfT!#7B1!uO$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$!#5/'!#dG04zQ3C!#dH$BO3e!sE&3=!s5%g00^aS52g03=MS53Q3;Q3<O3S54g03>9!s6&!s~,54Q3BQ1:eO3g00b?Q1@Q!#ml'Q2{fjQ!#mT/ifhfg!#mT:Q!#f`$S55fffe!#mU-!#mQ+UO1O2S56f^Q!#m3'LO2S57Q3Af]f\f[fZ!sU&3>O2S58fYQ2AfXfW!#lx$UO1Q!#kr$VO1Q36fkQ!#ke%g00ZgS59Q11!#nG$5:!#Wc,!#mJ4!#mG-2!sG@!s/+7!#EC,5;!s3/<!#Ec35=!s95>g00[JS5?Q5:Q5>O2O3S5@g03?WQ53Q59Q1~Q1\Q2aO1Q5?!s4&!sp$2O!sF-1EQ2NO1!sK0<!sK42!sn$!sK0;!sK%O4S5AQ1dQ2zg00dOS5B!x}$!s+?g00e<!#p$$5CQ1tQ1:fWO2Q5C!#oC%:faO2S5D!s8/gO2S5E!sm'!s]']!s]&S5F!sP'!y{$O2S5G!tH1!sY'^!sY+H!s8%Q3@O2!sL2Q58!sM&O4!tQ+jO2S5I!uL7!t&'_!t&+J!sn'5!t&4f[!sL+!#r+&:fiO2S5L!s|8Q57!v;1cO2S5M!sL32A!s}+N!u,&36!wO=!t['`!s\+O!v^+s!v^$P!sQ3\!sQ+Q!w3-t!sS$R!u1932!sZ+S!sl&dO2S5T!t&3Y!sN+U!w8,Q2|O2S5V!u6>Q56!v;1fO2S5W!t,3Z!t,+X!sP+hO2S5Y!u-:A!s|1bO2S5Z!s|3X!s|+[!w8%O4!#3_&!#yY2!~r'!#x|35\!#406O7Q!$#:%0Q5!|7$]O1S5^Q1tQ5]Q5@O2S5_!#MJ$5^g00eiQ1@Q3!z+$_O3dQ2wQ4wg00fkS5`!#Ms+0gKQ5@O1Q5`!sL&1;Q1pg00hkS5aQ1>O2S5bO1S5c!t;$bQ1uQ!s?$Q!~G$O4O2S5d!tI&cg00j7!sx&dO3dg00jhQ!$i&&lIg0010Q2z!zG=!s+%[Q5Z!w7%5YQ5HO4Q!}v,!|Z&f0O2S5e!wq32~!}`5kO2S5f!t01!{E&!#9e5R!#9e$O2Q!{?$!~A3!y&+3!y&'5TQ!|rJ!#4r%S5gQ5PQ5FO4Q!|9,!{x'eO2S5hQ5X!sw$!{UA!#;F'V!yT%i!tb+EQ5KO4Q!#3K:!#;h$PO2S5j!sZ+MQ!|}%!zx'VO1Q!zO%W!zO%l!zO,O2i2W1tpB012WQ52Q53Q58Q3AO3Q3@f0O5g01hUQ1>!t=+O1S5kQ5k!w-%Q2ffNfP!#=p$lQ3?!#y|&:!#A~$Q5kO2!#yv0>fSO2S5m!#yv15mO1S5n!#yv$5o!#yvB5mQ5n!t;&5nO!#yv/!z$$o!#{<2UO2S5p!tD3pO1S5q!tD&r!tDDpQ5q!tD'q!tD1JO4Q5r!#PT&!#r?&VO2S5sO1!#ls&HQ5sO1O2!#Pp0!#qG&ZO2S5t!sT0t!sT%!#Q4l!#Q75!#ht$?Q4JO3Q4D!#fy&5u!#P`+S5v!#Pa8OQ1>f4O2S5w!#PY2R!#PTh!t'$xQ4^Q!#eE5!$[g%2Q4bO3S5yQ4~!#N65!t4@!#Li'!#Ny'`O3O3!t?$m!t?,5y!sQ-]!sH$5x!t:+!#L^Ni2X4__x4!s4$XQ!w`/!#\]'AQ1Af2!#L0-!~y$z!$2?'>!}7,1!#]T$!$0r&Af3!s^%5zO2f4!$nE+!#LC4!s+$X!#\e&cfafQO!#Z[$!#L<~!#L<48!#L8/5l!$1R%Q2p!#5v,!ue'O!#Jj&!sB$x!#K\1!#:4CUQ5M!#6%%LQ5J!#:4/OQ!#:&5!#9R3P!#9R+!#:A0lO2!t:1g!sj<S!sj,FO4Q!#:w2!#:>'<!#7~'h!#:>K!#<c&P!#<c%!#:;,5WQ5K!#:1NWO1!u`+Q5Y!#<<@!#:-$Q!sW-T!#;H%!#:'&W!#:''X!#:'$m!#:',!#f-$;g03@CQ2r!xD,flfkfj!#Pn$!#PJ-Q5if_Q32Q33Q5jf^!#P1+A!$>>$4fVO1fWfUfTfSfR!$;0%4f9fKfJfH!#:72TO2S5{!#8q2{O1S5|!#8q%}!#8qC{Q5|!#8q&|O!$5/35~Q5}!#::2VO2S60!tG260O1S61!tG%62!tGC60Q61!tG&61!tG1KO4S63Q62!#:=2WO2S64O1S65!#9j+64O1O2S66!#:C8[O2S67O1S68!sZ-7!sZ%9!#:Ik!#9q%!#9l2P!#c'-S6:!#9XC!#^f9!#oyE!#b#,S6;O7S6<!#9I'6<!#8@HS6=!#8%&!#]h&0!#]h$0f!vO$>!#]O,!s8%?Q1Y!#7z$S6@!$$G/!#7b%S6Af0fefffYO!#jh$!#7T~!#7T3Q!{%%!yf/65Q!yD268Q!xz~!xeE6;!wq,;!wqKB!t=&6>Q6@!w>7Cf0fafefW!w>~!w>~!w>N6=Q!y|$afbfV!y|~!y|~!y|Q!#3u3OQ1>!}G%D!#FD`!#3P$!#o\&S6E!zX,E!zXCS6F!zR$Yf0!#j6%Yf1!s0$!z]/S6G!wq$UO!#vH$!wo~!wo~!woK8Q4:Q5uQ5v!#u=,!wkFg!x&Y^Q!$/8J!sS%!$/,6!#9z_!sw,!yDC!yA$!$$O&0!$$O-0!$$O'XQ!#9W%Q1bO2!y^1f0fdfS!y[~!y[<f3Q!%FX+Yf7fR!{R%VfS!s/%Wf9!tz'Q1ZfTfWO!%8t&:fU!#LP',5L_9a8frfqfpfofnf5f4!#Di'ffe!#Di%3!$\f&!#D_$fYfXfWfVf:!#DW'PfOfNfM!#DQ2ZO2S6H!#C02HO1S6!$T~%6J!#C0CHQ6!$T-&6I!#C00OO4S6KQ6!$S{3\O2S6L!tG3LO1S6M!tG&N!tGDLQ6M!tG'M!tG1QO4S6OQ6N!#DQ2]O2S6PO1S6Q!#Cu,P!#Cu$R!#DQ8aO2S6SO1S6T!sZ-S!sZ%U!#:=mkflf_!#:=~!#:=;!wk%!vP/6QQ!v-26TQ!udiBQ6Cf0fjflf^!ud~!ud~!udVgfkf]!ud~!ud~!udN!#[D/!#`%=!$1k$SO2S6V!$HR+{Q4D!#]C$FO2S6W!sf36V!$IS,DO3S6X!sS+Y!sS&!s/,!se4!tD&QO2Q!s_+!sJ:RO2!s7'CQ4K!tc+!$Ib2!$3c<!$3]%2!s<1Rf5!#b4,!s2-!#bB$!sg65!#by/5O2!s\25!s\05w!t/=!#cFE!#c]\E!%Dd$2S6ZQ4oQ4e!#c<P]Q4^Q6Z!#b]+!$3'B!txWeQ4l!t3,!thJe!$Dk/!thF!#A:D!tQ6!$8Br!t1,!sS@6Z!#Un/!$7Cbe!$9e0!$:p|!$P&$gO2S6[!u_I[!s^$e!u_56<!$7I&!$7MP!#ie$i2Y4__x5!s4$YQ!#5U11Zf4f!%UW+1f!%0O'Q1Yf4f5!#D<$5f!#F8'!$8'$6!#Y<-7O2S6\!#Dv$4!#gO$Yf7!sb%XQ!s@'8!s@%!s['!sh$Yf6f7O!$7~@!$82=!#jm$!s+$Yf0fhfkflfgfMfCfDfEf\f]f_O;!v>$!#=U~!#=U~!#=UEFQ6Gf0fgf[!#QE~!#QE;!#=S~!#=S8!#]4T!#5ICo!#bY-]!}1,]!}#I!|\,0!%aP$Z!#b/$!zw5!wo$jfZ!#BF~!#BF:fFfEfDfCQ1ZfX!%lk$3AnQ2rf[fYfVf;f:f0O7i2Z3Hl!$$3$ZQ!%Yw'31g03CZO3O1Q1Yf;fY!sg$E6Q1mf^!%$s$!s,$of^O1fYf\fZfWfUf<fDf;f1f0O=i2[3Hz!$lb$[i2\3Htf!s3$\f8Obi2]2H!#nS$]i2^2H!$Uu$^i2_2H!$V7$_i2`4x27'!s4$`i2a4x12!s4%ai2b4x11!s4%bO`!$BG+2}!#sK$f0O!$R8$5OBi2c3sf!wA%c!sY$9!s+$:i2d2zS!s2$df0O!uv%!%+3/NfLfIO4Q2t!s<$O!%+1'u!%3l%p!s4'!%2`$qp-0f0g00Q0S6^Q3r!%22$6!%22$!%8H%e2e!$j,$eg00QiQ1vf0O6Q6^g00REQ38f0!~>&5!t|/!sq'1021112801!$ZW$!sP$:!s+$!ui%!$VO$4i2f3Rs!$ZB$!wB%9i2g2PR!s2$gi2h2He!s2$hi2i4ALLW!s4$ii2j3Hrp!s3$ji2k2Hr!s2$ki2l4Hrzm!s4$li2m3H!s3&mi2n2Hz!s2$n!s+$=i2o4Hlo!sa%oi2p3Hl!%9h$pi2q4ZERO!s4$qi2r3REL!s3$ri2s2L!#:u$si2t2!tb&ti2u3BIG!s3$ui2v2MV!s2$vi2w1!u<%wi2x2!t^&x!s+$8i2y2!u?&yi2z1!t[%zi2{1!zY%{i2|2!te&|i2}3big!s3$}i2~2ws!s2$~i301KpB0130i312f!y[$31i323x3!zm$32i333x3!xF$33i343x28!s3$4i353x26!s3$5i363x!xF%36i373x24!s3$7i383x2!{{$38i393x1!xg$39i3:3x17!s3$:i3;3x1!st%;i3<3x1!st%<i3=3x1!st%=i3>3x1!st%>i3?3x1!|r$3?i3@3x1!u+%@i3A3x1!u+%Ai3B2x!t5%Bi3C2x!t4%Ci3D2!#?=$3Di3E2!$`i$3Ei3F1!w5$3Fo").
Qed.

End FmtFp.
