(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/U/F_fmt_fp_t988.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 4 of its 373 lines of code are new or changed and 6 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.SF Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFPU.P Require Import F_memset F_memcpy F_fwritex F_pad F_frexpl F_divtf3_main FmtFp_facts FmtFp_facts2 F_fmt_fp_lib F_fmt_fp_calls F_fmt_fp_pre F_fmt_fp_pre2 F_fmt_fp_pre3 F_fmt_fp_pre4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.P Require Import FmtFp_split FmtFp_splitR FmtFp_splitH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_fmt_fp_t988 () := KReplay.lz_vm "#$hGI47Corelib4Init9Datatypes3nat00C!sE;7nat_indI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I45stdpp9bitvector;definitions2bv00K!tY+7Numbers7BinNums1N02!sD=8positive!sKI3!v0<6option00C!uj:5!uZ$7Prelude5bvmap!tAG1!tA<4list00I!uq=Z00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4GzFP3Lib3Mem7mem_inv!t&s5Image5usegs!u-tArr6u32arrC56Stdlib6ZArith6BinInt1Z3addC!z&@;bv_unsigned!z1>Z!y?45Logic2eq!|D>6lengthK!}'@2!sEA1!tF83and00!un<2le!sB>t!wQo4Spec6Prelim4znth!t'j5GzFPU1P<F_fmt_fp_lib4wval!wm@1!sD@2!upt5FmtFp<!tq&stripK!#3XB1!{qs4Exec3evt!t#s6MState2MS!~xtFrame3mkR!}VA7Z_to_bv!~A=mul!sC=sub!wUD2C9!uRh6Common8PropExec7seg_romC!}w76eq!#<>$!sB65False!#8V-!sC-4True!#;e-!sB41!t?89!s{$_ind!x9s7ZBridge7zr_word!wT=pow!#;B<bool!#6J=4andb!t%=lt!sC>eqb!#4Dq;!~U$_factsA!~[/_step!wG88!x`%_r!z,z6v_addi!|]A9bv_!#;3&!#BaB1!sqAD!}P&_obligation_1!zU82eq01!wd<7add_0_r!#5ksStepD!#=r&_!t|'add!#CW@3Sem5alu64K!sN@5Instr5aluop01!#DSH4sext!xnz8alu!xp%!vgr8StepFast;sf_evt!{I$!v:Hinstr08K!v:Itree02!sSO!w<<!#KUA:fetch_wordK!#4>@2!t0Z8is_ecall!#5F<prod00I!vfM0K!srA!zBCDecodeC:d!s-$_any!y@|8sf_congTK!v]Y>!#P>&result01!z,N5!sRG;branch_cond06!#9k<negb!~9I6bv_ltu!vq~!vq%!#7<A6!#59%!tU{<sf_!vZ&pc!|KB1!#?PzBinr64!#Nv'_lit!t9{6zr!t,$4!#:\%9micromega;ZifyClasses7rew_iff!#;';6of_na!smC5mkrel!#>|77iff_sym!t034Znat5Nat2Z7inj!tS$!sf2Peano2lt!sa>6inj_!sH@9is_nonneg!uZ<>pow_po!sND:pow!sJ&!yW=list02I!vN5:ZM!vY,!t#$!x\$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK5!sOK7!sOK2!uFN1!vfB1!sr66VarMap1t03!sD@!sbA!wh7!sD,!wZ75Tauto8GFormula08I!v/C7!sQ'0C!su;5eK!#Mc4!u|-uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!zFF3Op2!wg8!sp2!xp>!ur$!uRG5!t5E4!u#I!spF7!sIE!umF5!y$<8B!uM&!sH6!|U-CZ!sT$Checker_sound!sXA=!sX0!sR6!{e&4find!#7q75proj1!s`+4Bool!s'$=negb_true!#9B@ltb_ge!t&=2!#988f_equal!x1I!tn7>!tn$f!#VF$!toCltK!vf@!#4o/3!#ak~:wval_range!#>dr3Arr;!#hR$_read!#d&~4w!#e3l!u7,Mem2wa!u-~b>nth_error_!u8$!y+5!#A9-;!#B$%_re!#a&<6to_nat!#aJ=ax!#BIDapp!sK68ZifyInst@!#C9$_!t:%_eq!t=<8max_spec!#m98or!#9q7!#>474!#5J=3Pol!#7oG6!sJF3!#R7Y=ov!{P$_bytes!zMw3le4!#LR@:bv_extract!#l\=N!#UuL6BvBase@le!uM%_to!#cP$!uUv4sx32C3!uV%7tactics<!#7B%_help!tDw@sext!vS'_le4!#\sy9b_addsext!#Q8~_load_goal!#UnM6!sRHmsize!#:-k!u45?sf_install!u<$!#[F@3Sem4core00K!sOJ!#bhI9bvmap_se!wo}7sf_refl!#Z-S1!#YhLeqb!#fLD2w!#{p<6eqb!#8&>6modulo!#;g~9sx32_zero!#:,59SatDivModCZ_mod!#S?%!#SjB7div_mo!#EW83no!#<&=di!#<g<=mod_pos_bou!#N-=:comparison!#c<=!sL/2!zDs9LiaTuning9zify_don!$%I<7eqb_neq!xT~b<!xT$nonzeroI!t7{pre4midK00C;!t1p=!t1+t988!$%+$4midw!y_=opp!tS~!tS'6prov_RC!vp~4K_p1!t/~e8K_prefix!u<~!u<$l!|uo!#{L'split5ffp_H!z4~!z4+f!$9_l!vG85K_pa!#D&s2FP4frm0!#:MD7reg_g!#=/k!x{;F!#>8s4Step8rw_cellsI!t+r5Cells4cell00K!t'~1!t'~05!xD~e6K_jk40!|'~e5K_jk8!}5~!}5$lz!t0~!t0$fx!#4Y~!#4Y%2Fp!yb~!#Akk!xW=3!zl~!zl%12!t1~!t1%37!t1r9F_fwritex5wfile!u8|lib2zb!#7Mr!$Aq$5munch!{k~!{k'3Wfp!u9zwmono!u9~!u9'8hi!#:r$!u>y3stk!yZr5F_pad7got_ssp!t'x9ssp_gua!#^ep!$M',8BIG_FUEL!t-o1P<!#F3,H6ffp_H2!t0~8!t0$_eq!zf~!zf';!#5P&os!#U7=lo!$Dqz5v_sub!$A,M!$MQ{alu!tYL!#aU$:!#3N~!#3N&L!$I[$!z-~H!$Jl0last!}Uz5CHR_f!#97~!#97&AZR".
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
  Hypothesis GLO : (405504 <= bv_unsigned sp - 4640)%Z.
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
    fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Ft fc' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0e s1e (Z_to_bv 64 ret) a1 a2 a3 a4 a5 a6 a7 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom usegs)
      /\ munch Wfp m m' /\ wmono usegs m m' /\ mem_inv usegs m'
      /\ frm0 fc'
      /\ stk usegs m' (bv_unsigned sp - 4640) (bv_unsigned sp)
      /\ wfile m' Fp fl0 j1 j2 lbfw B (zb o1) (skipn (length o1 - length o0) junk0)
      /\ ssp_cells m' canary
      /\ (forall k : reg, bv_unsigned k <> 10%Z -> reg_get Ft k = reg_get F k).

  Definition hi_cells (pad256 : list byte) : list cell :=
    [CB 256 pad256; C8 canary; C8 s11e; C8 s10e; C8 s9e; C8 s8e; C8 s7e; C8 s6e; C8 s5e; C8 s4e; C8 s3e; C8 s2e; C8 s1e; C8 s0e; C8 ra].

  Definition finv (m : word -> option byte) (pad256 : list byte) : Prop :=
    mem_inv usegs m /\ munch Wfp m0 m /\ wmono usegs m0 m
    /\ rw_cells usegs m (bv_unsigned sp + -368) (hi_cells pad256)
    /\ stk usegs m (bv_unsigned sp - 4640) (bv_unsigned sp + -1056)
    /\ rw_cells usegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells usegs m ssp_guard [C8 canary].
  Ltac dest_finv H := let MI := fresh "MI" in let MU := fresh "MU" in let WM := fresh "WM" in let FRhi := fresh "FRhi" in
    let ST := fresh "ST" in let GOT := fresh "GOT" in let SSP := fresh "SSP" in
    destruct H as (MI & MU & WM & FRhi & ST & GOT & SSP); unfold Wfp in MU; unfold hi_cells in FRhi; unfold got_ssp, ssp_guard in GOT, SSP.
  Ltac mk_finv := unfold finv, Wfp, hi_cells, got_ssp, ssp_guard;
    split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [first [hyp | idtac]|]; split; hyp.

  Ltac dest_wfile H := let FC := fresh "FC" in let BUF := fresh "BUF" in let FLG := fresh "FLG" in let LBF := fresh "LBF" in
    let Bpos := fresh "Bpos" in let Bhi := fresh "Bhi" in let SEPfb := fresh "SEPfb" in
    destruct H as (FC & BUF & FLG & LBF & Bpos & Bhi & SEPfb); unfold FILE_cells in FC; idtac; idtac.
  Ltac mk_wfile := unfold wfile, FILE_cells; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [lia|]; split; lia.

  Definition midv (K : midK) (m : word -> option byte) (fc : bv 32) (e2m : Z) : Prop :=
    finv m (K_pad K) /\ frm0 fc /\ (forall k : reg, bv_unsigned k <> 10%Z -> reg_get (K_Ft K) k = reg_get F k)
    /\ rw_cells usegs m (bv_unsigned sp + -544)
         [C8 (Z_to_bv 64 0); CB 40 (K_jk40 K); C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 t); CB 8 (K_jk8 K); C8 (Z_to_bv 64 fl); C8 (Z_to_bv 64 402392);
          C8 (Z_to_bv 64 (K_plz K)); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 (K_pl K)); C8 (Z_to_bv 64 Fp)]
    /\ rw_cells usegs m (bv_unsigned sp + -424) [C4 (Z_to_bv 64 e2m); CB 3 (K_jk3 K)]
    /\ rw_cells usegs m (bv_unsigned sp + -417) [CB 12 (K_jk12 K)]
    /\ rw_cells usegs m (bv_unsigned sp + -405) [CB 37 (K_jk37 K)]
    /\ wfile m Fp fl0 j1 j2 lbfw B (zb o0) junk0
    /\ (0 <= K_prefix K <= 6)%Z /\ (0 <= K_pl K <= 1)%Z /\ K_plz K = Z.b2z (K_pl K =? 0)%Z /\ K_pfx K = (66343 + K_prefix K)%Z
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
  Definition midw (K : midK) (m : word -> option byte) (fc : bv 32) (e2m : Z) : Prop :=
    finv m (K_pad K) /\ frm0 fc /\ (forall k : reg, bv_unsigned k <> 10%Z -> reg_get (K_Ft K) k = reg_get F k)
    /\ rw_cells usegs m (bv_unsigned sp + -544)
         [C8 (Z_to_bv 64 0); CB 40 (K_jk40 K); C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 t); CB 8 (K_jk8 K); C8 (Z_to_bv 64 fl); C8 (Z_to_bv 64 402392);
          C8 (Z_to_bv 64 (K_plz K)); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 (K_pl K)); C8 (Z_to_bv 64 Fp)]
    /\ rw_cells usegs m (bv_unsigned sp + -424) [C4 (Z_to_bv 64 e2m); CB 3 (K_jk3 K)]
    /\ rw_cells usegs m (bv_unsigned sp + -417) [CB 12 (K_jk12 K)]
    /\ rw_cells usegs m (bv_unsigned sp + -405) [CB 37 (K_jk37 K)]
    /\ wfile m Fp fl0 j1 j2 lbfw B (zb o0) junk0
    /\ (0 <= K_prefix K <= 6)%Z /\ (0 <= K_pl K <= 1)%Z /\ (0 <= K_plz K < 2^64)%Z /\ K_pfx K = (66343 + K_prefix K)%Z
    /\ (0 <= K_p1 K < 2^20)%Z.
  Lemma midv_w : forall K m fc e2m, midv K m fc e2m -> midw K m fc e2m.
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

  Definition midq (K : midK) (cs5 : list cell) (z456 : Z) (m : word -> option byte) (fc : bv 32) : Prop :=
    finv m (K_pad K) /\ frm0 fc /\ (forall k : reg, bv_unsigned k <> 10%Z -> reg_get (K_Ft K) k = reg_get F k)
    /\ rw_cells usegs m (bv_unsigned sp + -544)
         ([C8 (Z_to_bv 64 0)] ++ cs5 ++ [C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 t); C8 (Z_to_bv 64 (K_p1 K)); C8 (Z_to_bv 64 fl); C8 (Z_to_bv 64 402392);
          C8 (Z_to_bv 64 z456); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 (K_pl K)); C8 (Z_to_bv 64 Fp)])
    /\ rw_cells usegs m (bv_unsigned sp + -424) [C4 (Z_to_bv 64 0); CB 3 (K_jk3 K)]
    /\ rw_cells usegs m (bv_unsigned sp + -417) [CB 12 (K_jk12 K)]
    /\ rw_cells usegs m (bv_unsigned sp + -405) [CB 37 (K_jk37 K)]
    /\ wfile m Fp fl0 j1 j2 lbfw B (zb o0) junk0
    /\ (0 <= K_prefix K <= 6)%Z /\ (0 <= K_pl K <= 1)%Z /\ (0 <= z456 < 2^64)%Z /\ K_pfx K = (66343 + K_prefix K)%Z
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
  Lemma midq_w : forall K cs5 z456 m fc, midq K cs5 z456 m fc -> cells_size cs5 = 40%nat -> midw (midq_K K cs5 z456) m fc 0%Z.
  Proof.
    intros K cs5 z456 m fc H Hsz. destruct H as (FI & FRM & HFt & FRs & E2 & EB & BF & WF & Hpre & Hpl & Hplz & Hpfx & Hp1).
    unfold midw, midq_K. cbn [K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft].
    split; [exact FI|]. split; [exact FRM|]. split; [exact HFt|]. split.
    { apply (rw_cells_merge usegs m _ [C8 (Z_to_bv 64 0)] cs5) in FRs. rewrite Hsz in FRs.
      apply (rw_cells_merge usegs m _ [C8 (Z_to_bv 64 0); CB 40 (cells_bytes cs5); C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 t)] [C8 (Z_to_bv 64 (K_p1 K))]
               [C8 (Z_to_bv 64 fl); C8 (Z_to_bv 64 402392); C8 (Z_to_bv 64 z456); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 (K_pl K)); C8 (Z_to_bv 64 Fp)]) in FRs.
      cbn [cells_size csize cells_bytes cbytes app Nat.add] in FRs. rewrite app_nil_r in FRs. exact FRs. }
    split; [exact E2|]. split; [exact EB|]. split; [exact BF|]. split; [exact WF|].
    split; [exact Hpre|]. split; [exact Hpl|]. split; [exact Hplz|]. split; [exact Hpfx|]. exact Hp1.
  Qed.

  Definition emw (K : midK) (estrp ppl fl2 a8v v440 : Z) (oc : list Z) (m : word -> option byte) (fc : bv 32) : Prop :=
    finv m (K_pad K) /\ frm0 fc /\ (forall k : reg, bv_unsigned k <> 10%Z -> reg_get (K_Ft K) k = reg_get F k)
    /\ rw_cells usegs m (bv_unsigned sp + -544)
         [C8 (Z_to_bv 64 0); CB 40 (K_jk40 K); C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 estrp); C8 (Z_to_bv 64 ppl); C8 (Z_to_bv 64 fl2); C8 (Z_to_bv 64 402392);
          C8 (Z_to_bv 64 a8v); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 v440); C8 (Z_to_bv 64 Fp)]
    /\ rw_cells usegs m (bv_unsigned sp + -424) [C4 (Z_to_bv 64 0); CB 3 (K_jk3 K)]
    /\ rw_cells usegs m (bv_unsigned sp + -417) [CB 12 (K_jk12 K)]
    /\ rw_cells usegs m (bv_unsigned sp + -405) [CB 37 (K_jk37 K)]
    /\ wfile m Fp fl0 j1 j2 lbfw B (zb oc) (skipn (length oc - length o0) junk0)
    /\ (length o0 <= length oc)%nat
    /\ (0 <= K_prefix K <= 6)%Z /\ (0 <= K_pl K <= 1)%Z /\ K_pfx K = (66343 + K_prefix K)%Z /\ (0 <= K_p1 K < 2^20)%Z.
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
    forall m (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x24 x25 x26 x27 x28 x30 x31 : word) fc K
      (ws : list word) (big : list Z) (lo a r rp z zm e : Z),
    midw K m fc 0%Z ->
    u32arr usegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    length big = 128%nat -> (forall i, (lo <= i < zm)%Z -> znth big i = wval ws i) ->
    (forall i, (zm <= i)%Z -> znth big i = 0%Z) ->
    (0 <= lo <= a)%Z -> (lo <= r)%Z -> (a <= zm)%Z -> (0 <= z <= zm)%Z -> (zm <= 128)%Z -> (r < zm)%Z -> (r = 0 \/ r = 122)%Z -> rp = (bv_unsigned sp + -1056 + 4 * r)%Z ->
    (forall i, (0 <= znth big i < 1000000000)%Z) ->
    (-2^20 <= e < 2^20)%Z ->
    (a < z -> znth big (z - 1) <> 0)%Z -> (Z.lor t 32 <> CHR_f -> z <= a -> a = r)%Z ->
    ffp_H2 o0 w fl t (K_p1 K) (K_prefix K) (K_pl K) big a r z e = Some (o1, ret) ->
    evt usegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) (Z_to_bv 64 (4 * (z - r))) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 (K_p1 K)) x19 (Z_to_bv 64 (Z.lor t 32)) (Z_to_bv 64 e) (Z_to_bv 64 rp)
               (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) x24 x25 x26 x27 x28 (Z_to_bv 64 t) x30 x31)
          (K_Ft K) (Z_to_bv 64 0x2c50c) fc None m (seg_rom usegs)).

  Lemma L_strip2 : forall (k : nat) Q m (x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word) Ft fc
      (ws : list word) (big : list Z) (lo a r zc zm zS : Z),
    mem_inv usegs m ->
    u32arr usegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    (forall i, (lo <= i < zm)%Z -> znth big i = wval ws i) ->
    (0 <= lo <= a)%Z -> (a <= zm)%Z -> (0 <= zc <= zm)%Z -> (zm <= 128)%Z -> (0 <= r <= 122)%Z ->
    fmt_fp_strip k big a zc = Some zS ->
    (forall (x11' x12' x27' : word),
       (zS <= zc)%Z -> (a <= zc -> a <= zS)%Z -> (zc < a -> zS = zc)%Z ->
       evt usegs Q
         (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) (Z_to_bv 64 (4 * (zS - r))) x11' x12' x13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * zS)) x24 x25 x26 x27' x28 x29 x30 x31)
             Ft (Z_to_bv 64 0x2c50c) fc None m (seg_rom usegs))) ->
    evt usegs Q
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) x10 (Z_to_bv 64 (4 * (zc - r))) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * zc)) x28 x29 x30 x31)
          Ft (Z_to_bv 64 0x2c4f0) fc None m (seg_rom usegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_fmt_fp_t988 ()) [] "#+c&p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000OQ!s-$10S11p-0pB1000g0027S12g002ZS13g0038S14Q!s%1g003]S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g004BS1=Q12Q13Q17!s\%>O1!tB%S1?Q1<!s%hg004dQ!u,$5PS1@!t|$!tt&AO1S1BQ1<O2S1C!t['!t{$DO1S1Eg0065S1FQ1<O1S1GQ1Fg006US1HO1Q1H!s%2g0073g008OS1IfRO2S1Jg009kQ1IfSg00;FS1Kg00;cS1LQ1;p,2spO2S1Mg00<MS1N!vt2Q1@Q18O1!s$/S1OO2S1Pf8O4S1Qg00<kS1R!x&%=ES1SQ1<f9O2g00=eS1TQ!s%~!s%~!s%~!s%~!s%3g00>DS1U!x$%VO1S1WO1S1XO1S1YO1S1Z!xM1!s$~!s$~!s$SS1[O3S1\!|D%>cS1]g00?>S1^f9f0!z{$?ZS1_f0f5O2O2Q1R!sR%@6S1`f;f1!sJ$ASS1af<f1O2O3!#3C$i201ipB1120S1bQ1]Q1^g00C4S1cf9O2Q!t1$8O2O2S1d!s4%6O2S1e!sR%Q1cf8!sM%8f7!sM%f!s4$g00CRS1g!}O$:O1S1hO1S1iO2S1j!sc,;!sc%;Q!sP&@!s+'!s%%5!ux'k!v',l!t5%m!u\$=Q1HO1g00D0S1nf]f?f=f;O4g00ETS1oQ1Hf9O2S1pO3!#5A,^f=f?!tI%Bf@!s/%Cf?O2!v5%Q1_fAfC!vh'f@fB!vP'g00F6S1qQ1Ifcg00GOS1rg00HiS1sfag00JCS1tQ1;Q1PO2S1up,2gpp,2tpf`f_f^p,2spQ!sI&KQ1Pg00JiS1v!uz$6O1S1wfDO2!u]%x!sP'vQ1wg00KFS1yf@fC!sG%f5f4f[fZfYfXfWfVfUfTfSfR!t-/!sb%f@!sy'zfPfOfNf3fMfLfKfJOOfI!sW'g!#6K,@!#6]34!s;1@Q!#8f${!wb'|!s,%}!z{/~O1S20!s6+21O2S22fHg00KcS23!#9#$24fbg00LES25Q1IO1O7!w9'!s+/i214x27'!zr$1i224x12!s4%2i234x11!s4%3S26Q!wm%^Q1rQ1sf\Q!wS0!vT$!wS4!vK&?!vI$27O2S28fX!wK/Q1yf=f>!wF&!w:-fQ!vw&!vu&!vs,!t#-=!s^&HfGfFfEOOfD!wA44!{k1!w8%!vr/29O1S2:!s6,;O2S2<fCQ24f]Q!v`@!s+Si242zS!vr$4i252zm!s2$5i262zc!s2$6i271r!s1$7i281a!s1$8i292lo!s2$9i2:3big!s3$:i2;2ws!s2$;i2<2f!sm%<i2=2Ft!s2$=i2>3x31!s3$>i2?3x30!s3$?i2@3x29!s3$@i2A3x28!s3$Ai2B3x26!s3$Bi2C3x25!s3$Ci2D3x24!s3$Di2E3x23!s3$Ei2F3x22!s3$Fi2G3x2!tC%Gi2H3x2!tC%Hi2I3x1!tC%Ii2J3x1!tC%Ji2K3x17!s3$Ki2L3x1!tP%Li2M3x1!tP%Mi2N3x1!tP%Ni2O3x1!tP%Oi2P3x1!tP%Pi2Q3x1!tC%Qi2R2x!t$%Ri2S2x!t#%Si2T2x!s~%Ti2U2x!u$%Ui2V1!wd%Vi2W1Q!s1$WS2=i2X1kpB012XQ!#F,,Q!#DilQ1CQ1EQ1GQ1FQ!#Cx8Q1JQ1QQ1\Q1bQ1dQ1eQ1fQ1jQ!#7q/Q1nQ1U!#7m&Q1pO3Q26g00MdS2>!sL2Af?f=O4!s<,=Q1Hp-0f0g00N@S2?g00N]S2@i2Y1on10112Y000210!s#$i2Z1e!v7$Zg00O9S2AQ!#9'$;O2f1O6Q!si$OU!#3Q%_!#3Q%]!#3Q0\f[fZ!#3Q%zfY!#342>!#3U$O2!#7J0!#362!#345!#3l&I!#36$OOfEQ2<fDQ24f^!~F/f0O2i2[1HpB212[i2\4CONT!uQ$\i2]2HS!s2$]i2^2Hr!s2$^i2_3Hzm!s3$_i2`3Hzc!s3$`i2a2Ha!s2$ai2b3Hlo!s3$bi2c3REL!s3$ci2d2LW!s2$di2e3BIG!s3$ei2f2MI!s2$f!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$!tX%H!s+$!tX%J!s+$K!s+$!u7%M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!vU%!vg%U!s+$V!s+$WQ10Q2=!|]~!|]mTf^O1!|a6P4!#Mk$1!#Bn'Q1MO2Q1_Q1Mg00QTS2B!#:6&!#On$2C!s6$:O1S2DO2S2E!#;o$FeQ2FQ!}W2TfaO1fBf@f>!}[/!tk+f0!|{&=!#Eh$012Yf2g00R1S2G!#Cc,RQS2Hg00RoS2I!su$2g00SLS2JQ1`fB!|s$!tg$5O1O2S2KO2Q1cO2O2Q1nfafBf@Q2KO4!t>&>O2n0!~a&20000S2Lg00Si!sQ%f>O4O6!vd/2L!s`&<O2O3g00UVS2M!#S9$V4S2NQ28g00WRS2OQ13!#=Y,!vU&PO1S2QO1S2Rg00X:S2SQ2RQ1cg00X]S2T!s4%O2O3S2UO2S2VO2S2W!xz$RQ1<f0Q1zO3i2g1b!vH$gS2XQ!tR$!#3>+27Q2V!ul$!sB&HQ27!yB$R!sN+f0O2S2Y!st&h1z!st$hg00YPS2ZQ1<Q28!#Fx%<Q28Q28O3e!t+&1c!w@$YjS2[Q27O1O6!#4d,LQ1;!sc%!tT%g00ZKS2\!tf+6!s|'W!s|%g00\5S2]g00\]S2^!vd%]IS2_!v-$;Q2UO3S2`O3S2ag00^4S2b!tc$R!sA$!sx,aQ28Q1<e!wd$_TS2cQ1IfaQ1sf_!#7S0^f]f\!#C~:B!#GK%2df[!#7m2@fA!sB%eO2S2f!#HC4!#7w-Q1z!#D2$fHOOfGQ2<fFQ24f`!#7\&Q2SQ1D!zs$!#H9-@!#D,3!#HB4@Q!yf%gO1S2hO1S2i!#DK+!z-%j!s71O1S2kQ2TQ1DQ2k!y|%lg00a9S2mQ2^!t[$B!t['{!sW%n!sW$!s<$!sv$2O3!sN,!tF%o!sI&2o!sz%pQ2UO4S2q!vQ$rg00aeS2r!wh$!s+?g00bR!#J#%s!|y$<fHO2Q2s!}j&<fWO2S2t!s8/\O2S2u!sm'!s]&Q1z!s^&S2v!sQ'!xl$O2S2w!tI1!t9'S!sY+x!sl&2fO2Q2vO4!t<+_O2S2y!u77!sl'U!sl+z!sl'dO2S2{!sO3M!sO+|!t,+^O2S2}!t#9Q!sV+~!s8&YO2S30!sN3J!sN'31O4S32!u4$24!wA=!s_'V!s_+3!vO+spO2S34!sQ3N!sQ+5!v|-t!sS$6!t+9R!sY+7!s8&ZO2S38!sN3K!sN&O4S39!t''Q1uO2S3:!u5?T!t/+;!s8&[O2S3!sN4L!sN+=!w>+]O2S3>!s~9P!sV+?!s8&XO2S3@!sN3I!sN+AO4!s$%fG!#SW5!#Np+O2S3B!~o2O7Q2ZQ1=Q1EO1S3C!t'$EQ2lO2S3D!#78$3Cg00c?S3EQ1IQ2<O2Q3DO3dQ2ZQ2Gg00dAS3FO2S3GQ1R!s9&aS3HQ2lO1Q3F!sR&1=g00eaS3Ig00fAS3JQ1HO2S3KO1S3LQ1oQ3Kg00fmS3MQ!sD$Q!~3$O4O2S3N!t\&Lg00gMS3O!t,&NO3dg00h>S3P!x&$<g00i`S3QQ11Q1r!zH=!s+$3AQ3@!vh&RQ!w\,!w-'0O2S3S!sG&TO4Q!~-+!xg'!#7Y2A!#7w'3UO2S3V!sy2!#8P5A!sW'W!xD+XO4S3Y!yI+`O2S3Z!u013!sv<!#ZG%S3[O2Q!|C$2yQ39O4S3\!}UD!#5G%S3]Q!}A5O!to+^O4Q!}4,xQ3<Q3=O4S3_O4S3`Q!|M3zQ2uQ2|O4Q2}Q!#3-$S3aO4fHQ3BfGQ24fa!#J|,2i2i1tpB012iQ2]Q2^Q1zQ2`O3Q1zf0O5!#?n%2NQ2fQ2VO2S3bQ!#@H,3U!#Ce%gS3c!#@C3e!#@C&!sB&HQ2e!#@C+2Y!se,hQ!#@/%f!#@/+fQ2f!#@/&eQ1cO2Q2[Q2e!#@&7fO!#@&&Q2\!tH+!#?'&3b!sr&!uZ%2f!uZ$S3dQ2b!s4$!#?[13dQ2f!#?[$Q!#?V$b!x;<!{7%3X!zt%!yd$3ZQ3\O4S3eQ24Q!wF;!#>fB!#`#1|!#>1,3f!#>D33g!#>D%3gO2O3S3hQ!#>?24!#`c$3iO1S3j!#>B+!st$!#>B/1{O1S3!#?>$BQ3k!sD%UO4S3l!#>?$!us'e!{N,!zM83V!zM2O4S3mfH!#^Y6@Q29O1S3n!uK,oO2S3p!zw4Q2ZQ!#6F'3hO2S3q!#6F&Q!#6A$3BO2Q3qO3dQ!#61&Q3HQ3h!#6+-!#5g&Q!#5b'!uV$!#5b$r!#5b&Q3O!s^&r!su$!#5X%Q!#5SJ1Q30!~-$Q!#>F+sQ2{!~B&s!#5F-!#?H'!#5F1B!#3u&O2S3tQ3s!#@O,aO2S3u!tB1]!sm'xO2Q!#3M$ZQ3_!wF%v!#4KA!#7R'wQ34Q3?!#43-3;!#3i&O4S3x!xa333Q3S!#5d/O4O4fIQ3pfHQ24fb!#4,-!#4$/3U!#4$$3U!#4$$!}-&!yD$!xr4!|K:4!|Z7@!s%1!z'+!#H&'S3y!|^3!s$3S3z!|n'z!|n%{g00jhS3|g00kT!#H606O1S3}O1!|r-y!|r'p!sQ$3Q2gO1S3~!{i&!}K$40O1S4!s\$3~Q4!sW$S42O4S43!},&!v+$2G!#<o$lFS44g00ldS45Q1;Q3[Q3WO3O1S46Q22!#@85!|k-47O2S48!#S6149!||B{O2S4:!||3pO2Q4:!||4{!||A!uM$!||$4;!||0{O1Q4;!#?[$mQS4!|~7!{,/!zG9t!zG6f0!zF6i2j1y!zK$j!v{%Q46g00o3S4=!vv$pQ2_Q3~Q1;Q42O3O3Q!s?+!w&&wO2S4>O3!vm-101Q49g00oXS4?Q46Q3oQ21Q47Q1w!xP$2Q2ZQ1HQ21O2S4@!s4&47O2O9O4Q46Q2G!#D0$f0O2S4A!vy&44Q!x_%1xQ2dO3O1f0O3!u1$!sF2!#@D3FO2O2S4BO2S4CQ1x!sc+!#d6$f!#4~D2|!~`$sO4Q3!#Nc4!t?4!#\6$4DO2S4E!#@g&4F!#Ck/w!#5K8E!t|%!sg%GQ4F!#5K,dO2S4H!tm7sQ38!t4&I!td<G!s{%J!#@,$7!s}+cO2S4K!yZ,2}Q3^!yR%!#63B<!tC&LQ34Q2x!#63/]!zC$?!sm$!#La:!#8s%S4MQ4GQ2~!tb+bO2S4N!sO'zQ3>!{>$!{8&L!zp%f1Q22Q!~,3fKQ24fe!#gw-i2k3KazpB112kf1!yH34EQ3[!#3I$Og011>S4PO3Q2>Q1H!#BK%4CO2S4Q!#CP%!sc%2If0!sE'EO2S4RO2O1S4SQ4P!#Cj&f0Q4Bg011^S4T!s1%3IS4U!s1%4hS4VQ1RQ10Q!$14$IO2S4WQ1[O3!s>$Hg015OS4XQ4WO1S4YQ1iO3S4Zg015oS4[!sa$!#E5$0O1Q4X!s]%O1!s?$0g016T!s9%Q4Xf1!sI$f0O1!t-&0f!{p$g0171!s1$!#cB&ji2l1x!s1$lS4\Q4WQ4Y!}c'YO2Q1[Q1i!s7&1iO2S4]O<f?O4Q4ZQ4Vg017TS4^!uN$>p,5junk!~/$_!$/sU!s%~!s%~!s%~!s%a[O1!s$~!s$~!s$kS4`!#m1$4XQ4_O1S4a!#>q&hO1S4bO1S4cO2S4dQ!|r+4^!|m$_g017lS4eQ4_Q4a!{z'aO2Q4`Q4c!s7'cO2O<p,4J256O4S4fQ4dg018NS4g!{|$Hp,2o1O2S4!tB$i!#nt%4XQ4hO!s>$jQ!sQ/!|L$kO1S4l!sQ-k!sQ%m!sQ'<fMO2S4nO1!sK-nO1O2Q4g!uc&o!sA'aO2S4pg0193S4qQ!#ow%!#Db$!t8$rO1S4sO1S4tO2S4uQ1_Q1cQ2CO2S4v!sm't!#pv%cQ2BQ2C!s7$S4w!$3H&!s+%S4x!sV&!sd%yQ2@g019[S4z!s[%f1O3pB0!sX$012aS4{Q!sM$!t6'!sx/!sF$|Q!u+,9O1S4}O2S4~Q!ti,}!ti3}O2S50O2S51!tl052!t:&!t\&}!t\453!t\0!sk%4!t_055!t_&41O2S56!tW-1!tW3!sH$7!vB258!tT11!tT59!tT17!v225:!tQ&2DO2S5;!tQ,2D!tQ,E!tF3<!tF02D!tF5=!tF0!sh0!sF$>!wR,!yM$5?O2S5@!tN,5?!uy2!sH%A!tY3B!tY05?!tY5C!uy1A!tY3DQ!#yR,g01:?S5Eg01:_S5Fg01;KS5Gg01<7S5!sI&<`S5I!s1%=I!s_$wO2S5Jg01>2S5K!s9$ZO2O3Q!sY$Q!sT$Q5JQ!sB&YO2O3S5L!sE'!s<%TQ1U!}W$5M!s9'UO2S5NO3S5OO3O3g01>[S5PO2Q5EQ5FQ5G!t0:XO2S5QO3S5R!sH:WO2S5SO3S5T!tU1VO2S5UQ!tE%VO3O3Q5PO2g01?GS5WQ5FO1!s<$1F!s2$g01?gS5X!si$X!v5%@ES5Y!#{1$2Q!sA2cS5ZQ1Hf4O2S5[f4Q!sP&O4S5\!s51]O4f1!sf/!s+'!sg$3O2S5^!sX1_!s5/!s2/O4S5`g01AAS5a!#|M%1A_S5bg01BCS5c!s;'BnS5dg01CMS5eQ5eg01CmS5fg01DMS5gQ!sQ&Q5dQ!sG$Q!sB$E1S5h!uY%E\S5i!vj$4Q3}O1S5jO2S5kg01F?S5lg01FfS5mQ!#AE&5nO4g01GIS5oO7Q23Q5eO1Q5b!t:7Q!tQ9Q!tL$Q!tG+!#~P%5pQ5lQ5kO4Q!t&Fg01GiS5q!tFV!uD%cO2S5r!tA$!tW%@!$T#$2S5s!tQ&S5t!sqBs!sf$p!sV&!v/c!tg%!$>b1!s%;!#XQ&2Q!#>UC5uO2Q!x;$HMS5v!wC-5O2S5w!tH=!#Y[&5j!s}7xO2O3!wuI!upBwg01I0S5yg01IWS5z!v-,2CO2S5{Q13Q4s!~-$!t?3!xrWr!v-%J:S5|!s7$!s+%!v%+OO2S5}O3S5~g01J]S60!wi-wO2S61Q5pO3S62O3S6!td+!tE@63Q5yQ!uT&{Q1;!uD+O7O8O8S64O8O8O8g01K@!so,fO2S65g01Kbf0f2!#VG$Q4P!#Y`$2Gg01LTf0f2O2Q4PO3dg01M@!ty$cf!vQ$S66i2m4__ffpB212mi2n8__varmap!s8$ni2o5__wit!s5$oi2p4__x1pB012pi2q4__x!#`v$qi2r4__x!#Mj$ri2s4__x!$8O$s!tD$!s%+^f3Q1iO2Q1^f2f4O2!$O~+!s3$^f4f3O2!s1$Q5uQ1yf3Q!yo$2Q1_f4Q4w!sZ-Q1KQ1Kf5!wf$!#UV%6O2S67O2S68!#<w$68Q!$4a$!#<n-!s+812p!s+$q!s+$!$F\$sf0fTfXfWQ1MfKfMfNp,3GLOp,4SPHIO9i2t7__arith!vG$ti2u8__sat257!s8$ui2v!s8'8!s8$vi2w!s8'9!s8$wi2x!s8&60!s8$xi2y!s8'1!s8$yi2z!s8'2!s8$zi2{!s8'3!s8${i2|!s8'4!s8$|i2}!s8'5!s8$}i2~!s8'6!s8$~i305cstr!s}$30i31!s5$!tF$31i32!s5$!tg$32i334cstr!s4$3i342J!s@%4i353LW!s3%5O2O2S69!#q1$!#VJ&Q4B!#VK%1!xC$O1S6:Q!#W/,4R!y>$!sX-!#Z{-H!s{%;f0!sa%<!#W'1DQ4T!s+$U!s+$!#Vt0JO2S6=!#Vt,Q4XQ6=O1S6>!#Vo$6?Q!#Vj>4\Q6=Q6>!#Lj%6>!#Uw'4]O<f@O4Q6?Q4fQ4dQ4iQ4jQ4lQ!#Kz-NO2S6@!#Kz-6@O1S6AO2Q4oQ4pQ4uQ4xQ4{Q4|Q4~Q52Q53Q55Q56Q58Q59Q5:Q5;Q5<Q5=Q5>Q5@Q5BQ5CQ!#D<-!#B@2RQ5V!#AB%!sB4!#CP'TQ!#C0$!sM&!#Ad4!#@P/!wM$B!#@q+!#Ai%3!#@{0^f3!#@b,!s2-O4O4Q!#@\%!#>k^@Q3}O1O2S6CQ5lQ5n!#9tJ!#8rZ!#=s+!sSBpQ5lQ6C!#>H4!#7y$Q65Q!}3&m!s+$n!s+$!$HA$p!#6T$!#6L$Q!#6;-2!#6;%!#62&2!#6H&3O2S6D!#65-2!#65,3!#6574!#:u$6E!|k&!}h&F!#65%F!#65D!#6/1f0fUfVQ1MfLfM!#5}0!#5`$!#9A$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB213!#3b$!#4F$!#4[$3!s+$4p!#3z,G!#3z2JQ4D!#37$HQ4PO3g01M_S6I!sL06;Q4BO2S6JO1S6K!#4C$!sG%!#441I!vv$4JO2S6LQ3F!$Yj&!sT&6J!s:$S6M!t-,6LO1S6N!#4]%1000g01N:Q6JO1f0O4Q6M!xT']!tC+!#c1$S6O!sv$Q1^f1!}/%P!#PS%6QQ1^f0f!{h$R!s^,2!s8%S!tV&T!tm&6TQ6D!tL,[S6U!t1%f1n20!#h,&12!s-%!#Q>$j!#dK$!tk&6!$V_$j!s+$lf0!v50J!wD%VQ6;f1O3S6WQ1^Q6;Q6VO2Q2>!tk&KfIO2S6X!#o;%!$H>'!$It'Q2Hf0Q!$I^$NQ1yfJQ1!$I^'6YO!$I^-mfNfLQ6!$1`&H!#83$Z!#jJ0!sA&HO2S6[!$-U'6\f:Q3Fg01O;S6!w<'6X!w3+JfL!$gD+^fIfKO2!w&,L!t9%^!xn/6U!uT%!#9p+6@!#9f-6A!#9^%_!#9^C@Q6A!#9^&A!#9^0DO4S6`Q6_!#9a>RO2S6aO1S6b!#9d,!s7$cO2S6d!#9g~M!#Tb,N!#9K5!#9I1!#9?$^O4S6e!#8d`!#I2-!#O+'!yO&fQ5}O3S6gQ!#I2$61Q5wO3S6hO3S6iQ5l!s`&6gQ!#I;$j!#9D3!#K{@!#8n/S6k!#85Z!#7F%2!#7F%l!|n&!~j$mO2S6nQ1KQ!s>+!uT$oO2S6pO2Q!~{'!#7E6Q1Mf\fZfAO!#DJ$!#76~!#76$!$S[2!~C/Q3F!~D&MQ1yfI!~D/q!~D&S6r!~G%lfMfKQ6qO4S6!#z1$H!#3N$t!~J8GO2S6uO3g01OVS6v!$W1+H!$aq0Q1Hf0f0fK!$a`/12h!#5V%ZQ6ZQ6[f0!u?&HfJfH!~/'!~L$!#F8%fL!st$!$Zl'^f3fP!#=5$SfQO2S6wQ1^fTf5!$sy-RfTO!$sy&6fS!#9@+qQ1Ift!$bZ%r!$R,0qfpfo!$R,:UO!#|E$6x!#|c26fTO!$sH+lfkfjfifhfgfffefdfc!st06!$x&$6yfaf`f_f3!$SL$f[OOfZQ22fYQ24fs!$n8C1!$j{%!$id$!$#t&o!$5tE!$B?%feO2S6z!$#~$!s8%jO2S6!$Mz2!v&6N!u9%|O2S6}!$$0&6~O4S70Q!$P$43!$%3$S71!$$D8NfO!sw$7!s'$3O2S74Q6~!$$J,mO2S75!#~D84K!t+&6!t~<P!t,%!w@%78Q4L!t$+lO2S79!sz32y!sz&:!sM&gO2S7;Q3wO4S7<O4S7=O4S7>!$$qA4H!sn&?!$EK/!$+<%S7@O4S7AQ!$OU43Z!sH&B!tO&hO2S7CQ4MO4S7D!$%K=4N!s`&EQ74Q4I!u`+kO2S7F!u`4}!sU&G!sM&fO2S7HQ3]O4S7IO4S7JO4O4S7KfUQ22fTQ24fn!z]212\!~4$4Q!}_/OfO!}_%R!}h$6w!}V,QfS!}V+RfR!}V2s!}V&q!}V1pfofn!}V;!}:&!yr3RfS!}S-!}Q4fb!sq6R!~I&7L!%#M$f3!}X%fZOOfYQ22fXQ24fr!}ZSf0!tl3M!|Y%O2S7Mfg!tY6M!sC%NO2S7O!#A5,a!#A5/c!#A5$7P!#A5CaQ6!#yY&6c!#A50HO4Q7P!#A2>VO2S7Q!#Sm-7Q!#xi$!#A%f!#@T%!#@R+ZQ1Hf1O2S7R!#@L+!#>hEw!#?E&!#>c?S7S!#>T$f0f0O!wh%pS7Tf0f^O!#[_$!#=]~B2135!|3%M!#FW-!w0%SO2S7U!#YI17UO1S7V!xZ&W!xZC7UQ7V!xZ&7V!xZ1!~6$XQ7W!x]?WO2S7YO1S7Z!x`-YO!wY$[!#Ffk!xf4!#F:,!#q}'7\!#F?B6k!#Ua+!#DPIS7]!tR&6R!#Cf7S7^f0f_fafAO!#a>$!y%~!y%%!#zI$Q1_fMfOO2Q!wl;7ZQ!wJk!wG3!|}Mg01P3S7_!}&M`!zn'H!},$3!},'af0f_!},~!},0!w&%O!$|+$\fJf0f?O!$|4$[f0!tT&[!s+$]!s+$k!s8-k!s+1012kQ!#W5%!#VN%!#eG%!$=E-!#V0$!sT$!$='$Q!#f?,6:!s^0!#f#,6<!s^2DQ!#Y{,6H!s^%!#Yf'6K!#Sj%!s4%L!#Xd,!s:'J!s:$S7b!s7'N!#Sn,g01PZ!#Y1+7b!|+&!#Y1'6O!#Z\%_!#XY$!s]%S7cQ1_!#X@$!sO'!$?l$S7d!tM&7dQ1_f3f!#^6'g01Q<S7e!#XwCVi361npB0136!t^&7!%4S$VpB1136Q6WQ1_Q6VQ6;!#X^'6XQ6\f:Q4PQ!#W%-!u4'LfJ!#JL-!#V[$!sL&^!vU/7e!sC&!#Uo:6bQ!#UJug01Q\S7fQ5M!#UU,NQ5M!#UJ%!#UL7!#U<a6iQ5yQ!#TLUy!#TL,7g!#TLY_Q6nQ6pO2!yb%!#dO-!#Sv7Zf\!#Sv~!#SvN4PQ6rO2Q6sQ!#S=3!#S3%RHfOQ!#_J$!#gS'a!s9&S7h!ul$Q7h!$#|K!s%F4bO1!s$SS7iO2O2g01SoQ1IfkQ1PfPQ1yfK!#VD,7jg01UOS7kfPQ7jO2S7lg01W!#c=/!s?$O2O1S7mfGg01XG!sT$!#@y2PO2S7n!#@y2nO1S7o!#@y%p!#@yCnQ7o!#@y&oO2S7q!#@|-FO4S7rQ7p!#@|>TO2S7sO1S7t!#@|,s!ug%u!~@o!#`g'7fQ5S!~>1!s/%S!s/'U!~P$S7v!#`{'S7w!#a$8`!#`plp!#``$7x!#``,k!tP%y!sJ&7xQ6h!$,kL!#ru9!$1mHk!$1m5!#sWE!$0N$!$0C-!z|&yO3S7z!#4_'{!#s>P!s+$!$&\1_!#b8%1!#b8$7|!#N|%3O2S7}O2Q1KQ7|Q6m!#QX$!#sl&3!#R|$3f4!s>%!~u%yf2!t|/~!#s03!$&,:^f_!#bg$CfUO!uB%!#5o~B2135S80g01Z2Q4^g01Z]S81Q7jO1S82Q7nO2!$Kw$[=S83Q1c!#33$84!}[$!$LI4Q4eQ82Q84g01[!$U1$!~S%HQ81Q1Hf!#>P$l!sT$HQ!sy$!#Nz$012lg01\?Q7jQ7j!~i'jO2O<!~|&7qO<Q!~d;7tQ!~B'g01\l!wO&Q!wO-85O2g01]NS86!x1$_Q1cQ85!#Wm&!t]%!s7$S87Q85O3!xZ+85!$vL$!sO&7Q1cO!$0\$!s[%1yfR!t9/8O2!v6$!#3t\p-0!s%%Q!#3}4!#3w+QQ!$EW&]h!s-%^!#F4$N!tY&Q5SO3S89!#n,0!sl9Q89!#4e,OO3!$%+G!s+/!$${%4Q5_O4f2!$$q,1!sO;\O4S8:!$Bu0!#5_Ag01_2!#4UMg01_VS8;!sB7f6O6!#AVC7_Q!$=c/@Q3i!xV%<Q7y!$9Q,!#5~:!tJ:7O6S8=!tMHr!$:]+!$>@ap!sv$!$+>K!$,BD40O2S8>!$,=f!vF:8O6S8?!tZA8<Q5lQ8>!#9a47g!$>%$!#8rTi374__p1pB0137i384__p2!s4$8i394__p3!s4$9!}d986Q1]f4!#3<$f0!$<b$!#3+,@!#3h%f5!sI,cO3S8A!#9E$!s:$2Q1i!#|e$4!$-b&f9Q1^f6!%ho&_f4!#pJ+!#cM9!#9g5pB1137!s+$8!s+$9f0!#:v%^!#:k%yf^!t~/B!#5[%!#67$BO2f^f]Q4X!#B_%cO2S8CO1S8Df;f<fBfTfUO;p!#:f+!#:`Si3:!$<?&7pB213:i3;4z!$>?%3;i3<4H!s4'<p!#J#H4Q80Q!%/c$7mO2O;!#J7&FQ1>O1S8EO1S8Fg01`:S8G!#Gm$7mQ1X!#kQ$8Eg01a?S8HQ7lO!$zB%!%1k&!#g$4LO2O2S8IO2S8JQ2OQ2RQ!%Kx%!%gG1!s%$4sO1S8KO1S8L!#IL'8MO1S8NQ!%LJ$8NO2O3S8OO2S8PO2S8QQ1<!u<'<O1S8!s1$8EQ8RQ!u8%mf0!u7+1<Q2_Q1DQ1;g01bWS8S!s1%c@S8TQ1Dg01c^S8Uf0O1O4O3S8VO2S8WQ24i3=2bs!#xb$l00021113=!#yU%<g01d^S8XQ7kfRQ1yfM!yV,O2S8YO1S8ZO2S8!$,E+8\!%4t28IQ8!#S%$8\Q2>Q8F!u;&l!v}5Q1yfL!zc/]!t8%^O2S8_!ui%8FQ1RQ8Ff0!v''!sn,7NQ1N!%#e$8`!sa%a!s\$S8b!tq&Yg01f7S8cQ10!tZ/8_O3!tg58IQ8`O2S8dO2S8eO3Q1XQ1XQ8c!uZ$0Q8F!#Yl%8f!sd'O2S8gQ8gQ8_Q8e!zZ&8f!#Wi%8gO2!se$H!vD+O1S8hQ8hQ8^Q8d!$pU&<!sW'hO2S8i!#Ng2QO2S8j!#Ng18jO1S8k!#Ng$8l!#NgB8jQ8k!t>&8kO!#hb/GO4Q8l!#Na>UO2S8m!#n>-8m!#n>l1!#d85\!#d8I!#MN$~!#MF,!#>/$pQ7yO3S8nO3O3Q7_!$/0&3!#K\%!xY%o!#M_+!#i+F8p!#8r&!#aa$KQ1Kf0!#KA$8q!{>,1!{>/r!#8;$K!yz$qQ6oO2!tL$!#eY&!#8/$S8sf0f]Q1MO!$L8$!#YP~!#YP$8O8!y#$0Q1XO2O8!#5y$Q8HQ7kfQQ8]O2S8t!u;%u!$+]&8FQ8u!|X,e!}%$!#dq$8F!sh,!#37$vO2!}z'!#5-+f0Q8WQ24!#49:Q!#44$SQ1yfN!#44-!tX%w!~;'!#4'%8Z!#6A%8RQ3SQ!sF+gQ2ZQ8RQ8[!#=$$!s1$Q8[O3e!#6C'Q8S!s+$TQ1DQ8UQ8v!#65&xg01fT!u=$!un&R!tl'xO2!sm&8bf0!#OU%[!#57,L!sz$JO2!#5c&2\!#5p'6!v'2!vh,Q!#5I%!v9C!wX'yO3e!%0h%8JQ!%[r'8OO3S8zO3S8{g01h9!sD$R!s>$!tL'g01iZ!tE&{Q1X!tY$VpB013=S8|O5S8}Q!t/%!vW&}Q8yQ8R!%Cj+n!$&Z<!s+%z!$&`&!$$k%iO2S8~!$%4+!uF%7!%I5'90!%/L-!$&[&Q7MO2S91Q90O4O4Q!$+^17EQ!$,O:!$-V$9!#}y$93!$&m$7FQ7IO4O4S9!%-a976Q34Q4LO4S95Q36Q7<!$'x471Q91Q4MO4Q!$1&+!uO'3>!uG&6Q6zQ33!t=%7O4O4fTQ48fSQ24fm!%=3D!s%/!%=?=!s2$8M!#b$,98O1S99!#b>19:O!#bQ29;!%=>%9;O2O3S9<g01k@g01klQ4P!%]~,QO1S9=!%=9+!ss$!sY$>!sL&!%^g-98!sD'?Q8OO5S9@!%G0/!wC5!w2%!v|&:Q8[Q3w!%2_&!vZ+!xS&!#e~1~O1S9A!uL+2S9B!w%2O7S9CQ!%=/-9<O2S9!%VM'!%=/%48O2Q9D!%=/29<!%=/@!uS$O4O2S9EO!%=/,!s^$9E!$bJ$lXQ1I!t_'fm!}o&7OQ8z!#?O$8|!#4x%3QQ3Ig01nAS9FQ1?O2Q3MQ!s1$g01njg01o!w^%<Q9>f0Q7KO5fU!sx&48Q4>O3fTQ24O5fnO4!#ZC&!%>Q%9CO2S9Gf0g020CQ9GO1O;!#G++7OQ8PO2S9!#@A$!%k;&!|m'6|!#:Y$2S9I!#D6'9J!#D627N!#5Q&9J!#AK&a!#M/%<Q8aQ8aO3e!#612!~k$!#61+!sk'!%Pw&9H!s]&!%G%$!vZ&S9KQ2bQ7O!#5;01<Q9KQ8a!%QO/o!yx'!$8K3!$7p-7BQ8w!~<$!z>%7JO4S9LO4fUQ9B!$6D1!%i7H!}x1!}Q5M!}Q5N!}Q'!#JQ$9O!%QY/!%hB'1gQ!sd$2O3Q!||%4S9P!||0!u^0!$={,71Q7!%YE2Q9!%`U&!#6m$5Q7=!%=d$!uw&!}:3@Q!}21Q!$9\3!}/1OO2S9R!}/29BO2Q9R!}/4O!}/BP!}/+S!}/0OO1Q9S!%Q6W]Q7!#:U%!$<_+sQ93!v2&S9T!v_-!#9t1!#D+&O!$@D%9UO2S9VO2S9WQ3T!$AK,nO2S9X!w`1?!#:i;QO!%C_%Q7@!w[&DO4S9Y!%BFC!$DR%S9ZQ34Q96!%BF-!$CY'!#BM$T!u0$!#BM0S9[O2Q4IO!%Bi576Q9W!$Bm$79Q7<!v<%\O4fVQ9QfUQ24fo!%Qv;6}!#5O$9I!%^x073!#4,%]Q!#4,69U!#4,'^!#4,+_!#4,3!#3M'9_!#4,%!sB0!si&`!#4@'9`Q9`!#4@63!#4@02!#4@1]!s]&!#4@%3!#4@%aQ2bQ73!#4@4aQ9`!#4@/p!w~6!yy29W!x>,!y829!uB'!#A{'b!wq$9XQ!y3'!wX;!#4fN!#?r4!s+'!#?]0c!#4t4d!s95e!#5/&e!#5/$f!#5//!%_/'1gQ!sd$!%_R+!%_m-!t:$2O3!#5G%g!#5G;!}f89^O2Q!vJ9S9hfV!#?P5!&BZ,9iO2S9j!{I4!#5?0fO2S9k!#5?2QO2Q9k!#5?3f!#5?Ag!#5?'l!#5?/fO1Q9l!#5?WwQ7;!#5?%!#Gz'sQ78!#5?'m!vW-6Q3S!zD<77!zD3n!#5A,oO2S9o!wZ1Z!si&7LO2!#4D$!#5c'71Q8~!#3y%S9p!#58C!#7T%S9qQ34Q7G!#58/E!#58/UQ1yfP!#582rO2Q4L!#587?!#8,8P!#77$S9s!#7:3O4S9tO4fWQ9jfVQ24fp!#5Y;9V!#5Y%^!%`Q,pQ!z>$!yt4!%`QB!}w54!sJ4!s>48K!}N/u!s3/vO1!s$AS9w!}~'w!}~%xQ3|g021d!}e&!#JM/v!~$01c!sA-u!sA,!%`p'!uC/!#d{+!tF%y!%a%%9y!tF%zO4S9{!~_&!v\$!%a%%22VS9|Q1;Q9!#TL'cO2S9}O3S9~Q2<Q2!&4p2:0!~5BxO2S:1!~53jO2Q:1!~54x!~5B{!~5':2!~50xO1Q:2O3dQ4!~2C!}]2!#8o2s!}Q,!}L&9oQ!|e'!zi%f0!zh;!%`n&!vc'g023C!%`]'9j!%`v+9z!%`v,9jQ!%`k5:0Q4?Q9~Q9iQ2;Q21!%`f%9z!#bs%2;O2Q4@O9O4Q9~Q2GQ!%`Q'!tO&rQ9}O3!%`L0!sA%!~?%WQ88O2O1!sM,!$aj,!#3J;!s+$4LQ6!%mz$Q!#4[+!$_+<S!~_$:3!#5J'!#Wb-9q!s^4!#3A&S!$X:$S:4!#61,!t;::3!#6U0!#6R,rO2S:!$_:97C!#5g$:!x{'6xO2Q7B!sc+qO2S:7!#5:+79Q96O!%`DF8~!t%&8Q34Q71!#6j-!#7z'!wQ%X!ud$!#6j1:9O2Q7G!#6j6!u5,!#:3$S::!v-0:!$0v$7:!u=+pO2S:;!u='6Q7FQ7@O!%`w&ZQ!%`w'!~D5!$e~5i3>2KzpB113>!%`v'!yr/VQ85!yr+S:!%04$!#l,&!$,7+1c!#Dh%9}O2S:=O3S:>dS:?Q:>!%}m%:!$k&$!t0$2J!#ad&!t3$YQ1yfT!vT1O2f0O2S:@!%1N-1!$0M$6!sm3!w$$1cO2S:A!$GX%!#h}$!$|0'J!$|0%:B!$}d'1Hf2f1O3S:C!#oF%:D!s>&1f0O3S:E!sd,!$|6$:F!$JC$:G!#nw%:!$zW$Hf3f2O3S:H!$JI&23h!$JFDp!$JA-:Dp!$JA,!%dX'!v@%ZQ1yfU!v@3S:I!%<u%S:J!wP&!s9$O3S:K!y\$]!wg'!ss&f0O1!vJ%3S:L!sC%g024HS:M!sK%f1O2Q7i!sK+N!v;'O!t0'!sO'0!sO1P!t931!t9-Q!vO'Q!sl32!sl1R!v`+4hf0O1f1n211!v^$1!v^,i3?1w!v]$?Q1<Q:O!vT$?f0Q7kf\Q1yfW!vK/S:S!x-%T!tL2Q:S!tM1U!zl&1af]Q1yfX!sm,S:VO2S:WQ1HQ8!&PT$hf0!sw'W!sg&XeQ1`f\Q!sS%YfRQ:V!#u-2]O2S:Z!#u-1:ZO1S:[!#u-$:\!#u-B:ZQ:[!}?&:[O!#u-/SO4S:]Q:\!#u1>aO2S:^O1S:_!#u4+!s7%`O2S:a!#u:dg026NS:b!#Pd&kfmQ1yfh!{-02S:!%[b$!tT&:cO2Q54!s4'M!sc,oQ1yfj!sc3d!sc$!$+|1!$-Y41!$FA<7v!$QY>!$7m/[!$828!%:R8ZQ1Hf5O2f5!sZ-5!%T=/:eO4!%$vr6O2!$G4$:f!#xl+6CO3S:g!$G7-:fQ62!$G7b!$7tC!%:\$f!$G75!t6Q?!$jgF!%;l6!%=7W!st$8!$8'&S:h!$72AnQ5y!u\/!$6}Z@4__x5pB013@!s+$7!s+$8S:i!{:9!$I?'3!#||$:j!#C1%4O2S:kO2S:lQ1KQ:jQ6oO2S:mO2Q1]f6Q!%=z$]f8!%>5$6!{e$1]Q!%Mo$yf4!#5P-!$G>$Q:n!$7%$!$6rQ@!$6x-S:o!$6u'm!~T'fjO2flQ1MfifjfmfQfafcO:p!#~Oh!sn$!%>/E!%'^%Q:Y!#7s%p!%zr&`!#8\$Y!v2/qO2S:!$[V$!$Y]8J!$:}$2Q1nf}f^!#:6$Z!si/sO4S:tQ1oQ1HfZO2S:u!%-B7XO2S:v!#A='?!#A=,!tG8Q1c!tH+|f]f[Q:q!%:v'YO2S:w!t68WO2S:xO3!$13+!$1'$!$4,-:s!#6v$y!z7%!#J;+Z!yX$8`O2S:zQ!$1D4_O2S:{!#;<2{O1S:|!#;<%}!#;<C{Q:|!#;<&|!#;<0UO4Q:}!#;988C!$1:'8D!$15g:bQ!#9q%!#:H&d!#:V:qQ1yfl!#:V2~!#:V5Q8pQ8sf0!{q$!$/6k!{eI8!w-$!#K?'yO!%$#&:z!#WN$>Q!#Oz6Q1yf[!{:-;!uK$O2!sS$qQ1If}!#Q=D!#\a&fsO2S;1!#QG$!s8%x!#P9=!z9+\!vs&;!#QN6!sd+9o!#Mz$;3!#Q_;\f!$<<$;!#Q_&S;5O2!#o'0{O2S;6!#O,8:7!t1&7!tz<^!s}%!'/=$;9Q:8!t$+zO2S;:!#P%35!v-/uO2S;;Q9qO4S;<!#QtE:!se%S;=!%1G/!#UM%S;>!#R,-!vJ,X!sE&?!#R>/a!vC$!x]/@O2O1S;AO2Q::!#RA?:!#RA%;B!v:0;4O2S;CO2Q:6!u\+yO2S;D!v$49!sh&!#cg%ftO2S;FQ9Z!#R_'cQ2<fbQ24f|!%-j0012g!#5,3!xe&Q;0!yY%S;G!x}0[!s=%!#5'$;H!#5'5!s?$I!#5'1;IO1S;J!#5'$;K!#5'B;IQ;!#~m$HQ;J!#5'0VO4Q;K!#I>>dO2S;L!$?I-;LO1!#5:j!#4s'pQ1yfk!#4s1;M!#5X-;M!#5X:rQ1yfm!sc1!#5U61!$@b_!$@Y17zQ5p!$@T1!$@{1w!sH'!$@_Q!tw&!x_%!y\+1yf0!uZ,f!u^$!ye00!s:&!$@T4f0fnfm!#8@~!#8@C;G!#8@';H!#8@4!|9+@!#5y$!#80-~!#80D9ZQ;F!#4v$!~6,!#7w<!#7+%NO!#7w6;B!#qM>!#:7-]!#4X-O!u,%!#b54|O2S;P!t}0;=!ti<_!sm+;>O4Q!#8X'!#6$&fv!#5a%S;Q!#7EE!#;4%S;R!#7E/7!vK%S;S!#7E-!#:X'!#74$bQ!uK$1S;T!#6=%!#6}4!#:$2!v9+!#:#&U!uB$:8O4Q;:Q!#9I$O4fdQ2<fcQ24f}!#6G4f~f}f|f{fzfyfxQ;CQ;Afuftfsfr!%Jr$fnfmflQ;2!%?e4!%I|%^f]Q;@!'>}-!#6Z+:^!#6P-:`!#6H%V!#DMC^Q:`!#DM&`!#6H0WO4S;WQ;V!#6K>eO2S;XO1S;Y!#6N,X!yW%Z!#Dei!#D$$S;[!#6$&~!#66:sQ1yfn!#66CS;\!#69E!%i6s!%5X&S;]Q6kO7S;^!#S|';^!#R]H!#6H&!$sg&!v7$_Q6RO!$s|,!wD$`Q6P!%&@6f0fpfqfgO!%:Mj!#6;GQ!ya;;YQ!y?h;[Q;\Q7]Q7^f0fmfpff!uX~!uX~!uXA!#`5?QQ!$~y:!$pi52!#`82!#_\;f1Q!#_^i6gQ:gO3S;aQ5yQ6i!#_2c6kO!%sx~!&4p'!sSAk!#_2Q7{!swA7z!%cV/!#^]Z!#^U/!#^I:6lQ:kO2Q6nO!#^#&P!#3R-5O2Q1^f5!#^/-Q1cQ8!'T7$Q8@!%$j$!#]yX!#]p'nO2fpfqQ1MfmfnfUfefgO!&'#$!#4P~!#4P~!#4P81!%Gt@!|iWw!$vX/S;b!#9L+b!yLC!xw$^f0!&29'1!s0$!x0/f0fmfd!#H:~!#H:4!wS~!wSe!~39;]!wmH!%3q$lO2!~;+S;c!ww,c!wwH]Q;_!w}&l!}M';`!x,&lO2!x/4ofc!x/~!x/6f!#L]$!%`v&]Q1yf_!#Bw-Q1^fbQ1yf`!s<3cf_O!%HH+Q1yfa!#P4,!$%z'f`Q1yfb!sd-!%H`%fUf5f4f3!#Vy2gO2S;d!#Vy2dO1S;e!#GW%f!#VyCdQ;e!#Vy&e!#GW0]O4Q;f!#GT>kO2S;g!#Vy/g!#VyuwQ1yfr!#Vy2h!#Vy/h!#Gi:yQ1yft!sc3i!#V|X!|O9:h!{V+!%Y~J!#:Q&^f0Q8r!%vj9f0ftfrfD!#C~~!#C~51^fdfb!%`04hO2S;!$vL2;jO1S;!$vL%;!$vLC;jQ;!$vL&;!$vL1^O4S;mQ;!$vO?lO2S;nO1S;o!z4-n!#N_$p!z7rxQ1yfs!yR3q!#N}%r!z:'q!z:;zQ1yfu!sf3s!sf&tO2S;u!#O-0vg027?Q!z^&g027`S;w!w5&5!%/T$O!'Q|$HQ;s!#\L%50g0289Q!t%&O2Q;t!#3F+g028V!sB%Q2Zg029=g029cO2Q51eO3Q1]Q;uQ1_Q;t!sf'2Ag02:I!uA,{Q1yfv!#Q@5S;xeQ;xQ!#I88!%Tz1S!$&GJ8:!$&G2^!#I#E!#?S\v!tC$>!%:;-!~21!%8D^!%Vd$!&+@+!#bc&8>O3!t=9!%Hlb^f0!#FO$!#3]&Q1_Q:mQ:lO2!&6w'!#FT@f0fxQ1MfvfzfGf_!%H+&Q1^fyfuO2ei3A2H5pB213Ai3B2H!#3F$Bi3C2H!#3j$Cp!#4`~!#4`'!%gg+b!#j+$yQ!#3N:;oQ!#3+g;rQ;v!{ZIQ!{ZE!&F=8]O4!#Q[bpQ5y!#O/+!{'C!#:f,!t<W!#Rc%!%_3S7_!#P%,8!%QQef1!%Pv&1Q7~O!&Dr&1KQ6EQ7}!#Bv$R!$BT$4O3!#OPLf0fwQ1MfufsfBfEf\!&D{k!{NNO6i3D2H!%A~$Di3E2H!%B@$Ei3F2H!%BZ$!'hU$!&Xp$!$QK$3O_Q;5!%&V7!#iS,[!v;$!#{A$!sR,!s+$]i3G2E!u=$3G!s+$>!sD,!s29013>Q!$G%$:!%lF$Q!$IH::@!%lf-!$Hv1:A!%lT%!xO%!$Hc&:B!s=%;wQ:C!+9H';z!s7$EO!$KU&:F!sM$S;{!#5b%;{!sH$H!sY'g02;mS;|!&EXQ;!'-^$!&EX%Q:J!s|$KO1Q1<Q1]!s4$LO1!s-$N!tm,}!s7$P!s?&QO1S;~!tg'~!s:$R!tg-<N!$FC<p!$F>';}pB113?Q:T!sh$UO1!w&'W!ty$wQ8AO!x}%hf0!sJ$XO1eQ!$E7&!$Ct::_Q!$COfQ:iQ!$7],l!#I-&fiO2fkQ1MfhfiflfPf`fb!$7]k!$7WF;wQ:pO1!&J2&JQ:r!$Oo$<0Q!&J4:f0Q:tQ!$6i3!$6_'gf?Q3F!%q<+<0!zf+!#C?$1`f^Q:sO2S<1!#CY%!xp'!sI'!tU%3!{'+2JQ!sR%2!%tl,Q;|!t~'f0!%kw2:wQ:xO3Q!&?XE[!&?X;:uQ:v!&?X,ZfX!$R['[fY!&?X'!#n>$!&?X/`!#R\&aO2S<!s2$d!&?X,;y!sm&6fcO!&4z/p+01E!&4}$p+01C!&5$/p+01Bp+01Ap+01@!&51:e!#Ex%!#uK16fd!s?%f5f4!#to+fwfv!#tm$Q6y!#tn%3!#tp$fkOOfjQ22fiQ24p+01D!&4rR!uL,@!#{nEqQ;!$mv%!$2$+sQ;9!#{L47!$44;^!#zC$S<3!$^mD;8!$^m;}!s],!t@%R!#{[;!sh&O2Q;SO4Q!#|<'!#zO&fw!#z?'!#{XD!#~f%34Q;E!#{D/B!#{D/!%SX$O1!#z\%!#{A5!#}[0<!$bU$!#}L&!#}4$O4feQ22fdQ24f~!xI2!&=:8_f_!#[5%!{J$<!#Zz+fa!#Zm,bfb!{>5D!{>,B!{>4!{9%f~!{;;d!{;9bfc!{;-!{94fr!sq6b!sX&!#}@$3!{P%fjOOfiQ22fh!{R&C!{RS!%#[-;!%#[&Q;T!s<-N!s<'!#V]1bO2S<4!#V]1<4O1S<5!#V]$<6!#V]B<4Q<5!#V]%<5!#V]0XO4Q<6!#VZ>fO2S<7!#]e-<7!#]ei7SQ7Tf0fn!&;n~!&;n2_f]!w,/8C!v{/8D!vs&8!%QxCCQ8D!vs&8D!vs1YO4S<9Q<8!vv9;dO1S<:!#Xw&eO2S<;!vmg!#{]%ofq!&9^~!&9^:]!~`$!un;<:Q!u[i`Q7af0fo!&83~!&83=Zf0fO!&83>!#I}Nn0112g01!$u+$!st'!sJ&gOBOBi3H3sfE!s=$HOB!s-1i3I2RD!s2$Ii3J2R!uw$3J!t[,!&9hB!tO9!sJ&!tO$!t@1!t$%i3K3Rsp!s9$!+6{$!#8`$]!s+$^!s+$_!s+$`!s+$!+9l$!+/J$!+:+$d!s+$!+==$!+9E~!+9E~!+9ECi3L2I!t-$3!st%Xf0O!u^%Xo").
Qed.
  Lemma L_988 : forall m (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x23 x24 x25 x26 x28 x30 x31 : word) fc K
      (ws : list word) (big : list Z) (lo a r rp z zm e : Z),
    midw K m fc 0%Z ->
    u32arr usegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    length big = 128%nat -> (forall i, (lo <= i < zm)%Z -> znth big i = wval ws i) ->
    (forall i, (zm <= i)%Z -> znth big i = 0%Z) ->
    (0 <= lo <= a)%Z -> (lo <= r)%Z -> (a <= zm)%Z -> (0 <= z <= zm)%Z -> (zm <= 128)%Z -> (r < zm)%Z -> (r = 0 \/ r = 122)%Z -> rp = (bv_unsigned sp + -1056 + 4 * r)%Z ->
    (forall i, (0 <= znth big i < 1000000000)%Z) ->
    (-2^20 <= e < 2^20)%Z ->
    prov_R (K_p1 K) (K_prefix K) (K_pl K) r big a z e ->
    ffp_H o0 w fl t (K_p1 K) (K_prefix K) (K_pl K) big a r z e = Some (o1, ret) ->
    evt usegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 (K_p1 K)) x19 (Z_to_bv 64 (Z.lor t 32)) (Z_to_bv 64 e) (Z_to_bv 64 rp)
               x23 x24 x25 x26 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) x28 (Z_to_bv 64 t) x30 x31)
          (K_Ft K) (Z_to_bv 64 0x2c4ec) fc None m (seg_rom usegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_fmt_fp_t988 ()) [] "#&$Ap%1p%2p%3p%4p%5p%6p'2p'3g0027S10g002ZS11g0038S12Q!s%1g003]S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g004BS1;Q10Q11Q15!s\%<O1pB1000Q1:!s%^!sz%!tB$=O1S1>g02>7g0065S1?Q1:O1Q1?g006US1@O1Q1@!s%5g02?Zf9fOf:g00C4S1AO4g009kg008OS1BfPg00;FS1Cg00;cS1DQ19p,2spO2S1Eg00<MS1F!vF55PS1GQ16O1!s$/S1HO2S1If9!t6$<kS1Jg0000S1Kg00=ES1LQ1:f:O2g00=eS1MQ!s%~!s%~!s%~!s%~!s%3g00>DS1N!x&%OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1U!xS,V!xd1!s$GS1W!s/'XO1!s$~!s$vS1YO3Q1JQ1KQ1LQ1@f:O2Q!s;%@g00>cS1Zg00?>S1[f;f0!{D$?ZS1\f0f6O2O2!sd$@g00@6S1]f=f1!sJ$ASf>f1O2O3!#3:$i201ipB1120!}x$[f7f0!sd'Q1]!sT%Q1A!sW'!sR'ZQ1[Q1Af<O2Q1[f<f;!tD%[f=f;!s/'9O2!sP,!s<&;f:!sP';g00CRS1^!~C$8O1S1_O1S1`O2Q1\f?f<O2g01]NS1a!t`%f@!tY$!s3,!sa%G!s+'!s%%!#6M%bO1S1c!vr,dO3!uP'f@Q1CQ1Ig00JiS1e!so$4O1S1ffAO2O2!w0$!u2+Q1]fFf0O2S1g!tj$Q1g!tJ'!s%;G!s+-!tk+!tz22!u-12Q1bO1!s$Z2O2!wb/g02ABg00QTS1h!tz'!v7&i!u2-G!s?/jO1S1kO1S1lO1S1mO2S1nO1f?!wW&Q1nO2O2g02A_g02CIS1ofIO1g02DjS1p!s2&FOS1qfIO1fDfGfEfBf@O8!w?$;g00eaS1rQ1?Q!#9<%O2S1sO1S1tg02H0S1up,2o0p,1wp,2flp,1tQ1ofJO1Q1p!s,%qfJO1fHfFfEfCfAO<g00ETS1vQ1sg00fmS1w!t1-p,2o1p,3retO4O2S1xO3g00P4!#9o$1!xW-E!xN&EQ1hQ!vH&!zX$yO2S1zO2O2S1{eQ1{Q1Zg02IPS1|fbg02K8S1}fLO!|>$Zg02LZS1~fM!t,&!#<N$jO1S20O1S21g027`S2!|z+DQ20!}2%^Q1kO1O3O1S2!{R%:g02N2S24g02N\S25fNO1!}P$24p,1Ff1O2S26!~4,11k!x|$1!tY%P=S27Q1Bfb!{^$EQ!#<P3!xx$5O1S28!ym1S29g01:?S2:g02Q[S2;g02S8S2<g00JCS2=Q19Q1AO2S2>O1S2?Q2:Q!sL$TUS2@Q1Xg02V2S2A!v<&!sE$Q2<Q!sa$p,1wO2O1S2B!s@5tO2S2CO1S2D!sC'@Q1Ug02WUS2E!sw:2fl!sx%F!sA2!}k1G!}D1!}J/2!s24!|1%2GO1S2H!s2%IO1!s$>!tO$J!tO2g02Y7S2K!u/%O1!sE5ZYS2L!sE:Q1q!s_=\;S2MO2O1g01?GS2NQ2;O1O3S2OO3!s$64Q1ZQ!y+>!v9'!ui%PO1S2Q!uU/S2R!xW+]aQ!xj%S!wl-Pg02_>S2T!wl'!t`'!tK=!w:-!t;3U!t$-Vg02``S2V!t$4!s~@!uH+H!wo1S2W!t'-Wg02bCS2X!t'8g02cfS2YfbQ2Mp,3fl0p,2j1p,2j2p,4lbfwp,1Bg02eES2Zp,2o0O1p,5junk0O9!~k$!#3u'p!#37&[!s2&Q1^!w8&[!#;m$!sT/q!sT-q!sT'!zX$!sQ3!yx'Q1\!s2&Q!#4k$!sI$JQ1@Q!y|%!vC$^!{f4!#:;1!~r1!s$+S2\!u9+O3!tw-o!tL,!s2%!#90%!s$9g0073S2]Q1BfcO2fBQ1|fdQ1}fN!sl%ZQ!sC%e!#6Y&fdS2^g02h@S2_p,2m0fe!tO$g02igS2`Q1B!s=/!y%&e!#5T9!u[%jO1S2a!y13bg02kCS2cQ1}fO!s<$!xv&loS2d!s}$g00KFS2e!t&$!#>U4!#3P14O1S2fO1S2g!vq7hO2S2iQ1I!{3/eg02nIS2j!~V5ofS2k!~q%!~Q,lO4!uj+2k!s[+p,6canary!sT1mO4!wT,!x5$~fQ!#:V$21Q!#9z&Q24Q25fR!#9p&6!#DB/1!t{,fQ29!tA'?!|h-XQ2AfPO!#7X,!#8@'!#8+/Q2E!sM1!#7m'!#6M2Q2K!sP%!#6%42L!s@;1q!s@,!#5qCfQ!#5=&Q!#530Q2T!ts'!#5-8fQ!#4b0Q2V!sW4!sU1!#44/Q2X!sU:Yff!#4&@Q!#3}EP!#3},PO1Q!#3u8!sL,!s2$!#3u>P!#3u,P!#3u8!s=$CQ!#3;$P!#3;5P!#3;,P!#3;A!~q&gO2S2n!zF%f0Q2n!vA$^Q!~u'h!~^&!~p,h!~p/hQ2bQ!~:%R!~:+Q!~5%hQ!}=4hQ2jQ!|k-h!|k$!|M7T!|M;U!|MDi!|M?S!|MIS!|MLS!|M<S!|M<S!|MLi!|M?S!|M?i!|M6S!|M=i!|M6!sU9Yfi!|MeS!|M-S!|M<!sL,!s2$!|M?S!|M-S!|M9S!|M/S!|M6S!|M-S!|MBf2i223_H0pB0122i232_H!s2$3i242MI!s2$4f1f0O2n201100001012!s/$00i251!sW%5!sK20!sK,!}[&bO2g00MdS2oQ1tQ!#OH:MO1Q1p!s,%qfMO1fKfIfHfFfDO<!s_$JQ1tf0Q1xO3i261o!tN$6f2Q1;Q1@Q1tg00D0S2pg031ES2q!sh$FO4g032eS2r!tG9N!tG%!s,$qfNO1fLfJfIf0fEO<g00KcS2sQ1sO1S2ti271xi281zn10112700021012800S2ug034G!uVVO6!uU%Q2u!uV$Q2pQ2q!tW$GO4!uW%O1g00YPS2v!s6'!#ZK'!s5%!s[&MfKfHO4f0O3!v8'!sI3OfMfJ!sI'!tF$!va'f1Q!vF;!yk$!{W%!{8%fQfOfNf0fJO<Q2t!v/5Q!#Sq%F6S2wQ1Bg035kS2xp,2m0!uE$GOS2yg00HiS2zfh!#3k&IO2S2{p,2gpp,2tpfgfffep,2sp!sI'CQ1IQ1eQ1ffOO2O2S2|O2S2}fdfcfbfaf`f_f^f]!sV'!|/&f\!#Aq&37Z!uP%^!#io$2~O2S30O2S31!sJ%fJO2!s0&MO2S32f[fZfYfX!tR6L!|g&WQ2CfVfUOOQ25!~{%=!#Q10!#Q-4!#DV32aO1S33!#DL334!s702S35fTQ2sQ1:O1S36fig00LES37Q1BO1O7O3S38i292HHpB1129i2:2HS!s2$:f1!y28PfNfKO4Q1vQ1@f0!#3n$!zZ%!y/R1!y/$!xr&UVS39Q1:g0387!v_6M!x3$3:O2S3;!w<&NO2S3<O2S3=Q1:!#<7$f0!#:B&e!sf0N!sf%>fOO2S3?O2S3@O3i2;1bpB012;Q39Q1@Q3:!ul':!so+f0Q1D!s1$!tE$!sh$!#a?$2Q3@O3!sg$8!sg%fN!sf5Q3>!vG$!sT02v!sI1:!tq'BO2!t=&!uR%Cg011^S3DfNg013IS3E!s0$4hS3F!t8$!#g-&RO2S3GQ!#gF'@g015OS3HQ3GO1S3IQ1`O3S3Jg015oS3K!sa$!t|%KO1Q3H!s]%O1!s?$Kg016T!#9Y%3Hf1!sI$f0O1!#hN&f1f0O3g0171!#85$O3i2<1y!uY$<!s+$7S3LQ3GQ3I!uh$@Q3IO2Q1YQ1`!s7&1`O2S3MO<fGO4S3NQ3JQ!uO0:fTO2S3O!uO-Q3HQ3OO1S3P!uJ&QQ!uE?3LQ3OQ3P!tR'P!tR+!tG$IO4S3RQ3QQ3Fg017TS3S!tI$<!#={'2S3T!#o9U!s%~!s%~!s%~!s%aY!#5J2!s$~!s$~!s$]S3U!#CL$3HQ3TO1S3V!#92&_!sF%WO2S3X!{t,3S!{o$\g017lQ3TQ3V!{l'VO2Q3UQ3W!s7'WO2O<p,4J256O4S3YQ3Xg018NS3Z!#3j%UO2S3[O1S3\!#E2%3HQ3[!#9e$]Q!sN'p,2o!s9$^O1S3_!sQ-^!sQ%`!sQ0!|n$aO1S3b!sQ-a!sQ%c!sQ':fYO2S3dO1S3e!sN-d!sN%fQ3Z!v3&g!sD'VO2S3hg0193S3i!#kz&!#<F$cO1S3jO1S3kO1S3lO2S3mQ1\Q1AQ1iO2S3n!sm'l!#Ga%A!#lg%!sS%oO2!#Nc'000S3p!#H=&!sd$qg00N]S3rg019[S3s!s`%f1O3pB!#GL$=2HapB012=S3tQ3qQ3r!tA'!t'/!sF$uQ!u7%!#?o$vQ!tl+2~!tl2!sH%w!tl3x!t/&!tW%2~!tW,!tQ'y!tQ1w!tQ3z!tQ&1mO2S3{!tQ,1m!tQ,n!tF3|!tF01m!tF5}!tF0!sh0!sF$~!tF'yO2S40!tF-y!tF,z!tF241!tF1y!tF442!tF1z!tF243!tF'^Q!y?$44O2S45!tN,44!wA2!sH%6!tY37!tY044!tY58!tY0!sh0!sF$9p-!#|s$!s%-2:g01:_S4:g01;KS4;g01<7S4<!#>:$>2S4=!sR$TO2S4>Q!s?'<`S4?!s1%=I!sG$fO2S4@Q!sU&SO2S4AO3!sW%Q!sR$Q!sE,RO2S4BO3S4C!sH'!s?%MQ1N!}B$4D!s9'NO2S4EO3S4F!#UW$g01>[S4G!#W$$4:Q4;!tf+]hS4H!s1%^Q!se$F!#Rr%S4IQ4>!t`<QO2S4JO3S4K!sH:PO2O3S4L!u#1OO2S4MQ!to%N!to%Q!tj%NQ4:!#Vw$Q1?!s2$g01?gS4O!sf$!s+,g01@ES4P!#N1$5!s;,cS4QQ1@f5O2f5Q!sG&O4O4S4Rf2!s7,f1Q!s{4Q!sa%3O2S4S!sd/!s2/S4T!t>'!s\0!zB$U!s\=VO4O4g01AAS4W!#PH%1A_S4Xg01BCS4Y!s;'BnS4Zg01CMS4[Q4[g01CmS4\g01DMS4]Q!sQ&Q4ZQ!sG$Q!sB$E1S4^!u|%E\S4_!w2$!uB$`g01P3S4ag01J:S4b!u+$!s+%!sM%2!x`+cg01FfS4d!s>$HO2S4e!yV$J]S4f!sY$!sA%!z{$g!sg'GQ2f!sg%h!#[}$g01GIS4iO7Q2sQ4[O1Q4X!u07Q!uG9Q!uB$Q4hg01I0S4j!t8'lO2S4kO4Q!t&ekg01F?S4l!uJ'`O2S4m!t&&S4n!t,a!t~$28O2S4oQ4lQ4h!u+Ig01GiS4p!tAV!u=%AO2S4q!tA$o!tA&g01_V!s`7f7O6!vfc!tD%!$0K@!#p},!#}<@S4rO2S4sQ4lg01HMS4t!t3$c!t6&2hO2S4uO3!xqhcQ4jg01IWS4v!uB-iO2S4wQ11Q3kO1O3S4x!t=4!wfW!w[%`!yx+y!sVB`Q4jQ!th&wQ19O3S4z!sd&O7O8!s$/g01K@!ss,\O2S4{g01Kbf0f2Q2vg00R1S4|g011>S4}!#]>$!s6$LTf0f2O2Q4}O3dg01M!#;5$Af1O3O4S4~i2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1pB012Ai2B4__x2!s4$Bi2C4__x!#TB$Ci2D4__x4!s4$Di2E4__x5!s4$Ei2F4__p!sl%F!#<{51JQ1@f0Q1CQ1Cf1Q1HO2!#Vz%3O2!#Xu$\f4f5O2Q1[f6!~A$Q1[f5f6O!$:h,6O2S50!$:|$[Q4rQ2ef6!z%$O2Q1\f7Q3o!sV/7O2S51!s@%!#g>$!#?a-!s+D12A!s+$B!s+$C!s+$D!s+$E!s+$Ff0Q1[fdfcO2f_fbfdQ1EfafPfRfSfVfWp,3GLOp,4SPHIO=i2G7__arith!wE$Gi2H8__sat257!s8$Hi2I!s8'8!s8$Ii2J!s8'9!s8$Ji2K!s8&60!s8$Ki2L!s8'1!s8$Li2M!s8'2!s8$Mi2N!s8'3!s8$Ni2O!s8'4!s8$Oi2P!s8'5!s8$Pi2Q!s8'6!s8$Qi2R5cstr!sk%Ri2S!s5$!t4%Si2T!s5$!tU%Ti2U!s5$!tv%Ui2V4cstr!s4$Vi2W2J!s@%Wi2X3LW!s3%Xi2Y3LB!s3%Y!y6$6!#[<&;O2S52Q3DQ3:Q3E!s+$!#Xd$!#WI$YQ3XQ3\Q3]Q3_Q3`Q3bQ3cQ3eQ3fQ3gQ3hQ3mQ3pQ3tQ3uQ3vQ3xQ3yQ3zQ3{Q3|Q3}Q3~Q40Q41Q42Q43Q45Q47Q48Q49!{8,!#B}0Q4KQ4N!#AU'!sB2!#D7'LQ!#Co$!#A|;!#@z6!#Ar%3!s6'Sf3!#Af-!#Ac2!s2'Q!#@L%!#6n;!#;|D!#68\c!#7+&!#7|ClQ!#>c'!#8rbs!st$!#9|$`Q!#9qk!#8&$!#9Nn!#C^-`Q4eO3Q!#C9%gQ4cO3S53O3S54!vcH54!tn$!#9d4Q4{Q4~!|R$>!s+$?!s+$@!#89$!#81$!#8%$Q!#7N+[f2!#6z%!#6A&2!#7/$2!#7O$!#6u+2!#6u,3!#6u0!#85%4!#85-5O2O2S55!#Oy$55!#75D!#6{1f0f_f`Q1EfSfT!#6V0!#69$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$!#4C'!#iA052Q3C!#iB$BO3e!sE&3=!s5%g00\5S56g039TS57Q3;Q3<O3S58g03:@!s6&!s~,58Q3BQ1:eO3g00_TQ1BQ!#r_'Q2zfjQ!#rG/ifhfg!#rG:Q!#kZ$S59fffe!#rH-!#rD+UO1O2S5:f^Q!#q~'LO2S5;Q3Af]f\f[fZ!sU&3>O2S5<fYQ2CfXfW!#qk$UO1Q35fVQ36fkQ!#pZ%g00X:S5=Q1=!#\P,!#r07!$7Z1!sG;!s/+7!#Eg,5>!s3/?!#F/35@!s95Ag00X]S5BQ1=Q5AO2O3S5Cg03;_Q57Q5=Q20Q1^Q2aO1Q5B!s4&!sp$2O3!sF,1GQ2PO1!sK0?!sK333!sF0>!sF%O4S5DQ1fQ2yg00aeS5E!xk$!s+?g00bR!#th$5FQ1vQ1:fWO2Q5F!#t'%:faO2S5G!s8/gO2S5H!sm'!s]']!s]&S5I!sP'!yi$O2S5J!tH1!sY'^!sY+K!s8%Q3@O2!sL2Q5<!sM&O4!tQ+jO2S5L!uL7!t&'_!t&+M!sn'9!t&4f[!sL+N!t&+iO2S5O!s|8Q5;!v;1cO2S5P!sL32C!s}+Q!u,&36!wO=!t['`!s\+R!v^+s!v^$S!sQ3\!sQ+T!w3-t!sS$U!u1931!sZ+V!sl&dO2S5W!t&3Y!sN+X!w8,Q2{O2S5Y!u6>Q5:!v;1fO2S5Z!t,3Z!t,+[!sP+hO2S5\!u-:A!s|1bO2S5]!s|3X!s|+^!w8%O!$7Q&!#~:3!~m'!#}_35_!#3v1O7Q!$'n%>O1S5`!t:$>Q5CO2S5a!#Me$5`g00c?Q1BQ35O2Q5aO3dQ2vQ4|g00dAS5b!#N6+0daQ5CO1Q5b!sL&1;Q1rg00fAS5cQ1@O2S5dO1S5eQ1vQ5dQ1wQ!s?$Q!~:$O4O2S5f!tI&eg00gM!sx&fO3dg00h>Q1:!~8%i`g0010Q2y!z:=!s+%^Q5]!w&%5\Q5KO4Q!}i,!|M&f0O2S5g!wd32}!}S5kO2S5h!t01!{8&!#9F5R!#9F$O2Q!{2$!~43!xu+2!xu'5WQ!|eJ!#4e%S5iQ5SQ5IO4Q!|+,!{k'eO2S5jQ5[!sw$!{HA!#;#'V!yG%k!tb+HQ5NO4Q!#3>:!#;I$PO2S5l!sZ+PQ!|p%!zk'VO1Q5_fWQ36fl!zB,O2i2Z1tpB012ZQ56Q57Q5<Q3AO3Q3@f0O5g01f7Q1@!t8+O1S5mQ5m!w%%Q2efNfP!#=L$nQ3?!#~R&:!#AZ$Q5mO2!#~L0@fSO2S5o!#~L15oO1S5p!#~L$5q!#~LB5oQ5p!t;&5pO!#~L/HO4Q5q!$#j2UO2S5r!tD3rO1S5s!tD&t!tDDrQ5s!tD's!tD1JO4Q5t!#OD&!#vm&VO2S5uO1!#qI&HQ5uO1O2!#O`0!#uu&ZO2S5v!sT0v!sT%!#O|l!#P#5H!s+$IQ4DO3Q4E!#Oc%S5w!#Of+S5x!#Og8U!#OC2S!#O>E!#crD14O2S5yQ4aQ!#h25!$_X%2Q4eO3S5zQ53!#M`5!t4@!#L;'!#NK'c!#RU$a!s9'!t?$5z!sQ-`!sH$5y!t:+!#L0N!#]'$Q1!#\a33!#KR%2!#KR-!~b${!$6['@!|},1f!#5%$!$56%Cf3!s^%5{O2f4!$qs+!#[b:f0fbQ1EfcfafQO!#Y9$!#K^~!#K^48!#KZ/5n!$5n%Q2o!#5_,!ue'O!#J4&!sB$w!#J~1!#9uCXQ5P!#5j%OQ5M!#9u/RQ!#9k5!#9;3P!#9;+!#:&0lO2!t:1i!sj<S!sj,IO4Q!#:`2!#:#'!#Ee&Q5j!#:#K!#<L&S!#<L%!#9|,5ZQ5N!#9rNWO1!u`+Q5\!#;}@!#9o$QO!#<+/[!#9l-W!#9l$XQ36fm!#9l,!#f,$;g03<KQ2q!x?,flfkfj!#P3$!#Og-Q5kf_Q31Q32Q5lf^!#ON+C!$BN$5fVO1fWfUfTfSfR!$?G%4f9fKfJfH!#9x2TO2S5|!#8Z2|O1S5}!#8Z%~!#8ZC|Q5}!#8Z&}O!$9F360Q5~!#9{2VO2S61!tG261O1S62!tG%63!tGC61Q62!tG&62!tG1KO4S64Q63!#9~2WO2S65O1S66!#9S+65O1O2S67!#:+8[O2S68O1S69!sZ-8!sZ%:!#:2k!#9Z%!#9U2QQ1@f2O2!#ag-S6;!#9RC!#^29!#p,E!#aK,S6<O7S6=!#9C'6=!#8:HS6>!#8'&!#]4&0!#]4$0f!vV$?!#\s,!s8%@Q1[!#7|$S6A!$+e/!#7d%S6Bf0fefffYO!#iH$!#7V~!#7V3Q!{0%!ym/66Q!yK269Q!y%~!xeE6<!wq,<!wqK!#b4&6?Q6A!w>7Df0fafefW!w>~!w>~!w>N6>Q!y|$afbfV!y|~!y|~!y|Q!#3|3QQ1@!}G%E!#F>`!#3P$!$+%'6F!zX,F!zXCS6G!zR$[f0!#yV'1!s0$!z]/S6H!wq$UO!#u$$!wo~!wo~!woK:Q4:Q5wQ5x!#t3,!wkDg01_2!x+YaQ4q!#r{H!sS%!$'n$dO2S6I!#s-5!#:/^!sw-!yQC!tS$!%:h&0!%:h-0Q!%:<&ZQ!#9d%!t}$!yk1f0fdfS!yh~!yh<f3Q!%JH+[f7fR!{_%VfS!s/%Wf9!tz'Q1\fTfWO!%<Y&:fU!#L_',5L_9a8frfqfpfofnf5f4!#D}'ffe!#D}%3!$a2&!#Ds$fYfXfWfVf:!#Dk'PfOfNfM!#De2ZO2S6J!#CD2JO1S6K!#CD%L!#CDCJQ6K!#CD&K!#CD0OO4S6MQ6L!#De2\O2S6N!tG3NO1S6O!tG&P!tGDNQ6O!tG'O!tG1QO4S6QQ6P!#De2]O2S6RO1S6S!#D1,R!#D1$T!#De8aO2S6UO1S6V!sZ-!#qn$6W!#:Jmkflf_!#:J~!#:J<!wk$!vP/6SQ!v-26VQ!udiCQ6Df0fjflf^!ud~!ud~!udVgfkf]!ud~!ud~!udN1!#[S-!#_~=!$Ks$UO2S6X!$Lr+BQ4E!$0y'S6Y!sf36X!sP'J!$LP$6Z!sS+[!sS&!s/,!se44AQ!sW+!sB4!$PZ%Q4M!$2N:!s$'!#am8!$2P%2Q4T!$Lo-Rf5Q!$Ke$!#BbC!#b9\G!%G$$2S6\Q4j!$G26!#>3D6\!#a9+!$11B!txWhQ4l!t3,!thJh!$CY/!thF!#?gE!tQ5!$6Hr!t1,!sS@6\!#TP/!$O3c!$7k0!$8v|!$N9$gO2S6]!u_I]Q!$N`-!tk-6=!$H3-!#hIR!s+$EQ!#3z11\f4f!%Wa+1f5!#B-&Q1[!$F,+5f!#D]'!$6%$!$F2%51!#C9$4!#ey$[f7!sX%!s@,8!s@%ZQ5!s`$6f7O!$EzL!$Et=f0fhfkflfgfMfCfDfEf\f]f_O;!u}$!#;i~!#;i~!#;iEGQ6Hf0fgf[!#Of~!#Of<!#;g~!#;g7!#[UT!#50Cj!#`z-^!|p,^!|fI!|K,0!%cI$\!#`P$!zw5!wo$jfZ!#@Z~!#@Z:fFfEfDfCQ1\fX!%nd$3>7Q2qf[fYfVf;f:f0O7i2[3Hl!#~D$[Q!%[z'30g03?dO3O!~$$;fY!sg$AAQ1of^!%'Z$!s,$qf^O1fYf\fZfWfUf<fDf;f1f0O=i2\3Hz!$oI$\i2]3Htf!s3$]f8Obi2^2H!#l{$^i2_2H!$TD$_i2`2H!$Sp$`i2a4x27'!s4$ai2b4x12!s4%bi2c4x11!s4%cO`!$@4+2|!#qn$f0O!$O9$5OBi2d3sfE!s5$d!sY$9!s+$:i2e2zS!s2$ef0O1!uv$!%-r/NfLfIO4Q2s!s<$O!%-p't!%6L%o!s4'!%5@$sp-0f0g00N@S6_Q3r!%4j$6!%4j$!%;$%f2e!$ll$fg00O9Q1xf0O6Q6_g00OUQ38f0!~>&5!t|/!sq'1021112801!$X~$!sP$:!s+$!ui%!$SP$4i2g3Rs!$Xi$g!so%i2h2PR!s2$hi2i2He!s2$ii2j4ALLW!s4$ji2k3Hrp!s3$ki2l2Hr!s2$li2m4Hrzm!s4$mi2n3H!s3&ni2o2Hz!s2$!%<,$=i2p4Hlo!sa%pi2q3Hl!sA%qi2r4ZERO!s4$ri2s3REL!s3$si2t2L!#:\$ti2u2!tb&ui2v3BIG!s3$vi2w2MV!s2$wi2x1!u<%xi2y2!t^&!%,_$8i2z2!u?&zi2{1!t[%{i2|1!zY%|i2}2!te&}i2~3bi!vI%~i302wspB0130i311K!s1$1i322fc!s2$2i333x3!zm$33i343x3!xF$34i353x28!s3$5i363x26!s3$6i373x!xF%37i383x24!s3$8i393x2!{{$39i3:3x1!xg$3:i3;3x17!s3$;i3<3x1!st%<i3=3x1!st%=i3>3x1!st%>i3?3x1!st%?i3@3x1!|r$3@i3A3x1!u+%Ai3B3x1!u+%Bi3C2x!t5%Ci3D2x!t4%Di3E2!$^L$3Ei3F2!$_8$3Fi3G1!w5$3Go").
Qed.

End FmtFp.
