(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/B/F_fmt_fp_t988.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 48 of its 409 lines of code are new or changed and 47 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Spec Require Import Prelim SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.SF Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.P Require Import FmtFp_split FmtFp_splitR FmtFp_splitH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import F_memset F_memcpy F_fwritex F_pad F_frexpl F_divtf3_main FmtFp_facts FmtFp_facts2 F_fmt_fp_lib F_fmt_fp_calls F_fmt_fp_pre F_fmt_fp_pre2 F_fmt_fp_pre3 F_fmt_fp_pre4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.Lib Require Import ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import R_m2s I_consts I_qck F_achk F_fpA_kit F_ifrexpl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_fmt_fp_t988 () := KReplay.lz_vm "#$gKI47Corelib4Init9Datatypes3nat00C!sE;7nat_indI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I45stdpp9bitvector;definitions2bv00K!tY+7Numbers7BinNums1N02!sD=8positive!sKI3!v0<6option00C!uj:5!uZ$7Prelude5bvmap!tAG1I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit5GzFPA3Lib5Fcsr05fcsr000!uC<4list!sF/!vs4Z00C!tfd4GzFP3Lib3Mem7mem_invC!uen6ImageA5bsegs!t~oArr6u32arrC56Stdlib6ZArith6BinInt1Z3addC!zw@;bv_unsigned!z~>Z!z445Logic2eq!}9>6lengthK!}x@2!sEA1!tF83and00!un<2le!sB>t!wLj4Spec6Prelim4znth!yMjB1A<F_fmt_fp_lib4wval!wc@1!sD@2!ufo5FmtFp<!tl&stripK!#4>B1!{]n4Exec3evt!szn6MState2MS!s{n5Frame3mkR!}8A7Z_to_bv!}{=mul!sC=subC!#7Cs3fcv!xDD2C9!tFc6Common8PropExec7seg_romC!~R76eq!#=f$!sB65False!#9D3!sC%4True!#=5-!sB41!t?89!s{$_ind!y,n7ZBridge7zr_word!xH=pow!#;c<bool!#6x=4andb!t%=lt!sC>eqb!#4wl;FmtFp_factsA!#3;-_step!w=88!xV%_r!yvu6v_addi!}GA9bv_!#;W&!#CzB1!sqAD!~:&_obligation_1!zF82eq01!wZ<7add_0_r!#6FnStepD!#>9&_!tw'add!#Dk@3Sem5alu64K!sN@5Instr5aluop01!#EgH4sext!xdu8alu!xf%!v]m8StepFast;sf_evt!{5$!v0Hinstr08K!v0Itree02!sSO!w2<!#L_A:fetch_wordK!#3}@2!t0Z8is_ecall!#5,<prod00I!vfM0K!srA!z8CDecodeC:d!s-$_any!y;w8sf_congTK!vXY>!#QC&result01!z$N5!sRG;branch_cond06!#9M<negb!~&I6bv_ltu!vl~g!#6{A6!#4}%!tPv<sf_!vP&pc!|<B1!#>{uBinr64!#Nw'_lit!t4v6zr!t$$4!#:4%9micromega;ZifyClasses7rew_iff!#:[;6of_na!smC5mkrel!#>O77iff_sym!t034Znat5Nat2Z7inj!tS$!sf2Peano2lt!sa>6inj_!sH@9is_nonneg!uZ<>pow_po!sND:pow!sJ&!yM=list02I!vN5:ZM!vY,!t#$!xW$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK5!sOK7!sOK2!uFN1!vfB1!sr66VarMap1t03!sD@!sbA!wh7!sD,!wZ75Tauto8GFormula08I!v/C7!sQ'0C!su;5eK!#M+4!u|-uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!zFF3Op2!wg8!sp2!xp>!ur$!uRG5!t5E4!u#I!spF7!sIE!umF5!y$<8B!uM&!sH6!|U-CZ!sT$Checker_sound!sXA=!sX0!sR6!{e&4find!#7q75proj1!s`+4Bool!s'$=negb_true!#9B@ltb_ge!t&=2!#988f_equal!x1I!tn7>!tn$f!#Ug$!toCltK!vf@!#4o/3!#aly:wval_range!#>Zm3Arr;!#hD$_read!u3z4w!#d}g!#lK/2wa!t|z>nth_error_!u-$!xk5!#@x-;!#Ag%_re!#a'<6to_nat!#aK=ax!#B0Dapp!sK68ZifyInst@!#Bx$_!t:%_eq!t=<8max_spec!#lt8or!#9X7!#=s74!#51=3Pol!#7VG6!sJF3!#Q]Y=ov!{A$_bytes!zCr3le4!#K}@:bv_extract!#lD=N!#U>L6BvBase@le!uH%_to!#bX$!uPq4sx32C3!uQ%7tactics<!#6w%_help!t?r@sext!vI'_le4!#\$t9b_addsext!#PTzload_goal!#U$M6!sRHmsize!#9Tf!u/5?sf_install!u7$!#ZN@3Sem4core00K!sOJ!#afI9bvmap_se!wex7sf_refl!#Y6S1!#XpLeqb!#eED2w!#{0<6eqb!#7_>6modulo!#;?y9sx32_zero!#9]59SatDivModCZ_mod!#RV%!#S%B7div_mo!#Dn83no!#;Z=di!#<?<=mod_pos_bou!#ME=:comparison!#b:=!sL/2!z:n9LiaTuning9zify_don!$$W<7eqb_neq!xJz<!xJ$nonzero!#<]E7I!tVvpre4midK00C;!t+k=!t++t988!$$^$4midw!yo=opp!tN~tFp6prov_RC!vazK_p1!t&z8K_prefix!u2~l!|qj1P!#z,%split5ffp_H!yn~tFp4f!$8\l!v835K_pa!#CLn2FP4frm0!#:0D7reg_g!#<ef!xb;F!#=in4Step8rw_cellsI!t#m5Cells4cell00K!s~y1!s~z5!x'z6K_jk40!{[}jk8!|`~lz!t'~fx!#3u~Fp2Fp!yDz2!x>~k3!zI~k12!t+~k37!t+m9F_fwritex5wfile!u-wlib2zb!#6Zm!$@5$5munch!{C~tFp3Wfp!u/uwmono!u/~tFp8hi!#9p$!u4t3stk!#;nto!t|k!{?,X_Layout7got_ssp!t&w9ssp_gua!#]pk!$Kv,8BIG_FUEL!t%j1P<!#E`,H6ffp_H2!t'y8!t'$_eq!{L~tFp;!#5p&os!#TQ=lo!$Buu5v_sub!$?6M!$KAvalu!tTL!#`V$:!#3}~Fp8L!$GP$!ymz!$H\0last!},u5CHR_f!#9M~Fp3AZR".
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
  Hypothesis GLO : (6451200 <= bv_unsigned sp - 4640)%Z.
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
               Ft (ret_pc ra) fc' None m' (seg_rom bsegs)
      /\ munch Wfp m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ frm0 fc'
      /\ stk bsegs m' (bv_unsigned sp - 4640) (bv_unsigned sp)
      /\ wfile m' Fp fl0 j1 j2 lbfw B (zb o1) (skipn (length o1 - length o0) junk0)
      /\ ssp_cells m' canary
      /\ (forall k : reg, bv_unsigned k <> 10%Z -> reg_get Ft k = reg_get F k).

  Definition hi_cells (pad256 : list byte) : list cell :=
    [CB 256 pad256; C8 canary; C8 s11e; C8 s10e; C8 s9e; C8 s8e; C8 s7e; C8 s6e; C8 s5e; C8 s4e; C8 s3e; C8 s2e; C8 s1e; C8 s0e; C8 ra].

  Definition finv (m : word -> option byte) (pad256 : list byte) : Prop :=
    mem_inv bsegs m /\ munch Wfp m0 m /\ wmono bsegs m0 m
    /\ rw_cells bsegs m (bv_unsigned sp + -368) (hi_cells pad256)
    /\ stk bsegs m (bv_unsigned sp - 4640) (bv_unsigned sp + -1056)
    /\ ro_cells bsegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ ro_cells bsegs m ssp_guard [C8 canary].
  Ltac dest_finv H := let MI := fresh "MI" in let MU := fresh "MU" in let WM := fresh "WM" in let FRhi := fresh "FRhi" in
    let ST := fresh "ST" in let GOT := fresh "GOT" in let SSP := fresh "SSP" in
    destruct H as (MI & MU & WM & FRhi & ST & GOT & SSP); unfold Wfp in MU; unfold hi_cells in FRhi; unfold got_ssp, ssp_guard in GOT, SSP.
  Ltac mk_finv := unfold finv, Wfp, hi_cells, got_ssp, ssp_guard;
    split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [first [hyp | idtac]|]; split; hyp.

  Lemma fpA_cur : forall m, munch Wfp m0 m -> wmono bsegs m0 m ->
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
    /\ rw_cells bsegs m (bv_unsigned sp + -544)
         [C8 (Z_to_bv 64 0); CB 40 (K_jk40 K); C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 t); CB 8 (K_jk8 K); C8 (Z_to_bv 64 fl); C8 (Z_to_bv 64 6442328);
          C8 (Z_to_bv 64 (K_plz K)); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 (K_pl K)); C8 (Z_to_bv 64 Fp)]
    /\ rw_cells bsegs m (bv_unsigned sp + -424) [C4 (Z_to_bv 64 e2m); CB 3 (K_jk3 K)]
    /\ rw_cells bsegs m (bv_unsigned sp + -417) [CB 12 (K_jk12 K)]
    /\ rw_cells bsegs m (bv_unsigned sp + -405) [CB 37 (K_jk37 K)]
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
    /\ rw_cells bsegs m (bv_unsigned sp + -544)
         [C8 (Z_to_bv 64 0); CB 40 (K_jk40 K); C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 t); CB 8 (K_jk8 K); C8 (Z_to_bv 64 fl); C8 (Z_to_bv 64 6442328);
          C8 (Z_to_bv 64 (K_plz K)); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 (K_pl K)); C8 (Z_to_bv 64 Fp)]
    /\ rw_cells bsegs m (bv_unsigned sp + -424) [C4 (Z_to_bv 64 e2m); CB 3 (K_jk3 K)]
    /\ rw_cells bsegs m (bv_unsigned sp + -417) [CB 12 (K_jk12 K)]
    /\ rw_cells bsegs m (bv_unsigned sp + -405) [CB 37 (K_jk37 K)]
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
    /\ rw_cells bsegs m (bv_unsigned sp + -544)
         ([C8 (Z_to_bv 64 0)] ++ cs5 ++ [C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 t); C8 (Z_to_bv 64 (K_p1 K)); C8 (Z_to_bv 64 fl); C8 (Z_to_bv 64 6442328);
          C8 (Z_to_bv 64 z456); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 (K_pl K)); C8 (Z_to_bv 64 Fp)])
    /\ rw_cells bsegs m (bv_unsigned sp + -424) [C4 (Z_to_bv 64 0); CB 3 (K_jk3 K)]
    /\ rw_cells bsegs m (bv_unsigned sp + -417) [CB 12 (K_jk12 K)]
    /\ rw_cells bsegs m (bv_unsigned sp + -405) [CB 37 (K_jk37 K)]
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
    { apply (rw_cells_merge bsegs m _ [C8 (Z_to_bv 64 0)] cs5) in FRs. rewrite Hsz in FRs.
      apply (rw_cells_merge bsegs m _ [C8 (Z_to_bv 64 0); CB 40 (cells_bytes cs5); C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 t)] [C8 (Z_to_bv 64 (K_p1 K))]
               [C8 (Z_to_bv 64 fl); C8 (Z_to_bv 64 6442328); C8 (Z_to_bv 64 z456); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 (K_pl K)); C8 (Z_to_bv 64 Fp)]) in FRs.
      cbn [cells_size csize cells_bytes cbytes app Nat.add] in FRs. rewrite app_nil_r in FRs. exact FRs. }
    split; [exact E2|]. split; [exact EB|]. split; [exact BF|]. split; [exact WF|].
    split; [exact Hpre|]. split; [exact Hpl|]. split; [exact Hplz|]. split; [exact Hpfx|]. exact Hp1.
  Qed.

  Definition emw (K : midK) (estrp ppl fl2 a8v v440 : Z) (oc : list Z) (m : word -> option byte) (fc : fcsr0) : Prop :=
    finv m (K_pad K) /\ frm0 fc /\ (forall k : reg, bv_unsigned k <> 10%Z -> reg_get (K_Ft K) k = reg_get F k)
    /\ rw_cells bsegs m (bv_unsigned sp + -544)
         [C8 (Z_to_bv 64 0); CB 40 (K_jk40 K); C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 estrp); C8 (Z_to_bv 64 ppl); C8 (Z_to_bv 64 fl2); C8 (Z_to_bv 64 6442328);
          C8 (Z_to_bv 64 a8v); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 v440); C8 (Z_to_bv 64 Fp)]
    /\ rw_cells bsegs m (bv_unsigned sp + -424) [C4 (Z_to_bv 64 0); CB 3 (K_jk3 K)]
    /\ rw_cells bsegs m (bv_unsigned sp + -417) [CB 12 (K_jk12 K)]
    /\ rw_cells bsegs m (bv_unsigned sp + -405) [CB 37 (K_jk37 K)]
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
    u32arr bsegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    length big = 128%nat -> (forall i, (lo <= i < zm)%Z -> znth big i = wval ws i) ->
    (forall i, (zm <= i)%Z -> znth big i = 0%Z) ->
    (0 <= lo <= a)%Z -> (lo <= r)%Z -> (a <= zm)%Z -> (0 <= z <= zm)%Z -> (zm <= 128)%Z -> (r < zm)%Z -> (r = 0 \/ r = 122)%Z -> rp = (bv_unsigned sp + -1056 + 4 * r)%Z ->
    (forall i, (0 <= znth big i < 1000000000)%Z) ->
    (-2^20 <= e < 2^20)%Z ->
    (a < z -> znth big (z - 1) <> 0)%Z -> (Z.lor t 32 <> CHR_f -> z <= a -> a = r)%Z ->
    ffp_H2 o0 w fl t (K_p1 K) (K_prefix K) (K_pl K) big a r z e = Some (o1, ret) ->
    evt bsegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) (Z_to_bv 64 (4 * (z - r))) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 (K_p1 K)) x19 (Z_to_bv 64 (Z.lor t 32)) (Z_to_bv 64 e) (Z_to_bv 64 rp)
               (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) x24 x25 x26 x27 x28 (Z_to_bv 64 t) x30 x31)
          (K_Ft K) (Z_to_bv 64 0xc03d4) fc None m (seg_rom bsegs)).

  Lemma L_strip2 : forall (k : nat) Q m (x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word) Ft (fc : fcsr0)
      (ws : list word) (big : list Z) (lo a r zc zm zS : Z),
    mem_inv bsegs m ->
    u32arr bsegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    (forall i, (lo <= i < zm)%Z -> znth big i = wval ws i) ->
    (0 <= lo <= a)%Z -> (a <= zm)%Z -> (0 <= zc <= zm)%Z -> (zm <= 128)%Z -> (0 <= r <= 122)%Z ->
    fmt_fp_strip k big a zc = Some zS ->
    (forall (x11' x12' x27' : word),
       (zS <= zc)%Z -> (a <= zc -> a <= zS)%Z -> (zc < a -> zS = zc)%Z ->
       evt bsegs Q
         (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) (Z_to_bv 64 (4 * (zS - r))) x11' x12' x13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * zS)) x24 x25 x26 x27' x28 x29 x30 x31)
             Ft (Z_to_bv 64 0xc03d4) fc None m (seg_rom bsegs))) ->
    evt bsegs Q
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) x10 (Z_to_bv 64 (4 * (zc - r))) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * zc)) x28 x29 x30 x31)
          Ft (Z_to_bv 64 0xc03b8) fc None m (seg_rom bsegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_fmt_fp_t988 ()) [] "#,2=p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10g000OQ!s-$10S11p-0pB1000g0027S12g002ZS13g0038S14Q!s%1g003]S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g004BS1=Q12Q13Q17!s\%>O1!tB%S1?Q1<!s%hg004dQ!u,$5PS1@!t|$!tt&AO1S1BQ1<O2S1Cg0065S1Dg007OS1EQ1<O1S1FQ1Eg007oS1GO1Q1G!s%2g008Mg009dS1HfRO2S1Ig00;=Q1HfSg00<SS1Jg00=0S1KQ1;p,2spO2S1Lg00=ZS1M!vi2Q1@Q18O1!s$/S1NO2S1Of8O4S1Pg00>8S1Q!ww%>RS1RQ1<f9O2g00?2S1SQ!s%~!s%~!s%~!s%~!s%3g00?QS1T!x$%UO1S1VO1S1WO1S1XO1S1Y!xM1!s$~!s$~!s$SS1ZO3S1[!|D%@0S1\g00@KS1]f9f0!z{$@gS1^f0f5O2O2Q1Q!sR%ACS1_f;f1!sJ$B[S1`f<f1O2O3!#38$i201ipB1120S1aQ1\Q1]g00D7S1bf9O2Q!t1$8O2O2S1c!s4%6O2S1d!sR%Q1bf8!sM%8f7!sM%e!s4$g00DUS1f!}O$:O1S1gO1S1hO2S1i!sc,;!sc%;Q!sP&@!s+'!s%%5!ux'j!v',k!t5%l!u\$=Q1GO1g00E3S1mf]f?f=f;O4g00FRS1nQ1Gf9O2S1oO3!#56,]f=f?!tI%Bf@!s/%Cf?O2!v5%Q1^fAfC!vh'f@fB!vP'g00G4S1pQ1Hfcg00HHS1qg00I]S1rfag00K2S1sQ1;Q1OO2S1tp,2gpp,2tpf`f_f^p,2spQ!sI&JQ1Og00KXS1u!uz$6O1S1vfDO2!u]%w!sP'uQ1vg00L5S1xf@fC!sG%f5f4f[fZfYfXfWfVfUfTfSfR!t-/!sb%f@!sy'yfPfOfNf3fMfLfKfJOOfI!sW'f!#6K,!wV5@!#6r3!#6{-!#8n%zO1S1{O1S1|!{15}!s,%~!s,$20!s?+21O2S22g00LRS23fH!xD$MhS24!#9H$25fbg00NJS26Q1HO1O7!wZ'!s+/i214x27'!{;$1i224x12!s4%2i234x11!s4%3S27Q!x6%^Q1qQ1rf\Q!wt0!vu$!wt4!vl&?!vj$28O2S29fX!wl/Q1xf=f>!wg&!w[-fQ!w@&!w>&!w<,!t#-=!s^&HfGfFfEOOfD!wb44!wV1}!vd,:!s1,;O2S2<Q23fCO1Q25f]Q!vX@!s+Si242zS!vj$4i252zm!s2$5i262zc!s2$6i271r!s1$7i281a!s1$8i292lo!s2$9i2:3big!s3$:i2;2ws!s2$;i2<2f!sm%<i2=2Ft!s2$=i2>3x31!s3$>i2?3x30!s3$?i2@3x29!s3$@i2A3x28!s3$Ai2B3x26!s3$Bi2C3x25!s3$Ci2D3x24!s3$Di2E3x23!s3$Ei2F3x22!s3$Fi2G3x2!tC%Gi2H3x2!tC%Hi2I3x1!tC%Ii2J3x1!tC%Ji2K3x17!s3$Ki2L3x1!tP%Li2M3x1!tP%Mi2N3x1!tP%Ni2O3x1!tP%Oi2P3x1!tP%Pi2Q3x1!tC%Qi2R2x!t$%Ri2S2x!t#%Si2T2x!s~%Ti2U2x!u$%Ui2V1!wd%Vi2W1Q!s1$WS2=i2X1kpB012XQ!#F;,Q!#DwlQ1CQ1DQ1FQ1EQ!#D98Q1IQ1PQ1[Q1aQ1cQ1dQ1eQ1iQ!#82/Q1mQ1T!#8-&Q1oO3Q27g00OdS2>!sL2Af?f=O4!s<,=Q1Gp-0f0g00P@S2?g00P]S2@i2Y1on10112Y000210!s#$i2Z1e!v7$Zg00Q9S2AQ!#9D$;O2f1O6Q!si$QU!#3I%_!#3I%]!#3I0\f[fZ!#3I%yfY!#3+2>!#3M$O2!#7c0!#3-2!#3+5!#3d&I!#3-$OOfEQ!~K%D!~K%^!~K/f0O2i2[1HpB212[i2\4CONT!uV$\i2]2HS!s2$]i2^2Hr!s2$^i2_3Hzm!s3$_i2`3Hzc!s3$`i2a2Ha!s2$ai2b3Hlo!s3$bi2c3REL!s3$ci2d2LW!s2$di2e3BIG!s3$ei2f2MI!s2$f!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$!tX%H!s+$!tX%J!s+$K!s+$!u7%M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!vU%!vg%U!s+$V!s+$WQ10Q2=!|b~!|bmSf^O1!|f6R4!#N1$1!#C4'Q1LO2Q1^Q1Lg00SOS2B!#:3&!#>9$2C!s6$:O1S2DO2S2E!#;l$FeQ2FQ!}\2SfaO1fBf@f>!}`/!tk+f0!}$&=!#F-$012Yf2g00SlS2G!#D%,TLS2Hg00TjS2I!su$2g00UGS2JQ1_fB!|x$!tg$5O1O2S2KO2Q1bO2O2Q1mfafBf@Q2KO4!t>&>O2n0!~f&20000S2Lg00Ud!sQ%f>O4O6!vd/2L!s`&<O2O3g00WLS2M!#SL$WjS2NQ29g00YCS2OQ13Q1{O1S2Pg00YkS2QQ2PQ1bg00ZNS2R!s4%O2O3S2SO2S2TO2S2U!xe$QQ1<f0Q1yO3i2g1b!v3$gS2VQ!t=$!#3-+28Q2T!uW$!sB&GQ28!y,$Q!sN+f0O2S2W!st&h1z!st$hg00[AS2XQ1<Q29!#G%%<Q29Q29O3e!t+&1b!w'$[[S2YQ28O1O6!#4T,KQ1;!sc%!tT%g00\<S2Z!tf+6!s|'U!s|%g00]aS2[g00^IS2\!vO%_5S2]!v-$;Q2SO3S2^O3S2_g00_`S2`!tc$P!sA$!sx,_Q29Q1<e!wO$a;S2aQ1HfaQ1rf_!#7C0^f]f\!#Cf:B!#GT%2bf[!#7]2@fA!sB%cO2S2d!#HL4!#7g-Q1y!#Cr$fHOOfG!#7L%F!#7L$`!#7L&Q2Q!y0$9O1S2e!zk$!#H=-@!#C}6@!#D=3zO1S2fO1S2gO1S2hO!#HK02i!s71O1S2jQ2RQ2eQ2j!z1%kg00b[S2lQ2\!tc$B!t[-AO1S2m!s_%nQ2R!sD&!s~$2O3!sV,!tN%o!sI&2o!t&%pQ2SO4S2q!vf$qg00cGS2r!w}$!s+?g00d!#I|&s!|y$<fHO2Q2s!}j&<fWO2S2t!s8/\O2S2u!sm'!s]&Q1y!s^&S2v!sQ'!y%$O2S2w!tI1!t9'S!sY+x!sl&2dO2Q2vO4!t<+_O2S2y!u77!sl'U!sl+z!sl'bO2S2{!sO3M!sO+|!t,+^O2S2}!t#9Q!sV+~!s8&YO2S30!sN3J!sN'31O4S32!u4$25!wA=!s_'V!s_+3!vO+spO2S34!sQ3N!sQ+5!v|-t!sS$6!t+9R!sY+7!s8&ZO2S38!sN3K!sN&O4S39!t''Q1tO2S3:!u5?T!t/+;!s8&[O2S3!sN4L!sN+=!w>+]O2S3>!s~9P!sV+?!s8&XO2S3@!sN3I!sN+AO4!s$%fG!#Su5!#Nz+O2S3B!#3+6O7Q2XQ!#g#$2eO1S3CO1S3DQ1nQ3CQ2kO2S3E!#7Z$3Dg00daS3FQ1HQ2<O2Q3EO3dQ2XQ2Gg00ecS3GO2S3HQ1Q!s9%fCS3IQ2kO1Q3G!sR&1=g00gCS3Jg00gcS3KQ1!s]$LO1S3M!tI$Lg00hOS3NQ!sD$Q!~@$O4O2S3O!t\&Mg00hoS3P!t,&OO3dg00i`S3!#:1$<g00k=S3RQ11Q1q!zU=!s+$3AQ3@!vu&SQ!wi,!w;'0O2S3T!sG&UO4Q!~;+!xt'!#7{2A!#8A'3VO2S3W!sy2!#8r5A!sW'X!xQ+YO4S3Z!yV+`O2S3[!u013!sv<!#Zr%S3\O2Q!|P$2yQ39O4S3]!}bD!#5T%S3^Q!}N5O!to+_O4Q!}A,xQ3<Q3=O4S3`O4S3aQ!|Z3zQ2uQ2|O4Q2}Q!#3;$S3bO4fHQ!zb%G!zb%a!#K6,2i2i1tpB012iQ2[Q2\Q1yQ2^O3Q1yf0O5!#@=%2NQ2dQ2TO2S3cQ!#@o,3V!#Cw%gS3d!#@j3c!#@j&!sB&GQ2c!#@j+2W!se,hQ!#@V%d!#@V+dQ2d!#@V&cQ1bO2Q2YQ2c!#@Q7dO!#@Q&Q2Z!tH+!#?R&3c!sr&!uZ%2d!uZ$S3eQ2`!s4$!#@&13eQ2d!#@&$Q!#?}$b!x@<!{<%3Y!zy%!yi$3[Q3]O4S3fQ25Q!wK@Q2QQ!#?,>4!#?&64Q2mO1S3g!#>b13!#?-1O1S3i!#>u%3iO2O3S3jQ!#>p24!#>m$3kO1S3l!#>k+!st$!#>k0!tD$m!sI&3m!sD%SO4S3n!#>h$!v2'f!{j,!zi83W!zi2O4S3ofH!#_#6!s%%~O1S3pO1S3q!uS,rO2S3s!{C9Q2XQ!#6o'3jO2S3t!#6o&Q!#6j$3BO2Q3tO3dQ!#6Z&Q3IQ3j!#6U-!#68&Q!#63'!uc$!#63$u!#63&Q3P!s^&u!su$!#6%%Q!#5|J1Q30!~W$Q!#>|+sQ2{!~k&v!#5o-!#?~'!#5o1B!#4F&O2S3wQ3!#A,-aO2S3x!tB1^!sm'wO2Q!#3v$[Q3`!wS%y!#4tA!#7{'zQ34Q3?!#4\-3;!#4:&O4S3{!xn333Q3T!#65/O4O4fIQ!x9%!{|$5fb!#4V-!#4Q/3V!#4Q$3V!#4Q$!}W&!yV$!x|9!|t:4!}'7@!s%1!#>3'!|j+S3!#jL3!s$3S3}!},'}!},%~g00lES40g00m1!#H~06O1S41O1!}1-|!}1'p!#K6%2fO1S42!|$&!}b$43O1S44Q2RQ42Q44!t7$45O4S46!}D&!v1$2G!#=J$mcS47g00nAS48Q1;Q3\Q3XO!sl$9Q22!#@x5!|z-4:O2S4;!#Sv14<!}3G~O2S4=!}33sO2Q4=!}34~!}3A!uR$!}3$4>!}30~O1Q4>!#@;$nnS4?Q!}55!{</!zV9w!zV6f0!zU;i2j1y!zZ$j!w,%Q49g010KS4@!w$$sQ2]Q42Q1;Q45O3O3Q!s?+!w4&vO2S4AO3!vw-101Q4<g0110S4BQ49Q3rQ21Q4:Q1v!xZ$5Q2XQ1GQ21O2S4C!s4&4:O2O9O4Q49Q2G!#Dm$f0O2S4D!v~&47Q!xi%1wQ2bO3O1f0O3!u1$!sF2!#A%3FO2O2S4EO2S4FQ1w!sc+!#e,$f!#5:D2|!~t$sO4Q!#48+!#C:<!#]$$4GO2S4!#PR&S4I!#DP/!#5_9E!t|%!sg%JQ4I!#5_,dO2S4K!tm7sQ38!t4&L!td<G!s{%M!#@e$7!s}+cO2S4N!y_,2}Q3_!yW%!#6GB<!tC&OQ34Q2x!#6G/^!zH$?!sm$!#MS:!#9/%S4PQ4JQ2~!tb+bO2S4Q!sO'zQ3>!{C$!{=&L!zp%f1Q22Q!~73Q23fK!{W%e!#hn-i2k3KazpB112kf1!yM34HQ3\!#3X$Rg012QS4SO3Q2>Q1G!#C0%4FO2S4T!#D5%!sc%2If0!sE'HO2S4UO2O1S4VQ4S!#DO&f0Q4Eg0131S4W!s1%4WS4X!s1%61S4YQ1QQ10Q!$2I$IO2S4ZQ1ZO3!s>$Gg016XS4[Q4ZO1S4\Q1hO3S4]g0178S4^!sa$!#Er$0O1Q4[!s]%O1!s?$0g017]!s9%Q4[f1!sI$f0O1!t-&0f!{u$g018:!s1$!#d9&ji2l1x!s1$lS4_Q4ZQ4\!}h'\O2Q1ZQ1!#F~$GQ1hO2S4`O<f?O4Q4]Q4Yg018]S4a!uN$>p,5junk!~4$b!$10U!s%~!s%~!s%~!s%aZO1!s$~!s$~!s$kS4c!#n$$4[Q4bO1S4d!#?$&gO1S4eO1S4fO2S4gQ!|r+4a!|m$^g0195S4hQ4bQ4d!{z'dO2Q4cQ4f!s7'fO2O<p,4J256O4S4iQ4gg019WS4j!{|$Gp,2o1O2S4kO1S4l!#ok%4[Q4kO!s>$mQ!sQ/!|L$nO1S4o!sQ-n!sQ%p!sQ'<fMO2S4qO1!sK-qO1O2Q4j!uc&r!sA'dO2S4sg01:<S4tQ!#pn%!#Dq$jO1S4uO1S4vO1S4wO2S4xQ1^Q1bQ2CO2S4y!sm'w!#qm%bQ2BQ2C!s7$S4z!$4]&!s+%S4{!sV&!sd%|Q2@g01:dS4}!s[%f1O3pB0!sX$012aS4~Q!sM$!t6'!sx/12aS50Q!u+,9O1S51O2S52Q!ti+51!ti2!sH%3O2S54!tl055!t:&!t\%51!t\456!t\0!sk%7!t_18!t_&44O2S59!tW,44!vB3!sH$:!vB25;!tT044!tT5<!tT1:!v23=!tQ&2DO2S5>!tQ,2D!tQ,E!tF3?!tF02D!tF5@!tF0!sh0!sF$A!wR,!yM$5BO2S5C!wR-B!wR3!sH$D!tY3E!wO1B!tY5F!uy1D!tY3!$I@11;HS5Hg01;hS5Ig01<TS5Jg01=@S5K!sI%=iS5L!s1%>R!s_$vO2S5Mg01?;S5N!s9$YO2S5OO3Q!s\$Q!sW$Q5MQ!sE&XO2O3S5P!sE'!s<%SQ1T!}Z$5Q!s9'TO2S5RO3S5SO3O3g01?dS5TO2Q5HQ5IQ5J!t0:WO2S5UO3S5V!sH:VO2S5WO3S5X!tU1UO2S5YQ!tE%ZO3O3Q5TO2g01@PS5[Q5IO1!s<$1E!s2$g01A0S5\!si$\!v8%ANS5]!#|'$2Q!sA2lS5^Q1Gf!{=$_f4Q!sP&O4S5`!s51aO4f1!sf/!s+'!sg$!|e$b!sX1c!s5/!s2/O4S5dg01BJS5e!#}G%1BhS5fg01CLS5g!s;'D7S5hg01DVS5iQ5ig01E6S5jg01EVS5kQ!sQ&Q5hQ!sG$Q!sB$F:S5l!uY%FeS5m!vj$4Q41O1S5nO2S5og01GHS5pg01GoS5qQ!#AH&5rO4g01HRS5sO7Q24Q5iO1Q5f!t:7Q!tQ9Q!tL$Q!tG+!$#J%5tQ5pQ5oO4Q!t&Fg01I2S5u!tFV!uD%bO2S5v!tA$!tW%@!$U4$2S5w!tQ&S5x!sqBw!sf$t!sV&!v/c!tg%!#_X4!s%8!#Xf31!#X[C!s$%S5yO2Q!xJ$IVS5z!wR-5O2S5{!tW=!t<'5n!s}7|O2O3!x+I!v#B{g01J9S5}g01J`S5~!v=,2CO2S60Q13Q4v!~=$!t?3!y%Wv!v-%KCS61Q1GQ!s+%!v%,NO2S62O3S63g01KfS64!wx-vO2S65Q5tO3S66O3S67!td'!tE@67Q5}Q!uT%60Q1;!uD+O7O8O8S68O!s$$g01LI!so,jO2S69g01Lkf0f2!#V^$Q4S!#Y|$2Gg01M]f0f2O2Q4SO3dg01NI!ty$bf!vQ$S6:i2m4__ffpB212mi2n8__varmap!s8$ni2o5__wit!s5$oi2p4__x1pB012pi2q4__x!#aD$qi2r4__x!#M|$ri2s4__x!$9X$s!tD$!s%+]f3Q1hO2Q1]f2f4O2!$QM+!s3$]f4f3O2!s1$Q5yQ1xf3Q!yo$2Q1^f4Q4z!sZ-Q1JQ1Jf5!wf&!#Vv%f6O2S6<O2S6=!#=4$6=Q!$5m$!#='-!s+812p!s+$q!s+$!$Gm$sf0fTfXfWQ1LfKfMfNp,3GLOp,4SPHIO9i2t7__arith!vJ$ti2u8__sat257!s8$ui2v!s8'8!s8$vi2w!s8'9!s8$wi2x!s8&60!s8$xi2y!s8'1!s8$yi2z!s8'2!s8$zi2{!s8'3!s8${i2|!s8'4!s8$|i2}!s8'5!s8$}i2~!s8'6!s8$~i305cstr!s}$30i31!s5$!tF$31i32!s5$!tg$32i334cstr!s4$3i342J!s@%4i353LW!s3%5O2O2S6>!#r'$!#V_&Q4E!#V`%1wO2O2O1S6?Q!#WD,4U!yA$!sX-!#[=-H!s{%@f0!sa%A!#W@1GQ4W!s+$X!s+$!#W10JO2S6B!#W1,Q4[Q6BO1S6C!#W+$6DQ!#W#>4_Q6BQ6!#`v&6C!#V4'4`O<f@O4Q6DQ4iQ4gQ4lQ4mQ4oQ!#L7-!zg$E!#L7-6EO1S6FO2Q4rQ4sQ4xQ4{Q4~Q50Q52Q55Q56Q58Q59Q5;Q5<Q5=Q5>Q5?Q5@Q5AQ5CQ5EQ5FQ!#DQ-!#BR2VQ5Z!#AT%!sB4!#Cb'XQ!#CB$!sM&!#Av4!#@b/!wM$G!#A'+!#A{%3!#A50bf3!#@t,!s2-O4O4Q!#@n%!#>}^@Q41O1O2S6HQ5pQ5r!#9wJ!#8uZ!#>,+!sSBtQ5pQ6H!#>Z4!#7|$Q69Q6:!}3$m!s+$n!s+$!$IM$p!#6W$!#6O$Q!#6>-2!#6>%!#65&2!#6K&3O2S6I!#68-2!#68,3!#6874Q1NO2!|h&5O2S6!|0$K!#65%K!#65D!#6/1f0fUfVQ1LfLfM!#5}0!#5`$!#9D$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB213!#3b$!#4F$!#4[$3!s+$4p!#3z,L!#3z2MQ4G!#37$MQ4SO3g01NhS6N!sL06@Q4EO2S6OO1S6P!#4C$!sG%!#441I!vv$4MO2S6QQ3G!$Z{&!sT&6O!s:$S6R!t-,6QO1S6S!#4]%1000g01OCQ6OO1f0O4Q6R!xT'\!tC+!#cF$S6T!sv$Q1]f1!}/%U!#Ph%6VQ1]f0f!{h$W!s^,2!s8%X!tV&Y!tm&6YQ6I!tL,dS6Z!t1%f1n20!#hG&12!s-%!#QS$j!#d`$!tk&6V!xX$j!s+$lf0!v50J!wD%[Q6@f1O3S6!z,$6@Q6[O2Q2>!tk&KfIO2S6]!#oU%!$IJ'!$K$'Q2Hf0Q!$Jj$NQ1xfJQ!$Jj+6^O!$Jj-mfNfLQ6^!$Jj'!{%$_!#jd1!sA%HO2S6`!$/O'6af:Q3Gg01PDS6b!x'']!w3+JfL!$hn+]fIf!|$$!w&'L!t9%c!xn/6Z!uT%!#9p+6E!#9f-6F!#9^%d!#9^CEQ6F!#9^&F!#9^0DO4S6eQ6d!#9a>RO2S6fO1S6g!#9d,!s7$hO2S6i!#9g~Q!#Tt,R!#9K5!#9I1!#9?$bO4S6j!#8d_!#I5/!#O>'!yO&kQ!#I:$lQ!#I5$65Q5{O3S6mO3S6nQ5p!sf'lQ!#I>$!#QC4!#K~@!#8n/S6p!#85Z!#7F%2!#FX%q!|n&!~j$rO2S6sQ1JQ!s>+!uT$tO2S6uO2Q!~{'!#7E6Q1Lf\fZfAO!#DJ$!#76~!#76$!$Tg2!~C/Q3G!~D&MQ1xfI!~D/v!~D&S6w!~G%lfMfKQ6vO4S6!$J4$G!#3N$y!~J8GO2S6zO3g01P_S6{!$X=+G!$c&0Q1Gf0f0fK!$bq/12h!#5V%ZQ6_Q6`f0!u?&GfJfH!~/'!~L$!#F8%f!{X$1!$[x']f3fP!#=5$SfQO2S6|Q1]fTf5!$uK-RfTO!$uK&6f!#8k'!#}d%t!$ck%r!$SN0qfpfo!$SN:U!#|_%6}!#|}26fTO!$tr+lfkfjfifhfgfffefdfc!st06<!sm%~faf`f_f3!$Tm$f[OOfZQ22Q23fY!#z9$s!$oNC1!$l9%!$jz$!$$;&o!$6OE!$CC%feO2S7!$6Y%!s8%jO2S71!#|n+!#~i:N!u>$7!s'$3!$$O&74O4S75Q!$Q943x!sH&6!$$c8NfO!sw%7O2S78O2S79Q74!$$i,mO2S7!#~c94N!t+&;!t~<P!t,%!wE%7=Q4O!t$+lO2S7!$M432y!sz&!$M,&gO2S7@Q3zO4S7AO4S7BO4S7C!$%8A4K!sn&D!$FO/!$+[%S7EO4S7FQ!$Pf43[!sH&G!tO&hO2S7HQ4PO4S7I!$%j=4Q!s`&JQ79Q4L!u`+kO2S7K!u`4}!sU&!$+G%ffO2S7MQ3^O4S7NO4S7OO!xH$PfU!zb&T!zb%n!zb212\!~>$4Q!}i/OfO!}i%R!}r$6|!}`,QfS!}`+RfR!}`2s!}`&q!}`1pfofn!}`;!}D&!yw3RfS!}]-!}[4fb!sq6R!~S&7Q!%%%$f3!}b%fZOOfY!v$&X!v$%r!}dSf0!tq3M!|c%O2S7Rfg!t^6M!sC%SO2S7T!#AD,f!#AD/h!#AD$7U!#ADCfQ6!$&y&6h!#AD0HO4Q7U!#AA>VO2S7V!#S|-7V!#y5$!#A8f!#@c%!#@a+^Q1Gf1O2S7W!#@[+!#>wE{!#?T&!#>r?S7!$,w$]f0f0O!wh%pS7Yf0f^O!#[n$!#=l~B2135!|8%M!#Ff-!w0%!x^$Z!#YX17ZO1S7[!xZ&\!xZC7ZQ7[!xZ&7[!xZ1IO4S7]Q7\!x]?WO2S7^O1S7_!x`-^O!wY$`!#Fuk!xf4!#FI,!#rF'7a!#FNB6p!#Up+!#D_IS7b!tR&6W!#Cu7S7cf0f_fafAO!#aM$!y%~!y%%!#zm$Q1^fMfOO2Q!wl;7_Q!wJk!wG3!|}Mg01Q<S7d!}&Me!zn'G!},$3!},'ff0f_!},~!},0!w&%O!$}G$\fJf0f?O!$}O$[f0!tT&[!s+$]!s+$k!s8-k!s+1012kQ!#WD%R!#RP$!#eV%!$=i-V!#R;%!$=O'Q!#fN,6?!s^0!#f6,6A!s^2GQ!#Z2,6M!s^%!#Yu'6P!#Sy%!s4%Q!#Xs,!s:'O!s:$S7g!s7'S!#S},g01Qc!#Y@+7g!|+&!#Y@'6T!#Zk%^!#Xh$!s]%S7hQ1^!#XO$!sO'X!t6&i!tM&7iQ1^f3f!#^E'g01RES7j!#Y-CVi361npB0136!t^&7h!yM$VpB1136Q6\Q1^Q6[Q6@!#Xm'6]Q6af:Q4SQ!#W8-!u4'LfJ!#J[-!#Vj$!sL&c!vU/7j!sC&!#U~:6gQ!#UYug01ReS7kQ5Q!#Ud,RQ5Q!#UY%!#U[7!#UKbnQ5}Q!#T[U}!#T[,7l!#T[Y^Q6sQ6uO2!yb%!#d^-!#T,7Zf\!#T,~!#T,N4SQ6wO2Q6xQ!#SL3!#SB%SQfOQ!#_Y$!#gb'`!s9&S7m!ul$Q7m!$$EK!s%F4e!$#D4!s$CS7nO2O2g01U3Q1HfkQ1OfPQ1xfK!#VS,7og01VNS7pfPQ7oO2S7qg01Wj!#F9-!s?$O2O1S7rfGg01Y<!sT$!#@y2PO2S7s!#@y2sO1S7t!#@y%u!#@yCsQ7t!#@y&tO2S7v!#@|-FO4S7wQ7u!#@|>TO2S7xO1S7y!#@|,x!ug%z!~@o!#`v'7kQ5W!~>1!s/%W!s/'Y!~P$S7{!#a2'S7|!#a78d!#a#lt!#`o$7}!#`o,o!tP%}!sJ&7}Q6m!$,}L!#s+9!$26Ho!$265!#sfE!$0`$!$0U-!z|&~O3S80!#4_&81!#sMP!s+$!$&n1^!#bG%1!#bG$8!#rj&3O2S83O2Q1JQ82Q6r!#Q]$!#s{&!s@$]f3f4!s>%!~u%xf2!t|-84!#s?3!$&<:^f_!#bv$CfUO!$#v$!#5o~B2135S85g01ZbQ4ag01[MS86Q7oO1S87Q7sO2!$LC$[mS88Q1b!#33$89!}[$!$Lm4Q4hQ87Q89g01\J!vx$!~S%GQ86Q1Gf!#>P$l!sT$GQ!sy$!#Nz$012lg01\oQ7!s%$!~i&oO2O<!~|&7vO<Q!~d;7yQ!~B'g01]\!wO&Q!wO/:O2g01^>S8;!x1$^Q1bQ8:!#Wr&!t]%!s7$S8<Q8:O3!xZ+8:!$wU$!sO&<Q1bO!$0n$!s[%1xfR!t9/=O2!v6$!#3t\p-0!s%%Q!#3}4!#3w+UQ!$E{&^X!s-%_A!sQ$M!tY&Q5WO3S8>!#n<0!sl9Q8>!#4e,SO3!$%;G!s+/!$%2%4Q5cO4f2!$%$,1!sO;`O4S8?!$C>0!#5_Ag01_b!#4UMg01`FS8@!sB7f6O6!#AVC7dQ!$=u/@Q3!$T4$8AQ7~!$9c,!#5~:!tJ:7O6S8B!tMHv!$:o+!$>Rat!sv$!$+MK!$,QD43O2S8C!$,Lf!vF:8O6S8D!tZA8AQ5pQ8C!#9a47l!$>;$!#8rTi374__p1pB0137i384__p2!s4$8i394__p3!s4$9!}d98;Q1\f4!#3<$f0!$<t$!#3+,E!#3h%f5!sI,bO3S8F!#9E$!s:$2Q1h!#|t$4!$-q&f9Q1]f6!%jP&^f4!#pY+!#cM9!#9g5pB1137!s+$8!s+$9f0!#:v%^!#:k%xf^!t~/!$Id$!#67&GO2f^f]Q4[!#B_%cO2S8HO1S8If;f<fBfTfUO;p!#:f+!#:`Si3:!$<N&7pB213:i3;4z!$>N%3;i3<4H!s4'<p!#J#H4Q8!$su$<Q7rO2O;!#J7&EQ1>O1S8JO1S8Kg01`jS8L!#Gm$7rQ1W!#k[$8Jg01aoS8MQ7qO!$zu%!%2t&!#g$4LO2O2S8NO2S8OQ2OQ2PQ!%MP%!%i$-!s%'4vO1S8PO1S8Q!#IL'8RO1S8SQ!%Mz$8SO2O3S8TO2S8UO2S8VQ1<!u<'<O1S8WQ1=Q8JQ8WQ!u8%mf0!u7+1<Q2]Q2eQ1;g01cBS8X!s1&kS8YQ2eg01dIS8Zf0O1O4O3S8[O2S8\Q25i3=2bs!#xq$l00021113=!#yd%<g01eIS8]Q7pfRQ1xfM!yV,O2S8^O1S8_O2S8!$,T+8a!%5}28NQ8U!#<L$aQ2>Q8K!u;&l!v}5Q1xfL!zc/b!t8%!zK$d!ui%8KQ1QQ8Kf0!v''!sn,7SQ1M!%$@$8e!sa%f!s\$S8g!tq&Yg01f]S8hQ10!tZ/8dO3!tg58NQ8eO2S8iO2S8jO3Q1WQ1WQ8h!uZ$0Q8K!#Yl%8k!sd'O2S8lQ8lQ8dQ8j!zZ&8k!#Wi%8lO2!se$G!vD+O1S8mQ8mQ8cQ8i!$py&<!sW'mO2S8n!#Ng2QO2S8o!#Ng18oO1S8p!#Ng$8q!#NgB8oQ8p!t>&8pO!#hb/GO4Q8q!#Na>!zj$r!#n>-8r!#n>l1!#d85a!#d8H!#MT%3!#MF,!#>/$tQ!#K4$sO3O3Q7d!sP'7!#K\%!xY%t!#M_+!#i+F8u!#8r&!wL$!#KA$0!#KA%v!{>,1!{>/w!#8;$J!yz$vQ6tO2!tL$!#eY&!#8/$S8xf0f]Q1LO!$LG$!#YP~!#YP$8O8!y#$0Q1WO2O8!#5y$Q8MQ7pfQQ8bO2S8y!u;%z!$+l&8KQ8z!|X,j!}%$!#dq$8K!sh,!#37${O2!}z'!#5-+f0Q8\Q25!#49:Q!#44$SQ1xfN!#44-!tX%|!~;'!#4'%8_!#6A%8WQ3TQ!sF+gQ2XQ8WQ8`!#=$$!s1$Q8`O3e!#6C'Q8X!s+$YQ2eQ8ZQ8{!#65&}g01g:!u=$!un&W!tl'}O2!sm&8gf0!#OU%[!#57,K!sz$OO2!#5c&2Z!#5p'6!v'2!vh,V!#5I%!v9C!wX'~O3e!%19%8OQ!%]J'8TO3S90O3S91g01hZ!sD$P!s>$!tL'g01j6!tE%91Q1W!tY$[pB013=S92O5S93Q!t/%!t|%!s5$Q8W!%Ds+n!$&d<!s+%z!$&j&!$$u%iO2S9!%JB2Q7!%S/'95!%/u-!$&e&Q7RO2S96Q9!#>>$!$+h17JQ!$,Y:!$-`$9!&+N$98!$&w$7KQ7NO4O4S99!$+x87;Q34Q4OO4S9:Q36Q7A!$+&476Q96Q4PO4Q!$14+!uO'3>!uG&;Q70Q33!t=%<O4O4fTQ4;Q23fS!$$U$m!%=kD!s%/!%=w=!s2$8R!#b,,9=O1S9>!#bC19?O!#bV29@!%=v%9@O2O3S9Ag01kWg01lCQ4S!%=v,{O1S9B!%=q+!ss$!sY$C!sL&!%`/-9=!sD'DQ8TO5S9E!%H#/!wH5!w7%!w%&?Q8`Q3z!%35&!v_+!xX&!&#}03pO1S9F!uL+2S9G!w-7O7S9HQ!%=g-9AO2S9!#nB%!%=g'4;O2Q9I!%=g29A!%=g@!uX$O4O2S9JO!%=g,!s^$9J!$bf$loQ1H!t_'fm!}y&7TQ90!#?Y$92!#5&%3RQ3Jg01nSS9KQ1?O2Q3NQ!s1$g01o<g01oe!w4$<Q9Cf0Q7PO5fU!sx&4;Q4AO3!$2^+O5fnO4!#ZR&!%?6%9HO2S9Lf0g020UQ9LO1O;!#G;+7TQ8UO2S9!#Cn$!%lz&!#Bb'!#:h%2S9N!#DE'9O!#DE27S!#5`&9O!#AZ&f!#M>%<Q8fQ8fO3e!#6@2!~z$!#6@+!sk'!%R7&9M!s]&!%Gp$!v_&S9PQ2`Q7T!#5J01<Q9PQ8f!%Rg/o!z&'!$8d3!$81-7GQ8|!~K$!zH%7!~z$QO4fUQ!y|%!$6]2!%RgB@!}u1!s;$!}`5R!}`5S!}`'!#Je$9T!%R_/!%iq'1fQ!sd$2O3Q!}3%4S9U!}30!uc0!$>A,76Q79!#4z+!#6[$9!%e8&!#7%$:Q7B!%>I$!u|&!}I3@Q!}A1V!$9z8!}>1TO2S9W!}>29GO2Q9W!}>4T!}>BU!}>+X!}>0TO1Q9X!%R4W^Q7M!#:n$!$=&+sQ9!%BE$O4S9Y!vd-!#:51!#DE&O!$@g%9ZO2S9[O2S9\Q3U!$An,nO2S9]!we1D!#;&;QO!%DI%Q7E!w`&IO4S9^!%C0C!$Du%S9_Q34Q9;!%C0-!$C|'!#Bf$T!u0$!#Bf0S9`O2Q4LO!%CS57;Q9\!$C8$7>Q7A!v<%aO4fVQ!xy%U!xy%o!%Rt;73!#5c$9N!%`G078!#4<%bQ!#4<69Z!#4<'c!#4<+!%`Z377!#4<'!%7O$!sB2!si&e!#4O'9eQ9e!#4O68!#4O07!#4O1b!s]&!uK&8!#4O%fQ2`Q78!#4O4fQ9e!#4O/p!x'6!y~29\!xC,!y=29!uB'!#BA'g!wv$9]Q!y8'!w]@!#4uN!#@84!s+'!#?{0!%`d49!%xn49!%xn&9!%xn$9k!#5>/!%`D'1fQ9!%xT0!%a&-9!%a&&!#5V$l!#5V;!}p89cO2Q!vO9S9mfV!#?n5!&DG,9!}~$o!{S9!#5N0kO2S9p!#5N2VO2Q9p!#5N3k!#5NAl!#5N'q!#5N/kO1Q9q!#5NWzQ7!%^]$!#HJ,sQ7=!#5N'r!v\-;Q3T!zN<7<!zN3s!#5P,oO2S9t!w_1_!si&7QO2!#4S$!#5r'76Q94!#40%S9u!#5GD!#7c$S9vQ34Q7L!#5G/J!#5G/UQ1xfP!#5G2wO2Q4O!#5G7D!#8<8P!#7F$S9x!#7I3O4S9yO4fWQ!y;%V!y;%p!#5h;9[!#5h%c!%a^,pQ!zH$!y~9!%a^B!~-54!sJ4!s>48P!}]/z!s3/{O1!s$AS9|!~5'|!~5%}Q40g022!%az&!#Jz/{!~701b!sA-z!sA,!%a}'!uC/!#eU+!tF%~!%b6%9~!tF$:0O4S:1!~n&!va$!%b6%22cS:2Q1;Q9`!x<'bO2S:3O3S:4Q2<Q2!&6e2:5!~DG}O2S:6!~D3oO2Q:6!~D4}!~DA!u1$!~D$:7!~D0}O1Q:7O3dQ!%ah7!|i0!}l1!#902x!}`,!}[&9tQ!|t'!zx%!%b$$!zw<!%a{&!vm'g023P!%aj'9o!%b'+:0!%b',9oQ!%ax5:5Q4BQ:4Q9nQ2;Q21!%as%:0!#cW%2;O2Q4CO9O4Q:4Q2GQ!%a^'!tO&wQ:3O3!%aY0!sA%!~S%WQ8=O2O1!sM,!$b],!#3^;!s+$4OQ71!#5y$!#4o+!$_r<S!~s$:8!#5^'!#XF-9v!s^4!#3U&S!$X{$S:9!#6E,!t;::8!#6i0!#6f,rO2S:!$\y97H!#5{$:!y$'6}O2Q7G!sc+qO2S:!#5N,7>Q9;O!%aQF94!t%&=Q34Q76!#6~-!#86'!wQ%X!ud$!#6~1:>O2Q7!#EG7!u5,!%q~%:?!v-0:9!#6~$?!u=+pO2S:!&/Z&7;Q7KQ7EO!%b+&ZQ!%b+'!~N5!$fq:i3>2KzpB113>!%b''!yw/VQ8:!yw+S:!%1+$!#ln&!$,x+1b!#E3%:3O2S:BO3S:CdS:DQ:C!&#_%:B!#hP%2!$mR$K!t3,YQ1xfT!vY1O2f0O2S:E!%2F-1!$16$6!sm3!w,$!#5J$F!$HA%!#if$!$}$'J!$}$%:G!$~\'1Gf2f1O3S:H!#p/%:I!s>&1f0O3S:J!sd,!$}-$:K!$K+$:L!#o`%:L!sX&3f2O3S:M!$K2&245!$K/Dp!$K&-:Ip!$K&,!%ee'!v@%ZQ1xfU!v@3S:N!%=p%S:O!wP&!s9$O3S:P!ya$\!wg'!ss&f0O1!vJ%3S:Q!sC%g024US:R!sK%f1O2Q7n!sK+S!v;'T!t0'!sO'0!sO1U!t931!t9-V!vO'V!sl32!sl1W!v`+55f0O1f1n211!v^$1!v^,i3?1w!v]$?Q1<Q:T!vT$?f0Q7pf\Q1xfW!vK/S:X!x-%Y!tL2Q:X!tM1Z!zl&1`f]Q1xfX!sm,S:[O2S:\Q1GQ8!&R:$hf0!sw'\!sg&]eQ1_f\Q!sS%^fRQ:[!#uo2]O2S:_!#uo1:_O1S:`!#uo$:a!#uoB:_Q:`!}?&:`O!#uo/SO4S:bQ:a!#ur>aO2S:cO1S:d!#uu+!s7%eO2S:f!#u{dg026VS:g!#Q/&pfmQ1xfh!{-02S:h!%\o$:i!tW&:hO2Q57!s4'R!sf,oQ1xfj!sf3j!sf&kO2S:l!$,b-S:mg027GS:n!sk,nQ1xfi!sk1!sh&og027hS:p!w^&53!$<$$1S:q!xX'!$K;$uQ53g028AS:rQ!tP&O2Q:kO!&rP'S:sg028^S:t!sH%Q2Xg029Eg029kO2Q54eS:uO3S:vQ1\Q:lQ1^Q:k!sr&S:wQ2Ag02:QS:x!u5,pQ1xfk!uz3y!u8&zeS:{Q:z!$2=51!$I}<7{!$U=5S:|!$<'8_!$;q8!%>H8^Q1Gf5O2S:}f5!s]-5!%XH/:~O4!%+or6O2!$Jv$;0!#|V+6HO3S;1!$Jy-;0Q66!#|@'S;2!$8\Z!$;aB!%>X$k!t7+3!$9o\D!$nWF!%?k'S;4!%S0b!sw$8s!sw+5!$:}As!v~$!ub'O7S;6!$:sZ@4__x5pB013@!s+$7!s+$8!{I9!$M2'3!$$o$;7!#F@%4O2S;8O2S;9Q1JQ;7Q6tO2S;:O2Q1\f6Q!%A|$\f8!%B7$6!{t$1\Q!%Qt$xf4!#8Z,;;O2S;<Q1^Q;;!$:w$!$:hQ@!$:n-!$:h'pO2S;=!s3&mO2S;>foQ1LflfmfpfTfdffO!v\%t!tj&oQ1xfl!tj/?O2!tg$?f!&}W$;@ei3A2H!$&2$Ai3B2H!$&D$B!#~D$p!$':b!t`$!%C%E!%0X%Q:^!#;u$;A!&$%&_!#<^$Y!u>/BO2S;CQ1!%>l;J!$?h$2Q1mf}f^!#>8$Z!si/DO4S;EQ1nQ1GfZO2S;F!%3<7XO2S;!$ip+?!#E?,!tG8Q1b!tH+|f]f[Q;B!%?p'YO2S;H!t68WO2S;IO3!$5v+!$5n$!$8p-;D!w|%J!{/%!#NB+Z!zP$8eO2S;KQ!$6/4_O2S;L!#?>1;LO1S;M!#?>$;N!#?>B;LQ;M!#?>%;M!#?>0UO4Q;N!#?;88H!$5}'8I!$5xg:g!#<F&!#>G&j!#>U:qQ;!&~c$;O!#;M$;PO2S;Q!}C/Q:nQ!#;l%Q!#=c';O!#=c'Q:rQ!se&O2Q;P!#=^+Q:t!s@%Q:uO3Q1\Q;Q!|n$P!sT'2AQ!#=8-rQ1xfm!#=81;R!ti&SeQ;SQ8uQ8xf0!~;$!$5Q&!tc&!$>l1n!{6/!#=9$!y-2n!y-+O3e!|z$Ap!~<~!~<:8!u5$!#Qu&;JO!%/F&;K!#^6$>Q!#VX6Q1xf[!uY/!%:e%!sS$pQ1Hf}!#WsD!#cS&fsO2S;V!#W}$!s8%x!#Vo=!v`+\!wk'W!#X+5!#Ud+!&UN%;X!#X=;\f]!so%Y!#qH&;ZO2!#v+0{O2S;[!#Uc8:<!t1&\!tz<^!s}%!t6&^Q:!&_&+zO2S;_!#V_3:!v-/uO2S;`Q9vO4S;a!#XRE:!se%S;b!%8k/!#\'%S;c!#Xc-!vJ,]!sE&d!#Xt/a!vC$!x]/eO2O1S;fO2Q:!&;m@:!#Xw%;g!v:0;YO2S;hO2Q:;!u\+yO2S;i!v$4!$4S%;j!sM&tO2S;kQ9_!#Y='c!&mL%b!#X|$|!%610012g!#7a3!xj&Q;U!y^%S;l!y&0[!s=%!#7_%m!#7_5`O2S;n!#7_2nO1S;o!#7_%p!#7_CnQ;!$bf&;o!#7_0VO4Q;p!#Ot>dO2S;!&07/;!&07%!#7ngy!#7n/y!#7n1!#5q'rO2S;s!#7\2!#7<%!#7\,R!#7\0R!#7\'r!#7\1R!#7\/sQ1^Q;r!t;&t!#7_4sQ!#6_$S;u!sK&veQ;v!#E0%!$H{[!$Hr080Q5t!$Hm1!$I<1{!sH'!$HxQ!tw&!#9=%!zV'1xf0!}$,f1!#99'!z_'0!s:&!$Hm4f0fqfp!#:>2!t#-o!~%/wfp!t&4o!s:&!#:<~!#:<Ul!#:<+m!#:<4!~0+e!#7u$!#:+-~!#:+D9_Q;k!#6r$!#42+!#9s<!#7p%!#vn$!#9s2;g!#z;>!#<3-]!wQ/y!u,%!#jg4|O2S;z!t}0;b!ti<_!sm+;cO4Q!#:T'!#7|&fv!#7]%S;{!#9AE!#=0%S;|!#9A0!%KE%;}!#9A-!#<T'!#90$bQ!uK$1S;~!#89%!#8y4!#;|2!v9+!#;{%<0!uB$:=O4Q;_Q!#;E$O4fd!#8C%c!#8C$}!#8C4f~f}f|f{fzfyfxQ;hQ;ffuftfsfr!%TD$fnfmflQ;W!%I,4!%SN%^f]Q;e!'Iy-!#8V+:c!#8L-:e!#8D$<1!#a=CcQ:e!#a=&e!#8D0WO4S<2Q<1!#8G>eO2S<3O1S<4!#8J+<3!y\$<5!#8Mh!#Hd&<6!t1&;O!#8P2!#6n%<7O2S<8!#`Q/<9Q:n!#8r'<:!#8V,u!#8V0u!#8V&<7!#_l,<;Q:t!sC%Q:uO3S<<Q1\Q<8Q1^Q<7!sZ&S<=!#8\2tQ;w!sA%>!tJ&?eS<@Q<?!#8_E!%t+s!%@?&S<AQ6pO7S<B!#Zp'<B!#YNH!#8n&!$~N&0O2S<CQ6WO!$~c,!xh$DQ6U!%5#6f0fsftfjO!%E4%!s],sO2Q1]fsfrO2O2!#87~!#87?Q!{X;<4Q!{6h<6Q<9Q<:Q<;Q<<Q<=Q!y%%7bQ7cf0fpfsfi!v=,]frfo!v-~!v-~!v-`!#hK?UQ!%2s:!$|c52!#hK2!#gl;f1Q!#gnjlQ;1O3S<EQ5}Q6n!$xuaB!}h$!&$%}!%A9'!sSAo!&$%:!u/;!#FXA80!%o_/!&9t$!#faT!#fY/!#fP:6qQ;8O2Q6sO!#f-&U!#4e-5O2S<FQ1]f5!#f9-Q1bQ8E!#KB$8E!%4g$!#f$X!#ez'qO2S<GfsftQ1LfpfqfXfhfjO!&76$!#5i+Q1xfp!#Bs,<H!tU%<Hfo!#5z~!#5z~!#5z`1!%Tj@!%'YV{!%'N/S<I!#;[+I!zHC!ys$]f0!&?A'1!s0$!y%/f0fpfg!#Lo+]fo!sJ$!x&~!x&~!x&~!x&:!#3^8<A!xDH!#@>$kO2!#sL+<J!xN,J!xNH\Q<C!xT&k!~u'<D!x\&kO2!x^4rff!x^,\Q<!y:$q!sR&!xf~!xfAf!#Q9$!%nm&]Q1xf_!#h1-Q1]fbQ1xf`!s<3cf_O!%V:+Q1xfa!#Ue,cO!%10&`Q1xfb!sd-!#Gh%fUf5f4f3!#]L2gO2S<K!#]L1<KO1S<L!#L-%M!#L-B<KQ<L!#L-%<L!#L-0]O4Q<M!#L'>kO2S<N!#]L-<N!#]Ll!#J#'wQ1xfr!#l>1<O!#]j-<O!#nZ:yQ1xft!sc3!#mQ$S<QO2S<R!#^02!sc+xQ1xfs!sc3S!#^N1<P!#Lv/<!#nV'<Q!#^N0!s@$!#^N'<RQ1^Q<Q!sT'!#Lm1zQ1xfu!tJ3T!u/&UeQ<!%a/$!#LvV;5!}}+!%irJ!#>K&]f0Q8w!&-m9f0fwfufG!#HN-tfvO2ei3C2H!|Z%Cp!}t~!}t9Q1]fdfb!%pF4hO2S<V!|R3VO1S<W!|R&X!|RDVQ<W!|R'W!|R1^O4S<YQ<X!|U?lO2S<ZO1S<[!|X-Z!#@C$\!|[i!zs&S<]!|@'S!|@2!yq+^O2S<_!#UZ0`Q:n!{?'S<a!{b-T!{b1T!{b+^!#UZ-b!{e$T!#UZ+c!{h$_!{h$^!#UZ'd!{k3{Q1xfv!{k1!tS&eeS<fQ<eQ!#LR8!%d61W!%d6>!#LO-8?!$5t2b!#LAE!#Aq\!#hb$C!%IO-!}R1!%GX^!%ex%!&;c'!#i^&8CO3!t=9!%X$b!~}$E!~}-Q1^Q;:Q;9O2!&FB'!#Ik@f0fxQ1LfvfzfGf_!%W@&Q1]fyfuO2ei3D2H5!~8$Dp!#3X2!#3R~B!%vo0bfdO2S<gQ!~@;<[Q!}vh<]Q<`Q<aQ<bQ<cQ<dQ!{`NO!{`+S<h!sM&<h!%Si=!&Ut8!#zI$!#JJ_t!zK$H!#T{J!t1V!$:U%!t15!}?B7d!$;b+!}%F!}@WH!$<o/!thI!&Xj%{!thL!#=n,!tsW!#Ye%o!v]V!#W'+8!%R]Z!{501^f1!%cv$^Q84!&h4$Q!%QV$8E!#B2'1]f5!#V]&f6f3!#H6'!$=q$1JQ1Jf6!$?/$<i!#pc%7O2O2Q1JQ<iQ6J!s3%!t%$5f6O!&6V8!#4bFzQ1LfxfvfEfFfGfHf_!#W8+!t,$ufw!#w$&!#4e~!#4e?O6i3E2H!%VE$Ei3F2H!%V_$F!s+$!'~O$!&mC$!$e$$3O_Q;Z!%>o7!#tV,[!vd$!$0@$!sR,!s+$]i3G2E!u7$3G!s+$>!sD,!s29013>Q!$]b%!&$_$Q!$\x::E!&%#-!$\N1:F!&$m%!yh%!$\;&:G!sz&pQ:H!+O7'<j!s7$JO!$_,'K!sM$S<!%M-&<k!sH$M!sY'g02<0S<l!&Z$Q<!&Yz$!&Z$%Q:O!s|$PO1Q1<Q1\!s4$QO1!s-$S!tm,m!s7$U!s?&VO1S<n!tg'n!s:$W!tg/Q!$Ys<p!$Yn'<mpB113?Q:Y!sh$ZO1!w&'\!s+$pQ8FO!x}%hf0!sJ$]O1eQ!$Xg&!$WL::dQ!$W#fQ:iQ:mQ:oQ:sQ:vQ:wQ!$R{,!#c16GQ!$RS?!#:s/6!$RA/6O2f6!&i^0!$RyA:}!sW/!sc3!#t9}mQ1GQ3gO2S<!#7Q'8D!#<@Cg02>5!#8cUo!%g806!#9{C!$T/[!%ee89O6Q!$Sr^!s|9:O6Q!$S]/!$R?&!#j`\i3H4__x6!s4$Hp!$RI-B!%f4<!#4L'<Ff6!#:&'6Q1bO3Q2?!#Gl+6=Q1JQ6;Q8!&|Y%\f:Q1]!%ed$!s6%<!s6%!$rD$!$Pm$5Q1xf6!#i}-p!#<D$<p!#;P$!#;7Xp!#k`+Hp!%fX6;=Q;>Q;tQ;r!$R`-2fE!$Rd%!#8=$tQ;@!$3\~!$3\@2O6Q:pQ;AO1!&i]&JQ;C!$nJ$<qQ!&i_:f0Q;EQ!$QB3!$Q8'gf?Q3G!&8X+<q!#9i'!#S=$1_f^Q;DO2S<r!$c%%!xW&!sI+!tU%3!#:-'2JQ!sR%2!&<0,Q<l!t~'f0!&3;2;HQ;IO3Q!&_'E[!&_';;FQ;G!&_',ZfX!$q6'[fY!&?,&f\!st$!&_'/`!#d-&aO2S<s!#Y{$!&_'+<g!{R'fc!#CX+pQ1Hp+01E!&TF$p+01C!&TI/p+01Bp+01Ap+01@!&TR:!$z#&!$3Q16fd!s?%f5f4!$2p+fwfv!$2n$Q6~!$2o%3!$2q$fkOOfj!&T8%iO1Q25p+01D!&T;R!uQ,@!$9yEvQ;`!$9y%_!$7#,^!$9W4\!$L;;^!$8N$S<t!$}RD;]!$}R;}!s],!t@%|!$9f;`O!$9f'}O4Q!$:G'!$8Z&fw!$8J'!$9cD!$<q%34Q;j!$9O/g!$9O/cQ8G!$vN$Q:=!$9L7!$;f0<t!to%!$;W%!$;?$O4fe!xQ&d!$9;$~!xN2!&\e8_f_!{K%b!{T$<s!#7U'fa!#lI,bfb!{H5D!{H,B!{H4!{C%f~!{E;d!{E9bfc!{E-!{C4fr!sq6b!sX&!$;K$3!{Z%fjOOfi!v1&h!{\+C!{\S!%Fh-<0!yz&Q;~!z8-!%1m&!#er2bO2S<u!#er2uO1S<v!#er%w!#erCuQ<v!#er&v!#er0XO4Q<w!#eo>fO2S<x!#oF/x!#oFl!$;Y%!t'&;R!#ef2!$:T&yO2S<z!w,/Q:n!$;t&!#e`,>!#e`0>!#e`'y!#nD1>!#nD/zQ1^Q<y!#nD9uQ<!'6y$<{!t]&|eQ<|Q7XQ7Yf0fr!&SJ&Q1]fqfq!#}1~!#}1B!}F$]!y_/8H!yU/8I!yM&}!%s}CHQ8I!yM&8I!yM1YO4S<~Q<}!yP9<KO1S=!$-&%Q<LO2S=1!yGj!$BD%=!yJ+u!yJ3!wk&=!s'$!'[\0=5Q:n!yl+=6!yP-{!yP1{!xz'=3!#l2,=7!yS${!#l2'=8Q1\Q=4Q1^Q=3!#l2&=9!yY3vQ1xfq!#l26=:eS=;Q=:!$<l'sfufE!#sD0r!yi'Fp!yo3!#fj~!#fj1]f_O2Q!xf;=0Q!xSh=2Q=5Q=6Q=7Q=8Q=9Q!v=&eQ7ff0fs!||,QQ1Gfrfr!#\A&!v<~!v<A!&]m'Zf0fO!&]m>!#[FNn0112g01!%B&$!st'!sJ&gOBOBi3I3sfE!s=$IOB!s-1i3J2R!#_L$Ji3K2R!u}$3K!t[,!&_JB!tO9!sJ&!tO$!t@1!t$%i3L3Rsp!s9$!+]r$!#>t$]!s+$^!s+$_!s+$`!s+$!+`i$!+V\$!+a%$d!s+$!+d?$!+`B~!+`B~!+`BCi3M2I!#S$$!sn%Xf0O!u^%Xo").
Qed.
  Lemma L_988 : forall m (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x23 x24 x25 x26 x28 x30 x31 : word) (fc : fcsr0) K
      (ws : list word) (big : list Z) (lo a r rp z zm e : Z),
    midw K m fc 0%Z ->
    u32arr bsegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    length big = 128%nat -> (forall i, (lo <= i < zm)%Z -> znth big i = wval ws i) ->
    (forall i, (zm <= i)%Z -> znth big i = 0%Z) ->
    (0 <= lo <= a)%Z -> (lo <= r)%Z -> (a <= zm)%Z -> (0 <= z <= zm)%Z -> (zm <= 128)%Z -> (r < zm)%Z -> (r = 0 \/ r = 122)%Z -> rp = (bv_unsigned sp + -1056 + 4 * r)%Z ->
    (forall i, (0 <= znth big i < 1000000000)%Z) ->
    (-2^20 <= e < 2^20)%Z ->
    prov_R (K_p1 K) (K_prefix K) (K_pl K) r big a z e ->
    ffp_H o0 w fl t (K_p1 K) (K_prefix K) (K_pl K) big a r z e = Some (o1, ret) ->
    evt bsegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 (K_p1 K)) x19 (Z_to_bv 64 (Z.lor t 32)) (Z_to_bv 64 e) (Z_to_bv 64 rp)
               x23 x24 x25 x26 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) x28 (Z_to_bv 64 t) x30 x31)
          (K_Ft K) (Z_to_bv 64 0xc03b4) fc None m (seg_rom bsegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_fmt_fp_t988 ()) [] "#%~0p%1p%2p%3p%4p%5p%6p'2p'3g0027S10g002ZS11g0038S12Q!s%1g003]S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g004BS1;Q10Q11Q15!s\%<O1pB1000Q1:!s%\g0065g02>Yg007OS1=Q1:O1Q1=g007oS1>O1Q1>!s%5g02@7f9fOf:g00D7S1?O4g00;=g009dS1@fPg00<SS1Ag00=0S1BQ19p,2spO2S1Cg00=ZS1D!v855PS1EQ16O1!s$/S1FO2S1Gf9!t6$>8S1Hg0000S1Ig00>RS1JQ1:f:O2g00?2S1KQ!s%~!s%~!s%~!s%~!s%3g00?QS1L!x&%MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1S!xS,T!xd1!s$GS1U!s/'VO1!s$~!s$vS1WO3Q1HQ1IQ1JQ1>f:O2Q!s;%>g00@0S1Xg00@KS1Yf;f0!{D$@gS1Zf0f6O2O2!sd$>g00ACS1[f=f1!sJ$B[f>f1O2O3!#3+$i201ipB1120!}x$Yf7f0!sd'Q1!sT&Q1?!sW'!sR'XQ1YQ1?f<O2Q1Yf<f;!tD%Yf=f;!s/'9O2!sP,!s<&;f:!sP';g00DUS1\!~C$8O1S1]O1S1^O2Q1Zf!t'$g01^>S1_!t`%f@!tY$!s3,!sa%E!s+'!s%%!#6?%`O1S1a!vr,bO3!uP'f@Q1AQ1Gg00KXS1c!so$4O1S1dfAO2O2!w0$!u2+Q1[fFf0O2S1e!tj$Q1e!tJ'!s%;E!s+-!tk+!tz22!u-12Q1`O1!s$Z2O2!wb/g02AZg00SOS1f!tz'!v7&g!u2-E!s?/hO1S1iO1S1jO1S1kO2S1lO1f?!wW&Q1lO2O2g02B7g02C\S1mfIO1g02E8S1n!s2&FXS1ofIO1fDfGfEfBf@O8!w?$;g00gCS1pQ1=Q!#9<%O2S1qO1S1rg02H4S1sp,2o0p,1wp,2flp,1tQ1mfJO1Q1n!s,%ofJO1fHfFfEfCfAO<g00FRS1tQ1qg00hOS1u!t1-p,2o1p,3retO4O2S1vO3g00R4!#9o$1!xW-C!xN&CQ1fQ!vH&!zX$wO2S1xO2O2S1yeQ1yQ1Xg02IOS1zfbg02K2S1{fLO!|>$Xg02LOS1|g00LRS1}fMO1!t7&!#=F$!w2$~O1S20g027hS21!}+'BQ1~!}<%\Q1iO1O3O1S2!zy%:g02MbS23g02NLS24fNO1!}Z$23p,1Ff1O2S25!~>,11k!y-$1!tc%OhS26Q1@fb!{h$CQ!#<Z3!y&$5!yt3S27g01;HS28g02QAS29g02RYS2:g00K2S2;Q19Q1?O2S2<O1S2=Q28Q!sL$T1S2>Q1Vg02UIS2?!vC&!sE$Q2:Q!sa$p,1wO2O1S2@!s@5tO2S2AO1S2B!sC'>Q1Sg02VgS2C!sw:2fl!sx%D!sA2!}r1!}Q5!}W5!s/2!s2%!|D%2EO1S2FO1S2G!vN'S2HO1!s$@!tf$I!tf2g02XDS2J!uF%O1!sE5YaS2K!sE:Q1o!s_=[>S2LO2O1g01@PS2MQ29O1O3S2NO3!s$64Q1XQ!y@>!vD'!ut%OO1S2P!uU/S2Q!xn+\_Q!y%%R!x'-Ng02^7S2S!x''!t`'!tK=!wE-!t;3T!t$-Tg02_TS2U!t$4!s~@!uH+F!wo1S2V!t'-Ug02a2S2W!t'8g02bPS2XfbQ2Lp,3fl0p,2j1p,2j2p,4lbfwp,1Bg02cjS2Yp,2o0O1p,5junk0O9Q1X!#4;,n!#3U&Y!s2&Q1\!w8&Z!#<3$!sT/o!sT-o!sT'!zc$!sQ3!yx'Q1Z!s2&Q!#51$!sI$HQ1>Q!y|%!vC$!#<R42!s%4!#:b'4O1S2[O1S2\!ve0!s$0S2]!uS+O3!u9-m!tf,!s2%!#9h%!s$9g008MS2^Q1@fcO2fBQ1zfdQ1{fN!sl%XQ!sC%e!#79&eDS2_g02f[S2`p,2m0fe!tO$g02h=S2aQ1@!s=/!yC&e!#6&9!ui%hO1S2bO!yK2cg02iTS2!t^$O!s<$!y8&k;S2e!s}$g00L5S2f!t&$\!vs7!{V+!vq$g!vi7hO2S2iQ1G!t-'lPS2j!t-&2miS2k!~m5oES2l!#30$!~h,mO4Q!s`&Q2l!s[+p,6canary!sT1nO4!wQ,!x2$|Q1}fQO!#;-%20Q!#:R&Q23Q24fR!#:H&5!#D|/1!w/,fQ27!tF'=!}+-VQ2?fPO!#83,!#8s'!#8_/Q2C!sM1!#8H'!#6i2Q2J!sP%!#6E42K!s@;1o!s@,!#65CfQ!#5Y&Q!#5O0Q2S!ts'!#5J8fQ!#4~0Q2U!sW4!sU1!#4P/Q2W!sU:Xff!#4F@Q!#4AEP!#4A,PO1Q!#498!sL,!s2$!#49>P!#49,P!#498!s=$AQ!#3=$P!#3=5P!#3=,P!#3=A!~s&gO2S2o!zF%f0Q2o!vA$_Q!~w'h!~`&!~r,h!~r/hQ2cQ!~<%R!~<+Q!~7%hQ!}G,!|`&hQ2kQ!|p-h!|p$!|R:T!|R=U!|RDi!|R?S!|RIS!|RLS!|R<S!|R<S!|RLi!|R?S!|R?i!|R6S!|R=i!|R6!sU9Xfi!|ReS!|R-S!|R<!sL,!s2$!|R?S!|R-S!|R9S!|R/S!|R6S!|R-S!|RBf2i223_H0pB0122i232_H!s2$3i242MI!s2$4f1f0O2n201100001012!s/$00i251!sW%5!sK20!sK,!}`&bO2g00OdS2pQ1rQ!#P/:MO1Q1n!s,%ofMO1fKfIfHfFfDO<!s_$HQ1rf0Q1vO3i261o!tN$6f2Q1;Q1>Q1rg00E3S2qg030cS2r!sh$FO4g032>S2!tG:N!tG%!s,$ofNO1fLfJfIf0fEO<g00MhS2tQ1qO1S2ui271xi281zn10112700021012800S2vg033[!uVVO6!uU%Q2v!uV$Q2qQ2r!tW$GO4!uW%O1g00[AS2w!s6'!#[2'!s5%!s[&MfKfHO4f0O3!v8'!sI3OfMfJ!sI'!tF$!va'f1Q!vF;!yk$!{W%!{8%fQfOfNf0fJO<Q2u!v/5Q!#TX%G4S2xQ1@g035:S2yp,2m0!uE$HHS2zg00I]S2{fh!#3k&GO2S2|p,2gpp,2tpfgfffep,2sp!sI'AQ1GQ1cQ1dfOO2O2S2}O2S2~fdfcfbfaf`f_f^f]!sV'!|/&f\!#A{&36d!uP%\Q17O1S30O2S31O2S32!sJ%fJO!s0'MO2S33f[fZfYfX!tR6L!|g&WQ2AfVfUOOQ24!~{%;!#Qi0!#HX1E!#Hd8!#QC+!#D_134!s5-2S35!#9h%Q2tQ1:O1S36fig00NJS37Q1@O1O7O3S38i292HHpB1129i2:2HS!s2$:f1!y98PfNfKO4Q1tQ1>f0!#3u$!za%!y6R1!y6$!xy&WLS39Q1:g037A!vf6M!x:$3:O2S3;!wC&NO2S3<O2S3=Q1:!#<>$f0!#:I&f!sf0N!sf%>fOO2S3?O2S3@O3i2;1bpB012;Q39Q1>Q3:!ul'!#;:'ff0Q1B!s1$!tE$!sh$!#b,$2Q3@O3!sg$8!sg%fN!sf5Q3!vG%!sT02w!sI1:!tq'BO2!t=&!uR%Cg0131S3DfNg014WS3E!s0$61S3F!t8$!#gt&RO2S3GQ!#h4'>g016XS3HQ3GO1S3IQ1^O3S3Jg0178S3K!sa$!t|%IO1Q3H!s]%O1!s?$Ig017]!#9`%3Hf1!sI$f0O1!#i<&f1f0O3g018:!#8<$O3i2<1y!uY$<!s+$7S3LQ3GQ3I!uh$>Q3IO2Q1WQ1^!s7&1^O2S3MO<fGO4S3NQ3JQ!uO0:fTO2S3O!uO-Q3HQ3OO1S3P!uJ&QQ!uE?3LQ3OQ3P!tR'P!tR+!tG$IO4S3RQ3QQ3Fg018]S3S!tI$<!#>&'2S3T!#p#U!s%~!s%~!s%~!s%aW!#5S8!s$~!s$~!s$WS3U!#CS$3HQ3TO1S3V!#99&]!sF%WO2S3X!{t,3S!{o$Zg0195Q3TQ3V!{l'VO2Q3UQ3W!s7'WO2O<p,4J256O4S3YQ3Xg019WS3Z!#3j%UO2S3[O1S3\!#E9%3HQ3[!#9j$]Q!sN'p,2o!s9$^O1S3_!sQ-^!sQ%`!sQ0!|n$aO1S3b!sQ-a!sQ%c!sQ':fYO2S3dO1S3e!sN-d!sN%fQ3Z!v3&g!sD'VO2S3hg01:<S3i!#lh&!#<G$!t>$jO1S3kO1S3lO2S3mQ1ZQ1?Q1gO2S3n!sm'l!#Gh%?!#mU%!sS%oO2!#Nj'000S3p!#HD&!sd$qg00P]S3rg01:dS3s!s`%f1O3pB!#GS$=2HapB012=S3tQ3qQ3r!tA'!t'/!sF$uQ!u7%!#?v$vQ!tl,0!tl3!sH$w!tl3x!t/&!tW&0!tW,!tQ'y!tQ1w!tQ3z!tQ&1kO2S3{!tQ,1k!tQ,l!tF3|!tF01k!tF5}!tF0!sh0!sF$~!tF'wO2S40!tF-w!tF,x!tF241!tF1w!tF442!tF1x!tF243!tF'\Q!y?$44O2S45!tN,44!wA2!sH%6!tY37!tY044!tY58!tY0!sh0!sF$9Q!$0^'28g01;hS4:g01<TS4;g01=@S4<!#>1$^XS4=!s1%_AS4!s]%D!#Pr%S4?g01?;S4@!s>$OO2S4AO3Q!sd$Q!s_$Q!sZ,4O1O2Q!sR&NO2S4B!sR,!s<%MO2S4C!s4'LO2S4DO3S4EO3O3g01?dS4FO2S4GQ28Q4:Q4;!sg'AQ!u&'=iS4!#@@%>R!so$dO2S4IQ!t>5KQ1L!u@%JQ!t8%KO3S4LO3Q!t6%M!t6'!s/+GQ2MQ4:!#VM%3O3Q1=!s6$g01A0S4N!tH%AlS4OQ1>f2O2S4Pf1Q!s@+NS4Q!#Mq$3!s;%!s+'!sV$3O2S4Rf3Q!sK&O4S4S!s5/O4O4g01BJS4T!#Np%1BhS4Ug01CLS4V!s;'D7S4Wg01DVS4XQ4Xg01E6S4Yg01EVS4ZQ!sQ&Q4WQ!sG$Q!sB$F:S4[!ty%FeS4\!vG$!td$]g01Q<S4^g01KCS4_!u+$!s+%!sM%2!y0+`g01GoS4a!s>$!vj$b!x1$KfS4c!sY$a!wb,d!sg&2\O2S4e!#ZH$g01HRS4fO7Q2tQ4XO1Q4U!u':_bS4g!sB7Q!u^9Q!uY$Q4eQ4^!tX'?O2S4hO4Q!tA$!s^MbO2S4i!s^&!t{D!t#B!sy%!$+f@!s%+EQ1EQ!#y>BS4jO2S4kg01GHS4lg01IVS4m!t=$`!t@&2hO2S4nO3!uu'!u;``g01J9S4og01J`S4p!uQ-gO2S4qQ11Q3kO1O3S4r!tB2g01I2S4s!tGVhQ4lQ4]!sw&S4t!sVB]Q4oQ!tm&qQ19O3S4u!x8+O8!s$%g01LI!sm,YO2S4vg01Lkf0f2Q2wg00SlS4wg012QS4x!#Y$$!s6$M]f0f2O2Q4xO3dg01N!#Jv$?f1O3O4S4yi2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1pB012Ai2B4__x2!s4$Bi2C4__x!#O}$C!t6$!s%%HQ1>f0Q1AQ1Af1!}F$!#R&%!#`;$3Q!$5U'3!$5U-3Q!$5%&YQ4jQ2ff3!yA$O2Q1Zf4Q3oO!$6},4!s='!#b9$!#:U-!s+212A!s+$B!s+$Cf0fbQ1CfafPfQp,3GLOp,4SPHIO7i2D7__arith!uw$Di2E8__sat257!s8$Ei2F!s8'8!s8$Fi2G!s8'9!s8$Gi2H!s8&60!s8$Hi2I!s8'1!s8$Ii2J!s8'2!s8$Ji2K!s8'3!s8$Ki2L!s8'4!s8$Li2M!s8'5!s8$Mi2N!s8'6!s8$Ni2O5cstr!sk%Oi2P!s5$!t4%Pi2Q!s5$!tU%Qi2R!s5$!tv%Ri2S4cstr!s4$Si2T2J!s@%Ti2U3LW!s3%Ui2V3LB!s3%V!xC$6!#UQ&;O2S4zQ3DQ3:Q3E!s+$!#Ry$!#Q^$YQ3XQ3\Q3]Q3_Q3`Q3bQ3cQ3eQ3fQ3gQ3hQ3mQ3pQ3tQ3uQ3vQ3xQ3yQ3zQ3{Q3|Q3}Q3~Q40Q41Q42Q43Q45Q47Q48Q!#?S0!#=I0H!s+$IQ!#>r$E!#<c%!sM=!#=J$PO2S4{O3Q!#=='!#=$-!#<|&!#<H0!s+%!#<d+SO4f2!#<A+f1!s2,Q!#<D%!#5PX!#;M$jO2S4|Q4l!#5K&^O2S4}!#6ZJ!#5P\`!#:\H`!sS$|!#:Qik!st$!#9F$]Q!#9;k!#7B$!#8k2!v<_!#@>-]Q4bO3Q!#?q%dQ4`O3S4~O3S50!vcH50!tn$!#8|4Q4vQ4y!}>$>!s+$?!s+$@!#7W$!#7O$!#7G3Yf2!y<$!#6K+2O2!s=$f3!#6m$!#7#&2!#7#,3!#7#0!#8-%4!#8--5O2O2S5!#qm%51!#7BV_f`Q1CfSfT!#7B1!uO$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$!#5/'!#dB04zQ3C!#dC$BO3e!sE&3=!s5%g00]aS52g038YS53Q3;Q3<O3S54g039E!s6&!s~,54Q3BQ1:eO3g00a;Q1@Q!#mg'Q2{fjQ!#mO/ifhfg!#mO:Q!#f[$S55fffe!#mP-!#mL+UO1O2S56f^Q!#m-'LO2S57Q3Af]f\f[fZ!sU&3>O2S58fYQ2AfXfW!#ls$UO1Q!#km$VO1Q36fkQ!#k`%g00YkS59Q11!#nB$5:!#W^,!#Dv,!s/3!#E?3!s/<7!#EC,5;!s3/<!#Ec35=!s95>g00ZNS5?Q5:Q5>O2O3S5@g03:_Q53Q59Q1~Q1\Q2bO1Q5?!s4&!sp$2O!sF-1EQ2OO1!sK0<!sK42!sn$!sK0;!sK%O4S5AQ1dQ2zg00cGS5B!x}$!s+?g00d4!#o{$5CQ1tQ1:fWO2Q5C!#o>%:faO2S5D!s8/gO2S5E!sm'!s]']!s]&S5F!sP'!y{$O2S5G!tH1!sY'^!sY+H!s8%Q3@O2!sL2Q58!sM&O4!tQ+jO2S5I!uL7!t&'_!t&+J!sn'5!t&4f[!sL+!#r#&:fiO2S5L!s|8Q57!v;1cO2S5M!sL32A!s}+N!u,&36!wO=!t['`!s\+O!v^+s!v^$P!sQ3\!sQ+Q!w3-t!sS$R!u1932!sZ+S!sl&dO2S5T!t&3Y!sN+U!w8,Q2|O2S5V!u6>Q56!v;1fO2S5W!t,3Z!t,+X!sP+hO2S5Y!u-:A!s|1bO2S5Z!s|3X!s|+[!w8%O4!#3_&!#yT2!~T$!#xr15\!#4'6O7Q!$#0%0Q5!|2$]O1S5^Q1tQ5]Q5@O2S5_!#ME$5^g00daQ1@Q3!z#$_O3dQ2wQ4wg00ecS5`!#Mn+0fCQ5@O1Q5`!sL&1;Q1pg00gcS5aQ1>O2S5bO1S5c!t;$bQ1uQ!s?$Q!~B$O4O2S5d!tI&cg00ho!sx&dO3dg00i`Q!$hx&k=g0010Q2z!zB=!s+%[Q5Z!w2%5YQ5HO4Q!}q,!|U&f0O2S5e!wl32~!}[5kO2S5f!t01!{@&!#9`5R!#9`$O2Q!{:$!~<3!x}+3!x}'5TQ!|mJ!#4m%S5gQ5PQ5FO4Q!|4,!{s'eO2S5hQ5X!sw$!{PA!#;A'V!yT%i!tb+EQ5KO4Q!#3F:!#;c$PO2S5j!sZ+MQ!|x%!zs'VO1Q!zO%W!zO%l!zO,O2i2W1tpB012WQ52Q53Q58Q3AO3Q3@f0O5g01f]Q1>!t=+O1S5kQ5k!w-%Q2ffNfP!#=k$lQ3?!#yr&:!#Ay$Q5kO2!#yl0>fSO2S5m!#yl15mO1S5n!#yl$5o!#ylB5mQ5n!t;&5nO!#yl/!z$$o!#{22UO2S5p!tD3pO1S5q!tD&r!tDDpQ5q!tD'q!tD1JO4Q5r!#PO&!#r5&VO2S5sO1!#li&HQ5sO1O2!#Pk0!#q=&ZO2S5t!sT0t!sT%!#Q/l!#Q25!#hj$?Q4JO3Q4D!#fo&5u!#P[+S5v!#P\8OQ1>f4O2S5w!#PT2R!#POh!t'$xQ4^Q!#e;5!$[]%2Q4bO3S5yQ4~!#N15!t4@!#Ld'!#Nt'`O3O3!t?$m!t?,5y!sQ-]!sH$5x!t:+!#LYNi2X4__x4!s4$XQ!w`/!#\X'AQ1Af2!#L'-!~y$z!$25'>!}7,1!#]O$!$0h&Af3!s^%5zO2f4!$n;+!#L>4!s+$X!#\`&cfafQO!#ZV$!#L7~!#L748!#L3/5l!$1H%Q2p!#5v,!ue'O!#Je&!sB$x!#KW1!#:4CUQ5M!#6%%LQ5J!#:4/OQ!#:&5!#9R3P!#9R+!#:A0lO2!t:1g!sj<S!sj,FO4Q!#:w2!#:>'<!#7~'h!#:>K!#<c&P!#<c%!#:;,5WQ5K!#:1NWO1!u`+Q5Y!#<<@!#:-$Q!sW-T!#;H%!#:'&W!#:''X!#:'$m!#:',!#f%$;g03;KQ2r!xD,flfkfj!#Pi$!#PE-Q5if_Q32Q33Q5jf^!#P++A!$>4$4fVO1fWfUfTfSfR!$:~%4f9fKfJfH!#:72TO2S5{!#8q2{O1S5|!#8q%}!#8qC{Q5|!#8q&|O!$4}35~Q5}!#::2VO2S60!tG260O1S61!tG%62!tGC60Q61!tG&61!tG1KO4S63Q62!#:=2WO2S64O1S65!#9j+64O1O2S66!#:C8[O2S67O1S68!sZ-7!sZ%9!#:Ik!#9q%!#9l2P!#b~-S6:!#9XC!#^a9!#otE!#az,S6;O7S6<!#9I'6<!#8@HS6=!#8%&!#]c&0!#]c$0f!vO$>!#]J,!s8%?Q1Y!#7z$S6@!$$=/!#7b%S6Af0fefffYO!#jc$!#7T~!#7T3Q!{%%!yf/65Q!yD268Q!xz~!xeE6;!wq,;!wqKB!t=&6>Q6@!w>7Cf0fafefW!w>~!w>~!w>N6=Q!y|$afbfV!y|~!y|~!y|Q!#3u3OQ1>!}G%D!#FD`!#3P$!#oW&S6E!zX,E!zXCS6F!zR$Yf0!#j1%Yf1!s0$!z]/S6G!wq$UO!#vC$!wo~!wo~!woK8Q4:Q5uQ5v!#u8,!wkFg!x&Y^Q!$/-J!sS%!$-{6!#9z_!sw,!yDC!yA$!$$J&0!$$J-0!$$J'XQ!#9W%Q1bO2!y^1f0fdfS!y[~!y[<f3Q!%FN+Yf7fR!{R%VfS!s/%Wf9!tz'Q1ZfTfWO!%8j&:fU!#LP',5L_9a8frfqfpfofnf5f4!#Di'ffe!#Di%3!$\\&!#D_$fYfXfWfVf:!#DW'PfOfNfM!#DQ2ZO2S6H!#C02HO1S6!$Tt%6J!#C0CHQ6!$S|&6I!#C00OO4S6KQ6!$Sq3\O2S6L!tG3LO1S6M!tG&N!tGDLQ6M!tG'M!tG1QO4S6OQ6N!#DQ2]O2S6PO1S6Q!#Cu,P!#Cu$R!#DQ8aO2S6SO1S6T!sZ-S!sZ%U!#:=mkflf_!#:=~!#:=;!wk%!vP/6QQ!v-26TQ!udiBQ6Cf0fjflf^!ud~!ud~!udVgfkf]!ud~!ud~!udN!#[D/!#`%=!$1f$SO2S6V!$HH+{Q4D!#]C$FO2S6W!sf36V!$II,DO3S6X!sS+Y!sS&!s/,!se4!tD&QO2Q!s_+!sJ:RO2!s7'CQ4K!tc+!$IX2!$3^<!$3X%2!s<1Rf5!#b4,!s2-!#bB$!sg65!#by/5O2!s\25!s\05w!t/=!#cFE!#c]\E!%DZ$2S6ZQ4oQ4e!#c<P]Q4^Q6Z!#b]+!$2~B!txWeQ4l!t3,!thJe!$Df/!thF!#A:D!tQ6!$8=r!t1,!sS@6Z!#Un/!$7>be!$9`0!$:k|!$Ox$gO2S6[!u_I[!s^$e!u_56<!$7D&!$7HP!#ie$i2Y4__x5!s4$YQ!#5U11Zf4f!%UM+1f!%0E'Q1Yf4f5!#D<$5f!#F8'!$7~$6!#Y<-7O2S6\!#Dv$4!#gO$Yf7!sb%XQ!s@'8!s@%!s['!sh$Yf6f7O!$7y@!$8,=!#jm$!s+$Yf0fhfkflfgfMfCfDfEf\f]f_O;!v>$!#=U~!#=U~!#=UEFQ6Gf0fgf[!#QE~!#QE;!#=S~!#=S8!#]4T!#5ICo!#bY-]!}1,]!}#I!|\,0!%aF$Z!#b/$!zw5!wo$jfZ!#BF~!#BF:fFfEfDfCQ1ZfX!%la$3=2Q2rf[fYfVf;f:f0O7i2Z3Hl!$$3$ZQ!%Ym'31g03>ZO3O1Q1Yf;fY!sg$@2Q1mf^!%$i$!s,$of^O1fYf\fZfWfUf<fDf;f1f0O=i2[3Hz!$lX$[i2\3Htf!s3$\f8Obi2]2H!#nS$]i2^2H!$Up$^i2_2H!$V2$_i2`4x27'!s4$`i2a4x12!s4%ai2b4x11!s4%bO`!$BB+2}!#sK$f0O!$R3$5OBi2c3sf!wA%c!sY$9!s+$:i2d2zS!s2$df0O!uv%!%+%/NfLfIO4Q2t!s<$O!%+#'u!%3b%p!s4'!%2V$qp-0f0g00P@S6^Q3r!%2$$6!%2$$!%8>%e2e!$i{$eg00Q9Q1vf0O6Q6^g00QUQ38f0!~>&5!t|/!sq'1021112801!$ZR$!sP$:!s+$!ui%!$VJ$4i2f3Rs!$Z=$!wB%9i2g2PR!s2$gi2h2He!s2$hi2i4ALLW!s4$ii2j3Hrp!s3$ji2k2Hr!s2$ki2l4Hrzm!s4$li2m3H!s3&mi2n2Hz!s2$n!s+$=i2o4Hlo!sa%oi2p3Hl!%9^$pi2q4ZERO!s4$qi2r3REL!s3$ri2s2L!#:u$si2t2!tb&ti2u3BIG!s3$ui2v2MV!s2$vi2w1!u<%wi2x2!t^&x!s+$8i2y2!u?&yi2z1!t[%zi2{1!zY%{i2|2!te&|i2}3big!s3$}i2~2ws!s2$~i301KpB0130i312f!y[$31i323x3!zm$32i333x3!xF$33i343x28!s3$4i353x26!s3$5i363x!xF%36i373x24!s3$7i383x2!{{$38i393x1!xg$39i3:3x17!s3$:i3;3x1!st%;i3<3x1!st%<i3=3x1!st%=i3>3x1!st%>i3?3x1!|r$3?i3@3x1!u+%@i3A3x1!u+%Ai3B2x!t5%Bi3C2x!t4%Ci3D2!#?=$3Di3E2!$`d$3Ei3F1!w5$3Fo").
Qed.

End FmtFp.
