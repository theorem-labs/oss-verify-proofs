(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/BA/F_fmt_fp_t100.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 46 of its 368 lines of code are new or changed and 47 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.Spec Require Import Prelim SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.SF Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.P Require Import FmtFp_split FmtFp_splitR FmtFp_splitH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.A Require Import F_memset F_memcpy F_fwritex F_pad F_frexpl F_divtf3_main FmtFp_facts FmtFp_facts2 F_fmt_fp_lib F_fmt_fp_calls F_fmt_fp_pre F_fmt_fp_pre2 F_fmt_fp_pre3 F_fmt_fp_pre4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.Lib Require Import ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.A Require Import R_m2s I_consts I_qck F_achk F_fpA_kit F_ifrexpl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_fmt_fp_t100 () := KReplay.lz_vm "#$l-I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit5GzFPA3Lib5Fcsr05fcsr0!szg1A<F_fmt_fp_pre4midK00!uD<4list!sF/!vt4Z00C;!tde=!td+t1005FmtFp3emwC56Stdlib6ZArith6BinInt1Z3addC!v,tK_pl!tA<4land!yw>Z!yRI1!u,_4GzFP3Lib3Arr6u32arrC!z$h6ImageA5asegsC!|x@;bv_unsigne!v-A!|535Logic2eq!z1>3nat00C!|n<lengthK!se@2!sEA1!te83and00!xl<2le!sB>t!zg=pow!|n=prod00!y$d1P<!|A$_splitH6ffp_H6K!#4SB1K!tgA!zii4Exec3evt!#3/z;!}x'ost!u$h6MState2MS!suh5Frame3mkR!|fA7Z_to_bv!#5-vFtC!#:/m3fcv!ytD2C9!t@]6Common8PropExec7seg_romC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK!#;ux1!{-{4fin!xku5K_pad!{/h2FP4frm!#7D2!#6>%not!wdA3Sem7reg_ge!}^i4Step8rw_cellsK!#@T@2I!~&hCells4cell00K!sxs1!#<=?1!t>t5!z+t6K_jk40!{+xfx!}0{2Fp!yTB!wBu2!vBwjk3!xAy12!s~y37!s~g9F_fwritex5wfile!tzqlib2zb!#5K+5Lists7ListDef5skipn!#5i13Nat3sub!#E@2Peano2le0!|0u8K_prefix!#>}vp!#K|iMem7mem_!#;/a!#B915munch!#Q>{Wfp!t{owmono!t{{8hi!#;T$!u$n3stk!#LN<sub!#=cno!u5e!~t,X_Layout7got_ssp!s|q9ssp_guar!#B<h7ZBridge7zr_wordK!#Q\;!#Qw82or!#Qv=;land_nonnegC4!sK&9micromega;ZifyClasses7rew_iff!sr<6of_nat!smB5mkrel!#DZ77iff_sym!t034Znat5Nat2Z7inj_iff!u|82eq01!sc>6inj_leC!#6|8t!s`D!sH?9is!ve'!v>;>pow_po!sN'!wt84True!wv>:pow!sf+!w-4:ZM!w9,!s_$!z4$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula06!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Xc<uni!t\?4kind01!t|F3!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203K!usA1!vZ<8B!t\&C!y'@CZ!sT$Checker_sou!w7?bool!#jZ-!sF81!t@A=!t@0C!z#<4fin!#f8g=!#@1/9land_le_r!{h@2!y$F8!sJF5!xyE2!#5P76eq_!uwb4GzFP4Spec!#@-%!#U5f!sv-6CHR_sp!#i~=xor!t?o8LEFT_ADJ!#?K<max!yJu6pad_idK!{>@!#6]/2!~=D5Psatz06!sOK2!tLN1!{A@3!zQE3!w#=opp!#=@8f_equal!#3C;:comparison!#3I=!sL/1!sLH2!sLH3C5!sL'!#Xw&6PosDef3Pos7!sP%e!#md;7CompOp!{R=5max_r!sE<8max_spec!vZ88!~J%_r!#d7n5v_lui!#By<shiftl!#h7@9bv_!#qu&!#|AB1!sqAD!#i&%_obligation_1!#e{H4sext!twEconcat!vapb!va$!#I&f8StepFast;sf_evt_stepK!uu@5Instr5instr01K!vIItree02!sSO!wK<?!s<2>!sc$!sE+:fetch!#KG6!#>O22!t0Z8is_ecallI!vFM0!yiBDecodeC:d!s-$_any!xMq8sf_congTK!ujY>machine_result01I!snY=!sn'state00!z%N6!sRHmsize04!v\q?sf_install_load!~SA6bv_ad!sKB:bv_extract!#jR=N!{mM6BvBase@le_bytes_to!{k$I!#o9C4cor!wQD!sO,!#5tI9bvmap_s!#p9i!wR0load8_direc!t+r=sf_addr_ztobv!#7[n9b_addsex!u$r6!u$$1!s{q7sf_refl!}UN5!sRG;branch_cond03!y_I6bv_lts!#5fx!vVr<sf_!uY&pc!#F'<ltb!#A7<ltb_l!y;i7SFModel;!#Ac$_of_Z!#U7H!#P-E7!sIE6!#E,79False_!#Y94!sE%5!sE$!#\H=!v@$ge!}So6v_add!#El<7add_0_r!w\h4StepD!$97&_!#EW&add!$#eD5alu64!}MHaluop01!vEo8alu!vG$!~vN8!sRN3!#4ttbtgt!#CnY=ov_read!#<>$!tih!#|-$6c!sxm3Mem3le8!ssl8load_u64!{Rm@!#o{&!vm%at!vjn7cell!syq5csize!vol2wa!#9[t!wk$goal!#<dS1!#<dLeq!#:E<3!sC?6eqb_eq!#VS;trans!#b=;!#pf5!t$+9add_assoc!z]n!#7$&lit_self!xiiArrA!$7A&_of_u8!$Kra!t%04u32!#y[g!$+U/?!ts$!t|$!$Mq$!wj13Nat3mul!u<l;u32s_!$LA$!}xiFrame;stk_release!#@4D4!#3Bm:!x]%size!#yTA;!#zC%_rev!w,7add!#gu=u!#z688!sw%fl!tKB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#|6Da!#c%,5!uB$8PeanoNa!uc<!#|92!sI/!si7mul!siCmul!#F|H!#v#E5!#UZEn!#V#E!$DcG2w!#Knh!$O>%6ret_pc!syo;!sy%_fold!typw1_lit!#DrM!#@FiExec8evt_done!$'J9x!$-G:ex!$:~h!$0y1!$2w$!#Kj;eqb_neq!#>PS2!#mu;4neg!$53h!$2:&Binr64!$^|'_lit!t-p;zr_!#|8$it!#5x75proj!#~I+4Bool!s'$=negb_true_iff!sG6>!sG$f!#Qr$ff!w,T4".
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

  Lemma L_100 : forall m (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (fc : fcsr0) K
      (ws : list word) (estrp a8v v440 l : Z) (oc : list Z),
    emw K estrp (K_pl K + l) (Z.land fl 73728) a8v v440 oc m fc ->
    u32arr asegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    (1 <= l < 2^24)%Z ->
    ffp_H6 oc w fl (K_pl K) l = Some (o1, ret) ->
    evt asegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 (Z_to_bv 64 w) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          (K_Ft K) (Z_to_bv 64 0xbe224) fc None m (seg_rom asegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_fmt_fp_t100 ()) [] "#3upp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp'2p'3p'4g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q15!s\%<O1pB1!t=$=Q1:!s%ng002]S1>g0041S1?g005IS1@Q1:O1g005iS1AQ!s%,@Q1A!s?$6GS1Bf6f4g007cS1Cg008@S1Df6O1f1O2g009VS1Ep,2flg00:4S1FQ!v=4!s%8g00:RS1GQ!vN%HO1S1I!v%%JO1S1KO1!s$5S1LO2S1Mf3f2f0fRf7O9g00;7g00<GS1NfSQ!tu$=ZS1OQ19p,2spO2S1Pg00>DS1Q!tX4GQ!wn%R!t3,SO1S1TO1S1UO2S1Vf6O4g00>bS1Wg00?<S1Xg00?[S1YQ1:f7!v%$@;S1ZQ!s%~!s%~!s%~!s%~!s%3g00@ZS1[!x4%\O1S1]O1S1^!xG'_O1S1`!xW,aO1!s$SS1b!s/'cO1!s$QS1d!s95e!s95f!s93!s$cS1g!s95hO3g00A9S1ig00ATS1jQ1FQ13O1f4!{8$B0S1k!~]$BLS1lQ!~;&!#5>%mQ!~K0G!s?+nO1S1oO1S1pO1S1qO2S1rO2O2Q1WQ1;g00BiS1s!#3p&Q1AO2S1tO1S1ug00CIS1vf4p,1wp,2flQ1Df:O1f5O5g00D`S1wQ1tg00EBS1x!sl-p,2o1p,3retO4O2S1yO3Q1?Q1Bf0f:Q1CQ1Df0O1f7O2Q1Mf9f8f6fXf=O9!th$uQ1vf7!tF01O1f8O5Q1y!vK$EbS1zQ1Ng00G0S1{p,2m0O1g00HTS1|g00IcS1}fYg00K2S1~Q19Q1VO2S20p,2gpp,2tpfXfWfVp,2spfUfTfSfRfQfPfOfNfMfLfKfJQ!sa$p,1wO2S21fIfHfGfFfEfDfCfBfAf@OOg00KXS22f2O1!sW%!wX-G!s/4!s25!s%/!xF+23O1S24O1S25O1S26!yL027!s/'8O1S29!sC-2S2:g00LnS2;f?!v4$N>S2<Q1:O1S2=fZg00N`S2>Q1NO1O7O3i202HHpB1120i212MV!s2$1f;!xE$<O1S2?Q!s%2!#:K/Ag00P4Q11Q!u-%@Q1:O2S2AQ1Bg00P`S2Bf;f:!x[$7f6f5f4f3f2f1f0O<S2CfQ!y/%Q2CO1fN!y0%PfOfMfofT!y0/N!y0/Q2Bf<!t#9O<O1fO!yK&Q!|k$R8S2Dfqg00SUS2EQ2Bf=!se9O<S2FO1O2!s_%TlS2GQ2;fVO1O1Q1iQ10Q2@O1S2Hg00V9S2I!tp$AQ1OQ2@f0O2!xs&!v-%JO1S2KO!s2$L!sP$:g00VRS2MQ22Q2Bf?f>!t[7O<S2N!#=}$Q2Mp,1Ff!xQ$OO3!#@6$i221k!wu$!tz&W<S2PQ1Nfq!vp$PQ!#<[85!yf1QO1S2RO2S2Sg00XOS2Tg00XoS2Ug00ZAS2V!{B%g00[SS2WO2S2XO1S2YQ2TQ!sL$\1S2ZQ1cg00]CS2[Q!va&!sF$Q2VQ2!t9$\!s7,!sx$fSO2O1!s;2Q1Cf5fPO2!sB8MO2S2]O1S2^!sB4F!|k4!}4;!s;2pO1S2_O1S2`!v:/!s$9S2aO2S2bO1S2c!uG3R!u'6g00^[S2d!v3$S2e!sI6fQ!s^9`2S2fO2!~%$aMS2gQ2UO1O3S2hO3!s$64Q1iQ!xr>!v1+nO1S2iO1S2jO1S2kO1S2lO1S2m!uY%nO2S2o!xN+amQ!xa%p!tr'ZQ1]g00c?S2q!x\+!tm'!tX=!w?-2j!t9%r!vu'sO2S2t!t/-ag00dVS2u!t/5!t,@!s++oO1S2v!x%/wO2S2x!t2-bg00enS2y!t29g00gFS2zfqQ2fp,3fl0p,2j1p,2j2p,4lbfwp,1Bg00hZS2{fO!wr$inS2|Q1<g00jLS2}Q1YQ1AfOO2S2~!s3%p,2o0O2S30O2p,5junk0O3O9!tC%jcS31Q30Q2~O2Q1i!s%$jQ2Wg00k=S32!yc%33O2Q1jQ33!{d$nO1S34!#>#$!sY,Q1D!sT&5!sT&5!#?M&!sQ+WQ1AQ2e!vi$F!vc1!|:/!|m2HO1S36O!|9=37Q33O2O3!u6/lWS38!t`&9O2Q1kQ39Q1lQ!#@_'2JO1S3:O1S3;O2S3<!~k$!s$8Q1zQ1NQ!#>H'Q1|Q1}fqQ!#>-/pfofn!#>-$mflfkfjfifhfgfffefdfcfbQ21faf`f_f^f]f\f[fZfYfXOOf3Q2:Q2;fWO1Q2=frQ!#<,,f1Q2DfsQ2EQ2N!#9'%Q!#8~$YO!#8~%2HQ!#8G&Q!#8B'BfAf@!#8H4O<!#8?&!#84'!#8/'!{U&tQ2S!z~'Y!{/-cQ2[Q2B!s|7f6f5O<S3=!#7:-!#723VO2O1S3>!#7558fS!#750!#6z'!#5W3U!sl%?!sl32dQ3=O1S3@!#5U6T!s;%!#5'CtQ!#4C&Q!#490Q2qQ!uV'!#448tQ!#3b0Q2u!sX5!sV1!#3-/Q2y!sV;zft!~|AQ2{fRO1Q!~r$Q!~m+RO2S3AQ!~`6Q!~[%3A!~$232!vd&B!~$&BQ!~N9!sL%C!sL&C!~N93@Q1CQ37Q3B!}Z0Q38!sg&D!}U&DQ!}:A!{['Z!{[@C!{]9!{[Fu!{[B!|[8f6O<S3E!{[@W!#?g9!zQ%!{X?!|752dQ3EO1S3F!s_-3?!{=Fu!{=@E!{=?u!{=7E!{==u!{=7!sV9zfu!{=ES!{=5SO2S3G!{=?G!{=6!vX$H!zo&H!{=;!sL$I!sL&I!{=:F!{='H!{=5!sg$J!{=&J!{=>!#9O9u!#9O0tfsfr!#9O$q!#9\$!#9W2Q21!#9Z&!#9W-OOf7!#9O%[!#9O$v!#9O/0!|`&\!|`@!#QF/!{h,!|`Fx!|`BD!}d9O<S3K!|`@Z!#8O$L!|c6<!|}$!#9=GY!sl%M!|r7KO1S3N!#9=6X!#9=Ix!|~@K!|~?x!|~7K!|~=x!|~7!sV9zfx!|~EV!|~5VO2S3O!|~?O!|~6!vd$P!|X&P!|~;!sL$Q!sL&Q!|~:N!|~'P!|~5!sg$R!|~&R!|~@!{J:G!{L9!{JFy!{JB!|J8f:O<S3S!{J@[!#9+9=!z@$!#9+?L!{87SO1S3T!#9+-M!{+Fy!{+@S!{+?y!{+7S!{+=y!{+7!sV9zfy!{+EW!{+5WO2S3U!{+?U!{+6!vX$V!z^&V!{+;!sL$W!sL&W!{+:T!{+'V!{+5!sg$X!{+&X!{+<!#9&9y!#9&0xfwfv!#9&$u!#97$!#922Q21!#Kf2faf`OOf;!#9&%_!#9&$z!#9&2!|O7!#cA5f?f>O<S3Y!|RD|!|RB!t%8f=O<S3Z!|R@^!#80$[!|U6@!|o$!#8vG]!sl%\!|d7ZO1S3]!#8v6\!#8vI|!|p@Z!|p?|!|p7Z!|p=|!|p7!sV9zf|!|pEZ!|p5ZO2S3^!|p?^!|p6!vd$_!|J&_!|p;!sL$`!sL&`!|p:]!|p'_!|p5!sg$a!|p&a!|p>!vO'}!zW?3Y!z:@_!yL%b!z:6A!y3$!#7i?[!z'7YO1S3c!#7i-\!ywF}!yw@Y!yw?}!yw7Y!yw=}!yw7!sV9zf}!ywE[!yw5[O2S3d!yw?d!yw6!vX$e!yQ&e!yw;!sL$f!sL&f!yw:c!yw'e!yw5!sg$g!yw&g!yw:!#7g9}!#7g0|f{fz!#7g$y!#7t$!#7o2Q21!#\W6OOf?!#7g%c!#7g$~!#7g2PQ1Np+01@!#6vAKfJ!#tB7<S3h!{b@a!#@J9Cf^!{_B!si+`!si72dQ!tH%!{h,b!{hEp+01A!{k?2B!#w6$!uc5O<S3i!|0>!t%&!|35i!|3<!sY&!|65!sY9z!sV&!|9C^!|95^O2S3j!|9?j!|96iO1S3k!{k&k!|9;!sL$l!sL&l!#fi9d!sN$!|>'k!|>5!sl$m!|>&m!|><!vX-B!x6BM!x89O<S3n!x6BB!x67n!x6@B!x67n!x6=B!x6E_!x65_O2S3o!x6?o!x66nO1S3p!wh&p!x6;!sL$q!sL&q!x6=n!x6,p!x65!sl$r!x6&r!x68!#5L8!v3&!#5O,!{U$p+01@f~!#5U$}!#5b$!#5]2Q21!#X]6OOfC!#5U%gO1Q2=p+01C!#5X:D!yeB!$'3,!yi/O<!ybBE!yb62B!$++0!sw,O<S3s!z#@E!z#7s!z#=E!z#Eb!z#5bO2S3t!z#?t!z#6sO1S3u!yY&u!z#;!sL$v!sL&v!z#=s!z#,u!z#5!sl$w!z#&w!z#:!vV-F!wN9Q!wP9O<S3x!wN@F!wN7x!wN=F!wNEc!wN5cO2S3y!wN?y!wN6xO1S3z!w$&z!wN;!sL${!sL&{!wN=x!wN,z!wN5!sl$|!wN&|!wN6!~M=F!~M4E!}@$!}^$!~P$!~s$!~f/!~a3Q21!#R46OOfG!~Y&k!~Y+G!~Y;H!y19!$6e5fIfH!~P4!y-1I!y-62B!$7\8fIO<S3}!yK=I!yKEf!yK5fO2S3~!yK?~!yK6}O1S40!x}%40!yK;!sL$1!sL&1!yK=}!yK+40!yK5!sl$!sZ$kQ42!yK8!vq-J!vq9!$;Q9O<S43!vq=J!vqEg!vq5gO2S44!vq>44!vq543O1S4!$%<%45!vq:!sL%6!sL&6!vq<43!vq,5!vq4!sl%7!vq&7!vq4!}<=J!}<4I!{{$!|A$!}<+Fp!}U2!}P;Q21!#Km6OOfK!}H&o!}H+K!}H;L!x`9WfV!xd7!}H:!x]$M!x]Ej!x]5jO2S48!x]?8!x]52B!$C/$!tq5O<S49O1S4:!xT&:!xz;!sL$;!sL&;!xz=9!xz,:!xz5!sl$<!xz&<!xz6!v<'N!v<Ek!v<5kO2S4=!v<?=!v<8Y!v>9O<S4>O1S4?!un&?!v<;!sL$@!sL&@!v<=>!v<,?!v<5!sl$A!v<&A!v<2!|6=N!|64M!zi$!{/$!|6+Jp!|O2!|JGQ21!#FZ6OOfO!|B&s!|B+O!|B3!x7$P!x7Em!x75mO2!x4>!sJ%n!wP4!x;%!$3z'!xA1O<S4BO1S4!$+;%4C!x;;!sL$D!sL&D!x;=B!x;,C!x;5!sl$E!x;&E!x;4!uB1o!uB:]!uD9O<S4FO1S4G!tt&G!uB;!sL$!$#4%4H!uB=F!uB,G!uB5!sl$I!uB&I!uB0!zU=R!zU4Q!y#$!yB$!zU+Np!zn2!ziJQ21p!#Bb>OOfS!za&w!za+S!za2!wI/q!wI:!$:i3!wO%O<S4JO1S4K!v{&K!wI;!sL$L!sL&L!wI=J!wI,K!wI5!sl$M!wI&M!wI2!u'4a!u,9O<S4NO1S4O!t]&O!u';!sL$!#{\%4P!u'=N!u',O!u'5!sl$Q!u'&Q!u'-!yL=V!yL4Up+01T!x,$!yL+Rp!ye2!y`J!yL&!#>rGOOfW!yX&{!yX+W!yX2!w>2!$-[1!$A4'<O1S4R!vm&R!w;:2B!$/E4!sh%O<S4SO1S4T!si&T!wX=S!#M'+2!s4$!w]5!sq$U!w]&U!w]0!t`4e!tb9O<S4VO1S4!#yD%4W!t`=V!t`0V!t`7!sq$!#yN%4!#yN+!y==Z!y=4Yp+01X!wj$!y=+Vp!yV2!yQJ!y=&!#;yPOOf[!yF%p+01@!yI+[!yI;!w#%!#zz1!$5-'!yI$Y!v|&Y!v|<2B!#{f4!sj%O<S4Z!wA0Z!wA7ZO1S4[!wA&[!wA-!t31i!t59O<S4\!t30\!t37\O1S4]!t3&]!t3&!xL=^!xL4]p+01\!vm$!xL+Zp!xe2!x`J!xL&!#9pPOOf_!xL,D!xL+_!xL3!vR-!$M55faf`O<S4^!vR0^!vR62B!$Mw8fa!y1%_!vl&_!vl+ig00mmS4`!#Kr%b!s;'o>S4ag010OS4b!w3$!sE%3!sE$11kS4cQ1N!s@2!#Lc+bQ!$^E72!$^?'S4dO1S4eO2S4fg013<S4gfmO1O4!t1%4]S4h!st'g015lS4i!sy$F!$Rq6J!$R]14jO2S4kQ1V!sw'6IS4l!sw-7\S4m!#NW&!#qA%g0192S4n!#qA$!#NB&S4oO4Q!sc,Q4n!s^+p,6canary!sW1pO4O!#A#Eb!zt4ap+01`!y=$!zt+^p!{52!{0J!zt&!#;@POOfc!zt,H!zt+c!zt0]Q!yJ+!#z7%4aQ!y@-e!x~%!y;1e!y;2eQ4fQ4gfp!xd&Q!x_+eQ!x%,!w?,eQ4mQ!wR1eQ4nQ!w43!t[3f!t[7f!t[2f!t[&q!t[4f!t[8f!t[5f!t[3!xg=f!xg4e!vj$p+01c!xg+bp!y$2!x{J!xg&!#:jPOOfg!xg,L!xg+g!#4]1!vz1h!vz7i!vz2i!vz&t!vz4i!vz8i!vz5i!vz5!tD3j!tD2j!tD&u!tD4j!tD8j!tD5j!tD1!x>=j!x>4i!v<$!v_$!x>+fp!xW2!xRJ!x>&!#:\POOfk!x>,P!x>+k!x>3!vc0l!vc2m!vc&x!vc4m!vc8m!vc5m!vc3!t,-n!t,&y!t,4n!t,8n!t,5n!t,/!wh=n!wh4m!uf$!v1$!wh+jp!x%2!w|J!wh&!#7PPOOfo!wh,T!wh+o!#b%920!vL&{!vL321!vL721!vL421!vL1!si-2!si82!si52!si,!w5<22!w53!v?$2!yz$o!w5+np!wN2!wIJ!w5&!#5vPOOfs!w5,X!w5'23!{w3!v0'4!v085!v055!v0/!sQ-6!sQ56!sQ'!vY=6!vY45!t\$!tz$!vY'22!vr3!vmJ!vY&!#49POOfw!vY,\!vY+7!vY3!u]'8!up59!up'g01:JS4q!uA$O!$}o$!#LL$P!#Ew$1P!$nQ,8O1S4rO2S4sO2O2S4teQ4tQ!se$fw!se/2f!se%2fQ!sR%g01;_S4u!t,'MO2S4vQ1jQ1MQ1LO2S4wQ!%&&%!tR+Ef1f0!sd&<:S4x!s?%f!tJ$y!s3&1O2S4zO2S4{!$I2$Q4xQ4z!sD&0O2S4|O2!sy,2f1O2O2!%@3%4}Q4{!sC,3f2!sC,g01<T!tQ%f0n20010!s#$12!s-%0i231bpB0123i241a!s1$4!u=&4}pB1123!s+$4f0!%'8%Lg01=9S4~Q1WQ1XQ1YQ1:!xV$O2S50Q!#=\$WQ1Ag01=`S51Q50O1S5!%&-&!wL$53O1S54O3S55g01>@S56!st$A!s}%O1Q51!sm%O1!s?$Xg01>e!#LO%51f1!sI$f0O1!t>&X!u`$3g01?B!w>&3i251y!uL$5i261x!s1$6S57Q50Q52g01?eS58!sy$2O2Q1hQ54Q!s7&4O2S59O<p!~@$4S5:Q55Q4~!#`F-!{%%2S5!#nZ%51Q3!ud$<Q51Q5;O1S5=O2S5>Q!uW+3!uR%jg01@?S5?Q30Q5<!tD'<O2S5@Q5;Q5=!s:'=O2O<fYO4S5AQ5>Q4~g01@aS5B!tT$<!#hv'2S5C!%=FU!s%~!s%~!s%~!s%ahO1!s$~!s$~!s$kS5!$sx%51Q5CO1S5E!~[&!~V%FO1S5GO2S5H!{},5B!{}$kg01A9Q5CQ5E!{f'EO2Q5DQ5G!s7'GO2O<p,4J256O4S5IQ5Hg01A[S5J!}O,^O2S5KO1S5L!#5x%51Q5KO1O2S5MQ!sQ+,2o!s9$NO1S5O!sQ-N!sQ%PQ5J!~5&Q!sD'!}]$R!sj':p+01fO2S5SO1S5T!sj-S!sj%UQ5J!v&&V!sD'EO2S5Wg01B@S5X!#:C&!%>N13!vo%YO1S5ZO1S5[O1S5\O1S5]O2S5^Q1kQ2WQ1mO2S5_!t&'!#^+%2W!#;E%!sS%`!#8i&!#94%5a!#91&!sd$bg01BhS5cg01CDS5d!s`%f1O3pB!#9#$72H!#8u$7S5eQ5bQ5c!tA'!t'/!sF$fQ!uL,7O1S5gO2S5hQ!tt,g!tt3!sH$i!tt3j!t7&!t_&g!t_,!tY'k!tY1i!tY3l!tY&3;O2S5m!tQ,3;!tQ+3<!tF3n!tF03;!tF5o!tF0!sh0!sF$p!tF&4rO2S5q!tF,4r!tF+4s!tF3r!tF04r!tF5s!tF0!sh0!sF$t!wA,!yG%uO2S5v!wA-u!wA3!sH$w!tY3x!wA1u!tY5y!wA1w!tY3z!tY'qO2S5{!tQ,1q!tQ,r!tF3|!tF01q!tF5}!tF0!sh0!sF$~p-0Q2gg01ChS60O1Q1@Q60O1g01DTS61!%YU%1E2S62!s3+Pg01F4S63!s8'F_S64g01G>S65Q65g01G^S66g01H>S67Q!sQ&Q64Q!sG$Q66f2O!sF$bS68!sF7g01IFS69!#A\$J1S6:Q1AQ2WO2S6;g01JTS6<Q!s<%1LO2S6=O4g01K;S6>O7S6?O7g01K[!t+,6O2S6@g01L=f0f2Q58g01LoS6Ag01MOS6BO2Q1WQ!s6%of0f2O2Q6BO3dg01N[!tO%f1O3O4S6Ci284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__p1!wd$;p-0Q4xf0!wc'!u8$D!wh$12;!s>'p,2flO2O1i2<7__arith!st$<i2=8__sat441!s8$=i2>!s8'2!s8$>i2?!s8'3!s8$?i2@!s8'4!s8$@i2A!s8'5!s8$Ai2B!s8'6!s8$Bi2C!s8'7!s8$Ci2D!s8'8!s8$Di2E!s8'9!s8$Ei2F!s8&50!s8$Fi2G!s8'!u&%Gi2H!s8'!u&%Hi2I5cstr!u#%Ii2J!s5$!sD%Ji2K!s5$!se%Ki2L!s5$!t-%Li2M4cstr!s4$Mi2N2J!s@%Ni2O4LOC!s4%Oi2P3LW!s3%PO3i2Q1H!s3$Qg01O:!#I=&Q!#I84_O2S6E!#I8,Q51Q6EO1S6FQ54O3S6GQ!#Hv>57Q6EQ6F!#==%6F!#Gy+!#Gn%WO4Q6G!#Gk5[O2S6!$+X%!#Gc$6HO1S6IO2S6J!#Gc4Q!#G^+@Q6HQ6I!tC'IO2O<fXO4Q6JQ5IQ5HQ!#>S-]O2S6KO1!#4^&1Q6!$}^$5OQ5PQ5QQ!#=m1eO2S6L!sW0LO1S6MO2Q5VQ5WQ5^Q5aQ5eQ5fQ5hQ5jQ5kQ5lQ5mQ5nQ5oQ5pQ5qQ5rQ5sQ5tQ5vQ5xQ5yQ5zQ5{Q5|Q5}Q!#4^$1AQ2gQ!#4\1PVS6NQ1Af1O2S6OQ!#4\+Q4S6P!#3g9QXS6Q!sB7Q!#4B8Q69!v^$;Q6<g01R<S6R!xV$3O2S6SO4Q!#4$$TQ!#5J93O6O7Q2<Q65O1Q6TO8Q6@Q6C!z;$!|W%!|K%:i2R4__x!#33$R!#39+!#SC$4|f1O2Q4z!#7v,R!#3@+k!{$%5iO2!s0$p,3HflO!|a%<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$!te%D!s+$E!s+$F!s+$G!s+$!|@%I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!w}3Q!#9V%!ws'Q6?!v+;Q6Df!}e%<O4!#[g%vQ4wO2g01R_S6UQ1;!%_E&O1S6Vg01S;!|D$g01TKS6Wp,1wQ!#~M$!#QJ'6Xg01U^!%m'%1V<O2S6YO5Q6V!}h$u!s}-Q1uf0Q1wQ1tQ!%`Z/f0g01WQS6Z!t1-C!#H+&6!}m$\O4O2Q2<Q1tO1i2S1on10112600021012S00Q1yO3!xX$Sf{!t7$!t1%!~Z&g01Wn!s2$Q!uC&6XQ6YQ!#Sz$!#RT$!~&&LQ5M!}c1TQ5U!}At!s%%Q!%]x'2TQ60g01YGS6]g01Z3S6^!#=V$Z\S6_!sM$]O2S6`Q!s?$Q!s:&!wQ$a!s:1ZQ1[O1O2!s6'!ve$bO3S6cO3O3g01[ES6d!$HK$60O1O3S6e!~q-\1S6f!sw$!~w$2O2S6gf1!s5&!}h$hO4!z;,!#3'7Q!~~X!#?z$!$+>&S6iQ6<Q!#31%G!s<+j!#36%!#33:5O6S6k!#36-!tqn;!ta-2!ta+l!taB6O6S6m!ta]!s|97O6S6n!u#BS!u#$i!#6b'o!tT/!s`Dg01\OS6p!s7$lQ6jO3!sp&O8O8!#7,<!#6}$i2T4__x2!s4$Ti2U4__x!}a%U!#7A$i2V4__p!sH%Vi2W4__p!sH%WS6q!|;6!#d1$!y;&f2O2f3!#iE%yf5!s0$f7Q1jf2!$2w0jf3Q1Cf4f5!#cK+!s+2!#8Y&T!s+$U!#8e$!s+$!%i%$WS6rf0!#_D$]2S6sQ5wO1S6t!%l2%6uQ!#i=$V!tI,Q1kp+021!#Jc$!#j%%1Vp,1wp+01lfep,2HwO!vU%!#9Y~!#9Y?O6O6!#7_&!#7O4!#6;%!#7M$6XO2!#mX$yO3g01]OS6v!s_$A!#8F&tQ1Af0Q!%r]/!s9$f0i2X1pi2Y1li2Z1zn200112X!#g`$12Y12Zg01]lS6!#ii&6w!#8l$AQ6wQ6[g01^Rg01_8S6xg01_^S6yi2[2y'n011250003001012[!s'$!s`&!#9O$Dp!#Eb&zQ6yg01`D!#fN$S6{Q6y!sh@6zQ6xQ!tC$`iQ6{O1!sU9i2\2x!t[%6!sB,\!s'$!v`%[p,1w!sG/0000!#:v$S!#:v&X00i2]1e!{q$]!w\;\Q!#<'/Bp!#E\$O2S6|!wk&f0!xI&AQ6|!%v8%3Q!wy&!#=8'!w~'!s7%!x'5!s>'f1!wy7p+01^!u75!u2A]Q!#=t%1yf1!tr&!#=O+]!#^y$3!s=2^!s=/A!ut1Ep!#mA$O2!u],U!sL4Fp+01aO2S6}O2!uR$W!zZ$!sZ'!u'$Zf0Q6}g01aJ!wy%}!#LB+6L!#L5-6M!#L,%~!#L,CL!sS$!#Jh$M!#L,3]O4Q6~!#L,5aO2S70!#L,-70O1S71O2S72!#L,A70Q71!tC&71O2O<f^O4Q72!#L,5cO2S73!#KT-73!#L,?kO2S74!sW04!sW%VQ5Wg01ai!w?-Np+01iO2S75O2Q4xQ1iQ1k!sG$!s8$!x@075O2S76Q75O!#8,%1jQ75!#6h$!sQ&76!s5$3O2O2!xR1Op+01jO2S77!xR%!#CBiQ6qQ6rf0Q!#89']!#8938!#89'8!{-&1wp+023fl!#894!#83_i2^!#UZ&!#Kh$^i2_4z!#W~&_i2`4H!s4'`!s+$!#8aN3!#3>+}!|''g01bKS78Q1:g01big01d;g01d[S79Q11Q3:O1S7:g01eCS7;Q7:Q1mg01efS7<!s4%O2O3S7=O!#=7$oO1S7>O2O1S7?Q1:!tA$:f0!%3=&!$A<35FO1S7@!#l|%7!#K~$7BO2S7C!}t&3!{W$:Q7C!yB&:Q7CQ7CO3e!s5'?!s5%g01fYS7DQ11!#gn$7E!$AU$gDQ7E!t~$1!tr&FQ7=Q1~Q7FQ2WO2O5O3S7Gg01glQ7=O!#4p&:Q7GQ7CQ1:e!vM$i>S7H!$%x1}p+02C!$%u3Bp+02Ap+02@!$%u'?p+02>p+0!$$W$<p+02;p+02:p+029!y}'27p+026p!$&c'!$%u$23p!$&aNO!|F$E!$%x+i!$%x'D!$%x&Q7;Q7E!#md0!%q|1GQ1IO1S7!s'$J!#qw37KQ7<!v|$K!xy%Lg01jXQ7;Q2@Q2!sD$2@Q1FQ!sc$2O3Q7=O2S7M!tD$4O1S7NQ1|g01kDS7O!w:$!s+?g01l1!&,x$7PQ1w!#4l%jO2Q7PO4!s8+29O2S7Q!s;2@O2S7R!sv'!sf,22!sf&S7SO4S7T!s@&,2gpO2S7U!tW1!s_-5!s_+V!s;,!uX$W!sT51n!sT+XO4S7Y!tj/CO2S7Z!un7!t=-7!sg+[!s;,?O2S7\!sT60!sT+]!t8/!|n$^!t28Q21!sZ+_!sX,;O2S7`!uG6l!sT+aO4O4S7bO4S7cQ2=!x5=!to-8!se+d!w8+s!w8$e!sT6!ti,fO4S7g!sY+t!sY$h!t5<4!s_+i!s;,<O2S7j!uJ6m!sT+k!#Y^$!v7%0O2S7l!uGB6!sb+m!s^&7!xF$n!t66o!sR+o!wd/AO2S7p!t0<3!s\+q!s;,:O2S7r!t26k!sT+sO4S7tO4S7u!wp%v!~~%!#7A5GQ29O1S7w!~G+2S7x!#3M<O7Q58Q!&LP$7EO1S7yO1S7zQ1wQ7yQ7LO2S7{!#7e$7zg01l^S7|Q1NQ2:O2Q7{O3dQ58!#n0$m`S7}O2S7~Q!#nC&n@S80Q7LO1Q7}!sR&1;Q1sg01o@S8!&?8%82O1S83Q1wQ82Q1xQ!s?$Q7MQ7NO4O2S84!tR%83g01olS85!s{%84O3dg020]S86Q!&MZ%224S87g023<S88Q1|!{7=!s+%sQ7r!#3u$7pQ7qO4S89Q!#3@+m!wt,>O2S8:Q7o!yu,!vn$O2S8;!s{1dQ7RQ7fO4Q!~y,_Q7jQ!zZ%S8<O4S8=!|~B!#5^%S8>Q7eQ7SO4S8?Q7hQ7YO4S8@Q!{>3!#3c%f0O2S8AQ7]O4Q!#38+iQ7`Q7aO4S8BO4O4O4p+01FQ!y:+j!y:+E!$<[,2i2a1tpB012a!#<G$f0O5Q!#<@2!zW'!z0?!#:W32!s%7!#:l-G!sA7!s82!s;-5YO1S8CO1S8DO1S8EO1S8F!#;?,8G!s3/HO!#;_28I!s95J!#;r%8JO2O3S8Kg024CS8Lg024oS8MQ6B!#<$%3;!#<$+!sq$!sW$N!sD&1FQ15O1S8O!sL-H!#<N&;Q7F!s8$GO1S8P!tC$FQ8P!sj%QO5S8RQ7N!{9-!#7V4gQ!#6M9Q2b!#3Y&8S!zG/T!y[$!#3b$8U!#3b8GQ!#3Z/8V!#3Z>S8WQ58Q!#3M'8KO2S8X!#3M&Q!#3H$7xO2Q8XO3dQ!#38&Q80Q8K!#33-!~s5!ux$!~s%Y!~s'Q85!s^%8Y!~n%5[S8ZQ1N!tb'!to$g0279S8[!&Vk&Q7D!w6$9Q8QO3O3S8\Q1`Q2?g027^S8]Q19g028GS8^!s1&eS8_f0O1O4S8`i2b2bs!{|$bS8aQ2bQ1:Q87Q1sg029eS8bQ1=O2S8c!u5$bQ1=g02:NS8dg02;7S8e!xq$:Q8Nf0!wu&!~q/!~>87n!~4+8BO4S8f!~$$5!~$%!uU$Q7x!x0&7NO2S8gO3!~>0!sS$2EO4O!#a$$6Q87Q88Q8WO2S8hg02;gS8i!$Gq%D!%WH:p+01OO!%W$;p!$5H$O!%W'5p!$i7&cO2O2S8jO1S8k!sN'!%W7;p!#wS$!sx4!uq$!s>:d!%g%=S8lQ1fQ2bQ8\fs!#:;%2UO1Q1w!tO%!$Hi$2=ES8mQ8\!$h681GQ!#3w$nO1S8oO1S8p!#3>$qO1S8rO2Q1CQ2SQ51Q1fO1!sy$>aS8s!zF&F!z@$g02@7S8tQ1PQ8rQ2RQ1f!#V2%8rO2O5O5O:g02ALS8uQ8hO1O;!#7&3!}w'!}X?!#7&E!#Jd-!#7&F2Q8FO1S8!&Az'S8w!#6?-xO!#6R3y!s95z!#6e&z!#5H${Q8LQ!#6[-1F!#LC$8|!#6=,y!#6c&}!sL&!#6[/x!#6[3wO1S8~!#6[&~!sb$90O5S91!#6[;!#5{%!}@/!#6[08!#L6'7nQ7o!#?2%tO4O4S92O4S93p!#C<:!#C?$8O1S94O1S9!&N6+2S96!#6h?97!#6h0{O2S98!#6h18VO2Q98!#6h3{!#6h@!v,$O4O2S99!#6h/{O1Q99O3dQ!#6c4Q!#6^690!||$9:Q1`Q8aQ8j!#6$%!#5p,Q8dQ!#5f+}!#5f7!s8&?!#;%+8SQ7WQ7X!w-%;Q7lQ!#5f68VQ!#5[K97O2S9<Q!#5V08lQ1dQ8jQ9:!#3068kO2O2Q8mQ9:!#3'92Q5ZO1S9=!{R$9>!s,%?O1S9@!#3$/dO1O2Q!~{-90O3Q!~v%9@!~v$!#Go$AQ9@!~v'Q8uQ9<!~q8!z8'!ya?!~qC!#V`-2!~qFGQ!~i-9A!~C-9BO!~V39C!s95D!~i&9D!}V%E!~i62!|<$F!~K,!so$!sU$G!~i6!tH$!~i09AO1S9H!~i&9H!sb%IO5S9J!~i1!s+/T!#J:,!#V9%Q2]O2S9K!zH&Q7ZQ7bO4Q2=Q!~[%L!~[9GQ!~K,S9MO2S9N!~NAO!~N09EO2S9P!~N296O2Q9P!~N39E!~NBJ!~N+Q!~N/!s^$9Q!~NOI!~N%R!~N&2]!~NB9G!~N8!~/%!#6t=!#?6-I!#>+&2S9S!#73-!#Ac,O4S9T!~{396!~{NOO2S9U!~{6eQ2]Q9R!#?,7^!~{+R!~{7GQ8n!xt,VO1S9W!~p0e!~p4I!~p,W!~p$e!~p'W!~p0U!~p8!#d%OQ7CQ2]p!#c}?Q8jp+025Q2b!#cyYS9X!|1;!#4$1!&iN'9Y!#390ZO2S9[!#5:V!s55!s22!#AE02JO1S9\!tJ/]!tY/!s$7S9^!#5$&^!#3m$_g02BbS9`g02C!#P-&!#@g-!s{$!#4^%!s8&\O1S9a!sI&9a!so%bQ7;Q11Q2iO1S9c!#5J%!s/$!sG%dO4S9e!#5#%!#49&6A!#X{$D@S9fQ19Q8jQ21O3S9g!wJ7!#4[$YO1S9hO1S9i!uO,jO2S9k!#@g5!sK/lO2S9mn!$h/&20000S9n!#]1B!#5@+_O2S9o!#5@2[O2Q9o!#5@3_!#5@Ae!#5@'p!#5@/_O1Q9p!#PR$DmS9q!#4f&!#\59!#[n19K!#[a&8;Q8<!#8O%TO4S9rp+01Ff0!#Y^@pB0125!wb%Q9g!#4O&[Q7DQ9c!s2$dO3S9sO3!sB,8gO3!vw-101Q9ng02FDS9tQ9gQ9ZQ9jQ9lQ7NQ9cQ9!#>|'jO2!s1'lO2O9O4Q9gQ6AQ58Q6Af0O2S9u!vu&!y;%9S!y;$f0O3!tt$!sA-!#72-Kp!#Ob%2!sU,!$t05!#8$5!s+/XQ7W!#7m$8;Q7mO4!w3,8>!w3$S!#_n0GO2S9v!#9#87`!#XJ$9wQ7ZQ7i!s^/FO2S9x!sR'_Q7\Q7]!#^^$!#`-Bj!s|&yQ7eQ7VO4!#Er0!#a9$O4!#:fM!}V$g!#:f$z!#:f-q!u%/EO2S9{!sn'[Q!#bt'!#`c&I!y\%f1Q9kQ!}03!zD&m!zD+H!$vY-i2c3KltpB112cf1!xT<Jp!#T>%2S9|!#3C%}Q6BO3Q!$83+!#g0$2G_S9~!$1[%:0!sK&k!$tY$!$Zp%:1Q1k!sI%!tA'~!sG%S:!$W,$S:!&?c%Q:!sd$3f!$tx,2H<!$tx%1!$tx8d1m!|n$di2e1n!s1$eS:!$t{&:1!uf$d!s+$eS:5f0Q79!{Z$zO2S:6!s4&2!t^$7f1O3S:8Q1kQ:6Q:7O2!$-d%!sL%!vE/Mp+01hO2S:9O2S::O2S:;!tD$kf0!sa$!$-k$S:<f0Q:9g02H\S:=Q:9!$T15lO2S:>!$T11:>O1S:?!$/&$:@!$/&B:>Q:?!~X&:?O!$/&2dO4S:AQ:@!$/,5!u>$!&b3%!$/,$:BO1S:CO2S:D!$/,A:BQ:C!tF'CO2O<feO4S:EQ:D!$/05jO2S:FO1S:G!$-Z+!s7%HO2S:I!$/9:22O2S:JO1S:K!s`-JO!x&$L!$J$p!yV&2TQ60Q6]!$I=0^O2!s7'aQ6bO3O3Q!$I+$!sU2`Q6c!sB+!$IH&O3!$P;+!$IB$gf!$PF'!$I3y!$H{$!$G0+!sS@lg02J5S:Mg02J\S:N!s<$!$Iv$mO2S:OQ11Q1p!%m2%6>O7!$Gd\TQ!$Ft0!uTUg02K?S:P!z>$!tz$!to%5\O!~,$QO2S:R!uw$!$GQ$SQ6lO3S:S!v,H:SQ:MQ:Q!u`+!$H%D!s+$TS:TQ!$G=6!$4=$f!$EM$O!$GE$zQ1jf!%xM4jQ6sQ5`O1S:UQ1Cf2f3O2S:V!sh$Q:VQ5`!$GX5!$GR'S:Wf0p!$-^%1bp+028fqO!$dS$!$FN~!$FN@2O6!u5$9!#6`-:7!vH$kQ77f0!#6;&f0p,1wQ:=!s,$!#654!zL$X!#652XO1S:Y!#65%Z!#65CXQ:Y!#4m&Y!#653eO4S:[Q:Z!#655iO2S:\!#65/\O1S:]O2S:^!#65B\Q:]!tF']O2O<ffO4S:_Q:^!#655kO2S:!xx$a!#5S,`!#5S$b!#62;!yF$cO1S:d!s]-c!s]%e!#62t!$^M3O!#4~v!~K6[O1O3O2!~E$!~7,!#3aaQ!#3>%!#30H6!#304!#3-@!~z,6t!#AW$jf0!~c6:U!#3;+!~P212R!|3%!$@N$!$mh$!~9rS:!$rl$!~<P!$D>&g02KbS:g!#JHUfQ7R!#GO$9vQ8>!#JH-9yQ9KQ7V!#JH0JO2S:h!#Ha88:!#IJ$:iQ9xQ7[!s^/IO2S:!$3A'_Q7^Q7q!#JHH\!s|&kQ7eQ7d!#JH2!#KZ$!#JHI77O2S:l!#J<-m!tu/HO2S:m!tQ4!$-d$S:nQ7p!#MS%!#JM&LQ9k!#J4$20!#J4'!&+T/!#6S5nO2S:o!#6S2oO1S:p!#6S%q!#6SCoQ:p!#53&p!#6S3fO4Q:q!#6P+:F!#6C'!#D3$r!#6;BFQ:H!t-'HO2O<fgO4Q:r!#685lO2S:s!$Lx-:!&B~$!#62:4O2S:t!sW0tO1!$rUu!$_$5!$fl+!#DK&!s+5hf3!#D]+!#Di-!s>03!s[1!s>%f3Q6g!sO1!#EHE!#5K?!#B2$RQ1AQ2iO2S:u!$eY&6O2S:vO3Q:M!s9'!vy$w!#6L&!$g&viQ6<Q:v!#7W'!$h:~Q:u!t6+!$gg]!$gLA:w!$gL/!t6/!$hI88O6!$g#$!#E~H!s+$!$fq%!s+$V!s+$Wi2f4__p4!s4$fS:x!zp91kQ1Cf!$fl$0!#:Q'!#Fk&3O2f!&<y&jQ2W!s7$6!s7$f8!$fx%!#;6+f:!$f{7!$g%I!s+$fS:yf0g02LAS:z!$Uc+d!t6,!$Uc%?!$Uc'?!sG$p,1wfEp+02:fs!#<=$;!vL$!#GP~!#GPA!s-$c!s+4Q!wZ$c!#YG&}Q7}!#Z=3Q:0!s=&j!wd%!#Z/&{Q1jf0!#?8$!sO%2!sO$S:|!#Y~&|Q1j!#K3$!#Y~'L^!#Y~>!#ci$!s+$6S:}!tY&:{!wY$5!s+$6S:~Q:8Q1jQ:7Q:6!#Ip2j!#Z9'!#;T%5O2O2S;!#J'9!#Wq$!#Vc-:GQ!#V;1:KQ:LQ!#@LTj!t0%;!tq+;!{V%!s>$!#Kd+S;1f0Q75Q:=!s+$[Q:ZQ!#I6-:aQ!#Hi1:dQ!#HDs:TQ!#ON&>p!%Y>%29fr!#ON~!#ONLj!$a{+!$]1%2M>S;2Q:lQ79Q7F!#}O%2W!#}G%2WO2O3S;3O2S;4O2S;5Q!$\i4Cp!%mU&kO2S;6O2S;7!$\Q&S;8!t;%!sT+Q77Q;!%bN$!sB&AQ7!z6%W!sN+f0O2S;9Q!so+ZQ5!sl$:lO!$]B&:lQ:lO3e!sz&2WO2g02NQS;:Q77!$\X$!tB'1OQ19!sc%!tJ%g0!{8$;!t\+!$],&;5!s|%g02PQS;<g02Q9S;=!vC$!#|n&;3O3S;>O3S;?g02QeS;@!sG$F!sA$!ss,?Q:l!$]z$!$H[4!#FI:!s+%SQ7p!#ES$:mQ:n!#H@-!#EF+!#l+$S;AQ9KQ7mO4O4S;B!#E}+KO2S;C!s]0:kQ9vQ7dO4S;DQ!#Hq+_!#GH+!#H9D!#J&$S;EQ7e!#J,%!#H9,8;!#J,&!#H9@;!$Yi';FQ7n!#J$$!#Is'9w!#Is-S;G!#Gn$MQ9m!#Gn%1!#Gn'L!#yyAG!#yd6GQ!'up-S;!$K04;I!#yI%;I!{o%Jg02S:S;KQ;=!#y+%!#x|'1FQ;H!#yG/!#yb'8|!s<$;3O4S;L!$-w5;BQ!wm+!w\/;F!w\3!u}-k!u}=!#x&1;JO2S;MO!#x&1mO2Q;M!#x&2;J!#x&@!u7$O!~l$NO!#x&,!s^$;NO3dQ!$UA&!#x$>!s+0q!xY$!{S$jQ9w!{S/:i!{B$[!xs%O!{B,LO2S;P!ve1EQ:m!zN$S;QQ!{_27PQ8A!#uD+V!{PI!}:%S;RQ7e!}=&!{P-9{!}++S!#t0MQ!#Lz&;TO2S;UO2S;V!t7&W!{p$dO4!xt,9y!xt'S;!$<7$;Y!xt%N!xt,2!xt+M!#{73aQ;<Q;=Q;7Q!#4c$ZQ;7!$Ux$8!vV$2!sA$!xB$[Q!#80,;U!#7n+\!#7n2;6!#7n'!sB%AQ;6!#7n+;9!se,!#7d&!~P$!sE&7Q;7!#7d%;6Q2WO2Q;:Q;6!#7_6!s^$!t;';!tH+!#6e'[!sr&;ZQ;@Q;7!#7/4ZQ;7!#7/E;OQ!yj+!yY/;W!yK/S;]!}B$!wLH!#4AB!$/&4!$'b$\!#4=4^!s95_!#4P&_!#4P$`Q!#4K-!$m<-;!&82&9b!#48%a!#48/!uJ%!s2&!{44;WQ;V!zV+!zE%!ut'!$,o41GQ9!%dq,S;bO2S;c!zi?!#4_0`O2S;d!#4_2kO2Q;d!#4_3`!#4_Aa!#4_'e!#4_/`O1Q;e!#4_Wi!}H$P!v+%9yO4S;f!#4b,kQ9K!vK$O4S;g!#4b+MO2S;!#^T0;RQ:jQ:nO4S;iQ!#5#1!#3D7Rp!#k5$O2S;!$LC&S;k!#4;+!#5+D!#6k$S;lQ7eQ9wO4S;m!#5/0x!#6q'n!xy4kQ8A!#>4$!|-,A!|-'S;o!y2,OQ!xc+3!xc+N!#4N<UQ;>O3Q;U!#4K'A!$|A$Q1A!#c<B;gQ!vy+!vh>;9O2S;!#7}&q!vT9!uk6qQ;p!uk+!uZP!#5Y&!#3~V!u32!xu$!%#K%2S;rO2S;s!uA&t!#:u8!~%6tQ;s!~%4S;u!~+%!}]?Q!$zt5!#4k'!#4n0!#51+!s%8!#5O02k!#502!s$9S;v!s95w!#5Y&w!#5Y$xg02Sf!#5X&W!#5X,v!#B}+11!$=C$;y!#4g2!uD0!s55G!#zk$!s$@S;zQ7<Q;yQ;!$Xw$;{O2S;|!#6n%!w0'!#665!tS/!s;7!++q0O1S;}!s,%~O1S<0O1S<!sB,<2O2S<3!#6tLxO2S<4!#6t1;cO2Q<4!#6t3x!#6tA|!#6t&<5!#6t/xO1Q<5O3dQ!$=T=!~';;t!#BR,<6!}jB!{O$!}j/S<7O4S<8O4S<9!}s$!$>/&!#4N?5!$=b%;cQ7DQ;y!s2${O3O3Q<3g02TRQ;bQ<2!x`${!#j&%<2O2O5O4!#BB+2b!#BB$<!+D<$WQ1;!%&M$<;Q1;Q2?Q<;g02UhS<<!$L+%Nf0Q1`!${p'8`O2S<=Q2=!%TM1b0!%UQ$:!&J_+2S<>!#CD'<?!#CD22a!#B/&!sB&;Q2?O1S<@Q1w!$k&$Vm!&KX0O1S<AO2Q<@Q1WQ!u'-f0Q!tc;!tR+S!tO%!su+!uy&<;Q8A!sL,3Q58Q<;Q<>!yJ%!s1$!sE$eQ8]Q19Q8^!s+$_g02X?!tk0O4g02YL!s:/6!tw'!v\%!sg0Q<!#k:$2!t,&!w:+MQ2b!w;$g02Z^!s;,aQ4pQ1[!&Nd11`Q2bf!$63$!$Pc0!vY02S<BO2S<C!xf&2UO1g02\9!s{%O2Q<BO3!$P3$XQ1`!#GN%XQ1`g02]L!wP3!sR':g02^]!x?&51!%W;%O1S<D!#H9'2bQ<DO3eO<!#H$42b!#H$/!y+'6!xP2!v</<:!zQ%!xa?e!|@&2b!#K8$<EQ8sQ2b!#Hg0!{U$_i!t$,E!$W6$O5S<F!sn&!xs&F!xv$;!#I66!~$&Q!#5@'!~%6Q!$^}X3!}T$G!#6r1<!#V$4<!#V$&<!#V$$<J!$^M2!$^E-<!#U~%S<KQ!$z313;!#V%&5S<L!$]z;!#ED1<>!#ED%Q;hQ<6O4S<MQ2=Q!#5@$N!v>%!#9e2GQ!#8z+O2S<O!#5`>S<P!#8z/<JO2S<Q!#8z1<3O2Q<Q!#8z2<!#VQA<!#VQ'<R!#8z-!s^$<R!$]o7N!yD+!#3Y/!$]Z=<K!$]Z'!s+<VQ8;!#IN$;CQ;AO4S<S!w0,;EQ9KQ8>!#9t$T!#IN+NO2S<!#`,0;lQ:h!#H&$<V!#:k,t!#H&,<W!#HyD!#K,$S<XQ7e!#K0$<Y!#Hy0v!#K0&<Z!#;H8:nO4!#<1+:i!#<1&S<[O4S<\O4S<]!$_[&P!}p&<3!$_[,24!y&$!$_[$O!$_[3<PO2S<^f0Q8uQ<^!$]i7!zD'!y}?Q!%,RJ!#EJ:!~78!s/$5!+Q@$<_!}k/!+=z,S<!+Q73S<b!s95c!~F'c!}w%d!~F37>!~F-b!~F'eQ!$ie4!t@$!$ie/<`O1S<f!#kD%<f!sb%gO5S<h!~i0!~<%!xX0!#N~0<>!yz&Q7lQ<7!y5%i!~f9!~i%0O1S<j!u_,kO2S<l!~qAm!~q1dO2S<n!~q3OO2Q<n!~q4d!~qBh!~q+o!~q0dO1Q<o!~q:!$ib6<gO3O3S<p!#34Qe!#347!~m2<>!~m&Q<UQ<WO4S<qQ2=Q!|^6O!|^NmO2S<r!$i;+NQ4f!%'_+5Dp+01Z!%'_+!&g]0!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!'Ot/!s$:S<sO3Q5D!xX,<pfMQ<CQ8mQ<p!$lO/8EO1S<tO1S<uO2Q1CQ4fQ51Q5DO!$l@1<g!$l@'<uQ4eQ5D!#I_&u!$l@-<r!#5U8!}3&!|a?Q!$ivV!sD'!+Kw$S<!#S#3!s$3S<!#S7&<!#S7$<xQ9`g02aD!#@96v!#o9/!#54'7>!#b&$dO4S<y!#4K%!u['!$i1&b6S<z!}H$!wP&!zf,3S<{!#R_9GQ!#R+$|O1S<}!u,,~O2S=0!#@U6!#4e+=1O2S=2!$i=1=!#DH=!#Rb1<xO2S=!#Rb2<lO2Q=!#Rb3<!#RbA!v7$O4O2S=!#Rb/!s^$=!#Rb<!#3J$!#3}/Y!#8,3d!#8,'\!#\y&P!#R+'4!u_+O!#R+5!$i5$<{!#4I&lQ!$i#,<l!$i#6=3Q9tQ<{Q<kQ<~Q=1!$hz2<~!$hz'=1!$hz%<{Q6AQ!$hp'<{f0O3S=6Q6AQ=6!$DuUdQ9v!#B}$<UQ;EO4S=7!#76+<XQ<>Q9yO!$Dx/QO2S=8!st7PQ9{!#B<$=9Q;hQ:iO4S=:!sa,PO2S=!%Im&;t!#f#&O!#e8D9x!t#&<Q7eQ:kO4S==!x139wO!#{k5!#C:$;A!u:/OO2S=>!sG'R!#u<'=?O!#bf'SQ!$gv&=0Q!{i3!y,&7!y,+R!#c#-i2g2KcpB112g!$gu'<{!$gP9bcS=@!$gP%=A!sK&WQ1Af2f1O3S=B!$4M%=!#RK$A!&Z4$S=D!t$&=@!$g\%=E!$g\$=F!$4\%=F!sX&3f2O3S=G!$4b'c@!$4bCd!s+$eS=H!u&&=C!$gX/=If0!#RT$!#Xs-=JQ=J!u-%K!tK%Q!s9$O3S=L!#ZZ'!#8U%!$/K,!#`E8!#71$iO1S=MO1S=N!#6x/=OO1S=!%Im&=!%Im$=QO2O2S=RQ!$0%32SO2S=S!%eE1=S!#U0'=SQ=S!%eE+=R!s5&;<Q;=!#A>1=!%G&$=TQ;@!#:t'!s;$!#u{&=TQ=S!$-+W:nQ:!$pw%=UQ=;Q;lO4S=V!}R,=9Q<>!|p$O4S=W!{A,!uY$X!|T:!~K%S=YQ=>!~N$!s^,RO2S=Z!|B-C!#M4$=[O4S=\O4S=]!}[B:m!t,&^Q7eQ;R!#}s1<>!#Oh$=_O4S=`!#Mr9kO4Q!#3e'<X!#O['=aO4S=b!}T'UQ=!};'9!};+T!#>8A!#>2=!z952Q=O!z&/!+ui3S=!+uI4=e!#>J%=e!zK%f!#y6/1m!#>H+!sd$!$-[,!#L8,!t:$2O3Q=QO4S=g!#Kr/!wM/=`!#_q%=!xe$hQ=bO4S=iO4S=j!vE%!#=u5!#>B'O2S=k!vd=!#=a1=fO2S=l!#=a1=0O2Q=l!#=a2=f!#=a@!uK$!#=a$m!#=a-!s^$=m!#y;V9wQ:h!z@&nQ=8Q<XO4S=o!|C-<!|C$!%Tu$=p!{c,TO2S=q!st0=^!}-$RO4Q!|]+;tQ;P!{'&rO4S=sO4S=t!{}C!~$'u!{}$l!{}5!#;o$vO4S=wQ8A!sg0!#:]%EO4Q=!%jQ1P!#YS&S=x!}f,!s'$z!|6'VQ!xP+:!xP+U!#@R3a!#4[$!%]<7!y`'!yA?!#aFE!s52G!sA:!s;+!,-3+={!|p/|O!}'4}!s95~!}>'!%Ku$>0!%M063O1!}'-}!#V[%>1!}d7|!#V[2={O1S>2!#9s%>2!sb%3O5S>4!#bF5!#7J',2raO2S>5Q=\O4S>6Q2=Q!}i$>7!}i9!}l%|O1S>8!uZ+2S>9!}q?S>:!}t0>0O2S>;!}t3kO2Q>;!}t3>0!}tA!uX$!}t$><!}t/!s^$><!#VL7T!#G6%=S!#<2+>!#Po$>=!#VJ&2raQ!#VF@>1!#VF'!}0/=wQ=hQ=zO4S>>!#V&&V!tA'k!#V&-!{n%!#V&$U!#V&3>:O2S>?!#V&+T!#V&5`O2Q<sO3S>@!&o/Q!s%~!s%~!s%w5D!}l4>A!s95!%Ll4>!%Ll4>!sr6E!s95F!s95G!s95!#nL4>!%iX4>!%~_4>!,=-3S>L!s95M!{L%>=fSQ!#u;72r!#cO$2Q8mQ>=!#YV,5O1S>NO2S>O!#YQ+>MO!%^_$c`S>P!|1$=!#z5,SQ>2O2S>QO2S>R!s?&>OO2Q!sS5!#tq$=SO2S>!s^%O2Q>RQ8s!}l$F!}f$Q;;!s|'O6Q6vQ1AQ!#{O&O1S>TQ>Q!u&'CQ2R!sn&S>Ug02d>S>VQ1AQ>UQ>Qg02dZS>WQ1P!sO&3O4O6O6!#[_%>NQ4eQ>!&94&>N!#[_->?!#[_7!#6C&!#5t>!#j6H!#::'!#:L7T!x@,X!xS5Y!s95Z!#:0%>Z!#8x$[!#:02!#D0-!sg$!sM$\!#:'5!t@$!#:'/1SO1S>]!#:'&]!sb%^O5S>_!#:'/!#9e$!#@64=^!#:=&3s0eO2S>`Q;RO4S>aQ7hQ=_O4S>bQ!#E9&>cO4S>d!#E9:!#:F0e!#:F@f!#:F0[O2S>g!#:F1>9O2Q>g!#:F3[!#:FA_!#:F'h!#:F/[O1Q>h!#:FL^!#:F$i!#:F&3s0e!#:GB\!#ig1=pQ>5Q=sO4S>jQ2=Q!#:G4>9!#:GMfO2S>k!#:G1>@Q>L!tn&>i!#3i:!#g3$!#3j'i!#3j,6O1S>lO2S>m!#3j,LO1!#38+i!#3e0]O2S>nO2S>o!#3e&m!sS8>!sS%O2Q>o!#3Z,^!#3Z+]!#3Z0>TQ>n!#3R0!&I\$>pQ!#3M%pQ>nQ!#3H+]!#3H2lQ4eQ>L!#3H&l!#3H/k!#3H8!{=&!zv?!#FnK!#3H=!sV27!#31+q!#3>-rO!#3Q3s!s95t!#3d&t!~Y%u!#Fn6H!#Fn-!sl$!sR$v!#3i6r!#3i2>qO1S>w!#3i&!#ib$>xO5S>y!#Fn8>5!s81Y!#3i+1eO2S>z!#bR$>{Q=ZQ=[O4S>|O4S>}!|+$cO4S>~!#G9;!vZ-;}O1S?0O1S?1O1S?2O1S?3!v=+2S?4!#41??5!#410uO2S?6!#412eO2Q?6!#413u!#41A!#i&'?7!#41/uO1Q?7!#41LxO3O3S?8!#41+1!#41Cv!#41'!#3x$!#8F5uQ>`!#\M$?9Q7hQ=vO4S?:!#Gt'?;!#4S3e!#4SL?5O2S?<!#4S5K!u8&?8!#4S<1!#4S,?8!#4S,pO1S?=O2S?>!#4S,K!#4S,?8!#4S0wO2S??O2S?@!s?&?>!sS8>!sS%O2Q?@!#4S,x!#4S+w!#4S3??!#4S0!sf$S?A!#4S%?AQ??!#4S,w!#4S1?=Q4eQ>K!#4S%?=!#4S-?!%nb8!|#'!{@?!#@uE!#4D-!#4S0!&K$%?!#HN4?!#HN4?!%n<&?!%n<$?!%n<3!%`6-?!%n4&?F!#4$5?!%n437@O1S?G!#4$%?G!sb%HO5S?I!#@k0}!{K,!#@;$!{W5!&>1'!#{z$!$T]%?J!#b[&S?KQ=8Q=aO4S?LO4S?MO4S?N!#@y:!#3n0O!#3n@!$7Z0?EO2S?!$7Z2?4O2Q?!$7Z3?!%nKA!v%$!#3n$!$7Z/!s^$?R!#3nK?H!#3n$S!#3n+2!#3nB?F!#@y7!s80^Q>z!#E$$?TQ=XQ=rO4S?UO4S?VQ2=Q!#3n4?4!#3nMPO2S?W!#3n5J!u8&?S!#3n<2!#3n-S!#3n,7O1S?XO2S?Y!#3n,J!#3n-S!#3n/?GO2S?ZO2S?[!#3n&Y!sS8>!sS%O2Q?[!#3n+?H!#3n'!sD$!#3n1Z!#3n/!sf%S?\!#3n&\Q?Z!#3n+?G!#3n2XQ4eQ>J!#3n&X!#3n/W!#3n7!{_'!{@?Q!$CSJ!#3n6!sS32!$T~'S?!%m;,S?!$eC4?_!s95`!#47&`!#3+$a!#A>536!#A>-!sl$!sR$b!#4<6^!#4<2?]O1S?c!#4<&!$9n$?dO5S?e!$DN;!#qq-!#4643!#46+f!#g6'?gO4S?hQ>5Q>|O4S?i!|5$MO4S?j!#a_=!#A4$!$Z_+2S?l!#4D@!$9,0?aO2S?!$9,2?OO2Q?!$9,3?a!#4DA!%mO'?!$9,/!s^$?o!#4DLd!#4D$!$9''3s3!#4DCb!#4D'!#3i$!s2&:!#8g2!#8K$;EO4S?qQ=ZQ=yO4S?rO4S?s!#4D3O!#4DMmO2S?t!#4D5I!u8&?p!#4D<3!#4D-!$5},<GO1S?uO2S?v!#4D,I!#4D-p!#4D0cO2S?wO2S?!&@6&?v!sS8>!sS%O2Q?x!#4D,d!#4D+c!#4D4w!#4D0!&?I$?y!#4D&yQ?w!#4D,c!#4D2uQ4eQ>!'8{&?!$7d/?t!#4D8!{g&!{@?Q7!&Lg[!sS4!$E}$S?z!#3q-{!#4+4!#nZ4?}!#4?&}!#3/$~!#4?2!&L--?!#m|%S@0!#4:6{!#4:3zO1S@1!#4:%@!sb&2O5S@3!#4:/!#3C$!{[/!#Zv$!#4@:4!#4@'@4!#}O'@5O4S@6Q=hQ?LO4S@7O4S@8!#AP;!#42-@!#nk@@!#nk0?~O2S@!#nk2?lO2Q@!#nk3?~!#42@!v%$O4O2S@!#nk/!s^$@!#nkL@2O3O3S@!#nk'3s4!#42B@0!$F47!#z3-!#8A%kO4S@>O4S@?Q>5Q?UO4S@@Q2=Q!#425l!#42L@:O2S@A!#425H!u8&@!#hX;!$Df$!#42&@!#hY-2!#NC$@BO1S@CO2S@D!#4:,H!#4:,@!#h\0@!x|$EO2S@F!s?&@D!sS8>!sS%O2Q@F!#4:+@2!#4:'!sD$!#4:0@E!#4:/!sf%S@G!#4:%@GQ@E!#4:+@1!#4:1@CQ4eQ>!%R]&@C!#4:-@A!#4:7!{g'@9!#[ub!#4:H!s;%!&@d$O1O1S@!#no,S@!#ni4@!#ni4@!&nJ&@!&nJ$@L!$^]3!%5],@!&nN%S@M!#4D5@I!#4D2@HO1S@N!#4D&N!sb%OO5S@P!#AX5!#@r$!#4D%{!$$t5!#4D'5!#4D+Q!$%#'@RO4S@SO4S@TQ2=Q!#4D$U!#[~>GQ?!u|$VO1S@W!v6+2S@X!#4T@Y!#4T/@LO2S@Z!#4T1@9O2Q@Z!#4T2@L!#4TAP!#4T'[!#4T-!s^$@[!#4TLO!#4T$\!#4T+5!#4TCM!#4T'!#3y$!we09!#8w+!#8[$:iO4S@]O4S@^Q=hQ?rO4S@_!#4T2@!#iCM@YO2S@`!#4T5G!u8&@\!#4T<5!#4T-!&V2,8EO1S@aO2S@b!#4L,G!#4L-\!#4L0NO2S@cO2S@d!#4L&b!sS8>!sS%O2Q@d!#4L,O!#4L+N!#4L4c!#4L0!sf$S@e!#4L&eQ@c!#4L,N!#4L2aQ4eQ>!'k9&@a!#4L/`!#4L8!{o&!{@?!#[nH!#4LB9?!#3g-!-0v3S@!-064@h!#45&h!#3&$i!#i+62!&K>$@j!#Nt-!st$!sZ$k!#4B6f!#4B29?O1S@l!#4B&l!sb%mO5S@n!#4B/!#3K$!s2&6!#JI+!#[]$!#4H:6!#4H+o!$?Y'@pO4S@qO4S@!|0$s!#A`:!#420t!#42@u!#420iO2S@v!#422XO2Q@v!#423i!#42An!#42'w!#42/iO1Q@w!#42Lm!#42$x!#42+6!#42Ck!#A`1!#A>$!wC&T!$<3+@Q!$<3'@yO4S@zO4S@{Q2=Q!#425X!#42MuO2S@|!#425F!u8&@x!#42<6!#42-x!#A`,8O1S@}O2S@~!#42,F!#42-x!#420lO2SA0O2SA!-4&&@~!sS8>!sS%O2QA1!#42,m!#42+l!#423A0!#420!sf$SA2!#42%A2QA0!#42,l!#422}Q4eQ>!'b-&@}!#42/|!#428!{_&!{@?!#\2H!#42CV!#3d,A3!#3w3A4!s955!#42%A5!~r$A6!&XG65!#4&-!sl$!sR$7!#4&5!tE$!#4&0VO1SA8!#4&%A8!sb%9O5SA:!#[x;!s+%!$N|$!#3v47!#3v'A;O4SA<Q7UQ?gO4SA=Q>5Q@SO4SA>!{{$rO4SA?!#[x=@!tn$@!v3+2SAA!#42?AB!#42/A6O2SAC!#422tO2QAC!#422A6!#42@!v1$O4O2SAD!#42-!s^$AD!#42KA9O3O3SA!$z3'3s7!#42BA7!#A>+{!#8U,^!#8U,q!#Ew+@o!#E['AFO4SAGO4SAH!#423t!#42LABO2SAI!#425E!u8&AE!#42<7!#42,AE!#42,JO1SAJO2SAK!#42,E!#42,AE!#42/A8O2SALO2SAM!s?&AK!sS8>!sS%O2QAM!#42+A9!#42'!sD$!#421L!#42/!sf%SAN!#42&NQAL!#42+A8!#421AJQ4eQ>!+,b&AJ!#42-AI!#427!{g'!{@?Q!$7}M!#42<8!$'D-AO!#3w4P!s95Q!#42&Q!~z%R!#423q!#3g,P!#4,&S!#4,6O!#4,28qO1SAT!#4,&T!sb%UO5SAV!#4,/!#36$!#435^Q>`!#4358!#43+W!$QK$@5O4SAXQ=hQ@qO4SAYO4SAZ!#A-:!#3z0[!#3z@\!#3z0RO2SA]!#3z1AAO2QA]!#3z3R!#3zAV!#3z'^!#3z/RO1QA^!#3zLU!#3z$_!#3z+8!#3zCS!%/+=!$W-$!#81$`Q7UQ@>O4SAaQ>5Q@zO4SAbQ2=Q!#3z4AA!#3zM\O2SAc!#3z5D!u8&A_!#3z<8!#3z-_!#3z,2Q!%6g$SAdO2SAe!#4#,D!#4#-_!#4#0TO2SAfO2SA!&^U&Ae!sS8>!sS%O2QAg!#4#,U!#4#+T!#4#4f!#4#0!sf$SAh!#4#&hQAf!#4#,T!#4#2dQ4eQ>!$y_&Ad!#4#/c!#4#8!{d&!{E?Q!$8\M!#4#<!sV/8!$L?'SAi!#3p-jO!#4'3!%Nj3SAl!#4>&!#M>$Am!#AJ6v!#AJ/k!#4C&n!#4C6j!#4C2AiO1SAo!#4C&o!sb%pO5SAq!#AJ5!#@d$!|%0YQ>z!#4C59!#4C+r!$^2$@RO4SAsO4SAt!|<$YO4SAup!$8g@GQ?0!v'%vO1SA!'6K-Ax!#4X@y!#4X0mO2SAz!#4X2[O2QAz!#4X3m!#4XAq!#4X'{!#4X/mO1QA{!#4XLp!#4X$|!#4X+9!#4XCn!#4X'!#3}$!#4^5uQ>`Q!#8\']O4SA}Q=hQ!#AQ$~!#4U3[!#4UMyO2SB0!#4U5C!u5&A|!#4U<9!#4U-|!#4U/12Q@!{}&SB1O2SB!%,O,>C!#4Z-|!#4Z0oO2SB3O2SB4!s?&B2!sS8>!sS%O2QB4!#4Z,p!#4Z+o!#4Z3B3!#4Z0!sf$SB5!#4Z%B5QB3!#4Z,o!#4Z1B1Q4eQ>!&[D&B1!#4Z-B0!#4Z8!{{&!{G?Q!$8cJ!#4ZE<t!w;%!%XS,SB7O!#4=2B8!s959!#4P%B9O2O3SB:!#4P6!#[x/!sl$!sR$;!#4P5!tE$!#4P/B6O1SB<!#4P%B<!sb%=O5SB>!#Am0!$a},!#A2$!{y/!$#C$!#4V2!%7_$!#4W$O4SB?Q=8Q@p!s3%@O4SBA!#Ak;!#49-BB!#49?BC!#49/B:O2SBD!#492xO2QBD!#492B:!#49@!u|$O4O2SBE!#49-!s^$BE!#49KB=O3O3SBF!#49&!v:$!#4:AB;!#Al1!#AJ$!#4:/^Q>zQ!#8S$XQ@yO4SBGO4SBHQ2=Q!#4:5x!#4:LBCO2SB!#Ne6B!u6'BF!#4;:!%=K%!#4<&BF!#4</@B!{G%JO2SB!#Nl-B!#47,BF!#47/B<O2SBLO2SB!#Nl&BK!sS8>!sS%O2QB!#Nl,B=!#47'!sD$!#471!#Nl0!sf%SB!#Nl&BNQB!#Nl,B<!#472!#Nl$B!#47&!#Nl/B!#Nl8!{d'!{E?Q7!%UYL!#AkE!%+I&SB!$}L-B!#Nk4BQ!s95R!#4<&R!#3+$S!#4<5=M!#4</Q!#4<&T!#4<6P!#4<3OO1SBU!#4<&U!sb%VO5SBW!#\2;!#[]$!#46%fQ<>!#4661!#46-XO4Q>5QAs!%5h$B@!%%d&!#\#7AvO1SB!$c2+2SBZ!#4>@[!#4>0SO2SB\!#4>1BBO2QB\!#4>3S!#4>AW!#4>']!#4>/SO1QB]!#4>LV!#4>$^!#4>,!$S0CBT!#4>'!#3f$!wG&}!#8]+B?Q=ZQAFO4SB_O4SB`!#402BB!#40M[O2SBa!#405A!u$'B^!#40=!$Ry-B^!#40+2rO1SBbO2SBc!#4',A!#4'-^!#4'0UO2SBdO2SBe!#4'&c!sS8>!sS%O2QBe!#4',V!#4'+U!#4'4d!#4'0!sf$SBf!#4'&fQBd!#4',U!#4'2bQ4eQ>A!#4'&b!#4'/a!#4'$!%l>&=S!%8`22QO1SBg!}+'g!}+%hO2SBiO2SBjQ!%82+!'jn$!%kg&Bk!%kg3SQBi!ut%k!u$-g!&Zi'!u^%2WO2SBl!sX'gO2SBm!+&q'Bl!sP$!&0_%!tA/ZSBn!&1+%1PQ!s2&!'lS$QBk!uv$!'la&!sf%!'9#$!sh%!x#'1PO2g02e=SB!+|t$O1O6QBlQ;:Q1P!s3%mf0O!+Sn$Q!xI1!uS%!x8&i!&1E,Bj!t5+!%~V$!|}0h!|}%pQ;@!y$'h!%:c,B!tr%!%:eK!#Xv$!#4w&!#>0$qQ2=QB`!%-P&!#4S'!%-P5!#9L9!#9$-!#Fr7!s>12!#8r,SB!$eX4B!$eX4B!$eX&B!$eX$Bu!%7`;Bs!#8l+!sA3!$eM&BhO4SBv!#8i/Bq!#4H/7eQB_!%1^+!#E@4!#8$0w!vS=!%7O1BuO2SBx!#7}2ZO2QBx!#7}3!$d-A!u:$!#7}$y!#7}/uO1QByO!%7OVyQ;C!#Uz$BzQ=ZQA;!&?H$!yL'!sS/=u!#Du+!%7H&@Q!%J}&!%JYE!%8b&B{!#Rz-!so&4!%8_+!%6w+B?!#{4,o!#{4&!%J8+WQ!wS+;!wS+V!wS,!%6R'!|J&f0O5g02fX!#8y%UQ1Vg02h3SB|p+028O1g02iA!sE-p!'DX&1O5O5!,3%+UQ1V!%-K+1YQ1<Q!sk+O2!s20!,m{-6U!&i>&!sV'9!sJ$1X!t&,W!t&/f0!sN&:!sr3!uR$ef0g02jbSB}Q1^!&gF+9O2SB~O2SC0g02k9!t8'6!t5,V!u90C0!t^0!u&9!t%$:!t}2X!sn0!tV$f0!uy+;!u,;Q1hp+022!ta/W!sq5Q1hO2SC1!u|;g02lNSC2!t[+4k!uN11!tW9SC3fSf0!&mr42;O2SC4!&mr1C4O1SC5!&mr$C6!&mrBC4QC5!#<Z%C5O!&mr123O4QC6!&}D427O2SC7O!&}D,C7O1SC8O2SC9!&n/AC7QC8!tC'8O2O<ftO4QC9!&n/4!y6$C:O!&mV,C!vy%!&n/:AO2SC;!sW0;O1SC<!&n2rQ!&}8A!'04@meQ!'/e%:Q1AQ4jO2O3SC=!'0%0!'2F$!#JZ$C>!&j>'!&{NCjQ4if0!s|$SC?Q1Cf0!sm$SC@O2!&{0&Q1PO1SC!&]L$!&]p~!&]p@8!,<O+!{{%CQ1VQ51g02nHSCBQC!$+E$2!|R$o^SC!%W|%Q2S!sS-30IQC1!+Ze$CDO1SCEO2SCFO3SCG!sW31Cg030`SCHQ7N!,3+$CI!#CP$CJO2SCKO3!{'$A!|I'AO1!+F|$!#IJ$!s9,!x=$31=Q=DO!+d{$!&f9&CLQ2SQ2!#II$A!%VJ$CMQCFQCKg031[SCN!t0'!s%/C!t70!s19C!sS&!t%$g032A!tY+2d!&mZ$0!+Q5$!sX$!%Z8&CO!ut$V!ta&1VO2QCEQCJg033HSCP!#33&!t'%!}s%!tP9X!sj&!,7f%!#L[%SCQQCDQCJQCN!sr$X!sx/g033m!s}&51!wL%4MQC1QCI!sW;50!sW,CHg035PQ1^!w}$!tN$7N!#4d-BQ1[!~U$!w9%WO2OBO<OBO<!#6?5<O2SCR!#6?2RO1SCS!#6?%T!#6?CRQC!xP'CS!#6?34O4QCT!#6?58O2SCU!#6?/UO1SCVO2SCW!#6?BUQC!x2'CVO2O<fuO4QCW!#6?5:O2SCX!#5f/XO1SCY!#6B=BO2SCZ!sZ0ZO1SC[!#6B~!#6BQ!#5|22!#Zh$C\g0363SC]!sG&C>!s/%g036Z!sX$:!yM+!s1%54O2O3Q6;O3O3!#6bL!#Oi%f0!tI$SC^Q1CQC@QCJO2O!,BP$RQ!#6\~!#6\G4QCG!#Pt%CFQ1A!#6k+[Q4kf0!#@v%Zf1Q2Sf0O6!sG,ZQ4kQ2SO4Q!#@D'[!s9%!#@D&!+$:3f!+$:?2=!+$:<_!zj&!-XEG!}s&O!+#t6]!s>92;!+$4>C_f0p+01K!#3+5>O2SC`!#3+2`O1SCa!#3+%b!#3+C`QCa!}g'a!#3+36O4QCb!#3++CX!~w+CYO2SCc!~oCXQC!'An&CY!~o$wO4QCc!~o6<O2SCd!~;0d!#B0?DO2SCe!sW0eO1SCf!~l~!~lT!#Ap$C\!#AZNC?QC^!#AF&Q!#A?~!#A?R[!#A?%!'n\$CBQC_!#A:&Q!#A5+o!sI,1gO1SCgO2SChO3SCi!sJ31FQ9>O1SCjO2SCk!#@mICLQ2oQ2o!#<>&oO2SClQChQCkQ!#@L^CO!#AR%CMQCgQCjQ!#?bMCQQ1!sZ$!{W&jO2!#=z;?O2SCm!}t3mO1SCn!}t&o!}tDmQCn!t;'n!}t47O4QCo!#=z5;O2SCp!#=z/pO1SCqO2SC!'<DBCpQCq!tC'q!~1$xO4QC!'<D52=O2SC!'<D/CsO1SCt!~4>EO2SCu!sZ0uO1SCv!#=z~!#=zbn!#=z$wQ!#=u+\!sB&!xt$!#=UXnO2SCx!zU$^!sn&!#=U~!#=UQi!#=U&hQ!#=U-^!#=U3o!#=U0]Q4kQ2o!#=U-^!s9%!#;d&!-`Y/p!'j2$!&7F-SCy!#;]$J!|g,C;!|Z/C<!|R&z!|RD;!sS$!u@%<!|R49O4QCz!#;H,s!#;H+tO2SC{!|=CsQCt!t-'t!|=$zO4QC{!|=6!~r$|!{a0|!#;H?GO2SC}!sW0}O1SC~!#;H~!#;HYw!#;HRx!#;H~!#;H[^!#;H&o!#;H&y!#;H5t!sI,1_O1SD0O2SD1O3SD2!sJ31F!+Q0$D3O2SD4!#;HMtQ2!yq'2tO2SD5QD1QD4!#;HcoQ2oQClQD0QD3!#;HR_QD!&,g$AQD3!#;H4CZ!}_0[!}_%D!#aHDZ!sS$!|W%[!}_4:O4QD!#aH6>O2SD!#aH/D7O1SD8O2SD!#aHBD7QD!#aH&D!#aH${O4QD!#aH6@O2SD!#aH/D:O1SD;!}w>HO2SD<!sZ0<O1SD=!#;3~!#;3bsO2O3SD>!#;3,w!sB&!x_$!#;3XsO2SD?!z@$x!sn&!#;3~!#;3PD!'@#$AQD1Q!#;3-a!#;33t!#;30`Q4kQ2t!#;3-a!s9%!#;&,ap!'gN$!#j{,D@!#;$$I!|G-e!|G0f!|G&A!|GDe!sS$!|G%f!|G4<O4QDA!|G,D:!|:+D;O2SDB!|2C:QD;!|2';!|2$}O4QDB!|26BO2SDC!{V0C!#;$?JO2SDD!sW0DO1SDE!#;$~!#;$XD>!#;$QD?!#;$~!#;$[a!#;$&t!#;$%D@!#;$5x!sI,1aO1SDFO2SDGO3SDH!sJ37>O2SDI!#:xMxQ2x!#:x&xO2SDJQDGQDI!#:xctQ2tQD5QDFQ7>!#:xRaQ7>!td&7>!#:x5u!}W0v!}W&K!}WDu!sS$!}W%v!}W4=O4QDK!#:x5AO2SDL!#:x/LO1SDMO2SDN!}lCLQD!%z,&DM!}l$~O4QDN!}l6CO2SDO!};0OO1SDP!}o>KO2SDQ!sZ0QO1SDR!#:x~!#:xb!%ly$DS!#:x+D>!#en&>!#:x[wO2SDTQ1CQD?!sn&!#:x~!#:xQH!#:x&GQ!#:x-d!#:x3x!#:x0cQ4kQ2x!#:x-d!s9%!#:x,bp!+z-%!#:x,U!#:x$H!|G-}!|G0~!|G&V!|GD}!sS$!|G%~!|G4?O4QDV!#:x,O!#:x+PO2SD!#o5BDOQDP!|2'PO2!'nV$AO4QD!#o86EO2SD!#o8/DX!#:{?!}_$Y!sW0!/GT$!#:x~!#:xVS!#:xRT!#:x~!#:x[d!#:x&x!#:x&U!#:x44f!sI,1bO1SDZO2SD[O3SD\!sJ31FQ7IO1SD]O2SD^!#;$L4fQ4!#Bs&4fO2SD_QD[QD^!#;$cxQ2xQDJQDZQD]!#;$RbQD!+,E&D]!#;$4D<!}_/D=!}_&`!}_CD<!sS$!s~%=!}_4@O4QD`!#;$5DO2SDa!#;$/aO1SDbO2SD!#n:BDaQDb!tC'b!}t'BO4QD!#n=6FO2SD!#n=/DdO1SDe!}w>NO2SDf!sZ0f!}w~!}wV!#;$14!&T;$Dg!#;$,!sB'!x_$!#;$W4eO2SDhQ1CQDT!sn&!#;$~!#;$Q!'UZ&D[Q!#;$-g!#;$24f!#;$0fQ4kQ4f!#;$-g!s9%!#;$+5Dp!,6^%<sO3SDif0ff!|?-D!|?0E!|?&j!|?DD!sS$!u,%E!|?4!{'$j!#:x,d!#:x+!wR$k!|&CdQD!+a-&De!|&'DO4QDk!|&6HO2SDl!{N0l!#:x?PO2SDm!sW0m!#:x~!#:x[g!#:xRh!#:x~!#:x[g!#:x%!$Xs$CBQDi!#:x4!$Wb$!sI%!&KR:>M!$Ov3DnO1SDoO2SDpO3SDq!su31FQ4dO1SDrO2SDs!#;KL1PQ1!#B>&1PO2QDpQDs!#;Hb!#<I$D_QDoQDr!#;HQDnQDr!|#'r!#;H5Q!~/0R!~/&t!~/DQ!sS$!s~%R!~/4CO4QDt!#;H5GO2SDu!#;H/uO1SDvO2SDw!~DCuQD!#Pg&Dv!~D'EO4QDw!~D6IO2SDx!}k0x!~D@QO2SDy!sW0y!#;E~!#;EU!#O1-g!#;/&r!#;/Tf0Q1CQDh!sc&!#:|~!#:|Qq!#:|&!u[$!~p+j!#:|21P!#:|0!-h`$P!'Om,!&T=$;4O2SDzQ!$b-&g037=SD{Q19f0g037bSD|Q19g038GSD}O2SD~O3g038lSE0!&Td&!&s`&!$bZ/!,x#'E1!t-+Q!t%$QDzQ!s}$f!/JX$!so9A!&vd&!&ap$E2!wf'!sl';9!sl%QE!t4$3!sp6Z!$bn'!&_H$!se-f0Q!sY8!u<'!s>+Q!&vO,!sS55!sS1O!$cm%!se-!sZ-e!tI%!t]%E3!vg$:?!sE'!'M+&E2O2QBo!s=-CQE2!'nZ'E2!,\m,!vn+!uB3eQD}g03;WO6!$lV$!x_&>O3SE4!'3Y$raQ!'n`2!sv%E4QD~O3SE5!u}0!'~~U!$\}&=8Q7P!&vw-`O2SE6!s;2gO2SE7!$^W?!sx+!s[+^!%68&E8!$^r'!sC+iO2SE9!$]l&Q!s?,bO2SE!to/X!sk&;!$_EG!sn+_!tL+<!$_O:!t2,q!sQ&=!t0$!,Wi'B?!sv,hO2SE!sZ'@o!s?,!{j$?!ss-!'Ha%E@!$`3&SEAp+01l!$`6+!-p-'2k!$h8;!%=<05!&ac4EB!$gI%EBO2O3SECg03<j!$g,%!'c`'5!/@~$!%d/+!&m}/!+<~%3!+-2$ED!$gH%!u$'!y|,!u/<O7SEEQ!$fo-ECO2SEFO!$fo1wO2QEF!$fo2EC!$fo@!ta$O4O2SEGO!$fo,!s^$EG!$foVE@QE?!{H%E>!{;@E<!zx5jO2SEH!xw'!zx-cO2SEIQ!y[%!zgD!|r&SEJ!z]D!t0+UO2SEK!s^&L!zj4!|^,oQE:Q!|@'O4SEMp+01m!'8N'Q!x5+l!$gN5!#3d-!$gS$3=V!#3d0EEg03>iSENQ!wA$g03?CSE!tL$1:Q!s/~!s/72AQ2A!s8$>Q1>!s/$=!s%$i!yF$!'wXF!s+%PQE:!v}&!w=,31O2SE!,h_138O2SER!#5iQoO2SES!t0&T!yr43:O2!x1'!yo,33O2SEU!su6dO2SE!++H%EW!#5vO30O2SE!#6Z$!z?MeO2SEY!t?&Z!#6';39O2SE[!ss'!#6'+32O2SE!,ig,EI!ss&!+}E%O4p+02=!#3~3a!zo'3<!$sl,!-ts$,2ra!$z\&!,4{%!09T$p,3s0ep!&U/$;r!0UK0p,3s2!sC$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9e!%6g%!%%d%!0re&OOf2!t{0f!+6,$f0!|f-!/-2$!/-G'f0O3SE^!s;$!/%D'!s;%_!s;$`Q1Nf!wf$`Q1!0Y$&!#8B%aQ!-|4&f0!#Dj&SEb!sN$zf0!/W3C!-'?$!/W6,5N!/W/1SEcO9SEdQ1ig03?]SEef0!';Y-Ef!0>}1f4!0>Z7O!s$0SEgO2i2h2m'pB012hO2i2i3fc!s5%iO2i2j2F!,bD$jO2i2k2t6!s4$kO2i2l2t!$d%$lO2i2m2t!#G{$mO2i2n2t!#C}$nO2i2o2a7!s4$oO2i2p2a!sl%pO2i2q2a!sl%qO2i2r2a!sl%rO2i2s2a!sl%sO2i2t2a!#5f$tO2i2u2a!$eU$uO2i2v2t!sB%vO2i2w2t!sB%wO2i2x2t!#R$$xp+02iQ!#5x&!#5j~!#5j~7P!#;s&SEhQ!#38&!~/+7O2SEi!#5]QnO2SE!'3M%Ek!#5]'!#38+QQE\QE!,19?ET!#4e:!#5`$!#;`0!,y0&@oQEQQEP!#3t-<!#3t3`!#3t';!#3tFp+039!#3w~!#3wTEg!#=d%h!s-&i!s-&j!s-&k!s-&l!s-&m!s-&n!s-&o!s-&p!s-&q!s-&r!s-&sO!|++!s-$uO!{x+!s-$wp+02h!{d~!{d8!{[eEJQ!#=7%!{J,6O2SEl!{JRmO2SE!'Dp%En!{J,R!{J-!zH,!{J:k!{J<]!{J5i!{J-XQEh!{J/;!{J4_!{J+:!{JK8!~O$!{M~!{M~!{Msp+02g!{E~!{E/!{<f<Q!#6n%!{<,5O2SEo!{<RlO2SE!+:|%Eq!{<,i!{<-!z:,!{<:n!{<<P!{<5l!{<-SQEJ!{</:!{<4^!{<+9!{<K7!~A$!v0$!{?~!{?~!{?i!'j,+!{;~!{2h8Q!#6V%!{2,4O2SEr!{2RkO2SE!+@m%Et!{2,l!{2-!z0,!{2:q!{2<h!{25o!{2-jQE<!{2/9!{24]!{2+8!{2K!{,&+034!{22!xM+!{9~!{9~!{9P!{1~!#H#p!zI+]!#c3'uQ!#6]%QEU!{6IEH!sa&v!{%,o!{%-!z#,!{%:t!{%<J!{%5r!{%-mQE8!{%/8!{%4!/HJ'37!{%K!z|&+033!{%;!{2,!{0~!{0~!{0Ep+02b!z|o!zsw\!zs+wQ!#6F%QE\!zsJ9!sa&x!zs,r!zs-!yq,!zs:v!zs<<!zs5U!zs-pQEu!zs/7!zs4[!zs+6!zsK!zn&+032!zsDp+02m!zv~!zv~!zv<p+02a!znf!zew[!ze+y!#6&&QEQ!zeJ>!sa&z!ze,U!ze-!yc,!ze:x!ze<8!ze5\!ze-sQEw!ze/6!ze4Z!ze+5!zeK!z`&+031!zeHlp+02k!zh~!zh~!zh2p+02`!z`]!zWwZ!zW+{!#5f&QEX!zWJ7!sa&|!zW,\!zW-!yU,!zW:z!zW<u!zW5Q!zW-HQEy!zW/5!zW4Y!zW+4!zWK!zR&+030!zWHkp+02jp+02i!zZ~!zZ~!zZ$p+02_!zRT!zIwY!zI+}!#5J&QES!#MfQfO2SE~!sn%F0!zV,Q!zV-!yT,!zV:|!zV<w!zV5!%c\,E9QE{!zV/4!zV4X!zV+3!zVK!zQ&+02o!zVH!zQ%p+02hp+02g!zY~!zYyp+02^!zQK!zHwX!zH'F1!#5;&QEj!$''@Z!z&,!&el,!y$-!z&9F0!z&<y!z&5S!z&->QE}!z&/3!z&4W!z&+2!z&K!y}&+02n!z&H!y}-p+02fp+0!z#%!z,~!z,kp+02T!y}B!ytwW!yt+2Q!#4Y%QEm!ytAW!yt,S!yt-!xr,!#4x9Z!yt<{!yt5j!yt-7QF1!yt/2!yt4V!yt+1!ytJ!yo'+02m!ytH!yo4+02d!ytap+02Z!yw~012mp+02S!yo9!yfwV!yf+3Q!$/>%QEp!yfA]!yf,j!yf-!xd,!yf:W!yf<}!yf5m!yf-~QF2!yf/1!yf4U!yf+0!yfK!ya&+02l!yfH!ya4+02c!yfeYp+02X!yixp+02R!ya0!#i2eLQ!$6n%QEs!y=AP!y=,m!y=-!x;,!y=:]!y=;!yu%!y=1p!y=-YQF3!y=/0!y=4!01j'2o!y=K!y8&+02k!y=H!y84+02b!y=eXp+02Wp+02V!y@np+02QQEN!y/g=!$:i&QEH!y/Ah!y/,p!y/-!x,,!y/:P!y/<2!y/5s!y/-VQ!$DZ$!y/&1o!y/4S!y/+n!y/K!y&&+02j!y/H!y&4+02a!y/e!y&%p+02Up!{H$!y2c!$Le%N!xy^;!$Ds&QE9!xyAJ!xy,s!xy-!ww,!xy:h!xy<3!xy5H!xy-!$Kd+!xy%n!xy4R!xy+m!xyK!#T{,!xyH!xt4+02`!xye!xt-p!{:$O!uX5!$B|;!$Bm$!$B^$!$BT$!$BH$!$B8$Ed!s+$!$A-2p+020!$A1E!z&3p+02P!yz$!yq4!$Ng%!w]4!$No7!w]A!#R&-!w]G!wX4+02_!w]e!wX-p!yv$O!uX?!w`G2G!sY,O1!wlG1o!wlNp+02kQ4u!w[&EE!w,A!#O,-!w,G!w$4+02^!w,e!w$-!v9%O!$Z_NF4!$Kk2!sH$O3SF5Q1!0Qq1!s>%6Q!$Kq&!s9%2SF7!wd0PO1O1SF8Q!0I,-k!$Kz'F9Q!1%C&2k!$K}KEcO9SF:!xW$!un$k!v{+O2SF;!xj6n!xj8SF<O2SF=O2SF>O2SF?O2SF@O2SFAO2SFBO2Q58Q88QF4O2Q4uQF5QFBfr!s1$6QFAfn!s1$7QF@fv!s1$8QF?p+01c!s4$9QF>f1!s1$:QF=Q6U!/R`,2I!s3'!uy&l!1#,D0O!1#,30!1#,5i2y2o!$KW$yp!1%X%o1fZO6!tZ$;QF<Q4u!0Fh+kQ!&t]7!$bd/!s/-2!'oL3!s$1!%|D,!&A3,!t<-2aQ4pO4fbfaO4QF;ep+01_!#:4&!s$M!$\|&QEEO2eO4OBi2z3sf!$r0$zi2{2ST!s2${!s+$Qi2|4FRhi!s4$|!s@1}2B!$rb$}!s>1~2E!$s:$~!s>0302E2pB2130!s>113FRs!s?$1!s?125FRbig!sA$2!s+5O!t4%zOB!s$=!sH%!s+$!sn$!,xj%gQ!$dz$<{Q7!,xj5=A!s=%2IQ=B!2bX'FC!s7$DO!+l=&=E!sM$SFD!+k2%FD!sH$G!sY'g03A5!,xgKFE!tV&F!+k'$!,xg&FFQ=K!t#$LO1Q!-8:V8>!+eo&Q=>!+el%!+^O'xQ!'gC%!+\M4=<Q<U!+ef1;t!'M3&O!#BK;=YQ7e!+]G$!#BK'!+qV%!#bD%!+fv7iO4!'Aa+;l!+rz-!#BY$TQ=2!#6$%8!#7:'!1'F2!$~t$=JO2O1O2!xi5n0112301!+w+$f0O1!sJ-3!yM/OBQ;Tf:O6!s7,!yf-!-#^;!t/:c!t/'!x-7!-l8&!-kR>O7!$ta5!-dS%Q!-uZ'!-dT5!&km<!s58G!sD4GQ!2KA$O1O1SFG!#4y>!sI%!-xm$EQF!-xm$FIQ9`g03AV!$pa%!,%E-!sv$!$p|+!,dN-2l!sA,9cQCjQ!-kk$!%x`$SFJO4SFK!$q5%!v$'!,%`%3BHSFLQ<zQ19Q2]Q7CO3O1SFMQ9[!&ji894O1SFN!u<,OO2SFP!,%/1FQ!w/=!&Y{1FIO2SFR!$r219NO2QFR!$r22FI!$r2@!u^$O4O2SFS!$r2-!s^$FSO!,Tk@!s+6a!-f]&Q7^!-fZ$!+$m+[Q9K!-fM%Q!-d`+!}~%>!-A?&Q!/HM+_!/,$+!~r;:nQ7e!-eg$!~r/!/IP+!,qb@9|!#bU%Q7n!/IY2V!/B8+!#30&Gf!-f-&!1Rp'2F!|W-!#F6$!,'=&FM!&lm%9NQ!-mL'FJO3!-mI+N!,'H6FQQ9tQFMQ9MQ9ZQFOQ!,'H$F!+0n&9ZO2SFT!s4&FO!,'K%FMQ!,'K-FMf0O3SFU!s3$U!,'KUo!-HO&!wt$[!x:/:n!x:$q!w&$!-F^19y!,c#&Q!-lq+_!-kH+!x:;;A!x:$m!x:2!-GG'!x:B::!x:/iO4Q!-m_+d!-m_-!x:%JQ!-k\'[Q!}F3!xT&n!xT+I!#6,-i333KlapB1133!,&e'FM!,&@$!w\%7!0B`%!s1$!+^>%7CO2SFVO3SFWdSFXQFW!%1=%FV!%10%6AQFLQ=@!,Tc&]O2SFYf0O2O1SFZ!t0$!y{$Zf1Q7B!/t:&!s]+FY!tH$O1SF[!t]%!&mu$FY!t/2f0!sO+\!s|/0Q1Mg03Bf!s-%DF!0?&'!%9Q-!05WC!-Al9?!%9UA=Q:M!-Uy,9O!-c2,!%9O9Q1iQ6DQ1kQ1L!0f>%f!06`%i346__sat!s6$34i35!s6%1!s6$5O3O2SF]!va21M!v8$SF^O1SF_!,-w$F`g03E_SFaQF`!sU'^!#C/%b!#C/&bQF`!#C&'F:SFcQF^O1f0O4!sC$EQFF!w$$Q7Bf1O3SFdQ!2gr+!tF$3SFeO1f!uS$33!#>?&!s2'!s+/!#>W$33!z=,7}O3Q!ym<Z!sF$!yS:[!sc%!yC6\!s]/!u2$!vP/_!uy&fQFaQFf!v8,!vT%g!v8'gQFf!v8,[SFh!v8-gQ=HQ=IQFdQFe!%5U?!,rY;_!,r=KkQ7n!,r=3SF!,@_%FP!#D8%!,C<[!#Ne312!#A328oO1SF!'H?,SF!,o}CSF!'HI&F!'HI$Fm!#A4$G!&sO&!+Lw-Fk!#A4/!'}J-Fj!#A4/1FQ8pO1SFn!#A<%F!&<&$FoO4SFp!#A<%F!,Cv-QFL!-yy%;!/-#$O1SFq!#A76GQ!#A/-rO2SFs!#A/2t!w7=!#A/2mO2SFu!#A/1FPO2QFu!#A/3!'GVA!uQ$!#A/$v!#A//mO1QFv!#A/A<TQ!,[L'!,[;-7_!,[;+!zF/!,ZO4!#:[1!&RA-S!#9q$2O2SFw!#:r,!,Z|&<[!#:d+!,D7PFq!#?_%FP!#?x,o!#?x,FP!#?x7tQ9tQFqQFOQ9ZQFr!#?x&oQ!#?m+r!#?m&qQ!#?m/!yC'Fw!yC&!/-10!sF+!uy/Up!/pH$O2SFx!s]/!#@SG!,DY19K!#P/&!#P}'=:!'j\,_!,Cu>!,CS1!#Q['!x>NVp!/pF$O2SFy!x>-;A!#S@$!,Cb89[Q!|;3!xX&!,Cb:363KgepB1136!#?|+!v}7Tp!/oa$O2!}v+z!#>l$Fa!s^-~!-OB%FxO2Q:7O2SF{O1SF|!,D9'6A!sL-y!sL+!-R:$!#8J%!sv&!#Xb$SF~!t/,F}O1SG!/,Y$!#8w&cQF{!#8f&~Q:}Q:~f0!/'Q5Wp!/#C$!vu$G1Q!/+6%G2Q!-Qb$G1!-QbB!sn%Y!|J%2SG3!sq%!&j%&!-tvB27O2SG5!&P@1G5O1SG6!%Wm$G7!%WmBG5QG6!|O&G6!%Wm21oO4SG8QG7!%Wp53O2SG9!%Wp-G9O1SG:O2SG;!%WpAG9QG:!tF':O2O<fpO4SG<QG;!%Wp55O2SG=O1SG>!%WB+!s7%?O2SG@!%Wy;=O2SGAO1SGB!s`-AO1O2SGC!-U=[!x65X!v2+D!x6%E!xn+G4Q;1f0QG3Q:=QG!-j]528O2SGF!x:3FO1SGG!x:&H!x:DFQG!+0P&GG!%]%30O4SGIQGH!x:6!z>$J!x:0JO1SGKO2SGL!x:CJQG!+f`&GK!x:$qO4SGMQGL!x:66O2SGNO1SG!0uT,GN!wX%P!x73C`O1SG!0u`&CaO2SGR!-XZ|Ip!/Jv%2Df}!-XZ~!-XZRG3O2f!t:$36!s+3!#Ho%6pB013!#G@'z!#H]%!#6O'|!#g;%!s4%}!#5L-!#5y'6BO3SGS!s7&G0!#6F-Fh!#5q+GSQ:4Q:5QG2Q1kQG1!/&t-GEQ:<f0QGD!{V$DQ!#3I$!~;/G>Q!}k2GBQGC!xG}Hp!/P:%2Cf|!/-K~!/-KNGD!/-K7!#3W$Z!#5O'T!/-Z:!~,%!|w/GOQ!|R2GQQGR!#5>UkQG3!-|{$!#kbQ!':W$=x!#kT/YQ9KQ;EO4O4QEK!#@o0uQ=8!,Is$!,K/+_!':eDB{Q7eQ<X!#kT2U!':T&!#AWFG!'q^$!#AH'!,LC/=9!';$6Fs!#A=%!';$8!#8+,B~!#7w1B~O1SGU!#7w%!&4}CB~QGU!#6W&U!#7w31O4QG!&4},G=!#7g'!#;\$!&4}BG=QG!/CB&G?O2O<frO4QG!&4z,C7!%l|'C8!%mP4C!%xa+Cn!%m>s:xQ:yf0Q!-qH-o!%\X+!-qH%J!-qH'J!sG$!-qH+Ef~!-qH~!-qHQ!#7^B!#pn8!sP&3!#qZ$!#Z/H!sp:3!sp'i373J88!s;$7!#yI0i384Eret!sB$8!su$8i393E!$#,$39!#rV'Q!s0,!s+$0i3:4Rfl!ub%:i3;3Rfw!s3$;i3<3Rsp!s3$<i3=3SSP!su$=i3>3GOT!s3$>!#yI$!#yG'1012!#KD%pB0!#t6&{!sL'1!sL?|!sr+1!sL9i3?2WM!tF$?!sRE@2MU!sR$@!sREA2MI!sR$A!sR=!1T\<a!1T\3!1KY-,2!1PM$!1dBUp!2#M$1p!1x\SOOfb!0Ix+G!#5L&1b!#5L-ei3B3H!1&q$3Bi3C4Hpfx!s4$C!wxCi3D3Hpl!sS$D!w#EE4Hpre!sT$E!sTEF3LOC!sS$F!sSEG2WF!sR$G!sRC!s+$}!uP+!sL?~!sLG30!sLH1!sLCi3H3H!%XI$3H!sSEI3FR!{l%I!v<EJ2F!{@%J!{@Sfp!{=0!2Hp$!{4$!1qo:Q21!2&v6OOQ2!3Dv$!2#U%!$^>$fq!zJ0!u#$!u,%!$4l$ji3K3!zN'Ki3L3plz!s3$Li3M2!z:&Mi3N6prefi!sO%Ni3O2!{9&Oi3P4jk37!s4$Pi3Q4jk12!s4$Qi3R3jk3!s3$Ri3S3jk!#6:$Si3T4jk4!tZ$3Ti3U4padb!s4$U!3V`<i3V5K_padi3W6K_jk40i3X5K_jk8i3Y!s/$3i3Z!sB$12i3[!s0$37i3\4K_p1i3]8K_!uA%i3^4K_pli3_5K_plzi3`5K_pfxi3a4K_Ftn0112d0101<113V13W13X13Y13Z13[13\13]13^13_13`13af4f!#Eg&0i3b2H!v]%bi3c2LW!s2$ci3d3BIG!s3$!'Bs$1i3e2oc!s8$!wh%Yi3f4v4!v<&fi3g3a8v!s3$gi3h5estrp!s5$hi3i2ws!s2$ii3j1K!s1$ji3k2f!sy%ki3l3x3!wt%li3m3x3!t#%mi3n3x29!s3$ni3o3x2!we%oi3p3x2!xB%pi3q3x2!#<|$qi3r3x!$42$3ri3s3x24!s3$si3t3x2!x[%ti3u3x2!xu%ui3v3x!z6%3vi3w3x1!tC%wi3x3x1!tC%xi3y3x1!tC%yi3z3x1!tC%zi3{3x1!tC%{i3|3x1!tC%|i3}3x1!tC%}i3~3x!z:&~i403x1!um$40i413x1!tP$41i422x!tO$42i432x!tA$43i442x!t@$44i452x!t?$45i462!1/M$4!%cm$do").
Qed.

End FmtFp.
