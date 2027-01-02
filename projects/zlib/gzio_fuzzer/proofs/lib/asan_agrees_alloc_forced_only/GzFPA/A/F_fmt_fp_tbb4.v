(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/BA/F_fmt_fp_tbb4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 55 of its 392 lines of code are new or changed and 56 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzFPA/A/F_fmt_fp_tbb4.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.SF Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.P Require Import FmtFp_split FmtFp_splitR FmtFp_splitH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import F_memset F_memcpy F_fwritex F_pad F_frexpl F_divtf3_main FmtFp_facts FmtFp_facts2 F_fmt_fp_lib F_fmt_fp_calls F_fmt_fp_pre F_fmt_fp_pre2 F_fmt_fp_pre3 F_fmt_fp_pre4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Lib Require Import ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import R_m2s I_consts I_qck F_achk F_fpA_kit F_ifrexpl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_fmt_fp_tbb4 () := KReplay.lz_vm "#$VbI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only5GzFPA3Lib5Fcsr05fcsr0!t+q1A<F_fmt_fp_pre4midK00!uX<4list!sF/!w04Z00C;!tno=!tn+tbb45FmtFp4midw!x]>Z01C!vCh4GzFP3Lib3Arr6u32arrC!xKr6ImageA5asegsC56Stdlib6ZArith6BinInt1Z3addC!{j@;bv_unsigned!v:@3!{LG1!xr25Logic2eq!y4>3nat00C!|,<lengthK!se@2!sEA!te93and00!vZ<2le!sB>t!yAn4Spec6Prelim4znthC!}bzlib4wval!xW@2!x29or!vJ>3mul!sC=opp!sC=powC!wd8not!s\=sub!sC=lor!wds!#3H$5CHR_f!t}9iff!t`<4land!#5u<bool!{h>3orb!sC<4neg!v%>eqb!v%y8ALT_FORMC4!tJ&5Lists4List9nth_errorC!#9l|6K_jk12!ur<6to_nat!~x<!#<f&1!#5w@7Z_to_bv!x,=prod00!w,n1P<!w&$_splitH6ffp_H4!vi~8K_prefix!t2~4K_plK!vcA!#<nr4Exec3evt!#?C~!#?C$;!u`'ost!u<r6MState2MS!t#r5Frame3mkR!xf~4K_FtC!#FYw3fcv!~=D2C9!tJg6Common8PropExec7seg_romC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK!#HQ~idK01!#Gk~!#Gk%finv!yE~5K_pad!{Or2FP4frm0!wsA3Sem7reg_ge!}ys4Step8rw_cells!#5\<list02I!~ErCells4cell00K!t&}1!t&~5!#?/~K_jk40!{;~5K_jk8!|D~5K_plz!t/~5K_pfx!#3e~!#3e$2Fp!|+B!y|~02!xr~!xr$3!{,~!{,$37!t0q9F_fwritex5wfile!u6{lib2zb!#?m~K_p!#Z}sMem7mem_!#;Yk!#By15munch!}+~!}+&3Wfp!u7ywmono!u7~!u7&8hi!#<I$!u<x3stk!#>Oxo!u+o!}j,X_Layout7got_ssp!t-{9ssp_guar!#C7r7ZBridge7zr_word!#Yi78eq_ind_r!#W%'9micromega;ZifyClasses7rew_!#Z=>6of_nat!smB5mkrel!tX87iff_sym!t034Znat5Nat2Z7inj_iffK!#_C7eq01!t$3Peano2lt!s{>6inj_!sH@9is_nonneg!ut<>pow_po!sN'!#a474True!#a6=:pow!sf+!vd4:ZM!vo,!s_$!y8$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKi!#`K>uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!#lD-!uO81!v6<8B!t\&C!x_@CZ!sT$Checker_soundK!#d8@1!sxA=!sx0C!y;<4find!#USx6v_addw!#ao@8bv_swrap!#5ryBinr64!#qs'_lit!t8z6zr_litK!~8M2!z<D5Psatz06!sOK2!tLN1!s{K4!|V>3Pol!sp8!#42+3!sD@2!~RF8!~#E2!~#I!~qF3!spI5!spE7!#^4H4sext!#YjD5alu32K!sN@5Instr5aluop01!szFlow3!#a1y6w!~\%!|{q8StepFast;sf_evt_stepK!$->C!#n|AD!#n|%_obligation_1!w1Hinstr0=K!xXItree02!sSO!x3<?!s<2>!sc$!sE+:fetch_wor!#9>B2!t0Z8is_ecallI!vFM!#b9A7DecodeC:d!s-$_any!yU{8sf_congTK!utY>machine_result01I!snY=!sn'stat!#Dj>6modulo!#=_59SatDivModCZ_mod!#E8%!#FOB7div_mod!#{\<div!sC<=mod_pos_bou!#C~=:comparison!$8R-!sL>2K!#H$<!#W@r9LiaTuning9zify_done!#</M3!#</J5!sOK7!#;SE7!#9oD!#::E4!#L/75False!#}<o2SF;SFW1_lemmas:swrap32_eq!#P276!#Qd$!#6zM6!sRHmsize04!#3Uz?sf_install_loa!$8\A6bv_!$9%C:bv_extract!$3O=N!#8pL6BvBase@le_bytes_to_wordI!#>eC4core00K!sOJ1!#A-H9bvmap_s!#sMs!w\0load8_direc!t6|=sf_addr_ztobv!#B,x9b_addsex!u<|6!u<$1!t,{7sf_refl!v=y5v_xor!$8i=xor!#H2H64!#H2M6!$%myalu_xor!#5]M:!#91E6!svN5!sRG;branch_cond03!~UI6bv_lts!#C_~cong!{-|<sf_!um&pc!$AT=t!$>n<6ltb_lt!#8N@9bv_!#WZ$!#WVrSFModel;!#X`%of_Z!#>oD6!#=E79False!#=H$!z=D3!v/Age!#D%73and01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= transport_chunks_extra_wfile m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= transport_call_extra_wfile segs W m m' MU WM.
Local Ltac lia ::= lia3.
Local Ltac mlia ::= first [ lia | Z.div_mod_to_equations; lia ].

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
  Proof using WBA0.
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
  Proof using WBA0 RIP IFX CTX0 CKB0.
    intros p1 r big a z e2' (s0 & (bg & zz & e2 & (y & y' & (y2 & e0 & (y1 & fr & HY & HFR & Hy2) & HD) & Hr & HDG) & HU) & HDN).
    cbv zeta in HD. destruct HD as (Hy & He2 & Hp1). subst y2. subst p1 r.
    exact (WB0 y1 fr e0 y e2 bg zz y' s0 big a z e2' HY HFR (conj Hy He2) HDG HU HDN).
  Qed.

  Lemma provG_run : forall p1 r big a z e2, prov_G p1 r (big, a, z, e2) -> run_to_dn yv fl p t p1 r big a z.
  Proof using .
    intros p1 r big a z e2' (s0 & (bg & zz & e2 & (y & y' & (y2 & e0 & (y1 & fr & HY & HFR & Hy2) & HD) & Hr & HDG) & HU) & HDN).
    cbv zeta in HD. destruct HD as (Hy & He2 & Hp1). subst y2.
    exists y1, fr, e0, y, e2, bg, zz, y', s0, e2'.
    split; [exact HY|]. split; [exact HFR|]. split; [split; [exact Hy | exact He2]|]. split; [exact Hp1|]. split; [exact Hr|].
    subst r. split; [exact HDG|]. split; [exact HU|]. subst p1. exact HDN.
  Qed.
  Lemma WBA : forall p1 r big a z e2, prov_G p1 r (big, a, z, e2) -> forall i, (0 <= znth big i < 1000000000)%Z.
  Proof using WBA0 RIP IFX CTX0 CKB0. intros p1 r big a z e2 PG. exact (WBA0 _ _ _ _ _ (provG_run _ _ _ _ _ _ PG)). Qed.
  Lemma CAR : forall p1 prefix pl r big a z e, prov_R p1 prefix pl r big a z e -> (0 <= a)%Z.
  Proof using CAR0 RIP IFX CTX0 CKB0.
    intros p1 prefix pl r big a z e (big0 & a0 & z0 & e2' & e0 & PG & He & HR).
    exact (CAR0 _ _ _ _ _ (provG_run _ _ _ _ _ _ PG) _ _ _ _ _ _ _ He HR).
  Qed.
  Lemma AZR : forall p1 prefix pl r big a z e zS, prov_R p1 prefix pl r big a z e ->
    fmt_fp_strip BIG_FUEL big a z = Some zS -> Z.lor t 32 <> CHR_f -> (zS <= a)%Z -> a = r.
  Proof using AZR0 RIP IFX CTX0 CKB0.
    intros p1 prefix pl r big a z e zS (big0 & a0 & z0 & e2' & e0 & PG & He & HR) HS Htf Hza.
    exact (AZR0 _ _ _ _ _ (provG_run _ _ _ _ _ _ PG) _ _ _ _ _ _ _ _ He HR HS Htf Hza).
  Qed.

  Lemma BLA : forall p1 r big a z e2, prov_G p1 r (big, a, z, e2) -> forall k, (0 <= k < a)%Z -> znth big k = 0%Z.
  Proof using BLA0 RIP IFX CTX0 CKB0. intros p1 r big a z e2 PG. exact (BLA0 _ _ _ _ _ (provG_run _ _ _ _ _ _ PG)). Qed.

  Lemma DNB : forall p1 r s, prov_F p1 r s -> dn_good p1 t r s.
  Proof using DNB0 RIP IFX CTX0 CKB0.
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
  Proof using Hfl Ht J256 RIP IFX CTX0 CKB0.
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
  Proof using .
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

  Hypothesis L_bc4 :
    forall m (x1 x5 x6 x7 x10 x13 x14 x15 x16 x19 x26 x31 : word) (fc : fcsr0) K
      (ws : list word) (big : list Z) (lo a r rp z zm e p2 t2 a8 palt l estr estrp : Z) (ebuf0 : list Z),
    midw K m fc 0%Z ->
    u32arr asegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    length big = 128%nat -> (forall i, (lo <= i < zm)%Z -> znth big i = wval ws i) ->
    (forall i, (zm <= i)%Z -> znth big i = 0%Z) ->
    (0 <= lo <= a)%Z -> (lo <= r)%Z -> (a <= zm)%Z -> (0 <= z <= zm)%Z -> (zm <= 128)%Z -> (r < zm)%Z -> (r = 0 \/ r = 122)%Z -> rp = (bv_unsigned sp + -1056 + 4 * r)%Z ->
    (forall i, (0 <= znth big i < 1000000000)%Z) ->
    (-2^20 <= e < 2^20)%Z -> (0 <= p2 < 2^21)%Z -> (0 <= t2 < 256)%Z ->
    (a < z -> znth big (z - 1) <> 0)%Z -> (Z.lor t2 32 <> CHR_f -> z <= a -> a = r)%Z ->
    (0 <= a8 <= 8)%Z -> (a8 = 0%Z <-> Z.land fl 8 = 0%Z) ->
    palt = (if negb (p2 =? 0) || negb (Z.land fl ALT_FORM =? 0) then 1 else 0)%Z ->
    (1 + p2 + palt <= l < 2^23)%Z -> (0 <= estrp < 2^64)%Z -> length ebuf0 = 12%nat ->
    (Z.lor t2 32 <> CHR_f -> (1 <= estr <= 10)%Z /\ estrp = (bv_unsigned sp + -417 + estr)%Z /\
       forall k, (estr <= k < 12)%Z -> nth_error (K_jk12 K) (Z.to_nat k) = Some (Z_to_bv 8 (znth ebuf0 k))) ->
    ffp_H4 o0 w fl t2 p2 (K_prefix K) (K_pl K) big a r z l ebuf0 estr = Some (o1, ret) ->
    evt asegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) x10 (Z_to_bv 64 (Z.lxor (K_pl K) 2147483647)) (Z_to_bv 64 l) x13 x14 x15 x16
               (Z_to_bv 64 estrp)
               (Z_to_bv 64 p2) x19 (Z_to_bv 64 6431832) (Z_to_bv 64 (K_pl K)) (Z_to_bv 64 rp)
               (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) (Z_to_bv 64 (Z.land t2 18446744073709551583)) (Z_to_bv 64 (Z.lor p2 a8)) x26 (Z_to_bv 64 p2)
               (Z_to_bv 64 fl) (Z_to_bv 64 t2) (Z_to_bv 64 a8) x31)
          (K_Ft K) (Z_to_bv 64 0xbdce8) fc None m (seg_rom asegs)).

  Lemma L_bb4 : forall m (x1 x5 x6 x7 x10 x14 x15 x16 x19 x26 x31 : word) (fc : fcsr0) K
      (ws : list word) (big : list Z) (lo a r rp z zm e p2 t2 a8 palt l1 l2 estr estrp : Z) (ebuf0 : list Z),
    midw K m fc 0%Z ->
    u32arr asegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    length big = 128%nat -> (forall i, (lo <= i < zm)%Z -> znth big i = wval ws i) ->
    (forall i, (zm <= i)%Z -> znth big i = 0%Z) ->
    (0 <= lo <= a)%Z -> (lo <= r)%Z -> (a <= zm)%Z -> (0 <= z <= zm)%Z -> (zm <= 128)%Z -> (r < zm)%Z -> (r = 0 \/ r = 122)%Z -> rp = (bv_unsigned sp + -1056 + 4 * r)%Z ->
    (forall i, (0 <= znth big i < 1000000000)%Z) ->
    (-2^20 <= e < 2^20)%Z -> (0 <= p2 < 2^21)%Z -> (0 <= t2 < 256)%Z ->
    (a < z -> znth big (z - 1) <> 0)%Z -> (Z.lor t2 32 <> CHR_f -> z <= a -> a = r)%Z ->
    (0 <= a8 <= 8)%Z -> (a8 = 0%Z <-> Z.land fl 8 = 0%Z) ->
    palt = (if negb (p2 =? 0) || negb (Z.land fl ALT_FORM =? 0) then 1 else 0)%Z ->
    l1 = (1 + p2 + palt)%Z -> (0 <= l2 < 2^21)%Z -> (0 <= estrp < 2^64)%Z -> length ebuf0 = 12%nat ->
    (Z.lor t2 32 <> CHR_f -> (1 <= estr <= 10)%Z /\ estrp = (bv_unsigned sp + -417 + estr)%Z /\
       forall k, (estr <= k < 12)%Z -> nth_error (K_jk12 K) (Z.to_nat k) = Some (Z_to_bv 8 (znth ebuf0 k))) ->
    ffp_H4 o0 w fl t2 p2 (K_prefix K) (K_pl K) big a r z (l1 + l2) ebuf0 estr = Some (o1, ret) ->
    evt asegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) x10 (Z_to_bv 64 2147483647) (Z_to_bv 64 l1) (Z_to_bv 64 l2) x14 x15 x16
               (Z_to_bv 64 estrp)
               (Z_to_bv 64 p2) x19 (Z_to_bv 64 6431832) (Z_to_bv 64 e) (Z_to_bv 64 rp)
               (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) (Z_to_bv 64 (Z.land t2 18446744073709551583)) (Z_to_bv 64 (Z.lor p2 a8)) x26 (Z_to_bv 64 p2)
               (Z_to_bv 64 fl) (Z_to_bv 64 t2) (Z_to_bv 64 a8) x31)
          (K_Ft K) (Z_to_bv 64 0xbdcd8) fc None m (seg_rom asegs)).
  Proof using J256 L_bc4 RIP IFX CTX0 CKB0.
    ltac2:(KReplay.run1z (kr_t_F_fmt_fp_tbb4 ()) [] "#/'Np%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3p'4g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q!sP%<O1S1=O1S1>pB1!tC$?Q1:!s%Ag002]g004;S1@g005]S1AQ1:O1Q1Ag006=S1BO1Q1B!s%OAQ1BO1g006[S1CfBfOfCg008BS1DO4g008`g00::S1EfPg00;WS1Fg00<4S1GQ19p,2spO2S1Hg00<^S1I!vL5=<S1JQ16O1!s$02S1KfB!t3$=aS1Lg00>;S1Mg00>ZS1NQ1:fCO2g00?:S1OQ!s%~!s%~!s%~!s%~!s%3g00?YS1P!{Z%QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[!xj2!s$FS1\!s/']O1!s$~!s$FS1^!sKE!s$1S1_O3Q1LQ1MQ1NQ1BfCO2Q!s;%Bg00@8S1`g00@SS1afDf0!{P$@oS1bf0f?O2O2!sd$Bg00AKS1cfFf1!sJ$BgfGf1O2O3!#3C$i201ipB1120!~1$af@f0!sd'Q1c!sT%Q1D!sW'!sR'`Q1aQ1DfEO2Q1afEfD!tD%afFfD!s/'BO2!sP,!s<&DfC!sP'Dg00DGS1d!~L$8O1S1eO1S1fO2Q1bfHfE!u&$DeS1g!t`%fI!tY$!s3,!sa%J!s+'!s%%!#6\%hO1S1i!vt+3!uM'fIQ1FQ1Kg00E?S1j!sl$4O1S1kfJO2O2!w,$!u/+Q1cfOf0O2S1l!tg$Q1l!tG'!s%;J!s+-!th+!tw22!u'12Q!u#%mO1S1nO1!s$V2O2!we/g00E\S1og00F9S1p!u''!v=&q!u;-J!s?/rO1S1sO1S1tO1S1uO2S1vO1fH!w]&Q1v!x0%!xH'HO2S1w!sB&pQ!t$&JQ!sk%xO1S1yO2S1z!s]+!sS'!tO%!xc${O1S1|!sH%bfPfM!xj$FVS1}!zL,Sg00FoS1~fN!sc$3!ul%!y'$O1!z`%Q!sW'g00GLS20fJ!sR$7O1S2!{l%GiS22O3O1Q1afOfR!y0+SfR!{O-!ss$!u['JO2S23Q1a!su&5O1S24O2!sw$IE!sg&K!z^-g00I^S25p,2flQ24!tv'!t;'Kg00J<S26!sR%J\S27g00K9S28g00KWS29fNQ1DO2O1Q28Q29Q!st&g00L!sv&2O1S2:O2!v-'Q1Dn010!s#$20000!|=+K!{]$F!sO'fOO2fL!{T%!u['K!wD%KQ!wr,23Q1bfJ!xG-8O1S2;O2S2<!#3p'!#4V&JO2Q1[O3!wK+Q20fRQ21O2Q!w9'`!t>'!tV&NO!~l$!x@%sO1S2=!y?+!u/$M!u/'HQ1I!|J-!|z2!z}%2>O1S2?O1S2@!|&/S2AfN!~:0!~4%Q1bf0!zH&!sb%BO1S2CO2S2D!uT&>g00MSS2EQ1=g00N1S2Ff`O1g00OSS2Gf1O1O3g00P3S2H!sK%PUS2IQ1<Q1cfNf!ze$!#6u-11k!}b$!}l'!z&$LQ1;g00Q;S2J!#B=&Q1BO2S2KO1S2Lg00Q[S2Mp,2o0p,1w!x|$fSfTg00S<S2Nf^!te$T`S2Of^O1f\fZfYfWQ1FfP!xa%fNO>Q2HQ2Kg00V@S2P!t:-p,2o1p,3retO4O2S2QO3Q1@Q1Cf0fmfaQ1DO4!xL0V!xLA!|k$afRQ!xD3QQ1FQ2AfR!w[1S!w[$!wA,Q!w<$Q2Ff4O1Q!w2'Q!w,$Q!w$+R!w$3!v{72LQ!vY4WfXQ2Nf!|p$Of2O1f`f^f]f[Q1FfTfSO2fPfRO>Q2Q!xP$V`S2RQ1Eg00X8S2Sp,2m0!w9$YfS2Tg00[?S2Ufo!tj$9Q1KO2S2Vp,2gpp,2tpfnfmflp,2sp!sI'FQ1KQ1jQ1kf_!u<%fk!sB'd!#8q,!s%kiO1S2WO1S2X!#9>7!s$@S2YO1S2ZO2S2[!tt%fUO2!s0&TO2fjfifh!s6&R!s@+YO2S2\fg!uO-2!#;K0!#;x-!#<+1!s;1!}X%]O1S2!#B9GS2_O2S2`!tX&Z!tb+]!s0'!wJ0\!wJ%!s@&25fX!wM72!s84!s%d2Y!uBE!s$ES2a!u5/0fYfW!yj$fQ2\!s<%!{a$O2S2b!v#&X!v1+WO2feOOg00\XS2cf3O1!wxC!#@Z7!s2+rO1S2dO1S2e!tn'f!t}1g!s/'h!s<+2S2ig00^8S2jfd!|m$_RS2kQ1:O1S2lfpg00`4S2mQ1EO1O7O3i222HH!~U$2i233EBR!s3$3i242MV!s2$4f_Q1AQ1=O1S2nQ!s%2!#R=0g00aRQ11!u8&oQ1:O2Q1Cg00b>S2pf;f:f9f8f7f6f5f4f3f2f1f0O<p+01Efx!#6$4m!#6$@i!#6$$i!#6$3h!#6$%i!#6$0j!#6$:Q2pf?f>f=f<!tt3O<!#6C=i!#6CZnfoQ2NQ2p!tA7f3f2O<S2qO1Q2OQ2qO1fwfuftfrQ1FfkfjO2fgfi!#6b%Q1`g00c`S2rp+01Hg00eGS2sQ2p!uI9f3O<S2tO1!vQ$g00fhS2uQ2jf{O1!w-&0Q2oO1S2v!wV,1GQ2o!v`%=O3O1S2w!s@$:g00h?S2xQ2cQ2pf@!vi9O<S2yO1f!x?$xp,1Ff!zu$z!vZ1!t`%hiS2{Q1E!uG$!#@X,2!s%1JQ15!{p%|!|-/}O2S2~g00jFS30g00jfS31g00lBS3!#4o'DO2S33O1S34Q30Q!sG$m^S35Q1]g00o:S36Q!vE&!sF$Q!sb'p,1wO2O1S37!s@5t!s@%8!s@'5Q1Wg010\S39!su5bO1S3:!s7-`O1S3;!s}2g012=S3<!sf$S3=O2O1!sI53^S3>!sI&?!sI6!yc$!sD$@!sg95?S3AO2O1g016dS3BQ3!{]$S3CO3!s$64Q1`Q!wnAJQ!#E'13D!w3'17DQ!wF%E!vJ-Rg018`S3F!vJ+!tT'!t?62A!s`-[!~#$!s[3!tr=!#Po02BO1S3G!tz1H!t,-\g01:AS3I!t29g01;cS3J!t4%3Ap,3fl0p,2j1p,2j2p,4lbfwp,1Bg01=AS3K!~r$O1p,5junk0O9!#58,D!~}$!ws$LO2Q1aQ3LQ1d!#H?$3M!#5E'!sT'3@!sL&@!#OM0!sI/=O2Q1bQ3=Q!#KN&!#6-%Q3?!#LU&2!#:E6!}%2!s%%4O1S3NO1S3O!vS-!s$2S3PQ3!#MI0g01>_S3Q!uT&R!tc&R!#S'%!s$9Q2RQ1EQ!#Dl'Q2TQ2U!xs&!#DZ,p+01Gp+01Fp+01E!#Dc:w!s|%p+01DQ!#Bs'm!#=j'lO2S3Sp+01Cp+01Bp+01A!sB&j!sL+qO2S3Tp+01@Q!#Ab'rO2S3U!s3&uO2S3V!tO6tO!#Ah1pQ!#?k2qfoO2O2f~Q3TQ!#?^'pO2S3W!s3&oO2S3Xf}OOf4Q2iQ2jf|O1Q2lp+01IQ!#>&,f2Q!#8l$JQ2sQ2y!#8J%Q!#8E$~O!#8E%2vQ!#7{&Q!#7v'CfBfA!#7|4O<!#7s&!#7h4!}#,KQ2~!|S'4!|\-]Q36Q2p!t#7f7f6O<S3Y!#6%-!#6g'!#6V/Q39Q!sN1!#6I'!#6A2Q3<!sQ$S3Z!#5q63>!sD&[!#679!sD%\!sD%!#5eFKQ!#5A&Q!#570Q3F!u'+!#52;K!#525!s[4!t?4!#4^/Q3I!sY:!#4T$K!#4T@Q!#4OE!v3%]!#4%%]Q!#4G6\!sD&\!#4G<Z!~b&Z!#4G4[Q1FQ3PQ3]!#3K/Q3Q!tK&^!sb&^!#3F@!{R'!}d$!{U@D!{W9!{UIL!{UB!|X8f7O<S3_!{UJ_!{UM_O1S3`!{U;!sD$a!{U;!sD$b!{UML!{U@_!{UBL!{U7_!{U@L!{U7_!{U=L!{Uf!v3$c!{7&c!{U8b!sD&b!{U=`!zq&`!{U5a!{U'c!{U5!tK$d!sb&d!{U>!#;s<L!#;s3Kp+01!v>$I!#;s:{!s|%p!#<[$[Q3TQ3Wp!#<W0!#:/%nO2S3eQ3Vp!#<H$!#;[&vO2S3f!s3&yO2S3g!t76x!u5'!#;[&t!#;[3ufs!tZ'CQ3V!#;^+tO2S3!#Y:&s!sH%BOOf8!#;^$p+01A!#;a'M!#;a/0!~x,B!~x@GfFfE!~~5!~xIO!~xBE!#4#8O<S3i!~xJi!~xMiO1S3j!~x;!sD$k!~x;!sD$l!~xMO!~x@i!~xBO!~x7i!~x@O!~x7i!~x=O!~xf!v3$m!~Z&m!~x8l!sD&l!~x=j!~<&j!~x5k!~x'm!~x5!tK$n!sb&n!~x?!{A;H!{C9!{AIP!{AB!|D8f;O<S3o!{AJo!{AMoO1S3p!{A;!sD$q!{A;!sD$r!{AMP!{A@o!{ABP!{A7o!{A@P!{A7o!{A=P!{Af!v3$s!z{&s!{A8r!sD&r!{A=p!z]&p!{A5q!{A's!{A5!tK$t!sb&t!{A<!#;9<P!#;93Op+01Np+01M!#;99p+01@!t#%p!#;|$[Q3VQ3hp!#;x0Q3UQ3gp!#;_$!#;2&zO2S3u!s3&}O2S3v!#;25|!u-'!#;2&x!#;23y!#Q]$p+01GQ3g!#;2+xO2S3w!s3&w!sH%FOOf<!#;2+E!#;2'Q!#;22!~]7JfI!~a7O<S3x!~`GS!~`B!t+8f>O<S3y!~`Jy!~`MyO1S3z!~`;!sD${!~`;!sD$|!~`MS!~`@y!~`BS!~`7y!~`@S!~`7y!~`=S!~`f!v3$}!~B&}!~`8|!sD&|!~`=z!}|&z!~`5{!~`'}!~`5!tK$~!sb&~!~`=!vC/T!zN?3x!z1Jx!z1MxO1S40!z1;!sD$1!z1;!sD$2!z1MT!z1@x!z1BT!z17x!z1@T!z17x!z1=T!z1f!v3$3!yk%43!z1742!sD&2!z1<4!$-+$Q40!z1441!z1&43!z15!tK$4!sb&4!z1:!#9i<T!#9i3Sp+01Rp+01Q!#9i=D!t#%p!#:T$[Q3gQ3wp!#:P0Q3fQ3vp!#:4$!#9i&~O2S45!s3%p+01BO2S46!t39A!u4'!#9o&|!#9o3}!#OY$p!#[j$v!#9o+|O2S47!s3&{!sH%JOOf@!#9o+I!#9o'U!#9o2!ye'V!#8{ALfK!#:/6O<S48!}pI!sN1!}p@!sQ%!}m8!sA;2O!sA-!}gGW!}g?2pfM!ui9O<S49!~+BW!~+6!s[4!t\4!~+4!sY9!~+%W!~+e49O1S4:!}f&:!~+72O!sL&;!sL&;!#9?<<!sQ&<!}X&<!#9G4>!sI$!~A':!~A4!sg%!#ow%4=!~A;!vV/X!x4BN!x69O<S4>!x4BX!x47>!x4@X!x47>!x4=X!x4f>O1S4?!wf&?!x4;!sL$!#t<%4@!x4@!sQ$A!wK&A!x48>!x4,?!x45!sg$B!sg&B!x48!#7M<X!#7M3Wp+01Vp+01U!#7M=H!t#%p!#88$[Q3vQ47p!#840Q3uQ46p!#7p$`!#7@+CO2S4C!s6,FO2S4D!t69E!u7'!#7P%p!#t3$!#7S0p!#tM&@!tb'OQ46!#7Y'!sZ$O2S4E!s6,@!sN%NOOfD!#7_+M!#7_'Y!#7_:Z!{hBPfO!{l7O<!{eB[!#}^6pfQ!sw9O<S4F!|&@[!|&7F!|&=[!|&fFO1S4G!{\&G!|&;!sL$H!sL&H!|&@!sQ$I!{A&I!|&8F!|&,G!|&5!sg$J!sg&J!|&9!vT/\!wL9R!wN9O<S4K!wL@\!wL7K!wL=\!wLfKO1S4!$%f%4L!wL;!sL$M!sL&M!wL@!sQ$N!vc&N!wL8K!wL,L!wL5!sg$O!sg&O!wL6!#4N<\!#4N3[!}<$!}Z$!#4N=LO!#4N'XQ2[Q46Q4!#>8$p!#55'Q45Q4Dp!#4q$!#4N,GO2S4P!s6,JO2S4Q!t69IO!#4N4E!#4N6Fp!#F[&p+01SQ4D!#4N/EO2S4R!s6,DO2S4!#6J$OOfH!#4Q+Q!#4Q']!#4Q:^!{'9TfS!{/7!#4H3!{$1_!{$62pfU!su9O<S4T!{E=_!{EfTO1S4U!zw&U!{E;!sL$V!sL&V!{E@!sQ$W!z\&W!{E8T!{E,U!{E5!sg$X!sg&X!{E7!vo/`!vo9V!vq9O<S4!$$M=`!vofYO1S4Z!vI&Z!vo;!sL$[!sL&[!vo@!sQ$\!v-&\!vo8Y!vo,Z!vo5!sg$]!sg&]!vo4!#34<`!#343_!{w$!|=$!#34=PO!#34'\Q2[Q4DQ4Rp!#3s0Q4CQ4Qp!#3W$!#34,KO2S4^!s6,NO2S4_!t69MO!#344I!#346!$;H$!tb'WQ4Q!#34/IO2S4!tR-HO2S4ap+01VOOfL!#34+U!#34'a!#34:b!zN9XfW!zR7!#348!zK%c!zKe2pfY!tI9O<S4bO1S4!$#`%4c!zh;!sL$d!sL&d!zh@!sQ$e!z#&e!zh8b!zh,!$#u4!sg%!$mO$Q4f!zh5!v:+d!v:hZ!v<9O<S4gO1S4h!ul&h!v:;!sL$!$OX$Q4i!v:@!sQ$!#w2%4j!v:8g!v:,h!v:5!sg$k!sg&k!v:2!}z=d!}z4c!ze$!{'$!}z>TO!}z+`!}z$QQ4`p!~a1Q4PQ4!s6$\!}z0OO2S4l!s6,RO2S4m!t69QO!}z5M!}z7Np!#?n&p+01[Q4_!}z0MO2S4n!s6,LO2S4op+01ZOOfP!}z,Y!}z+e!}z2!yq%f!yqh]f\f[!yw5O<S4pO1S4q!yK&q!yq;!sL$!#uZ%4r!yq@!sQ$s!y0&s!yq8p!yq,q!yq5!sg$!#ug%4!#ug2!uS6^!uU9O<S4uO1S4v!u,&v!uS;!sL$w!sL&w!uS@!sQ$x!tj&x!uS8u!uS,v!uS5!sg$y!sg&y!uS0!|D=h!|D4g!y2$!yM$!|D>XO!|D+d!|D$_Q4np!}'1Q4^Q4mp!|g%!|D-SO2S4z!s6,VO2S4{!t69UO!|D5Q!|D7Rp!#<~&p+01_Q4m!|D0QO2S4|!s6,P!sN%^OOfT!|A,]!|A+i!|A2!y/2`f_!y37O<O1S4!#rK%4}!y+:2pfa!sh9O<S4~O1S50!si%50!yI@!sQ$1!x`%51!yI8~!yI+2N!s4$!yN5!sl$2!sl&2!yN1!u05b!u29O<S53O1S54!u0&4!u0?!sQ%5!tB&5!u0753!u0/53!u06!sl%6!sl&6!u0-!{V=l!{V4!y}$!xl$i!{V>!$k+%p!|A%[Q4mQ4|p!|=1Q4lQ4{p!{y%!{V-WO2S57!s6,ZO2S58!t69YO!{V5U!{V7Vp!#:Z&p+01cQ4{!{V0UO2S59!s6,T!sN%bOOfX!{V,a!{V+m!{V<!xd$dfc!xh7!{V$5!#hj%5:!xa?2pfe!sm9O<S5;O1S5!#ha%5!#ha75;!x~0;!x~7!sl$!#hf%5!#hf-!t[6f!t]9O<S5>O1S5?!sm&?!t[8>!t[0>!t[7!sl$@!sl&@!t[+!zY<20!zY4op+01n!we$!zY>`!zY,l!zY${Q5!xb$!{@-Q4zQ58p!z|%!zY-[O2S5A!s6,^O2S5B!t69]!zY6Y!zY7Zp!#8o&p+01gQ58!zY0YO2S5!#fE,X!sN%fOOf\!zY,e!zY'21!zY;!x7%hfg!x;7!zY%D!wF&D!x472pfi!se9O<S5E!xQ0E!xQ7EO1S5F!t1&F!xQ,!t32j!t59O<S5G!t30G!t37GO1S5!%4;$Q5!%4<'!y\<4!y\323p+022!vh$!y\>d!u2%S5I!zJ&[Q58Q5Cp!zF1Q57Q5Bp!z&%!y_-_O2S5J!s6,bO2S5K!t99a!y_6]!y_7^p!#6x&p+01kQ5B!y_0]O2S5L!s6,\O2S5Mp+01jOOf`!yb,i!yb+5!yb3!wm-lfk!wq7O<S5N!wm0N!wm62pfm!sh9!zG%!#cL%5!#cL&!$i'$@?S5P!#SV$28!s;'AZS5Qg01C5S5R!xN$!sE%3!sE%D[S5SQ1E!s@2!#TG'28!w6$!$qi32eO1S5T!$gE'2S5Ug01F6S5VfnO1O4!t-%GaS5W!sq,~!sq$d!$hY6!s2'3N!$hN72S5XQ1K!s~'I:S5Y!s~'g01JWS5Z!#V?&!xf&g01L7S5!$a=%!#V&&S5\O4Q!sc,Q5[!s^+p,6canary!sW1]O4O!#@T+!|;<8!|;47p+026!yA$!|;>hO!#6q&24!|8$BQ5Lp!|z1Q5AQ5Kp!|[%!|8-cO2S5!#[>,fO2S5!#[>9e!|86a!|87bp!#8W&p+01oQ5K!|80aO2S5!tR-`O2S5ap+01nOOfd!|8,m!|8+9!|80]Q!zf+:!#57$5QQ!z\-;!zB%!zW1;!zW2;Q5UQ5Vfq!z'&Q!y~+;Q!yA,!xW,;Q5ZQ!xj1;Q5[Q!xL2!t[4<!t[7<!t[2<!t[&r!t[4<!t[8<!t[5<!t[3!z#=<!z#4;!vj$p+029!z#>l!z#,8!z#$KQ5`p!zf1Q5JQ5_p!zJ%!xS-gO2S5!xs-jO2S5c!t69i!z#6e!z#7fp!#8z&p+023Q5!#WC0eO2S5d!s6,d!sN%2OOfh!y|+21!y|+=!#761!x71>!x77?!x72?!x7&u!x74?!x78?!x75?!x74!tD4@!tD2@!tD&v!tD4@!tD8@!tD5@!tD1!yS=@!yS4?!v<$!v_$!yS=20!yS,<!yS$_Q5dp!z:1Q5^Q5cp!yv%!yS-kO2S5e!s6,nO2S5f!yS9m!yS6i!yS7jp!#6:&p+027Q5c!yS0iO2S5g!s6,h!sN%6OOfl!yS,5!yS+A!yS3!wx0B!wx2C!wx&y!wx4C!wx8C!wx5C!wx2!t,/D!t,&z!t,4D!t,8D!t,5D!t,/!x}=D!x}4C!uf$!v1$!x}>4!x},@!x}$cQ5gp!yd1Q5bQ5fp!yH%!x}-oO2S5h!s6+22O2S5i!t691!x}6m!x}7np!#58&p!#8%$f!x}0mO2S5j!s6,l!sN%:OOfp!x},9!x}+E!#nh92F!wa&|!wa4G!wa8G!wa5G!wa0!si/H!si8H!si5H!si,!xJ=!%&/32G!u8$!uV$!xJ>8!xJ,D!xJ$fQ5!v=$!y1-Q5eQ5ip!xm%!xJ,23!w]'p!|{$2S5k!t395!xG521!xG6!#A7$0!t_'?Q5i!xG/21O2S5!#jT+20!sN%>OOft!xG,=!xG+I!~F3!wB'J!wB8K!wB5K!wB-!sQ/L!sQ5L!sQ'!wk=!$r#32K!t\$!tz$!wk><!wk,H!wk$iQ5!uW$!xR-Q5hQ5!sT$D!wk07O2S5m!s6,:O2S5n!t699!wn65!wn76p!~u'p!#54$k!wn05!y//4!sK%BOOfx!wk,!$r5'2!$r52!vo+N!w&5O!w&'g01MYS5o!vS$O!%@K$aQ1DQ1!#RO%1H!#Tg%S5peQ5pQ!sR$fw!sR/3!$@S%3!$@S&g01O8S5qQ1BQ26!s+$7!%\?$p+02;!%\Q'!vb$!#n0'!%\83Q!%dD,f0O2S5sQ1af!#ei/S5ti254paltpB0125Q5rQ26!tE$LQ1!}/$:!tS%!s_,!%]J7!#_V'!sR$1!sR<S5uO!#_U$u!tW/i265H!tU%1126!#R9&!x}$!sN+3g01OVS5v!sC$!%][%!xX&S5w!%]a%LQ1Bg01P=S5xQ5wO1S5yQ2CO3S5zg01P]S5{!sd$B!sm%O1Q5x!s]%O1!s?$Mg01Q!sD%BQ5xf1!sI$f0O1!t-&Mf1f0!t]$Q_!s1$2O3i271y!vc$7i281x!s1$8S5|Q5wQ5yg01RBS5}!sy$yO2Q1[Q2CQ!s7%2CO2S5~!%KS$ZO4S60Q5zQ!u_5FO2S61Q!%n/'BQ5xQ61O1S62Q1fO3S63Q!uU?5|Q61Q62!tG&62O2Q1_Q1f!s7&1fO2S64!tX$22O4S65Q63!tX1:p+02HO2S66!tX36O1S67!tX&8!tXD6Q67!tX'7!tX+!tM'4O4S69Q68Q5vg01R\S6:!tO$=!#wx'2S6;!%u:U!s%~!s%~!s%~!s%a_!#Y67!s$~!s$~!s$XS6!#lj&xQ6;O1S6=Q1|O2S6>!{j,6:!{e$bg01S4Q6;Q6=!{b'=O2Q6<Q1|!}<'|O2O<p,4J256O4S6?Q6>g01SVS6@!~l,IO2S6AO1S6B!#6|%5xQ6AO1O2S6CQ!sQ+,2o!s9$DO1S6E!sQ-!s7$FO2S6G!sT0!|g$HO1S6I!sT-!s7$JO2S6K!sT'!~i$MO2S6LO1S6M!sT-L!tU%NQ!u$/=O2S6OO1S6P!sQ-!s7$QO2S6RQ6@!v`&S!sG&6!sZ$Tg01T;S6U!%o=%2XO1S6VO2S6WQ1bQ1DQ1qO2S6X!s]'V!#<p%D!%or%!sS%Y!%Xk&!s+%S6Z!#=H&!sd$[g01TcS6\g01U?S6]!s`%f1O3pB0000i292HapB0129S6^Q6[Q6\!tA'!t'/!sF$_Q!u#%2!v%$`Q!tl+21!tl2!sH%a!tl3b!t/&!tW%21!tW,!tQ'c!tQ1a!tQ3d!tQ&1yO2S6e!tQ,1y!tQ,z!tF3f!tF01y!tF5g!tF0!sh0!sF$h!tF'uO2S6i!tF-u!tF,v!tF3j!tF1u!tF5k!tF1v!tF3l!w9';O2S6m!w9-;!tF+2<!tF3n!w-1;!tF5o!tF0!sh0!sF$pQ!zZ,WO1S6!yf$r!tN,6q!zO3!sH$s!tY3t!tY06q!tY5u!xa1s!tY3vQ3Bg01UcS6wO1Q1AQ6wO1g01VOS6x!&7l%1VmS6y!s3'WKS6zg01WoS6{!s;'XZS6|g01Y9S6}Q6}g01YYS6~g01Z9S70Q!sQ&Q6|Q!sG$Q!sB%]S71!#Bb$[HS72Q1B!%^-$73g01[kS74Q!s<&!#D-&S75O4g01\RS76O7S77Q!t,9Q!t$$Q75Q74Q75O4Q76O7O7g01]2!sW,~O2S78g01]Tf0f2Q5}Q26g01^FS79O2Q1L!s6&ff0f2O2Q79O3dg01_R!t|%f1O3O4S7:i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<!#Ix,!uR,;!s9$!#G6&!#HK,7<f0i2=7__arith!si$=i2>8__sat257!s8$>i2?!s8'8!s8$?i2@!s8'9!s8$@i2A!s8&60!s8$Ai2B!s8'1!s8$Bi2C!s8'2!s8$Ci2D!s8'3!s8$Di2E!s8'4!s8$Ei2F!s8'5!s8$Fi2G!s8'6!s8$Gi2H!s8'!u&%Hi2I!s8'!u&%Ii2J5cstr!s}%Ji2K!s5$!tF%Ki2L!s5$!tg%Li2M!s5$!u0%Mi2N!s5$!uQ%Ni2O4cstr!s4$Oi2P2J!s@%Pi2Q3LW!s3%Qi2R3LB!s3%Ri2S4Leb!s4%S!|Y$6!#K&/DO3Q!#HE$!#Fq$!#EP$6?Q6>Q6BQ6CQ6EQ6GQ6IQ6KQ6MQ6NQ6PQ6RQ6SQ6TQ6WQ6ZQ6^Q6_Q6`Q6bQ6cQ6dQ6eQ6fQ6gQ6hQ6iQ6jQ6kQ6lQ6mQ6nQ6oQ6pQ6rQ6tQ6uQ!}r$Q!}m/Q!}h&Q!}c&Q6z!|#9!|>@3!|>$3!|>&Q77O7Q78Q7:!v,$!s+%;!s+$!{%/DO2Q7;O2S7=f!vW%=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!x'&i2T1bn0112T00020101p!$:a$!sL$Tp+028p+01\O6!uJ+p!#zG&a!s0$!$1g/5qQ1:g01`1Q!#WP-8O2S7>O2S7!&HG$LQ1:f0!sF%g01aNS7@Q11!&3x$7AQ1F!tH'29O2S7BO2S7CO2S7DO3!u1$T!t9$!z6$7!#M3&:!#X#%7@Q!sj$f0Q1GQ1!$4p+!ss%!$lE%O2Q7DO3i2U1z!sy$U!sy,8!sy;!sC$f0!sf-!sa'}!sS97p!#`$+S7FO2!ta&!v+%Gg01b5S7Hp!#{W%c_S7I!tP%!#Qo44O2S7J!#TP,Q5xQ7JO1S7K!#TK$7L!#P=B7JQ7K!#GH%7K!#SI+!#S>%YO4S7MQ7L!tM6EO2S7N!#Qd17NO1S7O!#Qd$7P!tMDNQ7O!tM'O!#Qd31O4S7QQ7P!#S35GO2S7R!tM3RO1S7S!tM&T!tMDRQ7S!tM'S!tM43O4S7UQ7T!#4a&!#HD,HO2S7VO1S7W!~9&5xQ!s7%XO2S7Y!#510!#IQ,LO2S7ZO1S7[!s`-Z!#:v$\!t30<O2S7]O1S7^!sQ-]!sQ%_!#5{q1!%~8&30Q6wg01e=S7`g01eiS7a!#?c$fRS7b!sM$SO2S7cQ!s?$Q!s:&RO2S7d!s:1OQ1PO1O2!s6'PO2S7eO3S7fO3O3S7gg01g;S7h!%+O$6wQ7`!si1TO2S7iQ!tR'ggS7j!s1%hP!sG$I!#>U'kQ7dO3S7l!sh1QO2S7mQ!tF%n!tF%oQ!tA%!#8i$O3O3!#C\,i1S7p!sg$!s+4!#92%f3g01iOS7qQ1Bf!~+$rO4f3!sF'!s221!sd3!sz9Q!su%3O2S7s!si1O4O4Q!#E4+imS7t!#:=7!#:k[g01jQS7u!vQ$JQ2?O1S7vO2S7w!#;''!sk@w!#Dp1Q2kQ6}O1Q!tx:!stA!tV%!v%$xg01k4S7yg01k[S7z!sG$!s+%5!sP&2]O2S7{O3Q7wO!#=+'!tPB!#>7]{!v2I{g01l>S7|g01leS7!#3r$!#Hy$qO2S7~Q11Q1xO1O3S80!vZ5!tq^x!st&S81!sVBxQ7|Q!tj&~Q19!v_+O7S82O8O8O8!#@k:i2V4__x1pB012Vi2W4__x2!s4$Wi2X4__x!#;\$XQ!#3i'!#jb'2O2S83Q1af!%>4/S84!#7N$f1Q1!&HA/2O2!|,$85!#j@,!s8%6Q1bf3Q1zO2S87O2Q1`Q!s;'!#lt$!#O|-!#OF,!&51$W!s+$Xf0p+02Pp+02Sp+02OfGp!$7+&:O!#Hk$!#C9~!#C9KO2O2O6!#>~%5mO2S88Q!#>y$7Q!#>t$7Q!#=S$!#<2$!#:i-7WQ!#:A17[Q7\Q7^Q!#9Ov!#HO2!#5=$1O2S89!#HT'!}ZQ!{:I!|`+S8:!|c-82!{6=!{-%!zd&5s!&LL%!&T$+!z/$!u1$;Q1bf!$Xr&S8<!yi/!y]%Np!$%O$!t$$!yL~!yLU!#FK5Q88Q7G!#FJ&FO3e!sM&7?!s5%g01mHS8=!sU$9g01n3S8>g01n[S8?g01oGS8@Q5mO1Q8@Q7>O1S8AO3O3S8Bg01ooQ5mQ7>!tP-8BQ7FQ1:eO3g021LS8C!#|P1U!}@$!#|M3Rp+02Q!}a%!#|M<C!#H8%8D!~%$Q2[Q7EQ7>!wb+Mp!#}v$k!#J3+=O2S8!#~a%!#|]->O2S8F!s6,AO2S8G!tF9!%\[%S8H!#|`/<!#|`%S8I!#|c/=p+02;!s@%Jp+02JQ8E!#|f/<O2S8K!s6,;O2S8Lp+02IOOp!&-0$!#|o&H!#|o'T!#|o&g0230S8M!x$$dQ!&E;5!&2-1!$He4JQ!&JI&S8!$Hk3S8!&2R3S8Pg023SS8QQ7AQ8PO2O3S8Rg024FQ8?Q8MQ2oQ2CQ8QQ2oQ1dQ!sk$2O3!sA&1dQ2?O1!sF-N!sF0!sa+!xU$3O4S8SQ1kQ2Tg0252S8T!yx$!s+?g025_!&G9$8UQ2H!#Hq%IO2Q8UO4!s8,MO2S8V!s;2PO2S8W!sv'!sf&Q8H!sd&!sQ+,2gpO2S8X!tO1!t?-K!sY&S8Y!sl&2[O2S8Z!t'4E!sP+[!t0-+02SO2S8\!u_7!sb'5k!uM0Q8DO2S8]!t14J!u63+02RO2S8^!s~98F!tb+_!s9&7!|;$`!sP4KO2S8a!sS&b!#FS%2l!wk=!vB-L!t4+c!vv+s!vv$d!t64I!wI5t!sQ$e!u992`!t'+f!u9'DO2!sM4b!sM+g!t',Q2VO2S8h!t%1[!u0,OO2S8i!uI6!w0'S8j!w3/QO2S8k!w3:G!sZ+l!sX,NO2S8m!sR4LO2S8n!v$&!s$%!#32%!#4c$!&i4,!&PI/8o!#3Q<O!$#D$;Q10Q7AO1S8pO1S8qQ2HQ8pQ8!y@$r!#g7$8qg026LS8sQ1EQ2iO2Q8rO3d!#gc&27NS8tO2S8uQ!#gf%27nS8vQ8RO1Q8t!sR&1;Q2Jg028nS8wQ1BO2S8xO1S8y!tD$xQ2PQ!s?$Q!~`$O4O2S8z!tR&yg029ZS8{!s{&zO3dg02:KS8|Q!&}r%2;lS8}g02=4S8~Q2T!zP=!s+%jQ8m!|Z%!wo,!y<+!#8`6!%ZE%!zV,!~l,cQ8ZQ8_O4O4S90!xC,TO2S91!tL7!~0+m!~01!tH8!%\t%O2S92!ty9!#9{$>p!$9F+!ts&S93Q!#3Z2!sa0p+02?!t&%4!zT%95!sF&7EO2S96Q!#4V$O4S97!~HB!#6^%S98Q!~15!#<5-=!#<5%!tv-9Q!~9,!}x&f0O2S9:Q!}a&!}V3_Q8WQ8YO4Q!#5-:!uX+BO2S9;O2S9<!tp&=Q8iQ!#4o$S9>!|f'AQ!|G+!%^u'2!%^u-2i2Y1!$7|$YQ!#A~&Q8>Q8?Q8AQ8@Q7E!#W2%7Df0O5!#ba$Q1~g02>;S9?Q1FQ7BQ1!&v;@!s%M{!#=M2!s$AS9@O1S9AO!#Nl$2Q9@!s=%BO2Q!s=%!$7J&!#cv$!{/$9O2S9Cf0!#dL'!#m&~!#m&Ig02>[!#Pj$p!#D;&O!u;&S9DQ!uH$!#_Z$9D!s1,!s<-?!sd,Pp!#7\$!sd&E!sN$S9FO2S9G!#P}-g02?L!s^,O!sc$!vY'!t'%!&YT&9BQ1DO3S9HO1!s9'E!sa$jQ9Bg02?mS9IQ!t;&O2Q9FO!&\e'g02@J!sB%Q5}g02A1g02A!%DH%!u?&e!#SH$9GQ1bQ9F!sn&g02B=g02BY!tv,Qp!#>A$!tv,S9JeQ9J!#U$,!#at12D<S9K!#_m&j!s+$k!#_v&WO2S9LO3Q7eO3!#`~'g02Dh!s-%EQ!uy%O2!#`C$9M!#`_0YO2!s71XO2S9N!s:&9L!sC1UO2S9O!tZ4cO3Q7d!%ff-Q7h!vi$!#bf$!u5+9L!tw1Q!t]3Z!t],!t+'9NO3!sK1VO2S9P!s:'!#cV%Q7cQ7m!tR8!#bw4!#aj72!s<86!#Si%4O2S9QO4f6!#cQ0!sC$6O2f6!#b@+S9R!s5/O4!#c>,!t+4!t<85O2!#5i$S!#c@0!#U9Y!#]zF!#c4&!#g$%9T!#_}G9TQ7|!#_m%!{5%U!#c<L!s=8g02F:!u<U9UQ7y!#y<+O6!tL,!us@!#d0-!uy%2!uy+VQ7xO3!uT'AO2S9WO3!t6$z!|m%F^!tJ'!sb'3OO1S9XO2O3Q9T!#a5+8!#dp}!tJ%nO2S9Y!w|IY!#h/Q!tk]9V!t`IV!#\S/O7S9Z!#il`x!wn+!#iW3@O2S9[O3Q9Y!#iW~!#iW%9[!uxI[!ux2!{#PxQ9VO3S9\Q7yg02GAS9]!s|$TQ9W!zD-!s$,!#`D@!#hD$!#h<$i2Z4__x4!s4$Zi2[4__x5!s4$[i2\4__x6!s4$\Q!#:d41`Q83Q1bf2!#<M'Hg02GdS9^!#<Q$!#@u'Q1Ff3f2!#A7'!#=8%f7O2f4!#=%+!#ar+6O2Q1af6!$4>,9_!#b;-!&$8$f4!#bT%S9!%+&%f4!#j'17O2f8!$~v/f8!sb%8!#c8'!tt&f6f7O2S9aQ1~f8!ty$O3!#j-7!#j@C!s+$Z!s+$[!s+$\f0Q9I!#>m+Sp!#L+$!#4'%b!va$p+0!#`Z$XQ9?Q!s;-!sT%f2f3fLp!$%Y'p+02?O<!xK$=!#E%/S!#?s&1~!#Bc/R!sC$!#B'/!u\%ei2]2H!$-A$]i2^2H!$0G$^i2_1!#e%$_!s+$!#eqei2`!$6b&!$8T$`!s+$!#f'YQ7Cg02HAQ7BO1!#db%!u}'!$/o&Q7CO3g02IfS9c!|J$CQ1B!$bH6!#N9;!s+%YQ8i!#R1%^!#N<8!#Pg1BO!#R10S9d!#R4+98Q8ZQ95!s?%e!#R4+UO2S9f!#Oh9`!#R+C!$0|+!#P/8!$wv$p!#fF$!tk0gQ!#SS2!#OO3@!sW+S9h!#Sj&nO2S9i!#TO%O4S9j!#Q~B!#Up$S9k!#Q~A>!#Q~4l!#Q~4!sY%!#R+$mO2!#R-995Q8kQ8cO4!#T`DC!u]-nQ8W!#TR%S9o!#R$&B!#R$+J!#R$'V!$ee-!#O0%!#ku2!t[&!#UA3!#TO6!v&&9!t]&!uM+9>O4S9p!#SZFQ!#iI5!s%/!&wy0!#iR;!s55!s/%mO1S9q!#Ra2r!s3/sO!#S%3t!s95uQ!#i|$9uO2O3S9vg02JBg02JnQ79!#if&y!#ia+!sk$!sQ$w!#id&4!sD-s!#j#+11!&zI$9x!s@$rO1S9!so$9xQ9y!sj%zO5S9{!#j:$!w]10!{{,!#[2=4S!#\V&!#Zo,Q2lQ!wl,!#b02!vq-!'3e$S9|O1S9}!v5+2S9~!#X|>S:0Q5}Q!#b8'9vO2S:1!#b8&Q!#b3$8oO2Q:1O3dQ!#a{&Q8vQ9v!#av-!#a^4!v+$O4O2S:!#;l%8yQ8{!s^%:2!#aY$KZ!{C$!t_%!tl$g02MBS:3Q!'^y%Q8=Q9x!{+$zO3O3S:4Q1WQ2ng02MgQ19g02NP!s-&nf0O1O4i2a2bs!|N$aQ4S!w/$}!#cf$OnS:5Q1?O2Q2PQ!s1$g02PWg02Q@!xj$:Q9wf0!wx'!#483!#3F<!#9+%!%',$!#3{&!}%,oO4S:6O4O5!~]%!uY$!}1$!sc%kO2S:7O3!~s0!sS$2VO4O!$'u$8Q8}Q8~Q:0O2S:8g02R0!$qU%U!&=z:p!%n5$!s9'!&=Z8p!%zX$!s9'!&=W64C!&=/-46!s40SO1S:9!&=39Q1^Q4SQ:4fn!#h:%31O1Q2HQ31Q:9O!#Xb$SXQ:!#B]$!'-O37v!~I-::!#D2$2~Q5xQ1^O1!se$U>!yF%9x!y@$g02V^Q1HQ::Q2}Q1^!$?'%::O2O5O5O:g02X=Q:8O1O;!$G,&2Y]Q4S!#ry$:;Q!$Fx42[9S:!';D$Q2ZO2S:=O2S:>!$Fc+!$oA$Z!#DG'2Z!$FR&!s{$?O3S:@dQ:@Q!#?3$2ZQ1!$F90:<!sX&4DO2!$F9$!s@+p+01F!t,$O2S:A!$FL+!$G/%1E!st5f0!sW&Q!sW/}Q1:Q:>O!$F^&4RO2S:B!$-^$1E!$-^$1E!$E,57O2S:C!$FT1:CO1S:D!$FT$:E!$C^B:CQ:D!wY'DO!$FT2\O4S:FQ:!tM-7V!$Dx-7X!$Dp$:G!$DpCVQ7X!$Dp&XO!$p}6:HQ:G!$F?5JO2S:I!$F?1:IO1S:J!tM&K!u_DIQ:J!u_'J!tM46O4S:LQ:K!$F?5KO2S:MO1S:N!$E2+:MO1O2S:O!$F<;OO2S:PO1S:Q!s]-P!s]%R!t00?O2S:!}q$T!sQ-!s7$UO2S:V!$3n~!$3n$!$3d~!#Wq0S:W!$3dQ5tQ!$3951\fnO2S:X!sU$!$39~!$39^:<Q:B!~V+>O3eQ:?f0!$;e%_!sR&:;!#3`/D!#3`'YO3eg02[WS:Zg02\?S:[!#5p%3S:\g02\k!#6$&!tH+:\Q:Y!$31$!#F59!#<2%eQ!#Kf'!#JS=4R!#AJ'!#J;&S:]!#AM$:6!#Gm&!#@q'!#Gm5!#F;9!$0j1!#E{1!s;-!%S?&S:!'T23S:!$xN3S:`!#E[%:`O2O3S:ag02^IQ:[!$0>,dO1S:b!#E@+!sn$!$0a,!#Ey,!tD$!sA,!s\+:b!$0\%:c!#EH5!vv&!#P80!vp%:>O2!#P@%Q9fQ!vk5!#E:2JQ!#D}+S:dO2S:e!#K|>!#D}/:aO2S:f!#D}19~O2Q:f!#D}2:a!#D}@!ua$!#D}$g!#D}-!s^$:g!su$!$#S%!#AZ%!#T>DcQ8W!#T>%!#He'UQ8]!#P:&:h!vb-kQ9:Q9hO!$1'/VO2S:i!t&7UQ96!#SqCFO!#SqE@p!$:y$!#Q|,Q!#U52!|A+D!|A'8n!#Uq&:j!$1xC!#W=%S:!#SVB?!#SV2!#G3A<p!$;}':l!#S`<hQ8^Q98O4!#V?DD!tK+S:mQ8k!#V4+:n!{+%CQ!zb+K!zb+W!#~b-!#~]%:ZQ:[Q4RQ2[O3Q:>f0O5Q!#?\$!#>P$!#=/-:NQ!#<b1:QQ:RQ:TQ!#;m~!#;mL!#:|+g02_5!#j7[3!#hcG!sS&!#<L+!#<>I!'{''1!'{'-!$s#+3!$w}/VQ!#<T~!#<TR!u3+!#H6%!u6+!s6&!u9,!sP0F!sP2!#h''!#E+'!#<k$G!#Jo%oQ1~Q2Z!s9$O2!%i#+!sJ%!sr$!$-2%DQ1B!%L_+Z!#Og>P!#OgFO!#OgAa!#OY/PO1S:p!s7,9m!&etA8;Q1a!xZ-2S:qO2S:rQ!'_Y8!~M$p+02Ep+01Lf2p!$J,&!%HH+H!#3o%Ap!#b;$S:sp!$H}&?!'_T'!w+&f3!#NW%~Q2Zf3!#kf%122i2b3Hpl!s3$bi2c3FRs!s3$ci2d2pl!{%$dS:t!w4,Y!w4?OO2S:u!w7ENO2S:v!w:<!v|/4DO1S:w!tA-!w0;7=!vn>C!vs'1K!$rw%L!vj+Ip+02G!vo&@p!#J>&xp!#7o&>!vo'!%6n%~Q2Z!%G~$!#6Q$!s+%b!s+$cp+01Hf0frf!{1$BO9!s>$_f0!$0<&!{7&!{s+!{<&!$~q%!w3C!v~>!vqG!vi,2!#A+,!$]s$!{,>7<!v{K!st%!w$8!vqD!$_M+!vvQn20!%JU$10211000!s'$pB!#Ih'BQ:=!#3e+E!#E3$!#Hx=!s+%!#A>1!#Dz%AO2!#AF&:iQ!#?L&:nO4S:yp!#<wC!#h#<!#Hy4!s58!#I&9!s8%2d!#Hl4z!s3/!$<ECS:|!#ID&|!#ID$}g02_Yg02`E!#H`21dQ!sx$!$RY51dQ!tH$!#gs,?O1S:~!#H5/!uP/9!'zP3S;0Q8QQ:~Q;0!tZ$;1O4S;2!#It%!w5'26!#][$a7S;3Q19Q:AQ:lO3S;4!#gd>!s832Q!'tl0!tZ35O2S;6!sx7JQ9!'lD-;7O2S;8!%R%1;9!#B|>!#J`0}O2S;:!#J`1:eO2Q;:!#J`3}!#J`@!vM$O4O2S;;!#J`/}O1Q;;!#h_$ad!{]$!#J_H98Q8k!#QX%!|F+UQ9!$J`4:k!#GC/:oO2S;<O2Q8l!#Jo0WO2S;=!t@7UQ9i!#JoC!$aR%O2S;>!#Gi7!#Jr%Ap!$J5&!#I@+!#L62!#Jr'P!#Jr'a!~O&!#JoD!#Mn$S;?!#JoA@!#JoQ=p!$Lq&S;@!#Jo;8lQ8\Q9k!#M@=!#Jo'E!#Jo+;AQ8^!#MM%O!#wN%Df0!zm&L!zm+X!#Jk37!}2%Q;4!#lF%:eQ8=Q:~Q19Q;!$>a$!s?+:7O3!{z-101Q;9g02cE!sf$dQ;5Q;7Q1k!~O$1!#8i%;5O!%V~&;7O2O9O4Q;4Q26Q5}Q26!+Eh&26Q!~Z%;<Q;@O3f0O3!%]/%!sA+!#[9-I!#[j&!w+/!%m2$!w^$!sg&!$$zR;?!{y$UO4Q!{5,UQ;>!|%4!yJ,^!{E5!tr%J!#],&;BO2Q:m!|A1ZO2S;C!st1[!|3?J!|3,D!zZ:!|3$Dp!$&a+!u,'!tD+YO2S;E!yr94Q!#]O'4Q9n!|@I\!zB&F!|@BC!|@L:xO2S;G!|4<:m!~R-U!#4y&!u[/XO2S;H!u[9!|O+H!tZ+Q9fQ9=!|L/G!{~%f1Q;6Q!#8X2!|f&O!|f+[!$%5-i2e3KovpB112ef1!{#<H!{#7!%u-$!{#%S;IQ79O!+,'$!$zw$!$]_%djS;J!%bh$S;K!sK&bf2f1!#Q<&S;LQ1b!sI%!tP'J!sG%S;M!sX$S;N!$95%;NQ1b!$9_$!$OJ'eG!sc%f!#Bz+001!uu$000i2f1mpB012fi2g1n!s1$g!tw&;L!ur$f!s+$gf!st$gS;O!~;$BO2S;PQ!s4&GO2S;Qf1O3S;RQ1bQ;PQ;QO2!#si%!sL%!vS/K!#Pz$;S!{m%T!tA$bf0!sQ0!vi%Bp!$pX%;U!sS%V!#5J%Uf0Q;Sg02fOS;WQ;S!#pP+6O!#r|-6Q!#rt$;X!%caCOQ6Q!#5;%6Q!#rt3bO4S;YQ;X!#tC5NO2S;Z!#qb1;ZO1S;[!#qb$;\!tMC;ZQ;[!#6b&[!#qb3:O4S;]Q;\!#s15PO2S;^!tM3^O1S;_!tM&`!tMD^Q;_!tM'_!tM4<O4S;aQ;`!#s15QO2S;bO1S;c!#r#+;bO!zf$d!#s1;UO2S;eO1S;f!s]-e!s]%gQ6@!%>+$;h!sD&7OO2S;i!%:5w!%8h2lQ7f!$Sr%!sB4dQ7n!sB+!$T4;!$RZ&!$TD;rO4f2!$RdN!#^QE!$GD$!$O@$!|r%j!$J<&?O2S;k!$J7~!$J7%;k!#`RG;k!$Nk:!tIVg02h!uk$!%3j+1Q2XO1O3S;lO2S;m!%4`/!vjE|Q;l!#b=,!$JwHS;!+@2'L!%v}%~Q2Z!#7W$oO3Q84!$HX&oQ6YO1S;pf2O2!$Jg$6YO!%3J4!$H&'S;q!#xO$b!#6D%b!xP$fLftO!%TN$!#x[~!#x[N6Q1bQ;S!#8G0s!#7e$r!#8e+!%/i$!uD'M!zn&sf0!#80-UQ;WQ;U!#6q5>O2S;t!$+61;tO1S;u!#8@%v!#5JCtQ;u!#5J&u!#8@3cO4S;wQ;v!tM6OO2S;x!#6q2xO1S;y!#6q%z!tMDxQ;y!tM'y!#6q3;O4S;{Q;z!#8@5QO2S;|!tM3|O1S;}!tM&~!tMD|Q;}!tM'}!tM4=O4S<0Q;~!#8@5RO2S<1O1S<2!#7a+<1O1O2S<3!#8@;VO2S<4O1S<5!s]-4!s]%6Q6@!%{^$<7!sD&62O2S<8!%KOz!#8F49PQ7o!#8F99OQ7g!#8FD!#8<64!s649QO4!#8N0f!sgBsO4f4!sU-4!$do~!$do29qO2S<9!#6<G<9!$_lQ!$^Q|3GO2S<:O3Q<9!#;@~!#;@%<:!v?I:!$^Q:!tIW!#:x$9\!tIH9\!#:x5!$^uP!s+$ZS<;Q1!$^N16Q1af3!#gf-!$^e-!$\^-f2!$]?14O2f5O2S<!&RQ%!$]B$!&p{$f5!%AT0;pQ1Ff4!sV%!&jX%<=!#<+8!$]<CS<>!%B$$Zp+02]p+02Xp+02YfQp!#jD&=p+02DO!%j2$!#<S~!#<SS!#<%$L!#<%$<?Q;UO2g02hU!#Y%UFQ;=!#Y%%!#Wu'UQ;D!#Y%<9f!#Y%4;sO!$,#:p!#aX&!#Vi$<@!#UD0]!s],!s+$!$YW'!#Y<7!'8l%O!$-:?Gp!$[W+!#V\3\!t>2!#Y6+n!#VO'<!u?<F!sz-!#YVE:!$^x&!#YS?F!#bmQ!&GO$O2S<A!s[%!#Y_7<@Q!#[q+U!#^W&!v%/[!v%;!ue+K!tc+Q;HQ;A!#Y\-JQ;6!#YC%R!#YC'^!#YC-!#@N+:S!#C7-:U!#C/$<B!$E^CSQ:U!$E^&U!#C/3dO4S<CQ<B!#C/5PO2S<D!#A`1<DO1S<E!#A`$<F!tMC<DQ<E!tM&<E!#Rz7<GQ<F!#C/5RO2S<H!tM3HO1S<I!tM&J!tMDHQ<I!tM'I!tM4>O4S<KQ<J!#C/5SO2S<LO1S<!&1^,<!&1^$<N!#C/;WO2S<OO1S<!&1j,<O!s]%Q!t00GO2S<RO1S<S!sQ-R!sQ%T!#CApp-0!s%/!#9x0!#CV7!%'\4i!%&V+c!#U$,!s/%mQ!%g]%<U!#|c$!#Ct1!#CrE!%%221!#Cr&!%&@09Rf6!#C[$!%&1/!sL+9S!%%|6!sg%r!%&e2!#V:b!#Ux$|O2S<VQ7|!#A}%<9!$y@N!#A%@V!#WD+!#W9+BO2S<W!#Bwag02i4S<X!sB7f8O6!#AGA[!$~qh!tN:9!tNDY!${e;!w,W9!$~\<eO2S<YO3Q9[!#G1b!uc::!ucC<!ucS!tNQ;!tNDW!x[;!sx:<O6!%#B-!#GMT!s+$[!s+$\i2h4__p!%i>$hi2i4__p!#X9$ii2j4__p!$]u$ji2k4__p!%$$$ki2l4__p!%$$$l!#5YD!#GX$Ff3f4!#H@,6Q;oO3Q1`f8Q1af!':I2f:Q1bf7!#Ht07!#Ht15O2f6O!%#5$f=Q1bf6!#Hi+f?Q9_O2fA!$~mC!$~yO!s+$h!s+$!,@T$j!s+$!,0i$lf0Q9!%zY%!#>F$2!s3+2^!s3/Y!s3/[O2!#Ga%dQ2Z!%#L$Yp!#I{&[!sc$!sD$fGfNfRp!#Iz&>p+02EfvO!#I]$!#J%~!#J%M!s-$e!s+4_!yF$eQ!#s>%IQ8tO!#t42Q;K!s=&af1f2O2S<Z!#t%%<[Q1af0f1O2S<\!sU'M!sU$S<]!#s{%<]Q1af2f3!#s{,iX!#s{>!td$7!s+$!&-t$BQ<!xY%7!s+$8Q;RQ1aQ;QQ;P!#ac+r!sR$a!#s&1<!%P&$<^!#ai,:sQ;W!s+$YQ;XQ!#pA$!#nx-;cQ!#nS1;fQ;gQ;hQ!#mss<;Q!#Po&!yw$\p+02Wp+02XfPp!$p~&<p+02C!#Po~!#PoXa!ve$T!wL+<^!wL%Q<A!#e|/<?Q;W!s+$wQ;vQ!#c:$!#aq-<2Q!#aL1<5Q<6Q<7Q!#`ls;nQ!#jH&c!~D&c!#jH$Mfu!#jH~!#jHXaQ;U!{-$p,5L_bc4!#4+&!#W3$\!#4@'Z!y[$Q9!yH$X!y^+Vp!%5N&Tp!%4k'Q2pp+01Up+01Tp!+8^1+01Pp!+K]1+01Lp!+K2'O<S<_p!%Q-&Op!%o30p!&mS1+02Hp!&rT1+02DQ<Ap!$LJ'p+02?g02j8S<`!+ry$!#6b$UO2S<aQ1!+jM+2RO1O1S<b!s;$!+J\/!tv$!+J<7S<cQ!&zy-^!$LO>T!$P]FS!$P]Ao!$P]/^!s40n!$HS=S<d!tx2!+%[9!wy$O!+%>1S<e!u^3!'tn/!xQ$!s[04S<f!t?3!'i;/p!$Sg&!sY/gQ!'ee&2^!'^rTS<hQ1!'KE+!z#$O!&B`%1N!'Uy%S<i!sK3M!sK+!'|T/S<j!sP3LO2Q!'8P$L!%{f&<k!#:v%!$NZ$KQ1FQ3P!tJ&O3S<l!sh0O!sh+!'@-&S<mO2S<nO2S<oO2S<pO2S<qO2S<rO2S<sO2S<tO2S<uO2S<vO2S<wO2Q<`!'8x+^O!'7C&30Q2!%Wf%O2S<xQ2!&8[$BQ5XQ1HO!zT$!s=/1F!vm$6JO2!s2+FO2!sO7Q3A!$F9&!%2k$2!s;02!,^P$!sa$BQ<x!yS&3!',>'^O3S<yQ!'2P3!s>$z!yD25U!yD,6<p!}j%!{S+!'?s/!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!}>0!s$=4S<{Q!'&K-^!&~/&S<|Q!&}_-^!$L>9!$P408!'E?81!to,;!}p1}!t0/2_Q5]O4S<~O2S=0O2S=1O2S=2O2S=3O2fSQ<`Q<yQ=3fO!s1$zQ=2fK!s1${Q=1fG!s1$|Q=0fC!s1$}Q<~f?f>!#Vx&O4O4Q<ae!sC$bQ<wp+01@!s4$cQ<vf{!s1$dQ<ufw!s1$eQ<tfs!s1$fQ<sfo!s1$gQ<rfk!s1$hQ<qfg!s1$iQ<pQ!#`h$!#_G$!#]~-<MQ!#]Y1<PQ<QQ<SQ!#\grQ!$~:~!$~:92!tC$M!}}$!#Qe$S=4!#Qh'=4!&3$Maf0!'en,!$cP&!s8%!#NI-!#Am$efzO!&2p~!&2pQ!xw$jQ<o!xw~!xw~Q!$oD/Q:W!$n&I:r!w`5dfv!w`~!w`YkQ<n!w`~!w`~!}B$2!w`+!&<bS!'_E%!%036cfr!wo~!woYlQ<mfW!#6L~!#6L~!#6L_!&JZ-1!#Aj$!&J_,=5!#6T+5!&BVRv!#6T-bf1!s8&!y%5ffm!y%~!y%T!#=U-!#=a/1!#N]'Q2sQ<!,4O$1`Q!#NN6!+r+$p!+R$1!#Q'N!+~/G!#O4<Q36!tq'!s<&!+`3<<!,:#L<_O1S=6!+`69!sD%7!+`99!sD%8!+`<K!#Og<Q3F!u'+!+R&:2!+EW6<!,:#?!#Og3Q3I!sY:!#O,0Q2N!uT&9!#d|$=9!'~+6=!&k3$Q=8!$2%2!sI,!'z_%=6!'nb3=7!#Nv$Q=9O!'h?2!tK%:!sb&:!+8Q3!s$1eQ1CQ!#Wn$^p+02RQ1DO4ep!$e^'p!'Um1!#5p~!#5pM!&QE6!#xF&!&ry'O4S=;!#EV~!%tP+S=<O7S==!#5{+=!$L<I=>Q!#h>'5sQ<\!#6$'<Z!#5y0!s+$WS=?!#dZ$dp+02!wp$OO!&x{$!#<5~!#<5M!y8~!y8a!x{E=<!x/,<!x/K@!t=&<\Q!#m0&!ww1A!ww%c!ww+N!ww~!ww~!ww~=@Q!vE'`!{C+M!vE~!vE~!vE~=>Q!~]'!vE$ap+02L!~]~!~]~!~]~!#GaW!#VmK1f!#Vm'S=B!#37+B!#G=Gaf0!sh$!%;/%f!#G,5!xJ%K!#M3~!#M3T!#7|~!#7|~!xHG|!#=_-C!x@,C!#8QH!#=W&b!#~I$!$sU$2!#=S6!xM-cp+02J!}q~!}qTp!+2,++0!'kP$!+8w-+01lp!+@f1+01h!y1~!y1&!'D-'eO1S=DO2!'D'+=!+7/%!'D''=DO2S=E!$Q[0!'D$/=D!'D$2!'C}/!sb0!sC$!$AiJ!xu'!zd%!$o61c!$AZ3m!&Ga%!$oh:iQ<U!$^HJ9Q!$]|2s!$]F[!$7M96!$<TCV!&=o~!&=o/!&?\%4O2S=F!$Z2G=F!$>An9T!$>A6xO3!&;P$=G!$>9w7O6Q!&uW/!v_W=G!v_$z!u=&=FO3S=H!vbIH!#[k22e!#[k/!$=W_h!s+$i!$<`6`f4Q:qO2Q!&<2,!&~y%f8Q!&~d&1aQ<<Q9a!~o%9a!~$$O!$]CS!s+$!$;R%f0!#{Q'2`O!$:{,]!$:n$[p!$,T&]!sI$fTp!%5q&@p+02GO!uv%!#8,p`i2m!&:>%7!%I0$m!s+$!#8E\1ep+01dp+01Hp+01GOl!sB$!$;7;!'DM%1!%::$f0!'DJ%!sJ%TOBi2n2Rx!s4$nOBi2o3sf!uK%oOB!'AB/9p!&%B&!%n8+!$>9%oi2p5R!'nz$212pi2q3Rfw!s3$qi2r3Rs!'P;$ri2s3SSP!tj$si2t3GOT!s3$t!$;l$!%Lc,121!$;j,_i2u2S!sR%u!sR'1!sR<v4FRhi!s4$v!t$+1!sT;w2WM!s2$w!sREx2MU!s2$x!sREy2MI!s2$y!sR=!'zC<7!&|t3!+?|%+024!+9$=g!#[w$p+023Q2[Q5LQ5Mp!#>q0Q58!+9=$1oQ2`Q5KQ5dQ5I!$_f-1`!+'x6ap!+Ia$!t-$1nQ5`Q2bQ5aQ5Jp+01mOOfc!+?3+l!$^@'8!$^@-ei2z3H!$Ir%zi2{4Hpf!'s5${!xJE|4Hpl!'Ik$|!wJC!s+$b!wpE}4Hpre!s4$}!sTE~2WF!s2$~!sRD302B!sR$30!uP+!sR<12EB!sR$1!sRE22E2!sR$2!sRC!s+$c!sxE33HFt!sy$3!sSE43FR!|B$34!uzE52F!{n$35!{nV1G!+Xd3Fp+01Ep+01D!{n:fv!{k+1CQ2[Q3S!sK%fk!s;%Bp+01Ap!&wE+fiO2Q3Wf~Q2`Q3TQ!,t|&!s|0s!s|%!|5+fo!|23fpfnO2O2f}Q3WQ2bQ3XQ3ef|OOQ2cQ2tO1!|+%f{!|%'1H!|%0!vR$!$D{$!$R^$4i362!w_&6i373!|9&37i383!{p&38!sR$di396prefi!sI%9i3:2!|v%3:i3;4jk37!s4$;i3<4jk1!yZ%<i3=3jk!t?$3=i3>3jk!sx$3>i3?4jk4!x:$3?i3@3pad!s3$@!-J0<i3A5K_padi3B6K_jk40i3C5K_jk8i3D!s/$3i3E!sB$12i3F!s0$37i3G4K_p1i3H8K_!u@%i3I4K_pli3J5K_plzi3K5K_pfxi3L4K_Ftn0112f0101<113A13B13C13D13E13F13G13H13I13J13K13LfL!tu$3!w2/i3M3Leb!uP$Mi3N3Hep!s3$Ni3O3Hl!vG%Oi3P3Hl!vp%!#:e$6i3Q6Ha8iff!s<$Qi3R3Ha!v]%Ri3S3Ha!wj%Si3T3Hn!s3%Ti3U3Ht!s}%Ui3V3H!$XM$3Vi3W2H!xw$3Wi3X4ALLW!s4$Xi3Y3Hr!tf%Yi3Z2Hr!s2$Zi3[4Hrzm!s4$[i3\3H!s3&\i3]2H!tB%]!u#$9i3^4Hlo!sa%^i3_3Hlo!s3$_i3`4ZERO!s4$`i3a3REL!s3$ai3b2L!#4M$bi3c2!tb&ci3d3BIG!s3$!y/$24i3e5ebuf!yK%ei3f5est!u-&fi3g4!s5$B013gi3h2!v{&hi3i2!vz&!#=R$5i3j2!vi&ji3k2!vN&ki3l2!vM&li3m1!vL%mi3n2!un&!%HN$Ui3o2!tG&oi3p1!tD%pi3q1a!s1$qi3r2!uu&ri3s3big!s3$si3t2ws!s2$ti3u1K!s1$ui3v2fc!s2$vi3w3x3!u$%wi3x3x26!s3$xi3y3x19!s3$yi3z3x1!s@%zi3{3x15!s3${i3|3x14!s3$|i3}3x1!vS%}i3~2x!}b%~i402!&^|$40i412!&_>$41i422!'I@$4!{+%fo").
Qed.

End FmtFp.
