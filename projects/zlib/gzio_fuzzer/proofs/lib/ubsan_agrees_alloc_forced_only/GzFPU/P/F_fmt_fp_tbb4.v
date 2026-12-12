(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/U/F_fmt_fp_tbb4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 4 of its 356 lines of code are new or changed and 6 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.SF Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFPU.P Require Import F_memset F_memcpy F_fwritex F_pad F_frexpl F_divtf3_main FmtFp_facts FmtFp_facts2 F_fmt_fp_lib F_fmt_fp_calls F_fmt_fp_pre F_fmt_fp_pre2 F_fmt_fp_pre3 F_fmt_fp_pre4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.P Require Import FmtFp_split FmtFp_splitR FmtFp_splitH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_fmt_fp_tbb4 () := KReplay.lz_vm "#$T4I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only5GzFPU1P<F_fmt_fp_pre4midK00!tS<4list!sF/!v'4Z00C;!top=!to+tbb45FmtFp4midw!wY>Z01C!vEi4GzFP3Lib3Arr6u32arr!t%s5Image5usegsC56Stdlib6ZArith6BinInt1Z3addC!zf@;bv_unsigned!v:@3!zHG1!xs25Logic2eq!y5>3nat00C!{%<lengthK!se@2!sEA!te93and00!vZ<2le!sB>t!x>o4Spec6Prelim4znthC!}e{lib4wval!xY@2!x49or!vL>3mul!sC=opp!sC=powC!wf8not!s\=sub!sC=lor!wft!#3K$5CHR_f!t~9iff!ta<4land!#5y<bool!{k>3orb!sC<4neg!v&>eqb!v&z8ALT_FORMC4!tK&5Lists4List9nth_err!wPl!#9r76K_jk12!ut<6to_nat!~}<!#;g&1!#5|@7Z_to_bv!x/=prod00!w/o1P<!w+$_splitH6ffp_H4!vk~e8K_prefix!t3~e4K_plK!vfA!#<vs4Exec3evt!#?M~!#?M%;!ub'ost!u>s6MState2MS!#?5sFrame3mkR!xk~e4K_F!}CE2C9!tQh6Common8PropExec7seg_romC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK!#G_~midK01!#Fy~!#Fy&finv!xG~e5K_pad!zSs2FP4frm0!wwA3Sem7reg_ge!}#t4Step8rw_cells!#4e<list02I!}KsCells4cell00K!t'~1!t'~05!#>?~6K_jk40!{B~e5K_jk8!|L~!|L$lz!t0~!t0$fx!#3p~!#3p%2Fp!|4B!z&~l02!xw~!xw%3!{4~!{4%37!t1r9F_fwritex5wfile!u8|lib2zb!#Dl~4K_p!#ZDtMem7mem_!#;kl!#B615munch!}5~!}5'3Wfp!u9zwmono!u9~!u9'8hi!#<\$!u>y3stk!z`r5F_pad7got_ssp!t'x9ssp_guar!#BBs7ZBridge7zr_word!#X%78eq_ind_r!#U@'9micromega;ZifyClasses7rew_!#XU>6of_nat!smB5mkrel!tX87iff_sym!t034Znat5Nat2Z7inj_iffK!#]\7eq01!t$3Peano2lt!s{>6inj_!sH@9is_nonneg!ut<>pow_po!sN'!#_M74True!#_O=:pow!sf+!vd4:ZM!vo,!s_$!y9$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKi!#^c>uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!#j_-!uO81!v6<8B!t\&C!x_@CZ!sT$Checker_soundK!#bP@1!sxA=!sx0C!y;<4find!#Tcy6v_addw!#`-@8bv_swrap!#5tzBinr64!#p8'_lit!t9{6zr_litK!~;M2!z?D5Psatz06!sOK2!tLN1!s{K4!|Y>3Pol!sp8!#45+3!sD@2!~UF8!~&E2!~&I!~tF3!spI5!spE7!#]FH4sext!#XxD5alu32K!sN@5Instr5aluop01!szFlow3!#`Dz6w!~_%!|}r8StepFast;sf_evt_stepK!$'ZC!#m?AD!#m?%_obligation_1!w3Hinstr0=K!xZItree02!sSO!x5<?!s<2>!sc$!sE+:fetch_wor!#9CB2!t0Z8is_ecallI!vFM!#aIA7DecodeC:d!s-$_any!yV|8sf_congTK!uuY>machine_result01I!snY=!sn'stat!#Dp>6modulo!#=e59SatDivModCZ_mod!#E>%!#FUB7div_mod!#yz<div!sC<=mod_pos_bou!#D+=:comparison!$5o-!sL>2K!#H-<!#VBs9LiaTuning9zify_done!#<3M3!#<3J5!sOK7!#;WE7!#9sD!#:>E4!#L675False!#{Yp2SF;SFW1_lemmas:swrap32_eq!#P:76!#Ql$!#6}M6!sRHmsize04!#3X{?sf_install_loa!$7$A6bv_!$7MC:bv_extract!$1q=N!#8tL6BvBase@le_bytes_to_wordI!#>kC4core00K!sOJ1!#A4H9bvmap_s!#rat!w]0load8_direc!t7}=sf_addr_ztobv!#B5y9b_addsex!u>}6!u>$1!t-|7sf_refl!v@z5v_xor!$78=xor!#H>H64!#H>M6!$%4zalu_xor!#5eM:!#9:E6!svN5!sRG;branch_cond03!~\I6bv_lts!#Cj~_cong!{2}<sf_!uo&pc!$@#=t!$=@<6ltb_lt!#8W@9bv_!#Wj$!#WfsSFModel;!#Xq%of_Z!#>{D6!#=P79False!#=S$!z@D3!v0Age!#D673and01".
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
  Proof using WBA0.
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
  Proof using WBA0.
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
  Proof using WBA0. intros p1 r big a z e2 PG. exact (WBA0 _ _ _ _ _ (provG_run _ _ _ _ _ _ PG)). Qed.
  Lemma CAR : forall p1 prefix pl r big a z e, prov_R p1 prefix pl r big a z e -> (0 <= a)%Z.
  Proof using CAR0.
    intros p1 prefix pl r big a z e (big0 & a0 & z0 & e2' & e0 & PG & He & HR).
    exact (CAR0 _ _ _ _ _ (provG_run _ _ _ _ _ _ PG) _ _ _ _ _ _ _ He HR).
  Qed.
  Lemma AZR : forall p1 prefix pl r big a z e zS, prov_R p1 prefix pl r big a z e ->
    fmt_fp_strip BIG_FUEL big a z = Some zS -> Z.lor t 32 <> CHR_f -> (zS <= a)%Z -> a = r.
  Proof using AZR0.
    intros p1 prefix pl r big a z e zS (big0 & a0 & z0 & e2' & e0 & PG & He & HR) HS Htf Hza.
    exact (AZR0 _ _ _ _ _ (provG_run _ _ _ _ _ _ PG) _ _ _ _ _ _ _ _ He HR HS Htf Hza).
  Qed.

  Lemma BLA : forall p1 r big a z e2, prov_G p1 r (big, a, z, e2) -> forall k, (0 <= k < a)%Z -> znth big k = 0%Z.
  Proof using BLA0. intros p1 r big a z e2 PG. exact (BLA0 _ _ _ _ _ (provG_run _ _ _ _ _ _ PG)). Qed.

  Lemma DNB : forall p1 r s, prov_F p1 r s -> dn_good p1 t r s.
  Proof using DNB0.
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
  Proof using Hfl Ht J256.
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
  Proof using .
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

  Hypothesis L_bc4 :
    forall m (x1 x5 x6 x7 x10 x13 x14 x15 x16 x19 x26 x31 : word) fc K
      (ws : list word) (big : list Z) (lo a r rp z zm e p2 t2 a8 palt l estr estrp : Z) (ebuf0 : list Z),
    midw K m fc 0%Z ->
    u32arr usegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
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
    evt usegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) x10 (Z_to_bv 64 (Z.lxor (K_pl K) 2147483647)) (Z_to_bv 64 l) x13 x14 x15 x16
               (Z_to_bv 64 estrp)
               (Z_to_bv 64 p2) x19 (Z_to_bv 64 402392) (Z_to_bv 64 (K_pl K)) (Z_to_bv 64 rp)
               (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) (Z_to_bv 64 (Z.land t2 18446744073709551583)) (Z_to_bv 64 (Z.lor p2 a8)) x26 (Z_to_bv 64 p2)
               (Z_to_bv 64 fl) (Z_to_bv 64 t2) (Z_to_bv 64 a8) x31)
          (K_Ft K) (Z_to_bv 64 0x2c728) fc None m (seg_rom usegs)).

  Lemma L_bb4 : forall m (x1 x5 x6 x7 x10 x14 x15 x16 x19 x26 x31 : word) fc K
      (ws : list word) (big : list Z) (lo a r rp z zm e p2 t2 a8 palt l1 l2 estr estrp : Z) (ebuf0 : list Z),
    midw K m fc 0%Z ->
    u32arr usegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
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
    evt usegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) x10 (Z_to_bv 64 2147483647) (Z_to_bv 64 l1) (Z_to_bv 64 l2) x14 x15 x16
               (Z_to_bv 64 estrp)
               (Z_to_bv 64 p2) x19 (Z_to_bv 64 402392) (Z_to_bv 64 e) (Z_to_bv 64 rp)
               (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) (Z_to_bv 64 (Z.land t2 18446744073709551583)) (Z_to_bv 64 (Z.lor p2 a8)) x26 (Z_to_bv 64 p2)
               (Z_to_bv 64 fl) (Z_to_bv 64 t2) (Z_to_bv 64 a8) x31)
          (K_Ft K) (Z_to_bv 64 0x2c718) fc None m (seg_rom usegs)).
  Proof using J256 L_bc4.
    ltac2:(KReplay.run1z (kr_t_F_fmt_fp_tbb4 ()) [] "#/$ep%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3p'4g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q!sP%<O1S1=O1S1>pB1!tC$?Q1:!s%C!sh%!t0$@O1S1Ag002]S1Bg004@S1CQ1:O1Q1Cg004`S1DO1Q1D!s%OCQ1DO1g005>S1EfBfOfCg006fS1FO4g007Dg008_S1GfPg00:;S1Hg00:XS1IQ19p,2spO2S1Jg00;BS1K!vZ5;`S1LQ16O1!s$02S1MfB!t3$<ES1Ng00<_S1Og00=>S1PQ1:fCO2g00=^S1QQ!s%~!s%~!s%~!s%~!s%3g00>=S1R!{h%SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]!xj2!s$FS1^!s/'_O1!s$~!s$FS1`!sKE!s$1S1aO3Q1NQ1OQ1PQ1DfCO2Q!s;%Dg00>\S1bg00?7S1cfDf0!{P$?SS1df0f?O2O2!sd$Dg00?oS1efFf1!sJ$ALfGf1O2O3!#3Q$i201ipB1120!~1$cf@f0!sd'Q1e!sT%Q1F!sW'!sR'bQ1cQ1FfEO2Q1cfEfD!tD%cfFfD!s/'BO2!sP,!s<&!uB$!s1&g00BmS1f!~L$8O1S1gO1S1hO2Q1dfHfE!u&$CKS1i!t`%fI!tY$!s3,!sa%L!s+'!s%%!#6j%jO1S1k!vt+3!uM'fIQ1HQ1Mg00CeS1l!sl$4O1S1mfJO2O2!w,$!u/+Q1efOf0O2S1n!tg$Q1n!tG'!s%;L!s+-!th+!tw22!u'12Q!u#%oO1S1pO1!s$V2O2!we/g00DBS1qg00D_S1r!u''!v=&s!u;-L!s?/tO1S1uO1S1vO1S1wO2S1xO1fH!w]&Q1x!x0%!xH'HO2S1y!sB&rQ!t$&LQ!sk%zO1S1{O2S1|!s]+!sS'!tO%!xc$}O1S1~!sH%dfPfM!xj$E<S20!zL,Sg00EUS21fN!sc$3!ul%!y'$O1!z`%Q!sW'g00F2S22fJ!sR$7O1S23!s|$FOS24O3O1Q1cfOfR!y0+SfR!{O-00!{O-JO2S25Q1c!su&5O1S26O2!sw$Gl!sg&K!z^-g00HES27p,2flQ26!tv'!t;'Kg00HcS28!sR%ICS29g00I`S2:g00J>S2;fNQ1FO2O1Q2:Q2;Q!st&g00J[!sv%2O1S2<O2!v-'Q1Fn010!s#$20000!|=+K!{]$H!sO'fOO2fL!{T%!u['K!wD%KQ!wr,25Q1dfJ!xG-8O1S2=O2S2>!#3p'!#4V&JO2Q1]O3!wK+Q22fRQ23O2Q!w9'b!t>'!tV&NO!~l$!x@%uO1S2?!y?+!u/$M!u/'JQ1K!|J-!|z2!z}%2@O1S2AO1S2B!|&/S2CfN!~:0!~4%Q1df0!zH&!sb%DO1S2EO2S2F!uT&>g00L;S2GQ1=g00LYS2Hf`O1g00N<S2If1O1O3g00N\S2J!sK%O>S2KQ1<Q1efNf!ze$!#6u-11k!}b$!}l'!z&$NQ1;g00OdS2L!#B=&Q1DO2S2MO1S2Ng00PDS2Op,2o0p,1w!x|$fSfTg00QfS2Pf^!te$SKS2Qf^O1f\fZfYfWQ1HfP!xa%fNO>Q2JQ2Mg00TlS2R!t:-p,2o1p,3retO4O2S2SO3Q1BQ1Ef0fmfaQ1FO4!xL0V!xLA!|k$cfRQ!xD3QQ1HQ2CfR!w[1S!w[$!wA,Q!w<$Q2Hf4O1Q!w2'Q!w,$Q!w$+R!w$3!v{72NQ!vY4WfXQ2Pf!|p$Qf2O1f`f^f]f[Q1HfTfSO2fPfRO>Q2S!xP$ULS2TQ1Gg00VeS2Up,2m0!w9$XTS2Vg00YnS2Wfo!tj$9Q1MO2S2Xp,2gpp,2tpfnfmflp,2sp!sI'HQ1MQ1lQ1mf_!u<%fk!sB'f!#8q,!s%kkO1S2YO1S2Z!#9>7!s$@S2[O1S2\O2S2]!tt%fUO2!s0&TO2fjfifh!s6&R!s@+YO2S2^fg!uO-2!#;K02!tt1!~?1!}L%_O1S2!#B,?S2aO2S2b!tD&Z!tN+]!s0'!w60\!w6%!s@&27fX!w972!s84!s%d2[!u<?!s$KS2c!u5/2fYfW!yV$fQ2^!s<%!{M$O2S2d!v#&X!v1+WO2feOOg00[HS2ef3O1!wd@!#@@4!s8+tO1S2f!ta%g!tp1h!s/'i!s<+2S2jfdg00\iS2kQ1:O1S2lfpg00]KS2mQ1GO1O7O3i222HH!~&$2i233EBR!s3$3i242MV!s2$4f_Q1CQ1=O1S2nQ!s%2!#Qj0g00^jQ11!u#&oQ1:O2Q1Eg00_VS2pf;f:f9f8f7f6f5f4f3f2f1f0O<p+01Efx!#5U4m!#5U@i!#5U$i!#5U3h!#5U%i!#5U0j!#5U:Q2pf?f>f=f<!tt3O<!#5p=i!#5pZnfoQ2PQ2p!tA7f3f2O<S2qO1Q2QQ2qO1fwfuftfrQ1HfkfjO2fgfi!#67%Q1bg00a9S2rp+01Hg00baS2sQ2p!uI9f3O<S2tO1!vQ$g00dCS2uf{!w%&0Q2oO1S2v!wQ,1IQ2o!v[%?O3O1S2w!s@$:g00e[S2xQ2eQ2pf@!vd9O<S2yO1f1O2Q2xp,1Ff!zf$z!vU1!t[%fES2{Q1G!uB$!#@$,2!s%1LQ15!{a%|!{w/}O2S2~g00gcS30g00hCS31g00i`S3!#4S'FO2S33O1S34Q30Q!sG$k=S35Q1_g00lZS36Q!v@&!sF$Q!sb'p,1wO2O1S37!s@5t!s@%8!s@'5Q1Yg00n=S39!su5dO1S3:!s7-bO1S3;!s}2g00o_S3<!sf$S3=O2O1!sI411AS3>!sI&?!sI6!y^$!sD$@!sg92cS3AO2O1g014IS3BQ3!{X$S3CO3!s$64Q1bQ!wnALQ!#DS13D!w3'14iQ!wF%E!vJ-Tg016FS3F!vJ+!tT'!t?62C!s`-]!}z$!s[3!tr=!#P?02DO1S3G!tz1H!t,-^g017hS3I!t29g019KS3J!t4%3Ap,3fl0p,2j1p,2j2p,4lbfwp,1Bg01:jS3K!~m$O1p,5junk0O9!#53,F!~x$!ws$LO2Q1cQ3LQ1f!#Gg$3M!#5@'!sT'3@!sL&@!#Nu0!sI/=O2Q1dQ3=Q!#Jv&!#6%%Q3?!#K}&!#9r1!#SL18!v=-!s$-S3NQ3!#LW0g01<IS3O!u:&P!tI&P!#R9%!s$9Q2TQ1GQ!#Cz'Q2VQ2W!xY&!#Ch,p+0!x=%Fp+01E!#Cq:w!s|%p+01DQ!#B%'m!#=4'lO2S3Qp+01Cp+01Bp+01A!sB&j!sL+qO2S3Rp+01@Q!#A+'rO2S3S!s3&uO2S3T!tO6tO!#A21pQ!#?52qfoO2O2f~Q3RQ!#?$'pO2S3U!s3&oO2S3Vf}OOf4Q2jf|Q2lp+01IQ!#=^,f2Q!#8H$JQ2sQ2y!#7~%Q2uf~!#7y$2vQ!#7W&Q!#7R'CfBfA!#7X4O<!#7O&!#7D4!|[,KQ2~!|/'4!|8-_Q36Q2p!t#7f7f6O<S3W!#5]-!#6C'!#62/Q39Q!sN1!#5}'!#5u2Q3<!sQ$S3X!#5M63>!sD&Y!#5k9!sD%Z!sD%!#5AFKQ!#4u&Q!#4k0Q3F!u'+!#4f;K!#4f5!s[4!t?4!#4:/Q3I!sY:!#40$K!#40@Q!#4'E!v3%[!#3]%[Q!#3{6Z!sD&Z!#3{<X!~X&X!#3{4YQ1HQ3NQ3[!#3A/Q3O!tK&\!sb&\!#3<@!{M$!}W$!{P>D!{R9!{PIL!{PB!|S8f7O<S3]!{PJ]!{PM]O1S3^!{P;!sD$_!{P;!sD$`!{PML!{P@]!{PBL!{P7]!{P@L!{P7]!{P=L!{Pf!v3$a!{2&a!{P8`!sD&`!{P=^!zl&^!{P5_!{P'a!{P5!tK$b!sb&b!{P>!#;d<L!#;d3Kp+01!v>$I!#;d:{!s|%p!#<L$]Q3RQ3Up!#<H0!#9x%nO2S3cQ3Tp!#<9$!#;L&vO2S3!#:R&yO2S3e!t76!uG&!#;L+t!#;L3ufs!tZ'CQ3T!#;O+tO2S3f!s3&s!sH%BOOf8Q2jp!#=E$lp+01M!#;R/0!~n&B!~n>GfFfE!~t5!~nIO!~nBE!#3u8O<S3g!~nJg!~nMgO1S3h!~n;!sD$i!~n;!sD$j!~nMO!~n@g!~nBO!~n7g!~n@O!~n7g!~n=O!~nf!v3$k!~P&k!~n8j!sD&j!~n=!#vc$Q3h!~n5i!~n'k!~n5!tK$l!sb&l!~n?!{A;H!{C9!{AIP!{AB!|D8f;O<S3m!{AJm!{AMmO1S3n!{A;!sD$o!{A;!sD$p!{AMP!{A@m!{ABP!{A7m!{A@P!{A7m!{A=P!{Af!v3$q!z{&q!{A8p!sD&p!{A=!#}=%3n!{A5o!{A'q!{A5!tK$r!sb&r!{A<!#;/<P!#;/3Op+01Np+01M!#;/9p+01@!t#%p!#;r$]Q3TQ3fp!#;n0Q3SQ3ep!#;U$!#;$&zO2S3s!s3&}O2S3t!#;$5|!u-'!#;$&x!#;$3y!#QD$p+01GQ3e!#;$+xO2S3u!s3&w!sH%FOOf<!#;$%E!#;$%Q!#;$2!~X7JfI!~\7O<S3v!~[GS!~[B!t+8f>O<S3w!~[Jw!~[MwO1S3x!~[;!sD$y!~[;!sD$z!~[MS!~[@w!~[BS!~[7w!~[@S!~[7w!~[=S!~[f!v3${!~=&{!~[8z!sD&z!~[=x!}w&x!~[5y!~['{!~[5!tK$|!sb&|!~[=!vC/T!zN?3v!z1Jv!z1MvO1S3}!z1;!sD$~!z1;vO1S40!z1MT!z1@v!z1BT!z17v!z1@T!z17v!z1=T!z1f!v3$1!yk%41!z1740!sD&0!z1=}!yM&}!z15~!z1&41!z15!tK$!sU$dQ42!z1:!#9d<T!#9d3Sp+01Rp+01Q!#9d=D!t#%p!#:O$]Q3eQ3up!#:K0Q3dQ3tp!#:/$!#9d&~O2S43!s3%p+01BO2S44!t39A!u4'!#9j&|!#9j3}!#OJ$p!#[V$t!#9j+|O2S45!s3&{!sH%JOOf@!#9j%I!#9j%U!#9j2!y`'V!#8vALfK!#:&6O<S46!}kI!sN1!}k@!sQ%!}h8!sA;2Q!sA-!}bGW!}b?2pfM!ui9O<S47!~#BW!~#6!s[4!t\4!~#4!sY9!~#%W!~#e47O1S48!}a&8!~#72Q!sL&9!sL&9!~/=<!sQ&:!}S&:!~75>!sI$!~<'8!~<4!sg%;!sg&;!~<;!vV/X!x4BN!x69O<S4<!x4BX!x47<!x4@X!x47<!x4=X!x4f<O1S4=!wf&=!x4;!sL$>!sL&>!x4@!sQ$?!wK&?!x48<!x4,=!x45!sg$@!sg&@!x48!#7H<X!#7H3!s=$Vp+01U!#7H=H!t#%p!#83$]Q3tQ45p!#8/0Q3sQ44p!#7k$b!#7;+CO2S4A!s6,FO2S4B!t69E!u7'!#7K%p!#]I$!#7N0p!#t&&@!tb'OQ44!#7T'!sZ$O2S4C!s6,@!sN%NOOfD!#7Z%M!#7Z%Y!#7Z:Z!{cBPfO!{g7O!{`C[!#|t6pfQ!sw9O<S4D!{}@[!{}7D!{}=[!{}fDO1S4!$S/$Q4E!{};!sL$F!sL&F!{}@!sQ$G!{<&G!{}8D!{},E!{}5!sg$!$O6$Q4H!{}9!vT/\!wL9R!wN9O<S4I!wL@\!wL7I!wL=\!wLfIO1S4J!v~&J!wL;!sL$K!sL&K!wL@!sQ$L!vc&L!wL8I!wL,J!wL5!sg$M!sg&M!wL6!#4I<\!#4I3[!}<$!}Z$!#4I=LO!#4I'XQ2]Q44Q4Cp!#500Q43Q4Bp!#4l$!#4I,GO2S4N!s6,JO2S4O!t69IO!#4I4E!#4I6Fp!#FQ&p+01SQ4B!#4I/EO2S4P!s6,DO2S4Qp+01ROOfH!#4L%Q!#4L%]!#4L:^!z~9TfS!{&7O!#<H@_!z{62pfU!su9O<S4R!{@=_!{@fRO1S4S!zr&S!{@;!sL$T!sL&T!{@@!sQ$U!zW&U!{@8R!{@,S!{@5!sg$V!sg&V!{@7!vo/`!vo9V!vq9O<S4!$$&=`!vofWO1S4X!vI&X!vo;!sL$Y!sL&Y!vo@!sQ$Z!v-&Z!vo8W!vo,X!vo5!sg$[!sg&[!vo4!#3/<`!#3/3_!{w$!|=$!#3/=PO!#3/'\Q2]Q4BQ4Pp!#3n0Q4AQ4Op!#3R$!#3/,KO2S4\!s6,NO2S4]!t69MO!#3/4I!#3/6!$:Y$!tb'WQ4O!#3//IO2S4^!s6,HO2S4!ua$VOOfL!#3/%U!#3/%a!#3/:b!zI9XfW!zM7O!#Gv=c!zFe2pfY!tI9O<S4`O1S4!$#=%4a!zc;!sL$b!sL&b!zc@!sQ$c!yz&c!zc8`!zc,!$#R4!sg%d!sg&d!zc5!v:+d!v:hZ!v<9O<S4eO1S4f!ul&f!v:;!sL$g!sL&g!v:@!sQ$!#vq%4h!v:8e!v:,f!v:5!sg$i!sg&i!v:2!}u=d!}u4c!ze$!{'$!}u>TO!}u+`!}u$OQ4!~R$!~\-Q4NQ4]p!~@%!}u-OO2S4j!s6,RO2S4k!t69QO!}u5M!}u7Np!#?d&p+01[Q4]!}u0MO2S4l!s6,LO2S4!t0$ZOOfP!}u&Y!}u&e!}u2!yl%f!ylh]f\f[!yr5O<S4nO1S4o!yF&o!yl;!sL$!#u<%4p!yl@!sQ$q!y'&q!yl8n!yl,o!yl5!sg$!#uI%4!#uI2!uS6^!uU9O<S4sO1S4t!u,&t!uS;!sL$u!sL&u!uS@!sQ$v!tj&v!uS8s!uS,t!uS5!sg$w!sg&w!uS0!|?=h!|?4g!y2$!yM$!|?>XO!|?+d!|?$]Q4!z&$!|~-Q4\Q4kp!|b%!|?-SO2S4x!s6,VO2S4y!t69UO!|?5Q!|?7Rp!#<t&p+01_Q4k!|?0QO2S4z!s6,P!sN%^OOfT!|<&]!|<&i!|<2!y&2`f_!y-7O<O1S4!#r,%4{!y#:2pfa!sh9O<S4|O1S4}!si&}!yD@!sQ$~!x[&~!yD8|!yD+2P!s4$!yI5|O1S5!$r3$Q50!yI1!u05b!u29O<S51O1S5!s\$cQ52!u0?!sQ%3!tB&3!u0751!u0/51!u06!sl%4!sl&4!u0-!{Q=l!{Q4!zZ$!xj$i!{Q>!$ij%p!|<%]Q4kQ4zp!|81Q4jQ4yp!{t%!{Q-WO2S55!s6,ZO2S56!t69YO!{Q5U!{Q7Vp!#:P&p+01cQ4y!{Q0UO2S57!s6,T!sN%bOOfX!{Q&a!{Q&m!{Q<!x_$dfc!xc7!{Q$5!#hL%58!x\?2pfe!sm9O<S59O1S5!#hC%5!#hC759!xy09!xy7!sl$!#hH%5!#hH-!t[6f!t]9O<S5!uK$!$YK%5=!t[8<!t[0<!t[7!sl$>!sl&>!t[+!zT<20!zT4op+01n!we$!zT>`!zT,l!zT$yQ5!yI$!{;-Q4xQ56p!zw%!zT-[O2S5?!s6,^O2S5@!t69]!zT6Y!zT7Zp!#8e&p+01gQ56!zT0YO2S5!#f#,X!sN%fOOf\!zT&e!zT%21!zT;!x2%hfg!x67!zT%B!wA&B!x/72pfi!se9O<S5C!xL0C!xL7CO1S5D!t1&D!xL,!t32j!t59O<S5E!t30E!t37EO1S5F!t3&F!t3&!yW=4!yW323p+0!wZ$21!yW>d!u2%S5G!zE&]Q56Q5Ap!zA1Q55Q5@p!y}%!yZ-_O2S5H!s6,bO2S5I!t99a!yZ6]!yZ7^p!#6n&p+01kQ5@!yZ0]O2S5J!s6,\O2S5Kp+01jOOf`!y]&i!y]&5!y]3!wh-lfk!wl7O<S5L!wh0L!wh62pfm!sh9!zB%!#c%%5!#c%&!$gv$=jS5N!#S=$28!s;'?FS5Og01@bS5P!xI$!sE%3!sE%BIS5QQ1G!s@2!#T-'28!w1$!$p\4LQ2fO1S5RO1S5S!$i{,5Tg01CeS5UfnO1O4!t6%EQS5V!sy+21!sy$!%<a4!$zc14O1S5W!$gk72S5XQ1M!#a@028g01FkS5Y!#V1&!xl&g01HHS5!$`A%!#Ut&S5[O4!ua/5Z!s^+p,6canary!sW1\O4O!#@P+!|A<8!|A47p+026!yL$!|A>hO!#6r&24!|>$@Q5Jp!}$1Q5?Q5Ip!|a%!|>-cO2S5]!s6,fO2S5^!t69e!|>6a!|>7bp!#8X&p+01oQ5I!|>0aO2S5_!s6,`O2S5`p+01nOOfd!|>&m!|>&9!|>0]Q!zl+:!#58$5OQ!zb-;!zH%!z]1;!z]2;Q5TQ5Ufq!z%&Q!y|+;Q!y77;Q5YQ!xe1;Q5ZQ!xG2!t[4<!t[7<!t[2<!t[&r!t[4<!t[8<!t[5<!t[3!yz=<!yz4;!vj$p+029!yz>l!yz,8!yz$IQ5_p!za1Q5HQ5^p!zE%!yz-gO2S5a!s6,jO2S5b!t69i!yz6e!yz7fp!#8{&p+023Q5^!yz0eO2S5c!s6,d!sN%2OOfh!yw%21!yw&=!#771!x21>!x27?!x22?!x2&u!x24?!x28?!x25?!x24!tD4@!tD2@!tD&v!tD4@!tD8@!tD5@!tD1!yN=@!yN4?!v<$!v_$!yN=20!yN,<!yN$^Q5cp!z51Q5]Q5bp!yq%!yN-kO2S5!xB-nO2S5e!yN9m!yN6i!yN7jp!#60&p+027Q5b!yN0iO2S5f!s6,h!sN%6OOfl!yN&5!yN&A!yN3!ws0B!ws2C!ws&y!ws4C!ws8C!ws5C!ws2!sU/D!t,&z!t,4D!t,8D!t,5D!t,/!xx=D!xx4C!uf$!v1$!xx>4!xx,@!xx$bQ5fp!y_1Q5aQ5ep!yC%!xx-oO2S5g!s6+22O2S5h!t691!xx6m!xx7np!#5-&p!#7w$e!xx0mO2S5i!s6,l!sN%:OOfp!xx&9!xx&E!#nF92F!w\&|!w\4G!w\8G!w\5G!w\0!si/H!si8H!si5H!si,!xE=!%%332!u8%!uV$!xE>8!xE,D!xE$eQ5ip!y+1Q5dQ5hp!xh%!xE,!%;x$!s3'6O2S5j!t395!xB521!xB6!s'%0!t_'?Q5h!xB/21O2S5k!s6,0!sN%>OOft!xB&=!xB&I!~<3!w='J!w=8K!w=5K!w=-!sQ/L!sQ5L!sQ'!wf=!$q532K!t\$!tz$!wf><!wf,H!wf$hQ5kp!xM1Q5gQ5!ut$D!wf07O2S5!#l=+2:O2S5m!t699!wi65!wi76p!~k'p!#5&$j!wi05!y&/4!sK%BOOfx!wf&!$qC%2M!}&;N!v}5O!v}'g01IgS5n!vN$O!%?'$cQ1FQ1J!#M3$1J!#TO%S5oeQ5oQ!sR$fw!sR/3A!sR%3A!sR&g01KGS5pQ1DQ28!s+$9!%ZG$p+02;!%ZY'<O2S5q!#]-&!%Z@3Q!%bL,f0O2S5rQ1cf!$Qh/S5si254paltpB0125Q5qQ28!tE$NQ1D!wl$!tS%!s_,!%[R7!#_9'!sR$1!sR<S5!#md%5t!tW/i265H!tU%1126!#Q~&!xx$!sN+3g01KeS5u!sC$!%[c%!xS&S5v!%[i$!s^$g01LLS5wQ5vO1S5xQ2EO3S5yg01LlS5z!sd$D!sm%O1Q5!$bs$DO1!s?$Og01MQ!#SP%5wf1!sI$f0O1!t-&Of1f0!t]$Mn!s1$2O3i271y!vc$7i281x!s1$8S5{Q5vQ5xg01NQS5|!sy$xO2Q1]Q2EQ!s7%2EO2S5}!%J-$ZO4S5~Q5yQ!u_5FO2S60Q!%l7'DQ5wQ60O1S61Q1hO3S62Q!uU?5{Q60Q61!tG&61O2Q1aQ1h!s7&1hO2S63!tX$22O4S64Q62!tX1:p+02HO2S65!tX35O1S66!tX&7!tXD5Q66!tX'6!tX+!tM'4O4S68Q67Q5ug01NkS69!tO$=!#wQ'2S6:!%sBU!s%~!s%~!s%~!s%aa!#Xk7!s$~!s$~!s$XS6!#k_&wQ6:O1S6<Q1~O2S6=!{j,69!{e$dg01OCQ6:Q6<!{b'<O2Q6;Q1~!}<'~O2O<p,4J256O4S6>Q6=g01OeS6?!~l,IO2S6@O1S6A!#6|%5wQ6@O1O2S6BQ!sQ+,2o!s9$CO1S6D!sQ-!s7$EO2S6F!sT0!|g$GO1S6H!sT-!s7$!tB$J!sT'!~i$MO2S6KO1S6L!sT-K!tU%MQ!u$/=O2S6NO1S6O!sQ-!s7$PO2S6QQ6?!v`&R!sG&6<O2S6Sg01PJS6T!%mE%2ZO1S6UO2S6VQ1dQ1FQ1sO2S6W!s]'!$?O%1F!%mz%!sS%X!%WF&!s+%S6Y!#=H&!sd$Zg01Q2S6[g01QNS6\!s`%f1O3pB0000i292HapB0129S6]Q6ZQ6[!tA'!t'/!sF$^Q!u#%23O2S6_Q!tl+23!tl2!sH%`!tl3a!t/&!tW%23!tW,!tQ'b!tQ1`!tQ3c!tQ&1{O2S6d!tQ,1{!tQ,|!tF3e!tF01{!tF5f!tF0!sh0!sF$g!tF'wO2S6h!tF-w!tF,x!tF3i!tF1w!tF5j!tF1x!tF3k!w9'!z%$l!w9-=!tF+2>!tF3m!w-1=!tF5n!tF0!sh0!sF$oQ!zZ,YO1S6pO2S6q!tN,6p!zO3!sH$r!tY3s!tY06p!tY5t!xa1r!tY3uQ3Bg01R2S6vO1Q1CQ6vO1g01R^S6w!&5t%1S<S6x!s3+ZS6yg01T>S6z!s;'TiS6{g01UHS6|Q6|g01UhS6}g01VHS6~Q!sQ&Q6{Q!sG$Q!sB%lS70!#Bb$WWS7!&7e$FO2S72g01X:S73Q!s<&!#D-&S74O4g01XaS75O7S76Q!t,9Q!t$$Q74Q73Q74O4Q75O7O7g01YA!sW,}O2S7!s;$cf0f2Q5|Q28g01ZUS78O2Q1N!s6%[5f0f2O2Q78O3dg01[a!t|%f1O3O4S79i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<!#Ix,!uR,:!s9$!#G6&!#HK,7;f0i2=7__arith!si$=i2>8__sat257!s8$>i2?!s8'8!s8$?i2@!s8'9!s8$@i2A!s8&60!s8$Ai2B!s8'1!s8$Bi2C!s8'2!s8$Ci2D!s8'3!s8$Di2E!s8'4!s8$Ei2F!s8'5!s8$Fi2G!s8'6!s8$Gi2H!s8'!u&%Hi2I!s8'!u&%Ii2J5cstr!s}%Ji2K!s5$!tF%Ki2L!s5$!tg%Li2M!s5$!u0%Mi2N!s5$!uQ%Ni2O4cstr!s4$Oi2P2J!s@%Pi2Q3LW!s3%Qi2R3LB!s3%Ri2S4Leb!s4%S!|Y$6!#K&/FO3Q!#HE$!#Fq$!#EP$6>Q6=Q6AQ6BQ6DQ6FQ6HQ6JQ6LQ6MQ6OQ6QQ6RQ6SQ6VQ6YQ6]Q6^Q6_Q6aQ6bQ6cQ6dQ6eQ6fQ6gQ6hQ6iQ6jQ6kQ6lQ6mQ6nQ6oQ6qQ6sQ6tQ!}r$Q!}m/Q!}h&Q!}c&Q6y!|#8!|>A2!|>$2!|>&Q76O7Q77Q7!yT%:!s+$;!s+$!{%/FO2Q7:O2S7<f!vW%=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!x'&i2T1bn0112T00020101p+01]O!yJ%Tp+028p+01\O6!uJ+p!#z4&c!s0$!$1J/5pQ1:g01\@Q!#WK-8O2S7=O2S7>Q1:!yI$:f0!sF%g01]^S7?Q1@Q1H!t@'29O2S7@O2S7AO2S7BO3!u%$T!t1$!z-$7!#M'&:!#Wr%!sj'f0Q1IQ19!tN,!ss$CO!#l4&7BO3i2U1z!sy$U!sy,8!sy;!sC$f0!sf-!sa'|!sS97p!#_n+S7DO2!ta&!u|%Eg01^ES7!vj%g01`0S7G!tP%!#Qg44O2S7H!#TH,Q5wQ7HO1S7I!#TC$7J!#P5B7HQ7I!#G@%7I!#SA+!#S6%YO4S7KQ7J!tM6EO2S7L!#Q\17LO1S7M!#Q\$7N!tMDLQ7M!tM'M!#Q\31O4S7OQ7N!#S'5GO2S7P!tM3PO1S7Q!tM&R!tMDPQ7Q!tM'Q!tM43O4S7SQ7R!#4Y&!#H<,HO2S7TO1S7U!~1&5wQ!s7%VO2S7W!#5%0!#II,LO2S7XO1S7Y!s`-X!#:n$Z!t30<O2S7[O1S7\!sQ-[!sQ%]!#5sq1!%|c&30Q6vg01aOS7^g01b;S7_!#?[$bdS7`!sM$UO2S7aQ!s?$Q!s:&TO2S7b!s:1QQ1!$dz$!s6&RO2S7cO3S7dO3O3S7eg01cMS7f!%'d$6vQ7^!si1!vn$gQ!tR'd9S7h!s1&b!sG$K!#>M'iQ7bO3S7j!sh1SO2S7kQ!tF%l!tF%mQ!tA%!#8a$O3O3!#CT,eCS7n!sg$!s+4!#9&%f3g01eaS7oQ1Df!~+$pO4f3!sF'!s221!sd3!sz9Q!su%3O2S7q!si1O4O4Q!#E++f?S7r!#:L8!#:cZg01fcS7s!vQ$LQ2AO1S7tO2S7u!#:{&!skAu!#Dh1Q2kQ6|O1Q!tx;!st@!tV%!v%$vg01gFS7wg01gmS7x!sG$!s+%4!sP&2_O2S7yO3Q7uO3!u#'!tPC!#>/\y!v2Iyg01hPS7zg01i7S7{!s<$!#Hq$sO2S7|Q11Q1zO1O3S7}!vZ5!tq^v!st&S7~!sVBvQ7zQ!tj&|Q19!v_+O7S80O8O8O8!#@c:i2V4__x1pB012Vi2W4__x2!s4$Wi2X4__x!#;\$XQ!#3i'!#jZ'2O2S81Q1cf!$Nq/S8!&GY&1Q1!&FA/2O2!|,$83!#j8,!s8%4Q1df3Q1|O2S85O2Q1bQ!s;'!#ll$!#Ot-!#O>,!&3\$W!s+$Xf0p+02Pp+02Sp+02OfGp!$6^&:O!#Hc$!#C1~!#C1KO2O2O6!#>~%5lO2S86Q!#>y$7Q!#>t$7Q!#=S$!#<2$!#:i-7UQ!#:A17YQ7ZQ7\Q!#9Ov!#HG2!#5=$1O2S87!#HL'!}ZQ!{:J!|`'S88!|c-80!{6=!{-%!zd&5r!&JL%!&R$+!z/$!u1$9Q1df1!#t4&8:!yi/!y]%Np!$%8$!t$$!yL~!yLU!#FK5Q86Q7!%3h&7DO3e!sM&7>!s5%g01iZS8;!sU$9g01jES8<g01jmS8=g01kYS8>Q5lO1Q8>Q7=O1S8?O3O3S8@g01lAQ5lQ7=!tP-8@Q7DQ1:eO3g01m_S8A!#|C1W!}@$!#|@3Rp+02Q!}a%!#|@<!#IR%S8B!~%$Q2]Q7CQ7=!wb+Mp!#}i$!$j[+2=O2S8Cp+02K!#|P/>O2S8D!s6,AO2S8E!tF9!%[f%S8F!#|S/<!#|S%S8G!#|V/!t^$;!s@%Hp+02JQ8C!#|Y/<O2S8I!s6,;O2S8!$#7$OOp!&+z$jp!#~w$lp+02T!#|b&g01oDS8K!w{$f!&0\,!&C\7!&Sp9!&HP&S8L!#kf38M!s95Ng01ogS8OQ1@Q8NO2O3S8Pg020ZQ8=Q8KQ2oQ2EQ8OQ2oQ1fQ!sk$2O3!sA&1fQ2AO1!sF-L!sF0!sa+2EO2O3O4S8QQ1mQ2Vg021FS8R!ys$!s+?g0223!&E_$8SQ2J!#Hl%IO2Q8SO4!s8,MO2S8T!s;2PO2S8U!sv'!sf&Q8F!sd&!sQ+,2gpO2S8V!tO1!t?-K!sY&S8W!sl&2]O2S8X!t'4C!sP+Y!t0-+02SO2S8Z!u_7!sb'5j!uM0Q8BO2S8[!t14H!u63+02RO2S8\!s~98D!tb+]!s9&7!|N$^!sP4IO2S8_!sS&`!#FN%2l!wk=!vB-L!t4+a!vv+s!vv$b!t64G!wI5t!sQ$c!u992b!t'+d!u9'BO2!sM4d!sM+e!t',Q2XO2S8f!t%1Y!u0,OO2S8g!uI6J!su+h!w3/QO2S8i!w3:E!sZ+j!sX,NO2S8k!sR4JO2S8l!v$&!s$%!#3,%!#4^$!&g/,!&Ne/8m!#3L7O7Q5|Q1;Q1AO1S8n!t5$AQ8!{n$o!#fu$8ng022`S8pQ1GQ2!z1$oO3d!#gI&23bS8qO2S8rQ!#gL%24BS8sQ8PO1Q8q!sR&1;Q2Lg025BS8tQ1DO2S8uO1S8vQ2JQ8uQ2RQ!s?$Q!~S$O4O2S8w!tR&vg025nS8x!s{&wO3dg026_S8yQ1:!~W%8AS8zg029IS8{Q2V!zC=!s+%hQ8k!|M%!wb,!y/+!#8N6!%YC%!zI,!~_,aQ8XQ8]O4O4S8|!x6,TO2S8}!tL7!}{+l!}{1!tH8!%[r%O2S8~!ty9!#9i$>p!$9#+!ts&S90Q!#3M2!sa0p+0!&R2$S91!zG%92!sF&7CO2S93Q!#4I$O4S9!~;C!#6Q%S95Q!}|5!#;{-=!#;{%!tv-6Q!~+,!}k&f0O2S97Q!}T&!}I3]Q8UQ8WO4Q!#4y:!uX+BO2S98O2S99!tp&:Q8gQ!#4b$S9;!|Y'AQ!|:%!%]s%2!%]s-2i2Y1!$7]$YQ!#Ag&Q8<Q8=Q8?Q8>Q7C!#Vs%7Bf0O5!#bJ$Q21g02:PS9<Q1HQ7@Q1!&s|@!s%M}!#=;2!s$AS9=O1S9>O!#NU$2Q9=!s=%?O2Q!s=%!#_;$D!#c_%!{&$9O2S9@f0!#d5+!#lc~!#lcHg02;0!#PS$p!#C|&O!u;&S9AQ!uH$!#_C$9A!s1,!s<-<!sd,Pp!#7J$!sd&B!sN$S9!{c$D!#Pf-g02;a!s^,O!sc$!vY'!t'$!&Wm'9?Q1FO3S9EO1!s9'B!sa$lQ9?g02<BS9FQ!t;&O2Q9CO!&Zy'g02<_!sB%Q5|g02=Fg02=l!#{V'9?O2e!#S1$9DQ1dQ9C!sn&g02>Rg02>n!tv,Qp!#>/$!tv,S9GeQ9G!#Ti,!#a]12@RS9H!#_V&h!s+$i!#__&YO2S9IO3Q7cO3!#`g'g02A>!s-&g!uy%O2!#`+$9J!#`H0[O2!s71ZO2S9K!s:&9I!sC1WO2S9L!tZ4aO3Q7b!%ed-Q7f!vi$!#bO$!u5+9I!tw1Q!t]3\!t],!t+'9KO3!sK1XO2S9M!s:'!#c?%Q7aQ7k!tR8!#b`4!#aS72!s<86!#SR%4O2S9NO4f6!#c:0!sC$6O2f6!#b%+S9O!s5/O4!#c#,!t+4!t<85O2!#5d$P!#c%0!#TzY!#]cF!#bu&!#fi%9Q!#_fG9QQ7z!#_V%!{5%R!#b}K!s=9g02BP!u<U9RQ7w!#xu+O6!#`o+!us@!#cq-!uy%2!uy+SQ7vO!$'w&!#4@$TO3!t6$x!|m%C4!tJ'!sb+LQ!$p?$S9UO2O3Q9Q!#`{+8!#d^}!tO%pO2S9V!x%IV!#guR!tk\9S!t`IS!#\A/O7S9W!#iZ`v!ws+!#iE3BO2S9XO3Q9V!#iE~!#iE%9X!uxIX!ux2!{+PvQ9SO3S9YQ7wg02CWS9Z!s|$QQ9T!zD-!s$,!#`2@!#h2$!#h&$i2Z4__x4!s4$Zi2[4__x5!s4$[i2\4__x6!s4$\Q!#:i41bQ81Q1df2!#<R'Eg02D:S9[!#<V$!#@z'Q1Hf3f2!#A<'!#==%f7O2f4!#=-+!#a`+6O2Q1cf6!$3|,9\!#b%-!%8Q$f4!#bB%S9]!#iq%4!#iq17O2f!%te0f8!sb%8!#b~'!tt&f6f7O2S9^Q21f8!ty$O3!#it7!#j-C!s+$Z!s+$[!s+$\f0Q9F!#>r+Sp!#L+$!#40%_!va$p+02Up+02XQ9<Q!s;-!sT%f2f3fLp!$%G'p+02?O<!xK$=!#E-/S!#?x&21!#Bh/R!sC$!#B0/!u\%ei2]2H!$-#$]i2^2H!$0,$^i2_1!#do$_!s+$!#e_ei2`!$6H&!zc%`!s+$!#eqYQ7Ag02DWQ7@O1!#dP%!u}'!$/U&Q7AO3g02F=S9`!|J$@Q1D!$b%6!#N9;!s+%WQ8g!#R1%\!#N<8!#Pg1BO!#R10S9a!#R4+95Q8XQ9!#>S%b!#R4+UO2S9c!#Oh9^!#R+CE!tC,!#P/7!$fy$p!#f4$!tk0dQ!#SS2!#OO3@!sW+S9e!#Sj&mO2S9f!#TO%O4S9g!#Q~B!#Up$S9h!#Q~A>!#Q~4i!#Q~4!sY%!#R+$jO2!#R-992Q8iQ8aO4!#T`DC!u]-kQ8U!#TR%S9l!#R$&B!#R$%J!#R$%V!$eF-!#O0%!#k^2!tV&!#U<3!#TJ6!u}&9!w7&!uH+9;O4S9m!#SUAQ!#i25!s%/!&v50!#i;;!s55!s/%oO1S9n!#R\2o!s3/!'H&3S9q!s95rQ!#ie$9rO2O3S9sg02FYg02GEQ78!#iO&{!#iJ+!sk$!sQ$t!#iM&6!sD-p!#ih+11!&x]$9u!s@$!u%$vQ8OQ9uQ9v!sj%wO5S9x!#i{$!y$1|!{q,!#[$=4Q!#\L&!#Ze,Q2lQ!wg,!#aq2!vq-!'1j$S9yO1S9z!v5+2S9{!xC8O7S9|Q5|Q!#b%'9sO2S9}!#b%&Q!#a|$8mO2Q9}O3dQ!#al&Q8sQ9s!#ag-!#aO4!v#$O4O2S9~!#aO&Q8x!s^%9~!#aJ$H1!{9$!t_%!tl$g02IZS:0Q!'\X%Q8;Q9u!zz$wO3O3S:1Q1YQ2ng02J?Q19g02Jh!s-%KFf0O1O4i2a2bs!|D$aQ4Q!w&$z!#cW$LFS:2Q1?O2Q2RQ!s1$g02Log02MX!xe$:Q9tf0!ws'!#4%3!#37<!#8u%!%&H$!#3l&!|w,lO4S:3O4O5!~N%!uY$Q8!$r>'mO2S:4O3!~d'!sN$2VO4O!$'O$8Q8zQ8{Q9|O2S:5g02NH!$q#%U!&<i:p!%m-$!s9'!&<I8p!%yL$!s9'!&<F64A!&;v-44!s40QO1S:6!&;z9Q1`Q4QQ:1fn!#g~%31O1Q2JQ31Q:!'NH%2P1Q:!$,<$!'+Y37t!~?-:7!#Cv$2~Q5wQ1`O1!se$QX!yA%9u!y;$g02S9Q1JQ:7Q2}Q1`!$>]%:7O2O5O5O:g02TYQ:5O1O;!$FW&2V:Q4Q!#rX$:8Q!$FJ42WWS:9p!%|B$\O2S::O2S:;!$F=+!$nk$\!#D3'2\!$F+&!s{$<O3S:=dQ:=Q!#>w$!#G/%!#~F,:9!sX&4BO2!$Ek$!s@+p+01F!t,$O2S:>!#`o+!$Fa%1E!st5f0!sW&Q!sW/|Q1:Q:;O!$F8&4PO2S:?!$-8$1E!$-8$1E!$D_57O2S:@!$F-1:@O1S:A!$F-$:B!$C8B:@Q:A!wY'AO!$F-2\O4S:CQ:B!tM,7T!$DR-7V!$DJ$:D!$DJCTQ7V!$DJ&VO!$pO6:EQ:D!$Eq5JO2S:F!$Eq1:FO1S:G!tM&H!u_DFQ:G!u_'G!tM46O4S:IQ:H!$Eq5KO2S:JO1S:K!$Dd+:JO1O2S:L!$En;OO2S:MO1S:N!s]-M!s]%O!t00?O2S:PO1S:Q!sQ-!s7$RO2S:S!$3H~!$3H$!$3>~!#W]0S:T!$3>Q5sQ!$2k51\fnO2S:U!sU$!$2k~!$2k^:9Q:?!~V+;O3eQ:<f0!$;?%_!sR&:8!#3`/D!#3`'VO3eg02X5S:Wg02X]S:X!#5p%3S:Yg02YI!#6$&!tH+:YQ:V!$2c$!#E~9!#<,%bQ!#KR'!#J?=4P!#A@'!#J#&S:Z!#AC$:3!#GY&!#@g$!#GY3!#F+9!$0D1!#El1!s;-!%RI&S:!'OU3S:\!s95]!#EL%:]O2O3S:^g02ZhQ:X!$/p,fO1S:_!#E1+!sn$!$0;,!#Ej,!tD$!sA,!s\+:_!$06%:`!#E96!vq%!#Ow0!vk%:;O2!#P#%Q9cQ!vf5!#E'2LQ!#Dn+S:aO2S:b!w08!$#y$!#Dn':^O2S:c!#Dn19{O2Q:c!#Dn2:^!#Dn@!u\$O4O2S:d!#Dn-!s^$:d!su$!$#5%!#AP%!#SxDaQ8U!#Sx%!#HQ'SQ8[!#Ot&:e!v]-hQ97Q9!$,@,!#Bn$2S:f!t&7SQ93!#SSCFO!#SSE@p!$:I$!#Q^,Q9!$/a94B!|7'8l!#US&:g!$1MC!#Vw%S:!#S8B?!#S82!#F|A<p!$;M':i!#SB<eQ8\Q95O4!#UyDD!tK+S:jQ8i!#Un+:k!{#%CQ!z]%K!z]&W!#~D-!#~?%:WQ:XQ4PQ2]O3Q:;f0O5Q!#?M$!#>A$!#<x-:KQ!#<S1:NQ:OQ:QQ!#;^~!#;^L!#:m+g02[T!#il[2!#h@G!sS&!#<=+!#</I!'xN'1!'xN-!$rB+3!$w@/VQ!#<E~!#<ER!u3+!#H#%!u6+!s6&!u9,!sP0F!sP2!$u?+!#Du&!#<\$G!#J`%lQ21Q2\!s9$O2!%h/+!sJ%!$q'$pQ1DQ1FQ1D!%AY+Z!#OX>P!#OXFO!#OXA_!#OJ/NO1S:m!s7,9j!&dTA89Q1c!xZ-2S:nO2S:oQ!']O8!~H$p+02Ep+01Lf2p!$IP&!%G^+!#hF&Ap!#ap$S:pp!$HH&?!']J'!w+&f3!#NH$!v~$f3!#kC%122i2b3Hpl!s3$bi2c3FRs!s3$ci2d2pl!{%$dS:q!w4,Y!w4?OO2S:r!w7ENO2S:s!w:<!v|/4BO1S:t!tA-!w0;7<!vn>C!vs'1K!$r:%L!vj+Ip+02G!vo&@p!#J/&up!#7j&>!vo'!#R4%1Q2\!%GA$!#6Q$!s+%b!s+$cp+01Hf0frfZp+01BO9!s>$_f0!$/v&!{7&!{s+!{<&!$~4%!w3C!v~>!vqG!vi,2!#@z,!$]>$!{,>7;!v{K!st%!w$8!vqD!$^p+!vvQn20!%Ip$10211000!s'$pB!#IY'DQ::!#3e+!&\>$!#Hi>!s+%!#A91!#Dp%>O2!#AA&:fQ!#?G&:kO4S:vp!#<r>!#ga<!#Hj4!s58!#Hs9!'no1:w!s3/xO1!s$AS:y!#I'&y!#I'$zg02\8g02\d!#HG21fQ!sx$!$Qr51fQ!tH$!#gK,AO1S:{!#Gt/!uF/9U!tZ5|Q8OQ:{Q:|!tZ%}O4S:~!#I[%!v~'28!#]=$]VS;0Q19Q:>Q:iO3S;1!#g<>1!#k21!s8%zO1!s$=S;2O2S;3!s}7LQ9y!sP/4O2S;5!%Q:1;6!xy8!#JL2zO2S;7!#JL1:bO2Q;7!#JL3z!#JLA~!#JL&;8!#JL/zO1Q;!%4,$2^C!{N$!#JKH95Q8i!#H%%}!#G`,~!#G/'!sh':h!#G//:lO2S;9O2Q8j!#J[0WO2S;!#H`99f!#J[CG!#J[&S;;!#GU7!#J^%Ap!$I[&!#I++!#Kz2!#J^'N!#J^'_!~@&!#J[D!#MZ$S;<!#J[A@!#J[Q=p!$L?&S;=!#J[;8jQ8ZQ9h!#M+=!#J['E!#J[+;>Q8\!#M9%O!#vt%D!$fa$L!zh&X!#JW37!},%Q;1!#kv%:bQ8;Q:{!s2$}O3O3!s?,:4O3!{p-101Q;6g02_e!sf$aQ;2Q;4Q1m!~J$}!#8U%;2O2!s1'4O2O9O4Q;1Q28Q5|Q!%,p$!{m&!~U%;9Q;=O3f0O3!%\6%!sA+!#Zn-I!#[G&!w#/!%l&$!wY$!sg&!$$CR;<!{t$SO4Q!{0,SQ;;!{|4!yE,\!{@5!tr%J!#\b&;?O2Q:!|<2ZO2S;@!st1Y!|-?J!|-,A!zU:!|-$Dp!$&&+!u,'!tD+YO2S;B!ym94O!#]+'1Q9k!|;IZ!z=&C!|;BC!|;L:uO2S;D!|/<:j!~M-S!#4t&!u[/XO2S;E!u[9!|J+H!tZ+Q9cQ9:!|G/G!{~%f1Q;3Q!#8N2p!$kn$!|a$[!$$V-i2e3KovpB112ef1!zz<H!zz7!%sy$!zz%S;FQ78O!+&`$!$z%$!$\{%aKS;G!%aj$S;H!sK&df2f1!#P{&S;IQ1d!sI%!tP'G!sG%S;J!sX$S;K!$8Q%;KQ1d!$8{$!$Nk'ah!sc%f!#Ba+001!up$000i2f1mpB012fi2g1n!s1$g!tw&;I!ur$f!s+$gf0g02bHS;L!~6$?O2S;MQ!s4&DO2S;Nf1O3S;OQ1dQ;MQ;NO2!#sA%!sL%!vS/K!#Pa$;P!{h%Q!tA$df0!sQ0!vi%!%rE$O2S;R!sS%S!#5E%Uf0Q;Pg02c0S;TQ;P!#p$+6N!#rT-6P!#rL$;U!%bcCNQ6P!#56%6P!#rL3bO4S;VQ;U!#ss5NO2S;W!#q:1;WO1S;X!#q:$;Y!tMC;WQ;X!#6]&X!#q:3:O4S;ZQ;Y!#ra5PO2S;[!tM3[O1S;\!tM&]!tMD[Q;\!tM'\!tM4<O4S;^Q;]!#ra5QO2S;_O1S;`!#qW+;_O!zf$a!#ra;UO2S;bO1S;c!s]-b!s]%dQ6?!%=6$;e!sD&7MO2S;f!%9?w!%7r2jQ7d!$S;%!sB4bQ7l!sB+!$SU;!$Q{&!$Se;pO4f2!$R,O!#^8D!$F`$!$Na$!|r%g!$IX&!|S$h!$IS~!$IS%;h!#`9G;h!$N/:!tIVg02dT!tQ$!%2t'1Q2ZO1O3S;iO2S;j!%3j/!vjEzQ;i!#a|,!$J;HS;k!yf&!|g$f0!#Zr%!{8$lO3Q8!$HX'qQ6XO1S;mf2O2!$J'$6!&Os$!$GF9S;n!#x#$b!#6D%b!xP$fLftO!%SP$!#x3~!#x3N6Q1dQ;P!#8G0p!#7e$o!#8e+S!vF$d!uD&M!zn&pf0!#80-RQ;TQ;R!#6q5>O2S;q!$'f1;qO1S;r!#8@%s!#5JCqQ;r!#5J&r!#8@3cO4S;tQ;s!tM6OO2S;u!#6q2uO1S;v!#6q%w!tMDuQ;v!tM'v!#6q3;O4S;xQ;w!#8@5QO2S;y!tM3yO1S;z!tM&{!tMDyQ;z!tM'z!tM4=O4S;|Q;{!#8@5RO2S;}O1S;~!#7a,}O1O2S<0!#8@;VO2S<1O1S<2!s],<1!s]%3Q6?!%z`$<4!sD&6!s?$5!%JYz!#8F49MQ7m!#8F99LQ7e!#8FD!#8<64!s649NO4!#8N0f!sgBqO4f4!sU-4!$d8~!$d829nO2S<6!#6<G<6!$_0Q!$]m|3GO2S<7O3Q<6!#;@~!#;@%<7!v?I7!$]m;!tIV!#:x$9Y!tIH9Y!#:x5!$^9P!s+$ZS<!%\T$!$]j-4Q1cf3!#gM-!$^%-!$[z-f2!$\[14O2f5O2S<9O!$\^,5!#;`$5!%@^0;mQ1Hf4!sV%!&j'%<:!#<+8!$\XCS<;!#YO$Zp+02]p+02Xp+02YfQp!#j'&=p+02DO!%i4$!#<S~!#<SS!#<%$L!#<%$<<Q;RO2g02e7!#X|UCQ;:!#X|%!#Wp'SQ;A!#X|<9c!#X|4;p!#T9$!#TW9G!#TW'S<=!#U?0]!s],!s+$!$Xs'!#Y77!'7=%O!$,t?Gp!$Zs+!#VW3\!t>2!#Y1+!%-w'99!u?<F!sz-!#YQE:!#da%!#YN@F!#bcQ!&FG$O2S<!&l%$!#YZ8<=Q!#[l+S!#^R&!v%/[!v%;!ue+K!tc+Q;EQ;>!#YW-JQ;3p+02R!#Y>%^!#Y>-!#@I+:P!#C2-:R!#C&$<?!$E1CPQ:R!$E1&R!#C&3dO4S<@Q<?!#C&5PO2S<A!#A[1<AO1S<B!#A[$<C!tMC<AQ<B!tM&<B!#Ru7<DQ<C!#C&5RO2S<E!tM3EO1S<F!tM&G!tMDEQ<F!tM'F!tM4>O4S<HQ<G!#C&5SO2S<IO1S<J!#BK,I!#BK$K!#C&;WO2S<LO1S<M!s]-L!s]%N!t00GO2S<OO1S<P!sQ-O!sQ%!%0#qp-0!s%/!#9s0!#CQ7!%&x4g!%%r+a!#T{,!s/%kQ!%fb%<R!#|E$!#Co1!#CmE!%$N21!#Cm&!%%\09Of6!#CV$!%%M/!sL+9P!%%@6!sg%p!%&%2!#V5b!#Us$|O2S<!$yf$xQ!#CJ$!$xWN!#@|?S!#W?+!#W4+DO2S<T!#Brag02eVS<U!sB7f8O!&+iA9X!$~0h!tN:9!tNDV!#D5:!w,X6!#G+;5RO2S<VO3Q9X!#G+b!uc::!ucC<!ucT!tNP;!tNDT!x[;!sx:<O6!$~Y-!#GHT!s+$[!s+$\i2h4__p!%hC$hi2i4__p!#X4$ii2j4__p!$]H$ji2k4__p!%#?$ki2l4__p!%#?$l!#5YD!#GS$Hf3f4!#H;,6Q;lO3Q1bf8Q1cf4!#Hp1f:Q1df7!#Ho07!#Ho15O2f6O!$~L$f=Q1df6!#Hd+f?Q9\O2fA!$~+C0!$~8N!s+$h!s+$!,=Y$j!s+$!,,n$lf0Q9!&:X%!#>F$2!s3+2^!s3/Y!s3/[O2!#G\%dQ2\!$~c$Yp!#Iv&[!sc$!sD$fGfNfRp!#Iu&>p+02EfvO!#IX$!#I|~!#I|M!s-$e!s+4_!yF$eQ!#s9%FQ8qO!#t/2Q;H!s=&cf1f2O2S<W!#s|%<XQ1cf0f1O2S<Y!sU'J!sU$S<Z!#sv%<ZQ1cf2f3!#sv,f:!#sv>!td$7!s+$!#PK&<!xe%7!s+$8Q;OQ1cQ;NQ;M!#a^+o!sR$c!#r}1<!$&[$<[!#ad,:pQ;T!s+$VQ;UQ!#p<$!#ns-;`Q!#nN1;cQ;dQ;eQ!#mns<8Q!#Pj&!yw$\p+0!%gE$XfPp!$pL&<p+02C!#Pj~!#PjXc!ve$Q!wL+<[!wL%Q<>!#ew/<<Q;T!s+$tQ;sQ!#c5$!#al-;~Q!#aG1<2Q<3Q<4Q!#`gs;kQ!#jC&c!~D&c!#jC$Mfu!#jC~!#jCXcQ;R!{-$p,5L_bc4!#4+&!#W-$\!#4@'Z!y[$Q98p!#WE&!y^$Vp!%4e&Tp!%4&'Q2pp+01Up+01Tp!+6s1+01Pp!+Im1+01Lp!+IB'O<S<!tG$!za$Op!%n80p!&lK1+02Hp!&qG1+02DQ<>p!$L+'p+02?g02fZS<]!+pu$!#6b$UO2S<^Q1!+hN%2RO!+\^5!tn$!+HI7S<_Q!&n|-^!$L%>T!$P7FS!$P7Am!$P7/\!s40l!$H,=S<`!tx2!+#r9!wq$O!+#U1S<a!u^3!'s2/!xI$!s[04S<b!t?3!'g\/p!$SA&!sY/cQ!'d-&2^!']@TS<dQ1!'Iu+!yw$O!&AU%1N!'TL%S<e!sK3M!sK+M!#?~-S<f!sP3!'zh$!s0$!%zc&<g!#:n%1!$Ke&HQ3N!tJ&O3S<h!sh0O!sh+O!'>h%S<iO2S<jO2S<kO2S<lO2S<mO2S<nO2S<oO2S<pO2S<qO2S<rO2S<sO2Q<!'7T,^O!'5w&30Q2L!#:x$O2S<tQ2R!#;-%5XQ1JO!zT$!s=/1H!vm$6IO2!s2+EO2!sO7Q3A!$Eu&vO1O1!sX$!s;,2_O1S<u!v[$4Q3BQ<t!yV&3!'+#'^O3S<vQ!'143!s>$w!yG25T!yG,6;p!}e%!{V+!'>M/!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!}A0!s$=4S<xQ!'%9-^!&|z&S<y!vx21!,?b4!$MN0!s/%!x;$!s$:!tt';!}x1z!#3'/aQ5\O4S<{O2S<|O2S<}O2S<~O2S=0O2fSQ<]Q<vQ=0fO!s1$wQ<~fK!s1$xQ<}fG!s1$yQ<|fC!s1$zQ<{f?f!#a4'O4O4Q<^eQ<]!#7i,<sp+01@!sX$_Q<rf{!s1$`Q<qfw!s1$aQ<pfs!s1$bQ<ofo!s1$cQ<nfk!s1$dQ<mfg!s1$eQ<lQ!#`o$!#_N$!#^,-<JQ!#]`1<MQ<NQ<PQ!#\nrQ!$}l~!$}l91!tC$MO!%Y}'7S=1!#Qo'=1!&24Mcf0!'dP,!$c9&!s8%!#NP-!#At$efzO!&1|~!&1|Q!xw$fQ<k!xw~!xw~Q!$o,/Q:T!$mkI:o!w`5dfv!w`~!w`YgQ<j!w`~!w`~Q6}Q80!w`+!&;nS!'^1%!%/e6cfr!wo~!woYhQ<ifW!#6L~!#6L~!#6L_!&If-1!#Ay$!&Ik,=2!#6T+2!&AbRx!#6T-df1!s8&!y%5ffm!y%~!y%T!#=\-!#=h/1b!#Nd&Q2sQ<\!#EC$!#Nd?!+pO$p!+PP1!#Q9N!+|MG!#OJ<Q36!tx'!s<&!+^[<!sN1!+^[?<\O1S=3!+^^9!sD%4!+^a9!sD%5!+^dK!#O}<Q3F!u'+!+PW:2!+D16!s[4!t?4!+8[3!sY9!#OC0Q2P!uT&!%gU$Q=6!'|m6=5!sD&5!$222!sI,!'$L%=!'z64=4!#O4$Q=!#hF&!sZ&3O!tK&7!sb&7!+703!s$1eQ1EQ!#W|$^!{$$Q1FO4ep!$e]'p!'Td1!#5w~!#5wM!&PX6!#xT&!&r+'O4S=8!#E]~!%su+S=9O7S=:!#6&+:!$LEI=;Q!#hL'5rQ<Y!#6/'<W!#6$0!s+$WS=<!#dh$dp+02!wp$OO!&x-$!#<<~!#<<M!y8~!y8a!x{E=9!x/,9!x/K=!t=&<YQ!#m>&!ww1>!ww%c!ww+N!ww~!ww~!ww~==Q!vE'`!{C+M!vE~!vE~!vE~=;Q!~]'!vE$ap+02L!~]~!~]~!~]~!#GhX!#VtJ1h!#Vt'S=?!#37+?!#GDGcf0!sh$!%:w%h!#G45!xJ%K!#M:~!#M:T!#7|~!#7|~!xHGz!#=_-@!x@,@!#8QH!#=W&d!#~W$!$s^$2!#=S6!xM-cp+02J!}q~!}qTp!+0x++020p!+7e1+01lp!+?O1+01h!y1~!y1&!'C9&5RO1S=AO2!'C6+=!'_}%!'C6'=AO2S=B!$Qd0!'C3/=A!'C32!'C0/!sb0!sC$!$AwJ!xu'!zd%!$o?1a!$Ah3k!&G3%!$oq:gQ<R!$^QJ9N!$^,2q!$]O[!$7[96!$<bCS!&=<~!&=</!&?%%4O2S=C!$Z;G=C!$>On9Q!$>O6vO3!&:u$=D!$>Gw7O6Q!&tj/!v_W=D!v_$x!u=&=CO3S=E!vbIE!#[r25R!#[r/!$=e_h!s+$i!$<n6bf4Q:nO2Q!&;W,!&~4%f8Q!&}w&1cQ<9Q9!,cr%9^!~$$O!$]LS!s+$!$;`%f0!#{g'2!,e=%!s3%]!$:|$[p!$,b&]!sI$fTp!%5u&@p+02GO!uv%!#8,p`i2m!&9c%7!%Hx$m!s+$!#8E\1ep+0!#~<$Hp+01GOl!sB$!$;E;!'CX%1!%:>$f0!'CU%!sJ%TOBi2n2Rx!s4$nOBi2o3sf!uK%oOB!'@U/9p!&$v&!%mq+!$>G%oi2p5R!'n,$212pi2q3Rfw!s3$qi2r3Rs!'OF$ri2s3SSP!tj$si2t3GOT!s3$t!$;z$!%LS,121!$;x,_i2u2S!sR%u!sR'1!sR<v4FRhi!s4$v!t$+1!sT;w2WM!s2$w!sREx2MU!s2$x!sREy2MI!s2$y!sR=!'yI<7!&|/3!+>i%+024!+7r=g!#[w$p+023Q2]Q5JQ5Kp!#>q0Q56!+8/$1oQ2bQ5IQ5cQ5G!$_o-1`!+&t6ap!+HT$!t-$1nQ5_Q2dQ5`Q5!zN$mOOfc!+=x%l!$^I%8!$^I-ei2z3H!$I{%zi2{4Hpf!'r;${!xEE|4Hpl!'Hy$|!wEC!s+$b!wkE}4Hpre!s4$}!sTE~2WF!s2$~!sRD302B!sR$30!uP+!sR<12EB!sR$1!sRE22E2!sR$2!sRC!s+$c!sxE33HFt!sy$3!sSE43FR!|=$34!uzE52F!{i$35!{iV1G!+WM3!&-0$p+01D!{i:fv!{f+1CQ2]Q3Q!sK%fk!s;%!-0r$p!&vX+fiO2Q3Uf~Q2bQ3RQ!,s3&!s|0s!s|%!|0+fo!|,3fpfnO2O2f}Q3UQ2dQ3VQ3cf|OOQ2eQ2tO1Q2jf{!{|%1H!{|0!vM$!$E#$!$Rb$4i362!wZ&6i373!|4&37i383!{k&38!sR$di396prefi!sI%9i3:2!|q%3:i3;4jk37!s4$;i3<4jk1!yU%<i3=3jk!t?$3=i3>3jk!sx$3>i3?4jk4!x5$3?i3@3pad!s3$@!-Gd<i3A5K_padi3B6K_jk40i3C5K_jk8i3D!s/$3i3E!sB$12i3F!s0$37i3G4K_p1i3H8K_!u@%i3I4K_pli3J5K_plzi3K5K_pfxi3L4K_Ftn0112f0101<113A13B13C13D13E13F13G13H13I13J13K13LfL!tu$3!w2/i3M3Leb!uP$Mi3N3Hep!s3$Ni3O3Hl!vG%Oi3P3Hl!vp%!#:[$6i3Q6Ha8iff!s<$Qi3R3Ha!v]%Ri3S3Ha!wj%Si3T3Hn!s3%Ti3U3Ht!s}%Ui3V3H!$XQ$3Vi3W2H!xw$3Wi3X4ALLW!s4$Xi3Y3Hr!tf%Yi3Z2Hr!s2$Zi3[4Hrzm!s4$[i3\3H!s3&\i3]2H!tB%]!u#$9i3^4Hlo!sa%^i3_3Hlo!s3$_i3`4ZERO!s4$`i3a3REL!s3$ai3b2L!#4H$bi3c2!tb&ci3d3BIG!s3$!y/$24i3e5ebuf!yK%ei3f5est!u-&fi3g4!s5$B013gi3h2!v{&hi3i2!vz&!#=H$5i3j2!vi&ji3k2!vN&ki3l2!vM&li3m1!vL%mi3n2!un&!%HM$Ui3o2!tG&oi3p1!tD%pi3q1a!s1$qi3r2!uu&ri3s3big!s3$si3t2ws!s2$ti3u1K!s1$ui3v2fc!s2$vi3w3x3!u$%wi3x3x26!s3$xi3y3x19!s3$yi3z3x1!s@%zi3{3x15!s3${i3|3x14!s3$|i3}3x1!vS%}i3~2x!}b%~i402!&^?$40i412!&^Y$41i422!'HI$4!{+%fo").
Qed.

End FmtFp.
