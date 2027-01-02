(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/P/F_fmt_fp_tbb4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 3 of its 355 lines of code are new or changed and 6 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/GzFP/P/F_fmt_fp_tbb4.v of this fuzz target, with its module paths changed; 7 of its 357 lines of code are new or changed and 5 lines of the source are left out. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
(* reloc_lits: moved to the unpatched link (gzio5) *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.SF Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P Require Import F_memset F_memcpy F_fwritex F_pad F_frexpl F_divtf3_main.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.P Require Import FmtFp_split FmtFp_splitR FmtFp_splitH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P Require Import FmtFp_facts FmtFp_facts2 F_fmt_fp_lib F_fmt_fp_calls F_fmt_fp_pre F_fmt_fp_pre2 F_fmt_fp_pre3 F_fmt_fp_pre4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_fmt_fp_tbb4 () := KReplay.lz_vm "#$YpI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I;9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only7PlainE04GzFP1P<F_fmt_fp_pre4midK00!t_<4list!sF/!v74Z00C<!t{|=!t{+tbb45FmtFp4midw!wq>Z01C:!t`m!tX$3Lib3Arr6u32arr!t-x5Image5psegsC56Stdlib6ZArith6BinInt1Z3addC!{0@;bv_unsigned!vD@3!zjG1!y125Logic2eq!yK>3nat00C!{K<lengthK!se@2!sEA!te93and00!vZ<2le!sB>t!xCt4Spec6Prelim4znthC!~4~!~4+lib4wval!xj@2!xE9or!v]>3mul!sC=opp!sC=powC!ww8not!s\=sub!sC=lor!wwy!#3k$5CHR_f!u'9iff!tf<4land!#6M<bool!|%>3orb!sC<4neg!v/>eqb!v/~p8ALT_FORMC4!tP&5Lists4List9nth_errorC!#:W~!#:W,6K_jk12!v,<6to_nat!#3L;!#<X&1!#6K@7Z_to_bv!x@=prod00!w@t1P<!w=$_splitH6ffp_H4!v|~!v|08K_prefix!t?~!t?04K_plK!w'A!#=lx4Exec3evt!#@T~!#@T5;!us'ost!uOx6MState2MS!#@<xFrame3mkR!y:~!y:3F!~/E2C9!t]m6Common8PropExec7seg_romC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK!#IA~!#IA31!#H[~!#H[6finv!xp~!xp05K_pad!{5x2FP4frm0!xHA3Sem7reg_ge!}ky4Step8rw_cells!#5g<list02I!~7xCells4cell00K!t0~!t0$1!t0~!t0%5!#?y~!#?y340!{s~!{s3jk8!}1~!}14lz!t<~!t<4fx!#4y~!#4y52Fp!}#B!zk~!zk&2!yT~!yT53!|%~!|%537!t=~9F_fwritex5wfile!#Sq~!#Sq-2zb!#GJ~!#GJ2!#]pyMem7mem_inv!#D[}5munch!~4~!~473Wfp!uJ~5wmono!uJ~!uJ78hi!#>_$!#IP~stk!{@~5F_pad7got_ssp!t7~!t7%9ssp_guar!#Dlx7ZBridge7zr_word!#[~78eq_ind_r!#Y8'9micromega;ZifyClasses7rew_!#\R>6of_nat!smB5mkrel!tX87iff_sym!t034Znat5Nat2Z7inj_iffK!#a^7eq01!t$3Peano2lt!s{>6inj_!sH@9is_nonneg!ut<>pow_po!sN'!#cO74True!#cQ=:pow!sf+!vd4:ZM!vo,!s_$!y>$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKi!#b`>uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!#nr-!uO81!v6<8B!t\&C!x_@CZ!sT$Checker_soundK!#fM@1!sxA=!sx0C!y;<4find!#Wc~6v_addw!#cw@8bv_swrap!#5~~eBinr64!#tU'_lit!t>~ge6zr_litK!~JM2!zND5Psatz06!sOK2!tLN1!s{K4!|h>3Pol!sp8!#4D+3!sD@2!~dF8!~9E2!~9I!#3'E3!spI5!spE7!#`PH4sext!#[YD5alu32K!sN@5Instr5aluop01!szFlow3!#cS~c6w!~n%!}/w8StepFast;sf_evt_stepK!$0PC!#qDAD!#qD%_obligation_1!w=Hinstr0=K!xdItree02!sSO!x?<?!s<2>!sc$!sE+:fetch_wor!#9\B2!t0Z8is_ecallI!vFM!#d4A7DecodeC:d!s-$_any!y[~ast8sf_congTK!uzY>machine_result01I!snY=!sn'stat!#E6>6modulo!#>'59SatDivModCZ_mod!#E\%!#FsB7div_mod!#~=<div!sC<=mod_pos_bou!#DJ=:comparison!$:j-!sL>2K!#HL<!#WQx9LiaTuning9zify_done!#<GM3!#<GJ5!sOK7!#;kE7!#:/D!#:RE4!#LY75False!$#hu2SF;SFW1_lemmas:swrap32_eq!#Pb76!#R<$!#74M6!sRHmsize04!#3g~st?sf_install_loa!$;hA6bv_!$<5C:bv_extract!$6H=N!#90L6BvBase@le_bytes_to_wordI!#?1C4core00K!sOJ1!#ARH9bvmap_s!#u`y!wb0load8_direc!t<~Fast=sf_addr_ztobv!#B]~9b_addsex!uH~Fast6!uH$1!t3~ast7sf_refl!vO~c5v_xor!$<$=xor!#HzH64!#HzM6!$,#~7alu_xor!#65M:!#9gE6!svN5!sRG;branch_cond03!#3#H6bv_lts!#DI~!#DI+!{F~Fast<sf_!uy&pc!$E'=t!$B?<6ltb_lt!#9+@9bv_!#Xb$!#X^xSFModel;!#Yn%of_Z!#?_D6!#>/79False!#>2$!zOD3!v5Age!#Dw73and01".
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
  Hypothesis GLO : (393216 <= bv_unsigned sp - 4640)%Z.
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
               Ft (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ munch Wfp m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ frm0 fc'
      /\ stk psegs m' (bv_unsigned sp - 4640) (bv_unsigned sp)
      /\ wfile m' Fp fl0 j1 j2 lbfw B (zb o1) (skipn (length o1 - length o0) junk0)
      /\ ssp_cells m' canary
      /\ (forall k : reg, bv_unsigned k <> 10%Z -> reg_get Ft k = reg_get F k).


  Definition hi_cells (pad256 : list byte) : list cell :=
    [CB 256 pad256; C8 canary; C8 s11e; C8 s10e; C8 s9e; C8 s8e; C8 s7e; C8 s6e; C8 s5e; C8 s4e; C8 s3e; C8 s2e; C8 s1e; C8 s0e; C8 ra].


  Definition finv (m : word -> option byte) (pad256 : list byte) : Prop :=
    mem_inv psegs m /\ munch Wfp m0 m /\ wmono psegs m0 m
    /\ rw_cells psegs m (bv_unsigned sp + -368) (hi_cells pad256)
    /\ stk psegs m (bv_unsigned sp - 4640) (bv_unsigned sp + -1056)
    /\ rw_cells psegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells psegs m ssp_guard [C8 canary].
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
    /\ rw_cells psegs m (bv_unsigned sp + -544)
         [C8 (Z_to_bv 64 0); CB 40 (K_jk40 K); C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 t); CB 8 (K_jk8 K); C8 (Z_to_bv 64 fl); C8 (Z_to_bv 64 388408);
          C8 (Z_to_bv 64 (K_plz K)); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 (K_pl K)); C8 (Z_to_bv 64 Fp)]
    /\ rw_cells psegs m (bv_unsigned sp + -424) [C4 (Z_to_bv 64 e2m); CB 3 (K_jk3 K)]
    /\ rw_cells psegs m (bv_unsigned sp + -417) [CB 12 (K_jk12 K)]
    /\ rw_cells psegs m (bv_unsigned sp + -405) [CB 37 (K_jk37 K)]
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
    /\ rw_cells psegs m (bv_unsigned sp + -544)
         [C8 (Z_to_bv 64 0); CB 40 (K_jk40 K); C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 t); CB 8 (K_jk8 K); C8 (Z_to_bv 64 fl); C8 (Z_to_bv 64 388408);
          C8 (Z_to_bv 64 (K_plz K)); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 (K_pl K)); C8 (Z_to_bv 64 Fp)]
    /\ rw_cells psegs m (bv_unsigned sp + -424) [C4 (Z_to_bv 64 e2m); CB 3 (K_jk3 K)]
    /\ rw_cells psegs m (bv_unsigned sp + -417) [CB 12 (K_jk12 K)]
    /\ rw_cells psegs m (bv_unsigned sp + -405) [CB 37 (K_jk37 K)]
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
    /\ rw_cells psegs m (bv_unsigned sp + -544)
         ([C8 (Z_to_bv 64 0)] ++ cs5 ++ [C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 t); C8 (Z_to_bv 64 (K_p1 K)); C8 (Z_to_bv 64 fl); C8 (Z_to_bv 64 388408);
          C8 (Z_to_bv 64 z456); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 (K_pl K)); C8 (Z_to_bv 64 Fp)])
    /\ rw_cells psegs m (bv_unsigned sp + -424) [C4 (Z_to_bv 64 0); CB 3 (K_jk3 K)]
    /\ rw_cells psegs m (bv_unsigned sp + -417) [CB 12 (K_jk12 K)]
    /\ rw_cells psegs m (bv_unsigned sp + -405) [CB 37 (K_jk37 K)]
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
    { apply (rw_cells_merge psegs m _ [C8 (Z_to_bv 64 0)] cs5) in FRs. rewrite Hsz in FRs.
      apply (rw_cells_merge psegs m _ [C8 (Z_to_bv 64 0); CB 40 (cells_bytes cs5); C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 t)] [C8 (Z_to_bv 64 (K_p1 K))]
               [C8 (Z_to_bv 64 fl); C8 (Z_to_bv 64 388408); C8 (Z_to_bv 64 z456); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 (K_pl K)); C8 (Z_to_bv 64 Fp)]) in FRs.
      cbn [cells_size csize cells_bytes cbytes app Nat.add] in FRs. rewrite app_nil_r in FRs. exact FRs. }
    split; [exact E2|]. split; [exact EB|]. split; [exact BF|]. split; [exact WF|].
    split; [exact Hpre|]. split; [exact Hpl|]. split; [exact Hplz|]. split; [exact Hpfx|]. exact Hp1.
  Qed.


  Definition emw (K : midK) (estrp ppl fl2 a8v v440 : Z) (oc : list Z) (m : word -> option byte) (fc : bv 32) : Prop :=
    finv m (K_pad K) /\ frm0 fc /\ (forall k : reg, bv_unsigned k <> 10%Z -> reg_get (K_Ft K) k = reg_get F k)
    /\ rw_cells psegs m (bv_unsigned sp + -544)
         [C8 (Z_to_bv 64 0); CB 40 (K_jk40 K); C8 (Z_to_bv 64 w); C8 (Z_to_bv 64 estrp); C8 (Z_to_bv 64 ppl); C8 (Z_to_bv 64 fl2); C8 (Z_to_bv 64 388408);
          C8 (Z_to_bv 64 a8v); C8 (Z_to_bv 64 (K_pfx K)); C8 (Z_to_bv 64 v440); C8 (Z_to_bv 64 Fp)]
    /\ rw_cells psegs m (bv_unsigned sp + -424) [C4 (Z_to_bv 64 0); CB 3 (K_jk3 K)]
    /\ rw_cells psegs m (bv_unsigned sp + -417) [CB 12 (K_jk12 K)]
    /\ rw_cells psegs m (bv_unsigned sp + -405) [CB 37 (K_jk37 K)]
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
    u32arr psegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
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
    evt psegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) x10 (Z_to_bv 64 (Z.lxor (K_pl K) 2147483647)) (Z_to_bv 64 l) x13 x14 x15 x16
               (Z_to_bv 64 estrp)
               (Z_to_bv 64 p2) x19 (Z_to_bv 64 388408) (Z_to_bv 64 (K_pl K)) (Z_to_bv 64 rp)
               (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) (Z_to_bv 64 (Z.land t2 18446744073709551583)) (Z_to_bv 64 (Z.lor p2 a8)) x26 (Z_to_bv 64 p2)
               (Z_to_bv 64 fl) (Z_to_bv 64 t2) (Z_to_bv 64 a8) x31)
          (K_Ft K) (Z_to_bv 64 0x29088) fc None m (seg_rom psegs)).


  Lemma L_bb4 : forall m (x1 x5 x6 x7 x10 x14 x15 x16 x19 x26 x31 : word) fc K
      (ws : list word) (big : list Z) (lo a r rp z zm e p2 t2 a8 palt l1 l2 estr estrp : Z) (ebuf0 : list Z),
    midw K m fc 0%Z ->
    u32arr psegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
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
    evt psegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) x10 (Z_to_bv 64 2147483647) (Z_to_bv 64 l1) (Z_to_bv 64 l2) x14 x15 x16
               (Z_to_bv 64 estrp)
               (Z_to_bv 64 p2) x19 (Z_to_bv 64 388408) (Z_to_bv 64 e) (Z_to_bv 64 rp)
               (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) (Z_to_bv 64 (Z.land t2 18446744073709551583)) (Z_to_bv 64 (Z.lor p2 a8)) x26 (Z_to_bv 64 p2)
               (Z_to_bv 64 fl) (Z_to_bv 64 t2) (Z_to_bv 64 a8) x31)
          (K_Ft K) (Z_to_bv 64 0x29078) fc None m (seg_rom psegs)).
  Proof using J256 L_bc4.
    ltac2:(KReplay.run1z (kr_t_F_fmt_fp_tbb4 ()) [] "#/$vp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3p'4g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q!sP%<O1S1=O1S1>pB1!tC$?Q1:!s%C!sh%!t0$@O1S1Ag002]S1Bg004LS1CQ1:O1Q1Cg004lS1DO1Q1D!s%OCQ1DO1g005JS1EfBfOfCg007>S1FO4g007\g009<S1GfPg00:]S1Hg00;:S1IQ19p,2spO2S1Jg00;dS1K!vZ5<BS1LQ16O1!s$02S1MfB!t3$<gS1Ng00=AS1Og00=`S1PQ1:fCO2g00>@S1QQ!s%~!s%~!s%~!s%~!s%3g00>_S1R!{h%SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]!xj2!s$FS1^!s/'_O1!s$~!s$FS1`!sKE!s$1S1aO3Q1NQ1OQ1PQ1DfCO2Q!s;%Dg00?>S1bg00?YS1cfDf0!{P$@5S1df0f?O2O2!sd$Dg00@QS1efFf1!sJ$B3fGf1O2O3!#3Q$i201ipB1120!~1$cf@f0!sd'Q1e!sT%Q1F!sW'!sR'bQ1cQ1FfEO2Q1cfEfD!tD%cfFfD!s/'BO2!sP,!s<&!uB$!s1&g00C`S1f!~L$8O1S1gO1S1hO2Q1dfHfE!u&$D>S1i!t`%fI!tY$!s3,!sa%L!s+'!s%%!#6j%jO1S1k!vt+3!uM'fIQ1HQ1Mg00DXS1l!sl$4O1S1mfJO2O2!w,$!u/+Q1efOf0O2S1n!tg$Q1n!tG'!s%;L!s+-!th+!tw22!u'12Q!u#%oO1S1pO1!s$V2O2!we/g00E5S1qg00ERS1r!u''!v=&s!u;-L!s?/tO1S1uO1S1vO1S1wO2S1xO1fH!w]&Q1x!x0%!xH'HO2S1y!sB&rQ!t$&LQ!sk%zO1S1{O2S1|!s]+!sS'!tO%!xc$}O1S1~!sH%dfPfM!xj$EoS20!zL,Sg00FHS21fN!sc$3!ul%!y'$O1!z`%Q!sW'g00FeS22fJ!sR$7O1S23!s|$GBS24O3O1Q1cfOfR!y0+SfR!{O-00!{O-JO2S25Q1c!su&5O1S26O2!sw$Hd!sg&K!z^-g00I=S27p,2flQ26!tv'!t;'Kg00I[S28!sR%J;S29g00JXS2:g00K6S2;fNQ1FO2O1Q2:Q2;Q!st&g00KS!sv%2O1S2<O2!v-'Q1Fn010!s#$20000!|=+K!{]$H!sO'fOO2fL!{T%!u['K!wD%KQ!wr,25Q1dfJ!xG-8O1S2=O2S2>!#3p'!#4V&JO2Q1]O3!wK+Q22fRQ23O2Q!w9'b!t>'!tV&NO!~l$!x@%uO1S2?!y?+!u/$M!u/'JQ1K!|J-!|z2!z}%2@O1S2AO1S2B!|&/S2CfN!~:0!~4%Q1df0!zH&!sb%DO1S2EO2S2F!uT&>g00M8S2GQ1=g00MVS2Hf`O1g00OES2If1O1O3g00OeS2J!sK%PGS2KQ1<Q1efNf!ze$!#6u-11k!}b$!}l'!z&$NQ1;g00PmS2L!#B=&Q1DO2S2MO1S2Ng00QMS2Op,2o0p,1w!x|$fSfTg00S4S2Pf^!te$TeS2Qf^O1f\fZfYfWQ1HfP!xa%fNO>Q2JQ2Mg00VRS2R!t:-p,2o1p,3retO4O2S2SO3Q1BQ1Ef0fmfaQ1FO4!xL0V!xLA!|k$cfRQ!xD3QQ1HQ2CfR!w[1S!w[$!wA,Q!w<$Q2Hf4O1Q!w2'Q!w,$Q!w$+R!w$3!v{72NQ!vY4WfXQ2Pf!|p$Qf2O1f`f^f]f[Q1HfTfSO2fPfRO>Q2S!xP$W2S2TQ1Gg00XPS2Up,2m0!w9$ZKS2Vg00[jS2Wfo!tj$9Q1MO2S2Xp,2gpp,2tpfnfmflp,2sp!sI'HQ1MQ1lQ1mf_!u<%fk!sB'f!#8q,!s%kkO1S2YO1S2Z!#9>7!s$@S2[O1S2\O2S2]!tt%fUO2!s0&TO2fjfifh!s6&R!s@+YO2S2^fg!uO-2!#;K6!#;l4!sD+tO1S2_O1S2!#B0AS2aO2S2b!tI&Z!tS+]!s0'!w;0\!w;%!s@&27fX!w>72!s84!s%d2[!u>A!s$IS2c!u5/2fYfW!y[$fQ2^!s<%!{R$O2S2d!v#&X!v1+WO2feOOg00]IS2ef3O1!wi@!#6|1!sA%v!t\/f!s3/g!s3+2S2hfdg00_6S2iQ1:O1S2jfpg00_XS2kQ1GO1O7O3i222HH!}w$2i233EBR!s3$3i242MV!s2$4f_Q1CQ1=O1S2lQ!s%2!#Q_0g00a<Q11!yW&mQ1:O2Q1Eg00ahS2nf;f:f9f8f7f6f5f4f3f2f1f0O<p+01Efx!#5J4m!#5J@i!#5J$i!#5J3h!#5J%i!#5J0j!#5J:Q2nf?f>f=f<!tt3O<!#5e=i!#5eZnfoQ2PQ2n!tA7f3f2O<S2oO1Q2QQ2oO1fwfuftfrQ1HfkfjO2fgfi!#6+%Q1bg00cWS2pp+01Hg00eKS2qQ2n!uI9f3O<S2rO1!vQ$g00g9S2sf{!w%&0Q2mO1S2t!wQ,1IQ2m!v[%?O3O1S2u!s@$:g00hVS2vQ2eQ2nf@!vd9O<S2wO1f1O2Q2vp,1Ff!zf$x!vU1!t[%i@S2yQ1G!uB$!#?u,!{t55!{a%z!{n/{O2S2|g00jcS2}g00kCS2~g00leS30!}$'FO2S31O1S32Q2}Q!sG$nGS33Q1_g00oiS34Q!v@&!sF$Q!sb'p,1wO2O1S35!s@5t!s@%6!s@'3Q1Yg011XS37!su5dO1S38!s7-bO1S39!s}2g013FS3:!sf$S3;!#E{$!sI354S3<!sI&=!sI6!y^$!sD$>!sg96bS3?O2O1g018TS3@Q2~O1O3S3AO3!s$64Q1bQ!wnALQ!#DH13B!w3'194Q!wF%C!vJ-Tg01:VS3D!vJ'!tT+!t?62!s`/]!}z$!s[3!tr=!#P402DO1S3E!tz1F!t,-^g01<DS3G!t29g01>3S3H!t4%3?p,3fl0p,2j1p,2j2p,4lbfwp,1Bg01?^S3I!~m$O1p,5junk0O9!#53,F!~x$!ws$JO2Q1cQ3JQ1f!#G\$3K!#5@'!sT'3>!sL&>!#Nj0!sI/;O2Q1dQ3;Q!#Jk&!#6%%Q3=!#Kr&!#9n1!#SA18!v=-!s$-S3LQ3J!#LL/g01AIS3M!u:&N!tI&N!#R-%!s$9Q2TQ1GQ!#Co'Q2VQ2W!xY&!#C],p+0!x=%Fp+01E!#Cf:w!s|%p+01DQ!#Av'm!#<|'lO2S3Op+01Cp+01Bp+01A!sB&j!sL+qO2S3Pp+01@Q!#@t'rO2S3Q!s3&uO2S3R!tO6tO!#@z1pQ!#>}2qfoO2O2f~Q3PQ!#>p'pO2S3S!s3&oO2S3Tf}OOf4Q2hf|Q2jp+01IQ!#=^,f2Q!#8H$JQ2qQ2w!#7~%Q2sf~!#7y$2tQ!#7W&Q!#7R'CfBfA!#7X4O<!#7O&!#7D4!|[,KQ2|!|/'2!|8-_Q34Q2n!t#7f7f6O<S3U!#5]-!#6C'!#62/Q37Q!sN1!#5}'!#5u2Q3:!sQ$S3V!#5M63<!sD&W!#5k9!sD%X!sD$!#5AGKQ!#4u&Q!#4k0Q3D!u''!#4f<K!#4f5!s[4!t?4!#4:/Q3G!sY:!#40$K!#40@Q!#4'E!v3%Y!#3]%YQ!#3{6X!sD&X!#3{<V!~X&V!#3{4WQ1HQ3LQ3Y!#3A/Q3M!tK&Z!sb&Z!#3<@!{M$!}W$!{P>D!{R9!{PIL!{PB!|S8f7O<S3[!{PJ[!{PM[O1S3\!{P;!sD$]!{P;!sD$^!{PML!{P@[!{PBL!{P7[!{P@L!{P7[!{P=L!{Pf!v3$_!{2&_!{P8^!sD&^!{P=\!zl&\!{P5]!{P'_!{P5!tK$`!sb&`!{P>!#;d<L!#;d3Kp+01Jp+01I!#;d:{!s|%p!#<L$]Q3PQ3Sp!#<H0!#9x%nO2S3aQ3Rp!#<9$!#;L&vO2S3!s3'yO2S3c!t76!uG&!#;L+t!#;L3ufs!tZ'CQ3R!#;O+tO2S3!s3's!sH%BOOf8Q2hp!#=E$jp+01M!#;R/0!~n&B!~n>GfFfE!~t5!~nIO!~nBE!#3u8O<S3e!~nJe!~nMeO1S3f!~n;!sD$g!~n;!sD$h!~nMO!~n@e!~nBO!~n7e!~n@O!~n7e!~n=O!~nf!v3$!#VV$Q3i!~n8h!sD&h!~n=f!~2&f!~n5g!~n'i!~n5!tK$j!sb&j!~n?!{A;H!{C9!{AIP!{AB!|D8f;O<S3k!{AJk!{AMkO1S3l!{A;!sD$m!{A;!sD$n!{AMP!{A@k!{ABP!{A7k!{A@P!{A7k!{A=P!{Af!v3$o!z{&o!{A8n!sD&n!{A=l!z]&l!{A5m!{A'o!{A5!tK$p!sb&p!{A<!#;/<P!#;/3Op+01Np+01M!#;/9p+01@!t#%p!#;r$]Q3RQ3dp!#;n0Q3QQ3cp!#;U$!#:s&zO2S3q!s3&}O2S3r!#;$5|!u-'!#;$&x!#;$3y!#QD$p+01GQ3c!#;$+xO2S3s!s3&w!sH%FOOf<!#;$%E!#;$%Q!#;$2!~X7JfI!~\7O<S3t!~[GS!~[B!t+8f>O<S3u!~[Ju!~[MuO1S3v!~[;!sD$w!~[;!sD$x!~[MS!~[@u!~[BS!~[7u!~[@S!~[7u!~[=S!~[f!v3$y!~=&y!~[8x!sD&x!~[=v!}w&v!~[5w!~['y!~[5!tK$z!sb&z!~[=!vC/T!zN?3t!z1Jt!z1MtO1S3{!z1;!sD$|!z1;!sD$}!z1MT!z1@t!z1BT!z17t!z1@T!z17t!z1=T!z1f!v3$~!yk&~!z18}!sD&}!z1={!yM&{!z15|!z1'~!z15tO1S4!$,M$Q40!z1:!#9d<T!#9d3Sp+01Rp+01Q!#9d=D!t#%p!#:O$]Q3cQ3sp!#:K0Q3bQ3rp!#:/$!#9d&~O2S4!#x`%p+01BO2S42!t39A!u4'!#9j&|!#9j3}!#OJ$p!#[V$r!#9j+|O2S43!s3&{!sH%JOOf@!#9j%I!#9j%U!#9j2!y`'V!#8vALfK!#:&6O<S44!}kI!sN1!}k@!sQ%!}h8!sA;2Q!sA,!}bHW!}b?2nfM!ui9O<S45!~#BW!~#6!s[4!t\4!~#4!sY9!~#%W!~#e45O1S46!}a%46!~#72Q!sL&7!sL&7!~/=:!sQ&8!}S&8!~75<!sI$!~<&46!~<4!sg%9!sg&9!~<;!vV/X!x4BN!x69O<S4:!x4BX!x47:!x4@X!x47:!x4=X!x4f:O1S4;!wf&;!x4;!sL$<!sL&<!x4@!sQ$=!wK&=!x48:!x4,;!x45!sg$>!sg&>!x48!#7H<X!#7H3!s=$Vp+01U!#7H=H!t#%p!#83$]Q3rQ43p!#8/0Q3qQ4!#7k&b!#7;+CO2S4?!s6,FO2S4@!t69E!u7'!#7K%p!#]I$!#7N0p!#t&&@!tb'OQ42!#7T'!sZ$O2S4A!s6,@!sN%NOOfD!#7Z%M!#7Z%Y!#7Z:Z!{cBPfO!{g7O<!{`B[!#|t6nfQ!sw9O<S4B!{}@[!{}7B!{}=[!{}fBO1S4C!{W&C!{};!sL$!$Rx$Q4D!{}@!sQ$E!{<&E!{}8B!{},C!{}5!sg$F!sg&F!{}9!vT/\!wL9R!wN9O<S4G!wL@\!wL7G!wL=\!wLfGO1S4H!v~&H!wL;!sL$I!sL&I!wL@!sQ$J!vc&J!wL8G!wL,H!wL5!sg$!$M~$Q4K!wL6!#4I<\!#4I3[!}<$!}Z$!#4I=LO!#4I'XQ2]Q42Q4Ap!#500Q41Q4@p!#4l$!#4I,GO2S4L!s6,JO2S4M!t69IO!#4I4E!#4I6Fp!#FQ&p+01SQ4@!#4I/EO2S4N!s6,DO2S4Op+01ROOfH!#4L%Q!#4L%]!#4L:^!z~9TfS!{&7!#4C3!z{1_!z{62nfU!su9O<S4P!{@=_!{@fPO1S4Q!zr&Q!{@;!sL$!$NA$Q4R!{@@!sQ$S!zW&S!{@8P!{@,Q!{@5!sg$T!sg&T!{@7!vo/`!vo9V!vq9O<S4!$$&=`!vofUO1S4V!vI&V!vo;!sL$W!sL&W!vo@!sQ$X!v-&X!vo8U!vo,V!vo5!sg$Y!sg&Y!vo4!#3/<`!#3/3_!{w$!|=$!#3/=PO!#3/'\Q2]Q4@Q4Np!#3n0Q4?Q4Mp!#3R$!#3/,KO2S4Z!s6,NO2S4[!t69MO!#3/4I!#3/6Jp!#B8&p+01WQ4M!#3//IO2S4\!s6,HO2S4]p+01VOOfL!#3/%U!#3/%a!#3/:b!zI9XfW!zM7!#3/8!zF%c!zFe2nfY!tI9O<S4^O1S4!$#=%4_!zc;!sL$`!sL&`!zc@!sQ$a!yz&a!zc8^!zc,!$#R4!sg%b!sg&b!zc5!v:+d!v:hZ!v<9O<S4cO1S4d!ul&d!v:;!sL$e!sL&e!v:@!sQ$!#vq%4f!v:8c!v:,d!v:5!sg$g!sg&g!v:2!}u=d!}u4c!ze$!{'$!}u>TO!}u+`!}u$MQ4\p!~\1Q4LQ4!~,$\!}u0OO2S4h!s6,RO2S4i!t69QO!}u5M!}u7Np!#?d&p+01[Q4[!}u0MO2S4j!s6,LO2S4kp+01ZOOfP!}u&Y!}u&e!}u2!yl%f!ylh]f\f[!yr5O<S4lO1S4m!yF&m!yl;!sL$!#u<%4n!yl@!sQ$o!y'&o!yl8l!yl,m!yl5!sg$!#uI%4!#uI2!uS6^!uU9O<S4qO1S4r!u,&r!uS;!sL$s!sL&s!uS@!sQ$t!tj&t!uS8q!uS,r!uS5!sg$u!sg&u!uS0!|?=h!|?4g!y2$!yM$!|?>XO!|?+d!|?$[Q4!z&$!|~-Q4ZQ4ip!|b%!|?-SO2S4v!s6,VO2S4w!t69UO!|?5Q!|?7Rp!#<t&p+01_Q4i!|?0QO2S4x!s6,P!sN%^OOfT!|<&]!|<&i!|<2!y&2`f_!y-7O<O1S4!#r,%4y!y#:2nfa!sh9O<S4zO1S4{!si&{!yD@!sQ$|!x[&|!yD8z!yD+2P!s4$!yI5!sl$}!sl&}!yI1!u05b!u29O<S4~O1S50!u0%50!u0@!sQ$1!tB%51!u08~!u00~!u07!sl$2!sl&2!u0-!{Q=l!{Q4kp+01!xb%!{Q>!$iZ%p!|<%]Q4iQ4xp!|81Q4hQ4wp!{t%!{Q-WO2S53!s6,ZO2S54!t69YO!{Q5U!{Q7Vp!#:P&p+01cQ4w!{Q0UO2S55!s6,T!sN%bOOfX!{Q&a!{Q&m!{Q<!x_$dfc!xc7!{Q$5!#hL%56!x\?2nfe!sm9O<S57O1S5!#hC%5!#hC757!xy/57!xy6!sl%!#hH%5!#hH-!t[6f!t]9O<S5:O1S5!$YK%5;!t[8:!t[0:!t[7!sl$<!sl&<!t[+!zT<20!zT4op+01n!we$!zT>`!zT,l!zT$wQ55p!{;1Q4vQ54p!zw%!zT-[O2S5=!s6,^O2S5>!t69]!zT6Y!zT7Zp!#8e&p+01gQ54!zT0YO2S5!#f#,X!sN%fOOf\!zT&e!zT%21!zT;!x2%hfg!x67!zT%@!wA&@!x/72nfi!se9O<S5A!xL0A!xL7AO1S5B!t1&B!xL,!t32j!t59O<S5C!t30C!t37CO1S5D!t3&D!t3&!yW=4!yW323p+0!wZ$21!yW>d!u2%S5E!zE&]Q54Q5?p!zA1Q53Q5>p!y}%!yZ-_O2S5F!s6,bO2S5G!t99a!yZ6]!yZ7^p!#6n&p+01kQ5>!yZ0]O2S5H!s6,\O2S5Ip+01jOOf`!y]&i!y]&5!y]3!wh-lfk!wl7O<S5J!wh0J!wh62nfm!sh9!zB%!#c%%5!#c%&!$gv$C6S5L!#S=$28!s;'DWS5Mg01F8S5N!xI$!sE%3!sE%GkS5OQ1G!s@2!#T-'28!w1$!$p\32`O1S5P!$is,5Qg01ILS5RfnO1O4!t-%KDS5S!sq+21!sq$!%<N4L!s214O1S5T!$gc72S5UQ1M!#a8028g01LcS5V!#V%&!#~8%g01NLS5!$`W$!#Ul'S5XO4!uY/5W!s^+p,6canary!sW1YO4O!#@H+!|9<8!|947p+026!yD$!|9>hO!#6j&24!|6$>Q5Hp!|x1Q5=Q5!u#$0!|60cO2S5!#Z{,fO2S5!#Z{9e!|66a!|67bp!#8P&p+01oQ5G!|60aO2S5!#Z{,`O2S5]p+01nOOfd!|6&m!|6&9!|60]Q!zd+:!#50$5MQ!zZ-;!z@%!zU1;!zU2;Q5QQ5Rfq!z%&Q!y|+;Q!y77;Q5VQ!xe1;Q5WQ!xG2!t[4<!t[7<!t[2<!t[&r!t[4<!t[8<!t[5<!t[3!yz=<!yz4;!vj$p+029!yz>l!yz,8!yz$GQ5\p!za1Q5FQ5[p!zE%!yz-gO2S5^!s6,jO2S5_!t69i!yz6e!yz7fp!#8s&p+023Q5!#W$0eO2S5`!s6,d!sN%2OOfh!yw%21!yw&=!#7/1!x21>!x27?!x22?!x2&u!x24?!x28?!x25?!x24!tD4@!tD2@!tD&v!tD4@!tD8@!tD5@!tD1!yN=@!yN4?!v<$!v_$!yN=20!yN,<!yN$[Q5`p!z51Q5ZQ5_p!yq%!yN-kO2S5a!s6,nO2S5b!yN9m!yN6i!yN7jp!#60&p+027Q5_!yN0iO2S5c!s6,h!sN%6OOfl!yN&5!yN&A!yN3!ws0B!ws2C!ws&y!ws4C!ws8C!ws5C!ws2!sU/D!t,&z!t,4D!t,8D!t,5D!t,/!xx=D!xx4C!uf$!v1$!xx>4!xx,@!xx$_Q5cp!y_1Q5^Q5bp!yC%!xx-oO2S5!wl,22O2S5e!t691!xx6m!xx7np!#5-&p!#7w$b!xx0mO2S5f!s6,l!sN%:OOfp!xx&9!xx&E!#n>92F!w\&|!w\4G!w\8G!w\5G!w\0!si/H!si8H!si5H!si,!xE=!%%'32!u8%!uV$!xE>8!xE,D!xE$bQ5fp!y+1Q5aQ5ep!xh%!xE,!%;p$!s3'6O2S5g!t395!xB521!xB6!s'%0!t_'?Q5e!xB/21O2S5!#j&+20!sN%>OOft!xB&=!xB&I!~<3!w='J!w=8K!w=5K!w=-!sQ/L!sQ5L!sQ'!wf=!$q,32K!t\$!tz$!wf><!wf,H!wf$eQ5!u_$!xM-Q5dQ5gp!x1%!wf-7O2S5i!s6,:O2S5j!t699!wi65!wi76p!~k'p!#5&$g!wi05!y&/4!sK%BOOfx!wf&!$q;%2M!}&;N!v}5O!v}'g01P7S5k!vN$O!%>{$cQ1FQ1!$1o%1!$1o&S5leQ5lQ!sR$fw!sR/3?!sR%3?!sR&g01Q\S5mQ1DQ28!s+$9!%Z4$p+02;!%ZF'<O2S5!#mY'!%Z,3Q!%b9,f0O2S5oQ1cf!#c5/S5pi254paltpB0125Q5nQ28!tE$NQ1D!wl$!tS%!s_,!%[?7!#_1'!sR$1!sR<S5qO!#_0$q!tW/i265H!tU%1126!#Qv&!xx$!sN+3g01R:S5r!sC$!%[P%!xS&S5s!%[V$!s^$g01RaS5tQ5sO1S5uQ2EO3S5vg01SAS5w!sd$D!sm%O1Q5t!s]%O1!s?$Og01Sf!#SH%5tf1!sI$f0O1!t-&Of1f0!t]$TC!s1$2O3i271y!vc$7i281x!s1$8S5xQ5sQ5ug01TfS5y!sy$uO2Q1]Q2EQ!s7%2EO2S5z!%I~$ZO4S5{Q5vQ!u_5FO2S5|Q!%k|'DQ5tQ5|O1S5}Q1hO3S5~Q!uU?5xQ5|Q5}!tG&5}O2Q1aQ1h!s7&1hO2S6!%KX$22O4S61Q5~!tX1:p+02HO2S62!tX262O1S63!tX%64!tXC62Q63!tG&63!tX+!tM'4O4S65Q64Q5rg01U@S66!tO$=!#wI'2S67!%s/U!s%~!s%~!s%~!s%aa!#Xk7!s$~!s$~!s$XS6!#lE&tQ67O1S69Q1~O2S6:!{j,66!{e$dg01UXQ67Q69!{b'9O2Q68Q1~!}<'~O2O<p,4J256O4S6;Q6:g01V:S6<!~l,IO2S6=O1S6>!#6|%5tQ6=O1O2S6?Q!sQ+,2o!s9$@O1S6A!sQ-!s7$BO2S6C!sT0!|g$DO1S6E!sT-!s7$FO2S6G!sT'!~i$MO2S6HO1S6I!sT-H!tU%JQ!u$/=O2S6KO1S6L!sQ-!s7$!sl$NQ6<!v`&O!sG&69O2S6Pg01V_S6Q!%m2%2ZO1S6RO2S6SQ1dQ1FQ1sO2S6T!s]'R!#<p%F!%mg%!sS%U!%W>&!s+%S6V!#=H&!sd$Wg01WGS6Xg01WcS6Y!s`%f1O3pB0000i292HapB0129S6ZQ6WQ6X!tA'!t'/!sF$[Q!u#%23O2S6\Q!tl+23!tl2!sH%]!tl3^!t/&!tW%23!tW,!tQ'_!tQ1]!tQ3`!tQ&1{O2S6a!tQ,1{!tQ,|!tF3b!tF01{!tF5c!tF0!sh0!sF$d!tF'wO2S6e!tF-w!tF,x!tF3f!tF1w!tF5g!tF1x!tF3h!w9'!z%$i!w9-=!tF+2>!tF3j!w-1=!tF5k!tF0!sh0!sF$lQ!zZ,YO1S6mO2S6n!tN,6m!zO3!sH$o!tY3p!tY06m!tY5q!xa1o!tY3rQ3@g01XGS6sO1Q1CQ6sO1g01Y3S6t!&5a%1YQS6u!s3+oS6vg01ZSS6w!s;'[>S6xg01[]S6yQ6yg01\=S6zg01\]S6{Q!sQ&Q6xQ!sG$Q!sB$]AS6|!#Bb$]lS6}Q1D!%\^$6~g01^OS70Q!s<&!#D-&S71O4g01_6S72O7S73Q!t,9Q!t$$Q71Q70Q71O4Q72O7O7g01_V!sW,zO2S74g01`8f0f2Q5yQ28g01`jS75O2Q1N!s6%aJf0f2O2Q75O3dg01b6!t|%f1O3O4S76i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<!#Ix,!uR,7!s9$!#G6&!#HK,78f0i2=7__arith!si$=i2>8__sat257!s8$>i2?!s8'8!s8$?i2@!s8'9!s8$@i2A!s8&60!s8$Ai2B!s8'1!s8$Bi2C!s8'2!s8$Ci2D!s8'3!s8$Di2E!s8'4!s8$Ei2F!s8'5!s8$Fi2G!s8'6!s8$Gi2H!s8'!u&%Hi2I!s8'!u&%Ii2J5cstr!s}%Ji2K!s5$!tF%Ki2L!s5$!tg%Li2M!s5$!u0%Mi2N!s5$!uQ%Ni2O4cstr!s4$Oi2P2J!s@%Pi2Q3LW!s3%Qi2R3LB!s3%Ri2S4Leb!s4%S!|Y$6!#K&/FO3Q!#HE$!#Fq$!#EP$6;Q6:Q6>Q6?Q6AQ6CQ6EQ6GQ6IQ6JQ6LQ6NQ6OQ6PQ6SQ6VQ6ZQ6[Q6\Q6^Q6_Q6`Q6aQ6bQ6cQ6dQ6eQ6fQ6gQ6hQ6iQ6jQ6kQ6lQ6nQ6pQ6qQ!}r$Q!}m/Q!}h&Q!}c&Q6v!|#9!|>?6~Q70Q6~!|>&Q73O7Q74Q7!x-%:!s+$;!s+$!{%/FO2Q77O2S79f!vW%=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!x'&i2T1bn0112T00020101p+01]O!yJ%Tp+028p+01\O6!uJ+p!#z+&c!s0$!$1B/5mQ1:g01bUQ!#WK-8O2S7:O2S7;Q1:!yI$:f!#wx+d8S7<Q1@Q1H!t@'29O2S7=O2S7>O2S7?O3!u%$T!t1$!z-$7!#M'&:!#Wr%!sj'f0Q1IQ19!tN,!ss$!%7j%O2Q7?O3i2U1z!sy$U!sy,8!sy;!sC$f0!sf-!sa'y!sS97p!#_n+S7AO2!ta&!u|%Bg01d_S7Cp!#{1%fOS7!tP&!#Qg44O2S7E!#TH,Q5tQ7EO1S7F!#TC$7G!#P5B7EQ7F!#G@%7F!#SA+!#S6%YO4S7HQ7G!tM6EO2S7I!#Q\17IO1S7J!#Q\$7K!tMDIQ7J!tM'J!#Q\31O4S7LQ7K!#S'5GO2S7M!tM3MO1S7N!tM&O!tMDMQ7N!tM'N!tM43O4S7PQ7O!#4Y&!#H<,HO2S7QO1S7R!~1&5tQ!s7%SO2S7T!#5%0!#II,LO2S7UO1S7V!s`-U!#:n$W!t30<O2S7XO1S7Y!sQ-X!sQ%Z!#5sq1!%|[&2}Q6sg01h3S7[g01h_S7\!#?[$iHS7]!sM$UO2S7^Q!s?$Q!s:&TO2S7_!s:1QQ1RO1O2!s6'RO2S7`O3S7aO3O3S7bg01j1S7cO2!tH%Q7[!si1VO2S7dQ!tR'j]S7e!s1%kF!sG$K!#>M'fQ7_O3S7g!sh1!wX$hQ!tF%i!tF%jQ!tA$!#8a%O3O3!#CT,kgS7k!sg$!s+4!#9&%f3g01lES7lQ1Df!~+$mO4f3!sF'!s221!sd3!sz9Q!su%3O2S7n!si1O4O4Q!#E++lcS7o!#:58!#:cZg01mGS7p!vQ$LQ2AO1S7qO2S7r!#:{&!#Dh@r!#Dh1Q2iQ6yO1Q!tx;!st@!tV%!v%$sg01mjS7tg01nQS7u!sG$!s+%1!sP'2!%vi$7vO2S7wO3Q7rO3!u/'!tXC!#>7[7w!v:Iwg01o4S7xg01o[S7!#WC$!#Hy$sO2S7zQ11Q1zO1O3S7{!vb5!tq^s!st&S7|!ttBsQ7xQ!tj%7zQ19!v_+O7S7}O8O8O8!#@k:i2V4__x1pB012Vi2W4__x2!s4$Wi2X4__x!#;d$XQ!#3q'!#jb'!|O$~Q1cf2!#I=/8!#h{%f1Q1!&F6/2O2!|5$81!#j@,!s8%2Q1df3Q1|O2S83O2Q1bQ!s;'!#lt$!#O|-!#OF,!&3\$W!s+$Xf0p+02Pp+02Sp+02OfGp!$6f&:O!uv%!#C9~!#C9KO2O2O6!#?-%5iO2S84Q!#?%$7Q!#>|$7Q!#=[$!#<:$!#:q-7RQ!#:I17VQ7WQ7YQ!#9Wv!#HO2!#5E$1O2S85!#HT'!}ZQ!{:J!|`'S86!~m/}!{6=!{-%!zd&5o!&JA%!&Qu+!z/$!u1$7Q1df!$V>&S88!yi/!y]%Np!$%@$!t$$!yL~!yLU!#FS5Q84Q7B!#FR&AO3e!sM&7;!s5%g020>S89!sU$9g020iS8:g021QS8;g022=S8<Q5iO1Q8<Q7:O1S8=O3O3S8>g022eQ5iQ7:!tP-8>Q7AQ1:eO3g024HS8?!#|K1W!}@$!#|H3Rp+02Q!}a%!#|H<C!#H@%8@!~%$Q2]Q7@Q7:!wb+Mp!#}q$g!#J;+=O2S8Ap+02K!#|X/>O2S8B!s6,AO2S8C!tF9!#Jz%S8D!#|[/<!#|[%S8E!#|^/=p+02;!s@%Fp+02JQ8A!#|a/<O2S8G!s6,;O2S8Hp+02IOOp!&+z$hp!$##$jp+02T!#|j&g0262S8I!w{$f!&0\,!&CX4!&Cg4!sP-7!&Cm'S8J!#ks38K!s95Lg026US8MQ1@Q8LO2O3S8Ng027HQ8;Q8IQ2mQ2EQ8MQ2mQ1fQ!sk$2O3!sA&1fQ2AO1!sF-J!sF0!sa+2EO2O3O4S8OQ1mQ2Vg0284S8P!yx$!s+?g028a!&Ed$8QQ2J!#Hy%IO2Q8QO4!s8,MO2S8R!s;2PO2S8S!sv'!sf&Q8D!sd&!sQ+,2gpO2S8T!tO1!t?-K!sY&S8U!sl&2]O2S8V!t'4A!sP+W!t0-+02SO2S8X!u_7!sb'5g!uM0Q8@O2S8Y!t14F!u63+02RO2S8Z!s~98B!tb+[!s9&7:O2S8\!sP4GO2S8]!sS&^!#F[%2j!wk=!vB-L!t4+_!vv+s!vv$`!t64E!wI5t!sQ$a!u992b!t'+b!u9'?O2!sM4d!sM+c!t',Q2XO2S8d!t%1W!u0,OO2S8e!uI6J!su+f!w3/QO2S8g!w3:C!sZ+h!sX,NO2S8i!sR4HO2S8j!v$&!s$%!#32%!#4c$!&g%,!&Nj/8k!#3Q7O7Q5yQ1;Q1AO1S8l!t5$AQ8!tL$m!#g&$8lg029NS8nQ1GQ2hO2Q8mO3d!#gV&2:PS8oO2S8pQ!#gY%2;0S8qQ8NO1Q8o!sR&1;Q2Lg02<0S8rQ1DO2S8sO1S8tQ2JQ8sQ2RQ!s?$Q!~S$O4O2S8u!tR&tg02<\S8v!s{&uO3dg02=MS8wQ1:!~W%?4S8xg02@<S8yQ2V!zC=!s+%fQ8i!|M%!wb,!y/+!#8S6!%YH%!zI,!~_,_Q8VQ8[O4O4S8z!x6,TO2S8{!tL7!}{+i!}{1!tH8!%[w%O2S8|!ty9!#9n$>p!$94+!ts&S8}Q!#3M2!sa0p+0!&R7$S8~!zG%90!sF&7@O2S91Q!#4I$O4S92!~;B!#6Q%S93Q!}|5!#<$-=!#<$%!tv,94Q!~+,!}k&f0O2S95Q!}T&!}I3[Q8SQ8UO4Q!#4y:!uX+BO2S96O2S97!tp&8Q8eQ!#4b$S99!|Y'AQ!|:%!%]x%2!%]x-2i2Y1!$7j$YQ!#Al&Q8:Q8;Q8=Q8<Q7@!#W$%7?f0O5!#bW$Q21g02ACS9:Q1HQ7=Q1!&sv@!s%M}!#=;2!s$AS9;O1S9!&mv&2Q9;!s=%=O2Q!s=%!#_H$D!#cl%!{&$9O2S9>f0!#dB+!#lp~!#lpHg02Ac!#PX$p!#D%&O!u;&S9?Q!uH$!#_P$9?!s1,!s<-:!sd,Pp!#7J$!sd&@!sN$S9AO2S9B!#Pk-g02BT!s^,O!sc$!vY'!t'$!&Wr'9=Q1FO3S9CO1!s9'@!sa$lQ9=g02C5S9!s:$9=!{l$9AO!&Z~'g02CR!sB%Q5yg02D9g02D_!#{c'9=O2e!#S6$9BQ1dQ9A!sn&g02EEg02Ea!tv,Qp!#>/$!tv,S9EeQ9E!#Tn,!#aj12GJS9F!#_c&e!s+$f!#_l&YO2S9GO3Q7`O3!#`t'g02H6!s-&_!uy%O2!#`9$9H!#`U0[O2!s71ZO2S9I!s:&9G!sC1WO2S9J!tZ4^O3Q7_!%ei-Q7!$F8%}Q6sQ!u5+9G!tw1Q!t]3\!t],!t+'9IO3!sK1XO2S9K!s:'!#cL%Q7^Q7h!tR7!#bm5!#a`72!s<86!#SW%4O2S9LO4f6!#cG0!sC$6O2f6!#b6+S9M!s5/O4!#c4,!t+4!t<85O2!#5d$N!#c60!#U#Y!#]hF!#c&&!#fv%9O!#_kG9OQ7x!#_[%!{5%P!#c2K!s=9g02IH!u<U9PQ7t!#y&+O6!#`t+!#Wq?!#c~-!#c{&!uy'QQ7sO3!uT'<O2S9RO3Q7t!sW%g02Il!tJ'!sb+LQ!$pL$S9SO2O3Q9O!#a$+8!#dc}!tO%pO2S9T!x%IT!#h&R!tk\9Q!t`IQ!#\F/O7S9U!#ig`s!ws+!#iR2!#?m$VO3Q9T!#iJ~!#iJ%9V!uxIV!ux2!{+PsQ9QO3S9WQ7tg02JOS9X!s|$OQ9R!zD-!s$,!#`7@!#h7$!#h/$i2Z4__x4!s4$Zi2[4__x5!s4$[i2\4__x6!s4$\Q!#:i41bQ7~Q1df2!#<R'Cg02K2S9Y!#<V$!#@z'Q1Hf3f2!#A<'!#==%f7O2f4!#=-+!#ae+!%3p$f!%3o,S9Z!#b--4O2Q1df4!#bG%S9[!#iv%4!#iv17O2f8!$~N/f!$Ff$f8!#c''!tt&f6f7O2S9\Q21f8!ty$O3!#iy7!#j3C!s+$Z!s+$[!s+$\f0Q9D!#>r+Sp!#L+$!#40%]!va$p+02Up+02XQ9:Q!s;-!sT%f2f3fLp!$%T'p+02?O<!xK$=!#E-/S!#?x&21!#Bh/R!sC$!#B0/!u\%ei2]2H!$-4$]i2^2H!$0:$^i2_1!#dt$_!s+$!#edei2`!$6U&!$8G$`!s+$!#evYQ7>g02KOQ7=O1!#dU%!u}'!$/b&Q7>O3g02M:S9^!|J$>Q1D!$b66!#N9;!s+%UQ8e!#R1%Z!#N<8!#Pg1!#gD%!#ND,_!#R4+93Q8VQ90!s?%`!#R4+UO2S9a!#Oh9\!#R+CE!tC,!#P/7!$g-$p!#f9$!tk0bQ!#SS2!#OO3@!sW+S9c!#Sj&jO2S9d!#TO%O4S9e!#Q~B!#Up$S9f!#Q~A>!#Q~4g!#Q~4!sY%!#R+$hO2!#R-990Q8gQ8_O4!#T`DC!u]-iQ8S!#TR%S9j!#R$&B!#R$%J!#R$%V!$eS-!#O0%!#kc2!tV&!#U<3!#TJ6!u}&9!%:r$!uH,99O4S9k!#SUAQ!#i75!s%/!&v:0!#i@;!s55!s/%oO1S9l!#R\2m!s3/nO!#R|3o!s95pQ!#ie$9pO2O3S9qg02MVg02NBQ75!#iO&{!#iJ+!sk$!sQ$r!#iM&6!sD-n!#ih+11!$$w$9s!s@$mO1S9tQ8MQ9sQ9t!sj%uO5S9v!#i{$!y$1z!{q-!#[$<4O!#\L&!#Ze,Q2jQ!wg,!#aq2!wO4!'1y+S9wO1S9x!v?+2S9y!xM8O7S9zQ5yQ!#b3'9qO2S9{!#b3&Q!#b-$8kO2Q9{O3dQ!#av&Q8qQ9q!#aq-!#aY4!v1$O4O2S9|!#aY&Q8v!s^%9|!#aT$N!#c8$!t_%!tl$g02P\S9}Q!'\\%Q89Q9s!{+$uO3O3S9~Q1YQ2lg02QA!#ui$Qj!s-%RHf0O1O4i2a2bs!|N$aQ4O!w4$x!#ca$SHS:0Q1?O2Q2RQ!s1$g02T1g02TZ!xo$:Q9rf0!|c'!#433!#3A<!#9#%!%&_$!#3v&!}%,jO4S:1O4O5!~X%!uY$Q8!'>v'mO2S:2O3!~n'!sN$2VO4O!$'^$8Q8xQ8yQ9zO2S:3g02UJ!$q>%U!&<x:p!%m=$!s9'!&<X8p!%y[$!s9'!&<U64?O!&<,,4!&<;/4OO1S:4!&<19Q1`Q4OQ9~fn!#h0&~O1Q2JQ2~Q:4O!#X]$W8Q9~Q1!'+h67q!~I-:5!#D$$2|Q5tQ1`O1!se$Xd!yA%9s!y;$g02ZJQ1JQ:5Q2{Q1`!$>t%:5O2O5O5O:g02[oQ:3O1O;!$Fn&2]UQ4O!#rb$:6Q!$Fa42_7S:7p!%|Q$\O2S:8O2S:9!$FT+!$o&$\!#D='2\!$FC&!s{$:O3S:;dQ:;Q!#?%$!#G9%!#~U,:7!sX&4@O2!$F&$!s@+p+01F!t,$O2S:<!#`y+!$Fx%1E!st5f0!sW&Q!sW/yQ1:Q:9O!$FO&4NO2S:=!$-G$1E!$-G$1E!$Dv57O2S:>!$FE1:>O1S:?!$FE$:@!$COB:>Q:?!wY'?O!$FE2\O4S:AQ:@!tM,7Q!$Di-7S!$Da$:B!$DaCQQ7S!$Da&SO!$pf6:CQ:B!$F05JO2S:D!$F01:DO1S:E!tM&F!u_DDQ:!$u0&:E!tM46O4S:GQ:F!$F05KO2S:HO1S:!$gq,:!$gq$:J!$F,;OO2S:KO1S:!$g},:K!s]%M!t00?O2S:NO1S:O!sQ-!s7$PO2S:Q!$3W~!$3W$!$3M~!#Wg0S:R!$3MQ5pQ!$2z51\fnO2S:S!sU$!$2z~!$2z^:7Q:=!~V+9O3eQ::f0!$;N%_!sR&:6!#3`/D!#3`'T!$3<$_US:Ug02`=S:V!#5p%3S:Wg02`i!#6$&!tH+:WQ:T!$2r$!#F09!#<,%`Q!#K\'!#JI=4N!#AJ'!#J1&S:X!#AM$:1!#Gc&!#@g$!#Gc3!#F69!$0S1!#Ev1!s;-!%R`&S:YO!#EC2:!'T/3S:[!#EV%:[O2O3S:\g02bMQ:V!$/z,_O1S:]!#E;+!sn$!$0E,!#Et,!tD$!sA,!s\+:]!$0@%:^!#EC6!vq%!#P%0!vk%:9O2!#P1%Q9aQ!vf5!#E52LQ!#Dn+S:_O2S:`!w08!$$'$!#Dn':\O2S:a!#Dn19yO2Q:a!#Dn2:\!#Dn@!u\$O4O2S:b!#Dn-!s^$:b!su$!$#?%!#AP%!#T&D_Q8S!#T&%!#H['QQ8Y!#O~&:c!v]-fQ95Q9!$,J,!#Bn$2S:d!t&7QQ91!#S]CFO!#S]E@p!$:X$!#Qh,Q9!$/k94@!|7'8j!#U]&:e!$1WC!#W%%S:!#SBB?!#SB2!#F|A<p!$;\':g!#SL<cQ8ZQ93O4!#V'DD!tK+S:hQ8g!#Ux+:i!{#%CQ!z]%K!z]&W!#~N-!#~I%:UQ:VQ4NQ2]O3Q:9f0O5Q!#?M$!#>A$!#<x-:IQ!#<S1:LQ:MQ:OQ!#;^~!#;^L!#:m+g02c9!#ivZ!$j#+!#jKF!#<=+!#</I!'xR'1!'xR-!$rY+3!$wW/VQ!#<E~!#<ER!u3+!#H#%!u6+!s6&!u9,!sP0F!sP2!$uV+!#Du&!#<\$G!#J`%jQ21Q2\!s9$O2!%h>+!sJ%!$qB$mQ1DQ1FQ1D!%Ap+Z!#OX>P!#OXFO!#OXA]!#OJ/LO1S:k!s7,9h!&dcA87Q1c!xZ-2S:lO2S:mQ!']^8!~H$p+02Ep+01Lf2p!$I_&!%Gu+!#hP&Ap!#az$S:np!$HW&?!']Y'!w+&f3!#NH$!v~$f3!#kM%122i2b3Hpl!s3$bi2c3FRs!s3$ci2d2pl!{%$dS:o!w4,Y!w4?OO2S:p!w7ENO2S:q!w:<!v|/4@O1S:r!tA,!w0<79!vn>C!vs'1K!$rQ%L!vj+Ip+02G!vo&@p!#J/&sp!#7j&>!vo'!#R4%1Q2\!%GX$!#6Q$!s+%b!s+$!'%g$f0frfZp+01BO9!s>$_f0!$0$&!{7&!{s+!{<&!$~K%!w3C!v~>!vqG!vi,0!#@z,!$]M$!{,>78!v{K!st%!w$8!vqD!$_#+!vvQn20!%J/$10211000!s'$pB!#IY'DQ:8!#3e+E!#E%$!#Hi=!s+%!#A91!#Dp%<O2!#AA&:dQ!#?G&:iO4S:tp!#<r>!#gk<!#Hj4!s58!#Hs9!s8%!#G~$u!#H`2!'oD-:w!sD1!s$5S:x!#I8&x!#I8$yg02c]g02dI!#HT21fQ!sx$!$R151fQ!tH$!#gb,AO1S:z!#H%/!uS/9S!tZ5{Q8MQ:zQ:{!tZ%|O4S:}!#Ih%!w3'28!#]J$e;S:~Q19Q:<Q:gO3S;0!#gS?L!w142Q1vO1S;!v::!tb$;2O2S;3!t$7LQ9!v~-S;4O2S;5!%Qa1;6!y18!#J\2yO2S;7!#J\1:`O2Q;7!#J\3y!#J\A}!#J\&;8!#J\/yO1Q;8!#hL$eh!{^$!#J[H93Q8g!#H9%{!#Gp,|!#G?'!|E':f!#G?/:jO2S;9O2Q8h!#Jk0WO2S;!#Hp99d!#JkCG!#Jk&S;;!#Ge7!#Jn%Ap!$Iu&!#I<+!#L22!#Jn'!$T`&Q8]!~P&!#JkD!#Mj$S;<!#JkA@!#JkQ=p!$LY&S;=!#Jk;8hQ8XQ9f!#M<=!#Jk'E!#Jk+;>Q8Z!#MI%O!#w6%D!$g$$L!zh&X!#Jg37!}0%Q;0!#l-%:`Q89Q:z!s2$|O3O3!s?,:2O3!{p-101Q;6g02gOQ;0Q:_Q;2Q;4Q1m!~M$|!#8e%;2O2!s1'4O2O9O4Q;0Q28Q5yQ!%-?$!{m&!~X%;9Q;=O3f0O3!%\]%!sA+!#Z~-I!#[W&!w#/!%lQ$!wY$!sg&!$$]R;<!{t$QO4Q!{0,QQ;;!{|4!yE,Z!{@5!tr%J!#\r&;?O2Q:!|<2ZO2S;@!st1W!|-?J!|-,A!zU:!|-$Dp!$&D+!u,'!tD+YO2S;B!ym94M!|;+~Q9i!|;IX!z=&C!|;BC!|;L:sO2S;D!|/<:h!~M-Q!#4t&!u[/XO2S;E!u[9!|J+H!tZ+Q9aQ98!|G/G!{~%f1Q;3Q!#8N2p!$l5$!|a$[!$$p-i2e3KovpB112ef1!zz<H!zz7!%tH$!zz%S;FQ75O!+'#$!$zH$!$]=%i:S;G!%b9$S;H!sK&df2f1!#Q3&S;IQ1d!sI%!tP&;G!sG%S;J!sX$S;K!$8k%;KQ1d!$9=$!$O,'iW!sc%f!#Bq+001!up$000i2f1mpB012fi2g1n!s1$g!tw&;I!ur$f!s+$gf0g02j7S;L!~6$?O2S;MQ!s4&DO2S;Nf1O3S;OQ1dQ;MQ;NO2!#sQ%!sL%!vS/K!#Pq$;P!{h%Q!tA$df0!sQ0!vi%!%rl$O2S;R!sS%S!#5E%Uf0Q;Pg02j_S;TQ;P!#p8+6K!#rd-6M!#r\$;U!%c2CKQ6M!#56%6M!#r\3bO4S;VQ;U!#t'5NO2S;W!#qJ1;WO1S;X!#qJ$;Y!tMC;WQ;X!#6]&X!#qJ3:O4S;ZQ;Y!#rq5PO2S;[!tM3[O1S;\!tM&]!tMD[Q;\!tM'\!tM4<O4S;^Q;]!#rq5QO2S;_O1S;`!#qg+;_O!zf$a!#rq;UO2S;bO1S;c!s]-b!s]%dQ6<!%=]$;e!sD&7JO2S;f!%9fw!%8A2gQ7a!$SU%!sB4_Q7i!sB'!$So<!$R=&!$T#;mO4f2!$RGO!#^HD!$Fz$!$N{$!|r%g!$Ir&!|S$h!$Im~!$Im%;h!#`IG;h!$NI:!tIVg02lH!u}$!%3;'1Q2ZO1O3S;iO2S;j!%41/!vjExQ;i!#b4,!$JUHS;k!yf&!|g$f0!#[&%!{8$lO3Q8!$I;'qQ6UO1S;mf2O2!$JE$6UO!%2s4!$G`'S;n!#x7$b!#6D%b!xP$fLftO!%Sw$!#xC~!#xCN6Q1dQ;P!#8G0n!#7e$o!#8e+S!vF$d!uD&M!zn&pf0!#80-RQ;TQ;R!#6q5>O2S;q!$'v1;qO1S;r!#8@%s!#5JCqQ;r!#5J&r!#8@3cO4S;tQ;s!tM6OO2S;u!#6q2uO1S;v!#6q%w!tMDuQ;v!tM'v!#6q3;O4S;xQ;w!#8@5QO2S;y!tM3yO1S;z!tM&{!tMDyQ;z!tM'z!tM4=O4S;|Q;{!#8@5RO2S;}O1S;~!#7a,}O1O2S<0!#8@;VO2S<1O1S<2!s],<1!s]%3Q6<!%{/$<4!sD'}O2S<5!%K$z!#8F49KQ7j!#8F99JQ7b!#8FD!#8<64!s649LO4!#8N0f!sgBnO4f4!sU-4!$dR~!$dR29lO2S<6!#6<G<6!$_JQ!$^/|3EO2S<7O3Q<6!#;@~!#;@%<7!v?I7!$^/;!tIV!#:x$9W!tIH9W!#:x5!$^SP!s+$ZS<!%\{$!$^+,82Q1cf3!#g]-!$^C-!$\<-f2!$\u14O2f5O2S<9O!$\x,5!#;`$5!%@}0;mQ1Hf4!sV%:!sI$Q<:!#<+8!$\rCS<;!#YO$Zp+02]p+02Xp+02YfQp!#j;&=p+02DO!%i[$!#<S~!#<SS!#<%$L!#<%$<<Q;RO2g02lk!#X|UCQ;:!#X|%!#Wp'QQ;A!#X|<9a!#X|4;p!#T9$!#TW9G!#TW'S<=!#U?0]!s],!s+$!$Y5'!#Y77!'7\%O!$-+?Gp!$[5+!#VW3\!t>2!#Y1+j!#VJ'7!u?<F!sz-!#YQE:!#da%!#YN@F!#bcQ!&Fn$O2S<!$XT2!tM/<=Q!#[l+Q!#^R&!v%/[!v%;!ue+K!tc+Q;EQ;>!#YW-JQ;3p+02R!#Y>%^!#Y>-!#@I+:N!#C2-:P!#C&$<?!$EACNQ:P!$EA&P!#C&3dO4S<@Q<?!#C&5PO2S<A!#A[1<AO1S<B!#A[$<C!tMC<AQ<B!tM&<B!#Ru7<DQ<C!#C&5RO2S<E!tM3EO1S<F!tM&!%j7C<EQ<!%j7&<F!tM4>O4S<HQ<G!#C&5SO2S<IO1S<J!#BK,I!#BK$K!#C&;WO2S<LO1S<M!s]-L!s]%N!t00GO2S<OO1S<P!sQ-O!sQ%!$3Tqp-0!s%/!#9s0!#CQ7!%':4d!%&4+^!#T{,!s/%hQ!%g1%<R!#|U$!#Co1!#CmE!%$h21!#Cm&!%%v09Mf6!#CV$!%%g/!sL+9N!%%Z6!sg%m!%&C2!#V5b!#Us$zO2S<SQ7x!#Ax%<6!$xqO!#@|?S!#W?+!#W4+DO2S<!$y{bg02mJS<U!sB7f8O6!#ABAV!$~Jh!tN:9!tNDT!#D5:!w,X6!$~5<`O2S<VO3Q9V!#G+b!uc::!ucC<V!ucS!tNP;!tND!%+#;!sx:<O6!$~s-!#GHT!s+$[!s+$\i2h4__p!%hb$hi2i4__p!#X4$ii2j4__p!$]X$ji2k4__p!%#Y$ki2l4__p!%#Y$l!#5YD!#GS$Hf3f4!#H;,6Q;lO3Q1bf8Q1cf4!#Hp1f:Q1df7!#Ho07!#Ho15O2f!'tR&f=Q1df6!#Hd+f?Q9ZO2fA!$~FC0!$~RN!s+$h!s+$!,=m$j!s+$!,-&$lf0Q9!%z,%!#>F$2!s3+2^!s3/Y!s3/[O2!#G\%dQ2\!$~}$Yp!#Iv&[!sc$!sD$fGfNfRp!#Iu&>p+02EfvO!#IX$!#I|~!#I|M!s-$e!s+4_!yF$eQ!#s9%FQ8oO!#t/2Q;H!s=&cf1f2O2S<W!#s|%<XQ1cf0f1O2S<Y!sU'J!sU$S<Z!#sv%<ZQ1cf2f3!#sv,mn!#sv>!td$7!s+$!#PK&<!xe%7!s+$8Q;OQ1cQ;NQ;M!#a^+o!sR$c!#r}1<!$&[$<[!#ad,:nQ;T!s+$VQ;UQ!#p<$!#ns-;`Q!#nN1;cQ;dQ;eQ!#mns<8Q!#Pj&!yw$\p+0!%gd$XfPp!$p\&<p+02C!#Pj~!#PjXc!ve$Q!wL+<[!wL%Q<>!#ew/<<Q;T!s+$tQ;sQ!#c5$!#al-;~Q!#aG1<2Q<3Q<4Q!#`gs;kQ!#jC&c!~D&c!#jC$Mfu!#jC~!#jCXcQ;R!{-$p,5L_bc4!#4+&!#W-$\!#4@'Z!y[$Q96p!#WE&!y^$Vp!%5#&Tp!%4D'Q2np+01Up+01Tp!+7:1+01Pp!+J41+01Lp!+Ia'O<S<!tG$!za$Op!%nW0p!&lr1+02Hp!&qn1+02DQ<>p!$L<'p+02?g02nNS<]!+q<$!#6b$UO2S<^Q1!+hm%2RO!+\}5!tn$!+Hh7S<_Q!&oK-^!$L9>T!$PGFS!$PGAk!$PG/Z!s40j!$H==S<`!tx2!+$99!wq$!+#t2S<a!u^3!'sQ/!xI$!'g'0S<b!t?3!'g{/p!$SQ%!sY0cQ!'dM&2^!']_TS<dQ1!'J<+!yw$O!&A|%1N!'Tk%S<e!sK3M!sK+M!#?~-S<f!sP3LO2Q1d!s0$!%{&&<g!#:n%1!$Ku&HQ3L!tJ&O3S<h!sh0O!sh+O!'?/%S<iO2S<jO2S<kO2S<lO2S<mO2S<nO2S<oO2S<pO2S<qO2S<rO2S<sO2Q<!'7{,^O!'6F&2}Q2L!#:x$O2S<tQ2R!#;-%5UQ1JO4Q2}Q!s=/1H!vm$6FO2!s2+BO2!sO7Q3?Q1fQ;1O1!sS$!s6&12!%u`&2O4Q3@Q<t!yN&3!'+F'^O3S<uQ!'1S3!s>$v!y?25Q!y?,68p!}]%!{N+!'>l-!s:,4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22ra!'AB-!s$@4S<wQ!'%X-^!&}A&S<x!vx21!,?i42!s+-!s8-!$O\2!s$1!ty'9!}u1y!#3$/aQ5YO4S<zO2S<{O2S<|O2S<}O2S<~O2fSQ<]Q<uQ<~fO!s1$vQ<}fK!s1$wQ<|fG!s1$xQ<{fC!s1$yQ<zf?f!#a1'O4O4Q<^eQ<]!#7f,<!+y_$!sX$_Q<rf{!s1$`Q<qfw!s1$aQ<pfs!s1$bQ<ofo!s1$cQ<nfk!s1$dQ<mfg!s1$eQ<lQ!#`l$!#_K$!#^&-<JQ!#]]1<MQ<NQ<PQ<!$}y~!$}y~!$}y+!$1:$3K!~6$!#Qi$S=0!#Ql'=0!&2PMcf0!'dl,!$cF&!s8%!#NM-!#Aq$efzO!&2@~!&2@Q!xw$fQ<k!xw~!xw~Q!$o:/Q:R!$mxI:m!w`5dfv!w`~!w`YgQ<j!w`~!w`~!}B$}!#\v+!&<2R!'^M%!%/r6cfr!wo~!woYhQ<ifW!#6L~!#6L~!#6L_!&J&-1!,U7$!&J/,=1!#6T+1!&A~Rx!#6T-df1!s8&!y%5ffm!y%~!y%T!#=\-!#=h/1b!#Na&Q2qQ<\!#EE$!#Na?!+pk$p!+Pl1!#Q6N!+|iG!#OG<Q34!tx'!s<&!+^w<!sN1!+^w?<\O1S=2!+^z9!sD%3!+^}9!sD%4!+_$K!#Oz<Q3D!u''!+Ps;2!+DM6!s[4!t?4!+8w3!sY9!#O@0Q2P!uT&5!#e/$=5!'}16=4!sD&!#h=2!sI-!s7$dQ=2!'mq3=3!#O1$Q=5O!'gS2!tK%6!sb&6!+7L3!s$1eQ1EQ!#Wy$^!{$$Q1FO4ep!$eZ'p!'U01!#5w~!#5wM!&Pt6!#xQ&!&rP'O4S=7!#E]~!%t4+S=8O7S=9!#6&+9!$LBI=:Q!#hI'5oQ<Y!#6/'<W!#6$0!s+$WS=!#de%dp+02!wp$OO!&xR$!#<<~!#<<M!y8~!y8a!x{E=!%|=+=!$QKJ=<!t=&<YQ!#m;&!ww1=!ww%c!ww+N!ww~!ww~!ww~=<Q!vE'`!{C+M!vE~!vE~!vE~=:Q!~]'!vE$ap+02L!~]~!~]~!~]~!#GhX!#VtJ1h!#Vt'S=>!#37+>!#GDGcf0!sh$!%;+%h!#G45!xJ%K!#M:~!#M:T!#7|~!#7|~!xHGx!#=_-?!x@,?!#8QH!#=W&d!#~T$!$s[$2!#=S6!xM-cp+02J!}q~!}qTp!+1<++020p!+8%1+01lp!+?k1+01h!y1~!y1&!'C]'`O1S=@O2!'CZ+=!+6>%!'CZ'=@O2S=A!$Qa0!'CW/=@!'CW2!'CT/!sb0!sC$!$AtJ!xu'!s%$!$o<2^!$Ae3h!&GJ%!$on:dQ<R!$^NJ9L!$^&2n!$]L[!$7X96!$<_CQ!&=S~!&=S/!&?@%4O2S=B!$Z8G=B!$>Ln9O!$>L6sO3!&;4$=C!$>Dw7O6Q!&u-/!v_W=C!v_$u!u=&=BO3S=D!vbID!#[r22`!#[r/!$=b_h!s+$i!$<k6bf4Q:lO2Q!&;n,!&~P%f8Q!&~;&1cQ<9Q9!,d6%9\!~$$O!$]IS!s+$!$;]%f0!#{d'2!+e:%!s3%]!$:y$[p!$,_&]!sI$fTp!%5r&@p+02GO!uv%!#8,p`i2m!&9z%7!%I,$m!s+$!#8E\1ep+0!#~9$Hp+01GOl!sB$!$;B;!'C|%1!%:;$f0!'Cy%!sJ%TOBi2n2Rx!s4$nOBi2o3sf!uK%oOB!'@y/9p!&%'&!%m~+!$>D%oi2p5R!'nQ$212pi2q3Rfw!s3$qi2r3Rs!'Oj$ri2s3SSP!tj$si2t3GOT!s3$t!$;w$!%L`,121!$;u,_i2u2S!sR%u!sR'1!sR<v4FRhi!s4$v!t$+1!sT;w2WM!s2$w!sREx2MU!s2$x!sREy2MI!s2$y!sR=!'ym<7!&|K3!+?5%+024!+8>=g!#[w$p+023Q2]Q5HQ5Ip!#>q0Q54!+8S$1oQ2bQ5GQ5`Q5E!$_l-1`!+'@6ap!+Hp$!t-$1nQ5\Q2dQ5]Q5Fp+01mOOfc!+>D%l!$^F%8!$^F-ei2z3H!$Ix%zi2{4Hpf!'r_${!xEE|4Hpl!'IE$|!wEC!s+$b!wkE}4Hpre!s4$}!sTE~2WF!s2$~!sRD302B!sR$30!uP+!sR<12EB!sR$1!sRE22E2!sR$2!sRC!s+$c!sxE33HFt!sy$3!sSE43FR!|=$34!uzE52F!{i$35!{iV1G!+Wi3!y|$Ep+01D!{i:fv!{f+1CQ2]Q3O!sK%fk!s;%!-16$p!&vo+fiO2Q3Sf~Q2bQ3PQ!,sO&!s|0s!s|%!|0+fo!|,3fpfnO2O2f}Q3SQ2dQ3TQ3af|OOQ2eQ2rO1Q2hf{!{|%1H!{|0!vM$!$D|$!$R_$4i362!wZ&6i373!|4&37i383!{k&38!sR$di396prefi!sI%9i3:2!|q%3:i3;4jk37!s4$;i3<4jk1!yU%<i3=3jk!t?$3=i3>3jk!sx$3>i3?4jk4!x5$3?i3@3pad!s3$@!-H$<i3A5K_padi3B6K_jk40i3C5K_jk8i3D!s/$3i3E!sB$12i3F!s0$37i3G4K_p1i3H8K_!u@%i3I4K_pli3J5K_plzi3K5K_pfxi3L4K_Ftn0112f0101<113A13B13C13D13E13F13G13H13I13J13K13LfL!tu$3!w2/i3M3Leb!uP$Mi3N3Hep!s3$Ni3O3Hl!vG%Oi3P3Hl!vp%!#:[$6i3Q6Ha8iff!s<$Qi3R3Ha!v]%Ri3S3Ha!wj%Si3T3Hn!s3%Ti3U3Ht!s}%Ui3V3H!$XN$3Vi3W2H!xw$3Wi3X4ALLW!s4$Xi3Y3Hr!tf%Yi3Z2Hr!s2$Zi3[4Hrzm!s4$[i3\3H!s3&\i3]2H!tB%]!u#$9i3^4Hlo!sa%^i3_3Hlo!s3$_i3`4ZERO!s4$`i3a3REL!s3$ai3b2L!#4H$bi3c2!tb&ci3d3BIG!s3$!y/$24i3e5ebuf!yK%ei3f5est!u-&fi3g4!s5$B013gi3h2!v{&hi3i2!vz&!#=H$5i3j2!vi&ji3k2!vN&ki3l2!vM&li3m1!vL%mi3n2!un&!%HJ$Ui3o2!tG&oi3p1!tD%pi3q1a!s1$qi3r2!uu&ri3s3big!s3$si3t2ws!s2$ti3u1K!s1$ui3v2fc!s2$vi3w3x3!u$%wi3x3x26!s3$xi3y3x19!s3$yi3z3x1!s@%zi3{3x15!s3${i3|3x14!s3$|i3}3x1!vS%}i3~2x!}b%~i402!&^V$40i412!&^p$41i422!'He$4!{+%fo").
Qed.

End FmtFp.
