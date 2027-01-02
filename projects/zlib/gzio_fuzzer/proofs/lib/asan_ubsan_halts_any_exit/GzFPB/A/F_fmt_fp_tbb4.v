(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/B/F_fmt_fp_tbb4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 55 of its 392 lines of code are new or changed and 54 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Spec Require Import Prelim SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.SF Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.P Require Import FmtFp_split FmtFp_splitR FmtFp_splitH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import F_memset F_memcpy F_fwritex F_pad F_frexpl F_divtf3_main FmtFp_facts FmtFp_facts2 F_fmt_fp_lib F_fmt_fp_calls F_fmt_fp_pre F_fmt_fp_pre2 F_fmt_fp_pre3 F_fmt_fp_pre4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.Lib Require Import ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import R_m2s I_consts I_qck F_achk F_fpA_kit F_ifrexpl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_fmt_fp_tbb4 () := KReplay.lz_vm "#$SZI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit5GzFPA3Lib5Fcsr05fcsr0!t$lB1A<F_fmt_fp_pre4midK00!uP<4list!sF/!w$4Z00C;!tjk=!tj+tbb45FmtFp4midw!xQ>Z01C!v;d4GzFP3Lib3Arr6u32arrC!x;n6ImageA5bsegsC56Stdlib6ZArith6BinInt1Z3addC!{V@;bv_unsigned!v2@3!{8G1!xf25Logic2eq!y$>3nat00C!{q<lengthK!se@2!sEA!te93and00!vZ<2le!sB>t!y9j4Spec6Prelim4znthC!}Nvlib4wval!xO@2!x&9or!vB>3mul!sC=opp!sC=powC!w\8not!s\=sub!sC=lor!w\o!#34$5CHR_f!ty9iff!t\<4land!#5]<bool!{\>3orb!sC<4neg!u}>eqb!u}u8ALT_FORMC4!tF&5Lists4List9nth_errorC!#9Lx6K_jk12!uj<6to_nat!~d<!#<>&1!#5c@7Z_to_bv!w}=prod00!v}j1P<!vz$_splitH6ffp_H4!vaz8K_prefix!t-z4K_plK!vWA!#<Fn4Exec3evt!#>k~Fp;!uX'ost!u4n6MState2MS!s{n5Frame3mkR!xR}FtC!#Eis3fcv!}qD2C9!tFc6Common8PropExec7seg_romC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK!#G]~1!#Fw~Fp4finv!y1z5K_pad!{3n2FP4frm0!wcA3Sem7reg_ge!}Uo4Step8rw_cells!#5+<list02I!}ynCells4cell00K!s~y1!s~z5!#>;~40!zw}jk8!{|~lz!t'~fx!#39~Fp2Fp!{dB!yd{2!x^~k3!zi~k37!t+m9F_fwritex5wfile!u-wlib2zb!#>q|p!#YEoMem7mem_!#:ig!#Aq15munch!|`~tFp3Wfp!u/uwmono!u/~tFp8hi!#;U$!u4t3stk!#=Sto!t|k!}B,X_Layout7got_ssp!t&w9ssp_guar!#B'n7ZBridge7zr_word!#Wu78eq_ind_r!#U9'9micromega;ZifyClasses7rew_!#XI>6of_nat!smB5mkrel!tX87iff_sym!t034Znat5Nat2Z7inj_iffK!#]K7eq01!t$3Peano2lt!s{>6inj_!sH@9is_nonneg!ut<>pow_po!sN'!#_<74True!#_>=:pow!sf+!vd4:ZM!vo,!s_$!y4$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKi!#^W>uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!#jD-!uO81!v6<8B!t\&C!x_@CZ!sT$Checker_soundK!#bD@1!sxA=!sx0C!y;<4find!#T3t6v_addw!#`#@8bv_swrap!#5juBinr64!#ok'_lit!t4v6zr_litK!~+M2!z0D5Psatz06!sOK2!tLN1!s{K4!|J>3Pol!sp8!#3~+3!sD@2!~FF8!}sE2!}sI!~eF3!spI5!spE7!#\dH4sext!#XRD5alu32K!sN@5Instr5aluop01!szFlow3!#_]u6w!~P%!|sm8StepFast;sf_evt_stepK!$'nC!#l|AD!#l|%_obligation_1!w%Hinstr0=K!xPItree02!sSO!x'<?!s<2>!sc$!sE+:fetch_wor!#9&B2!t0Z8is_ecallI!vFM!#`qA7DecodeC:d!s-$_any!yQw8sf_congTK!upY>machine_result01I!snY=!sn'stat!#DR>6modulo!#=G59SatDivModCZ_mod!#Dx%!#F7B7div_mod!#yP<div!sC<=mod_pos_bou!#Cf=:comparison!$5~-!sL>2K!#Gh<!#VXn9LiaTuning9zify_done!#;wM3!#;wJ5!sOK7!#;CE7!#9_D!#:&E4!#Kk75False!#{4k2SF;SFW1_lemmas:swrap32_eq!#Oj76!#QD$!#6nM6!sRHmsize04!#3Iv?sf_install_loa!$68A6bv_!$6]C:bv_extract!$13=N!#8`L6BvBase@le_bytes_to_wordI!#>MC4core00K!sOJ1!#@nH9bvmap_s!#quo!wX0load8_direc!t2x=sf_addr_ztobv!#Aet9b_addsex!u4x6!u4$1!t%w7sf_refl!v1u5v_xor!$69=xor!#GZH64!#GZM6!$#iualu_xor!#5=M:!#8eE6!svN5!sRG;branch_cond03!~9I6bv_lts!#C3~!zvx<sf_!ue&pc!$>l=t!$<2<6ltb_lt!#8&@9bv_!#Vr$!#VnnSFModel;!#Wt%of_Z!#>?D6!#<q79False!#<t$!z1D3!v'Age!#CM73and01".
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
  Proof using .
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

  Hypothesis L_bc4 :
    forall m (x1 x5 x6 x7 x10 x13 x14 x15 x16 x19 x26 x31 : word) (fc : fcsr0) K
      (ws : list word) (big : list Z) (lo a r rp z zm e p2 t2 a8 palt l estr estrp : Z) (ebuf0 : list Z),
    midw K m fc 0%Z ->
    u32arr bsegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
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
    evt bsegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) x10 (Z_to_bv 64 (Z.lxor (K_pl K) 2147483647)) (Z_to_bv 64 l) x13 x14 x15 x16
               (Z_to_bv 64 estrp)
               (Z_to_bv 64 p2) x19 (Z_to_bv 64 6442328) (Z_to_bv 64 (K_pl K)) (Z_to_bv 64 rp)
               (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) (Z_to_bv 64 (Z.land t2 18446744073709551583)) (Z_to_bv 64 (Z.lor p2 a8)) x26 (Z_to_bv 64 p2)
               (Z_to_bv 64 fl) (Z_to_bv 64 t2) (Z_to_bv 64 a8) x31)
          (K_Ft K) (Z_to_bv 64 0xc05f0) fc None m (seg_rom bsegs)).

  Lemma L_bb4 : forall m (x1 x5 x6 x7 x10 x14 x15 x16 x19 x26 x31 : word) (fc : fcsr0) K
      (ws : list word) (big : list Z) (lo a r rp z zm e p2 t2 a8 palt l1 l2 estr estrp : Z) (ebuf0 : list Z),
    midw K m fc 0%Z ->
    u32arr bsegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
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
    evt bsegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) x10 (Z_to_bv 64 2147483647) (Z_to_bv 64 l1) (Z_to_bv 64 l2) x14 x15 x16
               (Z_to_bv 64 estrp)
               (Z_to_bv 64 p2) x19 (Z_to_bv 64 6442328) (Z_to_bv 64 e) (Z_to_bv 64 rp)
               (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) (Z_to_bv 64 (Z.land t2 18446744073709551583)) (Z_to_bv 64 (Z.lor p2 a8)) x26 (Z_to_bv 64 p2)
               (Z_to_bv 64 fl) (Z_to_bv 64 t2) (Z_to_bv 64 a8) x31)
          (K_Ft K) (Z_to_bv 64 0xc05e0) fc None m (seg_rom bsegs)).
  Proof using J256 L_bc4 RIP IFX CTX0 CKB0.
    ltac2:(KReplay.run1z (kr_t_F_fmt_fp_tbb4 ()) [] "#/'ep%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3p'4g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q!sP%<O1S1=O1S1>pB1!tC$?Q1:!s%Ag002]g0047S1@g005US1AQ1:O1Q1Ag0065S1BO1Q1B!s%OAQ1BO1g006SS1CfBfOfCg0086S1DO4g008Tg009jS1EfPg00;CS1Fg00;`S1GQ19p,2spO2S1Hg00<JS1I!vL5<hS1JQ16O1!s$02S1KfB!t3$=MS1Lg00=gS1Mg00>FS1NQ1:fCO2g00>fS1OQ!s%~!s%~!s%~!s%~!s%3g00?ES1P!{Z%QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[!xj2!s$FS1\!s/']O1!s$~!s$FS1^!sKE!s$1S1_O3Q1LQ1MQ1NQ1BfCO2Q!s;%Bg00?dS1`g00@?S1afDf0!{P$@[S1bf0f?O2O2!sd$Bg00A7S1cfFf1!sJ$BOfGf1O2O3!#3C$i201ipB1120!~1$af@f0!sd'Q1c!sT%Q1D!sW'!sR'`Q1aQ1DfEO2Q1afEfD!tD%afFfD!s/'BO2!sP,!s<&DfC!sP'Dg00CkS1d!~L$8O1S1eO1S1fO2Q1bfHfE!u&$DIS1g!t`%fI!tY$!s3,!sa%J!s+'!s%%!#6\%hO1S1i!vt+3!uM'fIQ1FQ1Kg00DcS1j!sl$4O1S1kfJO2O2!w,$!u/+Q1cfOf0O2S1l!tg$Q1l!tG'!s%;J!s+-!th+!tw22!u'12Q!u#%mO1S1nO1!s$V2O2!we/g00E@S1og00E]S1p!u''!v=&q!u;-J!s?/rO1S1sO1S1tO1S1uO2S1vO1fH!w]&Q1v!x0%!xH'HO2S1w!sB&pQ!t$&JQ!sk%xO1S1yO2S1z!s]+!sS'!tO%!xc${O1S1|!sH%bfPfM!xj$F:S1}!zL,Sg00FSS1~fN!sc$3!ul%!y'$O1!z`%Q!sW'g00G0S20fJ!sR$7O1S2!{l%GMS22O3O1Q1afOfR!y0+SfR!{O-!ss$!u['JO2S23Q1a!su&5O1S24O2!sw$He!sg&K!z^-g00I>S25p,2flQ24!tv'!t;'Kg00I\S26!sR%J<S27g00JYS28g00K7S29fNQ1DO2O1Q28Q29Q!st&g00KT!sv%2O1S2:O2!v-'Q1Dn010!s#$20000!|=+K!{]$F!sO'fOO2fL!{T%!u['K!wD%KQ!wr,23Q1bfJ!xG-8O1S2;O2S2<!#3p'!#4V&JO2Q1[O3!wK+Q20fRQ21O2Q!w9'`!t>'!tV&NO!~l$!x@%sO1S2=!y?+!u/$M!u/'HQ1I!|J-!|z2!z}%2>O1S2?O1S2@!|&/S2AfN!~:0!~4%Q1bf0!zH&!sb%BO1S2CO2S2D!uT&>g00LoS2EQ1=g00MMS2Ff`O1g00NkS2Gf1O1O3g00OKS2H!sK%OmS2IQ1<Q1cfNf!ze$!#6u-11k!}b$!}l'!z&$LQ1;g00PSS2J!#B=&Q1BO2S2KO1S2Lg00Q3S2Mp,2o0p,1w!x|$fSfTg00RPS2Nf^!te$T0S2Of^O1f\fZfYfWQ1FfP!xa%fNO>Q2HQ2Kg00ULS2P!t:-p,2o1p,3retO4O2S2QO3Q1@Q1Cf0fmfaQ1DO4!xL0V!xLA!|k$afRQ!xD3QQ1FQ2AfR!w[1S!w[$!wA,Q!w<$Q2Ff4O1Q!w2'Q!w,$Q!w$+R!w$3!v{72LQ!vY4WfXQ2Nf!|p$Of2O1f`f^f]f[Q1FfTfSO2fPfRO>Q2Q!xP$UlS2RQ1Eg00W@S2Sp,2m0!w9$XjS2Tg00Z?S2Ufo!tj$9Q1KO2S2Vp,2gpp,2tpfnfmflp,2sp!sI'FQ1KQ1jQ1kf_!u<%fk!sB'd!#8q,!s%kiO1S2WO1S2X!#9>7!s$@S2YO1S2ZO2S2[!tt%fUO2!s0&TO2fjfifh!s6&R!s@+YO2S2\fg!uO-2!#;K02!s+4J!~B1!s/'!}X%]O1S2!#B9GS2_O2S2`!tX&Z!tb+]!s0'!wJ0\!wJ%!s@&25fX!wM72!s84!s%d2Y!uBE!s$ES2a!u5/0fYfW!yj$fQ2\!s<%!{a$O2S2b!v#&X!v1+WO2feOOg00[TS2cf3O1!wx72!uw4!wl/!s%$!wg%d!to7eO1S2fO1S2g!s=+2S2hg00]0S2ifd!|`$^FS2jQ1:O1S2kfpg00^hS2lQ1EO1O7O3i222HH!~H$2i233EBR!s3$3i242MV!s2$4f_Q1AQ1=O1S2mQ!s%2!#R00g00`BQ11Q1rO1S2nQ1:O2Q1Cg00`nS2of;f:f9f8f7f6f5f4f3f2f1f0O<p+01Efx!#5s4m!#5s@i!#5s$i!#5s3h!#5s%i!#5s0j!#5s:Q2of?f>f=f<!tt3O<!#66=i!#66ZnfoQ2NQ2o!tA7f3f2O<S2pO1Q2OQ2pO1fwfuftfrQ1FfkfjO2fgfi!#6U%Q1`g00bLS2qp+01Hg00coS2rQ2o!uI9f3O<S2sO1!vQ$g00eLS2tQ2if{O1!w-&0Q2nO1S2u!wV,1GQ2n!v`%=O3O1S2v!s@$:g00f_S2wQ2cQ2of@!vi9O<S2xO1f!x?$wp,1Ff!zu$y!vZ1!t`%gIS2zQ1E!uG$!#@K,!|P55!{z%{!|//|O2S2}g00hbS2~g00iBS30g00jZS3!}G+DO2S32O1S33Q2~Q!sG$l2S34Q1]g00mJS35Q!vE&!sF$Q!sb'p,1wO!s`$6!s@5t!s@%7!s@'4Q1Wg00nhS38!su5bO1S39!s7-`O1S3:!s}2g010ES3;!sf$S3<!#FQ$!sI31bS3=!sI&>!sI6!yc$!sD$?!sg93?S3@O2O1g014`S3AQ30O1O3S3BO3!s$64Q1`Q!wnAJQ!#Dv13C!w3'15@Q!wF%D!vJ-Rg016XS3E!vJ'!tT+!t?62A!s`-[!~#$!s[3!tr=!#;t02BO1S3FO1S3G!t}/H!t0-\g0185S3I!t59g019SS3J!t7%3@p,3fl0p,2j1p,2j2p,4lbfwp,1Bg01:mS3K!~u$O1p,5junk0O9!#5;,DQ2N!wv&LO2Q1aQ3LQ1d!#H5$3M!#5H'!sT'3?!sL&?!#OC0!sI/<O2Q1bQ3<Q!#KD&!#61%Q3>!#LK&!#?%7!#:V74O1S3NO1S3O!xR-!s$2S3PQ3!#M?0g01<GS3Q!uT&R!tc&R!#Ry%!s$9Q2RQ1EQ!#Db'Q2TQ2U!xv&!#DP,p+01Gp+01Fp+01E!#DY:w!s|%p+01DQ!#Bi'm!#=`'lO2S3Sp+01Cp+01Bp+01A!sB&j!sL+qO2S3Tp+01@Q!#AX'rO2S3U!s3&uO2S3V!tO6tO!#A^1pQ!#?a2qfoO2O2f~Q3TQ!#?T'pO2S3W!s3&oO2S3Xf}OOf4Q2hQ2if|O1Q2kp+01IQ!#>,,f2Q!#8o$JQ2rQ2x!#8M%Q!#8H$~O!#8H%2uQ!#7~&Q!#7y'CfBfA!#8#4O<!#7v&!#7k4!}&,KQ2}!|S'3!|\-]Q35Q2o!t#7f7f6O<S3Y!#6+-!#6j'!#6Y/Q38Q!sN1!#6L'!#6D2Q3;!sQ$S3Z!#5t63=!sD&[!#6:9!sD%\!sD$!#5hGKQ!#5D&Q!#5:0Q3E!u''!#55<K!#555!s[4!t?4!#4^/Q3I!sY:!#4T$K!#4T@Q!#4OE!v3%]!#4%%]Q!#4G6\!sD&\!#4G<Z!~b&Z!#4G4[Q1FQ3PQ3]!#3K/Q3Q!tK&^!sb&^!#3F@!{R'!}d$!{U@D!{W9!{UIL!{UB!|X8f7O<S3_!{UJ_!{UM_O1S3`!{U;!sD$a!{U;!sD$b!{UML!{U@_!{UBL!{U7_!{U@L!{U7_!{U=L!{Uf!v3$c!{7&c!{U8b!sD&b!{U=`!zq&`!{U5a!{U'c!{U5!tK$d!sb&d!{U>!#;s<L!#;s3Kp+01!v>$I!#;s:{!s|%p!#<[$[Q3TQ3Wp!#<W0!#:/%nO2S3eQ3Vp!#<H$!#;[&vO2S3f!s3&yO2S3g!t76x!u5'!#;[&t!#;[3ufs!tZ'CQ3V!#;^+tO2S3!#Y0&s!sH%BOOf8!#;^$p+01A!#;a'M!#;a/0!~x,B!~x@GfFfE!~~5!~xIO!~xBE!#4#8O<S3i!~xJi!~xMiO1S3j!~x;!sD$k!~x;!sD$l!~xMO!~x@i!~xBO!~x7i!~x@O!~x7i!~x=O!~xf!v3$m!~Z&m!~x8l!sD&l!~x=j!~<&j!~x5k!~x'm!~x5!tK$n!sb&n!~x?!{A;H!{C9!{AIP!{AB!|D8f;O<S3o!{AJo!{AMoO1S3p!{A;!sD$q!{A;!sD$r!{AMP!{A@o!{ABP!{A7o!{A@P!{A7o!{A=P!{Af!v3$s!z{&s!{A8r!sD&r!{A=p!z]&p!{A5q!{A's!{A5!tK$t!sb&t!{A<!#;9<P!#;93Op+01Np+01M!#;99p+01@!t#%p!#;|$[Q3VQ3hp!#;x0Q3UQ3gp!#;_$!#;2&zO2S3u!s3&}O2S3v!#;25|!u-'!#;2&x!#;23y!#Q]$p+01GQ3g!#;2+xO2S3w!s3&w!sH%FOOf<!#;2+E!#;2'Q!#;22!~]7JfI!~a7O<S3x!~`GS!~`B!t+8f>O<S3y!~`Jy!~`MyO1S3z!~`;!sD${!~`;!sD$|!~`MS!~`@y!~`BS!~`7y!~`@S!~`7y!~`=S!~`f!v3$}!~B&}!~`8|!sD&|!~`=z!}|&z!~`5{!~`'}!~`5!tK$~!sb&~!~`=!vC/T!zN?3x!z1Jx!z1MxO1S40!z1;!sD$1!z1;!sD$2!z1MT!z1@x!z1BT!z17x!z1@T!z17x!z1=T!z1f!v3$3!yk%43!z1742!sD&2!z1<4!$,z$Q40!z1441!z1&43!z15!tK$4!sb&4!z1:!#9i<T!#9i3Sp+01Rp+01Q!#9i=D!t#%p!#:T$[Q3gQ3wp!#:P0Q3fQ3vp!#:4$!#9i&~O2S45!s3%p+01BO2S46!t39A!u4'!#9o&|!#9o3}!#OY$p!#[j$v!#9o+|O2S47!s3&{!sH%JOOf@!#9o+I!#9o'U!#9o2!ye'V!#8{ALfK!#:/6O<S48!}pI!sN1!}p@!sQ%!}m8!sA;2O!sA,!}gHW!}g?2ofM!ui9O<S49!~+BW!~+6!s[4!t\4!~+4!sY9!~+%W!~+e49O1S4:!}f&:!~+72O!sL&;!sL&;!#9?<;!sQ&!#o6%4!#o65=!sI$!~A':!~A4!sg%=!sg&=!~A;!vV/X!x4BN!x69O<S4>!x4BX!x47>!x4@X!x47>!x4=X!x4f>O1S4!#sn%4?!x4;!sL$@!sL&@!x4@!sQ$A!wK&A!x48>!x4,?!x45!sg$B!sg&B!x48!#7M<X!#7M3Wp+01Vp+01U!#7M=H!t#%p!#88$[Q3vQ47p!#840Q3uQ46p!#7p$`!#7@+CO2S4C!s6,FO2S4D!t69E!u7'!#7P%p!#t3$!#7S0p!#tM&@!tb'OQ46!#7Y'!sZ$O2S4E!s6,@!sN%NOOfD!#7_+M!#7_'Y!#7_:Z!{hBPfO!{l7O<!{eB[!#}a6ofQ!sw9O<S4F!|&@[!|&7F!|&=[!|&fFO1S4G!{\&G!|&;!sL$H!sL&H!|&@!sQ$I!{A&I!|&8F!|&,G!|&5!sg$J!sg&J!|&9!vT/\!wL9R!wN9O<S4K!wL@\!wL7K!wL=\!wLfKO1S4!$%f%4L!wL;!sL$M!sL&M!wL@!sQ$N!vc&N!wL8K!wL,L!wL5!sg$O!sg&O!wL6!#4N<\!#4N3[!}<$!}Z$!#4N=LO!#4N'XQ2[Q46Q4!#>8$p!#55'Q45Q4Dp!#4q$!#4N,GO2S4P!s6,JO2S4Q!t69IO!#4N4E!#4N6Fp!#F[&p+01SQ4D!#4N/EO2S4R!s6,DO2S4!#6J$OOfH!#4Q+Q!#4Q']!#4Q:^!{'9TfS!{/7!#4H3!{$1_!{$62ofU!su9O<S4T!{E=_!{EfTO1S4U!zw&U!{E;!sL$V!sL&V!{E@!sQ$W!z\&W!{E8T!{E,U!{E5!sg$X!sg&X!{E7!vo/`!vo9V!vq9O<S4!$$M=`!vofYO1S4Z!vI&Z!vo;!sL$[!sL&[!vo@!sQ$\!v-&\!vo8Y!vo,Z!vo5!sg$]!sg&]!vo4!#34<`!#343_!{w$!|=$!#34=PO!#34'\Q2[Q4DQ4Rp!#3s0Q4CQ4Qp!#3W$!#34,KO2S4^!s6,NO2S4_!t69MO!#344I!#346!$;H$!tb'WQ4Q!#34/IO2S4!tR-HO2S4ap+01VOOfL!#34+U!#34'a!#34:b!zN9XfW!zR7!#348!zK%c!zKe2ofY!tI9O<S4bO1S4!$#`%4c!zh;!sL$d!sL&d!zh@!sQ$e!z#&e!zh8b!zh,!$#u4!sg%!$mE$Q4f!zh5!v:+d!v:hZ!v<9O<S4gO1S4h!ul&h!v:;!sL$!$O[$Q4i!v:@!sQ$!#w2%4j!v:8g!v:,h!v:5!sg$k!sg&k!v:2!}z=d!}z4c!ze$!{'$!}z>TO!}z+`!}z$QQ4`p!~a1Q4PQ4!s6$\!}z0OO2S4l!s6,RO2S4m!t69QO!}z5M!}z7Np!#?n&p+01[Q4_!}z0MO2S4n!s6,LO2S4op+01ZOOfP!}z,Y!}z+e!}z2!yq%f!yqh]f\f[!yw5O<S4pO1S4q!yK&q!yq;!sL$!#uZ%4r!yq@!sQ$s!y0&s!yq8p!yq,q!yq5!sg$!#ug%4!#ug2!uS6^!uU9O<S4uO1S4v!u,&v!uS;!sL$w!sL&w!uS@!sQ$x!tj&x!uS8u!uS,v!uS5!sg$y!sg&y!uS0!|D=h!|D4g!y2$!yM$!|D>XO!|D+d!|D$_Q4np!}'1Q4^Q4mp!|g%!|D-SO2S4z!s6,VO2S4{!t69UO!|D5Q!|D7Rp!#<~&p+01_Q4m!|D0QO2S4|!s6,P!sN%^OOfT!|A,]!|A+i!|A2!y/2`f_!y37O<O1S4!#rK%4}!y+:2ofa!sh9O<S4~O1S50!si%50!yI@!sQ$1!x`%51!yI8~!yI+2N!s4$!yN5!sl$2!sl&2!yN1!u05b!u29O<S53O1S54!u0&4!u0?!sQ%5!tB&5!u0753!u0/53!u06!sl%6!sl&6!u0-!{V=l!{V4!x]$j!xb$!{V>!$jz%p!|A%[Q4mQ4|p!|=1Q4lQ4{p!{y%!{V-WO2S57!s6,ZO2S58!t69YO!{V5U!{V7Vp!#:Z&p+01cQ4{!{V0UO2S59!s6,T!sN%bOOfX!{V,a!{V+m!{V<!xd$dfc!xh7!{V$5!#hj%5:!xa?2ofe!sm9O<S5;O1S5!#ha%5!#ha75;!x~0;!x~7!sl$!#hf%5!#hf-!t[6f!t]9O<S5>O1S5?!sm&?!t[8>!t[0>!t[7!sl$@!sl&@!t[+!zY<20!zY4op+01n!we$!zY>`!zY,l!zY${Q5!xb$!{@-Q4zQ58p!z|%!zY-[O2S5A!s6,^O2S5B!t69]!zY6Y!zY7Zp!#8o&p+01gQ58!zY0YO2S5!#fE,X!sN%fOOf\!zY,e!zY'21!zY;!x7%hfg!x;7!zY%D!wF&D!x472ofi!se9O<S5E!xQ0E!xQ7EO1S5F!t1&F!xQ,!t32j!t59O<S5G!t30G!t37GO1S5!%41$Q5!%42'!y\<4!y\323p+022!vh$!y\>d!u2%S5I!zJ&[Q58Q5Cp!zF1Q57Q5Bp!z&%!y_-_O2S5J!s6,bO2S5K!t99a!y_6]!y_7^p!#6x&p+01kQ5B!y_0]O2S5L!s6,\O2S5Mp+01jOOf`!yb,i!yb+5!yb3!wm-lfk!wq7O<S5N!wm0N!wm62ofm!sh9!zG%!#cL%5!#cL&!$i'$=cS5P!#SV$28!s;'?:S5Qg01@QS5R!xN$!sE%3!sE%B3S5SQ1E!s@2!#TG'28!w6$!$ql4!$g`$rO1S5TO1S5UO1S5V!$gU'2S5Wg01CJS5XfnO1O4!t>%E1S5Y!t%,~!t%$!$|A7!s2'3N!$h^72S5ZQ1K!s~'FFS5[!s~'g01G_S5\!#VO&!#~m%g01I;S5]!#~m$!#V:&S5^O4Q!sc,Q5]!s^+p,6canary!sW1_O4O!#@d+!|K<8!|K47p+026!yQ$!|K>hO!#7%&24!|H$BQ5Lp!}21Q5AQ5Kp!|k%!|H-cO2S5!s6-fO2S5a!t69e!|H6a!|H7bp!#8g&p+01oQ5K!|H0aO2S5!s6-`O2S5cp+01nOOfd!|H,m!|H+9!|H0]Q!zv+:!#5G$5QQ!zl-;!zR%!zg1;!zg2;Q5WQ5Xfq!z'&Q!y~+;Q!yA,!xW,;Q5\Q!xj1;Q5]Q!xL2!t[4<!t[7<!t[2<!t[&r!t[4<!t[8<!t[5<!t[3!z#=<!z#4;!vj$p+029!z#>l!z#,8!z#$KQ5bp!zf1Q5JQ5ap!zJ%!yo-gO2S5d!s6,jO2S5e!t69i!z#6e!z#7fp!#92&p+023Q5a!z#0eO2S5f!s6,d!sN%2OOfh!y|+21!y|+=!#7F1!x71>!x77?!x72?!x7&u!x74?!x78?!x75?!x74!tD4@!tD2@!tD&v!tD4@!tD8@!tD5@!tD1!yS=@!yS4?!v<$!v_$!yS=20!yS,<!yS$aQ5fp!z:1Q5`Q5ep!yv%!yS-kO2S5g!s6,nO2S5h!yS9m!yS6i!yS7jp!#6:&p+027Q5e!yS0iO2S5i!s6,h!sN%6OOfl!yS,5!yS+A!yS3!wx0B!wx2C!wx&y!wx4C!wx8C!wx5C!wx2!t,/D!t,&z!t,4D!t,8D!t,5D!t,/!x}=D!x}4C!uf$!v1$!x}>4!x},@!x}$eQ5!vp$!yd-Q5dQ5hp!yH%!x}-oO2S5j!s6+22O2S5k!t691!x}6m!x}7np!#58&p!#8%$h!x}0mO2S5!#eC,l!sN%:OOfp!x},9!x}+E!#nx92F!wa&|!wa4G!wa8G!wa5G!wa0!si/H!si8H!si5H!si,!xJ=!%&?32G!u8$!uV$!xJ>8!xJ,D!xJ$hQ5lp!y11Q5gQ5!sT$@!xJ/23!w]'p!|{$2S5!#iH825!xG521!xG6!#A7$0!t_'?Q5k!xG/21O2S5!#iH+20!sN%>OOft!xG,=!xG+I!~F3!wB'J!wB8K!wB5K!wB-!sQ/L!sQ5L!sQ'!wk=!$r732K!t\$!tz$!wk><!wk,H!wk$kQ5np!xR1Q5jQ5mp!x6%!wk-7O2S5o!s6,:O2S5!t6:9!wn65!wn76p!~u'p!#54$!#dr/25!y//4!sK%BOOfx!wk,!$rE'2!$rE2!vo+N!w&5O!w&'g01JYS5q!vS$O!%@^$aQ1DQ1!#R_%1H!#Tw%S5reQ5rQ!sR$fw!sR/3!#Yk%3@!sR&g01L4S5sQ1BQ26!s+$7!%\E$p+02;!%\W'!vb$t!#][&!%\>3Q!%dJ,f0O2S5uQ1af!#ey/S5vi254paltpB0125Q5tQ26!tE$LQ1!}/$:!tS%!s_,!%]P7!#_f'!sR$1!sR<S5!#mu%5!#mu/i265H!tU%1126!#RI&!x}$!sN+3g01LRS5x!sC$!%]a%!xX&S5y!%]g%LQ1Bg01M9S5zQ5yO1S5{Q2CO3S5|g01MYS5}!sd$B!sm%O1Q5z!s]%O1!s?$Mg01N>!#Ss%5zf1!sI$f0O1!t-&Mf1f0!t]$N[!s1$2O3i271y!vc$7i281x!s1$8S5~Q5yQ5{g01O>S6!w\$5{O2Q1[Q2CQ!s7%2CO2S61!%Kf$ZO4S62Q5|Q!u_5FO2S63Q!%n5'BQ5zQ63O1S64Q1fO3S65Q!uU?5~Q63Q64!tG&64O2Q1_Q1f!s7&1fO2S66!tX$22O4S67Q65!tX1:p+02HO2S68!tX38O1S69!tX&:!tXD8Q69!tX'9!tX,!tM&4O4S6;Q6:Q5xg01OXS6<!tO$=!#x0'2S6=!%u@U!s%~!s%~!s%~!s%a_!#Y67!s$~!s$~!s$XS6>!#^n%zQ6=O1S6?Q1|O2S6@!{j,6<!{e$bg01P0Q6=Q6?!{b'?O2Q6>Q1|!}<'|O2O<p,4J256O4S6AQ6@g01PRS6B!~l,IO2S6CO1S6D!#6|%5zQ6CO1O2S6EQ!sQ+,2o!s9$FO1S6G!sQ-!s7$!~$$I!sT0!|g$JO1S6K!sT-!s7$LO2S6M!sT'!~i$MO2S6NO1S6O!sT-N!tU%PQ!u$/=O2S6QO1S6R!sQ-!s7$SO2S6TQ6B!v`&U!sG&6?O2S6Vg01Q7S6W!%oC%2XO1S6XO2S6YQ1bQ1DQ1qO2S6Z!s]'!$?O%1D!%ox%!sS%[!%X~&!s+%S6\!#=H&!sd$]g01Q_S6^g01R;S6_!s`%f1O3pB0000i292HapB0129S6`Q6]Q6^!tA'!t'/!sF$aQ!u#%2!v%$bQ!tl+21!tl2!sH%c!tl3d!t/&!tW%21!tW,!tQ'e!tQ1c!tQ3f!tQ&1yO2S6g!tQ,1y!tQ,z!tF3h!tF01y!tF5i!tF0!sh0!sF$j!tF'uO2S6k!tF-u!tF,v!tF3l!tF1u!tF5m!tF1v!tF3n!w9';O2S6o!w9-;!tF+2<!tF3p!w-1;!tF5q!tF0!sh0!sF$rQ!zZ,WO1S6sO2S6t!tN,6s!zO3!sH$u!tY3v!tY06s!tY5w!xa1u!tY3xQ3Ag01R_S6yO1Q1AQ6yO1g01SKS6z!&7r%1SiS6{!s3'TGS6|g01TkS6}!s;'UVS6~g01V5S70Q70g01VUS71g01W5S72Q!sQ&Q6~Q!sG$Q!sB%YS7!&-~$1XDS74Q1B!%^A$75g01XgS76Q!s<&!#D-&S77O4g01YNS78O7S79Q!t,9Q!t$$Q77Q76Q77O4Q78O7O7g01Yn!sW+7!sy$:g01ZPf0f2Q60Q26g01[BS7!xu$L!s6&bf0f2O2Q7;O3dg01\N!t|%f1O3O4S7<i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<!#Ix,!uR,=!s9$!#G6&!#HK,7>f0i2=7__arith!si$=i2>8__sat257!s8$>i2?!s8'8!s8$?i2@!s8'9!s8$@i2A!s8&60!s8$Ai2B!s8'1!s8$Bi2C!s8'2!s8$Ci2D!s8'3!s8$Di2E!s8'4!s8$Ei2F!s8'5!s8$Fi2G!s8'6!s8$Gi2H!s8'!u&%Hi2I!s8'!u&%Ii2J5cstr!s}%Ji2K!s5$!tF%Ki2L!s5$!tg%Li2M!s5$!u0%Mi2N!s5$!uQ%Ni2O4cstr!s4$Oi2P2J!s@%Pi2Q3LW!s3%Qi2R3LB!s3%Ri2S4Leb!s4%S!|Y$6!#K&/DO3Q!#HE$!#Fq$!#EP$6AQ6@Q6DQ6EQ6GQ6IQ6KQ6MQ6OQ6PQ6RQ6TQ6UQ6VQ6YQ6\Q6`Q6aQ6bQ6dQ6eQ6fQ6gQ6hQ6iQ6jQ6kQ6lQ6mQ6nQ6oQ6pQ6qQ6rQ6tQ6vQ6wQ!}r$Q!}m/Q!}h&Q!}c&Q6|!|#9!|>@5!|>$5!|>&Q79O7Q7:Q7<!v,$:!s+$;!s+$!{%/DO2Q7=O2S7?f!vW%=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!x'&i2T1bn0112T00020101p!$:q$!sL$Tp+028p+01\O6!uJ+p!#zW&a!s0$!$1w/5sQ1:g01\mQ!#WP-8O2S7@O2S7AQ1:!yI$:f0!sF%g01^FS7!%t:$7O1S7CQ1F!tH'29O2S7DO2S7EO2S7FO3!u1$T!t9$!z6$7!#M3&:!#X#%7BQ!sj$f0Q1GQ1!$5$+!ss%GO!#lP&7FO3i2U1z!sy$U!sy,8!sy;!sC$f0!sf-!sa&60!sS97p!#`$+S7HO2!ta&!v+%Ig01^mS7Jp!#{W%`SS7K!tP%!#Qo44O2S7L!#TP,Q5zQ7LO1S7M!#TK$7N!#P=B7LQ7M!#GH%7M!#SI+!#S>%YO4S7OQ7N!tM6!wF$P!#Qd17PO1S7Q!#Qd$7R!tMDPQ7Q!tM'Q!#Qd31O4S7SQ7R!#S35GO2S7T!tM3TO1S7U!tM&V!tMDTQ7U!tM'U!tM43O4S7WQ7V!#4a&!#HD,HO2S7XO1S7Y!~9&5zQ!s7%ZO2S7[!#510!#IQ,LO2S7\O1S7]!s`-\!#:v$^!t30<O2S7_O1S7`!sQ-_!sQ%a!#5{q1!%~K&2~Q6yg01amS7bg01bYS7c!#?c$cBS7d!sM$SO2S7eQ!s?$Q!s:&RO2S7f!s:1OQ1PO1O2!s6'PO2S7gO3S7hO3O3S7ig01ckS7jO2!tH%Q7b!si1TO2S7kQ!tR'dWS7l!s1%e@!sG$I!#>U'mQ7!xh$n!sh1QO2S7oQ!tF%p!tF%qQ!tA$!#8i%O3O3!#C\,eaS7r!sg$!s+4!#92%f3g01f?S7sQ1Bf!~+$tO4f3!sF'!s221!sd3!sz9Q!su%3O2S7u!si1O4O4Q!#E4+f]S7v!#:=7!#:k[g01gAS7w!vQ$JQ2?O1S7xO2S7y!#;''!sk@y!#Dp1Q2jQ70O1Q!tx:!stA!tV%!v%$zg01gdS7{g01hKS7|!sG$!s+%7!sP&2]O2S7}O3Q7yO3!u#'!tPB!#>7]}!v2I}g01hnS7~g01iUS8!#3r$!#Hy$qO2S81Q11Q1xO1O3S82!vZ5!tq^z!st&S83!sVBzQ7~Q!tj%81Q19!v_+O7S84O8O8O8!#@k:i2V4__x1pB012Vi2W4__x2!s4$Wi2X4__x!#;\$XQ!#3i'!#jb'2O2S85Q1af!%>D/S8!#Dw%f1Q1!&HG/2O2!|,$87!#j@,!s8%8Q1bf3Q1zO2S89O2Q1`Q!s;'!#lt$!#O|-!#OF,!&5D$W!s+$Xf0p+02Pp+02Sp+02OfGp!$7+&:O!#Hk$!#C9~!#C9KO2O2O6!#>~%5oO2S8:Q!#>y$7Q!#>t$7Q!#=S$!#<2$!#:i-7YQ!#:A17]Q7^Q7`Q!#9Ov!#HO2!#5=$1O2S8;!#HT'!}ZQ!{:J!|`'S8<!|c-84!{6=!{-%!zd&5u!&LR%!&T-+!z/$!u1$=Q1bf!$Y&&S8>!yi/!y]%Np!$%O$!t$$!yL~!yLU!#FK5Q8:Q7!%#;&7HO3!&TG$:Q7A!s5%g01j8S8?!sU$9g01jcS8@g01kKS8Ag01l7S8BQ5oO1Q8BQ7@O1S8CO3O3S8Dg01l_Q5oQ7@!tP-8DQ7HQ1:eO3g01n8S8E!#|P1U!}@$!#|M3Rp+02Q!}a%!#|M<C!#H8%8F!~%$Q2[Q7GQ7@!wb+Mp!#}v$m!#J3+=O2S8!~R$K!#|]/>O2S8H!s6,AO2S8I!tF9!%\k%S8J!#|`/<!#|`%S8K!#|c/=p+02;!s@%Lp+02JQ8G!#|f/<O2S8M!s6,;O2S8!u8$IOOp!&-@$!#|o&H!#|o'T!#|o&g01oXS8O!x$$dQ!&EM/!&2G1!&2V4!&5{'!&JO%S8P!#ks38Q!s95Rg020;S8SQ7CQ8RO2O3S8Tg020nQ8AQ8OQ2nQ2CQ8SQ2nQ1dQ!sk$2O3!sA&1dQ2?O1!sF-P!sF0!sa+!xU$3O4S8UQ1kQ2Tg021ZS8V!yx$!s+?g022G!&GL$8WQ2H!#Hq%IO2Q8WO4!s8,MO2S8X!s;2PO2S8Y!sv'!sf&Q8J!sd&!sQ+,2gpO2S8Z!tO1!t?-K!sY&S8[!sl&2[O2S8\!t'4G!sP+]!t0-+02SO2S8^!u_7!sb'5m!uM0Q8FO2S8_!t14L!u63+02RO2S8`!s~98H!tb+a!s9&7@O2S8b!sP4!ve$c!sS&d!#FS%2k!wk=!vB-!te'S8e!vv+s!vv$f!t64K!wI5t!sQ$g!u992`!t'+h!u9'FO2!sM4b!sM+i!t',Q2VO2S8j!t%1]!u0,OO2S8k!uI6!y@'S8l!w3/QO2S8m!w3:!zZ'S8n!sX,NO2S8o!sR4!s=$p!v$&!s$%!#32%!#4c$!&i:,!&P\/8q!#3Q<O7Q60Q!&|G$7CO1S8rO1S8sQ2HQ8rQ8TO2S8t!#g7$8sg0234S8uQ1EQ2hO2Q8tO3d!#gc&246S8vO2S8wQ!#gf%24VS8xQ8TO1Q8v!sR&1;Q2Jg025VS8yQ1BO2S8zO1S8{!tD$zQ2PQ!s?$Q!~`$O4O2S8|!tR&{g026BS8}!s{&|O3dg0273S8~Q!&}x%28PS90g029XS91Q2T!zP=!s+%lQ8o!|Z%!wo,!y<+!#8`6!%ZU%!zV,!~l,eQ8\Q8aO4O4S92!xC,TO2S93!tL7!~0+o!~01!tH8!%]+%O2S94!ty9!#9{$>p!$9F+!ts&S95Q!#3Z2!sa0p+02?!t&%6!zT%97!sF&7GO2S98Q!#4V$O4S99!~HB!#6^%S9:Q!~15!#<5-=!#<5%!tv-;Q!~9,!}x&f0O2S9<Q!}a&!}V3aQ8YQ8[O4Q!#5-:!uX+BO2S9=O2S9>!tp&?Q8kQ!#4o$S9@!|f'AQ!|G+!%_,'2!%_,-2i2Y1!$7|$YQ!#A~&Q8@Q8AQ8CQ8BQ7G!#W2%7Ff0O5!#ba$Q1~g02:_S9AQ1FQ7DQ1!&vA@!s%M{!#=M2!s$AS9BO1S9CO!#Nl$2Q9B!s=%DO2Q!s=%!#_R$B!#cv%!{/$9O2S9Ef0!#dL+!#m&~!#m&Hg02;?!#Pj$p!#D;&O!u;&S9FQ!uH$!#_Z$9F!s1,!s<-A!sd,Pp!#7\$!sd&G!sN$S9HO2S9I!#P}-g02<0!s^,O!sc$!vY'!t'%!&Yg&9DQ1DO3S9JO1!s9'G!sa$jQ9Dg02<QS9KQ!t;&O2Q9HO!&\x'g02<n!sB%Q60g02=Ug02>!#}E+9DO2e!#SH$9IQ1bQ9H!sn&g02>ag02?=!tv,Qp!#>A$!tv,S9LeQ9L!#U$,!#at12@\S9M!#_m&l!s+$m!#_v&WO2S9NO3Q7gO3!#`~'g02AH!s-%B1!uy%O2!#`C$9O!#`_0YO2!s71XO2S9P!s:&9N!sC1UO2S9Q!tZ4eO3Q7f!%fv-Q7j!vi$!#bf$!u5+9N!tw1Q!t]3Z!t],!t+'9PO3!sK1VO2S9R!s:'!#cV%Q7eQ7o!tR7!#bw5!#aj72!s<86!#Si%4O2S9SO4f6!#cQ0!sC$6O2f6!#b@+S9T!s5/O4!#c>,!t+4!t<85O2!#5i$U!#c@0!#U9Y!#]zF!#c4&!#g$%9V!#_}G9VQ7~!#_m%!{5%W!#c<L!s=8g02BZ!u<U9WQ7{!#y<+O6!tL,!us@!#d0-!uy%2!uy+XQ7zO3!uT'CO2S9YO3!t6$|!|m%C>!tJ'!sb'3OO1S9!%L>$9V!#a5+8!#dp}!tJ%nO2S9[!w|I[!#h/Q!tk]9X!t`IX!#\S/O7S9\!#il`z!wn+!#iW3@O2S9]O3Q9[!#iW~!#iW%9]!uxI]!ux2!{#PzQ9XO3S9^Q7{g02CaS9_!s|$VQ9Y!zD-!s$,!#`D@!#hD$!#h<$i2Z4__x4!s4$Zi2[4__x5!s4$[i2\4__x6!s4$\Q!#:d41`Q85Q1bf2!#<M'Jg02DDS9`!#<Q$!#@u'Q1Ff3f2!#A7'!#=8%f7O2f4!#=%+!#ar+6O2Q1af6!$4>,9a!#b;-!&$H$f4!#bT%S9b!#j'%4!#j'17O2f8!%#-/f8!sb%8!#c8'!tt&f6f7O2S9cQ1~f8!ty$O3!#j-7!#j@C!s+$Z!s+$[!s+$\f0Q9K!#>m+Sp!#L+$!#4'%d!va$p+0!#`Z$XQ9AQ!s;-!sT%f2f3fLp!$%Y'p+02?O!xW%=!#E%/S!#?s&1~!#Bc/R!sC$!#B'/!u\%ei2]2H!$-A$]i2^2H!$0G$^i2_1!#e%$_!s+$!#eqei2`!$6b&!$8T$`!s+$!#f'YQ7Eg02DaQ7DO1!#db%!u}'!$/o&Q7EO3g02FBS9e!|J$EQ1B!$bH6!#N9;!s+%[Q8k!#R1%`!#N<8!#Pg1BO!#R10S9f!#R4+9:Q8\Q97!s?%g!#R4+UO2S9h!#Oh9b!#R+CE!tC,!#P/7!$wv$p!#fF$!tk0iQ!#SS2!#OO3@!sW+S9j!#Sj&pO2S9k!#TO%O4S9l!#Q~B!#Up$S9m!#Q~A>!#Q~4n!#Q~4!sY%!#R+$oO2!#R-997Q8mQ8eO4!#T`DC!u]-pQ8Y!#TR%S9q!#R$&B!#R$+J!#R$'V!$ee-!#O0%!#ku2!t[&!#UA3!#TO6!v&&9!xA$!uM-9@O4S9r!#SZFQ!#iI5!s%/!&x40!#iR;!s55!s/%mO1S9s!#Ra2t!s3/uO!#S%3v!s95wQ!#i|$9wO2O3S9xg02F^g02GJQ7;!#if&y!#ia+!sk$!sQ$y!#id&4!sD-u!#j#+11!&z\$9z!s@$tO1S9{Q8SQ9zQ9{!sj%|O5S9}!#j:$!w]12!{{,!#[2=4S!#\V&!#Zo,Q2kQ!wl,!#b02!#b3$fO1S9~!v$+2S:0!#Xo>S:1Q60Q!#b''9xO2S:!#:e%8sQ!#a~$8qO2Q:2O3dQ!#an&Q8xQ9x!#ai-!#aQ4!uw$O4O2S:!'I~%8{Q8}!s^%:3!#aL$H6!{6$!t_%!tl$g02IZS:4Q!'^r%Q8?Q9z!zw$|O3O3S:5Q1WQ2mg02J?Q19g02Jh!s-%KFf0O1O4i2a2bs!|A$aQ4S!w4$0!#cY$LFS:6Q1?O2Q2PQ!s1$g02Log02MX!x]$:Q9yf0!wk'!#4'3!#39<!#8w%!%&x$!#3n&!|t,qO4S:7O4O5!~P%!uY$!||$!sc%kO2S:8O3!~f0!sS$2VO4O!$'h$8Q90Q91Q:!xK$9g02NH!$qH%U!&=}:p!%n8$!s9'!&=]8p!%z[$!s9'!&=Z64CO!&=2,46!s40SO1S::!&=69Q1^Q4SQ:5fn!#h,%30O1Q2HQ30Q:!vJ$g02OlQ:5Q1!'-U67x!~<-:;!#C}$2}Q5zQ1^O1!se$QN!yF%9z!y@$g02RjQ1HQ:;Q2|Q1^!$>v%:;O2O5O5O:g02TEQ:9O1O;!$Fx&2U!yG$2[O2S:<Q!$Fk42W9S:=p!%}Q$ZO2S:>O2S:?!$FV'!$o4%Z!#D:'2Z!$FE&!s{$@O3S:AdQ:AQ!#>~$2ZQ1!$F+0:=!sX&4DO2!$F+$!s@+p+01F!t,$O2S:B!#8g'!$Fz&1E!st5f0!sW&Q!sW-!$Fp$:?O!$FQ&4RO2S:C!$-Q$1E!$-Q$1E!$Dx57O2S:D!$FG1:DO1S:E!$FG$:F!$CQB:DQ:E!wY'EO!$FG2\O4S:GQ:F!tM,7X!$Dk-7Z!$Dc$:H!$DcCXQ7Z!$Dc&!w]$!$pp3:IQ:H!$F25JO2S:J!$F21:JO1S:K!tM&L!u_DJQ:K!u_'K!tM46O4S:MQ:L!$F25KO2S:NO1S:!$g{,:!$g{$:P!$F/;OO2S:QO1S:!$h/,:Q!s]%S!t00?O2S:TO1S:U!sQ-!s7$VO2S:W!$3a~!$3a$!$3W~!#Wd0S:X!$3WQ5vQ!$3+51\fnO2S:Y!sU$!$3+~!$3+^:=Q:C!~V+?O3eQ:@f0!$;X%_!sR&:<!#3`/D!#3`'ZO3eg02WWS:[g02X?S:\!#5p%3S:]g02Xk!#6$&!tH+:]Q:Z!$2|$!#F$9!#<2%gQ!#KY'!#JF=4R!#A='!#J-&S:^!#A@$:7!#G`&!#@q'!#G`5!#F-9!$0]1!#En1!s;-!%S2&S:!$x-3S:`!s95a!#EN%:aO2O3S:bg02ZEQ:\!$01+5!|l$c!#E3+!sn$!$0T,!#El,!tD$!sA,!s\+:c!$0O%:d!#E;5!vv&!#P'0!vp%:?O2!#P3%Q9hQ!vk5!#E,2JQ!#D}+S:eO2S:f!#Ko>!#D}/:bO2S:g!#D}1:0O2Q:g!#D}2:b!#D}@!ua$!#D}$h!#D}-!s^$:h!su$!$#F%!#AZ%!#T1DeQ8Y!#T1%!#HX'WQ8_!#P,&:i!vb-mQ9<Q9jO!$0v/VO2S:j!t&7WQ98!#SdCFO!#SdE@p!$:l$!#Qo,Q!#U$2!|A+D!|A'8p!#Ud&:k!$1kC!#W0%S:l!#SIA?!#SI2!#G3A<p!$;p':m!#SS<jQ8`Q9:O4!#V2DD!tK+S:nQ8m!#V#+:o!{+%CQ!zb+K!zb+W!#~U-!#~P%:[Q:\Q4RQ2[O3Q:?f0O5Q!#?\$!#>P$!#=/-:OQ!#<b1:RQ:SQ:UQ!#;m~!#;mL!#:|+g02[1!#j&[5!#hVG!sS&!#<L+!#<>I!'z|'1!'z|-!$rr+3!$wp/VQ!#<T~!#<TR!u3+!#H6%!u6+!s6&!u9,!sP0F!sP2!#gv'!#E+'!#<k$G!#Jo%pQ1~Q2Z!s9$O2!%i&+!sJ%!sr$!$,}%DQ1B!%LR+Z!#Og>P!#OgFO!#OgAa!#OY/PO1S:q!s7,9o!&ewA8=Q1a!xZ-2S:rO2S:sQ!'__8!~M$p+02Ep+01Lf2p!$Ix&!%H;+H!#3o%Ap!#b-$S:tp!$Hp&?!'_Z'!w+&f3!#NW%~Q2Zf3!#kY%122i2b3Hpl!s3$bi2c3FRs!s3$ci2d2pl!{%$dS:u!w4,Y!w4?OO2S:v!w7ENO2S:w!w:<!v|/4DO1S:x!tA,!w0<7?!vn>C!vs'1K!$rj%L!vj+Ip+02G!vo&@p!#J>&yp!#7o&>!vo'!%6a%~Q2Z!%Gq$!#6Q$!s+%b!s+$cp+01Hf0frf!{1$BO9!s>$_f0!$0/&!{7&!{s+!{<&!$~d%!w3C!v~>!vqG!vi,1!#A+,!$]f$!{,>7>!v{K!st%!w$8!vqD!$_@+!vvQn20!%JH$10211000!s'$pB!#Ih'BQ:>!#3e+E!#E3$!#Hx=!s+%!#A>1!#Dz%BO2!#AF&:jQ!#?L&:oO4S:zp!#<wC!#gr<!#Hy4!s58!#I&9!s8%5T!#Hl4!'hE-:|!sF3!s$3S:}!#ID&}!#ID$~g02[Ug02\A!#H`21dQ!sx$!$RL51dQ!tH$!#gf,?O1S;0!#H5/!uP/9Z!tZ4;1Q8SQ;0Q;!#hu$;2O4S;3!#It%!w5'26!#][$]3S;4Q19Q:BQ:mO3S;5!#gW8!ve0!w'5JQ5UO1!s$AS;6O2S;7!t/7!sr$2e!sU18O2S;9!%R01;:!#C8>!#Jt0~O2S;;!#Jt2fO2Q;;!#Jt3~!#Jt@!va$O4O2S;<!#Jt/~O1Q;<!#hs$]`Q!#JsL9:Q8m!#Ql%!#FJ'WQ94!#GW'!|X':l!#GW/:pO2S;=O2Q8n!#K'0WO2S;>!t@7WQ9k!#K'C!%%g'S;?!#G}7!#K-%Ap!$J<&!#IT+!#LJ2!#K-'P!#K-'c!~c&!#K'D!#N&$S;@!#K'A@!#K'Q=p!$Lx&S;A!#K';8nQ8^Q9m!#MT=!#K''E!#K'+;BQ8`!#Ma%O!#wU%Df!#Vr&L!zm+X!#K#37!}F%Q;5!#lZ%:fQ8?Q;0Q19Q;2O3O3!s?,:8O3!{z-101Q;:g02_=!sf$eQ;6Q;8Q1k!~c$2!#8}%;6O!s1+8O2O9O4Q;5Q26Q60Q26!+Eu&26Q!~n%;=Q;AO3f0O3!%]6%!sA+!#[M-I!#[~&!w+/!%m9$!w^$!sg&!$%%R;@!{y$WO4Q!{5,WQ;?!|%4!yJ,`!{E5!tr%J!#]A&;CO2Q:!|A2ZO2S;D!st1]!|3?J!|3,E!zZ:!|3$Dp!$&h+!u,'!tD+YO2S;F!yr94Q!#]c'6Q9p!|@I^!zB&G!|@BC!|@L:yO2S;H!|4<:n!~R-W!#4y&!u[/XO2S;I!u[9!|O+H!tZ+Q9hQ9?!|L/G!{~%f1Q;7Q!#8X2!|f&O!|f+[!$%<-i2e3KovpB112ef1!{#<H!{#7!%u5$!{#%S;JQ7;O3Q!$95'!$]f&`^S;K!%bo$S;L!sK&bf2f1!#QP&S;MQ1b!sI%!tP'K!sG%S;N!sX$S;O!$9<%;OQ1b!$9f$!$OQ'a;!sc%f!#C6+001!uu$000i2f1mpB012fi2g1n!s1$g!tw&;M!ur$f!s+$gf!st$[S;P!~;$CO2S;QQ!s4&HO2S;Rf1O3S;SQ1bQ;QQ;RO2!#s}%!sL%!vS/K!#Q6$;T!{m%U!tA$bf0!sQ0!vi%Bp!$p_%;V!sS%W!#5J%Uf0Q;Tg02bCS;XQ;T!#pd+6Q!#s8-6S!#s0$;Y!%chCQQ6S!#5;%6S!#s03bO4S;ZQ;Y!#tW5NO2S;[!#qv1;[O1S;\!#qv$;]!tMC;[Q;\!#6b&\!#qv3:O4S;^Q;]!#sE5PO2S;_!tM3_O1S;`!tM&a!tMD_Q;`!tM'`!tM4<O4S;bQ;a!#sE5QO2S;cO1S;d!#r;+;cO!zf$e!#sE;UO2S;fO1S;g!s]-f!s]%hQ6B!%>3$;i!sD&7!t6$j!%:<w!%8o2nQ7h!$Sy%!sB4fQ7p!sB'!$T;<!$Ra&!$TK;tO4f2!$RkN!#^eE!$GK$!$OG$!|r%k!$JC&?O2S;l!$J>~!$J>%;l!#`fG;l!$Nr:!tIVg02cbQ1B!%3q,1Q2XO1O3S;mO2S;n!%4g/!vjE~Q;m!#bQ,!$J~HS;o!yf&!|g$f0!#[G%!{8$pO3Q8!%LL'oQ6!~}$qf2O2!$Jn$6[O!%3Q4!$H1'S;r!#xc$b!#6D%b!xP$fLftO!%TU$!#xo~!#xoN6Q1bQ;T!#8G0t!#7e$s!#8e+W!vF$!uD'M!zn&tf0!#80-VQ;XQ;V!#6q5>O2S;u!$+J1;uO1S;v!#8@%w!#5JCuQ;v!#5J&v!#8@3cO4S;xQ;w!tM6OO2S;y!#6q2yO1S;z!#6q%{!tMDyQ;z!tM'z!#6q3;O4S;|Q;{!#8@5QO2S;}!tM3}O1S;~!tM%<0!tMD}Q;~!tM'~!tM4=O4S<1Q<0!#8@5RO2S<2O1S<3!#7a+<2O1O2S<4!#8@;VO2S<5O1S<6!s]-5!s]%7Q6B!%{e$<8!sD&64O2S<9!%KVz!#8F49RQ7q!#8F99QQ7i!#8FD!#8<64!s649SO4!#8N0f!sgBuO4f4!sU-4!$dv~!$dv29sO2S<:!#6<G<:!$_sQ!$^X|3FO2S<;O3Q<:!#;@~!#;@%<;!v?I;!$^X:!tIW!#:x$9^!tIH9^!#:x5!$^|P!s+$ZS<<Q1!$^U18Q1af3!#gz-!$^l-!$\e-f2!$]F14O2f5O2S<=O!$]I,!&q:$f5!%A[0;qQ1Ff4!sV%!%}a%<>!#<+8!$]CCS<?!%B/$Zp+02]p+02Xp+02YfQp!#jX&=p+02DO!%j9$!#<S~!#<SS!#<%$L!#<%$<@Q;VO2g02dE!#Y%UGQ;!%$S$Q!#Wu+WQ;E!#Y%<9h!#Y%4;tO!$,;:p!#aX&!#Vi$<A!#UD0]!s],!s+$!$Y^'!#Y<7!'9'%O!$-N?Gp!$[^+!#V\3\!t>2!#Y6+n!#VO'>!u?<F!sz-!#YVE:j!sx%!#YS@F!#bmQ!&GV$O2S<B!s[%!#Y_7<AQ!#[q+W!#^W&!v%/[!v%;!ue+K!tc+Q;IQ;B!#Y\-JQ;7!#YC%R!#YC'^!#YC-!#@N+:T!#C7-:V!#C/$<C!$ErCTQ:V!$Er&V!#C/3dO4S<DQ<C!#C/5PO2S<E!#A`1<EO1S<F!#A`%G!tMC<EQ<F!tM&<F!#Rz7<HQ<G!#C/5RO2S<I!tM3IO1S<J!tM&K!tMDIQ<J!tM'J!tM4>O4S<LQ<K!#C/5SO2S<MO1S<N!#BP,M!#BP$O!#C/;WO2S<PO1S<Q!s]-P!s]%R!t00GO2S<SO1S<T!sQ-S!sQ%U!#CApp-0!s%/!#9x0!#CV7!%'c4k!%&]+e!#U$,!s/%oQ!%gd%<V!#|w$!#Ct1!#CrE!%%921!#Cr&!%&G09Tf6!#C[$!%&8/!sL+9U!%&'6!sg%t!%&l2!#V:b!#Ux${O2S<WQ7~!#A}%<:!$yGN!#A%@W!#WD+!#W9+BO2S<X!#Bwag02ddS<Y!sB7f8O6!#AGA]!$~xh!tN:9!tND[!${l;!w,W:!#G1;5UO2S<ZO3Q9]!#G1b!uc::!ucC<Z!ucR!tNQ;!tNDX!x[;!sx:<O6!%#I-!#GMT!s+$[!s+$\i2h4__p!%iE$hi2i4__p!#X9$ii2j4__p!$^1$ji2k4__p!%$/$ki2l4__p!%$/$l!#5YD!#GX$Ff3f4!#H@,6Q;pO3Q1`f8Q1af!':`2f:Q1bf7!#Ht07!#Ht15O2f6O!%#<$f=Q1bf6!#Hi+f?Q9aO2fA!$~tC!%#$O!s+$h!s+$!,@a$j!s+$!,0v$lf0Q9!&+\+1!'R?%!$8}$^!s3/Y!s3/[O2!#Ga%dQ2Z!%#S$Yp!#I{&[!sc$!sD$fGfNfRp!#Iz&>p+02EfvO!#I]$!#J%~!#J%M!s-$e!s+4_!yF$eQ!#s>%JQ8vO3!y9'!#t4%Q;L!s=&af1f2O2S<[!#t%%<\Q1af0f1O2S<]!sU'N!sU$S<^!#s{%<^Q1af2f3!#s{,eH!#s{>!td$7!s+$!&-{$BQ<!xS%7!s+$8Q;SQ1aQ;RQ;Q!#ac+!$<_$a!#s&1<@O!u'$_!#ai,:tQ;X!s+$ZQ;YQ!#pA$!#nx-;dQ!#nS1;gQ;hQ;iQ!#mss<<Q!#Po&!yw$\p+02Wp+02XfPp!$q:&<p+02C!#Po~!#PoXa!ve$U!wL+<_!wL%Q<B!#e|/<@Q;X!s+$xQ;wQ!#c:$!#aq-<3Q!#aL1<6Q<7Q<8Q!#`ls;oQ!#jH&c!~D&c!#jH$Mfu!#jH~!#jHXaQ;V!{-$p,5L_bc4!#4+&!#W3$\!#4@'Z!y[$Q9=p!#WJ&!y^$Vp!%5U&Tp!%4r'Q2op+01Up+01Tp!+8u1+01Pp!+Kt1+01Lp!+KI'O<S<`p!%Q5&Op!%o:0p!&mZ1+02Hp!&r[1+02DQ<!#}S$p!$Hr'g02ehS<a!+s8$!#6b$UO2S<bQ1!+jd+2RO1O1S<c!s;$!+Js/!tv$!+JS7S<dQ!&{$-^!$Lc>T!$PqFS!$PqAo!$Pq/^!s40n!$Hg=S<e!tx2!+%r9!wy$!+%U2S<f!u^3!'u,/!xQ$!'hZ0S<g!t?3!'iR/p!$S{%!sY0hQ!'e|&2^!'_1TS<iQ1!'K\+!z#$O!&Bg%1N!'V8%S<j!sK3M!sK+!'|k/S<k!sP3LO2Q!'8W$L!%{m&<l!#:v%!$Nn$KQ1FQ3P!tJ&O3S<m!sh0O!sh+!'@E&S<nO2S<oO2S<pO2S<qO2S<rO2S<sO2S<tO2S<uO2S<vO2S<wO2S<xO2Q<a!'9#+^O!'7J&2~Q2J!#;$$O2S<yQ2P!#;6%5ZQ1HO4Q2~Q!s=/1F!vm$6!uQ$!s2&HO2!sO7Q3@!$F>&!%3:$2!s;,2d!vS$4Q3AQ<!#na%O3!',@'^O3S<zQ!'2R3!s>${!y?25W!y?,6>p!}e%!{N+!'?u-!s:,4s1!'LN$!s8/0!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22ra!'BK-!s$@4S<|Q!'&M-^!&~1&S<}Q!&}a-^!$KD3!$KP0!$P41!,2Y,!s$8!t~':!}z1~!t?/2_Q5_O4S=0O2S=1O2S=2O2S=3O2S=4O2fSQ<aQ<zQ=4fO!s1${Q=3fK!s1$|Q=2fG!s1$}Q=1fC!s1$~Q=0f?f>!#W&&O4O4Q<be!sC$cQ<xp+01@!s4$dQ<wf{!s1$eQ<vfw!s1$fQ<ufs!s1$gQ<tfo!s1$hQ<sfk!s1$iQ<rfg!s1$jQ<qQ!#`r$!#_Q$!#^0-<NQ!#]c1<QQ<RQ<TQ!#\qrQ!$~X~!$~X94!tC$MO!%Ud,=5!#Qr'=5!&39Maf0!'f7,!$cn&!s8%!#NS-!#Aw$efzO!&3%~!&3%Q!xw$kQ<p!xw~!xw~Q!$ob/Q:X!$nHI:s!w`5dfv!w`~!w`YlQ<o!w`~!w`~!}B$4!w`+!&<sS!'_f%!%0Q6cfr!wo~!woYmQ<nfW!#6L~!#6L~!#6L_!&Jk-1!#At$!&Jp,=!%jD+=6!&BgRv!#6T-bf1!s8&!y%5ffm!y%~!y%T!#=U-!#=a/1`!#Ng&Q2rQ<`!#E>$`Q!#NX6!+rM$p!+RI1!#Q5N!+~PG!#O><Q35!tq'!s<&!+`T<!sN1!+`T?<`O1S=7!+`W9!sD%8!+`Z9!sD%9!+`]K!#Oq<Q3E!u''!+RK;2!+Ex6!s[4!t?4!+:E3!sY9!#O70Q2N!uT&!'uu%=!+_a7=9!sD&9!$232!sI,7O2Q1bQ=7!'o'3=8!#O$$Q=!+_L4!tK%!&#\%=;!+8r3!s$1eQ1CQ!#Wx$^p+02RQ1DO4ep!$eh'p!'U~1!#5p~!#5pM!&QV6!#xP&!&s2'O4S=<!#EV~!%ta+S==O7S=>!#5{+>!$LFI=?Q!#hH'5uQ<]!#6$'<!'/n0!$Ks&=@!#dd$dp+02!wp$OO!&y4$!#<5~!#<5M!y8~!y8a!x{E==!x/,=!x/KA!t=&<]Q!#m:&!ww1B!ww%c!ww+N!ww~!ww~!ww~=AQ!vE'`!{C+M!vE~!vE~!vE~=?Q!~]'!vE$ap+02L!~]~!~]~!~]~!#GaW!#VmK1f!#Vm'S=C!#37+C!#G=Gaf0!sh$!%;M%f!#G,5!xJ%K!#M3~!#M3T!#7|~!#7|~!xHG~!#=_-D!x@,D!#8QH!#=W&b!#~S$!$s_$2!#=S6!xM-cp+02J!}q~!}qTp!+2N++0!'ka$!+9@-+01lp!+A/1+01h!y1~!y1&!'D?&5UO1S=EO2!'D<+!s4$!'D<-=EO2S=F!$Qe0!'D9/=E!'D92!'D6/!sb0!sC$!$AsJ!xu'!s%$!$o@2e!$Ad3o!&Gr%!$or:kQ<V!$^RJ9S!$^-2u!$]P[!$7W96!$<^CX!&>$~!&>$/!&?m%4O2S=G!$Z<G=G!$>Kn9V!$>K6zO3!&;a$=H!$>Cw7O6Q!&uh/!v_W=H!v_$|!u=&=GO3S=I!vbII!#[k25U!#[k/!$=a_h!s+$i!$<j6`f4Q:rO2Q!&<C,!'#2%f8Q!&~u&1aQ<=Q9c!~o%9c!~$$O!$]MS!s+$!$;\%f0!#{['2`O!$;,,]!$:x$[p!$,^&]!sI$fTp!%5{&@p+02GO!uv%!#8,p`i2m!&:O%7!%IN$m!s+$!#8E\1ep+01dp+01Hp+01GOl!sB$!$;A;!'D^%1!%:D$f0!'D[%!sJ%TOBi2n2Rx!s4$nOBi2o3sf!uK%oOB!'AS/9p!&%`&!%nV+!$>C%oi2p5R!'o3$212pi2q3Rfw!s3$qi2r3Rs!'PL$ri2s3SSP!tj$si2t3GOT!s3$t!$;v$!%M%,121!$;t,_i2u2S!sR%u!sR'1!sR<v4FRhi!s4$v!t$+1!sT;w2WM!s2$w!sREx2MU!s2$x!sREy2MI!s2$y!sR=!'zT<7!&},3!+@5%+024!+99=g!#[w$p+023Q2[Q5LQ5Mp!#>q0Q58!+9N$1oQ2`Q5KQ5fQ5I!$_p-1`!++16ap!+J&$!t-$1nQ5bQ2bQ5cQ5Jp+01mOOfc!+?D+lO!$^J&8!$^J-ei2z3H!$I|%zi2{4Hpf!'sF${!xJE|4Hpl!'I|$|!wJC!s+$b!wpE}4Hpre!s4$}!sTE~2WF!s2$~!sRD302B!sR$30!uP+!sR<12EB!sR$1!sRE22E2!sR$2!sRC!s+$c!sxE33HFt!sy$3!sSE43FR!|B$34!uzE52F!{n$35!{nV1G!+Y,3Fp+01Ep+01D!{n:fv!{k+1CQ2[Q3S!sK%fk!s;%Bp+01Ap!&wV+fiO2Q3Wf~Q2`Q3TQ3!+;B5!,uu$!{x,5fo!|23fpfnO2O2f}Q3WQ2bQ3XQ3ef|OOQ2cQ2sO1!|+%f{!|%'1H!|%0!vR$!$E,$!$Rh$4i362!w_&6i373!|9&37i383!{p&38!sR$di396prefi!sI%9i3:2!|v%3:i3;4jk37!s4$;i3<4jk1!yZ%<i3=3jk!t?$3=i3>3jk!sx$3>i3?4jk4!x:$3?i3@3pad!s3$@!-JT<i3A5K_padi3B6K_jk40i3C5K_jk8i3D!s/$3i3E!sB$12i3F!s0$37i3G4K_p1i3H8K_!u@%i3I4K_pli3J5K_plzi3K5K_pfxi3L4K_Ftn0112f0101<113A13B13C13D13E13F13G13H13I13J13K13LfL!tu$3!w2/i3M3Leb!uP$Mi3N3Hep!s3$Ni3O3Hl!vG%Oi3P3Hl!vp%!#:e$6i3Q6Ha8iff!s<$Qi3R3Ha!v]%Ri3S3Ha!wj%Si3T3Hn!s3%Ti3U3Ht!s}%Ui3V3H!$XW$3Vi3W2H!xw$3Wi3X4ALLW!s4$Xi3Y3Hr!tf%Yi3Z2Hr!s2$Zi3[4Hrzm!s4$[i3\3H!s3&\i3]2H!tB%]!u#$9i3^4Hlo!sa%^i3_3Hlo!s3$_i3`4ZERO!s4$`i3a3REL!s3$ai3b2L!#4M$bi3c2!tb&ci3d3BIG!s3$!y/$24i3e5ebuf!yK%ei3f5est!u-&fi3g4!s5$B013gi3h2!v{&hi3i2!vz&!#=R$5i3j2!vi&ji3k2!vN&ki3l2!vM&li3m1!vL%mi3n2!un&!%HX$Ui3o2!tG&oi3p1!tD%pi3q1a!s1$qi3r2!uu&ri3s3big!s3$si3t2ws!s2$ti3u1K!s1$ui3v2fc!s2$vi3w3x3!u$%wi3x3x26!s3$xi3y3x19!s3$yi3z3x1!s@%zi3{3x15!s3${i3|3x14!s3$|i3}3x1!vS%}i3~2x!}b%~i402!&_5$40i412!&_O$41i422!'IQ$4!{+%fo").
Qed.

End FmtFp.
