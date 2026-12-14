(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/BA/F_fmt_fp_ta98.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 56 of its 432 lines of code are new or changed and 57 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzFPA/A/F_fmt_fp_ta98.v of this fuzz target, with its module paths changed. *)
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
Ltac2 kr_t_F_fmt_fp_ta98 () := KReplay.lz_vm "#%8kI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only5GzFPA3Lib5Fcsr05fcsr0!t+q1A<F_fmt_fp_pre4midK00!uX<4list!sF/!w04Z00C;!tno=!tn+ta985FmtFp4midw!x]>Z01C!vCh4GzFP3Lib3Arr6u32arrC!xKr6ImageA5asegsC56Stdlib6ZArith6BinInt1Z3addC!{j@;bv_unsigned!v:@3!{LG1!xr25Logic2eq!y4>3nat00C!|,<lengthK!se@2!sEA!te93and00!vZ<2le!sB>t!yAn4Spec6Prelim4znthC!}bzlib4wval!xW@2!x29or!vJ>3mul!sC=opp!sC=powC!wd8not!s\=sub!sC=lor!wds!#3H$5CHR_f!t}9iff!t`<4land!#5u<prod00!u%n1P<!t~$_splitH6ffp_H3C!#8P|8K_prefix!t2~4K_pl!~F<!#<4&1K!w,A!#81r4Exec3evt!#:^~!#:^$;!v&'ost!u<r6MState2MS!t#r5Frame3mkR!#9}@7Z_to_bv!yV~4K_FtC!#BBw3fcv!zXD2C9!tJg6Common8PropExec7seg_romC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK!#D:~idK01!#CT~!#CT%fin!yE~e5K_pad!{ur2FP4frm0!wsA3Sem7reg_ge!~Gs4Step8rw_cells!#6&<list02I!~krCells4cell00K!t&}1!t&~5!z1~6K_jk40!{;~5K_jk8!|D~5K_plz!t/~5K_pfx!#3e~!#3e$2Fp!|+B!y|~02!xr~!xr$3!{,~!{,$12!t0~!t0$37!t0q9F_fwritex5wfile!u6{lib2zb!#@w~K_p!#WpsMem7mem_!#<ck!#DQ15munch!~6~!~6&3Wfp!u7ywmono!u7~!u7&8hi!#=S$!u<x3stk!#?Yxo!u+o!}j,X_Layout7got_ssp!t-{9ssp_guar!#DAr7ZBridge7zr_word!#VC28Zbitwise1Z<add_lor_land!#Vk;;land_nonneg!sK<:lor!sJ'4!sJ&9micromega;ZifyClasses7rew_!#X'>6of_nat!smB5mkrel!#Y177iff_sym!t034Znat5Nat2Z7inj_iffK!#]17eq01!t$3Peano2lt!s{>6inj_!sH@9is!vgC>pow_po!sN'!#^z74True!#^|=:pow!sf+!vd4:ZM!vo,!s_$!z3$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sR66VarMap1t03!sD@2!sD@1I!sD?!v@75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKi!#`o>uni!t\?4kind!vD8!t|39!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!#kj<!v>%!uvG5!sJF6!tYE3!uKI!t`G3!y'<8B!sJ&!sH6!|8-CZ!sT$Checker_sou!y`?bool!#zR-!sF81!t@A=!t@0!sR6!|P&4find!#<>p=!#E~-3<zboxed_intro!#r_;3orb!sC<4neg!#lx=eqb!#=Em!#lx,8ALT_FORM!#uG9x!#|_r!vX16!vX%00!we~39!we&eq!#=M78eq_ind_r!wE=b2z!#q\=tb!u4~47palt_eq!xny7INT_MAXI!t+x4flow!#rpo!t'-:!#Q>&en!t/n!#sy74!#iix4v_!#x0o!#HU-Binr64!$%I'_lit!t8z6zr_lit!#:%H5!#:sD7!#g{D5alu64K!sN@5Instr5aluop09!x/y6alu!x1u8StepFast;sf_evt_stepK!$7hC1!#tH@D!#tH%_obligation_1!vaHinstr0:K!#qOG4tree02!sSO1!x_;?!s<2>!sc$!sE+:fetch_word!#?/A2!t0Z8is_ecallI!vFM!#ozA7DecodeC:d!s-$_any!yU{8sf_congTK!utY>machine_result01I!snY=!sn'state00!#y6yv_addiw!{lA9bv_!#5h$!sNA8bv_swrap!#z,H4sext!#4fH32!#4fM1!szFlow3!#}&zw!vr%!#3,M;!#YV<modulo!#Hv59SatDivModCZ_mo!#[;&!#WYB7div_mo!#\0<3div!sC<=mod_pos_b!#Kp?:comparison!#Kv=!sL/2K!#Y2<!#iEr9LiaTuning9zify_doneK!#MK?!#Ww/!#PND!#Xt%5!sOK7!sOK4!#>G=3Pol!#QkG7!#?4D!#?WE4!#Lj75False!#F;o2SF;SFW1_lemmas:swrap32!#K_:6!#K_$!~9y5v_lui!}c=shiftl!#6KDconcat!trzb_lui!#4'M1!#Fa~or!#Dsyv_sltu!#88D2w0!uVz:!tQ%_b2z!t0r!$<?%6w0!#JB$!#;@K5!w3y8alu!w5%!|d{sub!u]N!#=Oz!u]$ub!zp|addi!yAr4StepD!#Qg'!#Ku&add!xy~add!#3gN8!sRN5!sRG;branch_cond03!#ECH6bv_lts!#JU~cong!#P^A6!wb&!tTz<sf_!v:&pc!#:E<ltb_l!#X$sSFModel;!zI&of_Z!#?,D6!#=[79False_i!#{/=!u;$ge!se85proj2!#4[{!x/u!}|$F!}|7_r!#5B}!#3+{6v_andi!$NtAbv_wrap!#8GM:!#5'~n!#5'H!#4'/2!#4'L!#nLp!#?o-;z!$+C$_lit!{v=!#rv+4Bool!s'$=negb_true!$'k?7eqb_n!#jlj!#kx8:!u8$t_m33!t5~49andn32_70!#Q#73and0!vH7>!vH$f!#4E$!$/6>eqb_eq!$Cdm!#m031!t'~!$Djj!t',!$hh%7zrepea!$ios!$e1%fmt_u!t&y!$^w&e!$U#p!t0-9EPAD_FUEL!wCz4zup!u2{CHR_minus!t-y8CHR_pl!t,u!v9&2u8!~&<9ltb_spec!$t,<7reflect!$oD?ax!sC<8max!t1$!#S+|ubw!t'zw!t'$!#ISM=!#_LM!#^%C2!sGC3!#Qd|l!$sc<4lx!#z={A!#z7-!$CN$!t7y9!uZ$_b2z!#B{M4!#TD~l!#|w~b2z!#JK|!#bjz!#I8$nd!}6N3!vbr!#Q-'7sf_btg!$s_yC!#L~&!%,D,C3!#Jy$7tactics<f_equal_help!#CF'5Lists4List9nth_erro!$3x<6to_nat!#EU~8sgtz_max".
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

  Hypothesis L_aec :
    forall m (x1 x5 x6 x7 x14 x15 x16 x17 x19 x26 x31 : word) (fc : fcsr0) K
      (ws : list word) (big : list Z) (lo a r rp z zm e p2 t2 a8 palt : Z),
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
    Z.lor t2 32 <> CHR_f ->
    (let? len := fmt_fp_len t2 (1 + p2 + palt) e in
     match len with
     | Ret v => Some (o0, v)
     | Cont (l, ebuf0, estr) => ffp_H4 o0 w fl t2 p2 (K_prefix K) (K_pl K) big a r z l ebuf0 estr
     end) = Some (o1, ret) ->
    evt asegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) (Z_to_bv 64 (-1)) (Z_to_bv 64 2147483647) (Z_to_bv 64 (p2 + palt + 1)) (Z_to_bv 64 70) x14 x15 x16 x17
               (Z_to_bv 64 p2) x19 (Z_to_bv 64 6431832) (Z_to_bv 64 e) (Z_to_bv 64 rp)
               (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) (Z_to_bv 64 (Z.land t2 18446744073709551583)) (Z_to_bv 64 (Z.lor p2 a8)) x26 (Z_to_bv 64 p2)
               (Z_to_bv 64 fl) (Z_to_bv 64 t2) (Z_to_bv 64 a8) x31)
          (K_Ft K) (Z_to_bv 64 0xbdc10) fc None m (seg_rom asegs)).

  Hypothesis L_bb4 :
    forall m (x1 x5 x6 x7 x10 x14 x15 x16 x19 x26 x31 : word) (fc : fcsr0) K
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

  Lemma L_a98 : forall m (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x24 x25 x26 x27 x31 : word) (fc : fcsr0) K
      (ws : list word) (big : list Z) (lo a r rp z zm e p2 t2 a8 : Z),
    midw K m fc 0%Z ->
    u32arr asegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    length big = 128%nat -> (forall i, (lo <= i < zm)%Z -> znth big i = wval ws i) ->
    (forall i, (zm <= i)%Z -> znth big i = 0%Z) ->
    (0 <= lo <= a)%Z -> (lo <= r)%Z -> (a <= zm)%Z -> (0 <= z <= zm)%Z -> (zm <= 128)%Z -> (r < zm)%Z -> (r = 0 \/ r = 122)%Z -> rp = (bv_unsigned sp + -1056 + 4 * r)%Z ->
    (forall i, (0 <= znth big i < 1000000000)%Z) ->
    (-2^20 <= e < 2^20)%Z -> (0 <= p2 < 2^21)%Z -> (0 <= t2 < 256)%Z ->
    (a < z -> znth big (z - 1) <> 0)%Z -> (Z.lor t2 32 <> CHR_f -> z <= a -> a = r)%Z ->
    (0 <= a8 <= 8)%Z -> (a8 = 0%Z <-> Z.land fl 8 = 0%Z) ->
    ffp_H3 o0 w fl t2 p2 (K_prefix K) (K_pl K) big a r z e = Some (o1, ret) ->
    evt asegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 p2) x19 (Z_to_bv 64 6431832) (Z_to_bv 64 e) (Z_to_bv 64 rp)
               (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) x24 x25 x26 x27 (Z_to_bv 64 fl) (Z_to_bv 64 t2) (Z_to_bv 64 a8) x31)
          (K_Ft K) (Z_to_bv 64 0xbdbbc) fc None m (seg_rom asegs)).
  Proof using J256 L_aec L_bb4 RIP IFX CTX0 CKB0.
    ltac2:(KReplay.run1z (kr_t_F_fmt_fp_ta98 ()) [] "#6_Jp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip'2p'3p'4g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q!sP%<O1S1=O1S1>pB1000Q1:!s%Vg002]g004;S1?g005]S1@Q1:O1Q1@g006=S1AO1Q1A!s%>g006[S1Bf<fPf=g008BS1CO4g008`g00::S1DfQg00;WS1Eg00<4S1FQ19p,2spO2S1Gg00<^S1H!vG5=<S1IQ!v9%JO1!s$-2S1Kf<!t6$=aS1Lg00>;S1Mg00>ZS1NQ1:f=O2g00?:S1OQ!s%~!s%~!s%~!s%~!s%3g00?YS1P!{X%QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1X!xS%S1Y!xb0!s$HS1Z!s/'[O1!s$~!s$vS1\O3Q1LQ1MQ1NQ1Af=O2Q!s;%Ag00@8S1]g00@SS1^f>f0!{G$@oS1_f0f9O2O2!sd$Ag00AKS1`f@f1!sJ$BgfAf1O2O3!#38$i201ipB1120!}~$^f:f0!sd'Q1`!sT%Q1C!sW'!sR']Q1^Q1Cf?O2Q1^f?f>!tD%^f@f>!s/'<O2!sP,!s<&>f=!sP'>g00DGS1a!~F$8O1S1bO1S1cO2Q1_fBf?!u&$DeS1d!t`%fC!tY$!s3,!sa%I!s+'!s%%!#6Q%eO1S1fO1S1g!s7%hO1O3!uS'fCQ1EQ1Kg00E?S1i!sr$4O1S1jfDO2O2!w3$!u5+Q1`fIf0O2S1k!tm$Q1k!tM'!s%;I!s+-!tn+!t}22!u112Q!u,%lO1S1mO1!s$V2O2!wk/g00E\S1ng00F9S1o!u''!vC&p!u;-I!s?/qO1S1rO1S1sO1S1tO2S1uO1S1vfB!wf&Q1u!x9%!xQ'BO2S1w!sB&oQ!t'&IQ!sn%xO1S1yO2S1z!s]+!sS'!tR%!xl${O1S1|!sH%_fJfG!xs$FVS1}!zU,Mg00FoS1~fH!sc$3!uo%!y4$O1!#;T&}!{l+GLS20fD!sR$7O1S2!{u%GiS22O3O1Q1^fIfL!y3+MfL!{X-!ss$!u['D!z{%!sr%5O1S23O2!st$IES24!sg&E!zg-g00I^S25p,2flQ23O2S26!ty%!t>%;g00J<S27Q1@Q!#<Z%O2S28O1S29g00J\S2:p,2o0p,1w!sn$fGfHg00L=S2;fRO1g00MaS2<fRO1fPfNfMfKfIO<g00OAS2=Q28g00OcS2>!t4-p,2o1p,3retO4O2S2?O3Q1?Q1Bf0fhfUQ1CO!uI$29Q!tP4JfKQ2;f1O1Q2<f1O1fSfQ!tJ$LO<Q2?O3g00PCS2@Q1Dg00Q[S2Ap,2m0!t}$SIS2Bg00TbS2Cfig00V;S2DQ19Q1KO2S2Ep,2gpp,2tpfhfgffp,2spQ!sI&EQ1KQ1iQ1jfR!}f$2fefdfcfbfaf`f_f^!sP%fLO2f]!s\'a!}V1!}Y2!}e22!s2:!|1%2FO1S2GO1S2HO1S2IO1S2JO!}XDS2!uT$L!tm&MO2!s0&P!s0'!uS0O!uS&\f[fZfY!sH%!wG$O2S2M!sb&K!sl+JO2fXOOg00VaS2Nf2O1!us4I!#3y0!s25!s;/qO1S2OO1S2P!u7'QO1S2R!uG,S!u\42S2Tg00XAS2UfW!x^$Y[S2VQ1:O1S2Wfjg00Z=S2XQ1DO1O7O3i212HHpB1121i222MV!s2$2fS!zo$=O1S2YQ!s%2!#E\3[[Q11!u'&ZQ1:O2Q1Bg00\GS2[f;f:f9f8f7f6f5f4f3f2f1f0O<p+01@fl!{V@afbQ2;Q2[f<!so9O<S2\!{t$Q2\O1fj!zu$efc!{u&Q1]g00]iS2]p+0!te$_PS2^Q2[f=!s{9O<S2_O1O2!sb%a1S2`Q2UfnO1O1Q1]Q10Q2ZO1S2a!#5F'Q1FQ2Z!#=^$a!#6{$2bO3O1S2c!sH$:g00bHS2dQ2NQ2[f?f>!tN7O<S2eO1f1O2Q2dp,1Ff!xG$f!#>|+31k!wk$!uQ&c2S2gQ1D!uT$!{+$GQ!#IF3!yk$5O1S2hO1S2i!yL1jg00dOS2kg00doS2lg00fKS2m!{''CO2S2nO1S2oQ2kQ!sG$ggS2pQ1[g00iCS2qQ!vR&!sF$Q!sb'p,1wO2O1S2r!s@5t!s@%s!s@'pQ1Wg00jeS2t!su5MO1S2u!s7-LO1S2v!s}2g00lFS2w!sf$S2xO!}B$!sI3mgS2y!sI&z!sI6!ye$!sD${!sg9oHS2|O2O1g010mS2}Q2lO1O3S2~O3!s$64Q1]Q!wnA!~a'2FO1S30O1S3!~<13!v+&g011MQ!wV$33!vZ-Rg012iS34!vZ+!td'!tO@!#6g,!t?35!t+-Yg014JS36!t+5!t&C!uP+GO1S37O1S38!t5/9!t5-Zg015lS3:!t59g017NS3;!t7%2|p,3fl0p,2j1p,2j2p,4lbfwp,1Bg018lS3<p,2o0O1p,5junk0O9!}y$!#E:&2;!xW%3=O2Q1^Q3=Q1a!wJ&>!#Aj'!sT+{!sL%2{!#A90!sI/x!#F&$2x!#Bn,8O1S3?O2S3@!sW+LQ1AQ2z!vL$!#Gz42Q!}x6!s%%4O1S3A!wp-!s$4S3BQ3=!#Gv$!tf&g01:JS3C!ud&D!ts%3D!#E#%!s$9Q2@Q1DQ!#?$'Q2BQ2C!wB&!#>i,p+01A!#7u$~!#>o:j!sy%f}f|f{fzfyfxfwfv!#<0%dO2S3EfuQ!#=:'e!#<L'hO2S3F!sy6g!sy&tfsfrfqQ!#=0'cO2S3G!s3&bO2S3HfpOOf3Q2TQ2UfoO1Q2Wp+01CQ!#;T,f1Q!#8t$DQ2^Q2e!#8R%Q!#8M$qO!#8M%2aQ!#7{&Q!#7v'BfAf@!#7|4O<!#7s&f!#O5/3!|A0EQ2j!{j'o!{s-[Q2qQ2[!t#7f6f5O<S3I!#5|-!#6b'!#6Q/Q2tQ!sN1!#6D'!#6<2Q2w!sQ$S3J!#5l7y!sD&K!#629!sD%L!sD%!#5`FEQ!#5+&Q!#4z0Q34!u'+!#4u;EQ!#4Q0Q36!s[5!sY4!#3u/Q3:!sY:!#3k$E!#3k@Q!#3fE!v3%M!#3f%MQ!#3^53L!sD&L!#3^;3J!}i&JQ!#3K23KQ1EQ3BQ3M!~R0Q3C!tK&N!sb&N!~MA!{R+r!{R@C!{T9!{RIF!{RB!|U8f6O<S3O!{RJO!{RMOO1S3P!{R;!sD$Q!{R;!sD$R!{RMF!{R@O!{RBF!{R7O!{R@F!{R7O!{R=F!{Rf!v3$S!{4&S!{R8R!sD&R!{R=P!zn&P!{R5Q!{R'S!{R5!tK$T!sb&T!{R>!#:w<F!#:w3Ep+0!vn%C!#:z:n!s|%p+01Bp!#;R,!#;3&Q3Ffy!#:y+i!#:y'lO2S3U!sx6k!sx%!#;j$fu!#:y+gO2S3V!s3&fO2ftOOf7!#:v%s!#:v'G!#:v/0!~5&t!~5@FfEfD!~;5!~5II!~5BD!#3<8O<S3W!~5JW!~5MWO1S3X!~5;!sD$Y!~5;!sD$Z!~5MI!~5@W!~5BI!~57W!~5@I!~57W!~5=I!~5f!v3$[!}o&[!~58Z!sD&Z!~5=X!}Q&X!~55Y!~5'[!~55!tK$\!sb&\!~5?!{A;G!{C9!{AIJ!{AB!|D8f:O<S3]!{AJ]!{AM]O1S3^!{A;!sD$_!{A;!sD$`!{AMJ!{A@]!{ABJ!{A7]!{A@J!{A7]!{A=J!{Af!v3$a!z{&a!{A8`!sD&`!{A=^!z]&^!{A5_!{A'a!{A5!tK$b!sb&b!{A<!#:N<J!#:N3Ip+01Hp+01G!#:N:r!s|%p+01Fp!#;%1!#:b2Q3Uf}!#:Z+m!#:Z'pO2S3c!t+6o!t+%!#ON&!#:Z+k!sb+jO2fxOOf;!#:W%w!#:W'K!#:W2!~,7IfH!~17O<S3d!~0GM!~0B!t+8f=O<S3e!~0Je!~0MeO1S3f!~0;!sD$g!~0;!sD$h!~0MM!~0@e!~0BM!~07e!~0@M!~07e!~0=M!~0f!v3$i!}j&i!~08h!sD&h!~0=f!}L&f!~05g!~0'i!~05!tK$j!sb&j!~0=!vC/N!zN?3d!z1Jd!z1MdO1S3k!z1;!sD$l!z1;!sD$m!z1MN!z1@d!z1BN!z17d!z1@N!z17d!z1=N!z1f!v3$n!yk&n!z18m!sD&m!z1=!$$u%3k!z15l!z1'n!z15!tK$o!sb&o!z1:!#99<N!#993Mp+01Lp+01K!#99:v!s|%p+01Jp!#9l1!#9M5Q3cp!#am$!#9?&q!#8['tO2S3!t27s!t2,!#Mh+!#9E+o!sh+nO2f|OOf?!#9E%{!#9E'O!#9E2!y;'P!#8QAKfJ!#9]6O<S3q!}FJq!}FM!sQ$!}C9!sA;<!sA-!}=GQ!}=?2[fL!ui9O<S3r!}ZBQ!}Z7r!}Z@Q!}Z7r!}Z=Q!}ZfrO1S3s!}<&s!}Z72<!sL&t!sL&t!#lU<w!sQ&u!}-&u!}j42y!sI$!}o's!}o5!sg$v!sg&v!}o;!vV/R!x4BM!x69O<S3w!x4BR!x47w!x4@R!x47w!x4=R!x4fwO1S3x!wf&x!x4;!sL$y!sL&y!x4@!sQ$z!wK&z!x48w!x4,x!x45!sg${!sg&{!x48!#6{<R!#6{3Qp+01Pp+01O!#6{:zO!#5o'Np!#7V1!#775Q3!t#$F!#6{+u!#69'xO2S3|!t26w!t2,!#J=2!#7%+s!sn+r!#7N%OOfC!#7+$p+01@!#7/'S!#7/:T!{8BOfN!{<7O<!{5BU!{562[fP!sw9O<S3}!{R@U!{R7}!{R=U!{Rf}O1S3~!{+&~!{R;}O1S40!sL%40!{R@!sQ$1!zi%41!{R8}!{R,~!{R5!sg$2!sg&2!{R9!vT/V!wL9Q!wN9O<S43!wL@V!wL6!sY9!wL%V!wLe43O1S44!v~&4!wL:!sL%5!sL&5!wL?!sQ%6!vc&6!wL743!wL+44!wL4!sg%7!sg&7!wL6!#3v<V!#3v3!}_$T!}Z$!#3v:~O!~j+Rp!#4Q1!#425Q3|p!#WA$!#3v&y!#3-'|O2S48!t26{!t2,!#Dz2!#3v+w!sn+v!#4I%OOfG!#3v+D!#3v'W!#3v:X!zP9SfR!zT7!#3m3!zM1Y!zM62[fT!su9O<S49!zj=Y!zjf9O1S4:!zD&:!zj;!sL$;!sL&;!zj@!sQ$<!z%&<!zj89!zj,:!zj5!sg$=!sg&=!zj7!vo/Z!vo9U!vq9O<S4>!vo=Z!vof>O1S4!$S8$Q4?!vo;!sL$@!sL&@!vo@!sQ$A!v-&A!vo8>!vo,?!vo5!sg$!$O6$Q4B!vo4!~Y=Z!~Y4Y!{w$!|=$!~Y:p+01CO!}P+Vp!#371!~p6Q48p!#Pd$!~\'}!}l'p+01AO2S4C!t89@!t8,!#@a2!~b,{!~b+z!#35%OOfK!~b,H!~b+[!~b;\!y|9WfV!z$7!~b9!yy%]!yye2[fX!tI9O<S4DO1S4E!yp&E!z>;!sL$F!sL&F!z>@!sQ$G!yU&G!z>8D!z>,E!z>5!sg$H!sg&H!z>5!v:+^!v:hY!v<9O<S4IO1S4J!ul&J!v:;!sL$K!sL&K!v:@!sQ$L!uQ&L!v:8I!v:,J!v:5!sg$M!sg&M!v:2!}P=^!}P4]!ze$!{'$!}P>GO!|>+Zp!~-2!}d6Q4!#K9&L!}F,B!}S/EO2S4N!t;9D!t;,!#>>2!}S+p!}{%!}V&~!~%&OOfO!}V,L!}V+_!}V2!yM%`!yMh!$T%%!yS3O<S4OO1S4P!y#&P!yM;!sL$Q!sL&Q!yM@!sQ$R!xd&R!yM8O!yM,P!yM5!sg$S!sg&S!yM3!uS5]!uU9O<S4TO1S4U!u,&U!uS;!sL$V!sL&V!uS@!sQ$W!tj&W!uS8T!uS,U!uS5!sg$!#~8%4X!uS0!{x=b!{x4a!y2$!yM$!{x>KO!zc+^p!|V2!|46Q4Np!#G;$!{x-F!{x/IO2S4Y!t;9H!t;,!#;Z2!{x0D!sw/C!|Q&OOfS!{{,P!{{+c!{{2!xi2_f^!xm7O<O1S4!$&a%4Z!xf:2[!$_L$!sh5O<S4[O1S4\!si&\!y'@!sQ$]!xB&]!y'8[!y'+2;!s4$!y05!sl$!#|#%4^!y01!u05a!u29O<S4_O1S4!#};%4`!u0@!sQ$a!tB&a!u08_!u00_!u07!sl$!#}M%4!#}M-!{8=f!{84ep+01d!xb$!{8>O!y{,bp!{n2!{L6Q4!{E$Z!{80J!z?/MO2S4c!t;9L!t;,!#9B2!{80H!sw/G!{i&OOfW!{8,T!{8+g!{8<!xF$!$f|,!xJ/!{8%d!xC&d!xC?2[!$gk0!sm,O<S4eO1S4!#ws%4f!x`8e!x`0e!x`7!sl$g!sl&g!x`/!t[5e!t]9O<S4hO1S4i!sm&i!t[8h!t[0h!t[7!sl$!#yZ%4!#yZ+!z;=j!z;4ip+01h!we$!z;>S!x~,fp!zq2!zO6Q4!s=$^!z;0N!yB/QO2S4k!t;9P!t;,!#7]2!z;0L!sw/K!zl&OOf[!z;,X!z;+k!z;<!wq$gff!wu7!z;%l!w$&l!wn72[!$oG$!se5O<S4m!x30m!x37mO1S4n!t1&n!x3,!t32i!t59O<S4o!t30o!t37oO1S4p!t3&p!t3&!y>=n!y>4mp+01l!vh$!y>>W!u2%S4qp+0!s9%!yw/!yU6Q4kp!#=~$!yA-RO2S4r!s6,UO2S4s!tA9T!yD,!#5i2!yD0P!yD/O!yu&OOf_!yD,\!yD+o!yD3!wO-kfj!wS7O<S4t!wO0t!wO62[fl!sh9!z%%!#sL%4u!wi'1]g01;jS4v!#Qj$2!s;+=ES4wg01>`S4x!x0$!sE%3!sE%@FS4yQ1D!s@2!#R['22!vh$!$lS3!$s0&!s$$2S4zg01AaS4{fmO1O4!t'%CLS4|!sn,~!sn$a!$bI6!$g9'AO1S4}O1O1S4~!$bG12S50Q1K!t+'DeS51!t+'g01FBS5!#|/'!#{?%g01GbS53!#{?$!#TA&S54O4Q!sc,Q5!#ma'mp,6canary!sW15O4O!#?U+!{x;22!{x321p+020!yD$!{x>[!z],np!|V2!|16Q4sp!#>c$!{u-V!zy/YO2S56!t;9X!t;,!#7H2!{r0TO2S57!s6,SO2S58p+01aOOfc!{x,`!{x'23!{x0]Q!zN+4!#4Y$4wQ!zD-5!z&%!z?15!z?25Q4zQ4{fp!yn&Q!yi+5Q!x~,!x<,5Q52Q!xO15Q53Q!x12!t[46!t[76!t[26!t[&q!t[46!t[86!t[56!t[3!yd=6!yd45!vj$p+023!yd>_!xO+2!s'$!zB/!yx6Q56p!#>4$!yd-Z!yd/]O2S59!t;9\!yd,!#7k2!yd0XO2S5:!s6,W!z@&OOfg!ya,d!ya+7!#6[1!wt18!wt79!wt29!wt&t!wt49!wt89!wt59!wt4!tD4:!tD2:!tD&u!tD4:!tD8:!tD5:!tD1!y8=:!y849!v<$!v_$!y8>c!y8,6p!yn2!yL6Q5!wy$n!y80^!y8/aO2S5;!t;9`!y8,!#5-2!y80\!sw/[!yi&OOfk!y5,h!y5+;!y53!wZ0<!wZ2=!wZ&x!wZ4=!wZ8=!wZ5=!wZ2!t,/>!t,&y!t,4>!t,8>!t,5>!t,/!x_=>!x_4=!uf$!v1$!x_>g!x_,:p!y=2!xs6Q5;p!#:m$!x_-b!wf/eO2S5<!t;9d!t;,!#4%2!x_0`!sw/_!y8&OOfo!x_,l!x_+?!#ke92@!wC&{!wC4A!wC8A!wC5A!wC0!si/B!si8B!si5B!si,!x+=!$zf32A!u8$!uV$!x+>k!vo,>p!xb2!x@6Q5!sB$6!x+0f!w3/iO2S5=!t;9h!t;,!~u3!x+0d!sw/c!x]&OOfs!x++20!x++C!}e3!w#'D!w#8E!w#5E!w#-!sQ/F!sQ5F!sQ'!wP=!$k?32E!t\$!tz$!wP>o!v;,Bp!x-2!wd6Q5!s3$:!wP0jO2S5>!s6,!$X3'!t;3l!t;,!}f3!wP0h!wP/g!x%&OOfw!wP,4!wP+!$kr2!vT+H!vg5I!vg'g01IDS5!zb%O!%9M$^Q1CQ1!#rz%1!#rz&S5@eQ5@Q!sR$fw!sR/2|!sR%2|!sR&g01Jcp!#?x&lO!%Pd'EQ!#3:$!s>'S5AQ!zK$!s8+O2Q!$8w$!sI,BO3g01KKp!#3s&!vv$4!tK'5!s>/O2Q1d!s@%!s=$O2!s3,mO2S5C!tn&L0p!#4o&n!su0!s>0!zQ%!sh'20!su/nO2S5D!su'TS5E!u\$!%Tf%!xJ$O2S5FQ!%U%'Ag01M;S5GQ5FO1S5HQ1cO3S5Ig01M[S5J!sd$A!sm%O1Q5G!s]%O1!s?$Mg01N@!vi&5Gf1!sI$f0O1!t-&Mf1f0!vK$N]!s1$2O3i241ypB0124i251x!s1$5S5KQ5FQ5Hg01O@S5!sy%HO2Q1\Q1cQ!s7%1cO2S5M!%AY$kO4Q5IQ!u\0:!{r$O2S5N!u\-Q5GQ5NO1S5O!uW&PQ!uR?5KQ5NQ5O!tD&5O!tU,!tJ&mO4Q5PQ5Eg01OZS5Q!tL$=!#rX'2S5R!%]+U!s%~!s%~!s%~!s%a\!#U,1!s$~!s$~!s$^S5!#wc%5GQ5RO1S5TQ1|O2S5U!{g,5Q!{b$_g01P2Q5RQ5T!{_'TO2Q5SQ1|!}6'|O2O<p,4J256O4S5VQ5Ug01PTS5W!#3m+<O2S5XO1!#4p%5GQ5XO1O2Q!sK+,2o1O2S5YO1S5Z!sN-!s7$[O2S5\!sT0!|a$]O1S5^!sT-!s7$_O2S5`!sT'!~`$@O2S5a!tO0a!tO'!u~%b!sA'TO2S5cg01Q9S5d!%[n,IQ1fO1S5eO1S5!s0$gO2S5hQ1_Q1CQ1pO2S5i!sm'!#kH%1C!%@k%!sS%jO2!%ZW-S5k!#:k&!sd$lg01QaS5mg01R=S5n!s`%f1O3pB0000i262HapB0126S5oQ5lQ5m!tA'!t'/!sF$pQ!u7%2!vy$qQ!tl+21!tl2!sH%r!tl3s!t/&!tW%21!tW,!tQ't!tQ1r!tQ3u!tQ&1yO2S5v!tQ,1y!tQ,z!tF3w!tF01y!tF5x!tF0!sh0!sF$y!tF'tO2S5z!tF-t!tF,u!tF3{!tF1t!tF5|!tF1u!tF3}!tF&3?O2S5~!tF,3?!tF+3@O2S60!tI061!tI03?!tI462!tI03@!tI263!ui'aQ!zb$64O2S65!tQ,64!xd2!sH%6!u|267!tY064!tY58!tY0!sh0!sF$9p-0p-!%k|$!s%-2kg01RaS6:g01SMS6;g01T9S6<!#?`$TbS6=!sR$UO2S6>Q!s?$Q!s:&TO2S6?!s4'PO2S6@O3S6AO3g01UKS6BO2S6CQ2kQ6:Q!s/]}Q6:!$Sp%!s$-Q1@!s>$g01V7S6D!th$!s+9g01VUS6EQ1Af5O2f5g01W3S6FQ1AO1O4S6Gf5Q!s5+!s202!s2-1!s{'!s8%f3!s625!s65!tB$!xE$HO4S6IO4O4O4g01WQS6J!sM$g01WoS6Kg01XSS6L!s;'Y>S6Mg01Y]S6NQ6Ng01Z=S6Og01Z]S6PQ!sQ&Q6MQ!sG$Q!sB$[AS6Q!sB;eS6R!v/%\PS6S!x$$CO2S6Tg01]3S6Ug01]ZS6V!sA$3O2S6W!t~$^=S6XO7S6Yg01^]S6Z!t27Q!tI9Q!tD$Q6TQ6UQ!t&&!%mT%2S6[O4Q!t&%\!sfNI!sf+]!sf+^O7O7Q2VQ6NO1Q6K!sr9P!u0b7O2S6_!tC&g01_AS6`!sc9\Q!tbJ!tK>g01_eS6a!tV$WQ6_!|n$`HS6bQ!s<&[Q6]O3S6c!tc&!uyx]Q6bQ6T!w3+d!sVB!vK$5eO2S6e!sa0!tnF!ys:^g01`oS6f!sE7f7O6S6g!t+]\Q!t#:8O6S6h!t#/!sh:Y!v1BW!y\$!wl'O7O8!s$,g01aS!sc,OO2S6ig01b5S6jf0f2Q5Lg01bgS6kg01cGS6lO2S6mQ1LQ!s9%gf0f2O2Q6lO3dg01d!~?&f1O3S6nO4S6oi274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1pB012:i2;4__x2!s4$;i2<4__x3!s4$<i2=4__x4!s4$=i2>4__x5!s4$>i2?4__p!sl%?i2@4__p!sl%@!#:99!#Sd%f0O2S6p!#SZ'f!~P$q!s3&2O2S6rO2!#T=,f5!#U#$6r!s6&3O2S6s!#TG$L!t+$Ef2f6O2Q1Ef3!#7B$tO3Q!%w4'5!%~u-!%vy+!tO'6O2S6uf9!s:%6uf;!s0'Q1^f6Q1Ef7f8!#ZM%!#=^,!s+>12:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@f0Q1_p+02FQ1zO2Q1^p+02DQ23O2!#W{$2F!s8$O2Q!#fE$!#^A%!#WH$!sB'S6vfEfFfG!#Y&'op+023O=i2A7__arith!xl$Ai2B8__sat257!s8$Bi2C!s8'8!s8$Ci2D!s8'9!s8$Di2E!s8&60!s8$Ei2F!s8'1!s8$Fi2G!s8'2!s8$Gi2H!s8'3!s8$Hi2I!s8'4!s8$Ii2J!s8'5!s8$Ji2K!s8'6!s8$Ki2L!s8'!u&%Li2M!s8'!u&%Mi2N5cstr!t7%Ni2O!s5$!tX%Oi2P!s5$!ty%Pi2Q!s5$!uB%Qi2R4cstr!s4$Ri2S2J!s@%Si2T3LW!s3%Ti2U3LB!s3%Ui2V2H!su%Vi2W2H!s>%Wi2X1H!s1$X!#^Z+5A!xJ$Q5AQ5B!#[s%e2Q6k!#8Z$f[S6wg01g8S6xg01gVS6y!x4$Q1CO2O1Q6xQ6yQ!&#%%g01h!z~$!sB$S6!yO$!$:p$Q1Cn010!s#$20000O1g01iRS6{!}<%g01ilS6|f0!tL%Q6w!t'%p+020!t=+!sy@2i2Y1!#M8$YO2Q!t%'Q!s|:1!s|J!sw%!#fS<!%,132Mp+02Lp+02K!#fS<27!#e>+Jp+02Ip+02Hp+02G!|R+!#gE,!#eB'21!#g0%!#f]-22!#ed,25!#fZ924!tB,!#gj2!#fZ-20!#fZ-o!sW%=OOp+01@!#f]+<!#f]'!%,Y2!w<=3!w<Jg01kQf1!sh64!shHS6}f0!#6Z'1Q6}O3g01m7S6~!sx$!s~45!s~H!yj$!sz$0g01mUS70g01n2S71Q!#ex'6!w2,1O3i2Z4palt!y_$Zg01nOp!#oM&3!&0K$!#eu4=O2S72!#c?172O1S73!#c?$74!#c?B72Q73!#ZM%7!}P$!#c?/oO4S75Q74!#df5?O2S76!tM36O1S77!tM&8!tMD6Q77!tM'7!tM321O4S79Q78Q5VQ5UQ!#[|-@O2S7:O1S7;!#4Y&GQ!s7%<O2S7=Q5ZQ5\Q5^Q!#[51DO2S7>O1S7?!s`-!s7$!s{$AQ5bQ5cQ5hQ5kQ5oQ5pQ5qQ5sQ5tQ5uQ5vQ5wQ5xQ5yQ5zQ5{Q5|Q5}Q5~Q61Q62Q63Q65Q67Q68Q69!#?6%!#PG%!#P7&!#NK%1O2S7BQ!#N;%!#DRRY!#DR:3O6!#DO-YO8S7CQ6iQ6opB212!#:&$!#9v$9!#B+$!#AD$S7D!#A6&]Q6pf1O2Q6q!#>Z3?S7E!#>?'J!#YX$!#4S&7O!#:g$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#9k$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$UQ!zp%!yO/7;Q!y#27?Q!xWsQ7DQ!v5%^p+02HQ23!v5%H!}}$!v5~!v5Hp+01]O6f2f0O6!#4O%2Q70Q!#4E-!#3x$!#4E&Q!#5_:6!#5_-S7F!#5b@]Q6pQ1^f!%&s/S7G!#5D$Q7FQ6k!t3$!#Fp%!t>$!sT,!#8I4!$E',!sR%1!#83<7H!#@O$7!&Ae/i2[5E!#6p$112[!$Fb&f4!sK+3!#5I+7:!#5<-7<!#54%I!#54C:Q7<!#54&<!#5432O4S7JQ7!#tC6BO2S7K!#6[2KO1S7L!tM&M!tMDKQ7L!tM'L!tM44O4S7NQ7M!#6[5CO2S7OO1S7P!#5y,OO1O2S7Q!#6X;GO2S7RO1S7S!s]-!s7$TO2S7U!}#r!#6R3!#^%$!#6M+!#[]\!#Qc$!yG'S7V!#Vh&7W!sfA7VQ6UQ!sV+O7!#6u:!$$:,!t5,X!s9$!{2'!zn,f!#Hr$!#3C~!#3C@B012[!|3,CO3Q!zz%!yY/7PQ!y427SQ!xd~!xdt!#\>'7YQ7W!x&H!|9$ZQ7X!wk~!wkPi2\1bn0112\00020101f2O!#OV$\f3f1O6Q1]Q6sQ1^f3!y{/!#8=;7!#FvN29Q6kQ29Q71Q1~Q1~g0203S7[!{N/\f0!#;b$8O2Q2=Q28Q!&N\30Q1H!sW%4O2S7]Q1;g021QS7^Q27Q27!t?$!sY%O2S7_Q1AO2S7`O1S7aQ29g022nS7b!u9&E!s%$!tR%!tI&!tT'9O3Q7^Q7`Q29f0!t_<f0!tY%cQ27Q!t>$!sV&!tY/Q29f1g024OS7d!s]$!&Gn'p!$6C&>p!$y5-!#X[%p+0!#P=$Af1f0f2O>i2]2p1i2^1li2_5ebuf0n200112]00012012^12_i2`2p0i2a4estr!sH&`!sH']12ai2b3leni2c1vn10112b00021012c1012`Q2VQ28O1S7e!sF%5!sF$!sO%!xV01Q2?O3i2d1z!z/$dp+01Df4f2!#?=$!xn27\f4!w'%7O2Q!x4$Q!wd$Q!w_%6!w_57O2!sZ'8!w_1!w@FQ!w;7<!w@'!$}E+!#S?$!$@L$p+02@!w;'!w#7!vq7!ve9!v]J!|y$:g0260!#SY+8O2S7f!s6,6O2S7gO2S7hQ1:Q1LQ1:f!sV&!#C6%9!vN&O2S7iO!#d'$\!}~%!sx$!#>\&:!s\+f0Q1F!s1$!t5'7O2S7!&>V%Q!sl+d!sl,6!sl5!tJ$f0!sY35!sK48!u?&O2S7kO2!tJ&!uL%lg027KS7m!sJ$g0295S7n!t@%!#9S~!#9S>!#Nh5!#N^_!#kHES!tC$3O2S7o!#nS5!t&[g02:SS7pg02;:S7q!s<$!#@e$pO2S7rQ19O3S7s!tB+S7tO8!#P4@S7uQ!#II0!#JL$!s8$qQ1_f!%L}&S7v!#PE-S7wf!y#$K!y#&!s|$!#;q~!#;q?!{T$6!zL'fO2S7xQ!zG%8Q!zB%8!zB~!zB~!zBU7pQ!y4%7rQ11Q1xO1S7yO3S7z!y1-{!zP+!y<G|!y<-_f0Q!&io$S7}Q!y,3~!y,%Mp+02:!y,~!y,P!#4u/Q7xQ7!$Hi$7kO3e!sE&7h!s5%g02;]S80g02<ES81Q7fQ7gO3S82g02=!s6'!s~,82Q7kQ1:eO3g02>NS83!#g^1Cp+02!%Pq3!#e$$Tp+02S!#g[=?!#7p$S84p+02Rp+02Qp+02Pp+02Op+02Np!#hP0!#8Y+9O2S85p+02J!#ga/:O2S86!s6,=O2S87!tN9<!tN'8p!#i%5Q2M!v/$!sQ$E!#gV$H!#gV+!%Q0'2!%Q0'g02@2S89!zZ$7O1S8:Q1a!&TO0!&iF4!&fT72Q1h!$@9%8;!$@L38<!s95=g02@US8>Q8:Q8=O2O3S8?g02AHS8@Q81Q89Q2ZQ1aQ3!tj$AQ8>!s7&!sv$2O3!sI,4}O1S8B!sI-;!sI31gO1S8C!sI&8CO2O3O4S8DQ1jQ2Bg02B4S8E!y^$!s+?g02Ba!&hA$8FQ2=!#TP%EO2Q8FO4!s8,MO2S8G!s;2SO2S8H!sv'!sf&Q88!sd&!sQ+,2gpO2S8I!tO1!t?-J!sY&S8J!s;,QO2S8K!sT6F!sT+L!t4-+02VO2S8M!uc7!sd-K!sd+N!u$'4O2S8O!u?37i!u?3+02UO2S8P!t'8Q86!t%+Q!sX,OO2S8R!t'4f!sR+S!$5w$Q2W!ws=!u6-L!s_+T!v~+s!v~$U!sT6I!sT+V!wV-t!sV$W!u=9!t0-X!so,PO2S8Y!sR4M!sR+Z!vG,Q2EO2S8[!u@>Q85!s`+\!t4,RO2S8]!u>6G!sT+^!wU/TO2S8_!t0:7!sZ+`!sX,NO2S8a!wU4j!xZ+!s$%!#3x%!#4i$!'$U7IQ2SO1S8bO1S8cO1S8dO1S8e!~w+2S8f!#4_<O!#o8$;Q10Q8!}7$!~2$hQ2=Q8gQ8?O2S8iO2Q1LQ8hg02CNS8jQ1DQ2TO2Q8iO3dQ5!$/m$2DPS8kO2S8lQ!$0$%2E0S8mQ8?O1Q8k!sR&1;Q27g02F0S8n!#Rf$8oO1S8p!tD$oQ2>Q!s?$Q8DQ1jO!{~$q!tR&pg02F\S8r!s{&qO3dg02GMS8sQ!';/%2HnS8tg02J6S8uQ2B!{8=!s+%LQ8a!#3\$!x4,!yr+!#9-6=!#9-$!wt+S8vQ!#3_+NQ8]Q8^!s?%w!xc,WO2S8x!tI1T!t5?!%Xk%O2S8y!tf2f0O2S8z!yp&{O4Q!#3y2!u70p!$[C%8|!zL+}Q8YQ8\O4S8~!~XF!#6v%S90Q8UQ8JO4Q!}q,XQ8KQ!}2&!}#3QQ!#7D3p+02H!tW'91O4Q!#4{:!u3+>!w4+S92Q8RQ!#4_&S93!|6%IQ!{O+E!{O+X!#}`,2i2e1!#zU$eQ80Q81Q85Q7jO3Q7if0O5!#RG'K=S94Q85g02L[S95Q11!&nH$96Q89Q96Q1CQ8>!s/%O2O3S97O2S98O2S99Q!#R^2g02MCS9:Q8:!$d_$2:!#_r$9;O2S9<O2S9=!#Ro49!#R%2!sh'f!$+p%2O2S9>Q!sb+!#R20!t>/9!sW-?!#R8'85O2S9@!#Jj%9!#Jj%9!#}U5AO2S9A!#lQ19AO1S9B!#lQ$9C!#lQB9AQ9B!#lQ%9B!#lQ33O4Q9C!#mu5!vG$D!tJ3DO1S9E!tJ&F!tJDDQ9E!tJ'E!tJ45O4Q9F!#mr5DO2S9GO!$X|,9!xu$HO2!#mo;HO2S9I!sZ0IO1S9JO2!#wjr|Q!#KY&Np!~?%pB!#KY~!#KYU!zD'Q9@!zB+Q9?!#Ka+99!s5%g02MjS9K!sU$9g02NUS9Lg02O=S9Mg02OiS9NQ85O1Q9KQ96Q8:Q97O3S9OO3O3S9Pg02PQS9QQ85Q97!tY-9PQ9?!#L4$Q!#L/2!#3}/wQ!#7F4!#6y3!#[z/!xa$8!#8[/Q8MQ8~O4S9R!#6T$!#4PHQ89Q!#JM2I!#JD>!%<J0S9!'1U3S9TQ!#J+$9T!#4T$Ug02QoS9V!#I;,IQ30O1S9WO1S9X!#If+!sv$!#If+!#J%'8B!s<$!wA%Y!#Ia$!#9%6!#;X4!vd19=!#@{,Q8xQ!vM5!#A/2IQ!#@g/9Z!#8>>Q5LQ!#@W'9UO2S9[!#@W&Q!#@R$8fO2Q9[O3dQ!#@B&Q8mQ9U!#@=-!#?}4!ul$O4O2S9\!#?}&Q8r!s^%9\!su$!#?s%Q8tQ!#?iG^Q8R!#?i%P!z-9!#>Z1>!#?i1!w4-TQ8HQ8{O!#JQ/XO2S9]!tC090!t/?A!#?c'9^!{h?;p!#T;$!tZ0!|T2!#=e3<!sT+S9_Q8KQ8QO!#KFF!#C-%S9`Q8UQ8N!#?l2]!#?l:}Q8_Q8V!#A^F?!tj-a!#A[&O!#H^'JQ!z6+F!z6+Y!#?N-!#?I%!#4z&Q9LQ9MQ9NQ86O1Q!#4]$Q9=!#?Y'A!#t#$R[S9bQ1EQ9;!#Ic9!s%V{!~s3!~y'cO1S9d!sD;eO1S9f!#v?%2Q!s6%gO1S9hO2Q!s@%!$>8%!xr$f0!#?j+!#>|3BO2S9i!#=X2iO1S9j!#=X%k!#=XCiQ9j!#=X&j!$+O6Q9k!$/,,>!$/,/@!t5&l!$,^C>Q7@!$,^&@!t546O4Q9l!#>g5EO2S9m!#>3/mO1S9n!#>g=IO2S9o!sZ0oO1!#>drg02S;S9p!#ti$p+02NQ1C!x3&S9qQ9!&X#%1CQ9q!s1,hO2S9!$Ty%Q!zV%!se%P!se/s!sO&tO2S9u!$Sd-g02SlS9v!s_,O!s_,!tC&!'@X&9hQ1CO3S9wO1S9x!s<'s!sb$iQ9hg02TMS9yQ!t?&O2Q9tO!'X-'g02TjS9z!sE%Q5Lg02UQg02V!&5H%!uG&eS9{!$6O$9uQ1_Q9t!st&g02V]S9|g02W9S9}!u',Q!u'2S9~eQ9!}k%!$l9%Q6:g02X\S:0!$kn0RO2S:1Q6@O3Q6;!sB%g02YH!s-%Z1!ur%O2!sI$S:2!se'>!sR+ZZS:!'[U$2[CS:4!s~$!$#P%2S:5!t9'SO2S:6O3!s6'QO2S:7!$kv%6B!vP$!$lF$!ts+!s~$Q:5Q:1O3!ts1Q!tY,?!s8'6!sN$!sv0!$m5+!$-^+!$kM$EQ1Af2O2S:8!$l&+!s+5!sM$3O2S:9f3!$l],!s2FO4!#m{Z!$iaB[Q7p!#t'%!x_$::!#mp+:;!$ciC!s=8g02[dS:<!$1cT::!$f@06S:=!tR,!u?@a!s+-WQ6TO3!uM'fO2S:>O3Q!$i?&g02\HS:?!t@'!$k5$!&$|$6[O3!tL'8S:@!uxC!#q4,!#yHCbg02\kS:!$W?$[Q:>!t:+S:B!$eu$!$IAE;!s+$!zf$!s%&!#x0+!~?%S:CQ9wg02]NS:D!$x-%:!#8|$A!~L%f2!#5/,:F!#4&'f4O2f3!#3s+!t'$rQ1_f2Q1zO2S:GO2S:H!sr%f3Q1~f4!sl$O3!$bSFf0Q9y!#3w+S!tT/I!~}%9bQ!s1&!sH$f2f3p+02@O!$_`$!#<w,RQ1~!#7T/R!#6s2!tg%e!s_$V!s+$W!s+$X!s+$!#PCei2f!$a'&!$bu$!$ih$!$LCN9<g02]kS:JQ9;O1!$I9&p+02:Q9<O3g02_PS:K!#?e&Q1A!$]$6!#Dw;!s+$91Q8Y!#HB%M!#E9,O!#`c&:L!#G{+90!#aR:f0O2S:MO2S:N!#Dd$:O!#HI0YO2S:!#]w09`!#HI>B!#HI':Q!tB8!#HI%<p!#uF%:RO2S:S!#HO+!#I`+`Q8]Q8}!uG%T!#H/D!#KL$S:UQ8UQ8T!#H/2H!#H/99_Q8P!#aM%!#IsB@!#H/+:V!#Is-S:W!#H2$K!#H2+G!#H2'Z!$_<-!$1n,:g02_lg02aHQ!#`:$1sO1S:XQ89Q:XQ1aQ9cO1S:YQ8>Q:XQ:YO2O3S:Z!#F^$2GO1S:[O2O1S:\Q!$4+31HQ9e!#<^$]!#`4'!#_P$:]!#Of$!s1$Q:]!#W}+:\!s5&!#Wx,ahQ8:Q:XQ96Q:ZQ2D!#aw'5O3S:^g02bPQ:Z!{X+:Q:^Q:]!#W`F!s+$!zo59_!ws$:PQ!xj'!w%I!#W33!#z?4!s/'!#Jc+S:_!#Jh3:`!#W%%:`!w;%ag02cl!#V~+2OO1S:b!#Vv+:!&&]&:ZO2S:c!#V`;!ud2!y{%:]O2S:d!uo@!#VU2!#VX$dO1S:!#V]-:f!zA?!#V]/:aO2S:g!#V]19ZO2Q:g!#V]2:a!#V]@!ui$O4O2S:h!#V]-!s^$:h!#V]W!|u%F!}T0FQ8y!#5A'i!vj-`Q8zQ8`!#4s0!wS$j!wG1U!#4s>C!#4s+k!tA,!#4s4=p!#nZ%:lO2S:m!#4s+!#62'92Q8H!xA$S:nO4S:o!#4vD!#8$$S:pQ8UQ90!#4v2_!#V#:`Q8M!#VW$!#X|1!#4v4A!#4v,q!#6e+O4S:r!z&%LQ!y[+!&K&'2[!#V&5!~F$!#nB+Q94Q:SQ98O2S:!xZ%!#4A/!#e+':l!#m`$:tO2S:uO2S:v!#m`0Q:RQ!#RM%:Q9>Q!sF+!#mD8!sU$!#mB&:wO!#mB&:SO2S:xQ7mQ:Rg02dXS:y!#9z+!#mR%<!#T0+9G!#T0-9!%R^%:z!#U?CGQ9H!#U?&H!#T06S:{Q:z!#m@5FO2S:|!#Vf1:|O1S:}!tM&~!tMC:|Q:}!tM&:}!tM48O4S;0Q:~!#UZ5GO2S;1O1S;2!#U%+;!#3R$;3!#U];KO2S;4O1S;5!s]-!s7$6O2S;7!#mL|Qp!#b#$pB!#mL~!#mLD!yT&:Q!xH%!w#/;2Q!vZ2;5Q!v2uuQ!$C:&Op!$=3~!$=3M4!#pZ<:x!#pZ+:w!#?[,s!s5&!#bY4:S!#bY'S;8Q9QQ:S!#p30;8Q:w!#?QL!#9#0:d!#9#%S;9Q:jQ!#7H&!#5_H!#oaE2!s;338O1S;:O1S;!$:},S;!$:w4;=!#?i%;!$:r$;>Q!#og'!$:b-;!$:b0!sA+8A!s]%?!#oZ$;@!#?x5!ul%!v?0UQ!#;>4:v!#:|/:n!#<R$!vF/!#@'2IQ!#?{/;A!#9F>!#?{/;>O2S;B!#?{1:fO2Q;B!#?{2;>!#?{@!ul$O4O2S;C!#?{-!s^$;C!#?{WJQ8]!#?{$!#<Y+FQ9^!v@'!yw+:UQ:dQ92!#?x0[O2S;D!w;1p!#?x>D!#?x';EQ8{O4!wz,9aQ8_!{%&!#?BD!#B%$S;FQ8UQ9`!#?B2P!#M::2Q8x!#Mj$:!$-nBBO2S;!$8}';H!#A7&O!#nF'MQ!xz+I!xz+\!#nFG:m!#nF+:v!#nF/!#V;%:t!#V11!#;x&A!#C<%>p!%\|%;I!#lj69m!#></n!#<m$;J!#><CmQ9n!#><&n!#<m37O4Q;J!#lU,R!#lU/T!t5&K!#lUCRQ7!%_q&7T!t549O4Q;K!#=y5HO2S;L!#ky-;L!#ky$!#=s9LO2S;M!sW0M!#lR,!#k]&!vs&!$`5$O!#\w-;N!#kg-;NO2Q!#k\3!sd&Gp!$Fs%!#[80!%@[0!#;yk!#lH&!tK&Rp!$B<$!#\]3!#l<&!sS/Sp!$G?%;!#m&,S;PQ!#_Z&Q9yQ;P!#lY'b!s3'S;Q!#_o,9z!s>%Q!#lD&!vC&QO2Q1_Q;Q!sg+|Q!#lB&!tP&T!u&$!t}4S;ReQ;R!%Yk:!#j^&A!#jH6!#k?$WO2S;S!#k%26>O3!#jg+!s/&1Q!#kh&!#klF6?!#kl=!tJ%VO2S;T!#m[,?!#kwJ!#km:Gf5Q:9O4S;U!%Y^2!sG%I!s=/O!#k\E!#j`D!#h0D!$ba`!#j/$VQ1AQ37O2S;V!s4&9!x&$W!#id+!%QF[g!tWA;!tW$!$d/7!t6Qh!t6BVQ7pQ!$]p,!t6+!#jz&!#j~P!s+$=!s+$>!s+$?!s+$!%Oo9:CQ!#k#'!#jm-6O2S;X!#jp6^f2Q1Ef4f5!#FZ%1]f8!%NZ$!$eP'f:Q1_f6!#k@$;YO!+HY&5Q1~f6!#k=>!%NvY^!%~N%!&iq%!s3%TO2!#k{'!#3X%V!s>&S;Z!#5&-[!#k}'T!sL$Q9bQ!s;&Q;Zf2f3fWp!%Dd&CO<!wB$!#<Y0Up!$WL%;\!#lL-Q;\!#lJ~!#lJ7!s+$!#l>T:uQ:JQ:t!#l9+Q:lQ:uO3Q:K!zh$IQ!#l0V8NQ8H!#Dp$!#B/+FQ:Q!#Dp4pQ:dQ9a!#Ki$]!#Ds+\O2S;^!s|0;!$66?E!#Ds+_Q:OO4Q!#EZ':VQ8PQ92O4S;`!#DvF!#F|$S;aQ8UQ:UO4S;b!#Dy0M!#Dy:aQ9]!#]m$!#K>1!#Dy4CO2S;c!#Dy'd!#Fh+S;eO4S;f!#E#$N!#E#+J!#E#']!#k;=f6S;gg02gSS;h!vL&;IO2S;iO2Q!#]K3!%<,1!{X$=O2S;jO2O1S;kO2S;l!#]T&S;m!#^J%2n!sr+Q;g!su+;jO2S;nO2Q!s[,!sX'!t>/!$xO$nO2S;o!s4&;iO2S;pO2!#Mi$qQ!t:&AQ1CQ1!$MK0!sl$!$y?';!'|f$1!tD/!$y4%!{'&!sb4!%^J%!sZ35!sN6!v\$!tb%rO2Q;pQ7mQ;IQ!#_P$!#HA$!#Xz%>!$5~5FO2S;s!#^>1;sO1S;t!#G@%u!#G@B;sQ;t!#G@%;tO!#^>7vQ;u!#Ia,I!#Ia/J!t8&w!#IaCIQ9J!#Ia&J!t84:O4S;xQ;w!#HU5!yz$yO1S;z!#H#,!s7${O2S;|!#H^;MO2S;}O1S;~!s`-}!w:$<0!#_P|Sp!#uN$pB!#_P~!#_PK<Q!x3%!w#/;zQ!vW2;~Q!v2u!#_P+Q!tX$!#_P~!#_PO;oQ7mQ1CQ7n!}A$!v?~!v??!%=HY7!#F{BTQ7pQ!%%7,!%=E>7ZQ60!%=:+S<!%;X$!$Uh~!$UhF;qQ;rO3eQ;gQ2n!#7l$<2g02h8!s6'!sR+<2!sR'hg02iZS<3O6Q80g02k7S<4Q;hQ;iO3S<5g02kc!s6&!sg-5Q;r!#d=E;]Q!#>~4;!$+Y3;n!#a0+;DQ!#>^$S<6Q2WQ!#<oH!#dS6!#dV12!#dn92Q!#dR$S<7!#dL3<8!s959!#d_%<9O2O3S<:Q8@Q<4!#dG%:[!#db+!sd$!$w{,C!sA-7!sA&;?O4S<;!#dd/!uo%!vT0!#A00!vT&lO2!#A8,;e!#^;&N!#dV3!#}^'cO1S<<O1S<=!uJ+2S<>!#@i>!#df/<:O2S<?O!#df0;AO2Q<?!#df2<:!#df@!un$O4O2S<@O!#df,!s^$<@!#dfWTQ8_!#Ft%!#D&'FQ:k!#Ft3;FQ:dQ:VO!#df/]O2S<A!wC1a!#Fq>F!#Fq'<B!{>3!sW%!#CX$@p!$VV+!{R+!|&':qQ8M!#HP%O4S<C!#GCB!#IO$S<DQ8UQ:pO4S<E!#GC0z!y1$S<F!#GF4:VQ:P!#eq$!#gI1!#GF4DO2S<!#eA'<H!#I;'<IO4S<J!z2'OQ!y[+K!y[+^!#eG580Q!#3g%nO3Q;lf0O5!#LW$f<!#LV?!v35!ui2:N!{t-!thN!#I0/Q94Q:]Q95Q!$nM+a!#3:,!s%'5f!~p,KO1S<LO1S<MO1S<N!$n|%<N!#3#$O!y4%PQ!$5S4!t$7!s%M!tB%Q!#4Q2!s$7S<R!s,%SO2S<T!$6h/AQ!$X_k!s%;!u$+RO1S<UO1S<VO1S<WO1!s$aS<X!#X4&Q<X!$&m&!}{$YO3S<ZdS<[Q<Z!#SQ%<X!#KL2!$rU-!&}W$3!t$$!}^%!vH+!#KY$AQ!v^%\!t@'S!sf'!x7a!s%E2Q<V!v&C!s$AS<]!s/$2S<^O3S<_dQ<_!v5'S!v5,:M!ul3:Q<T!w'&:Q<T!sE$eQ<^f0!$GI%XQ<Y!s3-!sO&P!sO&!#pp5]O1S<`!$n$+<O!#eb$S<aQ9QQ:]Q!|C$!#?T'aQ<T!#?T?!~zD!#5+,f=O2S<b!#<&'S<c!#37N!#|}B2!s;-!{i5!s>'<M!w`/!$a`3S<e!s95f!#?_&f!#3^$g!#}@+2!$=y,<e!#?\/!$><-!t7$2O3!w7$S<h!#?\0!vb-!v1%!#9&1!vb%<TO2S<i!#95'<!&CC%!vX%!#?_2IQ!#?O0j!#70>!#?O0gO2S<k!#?O1<>O2Q<k!#?O3g!#?OAh!#?O'l!#?O/gO1Q<l!#?OV90Q8P!#?O$!#<3+FQ;E!#?O4aQ:dQ:q!z'%m!#?R+^O2S<n!zu1D!#?R>!'V^%O2!t>,!#?O4Ap!%CB+!tZ&S<oQ!#@c';HQ8x!#A-%O4S<p!#?RB!#B,$S<qQ8UQ;F!#}g1!|h/>O2S<r!|h-s!y]4qQ8zQ:U!#A3-!uB7p!$fu%<t!#?a'u!#AY&S<v!z1,PQ!yj+!'Wo'2_!#?^5<aQ<T!%,_/mBS<wQ<TQ<bO2S<xQ!#=64~Q<S!,<E$S<y!#;{'!#8N-!#9h$!{{%zO3S<{dQ<{!#6V5!sx'!%Y,0f?O2S<|!wt&!tD/!x0$S<}!#_-0f>!sx5Q<S!%Y7%!sT-!#7_%yO!$?J&<rO2S<~Q7mf>Q7nf!#^b,;y!#];-;{!#];$=0!#^MCyQ;{!#^M&{!#];3;O4Q=0!t5-4!t506!t5&1!t5D4Q;6!t5'6!t54=O4Q=1!#^G5LO2S=2!$#E-=2!$#v?PO2S=3!sW03O!$mJsQ!%[`~!%[`8!%sK,S=4!%T-MQ1AQ7G!%Sq1f0fSfO!%/5~!%/5Y!{q$Q<~!{r%yO3eQ<z!#@#4x!|H0=!|v$=5O3e!#XP$n^S=6!~u&3S=7g02oJS=8!#30&!tC+=7Q=5!#?}@!#6Z,!#5b7<i!#5b'!#5'$S=9!#5-F!#X=B!#?}7!#@':!sM%!#X8%S=:O1S=!$>4'S=<O1S==!#?u3=>!s95?!#@0%=?O2O3S=@Q8@Q=6!$W6+30O1S=!$>U,!sl$!#@;+!#@V-!tB$!#@V,!#YO,=!%RL%S=BO4S=C!$>r5<mQ!#<I'!#;D1!#@V%yO2!#;L'Q2WQ!w@,!#@S2!#@V$!u~$D!ue+2S=E!#9o>!#@[/=@O2S=F!#@[2jO2Q=F!#@[2=@!#@[@!uf$O4O2S=G!#@[-!s^$=G!#@[W!$TG$F!#=,/!#`8$!#@[1<DQ:dQ;H!zk%H!#@[+_O2S=!%Tm0<q!#@[>H!#@[F!%p`$!#@[0=J!xI,;dQ8z!#B:%!#yID!#C6$S=KQ8UQ;a!#@X7<|!#@N+=L!}j3;H!}j$pO4Q!#[l1!#@N4FO2S=!%R['=N!#BU&S=O!t+%P!z/%QQ!y`+M!y`+`!#Y18!#4H%rO3Q<y!#@\-30hS=QQ;h!#Wa2<QO1S=R!#W:%=R!|F%SO2S=T!#z#6!${G+=U!#ye'=V!#ye5=Qf0Q!sk$!sP,!#yZ/1EQ1C!sH$O2Q=V!#?z%=U!#P['=U!sa$e!sV,;o!sV&g032ES=W!sh+!#6t'QQ2n!tE,eQ;hQ!#i5%Q9M!uw$K!uq$9Q=SO3O3S=Xg033nS=Y!sD$6!s>%!sv+XQ=U!#iAE=HQ!{E+!z@2!yO&}O2!zH+S=ZQ2WQ!xQI!#7t<!#Pa@!s%1!xW%!,_O'S=!'#,3S=]!s95^!#7Z&^!y0%_g035MS=`Q9M!#7<6]!#iJ;!t?$2O3Q=SO4S=a!#7</!v-%!s2&!|e7!vc%=UO2S=b!|p+!|9%O4S=c!vf%!#7B2IQ!#7:+S=dO2S=e!|[?!#7=0_O2S=f!#7=1=EO2Q=f!#7=3_!#7=Aa!#7='g!#7=/_O1Q=g!#7=V:UQ8x!#7=$!#3t+FQ<B!#7=4qQ:dQ;dO!#iC/`O2S=h!{,1K!#7:>I!#7:&S=i!t>,!#7=4!&,4$!#7=/!|+,<H!t11~Q<Sf!%wq$=jO2!#93%O4S=k!#7WB!#:2$S=lQ8UQ<D!#Q1=!$uM%!#7^%m!yw4dQ8z!#Qs$!#Sx1!#7^4GO2S=!#t@&S=oQ9]!~6$S=pO!#Q-'RQ!y~+N!y~+a!#7[5=XQ=Uf0O5!#3d3!{9'!zo?!~y:2!#30<!#D51!s/7!,Xp-S=q!s3/rO1!s$AS=s!#37&s!#37$tg0369S=ug036eS=v!~y&!#Cm/r!#3</!%L8-!tN$!sA&11!#DP%w!~@0!uP02!$yw$=x!th5yQ8>Q=wQ=y!th%zO4S={!#45%!w4'6k!#;v$7WS=|Q19Q<}Q;GO3S=}!#D#6!w#8!s%$2!#k?=S=~O2S>0!sx?8bO1S>1O1S>2O1S>3!sc+>4O2S>5!&J^1>6!#5-LtO2S>7!#5-2eO2Q>7!#5-3t!#5-A{!#5-&>8!#5-/tO1Q>8O3dg038DS>9Q!#504!~A/!}L8=b!}L+!|m0f0!|lF4!x<%Q=}g039eS>:Q19Q=eQ9KQ=w!s2$zO3O3Q!s?+!wV&jO2S>;O3!w%-101Q>6g03:JS><Q=}Q=dQ=~Q>4Q1j!yl$z!#W&%!xJ%=!s4&>4O2O9O4Q=}Q6kQ5LQ6kf0O2S>>!w&&!y}%=jQ;cO3f0O3!u+$!sA-!#5~-!$P[$<t!sP&!$C<S;aQ:j!#9%$!#8H+FQ=i!#9%3!sB+!#9Y%S>?Q:dQ=N!#9:0cO2S>@!t>7FQ9!$BB%>A!#9K>L!#9K'>!#{h96v!#9?-!tI+bO2S>C!yT'o!#9L5C!s}%DO2Q<uO!#IzF:!#Iz%>EQ8UQ=l!#9I=C!#9I,!zx3=NQ=bQ<q!t}/aO2S>F!t?3!#9S1J!u`+S>GQ;DQ<!#;T%!{^%U!{8%f1Q>0Q!~a3!{x&Q!{x+d!#zd-i2g3KovpB112gf1!yx<!$|G$<GO3S>HQ6lO!,vc$!,vf$!sZ$71!'K{$S>I!sF&_f2f1!$^&&S>JQ1_!sI%!sX,!sG$S>K!sX$S>L!$Q4%>LQ1_f3f!$^h'g03;o!sc%f1n20!uX'1!uY$000i2h1m!~=$hi2i1n!s1$iS>!#aX$AQ>J!uY$h!s+$iS>Nf0Q95Q19Q>DO2S>O!s4&=MO2S>Pf1O3S>QQ1_Q>OQ>PO2!#es%!sL%!v8/!se$R!yi%!#f8$_!t&+!x/+HO2S>TO2S>U!#44%df0Q>Rg03<OS>VQ>R!$Dl5OO2S>W!$Dl1>WO1S>X!#d6$>Y!#d6B>WQ>X!#3|&X!#d63AO4S>ZQ>Y!$}S5QO2S>[!tM3[O1S>\!tM&]!tMD[Q>!#~o&>\!tM4CO4S>^Q>]!#e`5RO2S>_O1S>`!#e2+>_O!yH$a!#ef;VO2S>bO1S>c!s]-b!s]%d!#el~!#elJ!#d{,!&UCUg03>2S>eQ1A!&;?/5fO!zs$fO2S>gQ6UQ!%HR%!zS$<SO2S>hQ6WO3S>i!#fX%!#g,@>iQ7pQ>f!#g,'!&<#C>j!t^$G!$fx&nQ5jO1S>k!|:&!wJ$!+0_%>lQ5jO!$j&-!sh$mf0fYfU!#gO~!#gOI6!tt$R!~w'nO2S>n!~g+>U!~J%!uP&FO2S>of0!~<,!~U$Q>V!s-%!~;5PO2S>p!|l3pO1S>q!|l&r!|lDpQ>q!|l'q!|l4BO4S>sQ>r!~;6!|l$t!tM3tO1S>u!tM&v!tMDtQ>u!tM'u!tM4DO4S>wQ>v!~;6!zM$xO1S>y!}\-x!}\%z!~;<WO2S>{O1S>|!s]-!s7$}O2S>~!~>~!~>L!%S5-!&`[U!}s%6W!}ZH!&G#$!}Z-S?0!}]D?1!}]$}!}]&>k!-8:$_f1!}I&S?!}L1?3!{6%]p!#?s$!st$!}R~!}RI!}0%EO2S?4!|t$O2g03>US?5!#G%T=KQ<A!#G%$!#F7+FQ>B!#G%<!#GY%S?6Q:d!#CB;I!#CB+?7!#F%0fO2S?8!ta7FQ;D!sZ&9!#GL>O!#GL'?!#Dl8!#Yq%Ip!$+7+!#GX3eO2S?;!se&>G!se0>oO!#k35>T!sm+!#GdE;!%+m$S?<Q8UQ>E!#Gd=F!#Gd=?7Q=bQ>?!u1/dO2S?=!t?3!wH2MO2S?>!wK+?Q<nQ=o!#Gg-XQ>!#GN&!+Kx'2!+Kx/!#7g5QO2S?@!#6@1?@O1S?A!#6@$?B!#6@B?@Q?A!#6@%?A!#AU7?CQ?B!#7g5SO2S?!&/k2?DO1S?!&/k%?!&/kC?DQ?!&/k&?!&/k4EO4S?GQ?!&/n6TO2S?HO1S?I!#70+?HO1O2S?J!#7g;XO2S?KO1S?L!s]-K!s]%M!#7dp!$u[$!$u^+!'Wl%!$}B'7!$}B0OQ1P!tV%NQ6@O3O3S?OQ6B!$}=-S?P!%j72!'V^%2!s6;!s<2:8!'Wo$!s=$7B!'Wz-!|[&!$'ZB!%h&?!#L[$hQ;WO3S?QQ7p!$|9%2PO2S?R!#9K&!$z}Y!'0~84O6S?S!$|PG!&z#'?T!tTs5O6S?U!tTA?R!$|n/S?V!tT/!s~96O6S?W!$}0Q!$|v%i2j4__p!#u>$j!zO31_Q>l!#Ro$]f3!$|\%!',:,?XQ1]f5Q:GO2S?Yf7!$|$E!${n%!s+$jf0Q:D!${j+^O!${w%f[O2f[!s9$fE!${4$KO!uA%!#=l~!#=lA!s-$g!s+4X!v[$gQ!#V3$>HQ8k!#V|4>I!s=&^f1f!vZ$Z!#Vv%?[Q1^f0f!~8$\!sU'K!sU$S?]!#Vp%?]!wE$f3!#Vp,?4S?^!#Vs>!#b,$!s+$5S?_!tb&?[!wC$4!s+$5S?`Q>QQ1^Q>PQ>O!#J^+n!sU$^!#V&0Q?4!xh%a!#Jg0G!#Jg%GQ!#T[$!#S:->`Q!#Rm1>cQ!#RHs?1Q!#D4&\p!#@e$!wd$!#D4~!#D4E^!v4&S!vw+?a!vw%!ts$!#NO-Q?4Q>V!s+$sQ>rQ!#Ka->yQ!#K<1>|Q!#Jls>jQ>mf0fZfV!v\~!v\SH!z3$Q:K!#_z$Q!&{<$FO2S?b!xX&S?c!#hM%!&{e&f0!&{S5I!%/,%1!&{S+JO2f!+gA$2K!&{ShOp!&g4%!+b\+2Xp!%1e&Up+02S!&{S~!&{S3!yv$\fAQ8kg03?TS?d!#3l%?c!#4C&!v%$!vx&GO2S?e!#3n&!zh'Q?bO2S?f!sa&71Q?e!v_&!sk$!#4V&^Q!w\+Q!#DI$!#C$-?IQ!#B[1?LQ!#B6r!#5>%!$um3!%?^,!#@a&S?g!#@^_!$Dx$!#@d'!&$G,S?h!&#{L!si'!#^P-1aQ<UO1S?iO2S?jQ7V!&%P2!#>'F!v&&1^f0Q>lO2S?kQ1^f!'2Z%Q?i!#=g+f2!#^+2!#=M$f0!#<y'O!'JZ~!'JZF?feO4!$4T$29!~=3H!~=5IO2fF!'Ll%!~=iN!~B'!+mn+!#NM$!#N\$p+02R!~=}!'-\,!$kZ%=TO2S?lQ!$:Q3!yN%m!$TN+!$fpN!#Ch%O2Q!sh+!$fk&!s~%n!#O:%?i!$fk,IQ!$d}'?oO3S?pdQ?p!#;>&i!tB,:M!s~3:Q?m!$;H'?m!sE$eQ?o!$d}@?l!sO&!$d}1!$du-!$;6$O3S?q!$du%=S!$<$,?qQ?m!%bbK!s+/>?Q=I!#Z0$!#WD'!#X'1!#X\1N!#X\&!#WB%S?r!#ZU+?<!#ZD>KO2S?s!#Uz't!#Xp0hO2S?u!#X+8!#[|%S?v!ti?Q!#ZG+w!uB9!#ZG$Kp!$5g+!#ZG3gO2S?!&&iBLO2S?y!u@+z!td1~Q<Sf!$G'%Q>G!vD%{!#ZaC<n!su&|Q8UQ?9!#Za=HO2S?}!#Zd<tQ=b!#[K$!#^92!uA4O!u|+S?~Q=hQ!#_#$O4S@0!#ZW$ZQ>5!#ZW%V!#ZW'i!$jTJ!$Qp12!s>6!$@i,@!$1#4@2!s953!$4X%@3O2O3S@4!$jO+!$j4-!sa$!$jO8!t7$!$@a%3S@5!&%e;!{E2!v\%?mO2S@6Q!{&&?uQ!xN'!vS,!x{&!$5D,!$2g+O2S@7!vr=!$2S1@4O2S@8!$2S1>5O2Q@8!$2S2@4!$2S@!ua$O!sx$9!$2S-!s^$@9!$@[V>AQ=h!#3K%!z,+FQ?:!#3%&@:!vb-vQ8zQ?z!}+1iO2S@;!w?1|!~J?R!~J+@<!{B8!~J&Lp!$'a&!~J,!#3l'??!}o6!~w'!xJ%S@=!}oD!#6@%S@>!}o$<O4S@?!}r<IO2S@@!}r=zQ=bQ?6O4Q!#45CP!}r,@AQ>F!#3s&@BO4S@C!zH%[Q!z%+W!z%+j!$@^5?qQ?m!$Q0/?oQ?sQ?}O2S@DQ!$P_4E!w$$!vP%S@E!$Pc'@F!$P<1p+02K!$h}%!su%G!sZ%HQ!sR9!#6=$S@IQ@F!#<J%@I!#<J'@IQ@IO3eQ@Hg03AKfH!s[$O2O!+w]-!t<%sO2Q!t<%Q=!#Y{$!s5%!#<&&@D!sr&!$Pt$!uf%3S@Jg03C6!uv'!sU,JQ@I!#<YK!{_2@6!{_'@;Q@=O4S@KQ2WQ!wqIQ!%:hP!#6k0;:!#68$L!#6K4M!s95N!#6^&!%-g$@OQ8@!$PD+!$`?-!sd$!%xL,!'4$,!t:$!$`u5:[O!'3x$@P!#6t/!v&%!v]0!|T7@E!|J0@BO!#mw%[!#6q3!#6t$2O1S@!$CY+2S@R!{v?!#6y0OO2S@S!#6y1@7O2Q@S!#6y3O!#6yAP!#6y'T!#6y/OO1Q@T!#6yWEQ>F!#6y%x!#3-7!#672!,7b%!#5d+!z_,|!z_$?!#7@0jO2S@U!w]1>!t/?S!#7@+V!t`9!#7@$M!}j'!tZ-!#8Q1!#5H4N!#5H,W!#7c5!#88&!|u%O4S@X!#7cB!#:X$S@YQ8UQ?vO4S@ZQ8WQ!%;f6??Q=b!#By$!#F%2!ty4Q!ty-[Q>C!#9G'\!zo'\Q!zH+!,;M'2k!$aU89MQ?yQ@@O3Q@E!#7K/DTQ?s!%:53I!s%12!%:5,!~A%]O1S@^!$as%@!$[i$@_!w~%`Q!#8:3!'qm$L!t&9!s83!s%^!%8GVS@a!s73b!u?%c!%:m1@b!#9:%AQ@bg03F1!yQ$HQ1JO1S@dO2S@eO3S@fdQ@f!#O[%@b!#Pw225!#9T&>!'`o$!$}x'!vE%MQ!tO'g!$}{0!vb&!st3f0!sW&Q!sW-!#;<%cO!$}~&?yO2S@h!'+f%L!%W:%L!#{|5UO2S@!&lh2@iO1S@!&lh%@!&lhC@iQ@!&lh&@!&lh4GO4Q@!&lh,>{!t=/>!&>7%@!&lhC>{Q>!&>7&>!&>74IO4Q@!&lh6XO2S@!&lh/@mO!$~A>\O2S@n!sW0nO!$~A~!$~A~!$~A'!&db'1|O2!%t_4!'SNE@o!se$!'SN,!/=u$!'SK1@p!#nV$a!#7+%!sj$!'SK~!'SKS5Q@h!|U+cO3eQ@e!#Yc3@`!}_0K!}_+q!$~d&3FWS@rQ?s!$n++@_O3S@sO3S@tg03GC!sD$6!s>$!#DG+tQ@q!#DG?!#:%4!#9_$!s8&X!#<C1p+02M!#:o'8ZO4S@u!#A&%!#99I!$n=E2!#7f9!s;-@!$mr,S@vO!#6|3w!s95x!#Do&x!#9O$yQ=`Q@r!$mr&aQ2HO1S@z!#D\,w!#D\/1aQ1mO1!sF-v!sF&@_O4S@{!#Di0!#=|9!#=k$!#=81@c!#A3,WQ!vs7!#Dw2IQ!#Do0|!#=M>!#Do0yO2S@}!#Do2RO2Q@}!#Do3y!#DoA!$`?'@~!#Do/yO1Q@~!#DoV?6Q>C!#Do%!#@`'FQ?w!#DM3@>Q@6Q@WO4O4SA0!#DP+kO2SA1!w>3!#DP=!,Ow%O!$~^?Np!$\O+!#VF&A2Q!#Ea'?~!#D,5!#D}&!#FC$O4SA3!#D,A!#Gd%SA4!y@${!#_[<!&}]&fKO2SA5O2SA6!}O'A7!#DZ4@WQ=bQ?<!#FUFR!u\+SA8Q>@!#F>%SA9!zR']Q!z3+Y!z3+l!#DZ8@rQ?yQ@sO3Q@c!&X+,!%#+7!{E%2hO1SA:O1SA;O1SA<!#DG%A<!}v$A=O2SA>O!%#<5A<O2SA!#wI'SA@!%#7:!sf$!sP,!%#75A!'JM$A!'+9$:QA?!#UI'A?!sa$!%#70!sV&!%#2$!s3$!%#20!t@+!%#2>A=O3O3SAAQ!%#,'!s9$!sq'AAQA!'?l@!y{;!yj&!xb1@g!#4+/!yP'A9O4SAB!x[G!#7|B!#eZ4!s%7A!&N}-AC!#7i3AD!s95E!#7|%AE!y+%FQ!%#3-!$ru-!sd$!%#38!t:$2O3QA=O4SAG!#eP5A0Q!#3W'!~R8A?O2SAH!~F+Q2WQ!v[,!#7d2!v5'>!u;$IO1SA!$u~+2SAK!|g?!#7t/AFO2SAL!#7t2|O2QAL!#7t2AF!#7t@!uq$O4O2SAM!#7t-!s^$AM!#7tW9Q>@!#7t$!#3z+FQ@<!#7t4YQ@6Q?~!#3m$N!#7t+lO2SAO!{-3!#7t=U!#7tFOp!$IZ$!#7t/P!xT,@AQ8z!#9S%!#eFC!#:O%SAQ!|n6!#Ce-N!#Ce&AR!tE-S!#80AOfLO2SATO2SAUO!#e~;~Q=bQ?vO4Q!#Xm1!#8,4S!#8,,VQ?=!zv&SAWO4SAX!zv%^Q!zG+Z!zG+m!#805AAQA?!#7}0A6!#7}33!#As$!s4,!}i%YO2SAZO2SA[Q!#fO5QAT!sV-2SA\!#8#+]!#7X2A5QAZ!#7X$]!#7X%!sB/!sn0^!#7p+^QA^!#7p/!#R=$A6O2!sv'=W!t'+!#7,'[!s]&!#7h$A6!#7h,YO3SA_O3SA`Q=Y!sB$6!s<$!sd,`QA^!#f5EANQ!{c+!z^2AH!z^+SAaQ2WQ!x$I!#HSH!#7U92OO1SAbO1SAc!#764!%aT4Ae!#7I&e!x^%f!#7I/!#f8-Ad!#eu81aQ!t:$2O3QAYO4SAg!#7I/!ur%!vS0!|`7A\!|I0A!#Df%h!vO%!#7I2IQ!#79+SAiO2SAj!{s?!#7<0fO2SA!%aG2AKO2QA!%aG3Af!#7<Ag!#7<'!%aG/!s^$A!%aGW?<Q?=!#7<%!#4^,@V!#7<3A4Q@6Q@AO!#eY/mO2SAm!w91Q!#79>V!#79&SA!%5%'!#7<6Pp!$'W+!tZ'!{e+@[QAH!#8p%O4SAo!#7<B!#9o%!#79@O!#79'p!#79,q!#eG:@AQ=bQ?|O4Q!#K%1!#6d4T!#6d,rQ?;!#Kr'sO!#Gk%_Q!yl+[!yl+n!#eG;AUQA_O3QA\!%7L7!{2'!zh?Q!%7LJI!~a:IQ9!#d@'SAt!~O3!s$3SAu!~_'u!~_%vQ=ug03Hb!~F&!#Sz-At!~a0!#CG'=A!s<'!%6n+lO1SAwO1SAxQ!%6K$A!#U2$AyO4SAz!#3&%!v3'!%15$6xg03ITSA{Q19QARQA?O3O1SA|!#C';!uw5!/iB&SA}!s/'!'_%0B0O2SB1!sy7IQAIO1SB!$+r'SB3O2SB4!%6A1B5!#3tLvO2SB6!#3t2jO2QB6!#3t3v!#3tAz!#3t&B7!#3t/vO1QB7O3dQ!%6<7!}D5!|R%!s8&!#@e2!'Oj&fMO!$Wd/!#7I0!|6,!%6b'!|5?!%6b&A|!%6D%Aj!%6]+Ay!%6],AjQ!%6R5B5Q><QA|QAiQB0QB3!%6M%Ay!#g6%B0O2!s1'3!%6J%A|Q6kQ!%6@'6xQ!yr&p!yr&!%6E0!sF+!#42-Q!#a]&!sX-!$nJS@>Q?!%HP%!#7B+FQAn!#7{3!sB+!#8S'6QA!&2{03!{$$!$m|9?;!s]%!#8?=YO!#HR?;O!#80-!#9N'oO2SB9!yV'rQAHQA8O!#HPF?8!#8:FR!#8:&B:!#RR/!sY&!zc:SfP!zc>!tW/AVQ=bQA!uJ0nO2SB!#YeBW!v,+Q?uQ@[O!$m},bQ!%6f&B1Q!#3-2!{|&^!{|'31!{|-3i2k2KfpB112k!%6e'!z@8P!z@1SB<!%6M$!{S%A<!#GS%AQA<!#GD&?O2SB=O3SB>dSB?QB>!#sY$QB!$j8$!t;'6y!%sL-!t>&S!t>$SB!%N&$BA!&Rx$SBB!tE$!#sw$f1QA<!+k?&!sr2!x/$A<!s[%C!tz%!#us$BA!tL2f0!sO+D!t+/0QB@Q7mQB@g03JA!td'!#tl5\O2SBE!#tl1BEO1SBF!#s]$BG!#s]BBEQBF!#3B&F!#s]3NO4QBG!$qg5^O2SBH!tJ3HO1SBI!tJ&!&vKCBHQBI!tJ'I!tJ4PO4QBJ!#u%5_O2SBK!#tP-BK!#u%?cO2SB!&um/BLO1SBM!#u+s!+i<~Q!#}-%SBN!%&+GBN!&MiM!v8%!#~5$_Q@b!+O`%!+d5~!+d5FO3O2SBO!|z2B@!|I+P!|I$g03KdSBQ!sL0!~0%T!uK%A<O2SBRO1SBS!%Bp%!sQ%!sN'U!sN/T!$]<-!sO%BR!$k'$BU!t3,BTO1SBV!}t&!$k/%L?QBRO1f0O4QB!%5n$!$lI,6y!%DG%BW!$_5%!'gK%f2f1O3SBX!07_&SBY!sC,1f0O3SBZO!#6+'y!%D]%B[!tf&\!t}&B\!s],3f2O3SB]!sz'g03L`!$lsJ!u1&BY!$lp-f0!vN&V!zJ&^QA<!u0%_!'ig+!s<$O3SB`O1!#5V%!s\%W!s\&!$iM$!tu'0!sT&bO1!#5['!sV+dO2SBcg03M!~[$W!#5_5`O2SBd!#4;2dO1SBe!#4;%f!#4;CdQBe!#4;&e!#4;3RO4QBf!#5_5!uE$g!tJ3gO1SBh!tJ&i!tJDgQBh!tJ'h!tJ4TO4QBi!#5_5cO2SBj!#5-/jO1SBk!#5b=gO2SBl!sZ0l!$'eu@oQ!$%@&lp!#BW$!~0$!$%@~!$%@ASBmO6!zb-c!z4&n!|c%!&t~'X!,c|%!#rQ&37!#L~$oO1SBpO3SBqf1Q!$j6$!{?+Y!zg$!sx&r!sv0Z!,dc$BsQ!sd%t!#3^+!sJ+Y!sJ&u!sJ&v!t'0Z!t',!}~+NhSBw!sa%!{w5!zS$x!zS3xO1SBy!zS&!'KoCBxQB!#K#'y!zS7SB{QB!'Ko6!}i$!'Ko2B|O1SB!$4^%B!'KoCB|QB!$4^&B!$4^4VO4SC0QB!'Ko6eO2SC1O1SC!'Ko,C1O1O2SC!'Ko<iO2SC4O1SC!'Ko,!s7%6O2SC7!%1GsQ!$4s@!,7M%!,Sj$6mQ6nO!,K5$!,7Y<C8Q!,74,nQ1|!$iF$np+02[!$kX~!$kXFO2f0O4O1i2l1E!u$$lQ1}QBqO1SC9eQC9p,5L_aecp+038p+037p+036p+035p+034p+02o!uH+mp!#3f&kp+02hp+02f!xq$Q2[p!->,?p!-KM?O<SC!#Di$p+02bp!$77&`p+02!vz$^p!%D1&\p+0!t<%Zp+02Yp+02XfWg03PNSC;!0/#$!uD$24O2SC<Q1!/~S%p!zk$!zh$=!s;$!/`$/!ta$!/_`7SC>Q!-=1,38!/N8:p!,7h$!s9'!/Mp8p!,J-&!s9%!/Mm;p!-7K%!/MO,5>O1!sL6!/X7%!/MZ9SC?!u42!/@=9p!,L+$Q!/?x/SC@!sd3!/4'/p!,KV&!/$&+SCA!sY3!/$z/p!-0+%!sY0BQ!-}L&38!-v}TSCCQ1]Q1]Q5C!${[$1m!-n@%SCD!sA&!%49&!-2t$!sK$l!#rk/CE!sP3!/Wu$!s0$!+qR&CF!#E4%1A!z~$Q1EQ3Bp!-2b%3SCG!tU$D!s^&!-_=&SCHO2SCIO2SCJO2SCKO2SCLO2SCMO2SCNO2SCOO2SCPO2SCQO2SCRO2QC;!-RO'38O!-Pr&2k!$ui&AO2SCSQ2!&GL$!-@+$GO4Q2kQ!s=/1E!vY$5_O2!s2+[O2!sO7Q2|Q1aQ=xO1!sS$!s6&12!$:z$CT!vL$4Q2}QCS!,qE&SCUp,!-GO$38O3SCVQ!-LC2!s>%W!y124z!y1,5S!}k&!{J+!-Y0/!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!}'0!s$:SCX!|:%YQ!-D},38!-@|&SCZQ!-@T,38!#i<3!#lA4!s/-2IO1!s$?SC[!u+'v!t},SC\O4SC!tE02KQ55O4SC^O2SC_O2SC`O2SCaO2SCbO2fsQC;QCVQCbfo!s1$WQCafk!s1$YQC`fg!s1$ZQC_fc!s1$]QC^f_f^!#^P&O4O4QC<e!sC$=QCRp+01`!s4$>QCQp+01\!s4$?QCPp+01X!s4$@QCOp+01T!s4$AQCNp+01P!s4$BQC!/7Y$!s4$CQCLp+01H!s4$DQCKQ!#B]$!#A<-C2Q!#@o1C5Q!#@GrQ1!,&6~!,&6=3>!$N9,SCc!$N<'Cc!$N<CCdQ1!,$z/!-~M+6q!%-c$!s8%!$NK/Ce!#L1$Bp!-bM$!sy$!%-O~!%-O@C;QCEQCJ!xh~!xhv!%lP,=4!woEfQ!%jT'!w`'!#;Z,!we1g!we%Ap!-p$$!so$!we~!weFFQCI!we~!wev7t!$WlNCh!|V-_f0!-xV&!$Wl1Ci!w`%@p!-{$$!sj$!w`~!w`FGQCHfw!#63~!#63~!#63R!,2#-:XO3SCj!%>j&CkO7SCl!#6<+l!xdEm!xd21uO2SCnO!,8;/!#E/$!xv1o!xv%Cp!/$4$!s|$!#Q6~!#Q6@4!s$9Q1]!#Nd&Q2^QC:!#E@$]Q!#NU6!0/W$p!-g|Ip!#Pu5!0;&G!#O;<Q2q!tq'!s<&!/v0<!sN1!/v0?C:O1SCpO!/v38!sD%q!sD8<!sD&rO!/v9J!#OZ<Q34!u'+!/hW:!#OZ3Q36!s[5!sY4!/QV3!sY9!#Nx'!#[J$2;!uT&!/u=%C!/u=7Cr!sD&r!#:K-!sI1!/,J%Cp!//b3Cq!#Ns$QC!/u$4!tK%!-Dz%Ct!/P'3!s$1eQ1BQC:!uh$p+02eQ1CO4ep!%Ox/!,9,%+02R!#5e~!#5eB!#5h5!%M7E!#Du_!-=#'CuO7SCv!#5Z+v!%LPHSCw!u1&!#5c$?\!#5Y'?Z!%L>6SCxf0p!#]U&6p+0!~S%!#;U~!#;UC!xc~!xcxCu!wo,u!woKy!t=&?\Q!%d,&!w_1z!w_%4!w_+e!w_~!w_~!w_fCyQ!v,'1!zk'2d!v,~!v,~!v,gwQ!}m'!v,$2p+02c!}m~!}m~!}mi!#F9U!#U+J1c!#U+'SC!&2K+C{!#ElD!,Ph$^f0!sk$!#P:%c!#EY2}!x8,2b!#KQ~!#KQG!#<_~!#<_w!%%OE!#<E+~!x-,~!#7OID!%xO+!%tG$!&LH$!%aT7SD1!}M-4p+02aO!-&&~!-&&H!%WO$!-<EFp+02BfUf0f@Odi2m3Kf'!sm$m!s+$k!s+-X!s84!s>+012!$HF&B<!$2e$!$@7:BB!$49%!$?`6BC!sc%!$?H4BD!s]/0QB@Q!$6D,BP!tC&!$6/&BS!$4;%!s4%T!$5$,!s:'R!&QL$D2!s7'V!$5z,g03Pi!$5M+D2!y%'!$5M&BW!$6s$BX!sW%SD3QBZ!sC'[!t&&4!tA&D4QB]!t$+QKSD5!$4cCh!s+$!%am$AQD3!z/$!&R@%QB_QB`!vE'a!s+$b!v:,cQBmO6QBn!v/&!$'>'X!$'>+QB!#Xo%QBqQBr!s2'w!sM%!$'H4aO2SD!-;X2D6O1SD!-;X%D!-;XCD6QD!-;X&D!-;X4SO4QD8!tJ,BL!t=/BM!t5&9!$'0CLQBM!$'0&M!t54UO4QD9!$',5dO2SD:!$3P-D:!$Be?hO2SD;!sW0;!$4%u!$%z0m!$%z'mp+02Z!$%z~!$%zLQBq!%zB%6yQ!$2T$2SD<Q!%z6'!%nl'6k!s2%O1SD=!-GJ$D=!%zx&[Q!%o'3[O2fXO2SD>O2SD?p!$JF%D@Q2=Q7ag03QkQ7`!%l#-SDA!sC+SHSDBQ7`Q2>!%oV&!#wp$!%oQ%!-#7$71!&0S%\!#wx$D>!s3'D>!$[w1DCg03TeQ1CQ:[O2SDDO4Q:[O4O2O2!%yw11;Q7_QD=g03VD!t9+!t%$!++y$1n!t6%!s:%!$Q%1DDQ:[O3!%qR1!vS$!t#-W`g03YB!uM1f1!,~M$!sb7!w7CaO2f^O2SDEO2Q1~Q:[!%v,$!#in-SD!0#h,SDGO2SDHO2Q!w?'Q!w:@1EQDEQD!&IH$ZbSDIQDIf0QDF!vB0b!vB$g03\>g03]^!-;o3DGg03_=p+02`!#X~%DG!wO7i2n1p!%t&%n00012112a12_Q2V!zI&J!%su1n00!sW8!sO8!$]u0!%vfe`p!$1W&!#`X+ip+02gp!$2p&d!%vf~!&%o+@Q6lQ!&%j'D!$WU%!$>2'!$=o$!~U&s!~U$!#<Z-D5!~k'!zN$6!~k6!zJ@ZO2fWO2SD!/g&$2[!yzL!~62[!~6&K!sl+K!||4!}~=!x@f_!xE+!#em+!$8,,p+02c!%|$~?!#B5$6kQD@!#7<8!~{$!v{X]O2SDL!x+'!x/0\O2fYO2SDM!sO&QDM!#6O2N!wB~!wB$!|W$bp!#j;/j!wG+!|a$e!|\~!|\-0Q8k!|\-@!#E|%!$<j$!{k&DMO2SDOO!&3I0\QD?O2SDP!sb&71QDO!vr'8!&3I/!#;k'!#B%,j!#B%/k!#B%%Q!#B%CjQBk!#B%&k!#B%8Q!$GW5eO2SDR!#D\2RO1SDS!tJ&T!#D\CRQDS!#D\&S!tJ4WO4QDT!#CM5fO2SDU!#Bt/U!#CM?jO2SDV!sW0V!#CMt!&J=3!&Qi41Q?O!+Od%!#Rw&O!+O`7:9O!,;UZ!&MZB6]!-IY2!&O,X?!-JiA!,<e$!+LZ6!#k/QgQCk!sd/!&8|J?j!,;x/7VQ6[O3Q6]!#r>%!&8t$!+N/U!+M{&B!&O{7AQ?XQ?YQ1]f7!,9J%uO2SDW!#[v$3!&9N&!#6G-f4O2!+Mz&!#W&'!s+/!+M56!&P921^Q1vp+031O!+M/+3!/Ld'fmO2fm!s9$!sK$fip!$J-&^O!,7~$!#]:~!#]:@DP!&:W-!#816Zp!$Kz%!#z{+!$LY$!$LT+^QDC!#Gz%>!1o,%3`W!#:a+g03a:SDX!,J^$!#6Y&DLO2!#;0+^O2SDYQ6kQ!sN/_O2!ti>!#>8F!#<@$f1!#<27`O2f]O2SD!u[$aO2SD[QDZ!#JL7!uP%!#6r%1EQDEg03a]SD\!tz&!$t+$!t=%!#AI$E!s=&QDE!#H02!yS$1f1!ua,`O2SD]!udcD[!t}1!#Vm4iO2SD^!#972^O1SD_!#97%`!#97C^QD_!#97&_!#973[O4SDaQD`!#:^5kO2SDb!tM3bO1SDc!tM&d!tMDbQD!/St&Dc!tM4]O4SDeQDd!#:a5lO2SDfO1SDg!#:3,!s7$hO2SDi!#:j:30O2SDjO1SDk!s`-j!#Ne$l!#:p$g03b:SDm!xA&jO2SDnQ1dQ1]!xW,jO!$z$&!yQ+!sO$o!s0%!/'/'!s5$!#R'%!sU%oQ!/'O$O2SDp!sd,!vq$q!vi$!#<?n!#6V+!#<?5!,RP'7!+eb%SDrQ6BO2SDs!#<P+SDt!#<S1!s+&H!/?:1!#<eG`!#;lo!/7q$!,N]$4O2SDu!$uT,!$vzUDu!-[R/Q6gO!/;;a!+F$%!tg+!#<xIa!s+37VQ6W!&Nc%SDv!/;n$Dw!,Qi'QDvQDu!#=1/!#=/Q=!#=5/!+d25dQ1]f!/3c&2f3!{L,f!-}N$!#<s$!|3%f!wU$!+p<0!#=I,2!,PS$SDy!sO%zQ1EQDy!sh$3!#=UE=!#=[-!-l1'=!|j$!}\+39O2!s,$f=fup+038f>fH!&fj/!#=?dfi2o4z!/3^&oi2p4H!s4'!/:%$!#n[NB012!$uk$^f0O1Q1}QD]!$no$!#9H_Z!#9H0!#8#$!#6^-DgQ!#661DkQ!#5i&QDnQDpQ!#4N~!{%$t!#ID6!+q~5!&sW%4Q6HO4f4!,^Q[!#4;O!~DF;!&r@'D{Q?W!#43=gQ6d!#3aF!,^b9D{O6!#3PH!#3%$Dv!~v~!#;`+f3!-`M$!&qp$!#3/%!#;6'QDxQ!,\[&!#;T&zQDy!~OY^!~8$!#<I,f=!~Q%3!~Q~!~Q&!s+$!v`%!~A_if0O1i2q1rn10212\12q01!#Xh$^1112i!-l++i2r2!/=P%r!#6S+DM!#?$+]!w&%NO!-}R0DY!#G\7]O2fZO2SD|p!&us%D|!#GY11A!#3}=!#Li$p!$F|-!#eO%p!#Jz'f!#HE0!uj$d!#I<$D|!u/,^!#AC$}!#{0&!t@:\!tE+!$H9'!#55%p!#]V&`QD}!#5?0!&73&b\Q?m!%AH2^f[O!%AH,SD~O2SE0O2SE1Q1!,K'9!#Q6+p+02_f\!si0E!$Bw%SE3!#]l&Q!&]f-!&38%mO2SE4O3SE5dQE5!&]\5!tB1!+410!tM,`f]!tM16O2SE!/>:%!&5S'!u0/E6!to'8O!&5Y/QE2!tL;Q?i!&6K$O2Q!s]-!%bx$E3O2!tk0E!t+$9O2SE:Q7mQE2Q7nQE2!#L55gO2SE;!#Jf1E;O1SE!/&H%E=!#JfBE;QE!/&H&E!/&H4YO4QE=!tJ,C!+5%/C!+5%%E>!t5CC4QC!+5%&C6!#MD6QE>!#Kr5jO2SE?!#^|-E?!#_U?nO2SE@!sW0@O1SEA!#_X'!#Ka'hO2!#K^2h!#K^4hO2SEB!s0%!#K^/h!#K^-EB!#7N,!sa'iO2SECQ!#>3y!'2m,!$4FD!&oX-!#^@P\Q?S!#^~\YQ?U!-kYE!%BoE!,t-1[O3Q7VO3SEDO!%B}FED!%B}1!'0cX!wH1kQ1]Q6rf!y-&6r!/Vt$!/$p'EQ6!1HO,SEE!#IU$EE!$R2%!#_UE!/UJ136!/UJ&fs!t$,fs!sA$f]fop+02cO!uB%!#=G~!#=GKO2!&:r3!#6O/:!#5p&3O3eQE4!&:z3E1!s]6D!17x%SEF!&mz2=6Q9NQ?mO1SEGQ9NQE0!$Xe$SEHg03d9Q?mQE0!td-EHQEF!&m~W!%Tx'A1!%X[,p+033O2SEI!s;29O2SEJ!%WB81!%Y10b!#9{'!%ZV;B!%X<$SEKQ@6!%VS;_!sk+SELO4O4SEM!t`,<O2SEN!uJ9!sK+1!sg+O!u%?e!u%,!uW7!#@s$_p!#BJ&!%k-+EP!t:,;O2SEQ!%XwA`O2SE!%|&&SESQAH!sR<^!uv-T!$cG%!%\4@!tZ+!s_,U!%\AA^!%Y/%!%\>>E9!%[x;ELQ=b!t-,Am!%^R23:O2SEV!v5BcO2SEW!u'+X!se,4O2SEY!s_<]!u0-!wX%Z!%\d$nQB4!%68%jO!%\K&=!%m\>!%$+1!%y97IQ=<O1SE!2jB3SE!+1y4E]!%mP%E]O2O3SE^g03eV!+BD+!&1V-E!+1H&!&p$4E!0xP&=BO4SE_!&1V5EMQ!{r+EPQ!zE+ES!x1'3O2Q!y\/EZO4SE`!vI%!{{&!%y3,!%lN,EaO2SEb!vk=!%l=1E^O2SEcO!%l=0B4O2QEc!%l=2E^!%l=@!ud$O!xs$dO!%l=,!s^$Ed!%y3V!zk,!-$o$QE!-%3%E!&^\9!#331c!#56;EOQ@6QES!zG%e!{',=O2SEf!wx1!,s:?f!t2'SEg!tc9!#4B$`!#3-'!#4B,hQ!#5n2!|E4!xA$!-ow&SEjQ8zQ!#6b$!#3jC!#8i%SEk!#3`A_!#3`F7!#3`<S!#3`/B;!sl'!#6bCdO2SEl!uS+!+`T+35O2SEn!{n+SEo!#33$oQ!{F+k!{F+>!%ze5!#=D1!#=<%9!,PZ%E3!%zu7!|t'!|R?Q!+3Ck!#4l0CT!#4A0p!s3/!+3U,!s$9SEr!#4q&r!#4q$sQ=uQ!+3>7Eq!#4o/1y!sA-p!sA,!+368!s/$!+3-5Et!%{a%Et!tN%uO4SEv!#5X%!vw'!%v4$!'|m$E3QERO3SEwQ!+22=A~O1SExO1SEy!t;,zO2SE{!$6E1E|!#5PLsO2SE!&Pi2EbO2QE!&Pi3Es!#5PAv!#5P'!&Pi/!s^$E~!%zg;!|L&eQ!#3w'!~o/Ej!}0'8O2!~Q0!{r+!%zI'!{q?!%zI&Ew!%z0%Eb!%zI+EuO!%zI+Eb!%zI6E|Q><QEwQEaQ=~QEz!%zI%EuQ!+1e'Ez!%zA%EwQ!%zA-!xW&8QEi!+1[>!#ZU7bf_O!%ub1O2QEW!+1zZ!#4N+9!#9;$!#3r'7O2SF0!#9P%!#8J'FQEg!#9-3!sB,!-'3%F1Q@6QEXO!#B$/@O2SF2!tM9E!'3q%F3!#9M>i!#9M'F4!sb,!#9M4!#`T$!#7c0!tU+?O2SF5!yf'm!se0!w:8cf`!w:/SF!#\x&F7!#H@9p!%]1%F!/,S&SF9O!#G#O!/'B'F:!#:EAb!#:EE!sV%!u-%!#:M:XQ=bQEO!vH/>O2SF!%|%BgO2SF<!t}+=!se,8O2SF>QEj!uq%!}U$2!$,z$!+3|%!#4[2!}o&n!}o+A!%|<0s4Kov2pB112s!+3}7!x-8af^!|B6F8O3SF?!$K~$>MQ!+2;,F!{b$@!s4&ElO2SFAf1O3SFBQ1_QF@QFAO2Q!'sxVEKQF>!|d%F!'@nHgO!#C6:F3!|u$m!{F1AO2SFC!tC0F:!t/?j!|d,D!z$:!|d$dp!#R|+!tZ'!~-3!y54eO2SF!/7$&SFF!|}Edfa!|}1GO2SFHO2SFIO2SFJO2!#3a%!|]D!#4n%SFK!|SBc!|SMG!|S?m!|S$UO4Q!#3h'!v7;hO2SF!/4J'FMQEJQ!#3+&!|9%3!'tN+!2g\'3B!{x/!#iw%F!,WW$!+985fO2SF!'$q$:D!|F%!#jY-!wg$!sb%!wR9efb!wR1!,8o$FPf0!sy:Q!,c`'FH!,cX1SFQ!tv'!tj&!sh31_QFQ!yL&!#k<5mO2SF!$J\2FRO1SF!$J\%F!$J\CFRQF!$J\&F!$J\4_O4QFT!$8H5oO2SFU!tJ3UO1SFV!tJ&W!tJDUQFV!tJ'V!tJ4aO4QFW!#kQ430O2SF!0[3/FXO1SFY!#kT<34O2SFZ!sZ0ZO1!#kQ4nO!#kQ3!s9$!ts$!#jn'nO2SF[!s0%!#kQ/n!#kQ-F[!#kQ5oO2Q!#kN=!,|$%!z5033fp!#7X0!yV&\!,|2-F\O!,|24!sn15fr!sn6!,|<7!$kBQ!,{|%!t=1<fy!u,8]!,|15!s`1=fz!s`8^!sI$!,|8&F^!,|8,!s3&SF_O!,|8/!s>$!,|81F_O2!|k$_!,|84!tW1>f{!tW8`!t;&aeQFa!$L'51!$<V+g03fBg03fn!s9$ig03gOQ1AQ!-i+%aQ12Q<UO1!zM$13Q!-iD+I!s%^2Q<K!#N>2!s$@2O4!,|s>XO2!$>m2;SO!,~<&6?!-i}'!$TH&!sp5!,~~'!,}c'!,~s+7Q?N!%Dd+!,}p$3!$U4;!$2]05!s6:7B!,}\2!sQ<!,~F$!$3r&5Q6!+P%'!%@#Z!#sOEe!$?D-!#u-C!$2v9!-ilO!$U%7?RQ;W!#ts%O3Q!-iw/Q!-ir1A!1z5$6e!'gH-!$AL^!'h[%e!tE%!+'/'AbO2SFb!$Ab3!t0V?RQ6UQ?Q!srK!x>\;!+?S'!+']^!t6E!+->+!+'?0!t6Q!-&BAFbQ7pQ!%V;'!++OD9O6!-&Z+!-&^iB!$[a9!s%&]Q6sf5O2Q!-no/!#ws$E!#:{&1EQ;X!$D}-Q1_Q1~f5!sE$f2O2Q1^f4Q!'$n$!$F7%!0R[,!#8I,!s=%!-&{$]f<!-'7%uO2O2f>!#|07!s+;!$:w<!-'-/!s+$!+->,v!#L>'cQ1_!#=z8@f}!#:P7d!#:P%e!#<k%yQ!s9&QFef}!s`$!t+$f2f3fKfgfyp!%%r&nO?!x%$AQ:D!-&c:!$Gfgt!-p/%7!$:~$!0ZP$!$<M^sQFIQ:JQFHO1SFfO6!#R0&EO2!++{%e!#F[+Df!#FN-D!&<u%Fg!$WhCfQD!&<u&D!&<u4^O4SFhQFg!t8,E!+A$/E!+@x%F!&>/CE@QE!+@x&E!+@x4`O4SFjQF!&>26oO2SFkO1SFl!#G&,!s7$mO2SFn!#Ga;3O2SFoO1SFp!s`-!s7$qO2SFr!#Gj2!sv$s!#Gm2!'q0&!#Gm,!sO$t!s0%!#Gm/m!#Gm/t!$Xx+FuQF[Q!$46lQ1!%eun!#6O>!+\Z$CjO2!+QO0CkO7SF!%W8+!+Q0D!#5R%!~o$f0O2QCnO2SFwQ!+P~0!%Ag$!y-$i!%F|/!$0U~!$0UH!}=+J!}=$QFI!#Th&Q!uS,>k!+=k$_f0!+]z'012dQ!|Z%!{N/FlQ!z~2FpQ!zV+FsQ!yMD!#N572fo!#6I7x!#N5/x!#N5C4fqO!#N5~!#N51;fx!t=;!#N2+F]!#Ma0]!#Ma-!s3%SFy!#Ma1]!#Ma5!1&D%Fy!#Ma0!#NM'zeQFz!$wu0!+/Y7!$U4<3!+Ie$3!s=59O4!/4x1!+0D,!$xGzWQ7pQ!/4k,!#I/Y!$>hK!#I&7!+KU%HO2SF{!#GZ&wO2SF|!#I@0!#Ghf!t\%!ui+!sr,YO8!#IuaF{Q!+4I-F|!u$6!#6kV!+l%-W!v#$SF}!$B=GF}!+kv3!$z{W!#F-/]f3!#bn%!|2%!$B4'!}q-!+G^$!}n4!#3d$6s!#3-/!${H&<Sf!1TE'1^Q>kQ1~f3!#4U%~!}P&~!+m92!#E`B?!-IV&!#4}8?f|!#3f:SG0O2f|!sL$QG0f2f<ff!$CJ&!ts/Q9bQ!#Y;%!t|%G!%UW$QG!+dl&!#E?}!s+$!#E3_QFIQFfO6O2f0!#|2$212s!s+$!%TU$sQ!#qC$F?!%4%$?_Q?`QFBQ1^QFAQF@!0GP%:g03h0SG2Q;h!#El$1!-DM9!&;H4!s%p9g!#[iE!s$@SG3g03iLSG4!#m\%f!u+$!#]13!'g33G5O2QG!0[x%SG6O2SG!,}r&\SG8!'Kv5G2f0QFNO2Q!sP,!';D/!vT%G4Q;o!yg$QG4!$WC%FEO2SG9!y}&O1O2SG:Q!t4&!-Fh;QG4f0!ts$SG;!ss-N!u1-!t\/!#lm&!v$%eQG5O2SG<!t&;Q1C!sm$QG;!sp55!sW53QG4QG<!tI-SG=O2QG9g03ijSG>!tE$O1!-=W4!#Auv!#@FR!-<#%!$O7~!$O7RG:QG=O3eQG2Q2n!y<&?g03kS!s6'!sR,?!sR&!'Qk+g03m4SG@!}~&3SGAg03m`!~6'!sb,AQG=!$NaWEOQEJ!#{q%5!#wd81!#zh0!1c4%!#{q6:Q@6QF!$>`$GB!#{t+BO2SG!#{t1!,K>?!1eU%O2SG!#{t?!$ex$!t]0SGEQ!#}01!sa+!|g$8FO4SG!st1F!+/z$!#}|$!#{8D!$#B$SGG!#{8Ad!#{8L!''r%!#{87FFQ=bQEk!#~IFi!t<+SGHQEV!#}\'SGI!#{8$4QE{!#{8$30!#{8'C!'F6D!$K{:I!#8J6xO1SG!'Cb+G!#mL3SG!+,j4GM!$>G%GMO2O3SGNQ8@QG@!$>G5G!+,<0!'Vh-!t:$!$>b6!,I|$GOO4SGP!$LN5GBQ!zc+!y[/!yB+G7!y:2!vq,!{+&!$?[,!$>2+O2SGQ!w8=!$=v1GNO2SGRO!$=v1{O2QGR!$=v2GN!$=v@G!+,R'G!+-L&pQ8r!s^%GS!$LHVEUQE!'FA$!zK-FQF4!~m5KQ@6QG!}L&T!~m,CO2SG!'SD0GG!~m?l!~m,!+,3?!$s%$!~m2W!xD,F=Q8z!#4O%!$KJD!#5m$SGX!~DBe!~DL!#Fl&2ffc!#Fl0!~Z<G!~Z$F1O4!#5+;!~Z+j!~Z-YQEQ!zj+SG!$WW$25Q!zH+1!zH+D!'G18!#9m%NO3QG7!'Vw,<wQ;h!{r%!'VI4~Q1C!#?5/!vA%g!#@9%[!#?B%SG\O1SG]O2SG^O2SG_!#BN2!#Bu,<w!t-+!sX%`O2Q!sX-!#c@$!#`j,1CQ;oO3SGadQGa!$uU%!#Ba4!$uO3!u-5h!u-&b!#Dx,!$TI+!uj/GcO2SGdO2SGe!#C41G]!tH5!-c-&2Q!sU-!#Bq$G_O!$uI&G`O2SGfQ7mQG]g03o>QG!$Za$6!sv5QG!#O?$G_O3eQ;o!,{/4wQ2n!x#%!s]0!0^C$Gg!'jO1=6!xV&3SGhQ=8!xd'!#?[+hQGg!#?[EGTQ!~L+!}D2!#6V%`O2!}L0!zmIQ!,{;\!s%/IQ=:O1SG!4-s,SGj!#:;4k!s95l!#:N&l!#9Q$m!,z~/!#:N/k!#:N<j!sA0!s\0i!sA%O4SGn!#:P6!vxD_!vx<!#:P2!#:S$xO1SGo!uZ+2SGp!#36>!#:X0mO2SGq!#:X1GQO2QGq!#:X3m!#:XAn!#:X'r!#:X/mO1QGr!#:XWkQE!-t[$!#6I,FQFD!#:X3GGQ@6QF=!#6:$s!#:X+DO2SGt!wJ1X!#:X>m!#33&SG!'|V,!#:X4!%cN$!#9</SGv!xL,FMQ8z!#<:%!#:XD!#=6$SGw!#:XAf!#:XTgfd!#:XIF=Q=bQF3O4QG!#:XBk!tR+SGxQEN!zr+SGy!zo%6Q!zH+2!zH+E!#:X8!#4h%`O3QG_!+A+-40\QG_QF<O2SGzQ!+@=5Q25QGd!#8D%{QGbO2SG|O2SG}!#:@/A!sO$^!sO&~!#8/225!#9Q'F!+$\&G!-<i1QG[!s]5QG{!#8f&}!#TY725QG~QG[!yj$H0!#8y'!uJ$H1Q!#TR$g!-~;$!#9;$_O2SH2QG>QG^!/c4,!sv+H2QH!#_Y$H0O!/Ke'Gz!s5&!+#A$!vU%3SH3g0428!ve'!st+H3QH0!#8[FsQ!|O+!{G2!#4a%eO2!{O0!xpI!#8[Q!#\'-!s5'!#Kv,H4!#8;3H5!s956!#8N%H6O2O3SH7Q8@!+4^+!#7p-!sd$!#838!t:$2O3QGOO4SH8!#866!vSD}!vS<!#862IQ!#8-+SH9O2SH:!|g?!#81/H7O2SH;!#812pO2QH;!#812H7!#81@!ua$O4O2SH<!#81-!s^$H<!#81VF1QE!/r6$!#3z,FQG!#815XQ@6QFMO4O4SH!$X_,EO2SH>!wE1w!#81>!3}s%O!$}n?!%Lb$!#8-0H?!xD-HQ8z!#9h%!#8-D!#:d$SH@!#8-Ag!#8-Thfe!#8--SHAO2SHB!#84<MQ=bQF:O4Q!#O91!#844l!tX+QEf!zm+SH!+]^$27Q!zH+3!zH+F!#818@rQGeQFLO3QG}!/M&,EBQ1!/4JCH=Q!xP+!wK2:N!wK0!tiL!#7Q&!#5Q_!wQ%E!,rQ$!~+3SHD!~/%!}e?!#5\3I!#5P3!s%IBoO1SHE!#5I2!#5S-F!s95G!#5f&G!#5f$Hg043V!#Fr5!sc$!#5e%7y!s8$EO1SHIQ8>Q7yQHI!sg%JO2SHK!#5h%!uw'!#5$2!#7~3!'mH&!tk1LO2SHM!#5ALHO2SHN!#5A1H:O2QHN!#5A3H!#5AAK!#5A'O!#5A/HO1QHO!$pvA!zn>!yO0!,tO$!z~8!$p~&!|h@4!$p\%H:Q9K!w^$9QHJO3O3QHMg044BQH9QHL!wh$!/2l&HLO2O5O4g045bp+039!%[W$!#3a+F!~]%39O!1_e$39!&I\%!sH4:!u7$1:!$f0TF3QEf!#8G%!#5i,G!'|[4GwQ@6QGH!vA%!#8D&FO2SH!/[,1{!#8D>o!#8DF!&7\$!#7$0!x8+G!+Fl0D!,Z,$!#:0$!#8QD!#;+%!#8N@h!#8NTiff!#IV0SHQ!#]3<HQ=bQFKO4Q!#M+1!#8K4m!#8K+F;!zc+!z]%8Q!}O+!2Le'3!2Le/i2u3x17!ze$ug047!#[/$!t-&O1SHRQHR!u=%!u4'!ux$O2feO2SHSQH!$@2&1:!$%#%HR!$cH-FX!$A5-FY!$A5$H!$c3DXQFY!t%&FYO!$A52bO4QH!$c353!vz$!$c32HUO1SH!$c3%H!$c3CHUQH!$c3&H!$c34dO4QH!$c363O2SH!$c3/H!2?@%!$BM97O2SHY!sW0YO!$c04!&$-$!$BA/!s9%!tp$!$BA&31O2SHZ!s0%!$BA-31!#`U-HZ!$c04!vT%!$BKr1!&\z@!$1P>DvQ6bQ!%M<,!$1HD!t@&!u[%!zp0!&Ul$O!2wh$E!&\o&!}B+3!$0%-f0!$/9%!$A}~!$A}S8!#8I/HSO2QHB!#8=2!}[3iO2ffO2SH\!#8LZ:QF!'{u%!#46+FQGu!#8L3H@Q@6QGY!#8L0GO!%%$9!#5y/!#:D&<O2SH!%CZ+!#8t=30!#8tF!#|D-!#8t'!#:&&Gx!#8t0q!sL$!#:]$!#8tDf!#8tFi!#8t6!+6U6GYQ=bQGG!#:d-!s~7p!#M+&!#8=%5!#:t'!#8=$9!#8=+5!#8='H!#Gt3\p,5L_bb4!wi$p+03Fp+03Ep+03Dp+03CQ=!sk$>p+03=p!$Jw%3!#4_$p!'Y\'!'/G%Cp!2a9Ip!2ew0O<SH^p!&q/%!&fj$!w}$!'ZW;!%/+$p!#O\&gffQH\QDoQ:[!y[,;O2QDDQ!'YH'Gp!/US%H_Q!'YH,34!#F;$`Q!'YH62:!'YH8HaQ!',E-G!'YH>BO!'YHEA!'1,@86O!'0W,85!s40|O!'Y4=Hb!tx2!'Y4=@!'0U2SHc!sd3!'Y43?!'/z0SHd!sY3!'Y422>!sY3eQ!'Y4'G!'Y4UHfQ1!'XG/2<O!'Xq%2<!'Y>&Hg!sK3;!sK+!3eX/SHh!sP3:O!'Y>%2:!'Y>&Hi!sH$L!$Y^%9Q!'Y>&2!+`%$Hj!sh0=!sh+!3eX&SHkO2SHlO2SHmO2SHnO2SHoO2SHpO2SHqO2SHrO2SHsO2SHtO2SHu!'YH1G!#=q$4wQ!'Wf,GO3SHvQ!'Wf3!s>$w!wc2!'Wf4CO2Q!'TX%HxQ!'TX-G!'TX'HyQ!'TX-GQC[QC\O4SHz!s</!'SO&H{O2SH|O2SH}O2SH~O2SI!1^~$1CQC;QHvQI0f~!s1$wQH~fz!s1$xQH}fv!s1$yQH|fr!s1$zQH{fnf!#|h%!#7M%H_e!sC$`QHu!%IB$C;QHaQHtp+01k!s4$bQHsp+01g!s4$cQHrp+01c!s4$dQHqp+01_!s4$eQHpp+01[!s4$fQHop+01W!s4$gQHn!%&t431O2SI1!#EC1I1O1SI2!#EC$I3!#ECBI1QI!+<H&I2!#EC3cO4SI4QI!&=h,Fo!#Gy/!-4k%I5!#GyCoQF!-4k&F!-4k4eO4SI6QI5!#FX54O2SI7O1SI8!#F&+I7O!uw$9!#F^;8O2SI:O1SI!2&S,I:!s]%<!#Fd22O2SI=!#Fg22!#F8+[!s6%!#FZ/2!#FZ/!%&d+SI>!#F]+3O2SI?!#F]nCdQ!'UO&Sp!2tz$pB!#D^~!#D^N!zq$hQHmQ!yP%!xD/I8Q!ww2I;Q!wR+I=QI>Q!vIrfQ!'T3&Rp!2|o$!tu$!vI~!vIRiQHl!vI~!vINhQ!'Rt&Qp!3,@$!tu$!vI~!vIRjQHkp+01G!vN~!vNNmQ!'PL&Tp!3<N$!tz$!#Nt~!#NtL4!s$9Q!'PX'GQ2^QH^O1!#5#$!#Ee6!'PX+Ep!',80p!#HAI!'PXHG!'PX>!tq&!#FN?Q2t!sN2!'PX?H^O1SI@!'PX9!sD%A!'PX9!sD%B!'PXLG!'PX>!u''!'PX;G!'PX5!s[4!sY4!'PX3!sY9!#FD0Q2;!uT&CO2Q1^QIC!'PX6IB!sD&B!#FA-!sI1@O2Q1_QI@!'PX3IA!#F5$QICO!'PX2!tK%!53,%ID!'PXF!#O+$Gp+034Q!'PX'!s'$!&7}+!+%T$!#3:~!#3:L!'C?+F!u0+!2?'0!#6g~!#6gF!vE~!vEM!'Ie+E!vE+6!vE~!vE~!vE~!vE-B!yi+5!vE~!vE~!vE~!}'-!vE$Cp+034!vE~!vE~!vE~C|Q!'KQ&!vE$3!#D-~!#D-S!v@~!v@LD0Q!'IV&B!#4J'2!y_~!y_Tp!+=;0p!-&m&!'e27p+02Qfd!#sr&\O2!w+~!w+L!%Az/!&g#$DsQ!&|I4Dr!%O#&?PO!19y5!%'D%!-NxJ:8!-N[U!&Z,r!%GX+!%+IB6b!sS,!&ZT<!-NeB!so%!2xm,!%Hu[!-NIH!%Hu67{!&DDc!&Zo-!#z9'f0f!#z$&f!s9+!#yt+1]f4QDWO2Q:H!%$9?!&D=+Fc!#[=%!$\H$!s0$f=f>p+02n!171&!s+$!#6'~!#6'F5?p+03;O1!~:$MQ1YO!1H<,!$?e%!+U\$!5p#%?5!#I8,!#IM$Q:!56{%:[Q!&y]%!#I='H]Q1EQ35!,q9%!wK$!sb$:[!%;S+!sB$!wA%>g047iQ1=!4SA$p!'Vx:p!#PfDO<O1g048Gf1O1O!%ym$!3XS$<Q1`QDDf!$Q:%!#Q#0O2O2f0f@O1O2i2v3Hne!y`$vf;OmQHQ!$^Y+p+03:!s5,OBQG|g048g!vT%!#d8+k!#d8/m!#d8%E!#d8CkQFm!#d8&mO!%gt6IE!$,351O2SIF!#fn2FO1SIG!tJ&H!#fnCFQIG!#fn&GO!#fn5QIH!#eY52O2SI!1iJ/II!$,3?6O2SIJ!sW0J!$,36!yC$!#eJ0!6$#+!#dq'0O2SIK!s0%!#eW/0!#eW-IK!~=,HZQ!#:12!3EX'2!3=l$ILO1SIMO2!3=n+I!4HV%!3=n'IMO2SIN!%A42!3=k,IM!3=k2!3=h/!sb0!sC$!%Iz~!%Iz6!%I%,!%J,\!/#a-ILO1O3SIO!%J@2!%?uEIO!%:M,!%J\DFw!#4A&nQIN!#\9%1_f1!vv$O!%Je5Ap!$$7$!sp$!#73pti2w!%UN&!%,,$w!s+$!%+C\6OBi2x3sf!te%xOB!s-1!s+$!%7T/!2X9%1!2X9%0!&k3%!sJ%\OB!s`01!s`'!s2+!s+%!'f17!'fI>!tD:k!tD3!s-C!tR-!-a/;!t::g!t:CQ;kf9O6!s5+!1&J';IQ1C!#8L$!#7y+!sb2!sS'p!#}0$!sUB!s+$1i2y5R!2jt$212yi2z5H!s5+z!s+$[!uI$!s+%Z!'f_$!'f]'1!'VB$5000i2{2e!%\8${i2|3Rpa!s3$|i2}3Rf!y|%}i2~3Rs!y}%~i303SSPpB0130i313GOT!s3$1!t57!&0x$!tU$Xi322S!sR%2!sR'1!sR<34FRhi!sT$3!t$+1!sT;42WM!sR$4!sRE52MU!sR$5!sRE62MI!sR$6!sR=!3,g<1!2E230p!+:X+!3m<<Z!#?,$p!41@Dp+01fQ57p+01eQ2LQ4sQ5:Q!4:x$!4A12Q2MQ58Q4rp+01`OOfb!3v#+_!$5Q&22!$5Q-ei373H!3<s$37i384Hpfx!s4$8!x2E94Hplz!sT$9!w2E:3Hpl!sS$:!sSE;4Hpre!sT$;!sTE<2WF!sR$<!sRE=2B!sR%=!uW+!sR<>2EB!sR$>!sRE?2E2!sR$?!sRE@3FRs!sS$@!sSEA3HFt!sS$A!sSEB3FR!|8%B!v%EC2F!{d%C!{dV1A!4B}3@f~f}!{^:f!&BH%!5v/0fuQ3GftQ2LQ3EQ!5aA&!s^0!$cN%!5ul$fpQ2MQ3!2?_%faO2foOOQ2NQ2!{H$T!6-Y%!{R%1!&51/!#Hd$!'#U$2i3D2!vt&Di3E3!{\'Ei3F3!{;'Fi3G2!zr&Gi3H6prefi!sO%H!sn$]i3I4jk37!s:$Ii3J4jk1!xv%Ji3K3jk3!s3$Ki3L3jk8!s3$Li3M4jk4!wO$3Mi3N3pad!s3$N!63$<i3O5K_padi3P6K_jk40i3Q5K_jk8i3R!s/$3i3S!sB$12i3T!s0$37i3U4K_p1i3V8K_!u:%i3W4K_pli3X5K_plzi3Y5K_pfxi3Z4K_Ftn0112h0101<113O13P13Q13R13S13T13U13V13W13X13Y13ZfFf!-p3&1i3[6Ha8iff!uK$[i3\3Ha!us%\i3]3Ha!w$%]i3^3Hn!s3%^i3_3Ht!v\%_i3`3H!3J/$3`i3a2H!~m%ai3b4ALLW!s4$bi3c3Hrp!s3$ci3d2Hr!s2$di3e4Hrzm!s4$ei3f3H!s3&fi3g2H!tB%g!u#$6i3h4Hlo!sa%hi3i3Hlo!s3$ii3j4ZERO!s4$ji3k3REL!s3$ki3l2L!#3#$li3m2!tb&mi3n3BIG!s3$!/Oh$2i3o2!uw&oi3p2!u\&pi3q2!u[&qi3r1!uZ%ri3s2!t|&!&:h%i3t2!u]&!2>g$q!s+$Yi3u2!ty&ui3v3bi!uI$3vi3w2w!#3k$wi3x1K!s1$xi3y2fc!s2$yi3z3x3!#8K$zi3{3x2!{/%{i3|3x26!s3$|i3}3x25!s3$}i3~3x!,4V$3~i403x19pB01!{3%2ui413x1!s`$41i423x1!s`$42i433x1!s`$43i443x1!|&$44i453x!|D%45i463x1!tc$46i473x1!t%$47i482x!to$48i492x!t4%9i4:2!3Pd$4:i4;2!3QP$4!#Zt$ho").
Qed.

End FmtFp.
