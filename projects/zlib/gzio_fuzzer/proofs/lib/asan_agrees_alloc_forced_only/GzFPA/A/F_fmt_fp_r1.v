(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/BA/F_fmt_fp_r1.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 57 of its 501 lines of code are new or changed and 58 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzFPA/A/F_fmt_fp_r1.v of this fuzz target, with its module paths changed. *)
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
Ltac2 kr_t_F_fmt_fp_r1 () := KReplay.lz_vm "#%,-I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only5GzFPA3Lib5Fcsr05fcsr0!t+q1A<F_fmt_fp_pre4midK00!uX<4list!sF/!w04Z00C;!tno;!tn+r15FmtFp4midqK!tqA2!vCi4GzFP!wH$Cells4cell00K!t&}5!uN<3nat!z_/!sE71!th~1C!}8@7Z_to_bvC56Stdlib6ZArith6BinInt1Z3add!siA;bv_unsigned!~&>Z03!}]G1!tX=mul!t-@2!sa=subC!w&m4Spec9SoftFloat4lo64!{?B!uM>b2z!sC=eq!u/j!#3>8K_p!vrA1C!zYq3Arr6u32arrC!#6lq6ImageA5asegs!#5a15Logic2eq!#5{=!}A$0C!#8t;length!t#83and00!x4<2le!sB>t!zXs6Prelim4znth!yS{lib4wval!w-9or!v+>3pow!sC<6modulo!sc=opp!#;,<prod00!vnn1P<FmtFp_splitR6ffp_R4!}H~8K_prefix!#3V;!#@<&1K!u}A1C!zh8not!#5`|7f128_le!t0}8!t0$add!}^<3fst!xp}8ffp_flip!t1}9ffp_small!uZ=snd!{l=bool!}6?ltb!#Cr~mtFp6prov_R!#:Y~K_p!#:;n1P;!wK-5ffp_H!#;Bq4Exec3evt!wD~!wD$;!vE'o!{qp3Lib6MState2MS!t#r5Frame3mkR!zw>or!#3`|4hi64!zo~4K_Ft!#A&r!#Pp$3fcv!#8~C2C9!tJg6Common8PropExec7seg_romC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK!w+~midK!#F4s7ZBridge7zr_word!#S1~mtFp4finv!zJ~5K_pad!vCr2FP4frm0!xxA3Sem7reg_ge!#4Jr4Step8rw_cells!#<'<app!vz~5K_pfx!y8~!y8$2Fp!#V3}2!v>~5K_jk3!t/~6K_jk12!t0~!t0$37!t0q9F_fwritex5wfi!#Gjj!#Nx72zb!}1r3Mem7mem_!#4fk!#>W15munch!|d~!|d$3Wfp!u5ywmono!u5~!u5$8hi!#5R%!u:w3stk!#7Xxo!u+o!|^,X_Layout7got_ssp!t-{9ssp_guard!#Sy78eq_ind_rK!#\%;!#aT<=pow_le_mono_rC4!sM&9micromega;ZifyClasses7rew_iff!#YT<of_nat!smB5mkrel!uB87iff_sym!t034Znat5Nat2Z7inj_iff!ud82eq!#W?4Peano2lt!s{>6inj_!sH@9is_nonneg!ut<>pow_po!sN'!#]Q74True!#SC=:pow!t6'!vd59SatDivModCZ_mod!sP&!tgC7div_mod!#Lh<di!#kh<=mod!uM$bound!sMAneg!sM25!u/$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!vg=!#HWr9LiaTuning9zify_doneI!wN5:ZM!{?,!u}$!tI$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKi!#Z}>uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205!spE7K!uNA1!v5<8B!u#&C!x^@CZ!sT$Checker_soundK!#^i@1!sxA=!sx0C!y:<4find!yw@2!yYF8!sJF5!wUI3!wUE!t`G3!#8X76!#:t$!~>n!#k275!t/n!#[719f128_of_!u;~:!#fJ'D!t3};!t3+_D!#E9~mtFp5L_834!{L@3!#[QH9bvmap_setK!$2BC!$$SA4BvWf!#]uyv_srliw!tOAD!$%|%_obligation_!u&B8bv_swrap!#C3<shiftr!$'FAbv_!sl$!#<Vp!#^/&Binr64!$'e'_lit!t8z6zr!t+$!yRH4sext!#\VD5alu32K!sN@5Instr5aluop07!szFlow32!tuJzext!zVzw!zV&!wTq8StepFast;sf_evt_step!v_Hinstr0<K!v7Itree02!sSO1!w9;?!s<2>!sc$!sE+:fetch_wor!#>EB2!t0Z8is_ecallI!vFM!#dSA7DecodeC:d!s-$_any!xW{8sf_congTK!utY>machine_result01I!snY=!sn'stat!#N@>?quot_div!#MlB4quot!zzN5!sRG;branch_cond06!#h2;4negb!#3'H6bv_ltu!xN~!xN$!#:,A6bv_add!tT{<sf_!vX&pc!#S?B!xJ,!#TX8!w,,:comparison!$I~-!sL>!$=z<9!yn$rem'!#T5<rem!#Rq<Arem!#Sc$_pos_pos!sRL!{,/!sR?neg!s~L!v]$!s~?<!ug$!#U@Drem!sL+!#T|z<!#T|'_qrK!#NM?!#U#/2!#LxC5Psatz06!sOK2!tLN!#RuI1!#Ai}div!#N]75proj!#R7+4Bool!s'$=negb_true!#a`@ltb_ge!#5iS2!#5KLeqb!tM<7eqb_neq!#IK{auipc!#HIAl!#61@9bv_!#G=$!#j4vF!#HB'!#Jz&add_r!taEconca!#ELzb!vW%!#<DM2!v;sExec8!#Eq&!#C9Y>ms_svc_pendingI!#A1h0!t\Z4!u@$!vEq!$6f%;lift!tn&!t0y:interp_eff!#MSD4exe!ySOI!sRG4ffmt!#JkB!tL$core01!|%y6!}W$iI!tTJ!yB[=ov_read_bytes!~lA:bv_extract!$TR=N!#MqL6BvBase@le!tM%_to!$4}$!uBY@range_meets_vvar!#KIi3!snj!#4ir5Image>!#{5&_image!t2x:ro!wh&b!#x:A;!#y%%_re!#?/88!sC%fl!soB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#z@Dapp!#iUD3!v|sCells6c!}3%!t&q2FP9bv_lit_eq!#?8v@!z7+read_at!v;x7cell!t'{5csiz!|As3Mem2wa!w9wD!#CK6!#>${t_ad!#ey$!#;$w9b_add!#ePD!#`F+ge!#e{E2w0!v0y8step_gen!t,n4Spec!#op%D_0_5!#[H<andb!tH|1_0!t&~5!#Pa<!#y#F7!$0$75False!$%-,!#QJ+>negb_fals!#QKAeqb_eq!#TyJ5!sOK7!#9@D4!sIE5!uP6<and!uP'!#W~N3!u1K!tf?3Pol01!#H=M!#;ur!#a5'7sf_btgt!#Vm@l!$X,o1A=!$HB-2<srliw1!#{o$".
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

  Hypothesis L_8ac :
    forall m (x1 x5 x6 x7 x10 x11 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word) (fc : fcsr0) K (jk16 : list byte) (v512 : word) (z456 : Z)
      (ws : list word) (big bigq : list Z) (lo a r rp z zm d e i n x round small aq dq eq zR : Z),
    midq K [CB 16 jk16; C8 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * (d - 1) + 65536)); C8 v512; C8 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * d))] z456 m fc ->
    u32arr asegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    length big = 128%nat -> (forall i, (lo <= i < zm)%Z -> znth big i = wval ws i) ->
    (forall i, (zm <= i)%Z -> znth big i = 0%Z) ->
    (0 <= lo <= a)%Z -> (lo <= r)%Z -> (a <= zm)%Z -> (lo <= d < z)%Z -> (z <= zm <= 128)%Z -> (r < zm)%Z -> (r = 0 \/ r = 122)%Z ->
    rp = (bv_unsigned sp + -1056 + 4 * r)%Z ->
    (forall i, (0 <= znth big i < 1000000000)%Z) ->
    i = (10 ^ n)%Z -> (1 <= n <= 9)%Z -> x = ((znth big d) mod i)%Z -> (-2^20 <= e < 2^20)%Z ->
    ffp_R6 big a r d i x e round small = Some (bigq, aq, dq, eq) -> (0 <= aq)%Z ->
    (f128_le (f128_add round small) round <> 0%Z -> (a <= d)%Z) ->
    zR = (if dq + 1 <? z then dq + 1 else z)%Z ->
    prov_R (K_p1 K) (K_prefix K) (K_pl K) r bigq aq zR eq ->
    ffp_H o0 w fl t (K_p1 K) (K_prefix K) (K_pl K) bigq aq r zR eq = Some (o1, ret) ->
    evt asegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) x10 x11 (Z_to_bv 64 (lo64 small)) (Z_to_bv 64 (hi64 small)) x14 x15 x16 x17
               x18 (Z_to_bv 64 i) (Z_to_bv 64 (Z.lor t 32)) (Z_to_bv 64 e) (Z_to_bv 64 rp)
               (Z_to_bv 64 x) (Z_to_bv 64 (znth big d)) (Z_to_bv 64 (hi64 round)) (Z_to_bv 64 (lo64 round)) (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) x28 x29 x30 x31)
          (K_Ft K) (Z_to_bv 64 0xbd9d0) fc None m (seg_rom asegs)).

  Lemma L_834 : forall m (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x26 x28 x29 x30 x31 : word) (fc : fcsr0) K (jk16 : list byte)
      (ws : list word) (big bigq : list Z) (lo a r rp z zm d e i n x round D aq dq eq zR : Z),
    midq K [CB 16 jk16; C8 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * (d - 1) + 65536)); C8 (Z_to_bv 64 (lo64 round)); C8 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * d))]
         (Z.b2z (K_pl K =? 0)) m fc ->
    u32arr asegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    length big = 128%nat -> (forall i, (lo <= i < zm)%Z -> znth big i = wval ws i) ->
    (forall i, (zm <= i)%Z -> znth big i = 0%Z) ->
    (0 <= lo <= a)%Z -> (lo <= r)%Z -> (a <= zm)%Z -> (lo <= d < z)%Z -> (z <= zm <= 128)%Z -> (r < zm)%Z -> (r = 0 \/ r = 122)%Z ->
    rp = (bv_unsigned sp + -1056 + 4 * r)%Z ->
    (forall i, (0 <= znth big i < 1000000000)%Z) ->
    i = (10 ^ n)%Z -> (1 <= n <= 9)%Z -> x = ((znth big d) mod i)%Z -> (-2^20 <= e < 2^20)%Z ->
    (0 <= D < 2^64)%Z ->
    ffp_R5 (K_prefix K) (K_pl K) big a r d i x e round (f128_of_d D) = Some (bigq, aq, dq, eq) -> (0 <= aq)%Z ->
    (f128_le (f128_add (fst (ffp_flip (K_prefix K) (K_pl K) round (f128_of_d D))) (snd (ffp_flip (K_prefix K) (K_pl K) round (f128_of_d D))))
             (fst (ffp_flip (K_prefix K) (K_pl K) round (f128_of_d D))) <> 0%Z -> (a <= d)%Z) ->
    zR = (if dq + 1 <? z then dq + 1 else z)%Z ->
    prov_R (K_p1 K) (K_prefix K) (K_pl K) r bigq aq zR eq ->
    ffp_H o0 w fl t (K_p1 K) (K_prefix K) (K_pl K) bigq aq r zR eq = Some (o1, ret) ->
    evt asegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) x10 x11 x12 x13 x14 x15 x16 x17
               x18 (Z_to_bv 64 i) (Z_to_bv 64 (Z.lor t 32)) (Z_to_bv 64 e) (Z_to_bv 64 rp)
               (Z_to_bv 64 x) (Z_to_bv 64 (znth big d)) (Z_to_bv 64 (hi64 round)) x26 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) x28 x29 x30 x31)
          (bvmap_set 10 (Z_to_bv 64 D) (K_Ft K)) (Z_to_bv 64 0xbd958) fc None m (seg_rom asegs)).
  Proof using AB AF GLO J256 L_8ac SPHI SPLO RIP IFX CTX0 CKB0.
    intros until zR; intros MV BIG LW LB REL ZERO Hlo Hlor Ha Hd Hzm Hrzm Hr Hrp ALLW Hi Hn Hx He HD HR5 Haq RUP HzR PR HH.
    destruct K as [pad jk40 jk8 jk3 jk12 jk37 p1 prefix pl plz pfx Ft]. cbn [K_p1 K_prefix K_pl K_Ft] in RUP, PR, HH |- *.
    dest_midq2 MV. prune. pose proof (zr_word sp : (0 <= bv_unsigned sp < 2^64)%Z) as Rsp.
    assert (Rfw : (0 <= Fp < 2^64)%Z) by apply (zr_word fw).
    pose proof (lo64_range round) as Rrlo. pose proof (hi64_range round) as Rrhi.
    pose proof (ALLW d) as Rbd.
    assert (HFt' : forall k : reg, bv_unsigned k <> 10%Z -> reg_get (bvmap_set 10 (Z_to_bv 64 D) Ft) k = reg_get F k).
    { intros k Hk. rewrite (fother Ft _ k Hk). apply HFt. exact Hk. }
    unfold ffp_R5 in HR5.
    zs. call extenddftf2_callv. 1:{ hyp. } 1:{ lia. }
    set (sm0 := f128_of_d D) in *.
    pose proof (lo64_range sm0) as Rslo. pose proof (hi64_range sm0) as Rshi.
    zs. zs. zs. zs.
    zs. if_cases Kpl; zify_cond Kpl.
    -
      assert (EF : ffp_flip prefix pl round sm0 = (round, sm0)) by (unfold ffp_flip; rewrite Kpl; reflexivity).
      rewrite EF in HR5, RUP. cbn [fst snd] in RUP. cbv beta iota in HR5.
      eapply L_8ac with (K := MidK pad jk40 jk8 jk3 jk12 jk37 p1 prefix pl plz pfx (bvmap_set 10 (Z_to_bv 64 D) Ft)) (zm := zm) (lo := lo) (r := r) (big := big) (n := n);
        [ mk_midq | exact BIG | exact LW | exact LB | exact REL | exact ZERO | dlia | dlia | dlia | dlia | dlia | dlia | exact Hr | exact Hrp | exact ALLW
        | exact Hi | exact Hn | exact Hx | exact He | exact HR5 | exact Haq | exact RUP | exact HzR | exact PR | exact HH ].
    -
      zs. rewrite Hpfx.
      lazymatch goal with MI' : mem_inv asegs _ |- _ =>
        pose proof (u8ro_read asegs _ _ _ prefix _ _ (prefix_u8ro _ MI') (zb_nth PREFIX_STR prefix ltac:(lia) ltac:(cbn; lia)) ltac:(lia) eq_refl) as RD end.
      zs. cbv beta. rewrite (unsigned_lit8 (znth PREFIX_STR prefix)) by (pose proof (PREFIX_STR_range prefix); lia).
      pose proof (PREFIX_STR_range prefix) as Rch.
      zs. zs. if_cases Kmin; zify_cond Kmin.
      +
        assert (EF : ffp_flip prefix pl round sm0 = (round, sm0)).
        { unfold ffp_flip, CHR_minus. rewrite (proj2 (Z.eqb_neq (znth PREFIX_STR prefix) 45) Kmin). rewrite Bool.andb_false_r. reflexivity. }
        rewrite EF in HR5, RUP. cbn [fst snd] in RUP. cbv beta iota in HR5.
        eapply L_8ac with (K := MidK pad jk40 jk8 jk3 jk12 jk37 p1 prefix pl plz pfx (bvmap_set 10 (Z_to_bv 64 D) Ft)) (zm := zm) (lo := lo) (r := r) (big := big) (n := n);
          [ mk_midq | exact BIG | exact LW | exact LB | exact REL | exact ZERO | dlia | dlia | dlia | dlia | dlia | dlia | exact Hr | exact Hrp | exact ALLW
          | exact Hi | exact Hn | exact Hx | exact He | exact HR5 | exact Haq | exact RUP | exact HzR | exact PR | exact HH ].
      +
        assert (EF : ffp_flip prefix pl round sm0 = (f128_mul round (f128_of_i32 (-1)), f128_mul sm0 (f128_of_i32 (-1)))).
        { unfold ffp_flip, CHR_minus. rewrite (proj2 (Z.eqb_eq (znth PREFIX_STR prefix) 45) Kmin). rewrite (proj2 (Z.eqb_neq pl 0) Kpl). reflexivity. }
        rewrite EF in HR5, RUP. cbn [fst snd] in RUP. cbv beta iota in HR5.
        zs. replace (Z_to_bv 64 (-1)) with (Z_to_bv 64 18446744073709551615) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
        zs. zs. zs. call floatsitf_callv. 1:{ hyp. } 1:{ lia. } 1:{ symmetry; exact sext32_m1. }
        set (m1 := f128_of_i32 (-1)) in *.
        pose proof (lo64_range m1) as Rmlo. pose proof (hi64_range m1) as Rmhi.
        zs. zs. zs. zs. zs. zs.
        destruct (stk_split asegs _ _ (bv_unsigned sp + -1056 - 80) _ ST ltac:(lia)) as [STlo STf]. clear ST.
        zs. call multf3_callq. 1:{ exact STf. } 1:{ hyp. } 1:{ lia. }
        match goal with X : stk _ _ (bv_unsigned sp + -1056 - 80)%Z _ |- _ =>
          pose proof (stk_merge asegs _ _ _ _ STlo X ltac:(lia)) as ST; clear STlo X end.
        set (round' := f128_mul round m1) in *.
        pose proof (lo64_range round') as Rr'lo. pose proof (hi64_range round') as Rr'hi.
        zs. zs. zs. zs. zs. zs.
        destruct (stk_split asegs _ _ (bv_unsigned sp + -1056 - 80) _ ST ltac:(lia)) as [STlo STf]. clear ST.
        zs. call multf3_callq. 1:{ exact STf. } 1:{ hyp. } 1:{ lia. }
        match goal with X : stk _ _ (bv_unsigned sp + -1056 - 80)%Z _ |- _ =>
          pose proof (stk_merge asegs _ _ _ _ STlo X ltac:(lia)) as ST; clear STlo X end.
        set (small' := f128_mul sm0 m1) in *.
        pose proof (lo64_range small') as Rs'lo. pose proof (hi64_range small') as Rs'hi.
        zs. zs.
        lazymatch goal with FRs' : rw_cells asegs _ (bv_unsigned sp + -544)%Z _ |- _ =>
          apply (rw_cells_merge asegs _ _ [C8 (Z_to_bv 64 0)] [C8 (Z_to_bv 64 (hi64 m1)); C8 (Z_to_bv 64 (lo64 sm0))]) in FRs';
          cbn [cells_size csize cells_bytes cbytes app Nat.add] in FRs' end.
        eapply L_8ac with (K := MidK pad jk40 jk8 jk3 jk12 jk37 p1 prefix pl plz pfx (bvmap_set 10 (Z_to_bv 64 D) Ft)) (zm := zm) (lo := lo) (r := r) (big := big) (n := n);
          [ mk_midq | exact BIG | exact LW | exact LB | exact REL | exact ZERO | dlia | dlia | dlia | dlia | dlia | dlia | exact Hr | exact Hrp | exact ALLW
          | exact Hi | exact Hn | exact Hx | exact He | exact HR5 | exact Haq | exact RUP | exact HzR | exact PR | exact HH ].
  Qed.

  Lemma L_608 : forall m (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word) (fc : fcsr0) K (jk16 : list byte)
      (ws : list word) (big bigq : list Z) (lo a r rp z zm d e i n x round aq dq eq zR : Z),
    midq K [CB 16 jk16; C8 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * (d - 1) + 65536)); C8 (Z_to_bv 64 (lo64 round)); C8 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * d))]
         (Z.b2z (K_pl K =? 0)) m fc ->
    u32arr asegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    length big = 128%nat -> (forall i, (lo <= i < zm)%Z -> znth big i = wval ws i) ->
    (forall i, (zm <= i)%Z -> znth big i = 0%Z) ->
    (0 <= lo <= a)%Z -> (lo <= r)%Z -> (a <= zm)%Z -> (lo <= d < z)%Z -> (z <= zm <= 128)%Z -> (r < zm)%Z -> (r = 0 \/ r = 122)%Z ->
    rp = (bv_unsigned sp + -1056 + 4 * r)%Z ->
    (forall i, (0 <= znth big i < 1000000000)%Z) ->
    i = (10 ^ n)%Z -> (1 <= n <= 9)%Z -> x = ((znth big d) mod i)%Z -> (-2^20 <= e < 2^20)%Z ->
    ffp_R4 (K_prefix K) (K_pl K) big a r z d i x e round = Some (bigq, aq, dq, eq) -> (0 <= aq)%Z ->
    (f128_le (f128_add (fst (ffp_flip (K_prefix K) (K_pl K) round (ffp_small z d i x))) (snd (ffp_flip (K_prefix K) (K_pl K) round (ffp_small z d i x))))
             (fst (ffp_flip (K_prefix K) (K_pl K) round (ffp_small z d i x))) <> 0%Z -> (a <= d)%Z) ->
    zR = (if dq + 1 <? z then dq + 1 else z)%Z ->
    prov_R (K_p1 K) (K_prefix K) (K_pl K) r bigq aq zR eq ->
    ffp_H o0 w fl t (K_p1 K) (K_prefix K) (K_pl K) bigq aq r zR eq = Some (o1, ret) ->
    evt asegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) x10 x11 x12 x13 x14 x15 x16 x17
               x18 (Z_to_bv 64 i) (Z_to_bv 64 (Z.lor t 32)) (Z_to_bv 64 e) (Z_to_bv 64 rp)
               (Z_to_bv 64 x) (Z_to_bv 64 (znth big d)) (Z_to_bv 64 (hi64 round)) (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * (d + 1))) (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) x28 x29 x30 x31)
          (K_Ft K) (Z_to_bv 64 0xbd72c) fc None m (seg_rom asegs)).
  Proof using AB AF GLO J256 L_8ac SPHI SPLO RIP IFX CTX0 CKB0.
    ltac2:(KReplay.run1z (kr_t_F_fmt_fp_r1 ()) [] "#4JDp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp'2p'3p'4g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q!sP%<O1S1=O1pB1!t@$>Q1:!s%Sg002]g004;S1?g005]S1@Q1=O1S1AQ1@Q1:O1Q1@g006=S1B!s3$Q!s-%B!s%Pg006[S1CfDg008@S1!s-$`S1Eg00:<S1Fg00;XS1GQ!s%Og00<7S1H!ve%IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1!s$%S1P!s1,QfCO2Q1DQ!tX$<VS1Rg00>2S1SQ19g00>XS1TQ!s%$g00?5S1UQ19p,2spO2S1Vg00?_S1W!xO5@=S1XQ!xA%Y!t<%Z!tG,[O2S1\g00@bS1]g00A?S1^Q!xz%_g00A]S1`f9Q1^Q!y>$2O2O2!s4$2!s%@!yO$aO1S1b!t<'!s$,S1c!so$1!ui%Q1RQ!u_'B:S1df4!t8$!sE3!uv$\Q1]Q1_f9!tY%O1g00CYS1eQ1EO1O3!s$%g00D9S1fg00DVS1gg00E3S1hfD!sW$FSS1iO2O1fWfEO5g00G1g00HKS1jfXQ1\fCO4g00IhS1kg00JBS1lg00JaS1mQ1:fDO2Q!y<R!s%~!s%~!s%~!s%4Q!y@5!s$;S1n!sKE!s$~!s$\S1oO3Q1kQ1lQ1mQ1B!ya%!s;$Bg00KAS1pg00K\S1qfDf0O2g00L8S1rf0f?!}4%k!sR%LTS1sfGf1!sJ$N0fHf1O2O3!#73$i201ipB1120Q1BQ1qf@f0!sd'Q1s!sT%Q1i!sW'!sR'pQ1qQ1ifEO2Q1qfEfDO2S1t!s4%F!t~%qfFfBO2!sS%fH!s2%rf!uD$!s=&tQ1qfDQ1^Q!~f%u!s@%rfHfE!u#$OP!tZ%fI!tS$!s3,!#3c$X!s+'!s%%!#:C%vO1S1wO1S1x!vq&3!uJ'fI!#3#/J!~}$3!uc$!uI&Q1sfPf0O2S1y!tZ$Q1y!#4zBX!s+-!t^+!tm22!ty12Q!tu%zO1!s$WS1{O2O2!wU'!uQ$Fg00OjS1|!v<1!v3&}O1S1~O1S20fE!uk%!uh%!#7[$fF!wy&!s7$X!#8+$21O1S22!yg,!t2$PGS23Q1sfRfJO2fH!ss,g00PgS24Q!tR,!tL%25!s6'!tP$6O1S27O2S28O1fJ!xa%JQ28!t8+;g00QDS29Q!s%%!#=c+O2S2:!s-&;!s-&<O1S2=g00QdS2>g00SES2?fWO1Q1hfWO1fTfQfPfNfLfJfHfKfGO;g00TiS2@Q2<g00UKS2AQ!sx$Q2AQ!t1$Q2A!tG-fSfFO4fEO4fDO4!uk%!{j$G!zh$UkS2B!},+VDS2Cg00WfS2Dg00YIS2E!#?G'YfS2FQ2?fY!tp%YO1fIg00[IS2G!tv'O4O4S2HO3S2Ig00\mS2J!#@4%2H!{8$2I!}R&O1Q1qfTfO!y$$00!y$/]JS2K!tE%]jS2LQ1TfH!#=A+S2MfQO2Q2MfQn010!s#$20000O3g00^GS2Ng00_nS2Of[O1Q2?!s,$1hf[!vv$WfJfGfHO8!w~%Q2:O1S2Pg00aNS2Qp,2o0p,1wp,2flp,1tQ2Of\!so%\!so%\O1fXfKfUfHfIO<Q2@Q2:!wC1p,2o1p,3retO4O2S2RO3Q1?Q1Cf0!#>@&FQ1Qf]O2!#>P6!~R,Q1`fS!#@92!#?Q8Q1dfN!#?LDS!#?L&Q!#?G1Q1fQ1gQ1hf0O1Q!#?3%qf_O5Q1kQ2=Q2>Q2?f1!u|%1O1f\fYfXfVfTfRfPfSfOO;!v+$<Q!z[C[fNO4fMO4fL!z[&!zL'Q2CQ2DQ!z='Q!z8%!t}$hf2O1fPQ2GfWfUfSfQ!z3%SO3S2TQ!z-,S!z-%T!z-0[fV!z-+2NQ2Of3!xE%!sF$hf3O1fZf]fPfMfN!y6%2PQ!y%;4!sb%4!sb%4O1f^fQf[fNfOO<Q2R!zM$bmS2UQ1jg00dES2Vp,2m0O1g00f1S2Wg00gJS2Xfu!wm'\O2S2Yp,2gpp,2tpftfsfrp,2sp!x86]!x8%fqfpfofnfmflfkfjfi!sR%fVO2!#E['hc!u0$1^Q17O1S2ZO2O2S2[!sQ&W!sQ'f[!s0+T!s0'Q1sf`fX!z:%!sv&i@S2\fSO1!sK,!zs/TfX!zs1!sM7fZ!u7&hfgfffeOOg00j_S2]f5O1!sV'^!#:F9!#:=1!#<J1}O1S2^O1S2_!#9y%2`!#:212a!s702S2bg00l?S2cfd!wl$mYS2dQ1:O1S2efvg00n;S2fQ1jO1O7O3i212HHpB1121i222PR!s2$2i233RUP!s3$3i243HR4!s3$4i252MV!s2$5f]Q1A!s%4!#OD2oYQ11!uF&gQ1:O2S2hQ1Cg010ES2if;f:f9f8f7f6f5f4f3f2f1f0O<S2j!#3r/t!#3rFj!#3rLe!#3rDj!#3rCQ2j!#3s'p+01Ifv!#3v0Q2if<!u[9O<S2k!}7$Q2kO1fs!{n$mfkfifgfjff!#4=KrfeO4fdO4fc!#4=FQ2if=!td9O<S2l!tb&lO1fgQ2Gfnflfjfh!#4\$mO3S2n!#4\,m!#4\$n!#4\/rfm!#4\0Q2if>!tD9O<S2oO1!tg$o!tJ&oO1fqftfgfdfe!#4|BQ2if?!t+9O<S2p!t&&p!t&&pO1fufhfrfeff!#5D'11g!#Tk$1!#Es,VO!#Ej$VQ1|Q!#B5%8O1S2qO2S2r!#43$seQ2sQ1pg013FS2tp+01Og014kS2uQ2ifAf@!tn7O<S2v!#40$pg016LS2wQ2cf|O1!tS&0Q2gO1S2x!x>,1UQ2gf0O2Q20O3O1S2y!s@$:g017cS2zQ2]Q2ifCfB!tF7O<S2{O1f1O2Q2zp,1Ff1O2S2|!#Kj+61k!~?$6!te%8MS2}Q1j!uL$!|+$VQ!#W|3Q1XQ15!#4O0O2S2~g019jS30!|q$!|w2iO2S31!|k/S32Q!sR0!~W$z!~WGp!~WMk!~WEp!~W=!s[0p,1wO2O1S3!s@6t!s@%4!t732OQ2vO1S35!tU6!{>$!s_%6!tp4^!w71!#9E1!#9Q12!s2:!#JB$37O1S38O1S39!#9G%3:!x/2!s$5!tf$;!tf4!#5c'!uM$<!#5f%S3=!uW6g01:GS3>!sS&?!wQ73<!s_9;hS3@!w]1S3A!wb'!s$04Q1pQ!zwA!v]'!v%%BO1S3C!ub/S3D!tQ%g01=KQ3!vB$!zY/Jg01>gS3FQ!}~'!yC-!tO=!wV-!t?3G!t+-Pg01@HS3H!t+5!t&C!uP+!xN$I!t21J!t2-ng01AjS3K!t29g01CLS3L!t4%3@p,3fl0p,2j1p,2j2p,4lbfwp,1Bg01DjS3Mp,2o0O1p,5junk0O9Q1p!#6O+2?!xe&NO2Q1qQ3NQ1^!wG&OO!#WN&!sT'3<!sL&<!~;/!sI1=!#7H$3=Q!#75$!sA$kQ1BQ3?!v6$!#Wa42!s%4!s>$2!xN$PO1S3!#^5;S3RQ3N!#T~-iQ35!tQ&5!#SY%!s$9g01FHS3S!w{&PO2f5Q!#8{$QQ2uQ2{!#8Y%Q!sJ+R!#8i&GcS3Tg01I>S3Up,2m0!sE%3!sE%JbS3VQ1j!s@2!y8,R!#7^8!#E2&!y0'Wg01L=S3X!t^$ifD!#9<8O<!sW$!y7&MfS3Y!t6,`!t6$^!w%7!tE+!vg$Z!v|7[O2S3\Q1\!t+'O?S3]!t+'g01P\S3^!~w5R<S3_!~w3`O4Q!sc,Q3_!s^+p,6canary!sW1aO4!wv,!v_$wQ2cp+01AO!#=%%2xQ!#<_&Q!#<Z'GfFfE!vL5O<S3b!#<Z&|!#`b/6!we0SQ2~!#;>%!#;G7~!#;GFt!#;GLo!#;GDt!sl%S3c!#;J;!#;9'!#;$8i!v17f;f:O<S3dO1S3e!tS-!#;3'!#9T=!s\%f!#9T'g!#917>!sN&h!sD8f!s<$!#9&GSQ!#8N&Q!#8D0Q3F!t2$!#8??SQ!#7s0Q3H!s[5!sY4!#7B/Q3K!sY:!#78$S!#78@Q!#73E!vI%i!#6e%iQ!#7'6f!sD&f!#7'<g!#5X%g!#7'4hQ1TQ3RQ3i!#641e!sZ&e!#64?!#5c+TO2S3j!|R%f0Q3j!v#$TQ!#5g,U!t/%!#5b0U!#5b1UQ3WQ!#59$3b!#4w'Q!#4r'UQ!#4/+!#3E+UQ3^Q!#3X0UQ3_Q!#3:=D!#3:?JfIfH!#3@4O<!#37FV!#37@p+01B!#3:Fw!#3:Lr!#3:Dw!u}&!#37[H!#6H8O<S3kO1S3l!#37R!s\$m!#37'n!#37:!sN$o!sD8m!#37LV!#37?k!#37AV!#376k!#37?V!#376k!#37<V!#37e!vI$p!~q&p!#377m!sD&m!#37<n!~[&n!#374o!#37&p!#371l!sZ&l!#37?f2i273_H0pB0127i282_H!s2$8i292MI!s2$9f1f0O2n201100001012!#kT%i2:1!sW%:!sK20!sK,!#4E+OO2fYfqO!#V4-sfyfqO2S3q!u%&qQ!#sG$g01S^S3rQ1BQ1|Q20foO2S3sQ!#uh'20f0O2S3tQ1qf0!s]&S3u!t_$0g01T<S3v!sP%Q3s!w0&s!sO$g01TWS3w!t%%!wC,S3x!s3'fog01U>S3!#4>$!#{7&zO2S3zQ!#{O'Bg01UeS3{Q3zO1S3|Q1uO3S3}g01VES3~!sa$!#W9$lO1Q3{!s]%O1!s?$lg01Vj!x?'{f1!sI$f0O1!t-&l!vx$3g01WG!w'%O3i2;1y!u]$;i2<1x!s1$<S40Q3zQ3|g01WjS41!sy$|O2Q1oQ1uQ!s7%1uO2S42O<feO4S43Q3}Q!uY0:f|O2S44!uY-Q3{Q44O1S45!uT%46Q!uO?40Q44Q45!tA&45!tR,2O<fgO4S47Q46Q3yg01XDS48!tI$=!|[+2S49!$&aT!s%~!s%~!s%~!s%bo!#K>4!s$~!s$~!s$[S4:!#4E%{Q49O1S4;!~}$bO1S4<O2S4=!{o,48!{j$rg01X\Q49Q4;!{g';O2Q4:Q4<!s7'<O2O<p,4J256O4S4>Q4=g01Y>S4?!#3o%}O2S4@O1S4A!#7}&{Q4@O1O2S4BQ!sN'p,2o!s9$CO1S4D!sQ-C!sQ%E!sQ0!|i$FO1S4G!sQ-F!sQ%H!sQ':!#AM%S4IO1S4J!sQ-!s7$KO2S4LQ4?!v4&M!sG&4;O2S4Ng01YcS4OQ20fwO2S4PQ1rQ1iQ2!tM$Q!sT%fx!vz%1i!#8/%yO2!#j#&!$B0%4R!#<=&!s_$Sg01ZKS4Tg01ZgS4UQ20fzf1O3pB!#:-$=2HapB012=S4VQ4SQ4T!#9`&!t1$zO2S4W!t4-!sP$XQ4O!#i%&!#XF$wO1S4YO1S4ZO1S4[O2S4\!u;'5O2S4]!ui'[!u<05!s7$S4^!u@3_!u@'!sd$`Q4TQ4U!sV%!u7,!u1'aQ!sH%!t1&^!u#3b!u#&2ZO2S4cQ!t\+2Z!t\2!sH%d!t\3eQ!tQ/2Z!tQ5f!tQ1d!tQ3gg01[KS4hQ1sp+01Ip+01AO2S4if~O2S4j!sa'!#MI%1ip+01@!s3'Q23!s`&Kp+01CO2S4k!sj&!t|3l!ue$!#==,Q!yZ'!s9-!ul%3xO2S4m!sf/!xu&!yD$!#=s'!uf2!yA03x!uc1!w3'7O2S4n!w3-7!tE+28!u&3o!w$17!w$5p!w$0!sh0!sF$q!tF'qO2S4r!tF-q!tF,r!tF3s!tF1q!tF5t!tF1r!tF3u!{t,!{i%vO2S4w!tN,4v!{Y3!sH$x!tY3y!tY04v!tY5z!y{1!w>2S4{g01\<S4|!yA&Rp+01JO2S4}p+01HO2!#rL'!s6$!#vT'!#r^$!sZ$S!yz$O2S4~Q1TQ1]!zl$g01\]S50Q4~!s6$O2O2Q23!s5,S5!$?4,g01]:S52!sE,!uv%!s3+p!{;3Tp+01LO2S53!u&'54!s]%54!s8&!ud'g01]aS55Q!sR+Q1r!s0$Q1i!t+&!s6$K!t-,Up+01MO2S56!uV'5!zM$qQ57!#O+$!t+,^HS58Q!sP+!vO,K!vO$S59!vP&50!t,&Vp+01NO2S5:!u?+;!$Ad,g01^nS5<Q!sF+!s{,L!s{&=!s{&!u&+Wp!#I{$S5>!u4+?Q5>!s{-_TS5@g01`0S5AQ!sN-BeQ5BQ1eg01aSS5CO1Q1@Q5CO1g01b?S5DQ1B!s3%]S5E!s3'c;S5Fg01c_S5G!s;'dJS5Hg01diS5IQ5Ig01eIS5Jg01eiS5!$9J$1fTS5L!y]$iO2S5Mg01g7S5Ng01g^S5O!vN$!sG$20O2S5PQ11!#4:$3O4g01hAS5QO7g01haQ!tK&Q5!xw$Rg01iCf0f2Q41Q2Kg01j5S5SO2S5TQ1k!s9&Uf0f2O2Q5SO3dg01k!$+b$if!t1$S5Ui2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@Q4mf0i2A7__arith!s<$AQ4mei2B2H4!s6$Bi2C2H3!s2$Ci2D2H2!s2$Di2E2H1!s2$Ei2F2H0!s2$F!s+$:i2G8__sat257!s8$Gi2H!s8'8!s8$Hi2I!s8'9!s8$Ii2J!s8&6!st%Ji2K!s8'!t:%Ki2L!s8'!tX%Li2M!s8'!tv%Mi2N!s8'!u<%Ni2O!s8'5!s8$Oi2P!s8'6!s8$Pi2Q!s8'!u&%Qi2R!s8'!u&%Ri2S!s8'!u&%Si2T!s8&7!u&%Ti2U!s8'!u&%Ui2V5cstr!tm%Vi2W!s5$!u6%Wi2X!s5$!sS%Xi2Y!s5$!st%Yi2Z4cstr!s4$Zi2[2J!s@%[i2\3LW!s3%\i2]3LB!s3%]Q!#O-$!#Mk$4>Q4=Q4AQ4BQ4DQ4EQ4GQ4HQ4JQ4LQ4MQ4NQ4PQ4RQ4VQ4XQ4\Q4_Q4aQ4bQ4cQ4eQ4fQ4gQ4jQ4lQ4nQ4oQ4pQ4qQ4rQ4sQ4tQ4uQ4wQ4yQ4zQ4{Q!#7F'Pp!#7<$S5Vp+01FO2S5W!#7I/F!#7I6Qp!#6r&X!#7I+GQ50Q5X!s1$!#7D&!s5+S5Y!#7D+S5ZQ52!sC/[!#7E+G!#7E1!#90'S5\!#76%\!s8&!#60&S5]Q55!sP/^!#7#%H!#771IQ51!#6s%1!#6s/S5_Q58!#9D-`!uz,!$OX-!u[$!#8E+!#6_'S5aQ5<!sA,S5b!sg,J!#6`%c!sj'7Q56!s`,dQ5@Q5A!#8?+S5eeS5fQ5ep-!$Rm$eQ!#6A1k`S5gQ1Bf1O2S5hQ!#6A+l>S5i!#4o+HQ5I!s%$Jg01lbS5j!sB7Q5F!s=9K!#65+!#Yk+5kg01mFS5lg01mmS5m!sF$3O2S5nO4Q5QO7S5og01nPS5p!t$7f3O6S5qO7Q2dQ5IO1Q5oO8Q5RQ5U!|2$>!s+$?!s+$@i2^4__x1pB012^i2_4__p!s4%_!vA'!yJ%!#D]%0O2!$V-$!s9,1!#@;/^!s+$_f0Q1qp+01LQ22O2!s0$ftO!~f%A!se-!w`&e!s?$B!s+$C!s+$D!s+$E!s+$!#6Z%!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]O5Q3wQ20foQ22!#3o~!#3oE5WQ5ZQ5[Q5]Q5^Q5_Q5`Q5aQ5bQ5dQ!{H$!{B3Q!#>X%!{8'!zXBMQ5NQ5P!z3&!yV;Q4Qf!#6y$AQ4Q!x3~!x3k!w~~!w~j!#4H8Q!#49+Q!#448Q!#4/:q!xXBnQ5l!#CG&2O2!#3m'r!#3J-r!#3J<!#3B$!#3:1f1!#h[$!$\I&qf1!~g%!#308!~l/L!#356p!#Il$2!#30~!#30mO4fpfYO6!#kh+!#oe$fp!#ke%Q!#l?$!$_L${fsO2S5sfqO2!#6q,if0O2S5tQ1rf0fr!#<C$012<Q52Q5sfq!#h~0Bf{O2S5u!#h~15uO1S5v!#h~$5w!#h~B5uQ5v!#`+%5vO!#h~/fO4Q5w!#jD2}O2S5x!tD3xO1S5y!tD&z!tDDxQ5y!tD'y!tD1hO4Q5z!}c'!#aL&~O2S5{O1!#@_%3{Q5!$4{$!~#0!#`T,CO2S5|!sW0|O1S5}O2!~I'OQ20fx!#YL,f!$gF&iQ!#^k/!#YC1f{!#Y=?!#_X${!#Zm/!sJ$!#3U:!#\9&Jp!#b\%5~p!#[y/5~O!#\9,AO!#\93Lp+01DO2S60!sj&!u43!#FLH!#Dy'!#F:/G!#F:04}!#F'+HQ50!#D_+O2Q5\!#Ev+Q52!sB,!#Ep+H!#Ep-!#Dv$rQ5!$R9$!u/,Q55!#Vt/p!#Do&!#E],JQ!#VZ$qQ54!#E]/Q58!#E4,!#D^+0!#Uc-!#EJ'Q5<!s>-!#Uk'23!#U<+S61Q5:!sW,!#E>$!sD,2eQ62!#7qs!#7n?PQ5lQ!#DU+63Q5qO7S64!#7l+!#>0E!sf'!#8>QQ3tf1O2S65!xF%!s3%6!#DG=NQ1{!#88$NfL!#88+!y''MO2S67!#8;~!#8;j3fofX!#89'1ifo!z^$fofqO!#}V$o4S68!yX$GfvftfrfpO4!#5c%2=g01oPS69!$Xs%!$=m7f;O<S6:O1Q1hQ6:O1f}fzfyfufsfqftfpf0!$ZWK|foO4fnO4fm!$ZW$i2`1z!x>$`f8g0211S6;g022US6<!u#,O1S6=g024:S6>!s=-6!u=%Q69Q3iQ3ff|fyfx!sE%fsfoQ6=!tjL{!tf'fl!$\C%!vW+w!uc%!vW%!$\Y<!vR$qf0O4S6?O3S6@!$[}+6?O3O2Q6@O!$[}-|fw!#5s+!u{%Q6;Q6<!tA,O1S6AQ6>!s8-6!tR??f>fpQ6AO4S6BO3S6C!tS-B!tS%C!tS0{fv!#4Z'1BQ1:!t&&6<fzfxfvftO4f1O3S6D!z#,2!z#%2!$/7%S6E!vM&6<f|!s^%!y~-Q!yy+LfK!$8Z6O<S6F!yy&F!#Bj$Dp+01Ap+01@f{fyfwfzfvQ6;f0O1!xCKp+01CfuO4!u:$s!xF%!w0&5f3f1!yX/!to%!tm8f@O<S6G!to&G!to%C!tj%~!vD&yfuQ6;f3!tlQB!th'fr!z406<f}!um%!z4DFfEfw!v7'4S6HO3S6I!xd-!$wv$6!$wv/!v8%}!z<25f4f2!yvAEfD!wM%4!t<%JO3S6K!t<-J!t<%K!t<3Bf|!#j,+25`p+01[p+01Zp+01Yp+01Xp+01Wf4p!#j{&Tp!#mS&Rp!#]:&Pp+01Op!#7m$!$='2Q1Tf|!$=|0!#87$Mp!#@%&Kp!#@m&IQ2ifM!zQ9O<p+01Gp+01Fp+01Ep!zQ'!xe$!x&$!z[&~f}f|f{fzfyfxfwf5fvfuftfsfA!$rJ+!#GV1!sy$O2S6L!#F;16LO1S6M!#F;$6N!#F;B6LQ6M!#F;%6MO!#F;/oO4S6OQ6N!#G\1p!#`0%6P!tJ3PO1S6Q!tJ&R!tJDPQ6Q!tJ'Q!tJ1qO4S6SQ6R!#Gb1p!#`\%6TO1S6U!#G7+6TO1O2S6V!#Gk;LO2S6WO1S6X!s]-W!s]%Y!#Gn-p!#F9%6Z!#Gt'!x#$O!#v0-!sL$D!#Es2S6[!#H+-!wm$!#v136\!#H24!x?+]!#H80S6^!#H;>!#b{+6!$$'&4!#H//J!s3'Q57!ty3`!#g?P!|v$RO2S6ap!$Z0$S6b!#H'/P!#cZ$6cO!#gB0!}]$SO2S6d!#H=+QQ50Q6d!s1$O!#gB%!s5+S6e!#gB,6fQ52!sC/g!#BK+QO!#wa6\p!$Lq%6h!u++i!x-%6i!s8&!#ff'6jQ55Q!sP-k!#Hb%R!#Hr1S!t/,!u9$UO2S6l!uS+!$CO%6m!#gm06nQ58Q!sN-o!vP,S!#gm1!t'%^p+01VO2S6p!u>&!#g|-6qQ5<Q!sA+S6r!sv,T!wH&s!#6~&!t~'_p+01WO2S6t!u0+uQ6t!s|,v!#J$%!sG-weS6xQ6w!#7A%!#h@327FS6y!u1$gQ1Bf2O2S6zf!#`>'O4S6{!#JOwM!#JO1|!#[oG!#ha$!%7^%2S6}!sf+~O7S70!#K4'70!#JbBi2a4__x!#W|$a!v?'pQ5!$E`$f1O2S71!zZ-!s8%!#\=$!vG$73!#\A5af0!xo+!wy$I!#J}+p!~4,^O2S74!#;_%!sS$]O!#\N~!#\NlQ!#9H$!#8&-6UQ!#7]16XQ!#78'6ZQ6[Q6\Q!#5_=6_Q!#4{I6bQ6fQ6gQ6jQ6kQ6nQ6oQ6qQ6rQ6vQ!{S>Q!{/E6~!yV+6~!#Q:GaS75!t=&71Q73!x}5S76!y$%]!y$+H!#b91!xm$\!xk~!xk~!xk~!xkZ75Q!w9'Z!v|+G!w92!wS$Y!|~~!|~~!|~~!|~a!}%6yQ1BQ!#9G$gQ1Bf3O2S77O4!#9IY6~!#8t@6}Q5N!#8t&!$~8%2S78!#\E&7S79!#8q+9!~AIi2b4__x!#PD$b!uc-pQ71Q1r!#8\&:!#8z$73Q1rf2f3O!#n06a!s+$b!z^%[p!#Lf&!~v$FO!$/]$!#8x%!z{+XO!#bQ&X!{<$!#8w~!#8w~!#8w~!#8w~!#8w4!z]^!#uD&1uO2S7;!zX-<!zX,<!zXI!zG1qf1Q!%WH&!zE%qf2!s8&!#@5:Z!zE+E!#@50!sC+YO2!s5&Y!sr&!z9~!z9~!z9~!z9~!z96!#GLBNQ!#G<+7=!yj,=!#@_J>!tj'r!#G+$Q7:!#@e6?!yX-]p+01D!#jf,p!#O$&!#<R~!#<Rlfffefdfcfbfaf`f2f1f^f0f\f>f=O!$BV$!uR%4i2c2HD!vI$ci2d3HDs!s3$di2e4x10'!s4$ei2f1!sL%f!vi$:Q6DQ6EQ2UQ1jQ!%P#'Q2WQ2Xp+01XQ!%Om-p!$H6&Vp+01U!%Ov9p!#w=$O2O2S7@f2p!#^i?p!#^B'!sp%fxO2S7AQ!%Oy'yO2S7B!s3&}O2S7C!s3&vO2S7D!tO'sp+01Cfz!tF%E!$u#&\fu!#<\$F!#_{8z!#_{2S7G!$vR5|!sC'Hp!#`90p+01HOOg027dS7IQ2gQ1:g028TS7JQ2gQ20Q5@g0297!s4%O2dO3!u8&3O2f@O5!t>'!%>U=!%>O,!%PO-S7K!s,%LO1S7M!s?/NO2S7O!${J%GO1Q2ep+01YQ!%PG,!#ZU-!|O$e!s+$fQ3r!u<%9Z!tx&uO2S7P!%F4$Q!uO%!vV&g02;8S7Q!s9-O2O3S7R!vO%S!#l#&:f0!ss%g02;kS7TQ11!%U\$7Ug02<RS7Vg02=2S7WQ7UfvO2!wb/S7XO2S7YO3i2g1b!{+$g!$+a$fu!{4$k!t8$!vi$7TQ7UQ7VQ!sq%0!sq1O2Q7Y!#k6&Q41!s^<u!s^3S7ZO2Q1U!sR$PO2S7[g02=XS7\fug02?BS7]fu!#e'5@O2S7^!#c_17^O1S7_!#c_$7`!#c_B7^Q7_!#c_%7_O!#c_/jO4Q7`!tG,4I!t:/4K!t2&a!$pjCIQ4K!$gp&K!t21lO4Q7a!#dh5CO2S7bO!$+v,7b!$,O66P!sJ+6Q!$,:1|!$,:-}O!#dA/f~O!$'33!#d;0@!$,DD!wL+c!#d80!$,JDNp!$K6%7dp!#es$!s~&7dO!#dA,EO!$,J,!$Kk'!u-3!$,;I!$&I'2BQ59!#c~'5:!#co+LQ5;O2Q61!$+|0!$Y+,!#cR&L!#[v,Q5?!sA%5?p!$#:$!$+?+5!$Xd+!#;t%M!#c01N!#a0+Xp!#f'%7ep!$Zo%7!%3j%7f!$,@3!sK+!#b2+N!#c&7Yp!#ec%7gp!$Zq$!$,\1!s>-!sp'O!#b|$7h!#b|+!#gr'Q6aO!$,i0!#h5+7ieQ7i!#A$6!$,f[63!$>YL1{O2S7j!#H;,k!$,n+!t,:!#boENQ!$\//5O2S7lQ19O3S7m!t;-n!#BYBS7oQ1BQ3uQ1pQ72Q1rf1!#|F%!#BY-S7p!#BS$RfPO!$W,$!#b40!x<$q!yX&Q!sh&!#B^Gi2h!$XL$83!$Y`$hi2i!s8'!$Y`$ii2j!s8'!$Y`$ji2k!s8'!$Y`$ki2l!s8'!$Y`$li2m!s8&4!$H;$mi2n!s8'!$Y3$ni2o!s8'!uM%oi2p!s8'!#BX$pi2q!s8'!#S,$qi2r!s8'!u&%ri2s!s8'!u&%si2t!s8'!u&%!#CT$!$01N2O2!#~c$!#:[9Q7[O!#;<3ZO3e!sZ&7S!s5%g02@`S7rQ7U!#=2$AKS7sg02B3S7tg02B_S7uQ7PO1g02CGQ2g!t+$RO3S7vO3O3S7wg02D2Q7PQ7R!te-7wQ7ZQ1:eO3g02EPS7x!#E>1Xp!%;L$!#E;1!#|R-!%n39}!#=#&yp!#E1Dp!#C:'Q7D!#E1+wO2S7z!s3&!}B${!s3&tO2S7|!#E1/Afx!t?%}!#E1+s!#E1$~!#E18x!#E1380!u@6z!sC'!$=4$p+01Hp!#}z'OOf>Q2b!#CN%E!#CN'W!#CN&Q7J!x%$^!#Db0!%\#4!s+2XQ3IO1S82!%#~383!s954Q7QQ7UQ84O2O3S85g02G4Q7tQ!#Fd'!#D1'8!#D1%!#DV+3PO1!sF-2!sF'RO4S86Q1_Q2Wg02G`S87Q1:Q!s+@g02HM!%ot$88Q2@!#|u%FO2Q88O4!s8,MO2S89!s;2SO2S8!sv+!sf&Q7|!sd&!sQ+,2gpO2S8;!tO1!sW+D!sW&S8<!t',QO2S8=!sR381!t'+!tX/VO2S8>!u\7!uL-K!t5+?!tH'yO2!t\4~!u53!#vh%8@!u5:z!s~+A!sX,OO2S8B!tT6H!sT+C!u<'e!wk=!s_-L!s_+D!vv+s!vv$E!ta4}!wI5t!sQ$F!u:92[!t'+G!t@,PO2S8H!tY6I!sT+I!t2,Q2YO2S8J!u=BJ!sb+K!t|'Y!wL580!wL6TO2S8L!wL:{!s~+M!sX,NO2S8N!tT6G!sT+O!wL%O4f>!#PJ6!#P5$aO1S8PO1S8!%^E'S8RO2S8S!#3T<O7Q41Q!&Ji$7UO1S8TO1S8UQ2@Q8TQ85O2S8V!#BZ$8Ug02I:S8WQ1jQ2bO2Q8VO3d!$s~&2J<S8XO2S8YQ!$s~%2J\S8ZQ85O1Q8X!sR&1;Q29g02K\S8[Q1BO2S8\O1S8]!tD$\Q2AQ!s?$Q86Q1_O4O2S8^!tR&]g02LHS8_!s{&^O3dg02M9S8`Q!&L3%2NZS8ag02ObS8bQ2W!zz=!s+%OQ8N!#3>$!x%,!w{+P!xT,!~|,!|T-!w%$c!s]3!#8F4{!#8e&!~z6WO2S8d!tc1D!sp<~!sp,!tC72\ft!#9{$!u-+>!zO:A!yy+eQ8HQ!|9%O4S8f!~PB!#6f%S8gQ!~95!#<5-B!%6H$!tZ-!~=+GQ8=Q8K!t?%hQ!}L3!#5W%f0O2S8i!v~DQ1Tfy!#<p2!uU+jO4Q!#5s:!#>A$|!sT-kQ8BQ8CO4S8l!}/&?Q!|U+F!|U+X!#YS,2i2u1tpB012uQ!#B=&Q7sQ7tQ7uQ7DO1Q!#Av$Q7Yf0O5!$]U%50fv!#I'$8mQ1B!#`&6!t~&!wZ/!vM<!uD&0!uD%!um'!u<L!#Xs%g02Pi!tf$!#X%5AO2S8n!#X%18nO1S8o!#Vu$8p!#VuB8nQ8o!#Vu%8oO!#Vu/kO4S8qQ8p!tJ,5|!t=/5}!t5&r!$^RC|Q5}!$^R&}!t51mO4S8sQ8r!#X/5DO2S8tO1S8u!#X2+8!|d$S8v!$=q;HO2S8wO1S8x!s]-!s7$yO2S8z!#XP/}O2S8{!#XS+~!#Tq&Q!#WY/000S8|!#XO2A!$=d38}!#XR8!%:b0!sP$~!#XRDO!#9x%S9!$>Q'9!#Zj&90O!#XU,F!s3'Q5Y!u,292!#XNK!#>}&S93Q2BQ5=!#XQ+>!#XQ+MQ50!#WZ+O2Q5?!$=5,94Q52!%1_,95Q67!#XW+!#WT$rQ7fp!#<e$!$;`'96Q55!#WY+S97!#XM'!#X]0OQ23!#W7+S98!ur%98!$<X099Q58!sN/:Q!#WR'50!#WR,!$<<,9;Q5<!#WR,9<Q6!$_J&6eQ6d!sP,=!#X#&!$?o'9>eS9?Q9>!$^m[!$]y,6|!$]OO65Q7!#x$4!$];+S!$];'SfQ!$/#,!yU&RO2S9@!#qTL!%30$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!%4,$q!s+$!%/-$s!s+$!#T0SQ!#4B$!#39-8uQ!~l28xQ!~D+8{Q8|Q8}Q!|~>91Q!|3J93Q94Q95Q96Q97Q99Q9:Q9;Q9<Q9=Q!xk$!$zMf7l!$zMC]!$zM+]eS9A!s3$!x%~!x%eO4!|W%g02QRS9B!#<`%Q8mO3Q!#WK2!#<\TQ50fw!sx$O2S9C!#<g5S9D!#<jA!#U,62!#U33!#UH1!s%/!#UH47O1S9E!#J$%9F!#U5,9G!#UH2!s$3S9H!#UX%9HO2O3S9Ig02R0S9Jg02R\!#UB+2_O1S9K!#UE+!t'$!#Ue+!#V$-!tS$!sA&11Q3BO1S9L!#L;,XQ9EO1S9!#u0%S9NQ7QQ9LQ9N!tT%OO4S9P!#V@$Q!vs$2K!#Ij$SNS9Qg02SlS9R!#qf$Q9CO3O1S9S!#ML3!vX1!#vT$!uv1TO2S9U!s_6!#Mu,9VO2S9W!&U$0S9X!#BA>Q41Q!#Mv'9IO2S9Y!#Mv&Q!#Mq$8SO2Q9YO3dQ!#Ma&Q8ZQ9I!#M\-!#MD4!v6$O4O2S9Z!#MD&Q8_!s^%9Z!#M?$TYS9[!{%$aQ!#M2GCQ8B!#M2%@Q8<!#Lt/eQ!#YQ5H!#LP7XO2S9\!t%1g!sY'@O2S9]!sp4F!#JT,!#M31!sJ+B!#I'&9^!#Jm+!#WWC!#OU%S9_!#L,57E!#Kt9cQ8?!s<%!~l2D!~l3x!~l+`!#Nd47G!#NXEC!uN+a!#NX-O4f@f0!#}|?!$Oq$;!|#%Q9Sg02V:S9bQ19Q8SQ7rQ9LQ19Q9OO3O3Q!s?+!{P&_O2S9cO3!{;-101Q9Xg02V_S9dQ9SQ8RQ9TQ9VQ1_!}T$O!#H2%9TO2!s1'VO2O9O4Q9SQ2K!#Uz$f0O2S9e!{9&9QQ!}`&DQ9`O!%:y$3!u-$!sF2A!vx,z!vx+f!sX,!#MI;!s+;?!x;$8O4Q9\Q9^!{;0M!w[-8Q9]!{36[O2S9g!t#78!ws$!w~$h!#Q`:p!#|0$O!#Tq@x!#Tq0!tJ+ZO2S9!#Rm'kQ8LQ8g!{[I=!th&j!#TbAF!#k4&!{l8@Q9_!{l8!t6+!#36$S9k!{}3{!#RG$9lO2S9m!us;!#U'1}!#U'9!v3/YO2S9n!tW3!s{-p!#Qn%9o!|f+pQ8:Q8D!|f+C!|@%f1Q9UQ!#7{2!}$&J!}$+\!#S;-i2v2KhpB112vf1!z}4z!ux,y!z}&!#:6$qQ5S!$p8'!$,<%!tt$!%y`$!sm'2Lf0!sE&9mO2S9sO2O1S9t!se$!#T`$f0fxQ7\fxQ7]fx!$>x~!$>xDg02XDS9up+01P!#BH$!#Ie'PO2S9vQ4`!#PB&!#y@$!y/&w!$%t2|p!#y9$5!%/e,Q25!#~>$9xO1S9!#Uz$B!sm%1TQ1]Q25Q9wO2Q23!t'/z!$%n/!s@'Q41g02Y5g02Y[O2!#FR${!&$P-9z!#PF$9!#4&&!#N=$p!$e_$!t%$|eQ9|Q4|!$d<+Q2BQ6s!#Q{'6t!#Q{+UQ50!$cd+O2Q6u!$'X0!sB+!$'X+UO!$h+6`p!#<H&}p!#mx%9!#VD%9~!s8&!$'t-!sM+!#R,%V!#R=1W!t%,ap!|e&:!wg$WO2S:!%K;%:1!$'t3!sK+!wR,W!$'t7bp!#4q%:2!u2&!$'t1!s>-!sp'X!x\%:!ss'!tr+!}I$[O2S:4!t|+5Q:4!$+-1!sD-6eQ:6g02ZAS:7!tY$!z]&!t:'Z!yX-B!sG,O2g02ZdS:8!s:/O3g02[AS:9!tW$!sq%!%hh&p!$^L$!w|,!sb%]!yH%:!%wr%::!sr&!{]/g02[mS:;!si$!s|-!sf%!wy,Q24Q25O1S:<!t+&^!t+&=!wp&=!wp0!t++\YS:>!t\,!sq$!|b$2S:?Q74!u'3_!s}&@!u'&@Q:<!s}6]ES:A!tU,Q:?!u'&_!u'05!s|&`!s|&B!t{&B!t{9^1S:C!tT,Q9x!xv&!wg%!sl'D!y_-g02^XS:E!sF,!s\,!tJ%a!s\&F!s3$!yG-g02_>S:G!sK/HeQ:Hp-0!s%+Q1B!s%1DQ5Cg02`dS:Ig02aPS:J!#P~$b9S:K!sJ$NO2S:LQ!s?$Q!s:&KO2S:M!s:1IO2S:N!s4'HO2S:OO3S:PO3!z/$bbS:QO2!#UC&O3!$]>2!$oo$!#UQ$f5!s6;gQ1Bf4O2S:Rf5!$p7+O4O4f!sqA77!sW1!s?+!$^f'5!t,&!v\$S!sH$!t/0!$6&C!$PCVM!$^s+3PO2S:T!#Wp&!$5zA!%Zc97O6!t@B!$q}&2^O1O2S:UQ5NQ!tE+O7O8!tI,!$8cP|!tc;8O6!uG/!%@Ir!vR,!sS@:TQ5lQ!$:$,!t`xM!$v&,X!#V'$:V!%R{+:W!vC;9O6S:X!tdF!$;`@g02cNS:YQ:U!y`4!u]nk!u]01~O1S:Z!u]+!uZ;:O6S:[!ta-7nO8!s$,!$XrF!s+$bi2w4__x4!s4$wi2x4__x5!s4$!&<z$_i2y4__p!#Pf$yi2z4__p!#EM$zi2{4__p!sd%{S:\!#5}>66Q1pf6Q1rf4f2!#?$,1pQ72f7!#;t'20f3O2Q1qf3!%TZ&!#:0&f7O2f:!#=I&f4f7O!'5z27O2f=!sY/6O2Q1rf6!$?r2!s+A!$ib1!s+$w!s+$x!#iX$!s+$y!s+$z!s+${S:]!#im'bQ2!u-$r!#@;%mp+01eO2S:^!uJ$!#BQ%ap+01cO!$J$,:^!s9&S:_O2Q:^Q:_p!#Aq&c!sZ$f=f`faf!s8$Jp+01KO!xN%!$A~0`O2S:`!t7&`!$A~&i2|3H1!$?Q$|i2}3H1!$?p$}i2~3H1!#kh$~i303H12pB2130i313H11!s3$1i323H10!s3$2i332H9!s2$3i342H8!s2$4i352H7!s2$5i362H6!s2$6i372H!tK$!$B\%!#g_~!#g_3i38!$A~&!tv%!$Cv$!$A~QS:a!%Af%!#N]&x!#N]&fO2O2O1S:b!#OA-9!&I`$!sW-zf0!sN%c!#O&/Q9lQ7\Q9lg02d5S:df{Q25Q7]f{!#|w5FO2S:e!#|w1:eO1S:f!#{h$:g!#{hB:eQ:f!#ZQ%:fO!#{h/pO4S:hQ:g!tJ,8w!t=/8!%\K%:i!#~-CwQ8!%\K&8!%\K1rO4S:jQ:i!#|w5IO2S:kO1S:l!|0&3{Q:k!#<^$m!#|w;MO2S:nO1S:o!s]-!s7$pO2S:q!%;m2CO2S:r!%;m/D!}t&iQ!%:j/000S:s!#|}2F!#|}3:t!#|}8!$U90!sP$u!#|}>!%vt+:v!sr&53O!#SX,KO2S:w!sA&61!ty3x!#sdHup!#So'S:yQ7q!#TQ2!#RI%:z!t/3{!#TT%!#Sm%:|Q!#TA-S!#Mg+:z!#TA'!ss'}!#}T,:~!#TD%SQ25Q9{O3S;!'L2+Q:!$[&%:}!sb$O2S;1!#T7+T!sw%;2eS;3Q;2Q4|!%8O,;4!%=u/UQ1!%^z-9!%^z,VQ50!#S,+O2Q9~!tq-;5Q52!sE,S;6!#TP+V!#9h,Q!#S1$rQ:1p!#Rv$!#~Y';7Q55!#S6+S;8!#T&'!#T:0XQ23!#Rl+S;9!xb%;9!$#Q0;:Q58!sN/;Q:!#S|,!#RZ'!$#Q-;<Q5<!#Ru,;=!v:,Y!#Te-!#Sp'dp!#R+$S;>p!#To$Q;!&5A'S;?!#Sp%!sD+S;@eS;AQ;@Q!#Sn$!#R{$S;!wL-[!#Sq2!sJ%O2!#Na%!s5'O3S;CQ!#Sj$!#Rl$S;D!#Sm/]!wA0!&xh%:=!sf&!zl0;EQ!#S^$!#T6%;F!#Sa+^!#Q\-:<Q!#RM$qQ:@!#QO5S;GQ!#SJ$!#Sz%;H!#RN$!tb&_!tb0!'S[$Q:B!#S?5S;IQ!#S=$!#Sm%;J!#S@+`!#S@2!$0<%:F!tb8KQ!#S1$!#Rs%;L!#S42!#R1$!x{0MQ!#S/$!#RL%;N!#S22b!s?&O!s3$!s_,PQ5@Q!#S0$!sI'QeS;RQ;QQ7oQ!$[+&dfbO!$[+6cO!#A:&c!$[%/|!s+$}!s+$~pB213!#?Q$!#?d$!#?w$3!s+$4!s+$!#?3$!#?E$!#?9~!#?99p!#?,YQ!#<H$!#;?-:lQ!#:r1:oQ!#:J':rQ:sQ:tQ!#8~=:vQ!#8?I:yQ:{Q:|Q:~Q;0Q;1Q!#66$;4Q;5Q;6Q;7Q;8Q;:Q;;Q;<Q;=Q;?Q!~1%;BQ;CQ;DQ;EQ;FQ;GQ;HQ;IQ;JQ;KQ;LQ;MQ;NQ;PQ!x{%!$+Q%!xG~!xG~!xGS4O2S;S!#DN1yQ9!'7C$;TQ5SO3g02eSS;U!sK0zQ50f|!#:|'VO1S;W!#Du$!sM%2Lf{Q50f!#;H+XQ8X!#]S'!sK%;V!s:$S;Y!t',;XO1S;Z!#EA%1!#^`$enS;[Q;VO1f0O4Q;Y!#Ng&p!t=,1f0O2S;\!sy$!%C_'S;]Q71!sL,2f1O2S;^!tG&_!t^&;_Q1q!%8Q$!tC+fOS;`!s}%f1n20!#ps&12!s-%!#At$;!s+$<!t_&;]pB1!s;$112<f0f|Q50f~!#3y%af1O3S;bQ1qQ;af|O2!$1H:!s+:9kQ8>!#x[$!#sV'\O2S;cQ9a!#xh/!#s^9@O2S;d!#s^&;eQ9!$K4Dp!%Yk&O2!$%e7_O2S;f!#v^9L!t8&g!t+?G!t+'S;h!t]92\f|!#y[9^O2S;!u<'9pQ9\Q9j!#y[H@!tk&!#y[<5~O!#yR9!#wi+8!#}7&S;k!#yc@:!sM&l!#yc1!w`$!|7+!#ycIp+01B!#yfE]O2S;!#yfBE!sa+S;oQ8dQ9h!#yc&S;pfGQ9U!#yM%N!#yM'`!$7vS!$807!s5$:!'xl+;q!$4O2!s$3S;r!$7W%;r!#BR$sQ9Jg02foS;!$f4&!$7M-!sy$!$7M520!s<'9LQ27!$6~%27!s{%uO4S;v!$6~%!u{$!$,}%Qg02gaS;wQ19Q7CQ;mO3O1S;x!wn'!$]G07MO1S;y!u4,zO2S;{!sS912Q7LO1S;|O1S;}!s[,~O2S<0!$6}1<1!w\=!$6}1;sO2S<2O!$6}09UO2Q<2!$6}2;s!$6}@!v5$O4O2S<!'oo%!$6}$!s^$<3O3dQ!$6xO9hQ8d!#5-$!zi,!zc0f!uv$4!}B-!#5A&9pQ!$-^+!#4s?E!#4s=`O2S<5!tc0;j!ss?H!#4b'<6!tL92\f}!#4b0!#5|2!}=4B!}=,<7Q9nQ!#3X$O4S<8!#4{B!#8f$S<9!#4{;4k!#4{;iQ;l!t6%:!#4m2!#7a1!#4\$A!#:p$<;O2S<<!#4_LC!$]L:<=O4Q!#7m'!v>;F!sW->!#88&S<?!vC'@fH!$9$'O!{y+a!$9$;;x!$8b%9U!$8{+;u!$8{,9UQ!$8p5<1Q9d!sd$TQ;zQ;~!$8k%;!&~+&!~B$<A!s4'~!$8n%;xQ2KQ!$8d-!#3K$<4Q<<!$8d7!sF%9o!wD0C!#8z&<B!$8g\;lQ9i!}&%<5Q<7!#>}FD!wF-C!wu-8Q<6!|c6cO2S<D!tP78Q9\!sn&E!|t?K!y<,!yw72\p!'F8%!#;@6bO2S<!{L';oQ;cQ;!#>X%S<G!|^B9n!tn&H!|^<7d!|^;;nQ<9!t6%I!#>M<!#5H$S<J!|o6D!|o&KO2S<L!|oMF!|o<M!v9/aO2S<N!t`3!x\2I!sd-OQ9gQ;gO4S<P!va%fKQ!$9;&;{Q!#:92!};&R!};+d!$9;/393Kh2pB1139!$9<-!{U%;d!v&0!%1_%<Q!$9B%<R!$9B49oO2S<SQ!#i2-1g!$9B'<LO2S<TO2O1S<U!#i>/!yX$Q7!y`%Q7]!s-%!#i84MO2S<V!#i81<VO1S<W!#h%$<X!#h%B<VQ<W!~s&<WO!#h%/wO4Q<X!%~65OO2S<Y!tG3YO1S<Z!tG&[!tGDYQ<Z!tG'Z!tG1yO4Q<[!#iG5PO2S<\!%@I-<\O!&Fr>TO2S<]!sW0]!sW%!#i80J!%@^$:wQ!%}r1LO!#[m1!#i22M!%@ZH!wr$!&}T1!#i/>!$b<'!#hi&dO2Q9@!s4'm!tc3!#htKX!#]Z%!#\7&XO2S<_!#h~2!$6c$S<`!t63|p!$L_$5O2!#hx/!$7a,<`!#hx'!sm'a!$>;3Z!#hu&!#`v+<a!#`v$<!#_2$!$>$-!#d/%<beQ<b!&#r+fp!#N+%<!~9$\!&Ht1\!#hx0!sZ%gp!#P/%<!&#l,]Q50Q<!w9$]!tH$23!s5,S<e!$>`0!s@+!#i6+!#ds/!#fw'hp!#CN&!tx,!'Nt%<g!s8&!w#'Q55Q!sM+!#`i%^!#iL1_!t%,!tD$aO2S<h!uG+!'&=%<iQ!$>`2!sK+!v;,_Q!$>`6jp!#:D&j!u2&Q!$>`0!s>-!sp'`!sI$S<k!ss&!tr+kp!#<`&l!t|+mQ<lO!$>`0!sD-neQ<n!#ik%!#dD$!t5,b!#ih2b!y=';OO2O3!#i[%c!s]%!#iX-dO2S<o!#gw,8p+01e!yj&pO2S<q!wZ$p!sx&!{Y0!#ih$d!s}-!sd%1iO2S<r!#ih,!s}$f!s}&!'DT%<s!sO&t!s}3>!tS,!#ir/fO2S<u!t|3g!s}&!'&O%<v!#j&5!#j#%f!sz-!sa%!$>>6h!sw&w!tv&w!#j15!#j-%!tJ%!#j'2!sg'x!y8/!#j'$h!sW2!t@%!'4`%<y!s3$!xs/!#i}$!sF'zeQ<zQ:\Q!$+>,j!$+>025p+01mO2S<{!$+>-!v_$kO!$+>,<{!s9&S<|O2Q<{Q<|p!{O'!z_$if=fhfif!s8$Rp+01S!$+>7h!t4+h!#k8~!#k8~!#k8^O2S<}!#eo-!#6H$A!#@]&BO2!#@Z$~!#AA-<T!#A61p+01C!$'E%=0!$'E0<KQ7\Q<KQ:!%Th$!$'C$!s1%!#A44NO2S=1!#?k1=1O1S=2!#?k$=3!#?kB=1Q=!$^q&=!yw$!#?k+xO4S=4Q=3!#A75PO2S=5!tJ35O1S=6!tJ&7!tJD5Q=6!tJ'6!tJ1zO4S=8Q=7!#A:5QO2S=9O1S=:Q!#@d'=9O1O2S=;!#A@;UO2S=<O1S==!s]-!s7$>O2S=?!#AI2KO2S=@!$'[/!%WM'Q<!'?|2=A!#AO2N!$'[3=B!#AR8NO!$'[2=C!#AR?!&<R'=!'E|&6hO!#@b,SO2S=E!~c,!$Un'!u'3F!#AoM!#A'$S=G!t6,YO2S=H!#Ar2!#@;%=I!t<3J!#Au%!#AL%=K!#Ax/!#}h,=I!#Ax'!ss'L!$&#,=M!#A{%[!$'r'=N!#9#+=!wm&=L!#:m%S=O!#B%+!#~C%=PeS=QQ=PQ4|!#@y,=R!#Ax/]!#=q$=S!#A{'<f!#Al+^Q50!#@B+S=TO2Q<g!tw/UQ52!sH/V!#Ah+^O!#Ah,!#@I$rQ<!#~<&!vY'S=WQ55!#@N+S=X!#AB'!#AR0`Q23!#@++S=!%yj$Q=Y!#:v/S=ZQ58!sN/[Q!#@G'50!#?r+!#}{-=\Q5<!#@5,=]!v@,aQ!$'x6!sQ$dO2S=^p!#B/$Q=^!sv,_!#A0%!sD+S=`eS=aQ=`!#A3%!#@T$S=!''q,c!#A62!sJ%!$'x'!sY'cO2O3S=d!#AF%!#@G$S=e!#AI/e!wD0s!wD&s!sx&!zu1f!#A9%!#Ag%=g!#A<+fQ!$'{0!#@,$qQ<v!#?45S=h!#A+%!#AZ%=i!#A//g!tb0w!tb&w!$'{6=j!#@z%!#AM%=k!#@}+h!#@}1<y!tb&y!tb8l!#@s%!#@]%=m!#@v2!#?}$!x~0n!#@v%!#@@%=o!#@y2j!s?&p!s3$!s_,q!#@|+!sI'reS=sQ=r!$'{-lfjO!$'{6kO!#?i&k!$'{~!$'{~!$'{_!#<}$!#;_-=:Q!#;:1==Q!#:j'=@Q=AQ=BQ!#9F==DQ!#8UI=GQ=JQ=KQ=MQ=NQ=OQ!#6?$=RQ=UQ=VQ=WQ=XQ=ZQ=[Q=\Q=]Q=_Q!~4%=bQ=dQ=eQ=fQ=gQ=hQ=iQ=jQ=kQ=lQ=mQ=nQ=oQ=qQ!x{%!$'{~!$'{~!$'{[=t!#E24BQ<K!#DW$u!#E&$!$'y-!#Dy%!#<b%E!#;1'vO1S=w!$+#-!sP%D!sP&F!sP+x!$+,4=v!$&d$=y!t7,=xO1S=z!$+,,Q;[Q=v!$+$%=yQ!$+$11g!$+$%={!$+$$!#<@&f2f1O3S=|!+x6'=}!sC,1f0O3S=~O1!sn,!$+J$>0!td%>!s]&Q>1!s],3f2O3S>2!sz'g02hNS>3!$+UJS>!&j?$BQ=}!$+X-S>5!#4;$E!vW&G!#4_$>6!u;$>7!#>g/EQ>6O3S>8O1!&#u'hoS>9Q;{g02jMg02jmS>:Q11Q26O1S>;Q7JQ>;!#};3!%d$3!s%/4!#}+%S><O1S>=O1S>>!#|~5>?O1S>@Q7QQ>;Q>@O!vC$AO2Q1^!+<O$>BO2S>CO2S>DQ1!&%'1!#{J3!tc2!#~Z+>E!tF1FO2S>G!#LC%gS>H!v,%!#j<+>CQ;zO2O2Q>HQ41Q1:Q>GO!#X6$:Q>GQ>GO3e!sV0!#Mx$;!%W%%g02kUS>IQ;zQ>C!%l/,>D!sb&!#s-$;{Q!%m>,m@Q7U!w5$1!uv&JQ>AQ1SQ>!'Ur$O5O3S>KO3S>Lg02mhS>MQ;{Q>AO2O6S>N!t4'LQ>G!%m=$S>O!$2LQ<EQ;f!#r@$!#lg'eO2S>P!#la;!'I$$88O4S>Q!#rp-<OQ!#r$+!#|T?M!vW%S>R!#|W7hO2S>S!#ox8;!#q&%>T!t/?P!t,%UO2S>VO2S>W!tf9!#r{$F!#r{9gO2S>X!#ohAJ!v,-YQ!#p?+8!#v9&S>Z!#sW%>[!#sWA;!sX'\!#}7<!$34;!#tu'88Q9g!so&]!tG%^!#sh;;!$3^%>_!#sh5I!#3h%`O2!#seLK!#se2S>a!v@+b!v~/fO2S>c!v~BN!uf+Q<5Q<HO4S>d!vo'efPQ;{!#sO%W!#sO'i!$3=;!#3=-!#3O3>?!#3?-fO!#4r3g!$2r%>g!#4m$hg02oF!%Bx5!sc$2O3!}c$S>i!$2@%!uZ%!xu/!w`5!wO+>GO2S>jQ!vR$>cQ!ul,kfP!#5l3XQ!$2],>lO2S>m!v6=O7S>n!$1r/>!}'$oO2S>pQ!$1u-;{O2Q>oO3dS>q!$1x/>h!$1x&S>r!$1{8!up$O4O2S>sO!$1{,!sa$>s!sa$tQ!%h9&!$2%J<HQ<5!y%%>c!yO<H!}O-u!#4V->Y!zA,dO2S>v!{AD!zG+O2S>w!#4c7iO2S>x!x91\!sv?Q!st%y!|j=!#4L$G!#4L0!#5o2!un4K!un-zQ<FQ!~c%O4S>{!#4-B!#8Y$S>|!$@<<3!#4-;DQ>_!t6%}!{;4TQ!%hBHp!&Ea$!#3G&S>!%kc%S?!%r|&S?1O4Q!#7=CO!u|,?2Q<NQ>ZO4S?3!v%%fQQ!|,+X!|,+j!$1{3u!#<L$f0O5g0302S?4!#<L0>nQ2WQ>kQ!&ER&!~k6!#Az8!#@U4!s%5XQ26!#421?!+aU,S?!sD2O1S?7!#4$$S?8!#3&3!s%~!s%Z!#DY6!s$yS?9O2S?:fPO5Q!&Hg'!#5q8?;Q3vQ1kQ1;!&%_$?<g031OS?=Q>n!sY$O3Q1kg032US?>Q8bO1g033]S??Q1jQ>nO2S?@!#4~%?;O2S?AO3Q41Q?<Q2eO2S?BQ3rQ!sb,4YS?C!tR'g036;S?DQ1jg037\S?EQ9cg038CS?Fg038oS?GQ?8!z+6!y&$!xo$HQ7JQ>J!s;$5O1S?IQ7QQ>JQ?I!sG%JO4S?Kg039ZS?LQ>kfPQ!#9+1O5O3!#54$3O2S?M!u$'Q1k!s1'f0!#7^2!#3n-!~j8>jQ!}|'!}H'S?N!|R,?8Q?:fQ!wp/!}\:S?OO3i3:1mpB013:!#LZ&3:CS?PQ>GQ>:!ui$JO2S?QO2S?RQ1:!u5-Q?>Q29g03;`S?SQ1>O2S?T!u^,;Q1AQ?>Q?TO1S?Ug03<IS?V!+@F%jf0Q1OO4S?WQ8aQ?TQ2AQ!sm$Q?L!#6i<!v#%ZQ<!%{n%>XQ<O!#:B/zQ!#HQ9!#9=2O!#5w&XO2S?Y!#:85jO2S?Z!tI1|!sy?!&PI$?[!#:8BH!#:81x!#7:AL!#7:,\!#8~+!$SKC!#>'%S?]!#:5<6!#:5:>vQ>T!s<%!zF2\Q>j!w%D!#:2%M!#FS0S?^O2S?_!#=,MP!us-`!#=,-O4S?a!{b/g03=NS?bQ19g03>7S?c!s1&US?d!'<}%?efRO5S?f!#Pk%>mQ9cO3S?g!|?&Y!}v&p+01kO4O2Q2KQ!z~$?US?hQ!zy'3g03@]S?i!{H&jg03AeS?k!s6&l!$Ov1?mi3;2bsn10112<00021113;01Q29!{a'!~x5?SQ2hf1f4i3<1ci3=6c_regsi3>7c_f!s1%?4c_pci3@6c_fcsri3A!sM$svn0113<00015013=13>13?13@13A!t%+3!sKB1:f1f2!sKB8Tf1f1!sKB?<f1f0!sK>f0!&$Y/3B6resulti3C2m'n200113B!+Ly$13<13CS?nQ?k!#4@%i!s-$i3D1r!w,$3D00031!sZ&0Q?O!#Wv&!#Ws3lQ!#qd$S?oQ!#5>3!#5-4UQ!#4y+Q?RQ1OO4!#4w5?aQ?ff1!yqAQ!yl$!sl&3Q?jQ!yS5p!yM6!up5!ukSFQ?!#Gt$?q!ukJW!u[;Q?o!u\<?m!u4gg03BmS?r!w=&i!#]q9!#_S-8!#@P$s!#@e6tQ1DQ1=Q7JQ1<Q1iQ7Q!s/%!#=z$u!sE&!s/P!sr&!tf-4Y!t@,v!t1&?vO2O3!sY04[!sB&4[!sB%eQ1=O1O3S?w!+[;0S?xfIQ!+/9+3DQS?y!yV$tQ?xO3!+/A$S?z!$,@5SO2S?{!$'t1?{O1S?!+Sj%?}!$'tB?{Q?|!$'t%?!+Rh,2O<f}O4S?~Q?!+R],=<!t=/=>!t5%@0!$,'C<Q=>!$,'&>!t50p+01@O4S@1Q@0!$,-5VO2S@2O1S@!,HC%Q3{Q!s7%4O2S@5!$,1;ZO2S@6O1S@7!s`-6O1O2S@8!$,-2PO2S@9Q4QQ7qQ!$GT1!'AF,!#j@%@:!$,-2S!$,-3@;!$,-8SO!$,-2@<!$,->!%+F+@!$/J&:0O2Q<!'FS&:5!tl3>!$+oM!%$9%@?Q74!$+b2!$~q%@@!t/3A!$+b%!%$+%@B!$+b/`!#~R+@@!$+b'!ss'C!$&i,@D!$+b%`!$+b'@E!#|]+@!'Ju%@!$Z#'@F!$+b+!%$'%@GeS@HQ@GQ4|!$$J,@I!#ly/bQ!$G\/:^!$+_+cQ50!%AX+O2Q:_!tq/JQ52!%Aw,@K!$+\+cO!$GF6np!#`e%@Lp!#YT%@!&cT$Q@M!s8&!$+$'@NQ55Q!sP-O!#|:%d!$+x1e!t/,op!#en%@Pp!#hy%@!$Mj%@Q!$,/0@RQ58Q!sN-S!v1,e!$/m$@T!v2&!$GU&!ze%hO2S@U!uA+V!$#Q-@WQ5<Q!sD-X!s|,f!$,Q621p!#[d%@Y!u3+ZQ@Y!sy,[!$,T%!sG-\eS@]Q@\!$,T%!$%B%@^!t;,h!z$,<xO2Q<wO2O3S@_!$,=%!$%A%@`!$,=/j!w}/!$%Q$k!sO&!$Nk%@!$Nk&!{]1b!$,J%!$%\%@c!$,J+k!$,J1!s}%l!sO&!&kj%@d!$'s6@e!$,W%!tS'f!$,W/lO2S@g!u#3m!sR&!wm$i!u&$h!$,j6@!$,j&!tY'!$,j,!'NJ$S@l!$,m+!t'%n!sR&!'Ns%@!sO'n!t'3o!$,}%!t\'p!$,}2!sp%!yR0q!$,}%!t3'r!$,}2o!s?&!{R%!s_,t!$,}+!sI'ueS@vQ@u!&3ld!&j-&?tO2S@w!&3wB!wQ%!sS%x!&4&'@xeS@y!s3$!$%Z~!$%Z~!$%ZOg03F1S@z!v,$TQ?tQ3{Q1OO1S@{O2S@|Q2rO2S@}!sG,1^!,xj$@~O2SA0!sG%A1Q3~!#~-%1qQ1Bf0!%'t&q!s=%g03F\!'P-$0O2O1!#~j/A2Q@|QA0g03G:SA3!sp'!s%/T!s|0!s19!$IL$B!#@7$g03G`!tK+HCQ1T!tK&4!#dF$3:i3E1n!s1$ESA4Q?tQ?t!#B'&tO2Q@{Q@~g03Hg!#AT&!s%$3{!vE$!tR9l!sg&!+oJ%!++H&1OQ@~!sA&@~O2O<SA5OBQ2rQ2r!s>&!vi%6O<SA7Q!#C@$!#B4-@3Q!#Ad1@7Q!#A?'@9Q@:Q@;Q!#?s=@=Q!#?AI@?Q@AQ@BQ@DQ@EQ@FQ!#=8$@IQ@JQ@KQ@NQ@OQ@RQ@SQ@WQ@XQ@[Q!#8;$@^Q@_Q@`Q@bQ@cQ@eQ@fQ@jQ@kQ@oQ@pQ@qQ@rQ@tQ!~Yeg03ILSA8!vu$w!~a&!zY%9O3Q5lQ!&t\'!~i<A1!~^+A1eSA!}P%!$5:~!$5:~!$5:Q!~X1mQ1=Q?xO2O1O!'tl$SA;eO8!,-g+iQ!#Nj%!,#M$O!sT$SA<Q!,;A+A=O4Q3r!#Q^$O1SA>Q2@Q1Ag03IoSA?QA<O1SA@O2SAAQA>Q!#RHC!#Yy$!#buP]Q<F!#bu%SQ>Y!#bu-?\!#vp/>W!#bM5kO2SAB!sy0?]!#bM>SO2O2SACO!#bMAI!#bM0!#cY1!#_X4M!#_X+AD!#a>+O4SAE!#bPB!&:/%AF!#bP<:O!#bP:PQ>\!t6%G!#bS3|!#bSMN!#bS1A!#zq,AI!#eHFQ!sW-J!#eH&SA!&=+&!#k7/efS!#k7-Z!#XM,l!#['3!u%%?tO2SAL!#[6<AM!#Y$\!#aq+a!#m02R!tw/Y!#m0'k!#m0/ANO3i3F1opB013F!#[{%?!-5r$!|F,!t5:f0!t4HQAN!#]+'41!}C,OO2Q?b!vB$c!s+$dQ?xO1O4SAOg03KKSAPQ19QAOQ?9!#<#&9O2SAQ!#D?%!$8r$A!so$9O3dO4SAR!$8i$!u15!#pJ1!tG1A@!tG%S!#p`GQ?OO3e!#aM-!xO%4g03LgSAT!#ae+tQA=Q1HQA<Q1OQALf0!u@$;Q!&oA$@Q1EQA<O2SAU!$;V%!sA%g03NLSAV!se%O2QAUO3eSA!$zU$lQ1OO2SA!#Mo$lQ1Og03OiSAYQA<O1!sP$!$y^$:g03QDSA[!#7-,!#nR$1SA\!$<q'ALQA\!s]$]O<O6i3G5ROimgpB213!'D\-!w8$>GO2!#b,&A^g03RZSA_!#bB&SA`!wJ1!#e+Bi!#e+>!w}2efQO5SAa!#bb+X!};-j!#bb$!#dp^A!xH$gg03TCSAb!#gT&SAcO6!#m^&GQ7rQ>J!yR$JO3SAdO3SAeg03UeSAfQ>G!#vN%3SAg!v&S!t2%1;!}:$:g03WESAhQ1:Q2^Q>kO3f0g03X0SAii3H1v!ub/013H00Q!t^%j!vr>AaQ!#ol'!v_4SAk!#4w/!sp%!#4l7!w/c!v8V!%8A$8XQAiQ2zQ>kQ?HO2!te01!ux&!|5$4Q!uE3l!uE~!uE,M!yb'@g03XUSAmQ1j!$##7p!$<=E!s%'?7!#iU3An!$;y%AnO2O3SAoQ?KQ1_!$9r/AoO2SApO!%Df0>mO2QApO3dSA!$9o0Ao!$9o'A!$9o9!t3$!yF%!$9o/!sa$As!sa$tO>O6O4fCQ?!|F$!&sG$>!#MP$!#[J$K!s+$Lp+01Hf0O2g03Z4SAu!s@%g03[PSAv!$R/%!sH$Q1gQ>~p!$ou%Aw!sZ$[nSAxg03]JSAy!xD2!%5%0?9!#:,%`Q3r!ue$X!t:$!t],f0Q!tN'Q!tI,!#c|%J!#V[$AzO2SA{QAwO2QAxQ!tCKg!tC;QAvf0!su<!sg/A!$U_&GQ>`O2SA|g03^fSA}!x-&A|!$T20!u5%AzO3!$S7&!sA0!sm$3!$T1'A{!$Uz->3!t8,!#PE~!#PE~!#PEV!#T=$!'a\Rg03_ASA~!&1sVQ:Y!'ax,B0O6SB1!&2o_!'im%!+'r'B2!su+B1!&1&J!v%'k!|#$f1O3SB3g03_eSB4!y;&1q!$ZT%B5!sO&2f3O3SB6Q!sJ'!s+2!'j,,!|f%21!|f%B7p+01ofYfa!'qL'!zk/n!sU&0!sU&8O3O1!$g8~!$g8~!$g8V4O6!#6,%!~]&B9Q!~X+B9!~X%1qQAz!~U$!#ej&Q1qQ>`p!'6c%!sT%!#6t%QAzO2!~R/;`!~R~!~R~!~Rb!+$O,oQB7faO!&xI,B!#iq$!$n<~!$n<~!$n<X4O6!#kp%!$WM$fA!$__%BQ6<p!'KC&Kp!'IL&GO4Q?9O3e!#b?~!#b?~!#b?v!&Dw\!#n1$9O2SB:!&FdGB:Q5N!#bs+!#n`>!#s6&?9!#u&$?9!+Uf&B;!#c8'B;eSB<!s3$!{W~!{W~!{WRQB;eO4!%Y{3?;O3SB=eQB=eO6OBi3I3sf!u4$3I!s+$!'Yi$:!s2,!s+,0139!#6n%<R!#7D$!%85%!%RE,<U!#6~%!%R'-!%91,<~!s`0!%8o,=0!s`0Q<KQ!$s],=u!s^%!$sK'=w!#8o%!s4%x!$r@-!s:&v!s:$SB>!s7'z!#8j,g03`BSB?!$rj+B!'zU'!$rj&={!$t8$=|!#wB%B@Q=~!sC&>!%:^$SBA!tD&BAQ>2!t',dSBB!$q}B3:!#pe%BC!tJ&B@pB1!s>$1!s>$DQ>7Q>8!$kpRJ!$gE&Q>vQ<>!$JL/u!$f|/!#f&=L!#bi%B!&w;+!$YD4>_Q?Y!su9!#fH$E!$Io1!#gy&<O!$ez&O!$IL;>T!$iR<}!#ei:!$Z^%!$I;5!#hh0!#Lt$H!$%8%O!$i&KJ!$i&3B!&{t,!$NH'ADQ;fQ<EO!$I/&BGfOQ<!%\x&V!#S8'h!%tfP!s88!$[s,:V!#SY,BH!#Sl2!s$3SBI!#S|%B!$U@$BJQ9JQ!%tf'1^Q3C!'[Y-!sy$!'[y/:VO1SB!%u6&BKO!%ts+1^!-pC$BL!%t{%BL!t3%MO4SBN!$ia%!v8$!%t{&!%_Z%BFQBEO3O1SBOQ!%tL5XQ!%t<,BPO2SB!-Z=1SBR!w2=!%t<1BJO2SBS!#VT1<0O2QBS!%t<2BJ!%t<@!uN$O4O2SBT!#VN-!s^$BT!%t<5>efP!%m?'!$\V7O!%m?0BO!#\3%<0!%m?+BM!%m?,<0!%m?6BRQ9dQBOQ;~Q;zQBP!%m?%BMQ!%m4'BP!%m4%B!w[$!%m44>aQ>R!%m4=?_Q?X!%lwD!#qO-!#pK7!}c5L!}c,!#oz&!#oF&fSQ!%f},!xz3!#oN/p!$2E$!%f}-J3KdzpB113J!%f}4?0Q>w!zI%U!%fh4?_O2SBV!#:g+!%fh0>VO2SBWO2O1SBX!%La0?^Q7\!s+$]Q?^!$F:5UO2SB!%eA2BYO1SB!%eA%B!%eACBYQB!%eA&B!%eA0p!$E'$QB[!%LT5WO2SB\!tJ3\O1SB]!tJ&^!tJD\QB]!tJ']!tJ4BO4QB^!$FL5XO2SB_O!%f7,B_O!%fh>\O2SB`!sW0`O!%fh5R!%fh$=E!$F:2!%J=3!$F72U!%fhH!wx$a!$F70!$F4?!&JC+!$:T$!,'G%!$:r$ZO!%Ws,!$@c$!z|$]O2SBbp!&w%%B!'Q%1!$FTM!&qX%:`!$FQ2!&E+%B!,fp1!$FN%!&FI%!$FK-!%`/,Bd!$FK'!sm'!%dr0!s@'!%g%1B!-3f%B!%EB$!%g%-!%F]%BfeQBfQ4|!$D8+!#YJ/d!$F<0@P!$F<+eQ50!$Cg+O2Q@Q!tb0!sB,!$F6+!%GN/23!$CP,B!%fG%Bg!s8&!#WD'55!sM,!$Ei%f!$Ey1gQ@!xG&@Z!$@w/Q58!$C^+!uL,gQ!%f'52!vd$jO2SBhp!%]7&!%f'/!s>-k!$D6+iO3SBi!ss&!$EN'!ws$kO2SB!#na$O2QB!%F8'!$EH%!sA+SBkeQBk!$EE%!$Ck$!t2,j!xw,!#Sx$j!x<'=!-,5$!$EI$!$CK$Q4]Q!$C;$!$B{'2!%e[:l!sX,l!$Do+@mO2Q!$BP2!$DW%!$BM$!$DT/n!xA/@!%Li%@s!%d~<n!sj-p+01oQ1!%d~4!#`S'l!xF%Bl!$F?5!$D2%!$Br$!$D/1!sg+mQ!%d~2!sA&!$D+1!#bD'n!s3$!wq/:G!sF/oeQBo!&m0-!&|26!s%/DQ5CQ:I!&{_$g03aDSBp!s1&!&p8$_O2SBq!&{l&LO2SBrO3SBs!&|;%!sU$Q!sH,J!xe%PO3SBtO3Q!&|1$!t60!sZ-LO3SBu!sq:M!#Dl$v!sE4MO3SBw!&}d0G!#~`%SBxQ:OO3SBy!$\>$Q!&}[0O!&}]8!s+/:Sf9!&|6+f9!&}`/7O2SBzf3!&}//2!&}^0!sO$6O2SB{!sp>8O2!sD/O!&~O-!&~I&9!&~_79!sh&9O2!s|$:R!#K<&|!&~0~Q1BQ3ZO2SB!#l^+~!&~3Y;O6SC0!&{DAUQ5NQ!t;,C1O7O8SC2!&}-|!t;-3!u1;<O6SC4O7SC5!tWZ!&|@<=O6SC6O7SC!&{J~!x8$26!&}y+C8!t_;>O!t\$9!t\x!#3h$6O2SC:!&}3,wO2SC;!#aqGC;Q5lQ!+]n'SC<!&~{y!{c%8O2SC=Q5l!#uI+!#tzDNQC:!#ca+!''G{C=!'$XA?!x9%>!''4`!,e\'2!s%LXQ!-i0DSC?O2Q5lg03bV!t7$n!t:&3[O2O3!xO+@!',Ca!+A}+7lQ11!%Pu$!t,,A!#4~C!wPE!$MQ$!s+%!u=+1[O2SCBO3SCCg03c9SCD!vo-_O2SCE!s[&6}Q5k!$ot%CF!{oIF!#jb1!',{-!'-%R!s+$w!s+$xi3K4__x6pB013Ki3L4__x7!s4$Li3M4__x8!s4$Mi3N4__x!#gc$N!sd$_!s+$!-Dd$!,G\${i3O4__p5!sL$O!#@:NrQ1if5O2Q1pf:Q1rf8f6!#BU+SCG!#Cr%20f6O2f;O2SCH!#D-'f:!'-+$SCI!s:'!'-E%9O2f?O2SCJ!s?%f8!'/H$qf7Q1uO2SCK!#Dv&f7!'-b'!/L|$!t,,8O2fCO2SCLQ1qQC?Q1`f7!z{%2SCM!t~$Q4^O2SC!%qw,1TQ1Tf9!y4&O!#bY'f:!$IX1CP!#F<$CP!'0'P!s+5!'0=A3K!s+$L!s+$M!s+$N!sD$!'0U5!sD$O!&'@&2;p+02:!vY$p+022!&'O1=p+025O2SCQ!&'O%!sM$3!s3'!#N6%CQ!s<$O2SCRO2QCQQCR!#Lq&23p+027p+026!t@+5Q1Vf=fqfrp!+mt&ap+!'1>%ep,3GLOp,4SPHIO!+fq$A!wG1!#fp/24!w@3S!w@&S!&+:~!&+:~!&+:aCT!%f-0Q?^!#^L&X!vB$1SC!#^i/BW!}f$!sX-!#jv4O!w+3V!&+X%CW!#^u0>UQ7\!s+$]Q>U!#]Q+@2!#]D-@4!#]<$C!&FDC@2Q@4!$ak&4O!#]<2AO4QC!&FG6XO2SC!#`+2CYO1SC!#`+%C!#`+CCYQC!#`+&C!#`+4CO4QC!&FJ6YO2SC!&FJ/C!&FJ@]O2SC!&FJ/C]O1SC^!#^c4SO2!&+#/T!}i&iQ!#]p/!#^c5V!#^cHVO2!#^`L!'%,+!sl%;>O!#^`,[!#3--!&CO'SC_O2SC`!tz1!#^TK!&}@&!t3'aO2!#^^2!#]#%Ca!#^^7!&?d%!#^^-!%}W,Ca!#^^'!sm'b!#^^3c!#^^4Cb!#3}%!&@J'!#^^'!%}~%CceQCcQ4|!#]d,2BQ@T!#^Q+U!#^Q+fQ@VO2QBg!#^G1!#]U,!uw&f!#:u,!#]S%rQ@Zp!#]@$!#^:/!#]U+!#^&%!#^:0hQ23!#]0+SC!$x@%Cd!#^G3!#]U+!#]E'50!#\s+!#^'2!s>,!w8'iQ!$|P64p!$xz%C!$Wu$O2QCe!#^$1!sA+SCfeQCf!#^$%!#]I%!t/+k!#^$2k!w^'@a!#^$,!#]N+!yg+m!vn0m!vn&!#]E$!#^:7m!sj-p+01nQ!$|50!#]`$qQ@s!#\g7!|Q$!#]`-!tV&o!tV/!#]S$rQBl!#^L<o!sj-p+020!#^L1Bn!tV%Bn!#^?;!#]f3!#^?$!#]F$!#^<41!sT2!#^<$2!s<$!s0$!#^94!sC%SCgeQCg!#^9[Q!#]f+wQBt!#[~,!sM2!#]B'vQ!#\O$!#\M<!#Z'D!#WpD!#VaD!#V#D!#Tkx!$H4$!#TU+!#T$z!#Su$C!$8XHC:!,,g/!t`E!#RlD!#Q#D!#PBmCCQ!#O|$CEQ6}O3SChO3SCi!usIi!#Oiy!#Oa$!#OY$!#OQ$!#OI@!#OASCGQCHQCIQ!#NA'5f7O2Q!#N7/!$=H$f9!#O[$QCLQCMQ!#Mb1!#MX&f:!#E'$j!#5;$Cj!#MK~!#MK`<p+02;O!#L|+!#MK0>p+026O2SCk!#MK-4!#MK2k!s<$O2SClO2QCkQClp!#MF&4p!#MF&7!t@+8!#MK$rfsp!,5R&!'W^+f!#MKL!s|$!w3%!#:x%Cm!#M>~!#M>~!#M>bn!#M>1AHQ>U!#LC$o!&4D6QCVQ>yO2SCpO1SCq!&480!#MK5P!#MK0Q?[O2SCr!$Q{-!sd%Cp!&2e$Cs!t>,CrO1SCt!&4K1Cp!$@_%CsQ>4Q>5f0!tG6Q!#Nl2uQACf1O3SCv!'~,+!s<$O3SCwO1Q>NQ!&+bS?]Q>X!$?p$!$~s'mO2SCxQ?2!$?}-AJQAB!$<qCp!'}O&O2!$?z-!t%'20O2SCy!t\78Q>P!${c$Cz!t+?X!t+'SC{!t]9!$@e$N!$@e0!uS+oO2SC|!tJ3!$}A1R!sa+SC}!$}p,8!%&l&SC~!#r^%D0!%$MA>!&&s%D1!$Ab;6!&xg;!%&6+8Q<D!so&2!tG%3!&+6;>v!sP&4!$7J5!'Wo%D!#Gp$!t^8!zL5!/n-,SD6!xO0SD7!v~/nO2SD8!v~BV!sd+Q>SQAFO4SD9!vo':fX!&+6+_!$8`&21!$Be'>hQ!&&d1!wK/!v65D4Q>jQ!tu$D8Q!t7,;fX!$p0+!t76O7SD<Q>qQ>rQ!&$hUAFQ>S!u[%D8Q?`!|\/C}!vP,lO2SD=!wPD!vV+!|i:!wa$!+A%0D1!ss?Y!ss,!tI7!|U%O!|U1!}r3!xH4S!y--?Q?ZQ!zl%O4SD@!|7C!#46$SDA!|7=h!|7;ABQD!t6&B!xn3Cz!&$?MT!{P/C!{P2DO4Q!#3CCW!{C-xQC~O4SD!$K+%SDFfY!z2,`!z2+2!&$<>Q!&$72D<Q2WQD;!%0Y2X!%,%-!{7:G!%{U%?<Q?=QD<!$}&$3Q!$yH-?Q1jQD<O2SDH!{T&DGO2SDIO3Q!%{3/Q!%{-+Q?DQ1jQ?EQ9cQ?KQ?LQ!|p7!%y{%21O3O2SDJ!$|w+!%y{=!yR/!xN8>jQ!wc'!w2,K!v>3Y!v>/!wC:SDL!#d9$!%yv&Q!%y[6!%##>22!%y>&DM!%=GSC~Q>x!yS%C|QAJ!#3;-D?QCx!{-D!zA+!#3-92O2SD!'1A0DA!ss?Z!#3-FP!#3-0D>!|3BT!|d-O!}t,O4SDP!#3-B!#6S$SDQ!#3-<l!#3-:D=QCz!t6%R!#8v31!%=fMU!$Vd2!uE+S!#5~FX!#3'+!#5{%SD!%@`&DU!%3Q2ZO5SDV!%/p+a!%/p+23!%o5c!{X'!%qC'!%suR22!%5o=DUQDV!%su'!u06p!u0o!%s:I!}P8!tx$!%7V+!w'|!%s5&21!%p-$fQQ!%p$7[O2SDW!#of1DWO1SDX!#of$DY!#ofBDWQDX!#of%DXO!#of2FO4SDZQDY!tM,C]!t@/C^!t8&!#pxD]QC^!#px&^!t84HO4SD\QD!#p{6^O2SD]O1SD^!#RM%3{QD]!#<r$_!#q%;bO2SD`O1SDa!s]-`!s]%b!#q+2XO2SDcQ4QQ=HQ!$Pl1ZO!#WP1SDd!#q22!/6}4De!#q58[O!#q51SDf!#q8>!&pN+Dg!sr&<h!$O\$!s4&!'8_1SDh!#p|M!&l>%DiQ<u!#pu2!%hZ%Dj!t/3k!#px%!&l1%Dl!#p{/!%h~,Dj!#p{'!ss'm!%n5,Dn!#p~%h!%p$'D!'1c,D!#Wh%D!#kb&SDp!#q++!%im%DqeSDrQDqQ4|!#mR,Ds!$Pj/jQ!$Pj/<{!#q?+kQ50!',B+O2Q<|!tq/tQ52!',a,Du!#qO+kO!$Pp0!#[h$6p!#LW&vp!#I7&!&ox%Dw!s8&!vo'SDxQ55Q!sP-y!#qa%l!#qq1m!t/,!%,q$O2SDzp!#T?%D!#\k%D{!#lh/SD|Q58Q!sN-}!v1,mQ!$QO6!$M#$O2SD~!u>&!#m+,SE0Q5<Q!sA+SE1!sv,n!#rP79!#CU$2SE2!u,&QE!v|,E3!#rS%!sD+SE4eSE5QE4!#rV$!$Mr&E6!t8+20!yw,BmO2QBlO2O3SE7!#rR$!$MT&E8!#rU-!#`U$!wt'!#o/$3!sO&!$ys%E9!y~&!{T0E:!#re$!#o@&E;!#rh'23!#rh1!s}%4!sO&!/vL%E<!#qE5SE=!#rx$!tS+>!#r{-24!t|55!sO&!,[]%E?!%oq6E@!#s3$!tS+A!#s6+5Q!$R\66!sO&!+Ot%E!+Ot6SEC!#sF%!tS'D!#sI2!sm%!yC0E!#sL%!t0'F!#sO27!s?$!s0$!s\,G!#sR+!sF%SEHeSEIQEHQ!%n6~!%n6~!%n6VQ@zQ@}QA1QA7Q!#<u$!#;i-D^Q!#;D1DaQ!#:w'DcQDdQDeQ!#9S=DgQ!#8yIDiQDkQDlQDnQDoQDpQ!#6p$DsQDtQDuQDxQDyQD|QD}QE0QE1QE3Q!}|%E6QE7QE8QE:QE;QE=QE>QE@QEAQECQEDQEEQEFQEGQ!xQ%!%h%~!%h%~!%h%Y!%ga0!#C{$!%gC&A>Q!%f{|D2Q?Z!#PZ%yQC}!#PZ/OQ!#`4+8QC{!#P853!#OY+!sZ%Q!#P5>[O!#P5EQ!#P51!'[YBU!#M=+!#Nx'O4SEJ!#P2B!#SJ%!#P/;pO!#P/9CxQD1!t3%K!#P/3A!#P/MV!#P/:EL!#S#FY!up,!#R|%SEM!wh&!#P+1[!#W}-b!#K|,4O4O2Q!%f6g!#QJ2:fZ!tD/a!#YC'3!#YC/E!%e$%!%f1E!t01f0!t/HQE!%f17DLO2QAOQ!%e;;!#[b1AS!#[bGQDL!%d}-22!%d}&Q!%dx&22!%dx7AWQAZQ!%c9$pB213GQA^Q!%b]Q21!#Sl>!#^'1efYO5SEO!#R,+`!y/-2!#T$dI!%b]$QAcO6QAeQ!%avQ21!%av1Q!%aq'D;O3f0QAi!%ag:EP!u|>EO!#Xu+!ui4SEQQ!%_H-!sp%!%_Hq!v9%!v%V!%ag1D;!%ag;E!xv&!uE3R!uE~!uE+DJ!s:&DHQ!%ab$!#pXCQ!%`y'AqQArQ!%_U'K!%_U/D5!#V]&!%_U0Pf0O2!%^$5P!%_K&DCp!&GJ%ES!%]|FSET!%_DZPQ9wO2SEUQ!t9KV!%_:HQE!-/C$!%_:A!tz>!%_sC!u;+OQD5O2SEWQ8XO2g03c\QEWO1O6!vl$6!#<i%SEX!%T`+EX!%`:0!w;+3SEY!%`=3!sk+3SEZO!%1%&ES!%`@0!t9,!#F}w!#FwE!$5=3!+su$3d<SE[Q:N!$?-+:OQBx!$>{%O!$?L&!sJ4g03dhSE\!$w7$eQ!sz$W!#sW&E]!sj$!sl-!$u:G!$sK&4!$uD&Rf4!$t{1!$t`+1Q!-R]F!%a0V!$dS-78QCBO3SE^!$;E+!$dm+kO3SE_!u_%Y!s>&E^QCh!$f5+E`O6!$?cY!$oa<6!+qy/!uZWE_!%cd0EaO6!$<u[_!yt4!|%$1TQ1Tf2!$ax$Eb!#Dd'f0!$3311TQ!sE'f!s:%3!%c,'!#V9&!$d@%4O2f!$Lk'!t,&!sr'f3!s^-!s+2!$;l<!,U|+e!/QZ'eQ!-D^$jp+01hfFp+01NO!#NK$!'FR$!#N,j!%bGX!#5-&c!#4e,c!%bG'9wp!&X0$!v`'qQD5p!-4/+!%bG'!#82$!%bG4!t,%!#TX~!#TX~!#TXU!%bG+27!%iE%!#_#$SEdfiO!%bT,!sC%8!sC&ep!$A9$!%ba~!%ba~!%baWSEf!%bd'!$5{%EgfI!%bg1Up+!-MZ%Q!z9%4SEh!%bj%!yo~!yo~!yoW!%`:~!%`:~!%`:mDGO3SEieQEieO6O!u?$!%`3%!-W:$:!s2,!s+,013J!#4Z%BU!%_Q-!%Kh-BX!%_Q0?^Q!$m$,C!s^1!$lh,CW!s^1>UQ!$GH,Co!%`11Cq!%`1-Cr!%`14Cp!%_&$Ej!s7't!#6T-B?!$FK+EjQBCQBDQCvQCw!#V+%>9QBQQ>CO2SE!-;d$!'O-9!%Xz&!'No1ElO2SEm!#G&&SEnQ!'No4B!&||$En!&9>$QEm!#<6%:QEmQEm!'No8BQ!#=;%>IQBP!'Nj0Ek!s]&!#O>$BQQ>KO3SEoQ>M!s4$A!sS/oQEm!'N1$!$HJ3D:fXQBQ!$@Zp!#\W$EmO2SEp!$@e4EqfX!v~4!%Z/$|O1SEr!v|,sO2SEt!$8~?EuQ!'D21BQ!'D2&!$AN;DFfYQ!t#+!$;+@!v]$!$;+7EuQ2WQEq!'<=l!'WQ,!0h^0SEv!s3/w!sB/!s9%!,V1$3SEy!vz7!s%~!s%Z>=!u:3!s$}SEzO2SE{fXO5SE|!~;6!z3/}O2SE~!z3@F0!$@3/Eu!#[N$!$@35EuO2SF!#aO&F0O2SF2!$@3KFQ?GQEy!yn6!xq$2O3SF3!'<#+EvO1SF4!'<#%F!-B]$F5O4SF6Q?LQ!}0$!|^2!$@}0F7!#\5+!$@}^Ep!$@}4F8!|7,EyQE{fYO5SF9Q!w3+!$A$:F:O!$A$1PQEm!';s%F5O2SF;O2SF<Q!$6Z\!uC&!$=r,!$<n7EpQ!$<-&!$;U'F=!uO0!$;U%F>!#7D%Et!'5C$F?!$7^w!v;'!'-$4Es!'0m&F@Q!$;vRF<!#d2:F=QF>!$;v=!#ag-!sl%!&T]8FA!ukxlQF;!#R;$!xz\!uX$QF@!wv~!wv$!$<V,!#7T8XQ12Q!'0X$SFB!#5'1FC!'0<V!'0E=!1T:'1SFD!'0%%FDO2O3Q!'/w3FEfQ!'/w'Q!'/r$FCQFE!'/r&!#K2~!#K2~!#K2U!&ujkFCO2SF!%B{+!&uj?!sS%G!&,x'FG!#Rk~!#Rk~!#RkUQ!&ub'FCQ@{O2SFHQ2r!$3E$!s<&~O2SFI!&j<$FJ!&uO=A2QFHQFIQ!&u$^A4!{f$C!$E7%FC!&tF&Q!&sF,A6O<!|#~!|#~!|#~!|#:!#fS$FFQ!&s$LFJ!{t,J!#[a~!#[a~!#[aW!{],!&r}'FE!&r},!$2?1!#91%!&rz&FEO2SFK!&rz,FL!$2]'2@Q1AQA?QFKO1SFMO2!$2mb!$0'-!$/&7EpQ!$-B&!$,i4!#B@$[O5!#Df+b!#=7,4!&mT9!#6,$N!#z^u!#GB'!#D61E{fZ!tt/!$-A:F!'H;%!$-A'E{Q!$-A9!t01!$-A%!t/CQF!'KR+!$-A,F:!&mL4FEO1O4SFPQ!&mG$FPQEz!#5$%EzO2SF!&mG0FPO2QEzO3d!/t6&!u%5!#Il0!t?3MO1O4fY!u=/!$/B:F:!$/B1!x<%!$/B/FCQFLQ1HQFK!{?$N!&m<6FKO2SFRO!&m<-QAV!s`%O2QFRO3eQ!&m%,QAY!{d$O3e!#Za%!&lt$!|}&!&lt&FS!#Zv'FNQFSO3e!$0^,!$7,+!vY$EmO2!#F$&A_!#F5'!$-aQ!#Ht=!w>2!$0~$FT!#FU+!$0~4!#H`_2O3eQF?QAb!#K?'!&lU&Em!&lU+F5O3SFUO3QAfQEm!#O$%3!$1RjEq!$1R<FUO3SFV!vP>FTQ!#Nd'!$1R4FW!#LJ0V!#3Su!ve%!$1RdEqQF3!$1R3!ux%X!ux%!uE3X!uE~!uE+F7!y@'1!$1R%!#W;6p!#ba/!&l6@ExO!#[52FY!&?8%FY!#XQ$ZQF6Q!&l61FZO2SF[O!&<`0EtO2QF[!&<`2FZ!&<`@F!-h;'F!&xY%!&<`$!s^$F\O3d!$3V$!#eW3EqQE|Q!#\]>!uu7!#b&4!s%@39O1SF]!vF3!vL'^!s95_!v_'_!v_%`g03f2SFa!&BS&i!#\y+!sf$!-Hg+:ZO1SFbQ>BQ7QQ!s/$!sj%cO2SFd!#gq%!un%!$xZ@!wu1`O2SFe!wu3~O2QFe!wu4`!wuBd!wu+f!wu0`O1QFf!&AW5F8QF9!&AX'!#gX>;!#5K&~Q7rQF!s2$FcO3O3Q7Og03f^SFgQE}Q7NQFbQFc!#<N%7NO2SFhO5O4fKQEzQEm!$9l5ETQEzO!$8f<EV!sF,!$72&5SQ2!&p/5!$8m:!sgIQ5S!$8\;!sg-FQQ!$7J15SO3QEY!#qX%EZ!s@'S!#r<-BB!$6x~!#MG~!#MG^!%F]H!%PL0E\!s+$]QBrO3!&-N,O!%PW5!$7hE7!&--+7!&,e=:R!sE/!s\+B{!s\1!&,T53!tE:Bz!sn$!sc0!&,OY!&+oD:XQ!&+#$!$8/BE`!$8QZ3Q!,}8/!sdQ:WQC0!sd\C8QC4!sd]6Q7=!sd-Ea!%OTt!%OHbrQ1i!,~d$pf8!%v9$4O!%a3+!$:d-3!$:d$Fi!$:d+1!$:d4!sE'!-$$$!%db'20f5!-#Y&!$j#%f9O2f<!s7,!$:}%8O2f>!t_%@Q1rf5!%Pa%!$;5'6!$;5,!/Rl4!s+;!%P2M!%O~EAp!%O~/8!%O~1C!sE&SFj!%O~-9!%O~1Fj!s<$O2SFkO2QFjQFkp!$qm&9!$<o$!%w?$;f=fYfwfxp!%v>&h!$,]$2A!v7+p+02!%z7,p+02<O3!&ry~!&ry~!&ryZEW!#;j,!,a-+!$u+$PQ9w!$-v-!s<%OQD5!$/B'EU!#<+0p!$>K~!$>K~!$>K^!~{&!/gvSB0!#6%B!''u-0O!''uPB3QB5QB6!~8;f0QEdp+027fafi!/uV+!xV&26QEe!{w~!{w~!{w`cQEfO6Q!$@//EhQEz!$?n~!$?n~!$?nX!&{Z~Q!#`d'l!%g3GFl!&{ZSE!-XM%Ez!&{Z&Fm!#kj+m!#t`~!#t`~!#t`VFmeO4O!/6b4F0O3SFneQFn!$BEQn0112g01!&jy$f0O1!s\-g!sp&!&|>A!sj:9!sj/2v!sj,!s2&!s++012v!#9z%9q!$C=-!-be/t!$C=/fxQ!-;K,:b!s]0!-;4,:c!$Ct09lQ!,v[,;T!$Ct1;W!$Ct-;X!$Ct4;V!$Ct$Fo!s7'Z!$Ct1!,uh'Fo!#9E&!&|z&;\!#=,%r!'<P$!s[%SFp!0-~$!2YJ%2KQ;^!t4&q!s~&FqQ1rf3f!#Ew'g03h>SFr!&}4J!tY&Fpp!&}1,Q;bQ1rf|Q;a!0t=%:Q>9Q9W!$Ee$FsQ!$EeC!$?309M!#[e8tO2SFu!#U$&SFv!$Ey59!%^/$F!0t$$:QFuO!#j%'uQFu!$Ey89W!$Ey+9V!$Ey0Fs!s]&!,am%W!$Ey$FwQ>M!s4$!$Ey-FwQFu!$Ey9<@fHQ9W!#ZX%!,cK5!$Ey5!,gC-!,f?=FuO2SFxQ!,eB&!,df'FyfH!$Ey88PO1SF!2[Y'SF{O2SF|!tl=O7SF}!$Ey29W!$EyC!u#/!s+59j!,af&Q;iQ;e!%&X-<7Q;!/JqDp!,gd&O2!%T4-!,^B1<9!sf?IO!%&pAf~!%&m0!,mg1!%#{4C!sT+SF~!,kL+O4SG!%i=9<J!%&b<0!tJ/!,lM/!,`I$O4SG1!y44j!%_sMD!#Lh+SG!%&e1G3!,oH->Q!,n}&SG4!#YR%IQ!yP+P!yP+b!$KJ5!|-$!$KJ7F}Q2WQFy!$KJw!#hA0SG!+`\-G!+`\4G!+`\&G8!$KJ~!$KJl12Q><!u=3!s$~1SG9O2SG:fHO5SG;!#7}5!#3a,G<O2SG=!#3a?G>!$KO/F}!#uK$!$KO5F}O2SG?!#3g%G>O2SG@!$KOPG!+`P6G!+`P&GA!$KO+G5O1SGB!$KO%G!#mW$GCO4SGDQ?LQFyfHQ!#641!+`K&aO3O2SGE!#v2+!$KO=!~t/!~%8FxQ!}>'!},'SGF!|<,G8QG:fIO5SGGQ!w3+!}D:SGHO!$KO3Fu!$KO%GCO2SGIO2SGJQ!$H=O1b!%eg&GKQ!%<3R;k!,qQ&Q;fQ9p!#8Y-F~!,~}/;h!#87,F!sl0!,q&1!#871J!#87Bp+01@!#8:1!#9@&<C!#6n+!'<V:<E!/,mAMp!-$>+!#7x6!,ty'!xr3<9QF!%hbD!#7u%E!#b80!#:Y7>u!#:6-O4SGL!ye0?efJO5SGM!#A0%F|!$Oe$GN!ys&Q!$$#+1c!$Jmc!zQ'!$Lx4F{!$Oe&GOQ!zNRQGJ!$&E:GLQGM!$Oe'!uC5!$#z-!sl%!$Oe8GP!ukxtQG!,wM$!uhH!|~8!uX$QGO!wv~!wv$!+YL'a!#;o3!#<m$!$OX2GQ!$OXr2Q!2z}-SGR!$O]%GR!$O]8GSfA!$O]2GQQGS!$O]'!%gL4KO2SGT!%gL1GTO1SGU!%f:$GV!%f:BGTQGU!#|W%GUO!+XN/uO4SGWQGV!tJ,:!/b@/:p!t5&!&ZgC:nQ:p!t5&:pO!,z,2SGYQGX!%gF+=!vR$Z!#Xz%=!|y$[!%g4;RO2SG\O1SG!1n>&3{QG\!#Dj$^!%g42HO2SG_!&Y=/!1kt'!%fH+!1kC,!#R-%G`!%g>2K!%g>3Ga!%g>8KO!%g>2Gb!%g>>!/];+Gc!sr&7gO2Q9!-c3&6e!tl3d!%g>MV!${&$Ge!uy,V!&Y?4!,yH$SGf!t93g!%gH%W!sG&h!%gH/!1`/%Q25QGf!%gH'!ss'i!%eU,Gj!%gH%X!%gH'Gk!#^a+Gi!w]%G!%g3$O2SGl!%gH+!,`E%GmeSGnQGmQ4|!-^h,Go!%gH/Z!%gH0B!':q%p+01[Q50Q!'<`'O2QBc!tq/pQ52!sE,SGq!%gH+[!#uB$C`Q1rQC_p!&]w$!#XN'GrQ55!&^7,Gs!%fl%\!%f|1]Q<e!#sM$<e!%f`0GtQ58!,`T,GuQ=!+We%Q=T!%_u-GvQ5<!,_x,Gw!us,^!%f:-<iQ<h!s],x!%ey%!%nG+GyeSGzQGy!&YQ%!+]K%G{!sw,!+]t,:DO2Q:!#E]%|!&YM%!+],%G}!&YP/bO!%c{,=!-]>$Q=!,^'&!yx1~!&YS%!'?K%H0!&YV+c!%el6!&_L&H!/;S%H1!%cn6H2!&Yf%!&`j%H3Q:?Q!,y8$!,xx'!%eM5H4!&YZ%!t4'5!s^$r!%eC+<sO2Q!,xY2SH6!'8g%!,_H%H7!+Us2!,wy%!x7-H8!+Us%!%qr%H9!sZ,<vp+01g!sR,:!+Uf+!%qd%H;eSH<QH;!$^zlGQO2SH=!$^zH!sS%>!#i@'H>!$^z~!$^z~!$^z_GQ!$^z$H?!$^z-GQ!$^z$H@!$^z$HA!$^z@H?QH@!$^zbGQQG!15^&GQ!$^z;!#=~$!#<u-GZQ!#<b1G]Q!#<='G_QG`QGaQ!#:g=GcQ!#:5IGeQGgQGhQGjQGkQGlQ!#7z$GoQGpQGqQGrQGsQGtQGuQGvQGwQGxQ!#4U$G{QG|QG}QG~QH0QH2QH3QH4QH5QH6QH7QH8QH9QH:Q!|#f!$^z$H=!$^zMHA!{t,A!$^z~!$^z~!$^z^GQ!$^z+GS!$^z91aQ!#HS%!$^z&GSO2SHB!$^z,HC!$^z4HBO1SHD!$^zd!-H5-!-G14<JQFxQ<M!#T,$!-E/&!#QU2KO5!#X9+R!#LL,d!$^z9!#6,$E!$^z~!#SK1G:fJ!tt/Q!#Z/'c!#Z//HFO!$^z0G!%f=;!t01f0!t/HQ!t/'!$^z0GH!$^z4GSO1O4SHG!$^z%HGQG!+MC&G9O2SHH!#;g%!#pK$HGO2QG9!$^z>!#]?1!t?2HDO1O4fI!u=/!#]O9QGH!$^z-1bQ!x<%!$^z+1bQGQQHCQ1HQHBQ1OQHE!$^z6HBO2SHIO!$^z2!s`$O2QHI!$^z5HB!$^z4!|}&!$^z&HJ!#sw'HEQHJ!$^z?FuO2!#U=&A_!#UJ'!$\1N1a!#X1>!w>2efIO5SHK!#Uj+P!|D-b!|D$!#Wu_@O3eQGNQAb!#ZT'!$^z&Fu!$^z+GCO3SHL!$^z$Fu!#bS%3!uoS!$^z:Fy!$^z<HLO3SHM!vP>HKQ!#]y'!v=4SHN!#3^/!sp%!#3Sq!ve%!v%V!$^z1FyQGA!$^z3!ux%O!ux%!uE3O!uE~!uE+GE!y@'?!$^z%!#jf6p!#{b/!$^z@G!+L24HP!$[A%HPO2O3SHQQGD!$^z2HQO2SH!$j`%!#zt'F|O2QHR!$Z'2HQ!$Z'@!t,$!y;%!'uV&]Q8_!s^%HS!$^z<FyQG;Q!#p0>!$^ze!s%,!sY%!,8i+HT!v[3!ve/U!s95V!vx'V!vx%WQ!$_67!sa$!$_6%Fb!s8$TO1SHX!$_6%HX!se%YO2SHZ!$%-%!v&%!$_6'!#s47!x11WO2SH!$d,2G=O2QH!$d,3HW!x1A!tU$!x1%!$d,/!s^$H\!$_65GFQGG!$_6'!#{D>!$_6&G=!$_6+HY!$_6%QFgQG<!$_1%HYQ!$^~%;QG9QFu!$^~%<;Q1!%ql6@!%ql9!3dO%gQG2p!/GP%H]!+PjGG!%qi2!$^x3!%qi7@Q<QO2Q!t3SgQHHQ2Lf~Q<;O2SH^!$Jb+H^!$4[&!t-,!#T=$Q1r!sW&!sQ&!v&&!tQ%!$61,F!sN+!#N3~!#N3~!#N3T7>Q7?!+Lv&!&Hl%p+01gfYO!%b&'!'pa%Dj!+EX~!+EX~!+EXb!-tZ$f9!%ao1Ep!1fW&Af~O4!zf$e!#T`~!#T`~!#T`v!$Hya!#Jc$_!$HyGH_!$HySG!&J`%G!+EU'H`!#Ui+`!#^_~!#^_~!#^_VH`!$Hy8G>O3SHaeQHa!$Hy1!$GIB!$H58!sJ&gOBi3P3Eq!v^%PQ7Xg03h^fv!0Im~!0Im-!|@-!|X/!0ImG!0OWV!1#bp!'dc%Y!'dc,!2-~DQ1!1#S24x!#uU1^!+Iu$SfQO!w`$!'3u$9@!#8Q%R!sX&!|$%!{>~!{>9!'2jQ!zm+i3Q4J8!}V&!1Cy$!#:y$4i3R2Rx!s>$Ri3S2R!tx$3Si3T3Rbd!s3$T!sQ$9i3U3Rs!tn$3U!1Bq<M!0|\3!1y4-,2spQ3cp!0z$5!#9F'!1x|2!#Ua$fmO2!0|I+nO!3kE&r!s0+kO!3kO,wfo!$+A$!$3t%fjO1O!3kJ9o!$1y2!sM5!226$!#>X$!1zX%OO!3<Q%!3_[7f5O<O1!0|H$f{!#Fj'N!#Fj,3e!zU$!,@~$!#Fw$!#Ck$!/p+$5i3V2FtpB013Vi3W3pf!$pc$Wi3X3plz!s3$Xi3Y2pl!s2$Yi3Z6prefi!sO%Zi3[2!2U1$3[i3\4jk3!'jQ$\i3]4jk1!,@{$]i3^3jk!#_<$^i3_3jk!'jk$_i3`4jk4!$QQ$`i3a3pad!s3$a!3jp<i3b5K_padi3c6K_jk40i3d5K_jk8i3e!s/$3i3f!sB$12i3g!s0$37i3h4K_p1i3i8K_!u@%i3j4K_pli3k5K_plzi3l5K_pfxi3m4K_Ftn0113:0101<113b13c13d13e13f13g13h13i13j13k13l13mfH!2-B$f0O!/tf$!wH&i3n3HzR!uT$n!s9$3i3o3Haq!s9$o!s9$4i3p2H!x$$3pi3q2H!w2%qi3r2H!,D`$ri3s2Hi!s2$si3t4ALLW!s4$ti3u3Hrp!s3$ui3v2Hr!s2$vi3w4Hrz!,x4$wi3x3H!s3&xi3y2H!w;%!$v<$=i3z4Hlo!sa%zi3{3Hl!,2d${i3|4ZERO!s4$|i3}3RE!'GT$}i3~2LB!s2$~i402!tb%40i413BIG!s3$!v%%5i422!v$%42i432e!uy$43i442d!s2%4i452!v9%45i465roun!tt$46!sk$<!t8$E!s2$0i471!vS$47i481!sN%8i492!u\%49!sN$`i4:2!v=%4!$XW$Di4;1a!s7$;i4<2!u^%4<i4=4big!tN%=i4>3big!s3$>i4?2ws!s2$?i4@4jk1!t`$4@i4A1K!s1$Ai4B2fc!s2$Bi4C3x3!uq$4Ci4D3x3!{W$4Di4E3x2!tj$4Ei4F3x2!|#$4Fi4G3x1!s3%Gi4H3x1!|i$4Hi4I3x!t@&Ii4J3x1!y}$4Ji4K3x1!~<$4Ki4L3x1!}&$4Li4M3x!}D%4Mi4N3x1!t]%Ni4O3x1!t]%Oi4P2!'uK$4Pi4Q2!'ue$4Qi4R2!/|r$4Ri4S2!2`k$4SpB013:o").
Qed.

End FmtFp.
