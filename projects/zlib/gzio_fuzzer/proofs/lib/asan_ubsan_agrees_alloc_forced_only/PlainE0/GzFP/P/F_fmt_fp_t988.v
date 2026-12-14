(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/P/F_fmt_fp_t988.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 3 of its 372 lines of code are new or changed and 6 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/GzFP/P/F_fmt_fp_t988.v of this fuzz target, with its module paths changed; 8 of its 374 lines of code are new or changed and 6 lines of the source are left out. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_fmt_fp_t988 () := KReplay.lz_vm "#$oQI47Corelib4Init9Datatypes3nat00C!sE;7nat_indI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I45stdpp9bitvector;definitions2bv00K!tY+7Numbers7BinNums1N02!sD=8positive!sKI3!v0<6option00C!uj:5!uZ$7Prelude5bvmap!tAG1!tA<4list00I!uq=Z00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4GzFP3Lib3Mem7mem_inv!t/x5Image5psegs!u8yArr6u32arrC56Stdlib6ZArith6BinInt1Z3addC!z9@;bv_unsigned!z@>Z!yN45Logic2eq!|S>6lengthK!}:@2!sEA1!tF83and00!un<2le!sB>t!wVt4Spec6Prelim4znthC;!t0m7PlainE0!t8$1P<F_fmt_fp_lib4wval!w~@1!sD@2!v%y5FmtFp<!tv&stripK!#3}B1!|4x4Exec3evt!t+x6MState2MS!#3JxFrame3mkR!}{A7Z_to_bv!~f=mul!sC=sub!wdD2C9!uWm6Common8PropExec7seg_romC!~I76eq!#<w$!sB65False!#97-!sC-4True!#<F-!sB41!t?89!s{$_ind!xCx7ZBridge7zr_word!w^=pow!#<$<bool!#6y=4andb!t%=lt!sC>eqb!#4n};!~z$_factsA!#3$-_step!wX88!xq%_r!zC~c6v_addi!|xA9bv_!#;s&!#CXB1!sqAD!}k&_obligation_1!zk82eq01!wu<7add_0_r!#6=xStepD!#>_&_!u%'add!#DS@3Sem5alu64K!sN@5Instr5aluop01!#EOH4sext!xx~c8alu!xz%!vqw8StepFast;sf_evt!{]$!vDHinstr08K!vDItree02!sSO!wF<!#L[A:fetch_wordK!#4^@2!t0Z8is_ecall!#5f<prod00I!vfM0K!srA!zLCDecodeC:d!s-$_any!yE~ast8sf_congTK!vbY>!#QI&result01!z2N5!sRG;branch_cond06!#:8<negb!~HI6bv_ltu!vv~!vv-!#7UA6!#5M%!tZ~st<sf_!vd&pc!|ZB1!#@+~eBinr64!#P%'_lit!t>~ge6zr!t2$4!#;+%9micromega;ZifyClasses7rew_iff!#;S;6of_na!smC5mkrel!#?Q77iff_sym!t034Znat5Nat2Z7inj!tS$!sf2Peano2lt!sa>6inj_!sH@9is_nonneg!uZ<>pow_po!sND:pow!sJ&!ya=list02I!vN5:ZM!vY,!t#$!xa$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK5!sOK7!sOK2!uFN1!vfB1!sr66VarMap1t03!sD@!sbA!wh7!sD,!wZ75Tauto8GFormula08I!v/C7!sQ'0C!su;5eK!#NI4!u|-uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!zFF3Op2!wg8!sp2!xp>!ur$!uRG5!t5E4!u#I!spF7!sIE!umF5!y$<8B!uM&!sH6!|U-CZ!sT$Checker_sound!sXA=!sX0!sR6!{e&4find!#7q75proj1!s`+4Bool!s'$=negb_true!#9B@ltb_ge!t&=2!#988f_equal!x1I!tn7>!tn$f!#W+$!toCltK!vf@!#4o/3!#bv~!#bv-:wval_range!#is{;!#is$_read!#eF~!#eF0nth!uHyMem2wa!u?~!u?0>nth_error_!uI$!yZ5!#Ag-;!#BV%_re!#bC<6to_nat!#bc=ax!#BwDapp!sK68ZifyInst@!#Cg$_!t:%_eq!t=<8max_spec!#nw8or!#:G7!#>b74!#5x=3Pol!#8EG6!sJF3!#R~Y=ov!{m$_bytes!z^|3le4!#M<@:bv_extract!#n6=N!#ViL6BvBase@le!uR%_to!#dd$!uZ{4sx32C3!u[%7tactics<!#7z%_help!tI|@sext!v]'_le4!#]{~9b_addsext!#R1~!#R1$load_goal!#VqM6!sRHmsize03!u9~ast?sf_install!uA$!#\S@3Sem4core00K!sOJ!#d#I9bvmap_se!wy~Fast7sf_refl!#[;S1!#ZuLeqb!#ghD2w!#}y<6eqb!#8M>6modulo!#<>~!#<>-9sx32_zero!#:\59SatDivModCZ_mod!#TD%!#ToB7div_mo!#F\83no!#<Y=di!#=><=mod_pos_bou!#O3=:comparison!#dZ=!sL/2!zUx9LiaTuning9zify_don!$'c<7eqb_neq!xe~!xe0<!xe$nonzeroI!tC~!tC+pre4midK00C<!t=|=!t=+t988!$'T$4midw!z0=opp!t_~!t_76prov_RC!w<~!w<0K_p1!t;~!t;08K_prefix!uT~!uT4l!}vt!#~+'split5ffp_H!zu~!zu8finv!vd~!vd05K_pa!#Erx2FP4frm0!#;|D7reg_get!yQ~!yQ3F!#?xx4Step8rw_cellsI!t1w5Cells4cell00K!t0~!t0$1!t0~!t0%5!xd~!xd06K_jk40!|h~!|h3jk8!}~~!}~4lz!t<~!t<4fx!#5n~!#5n52Fp!zK~!zK%2!y4~!y453!{a~!{a512!t=~!t=537!t=~9F_fwritex5wfile!#Gd~!#Gd-2zb!#9-w!$Fv$5munch!|e~!|e73Wfp!uJ~5wmono!uJ~!uJ78hi!#<p$!uO~3stk!z5~5F_pad7got_ssp!t7~!t7%9ssp_gua!#c-u!$R~,8BIG_FUEL!#I-u<!#I-,H6ffp_H2!t5~!t5$8!t5$_eq!{F~!{F7;!#6j&os!#YI=lo!$J]~c5v_sub!$FlM!$SX~c7alu!t^L!#f/$:!#4D~!#4D6L!$O]$!zU~!zU%!$Ps0last!~3~p5CHR_f!#:T~!#:T6AZR".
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
  Proof.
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



  Hypothesis L_9a8 :
    forall m (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x24 x25 x26 x27 x28 x30 x31 : word) fc K
      (ws : list word) (big : list Z) (lo a r rp z zm e : Z),
    midw K m fc 0%Z ->
    u32arr psegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    length big = 128%nat -> (forall i, (lo <= i < zm)%Z -> znth big i = wval ws i) ->
    (forall i, (zm <= i)%Z -> znth big i = 0%Z) ->
    (0 <= lo <= a)%Z -> (lo <= r)%Z -> (a <= zm)%Z -> (0 <= z <= zm)%Z -> (zm <= 128)%Z -> (r < zm)%Z -> (r = 0 \/ r = 122)%Z -> rp = (bv_unsigned sp + -1056 + 4 * r)%Z ->
    (forall i, (0 <= znth big i < 1000000000)%Z) ->
    (-2^20 <= e < 2^20)%Z ->
    (a < z -> znth big (z - 1) <> 0)%Z -> (Z.lor t 32 <> CHR_f -> z <= a -> a = r)%Z ->
    ffp_H2 o0 w fl t (K_p1 K) (K_prefix K) (K_pl K) big a r z e = Some (o1, ret) ->
    evt psegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) (Z_to_bv 64 (4 * (z - r))) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 (K_p1 K)) x19 (Z_to_bv 64 (Z.lor t 32)) (Z_to_bv 64 e) (Z_to_bv 64 rp)
               (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) x24 x25 x26 x27 x28 (Z_to_bv 64 t) x30 x31)
          (K_Ft K) (Z_to_bv 64 0x28e6c) fc None m (seg_rom psegs)).


  Lemma L_strip2 : forall (k : nat) Q m (x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word) Ft fc
      (ws : list word) (big : list Z) (lo a r zc zm zS : Z),
    mem_inv psegs m ->
    u32arr psegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    (forall i, (lo <= i < zm)%Z -> znth big i = wval ws i) ->
    (0 <= lo <= a)%Z -> (a <= zm)%Z -> (0 <= zc <= zm)%Z -> (zm <= 128)%Z -> (0 <= r <= 122)%Z ->
    fmt_fp_strip k big a zc = Some zS ->
    (forall (x11' x12' x27' : word),
       (zS <= zc)%Z -> (a <= zc -> a <= zS)%Z -> (zc < a -> zS = zc)%Z ->
       evt psegs Q
         (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) (Z_to_bv 64 (4 * (zS - r))) x11' x12' x13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * zS)) x24 x25 x26 x27' x28 x29 x30 x31)
             Ft (Z_to_bv 64 0x28e6c) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) x10 (Z_to_bv 64 (4 * (zc - r))) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * zc)) x28 x29 x30 x31)
          Ft (Z_to_bv 64 0x28e50) fc None m (seg_rom psegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_fmt_fp_t988 ()) [] "#+c7p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000OQ!s-$10S11p-0pB1000g0027S12g002ZS13g0038S14Q!s%1g003]S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g004BS1=Q12Q13Q17!s\%>O1!tB%S1?Q1<!s%hg004dQ!u,$5PS1@!t|$!tt&AO1S1BQ1<O2S1C!t['!t{$DO1S1Eg0065S1FQ1<O1S1GQ1Fg006US1HO1Q1H!s%2g0073g008TS1IfRO2S1Jg00:5Q1IfSg00;US1Kg00<2S1LQ1;p,2spO2S1Mg00<\S1N!vt2Q1@Q18O1!s$/S1OO2S1Pf8O4S1Qg00=:S1R!x&%=TS1SQ1<f9O2g00>4S1TQ!s%~!s%~!s%~!s%~!s%3g00>SS1U!x$%VO1S1WO1S1XO1S1YO1S1Z!xM1!s$~!s$~!s$SS1[O3S1\!|D%?2S1]g00?MS1^f9f0!z{$?iS1_f0f5O2O2Q1R!sR%@ES1`f;f1!sJ$AgS1af<f1O2O3!#3C$i201ipB1120S1bQ1]Q1^g00CTS1cf9O2Q!t1$8O2O2S1d!s4%6O2S1e!sR%Q1cf8!sM%8f7!sM%f!s4$g00D2S1g!}O$:O1S1hO1S1iO2S1j!sc,;!sc%;Q!sP&@!s+'!s%%5!ux'k!v',l!t5%m!u\$=Q1HO1g00DPS1nf]f?f=f;O4g00F9S1oQ1Hf9O2S1pO3!#5A,^f=f?!tI%Bf@!s/%Cf?O2!v5%Q1_fAfC!vh'f@fB!vP'g00F[S1qQ1Ifcg00H9S1rg00IXS1sfag00K7S1tQ1;Q1PO2S1up,2gpp,2tpf`f_f^p,2spQ!sI&KQ1Pg00K]S1v!uz$6O1S1wfDO2!u]%x!sP'vQ1wg00L:S1yf@fC!sG%f5f4f[fZfYfXfWfVfUfTfSfR!t-/!sb%f@!sy'zfPfOfNf3fMfLfKfJOOfI!sW'g!#6K,@!s/1!w_/!#6r'AO1S1{O1S1|!zt3}!s,%~O1S20!s=+21O2S22fHg00LWS23!#9#$24fbg00M9S25Q1IO1O7!w9'!s+/i214x27'!zr$1i224x12!s4%2i234x11!s4%3S26Q!wm%^Q1rQ1sf\Q!wS0!vT$!wS4!vK&?!vI$27O2S28fX!wK/Q1yf=f>!wF&!w:-fQ!vw&!vu&!vs,!t#-=!s^&HfGfFfEOOfD!wA44!{q-!vc%29O1S2:!vc,;O2S2<fCQ24f]Q!vQ@!s+Si242zS!vc$4i252zm!s2$5i262zc!s2$6i271r!s1$7i281a!s1$8i292lo!s2$9i2:3big!s3$:i2;2ws!s2$;i2<2f!sm%<i2=2Ft!s2$=i2>3x31!s3$>i2?3x30!s3$?i2@3x29!s3$@i2A3x28!s3$Ai2B3x26!s3$Bi2C3x25!s3$Ci2D3x24!s3$Di2E3x23!s3$Ei2F3x22!s3$Fi2G3x2!tC%Gi2H3x2!tC%Hi2I3x1!tC%Ii2J3x1!tC%Ji2K3x17!s3$Ki2L3x1!tP%Li2M3x1!tP%Mi2N3x1!tP%Ni2O3x1!tP%Oi2P3x1!tP%Pi2Q3x1!tC%Qi2R2x!t$%Ri2S2x!t#%Si2T2x!s~%Ti2U2x!u$%Ui2V1!wd%Vi2W1Q!s1$WS2=i2X1kpB012XQ!#Ev,Q!#DZlQ1CQ1EQ1GQ1FQ!#Ci8Q1JQ1QQ1\Q1bQ1dQ1eQ1fQ1jQ!#7b/Q1nQ1U!#7^&Q1pO3Q26g00N]S2>!sL2Af?f=O4!s<,=Q1Hp-0f0g00O9S2?g00OVS2@i2Y1on10112Y000210!s#$i2Z1e!v7$Zg00P2S2AQ!#8t$;O2f1O6Q!si$PN!#3B%_!#3B%]!#3B0\f[fZ!#3B%zfY!~}3>!#3F$O2!#7;0!#3#2!~}6!#3]&I!#3#$OOfEQ2<fDQ24f^!~F/f0O2i2[1HpB212[i2\4CONT!uQ$\i2]2HS!s2$]i2^2Hr!s2$^i2_3Hzm!s3$_i2`3Hzc!s3$`i2a2Ha!s2$ai2b3Hlo!s3$bi2c3REL!s3$ci2d2LW!s2$di2e3BIG!s3$ei2f2MI!s2$f!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$!tX%H!s+$!tX%J!s+$K!s+$!u7%M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!vU%!vg%U!s+$V!s+$WQ10Q2=!|]~!|]mTf^O1!|a6Pm!#M\$1!#B_'Q1MO2Q1_Q1Mg00RRS2B!#:#&!#O_$2C!s6$:O1S2DO2S2E!#;`$FeQ2FQ!}W2TfaO1fBf@f>!}[/!tk+f0!|{&=!#EY$012Yf2g00RoS2G!#CT,SOS2Hg00SmS2I!su$2g00TJS2JQ1`fB!|s$!tg$5O1O2S2KO2Q1cO2O2Q1nfafBf@Q2KO4!t>&>O2n0!~a&20000S2Lg00Tg!sQ%f>O4O6!vd/2L!s`&<O2O3g00V`S2M!#S&$W>S2NQ28g00XaS2OQ13!#=J,!vU&PO1S2QO1S2Rg00YIS2SQ2RQ1cg00YlS2T!s4%O2O3S2UO2S2VO2S2W!xz$RQ1<f0Q1zO3i2g1b!vH$gS2XQ!tR$!#3>+27Q2V!ul$!sB&HQ27!yB$R!sN+f0O2S2Y!st&h1z!st$hg00Z_S2ZQ1<Q28!#Fi%<Q28Q28O3e!t+&1c!w@$[9S2[Q27O1O6!#4d,LQ1;!sc%!tT%g00[ZS2\!tf+6!s|'W!s|%g00]IS2]g00^1S2^!vd%^]S2_!v-$;Q2UO3S2`O3S2ag00_HS2b!tc$R!sA$!sx,aQ28Q1<e!wd$`mS2cQ1IfaQ1sf_!#7S0^f]f\!#Co:B!#G<%2df[!#7m2@fA!sB%eO2S2f!#H44!#7w-Q1z!#C{$fHOOfGQ2<fFQ24f`!#7\&Q2SQ1D!zs$!#Gy1!#H&4@!#D60@Q!yf%gO1S2hO1S2i!#H;12j!s71O1S2kQ2TQ1DQ2k!y|%lg00bWS2mQ2^!t[$B!t[-AO1S2n!s_%o!s_$!sD$!s~$2O3!sV,!tN%p!sI&2p!t&%qQ2UO4S2r!vY$rg00cCS2s!wp$!s+?g00d0!#Ix%t!}%$<fHO2Q2t!}r&<fWO2S2u!s8/\O2S2v!sm'!s]&Q1z!s^&S2w!sQ'!xt$O2S2x!tI1!t9'S!sY+y!sl&2fO2Q2wO4!t<+_O2S2z!u77!sl'U!sl+{!sl'dO2S2|!sO3M!sO+}!t,+^O2S2~!t#9Q!sV'3!#67$<fYO2S31!sN3J!sN+2O4S33!u4$24!wA=!s_'V!s_+!vO,spO2S35!sQ3N!sQ+6!v|-t!sS$7!t+9R!sY+8!s8&ZO2S39!sN3K!sN&O4S3:!t''Q1uO2S3;!u5?T!t/+<!s8&[O2S3=!sN3L!sN+>!w>+]O2S3?!s~9P!sV+@!s8&XO2S3A!sN3I!sN+BO4!s$%fG!#SP5!#Nx+O2S3C!~w2O7Q2ZQ1=Q1EO1S3D!t'$EQ2lO2S3E!#7@$3Dg00d]S3FQ1IQ2<O2Q3EO3dQ2ZQ2Gg00e_S3GO2S3HQ1R!s9%f?S3IQ2lO1Q3G!sR&1=g00g?S3Jg00g_S3KQ1HO2S3LO1S3MQ1oQ3Lg00hKS3NQ!sD$Q!~3$O4O2S3O!t\&Mg00hkS3P!t,&OO3dg00i\S3Q!x&$<g00kCS3RQ11Q1r!zH=!s+$3BQ3A!vh&SQ!w\,!w-'0O2S3T!sG&UO4Q!~-+!xg'!#7a2A!#8#'3VO2S3W!sy2!#8X5A!sW'X!xD+YO4S3Z!yI+`O2S3[!u014!sv<!#Z@%S3\O2Q!|C$2zQ3:O4S3]!}UD!#5G%S3^Q!}A5O!to+_O4Q!}4,yQ3=Q3>O4S3`O4S3aQ!|M3{Q2vQ2}O4Q2~Q!#3-$S3bO4fHQ3CfGQ24fa!#K+,2i2i1tpB012iQ2]Q2^Q1zQ2`O3Q1zf0O5!#?v%2NQ2fQ2!w0$cQ!#@P,3V!#Cm%gS3d!#@K3e!#@K&!sB&HQ2e!#@K+2Y!se,hQ!#@7%f!#@7+fQ2f!#@7&eQ1cO2Q2[Q2e!#@27fO!#@2&Q2\!tH+!#?3&3c!sr&!uZ%2f!uZ$S3eQ2b!s4$!#?c13eQ2f!#?c$Q!#?^$b!x;<!{7%3Y!zt%!yd$3[Q3]O4S3fQ24Q!wF;!#>nB4!#>k64Q!#=[$!#>H/3g!s95h!#>[%3hO2O3S3iQ!#>V2{O1S3j!#>I+!sl$!#>I0nO1S3!#?M$BQ3k!sD%UO4S3l!#>F$!uz'f!{U,!zT83W!zT2O4S3mfH!#^Y6@Q29O1S3!u^+S3oO2S3p!z~4Q2ZQ!#6M'3iO2S3q!#6M&Q!#6H$3CO2Q3qO3dQ!#68&Q3IQ3i!#63-!#5n&Q!#5i'!uV$!#5i$r!#5i&Q3P!s^&r!su$!#5_%Q!#5ZJ2Q31!~5$Q!#>M+tQ2|!~I&s!#5M-!#?O'!#5M1B!#3|&O2S3tQ3s!#@V,aO2S3u!tB1^!sm'xO2Q!#3T$[Q3`!wF%v!#4RA!#7Y'wQ35Q3@!#4:-3<!#3p&O4S3x!xa334Q3T!#5k/O4O4fIQ3pfHQ24fb!#44-!#4//3V!#4/$3V!#4/$!}5&!yD$!xr4!|R:4!|a7@!s%1!z'+!#H9'S3y!|V3!s$3S3z!|f'z!|f%{g00lKS3|g00m7!#HE06O1S3}O1!|r-y!|r'q!sQ$3Q2gO1S3~!sY$|O1S40Q2TQ3~Q40!t/$41O4S42!|}&!u|$2G!#<n$miS43g00nGS44Q1;Q3\Q3XO3O1S45Q22!#@75!|c-46O2S47!#S=148!|tB{O2S49!|t3pO2Q49!|t4{!|tA!uM$!|t$4:!|t0{O1Q4:!#?Z$o4S4;Q!|v5!z}/!z?9t!z?6f0!z>6i2j1y!zC$j!v{%Q45g010[S4<!vv$pQ2_Q3~Q1;Q41O3O3Q!s?+!w&&wO2S4=O3!vm-101Q48g011@S4>Q45Q3oQ21Q46Q1w!xP$1Q2ZQ1HQ21O2S4?!s4&46O2O9O4Q45Q2G!#D/$f0O2S4@!vy&43Q!x_%1xQ2dO3O1f0O3!u1$!sF2!#@C3FO2O2S4AO2S4BQ1x!sc+!#d=$f!#4vD2}!~X$tO4Q!#3t+!#BT<!#\=$4CO2S4D!#@f&4E!#Cj/w!#5C8E!t|%!sg%FQ4E!#5C,dO2S4G!tm7tQ39!t4&H!td<G!s{%I!#@+$8!s}+cO2S4J!yZ,2~Q3_!yR%!#6'B=!tC&KQ35Q2y!#6'/^!zC$@!sm$!#L`:!#8k%S4LQ4FQ30!tb+bO2S4M!sO'{Q3?!{>$!{8&L!zp%f1Q22Q!~,3fKQ24fe!#g~-i2k3KazpB112kf1!yH34DQ3\!#3I$Ng012kS4OO3Q2>Q1H!#BJ%4BO2S4P!#CO%!sc%2If0!sE'DO2S4QO2O1S4RQ4O!#Ci&f0Q4Ag013KS4S!s1%5;S4T!s1%6_S4UQ1RQ10Q!$1+$IO2S4VQ1[O3!s>$Hg017FS4WQ4VO1S4XQ1iO3S4Yg017fS4Z!sa$!#E4$0O1Q4W!s]%O1!s?$0g018K!s9%Q4Wf1!sI$f0O1!t-&0f!{p$g018h!s1$!#cI&ji2l1x!s1$lS4[Q4VQ4X!}c'XO2Q1[Q1i!s7&1iO2S4\O<f?O4Q4YQ4Ug019KS4]!uN$>p,5junk!~/$^!$/kU!s%~!s%~!s%~!s%a[O1!s$~!s$~!s$kS4_!#m8$4WQ4^O1S4`!#>q&hO1S4aO1S4bO2S4cQ!|r+4]!|m$_g019cS4dQ4^Q4`!{z'`O2Q4_Q4b!s7'bO2O<p,4J256O4S4eQ4cg01:ES4f!{|$Hp,2o1O2S4gO1S4h!#n{%4WQ4gO!s>$iQ!sQ/!|L$jO1S4k!sQ-j!sQ%l!sQ'<fMO2S4mO1!sK-mO1O2Q4f!uc&n!sA'`O2S4og01:jS4pQ!#o~%!#DZ$kO1S4qO1S4rO1S4sO2S4tQ1_Q1cQ2CO2S4u!sm's!#p}%cQ2BQ2C!s7$S4v!$3@&!s+%S4w!sV&!sd%xQ2@g01;RS4y!s[%f1O3pB0!sX$012aS4zQ!sM$!t6'!sx/!sF${Q!u+,9O1S4|O2S4}Q!ti,|!ti3!sH$~O2S5!$+O/S51!t:&!t\&|!t\452!t\1!sk$3!t_054!t_&40O2S55!tW-0!tW3!sH$6!vB257!tT10!tT58!tT0!sh0!sF$9!tQ&2DO2S5:!tQ,2D!tQ,E!tF3;!tF02D!tF5<!tF0!sh0!sF$=!wR,!yM$5>O2S5?!tN,5>!uy2!sH%@!tY3A!tY05>!tY5B!uy1@!tY3CQ!#yY,g01<6S5Dg01<VS5Eg01=BS5Fg01=nS5G!sI%>WS5!sT&?@!s_$wO2S5Ig01?iS5J!s9$ZO2O3Q!sY$Q!sT$Q5IQ!sB&YO2O3S5K!sE'!s<%TQ1U!}W$5L!s9'UO2S5MO3S5NO3O3g01@RS5OO2Q5DQ5EQ5F!t0:XO2S5PO3S5Q!sH:WO2S5RO3S5S!tU1VO2S5TQ!tE%UO3O3Q5OO2g01A>S5VQ5EO!#IY$1F!s2$g01A^S5W!si$W!v5%B<S5X!#{8$2Q!sA2ZS5YQ1Hf4O2S5Zf4Q!sP&O4S5[!s51\O4f1!sf/!s+'!sg$3O2S5]!sX1^!s5/!s2/O4S5_g01C8S5`!#|T%1CVS5ag01D:S5b!s;'DeS5cg01EDS5dQ5dg01EdS5eg01FDS5fQ!sQ&Q5cQ!sG$Q!sB%hS5g!uY%GSS5h!vj$4Q3}O1S5iO2S5jg01H6S5kg01H]S5lQ!#AE&5mO4g01I@S5nO7Q23Q5dO1Q5a!t:7Q!tQ9Q!tL$Q!tG+!#~W%5oQ5kQ5jO4Q!t&Fg01I`S5p!tFV!uD%cO2S5q!tA$!tW%@!$Sw$2S5r!tQ&S5s!sqBr!sf$o!sV&!v/c!tg%!$>Z1!s%C2Q!#>UC5tO2Q!x;$JDS5u!wC-5O2S5v!tH=!#YS&5i!s}7wO2O3!wuI!upBvg01JgS5xg01KNS5y!v-,2CO2S5zQ13Q4r!~-$!t?3!xrWq!v-%L1S5{!s7$!s+%!v%+OO2S5|O3S5}g01LTS5~!wi-wO2S60Q5oO3S61O3S62!td'!tE@62Q5xQ!uT&zQ1;!uD+O7O8O8S63O8O8O8g01M7!so,eO2S64g01MYf0f2!#VG$Q4!#rA%2Gg01NKf0f2O2Q4!#r?$1O!$,3$cf!vQ$S65i2m4__ffpB212mi2n8__varmap!s8$ni2o5__wit!s5$oi2p4__x1pB012pi2q4__x!#`n$qi2r4__x!#Mj$ri2s4__x!$8V$s!tD$!s%+^f3Q1iO2Q1^f2f4O2!$Ov+!s3$^f4f3O2!s1$Q5tQ1yf3Q!yo$2Q1_f4Q4v!sZ-Q1KQ1Kf5!wf$!#UV%6O2S6!s'$7!#<w$67Q!$4h$!#<n-!s+812p!s+$q!s+$!$Fc$sf0fTfXfWQ1MfKfMfNp,3GLOp,4SPHIO9i2t7__arith!vG$ti2u8__sat257!s8$ui2v!s8'8!s8$vi2w!s8'9!s8$wi2x!s8&60!s8$xi2y!s8'1!s8$yi2z!s8'2!s8$zi2{!s8'3!s8${i2|!s8'4!s8$|i2}!s8'5!s8$}i2~!s8'6!s8$~i305cstr!s}$30i31!s5$!tF$31i32!s5$!tg$32i334cstr!s4$3i342J!s@%4i353LW!s3%5O2O2S68!#q0$!#VJ&Q4A!#VK%1xO2O2O1S69Q!#W/,4Q!y>$!sX-!#Z{-H!s{%:f0!sa%;!#W'1CQ4S!s+$T!s+$!#Vt0JO2S6<!#Vt,Q4WQ6<O1S6=!#Vo$6>Q!#Vj>4[Q6<Q6=!#Lj%6=!#Uw'4\O<f@O4Q6>Q4eQ4cQ4hQ4iQ4kQ!#Kz-NO2S6?!#Kz-6?O1S6@O2Q4nQ4oQ4tQ4wQ4zQ4{Q4}Q51Q52Q54Q55Q57Q58Q59Q5:Q5;Q5<Q5=Q5?Q5AQ5BQ!#D<-!#B@2QQ5U!#AB%!sB4!#CP'SQ!#C0$!sM&!#Ad4!#@P/!wM$A!#@q+!#Ai%3!#@{0]f3!#@b,!s2-O4O4Q!#@\%!#>k^@Q3}O1O2S6BQ5kQ5m!#9tJ!#8rZ!#=s+!sSBoQ5kQ6B!#>H4!#7y$Q64Q!}E&m!s+$n!s+$!$HH$p!#6T$!#6L$Q!#6;-2!#6;%!#62&2!#6H&3O2S6C!#65-2!#65,3!#6574!#:u$6D!|k&!}h&E!#65%E!#65D!#6/1f0fUfVQ1MfLfM!#5}0!#5`$!#9A$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB213!#3b$!#4F$!#4[$3!s+$4p!#3z,F!#3z2IQ4C!#37$GQ4OO3g01OVS6!#3n06:Q4AO2S6IO1S6J!#4C$!sG%!#441!#h&$4IO2S6KQ3G!$Yq&!sT&6I!s:$S6L!t-,6KO1S6M!#4]%1000g01P1Q6IO1f0O4Q6L!xT']!tC+!#c1$S6N!sv$Q1^f1!}/%O!#PS%6PQ1^f0f!{h$Q!s^,2!s8%R!tV&S!tm&6SQ6C!tL,RS6T!t1%f1n20!#h,&12!s-%!#Q>$j!#dK$!tk&6P!xX$j!s+$lf0!v50J!wD%UQ6:f1O3S6VQ1^Q6:Q6UO2Q2>!tk&Kf!vW$W!#o;%!$HE'!$I{'Q2Hf0Q!$Ie$NQ1yfJQ!$Ie+6XO!$Ie-mfNfLQ6X!$Ie'JO2S6Y!#jJ0!sA&HO2S6Z!$-T'6[f:Q3Gg01Q2S6\!x''W!w3+JfL!$g<+^fIfKO2!w&,L!t9%]!xn/6T!uT%!#9p+6?!#9f-6@!#9^%^!#9^C?Q6@!#9^&@!#9^0DO4S6_Q6^!#9a>RO2S6`O1S6a!#9d,!s7$bO2S6c!#9g~L!#Tb,M!#9K5!#9I1!#9?$]O4S6d!#8d`!#I2-!#O+'!yO&eQ5|O3S6fQ!#I2$60Q5vO3S6gO3S6hQ5k!s`&6fQ!#I;$i!#9D3!#K{@!#8n/S6j!#85Z!#7F%2!#7F%k!|n&!~j$lO2S6mQ1KQ!s>+!uT$nO2S6oO2Q!~{'!#7E6Q1Mf\fZfAO!#DJ$!#76~!#76$!$Sb2!~C/Q3G!~D&MQ1yfI!~D/p!~D&S6q!~G%lfMfKQ6pO4S6r!~/&IO2S6s!~J8GO2S6tO3g01QMS6u!$W8+H!$ax0Q1Hf0f0fK!$ag/12h!#5V%ZQ6YQ6Zf0!u?&HfJfH!~/'!~L$!#F8%f!#7g$!$Zs'^f3fP!#=5$SfQO2S6vQ1^fTf5!$sq-RfTO!$sq&6fS!#9@+qQ1Ift!$ba%r!$R40qfpfo!$R4:UO!#|E$6w!#|c26fTO!$s@+lfkfjfifhfgfffefdfc!st066!sm%xfaf`f_f3!$SS$f[OOfZQ22fYQ24fs!$n?C1!$k&%!$ik$!$#t&o!$5lE!#{l&eO2S6y!$#~$!s8%jO2S6!$NV'!$$0<N!u9%{O2S6|!$$0&6}O4S6~Q!$P#43!$BX%70!$$D8NfO!sw$71O2S7!s0$3Q6}!$$J,mO2S7!$#37tQ4J!t+&5!t~<P!t,%!w@%77Q4!$]]&<flO2S78!sz32z!sz&9!sM&gO2S7:Q3wO4S7;O4S7<O4S7=!$$qA4G!sn&>!$EJ/!$+<%S7?O4S7@Q!$OT43[!sH&!$jj$<fhO2S7BQ4LO4S7C!$%K=4M!s`&DQ73Q4H!u`+kO2S7E!u`4~!sU&F!sM&fO2S7GQ3^O4S7HO4S7IO4O4S7JfUQ22fTQ24fn!z]212\!~4$4Q!}_/OfO!}_%R!}h$6v!}V,QfS!}V+RfR!}V2s!}V&q!}V1pfofn!}V;!}:&!yr3RfS!}S-!}Q4fb!sq6R!~I&7K!%#E$f3!}X%fZOOfYQ22fXQ24fr!}ZSf0!tl3M!|Y%O2S7Lfg!tY6M!sC%MO2S7N!#A5,`!#A5/b!#A5$7O!#A5C`Q6!#yY&6b!#A50HO4Q7O!#A2>VO2S7P!#Sm-7P!#xi$!#A%f!#@T%!#@R+YQ1Hf!~q$Q!#@L+!#>hEv!#?E&!#>c?S7!vZ$1^f0f0O!wh%pS7Sf0f^O!#[_$!#=]~B2135!|3%M!#FW-!w0%SO2S7T!#YI17TO1S7U!xZ&V!xZC7TQ7U!xZ&7U!xZ1IO4S7WQ7V!x]?WO2S7XO1S7Y!x`-XO!wY$Z!#Ffk!xf4!#F:,!#q}'7[!#F?B6j!#Ua+!#DPIS7\!tR&6Q!#Cf7S7]f0f_fafAO!#a>$!y%~!y%%!#zI$Q1_fMfOO2Q!wl;7YQ!wJk!wG3!|}Mg01QjS7^!}&M_!zn'H!},$3!},'`f0f_!},~!},0!w&%O!$|3$\fJf0f?O!$|;$[f0!tT&[!s+$]!s+$k!s8-k!s+1012kQ!#W5%!#VN%!#eG%!$=E-!#V0$!sT$!$='$Q!#f?,69!s^0!#f#,6;!s^2CQ!#Y{,6G!s^%!#Yf'6J!#Sj%!s4%K!#Xd,!s:'I!s:$S7a!s7'M!#Sn,g01RQ!#Y1+7a!|+&!#Y1'6N!#Z\%_!#XY$!s]%S7bQ1_!#X@$!sO'!$?l$S7c!tM&7cQ1_f3f!#^6'g01S3S7d!#XwCVi361npB0136!t^&7b!yM$VpB1136Q6VQ1_Q6UQ6:!#X^'6WQ6[f:Q4OQ!#W%-!u4'LfJ!#JL-!#V[$!sL&]!vU/7d!sC&!#Uo:6aQ!#UJug01SSS7eQ5L!#UU,MQ5L!#UJ%!#UL7!#U<a6hQ5xQ!#TLUx!#TL,7f!#TLY_Q6mQ6oO2!yb%!#dO-!#Sv7Zf\!#Sv~!#SvN4OQ6qO2Q6rQ!#S=3!#S3%T?fOQ!#_J$!#gS'a!s9&S7g!ul$Q7g!$#|S!s%>4aO1!s$SS7hO2O2g01V2Q1IfkQ1PfPQ1yfK!#VD,7ig01WWS7jfPQ7iO2S7kg01YD!#F9-!s?$O2O1S7lfGg01Z`!sT$!#@y2PO2S7m!#@y2mO1S7n!#@y%o!#@yCmQ7n!#@y&nO2S7p!#@|-FO4S7qQ7o!#@|>TO2S7rO1S7s!#@|,r!ug%t!~@o!#`g'7eQ5R!~>1!s/%R!s/'T!~P$S7u!#`{'S7v!#a$8_!#`plo!#``$7w!#``,j!tP%x!sJ&7wQ6g!$,kL!#ru9!$1mHj!$1m5!#sWE!$0N$!$0C-!z|&xO3S7y!#4_'z!#s>P!s+$!$&\1_!#b8%1!#b8$7{!#N|%3O2S7|O2Q1KQ7{Q6l!#QX$!#sl&3!#R|$3f4!s>%!~u%yf2!t|/}!#s03!$&,:^f_!#bg$CfUO!$#g$!#5o~B2135S7~g01\WQ4]g01]BS80Q7iO1S81Q7mO2!$Kw$]bS82Q1c!#33$83!}[$!$LI4Q4dQ81Q83g01^?!vx$!~S%HQ80Q1Hf!#>P$l!sT$HQ!sy$!#Nz$012lg01^dQ7iQ7!$Uo&7iO2O<!~|&7pO<Q!~d;7sQ!~B'g01_Q!wO&Q!wO-84O2g01`3S85!x1$_Q1cQ84!#Wm&!t]%!s7$S86Q84O3!xZ+84!$vK$!sO&6Q1cO!$0\$!s[%1yfR!t9/7O2!v6$!#3t\p-0!s%%Q!#3}4!#3w+PQ!$EW&`M!s-%a!#BB$N!tY&Q5RO3S88!#n,0!sl9Q88!#4e,NO3!$%+G!s+/!$${%4Q5^O4f2!$$q,1!sO;[O4S89!$Bu0!#5_Ag01aW!#4UMg01b;S8:!sB7f6O6!#AVC7^Q!$=c/@Q1{!xV%;Q7x!$9Q,!#5~:!tJ:7O6S8<!tMHq!$:]+!$>@ao!sv$!$+>K!$,BE|O2S8=!$,=f!vF:8O6S8>!tZA8;Q5kQ8=!#9a47f!$>%$!#8rTi374__p1pB0137i384__p2!s4$8i394__p3!s4$9!}d985Q1]f4!#3<$f0!$<b$!#3+,?!#3h%f5!sI,cO3S8@!#9E$!s:$2Q1i!#|e$4!$-b&f9Q1^f6!%hg&_f4!#pJ+!#cM9!#9g5pB1137!s+$8!s+$9f0!#:v%^!#:k%yf^!t~/A!#5[%!#67$AO2f^f!#8H$SQ!$lw%8BO1S8Cf;f<fBfTfUO;p!#:f+!#:`Si3:!$<?&7pB213:i3;4z!$>?%3;i3<4H!s4'<p!#J#H4Q7~Q!%/b$7lO2O;!#J7&FQ1>O1S8DO1S8Eg01b_S8F!#Gm$7lQ1!$&'%8Dg01cdS8GQ7kO!$z:%!%1j&!#g$4LO2O2S8HO2S8IQ2OQ2RQ!%L#%!%g?1!s%$4rO1S8JO1S8K!#IL'8LO1S8MQ!%LQ$8MO2O3S8NO2S8OO2S8PQ1<!u<'<O1S8QQ1=Q8DQ8QQ!u8%mf0!u7+1<Q2_Q1DQ1;g01eAS8R!s1&jS8SQ1Dg01fHS8Tf0O1O4O3S8UO2S8VQ24i3=2bs!#xb$l00021113=!#yU%<g01gHS8WQ7jfRQ1yfM!yV,O2S8XO1S8YO2S8!$,E+8[!%4s28HQ8!#S%$8[Q2>Q8E!u;&l!v}5Q1yfL!zc/\!t8%]O2S8^!ui%8EQ1RQ8Ef0!v''!sn,7MQ1N!%#]$8_!sa%`!s\$S8a!tq&Yg01hfS8bQ10!tZ/8^O3!tg58HQ8_O2S8!{u$dO3Q1XQ1XQ8b!uZ$0Q8E!#Yl%8e!sd'O2S8fQ8fQ8^Q8!%?:$<Q8e!#Wi%8fO2!se$H!vD+O1S8gQ8gQ8]Q8c!$pU&<!sW'gO2S8h!#Ng2QO2S8i!#Ng18iO1S8j!#Ng$8k!#NgB8iQ8j!t>&8jO!#hb/GO4Q8k!#Na>!y\$l!#n>-8l!#n>l1!#d85[!#d8I!#MN$}!#MF,!#>/$oQ7xO3S8mO3O3Q7^!$/0&2!#K\%!xY%n!#M_+!#i+F8o!#8r&!#o$$KQ1Kf0!#KA$8p!{>,1!{>/q!#8;$K!yz$pQ6nO2!tL$!#eY&!#8/$S8rf0f]Q1MO!$L8$!#YP~!#YP$8O8!y#$0Q1XO2O8!#5y$Q8GQ7jfQQ8\O2S8s!u;%t!$+]&8EQ8t!|X,d!}%$!#dq$8E!sh,!#37$uO2!}z'!#5-+f0Q8VQ24!#49:Q!#44$SQ1yfN!#44-!tX%v!~;'!#4'%8Y!#6A%8QQ3TQ!sF+gQ2ZQ8QQ8Z!#=$$!s1$Q8ZO3e!#6C'Q8R!s+$SQ1DQ8TQ8u!#65&wg01iC!u=$!un&Q!tl'wO2!sm&8af0!#OU%[!#57,L!sz$IO2!#5c&2\!#5p'6!v'2!vh,P!#5I%!v9C!wX'xO3e!%0h%8IQ!%[y'8NO3S8yO3S8zg01jm!sD$R!s>$!tL'g01lS!tE&zQ1X!tY$UpB013=S8{O5S8|Q!t/%!vW&|Q8xQ8Q!%Ci+n!$&Z<!s+%{!$&`&!$$k%iO2S8}!$%4+!uF%7!%SO'8~!%/L-!$&[&Q7LO2S90Q8~!#>>$!$+^07!%6h$!$,O6!$-V$9!#:]$92!$&m$7EQ7HO4O4S93!$+n875Q35Q4KO4S94Q37Q7;!$'x470Q90Q4LO4Q6!%XZ1tQ3?!uG%95Q6yQ3!%CE$96O4O4fTQ47fSQ24fm!%='D!s%/!%=7=!s2$8L!#b$,97O1S9!&7c299O!#bQ29:!%=6%9:O2O3S9;g01n>g01njQ4O!%FZ,QO1S9<!%=1+!ss$!sY$=!sL&!%^f-97!sD'>Q8NO5S9?!%G$/!wC59!%2_,79Q8ZQ3w!%2_&!vZ+!xS&!#e~1~O1S9@!uL+2S9A!w%2O7S9BQ!%=/-9;O2S9!&-Q%!%=/'47O2Q9C!%=/29;!%=/@!uS$O4O2S9DO!%=/,!s^$9D!$bJ$oVQ1I!t_'fm!}o&7NQ8y!#?O$8{!#4x%3RQ3Jg021DS9EQ1?O2Q3NQ!s1$g021mg022V!w/$<Q9=f0Q7JO5fU!sx&47Q4=O3fTQ24O5fnO4!#ZC&!%>Q%9BO2S9Ff0g023FQ9FO1O;!#G++7NQ8OO2S9GQ1!%kB,!|m'6{!#:Y$2S9H!#D6'9I!#D627M!#5Q&9I!#AK&`!#M/%<Q8`Q8`O3e!#612!~k$!#61+!sk'!%Pv&9G!s]&!%Fy$!vZ&S9JQ2bQ7N!#5;01<Q9JQ8`!%QN/o!yx'!$8K3!$7p-7AQ8v!~<$!z>%7IO4S9KO4fUQ9A!$6D1!%i>H!}x1!}Q5L!}Q5M!}Q'!#JQ$9N!%QI/!%hA'1gQ!sd$2O3Q!||%4S9O!||0!s+/!$={-70Q73!#4f+!#6G$9!%h>&!#6m$4Q7<!%=d$!uw&!}:3@Q!}21P!$9\3!}/1NO2S9Q!}/29AO2Q9Q!}/4N!}/BO!}/+R!}/0NO1Q9R!%Q-W^Q7!#:U%!$<_+tQ9!%ei'9S!v_-!#9t1!#D+&O!$@D%9TO2S9UO2S9VQ3U!$AK,nO2S9W!z@1>!#:i;QO!%C_%Q7?!w[&CO4S9X!%BFC!$DR%S9YQ35Q95!%BF-7!#BM0T!u0$!#BM0S9ZO!#<$$!#;J55Q9V!$Bm$78Q7;!v<%[O4fVQ9PfUQ24fo!%Qn;6|!#5O$9H!%^w07!~_%S9\Q!#4,69T!#4,']!#4,+^!#4,31!#4,'^!#4,%!sB0!si&_!#4@'9_Q9_!#4@62!#4@01!#4@1\!s]&!#4@%2!#4@%`Q2bQ72!#4@4`Q9_!#4@/p!w~6!yy29V!x>,!y829!uB'!#A{&9a!wq$9WQ!y3'!wX;!#4fN!#?r4!s+'!#?]0b!#4t4c!s95d!#5/&d!#5/$e!#5//!%_#'1gQ!sd$!%_J+!%_e-!t:$2O3!#5G%f!#5G;!}f89]O2Q!vJ9S9gfV!#?P5!&BR,9hO2S9i!{I4!#5?0eO2S9j!#5?2PO2Q9j!#5?3e!#5?Af!#5?'k!#5?/eO1Q9k!#5?WwQ7:!#5?%!#Gz'tQ77!#5?'l!vW-5Q3T!zD<76!zD3m!#5A,oO2S9!#JL09Y!si&7KO2!#4D$!#5c'70Q8}!#3y%S9o!#58C!#7T%S9pQ35Q7F!#58/D!#58/UQ1yfP!#582qO2Q4K!#587>!#8,8P!#77$S9r!#7:3O4S9sO4fWQ9ifVQ24fp!#5Y;9U!#5Y%]!%`I,pQ!z>$!yt4!%`IB!}w54!sJ4!s>48J!}N/t!s3/uO1!s$AS9v!}~'v!}~%wQ3|g024l!}e&!#JM/u!~$01c!sA-t!sA,!%`h%!u-/4Q!#d{+!tF%x!%a%%9x!tF%yO4S9z!~_&!v\$!%a%%25^S9{Q1;Q9Z!x2'cO2S9|O3S9}Q2<Q2!&4w29~!~5BwO2S:0!~53iO2Q:0!~54w!~5Bz!~5':1!~50wO1Q:1O3dQ!%`[7!|Z0!}]1!#8o2r!}Q,!}L&9nQ!|e'!zi%f0!zh;!%`n&!vc'g026K!%`]'9i!%`v+9y!%`v,9iQ!%`k59~Q4>Q9}Q9hQ2;Q21!%`f%9y!#bs%2;O2Q4?O9O4Q9}Q2GQ!%`Q'!tO&qQ9|O3!%`L0!sA%!~?%WQ87O2O1!sM,!$aj,!#3J;!s+$4KQ6!$\#$Q!#4[+!$_+<S!~_$:!#5J+!#Wb-9p!s^4!#3A&S!$X:$S:3!#61,!t;::2!#6U0!#6R,rO2S:!$_:97B!#5g$:!x{'6wO2Q7A!sc+qO2S:6!#5:+78Q95O!%`DF8}!t%&7Q35Q70!#6j-!#7z'!wQ%X!ud$!#6j1:8O2Q7F!#6j6!u5,!#:3$S:9!v-0:!$':$79!u=+pO2S::!u='5Q7EQ7?O!%`w&ZQ!%`w'!~D5!$e~5i3>2KzpB113>!%`v'!yr/VQ84!yr+S:!%04$!#l,&!$,7+1c!#Dh%9|O2S:<O3S:=dS:>Q:=!%}l%:<!#gg%2!$lZ$L!t3,YQ1yfT!vT1O2f0O2S:?!%1N-1!$0M$6!sm3!w$$1cO2S:@!$GX%!#h}$!$|0'J!$|0%:A!$}d'1Hf2f1O3S:B!#oF%:C!s>&1f0O3S:D!sd,!$|6$:E!$JC$:F!#nw%:F!sX&3f2O3S:G!$JI&270!$JFDp!$JA-:Cp!$JA,!%dX'!v@%ZQ1yfU!v@3S:!%<u&S:I!wP&!s9$O3S:J!y\$]!wg'!ss&f0O1!vJ%3S:!%co%g027PS:L!sK%f1O2Q7h!sK+M!v;'N!t0'!sO'0!sO1O!t931!t9-P!vO'P!sl32!sl1Q!v`+80f0O1f1n211!v^$1!v^,i3?1w!v]$?Q1<Q:N!vT$?f0Q7jf\Q1yfW!vK/S:R!x-%S!tL2Q:R!tM1T!zl&1af]Q1yfX!sm,S:UO2S:VQ1HQ8!&Pa$hf0!sw'V!sg&WeQ1`f\Q!sS%XfRQ:U!#u-2]O2S:Y!#u-1:YO1S:Z!#u-$:[!#u-B:YQ:Z!}?&:ZO!#u-/SO4S:\Q:[!#u1>aO2S:]O1S:^!#u4+!s7%_O2S:`!$9S&29bS:a!#P$&jf!$&$$S:bO2S:!%Zu$!sg&:cO2Q53!s4'L!sZ,eQ1yf`!vj/d!w^%e!sf$!$+:0!$9<d!~]'!$9<0!$F;47u!$QS>!$7g/Z!$8+8!%:L8YQ1Hf5O2f5!sZ-5!%T7/:fO4!%$pr6O2!$G-$:g!#xf+6BO3S:h!$G1-:gQ61!$G1b!$7nC!%:V$e!$G15!t6Q>!$jaF!%;f6!%=1W!st$8!$7}&S:i!$7+AmQ5x!u\/!$6wZ@4__x5pB013@!s+$7!s+$8S:j!{:9!$I9'3!#|v$:!%+3&4O2S:lO2S:mQ1KQ:kQ6nO2S:nO2Q1]f6Q!%=t$]f8!%>/$6!{e$1]Q!%Mi$yf4!}^/!$X,$Q:o!$6{$!$6lQ@!$6r-S:p!$6o'm!#3;&fjO2flQ1MfifjfmfQfafcO:p!#~Ih!sn$!%>%E!%'X%Q:X!#7m%q!%zl&`!#8V$Y!v2/rO2S:!$Mg$!$YW8J!$:w$2Q1nf}f^!#:0$Z!si/tO4S:uQ1oQ1HfZO2S:v!%-<7XO2S:w!#A7'?!#A7,!tG8Q1c!tH+|f]f[Q:r!%:p'YO2S:x!t68WO2S:yO3!$1,+!$0}$!$4#-:t!#7Z$z!z7%!#J5+Z!yX$8_O2S:{Q!$1>4!s?$|!#;62|O1S:}!#;6%~!#;6C|Q:}!#;6&}!#;60UO4Q:~!#;388B!$14'8C!$1/':aQ!#9q%!#:K&e!#:Y:gQ1yfb!x&-;0!u}$;1!#:YqQ8oQ8rf0!{t$!$/3k!{hI8!w1$!#K<'zO!%#|&:{!#WK$>Q!#Ow6Q1yf[!v9/!#kw&1<!#Q:%}!#Q:D!#\^&fsO2S;3!#QD$!s8%x!#P6=!z<+\!tB%S;4!#QK5!sd+9n!#Mw$;5!#Q\;\f]!so%!#`g&S;7O2!#o$0{O2S;8!#O&8:6!t1&9!tz<^!s}%:!s,%;Q:7!t$+zO2S;!#O~44!v-/uO2S;=Q9pO4S;>!#QqE:!se%S;?!%1D/!#UJ%S;!&BM/!vJ,W!sE&A!#R;/a!vC$!x]/BO2O1S;CO2Q:9!#R>?:!#R>%;!#sB0;6O2S;EO2Q:5!u\+yO2S;F!v$48!sh&G!sM&tO2S;HQ9Y!#R\'cQ2<fbQ24f|!%-g0012g!#503!xe&Q;2!yY%S;I!x}0[!s=%!#5-$;J!#5-5`O2S;K!#5-1;KO1S;L!#5-$;M!#5-B;KQ;L!#5-%;L!#5-0VO4Q;M!#I;>dO2S;N!$?F-;NO1!#5=-!#4v'fQ1yfa!x+/!$2I$;P!#5^-;P!#5^:hQ1yfc!#Q9/2!#5Xr1!$@b`!$@Y07yQ5o!$@T0!$@{2v!sH'!$@_Q!tw&!xb%!y_+1yf0!v>,f!vB$!yh00!s:&!$@T4f0fnfm!#8C~!#8CC;I!#8C';J!#8C4!|<+B!#5|$!#83-~!#83D9YQ;H!#4y$!~9,!#7z<!#7/%QO!#bG6;D!#qM>!#::-]!{U/!%;&%!#b54|O2S;S!t}0;?!ti<_!sm+;@O4Q!#8['!#6'&fv!#5d%S;T!#7HE!#;7%S;U!#7H/7E!s=&V!#7H-!#:['!#77$bQ!uK$1S;W!#6@%!#7$4!#:'2!v9+!#:&&X!uB$:7O4Q;<Q!#9L$O4fdQ2<fcQ24f}!#6J4f~f}f|f{fzfyfxQ;EQ;Cfuftfsfr!%Jr$fnfmflQ;4!%?e4!%I|%^f]Q;B!'>u-!#6]+:]!#6S-:_!#6K%Y!#DSC]Q:_!#DS&_!#6K0WO4S;ZQ;Y!#6N>eO2S;[O1S;\!#6Q,[!yW%]!#6T+!#D'%S;!#Y2&;1!#66:iQ1yfd!#66CS;_!#69~!%i6v!%5X&S;`Q6jO7S;a!#T&';a!#RcH!#6H&!$sg&0O2S;bQ6QO!$s|,!wD$cQ6O!%&@6f0fpfqfgO!%:Mj!#6;GQ!ya;;\Q!y?+;^Q!xDb7\Q7]f0fmfpff!uX~!uX~!uXA!#`;?PQ!$~y:!$pi52!#`>2!#_b;f1Q!#_di6fQ:hO3S;dQ5xQ6h!#_8c6jO!%sx~!&4p'!sSAj!#_8Q7z!swA7y!%cV/!#^cZ!#^[/!#^O:6kQ:lO2Q6mO!#^,&O!#3R-5O2Q1^f5!#^5-Q1cQ8!'T8$Q8?!%$j$!#^#X!#]v'nO2fpfqQ1MfmfnfUfefgO!&'#$!#4P~!#4P~!#4P81!%Gt@!|iWv!$vX/S;e!#9L+e!yLC!xw$^f0!&29'1!s0$!x0/f0fmfd!#H:~!#H:4!wS~!wSe!~39;`!wmH!%3q$lO!&9]&O7S;f!ww,f!wwH]Q;b!w}&!%37';c!x,&lO2!x/4ofc!x/~!x/6f!#L]$!%`v&]Q1yf_!#C[-Q1^fbQ:d!s0%cf_O!%H<+Q;Of!$%b'f`Q;0!%H<&fUf5f4f3!#VX2gO2S;g!#VX2gO1S;h!#G3%i!#VXCgQ;h!#VX&h!#G30]O4Q;i!#G0>kO2S;j!#VX/j!#VX9mQ1yfh!#F`0S;k!#VU/k!#GE:oQ1yfj!#VU~!#VUF!|$9:i!{/+!%YWJ!#:&&^f0Q8q!%vC9f0ftfrfD!#CW~!#CW51^fdfb!%_a4hO2S;l!z'3lO1S;m!z'&n!z'DlQ;m!z''m!z'1^O4S;oQ;n!z-?lO2S;pO1S;q!z1-p!#N8$r!z46nQ1yfi!z43s!#NV%t!z7's!z7;pQ1yfk!#NVEu!z:_g02:S!tC,yQ1yft!tC6g02;4S;v!wG'~Q1cO3O1!#\R&!sg'zQ1yfu!ul3w!#\U%4~g02;MQ;w!u@&Q:L!s3'S;xO!'q%'g02;j!s@%Q2Zg02<Qg02=7O2Q50eO3!#AN+;xO2Q1_Q;x!sy'2Ag02=]!tb,{Q1yfv!uK6S;yeQ;yQ1!#IT7!%U>1R!$&iJ89!$&i2]!#ICE!#?o\u!tC$=!%:W-!~u1!%8`^!%W$$!#Jl'!#c#'8=O3!t=9!%I0b^f0!#Fk$!#4H&Q1_Q:nQ:mO2!&7;'!#Fp@f0fxQ1MfvfzfGf_!%HH&Q1^fyfuO2ei3A2H!tp$3Ai3B2H!#41$Bi3C2H!#4U$Cp!#5K~!#5K'!%h'+b!#jK$zQ!#49:;qQ!#3o';tQ!~Va!{ZIP!{ZE!&FY8\O4!#QwboQ5x!#OK+!{'C!#;Q,!t<W!#S#%!%_OS7^!#PE,8!%Qmef1!%Q:&1Q7}O!&E6&1KQ6DQ7|!wQ$!#C,$3f4O3!#OlLf0fwQ1MfufsfBfEf\!&E?k!{NNO6i3D2H!%BB$Di3E2H!%B\$Ei3F2H!%Bv$!'hx$!&Y4$!$Qg$3O_Q;7!%&r7!#io,[!v;$!#{`$!sR,!s+$]i3G2E!u=$3G!s+$>!sD,!s29013>Q!$GE$:!%lb$Q!$Id::?!%m&-!$I:1:@!%lp%!xO%!$I#&:A!s=%;vQ:B!+9\';{!s7$DO!$Kq&:E!sM$S;|!#5b%;|!sH$G!sY'g02?FS;}!&EtQ;{!y+$!&Et%Q:I!s|$JO1Q1<Q1]!s4$KO1!s-$M!tm,~!s7$O!s?&PO1S<!#F~&<0!s:$Q!tg/g!$F_<p!$FZ';~pB113?Q:S!sh$TO1!w&'V!ty$vQ8@O!x}%hf!t4%WO1eQ!$ES&!$D8::^Q!$Ck&!#6$_:jQ!$8#,l!#JR&fiO2fkQ1MfhfiflfPf`fb!$8#k!$7yF;vQ:qO1!&JN&JQ:s!$P3$<!$63$!$6A6f0Q:uQ!$733!$7%'gf?Q3G!%qX+<1!zf+!#Cp%`f^Q:tO2S<!$Jr$!x_'!sI,!tU%3!{'+2JQ!sR%2!%u0,Q;}!t~'f0!%l;2:xQ:yO3Q!&?tE[!&?t;:vQ:w!&?t,ZfX!$Rw'[fY!&?t'!&#X$!&?t/`!#S+&aO2S<3!#K`$!&?t+;z!sm&6fcO!&5>/p+01E!&5A$p+01C!&5D/p+01Bp+01Ap+01@!&5M:e!#Ex%!#ug16fd!s?%f5f4!#u3+fwfv!#u1$Q6x!#u2%3!#u4$fkOOfjQ22fiQ24p+01D!&56R!uL,@!#|2EpQ;!'=W$Q;!#y8-;!#{h49!$4S;^!#z_$S<4!$_1D;:!$_1;}!s],!t@%U!#{w;`O!#{w'VO4Q!#|X'!#zk&fw!#z['!#{tD!$#&%35Q;G!#{`/!$nr,:bO1!#zq%!#{V5!#}p0<!%hW$!#}a&!#}I$O4feQ22fdQ24f~!xB2!&=O8_f_!#[J%!{C$<!zt+_fa!#[B,bfb!{75D!{7,B!{74!{2%f~!{4;d!{49bfc!{4-!{24fr!sq6b!sX&!#}U$3!{I%fjOOfiQ22fh!{K&C!{KS!%#p-;X!yi&Q;W!s<-Q!s<'!#WA1bO2S<5!#WA1<5O1S<6!#WA$<7!#WAB<5Q<6!#WA%<6!#WA0XO4Q<7!#W>>fO2S<8!#^F-<8O!%N@h7RQ7Sf0fn!&<'~!&<'2_f]!w,/8B!v{/8C!vs&9!%R5CBQ8C!vs&8C!vs1YO4S<:Q<9!vv9;gO1S<;!#V^&hO2S<<!vmg!#{r%ofq!&9s~!&9s:]!~`$!un;<;Q!u[i_Q7`f0fo!&8H~!&8H=Zf0fO!&8H>!#IvNn0112g01!$uA$!st'!sJ&gOBOBi3H3sfE!s=$HOB!s-1i3I2RD!s2$Ii3J2R!uw$3J!t[,!&9}B!tO9!sJ&!tO$!t@1!t$%i3K3Rsp!s9$!+7?$!#8`$]!s+$^!s+$_!s+$`!s+$!+:0$!+/f$!+:H$d!s+$!+=Y$!+9a~!+9a~!+9aCi3L2I!t-$3!st%Xf0O!u^%Xo").
Qed.

  Lemma L_988 : forall m (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x23 x24 x25 x26 x28 x30 x31 : word) fc K
      (ws : list word) (big : list Z) (lo a r rp z zm e : Z),
    midw K m fc 0%Z ->
    u32arr psegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    length big = 128%nat -> (forall i, (lo <= i < zm)%Z -> znth big i = wval ws i) ->
    (forall i, (zm <= i)%Z -> znth big i = 0%Z) ->
    (0 <= lo <= a)%Z -> (lo <= r)%Z -> (a <= zm)%Z -> (0 <= z <= zm)%Z -> (zm <= 128)%Z -> (r < zm)%Z -> (r = 0 \/ r = 122)%Z -> rp = (bv_unsigned sp + -1056 + 4 * r)%Z ->
    (forall i, (0 <= znth big i < 1000000000)%Z) ->
    (-2^20 <= e < 2^20)%Z ->
    prov_R (K_p1 K) (K_prefix K) (K_pl K) r big a z e ->
    ffp_H o0 w fl t (K_p1 K) (K_prefix K) (K_pl K) big a r z e = Some (o1, ret) ->
    evt psegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 (K_p1 K)) x19 (Z_to_bv 64 (Z.lor t 32)) (Z_to_bv 64 e) (Z_to_bv 64 rp)
               x23 x24 x25 x26 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) x28 (Z_to_bv 64 t) x30 x31)
          (K_Ft K) (Z_to_bv 64 0x28e4c) fc None m (seg_rom psegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_fmt_fp_t988 ()) [] "#&$Cp%1p%2p%3p%4p%5p%6p'2p'3g0027S10g002ZS11g0038S12Q!s%1g003]S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g004BS1;Q10Q11Q15!s\%<O1pB1000Q1:!s%^!sz%!tB$=O1S1>g02A\g0065S1?Q1:O1Q1?g006US1@O1Q1@!s%5g02CKf9fOf:g00CTS1AO4g00:5g008TS1BfPg00;US1Cg00<2S1DQ19p,2spO2S1Eg00<\S1F!vF55PS1GQ16O1!s$/S1HO2S1If9!t6$=:S1Jg0000S1Kg00=TS1LQ1:f:O2g00>4S1MQ!s%~!s%~!s%~!s%~!s%3g00>SS1N!x&%OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1U!xS,V!xd1!s$GS1W!s/'XO1!s$~!s$vS1YO3Q1JQ1KQ1LQ1@f:O2Q!s;%@g00?2S1Zg00?MS1[f;f0!{D$?iS1\f0f6O2O2!sd$@g00@ES1]f=f1!sJ$Agf>f1O2O3!#3:$i201ipB1120!}x$[f7f0!sd'Q1]!sT%Q1A!sW'!sR'ZQ1[Q1Af<O2Q1[f<f;!tD%[f=f;!s/'9O2!sP,!s<&;f:!sP';g00D2S1^!~C$8O1S1_O1S1`O2Q1\f?f<O2g01`3S1a!t`%f@!tY$!s3,!sa%G!s+'!s%%!#6M%bO1S1c!vr,dO3!uP'f@Q1CQ1Ig00K]S1e!so$4O1S1ffAO2O2!w0$!u2+Q1]fFf0O2S1g!tj$Q1g!tJ'!s%;G!s+-!tk+!tz22!u-12Q1bO1!s$Z2O2!wb/g02E?g00RRS1h!tz'!v7&i!u2-G!s?/jO1S1kO1S1lO1S1mO2S1nO1f?!wW&Q1nO2O2g02E\g02GRS1ofIO1g02I?S1p!s2&K0S1qfIO1fDfGfEfBf@O8!w?$;g00g?S1rQ1?Q!#9<%O2S1sO1S1tg02L]S1up,2o0p,1wp,2flp,1tQ1ofJO1Q1p!s,%qfJO1fHfFfEfCfAO<g00F9S1vQ1sg00hKS1w!t1-p,2o1p,3retO4O2S1xO3g00Pm!#9o$1!xW-E!xN&EQ1hQ!vH&!zX$yO2S1zO2O2S1{eQ1{Q1Zg02NBS1|fbg02P6S1}fLO!|>$Zg02QdS1~fM!t,&!#<N$jO1S20O1S21g02;4S2!|z+DQ20!}2%^Q1kO1O3O1S2!{R%:g02SAS24g02SkS25fNO1!}P$24p,1Ff1O2S26!~4,11k!x|$1!tY%UXS27Q1Bfb!{^$EQ!#<P3!xx$5O1S28!ym1S29g01<6S2:g02W;S2;g02X]S2<g00K7S2=Q19Q1AO2S2>O1S2?Q2:Q!sL$Z?S2@Q1Xg02[aS2A!v<&!sE$Q2<Q!sa$p,1wO2O1S2B!s@5tO2S2CO1S2D!sC'@Q1Ug02]PS2E!sw:2fl!sx%F!sA2!}k1G!}>4!}_2!s%%!wz$GO1S2HO1!s$@!tB$I!tB2g02_>S2J!tz%O1!sE5`lS2K!sE:Q1q!s_=bZS2LO2O1g01A>S2MQ2;O1O3S2NO3!s$64Q1ZQ!xw>!#4P1!~t%2OO1S2PO1S2Q!ub/S2R!xW+dLQ!xj%S!wl-Pg02enS2T!wl'!tm'!tX=!wR+2Q!t;3U!t$-Vg02g\S2V!t$4!s~@!s+-!uK%W!x+1S2X!t3-Wg02iKS2Y!t38g02k:S2ZfbQ2Lp,3fl0p,2j1p,2j2p,4lbfwp,1Bg02leS2[p,2o0O1p,5junk0O9!~s$!#3}'p!#3?&[!s2&Q1^!ts&\!#;u$!sT/q!sT-q!sT'!wu$!sQ3!z5'Q1\!s2&Q!#4s$!sI$JQ1@Q!z9%!vK$^!{z:!{t+!~z1!s$+S2]!u9+O3!tw-o!tL,!s2%!#98%!s$9g0073S2^Q1BfcO2fBQ1|fdQ1}fN!sl%ZQ!sC%e!#6a&nPS2_g0301S2`p,2m0fe!tO$g031dS2aQ1B!s=/!y1&e!#5\8!~>02S2bg033ES2cQ1}fO!s<$!xi%35=S2d!sp$g00L:S2e!su$!#>P4G!s214O1S2fO1S2g!vd7hO2S2iQ1I!{-/eg036\S2j!~^438ES2k!~y%!~Y,lO4!u]+2k!s[+p,6canary!sT1mO4!wG,!x$$~fQ!#:Q$21Q!#9u&Q24Q25fR!#9k&6!#D=/1!t{,fQ29!tA'?!|[-XQ2AfPO!#7S,!#8;'!#8#/Q2E!sM1!#7h'!#6U2Q2J!sP%!#6142K!s@;1q!s@,!#5yCfQ!#58&Q!#5-0Q2T!ts'!#5%8fQ!#4]0Q2V!sW4!sU1!#4#/Q2Y!sU:Zff!#3u@Q!#3pEP!#3p,PO1Q!#3h8!sL,!s2$!#3h>P!#3h,P!#3h8!s=$CQ!#3-$P!#3-5P!#3-,P!#3-A!~d&gO2S2n!zF%f0Q2n!vA$_Q!~h'h!~Q&!~c,h!~c/hQ2bQ!~:%R!~:+Q!~5%hQ!}=4hQ2jQ!|k-h!|k$!|M7T!|M;U!|MDi!|M?S!|MIS!|MLS!|M<S!|M<S!|MLi!|M?S!|M?i!|M6S!|M=i!|M6!sU9Zfi!|MeS!|M-S!|M<!sL,!s2$!|M?S!|M-S!|M9S!|M/S!|M6S!|M-S!|MBf2i223_H0pB0122i232_H!s2$3i242MI!s2$4f1f0O2n201100001012!s/$00i251!sW%5!sK20!sK,!}[&bO2g00N]S2oQ1tQ!#OC:MO1Q1p!s,%qfMO1fKfIfHfFfDO<!s_$JQ1tf0Q1xO3i261o!tN$6f2Q1;Q1@Q1tg00DPS2pg03:0S2q!sh$FO4g03;US2r!tG9N!tG%!s,$qfNO1fLfJfIf0fEO<g00LWS2sQ1sO1S2ti271xi281zn10112700021012800S2ug03=<!uVVO6!uU%Q2u!uV$Q2pQ2q!tW$GO4!uW%O1g00Z_S2v!s6'!#ZF'!s5%!s[&MfKfHO4f0O3!v8'!sI3OfMfJ!sI'!tF$!va'f1Q!vF;!yk$!{W%!{8%fQfOfNf0fJO<Q2t!v/5Q!#Sl%F[S2wQ1Bg03>eS2xp,2m0!uE$H9S2yg00IXS2zfh!#3k&IO2S2{p,2gpp,2tpfgfffep,2sp!sI'CQ1IQ1eQ1ffOO2O2S2|O2S2}fdfcfbfaf`f_f^f]!sV'!|/&f\!#Aq'@`!uP%^!#ij$2~O2S30O2S31!sJ%fJO2!s0&MO2S32f[fZfYfX!tR6L!|g&WQ2CfVfUOOQ25!~{%=!#Q+0!#H&=!s5%l!#DD333!s702S34fTQ2sQ1:O1S35fig00M9S36Q1BO1O7O3S37i292HHpB1129i2:2HS!s2$:f1!y&8PfNfKO4Q1vQ1@f0!#3f$!zR%!y#R1!y#$!xj&V`S38Q1:g03A=!vW6M!x'$39O2S3:!w4&NO2S3;O2S3<Q1:!#</$f0!#::&e!sf0N!sf%=fOO2S3>O2S3?O3i2;1b!~~$;Q38Q1@Q39!ul':!so+f0Q1D!s1$!tE$!sh$@!x7%Q3?O3!sg$8!sg%fN!sf5Q3=!vG$!sT02v!sI19!tq'AO2!t=&!uR%Bg013KS3CfNg015;S3D!s0$6_S3E!t8$!#fy&RO2S3FQ!#g9'@g017FS3GQ3FO1S3HQ1`O3S3Ig017fS3!sa%!t|%KO1Q3G!s]%O1!s?$Kg018K!#9Q%3Gf1!sI$f0O1!#hA&f1f0O3g018h!#8,$O3i2<1y!uY$<!s+$7S3KQ3FQ3H!uh$@Q3HO2Q1YQ1`!s7&1`O2S3LO<fGO4S3MQ3IQ!uO0:fTO2S3N!uO-Q3GQ3NO1S3O!uJ&PQ!uE?3KQ3NQ3O!tR'O!tR+!tG$IO4S3QQ3PQ3Eg019KS3R!tI$<!#=s'2S3S!#o+U!s%~!s%~!s%~!s%aY!#5J2!s$~!s$~!s$]S3T!#CD$3GQ3SO1S3U!#9&&_!sF%VO2S3W!{t,3R!{o$\g019cQ3SQ3U!{l'UO2Q3TQ3V!s7'VO2O<p,4J256O4S3XQ3Wg01:ES3Y!#3j%UO2S3ZO1S3[!#E&%3GQ3Z!#9e$\Q!sN'p,2o!s9$]O1S3^!sQ-]!sQ%_!sQ0!|n$`O1S3a!sQ-`!sQ%b!sQ':fYO2S3cO1S3d!sN-c!sN%eQ3Y!v3&f!sD'!t}$gg01:jS3!#km'!#<2$!sn$iO1S3jO1S3kO2S3lQ1\Q1AQ1iO2S3m!sm'k!#GY%A!#lZ%!sS%nO2!#N['000S3o!#H5&!sd$pg00OVS3qg01;RS3r!s`%f1O3pB!#GD$=2HapB012=S3sQ3pQ3q!tA'!t'/!sF$tQ!u7%!#?g$uQ!tl+2~!tl2!sH%v!tl3w!t/&!tW%2~!tW,!tQ'x!tQ1v!tQ3y!tQ&1mO2S3z!tQ,1m!tQ,!v44{!tF01m!tF5|!tF01!uq4}!tF'yO2S3~!tF-y!tF,z!tF240!tF1y!tF441!tF1z!tF242!tF'^Q!y?$43O2S44!tN,43!wA2!sH%5!tY36!tY043!tY57!tY0!sh0!sF$8p-!#|f$!s%-2:g01<VS49g01=BS4:g01=nS4;!#>:$?iS4<!sR$TO2S4=Q!s?'>WS4>!sJ&!ss%fO2S4?Q!sU&SO2S4@O3!sW%Q!sR$Q!sE,RO2S4AO3S4B!sH'!s?%MQ1N!}B$4C!s9'NO2S4DO3S4E!#UO$g01@RS4F!#Vx$49Q4:!tf+`MS4G!s1%a6!se$F!#Rj%S4HQ4=!t`<QO2S4IO3S4J!sH:PO2O3S4K!u#1OO2S4LQ!to%M!to%Q!tj%MQ49!#Vo$Q1?!s2$g01A^S4N!sf$!s+,g01B<S4O!#N%$5!s;,ZS4PQ1@f5O2f5Q!sG&O4O4S4Qf2!s7,f1Q!s{4Q!sa%!yd$R!sd/!s2/S4S!t>'!s\04O2S4T!s\=UO4O4g01C8S4V!#P@%1CVS4Wg01D:S4X!s;'DeS4Yg01EDS4ZQ4Zg01EdS4[g01FDS4\Q!sQ&Q4YQ!sG$Q!sB%hS4]!u|%GSS4^!w2$!uB$_g01QjS4`g01L1S4a!u+$!s+%!sM%2!x`+bg01H]S4c!s>$HO2S4d!yV$LTS4e!sY$!sA%!z{$f!sg'GQ2f!sg%g!#[u$g01I@S4hO7Q2sQ4ZO1Q4W!u07Q!uG9Q!uB$Q4gg01JgS4i!t8'lO2S4jO4Q!t&ejg01H6S4k!uJ'`O2S4l!t&&S4m!t,a!t~$28O2S4nQ4kQ4g!u+Ig01I`S4o!tAV!u=%AO2S4p!tA$n!tA&g01b;!s`7f7O6!vfc!tD%!$0>@!s%4!#x+1!#BU64qO2S4rQ4kg01JDS4s!t=$b!t@&2hO2S4tO3!x{hbQ4ig01KNS4u!uL-iO2S4vQ11Q3jO1O3S4w!t=4!wpW!we%_!z&+x!sVB_Q4iQ!th&vQ19O3S4y!sd&O7O8!s$/g01M7!ss,[O2S4zg01MYf0f2Q2vg00RoS4{g012kS4|!#]@$!s6$NKf0f2O2Q4|O3dg01O7!yj%f1O3O4S4}i2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1pB012Ai2B4__x2!s4$Bi2C4__x!#TL$Ci2D4__x4!s4$Di2E4__x5!s4$Ei2F4__p!sl%F!#=,51JQ1@f0Q1CQ1Cf1Q1HO2!#W+%3O2!#Y#$\f4f5O2Q1[f6!~K$Q1[f5f6O!$:e,6O2S4~!$:y$[Q4qQ2ef6!z%$O2Q1\f7Q3n!sV/7O2S50!s@%!#g@$!#?k-!s+D12A!s+$B!s+$C!s+$D!s+$E!s+$Ff0Q1[fdfcO2f_fbfdQ1EfafPfRfSfVfWp,3GLOp,4SPHIO=i2G7__arith!wE$Gi2H8__sat257!s8$Hi2I!s8'8!s8$Ii2J!s8'9!s8$Ji2K!s8&60!s8$Ki2L!s8'1!s8$Li2M!s8'2!s8$Mi2N!s8'3!s8$Ni2O!s8'4!s8$Oi2P!s8'5!s8$Pi2Q!s8'6!s8$Qi2R5cstr!sk%Ri2S!s5$!t4%Si2T!s5$!tU%Ti2U!s5$!tv%Ui2V4cstr!s4$Vi2W2J!s@%Wi2X3LW!s3%Xi2Y3LB!s3%Y!y6$6!#[F&:O2S51Q3CQ39Q3D!s+$!#Xn$!#WS$XQ3WQ3[Q3\Q3^Q3_Q3aQ3bQ3dQ3eQ3fQ3gQ3lQ3oQ3sQ3tQ3uQ3wQ3xQ3yQ3zQ3{Q3|Q3}Q3~Q40Q41Q42Q44Q46Q47Q48!{8,!#C/0Q4JQ4M!#A_'!sB2!#DA'KQ!#Cy$!#B-;!#A+6!#A|%3!s6'Rf3!#Ap-!#Am2!s2'Q!#@V%!#6n;!#<-D!#68\b!#7+&!#7|CkQ!#>m'!#8rbr!st$!#9|$_Q!#9qk!#8&$!#9Nn!#Ch-_Q4dO3Q!#CC%fQ4bO3S52O3S53!vcH53!tn$!#9d4Q4zQ4}!|R$>!s+$?!s+$@!#89$!#81$!#8%$Q!#7N+[f2!#6z%!#6A&2!#7/$2!#7O$!#6u+2!#6u,3!#6u0!#85%4!#85-5O2O2S54!#P'$54!#75D!#6{1f0f_f`Q1EfSfT!#6V0!#69$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$!#4C'!#iK051Q3B!#iL$AO3e!sE&3<!s5%g00]IS55g03B_S56Q3:Q3;O3S57g03CK!s6&!s~,57Q3AQ1:eO3g00`mQ1BQ!#ra'Q2zfjQ!#rI/ifhfg!#rI:Q!#kd$S58fffe!#rJ-!#rF+UO1O2S59f^Q!#r$'LO2S5:Q3@f]f\f[fZ!sU&3=O2S5;fYQ2CfXfW!#qm$UO1Q34fVQ35fkQ!#pd%g00YIS5<Q1=!#\Z,!#qu-!s/2!#Eb-!sG8!s/+7!#Eg,5=!s3/>!#F/35?!s95@g00YlS5AQ1=Q5@O!}/$Bg03DoQ56Q5<Q20Q1^Q2GO1Q5A!s4&!sp$2O3!sF,1GQ2PO1!sK0>!sK42!sn$!sK0=!sK%O4S5CQ1fQ2yg00cCS5D!xp$!s+?g00d0!#tw$5EQ1vQ1:fWO2Q5E!#t:%:faO2S5F!s8/gO2S5G!sm'!s]']!s]&S5H!sP'!yn$O2S5I!tH1!sY'^!sY+J!s8%Q3?O2!sL2Q5;!sM&O4!tQ+jO2S5K!uL7!t&'_!t&+L!sn'8!t&4f[!sL+M!t&+iO2S5N!s|8Q5:!v;1cO2S5O!sL32C!s}+P!u,&35!wO=!t['`!s\+Q!v^+s!v^$R!sQ3\!sQ+S!w3-t!sS$T!u1931!sZ+U!sl&dO2S5V!t&3Y!sN+W!w8,Q2{O2S5X!u6>Q59!v;1fO2S5Y!t,3Z!t,+Z!sP+hO2S5[!u-:@!s|1bO2S5\!s|3X!s|+]!w8%O!$7X&!#~A3!~r'!#}n35^!#3{1O7Q!$'u%>O1S5_!t:$>Q5BO2S5`!#Mj$5_g00d]Q1BQ34O2Q5`O3dQ2vQ4{g00e_S5a!#N;+0f?Q5BO1Q5a!sL&1;Q1rg00g_S5bQ1@O2S5cO1S5dQ1vQ5cQ1wQ!s?$Q!~:$O4O2S5e!tI&dg00hk!sx&eO3dg00i\Q1:!~8%kCg0010Q2y!z:=!s+%]Q5\!w&%5[Q5JO4Q!}i,!|M&f0O2S5f!wd32}!}S5kO2S5g!t01!{8&!#9K5R!#9K$O2Q!{2$!~43!xu+2!xu'5VQ!|eJ!#4e%S5hQ5RQ5HO4Q!|+,!{k'eO2S5iQ5Z!sw$!{HA!#;+'V!yG%j!tb+GQ5MO4Q!#3>:!#;N$PO2S5k!sZ+OQ!|p%!zk'VO1Q5^fWQ35fl!zB,O2i2Z1tpB012ZQ55Q56Q5;Q3@O3Q3?f0O5g01hfQ1@!t8+O1S5lQ5l!w%%Q2efNfP!#=Q$mQ3>!#~a&:!#A_$Q5lO2!#~[0@fSO2S5n!#~[15nO1S5o!#~[$5p!#~[B5nQ5o!t;&5oO!#~[/!wS$p!$#y2UO2S5q!tD3qO1S5r!tD&s!tDDqQ5r!tD'r!tD1!{A$s!#OI&!#v|&VO2S5tO1!#qX&GQ5tO1O2!#Oe0!#v+&ZO2S5u!sT0u!sT%!#P%l!#P+5G!s+$HQ4CO3Q4D!#Oh%S5v!#Ok+S5w!#Ol8T!#OH2R!#OCE!#d%D14O2S5xQ4`Q!#hA5!$\o%2Q4dO3S5yQ52!#Me5!t4@!#L@'!#NP'b!#RZ$`!s9'!t?$5y!sQ-_!sH$5x!t:+!#L5N!#]0$Q1!#\f33!#KW%2!#KW-!~b$z!$6j'@!|},1f!#5%$!$5E%Cf3!s^%5zO2f4!$qu+!#[g:f0fbQ1EfcfafQO!#Y>$!#Kc~!#Kc48!#K_/5m!$5}%Q2o!#5_,!ue'O!#J9&!sB$w!#K'1!#9uCWQ5O!#5j%NQ5L!#9u/QQ!#9k5!#9;3P!#9;+!#:&0lO2!t:1h!sj<S!sj,HO4Q!#:`2!#:#'!#Ee&Q5i!#:#K!#<L&R!#<L%!#9|,5YQ5M!#9rNWO1!u`+Q5[!#;}@!#9o$QO!#<+/Z!#9l-W!#9l$XQ35fm!#9l,!#f2$;g03E[Q2q!x?,flfkfj!#P8$!#Ol-Q5jf_Q31Q32Q5kf^!#OS+C!$BU$5fVO1fWfUfTfSfR!$?V%4f9fKfJfH!#9x2TO2S5{!#8Z2{O1S5|!#8Z%}!#8ZC{Q5|!#8Z&|O!$9U35~Q5}!#9{2VO2S60!tG260O1S61!tG%62!tGC60Q61!tG&61!tG1KO4S63Q62!#9~2WO2S64O1S65!#9S+64O1O2S66!#:+8[O2S67O1S68!sZ-7!sZ%9!#:2k!#9Z%!#9U2PQ1@f2O2!#al-S6:!#9RC!#^79!#p2E!#aP,S6;O7S6<!#9C'6<!#8:HS6=!#8'&!#]9&0!#]9$0f!vV$>!#\x,!s8%?Q1[!#7|$S6@!$+t/!#7d%S6Af0fefffYO!#iM$!#7V~!#7V3Q!{0%!ym/65Q!yK268Q!y%~!xeE6;!wq,;!wqKB!t=&6>Q6@!w>7Cf0fafefW!w>~!w>~!w>N6=Q!y|$afbfV!y|~!y|~!y|Q!#3|3PQ1@!}G%D!#F>`!#3P$!$+8'6E!zX,E!zXCS6F!zR$[f0!#y['1!s0$!z]/S6G!wq$UO!#u,$!wo~!wo~!woK:Q49Q5vQ5w!#t8,!wkDg01a!x+Z`Q4p!#s$H!sS%!$'s$dO2S6H!#s35!#:/^!sw-!yQC!tS$!%:j&0!%:j-0Q!%:>&ZQ!#9d%!t}$!yk1f0fdfS!yh~!yh<f3Q!%JJ+[f7fR!{_%VfS!s/%Wf9!tz'Q1\fTfWO!%<[&:fU!#L_',5L_9a8frfqfpfofnf5f4!#D}'ffe!#D}%3!$a9&!#Ds$fYfXfWfVf:!#Dk'PfOfNfM!#De2ZO2S6I!#CD2IO1S6J!#CD%K!#CDCIQ6J!#CD&J!#CD0OO4S6LQ6K!#De2\O2S6M!tG3MO1S6N!tG&O!tGDMQ6N!tG'N!tG1QO4S6PQ6O!#De2]O2S6QO1S6R!#D1,Q!#D1$S!#De8aO2S6TO1S6U!sZ-T!sZ%V!#:Jmkflf_!#:J~!#:J;!wk%!vP/6RQ!v-26UQ!udiBQ6Cf0fjflf^!ud~!ud~!udVgfkf]!ud~!ud~!udN1!#[S-!#_~=!$L&$UO2S6W!$M%+AQ4D!$0~'S6X!sf36W!sP'I!$L_$6Y!sS+Z!sS&!s/,!se44@Q!sW+!sB4!$Pi%Q4L!$2S:!s$'!#am8!$2U%2Q4S!$L~-Qf5Q!$Kt$!#BbC!#b9\G!%G&$2S6[Q4i!$GA6!#>3D6[!#a9+!$16B!txWgQ4k!t3,!thJg!$C^/!thF!#?gE!tQ5!$6Mr!t1,!sS@6[!#TP/!$OBc!$7p0!$8{|!$NH$gO2S6\!u_I\Q!$No-!tk-6<!$H8-!#hIR!s+$EQ!#3z11\f4f!%Wc+1f5!#B-&Q1[!$F2+5f!#D]'!$6-$!$F7%5!s5$7f4!#ey$[f7!sX%!s@,8!s@%ZQ4~Q1[f6f7O!$F#L!$Ey=f0fhfkflfgfMfCfDfEf\f]f_O;!u}$!#;i~!#;i~!#;iEFQ6Gf0fgf[!#Of~!#Of;!#;g~!#;g8!#[UT!#50Ci!#`z-]!|p,]!|fI!|K,0!%cK$\!#`P$!zw5!wo$jfZ!#@Z~!#@Z:fFfEfDfCQ1\fX!%nf$3GSQ2qf[fYfVf;f:f0O7i2[3Hl!#~D$[Q!%[|'30g03IEO3O1Q1[f;fY!sg$JgQ1of^!%'i$!s,$qf^O1fYf\fZfWfUf<fDf;f1f0O=i2\3Hz!$oX$\i2]3Htf!s3$]f8Obi2^2H!#l{$^i2_2H!$TI$_i2`2H!$Su$`i2a4x27'!s4$ai2b4x12!s4%bi2c4x11!s4%cO`!$@9+2|!#qn$f0O!$O>$5OBi2d3sfE!s5$d!sY$9!s+$:i2e2zS!s2$ef0O1!uv$;!yT%!%/%$NfLfIO4Q2s!s<$O!%/#'t!%6S%o!s4'!%5G$sp-0f0g00O9S6^Q3q!%4q$6!%4q$!%;/%f2e!$l{$fg00P2Q1xf0O6Q6^g00PNQ37f0!~>&5!t|/!sq'1021112801!$Y'$!sP$:!s+$!ui%!$SU$4i2g3Rs!$Xn$g!so%i2h2PR!s2$hi2i2He!s2$ii2j4ALLW!s4$ji2k3Hrp!s3$ki2l2Hr!s2$li2m4Hrzm!s4$mi2n3H!s3&ni2o2Hz!s2$!%<4$=i2p4Hlo!sa%pi2q3Hl!sA%qi2r4ZERO!s4$ri2s3REL!s3$si2t2L!#:\$ti2u2!tb&ui2v3BIG!s3$vi2w2MV!s2$wi2x1!u<%xi2y2!t^&!%,n$8i2z2!u?&zi2{1!t[%{i2|1!zY%|i2}2!te&}i2~3bi!vI%~i302wspB0130i311K!s1$1i322fc!s2$2i333x3!zm$33i343x3!xF$34i353x28!s3$5i363x26!s3$6i373x!xF%37i383x24!s3$8i393x2!{{$39i3:3x1!xg$3:i3;3x17!s3$;i3<3x1!st%<i3=3x1!st%=i3>3x1!st%>i3?3x1!st%?i3@3x1!|r$3@i3A3x1!u+%Ai3B3x1!u+%Bi3C2x!t5%Ci3D2x!t4%Di3E2!$^Q$3Ei3F2!$_=$3Fi3G1!w5$3Go").
Qed.

End FmtFp.
