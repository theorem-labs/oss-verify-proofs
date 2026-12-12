(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/P/F_fmt_fp_ta98.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 3 of its 395 lines of code are new or changed and 6 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/GzFP/P/F_fmt_fp_ta98.v of this fuzz target, with its module paths changed; 9 of its 397 lines of code are new or changed and 7 lines of the source are left out. *)
                                                  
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
Ltac2 kr_t_F_fmt_fp_ta98 () := KReplay.lz_vm "#%?RI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I;9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only7PlainE04GzFP1P<F_fmt_fp_pre4midK00!t_<4list!sF/!v74Z00C<!t{|=!t{+ta985FmtFp4midw!wq>Z01C:!t`m!tX$3Lib3Arr6u32arr!t-x5Image5psegsC56Stdlib6ZArith6BinInt1Z3addC!{0@;bv_unsigned!vD@3!zjG1!y125Logic2eq!yK>3nat00C!{K<lengthK!se@2!sEA!te93and00!vZ<2le!sB>t!xCt4Spec6Prelim4znthC!~4~!~4+lib4wval!xj@2!xE9or!v]>3mul!sC=opp!sC=powC!ww8not!s\=sub!sC=lor!wwy!#3k$5CHR_f!u'9iff!tf<4land!#6M<prod00!u/t1P<!u+$_splitH6ffp_H3C!#9;~!#9;,8K_prefix!t?~!t?04K_pl!#3#;!#<3&1K!wMA!#8tx4Exec3evt!#;\~!#;\5;!v='ost!uOx6MState2MS!#;DxFrame3mkR!#:}@7Z_to_bv!z&~!z&3Ft!z&D2C9!t]m6Common8PropExec7seg_romC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK!#Do~!#Do31!#D1~!#D16fin!xp~!xp15K_pad!{[x2FP4frm0!xHA3Sem7reg_ge!~9y4Step8rw_cells!#65<list02I!~]xCells4cell00K!t0~!t0$1!t0~!t0%5!z\~!z\06K_jk40!{s~!{s3jk8!}1~!}14lz!t<~!t<4fx!#4y~!#4y52Fp!}#B!zk~!zk&2!yT~!yT53!|%~!|%512!t=~!t=537!t=~9F_fwritex5wfile!#P^~!#P^-2zb!#IQ~!#IQ2!#Z]yMem7mem_inv!#F@}5munch!#3K~!#3K53Wfp!uJ~5wmono!uJ~!uJ78hi!#?v$!#K5~stk!{@~5F_pad7got_ssp!t7~!t7%9ssp_guar!#F'x7ZBridge7zr_word!#XR28Zbitwise1Z<add_lor_land!#Xz;;land_nonneg!sK<:lor!sJ'4!sJ&9micromega;ZifyClasses7rew_!#Z:>6of_nat!smB5mkrel!#[@77iff_sym!t034Znat5Nat2Z7inj_iffK!#_F7eq01!t$3Peano2lt!s{>6inj_!sH@9is!vgC>pow_po!sN'!#a774True!#a9=:pow!sf+!vd4:ZM!vo,!s_$!z9$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sR66VarMap1t03!sD@2!sD@1I!sD?!v@75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKi!#b~>uni!t\?4kind!vD8!t|39!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!#n:<!v>%!uvG5!sJF6!tYE3!uKI!t`G3!y'<8B!sJ&!sH6!|8-CZ!sT$Checker_sou!y`?bool!#|@-!sF81!t@A=!t@0!sR6!|P&4find!#<M}=!#Ex-3<zboxed_intro!#u<;3orb!sC<4neg!#oB=eqb!#oB~8ALT_FORM!#x&9x!$#f~!vk26!vk%00!x,~!x,19!x,&eq!#=z78eq_ind_r!we=b2z!#tF=tb!uA~!uA047palt_eq!yC~p7INT_MAXI!t2~4flow!#umu!t1-:!#R+&en!#v|~!#v|+4!#m$~4v_or!#I[~eBinr64!$+w'_lit!t>~ge6zr_lit!#;5H5!#<#D7!#jqD5alu64K!sN@5Instr5aluop09!xA~c6alu!xC{8StepFast;sf_evt_stepK!$:nC1!#w0@D!#w0%_obligation_1!vmHinstr0:K!#t~G4tree02!sSO1!xk;?!s<2>!sc$!sE+:fetch_word!#@GA2!t0Z8is_ecallI!vFM!#r|A7DecodeC:d!s-$_any!y[~ast8sf_congTK!uzY>machine_result01I!snY=!sn'state00!#|q~7v_addiw!{xA9bv_!#6-$!sNA8bv_swrap!#}hH4sext!#4~H32!#4~M1!szFlow3!$$k~c7w!vx%!#3?M;!#[$<modulo!#JH59SatDivModCZ_mo!#\e&!#Y'B7div_mo!#]Z<3div!sC<=mod_pos_b!#MB?:comparison!#MH=!sL/2K!#Z\<!#j\x9LiaTuning9zify_doneK!#N{?!#YO/!#Q~D!#ZL%5!sOK7!sOK4!#>k=3Pol!#SCG7!#?XD!#?{E4!#N/75False!#F}u2SF;SFW1_lemmas:swrap32!#Lh:6!#Lh$!~K~c5v_lui!}u=shiftl!#6cDconcat!tx~c5b_lui!#4CM1!#GE~!#GE$or!#EW~6v_sltu!#8bD2w0!ub~ge:!tW%_b2z!t6x!$?o%6w0!#K8$!#;vK5!wE~c8alu!wG%!}6~5v_sub!uiN!#>9~c7!ui$ub!{<~c6!#C?$!y_x4StepD!#S%'!#L}&add!y?~!y?%add!#4KN8!sRN5!sRG;branch_cond03!#FEH6bv_lts!#Kc~!#Kc+!#QrA6!wn&!tZ~st<sf_!vF&pc!#;;<ltb_l!#YTySFModel;!za&of_Z!#@5D6!#>]79False_i!#}g=!uA$ge!se85proj2!#53~5!xA}!~H$F!~H7_r!#5x~7!~J&!#5x~6v_andi!$S<Abv_wrap!#91M:!#5[~!#5[$n!#5[H!#4[/2!#4[L!#q=v!#@w-;z!$/G$_lit!|B=!#uz+4Bool!s'$=negb_true!$-o?7eqb_neq!#nO~!#nO/:!uE$t_m33!tB~!tB19andn32_70!#Rs73and0!vb7>!vb$f!#5'$!$2T>eqb_eq!$Gks!#of31!t1~!t1&2C!t1x!$nb%7zrepea!$ooy!$jv%fmt_u!t0~!$d7'e!$ZSv!t6-9EPAD_FUEL!w[~im4zup!u>~Fp9CHR_minus!t4~p8CHR_pl!t3{!vK&2u8!~f<9ltb_spec!$zW<7reflect!$u[?ax!sC<8max!t1$!#U>~6v_subw!t1~c6w!t1$!#K;M=!#b&M!#`_C2!sGC3!#Sj~5v_sl!$z4<4lx!#}Q~dgeA!#}K-!$Gh$!t=~e9!uf$_b2z!#DKM4!#VV~!#VV$l!$$?~!$$?$b2z!#L?~5v_a!#ef~!#J~&nd!}`N3!#S:~st7sf_btg!$yy~eC!#N~&!%4X,C3!#Lm$7tactics<f_equal_help!#Dl'5Lists4List9nth_erro!$87<6to_nat!#G0~!#G0/8sgtz_max".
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



  Hypothesis L_aec :
    forall m (x1 x5 x6 x7 x14 x15 x16 x17 x19 x26 x31 : word) fc K
      (ws : list word) (big : list Z) (lo a r rp z zm e p2 t2 a8 palt : Z),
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
    Z.lor t2 32 <> CHR_f ->
    (let? len := fmt_fp_len t2 (1 + p2 + palt) e in
     match len with
     | Ret v => Some (o0, v)
     | Cont (l, ebuf0, estr) => ffp_H4 o0 w fl t2 p2 (K_prefix K) (K_pl K) big a r z l ebuf0 estr
     end) = Some (o1, ret) ->
    evt psegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) (Z_to_bv 64 (-1)) (Z_to_bv 64 2147483647) (Z_to_bv 64 (p2 + palt + 1)) (Z_to_bv 64 70) x14 x15 x16 x17
               (Z_to_bv 64 p2) x19 (Z_to_bv 64 388408) (Z_to_bv 64 e) (Z_to_bv 64 rp)
               (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) (Z_to_bv 64 (Z.land t2 18446744073709551583)) (Z_to_bv 64 (Z.lor p2 a8)) x26 (Z_to_bv 64 p2)
               (Z_to_bv 64 fl) (Z_to_bv 64 t2) (Z_to_bv 64 a8) x31)
          (K_Ft K) (Z_to_bv 64 0x28fb0) fc None m (seg_rom psegs)).


  Hypothesis L_bb4 :
    forall m (x1 x5 x6 x7 x10 x14 x15 x16 x19 x26 x31 : word) fc K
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


  Lemma L_a98 : forall m (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x24 x25 x26 x27 x31 : word) fc K
      (ws : list word) (big : list Z) (lo a r rp z zm e p2 t2 a8 : Z),
    midw K m fc 0%Z ->
    u32arr psegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    length big = 128%nat -> (forall i, (lo <= i < zm)%Z -> znth big i = wval ws i) ->
    (forall i, (zm <= i)%Z -> znth big i = 0%Z) ->
    (0 <= lo <= a)%Z -> (lo <= r)%Z -> (a <= zm)%Z -> (0 <= z <= zm)%Z -> (zm <= 128)%Z -> (r < zm)%Z -> (r = 0 \/ r = 122)%Z -> rp = (bv_unsigned sp + -1056 + 4 * r)%Z ->
    (forall i, (0 <= znth big i < 1000000000)%Z) ->
    (-2^20 <= e < 2^20)%Z -> (0 <= p2 < 2^21)%Z -> (0 <= t2 < 256)%Z ->
    (a < z -> znth big (z - 1) <> 0)%Z -> (Z.lor t2 32 <> CHR_f -> z <= a -> a = r)%Z ->
    (0 <= a8 <= 8)%Z -> (a8 = 0%Z <-> Z.land fl 8 = 0%Z) ->
    ffp_H3 o0 w fl t2 p2 (K_prefix K) (K_pl K) big a r z e = Some (o1, ret) ->
    evt psegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 p2) x19 (Z_to_bv 64 388408) (Z_to_bv 64 e) (Z_to_bv 64 rp)
               (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) x24 x25 x26 x27 (Z_to_bv 64 fl) (Z_to_bv 64 t2) (Z_to_bv 64 a8) x31)
          (K_Ft K) (Z_to_bv 64 0x28f5c) fc None m (seg_rom psegs)).
  Proof using J256 L_aec L_bb4.
    ltac2:(KReplay.run1z (kr_t_F_fmt_fp_ta98 ()) [] "#6Xop%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip'2p'3p'4g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q!sP%<O1S1=O1S1>pB1000Q1:!s%X!sz%!tB$?O1S1@g002]S1Ag004LS1BQ1:O1Q1Bg004lS1CO1Q1C!s%>g005JS1Df<fPf=g007>S1EO4g007\g009<S1FfQg00:]S1Gg00;:S1HQ19p,2spO2S1Ig00;dS1J!vU5<BS1KQ!vG%LO1!s$-2S1Mf<!t6$<gS1Ng00=AS1Og00=`S1PQ1:f=O2g00>@S1QQ!s%~!s%~!s%~!s%~!s%3g00>_S1R!{f%SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1Z!xS%S1[!xb0!s$HS1\!s/']O1!s$~!s$vS1^O3Q1NQ1OQ1PQ1Cf=O2Q!s;%Cg00?>S1_g00?YS1`f>f0!{G$@5S1af0f9O2O2!sd$Cg00@QS1bf@f1!sJ$B3fAf1O2O3!#3F$i201ipB1120!}~$`f:f0!sd'Q1b!sT%Q1E!sW'!sR'_Q1`Q1Ef?O2Q1`f?f>!tD%`f@f>!s/'<O2!sP,!s<&>f=!sP'>g00C`S1c!~F$8O1S1dO1S1eO2Q1afBf?!u&$D>S1f!t`%fC!tY$!s3,!sa%K!s+'!s%%!#6_%gO1S1hO1S1i!s7%jO1O3!uS'fCQ1GQ1Mg00DXS1k!sr$4O1S1lfDO2O2!w3$!u5+Q1bfIf0O2S1m!tm$Q1m!tM'!s%;K!s+-!tn+!t}22!u112Q!u,%nO1S1oO1!s$V2O2!wk/g00E5S1pg00ERS1q!u''!vC&r!u;-K!s?/sO1S1tO1S1uO1S1vO2S1wO1S1xfB!wf&Q1w!x9%!xQ'BO2S1y!sB&qQ!t'&KQ!sn%zO1S1{O2S1|!s]+!sS'!tR%!xl$}O1S1~!sH%afJfG!xs$EoS20!zU,Mg00FHS21fH!sc$3!uo%!y4$O1!#;b%!sW'g00FeS22fD!sR$7O1S23!s|$GBS24O3O1Q1`fIfL!y3+MfL!{X-00!{X-D!z{%!sr%5O1S25O2!st$HdS26!sg&E!zg-g00I=S27p,2flQ25O2S28!ty%!t>%;g00I[S29Q1BQ!#<Z%O2S2:O1S2;g00J;S2<p,2o0p,1w!sn$fGfHg00KbS2=fRO1g00MSS2>fRO1fPfNfMfKfIO<g00O@S2?Q2:g00ObS2@!t4-p,2o1p,3retO4O2S2AO3Q1AQ1Df0fhfUQ1EO4Q1NQ2;Q!tP4JfKQ2=f1O1Q2>f1O1fSfQ!tJ$LO<Q2AO3g00PBS2BQ1Fg00Q`S2Cp,2m0!t}$S[S2Dg00U:S2Efig00VYS2FQ19Q1MO2S2Gp,2gpp,2tpfhfgffp,2spQ!sI&GQ1MQ1kQ1lfR!}f$2fefdfcfbfaf`f_f^!sP%fLO2f]!s\'c!}V1!};2!}\2!s%%sO1S2HO1S2I!}1AS2JO2S2K!tF&MO2!s0&P!s0'!u+0O!u+&\f[fZfY!sH%!vx$O2S2L!sb&K!sl+JO2fXOOg00W?S2Mf2O1!uL4K!u71!s8/!s5%uO1S2NO1S2O!u''P!s,%Q!uE22S2RfWg00XlS2SQ1!zK$Tfjg00YNS2UQ1FO1O7O3i212HHpB1121i222MV!s2$2fS!z#$=O1S2VQ!s%2!#Dl3[2Q11!w3&WQ1:O2Q1Dg00[^S2Xf;f:f9f8f7f6f5f4f3f2f1f0O<p+01@fl!zf@afbQ2=Q2Xf<!so9O<S2Y!{+$Q2YO1fj!z,$efc!{,&Q1_g00]MS2Zp+01Bg00_AS2[Q2Xf=!s{9O<S2\O1O2!sb%`oS2]fnO1Q1_Q10Q2WO1S2^!#4Q'Q1HQ2W!#<i$c!#6-$2_O3O1S2`!sH$:g00bLS2aQ2MQ2Xf?f>!tI7O<S2bO1f1O2Q2ap,1Ff!x8$c!#>/+31k!wf$!uL&c6S2dQ1F!uO$!z^$IQ!#HQ3!yT$5O1S2eO1S2f!y=1gg00dYS2hg00e9S2ig00f[S2j!z]'EO2S2kO1S2lQ2hQ!sG$h=S2mQ1]g00i_S2nQ!vM&!sF$Q!sb'p,1wO2O1S2o!s@5t!s@%p!s@'mQ1Yg00kNS2q!su5LO1S2r!s7-KO1S2s!s}2g00m<S2t!sf$S2uO!|t$!sI3njS2v!sI&w!sI6!y`$!sD$x!sg810XS2yO2O1g012JS2zQ2iO1O3S2{O3!s$64Q1_Q!wnA!~S2!#=]$2|O1S2}O1S2~!w{030!wP'12jQ!wc$31!vg-Tg014LS32!vg+!tq'!t\@!#6K'2Q!t?33!t+-[g016:S34!t+5!t&C!s+-!uS$35O1S36O1S37!t=/8!t=-\g017iS39!t=9g019XS3:!t?%2yp,3fl0p,2j1p,2j2p,4lbfwp,1Bg01;CS3;p,2o0O1p,5junk0O9!~6$!#DZ&2=!xl%3<O2Q1`Q3<Q1c!t}&=!#A2'!sT+x!sL%2x!#@Y0!sI/u!#EJ$2u!#B6,8O1S3>O2S3?!sW+NQ1CQ2w!vT$c!#8H02!s/1K!sg$!y;$3@O1S3A!wu-!s<$BQ3<!#G,$!tU&g01<nS3C!uS&D!tb%3D!#D6%!s$9Q2BQ1FQ!#>7'Q2DQ2E!w1&!#=x,p+01A!#7t$~!#=~:j!sy%f}f|f{fzfyfxfwfv!#;f%dO2S3EfuQ!#<p'e!#<&'hO2S3F!sy6g!sy&tfsfrfqQ!#<f'cO2S3G!s3&bO2S3HfpOOf3Q2RfoQ2Tp+01CQ!#;N,f1Q!#8n$DQ2[Q2b!#8L%Q2]fq!#8G$2^Q!#7u&Q!#7p'BfAf@!#7v4O<!#7m&c!#N:/3!|-0EQ2g!{O'l!{X-]Q2nQ2X!t#7f6f5O<S3I!#5v-!#6\'!#6K/Q2qQ!sN1!#6>'!#662Q2t!sQ$S3J!#5f7v!sD&K!#6+9!sD%L!sD%!#5ZFEQ!#4q&Q!#4g0Q32!u'+!#4b;EQ!#4>0Q34!s[5!sY4!#3Z/Q39!sY:!#3P$E!#3P@Q!#3KE!v3%M!#3K%MQ!#3C53L!sD&L!#3C;3J!}_&JQ!#3023KQ1GQ3BQ3M!~H0Q3C!tK&N!sb&N!~CA!{M%r!{M>C!{O9!{MIF!{MB!|P8f6O<S3O!{MJO!{MMOO1S3P!{M;!sD$Q!{M;!sD$R!{MMF!{M@O!{MBF!{M7O!{M@F!{M7O!{M=F!{Mf!v3$S!{/&S!{M8R!sD&R!{M=P!zi&P!{M5Q!{M'S!{M5!tK$T!sb&T!{M>!#:h<F!#:h3!s=$Dp+01C!#:k:n!s|%p+01Bp!#;C,!#:|&Q3Ffy!#:j+i!#:j'lO2S3U!sx6k!sx%!#;[$fu!#:j+gO2S3V!s3&fO2ftOOf7Q2Rfs!#:g%G!#:g/0Q2]ft!~'>FfEfD!~15!~'II!~'BD!#328O<S3W!~'JW!~'MWO1S3X!~';!sD$Y!~';!sD$Z!~'MI!~'@W!~'BI!~'7W!~'@I!~'7W!~'=I!~'f!v3$[!}e&[!~'8Z!sD&Z!~'=X!}G&X!~'5Y!~''[!~'5!tK$\!sb&\!~'?!{A;G!{C9!{AIJ!{AB!|D8f:O<S3]!{AJ]!{AM]O1S3^!{A;!sD$_!{A;!sD$`!{AMJ!{A@]!{ABJ!{A7]!{A@J!{A7]!{A=J!{Af!v3$a!z{&a!{A8`!sD&`!{A=^!z]&^!{A5_!{A'a!{A5!tK$b!sb&b!{A<!#:D<J!#:D3Ip+01Hp+01G!#:D:r!s|%p+0!#G+%p!#:w+!#:X2Q3Uf}!#:P+m!#:P'pO2S3c!t+6o!t+%!#O5&!#:P+k!sb+jO2fxOOf;Q2Rfw!#:M%K!#:M2!~$7IfH!~+7O<S3d!~'GM!~'B!t+8f=O<S3e!~'Je!~'MeO1S3f!~';!sD$g!~';!sD$h!~'MM!~'@e!~'BM!~'7e!~'@M!~'7e!~'=M!~'f!v3$i!}e&i!~'8h!sD&h!~'=f!}G&f!~'5g!~''i!~'5!tK$j!sb&j!~'=!vC/N!zN?3d!z1Jd!z1MdO1S3k!z1;!sD$l!z1;!sD$m!z1MN!z1@d!z1BN!z17d!z1@N!z17d!z1=N!z1f!v3$n!yk&n!z18m!sD&m!z1=k!yM&k!z15l!z1'n!z15!tK$o!sb&o!z1:!#94<N!#943Mp+01Lp+01K!#94:v!s|%p+01Jp!#9g1!#9H5Q3cp!#aO$!#9:&q!#8V'tO2S3!t27s!t2,!#MY+!#9@+o!sh+nO2f|OOf?Q2Rf{!#9@%O!#9@2!y6'P!#8LAKfJ!#9X6O<S3q!}AJq!}AM!sQ$!}>9!sA;>!sA-!}8GQ!}8?2XfL!ui9O<S3r!}UBQ!}U7r!}U@Q!}U7r!}U=Q!}UfrO1S3s!}7&s!}U72>!sL&t!sL&t!#ky<t!sQ&!#l%%3u!}e42v!sI$!}j's!}j5!sg$v!sg&v!}j;!vV/R!x4BM!x69O<S3w!x4BR!x47w!x4@R!x47w!x4=R!x4fwO1S3!#pa%3x!x4;!sL$y!sL&y!x4@!sQ$z!wK&z!x48w!x4,x!x45!sg${!sg&{!x48!#6v<R!#6v3Qp+01Pp+01O!#6v:zO!#5j'Np!#7Q1!#725Q3!t#$F!#6v+u!#64'xO2S3|!t26w!t2,!#J32!#6|+s!sn+r!#7I%OOfCQ2Rp+01@!#7&%S!#7&:T!{3BOfN!{77O<!{0BU!{062XfP!sw9O<S3}!{M@U!{M7}!{M=U!{Mf}O1S3~!{#&~!{M;}O1S40!sL%40!{M@!sQ$1!zd%41!{M8}!{M,~!{M5!sg$2!sg&2!{M9!vT/V!wL9Q!wN9O<S43!wL@V!wL6!sY9!wL%V!wLe43O1S44!v~&4!wL:!sL%5!sL&5!wL?!sQ%6!vc&6!wL743!wL+44!wL4!sg%7!sg&7!wL6!#3q<V!#3q3U!}<$!}Z$!#3q:~O!~e+!~3$!#4L-!#4,5Q3|p!#W2$!#3q&y!#3%'|O2S48!t26{!t2,!#Dp2!#3q+w!sn+v!#4D%OOfG!#3q%D!#3q%W!#3q:X!zK9SfR!zO7!#3h3!zH1Y!zH62XfT!su9O<S49!ze=Y!zef9O1S4:!z?&:!ze;!sL$;!sL&;!ze@!sQ$<!y|&<!ze89!ze,:!ze5!sg$=!sg&=!ze7!vo/Z!vo9U!vq9O<S4>!vo=Z!vof>O1S4!$Qr$Q4?!vo;!sL$@!sL&@!vo@!sQ$A!v-&A!vo8>!vo,?!vo5!sg$!$Mp$Q4B!vo4!~T=Z!~T4Y!{w$!|=$!~T:p+01CO!}K+Vp!#321!~k6Q48p!#PU$!~W'}!}g'p+01AO2S4C!t89@!t8,!#@W2!~],{!~]+z!#30%OOfK!~]&H!~]&[!~];\!yw9WfV!y{7!~]9!yt%]!yte2Xf!tI:O<S4DO1S4E!yk&E!z9;!sL$F!sL&F!z9@!sQ$G!yP&G!z98D!z9,E!z95!sg$H!sg&H!z95!v:+^!v:hY!v<9O<S4IO1S4J!ul&J!v:;!sL$K!sL&K!v:@!sQ$L!uQ&L!v:8I!v:,J!v:5!sg$M!sg&M!v:2!}K=^!}K4]!ze$!{'$!}K>GO!|9+Zp!~%2!}_6Q4Cp!#K&$K!}A,B!}N/EO2S4N!t;9D!t;,!#>42!}N+p!}v%!}Q&~!}|&OOfO!}Q&L!}Q&_!}Q2!yH%`!yHh!$S$%!yN3O<S4OO1S4P!xz&P!yH;!sL$Q!sL&Q!yH@!sQ$R!x_&R!yH8O!yH,P!yH5!sg$S!sg&S!yH3!uS5]!uU9O<S4TO1S4U!u,&U!uS;!sL$V!sL&V!uS@!sQ$W!tj&W!uS8T!uS,U!uS5!sg$!#}r%4X!uS0!{s=b!{s4a!y2$!yM$!{s>KO!z^+^p!|Q2!|/6Q4Np!#G+$!{s-F!{s/IO2S4Y!t;9H!t;,!#;P2!{s0D!sw/C!|L&OOfS!{v&P!{v&c!{v2!xd2_f^!xh7O<O1S4!$&>%4Z!xa:2X!$]w$!sh5O<S4[O1S4\!si&\!x~@!sQ$]!x=&]!x~8[!x~+2=!s4$!y'5!sl$!#{\%4^!y'1!u05a!u29O<S4_O1S4!#|p%4`!u0@!sQ$a!tB&a!u08_!u00_!u07!sl$!#}&%4!#}&-!{3=f!{34ep+01d!xb$!{3>O!yv,bp!{i2!{G6Q4!{@$Z!{30J!z:/MO2S4c!t;9L!t;,!#982!{30H!sw/G!{d&OOfW!{3&T!{3&g!{3<!xA$!$eJ,!xE/!{3%d!x>&d!x>?2X!$f90!sm,O<S4eO1S4!#wP%4f!x[8e!x[0e!x[7!sl$g!sl&g!x[/!t[5e!t]9O<S4hO1S4i!sm&i!t[8h!t[0h!t[7!sl$!#y7%4!#y7+!z6=j!z64ip+01h!we$!z6>S!xy,fp!zl2!zJ6Q4!s=$^!z60N!y=/QO2S4k!t;9P!t;,!#7S2!z60L!sw/K!zg&OOf[!z6&X!z6&k!z6<!wl$gff!wp7!z6%l!v{&l!wi72X!$mh$!se5O<S4m!x-0m!x-7mO1S4n!t1&n!x-,!t32i!t59O<S4o!t30o!t37oO1S4p!t3&p!t3&!y9=n!y94mp+0!w`%k!y9>W!u2%S4qp+01jp!yr2!yP6Q4kp!#=o$!y<-RO2S4r!s6,UO2S4s!tA9T!y?,!#5_2!y?0P!y?/O!yp&OOf_!y?&\!y?&o!y?3!wJ-kfj!wN7O<S4t!wJ0t!wJ62Xfl!sh9!y|%!#r|%4u!wd'1_g01>[S4v!#QQ$2!s;+@<S4wg01A]S4x!x'$!sE%3!sE%CPS4yQ1F!s@2!#RB'22!vc$!$kd3!$tD/2S4zg01E1S4{fmO1O4!t'%FiS4|!sn+21!sn$!%$L4K!s214O1O1S4}!s,%~!$aW0O2S50Q1M!#^z022g01HHS5!#zo2g01J1S52!#zo$!#T$&S53O4!uY/5!$ky+p,6canary!sW14O4O!#?F+!{s;22!{s321p+020!yD$!{s>[!zX,np!|Q2!|+6Q4sp!#>T$!{p-V!zt/YO2S55!t;9X!t;,!#7>2!{m0TO2S56!s6,SO2S57p+01aOOfc!{s&`!{s%23!{s0]Q!zI+4!#4O$4wQ!z?-5!y}%!z:15!z:25Q4zQ4{fp!yi&Q!yd+5Q!xt75Q51Q!xJ15Q52Q!x+2!t[46!t[76!t[26!t[&q!t[46!t[86!t[56!t[3!y_=6!y_45!vj$p+023!y_>_!xJ+2!s'$!z=/!ys6Q55p!#=}$!y_-Z!y_/]O2S58!t;9\!y_,!#7a2!y_0XO2S59!s6,W!z;&OOfg!y\&d!y\&7!#6Q1!wo18!wo79!wo29!wo&t!wo49!wo89!wo59!wo4!tD4:!tD2:!tD&u!tD4:!tD8:!tD5:!tD1!y3=:!y349!v<$!v_$!y3>c!y3,6p!yi2!yG6Q58p!#=w$!y3-^!y3/aO2S5:!t;9`!y3,!#4|2!y30\!sw/[!yd&OOfk!y0&h!y0&;!y03!wU0<!wU2=!wU&x!wU4=!wU8=!wU5=!wU2!sU/>!t,&y!t,4>!t,8>!t,5>!t,/!xZ=>!xZ4=!uf$!v1$!xZ>g!xZ,:p!y82!xn6Q5!sL$2!xZ0b!wa/eO2S5;!t;9d!t;,!#3w2!xZ0`!sw/_!y3&OOfo!xZ&l!xZ&?!#k892@!w>&{!w>4A!w>8A!w>5A!w>0!si/B!si8B!si5B!si,!x#=!$y_32A!u8$!uV$!x#>k!vj,>p!x]2!x;6Q5!s=$6!x#0f!w-/iO2S5<!t;9h!t;,!~k3!x#0d!sw/c!xX&OOfs!x#%20!x#&C!}[3!vz'D!vz8E!vz5E!vz-!sQ/F!sQ5F!sQ'!wK=!$jB3!s=%D!tz$!wK>o!v6,Bp!x%2!w_6Q5!s-$:!wK0jO2S5=!s6,!$W@'!t;3l!t;,!}\3!wK0h!wK/g!w|&OOfw!wK&4!wK&G!|L;H!vb5I!vb'g01K\S5>!v3$O!%8@$`Q1EQ1I!#K3$1I!#R1%S5?eQ5?Q!sR$fw!sR/2y!sR%2y!sR&g01MAp!#?_&lO!%Nb'GQ22!s>/S5@Q!uj$!s8+O2Q!$'4$!sI,AO3g01Mip!#3d&!vq$6!tK'7!s>/O2Q1f!s@%!s=$O2!s3,mO2S5B!tn&NNp!#4`&n!su02!s>/!zL%!sh'20!su/nO2S5C!su&O2S5D!u\$!%Rd%!xE$O2S5EQ!%S#'Cg01OYS5FQ5EO1S5GQ1eO3S5Hg01P9S5I!sd$C!sm%O1Q5F!s]%O1!s?$Og01P^!vi&5Ff1!sI$f0O1!t-&Of1f0!vK$Q;!s1$2O3i241ypB0124i251x!s1$5S5JQ5EQ5Gg01Q^S5K!sy$GO2Q1^Q1eQ!s7%!#8K$L!%@G$kO4Q5HQ!u\0:!{m$O2S5M!u\-Q5FQ5MO1S5N!uW&OQ!uR?5JQ5MQ5N!tD&5N!tU,!tJ&mO4Q5OQ5Dg01R8S5P!tL$=!#q~'2S5Q!%[&U!s%~!s%~!s%~!s%a^!#Tb1!s$~!s$~!s$^S5!#wr%5FQ5QO1S5SQ1~O2S5T!{g,5P!{b$ag01RPQ5QQ5S!{_'SO2Q5RQ1~!}6'~O2O<p,4J256O4S5UQ5Tg01S2S5V!#3m+<O2S5WO1!#4p%5FQ5!$vu$!sK+,2o1O2S5XO1S5Y!sN-!s7$ZO2S5[!sT0!|a$\O1S5]!sT-!s7$^O2S5_!sT'!~`$@O2S5`!tO0`!tO'!u~%a!sA'SO2S5bg01SWS5c!%Yl,KQ1hO1S5dO1S5eO1S5fO2S5gQ1aQ1EQ1rO2S5h!sm'!#kf%1E!%?I%!sS%iO2!%XU-S5j!#:k&!sd$kg01T?S5lg01T[S5m!s`%f1O3pB0000i262HapB0126S5nQ5kQ5l!tA'!t'/!sF$oQ!u7%23O2S5pQ!tl+23!tl2!sH%q!tl3r!t/&!tW%23!tW,!tQ's!tQ1q!tQ3t!tQ&1{O2S5u!tQ,1{!tQ,|!tF3v!tF01{!tF5w!tF0!sh0!sF$x!tF'vO2S5y!tF-v!tF,w!tF3z!tF1v!tF5{!tF1w!tF3|!tF&3>O2S5}!tF,3>!tF+3?O2S5~!tI060!tI03>!tI461!tI03?!tI262!ui'cQ!zb$63O2S64!tQ,6!xd3!sH%5!u|266!tY06!xd567!tY0!sh0!sF$8p-0p-!%iz$!s%-2hg01U?S69g01UkS6:g01VWS6;!#?`$W@S6<!sR$WO2S6=Q!s?$Q!s:&VO2S6>!s4'RO2S6?O3S6@O3g01WiS6AO2S6BQ2hQ69Q!s/]zQ69!$S/%!s$-Q1B!s>$g01XUS6!uG$!s+:g01Y3S6DQ1Cf5O2f5g01YQS6EQ1CO1O4S6Ff5Q!s5+!s202!s2-1!s{'!s8%f3!s625!s65!tB$4O2S6GO4S6HO4O!#Gj$YoS6I!sM$g01ZMS6Jg01[1S6K!s;'[\S6Lg01\;S6MQ6Mg01\[S6Ng01];S6OQ!sQ&Q6LQ!sG$Q!sB%_S6P!sB:^CS6Q!v/%^nS6R!x$$EO2S6Sg01_QS6Tg01`8S6U!sA$!zN$V!t~$`[S6WO7S6Xg01a;S6Y!t27Q!tI9Q!tD$Q6SQ6TQ!t&&!%kR%2S6ZO4Q!t&%[!sfNK!sf+\!sf+]O7O7Q2SQ6MO1Q6J!sr9O!u0b7O2S6^!tC&g01a_S6_!sc9[Q!tbJ!tK>g01bCS6`!tV$VQ6^!|n$bfS6aQ!s<&ZQ6\O3S6b!tc&!uyx\Q6aQ6S!w3+c!sVB!vK$5dO2S6d!sa0!tnF!ys:]g01cMS6e!sE7f7O6S6f!t+][Q!t#:8O6S6g!t#/!sh:X!v1BV!y\$!wl'O7O8!s$,g01d1!sc,NO2S6hg01dSS6if0f2Q5Kg01eES6jg01eeS6kO2S6lQ1NQ!s9$fEf0f2O2Q6kO3dg01g!&-T$Ef1O3S6mO4S6ni274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1pB012:i2;4__x2!s4$;i2<4__x3!s4$<i2=4__x4!s4$=i2>4__x5!s4$>i2?4__p!sl%?i2@4__p!sl%@!#:99!#Sd%f0O2S6o!#SZ'f!~P$p!s3&2O2S6qO2!#T=,f5!#U#$6q!s6&3O2S6r!#TG$!#VQ%f2f6O2Q1Gf3!#7B$sO3Q!%u2'5!%|s-6!%tw'!tO'6O2S6tf9!s:%6tf;!s0'Q1`f6Q1Gf7f8!#ZH%!#=^,!s+>12:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@f0Q1ap+02FQ1|O2Q1`p+02DQ25O2!#W{$2!#_%$O2Q!#[b$D!sT%!#WH$!sB'S6ufEfFf!#Y&+op+023O=i2A7__arith!xl$Ai2B8__sat257!s8$Bi2C!s8'8!s8$Ci2D!s8'9!s8$Di2E!s8&60!s8$Ei2F!s8'1!s8$Fi2G!s8'2!s8$Gi2H!s8'3!s8$Hi2I!s8'4!s8$Ii2J!s8'5!s8$Ji2K!s8'6!s8$Ki2L!s8'!u&%Li2M!s8'!u&%Mi2N5cstr!t7%Ni2O!s5$!tX%Oi2P!s5$!ty%Pi2Q!s5$!uB%Qi2R4cstr!s4$Ri2S2J!s@%Si2T3LW!s3%Ti2U3LB!s3%Ui2V2H!su%Vi2W2H!s>%Wi2X1H!s1$X!#^Z+5!$Z1%5@Q5A!#[s%gPQ6j!#8Z$iFS6vg01icS6wg01jAS6x!x4$Q1EO2O1Q6wQ6xQ!%}#%g01j^O2!sB&S6yO2!$:H&Q1En010!s#$20000O1g01lCS6z!}<%g01l]S6{f0!tL%Q6v!t'%p+020!t=+!sy@2i2Y1!#M8$YO2Q!t%'Q!s|:1!s|J!sw%!#fN<!%+>32Mp+02Lp+02K!#fN<27!#e9+Jp+02Ip+02Hp+02G!|R+!#g@,!#e='21!#g'%!#fX-22!#e_,!}\%!tB74!tB,!#ge2!#fU-20!#fU-o!sW%=OOp!$tZ$Rp+02<!#fX%!%+f2!w7=3!w7Jg01nOf1!sh64!shHS6|f0!#6U'1Q6|O3g020BS6}!sx$!s~45!s~H!ye$!sz$0g020`S6~g021=S70Q!#es'6!w,,1O3i2Z4palt!yZ$Zg021Zp!#o>&3!&-D$!#ep4=O2S71!#c:171O1S72!#c:$73!#c:B71Q72!#ZH%72O!#c:2oO4S74Q73!#da5?O2S75!tM35O1S76!tM&7!tMD5Q76!tM'6!tM321O4S78Q77Q5UQ5TQ!#[w-@O2S79O1S7:!#4T&FQ!s7%;O2S7<Q5YQ5[Q5]Q!#[01DO2S7=O1S7>!s`-!s7$!uJ$@Q5aQ5bQ5gQ5jQ5nQ5oQ5pQ5rQ5sQ5tQ5uQ5vQ5wQ5xQ5yQ5zQ5{Q5|Q5}Q60Q61Q62Q64Q66Q67Q68!#?1%!#PB%!#P2&!#NF%1O2S7AQ!#N6%!#DMRX!#DM:3O6!#DJ-XO8S7BQ6hQ6npB212!#9}$!#9q$9!#B#$!#A?$S7C!#A1&_Q6of1O2Q6p!#>U3?S7D!#>:'J!#YS$!#4N&7O!#:b$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#9f$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$UQ!zp%!yO/7:Q!y#27>Q!xWsQ7CQ!v5%`p+02HQ25!v5%H!}}$!v5~!v5Hp+01]O6f2f0O!#E/&2Q6~Q!#4E-!#3x$!#4E&Q!#5_:6!#5_-S7E!#5b@_Q6oQ1`f!%&,/S7F!#5D$Q7EQ6j!t3$!#Fk%!t>$!sT,!#8I4!$D`,!sR%1!#83<7G!#@J$7G!tL/i2[5E!#6p$112[!$F?&f4!sK+!#5I,79!#5<-7;!#54%H!#54C9Q7;!#54&;!#5432O4S7IQ7!#t>6BO2S7J!#6[2JO1S7K!tM&L!tMDJQ7K!tM'K!tM44O4S7MQ7L!#6[5CO2S7NO1S7O!#5y,NO1O2S7P!#6X;GO2S7QO1S7R!s]-!s7$SO2S7T!}#r!#6R3!#]|$!#6M+!#[X\!#\w$!yG'S7U!#Vc&7V!sfA7UQ6TQ!sV+O7!#6u:!$$5,!t5,W!s9$!{2'!zn,f!#Hm$!#3C~!#3C@B012[!|3,EO3Q!zz%!yY/7OQ!y427RQ!xd~!xdt!#\9'7XQ7V!x&HEO2S7YQ7W!wk~!wkPi2\1bn0112\00020101f2O!#OQ$\f3f1O6Q1_Q6rQ1`f3!y{/!#8=;7!#FvN2;Q6jQ2;Q70Q21Q21g023KS7!%n:,S7[f0!#;b$8O2Q2?Q2:Q!&LU30Q1J!sW%4O2S7\Q1;g024oS7]Q29Q29!t?$!sY%O2S7^Q1CO2S7_O1S7`Q2;g026RS7a!u9&G!s%$!tR%!tI&!tT'9O3Q7]Q7_Q2;f0!t_<f0!tY%bQ29Q!t>$!sV&!tY/Q2;f1g0289S7c!s]$!&FW'p!$69&>p!$xQ-!#XV%p+02Cp+02Af1f0f2O>i2]2p1i2^1li2_5ebuf0n200112]00012012^12_i2`2p0i2a4estr!sH&`!sH']12ai2b3leni2c1vn10112b00021012c1012`Q2SQ2:O1S7d!sF%5!sF$!sO%!xV01Q2AO3i2d1z!z/$dp+01Df4f2!#?=$!xn27[f4!w'%7O2Q!x4$Q!wd$Q!w_%6!w_57O2!sZ'8!w_1!w@FQ!w;7<!w@'!$|a+!#S:$!w6$Bp+02@!w;'!w#7!vq7!ve9!v]J!|y$:g029`!#ST+8O2S7e!s6,6O2S7fO2S7gQ1:Q1NQ1:f0!#T`%!#C6$9!vN&O2S7hO!#c~$\!}~%!sx$!#>\&!$Ko&22f0Q1H!s1$!t5'7O2S7i!#UH$Q!sl+d!sl,6!sl5!tJ$f0!sY35K!sK38!u?&O2S7jO2!tJ&!uL%kg02;AS7!wi$6g02=1S7m!t@%!#9S~!#9S>!#Nh5!#N^_!#kCER!tC$5O2S7n!#nN5!t&[g02>US7og02?<S7p!s<$!#@e$rO2S7qQ19O3S7r!tB+S7sO8!#P4@S7tQ!#II0!&_3$!s8$pQ1af!%L7&S7u!#PE-S7vf0p+02K!y#&!s|$!#;q~!#;q?!{T$6!zL'eO2S7wQ!zG%8Q!zB%8!zB~!zB~!zBU7oQ!y4%7qQ11Q1zO1S7xO3S7y!y1-z!zP+!y<G{!y<-af0Q!&gh$S7|Q!y,3}!y,%Mp+02:!y,~!y,P!#5B/Q7wQ7k!#5A$jO3e!sE&7g!s5%g02?_S7~g02@GS80Q7eQ7fO3S81g02A3!s6&!s~,81Q7jQ1:eO3g02BVS82!#gY1Ep+02!%P'32Up+0!#d{$S!#gV=!}4$O2S83p+0!#eZ$Qp+02Pp+02Op+02Np!#hK0!#8Y+9O2S84p+02J!#g\/:O2S85!s6,=O2S86!tN9<!tN'7p!#h|5Q2L!v/$ip+02E!#gQ$H!#gQ%!%PB%2!%PB'g02D@S88Q1?Q1c!&Ry3K!$pQ0!&g/1!sA+j!$@#%89!$@:38:!s95;g02DcS8<Q1?Q8;O2O3S8=g02EVS8>Q80Q88Q2WQ1cQ36O1S8?Q8<!s7&!sv$2O3!sI,4}O1S8@!sI-9!sI31iO1S8A!sI&8AO2O3O4S8BQ1lQ2Dg02FBS8C!yQ$!s+?g02Fo!&fu$8DQ2?!#TC%EO2Q8DO4!s8,MO2S8E!s;2SO2S8F!sv'!sf&Q87!sd&!sQ+,2gpO2S8G!tO1!t?-J!sY&S8H!s;,QO2S8I!sT6F!sT+J!t4-+02VO2S8K!uc7!sd-K!sd+L!u$'3O2S8M!u?37h!u?3+02UO2S8N!t'8Q85!t%+O!sX,OO2S8P!t'4e!sR+Q!$5e$Q2T!ws=!u6-L!s_+R!v~+s!v~$S!sT6I!sT+T!wV-t!sV$U!u=9!v@-V!so,PO2S8W!sR4!t\,X!vG,Q2GO2S8Y!u@>Q84!s`+Z!t4,RO2S8[!u>6G!sT+\!wU/TO2S8]!t0:6!sZ+^!sX,NO2S8_!wU4i!xZ+!s$%!#3k%!#4\$!$|s62QO1S8`O1S8aO1S8b!~o+2S8cp!#4J6O7Q5KQ1;Q1@O1S8d!tJ$@Q8=O2S8eO2Q1NQ8dg02G\S8fQ1FQ2RO2Q8eO3dQ5KQ6jg02H^S8gO2S8hQ!$/Y%2I>S8iQ8=O1Q8g!sR&1;Q29g02J>S8j!#RD$8kO1S8lQ2?Q8kQ2@Q!s?$Q8BQ1lO4O2S8m!tR&lg02JjS8n!s{&mO3dg02K[S8oQ1:!#3?$MBS8pg02NJS8qQ2D!z{=!s+%JQ8_!#3G$!ww,!y]+!#8d6=!#8d$!w_+S8rQ!#3J+LQ8[Q8\!s?%s!xN,WO2S8t!tI1R!t5?!%W`%O2S8u!tf2f0O2S8v!y[&wO4Q!#3d2!u70p!$Zt%8x!z7+yQ8WQ8ZO4S8z!~CF!#6a%S8{Q8SQ8HO4Q!}\,VQ8IQ!|u&!|j3OQ!#7/3p+02H!tW+|O4Q!#4f:!u3+>!w4+S8}Q8PQ!#4J&S8~!{y%IQ!{B%E!{B&X!#}9,2i2e1!#z-$eQ7~Q80Q84Q7iO3Q7hf0O5!#Qx'OQS90Q84g02Q5S91Q11Q35O1S92Q88Q92Q1EQ8<!s/%O2O3S93O2S94O2S95Q!#R72g02Q]S96Q1?!$d3$2:!#_K$97O2S98O2S99!#RH49!#QZ2!sh'f!$+D%2O2S9:Q!sb+!#Qc0!t>/9!sW-;!#Qi'8!t~$<!#JC%9!#JC%9!#}-5AO2S9=!#l&19=O1S9>!#l&$9?!#l&B9=Q9>!#l&%9>!#l&33O4Q9?!#mN5CO2S9@!tJ3@O1S9A!tJ&B!tJD@Q9A!tJ'A!tJ45O4Q9B!#mK5DO2S9CO!$XP,9CO1S9DO2!#mH;HO2S9E!sZ0EO1S9FO2!#wCr{Q!#K2&Np!~:%pB!#K2~!#K2U!zD'Q9<!zB+Q9;!#K:+95!s5%g02RDS9G!sU$9g02RoS9Hg02SWS9Ig02TCS9JQ84O1Q9G!}1$?Q93O3S9KO!s,$Lg02TkS9MQ84Q93!tY-9LQ9;!#Ke$Q!#K`2!#3x/sQ!#7A4!#6t3!#[S/!xa$8!#8V/Q8KQ8zO4S9N!#6O%!#4KBQ!#J-5K!#I}>!%;N0S9O!#Ij39PQ!#Ie$9P!#4O$Qg02VOS9R!#Ht,KQ2}O1S9SO1S9T!#IG+!sv$!#IG+!#Ib'8@!s<$!w<%U!#IB$!#8w6!#;N4!v_199!#@\,Q8tQ!vH5!#@h2KQ!#@P/9V!vg8!#@P$!#@H'9QO2S9W!#@H&Q!#@C$8cO2Q9WO3dQ!#@3&Q8iQ9Q!#@--!#?n4!ug$O4O2S9X!#?n&Q8n!s^%9X!su$!#?d%Q8pQ!#?ZG\Q8P!#?Z%N!y|9!#>K1>!#?Z1!w/-RQ8FQ8wO!#J,/XO2S9!#<z1{!t/?A!#?T'9Z!{^?;p!#Sb$!tZ0!|J2!#=V3<!sT+S9[Q8IQ8OO!#JzF!#Bw%S9\Q8SQ8L!#?]2[!#?]:yQ8]Q8T!#AOF?!tj-]!#AL&O!#H:'JQ!z1%F!z1&Y!#??-!#?:%!#4k&Q9HQ9IQ9JQ85O1Q!#4N$Q99!#?J'C!#sI$W;S9^Q1GQ97!#I:6!s%Y}!~i3!~o'_O1S9`!sD;aO1S9b!#ua%2Q!s6%cO1S9dO2Q!s@%!$=Z%!xm$f0!#?[+!#>m3BO2S9e!#=I2eO1S9f!#=I%g!#=ICeQ9f!#=I&f!$'q6Q9g!$-O,!#@+/7?!t5&h!$,$C=Q7?!$,$&?!t546O4Q9h!#>X5EO2S9i!#=|/iO1S9j!#>X=IO2S9k!sZ0kO1!#>Urg02W[S9l!#t3$p+02NQ1E!x3&S9mQ9!%^L%1EQ9m!s1,dO2S9n!s4'^!se,P!se/o!sO&pO2S9q!$S%-g02XLS9r!s_,O!s_,!tC%!'>h'9dQ1EO3S9sO1S9t!s<'o!sb$kQ9dg02XmS9uQ!t?&O2Q9pO!'UI'g02YJS9v!sE%Q5Kg02Z1g02Z!%mo%!uG&eS9w!$5q$9qQ1aQ9p!st&g02[=S9xg02[YS9y!u',Q!u'2S9zeQ9!$M#&1C!$ii$g02]BS9{!$k30TO2S9|Q6?O3Q6:!sB%g02]n!s-%^W!ur%O2!sI$S9}!se'=!sR+_@S9~!s1&iS:!$#h$!#~r%2S:1!t9'UO2S:2O3!s6'SO2S:!$k;&6A!vP$!$kc$!ts+!s~$Q:1Q9|O3!ts1Q!tY,>!s/&:2!sN$!sv0!$lR+!$-$+!$P6$DQ1Cf2O2S:!$kG,!s+5!sM$3O2S:5f3!$kz,!s2FO4!#mEZ!$h~BZQ7o!#sM%!x_$:6!#m:+:!$c-D!s=8g02`JS:8!$1,T:6!$e]06S:9!tR,!u?@`!s+-VQ6SO3!uM'bO2S::O3Q!$h\&g02`nS:;!t@'!$jR$LO!yh$ZO3!tL'8S:<!uxC!#pV,!#xjCag02aQS:=!w@&::!t:+S:>!$e:$!$HcE;!s+$!{`%!s%%!#wR+!~?%S:?Q9sg02b4S:@!$wK%:A!#3p%!~L$f2!#5/,:B!#4&'f4O2f3!#3s+!t'$qQ1af2Q1|O2S:CO2S:!#9p$Cf3Q21f4!sl$O3!$apFf0Q9u!#3w+S!tT/!#4e$Q9^Q!s1&!sH$f2f3p+02@O!$^}$A!#<w+RQ21!#7T/R!#6s2!tg%e!s_$V!s+$W!s+$X!s+$!#P4ei2f!$`H&!$b:$!$i,$!$KeN98g02bQS:FQ97O1!$H[&p+02:Q98O3g02d<S:G!#?e&Q1C!$\E6!#Dr;!s+%|Q8W!#H=%K!#E4,M!#`O&:H!#Gv,{!#a>:f0O2S:IO2S:J!#D_$:K!#HD0YO2S:L!tJ09\!#HD>B!#HD':M!tB8!#HD%!%E-$O2S:NO2S:O!#HJ+!#I[+^Q8[Q8y!uG%P!#H&D!#KG$S:QQ8SQ8R!#H&2F!#H&99[Q8N!#a9%!#InB@!#H&+:R!#In-S:S!#H,$K!#H,%G!#H,%Z!$^Y-!$13,:g02dXg02f:Q!#_~$1uO1S:TQ88Q:TQ1cQ9_O1S:UQ8<Q:TQ:UO2O3S:V!#FY$35O1S:WO2O1S:XQ!$3I31JQ9a!#<Y$Y!#_x'!#_<$:Y!#O\$!s1$Q:Y!#Wi+:X!s5&!#Wd,fZQ1?Q:TQ92Q:VQ2F!#ac'5O3S:Zg02gBQ:V!{S+:Q:ZQ:Y!#WLF!s+$!zj59[!wn$:LQ!xe'!v|D!#Vw3!#yd4!s/'!#JY+S:!'ty3S:\!#Vm%:\!w6%]g02hd!#Vj+2HO1S:^!#Vb+:!&'M&:VO2S:_!#VL;!u_2!yq%:!|q$`!uj@!#VA2!#VD$aO1S:a!u1+2S:b!z7:!#VI/:]O2S:c!#VI19VO2Q:c!#VI2:]!#VI@!ud$O4O2S:d!#VI-!s^$:d!#VIWT!|f$D!}E0DQ8u!#52'e!ve,9\Q8vQ8^!#4d0ZO2S:f!wB1Q!#4d>C!#4d+g!tA,!#4d4=p!#n7%:hO2S:!#ty+Q!#5{+}Q8F!x<$S:jO4S:k!#4gD!#7q$S:lQ8SQ8{!#4g2]!#Uk:^Q8K!#VC$!#Xh2!#4g3A!#4g,m!#6V+O4S:n!y}%LQ!yV%!&IT%2[!#Un5!~7$!#mw+Q90Q:OQ9!xn$!xU%!#42/!#da':h!#m=$:pO2S:qO2S:r!#m=0Q:!#@]$!#cl$:Q!sF+!#ly8!sU$!#lw&:s!#lw':OO2S:tQ7lQ:Ng02iPS:u!#9f+!#m/%<!#St+9C!#St-9D!#St$:v!#U'C!sS$!#U'%D!#St6S:wQ:v!#lu5FO2S:x!#VR1:xO1S:y!tM&z!tMC:xQ:y!tM&:y!tM48O4S:{Q:z!#UF5GO2S:|O1S:}!#Tm+:|!#3H$~!#UI;KO2S;0O1S;!#UL,!s7%2O2S;3!#m%|Qp!#af$pB!#m%~!#m%D!yT&:Q!xH%!w#/:}Q!vZ2;1Q!v2utQ!$BH&Op!$<A~!$<AM4!#p7<:t!#p7+:s!#?L,o!s5&!#bE4:O!#bE'S;4Q9MQ:O!#oh0;4Q:s!#?BL!#8z0:`!#8z%S;5Q:fQ!#7C&!#5ZC!#o>E2!s;337O1S;6O1S;!'j&+1S;8!#?Z3;9!#?Z%;9O2O3S;:Q!#oD'!$9x-!sa$!#o4,!sA'8?!s]%;!#o7$;<!#?i5!ug%!v:0QQ!#;44:r!#:r/:j!#<H$!vA/!#?t2KQ!#?l/;=!v`8!#?l1;:O2S;>!#?l1:bO2Q;>!#?l2;:!#?l@!ug$O4O2S;?!#?l-!s^$;?!#?lWHQ8[!#?l$!#<J+DQ9Z!v;'!ym+:Q!ym$}!#?i0[O2S;@!w61l!#?i>D!#?i';AQ8wO4!wu,9]Q8]!zw&!#?3D!#Ar$S;BQ8SQ9\!#?32N!#?3:}Q8t!#ML$!#OW1!#?34BO2S;C!#?6&;D!#A$&O!#m{'MQ!xu%I!xu&\!#m{G:i!#m{+:r!#m{/!#Up%:p!#Uf1!#;i&C!#C$%>p!%[v%;E!#lG69i!#>,/j!#<^$;F!#>,CiQ9j!#>,&j!#<^37O4Q;F!#l2,Q!#l2/S!t5&G!#l2CQQ7!%^k&7S!t549O4Q;G!#=j5HO2S;H!#kV-;H!#kV$!#=d9LO2S;I!sW0I!#l/,!#k:&!vs&!$_4$O!#\T-;J!#kD-;JO2Q!#k93!sd&Gp!$F#%!#Zm0!%?U0!#;jk!#k}&!tK&Rp!$AH$!#\:3!#kq&!sS/Sp!$FK%;K!ua/LQ!#_7&Q9uQ;L!#l6'^!s3'S;M!#_L,9v!s>%Q!#ky&!vC&!&c?%;M!sg+xQ!#kw&!tP&!|;$R!t}4S;NeQ;N!%Xe:!#j;&@!#i}6!#b:$YO2S;O!#j^26=O3!#jD+!sC&|Q:!%W^-!#kIA6>!#kI=!tJ%XO2S;P!#m8,>!#kTJ!#kJ:Ff5Q:5O4S;Q!%XX2!sG%H!s=/O!#k9E!#j=D!#geD!$a``!#id$UQ1CQ36O2S;R!s4&9SO2S;S!#iA+!%P@[f!tWA;SQ6TQ!$c-7!t6Qg!t6BRQ7oQ!$\o,!t6+!#jW&!#j[P!s+$=!s+$>!s+$?!s+$!%Ni9:?Q!#j\'!#jJ-!w:$T!#jM6`f2Q1Gf4f5!#FK%1_f8!%MT$!$dO'f:Q1af6!#ju$;UO!+EQ&5Q21f6!#jr>!%MpY`!%}H%!&h9%!s3%TO2!#kX'!#3X%V!s>&S;V!#5&-W!#kZ'T!sL$Q9^Q!s;&Q;Vf2f3fWp!%C^&CO<!wB$A!#<Y/Up!$VX%;X!#l%-Q;X!#l#~!#l#7!s+$!#ksT:qQ:FQ:p!#kn+Q:hQ:qO3Q:G!zh$EQ!#keWLQ8F!#Dk$!#B&+DQ:M!#Dk4lQ:`Q9]!#KZ$Y!#Dn+\O2S;Z!s|0;B!#Dn>E!#Dn+[Q:KO4Q!#EU':RQ8NQ8}O4S;\!#DqF!#Fw$S;]Q8SQ:QO4S;^!#Dt0K!#jj:]Q9Y!#]Y$!#K41!#Dt4CO2S;_!#Dt'`!#Fc+S;aO4S;b!#Dz$N!#Dz%J!#Dz%]!#jp=k4S;cg02lWS;d!vG&;EO2S;eO2Q!#]73!%;#1!{S$=O2S;fO2O1S;gO2S;!$vy'S;i!#^6%2k!sr+Q;c!su+;fO2S;jO2Q;!$wV0:!t>1!$wI$kO2S;k!s4&;eO2S;lO2!#MZ$mQ!t:&CQ1!zB$1N!sl2!$x9';!+6F$1!tD/!$x-%!z~&!sb4!%]?%!sZ3!#_O-!v8+;E!tb'nO2Q;lQ7lQ;EQ!#_<$!#H<$!#Xf%>!$5V5FO2S;o!#^&1;oO1S;p!#G;%q!#G;B;oQ;p!#G;%;pO!#^&6;rQ;q!#I\,!&3Y-Q9F!t8&s!#I\CEQ9F!#I\&F!t84:O4S;tQ;s!#HP5IO2S;uO1S;v!#Gz,!s7$wO2S;x!#HY;MO2S;yO1S;z!s`-y!w:%{!#_<|Sp!#t~$pB!#_<~!#_<K<Q!x3%!w#/;vQ!vW2;zQ!v2u!#_<+Q!tX$!#_<~!#_<O;kQ7lQ1EQ7m!}A$!v?~!v??!%<BY7!#FvBSQ7oQ!%$1,!%<?>7YQ5~!%<4+S;|!s/$!$U1~!$U1F;mQ;nO3eQ;cQ2k!#7l%}g02m<!s6'!sR,}!sR'dg02ndS;~O6Q7~g030GS<0Q;dQ;eO3S<1g0313!s6&!sg,<1Q;n!#d%E;YQ!#>y4;!$Q23;j!#`y+;@Q!#>Y$S<2Q2TQ!#<jCQ!$w_A!s52!s>1!#d>$S<3!#d83<4!s955!#dK%<5O2O3S<6Q8>Q<!$wP&:W!#dN+!sd$!$v},E!sA-!%@U$3Q;;O4S<7!#dP/!uj%!vO0!#@~0!vO&hO2!#A-,;a!#^+&N!#dB3!#};'`O1S<8O1S<!$z?+2S<:!vs8!#dR1<6O2S<;O!#dR0;=O2Q<;!#dR2<6!#dR@!ui$O4O2S<<O!#dR,!s^$<<!#dRWRQ8]!#Fe%!#Cs'DQ:g!#Fe3;BQ:`Q:RO!#dR/]O2S<=!w>1]!#Fb>F!#Fb'<>!{43!sW%!#CN$@p!$Uw+!{H+!{x':mQ8K!#HA%O4S<?!#G4B!#I@$S<@Q8SQ:lO4S<A!#G40v!y+$S<B!#G74:RQ:L!#e]$!#g51!#G74DO2S<!#e,'<D!#I+'<EO4S<F!z,'OQ!yV%K!yV&^!#e357~Q!#3X%jO3Q;!$lD$:GQ1Cf<!#LB?!v-5!ud2:J!{j-!tcI!#Ht/Q90Q:YQ91Q!$mZ+c!#3',!s%'5e!~a,GO1S<HO1S<IO1S<J!$n1%<J!~p%K!y&%LQ!$4t4!t$7!s%M!tB%M!#4B2!s$7S<N!s,%OO2S<P!$61/CQ!$W{k!s%;!u$+NO1S<QO1S<RO1S<SO1!s$aS<T!#Ws&Q<T!$&E&YO2S<UO3S<VdS<WQ<V!#S8%<T!#K82!$qb-!&{r$!#8E$!}T%!vH+!#KE$CQ!v^%X!t@'O!sf'!x7a!s%E2Q<R!v&C!s$AS<Y!s/$2S<ZO3S<[dQ<[!v5'!#K<':Q:I!ul3:Q<P!w'&:Q<P!sE$eQ<Zf0!$Fe%XQ<U!s3-!sO&L!sO&!#pW5YO1S<\!$m5+<K!#eI$S<]Q9MQ:YQ!|C$!#?@']Q<P!#?@?!~uD!#4z,f=O2S<^!#;s'S<_!#32I!#|UB2!s;-!{d5!s>'<!'&b,S<!$`w3S<a!s95b!#?K&b!#3Y$c!#|p+2_!#?,,a!#?H/!$=]-!t7$2O3!w2$S<d!#?H0!v]-!v+%!#8s1!v]%<PO2S<e!#8~'<EO!#vQ'O!#?K3KQ!#?;0f!#6~9!#?;0cO2S<g!#?;1<:O2Q<g!#?;3c!#?;Ad!#?;'h!#?;/cO1Q<h!#?;W{Q8N!#?;$!#;w+DQ;A!#?;4]Q:`Q:m!yy%i!#?>+^O2S<j!zk1@!#?>>!'TV%O2!t>,!#?;4Ap!%Av+!tZ&S<kQ!#@O';DQ8t!#@r%O4S<l!#?>B!#Aq$S<mQ8SQ;B!#}?1!|^/>O2S<n!|^-o!yX4mQ8vQ:Q!#@w-!uB7p!$f/%<p!#?M'q!#AE&S<r!z+,PQ!ye%!'Ug%2_!#?J5<]Q<P!%+]-32XS<sQ<PQ<!wJ$tQ!%W@41Q<O!,8m$S<u!#;l'!#8?-!#9Y$!{q%vO3S<wdQ<w!#6G5!sx'!%W\0f?O2S<x!wo&!tD/!%Q1$<y!#^c0f>!sx5Q<O!%Wf%!sT-!#7P%uO!$>k&<nO2S<zQ7lf>Q7mf!#^?,;u!#\p-;w!#\p$<{!#^&CuQ;w!#^&&w!#\p3;O4Q<{!t5-0!t50!&'`%<|!t5D0Q;!&'`&;2!t54=O4Q<|!#]|5LO2S<}!#~u-<}!$#N?!x3$~!sW0~O!$lWsQ!%Z7~!%Z78!%qz,S=0!%R]MQ1CQ7F!%RH1f0fSfO!%R?~!%R?Z1Q<OQ<z!{r%uO3eQ<v!#?p4t!|H0=!|v$=1O3e!#X,$4:S=2!~u&3S=3g034fS=4!#30&!tC+=3Q=1!#?n@!#6U,!#5]7<e!#5]'!#4~$S=5!#5%AQ!%PSGK!#?\3!#?t0!+|a+S=6O1S=7!#?L3=!$=Q4=!$=Q&=!$=Q$=:Q8>Q=2!$V-,}O1S=;!#?O+=!$=\0!#@,-!tB$!#@,,!#Xj,!tm$!t0$<O4S==!$=y5<iQ!#;}'!#:x1!#@,%uO2!#;$'Q2TQ!vy,!#@&2!#@,$8O1S=>!ue+2S=?!#9K9!#@2/=:O2S=@!#@22fO2Q=@!#@22=!$=sA!ua$O4O2S=A!#@2-!s^$=A!#@2V9\Q8K!#@2%!%+J,;[!#@23<@Q:`Q;!#>l$=B!#@2+_O2S=C!wE1m!#@2>H!#@2F!%nk$!#@20=D!xD,;`Q8v!#Ai%!#xUD!#Be$S=EQ8SQ;]!#@/7<x!#?}+=F!}F3;D!}F$lO4Q!#[/1!#?}4FO2S=!%Oc'=H!#B+&S=I!t+%J!z&%QQ!y[%M!y[&`!#XL8!#3w%nO3Q<u!#@3/6JS=KQ;d!#W%2<MO1S=L!#VZ%=L!|<%MO2S=N!#y36!$z'+=O!#xq'=P!#xq5=Kf0Q!sk$!sP,!#xf/1GQ1E!sH$O2Q=P!#?Q%=O!#O{'=O!sa$e!sV,;k!sV&g037mS=Q!sh+!#6K'KQ2k!tE,eQ;dQ!#hA%Q9I!uw$!#P,$9Q=MO3O3S=Rg039\S=S!sD$2!s>%!sv+RQ=O!#hME=BQ!{@+!z;2!yJ&yO2!zC+S=TQ2TQ!xLD!#7K<!#P%@!s%1!xR%U!#6}+V!#784W!s95X!#7K&X!y'%Yg03;AS=ZQ9I!#7,6W!#hV;!t?$2O3Q=MO4S=[!#7,/!v%%!s2&!|[7!v^%=OO2S=\!|f+!|/%O4S=]!va%!#732KQ!#7'+S=^O2S=_!|Q:!#7-0YO2S=`!#7-1=?O2Q=`!#7-3Y!#7-A[!#7-'a!#7-/YO1Q=a!#7-V:QQ8t!#7-$!#3e+DQ<>!#7-4mQ:`Q;`O!#hO/`O2S=b!z{1E!#7'>I!#7'&S=c!t>,!#7-4!%OQ&!#7-,!{z,<!sX21Q<Of@!s|%dO2!#8|%O4S=e!#7HB!#9{$S=fQ8SQ<@!#PQ=!$t#%!#7O%g!yr4`Q8v!#Q;$!#S@1!#7O4GO2S=!%d`&S=iQ9Y!~+$S=jO!#PN'RQ!yy%N!yy&a!#7L5=RQ=Of0O5!#3U3!{/'!ze:!~j:2!~y=!#CU1!s/>2!$up$=k!~b3l!s3/m!sD1!s$5S=n!#3:&n!#3:$og03;mS=pg03<YS=q!~|&!#Ca/m!#3?/!%Jh-!tN$!sA&11!#DD%!,`>4!s%$2!%L41S=sQ8<Q=rQ=s!t[%tO4S=u!#4'%!w4'6j!#;g$=KS=vQ19Q<yQ;CO3S=w!#Cf6!vx2!wA-2NO1S=xO!v:<yO2S=z!s{@!s~$!,W4%={O1S=|O1S=!um$!%Nr'S>0O2S>1!&He1>2!#54GoO2S>3!#542_O2Q>3!#543o!#54Au!#54&>4!#54/oO1Q>4O3dg03>8S>5Q!#564!~G/!}R8=\!}R+!|s0!%WY%!|r<4!xB%Q=wg03?_S>6Q19Q=_Q9GQ=r!s2$tO3O3Q!s?+!wY&lO2S>7O3!vw-101Q>2g03@DS>8Q=wQ=^Q=yQ>0Q1l!yr$t!#VP%!xM$>9!s4&>0O2O9O4Q=wQ6jQ5KQ6jf!w}$:!v}&!z'%=dQ;_O3f0O3!u+$!sA-!#6#-B!#QA$p!sP&!$B:S;]Q:f!#9&$!#8I+DQ=c!#9&3!sB+!#9Z%S>;Q:`Q=H!#9;0cO2S><!t>7DQ9Y!s`&=!#9L>L!#9L'>!#zu96u!#9@-!tI+bO2S>?!yO'i!#9M5C!s}%@O2Q<qO!#IlF:L!u%&AQ8SQ=f!#9J=C!#9J,!zs3=HQ=\Q<m!t}/aO2S>B!t?3!#9T1J!u`+S>CQ;@Q<!#;U%!{Y%U!{8%f1Q=zQ!~W3p+02Q!{s&d!#yv-i2g3KovpB112gf1!ys<!$VN$<CO3S>DQ6kO!,rT$!,rW$!sZ$70!'In$S>E!sF&af2f1!$\{&S>FQ1a!sI%!sX,!sG$S>G!sX$S>H!$P,%>HQ1af3f!$]a'g03Ao!sc%f1n20!uS'1!uT$000i2h1m!~8$hi2i1n!s1$iS>I!tu&>F!uY$h!s+$iS>Jf0Q91Q19Q>@O2S>K!s4&=GO2S>Lf1O3S>MQ1aQ>KQ>LO2!#e<%!sL%!v8/DO2S>N!yd%!#b7$a!t&+!x&+HO2S>PO2S>Q!#4/%df0Q>Ng03BOS>RQ>N!$Cj5OO2S>S!$Cj1>SO1S>T!#cW$>U!#cWB>SQ>T!#3w&T!#cW3AO4S>VQ>U!$|=5QO2S>W!tM3WO1S>X!tM&Y!tMDWQ>X!tM'X!tM4CO4S>ZQ>Y!#e%5RO2S>[O1S>\!#dS+>[O!yH$]!#e/;VO2S>^O1S>_!s]-^!s]%`!#e5~!#e5J!#dD,!&S;Ug03D8S>aQ1C!&97/5eO!zs$bO2S>cQ6TQ!%G$%RQ!#~{&>dQ6VO3S>e!#ey%!#fN@>eQ7oQ>!',|-!&9wA>f!t^$F!$eq&pQ5iO1S>g!|:&!wJ$hO2!|f$hQ5iO!$h{-!sh$if0fYfU!#fp~!#fpI6!tt$N!~w'hO2S>j!~g+>!vA$1a!uP&FO2S>kf0!~<,!~U$Q>R!s-%!~;5!~l$l!|l3lO1S>m!|l&n!|lDlQ>m!|l'm!|l4BO4S>oQ>n!~;6!|l$p!tM3pO1S>q!tM&r!tMDpQ>q!tM'q!tM4DO4S>sQ>r!~;6SO2S>tO1S>u!}\-t!}\%v!~;<WO2S>wO1S>x!s]-!s7$yO2S>z!~>~!~>L!%Qc-!&^SU!}s%6V!}ZH!&Dw$!}Z-S>{!}]E|!}]$|!}]&>g!-4'$af1!}I&S>}!}L1~!{6%]p!#?n$!st$!}R~!}RI!}0%EO2S?!||%O2g03D[S?1!#F|T=EQ<=!#F|$!#F2+DQ>>!#F|<!#GT%S?2Q:`!#C=;I!#C=+?3!#E|0fO2S?4!ta7DQ;@!sZ&5!#GG>O!#GG'?6!tP8!#Ym%Ip!$'S+!#GS3eO2S?7!se&>C!se0>!&HP$!t%2>P!sm+!#G_E;!%'a$S?8Q8SQ>A!#G_=F!#G_=?3Q=\Q>;!u1/dO2S?9!t?3!wH2MO2S?:!wK+;Q<jQ=i!#Gb-XQ=zp+02!+I>%2!+I>/!#7b5QO2S?<!#6;1?<O1S?=!#6;$?>!#6;B?<Q?=!#6;%?=!#AP7??Q?>!#7b5SO2S?!&-,2?@O1S?!&-,%?!&-,C?@Q?!&-,&?!&-,4EO4S?CQ?!&-06TO2S?DO1S?E!#7'+?DO1O2S?F!#7b;XO2S?GO1S?H!s]-G!s]%I!#7_p!$tO$!$tR+!'UZ%!$|6&:3!$|60QQ1R!tV%JQ6?O3O3S?KQ6A!$|1-S?L!%h`2!'TL%2!s6;!s<2:4!'U]$!s=$7A!'Uh-!|V&!$&vB!%fS?=Q1CQ>dQ;SO3S?MQ7o!${,%2IO2S?N!#9F&!$yqY!'-q84O6S?O!${DG!&wr'?P!tTs5O6S?Q!tTA?N!${b/S?R!tT/!s~96O6S?S!${|Q!${j%i2j4__p!#u'$j!zO31aQ>h!#Rj$_f3!${P%!'',,?TQ1_f5Q:CO2S?Uf7!$ztE!$zb%!s+$jf0Q:@!$z^+^O!$zk%f[O2f[!s9$fE!$z$$KO!uA%!#=g~!#=gA!s-$g!s+4X!v[$gQ!#V-$>DQ8g!#Vw4>E!s=&`f1f!vZ$V!#Vq%?WQ1`f0f!~8$X!sU'G!sU$S?Y!#Vk%?Y!wE$f3!#Vk,E:S?Z!#Vn>!#a{$!s+$5S?[!tb&?W!wC$4!s+$5S?\Q>MQ1`Q>LQ>K!#JY+j!sU$`!#U}0Q?0!xh%]!#Jb0G!#Jb%GQ!#TV$!#S5->\Q!#Rh1>_Q!#RCs>|Q!#D/&\p!#@`$!wd$!#D/~!#D/E`!v4&O!vw+?]!vw%!ts$!#NJ-Q?0Q>R!s+$oQ>nQ!#K\->uQ!#K71>xQ!#Jgs>fQ>if0fZfV!v\~!v\SH!z3$Q:G!#_u$Q!&y/$FO2S?^!xX&S?_!#hC%!&yX&f0!&yF5I!%,y%1!&yF+JO2f!+dZ$2K!&yFhOp!&e#%!+_z+2Xp!%0Y&!%/\$!&yF~!&yF3!yv$\fAQ8gg03EZS?`!#3l%?_!#4C&!v%$!vx&GO2S?a!#3n&!zh'Q?^O2S?b!sa&70Q?!'C$$O2!sk$!#4V&ZQ!w\+Q!#DI$!#C$-?EQ!#B[1?HQ!#B6r!#5>%!$tf3!%7f$4f!$tq'O4S?c!#@^_!$D<$!#@d'!%~p,S?d!%~LL!si'!#^K-1cQ<QO1S?eO2S?fQ7U!&#y2!#>'F!v&&1`f0Q>hO2S?gQ1`f1Q2!s%$?e!#=g+f2!#^#2!#=M$f0!#<y'O!'HM~!'HMF?beO4!$4A$2;!~=3H!~=5IO2fF!'J_%!~=iN!~B'!+k4+2Wp!&q8/R!~=}!'+O,!$jg%=NO2S?hQ!$:>3!yN%i!$Sj+!$e}N!#Ch%O2Q!sh+!$ex&!s~%!'Gx%Q?e!$ex,KQ!$d2'?kO3S?ldQ?l!#;>&e!tB,:I!s~3:Q?i!$;5'?i!sE$eQ?k!$d2@?h!sO&!$d21!$d&-!$:{$O3S?m!$d&%=M!$;m,?mQ?i!%aGK!s+/>;Q=C!#Z'$!#W?'!#W~1!#XW1N!#XW&!#W=%S?n!#ZP+?8!#Z?>KO2S?o!#Uu'p!#Xk0!~7$q!#X#8!#[w%S?r!ti?Q!#ZB+s!uB9!#ZB$Kp!$5^+!#ZB3gO2S?!&%:BLO2S?u!u@+v!t311Q<Of!$Fk%Q>C!vD%w!#Z\C<j!su&xQ8SQ?5!#Z\=HO2S?y!#Z_<pQ=\!#[F$!#^42!uA4O!u|+S?zQ=bQ!#^z$O4S?{!#ZR$ZQ>1p!&}G$!~y$i!$iaJ!$Q412!s>6!$@V,?|!$0s3?!&L-3S?~!$4B%?~O2O3S@0!$i\+!$iA-!sa$!$i\8!t7$!$@N%3S@1!&$;;!{@2!vW%?iO2S@2Q!z}&?qQ!xI'!vN,!z\&!$@K-!&ZB+2S@3!vm8!$2:1@0O2S@4!$2:1>1O2Q@4!$2:2@0!$2:@!u\$O4O2S@5!$2:-!s^$@5!$@HV>=Q=b!#3A%!y{+DQ?6!~w'@6!v]-rQ8vQ?v!|z1!vi$7!w:1x!~@?R!~@+@8!{88!~@&Lp!$'M&!~@,!#3b'?;!}e6!~m'!xE%S@9!}eD!#66%S@:!}e$8O4S@;!}h<IO2S@<!}h=vQ=\Q?2O4Q!#4'CP!}h,@=Q>B!#3i&@>O4S@?!zC%[Q!y|%W!y|&j!$@K5?mQ?i!$Pf/F5Q?oQ?yO2S@@Q!$P=4G!v{$!vK%S@!#Hf'S@B!$Or1p+02K!$h2%!su%!$1}$@DQ!sR9!#6-$S@EQ@B!#<;%@E!#<;'@EQ@EO3eQ@Dg03GWfH!s[$O2O!'0s-!t<%oO2Q!t<%Q=Q!tV%!s5$!#;s&@@!sr&!$PR$!uf%3S@Fg03IH!uv'!sU,FQ@E!#<JK!{Z2@2!{Z'@7Q@9O4S@GQ2TQ!wlDQ!%9RP!#6\0;6O1O1S@H!#6<3@!-rO3S@J!#6O%@!%,`$@KQ8>!$Oz+!$_f-!sd$!%vz,!'1l,!t:$!$`D5:WO!'1d$@L!#6e/!u}%!vX0!|J7@A!|@0@>O!#m^%[!#6b3!#6e$}O1S@!%-k+2S@N!{l:!#6j0KO2S@O!#6j1@3O2Q@O!#6j3K!#6jAL!#6j'P!#6j/KO1Q@P!#6jWAQ>B!#6j%t!~w8!#6$2!,4g%!#5U+!zU,x!zU$;!#710jO2S@Q!wX1:!t/?S!#71+R!t`9!#71$M!}`'!tZ-!#8B1!#594N!#59,S!#7T5!#8%&!|k%O4S@T!#7TB!#:I$S@UQ8SQ?rO4S@VQ8UQ!%:P6?;Q=\!#B`$!#Eh2!ty4Q!ty-WQ>?!#98'X!zj'\Q!zC%!,8R%2k!$`|89IQ?uQ@<O3Q@A!#7</JlQ?o!%8|3K!s%12!%8|,!~7%YO1S@Z!$aB%@Z!~<%[!wy%\Q!$zu47p+02L!t&9!s83!s%^!%76VS@!/:Q1S@^!u?%_!%9\1@^!#9'%CQ@^g03LO!zz$JQ1LO1S@`O2S@aO3S@bdQ@b!#O=%@^!#PY227!#9E&:!'^D$!$|v+!vE$MQ!tO'c!$|y0!vb&!st3f0!sW&Q!sW-!#;,%_O!$||&?uO2S@d!'&b%L!%Um%L!#{^5UO2S@!&js2@eO1S@!&js%@!&jsC@eQ@!&js&@!&js4GO4Q@!&js,>w!t=/>!&<V%@!&jsC>wQ>!&<V&>!&<V4IO4Q@!&js6XO2S@!&js/@iO!$}?>\O2S@j!sW0jO!$}?~!$}?~!$}?'!&bm'1~O2!%s54!'P{E@k!se$!'P{,!/9C$!'Px1@l!#n8$a!#7#%!sj$!$}_~!$}_S7Q@d!|U+_O3eQ@a!#YE3@\!}_0K!}_+m!$}b'M5S@nQ?o!$mS+@[O3S@oO3S@pg03Ma!sD$2!s>$!#D8+pQ@m!#D8?!#9|4!#9Z$!s8&V!#<>1p+02M!#:j'8XO4S@q!#@x%!#94D!$mdE2!#7a9!s;-@Y!#6S-rO!#6w3s!s95t!#D`&t!#9J$uQ=ZQ@n!$mA&cQ=kO1S@v!#DM,s!#DM/1cQ1oO1!sF-r!sF&@[O4S@w!#DZ0!#=r9!#=a$!#=-1@_!#A%,UQ!vn7!#Dh2KQ!#D`0x!w58!#D`2uO2S@y!#D`2NO2Q@y!#D`3u!#D`Aw!#D`'z!#D`/uO1Q@z!#D`V?2Q>?!#D`%!#@Q'DQ?s!#D>3@:Q@2Q@S!#@D${!#DA+kO2S@|!w93!#DA=!,Lr%O!$}v?!{3$!$[u%!#V$'}Q!#ER'?z!#Cv5!#Dn&!#F4$O4S@~!#CvA!#GU%SA0!y;$w!#_3<!&{^&fKO2SA1O2SA!}E+A3!#DK4@SQ=\Q?8!#FFFR!u\+SA4Q><!#F/%SA5!zM']Q!z-%Y!z-&l!#DK8@nQ?uQ@oO3Q@_!&V<,!$~D7!{;%2eO1SA6O1SA7O1SA8!#D8%A8!}l$A9O2SA:O!$~T5A8O2SA;!#U4'A<!$~O:!sf$!sP,!$~O5A:!uy$A<!#@|%A;!#U''A;!sa$!$~O0!sV&!$~J$!s3$!$~J0!t@+!$~J>A9O3O3SA=Q!$~E'!s9$!sq'A=QA!'=Y@!yv;!ye&!x]1@c!#3z/!yK'A5O4SA>!xVB!#7mB!#e,4!s%7A!&M5-A?!#7Z3A@!s95A!#7m%AA!y#%BQ!$~K-!$r2-!sd$!$~K8!t:$2O3QA9O4SAC!#d{5@{Q!#3M'!~H8A;O2SAD!~<+Q2TQ!vV,!#7U2!v5'=|O1SAEO1SAF!uM+2SAG!|]:!#7e/ABO2SAH!#7e2xO2QAH!#7e2AB!#7e@!ul$O4O2SAI!#7e-!s^$AI!#7eW5Q><!#7e$!#3k+DQ@8!#7e4UQ@2Q?z!#3^$J!#7e+lO2SAK!z|3!#7e=U!#7eFOp!$Hv$!#7e-AL!xO-=Q8v!#9D%!#dqC!#:@%SAM!|d6!#CL-N!#CL&AN!tE-O!#7yAOfLO2SAPO2SAQO!#eQ;zQ=\Q?rO4Q!#XO1!#7v4S!#7v,RQ?9!zq&SASO4SAT!zq%^Q!zB%Z!zB&m!#7y5A=QA;!#7n0A2!#7n33!#AZ$9!$?X-3SAUO2SAVO2SAWQ!#ez5QAP!sV-2SAX!#7p+Y!#7I2A1QAV!#7I$Y!#7I%!sB/!sn0Z!#7a+ZQAZ!#7a/!#Qw$A!so$V!#7i&!t''!#6v'W!s]&!#7Y$A2!#7Y,UO3SA[O3SA\Q=S!sB$2!s<$!sd,\QAZ!#e`EAJQ!{^+!zY2AD!zY+SA]Q2TQ!w{D!#H5H!#7F92HO1SA^O1SA_!#7#4!%_}4Aa!#7:&a!xY%b!#7:/!#ec-A`!#eH81cQA!,xi&AUO4SAc!#7:/!um%!vN0!|V7AX!|?0A!#DM$Ad!vJ%!#7:2KQ!#7&+SAeO2SAf!{i:!#7,0bO2SA!%_p2AGO2QA!%_p3Ab!#7,Ac!#7,'!%_p/!s^$A!%_pW?8Q?9!#7,%!~z+DQ@R!#7,3A0Q@2Q@=O!#e+/mO2SAi!w41M!#7&>V!#7&&SA!%42'!#7,6Pp!$&i+!tZ'!{[+@WQAD!#8a%O4SAk!#7,B!#9`%!#7&@O!#7&'l!#7&,m!#dr:@=Q=\Q?xO4Q!#Jc1!#6U4T!#6U,nQ?7!#KT&AoO!#GM%_Q!yg%[!yg&n!#dr;AQQA[O3QAX!%6U7!{$'!z^:Q!%6UJK!~R:KQ9!#cf'SAp!~@3!s$3SAq!~P'q!~P%rQ=pg03OF!~7&!#SM-!sv$!~R,!#C%'=;!s<'!%5e+nO1SAsO1SAtQ!%5O$A!#T]$AuO4SAv!~s&!v-'!%03$6wg03P8SAwQ19QANQA;O3O1SAx!#Be;1KQ={O1SAy!uN1zO2SA{!s]7KQ!#C<$!$'v'SA}O2SA~!%4q1B0!#3IGrO2SB1!#3I2fO2QB1!#3I3r!#3IAv!#3I&B2!#3I/rO1QB2O3dQ!%4l7!|q5!|#%!s8&!#@'2!'Lz&fMO!$VK/!#6q0!{c,!#`#$!{b=!%5:&Ax!%4t%Af!%55+Au!%55,AfQ!%5&5B0Q>8QAxQAeQAzQA}!%4}%Au!#f6%AzO!%dZ&A}!%4z%AxQ6jQ!%4p'6wQ!yL&l!yL&!%4u0!sF+!#3Z-Q!#`]&!sX-!$m#S@:Q?!%G%%!#6j+DQAj!#7K3!sB+!#7{'2QA!&0`030O2SB3!t;7DQ?7!s]%!#7g=YO!#Gk?;K!#7X-!#8v'oO2SB!$/k&AnQADQA!$kyH?4!#7bFR!#7b&B5!#Qa/!sY&!z^:SfP!z^>!tW/ARQ=\QA0!uJ/nO2SB6!t~3!#8H1W!v,+Q?qQ@WO!$lZ,bQ!%5>&A{Q!~|3p!%x-$Tp+031!{w-3i2k2KfpB112k!%5='!z;8P!z;1SB7!%4}$!{N&8!#Fl%CQA8!#F]&;O2SB8O3SB9dSB:QB9!#rT$QB!+J$&!t;%6x!%qE-!t>&S!t>$SB;!wP%<!&PN$SB=!tE$!#rr$f1QA8!+gg&!sr2!x&$A8!s[%>!tz%!#tn$B<!tL2f0!sO+?!t+/0QB;Q7lQB;g03Pe!td'!#sg5\O2SB!$nx2B@O1SB!$nx%B!$nxCB@QB!$nx&B!$nx4NO4QBB!$pD5!vD$C!tJ3CO1SB!'2{%BE!tJDCQB!'2{&B!'2{4PO4QBE!#s|5_O2SBF!#sK-BF!#s|?cO2SBG!sW0GO1SBH!#t#s!+ed~Q!#|%%SBI!%$\GBI!&K?M!v8%!#}0$aQ@!/Cm&!+`]~!+`]FO3O2SBJ!|z2B;!|I+K!|I$g03RNSBL!sL0!~0%T!uK%A8O2SBMO1SBN!%AH%!sQ%!sN'U!sN/O!$[q-!sO%BM!$i`$BP!t3,BOO1SBQ!}t&!$id%RiQBMO1f0O4QBPQ1!$j~06x!%Bw%BR!$]j$!'dQ&f2f1O3SBS!02$&SBT!sC,1f0O3SBUO!#6+'x!%C5%BV!tf&W!t}&BW!s],3f2O3SBX!sz'g03SJ!$kPJ!u1&BT!$kM-f0!vN&V!zJ&YQA8!u0%Z!'fm+!s<$O3SB[O1!#5V%!s\%W!s\&\!s9$!tu'0!sT&]O1!#5['!sV+`O2SB^g03Sk!s8%!#5_4!sI$_!#4;2_O1SB`!#4;%a!#4;C_QB`!#4;&`!#4;3RO4QBa!#5_5bO2SBb!tJ3bO1SBc!tJ&d!tJDbQBc!tJ'c!tJ4TO4QBd!#5_5cO2SBe!#5-/eO1SBf!#5b=gO2SBg!sZ0g!$&`u@kQ!$$;&!#BR&!~0$!$$;~!$$;ASBhO6!zb-^!z4&i!|c%!&rO'X!,`G%!#q[&3!$BI$BjO1SBkO3SBlf1Q!$hk$!{?+Y!zg$!sx&m!sv0Z!,a-$BnQ!sd%o!#3^+!sJ+Y!sJ&p!sJ&q!t'0Z!t',!}~+U_SBr!sa%!{w5!zS$s!zS3sO1SBt!zS&u!zSDsQB!%Xy&Bt!zS7SBvQBu!{z6dO2SBw!tM3wO1SBx!tM&y!tMDwQBx!tM'x!tM4VO4SBzQBy!{}6eO2SB{O1SB|!{L-{O1O2SB}!|$<iO2SB~O1SC0!s]-!s7$1O2SC2!%/|sQ!$3n@!,3u%!,P5$6lQ6mO!,GX$!,4%<C3Q!,3\,nQ1!-is$2np+02[!$j5~!$j5FO2f0O4O1i2l1E!u$$lQ20QBlO1SC4eQC4p,5L_aecp+038p+037p+036p+035p+034p+02o!uH+mp!#3f&kp+02hp+02f!xq$Q!$tz$!sV$!-:<7p!-GR?O<SC5p+02cp+02bp!$62&`p+02_p+02^p!%Ba&\p+02[p+02Zp+02Yp+02XfWg03WRSC6!0&>$!uD$24O2SC7Q1_Q!sa%eO!/nm5!tY$!/[07SC8Q!-/;,38!/Ie:p!,40$!s9'!/IE8p!,FI&!s9%!/IB;p!-3\%!-M3,5=O1!sL6!/S_%!/I/9SC9!u42!/;o9p!,HG$Q!/;R/SC:!sd3!//b/p!,Gq&!-{f+SC;!sY3!-|^/p!-+G%!sY0<Q!-y0&38!-rfTSC=Q1_Q1_Q5B!$z0$1m!-j-%SC>!sA&!%2f&!-/7$!sK$l!#q|/C?!sP3!/SE$!s0$!+mr&C@!#E+%1C!zv$Q1GQ3Bp!--}%3SCA!tU$C!s^&!-[5&SCBO2SCCO2SCDO2SCEO2SCFO2SCGO2SCHO2SCIO2SCJO2SCKO2SCLO2QC6!-NQ'38O!-Lt&2h!$t>&!sw$MQ2@!s4%Q50Q1IO4Q2hQ!s=/1G!vY$5^O2!s2+ZO2!sO7Q2yQ1cQ2NO1!sS$!s6&12!$9r$C!s>$O4Q2zQCM!,m`&SCOp,!-C[$38O3SCPQ!-HJ2!s>%Q!y124z!y1,5!-5f$O!-U,9!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!}'0!s$:SCR!|:%SQ!-A6,38!-=:&SCT!v{2!#h&11!$/W'2!#kl0KQA!-+k?SCU!u#'s!tx,SCVO4SCW!#5o/JQ54O4SCXO2SCYO2SCZO2SC[O2SC\O2fsQC6QCPQC\fo!s1$QQC[fk!s1$SQCZfg!s1$TQCYfc!s1$WQCXf_f!'Pn%!#a0%C7eQC6!#7u,CLp+01`!sX$8QCKp+01\!s4$9QCJp+01X!s4$:QCIp+01T!s4$;QCHp+01P!s4$<QCGp+01L!s4$=QCFp+01H!s4$>QCEQ!#BW$!#A6-B|Q!#@i1C0QC!&KG~!&KG~!&KG+!#XE$3=!$M-,SC]!$M1'C]!$M1CC!$UO$!+}D+!-z=+6p!%,:$!s8%!$M@/C!#l?%Bp!-^L$!sy$!%+~~!%+~@C6QC?QCD!xh~!xhv!%jz,=0!woE`Q!%h~'!w`'!#;\,!we1a!we%Ap!-kz$!so$!we~!weF@QCC!we~!wev7s!$VaNCb!|V-af0!-tP&!$Va1Cc!w`%@p!-vu$!sj$!w`~!w`FAQCBfw!#63~!#63~!#63R!,-I-:TO3SCd!%=A&CeO7SCf!#6<+f!xdEg!xd21wO2SChO!,4]/!#E1$!xv1i!xv%Cp!-|%$!s|$!#Q0~!#Q0@4!s$9Q1_!#N^&Q2[QC5!#EB$!#N^?!0'0$p!-d4Ip!#Pv5!06VG!#OD<Q2n!tx'!s<&!/qf<!sN1!/qf?C5O1SCjO!/qi8!sD%!/|G8>!sD&!#Of@Q!#OcGQ32!u'+!/d::!#Oc3Q34!s[5!sY4!/MC3!sY9!#O%'!#[K$2=!uT&!+RY%Cm!/:?6C!#O2$QC!#O0/!sI1!//`%Cj!/'c3Ck!#N|$QCmO2O!-}c0!tK%!/'<%Cn!/Kp3!s$1eQ1DQC5!uh$!{$$Q1EO4ep!%NV/Tp!'FW&R!#5l~!#5lB!#5o5!%KmE!#D|_!-9K'CoO7SCp!#5a+p!%K-HSCq!u1&!#5j$?X!#5`'?V!%Jt6SCrf0p!#]V&6p+02f!#_n~!#_nF!xc~!xcyCo!wo,o!woKs!t=&?XQ!%bc&!w_1t!w_%4!w_+e!w_~!w_~!w_fCsQ!v,'1!zk'2d!v,~!v,~!v,gqQ!}m'!v,$2p+0!#=B$!}m~!}m~!}me!#F@U!#U3J1e!#U3'SCu!~G,u!#EsDv!sf$`f0!sk$!#PA%e!#E`2w!x8,2b!#KX~!#KXG!#<_~!#<_w!%$KE!#<E+x!x-,x!#7OJy!#<@&a!%r}$!&Jy$!%`27SCz!}M-4p+02aO!,~S~!,~SH!%V,$!-8iFp+02BfUf0f@Odi2m3Kf'!sm$m!s+$k!s+-X!s84!s>+012kQ!$3^%7!$2f$!$@8:B=!$4:%!$?a6B>!sc%!$?I4B?!s]/0QB;Q!$6E,BK!tC&!$60&BN!s7%!s4&O!$5%,!s:'M!&O}$C{!s7'Q!$5{,g03Wm!$5N+C{!y%'!$5N&BR!$6t$BS!sW%SC|QBU!sC'V!t&&!&;/%QC}QBX!t$+XOSC~!$4dCh!s+$i!tG&C|!z/$!&Pq%QBZQB!'E{&!$4'$B]!v:,^QBhO6QBi!v/&!$'?'X!$'?+QB!+uS%QBlQBm!s2'r!sM%!$'I4aO2SD0!$%z1D0O1SD1!$%z$D2!$%zBD0QD1!$%z%D!|g$!$%z/SO4QD2!tJ,BG!t=/BH!t5&!-:_CBGQBH!$'1&H!t54UO4QD3!$'-5dO2SD4!$3Q-D4!$Bf?hO2SD5!sW05!$4&u!$%{0m!$%{'mp+02Z!$%{~!$%{LQBl!%xx%6xQ!$2U$2SD6Q!%xl'!%mJ'6j!s2%O1SD7!-Cs$D7!%yV&ZQ!%ma3[O2fXO2SD8O2SD9p!$JG%D:Q2?Q7`g03XoQ7_!%j]-SD;!sC+ZRSD<Q7_Q2@!%n4&!#wy$!%n/%!,{`$70!&/1%\!#x%$D8!s3'D8!$[i1D=g03\5Q1EQ:WO2SD>O4Q:WO4O2O2!%xU11;Q7^QD7g03]Z!t9+!t%$!+&K$1p!t6%!u`$\!,|j1D>Q:WO3!%p01!vS$!t#-_<g03`d!uM1f1!,zv$!sb7!w7CaO2f^O2SD?O2Q21Q:W!%tc$!#iu-SD!0&h,SDAO2SDBO2Q!w?'Q!w:@1GQD?QDBO2g03bJSDCQDCf0QD@!vB0b!vB$g03clg03eR!-8@3DAg03g7p+02`!#X~%DA!wO7i2n1p!%r`%n00012112a12_Q2S!zI&D!%rS1n00!sW8!sO8!$]q0!%uDe`p!$1X&!#`X+ip+02gp!$2q&d!%uD~!&$M+@Q6kQ!&$H'D6!#;=%!$>3&!$=p$!~U&n!~U$!#<Z-C~!~k'!zN$6!~k6!zJ@ZO2f!|s$E!#5I$[!yzL!~62[!~6&!s3+D!--h2!}~?!x@f_!xE+!#em+!$8-,p+02c!%z^~A!#B5$6jQD:!#7<8!~{$!v{X]O2SDF!x+'!x/0\O2fYO2SDG!sO&QDG!#6O2H!wB~!wB$!|W$bp!#j;/j!wG+!|a$e!|\~!|\-0Q8g!|\-:!#E|%!y-$]!{k&DGO2SDIO!&2#0\QD9O2SDJ!sb&70QDI!vr'8!&2#/!#;k'!#B%,!%S~/B!%Sv%DK!#B%CeQB!%Sv&Bf!#B%8K!$GX5eO2SDL!#D\2LO1SDM!tJ&N!#D\CLQDM!#D\&M!tJ4WO4QDN!#CM5fO2SDO!#Bt/O!#CM?jO2SDP!sW0P!#CMt!&Hs3!&PG39|Q?K!+M6%!#Rw&O!+M27:5O!,8\Z!&L8B6\!-F&2!&McX?S!t6BZ!+J+:!#k/QfQCe!sd/!&7ZJ?f!,9#/7UQ6ZO3Q6\!#r>%!&7R$!+KYU!+KM&B!&NY7CQ?TQ?UQ1_f7!,6Q%wO2SD!05/$f3!&8+&!#6G-f4O2!+KL&!#W&'!s+/!+J_6!&No21`Q1xp+031O!+JY+3!/I0'fmO2fm!s9$!sK$fip!$J/&^O!,5,$!#]:~!#]:@DJ!&95-!#816Zp!$K{%!#z{+!$LZ$!$LU+^QD=!#Gz%>!1iO%3hW!#:a+g03i:SDR!,Ge$!#6Y&DFO2!#;0+^O2SDSQ6jQ!sN/_O2!ti>!#>8F!#<@$f1!#<27`O2f]O2SDTp!#T7&UQDT!#JL7!uP%!#6r%1GQD?g03i]SDV!tz&bO2O2!t=&!#AI$?!s=&QD?!#H02!yS$1f1!ua,`O2SDW!udcDU!t}1!#Vm4iO2SDX!#972XO1SDY!#97%Z!#97CXQDY!#97&Y!#973[O4SD[QDZ!#:^5kO2SD\!tM3\O1SD]!tM&^!tMD\QD]!tM']!tM4]O4SD_QD^!#:a5lO2SD`O1SDa!#:3,!s7$bO2SDc!#:j:30O2SDdO1SDe!s`-d!#Ne$f!#:p$g03j:SDg!xA&jO2SDhQ1fQ1_!xW,jO!$z%&!yQ+!sO$!~u$j!/#S+!s5$!#R'%!sU%iQ!/#s$O2SDj!sd,!vq$k!vi$!#<?n!#6V+!#<?5!+c4&:3!+c4%SDlQ6AO2SDm!#<P+SDn!#<S1!s+&G!/;^1!#<eG_!#;lo!/4=$!,Kd$4O2SDo!$uU,!$v{UDo!-W{/Q6fO!/7_a!+CW%!tg+!#<xI`!s+37UQ6V!&MA%SDp!/8:$Dq!,Np'QDpQDo!#=1/!#=/Q=!#=5/!+a\5fQ1_f4!{-%f2f3!{L,f!-yw$!#<s$!|3%f!wU$r!#6i+!#=I02!,MZ$SDs!sO%tQ1GQDs!sh$3!#=UE=!#=[-!-hZ'=!|j$!}\+39O2!s,$f=fup+038f>fH!&eH/!#=?dfi2o4z!/0&&oi2p4H!s4'!/6M$!#n[NB012!$ul$^f0O1Q20QDWO1!#9HcT!#9H0!#8#$!#6^-DaQ!#661DeQ!#5i&QDhQDjQ!#4N~!{%$n!#ID6!+oP5!&r5%4Q6GO4f4!,[X[!#4;O!~DF;R!#vX&DuQ?S!#43=fQ6c!#3aF!,[i9DuO6!#3PH!#3%$Dp!~v~!#;`+f3!-\v$!&pN$!#3/%!#;6'QDrQ!,Yb&!#;T&tQDs!~OY`!~8$!#<I,f=!~Q%3!~Q~!~Q&!s+$o!s+$!~A_if0O1i2q1rn10212\12q01!#Xh$^1112i!-hU+i2r2!/9t%!#6S,DG!#?$+]!w&%HO!-y{0DS!#G\7]O2fZO2SDvp!&tQ%Dv!#GY11C!#3}=!#Li$p!$F|-!#eO%p!#Jz'f!#HE0!uj$d!#I<$Dv!u/,!%@V$Dw!#{0&!t@:\!tE+!$H9'!#55%p!#]V&`QDw!#5?0!&6/&j\Q?i!%AD2^f[O!%AD,SDxO2SDyO2SDzQ1!,HF8!#Q6,p+02_f\!si1!0xV%SD|!#]l&Q!&\D-!&24%iO2SD}O3SD~dQD~!&\:5!tB1!+2'0!tM,`f]!tM0E0O2SE!%C`%O2!u06E0!to&E2O!&4U/QD{!tL;Q?e!&5G$O2Q!s]-!%b:$D|O2!tk0D{O2SE3O2SE4Q7lQD{Q7mQD{!#L55gO2SE!/5#2E5O1SE!/5#%E!/5#CE5QE!/5#&E!/5#4YO4QE7!#`y,~!t=/C!#}3%E8!#`yC~QC!#}3&C1!#MD6QE8!#Kr5jO2SE9!#^|-E9!#_U?nO2SE:!sW0:O1SE;!#_X'!#Ka'hO2!#K^2h!#K^4hO2SE!ts$h!#K^0h!#K^-E<!#7N,!sa'iO2SE=Q!#>3y!'1K,!$4FD!&n6-!#^@P[Q?O!#^~\XQ?Q!-h&E!%BpE!,q51ZO3Q7UO3SE>O!%B~FE>!%B~1!'/AX!wH1gQ1_Q6qf!y-&6q!/S@$!-}A'GQ6s!#3e-?!#IU$E?!$R2%!#_UE!/Qn136!/Qn&f!t$-fs!sA$f]fop+02cO!uB%!#=G~!#=GKO2!&9n3!#6O/!0=H&D|O3eQD}!&9v3Dz!s]6D!+Bj%SE@!&lX2=2Q9JQ?iO1SEAQ9JQDy!$Xe$SEBg03l?Q?iQD!&W8-EBQE@!&l\W!%Tt'@|!%XW,p+033O2SEC!s;29O2SED!%W>81!%Y,0b!#9{'!%ZR;B3!%gH$EEQ@2!%VO;_!sk+SEFO4O4SEG!t`,<O2SEH!uJ9!sK+1!sg+I!u%?e!u%,!uW7!#Mr$_p!#BJ&!%jR+E!%};+3;O2SE!-8\B`O2SE!-\&'EMQAD!sR<^!uv-N!$cN%!%\0@!tZ+!s_,O!%\=A^!%Y0%!%\:>E3!%[t;EFQ=\!t-,Ai!%^N23:O2SEP!v5BcO2SEQ!u'+R!se,4O2SES!s_<]!u0-!wX%!%xS%nQA~p!&[,$Tp+03=!%m,>K!%$<9!%j=0=6O1SEU!%$;3E!+0D4EW!%ly%EWO2O3SEXg03mb!+@X+!&0a-E!+/k&!&n^4!t<$2O3Q=<O4SEY!&0a5EGQ!{m+EJQ!z@+E!%tK&D|O2Q!yW/ETO4SEZ!vD%!{v&!%xM-!%l;+E[O2SE\!vf8!%l&1EXO2SE]O!%l&1~O2QE]!%l&2EX!%l&@!u_$O!xi$!&Tr%!%l&$!s^$E^!%xMV!za,!+@9%ES!s-&P!ys8!#3%2c!#5+;EIQ@2QEM!z=%_!zy,=O2SE`!ws1O!t2?f!t2'SEa!tc9!#48$`!~|+!#48,bQ!#5d2!|;4aO2SE!&:?&SEdQ8vQ!#6X$!#3`C!#8_%SEe!#3VA_!#3VF1!#3V<M!#3V/B!&sH&Q!#6XCdO2SEf!uS+g!wN,5O2SEh!{i+SEi!#3%$oQ!{A%k!{A&>!%z#5!#=51!#=,$E3!,Mu%D|!%z77!|j'!|H:Q!+1fk!#4]0CN!#420j!s3/!+1w1!s$5SEl!#4b&l!#4b$mQ=pQ!+1O7!st$!&>C,{!sA-j!sA,!+1G8KQ!+/r2SEn!%zv%E!+2|$EoO4SEp!#5D%!vm'!%uo$!'{,$D|QELO3SEqQ!+0H=AyO1SErO1SE!&Qr'SEtO2SEu!$6+1Ev!#5<GmO2SEw!#5<1E\O2QEw!#5<3m!#5<Ap!#5<'x!#5</mO1QEx!%z@;!|8&_Q!#3c'!~[/Ed!|t'2O2!~=0!{^+!$}H$!{]=!%yz&Eq!%ya%E\!%yz+EoO!%yz+E\!%yz6EvQ>8QEqQE[Q=yQEt!%yz%EoQ!+/n'Et!%yr%EqQ!%yr-!xM%E2QEc!+/d>!#Z27bf_O!%u;1O2QEQ!+0'Z!#45+!%w@%!#3Y'7O2SEy!#97%!'4T,Ea!#8m3!sB,!#9g$SEzQ@2QE!%zJ1@O2SE{!tM9Eh!s`&|!#94>i!#94+}!sb,!#944!#`1$!#7J0!tU+?O2SE~!ya'g!se0!w:8cf`!w:/SF!#\U&F1O!#IQ<bO2SF!#E{'F3O!#F\O!-z~'F!%{sBb!#:+E!sV%!u-%!#:4:RQ=\QEI!vH/>O2SF5!tr8!u^,gO2SF!t},7!se,8O2SF8QEd!uq%!}P$2!$,W$!+2,%!#4Q2p!&+^$!}j$A!%{m0s4Kov2pB112s!+2-7!x%8af^!|=6F2O3SF9!$KV$>IQ!+0D,F!xO$!-;g$9QEfO2SF;f1O3SF<Q1aQF:QF;O2Q!'r%VEEQF!&L@$Q!vt,!#Bp?gO!#Bp;|!|p$g!{A1AO2SF!+Ym0F!&+-?j!|_+F!,5v?dp!#RT+!#@='{!y0BeO2SF?!y0+@!|xEdfa!|x1!uG$BO2SFCO2SFDO!#3\&!#CTD!#4i$SFE!|NBc!|NMA!|N?g!|N$OO4Q!#3c'!v7;hO2SF!/4X'FGQEDQ!#3#&!|4%3!'rW%!2bG%3B!{s/!#iJ%F!#tP$!+7<5!zt$H!t{$:!$=\$s!#j+-!wb$!sb%!wM9efb!wM1!'4p$FJf0!sy:Q!,`]'FB!,`U1SFK!tv'!tj&!sh31aQFK!yG&!#jg5mO2SF!$J/2FLO1SF!$J/%F!$J/CFLQF!$J/&F!$J/4_O4QFN!$7s5oO2SFO!tJ3OO1SFP!tJ&Q!tJDOQFP!tJ'P!tJ4aO4QFQ!#j|430O2SFR!#jK-FRO1SFS!#k#<34O2SFT!sZ0TO1!#j|4nO!#j|3!s9$!#j|0nO2SFU!s0%!#j|/n!#j|-FU!#j|5oO2Q!#jy=!,x}$!z5133fp!#7S0!yV&V!,y/-FVO!,y/3!sn25fr!sn6!,y97!$jmQ!,xy$!t=2<fy!u,8W!,y-4!s`2=fz!s`8X!sI$!,y5&FX!,y5,!s3&SFYO!,y5/!s>$!,y51FYO2!|k$Y!,y53!tW2>f{!tW8Z!t;&[eQF[!$KV5!s%%!-fT%3nNg03o:!s9$fg03o[Q1CQ!-e^%cQ12Q<!3,;$2Q13Q!-ev+K!s%^2Q<GO1!s$N2O4!,yp>ZO2!$>@2;OO!'},'>!-fW'!$Ss&!sp5!,{{'!,z`'!,{p':3Q?J!%D7+!,zm$3!$T_;!$2005!s6:7A!,zY2!sQ<!,{C$!s1$:!sL$G!#9k&!%?RZ!#rzEd!$>o-!#tYC!$2I9!-fFO!$TT7?NQ;S!#tF%O3Q!-fQ/Q!-fL1A6!w^$6d!'eQ-!$@w^!'fd%d!tE%!+%8'A^O2SF\!$A53!t0V?NQ6TQ?M!srK!x>\;!$D/'!+%f^!t6E!++G+!+%H0!t6Q!-#?AF\Q7oQ!%Um'!+&XD9O6!-#W+!-#[iB!$[49!s%&_Q6rf5O2Q!-kI-!#wF%?!#:{&1GQ;T!$DP-Q1aQ21f5!sE$f2O2Q1`f4Q!'#G$!/e;+!0NR&!#8I,!s=%!-#x$_f<!-$4%wO2O2f>!#{[7!s+;!$:J<!-$'/!s+$!++G,x!#L9']Q1a!#=z8@f}!#:P7^!#:P%_!#<k%uQ!s9&QF_f}!s`$!t+$f2f3fKfgfyp!%%E&nO?!x%$AQ:@!-#`:!$G9gt!-la%7!$:Q$!0VG$!$;x^sQFCQ:FQFBO1SF`O6!#R'&?O2!+'+%e!#F[+D`!#FN-Db!#FF%!&=mCD`QDb!$W;&!z2$!#FF/^O4SFbQF!&=p,E:!t8/E!04X%Fc!$4eC:QE!04X&E!04X4`O4SFdQFc!$3Y5oO2SFeO1SFf!#G&,!s7$gO2SFh!#Ga;3O2SFiO1SFj!s`-!s7$kO2SFl!#Gj2mO2SFm!#Gm2!/S-%!#Gm-!sO$!&0s$!#Gm0m!#Gm/n!$XK+FoQF!0aT$!%eO~!%eOZ!#6O>!+Z^$CdO2!+OS0CeO7SF!%Vc+!+O4D!#5R%!~o$f0O2QChO2SFqQ!+O&0!%A:$!y-$i!%FO/!$0$~!$0$H!}=+D!}=$QFC!#Th&K!uS,>g!+;t$af0!+[~'012dQ!|Z%!{N/FfQ!z~2FjQ!zV+FmQ!yMD!#N572fo!#6I7r!#N5/r!#N5C4fqO!#N5~!#N51;fx!t=;!#N2+FW!#Ma0W!#Ma-!s3%SFs!#Ma1W!#Ma5s!wj$QFs!#Ma0!#NM'teQFt!$wH0!+,b7!$T_<3!+Gn$3!s=55O4!/1R1!+-M,!$wrzVQ7oQ!/1E,!#I/Y!$>;K!#I&7!#GL$=kO2SFu!#GZ&sO2SFv!#I@0!#Ghf!t\%!ui+!sr,XO8!#IuaFuQ!+2R-Fv!u$6!#6kV!+j,-V!v#$SFw!$AhGFw!+iz3!$zNW!#F-/_f3!#bn%!|2%!$A_'!}q-!+Eg$!}n4!#3d$6r!#3-/!$zs&<Of!1P2'1`Q>gQ21f3!#4U%x!}P&x!+k=2!#E`B?!-FS&!#4}8?f|!#3f:SFyO2f|!sL$QFyf2f<ff!$Bu&!ts/Q9^Q!#Y;%!t|&!2\6%Fz!t|&!#E?}!s+$!#E3_QFCQF`O6O2f0!#|$$212s!s+$!%T$$sQ!#q>$F9!%3T$?[Q?\QF<Q1`QF;QF:!0CL%:g040<SF{Q;d!#El$1!-AO9!$$n3!s%q9c!#[iE!s$@SF|g041^SF}!#mW%f!u+$!#]13!'eZ3F~O2QF|O2O2O1SG0O2SG1!$XW&SG2!'JT5F{f0QFHO2Q!sP,!':1/!vT%F}Q;k!yg$QF}!$Vn%F?O2SG3!y}&O1O2SG4Q!t4&!-Cj;QF}f0!ts$SG5!ss-H!u1-!t\/!#lm'!v$$eQF~O2SG6!t&;Q1E!sm$QG5!sp55!-D;3F|QF}QG6!tI-SG7O2QG3g042<SG!%x#$O1!-:Y4!#Auv!#@FR!-9%%!$Nb~!$NbRG4QG7O3eQF{Q2k!y<&9g043k!s6'!sR,9!sR&!'PI+g045RSG:!}~&3SG;g046>!~6'!sb,;QG7!$N4WEIQED!$,M%~!#w_8!#zc1!1^y%!#{l5F4Q@2QF@O4O4SG<!#{o+BO2SG!#{o1!,I>?!1aB%O2SG!#{o?!$eK$!t]0SG?QF!,Wr9F!/w+'G!#{e0F!,5+$!#}w$!#{3C!$#=%SGA!#{3Ad!#{3L!+r>%!#{37F@Q=\QEe!#~DFi!t<+SGBQEP!#}W'SGC!#{3$4QEup+03!1cA%3C!'D{D!$KN:K!#8E6zO1SGD!#7-'GE!#7z3GF!s95G!$>%%GGO2O3SGHQ8>QG:!$>%5!sd$!'UF8!t:$!$>D6{!s{%IO4SGJ!$Ky5G<Q!z^+!yV/!y=+G1!y52!vl,!{#&!$?=,!$=q+O2SGK!w38!$=]1GHO2SG!4$`%!$=]+uO2QGL!$=]2GH!$=]@!uY$O4O2SGMO!$=],!s^$GM!$KsVEOQE!/l-%!zA,DQE}!~c5EQ@2QG!~c&N!~c,CO2SGO!w=1A!~c?l!~c,!$M$9!~c%!$rJ$!~c2Q!x?,F7Q8v!#4E%!$-GD!#5c$SGR!~:Be!~:L!#Fb&2ffc!#Fb0!~P<G!~P%zO4!#4z;!~P+j!~P-SQEK!ze+SG!$Vx$25Q!zC%1!zC&D!'Ev8!#9^%HO3QG1!'UU,<sQ;d!{h%!+&v41Q1E!#>~/!v<%g!#@&%U!#?3%SGVO1SGWO2SGXO2SGY!#B?2!#Bf,<s!t-+!sX%ZO2QG!/Kl0C!#`[-1EQ;kO3SG[dQG!%p<&!#BR4!$tk3!u-5h!u-&\!#Di,!$_H%O2!uj0G]O2SG^O2SG_!#B}1GW!tH5!-_y&2Q!sU-!#Bb$GYO!$te&GZO2SG`Q7lQGWg047bQG!$Z&$6!sv5QG`!sw%YO3eQ;k!,xE4sQ2k!x#%!s]0!+m8$Ga!'hv1=2!xV&3SGbQ=4!xd'!#?L+bQGa!#?LEGNQ!~G+!}?2!#6L%ZO2!}G0!zhDQ!,xQ\!s%/KQ3@O1SG!#K^,SGd!#:+4e!s95f!#:?&f!#9B$g!,xV/!#:?/e!#:?<d!sA0!s\0c!sA%O4SGh!#:A6!vsDY!vs<!#:A2!#:D$rO1SGi!uZ+2SGj!#3+9!#:I0gO2SGk!#:I1GKO2QGk!#:I3g!#:IAh!#:I'l!#:I/gO1QGl!#:IWeQE!$_8%!#6:+DQF!,6A4GAQ@2QF7!#6'$m!#:I+DO2SGn!wE1!0?`?m!#3%&SGo!tA,!#:I4!%b`$!#9,/SGp!xG,FGQ8v!#<'%!#:ID!/]f%Gq!#:IAf!#:ITgfd!#:IIF7Q=\QE|O4QG!#:IBk!tR+SGrQEH!zm+SGs!zj%6Q!zC%2!zC&E!#:I8!#4Y%ZO3QG!/P~,g049FQGYQF6O2SG!-:=67Q27QG^!#85%uQG\O2SGvO2SGw!#:1/C!sO$X!sO&x!#7x37!#9B'F!-W]%Q!sh+!#8W'U!s]5QGu!#8W&w!#T;727QGxQGU!ye%y!#8j'!uJ%zQ!#T4$g!-zr$!#9+$YO2SG{QG8QGX!/_M,!sv,{QG!-2A$GyO!/H5'Gt!s5&!'}Y$!vU%3SG|g04:h!ve'!#8L+|QGy!#8LFmQ!|J+!{B2!#4W%_O2!{J0!xkD!#8LQ!#[`-!s5'!#KX-!+__4G!2MD21SH0!#8?%H0O2O3SH1Q8>!+2g+!#7a/~!#7|<!+`8&GIO4SH2!#8#6!vNDw!vN<!#8#2KQ!#7w+SH3O2SH4!|]:!#7z/H1O2SH5!#7z2jO2QH5!#7z2H1!#7z@!u\$O4O2SH6!#7z-!s^$H6!#7zWzQEH!#7z$!#3k+DQG!#7z5RQ@2QFGO4O4SH!$X,,EO2SH8!w@1q!#7z>!3x@%O!$|q?!%Ke$!#7w0H9!x?-BQ8v!#9Y%!#7wD!,x}%H:!#7wAg!#7wThfe!#7w-SH;O2SH!+`B<FGQ=\QF4O4Q!#Ns1!#7}4l!tX+QE`!zh+SH=!ze%7Q!zC%3!zC&F!#7z8@nQG_QFFO3QGw!/IR,E!-cV@!s+%H7Q!xK+!wF2:J!wF0!tdG!#7=&!#5=_!wG%E!0=`$!}u3SH>!}x%!}V:!#5H3K!#5<3!s%IBjO1SH!+0B3!#5?-!+0L4H!+0L&H!+0L$HBg04<L!#FO5H!+0K,7x!s8$?O1SHCQ8<Q7xQHC!sg%DO2SHE!#5T%!ur'!#4l2!#7a42!sA1uO1!s$=SHFO2SHG!#5FGBO2SH!+002H4O2QH!+003H!+00A!uN$!#5F$!+00/!s^$HI!$pDA!zx>!y^0!&f8$!{08!$0c$!|m=4!$p&%H4Q9G!wm$9QHDO3O3QHGg04=8QH3QHF!ww$!']-&HFO2O5O4g04>^p+039!%ZZ$!#3a+H!~]%39O!1[4$39!&H_%!sH4!+;=$1:!$e[U|QE`!#8G%!#45'DQGP!#8G4qQ@2QGB!v<%!#8D&!y%$J!t#1w!#8D>o!#8DF!&6_$!#7$0!x3+G!+`b0D!#eh$!#:0$!#8QD!#;+%!#8N@h!#8NTiff!#IG0SHK!#\m<BQ=\QFEO4Q!#Lu1!#8K4m!#8K+F5!z^+!zX%8Q!}E%4!zY&!2H//i2u3x17!z`$ug04@!#Zi$!t%&O1SHLQH!/Sa$!%UE/hO2feO2SHMQH!$?]&1:!$$R%HL!$bs-FR!$@`-F!/Y]%H!$b^DRQF!/Y]&F!/Y]4bO4QH!$b^53!vu$!$b^2HOO1SH!$b^%H!$b^CHOQH!$b^&H!$b^4dO4QH!$b^63O2SH!$b^/HRO!%N\=37O2SHS!sW0SO!$b[4!&#+$!$Al/!s9%!$Al/31O2SH!xS$1!$Al/31!#`7-HT!$b[4!vT%!$Avr1!&[x@!$0{>DpQ6aQ!%L:,!$0sD!t@&1!$OV&!zp,!&Tj$O!2rl$G!&[m&!}=+3!$/T-f0!$-d%!$AP~!$APS8!#8D/HMO2QH<!#882!}[3iO2ffO2SHV!#8GYF!$vt$D!#41/DQGo!#8G3H:Q@2QGS!#8G0G!#7h+!#4m;!#:?+<O2SH!'x=,!#8o<30!#8oF!&>r$!#8o1!#9}&G!,7N0D!#Xd$!#:X$!#8oD`!#8oFi!#8o6!+4w6GSQ=\QGA!#:_-!s~7p!#M#&!#I]%~!#:o'!#88$9!#88%5!#88%H!#Gt3\p,5L_bb4!wd$p+03Fp+03!~`$Dp+03CQ=Op+03>p+03=p!$JE%!'QG$7p!'XV'!'-@%!&bn$p!2\QDp!2a20O<SHXp!&p$%!&ec$0p!'YQ>!x9$ip!#OR&gffQHVQDiQ:W!yV,;O2QD>Q!'XB'Gp!/Qv%HYQ!'0b&34O!'XB82:!'XB8HZQ!'+6-G!'XB>BO!'XBEA!'/v@85!'/H-84!s40x!'/F=SH[!tx2!'X-=@!'/F2SH\!sd3!'X-3?!'-k0SH]!sY3!'X-22>!sY3^Q!'X-'G!'X-UH!'/7$!$K%%p!/I~$!$Up%<!'X8&H`!sK3;!sK+!3`1/SHa!sP3:O!'X8%2:!'X8&Hb!sH$N!$X|%9Q!'X8&2<!#Mm$c!sh0=!sh+!3`1&SHdO2SHeO2SHfO2SHgO2SHhO2SHiO2SHjO2SHkO2SHlO2SHmO2SHn!'XB1G!#=d$4wQ!'V`,GO3SHoQ!'V`3!s>$p!wc2!'V`4CO2Q!'SR%HqQ!'SR-G!'SR'Hr!sm2CUQCVO4SHs!{{0!'RN%HtO2SHuO2SHvO2SHwO2SHxO2p+01CQC6QHoQHxf~!s1$pQHwfz!s1$qQHvfv!s1$rQHufr!s1$sQHtfnf!-]Z%!#7@%HY!'RQ+!~+$H!235$!sX$ZQHmp+01k!s4$[QHlp+01g!s4$\QHkp+01c!s4$]QHjp+01_!s4$^QHip+01[!s4$_QHhp+01W!s4$`QHg!%&A4!#BJ$y!#E=2yO1SHz!#E=%!-z#CHyQHz!#E=&z!#E=3cO4SH|QH!%oQ,F!/{a/Fk!t8&}!#GsCiQFk!#Gs&k!t84eO4SH~QH}!#FR54O2SI0O1SI!#E|,I0O1O2SI!#FX<8O2SI3O1SI4!s]-!#^6$I5!#F^22O2SI6!#Fa22!#F2+U!s6%!#FT/2!#FT/!%&1+SI7!#FW+3O2SI8!#FWnC^Q!'TN&Sp!2p9$pB!#DX~!#DXN!zq$aQHfQ!yP%!xD/I1Q!ww2I4Q!wR+I6QI7Q!vIr`Q!'S2&Rp!2x%$!tu$!vI~!vIRbQHe!vI~!vINbQ!'Qs&Qp!3$M$!tu$!vI~!vIRcQHdp+01G!vN~!vNNgQ!'OK&Tp!37Q$!tz$!#Nn~!#NnL4!s$9Q!'OW'GQ2[QHXO1!#5#$!#Es=!'OW+Ep!'+70p!#HGI!'OWHG!'OW>!tx&!#F\?Q2q!sN2!'OW?HXO1SI9!'OW9!sD%:!'OW9!sD%;!'OWLG!'OW>!u''!'OW;G!'OW5!s[4!sY4!'OW3!sY9!#FR0Q2=!uT&!5-G%I<!'OW6I!4#Z%I!4#Z<I9O2Q1aQI9!'OW3I:!#FC$QI!5,D0Q3C!tK&!4#M%I=!'OWF!#O2$!#bC%!'OW'!s'$!&6|+!+$T$!#3A~!#3AL!'B>+F!u0+!2:S0!#6n~!#6nF!vE~!vEM!'Hd+E!vE+6!vE~!vE~!vE~!vE-B!yi+5!vE~!vE~!vE~!}'-!vE$!#Jz%!vE~!vE~!vE~vQ!'JP&!vE$3!#D5~!#D5S!v@~!v@MyQ!'HU&B!#4J'2!y_~!y_Tp!+<;0p!-$J&!'d17p+02Qfd!#U\&VO2!w+~!w+L!%AN/!&e~$DmQ!&{H4Dl!%NS&?LO!16#5!%&p%!-LUJ:4!-L8U!&Y+r!%G++!%'uB6a!sS,!&YS<!-LBB!so%!2t8,!%HI[!-K~H!%HI67z!&CCc!&Yn-!#z:'f0f!#z%&f!s9+!#yu+1_f4QDQO2Q:D!%#e?!&C<+F]!#[D%AQ1!'8u$3Af=f>p+02n!137&!s+$!#6'~!#6'F5>p+03;O!&Ne$OQ1[O!1DB,!$?a%!+T\$!5iH%?1!#I8,!#IM$Q:W!#I`$:WQ!&?a%!#I='HWQ1GQ33!,o&%!wK$!sb$:W!%;#+!sB$!wA%>g04@kQ1=Q!#qx'Fp!#PfXO<O1g04AIf1O1O3Q2?Q1!3OT$<Q1bQD>f!$Q#%!#Q#0O2O2f0f@O1O2i2v3Hne!y`$vf;OmQHK!$^<+p+03:!s5,OBQGvg04A!#rc$!#d?,!'5A/Fg!#d?$I!-^qCFeQFg!#d?&gO!%gH6I!-^n531O2SI?!#fu1I?O1SI@!tJ&A!tJCI?QI@!tJ&I@O!#fu5QIA!#e`52O2SIB!$+[-IB!$,4?6O2SIC!sW0C!$,46!yC$!#eQ0!5yH+!#dx'0O2SID!s0%!#e^/0!#e^-ID!~=,HTQ!#:12!3@{'2!397$IEO1SIFO2!399+!s4$!399-IFO2SIG!%@`2!396,IF!3962!393/!sb0!sC$!%IN~!%IN6!%HU,!%IY\!-}9-IEO1O3SIH!%Il2!%?IEIH!%9y,!%J0DFq!#4A&pQIG!#\9%1af1!vv$!vx0!%J9%Ap!$$8$!sp$!#73pti2w!%Tz&!&hY$w!s+$!%JQ]OBi2x3sf!te%xOB!s-1!s+$!%7$/!2Sa%1!2Sa%0!&j2%!sJ%\OB!s`01!s`'!s2+!s+%!'e07!'eH>!tD:k!tD3!s-C!tR-!-^d;!t::g!t:CQ;gf9O6!s5+!0~d';!2Xv$O2!#7y-!sb2!sS'p!#}>$!sUB!s+$1i2y5R!2fD$212yi2z5H!s5+z!s+$[!uI$!s+%!-_n%!'e\'1!'UA$5000i2{2e!%[d${i2|3Rpa!s3$|i2}3Rf!y|%}i2~3Rs!y}%~i303SSPpB0130i313GOT!s3$1!t57!&0B$!tU$Xi322S!sR%2!sR'1!sR<34FRhi!sT$3!t$+1!sT;42WM!sR$4!sRE52MU!sR$5!sRE62MI!sR$6!sR=!3%2<1!2@Z30p!+9W+!3hZ<Z!#?,$p!4+EDp+01fQ56p+01eQ2KQ4sQ59Q!45x$!4<+2Q2LQ57Q4rp+01`OOfb!3q;%_!$5R$22!$5R-ei373H!389$37i384Hpfx!s4$8!x,E94Hplz!sT$9!w,E:3Hpl!sS$:!sSE;4Hpre!sT$;!sTE<2WF!sR$<!sRE=2B!sR%=!uW+!sR<>2EB!sR$>!sRE?2E2!sR$?!sRE@3FRs!sS$@!sSEA3HFt!sS$A!sSEB3FR!|3%B!v%EC2F!{_%C!{_V1A!4=x3@f~f}!{Y:f!&Ae%!5p<0fuQ3GftQ2KQ3EQ!5[]&!s^0!$cE%!5oy$fpQ2LQ3!2;7%faO2foOOQ2MQ2\O1Q2Rf!&=H%1!&4S/!#HZ$!&~J$2i3D2!vo&Di3E3!{W'Ei3F3!{6'Fi3G2!zm&Gi3H6prefi!sO%H!sn$]i3I4jk37!s:$Ii3J4jk1!xq%Ji3K3jk3!s3$Ki3L3jk8!s3$Li3M4jk4!wJ$3Mi3N3pad!s3$N!6,/<i3O5K_padi3P6K_jk40i3Q5K_jk8i3R!s/$3i3S!sB$12i3T!s0$37i3U4K_p1i3V8K_!u:%i3W4K_pli3X5K_plzi3Y5K_pfxi3Z4K_Ftn0112h0101<113O13P13Q13R13S13T13U13V13W13X13Y13ZfFf!-m^&1i3[6Ha8iff!uK$[i3\3Ha!us%\i3]3Ha!w$%]i3^3Hn!s3%^i3_3Ht!v\%_i3`3H!3EH$3`i3a2H!~h%ai3b4ALLW!s4$bi3c3Hrp!s3$ci3d2Hr!s2$di3e4Hrzm!s4$ei3f3H!s3&fi3g2H!tB%g!u#$6i3h4Hlo!sa%hi3i3Hlo!s3$ii3j4ZERO!s4$ji3k3REL!s3$ki3l2L!~z%li3m2!tb&mi3n3BIG!s3$!/M6$2i3o2!uw&oi3p2!u\&pi3q2!u[&qi3r1!uZ%ri3s2!t|&!&:2%i3t2!u]&!2:T$q!s+$Yi3u2!ty&ui3v3bi!uI$3vi3w2w!#3f$wi3x1K!s1$xi3y2fc!s2$yi3z3x3!#8F$zi3{3x2!{/%{i3|3x26!s3$|i3}3x25!s3$}i3~3x!,3L$3~i403x19pB01!{3%2ui413x1!s`$41i423x1!s`$42i433x1!s`$43i443x1!|&$44i453x!|D%45i463x1!tc$46i473x1!t%$47i482x!to$48i492x!t4%9i4:2!3K}$4:i4;2!3Li$4!#Zj$ho").
Qed.

End FmtFp.
