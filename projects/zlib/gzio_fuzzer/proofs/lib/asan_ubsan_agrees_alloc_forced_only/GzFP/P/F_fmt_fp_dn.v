(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/P/F_fmt_fp_dn.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 3 of its 602 lines of code are new or changed and 6 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/GzFP/P/F_fmt_fp_dn.v of this fuzz target, with its module paths changed; 16 of its 602 lines of code are new or changed and 16 lines of the source are left out. *)
(* reloc-zl14g5 fe9c84a08cd85b139663aa580c9316ff *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
(* reloc_lits: moved to the unpatched link (inv3) *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.SF Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.P Require Import F_memset F_memcpy F_fwritex F_pad F_frexpl F_divtf3_main FmtFp_split FmtFp_splitR FmtFp_splitH FmtFp_facts FmtFp_facts2 F_fmt_fp_lib F_fmt_fp_calls F_fmt_fp_pre F_fmt_fp_pre2 F_fmt_fp_pre3 F_fmt_fp_pre4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_fmt_fp_dn () := KReplay.lz_vm "#%E]I47Corelib4Init9Datatypes3nat00C!sE;7nat_indI45stdpp9bitvector;definitions2bv00K!sj+7Numbers7BinNums1N02!sD=8positive!sKI3!uA<6option00I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4GzFP1P<F_fmt_fp_pre4midK00!tW<4list!sF/!v/4Z00C;!tst;!ts+dn5FmtFp4midvC!v,s3Lib3Arr6u32arr!t-x5Image5psegsC56Stdlib6ZArith6BinInt1Z3addC!zX@;bv_unsigned!z_>Z03!z:G1!xa25Logic2eq!|P>6lengthK!}7@2!sEA!tF93and00!v;<2le!sB>t!w|t4Spec6Prelim4znthC!}=~_lib4wval!xC@1!sD@2!yn=sub!sC=pow!sC<6shiftr!~y=prod00!wCy!~R%?!~b+_innerK!tZA1K!#6NB1!~?x4Exec3evt!#5_~!#5_';!#7d&ost!uEx6MState2MS!#5exFrame3mkR!#5F@7Z_to_bv!z|=mulC!#;f~pre4K_Ft!ymD2C9!tUm6Common8PropExec7seg_romC!#6766eq!#@b$!sB65False!#=s3!sC%4True!#@x-!sB41!t?89!s{$_indC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK!#@U~!#@U'1!#?o~!#?o+finv!z6~!z6$5K_pad!}6x2FP4frm0!xM83not!xGA3Sem7reg_ge!#4,x4Step8rw_cells!#8A<list02I!#4QwCells4cell00K!t0~!t0$1!t0~!t0%5!zm~!zm$6K_jk40!{|~!{|'jk8!}2~!}2+lz!t4~!t4+fx!#:^~!#:^%pl!#5m~!#5m'2Fp!}bB!{N~!{N&2!z?~!z?,3!|\~!|\,12!t5~!t5,37!t5v9F_fwritex5wfile!u@~p_lib2zb!vK~!vK$8K_prefix!#Ee<b2z!sC=eqb!~J~!~J+!#LOx3Mem7mem_!#A0v!#J2+5munch!#4\~!#4\'3Wfp!u@~5wmono!u@~!u@,8hi!#A`$!uE~3stk!z|v5F_pad7got_ssp!t/|9ssp_guar!#Gvx7ZBridge7zr_word!#Y#<bool!#]|=3lt!#3&t!#]a0upd!t0~im3u3!#\y<4land!#\]A!#U#v;!|6$_factsD!|L+!#\@$_ste!#@F=!wx$!#Rg85proj!uc=6ltb_ltC4!sF&9micromega;ZifyClasses7rew_iff!sm=of_na!smC5mkrel!tu87iff_sym!t034Znat5Nat2Z7inj_iff!#Ub72eq!uw5Peano2lt!s{>6inj_!sH@9is_nonneg!ut<>pow_po!sND:pow!sJ&I!vH5:ZM!vS,!s_$!yn$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eK!#[b4!{D-uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op205K!uOA1!v6<8B!t\&C!yC@CZ!sT$Checker_sound!sXA=!sX0C!xs<4find!#G;~_lib:wval_range!~x88!#aq$_rK!uJ@!|A0!waE5Psatz06!sOK2!tLN!zIG5!yvE1!yvI3!t<F!#Oq~p_pre=pow2_sh!x6%!vsK4!u{>3Pol!uyK!}cF4!#N7~_pre8q9!usQ5!sOK7!xOF!uxF7!sIE!#_f~!vC$;dn_carry_eq!#?2<modulo!tZ~!tZ$?shr_smal!#4'&!t^;9mod!sO%!#6$59SatDivModCZ_mod!#=u%!#>HB7div_mo!#E=<3di!#sX<=mod_pos_bou!#F%=!sM$neg!sM25!u/$8PreOmega1Z;div_0_r_ext!sL>mod!sL+!#Kgv9LiaTuning9zify_done!#>S;:comparison!#r|3!sL9!#7hN!#6RF!|^F3!#X4xArr;!$1~$_rea!#=7~!$'{%!$,0v!#ZN&2wa!u7~!u7$>nth_error_!uA$!w~5!#Kk-;!#LZ%_re!}8=6to_nat!}u=max!#L{Dapp!sK68ZifyInst@!#Mk$_!t:%!#61>8max_spec!$5D8or!#ICG6!#vP:?!s<2>Riscv!sE+=ov!zG$_bytes!y@|3le4!$$O~6v_addi!$'t@9bv_!$::&!$B>B1!sqAD!$+g%_obligation_1!$$<H4sext!t+A:bv_extract!$6Q=N01!xcK6BvBase@le!xV%_to_wo!#]Cy3Mem4sx32!t+|@sext!v@'_le4!#=B<add_0_!$Akx4StepD!$@~&_!y%'!$A\C6!sK&!{v~9b_adds!#>,z8StepFast<sf_load_goal!t9~ast;sf_evt!#_4%!|x?5Instr5instr06!sRHmsize03K!}xItree02!sSO1!#7EY:fetch!}b$!#axA2!t0Z8is_ecallI!vrM0!#5@ADecodeC:d!s-$_any!y1~ast?sf_install!zL$K!v%Y>machine_result01I!$3lC4core00K!sOJ!#8qI9bvmap_setI!#=lY!u@'state!$G#u!wE07sf_refl!#5#~5v_an!#pk~geBinr64!$Qv'_lit!t>~ge6zr!t2$!yRD5alu64!#4vGaluop0:!$Cr~7alu_and!#7&M:!z>~ast8sf_congT!#KS~_pre>land_sx32_mask!#FO~6v_srlw!#?/@8bv_swrap!$KlAbv_!sL%!z$G32!z$N7!szFlow3!$KD~c6w!vJ$!zON=!#4Y~5!#Cd$!#EH{F!#EH6_r!w|N1!~~~!~~&!uwz3Arr?!#Y6%store_ok!#A/Z!sfb<write_to_mem!#NGQ=!x$$!#NL&!yA}>!uZ%!#OZ$4'!#7,~st=sf!wZ&goal!}DN7!tf~ast@!#DL,!tn$!t=~ast:!#Kn%mem!{i|<!{i&!zA$!t4|3!$1Av3!#Tr%=!$=B%!wY~9Store!xq$!$TY&_frame_n!#`nA8or_morph!#zt8!#b@$fl!slB6mkapp2!sLB3inj!#b$>7Inj_Z_Z!t;Ceq_iff!#A9~_preAwfile!ve&below!x%~Fast=munch!{P%_n!t;x!$?#$6inside!t0~;wmono!}k~!vT,;stk!vR+!#j#;eq_d!#hF36Specif7sum!$>K%!{j76eq_sy!#58x!$lK%<!#NH~!#m~2=wval_upd_sam!wdu!$?g-<znth_zupd_eq!t8~im7z!${T$!v[~!v[$>!v[+other!uJ~im=!v\,neq!#FG~8!#FG%i!#@YM8!#Oz~6v_mulw!$irEmul_div!#d%Hul!#J1~!#N_%mu!#N_OC!yZt2SF;SFW1_lemmas:swrap32_eq!teN5!sRG;branch_cond05!#a$H6bv_ltu!#6Mw!#Xv31!t5~!#m&%!uy&pc!$I#73and!%$vy3Arr:upd_!#5Py!#49-;z!t7-!#<S;ltb_!$@m97f_equ!%/|-!$/&=1!sLH3C5!#y#'!#xw%6PosDef3Pos7!sP%e!%?#<CompOpp!sG,5Lists7ListDef3n!ua><pos_div_eucl!$&=<opp!ts@3mul!sGAad!$5O<7pos_su!$WL~im7upd_na!#?|~!#H<$!#4T&!$:N'!t@~!t@$;!t?'x32".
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



  Hypothesis L_0bc :
    forall m (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x23 x24 x25 x26 x28 x29 x30 x31 : word) fc K
      (ws : list word) (big : list Z) (lo a r rp z zm : Z),
    midv K m fc 0%Z ->
    u32arr psegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    length big = 128%nat -> (forall i, (lo <= i < zm)%Z -> znth big i = wval ws i) ->
    (forall i, (zm <= i)%Z -> znth big i = 0%Z) ->
    (0 <= lo <= a)%Z -> (lo <= r)%Z -> (a <= zm)%Z -> (0 <= z <= zm)%Z -> (zm <= 128)%Z -> (r < zm)%Z -> (r = 0 \/ r = 122)%Z -> rp = (bv_unsigned sp + -1056 + 4 * r)%Z ->
    prov_G (K_p1 K) r (big, a, z, 0%Z) ->
    ffp_G o0 w fl t (K_p1 K) (K_prefix K) (K_pl K) big a r z = Some (o1, ret) ->
    evt psegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 (K_p1 K)) x19 (Z_to_bv 64 (Z.lor t 32)) x21 (Z_to_bv 64 rp)
               x23 x24 x25 x26 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) x28 x29 x30 x31)
          (K_Ft K) (Z_to_bv 64 0x28580) fc None m (seg_rom psegs)).


  Lemma L_dnin : forall (k : nat) m (x1 x7 x9 x10 x11 x12 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word) fc K
      (ws : list word) (big big' : list Z) (e2m sh msk q9 lo zm d z c c' : Z),
    midv K m fc e2m ->
    u32arr psegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    length big = 128%nat -> (forall i, (lo <= i < zm)%Z -> znth big i = wval ws i) ->
    (forall i, (zm <= i)%Z -> znth big i = 0%Z) ->
    (0 <= lo <= d)%Z -> (d < z)%Z -> (z <= zm <= 128)%Z -> (1 <= sh <= 9)%Z -> msk = (2^sh - 1)%Z -> q9 = Z.shiftr 1000000000 sh ->
    (0 <= c < 1000000000)%Z ->
    fmt_fp_dn_inner sh k z (big, d, c) = Some (big', z, c') ->
    (forall m' ws' (x7' x28' : word),
       midv K m' fc e2m ->
       u32arr psegs m' (bv_unsigned sp + -1056) ws' -> length ws' = 128%nat ->
       length big' = 128%nat -> (forall i, (lo <= i < zm)%Z -> znth big' i = wval ws' i) ->
       (forall i, (zm <= i)%Z -> znth big' i = 0%Z) ->
       (0 <= c' < 1000000000)%Z ->
       evt psegs POST
         (MS (mkR x1 SPv gp tp (Z_to_bv 64 q9) (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) x7' sp x9 x10 x11 x12 x13 x14
                  (Z_to_bv 64 sh) (Z_to_bv 64 c') (Z_to_bv 64 msk) x18 x19 x20 x21 x22 x23 x24 x25 x26
                  (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) x28' x29 x30 x31)
             (K_Ft K) (Z_to_bv 64 0x28700) fc None m' (seg_rom psegs))) ->
    evt psegs POST
      (MS (mkR x1 SPv gp tp (Z_to_bv 64 q9) (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * d)) x7 sp x9 x10 x11 x12 x13 x14
               (Z_to_bv 64 sh) (Z_to_bv 64 c) (Z_to_bv 64 msk) x18 x19 x20 x21 x22 x23 x24 x25 x26
               (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) x28 x29 x30 x31)
          (K_Ft K) (Z_to_bv 64 0x286e0) fc None m (seg_rom psegs)).
  Proof using AB AF GLO J256 SPHI.
    ltac2:(KReplay.run1z (kr_t_F_fmt_fp_dn ()) [] "#=:Dp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp'2p'3p'4g0000S10g000OQ!s-$10S11g001SS12g0021S13Q!s%1g002VS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;g003;S1<Q11Q12Q16!s\%=O1pB1!tM$>Q1;!s%a!t$%!tH$?O1S1@g003]S1Ag005DS1BQ1;O1S1CQ1Bg005dS1DO1Q1BQ!s-%D!s%>g006BS1Ef=fTf>f9O4S1Fg007lS1Gg009LS1HfUg00:mS1Ig00;JS1JQ1:p,2spO2S1Kg00<4S1L!vf5<RS1MQ!vX%NO1!s$,S1OO2S1Pf=O4S1Qg00=7S1R!wk%=QS1SQ1;f>O2g00>1S1TQ!s%~!s%~!s%~!s%~!s%3g00>PS1U!x$%VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^O1S1_O1S1`!xi/!s$IS1a!s/'bO1!s$~!s$fS1c!s95dO3S1eQ!{:$Q1SQ1Df>O2Q!s>%f!}0%>oS1gg00?JS1hf:f0O2S1ig00?fS1jf0f9O2O2!sj$Dg00@BS1kfAf1!{}$AdS1lfBf1O2O3!#3s$i201ipB1120S1m!~?$i!sd%Q1k!sQ%g00CIS1n!sY'!sT'oQ1gQ1hQ1nf;O2S1pQ1hf;!tO%S1qQ1jf:f9O2S1r!sP%f:f<O2Q1hf<g00CgS1s!~U$9O1S1tO1S1uO2S1vO2S1w!t''sQ14O1fA!s_%A!s7$MQ!#6b$xO1S1y!t>%z!u+%fAg00DES1{g00DbS1|Q!t4&!#7C%}fBO2!s}'O2O3S1~!sa-E?S20!sY'!s%;M!s+-!s/%M!s>1!sA2!s>/!tU%2!s'$2O1S23O1!s$OS24O1S25!s2%6fC!u:$27!wS,=O2S28Q1jf=Q26!v<$29!uY$<g00E_S2:Q2:!#8:,O2S2;!s-&<O1S2=g00F?S2>fEfbf?g00GkS2?Q!sL$Q2?!sb-fHf@O4f>O4S2@O4g00HKS2AQ2<Q!sW:Gf?O4f=O4O2S2BO3Q1>Q1C!#:W&EfOf3fPfKO4Q1GQ1Hf4Q1Pf3O4S2C!|%-;f4!|%'2D!|A0O!s>&!{%$!z5$L!|4$2EQ!|/$K!|/,Q1kfRf1O2Q1lf8f1O2S2F!{M1!u6$E!sU,S!sU%!{s2!wC,HO2Q1jfH!w@&g00HmS2GQ1Hg00JKS2Hp,2m0O1g00L<S2Ig00M[S2Jflg00O:S2KQ1:Q1PO2S2Lp,2gpp,2tpQ!s>$fOO2S2M!s3%Q1IQ1Pg00O`S2N!zr$5O1S2O!uY%O2S2Pf8p,2spfjfifhfgfffe!sp&QO2S2Q!s3&IO2S2R!s3&!tI$Sfdfcfbfaf`f_f^f]f\Q2Pf7fZfYfXOOg00P=S2TfVO1!t]'s!|@@!{}/!|U/!{w&UO1S2VO1S2WO1S2X!{T'Y!{k9ZO2S2[fWg00QbS2\!#@^$2]f:g00RDS2^Q1HO1O7!wo-!s+Di214x28'!xC$1i223x7!s3%2i233ws!s3%3i242m!s2%4S2_Q!xN$Q!xI+Q2IQ2JfbQ!x/6EO2S2`!x//Q2NQ2OfB!wz'afa!wz%!w?+f[!sc&GO2S2b!s3&@O2S2c!s3&FO2S2d!wc%fWfVfUfTfSfR!t76A!t7%fQfPfOfNOOQ2TfL!x4?!x'-!wU,S2eO1S2fO1S2g!s;,hO2S2ifMQ2]fcQ!wL4S2j!wUM!x#O52c!wW%5i261c!s1$6i271z!s1$7i281d!s1$8i292zm!s2$9i2:2lo!s2$:i2;2q9!s2$;i2<3msk!s3$<i2=2sh!s2$=i2>3e2!sd%>i2?4big!tG%?i2@3big!s3$@i2A2ws!s2$Ai2B1K!s1$Bi2C2f!tl%Ci2D3x31!s3$Di2E3x30!s3$Ei2F3x2!tY%Fi2G3x28!s3$Gi2H3x26!s3$Hi2I3x25!s3$Ii2J3x24!s3$Ji2K3x23!s3$Ki2L3x22!s3$Li2M3x2!tC%Mi2N3x2!tC%Ni2O3x1!tC%Oi2P3x1!tC%Pi2Q3x1!t%%Qi2R3x1!t%%Ri2S3x1!t%%Si2T3x1!t%%Ti2U3x1!t%%Ui2V2x!t$%Vi2W2x7!s2$Wi2X2x!sW%Xi2Y1!vu%YS2ki2Z1kpB012ZQ!#L}e@Q1AQ1C!#9}+!#LVFQ1FQ1QQ1eQ1fQ1mQ1oQ1qQ1rQ1wQ1zQ1~Q27Q!#<H$2=Q2>fEQ1Uf?Q2@O4Q2BO3S2lQ2_g00ShS2m!sK&GQ1UfA!#;c:JfBO4f@O4O4Q2=Q1<Q2<p-0f0g00TDS2ng00TaS2oi2[1on10112[000210!s#$i2\1e!vV$\S2pg00U=S2qQ!#=#?IfAO4f?O4O2f1O6Q!t3$UYS2r!#5/9c!#5/1d!#3l5C!#3l%b!#4z$!#9=/KQ1:fHO2S2s!s3&AO2S2tQ2bf[!#4r2Q2afR!#4[$!#4Y$MO1Q2ifNQ2]fd!#3h-f0O2i2]1HpB212]i2^4CONT!v+$^i2_2HI!s2$_i2`2Hc!s2$`i2a3Hq9!s3$ai2b4H!~U$012bi2c3Hsh!s3$ci2d3Hzm!s3$di2e3Hdz!s3$ei2f3Hlo!s3$fi2g4ZERO!s4$gi2h3REL!s3$hi2i2LB!s2$ii2j2LW!s2$ji2k3BIG!s3$ki2l2MV!s2$l!s+$5!s+$6!s+$7!s+$8!s+$!u$%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$!tM%C!s+$D!s+$E!s+$F!s+$!tR%H!s+$!vI%J!s+$K!s+$!u=%M!s+$N!s+$!u\%P!s+$Q!s+$R!s+$S!s+$!w?%U!s+$!uH%!ug%X!s+$YQ10Q2k!~;~!~;uTfcO1!~?/Q2_!tJ$Ef0fdfNfIO4!#FL25f3fSfNO4Q2CQ!#F$1R!#F$3O!#F$$u!#F$$N!#F$0Uf1O2Q!#Ew7u!sL,V!#EwAK!#Ew$K!#Ew%!~A:o!#@J6RO2!~H6N!#@G&v!#EC&mflfk!#EI$!s`&TO2S2w!s3&LO2S2x!s3&SO2!#Em$!#EF-Q2vf7!#A0$!~R%<O1Q2[fZQ2]f:Q!#CbW!u~$!#9b$!#:N$!#:a$4!uw:e!uw2s!up6E!#5:%d!um%!#GU,!uS&JO2S2y!s3&CO2S2zQ2R!uO%!#5>-!t&6D!t&&TfSfRfQ!u}%2!#5Q$PQ2]ff!u}212^!s+$lfL!{h$=O1S2{Q!s%2!{k1g00V8Q12Q!#HL$|Q1;O2Q1Eg00VdS2}f;f:f9f8f7f6f5f4f3f2f1f0O<f{fef`!{U4Q2}f@f?f>f=f<!sd1O<S2~f3fjfe!{s8i!{s4f!{s$30!{s%e!{s1l!{s<30!sL,m!{sBb!{s%b!{s@p+01G!{v7iO2S31!x'6e!{y&32!{y&p+01Ep+01Dp+01Cp+01Bp+01Ap+01@!su&kO2S33!s3&cO2S34!s3&jO2S35f~f}f|f{fzfyfxfwfvQ32f7ftfsfr!y7$Q2}fGfFfEfDfCfBfA!wS,O<O1S36Q2[fq!|Tw1gg00XKS37f}g00Z5S38Q2}!xv5!y\%O<S39O!wc$gg00[[S3:fgO1!wa$1Q2|O1S3;g00]8S3<!x?'JQ2|f0O2Q1sQ2VO1O3O1S3=!sE$!sS$QS3>!u~&!zC8f4O<S3?O1!y-$3>p,1Ff1O2S3@!y90Z!te%^;S3AQ1Hf}!xM$KQ!#i#3Q1MQ16O1S3BO1S3CO1S3D!#L|'3EO2S3Fg00_^S3Gg00`>S3Hg00a`S3I!yP'nO2O1S3JQ3GQ!sD$cBS3KQ1bg00ddS3LQ!vJ&!sF$Q!s_'p,1w!s`%M!s@5t!s@%N!s@'KQ1\g00fKS3O!su;2fl!s\%P!sA2!#O{0M!#]y33!#]|3M!#3Y$3QO1S3RO1!s$?S3S!tE%T!tE2g00h1S3U!t~$S3VO2O1!sI5iWS3W!sI&X!sI9k=S3Y!sI&Z!sI9lbS3[O2O1g00nJS3\Q3HO1O3S3]O3!s$64Q1gQ!y3>!#aG1!#X3$3^O1S3_O1S3!#iV,S3aO2S3b!xm+njS3!#U/&bO2S3d!u$,KQ1Wg010LS3e!x6+!t{'!tf=!#Yp,!tI1fO2S3g!t+-`g0122S3h!t+5!t&@!s+-!u]%iO1S3jO1S3k!t=,lO2S3m!t=-ag013YS3n!t=9g015@S3of}Q3[p,3fl0p,2j1p,2j2p,4lbfwp,1Bg016cS3pp,2o0O1p,5junk0O9Q1g!#8='g018FS3q!xx&rO2Q1hQ3rQ1s!u&&s!#9[$!sY,Q3Z!sL&Z!#gZ,!sI%RQ1DQ3Vg019oS3tg01:LS3u!sQ$!~1$O3!sN-X!vP$s!|M:!|G+9!vF%vO1S3w!vV,x!s1,yQ3rO2!t&&!uM&:iS3z!uM&{O2Q1jQ3{Q1|Q1}Q1sQ2WO1S3|O2S3}!#:9$!s$7!#A@9}!#;A6`!#D97]!so%f|!#AG$!#:H/!#P3%f[!s`'faO2fu!#:\$fqfpfofnfm!s|6\!s|&!#E'%!#;0'!#8-7f3O<!#A\$hQ2]f~!#P//1Q37!#<`$38Q3?!#9v%Q3:fj!#9q$3;Q!#9E&Q!#9@'!#<6/!t>,!#<@$~!#9@$!#954!|7%p+01AQ3F!{X'J!{a-bQ3LQ2~!#71-!#7o'!#7^/Q3O!sN2!#7G'!#612Q3U!sQ$S40!#5>5Q3W!sD&1!sD8Y!sD&2!sD%!#5PB!uS&!#4g%Q!#4b'eO2S43!#4b0Q3e!u:+!#4]7!ss&!#49/Q3h!s[5!sY4!#3U/Q3n!sY;o!sV&!#3N>Q!#3IAQ3q!vB&4!~v%44Q!#3<542!sD&2!#3<840Q3tQ3u!sG$!#32341Q1IQ3yQ44!~G0Q3z!tK&5!~B%45Q!~/@!{B%k!{B>C!{D9O<!#AY&!{??B!{?@}!|E9f6O<S46!{\I!sN1!{\@46O1S47!{\:!sD%8!{\:!sD%9!{\MB!{\6fO2S4:!{\5!u:'!{\<B!{\6!s[4!sY4!{\4!sY:o!sV&!{\c!vB%;!{>&;!{\89!sD&9!{\:7!{\'9!{\78!{\';!{\4!tK%<!{\&<!{\>!#O%<B!#:f6d!#:f7a!sr%!#N`$!#N~&@!#N>+Q4:!sf&_O2Q43!#;+&!#:m+!s{6`!s{%!#;/&OOQ3~Q2iflQ2]p+01C!#cR0Q3:fm!}p>!#OL7f;O<O1S4=!}sEE!}sBD!~z9O<S4>!}sJ>!}sM>O1S4?!}s;!sD$@!}s;!sD$A!}sME!}s031!}i6>!}iBE!}i7>!}i@E!}i7>!}i=E!}if!v8$B!}K&B!}i8!$/~$Q4A!}i:?!}i'A!}i7@!}i'B!}i5!tK$C!}i&C!}i?!{I536!{#EF!{#B!|,8f:O<S4D!{#JD!{#MDO1S4E!{#;!sD$F!{#;!sD$G!{#MF!{#15!{#6D!{#BF!{#7D!{#@F!{#7D!{#=F!{#f!v8$H!za&H!{#8G!sD&G!{#:E!{#'G!{#7F!{#'H!{#5!tK$I!{#&I!{#<!#9h<F!#9h6hO2Q32!~@$!#9Q'!#aL7f~Q35Q34Q31!#a-2fu!#9V5d!t]%!#9x&OOQ4=Q2ifp!#9V%G!#9V2!#9L6IfH!#ax6O<S4J!#DAFI!}KB!t+8f=O<S4K!}KJK!}KMKO1S4L!}K;!sD$M!}K;!sD$N!}KMI!#DA5mO2S4O!}U6K!}UBI!}U7K!}U@I!}U7K!}U=I!}Uf!vB$P!}7&P!}U8N!sD&N!}U:L!}U'N!}U7M!}U'P!}U5!tK$Q!}U&Q!}U=!vC/J!z]?4J!z@JJ!z@MJO1S4R!z@;!sD$S!z@;!sD$T!z@MJ!z@6nO2S4U!z@6J!z@BJ!z@7J!z@@J!z@7J!z@=J!z@f!vB$V!yz&V!z@8T!sD&T!z@:R!z@'T!z@7S!z@'V!z@5!tK$W!z@&W!z@:!#8m<J!#8m6l!#KW7i!sr%!}n$!#9+'!w;$Gp+01Fp!#sf0Q4!#yI%fgO2S4XQ4Op!#9S2!#9J+!t>6h!t>%!#9d&!#_Y'J!#8o8!#_Y&t!#9a%K!#9a2!y9'L!#8mAK!t09O<S4Y!}SJY!}SM!sQ$!}P9!sA;Y!sA-!}JGM!}J6qO2S4Z!}J52}fL!ux9O<S4[!}gBM!}g7[!}g@M!}g7[!}g=M!}gf[O1S4\!}I&\!}g73Y!sL&]!sL&]!#k@9U!sN$!}t']!#k;6W!sI%!}y&\!}y5!t7$^!}y&^!}y;!vS/N!x@6rO2S4_!x@8M!xB9O<S4`!x@BN!x@7`!x@@N!x@7`!x@=N!x@f`O1S4a!wr&a!x@;!sL$b!sL&b!x@=`!x@,b!x@:`!x@,a!x@5!t7$c!x@&c!x@8!#79<N!#796p!#797m!sr%!{~$!#79'Lp+01Kp+01!su$Ip!#7M'Q4_Q33Q4Zp!#7V5p!#7C4!t@6l!t@%!#7]&!#7;'N!y{9!#7;&x!#7;%O!#7;:P!{86tO2S4d!{88O!t?9O<!{5BQ!#lK6}!$PS$!sw5O<S4e!{R@Q!{R7e!{R=Q!{RfeO1S4f!{+&f!{R;!sL$g!sL&g!{R=e!{R,g!{R:e!{R,f!{R5!t7$h!{R&h!{R9!vQ/R!wI9Q!wK9O<S4i!wI@R!wI7i!wI=R!wIfiO1S4j!v{&j!wI;!sL$k!sL&k!wI=i!wI,k!wI:i!wI,j!wI5!t7$l!wI&l!wI6!#3s<R!#3s04!$Lu6qO!#3l'Q!#3l'P!~,$p+01Np+01Mp!#4$'!}t&v!#|R'o!s0+u!sl%!#4F2p!#4=:!t[6p!t[,!#4W+!#45'R!y^9!#45&|!#45%S!#45:T!z[9S!t#9!#3u3!zX1U!#xe6}!$AD&!su3O<S4m!zu=U!zufmO1S4n!zO&n!zu;!sL$o!sL&o!zu=m!zu,o!zu:m!zu,n!zu5!t7$p!zu&p!zu7!vl/V!vl9U!vn9O<S4q!vl=V!vlfqO1S4!$16%4r!vl;!sL$s!sL&s!vl=q!vl,s!vl:q!vl,r!vl5!t7$t!vl&t!vl4!~a=V!#?V6x!#?V7uO!}3+U!~h+T!|`$p+01Rp+01Qp!~|+!sr&z!~^+s!s0+y!sl%!#3B2p!~|;!t[6t!t[,!#3>2!~n+V!y69!~n&p+01A!~q&W!~q;X!z69W!t&9!~q:!z3$Y!$'}e}!$j90!tI,O<S4uO1S4v!z&&v!zP;!sL$w!sL&w!zP=u!zP,w!zP:u!zP,v!zP5!t7$x!zP&x!zP5!v7+Z!v7hY!v99O<S4yO1S4z!ui&z!v7;!sL${!sL&{!v7=y!v7,{!v7:y!v7,z!v75!t7$|!v7&|!v72!}_=Z!}_7|!}_8yO!|&+Y!}_+X!{N$p+01Vp!}x$!}s+!sr&~!}U+w!s0+}!sl%!~93p!}s;!t[6x!t[,!~53!}_+Z!x,9!}_-E!}_&[!}_3!yY$\!yYh\!$f94fRfQO<S4}O1S4~!y3&~!yY;}O1S50!sL%50!yY=}!yY+50!yY:}!yY,~!yY5!t7$1!yY%51!yY3!uP5]!uR9O<S52O1S53!u&&3!uP:!sL%!$8~%54!uP<52!uP,4!uP9!sI$!uP%53!uP4!t7%!$8j%5!$8j0!|%=^!|%6p+01A!|+8}!zO,]!|++\!ys$p+01Zp!|E$!|@+!su,C!{}+{!s0'p+01B!sr%!|d3p!|F;!ta6|!ta,!|`3!|2+^!x49!|2-I!|2&_!|22!x{2_!sq9O<O1S56!xR&6!xx:2}!$}k-!sh/O<S57O1S58!si&8!y==7!y=,8!y=:7!y=+3q!s4$!yB5!t<$9!yB&9!yB1!u,5a!u/9O<S5:O1S5!$8f%5;!u,=:!u,,;!u,::!u,0:!u,7!t<$!$8W%5!$8W-!{G=b!{G:E!{G7p!zR%!yg'a!{J+`!y3$p+01^p!{c$!{^+!sx,G!{@/@!s3/F!su%!|,3p!{a;!tg9A!tg,!{~3!{P+b!wr9!{P-M!{P&c!{P<!xa$c!sq9!{P%=!x^&=!x^<2}!%2`4!sj%O<S5>!x{+3YQ!s4$!y$9>!y$0>!y$7>O1S5?!y$&?!y$/!t]2e!t_9O<S5@!t]0@!t]<@!t]0@!t]7@O1S5A!t]&A!t]+!z]=f!z]:I!z];F!xt,e!z]+d!x@$p+01bp!zv$!zq+!sx,KO2S5B!s6,D!z`/J!sx%!{C3p!zt;!tj9E!tj,!{93!z`+f!wP9!z`-Q!z`&g!z`3!x<-g!sn9O<S5C!x<0C!x<;2}!%:q&!sm3O<S5D!xY0D!xY7DO1S5E!xY&E!xY,!t32i!t59O<S5F!t30F!t37FO1S5G!t3&G!t3&!yd=j!yd:M!yd;J!wx,i!yd+h!wD$p+01fp!y}$!yx+!sx,O!yT/H!s3/N!su%!zG3p!yu;!tg9I!tg,!z:3!ya+j!v{9!ya-U!ya&k!ya9!wg$k!sn9O<S5H!wg0H!wg62}!${4+!sh1!#6$$!$97%5!$97&!$c[$<NS5J!#S+%n!s;'=oS5Kg01?PS5L!xH$!sE%3!sE%A9S5MQ1H!s@2!#Su+n!va$!$nd3!$kF+S5NO1S5OO2S5Pg01BZS5QfmO1O4!t1%DHS5R!st,{!st$!%=g7!s2+xO1S5SO1S5T!t5'!t=,UO2S5VQ1P!#`m1ng01EgS5W!#Ut&!#}7%g01GHS5!$l5%!#U_&S5YO4!u]/5X!s^+p,6canary!sW1ZO4O!#@^+!|<<n!|<:QO2S5[!zV9N!zV,m!|?+l!yz$p+01jp!|X$!|S+!s{,S!|2/L!s3/RO2S5!{w$!|}3p!|V;!tj9M!tj%S5!{Z$!|v3OOfc!{}&Y!{}&o!{}0]Q!zS'20!#4v$5KQ!zI,2!#6@%!zD0!s;'!we'21Q5PQ5Qfp!ym&Q!yh'21Q!xz621Q5WQ!xP021Q5XQ!x22!t[42!t[72!t[22!t[&q!t[42!t[82!t[52!t[3!ye<22!ye:U!#6{:R!yb+21!yb'2!~:$op+01np!y{$!yv+!sx,W!yU/PO2S5^!s6,V!z\%!zH3p!yv;!tj9Q!{N,!z;3OOfg!y_&]!y_%23!#6^1!wr14!wr75!wr25!wr&t!wr45!wr85!wr55!wr4!tD46!tD26!tD&u!tD46!tD86!tD56!tD1!y6=6!y6:Y!y6;V!y6,5!y6+4!w6$p+02!yO&!yJ+!sx,[!y6/T!s3/Z!xA%!yq3p!yG;!tg9U!y3,!yd3OOfk!y3&a!y3&7!y33!wX08!wX29!wX&x!wX49!wX89!wX59!wX2!sU/:!t,&y!t,4:!t,8:!t,5:!t,/!x]=:!x]:]!x];Z!x],9!x]+8!v`$p+026p!xv$!xq+!sx,_!xP/X!s3/^!su%!y@3p!xq;!tg9Y!x],!y63OOfo!x]&e!x]&;!#l~92<!wA&{!wA4=!wA8=!wA5=!wA0!si/>!si8>!si5>!si,!x&=>!x&:a!x&;^!x&,=!x&+<!v,$p+02:p!xC$!x>+!sx,c!wu/\!s3/b!su%!xe3p!x>;!tg9]!x&,!x[3OOfs!x&&i!x&&?!}a3!v}'@!v}8A!v}5A!v}-!sQ/B!sQ5B!sQ'!wN=B!wN:e!wN;b!wN,!$l&'2@!uQ$p+02>p!wg$!wb+!sx,g!wA/`!s3/f!su%!x13p!wb;!tg9!$mk+!x#4OOfw!wN&m!wN&C!|R;D!ve5E!ve'g01HkS5_!un$O!%;S$hQ1nQ1!%I+$Q1K!%+C+19O1S5`O2S5!ti$S5beQ5bQ!se$fw!se/3[!se%3[Q!sR%Q!%W5&!yg$Q1Tp+02JO1!vL$!%U~9!ue+gO4!x0%4S5c!%WN%RQ2=f0!%Vf%5cO2S5dO3pB012[p+01Vg01JPS5eQ2=g01K0S5fp!#42+2!tY'!tV$!tT?g01KMS5g!t\,g01LoS5hQ1IQ20Q!|%%!tw&2S5!w\$l!#;1%!#VD&I!sE$!#^:,4Q5h!xY$0Q!y&$1lO2g01NPS5jQ5iQ1{g01NnS5!$4:'!sK&!#^~-!t+$4O4Q5dn01!%Z/$20100S5lg01ONS5m!u\2!tz,!tn%6O6!vk%Q5l!%ZT?p!#8O&f!wT%dO!%#R$2mQ5eQ!v{%h!u{+nQ5e!s~'e!wq&>!si'2L!sS$!t7:Q!w2$!{Y$1iQ!w,1!s<&O2S5!{o&2!tA&!w,-i!w,?nO2Q5jQ5oQ1{Q!v{1n!v{:!v4B!tb'!v4$gO4O2!wR1!sfD!~6$h!sf%f!vt%i2m1b!{3$mf0g01QBS5pg01QbS5qQ1R!w9$nQ5pO3Q!#Bd-O2!$e?$!s;&!wV'!sX'f!sP/!sd$!sU%g01R=S5r!sZ/g01R]S5sQ1!%MJ+!t|$O2S5t!%MP%R!|/%SDS5uQ5tO1S5vQ1uO3S5wg01SdS5x!sd$!%N9%O1Q5!%V9%O1!s?$0g01TI!#YT%5uf1!sI$f0!x>%RQ10f1f0O3g01Tf!s1$!v=$n1y!v=$ni2o1x!s1$oS5yQ5tQ5vg01UIS5z!sy$vO2Q1dQ1uQ!s7%1uO2S5{O<p+01aO4Q5wQ!u\0;p+022O2S5|!u\-Q5uQ5|O1S5}!uW&~Q!uR?5yQ5|Q5}!tD&5}!tU,!tJ&cO4Q5~Q5sg01UcS6!tL%=!#{z'2S61!&/-U!s%~!s%~!s%~!s%ad!#]:2!s$~!s$~!s$]S62!#bo%uQ6!s6$3!#`p&tO1S64O1S65O2S66!{w,60!{r$jg01V;S67Q61Q63!{r&63O2Q62Q65!s7'5O2O<p,4J256O4S68Q66g01V]S69!#4$+3O2S6:O1!#?J%5uQ6:O1O2Q!sK+,2o1O2S6;O1S6<!sN-!s7$=O2S6>!sT0!|t$?O1S6@!sT-!s7$AO2S6B!sT'!~s$7O2S6C!tO0C!tO'!v9%D!sA&6!tz$Eg01WBS6FQ1}p+02!$&G%1nQ1}O2S6G!sT%p+026!sA,|!sT&7O2!#7u&!#7{&h!sb,HQ2og01WjS6I!sW&8f1O3pB!%qL$p2HapB012pQ!sR$!sc'!t+'8O2S6J!t/-!sP$F!#Cq&!%S['!uM$KO1S6LO1S6MO1S6NO2S6OQ!u6'Q6N!u41!s7$S6P!u51S6Q!tY&!u$$Q6N!t~,!tx%S6R!t{0!sh0!sF$S!tq-8O1S6TO2S6U!tY-T!tY3!sH$VO2S6W!t\1X!t\1T!t\5Y!t\1!sk$Z!t_1[!t_&3|O2S6\!tW,3|!tW+3}!v#3]!tI03|!tI5^!tI0!sh0!sF$_!tF&5`O2S6`!tF,5`!tF+5a!tF3a!tF05`!tF5b!tF0!sh,S6c!tI'd!wJ,!y&%eO2S6f!wJ-e!wJ3!sH$g!t\3h!wG1e!t\5i!wG1g!u|3jQ!%h#$3\g01XNS6kO1Q1BQ6kO1g01Y:S6l!#@0$YXS6mQ1Df2O2S6nf1g01Z6S6oQ1DO1O4S6pg01ZTS6q!s8$g01[2S6rg01[VS6s!s;'\AS6tg01\`S6uQ6ug01]@S6vg01]`S6wQ!sQ&Q6tQ!sG$Q!sB$^DS6x!tX%^oS6y!u-$4O2S6zg01_RS6{Q!s<&!&3g%2S6|O4g01`9S6}O7S6~Q2\Q6uO1Q6~O8g01`Y!t<,vO2S70g01a;f0f2Q5zQ5eQ5p!#D&&g01amf0f2!#C~%dg01bY!t?$nf1O3O4S71i2q4__ffpB212qi2r8__varmap!s8$ri2s5__wit!s5$si2t4__x1!wt$ti2u4__x2!s4$u!w_&1jf0!%j0$jf1!wB$7!x1/t!s+$uf0p!#Se&=!#B[$3i2v7__arith!t;$vi2w8__sat257!s8$wi2x!s8'8!s8$xi2y!s8'9!s8$yi2z!s8&60!s8$zi2{!s8'1!s8${i2|!s8'2!s8$|i2}!s8'3!s8$}i2~!s8'4!s8$~i30!s8'5pB2130i31!s8'6!s8$1i32!s8'!u&$32i33!s8'!u&$33i345cstr!t7$34i35!s5$!tX$35i36!s5$!ty$36i37!s5$!uB$37i384cstr!s4$8i392J!s@%9i3:3LW!s3%:i3;3LB!s3%;O4!#OW'!#NO$mp+02Kp!#t$$!#NO>!#Km$!#NO2!#L'%2S73!st$!#NO$f!#NO/h!#NO>m!#NO$73!#NO4m!#RL;O3g01c8p!#]o%1iO2!#Wb,l!s>/S74!#4=$74!#z86!s%[64O1S75!#AvD!s$,S7!&Y/$77O2O2g01dcS78!|5$!u$$!v_$jO2Q!%t?&Q1nf0O2S79!|W$Q!s_%S7!&&c$7f!wJ'2!s_&S7;p!#xM&jQ!#Ny4!sc$<!#LC17<O1S7=!#LC$7>!#LCB7<Q7=!#C>%7=!#LC77>!#Mg54O2S7?!tJ3?O1S7@!tJ&A!tJD?Q7@!tJ'@!tJ4eO4Q7AQ68Q66Q!#Dg-5O2S7B!#C>-7B!#C>$<Q6>Q6@Q!#Co19O2S7!#Co/7!#Co%DQ6EQ!#CW'7O2Q!#CL-8!#CL4!sq$D!#CO1!#;>,p+02:!#;@2!#C98:O2S7E!#C92OQ6QQ6RQ6SQ6UQ6XQ6YQ6[Q6\Q6]Q6^Q6_Q6`Q6aQ6bQ6dQ6fQ6hQ6iQ6jp-0!s%%!#7S&!s%'3GQ6kg01eAS7Fg01emS7G!#:\$fVS7H!sM$WO2S7IQ!s?$Q!s:&VO2S7J!s4'UO2S7KO3S7LO3S7Mg01g?S7NO2S7OQ3\Q6kO1O3S7P!#=J&Q6lQ1D!s+1!#=8$f5!s6'mQ1Df!yd$Qf5!sE'O4O4f2!s4,f1!skF!y,$R!sk23!s4/Q!#>L%Q6r!#=o9gkS7S!sB7Q!#>J8Q!#>E&hOS7T!vE$!#57&S7Ug01i2S7V!#>J&M!%yk$2S7WO4Q6}O7S7Xg01iYS7Y!t,7f7O6S7ZO7!#>j+!u08Q!u'V!tc&2!xg$[Q!tt/!u7'\!tt+]Q!to:8O6S7^!toE!tXA|Q6{Q7[!t=+_!ufZ!ts:9O6S7`!tRBz!uy$|!tR+a!uK-!t=;a!uNH!ve'O7S7bO8!s$%Q70Q7!#@A$q!s+$r!s+$s!#B\$!#BT$i3<4__x3pB013<i3=4__x4!s4$=i3>4__x5!s4$>i3?4__p1!s4$?i3@4__p2!s4$@i3A4__p!sl%A!#3+;!#:A%!z}%!}H%cf5!#<w&f4f3O2f7!#D&$3!|{%dQ1gf:Q1hf3f!#w6'!sR$!sE$eQ1jf5f6!#RW2!s+2!#Df'pB113<!s+$=!s+$>!s+$?!s+$@!s+$Af0!#7E+!%Vy$p+02@Q1u!s3+DQ1!$iX$2Dp!#rO&!#r^+Ap!#v<&3p!#ql&5O<!wC$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB213!#Bh$!#CY$!#Cn$!#D'%!s+$!#D|$!#Dp$!#Dd$!#DX$9!s+$:!s+$;O2O6!#A#+7;!#@p%;Q!#?B'j=p!#B|&^!#AS+}!#9D+0O2S7!%$$%7fQ1sQ75O1S7g!w^$!#>{4!xO$h!#=W2hO1S7i!#=W%j!#=WChQ7i!#=W&i!#=W8j!#>{56O2S7k!tJ3kO1S7l!tJ&m!tJDkQ7l!tJ'l!tJ4gO4Q7m!#>{57O2S7n!#>J/n!#>{?;O2S7o!sW0o!#>{69!#>{1:!#>{4!sq$p!#>{@<!#>{H<!|c0!#>xdQ!#>l0Q7O!s/'F!#>R0XO2S7qQ!#?#&kkS7r!s1%l!#;F$L!#95'sQ7JO3Q!#>r$tO3Q7N!$qU$!#>g$O3!#>f8!#=s%3!s6;n!#=k0S7u!#>_-!sdCmQ1Df3O2S7v!sn1!#>_E!#<UW!#>U%}O2S7w!#<U+3RO2S7x!#9e'y!slBxQ7V!sr&7gO2S7z!#9L'!#<j`zg01m5S7{g01m\S7|!t='UO3!t1&!#?dv7U!#?Y,3Q3QO1S7!vC$~!v2'80!#=g:5O6S81!#=7D!w_GnO2S82!t[$!vq'S83!#>kC6{Q!wI-S84!#=mL!#=e$!#=A$!#<w0!#7|%f2O2Q1hf2Q!#7e%1RQ1Df1Q1{f3!#SI,3!#=K13O2!#=H+Q1n!{N$85Q1jf3!yL%86!#<y9!#<s6?f0!#<A%FQ1yO2!#4++!$bl$2Fp+02EfEp!#<<'O!#Zk$!#<7~!#<7?!uq+!#;Y%!#|#$20!vg&g01n?p!#Si&`!vI&jQ1n!#Wg'22O2S87!#<7$2NQ87!um,!$B|%6!#@y'!s`1!w4$8!s`,8!s`,3!s`+!$4X<O!$4X822!$4X:oO!$2o'N!$4X'Mp!$&o%2Kp!$+T%2Ip+02H!sx,4!$4K-m!s3-23!su%Gp!xL+p!#A~&Cp+02Bp!#Ay&!#B0$!tg9n!tg,!$6,2O!sG$E!$4[$2:!$4[%P!$YS2!vw15!w7%!#\W/!#pq$!v~'6!v~,!#Yy$!sM+!x8$D!sx%f0O!#cV$7f1p!$6v%1cO6!sD%!t8&!sg38!sg&hQ2Nf0Q7D!t7&!so/6p+01dO6!sL%!s8$Q6J!t`'!#B[4<O2S89!#A7189O1S8:!#A7$8;!#A7B89Q8:!#A7%8:!#A73mO4Q8;!#B[5>O2S8!#[|28<O1S8!#[|%8!#[|C8<Q8!#[|&8!#[|4oO4Q8>!#B[5?O2S8?!#B&-8?!#B[?CO2S8@!sW0@!#B[6A!#B[1B!#B[4!sq$A!#B[@D!#B[HDO2S8B!#ZXrQ!#Ba2F!#BD'ohS8CQ!#Bc+YO2S8D!#Bw%!s@&K!#BL%!s:,g020QS8E!sY$sQ1MQ24O1!v]$!sQ$!s_%!sF&}O2Q7K!%\t&!sB'DQ7q!s6$!#CA0!#C?2!#BC%!#[7>3Q7v!#Z-0f3Q7u!#BTF!#@eV!#=h$7w!#@PHg021:!s?7O5!s`,!t=Dg021^S8F!wU$wQ1:O3S8G!#>b&8O8!#C/^g022AS8!xn$6z!#Ds&jO2S8IO3!#DK+26O2S8J!#C@I!uKC6{!#AL-K!#D7wwQ7VQ8I!t4+LQ!#Ca/!#EJs!#HC+8M!#E7:6O6S8N!#E7D8K!#\DF!#aP'25O1S8OO2!tP+P!y0%!#DkYB013@!#3D26HQ6c!#56%!#:T$1f3!#:&&!#;N$2O2S8Q!#EF+5O2S8Rf6!#Dj+!#E$%!s?$Sf8!#@~,!s:%TQ1hf5Q!uB$!#Z{>!#E4=!#Zu$!#E:'N!#E:%h!#6f+NO2S8UQ7gO2Q8U!s8$p+02Lf3fEfFfM!#<9$:p!#EI~!#EIH!#>~&!#Df$!s0$!v:&g022d!#r7%=p!#n|%8Vp!$[L$!#>X3=O2S8W!#=42WO1S8X!#=4%Y!#=4CWQ8X!#=4&X!#=43nO4Q8Y!#>X5?O2S8Z!tJ3ZO1S8[!tJ&\!tJDZQ8[!tJ'[!tJ320O4Q8\!#>X5@O2S8]!#>#/]!#>X?DO2S8^!sW0^!#>X6B!#>X1C!#>X'!#=X/!#>K5E!#>KHE!#Z$u!#<W%!#<U+mQ1Df1O2S8_!#WJY83!#5B:3O6S8`!#5B,83!#49F!#Qr+gQ79!$+D$h!$,U$2S8a!~Z3!#P\$j!{p&Rp+02JO2S8bQ77O2Q8bfOO!$&|$!~$~!~$Ap!$N6$!~/$!{e%!#K80:O2S8cQ5jQ8V!$$l3!#`~$!$$l0Q2Ng024PS8dQ8VQ7EO2Q8cO2S8e!#Tj+nQ8!$5w%8e!#Pj%!#6l%!tR7;O2S8fQ5!vg'>p!#d~%8g!ta5;!ta8Q8dQ8gQ7pO2Q8fO2S8h!t\0!%g6%8h!&tCB2W!#Qh9:!#Qh9!$@R$!#P#$V!#Qh'Up+02Tp+02S!y1+Qp!#O|$!sx'<!#Q[-5!s3/;!su%!t,$Np!#R_?p+02G!tg96!tg,!#RU2!#Qh$M!#Qh%B!#Qh%X!%+=7!ws2=O2S8i!ws,@p!$BH%8j!ws5=!ws=j!#3t+=!wX$8i!%+u0!sN%!t3%Ap!#h[%!sZ+>!x4%!td'!s5$S8k!xU&k!xU+m!u96?O2S8l!u9,Bp!{o'm!u95?!u96!#8x$!$3e&!uy%^!sk$!$3e@Cp+02;!$3e2!s<%O2S8n!st$!wy%9!$3e-2!%D1-4S8of0!$ZUG!uP&4p!wj$4O2S8p!$ax%7fA!wQ'm!vu,?!wQ%lO2S8qf1!$6F0!#ss$!yA$9!u_A!tF%!u_,8m!t'&!tW%!uP/:!uP/Q8q!uNH!x~&!uN$7!$`3%!#X11@O2!wn3!s\$_p!$iX$!u5?!#Wv$!wn3!#X4+r!st$!$iw%!uD0<!uD0!v~&r!v~,A!zf%sf0O2!u`H!y3&4!ug&O2!x,+0p!#6%%1l!wm2!zN88o!t]'!#=~,@!#3#&>!t]&8p!vh5AO!$7U/!}O0Ep!~q't!s|,BO2O2f0O2S8u!}G&u!}G&!u2&!tB$?!#Zq$6!t$1sp!}X'v!sb&v!'Te'250Q8t!t1$f!yy$0!#:x%!sd%!sC+O2S8w!sd&wQ1sQ76O1S8x!~q-8d!xJ0F!u{&S8yp!#B/$p!x['zQ6V!yb5!wc$b!s\$!ybAG!uF$f0!y9+?!y96!tS%!sQ%O2!#CL$!vg&!y;G!u4&!y;$<!y;02Q8zg026`S8{Q!uA$!#Hn5FO2S8!$a?28|O1S8!$a?%8!$a?C8|Q8!$a?&8!$a?327O4Q8~!#Hn5HO2S90!tJ290O1S91!tJ%92!tJC90Q91!tJ&91O2S93!tM29O4Q92!#Hq5IO2S94!#H@-94O1S95!#Ht=MO2S96!sZ06O1S97!#Hw&g027CS98!yx0N!w0'99p+02KO2S9:p!#Ik%9;!y{&!sx$9;O2Q6Z!#@J&!zh1P!vT&!tX+<!t#+=!sk$!#Iw2!#JS&LO2S9>!#JV/MO!#JV'U!s]1S9?!#JY2O!$Qr39@!#J\8!#SF0!sP$A!#J_^Q98!us&[p+02SO2S9B!t=,XO2S9CO2S9!$]1&9B!vj+!sL+YO2S9E!s>+!}'+]p+02UO2S9F!sS,ZO2S9GO2S9H!v63Ig0284S9J!sf&\p+02TO2S9KQ9EO2S9LQ!'5s'9EQ1nO3O1!s6'F!x:$NQ9Gg028US9MQ9FQ9GO2O2Q9HO!'lq'S9Ng0292S9O!sH'S9P!wt&9GO!$J&,!uA+^p+02VO2S9Q!uA,[O2S9RO2S9S!x\%9SQ9R!wh,S9Tg029YS9UQ9Q!sA$S9V!sO$RQ!%Gm%!tE$!sw'\O2S9W!tD,_p+02WO2S9XQ9!s-$Y!w+%9Y!%P1$!t7+Zg02:@S9[Q!sQ+\!v7'W!vG$S9]!s7'M!t,&`!xQ+^!tR,]O2S9_O2S9`Q!'?/+S9ag02:fS9bQ9^Q!sG%c!sw'_!t0&d!s7&!u7+a!y5+e!t0,^O2S9fO2S9gQ9e!t0,hQ2qg02;LS9iQ9eQ!sJ%jeS9kQ9jQ9J!}c0b!yc+l!vI$!}m%!uD$m!~P%!yA+6V!tn&n!yD+!sp/c!x:+o!v4$!sp%!u+$p!yj&6VQ9MQ9p!~d&Q8d!s3'S9q!yp,Q9O!s>%Q5zg02=5S9rg02=[S9sO2S9tQ6W!#O1/9q!yO&q!t$'2qQ9i!tm0dp!y0'u!vq$!tm%!up$v!tQ&weQ9w!$<X'!$<[6!#mA8!#m6&!ss$xQ7LO3S9y!#l'%!$I<$2>AS9z!sU1!xk${!s:'r!s+$s!sC'!yV$|O3S9}!#m7%!t=,!#mX-77!#mX%S9~!sE&!sz,!sq%^O2S:0!s:1\O2S:1!#m}%!#n%'!$2FF!s+5mQ1Df7O2S:2f8!#n#,!s22!#nV/8Q7R!$JM&!sx:8O2S:3!sx?!$JO,!#oj>8Q7Q!tQ8!t6%6O2S:4O4S:5!sL9!s6$7v!t@1!$3~z!$/:%!$0o$!uy$6!#mk&!s^@:6Q6{Q!#ol+?O3S:7!$3sL!#qW:>mS:8!u=U:7Q7{Q8!#k8&O6!#r/Gg02?QS:9!wG$zQ6|O3S::Q7{Q!s:%!#q>$:7!#q>&CO2O3Q:6!$5I'!#rKE!#qH[!#p:+:;!$K%C!#a&8:O6S:<!#nzA!$OF$3O2S:=!tF0!uUG!#be<!$5pFT!ud$xO2S:>!yQL!tA;L!u|;;O6S:?O7S:@!#suv!|P03Q22O1S:AO2S:B!x/+C!tj;<O6S:DO7S:E!tj~!$Qe':F!w^B|!xp$J!wSd!#vq;=O6S:GO7S:H!{;C!uPF::!#4[H:Q6{Q!#4M,!#w3+!#w9W=p!$SU%B4__x6!s4$Bi3C4__x7!s4$Ci3D4__x8!s4$Dp!#wo-B013Ai3E4__p!$TU$E!#>CG!#?e&!#98$IQ1jf6!#?f&9nQ2n!#@\%!#Aa&f2f3O2!#AA'f9O2f8!#A+,8TQ1gf;Q1jf8!sz%!$~X'Q1gQ!$>P&!#U{%!#y<'7O2S:Kf=!#H?,f9O2S:Lf?!s:/!sN$MQ1jf7!$;S-!#yl+!s[$NfBO2S:O!#B;+1If8!sB%P!#BD$:P!#O+5!s+J!$V4BB!s+$C!s+$Dp!$VF3!s+$E!#z['cQ1yO2S:Q!#oI+f!#GA&:RQ7!ui$S!u>$!#G\&cO2S:T!$B5$:U!#Kf+:RQ:TO2S:VO2S:WQ9M!#Dl%:R!s]+X!#Dq&:Y!#GA$8dQ!s1':V!si%!#G0'\Q:Xf2f3f8fPfbf!s:$Np+02QOD!{3$v!w%/!#E~+ep!#J\%:Zp+02!%Os%[O2S:!%H]%:[!wF&ei3F2H!#pg$Fi3G2H!#py$Gi3H2H!#q3$Hi3I2H!#qE$Ii3J2H!#qW$Ji3K2H!#qi$Ki3L2H!#q{$Li3M2H!#r5$M!tv$]p!#rwii3N!$vu&!#r_$Ni3O!s8&7!sV%O!s+$!$YyN3!#b81Cp!#MF&=!#^4@!#]$$Q8z!#^5'>!#dH6yQ8!#du%A!#^%I!#bO%4p!#dE$O2O3g02@4!%Nt%`Q1!#Xo$p+02?g02AYS:\!s8,O2S:]g02C>S:^!#p?2?O2O2O1S:_p+02:g02DZ!sa,!#^w5GO2S:`!#]S1:`O1S:a!#]S$:b!#]SB:`Q:a!#]S%:aO!#^w28O4S:cQ:b!#^z5IO2S:d!tM3dO1S:e!tM&f!tMDdQ:e!tM'e!tM4:O4S:gQ:f!#^z5JO2S:hO1S:i!|x&5uQ!s7%jO2S:k!#_$;NO2S:lO1S:m!s`-lO1O2S:n!$$|%9>Q9?Q9@Q!#\'bDQ9IQ9LQ9NQ9PQ9TQ9VQ9ZQ9\Q9aQ9cQ9hQ9kQ9j!#:5A!#QL2J!#OZ0TQ1U!u7%o!#P@$:pO3S:q!$>d1S:r!$rhE6!s64!#MZ$sO4S:t!sE,!s+%nf6!#MS+S:u!s51v!$s1;6!#N<+!sX0wO4S:x!t43!s[+7RO4S:y!se,Q!se1zO!tz${O!$@Sz6{!$:N,:|!#JMC^!#AfAB!sx2}!#J&]7yQ7`!$=@x!#HI/MQ3_O1S:~O2S;0!u1';1Q:<!tL\7XQ:?!u2~!u2&5SO2S;!$>,';!#MTA;!$\v1;4!$1M1!s$%S;5!#FXZ!#FP$!#F44!#F+Hj!$\C&;6Q1gf7Q1jf6f4O2S;7!#d&';8!#E%+4!#Ep$Q1gQ:If:!s0%8S!+SM$!#D~&5O2S;9Q1hf5!$sM$S;:Q;9!#D1i!#C}5S;;!#D$'`!$?]%jQ9o!#^B$!#Ck-`O2S;<!$?h$!#Ch'9oQ;<O2S;=O2Q;=!s6%p!#f>&]p+02[f5f_f!s6$!#C1%?p!#C1%h!#nO%ZO2epB213I!s+$J!s+$K!s+$L!s+$!#Akq!s+$N!s+$!#AMMS;>g02FIS;?Q60g02G4S;!$[B$O1Q9!$_I$g02GTS;A!uP&?O2S;BQ91O2!%Oi4Q67Q!sg,;Bg02H1S;C!yv$!z3';@Q1Df!#q2$o!s^$DQ!t,$!$Z`'oS;Dg02HVS;Ep!$'5&?!#=s$!tR&O<!#v+%93O<Q!#??$!#=v-:iQ!#=N1:mQ!#=%&g02ICS;F!uI&GO2g02IeS;G!#m:&!s>'!#?u%!ut+GO2S;!$3r$O3!{M'!s5$!#my%!sU%H!#p<$2O2!sa,HO2!vI$!#tu&NO2S;I!#tu/OO!$X#3P!#MX2S;J!#u#2Q!#u#3;K!#u#8QO2S;L!#u&1;M!#u&b!#r6&;N!t?&9F!|a+9R!s1,Y!uA3OQ9J!#qc';P!#sv,R!#sv1X!#sv&WQ9M!#q,&O2!sz$!#o;';QQ9O!#qJ';R!#sl&!s4$SQ!#so-!#pe&;TO2S;UQ1jQ;T!s9$!#5A+VQ9U!sO,WQ1j!#q3%!#sQ&9fQ9!#3C%9g!#s&0;XQ9[!#pf';Y!u>'f!uN$!s4'MQ9l!wd,!t5$ZO!+2q-S;[Q9bQ9lQ;ZO2S;!#sm&;Z!#ps$;!#sm&;=Q9o!s\,^!#oA%!#4|'_eS;`Q;_!#8S-!#W_B!#DY3:1!#nE9[O2S;aO3S;b!#Db$;c!$\E'!si:;b!sr'IQ:q!#mt,!#mr-S;d!#E;E9!#D,+9!#CF,;e!#mO-!sR3Rf9!#lH%9O2S;f!#kr$!#m8?9Q:2O4!si,Qf9Q:3O4S;gO4S;h!s@+!t;3:4!tg/O4S;iO4S;j!#E/[!#h%D:?!#gfF13Q6KO1S;kO2S;l!#gnRg02J?S;m!#B<N:D!#h2C7!%8=,O7!so<G!soG!#mr+!$|:c|!tg$!$[4$uO2S;n!#CP'o!#its>O6S;p!#FB~:=!u5+q!tT;?O6S;r!#gvu@O6S;s!$a?yWQ7VQ!%#P'!sSB~Q7VQ!x9+!y:b7[Q6{Q!%CG'!sr,~!#i/0S;t!#IZeC!s+$Di3P4__x9!s4$P!#It:i3Q4__p!%>Q$Qi3R4__p!#iz$R!#8cP!#JG$!$b,$f:Q1jf9f!%i6,S;uQ;G!#hr%RQ1Df1f3!#Ac%f!#=v%f1!#AW+!s7%3Q1u!$'2+}!#7;$v!#hi'p!+va$!#hW/:O2S;wfC!s?'f9!#KJ$hf:!}W$O2S;x!tm%!sQ$y!#jQ$!t$$z!#KFC!#KXZ!#hc-P!#Kj:!s+$Q!s+$RS;{!#Kv'b!#Kv':Z!#Kv4bO2S;|!#Kv&p+02!'K]$!#F0+]O!#L8,:ZQ;|O2S;}O2S;~Q;}!s9%p!$1F&^p!$7]&]Q5u!#]l+fO2S<0O1S<1fDf5fEfLfaf!sY$Pp!$Tn&ROGp!#Lc%jfC!sf0eO2S<2O1S<3!#LuN!#LojOi3S4z!%aq%3Si3T4H!s4'T!s+$!#g`N4O4Q;>Q5zQ1;Q:_O2O!{=%<Q2{O1S<4g02JcS<5!#f7':_Q1X!#g$%{g02KhS<6Q:]O1!$N]';g02MES<7!$WW8@!z{$<8O2S<9g02NhS<:Q12Q3iO1S<;g02OPS<<Q<;Q1ng02P3S<=!s4%O2O3S<>O2S<?O2S<@Q1!u#'1;O1S<A!u2%Q<AQ!u'+bf0!u&+!tk$PfS<BQ1?Q1:g02QQS<C!s1%R:S<DQ1?g02RXS<Ef0O1O4O3S<FO2S<GQ2]i3U2bs!+f|$o00021113U!&/B$!t'$SXS<HQ!#iD$Jp!#jR%1S<IO2S<J!$I%%mS<K!vJ%!vB,<8Q<!$TG$!sB&DQ<!%_:$RQ!uN9!sb%f0O2S<L!uY%!tr$!tl6!tH+7Q78Q<!x-&Q<6!tx&I!w`&S<MO1S<NO2Q<4!tH2f0!t,E[!uL&<HQ!sp%O!wh&<A!v@%!t|%P!sX,mQ5z!sD+Q<OO2S<Q!#68$<AQ<QQ<QO3eQ!ww'Q!wr$Q!wm$Q<EQ<N!wi'Rg02U6!tE$!#ov$!s{,RO2!sm'!v['aQ<9!vQ$f0O6!wE&1nO2g02V`S<SQ<8!sn$!{%,J!tF$9O2!wm&g02WAS<T!x#+6!wp<aQ<@!wfBQO3eg02Y0S<U!t7%Q<B!{[$:Q<>O3S<VO3S<Wg02YUS<X!sG$;!sA$!tG'g02[;!t@,WQ1X!tW$FpB013US<YO5S<Z!v$&!v~&Z!w%$AeO3g02\fS<[!$d`1!{&$a!$d]9DO2S<\!~F9!&vp%S<]p+02`!$dc'_p!#7D&!s?$!z=$[p+02Z!s~,!|}$!&Z5+2!~K$!&qE+2EO2S<`p+02Yp+02Xp+02Wp+02Vp!$em:Q<9p!#82&!$eI,!$dR$W!$dR%L!$dR%b!$dR&Q<<!z6$s!+JX0!s%+!+Jp0!+N,+O1S<a!%jU3<bQ<=!zw$b!#4x$cg02^Pg02_<S<dQ5pQ<<Q2|Q1s!&$>$<eQ<=!s7&!sv$!s\$f!sL&3s!sD&3sO2O3Q<>O5S<gQ2OQ2Ig02_hS<h!{g$!s+?g02`U!#6=%i!|@%!v8%2Q<i!#64&Q<^O2S<j!s9%<J!sg'!sW-T!sW&S<k!s\'!yI$O2S<l!tE1!s\-X!s\+m!s;,]O2S<n!sT2!}2&i!$>v%!sS+aO2S<o!uT7!s_+`O2S<p!t6&q!sa,_O2S<r!td6R!td+s!ux,\O2S<t!u@<V!sZ+u!s;,[O2S<v!sT6O!sT+wO4S<x!uJ%]!wq=!uC+_!w_0!&Kv$2S<y!t36S!t3+z!sV-t!sV${!u?<W!s\+|!s;,!us$}!sT6P!sT+~O4S=0!vN+2LO2S=1!uB>p!$LJ$!se%=2!s;,^O2S=3!sT6Q!sT+!xq+Q<]O2S=5!t0<U!sZ+6!s;,ZO2S=7!sT6N!sT+8!$Ey&p!'6L+!~g$!~X'!,0J+O2S=9p!#3F6O7S=!%@9$<Q1@O1S=;!t:$@Q<cO2S=<!#;0$=;g02aBS==Q1HQ2iO2Q=<O3dQ5zQ5eg02bDS=>O2S=?Q!&%<%2bdS=!sm$1Q=>!sR&1<Q2:g02cdS=AQ1DO2S=BO1S=CQ2AQ=BQ2?Q!s?$Q<gQ2OO4O2S=D!tR&Cg02dPS=E!s{&DO3dg02eA!tb$!uF%!uS%!#:A%]Q<VO3Q1XQ<YQ<I!#3R$foS=F!tT%h7S=GQ1!u-$H!tI$GQ1>g02h`S=Ig02iIQ2|!wH$ff0!{a=!s+$=8!yn'!#8S&GO2O2S=J!wv&KQ<oQ=6O4Q!#3u'=2Q!y]/=5!#3E%S=L!#3H-bO2S=M!zg9!#5I&!sS+`O2S=NQ!|`$<pQ=0O4S=O!}sJ!u2+@!#Co$iO4Q<yQ<kO4S=PQ!}K,mQ<nQ=!ty$QO4Q!|U;=7!us&RQ<rQ!#4[,!#=$7!'6[%O2S=SQ<xO4S=TO4S=UO4O5p+01X!xH&2i!sg&2OO2S=VO3p+02MQ2]!sN$2cO4!#o3&Q=Fg02j9S=WQ=:O2S=Xf0g02k@S=YQ=XO1O;!#J4'lfQ<I!#75$=ZQ!#I1%;f0!t<&5j!#BD&!#Gg&K!u,&S=[O1S=\O2S=!|o$FO2S=^O2S=_!#Dv'78!$3D&!#G\%!u~+5jQ=]f0!w:$!sW+7!#Le%!tJ3IO2S=`p!%/F&S=aO2!sB'!u0$bg02nHS=c!sJ$g0308S=d!tG%!$1u'94!$1h-95!$1`$=e!$i\C4Q9!&D<&95O!$1`5Q=e!$3+5KO2S=f!$3+1=fO1S=g!tJ&h!tJC=fQ=g!tJ&=g!tJ4<O4Q=h!$3%5LO2S=i!$jI-=i!%4p?PO2S=j!sW0j!%4p,;IQ;JQ;KQ!#qsa;NQ;OQ;PQ;QQ;RQ;VQ;WQ;XQ;YQ;[Q;\Q;^Q;`Q;_Q!%4#5!%3uD84!#hvB!$PAH!%GO+7S=k!#^yB!x,$gQ!&/p'!%^e%gQ8aQ1jf1!&bE%S=l!#Zz-!$y>$af`O!&8$$!$Ao+p!#5&&m!%[x%`!sh&!#}y~!#}yiO2!#N5&!~I0`Q=b!~J%a!#LX%1;Q=Z!s5%g031\S=ng032DS=o!#4@%3S=pg0330!#4P&!s~+=pQ=aQ1;eO3Q!#M42!#8?:=K!#7-%=\O2!#:3'=LO4Q=MQ=OO4S=qQ2]Q=U!#?F$XQ!#?#$!'DO%2c!#KGA!#KS1M!s%<!+{Y&S=r!#KU3=s!s95t!#Kh%=tO2O3S=ug034TS=vQ=o!#Kc+:AO1S=w!#Kc+!sq$2O3!sI&!#K~-!tG$!sA,1sQ3BO1S=x!sI&=xO2O3O4S=y!#L$$!vb'q!#<A2!#;h4!#<M1=_!#J@-=1Q=T!#CG&X!#CG3!#CJ$fO1S=zO!#CO,{!wN8O7Q5zQ!#CD'=uO2S=|!#CD&Q!#C?$=9O2Q=|O3dQ!#C/&Q=!sS$!#C&,!#Bj4!uo$!#Bj$}!#Bj&Q=E!s^&}O3dg035@S=~Q!,1d$=FQ=W!vH,!s+<w!#?]2H!~y$>0!#@b,!#<[+Lp!%%J$O1S>1O2Q<u!#B&/!#?I$!#?`'S!w/,!#AR'cO2S>2!tX7iQ!#C-%Q<oQ<kO4Q<jQ=Q!#LdK!u8+A!#Ao/!|h%!y&'!#Cu1<P!#AS$>3!x}'!t/8<v!sM&4Q!#C^&!#Az=C!#Az'>5Q=0!#J@+YQ!yP%N!yP&!,F^-2i3V1!%Di$VQ=nQ=oQ=\Q<^O3Q=_f0O5!#`~%1{!#j-+GO2S>6!$Me+S>7!#=P&!$u+,K!tb&S>!%k9,HO2S>9O2S>!#@f,>!sj$;!&g]$pB012<!tD&8d!sv$!sL$=[O2!#kb$>6O2S><!tB,>:f0!#a{-1!&C4&!#C''>=!tp/f0Q>9!$U7$!sN%!yv'!s=$!#Bc/!tR$>=!tB$O2!uQ&J!s}+>p+!&y9%B!#A0+:!&'H/:j!#@s$>?!$LyChQ:j!$Ly&j!#@s3;O4S>@Q>?!#BB5LO2S>A!#BB1>AO1S>B!tM&C!tMC>AQ>B!tM&>B!tM4=O4S>DQ>C!#BE5MO2S>EO1S>F!#Ao+!s7%!yC$H!#BN;QO2S>IO1S>J!s`-!s7$KO2S>L!%PI2OO2S>M!$6}/!$]O%1nQ!$5z/000S>N!$6s2R!$6s3>O!$6s8RO2S>!&]t2>Q!$6sc!$65%>R!$6]&Q!#sD'9WO2Q;U!u91SQ9J!$5s'>TQ3<Q9]!$6`+^!$6`&_Q9`O2Q;T!$6X,>UQ9O!$5b'>V!$6X&_O!$Cq+Q9gO2S>!$5~$gQ9fO!#yJ+>XQ9U!$5e'>Y!$6<%!$6J,;ZQ8d!$5?'>!,/?%>Z!$6U0>[Q9[!sL,\Q;!%&F,!$5C%!$6=->]Q9b!$5\'>^!sS&;<!$6=$>_!#3t+9u!wy,aO2S>`O2Q9u!sq,a!$6R&uQ>`O2S>beS>cQ>b!#|mM!&F}G!$yC'Qf8Q:3O!&FnH!s\+R!$yy0S>d!&/G+!sX2:2!$zj,:!${t1O4S>e!$4Q\!$R,C:<Q!$QXb:?O7S>f!sgZ;1Q:DO7S>g!$Pv]GO7S>h!sg[]Q!$2CG!&FqZ;rQ!&F%0b!$-D/>i!$-Dlp!$-69!s+$Qp!$,~R!$oL$9Q!$oC+S>j!$,5+6O2f:O2S>k!$Px+8O2S>lf!~G$m!$,B17O2S>nf>O2S>!,~X%f7!sl$@O2!$RG$!se$pQ1gfCQ1hf6!sZ%q!#57&f7!sH%rQ;z!$o:Q!$o4g!$,I/>sf0Q=m!$+t%_Q1uO2Q:QQ:SQ:UQ:W!$m~4]p!#tF/`f5!$n+&!$+<$p!#sQ&TOEp!#SE,!s]+]!vF$!sq+^!#SF~!#SFp6!#82+>>!#C{%tQ><O3e!#^u$Q>7O2g036gQ=[p+02GQ!#AV$!#@5->FQ!#?e1>JQ!#?='>MQ>NQ>OQ!#=na>RQ>SQ>TQ>UQ>VQ>XQ>YQ>[Q>\Q>]Q>^Q>aQ>cQ>bQ!#ZnW!$<=WU!$]M0>u!$BVD!%ul'y!%ud'O7S>v!#8aB!t&O6TO2S>w!$F+-!#\DF!~s-!++=$f0!tu%2S>x!sG21O2S>yQ1hf1!t=$!#CJ/!#\_%!|R%!#\b2!%^u+!+W<$!s0$!sj&!|D~!|Dl3O6p!$uT&4!|P+>tQ=^!'=]$1DQ>:Q1D!%gf6!#RI;!s+%~!#RO2I!wD%z!#Ta7Mp!$&c$O1O2Q<|!#T^-!#R,%!#RD&>5!#T^5dO2S>{!#Ru8!#U{&=M!#Sl$=J!#Sl0s!ss'!#TlNB!#Tl/!#V_$!#Tl'!#V_0!u`&LO2S>|!#TP%}!#Tw@}!sM&~!#Vc'!#Tw=!,e|%O2!#W,%!#Tt$Z!#Tt%O!#Tt%e!%ic-!|9$7Q9OQ>8Q>9!$xy5KO2S?!%WN2?0O1S?!%WN%?!%WNC?0Q?!%WN&?1O!#kL6?!&;`,96!#n#/7!t5&3!#n#C6Q9!#T+&97!t54>O4Q?3!#Q<5NO2S?!%XZ/?4!#l[?RO2S?5!sW05O!%zM5P!%zM1Q!#Q#'>!'/f1!#P|2S!%zMHSO2S?6!#Py0!#Pvc!#P@$!#OJ&X!s1,_O2S?7Q>!'0:/Q9J!#P6&Q3<Q9d!#Pp+e!#Pp&fQ9M!#Os&O2Q9gO!%NS0!s@%!#Pr&f!#Pr-!#P#$jQ>ZQ;Z!#78+Q9U!#O|&!#P[%!#Pi-<Q;!+,%%;=!#P^/Q9[!#PD'!#Or'9M!#OI&!#PX,Q9b!s<,!#5c$!%Sx$S?8!#Pc&}Q:Z!sV+!#P:$!$HR&?9eQ?9!%~?9!#=Nyw!#=N/Q!%~D0K!%~DR!#HF$0O2!''i%!%~K&?:!#Ff2!&P%%!zT,dO2S?;!$K~$?;fcO!%~I%!xO&:TO2S?<!#;]~!#;]k!zG-!&`Q%>:!#`{$2!#c8+L!#6{%!ux,I!#a'$D!#~e&38V!#;$+Np!#|w%1S?=!#9?+JO2S?>O2S??Q!$#-2g03:9S?@Q1?Q20g03:`S?AQ1?!$#D2Op!$#0%?BO1S?CO2O2S?DQ8dp+02K!#A{$?!+/~%S?F!$#P4J!#6^&!#9[&!tD'Q?!#d1%!#@d$!uX$!sg+!$#`0!sY,!tr-?=!tB%G!t[&J!so-S?HO!$#x&!uz%IQ!$#s$JQ!$#n$J!#8m+>E!#8m->G!#8m%J!#c-CEQ>G!#c-&GO!#8m7J!#dR5OO2S?K!#;H2KO1S?L!tJ&M!#;HCKQ?L!#;H&L!tJ4@O4Q?M!#:95PO2S?N!#9`/N!#:9?!xN$O!sW0OO1S?P!#:<4R!#:<1SO!$t<3!st$Q!#:I@U!#:IHUO2S?R!#:Im!#6WW!#KY,!$#~H>xQ!$#]6_p!#i4$!sU$!&s0~!&s0B!#~k2!}1,GQ8dQ?I!}e0H!#~{+??!s5&!$UN+3;FS?Sg03;nS?Tg03<ZS?UQ?=O1Q?UQ?>!$q[%?Vg03=BQ?=!}c$!tP+?VQ?H!$#=Q!s+&s!#G}2KO2S?WO2S?X!#G%$?Y!sI&?CO2Q=2!#J7-!#GV+n!sS&ZQ!$:\+i!#GZ>E!v;+!#Jj$S?[!#Jm-fO2S?\!#J#>!#4]$]!#Ix$>{!#Ky$>z!sM&!#Ky%kO4S?^O4S?_!#J~C<t!#Jl+m!#Jl-!#I{%!uK6!#=/$`!#~h1!t+8=3!v@&aQ>!#{V%!v<>F!#7G+b!sj&!#LB%z!#gX%?c!#K+$\!#K+%!+Ac%2g!$'t>M!s2:3!s;4!s5$;kO1S?!'Yc%S?e!$'i3?f!s95g!$'|%?gO2O3S?hg03>eQ?T!$'V5!sf$!$'q8!t<$!$'q/6KO1S?i!sI&?i!$'q%?j!$'q/!s+5!{#,F!{#-!z,$?\Q!y/'!vn,!$'c2MQ!$'[/?k!w58!$'[1?hO2S?lO!$'[1{O2Q?l!$'[2?h!$'[@!uY$O4O2S?mO!$'[,!s^$?m!su$!$'VRz!~W3L!z,%!~#'oQ<PQ=R!~L/!zy&!{8'?b!}q+p!}q/gO2S?q!{l9!#3[%!sS,eO2S?r!}#%?!}U'!}#%=6O4S?sO4S?t!}s<qQ<y!xB&!}e'!#42<f!uX$u!$Mm&?vO4S?w!#U]>r!sP&x!#3h'!}k>G!}k,yQ!#3|$zO4S?{!yp%]Q!yQ%R!yQ&h!$'\-p!$'W$!$b9'?SQ?TQ?UQ?C!#8S%W!%q|%?F!$'l+p+02KQ!#[cP?o!u:0!#Da7!#FU'P!uN'1O!&5x%!#7[%!y0'!xi$?qQ!wi'!ucG!$+#0!$+^'?B!$+^%S?|!uJi!#>q$L!u'oS?}!#_|%99Q?}!u:&9:!u#U>|!vcl;g03?!-e[%Q9:O2S?~!$[j$@0Q!$LI3!%]4-!zv'!vF&S@1p!$cY%@2O2S@3!#Kn&S@4!$m;29:!yD'!t8$5!{`$@6Q!sP29;O2S@7Q@4!#Kq%@7!#U1%;Q@7Q@7O3eQ@6g03A3p+02D!u8$!$ie4?~O2Q!t4%Q<TQ9:!s3%!#A:&@0!sq&=ng03BdS@8Q!u|%3S@9g03CP!s6&!sZ-9Q@7!#AnQ!z%2@1O2S@:!ys:S@;!x>H!$B8H!#=?-!s2'3vO1S@<!#<u3@=!s95>!#=0%@>O2O3S@?Q=vQ@8!#<P+17O1S@@!#<s+!sl$!#=68!tB$!sA,!s\+@@!t'%AO4S@B!#=1/!v'%!vw;!#7Q'@3!$<D-!#8%%!#7M&?z!#e5&]!#=?3!$B#'eO1S@CO1S@D!uv+2S@E!|Z:!#=O/@?O2S@F!#=O1?kO2Q@F!#=O2@?!#=O@!uw$O4O2S@G!#=O-!s^$@G!#=OWk!#=O2M!}/%H!#<H,!}1'<!|<$>4!#=\/!#:j$!w:'?y!#F:+!#=+'hO2S@!tX8iQ!#>`%Q?\!wc%?X!t#'!#<f$u!#l;>>3!xC$R!#=F/!#?=0!#=F-3O2S@J!#=F&@K!#H0@N!sM&LQ!#?8&!#=C=!$EU$@!v[$Q?s!#k}+^Q!y?%S!y?&i!#==5=nQ@8Q@:Q<`O3Q@3f0O5Q@2Q1Dg03E!%gA&i!%gA%Q!t>$Q:^Q@MO1S@Np+02C!#jN&=!#co&f0Q9=O3S@OeQ@O!$?s+!#7P$!sk$IO2Q8UO2S@P!s\+4Q@PO3S@QeQ@Q!#m^5RO2S@R!#Y<1@RO1S@S!#Y<$@T!#Y<B@RQ@S!t`&@S!#Y<3CO4Q@T!tJ,?O!t=/?P!t5&U!#ZKCOQ?P!#ZK&P!t54EO4Q@U!#ZK5!v0$V!#Yr-@VO1S@WO2!#ZB/WO2S@X!sN0XO1S@Y!#Zv2!#ZN0W!#ZN1X!#ZN'9E!#ZA@Z!#ZA?9G!#mWp!%uJ%!t+&:!%O6+?;O2S@!&Hm-!yi$!%Yp$O2S@[!#[u+eO2S@\O2S@]!uR2!&Do'gp!$t^%@^!t%$!%Ot+?;!#kq$@_!#nK'@[!#nK%@\Q9MQ@[Q!t+%`O2Q@]!#nN0!sC&!v{&!sN%a!#g0+!u/+ip!$>9%@b!u/,fO2S@cO2S@d!si%@dQ@cO!#nx/@b!s9$!sD$cQ!&DZ6gO2S@e!t9,jp!$k[%@fQ@!v:$!%PV%@g!#oG3!sI&!uo'e!v&&h!s7&!&DO'!s'$!tx$i!tG,hO2S@jO2S@k!#ot1@iQ@j!s},jQ!%QO,!tv+lp!#ln%@!%Q^,iO2S@mO2S@nQ@l!#p@1@lQ!sB%oeQ@o!%?:J!%P419}!&?j&!'/-&!'Jt&Q7I!%Pp$@p!%PB-:rO!&?/J;f!%P4/@q!%O>+;gO4f2Q;i!$BC;!%PM0!$BC,@r!sB+;e!sB1O!%mU}!'GI+iO1S@sO2S@t!$1`&@u!$BaC!%P4A!&>,$!sx+!$C3F!%Lz[!#ucE!uQ-vQ:D!%J][:CQ:G!%LD\0Q!%NXz!'eA$!'g#+@w!%LYF!%L+,S@x!tfC!$kuE!'eC+@y!u]w!%r_11x!#Go$!$9Y'@{!sfA@z!$:10@|!$Fb-!$ng<~O7S@}!%NI0!$G$q!%N>;S@~!#5cJ;!#@L%f2!#@p$A!,/d'}f8O2SA1!%pq0:O2SA2!/Gt$gQ:N!$FR$gQ1h!%L]$Q1hf9!%M%%!$Fj$9!sQ&L!%MM$7!s@%gQ>l!$F\T!#~z/!%M3fSA3!%M#'k!%M#'!#:-$n!#=%&A4!%M64kO2SA5!%r-1A4QA5O2SA6O2QA6!s6%!#;u'gp!&5b&hQ!%L1-oO2!$=U$ff5fJfjf!sT$Yp+02Zp!%<|&\!$GQ0!#CM%eO2SA7!$GR%e!s|0nO2SA8O1SA9O!$>G~!$>Gli3W6heq_rm!s6$Wi3X5heq_!tY$3X!#Yq&NO2O9Q!%1,%3F]SA:!#Ks'@N!%C^$5!&p`&;Q!%Lf:!$>G$A;O2SA<Q<?O2SA=Q!%L-+>O1SA>Q5eQA>Q!t1+k!%L'->g03G]SA?!s@&g03HaSA@Q1XQ1JQ1?Q?UQ?u!#bW$SAAO3O2Q2\!t&&B!+T<41>Q!ss&!u&9!,-`%SACQ<6!t$%3SADO2SAE!#]|'AF!#]|2A;!%L9&!sB&DQA;!~^$RQ!uY6Q!%L+&!t`1<LQ!u9&!u14!tL+7Q78!%L7%?`O1SAGQ2{!t5;AC!t57ACf0!t4=i3Y1lpB013YQ78!+9A$!+Zp%!t1'f0QAE!tr>mQ5zQA>!tE0jQA<QAGO3O2SAH!#F#$A>QAHQAHO3e!u+,!sO$!%Kn'!xY3`!xY'Ig03I^!s7%6!wI&1nO2Q<SQA;!%L86A<O!%L8&Q<T!wy+6!v[9jQA=!v[5!s<$AI!v\:!#}G$U!t;%Q<VO3SAJQ<X!s4$!%L%-A>g03KG!t9,JQ1XQAIO5SAK!sn&!v>&K!vA$>!#}KUu!#[I2O!vX%L!#[I420Q8b!sI+O2Q?Z!#}W8o!#Y3$AMQ!#|e+!#Z'&!v~%!#[l3jO!$v^9!tl2N!tl%!#Z=$Q@I!#]#$@H!#[F&!#]#$mO4SAO!#\%<?vQ<yQ>~!#\%-!#[1%!tF6f5O2SAP!#}0GM!uq&QQ?q!#]2$!um&CO2SAR!tN'!#]=$|!st%O4SASp+01`!#[u%!,8p%2k!%N,D!#fR3!-qN+!#f33AT!#f3%ATO2O3SAUg03M3Q<d!%MO21sQ3w!#ej%@AQ<>O4SAV!#eW%!tz'!#da2MQ!#dQ/AW!uA'QAD!%C~,AX!#dR/AUO2SAYO!#dR0@EO2QAY!#dR2AU!#dR@!tr$O4O2SAZO!#dR,!s^$AZ!%#X$M_!%C?1k!}D'C!%C?'AAQADQ1>Q=FQ!%C&,Q=!#e%C|!zp3PO!$,o&!|[3!#@l$Sp!$/P$!sR&SA[!|j%a!|j/!yf%!y}+AR!|Q6k!|Q;!~&0p!#Tz$!{c%AN!{c0=2O!#eF=@KQ<y!~R&!|C'!~A8!|C%6!un+!|@@>2!~%12!#e=<K!~Z%\O2SA]O2Q!~@%O4SA^p+01a!x5&@EQ!%By&VQ2]O5f0!%Bv/Q=WQAXO2SA_f0Q=YQA_O1O;Q5zQ1>QA!%Im%!s1$QAD!$6'&!s5&Q1>eO3g03ON!#6e0!tR'!{]%V!{]$?p+02lQA]Q<6Q@JO1SA`O3SAaQAa!z?'f0g03Q7!#83%l!#fe%T!uf$Q@Jp+02F!#cM%1IQA[p!&Li%Ab!#Ze&f3QAbO3SAceQAc!#fj2!sp$LO2Q;LO2SAd!s\+7QAdO3SAeeQA!%Ap,@V!#eF-@W!#KT%!&MaC@VQ@W!#fU&WO!#eF2FO4QAf!t5-X!t50Y!t5&g!t5DXQ@Y!t5'Y!t54HO4QAg!#fU5!x^$h!#f,-AhO1SAi!#fU1ZO2SA!%Ba/AjO1SAk!#fU@Z!#fU1[O2Q;S!#cy/!#fM1]!#fM9?7!#Mu,!#fEc!#c''!uD$@b!s1,eO2SAl!#MI+!#aP%SAmO2SAn!u109J!#bn'3<Q@h!#eg+i!#eg&jQ@kO2QAm!#e\1!#bN&!#e\$!t/$!/ps+Q@!%tw%@nQ@mO!#e50!#b1$!sD$m!#e57!ss$p!{P,mp!#NG&qQApO2SA!,}e%Ar!#e53!sI&!u=&ApQ!&6_0!#PN%!#dk1!s<+!s[%5!#ej$A!{9%!}%-op!#f{%A!'=m,lO2SAuO2SAvQAt!#dn1AtQ!sB%weQAwQ@~Q!#Rm,n!#Rm031p!#ee%Ax!#Rm4nO2SAy!#Rm2xQAyO2SAzO2SA{QAz!s9%p!#Sc&jp!#l1&k!#Qr-32O2SA|O1SA!#g&$f5fJfmf!sZ$!%y:$p!$sc&_!#Rv7hO2SA~!#Rv%!#St/31O2SB0O1SB1O!#Rv~!#Rvl!s+$W!s+$XO8!/r&$!#83':^QA\O1QA`O3Q1Pg03R]SB2!$NP&!&F`%KO1Q@JO4O4g03T!#Jd&mQ!&_u4!$30$1SB3Q<!#Kk%f4!s8%4flf3O6!,M0$!tO&mQB3QB4O3O2!#5t%!w2&=Q<6QAPO1!sb%!z~,B5Q2OO3!#8~2Vp!%`|%?6O2SB6!sV'f9QB6O3SB7eQB7!#:0+!#@V'Wp!$S,%B8!uh$!'<S+B9!sk+7QB9O3SB:eQB!'cs,A!%:S/A!+>m%B!'{8CAhQA!+>m&A!+>m32IO4QB!'{8,Aj!t50k!t5&<!t5DjQAk!t5'k!t54KO4QB<!#9k5[O2SB=!#9C-B=O1SB>!#9k+=!xL,<!wh%?O2SB!'{#/B@!$UD?`O2SBA!sW0AO1SBB!$UD4^!#:E1_!#7A';<!#yt@a!#yt?>!tR$C!#:Xn!#7H'!t/$Aq!s1,5!s1,v!#yM4!#7K&3<QAs!#:G'At!#:G%AuQ9M!#6n&O2!si$!#:O-!s@&!v4&AuO2SBD!#y,430p!#54%BE!#6{+mO2SBFO2SBGO2SBHQ1jQBGQBF!#:y0BE!s9$!sD$F!#:y-AyQA!--V%Az!#:R4!#7l$!uH'y!#9u$BI!#:U+!ti%!}-$jO2SBJ!ti,oO2SBKO2SBL!#:t1BJQBK!~t,K!s}&M!#:t133p!#eD%BN!s}+30O2SB!~S$PQBN!#:t1BNQ!sB%QeQBQ!#j#D!#x^1!'9A-!#3_$RQ7IO3SBS!sH0BRQ7JO3SBTQ:pO3O3SBU!&hF2BVQ!+DH>!'8807vf7!#x{,BW!s5/!#xt;7!sd'Q!sU1SBX!sB+!sX3:!sF$Y!sb,Rf7Q:2!#Um'BZ!%<7{!+WdCy!s+$LO2SB[!&gI0B\O7O8SB]!#s,Y7yQ:<O7SB^!sgZ;1!%=[$B!+Zt[X!%=[$B`!tP[!&f5H|!#wJ+Ba!#wJ_!+aA+3!s%K@sO1SB!0>6?SBcO!+/=$|!x\$z!t6&5UO2O3SBd!xa+e!u4,!#x3D!';X$!';r'!u2&!}y$fO3SBg!';t%!+,v%!s?$h!'<A$BiO3SBj!tF+k!#w[u!#wO6Bl!#wOEjQ1n!06c$gf8Q1jf7f5!#7J+SBmQ1gQ8Rf9O2SBnQ1gQ:Mf;O2SB!#Lb'!%3'%6O2SBpf=O2SBq!sO$I!%>~$!$L$$BrQ1hQBcQ1{f5!wT%2SBs!#9{%1IQ1If6!vp&t!#Db$!#wv$SBuO2SBv!#;\-!s+>!#wgN!#w[6Bw!#Kl&32!#Kl15!#;W'!#Kl43!tx$!#Kl2BxQByO2SBzO2SB{QBz!s9%!#:r'o!sy$Q1Kf5fqfrp!&j~&cp,3GLOOApB!&jo+!#Gv2!-c1%!#K,~!#K,9i3Z5cstr!#K0$Z!s+$!#K<RX!s+$W!uQ9!,r]%!#I@+B8Q?QO2SB!%e_%1Df:QB!|m$}eQB}!#I45Xp!#b]%B~p!$@T$!t$&SC0!sk+8QC0O3SC1eQC1!$Ce5YO2SC2!$Ce1C2O1SC!&Ni$SC4!#H:BC2QC!#K[&C3O!#H:2JO4QC4!$wG5[O2SC5!tJ35O1SC6!tJ&7!tJD5QC6!tJ'6!tJ4LO4QC7!#I^5\O2SC8!#HP-C8O1SC9!#I^7=O!v0$:O2SC;!s[0;!#I^?aO2SC<!sW0<O1SC=!#I^4_!#I^$=m!#FF%>`!#IT@b!#IT?;|!$DJp!#Y>'!#I;$4!s1,uO2SC>QBH!t{09J!#He'!$Cd'AuQ1!&lZ-BE!#IW%BFQ9M!#H1&O2QBG!#IW0!#HK,1n!s1$SC?Q1gQA{Q1jQAzQAy!#H}0!#HF'j!#HC%!#H}&BK!|{$!#Gf$SC@!u>%C@!#I03!#H1&!#G{'9M!#GC'CA!#H^2!s?%!uN'O!#H^$CB!#H^24!#5+%SCC!#6W+1O2SCDO2SCEQCC!#H^1CCQ!sB%FeQCF!$3_G!#Ha7BRQ7qO3SCGQBU!&kG3SCH!%]ER!#GT-CI!%]M7>d!'XM+!#Hs&!%\y$SCJ!%\|0!%^;$!ss%K!%\w~!#G-%CL!#C`B!%\[D!%\<D!%[u[!$;[E!$=Q'!$?OF!&i8+CMO7SCN!$>z`|Q6{Q!$=\+COQ!$?qd!'\Y+2Q6MO1!'Yz'SCP!#FFH!#F:$BjQBhO3SCQQ7VQ!+N7/!$>Hy!#Eq6CR!}aH>jQ>kQ>mQ!%]B$>qQ1hf7!$=X%SCS!$=[$7O2SCT!'Ov%!/@v%1I!#E%%7Q!-;I$NQ2Of8O2O2!#Hk$CU!,Ia3!s+D!%]VgSCV!#E7'3!#E716p!#ie%CW!#E743O2SCX!#E71CWQCXO2SCYO2SCZQCY!s9%!#X+'!#E7$!s~$!#E<$rfsp!'I&&bp!#EA$4SPHIOCp!#EB+I!#Bo2m!vY+!vV$!#iQ~!#iQ>!#EAd!uP4O!uP1g03UaSC[!#i>$31!-j;1p!,mg%!-:d+C\!sx3P!z]%]!#AV+8!#AV$^Q2O!06Z$p+01I!#F\,~Q?RO2SC_!#Eo';QC_O3SC`eQC`!#F\5Yp!%x<%C!x9$!-3T$!{A%!#|5+9QCbO3SCceQCcQ;?Q;!#dX$IQ3mQ5uQ1aO1SCdO2SCe!u<3R!u<%fO2SC!#OO$IQCf!|L&hQ3mO2SCiO2!sz0!$1E$5SO1SCjO1SCkO2SClQ!sm%mQCi!w$$WQSCnQCgQCiQ!s<$Q5x!~U'h!'5+-!s4$!$fv$X9SCoQ1h!,iF%!,MX$n!sN%SCpQCeQClg03XWSCq!#3V6I!t#0!s19I!sS&!w6$g03Y=!tN+Y`Q1I!tK&!$&Z&Yi3[1!tR$3[SCr!yB$m!ws&3mO2QCdQCkQ;C!#Hr&!t'%u!wB$!tP90!#oR'f0O1!$'j&SCsQ1aQC!#ky&CkO2O<OBQCfQCf!s;'fO2O<QCoQCiO1O6!#L=5ZO2SCt!#Jq2tO1SCu!#Jq%v!#JqCtQC!,m/&CuO!#mQ6Cv!#L=5\O2SCw!tJ3wO1SCx!tJ&y!tJDwQCx!tJ'x!tJ4MO4QCy!#L=5]O2SCz!#K//zO1SC{!#L=7>!}e%|O2SC}!s[0}!#L=?bO2SC~!sW0~O1SD0!#L=4`!#nu1a!#I6';|O2SD1!#JM/!#LJ1c!#LJ?:T!#LJq!#mV&!#L?$t!s1+BFO2SD2QA{!t{09J!#KX'!#LJ'!#m'$!#LJ+Ax!#LJ%AyQ9M!#KV&O2QAz!#n{1!#Kp+1n!s1&!#nx&C@O2SD3Q1jQC@QBK!#LR0!#ls'j!#lp%!#LR'OQB!#>e%BP!#LG4!#Kr%!#Kd'9M!#K+'D4!#LG1!s?&!sP&CD!#LG$D5!ul'zQBx!#mX2!#[Y%D6eQD6!#A=-!#K{M!#mE'BT!#L52:o!,2l%!'8W5SD7!#L6'!#JfD!#I{~!#I{N!#H]D!#H0,!'6C9;p!#GC@!#G5$!#f]13l!%@R$!$fr'!#GH~!#GH0!s+$Q!y4K!#GN-CSQCTQ;GfB!#=+%Bu!#=J$D8!#e9$3!#am%!#Fs~!#Fs2!s+$Q!%^M$Cl!#?P2oO2O2SD!$`0$p+034!#G>17!sL&SD:!#G>44O2SD;!#G>1D:QD;O2SD<O2SD=QD<!s9%!#Vd&!#{3$n!s~$!#G>$sftp!#G9++02d!#G7'!#@o$!u-5n!u-%>!tG&IQD>!#Dv$3mO2!#GJ~!#GJqO!sR%!#GL&!ue&eQC!'/m&IQC]!uP0O<!-:v$!$0x$31Q:^QC]O1QC^O3Q3mQC\O4Q!#Gk'2!/>s1p!-2W%!#Gk+D?!v{3Q!v{%@!#=++9O2O1SDAQ2O!0WI$p+01N!#Gk+Ca!#~Z+VO2SDBO2SDC!#7E&f<QDCO3SDDeQDD!#Gx5Zp!%'U%DEp!%#}$p!#gg%DF!sk+:QDFO3SDGeQDG!#Gx0gQ5uQ1`O1SDHO2SD!#K03S!uI%JO2SDK!yI'J!}T&LQ3gO2SDM!#Gx/gQ1s!$u&$DNO2SDOQ!se%PQ!sO$CnQDKQDMQ!s7$!#Gk=CpQDIQDOQ!#GA^Cr!x6$!&a-&3gO2QDHQDN!#F_NCsQ1`QD!w~'DN!#FG%DJQDJ!s;'J!#FG&DM!#FG0B=!#Dn-B>!#Df$DQ!#DfBB=QB!'4'$DQB!16,$!#i}2DQ!#F25]O2SD!%1T2DRO1SD!%1T%D!%1TCDRQD!%1T&D!%1T4NO4QDT!#F25^O2SDU!#D|-DUO1SDV!#F27?!|+%WO2SD!%0R/DXO1SDY!#F5=cO2SDZ!sZ0ZO1SD[!#F54a!#F51bO2SD\Q?<!#F,>d!#F,9@Z!#E}n!#i|'!#Er$!+NX+AyO2SD]QD3!#E}2!#E3&3<QBI!#k>+!+HA$NQBKQBLO2QC@!#k61!#E0+1n!s1&!#Ej&BPO2SD^Q1jQBPQBO!#Ej1!#j#&j!#i|%!#Ej&CDQC!u$&CE!#Ej3!#E=&!#E/'9M!#Dv+_!#k32!s?%!uC'!$5j%D`!#E{&YQCW!#jd2!#\4%DaeQDa!#?\J!#D{~!#D{~!#D{~!#D{=f!#D{~!#D{~!#D{'!#Dp'f!#Dp~!#DpDDO!#<H130!#<H$!&8r'35!#Dp18!sL&SDc!#Dp45O2SDd!#Dp2cQDdO2SDeO2SDfQDe!s9%p!$+7%!$Q&$o!s~$!#Dp$tfup!#Dk'p+02e!#Dp1DOQ!#Fc%Q1IQD9!#B1%g!#D[~!#D[~!#D[+DIQD@!uP,@!uP0!#D[12Q:^QD@O1QDAO3Q3gQD?!#D[-3!/i_4p!$]D$!/i_0p!,Q3%!/iB,SDgQCf!#;Z+:!#;Z$hQ2O!0nO$p+01S!#D`+D!$F#,WO2SDiO2SD!%=c'f=QDjO3SDkeQDk!#D`/9B!tb&p!#e\%Dl!s\+;QDlO3SDmeQDm!#DQ0bQ5uQ1[O1SDnO2SDo!#DQ2T!{/%pO2SDq!vm'p!#DQ%rQ3bO2SDs!#DQ/bQ<!za$tQ!s]%uQ!sG$CnQDqQDsQ!s7$!#DIAoQDt!#DIcb!uV$!#DI$bO2QDnQ<e!#DIR[Q<!+3D&<e!#DI&pQDp!#Aw&p!#DI's!#DI0C8!#C,-C9!#B}%!#cUD8QC9!#b1&!}U$!#b13D!#cU6^O2SD!#cU2DwO1SD!#cU%D!#cUCDwQD!#cU&D!#cU4OO4QD!#cU6_O2SD!#cU/DzO1SD!#cU3cO1O2SD|!sQ0|O1SD}!#D?=dO2SD!#cN/D!0_S$!#D<1b!#D<1cO2SE!,VW&?;!$0o@e!#cK?@\!#cKq!#a~&!#DA$x!s1+BKO2QD^!#DI2!#Cj&3<QBM!#DI+N!#DI&OQCAO2QBP!#DI1!#Cg+1n!s1&!#c5'EO2SE1Q1jQCEQCD!#DI0!#b%'j!#a~%!#c5'yQB!$R`%B!$R`4!#Ct&!#Cf'9M!#CU'E!$f+2!s?&!|1'X!#DI$E!z~'D<QD:!#DI1!#Y?&E4eQE4!#c5P9zQ7K!+;#,K!%KJ6J!+cW9SE5!#E5~!#E5~!#E5~!#E5;a!#E5~!#E5~!#E54a!#E5~!#E5Et!#E52!%5P$E!/UO$p+036!#E519!sL&SE7!#E546O2SE8!#E51E7QE8O2SE9O2SE:QE9!s9%p!$+5%32p!#c+%31!#E5$ufv!#E0+p+02f!#E52tQ!#G$%Q1IQDb!#Bc%b!#E5~!#E5~!#E5,oQC!-&T%Ch!uH'!#E,13Q:^QCfO1QDhO3Q3bQDg!#E,-4!0?{:p!,kX$!s9'!0?[8p!,m9%!s9&!0?X;p+01kO!0?:4p!-D[$!s>8lO!0?O<SE;QDJ!#FP+;O2SE<O1SE=Q2O!0{Q$p+01!,Q@'dQ9BQ9CO2SE>!#88&f>QE>O3SE?eQE?!#FF0Kp!$Kk$p!#d&%E@!s\+<QE@O3SEAeQEA!#FF0FQ5uQ1cO1SEBO2SEC!#FF2!$TM$EDO2SEE!s\&E!$W~%EFQ3FO2SEG!#FF/F!$Zi%!&4?$SEHO2SEIQ!sj%JQ!sT$CnQEEQEGQ!s7$!#FS@ECQEI!#FScF!uc$!#FS$FO2QEBQEH!#FSRcQEH!sk&EH!#FS%EDQE!#hT&ED!#FS&EG!#FS1z!#FS/{!#E/$EK!#FSCzQC{!#FS&{O!#bR6EK!#FS5_O2SEL!#FS1ELO1SEM!tJ&N!tJCELQEM!uP'M!tJ4PO4QEN!#FS5`O2SE!&H1/EOO1SEP!#FS2tO1O2SEQ!sQ0Q!$&x6<2!sJ+<3!#F>4c!#F>1dO2SERQ@a!#F6>f!#F6@c!#F6p!#bJ'!#F'$J!s1,OO2QE1!#F63!#EW%3<QCB!#F6'CC!#F6%CDQD4O2QCE!#F60!#ET,1n!s1&gQB{Q1jQBzQB!$Of1!#bB'j!#b?%!#cN'XQC!,0|%CY!#cN4!#EV%E!%,-,!#E7'S!#F'1!s?&!#Er&!%ny%ET!s7'eQDc!#F'2!#ZR%EUeQEU!#?xJ!#E?~!#E?~!#E?~!#E?=E!#E?~!#E?~!#E?4E!#E?~!#E?DE!#xp23!%XQ$E!,BX$p+037!#E?1:!sL&SE!$IX57O2SE!$IX2EWQEXO2SEYO2SEZQEY!s9%p!$&6%33p!#cS%32!#E?$vfw!#E:+p+02g!#E?1EIQ!#G2%Q1IQE6!#E?%F!#E?~!#E?~!#E?+ECQD!#6a%DL!uH'!#E?14Q:^QDJO1QE=O3Q3FQE;!#E?-5Q3SQ5ZQDpQB?Q2O!1?X%_!#C$,!,Bw%E[!#55&f?QE[O3SE\eQE\!#C$0Fp!$BV$p!&nV%E]!s\+=QE]O3SE^eQE^!#C$0SQ5uQ1\O1SE_O2SE`!#C$2V!z%%aO2SEb!x9'a!#C$%cQ3!t9$d!#C$/SQ1s!1Q~$EeO2SEfQ!se%gQ!sO$CnQEbQEdQ!s7$!#B{A`QEf!#B{cS!u^$!#B{$SO2QE_QE!#bPS\QE!#bP&EeO2O<SEhOBQEaQE!+pU&EaO2O<g03ZDSEi!uY$dQ5zp-0!up$O3!#C9-DU!#Au-DV!#Am%!-NfCDUQDV!#aB&!~`$!#aB3E!-Nf,B!'J</B!'J4%Ek!$%@CAQB!'J4&B!'J44QO4QEk!#B|5!xX$l!#BQ/lO1SEm!$#t7BO2!#C'$!-O'/E!-O'7<0!#C'+!#bC5d!#C'$A7!#@'%!#B@/!#B~5g!#B~9Al!#Bvo!#`w&!#Bk$N!s1+CDO2QB!$FP3!#B?&3<QD5!#b-+!$FE&ByQD_O2QB!$F=1!#BG,1n!#~/$EoQ1gQCZQ1jQCYQCX!#By0!#`r'j!#`o%!#By&D;QD!2;_$QD<!#By3!#BL&!#B>'9M!#B,+p!#By2!s?%!{I'd!#By%q!s7&E9QE7!#By1!#X>'reQEr!#=ZG!%3g,!%1kD!%0HD!%0%D!%/bD!%/CD!%-RD!%+f,!#Bv9!$e]E!#Bj%SO2!s1&!#78$s!-3k$!%+['Q:G!#C%w!#B{`BmQBnQBoQBqQBrQBs!#<l&fQBuO2fA!#Bqw!#BkA1!#Bk33!#;h$t!#;Z%u!w5%!#Bv$8!#Bv1;!sW&SEv!#Bv4!{^$w!#Bv2vQEwO2SExO2SEyQEx!s9%p!$$<&5!sy$!#Bq$wfx!#Bl'i!%'a%Bp!#Br/fQ!#De%Q1IQEV!#Br%S!#Br~!#Br~!#Br,`QD!%F4%Dr!uH'!#Br15Q:^QDpO1QB?O3!#B_$!#Br-6!%850!&jC-!&jU37}!%8,?Ez!#a2,!$EV'E{QEDQC:Q2O!1\R%!#>z&9H!#C5'@Q9HO3SE|eQE|!#Ck0Qp!%'6$p!&xk%E}O!#`K,}O3SE~eQE~!#Ck/EzQE_O2SF0!#Cc2W!zy$F1O2SF!y&'F1!y&%EzO2SF3!#C`-Ez!#3F$F4Q!sZ%5Q!sG$CnQF2QF3Q!s7$!#CX@F0QF4!#CXbEzQEz!#BS&z!#CX'EhOBQF1QF!':K&F1O2O<QEi!tk$3!#Bj%F3!#Bj3!#^}/D!#^}%F6!#BjCzQD!#^}&D!#^}4PO4QF!#`4-!-Nh/C!-N`%F!%0'D<QC!-N`&C!-N`32RO4QF!%0'6bO2SF!%0'/F8!#B8$!#Bg-zO1SF9O2SF!/HN/F:!$bb?gO2SF!%0R/F;O1SF<!#Bx4e!#^}1!'8z+@e!#C&@h!#_&@j!#_&p!#]s'!#C#$C!s1+ByO2QCZ!#C22!#BS&3<QD`!#_&+W!#C2%CXQE2O2QCY!#_&1!#BX+1n!#|p$F=Q1gQD=Q1jQD<QD;!#C20!#]y'j!#]v%!#C2'dQDe!#5J%e!#C24!#B]%!#BO'9M!#B>&!#C/1!s<+!#Bv$8!#C/$F>!s7'YQE!$CR2!#V-&F?eQF?!#C/~!#C/~!#C/~!#C/U!#4z$!#B|~!#B|~!#B|$F4!#B|~!#B|S!,42$F!$>i$SFA!w&%!#B|$9!#B|1<!sW&SFB!#B|49O2SFC!#B|1FBQFCO2SFDO2SFEQFD!s9%p!#~'&6!sy$!#B|$xfyp!&@R&j!#B|7F4QE!$o^%Eu!tx$!#Bt~!#Bt~!#Bt&F0QE!#6R%EF!uH'!#Bt16Q:^QEDO1QC:O3QEzQE{!#Bt-7Q5!#|7'KQ62p!-NZ%!#{i&!0=L/!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO!0?z,!s$=SFFO3SFGQEaQC|Q2O!1zl%!+#G&!,|<$RQ1DfAQ9SO3SFHeQFH!#E>0!,Wz&p!&e,%FI!s\+?QFIO3SFJeQFJ!#E>/5PQ5u!/eYQ!s%~!s%~!s%~!s%462!#K->!s$~!s$~!s$1SFKO1SFLO2SFM!#Ki2X!#7f$NO2SFO!z#&FN!#Ki$5PO2SFP!#Ki-5PQ1sQ5NO1SFQO2SFRQ!sb%SQ!sO$CnQFOQFPQ!s7$!#KqAMQFR!#Kqb5P!s%$!|k$5PO2QFLQFQ!#hKQFKQFQ!#LB&Q!$+H%FNQF!$iU&FN!$+H&FP!$+H0E!&q;/E!&q;%F!$gtCEOQE!u-'E!&q;4QO4QF!&rJ,C~!#MX/0!t5&!&rJCC~QD!%3Q&D0!t54SO4QF!&rJ6cO2SF!&rJ/FVO1SFW!#h57DO2O1SFXO2SFY!s[0Y!#LS?hO2SF!$i$/FZ!$Kg6f!#LP1gO2SF[QAo!#LK>i!#LK@m!$+Oq!#gH&!#L@$!$K_+!#KG$\QD=!#LN2!#Ko&3<QE!%/y+D!'2Y$NQD;QESO2QD<!#LN0!#Kt,1n!s1&gQDfQ1jQDeQDd!#LK1!#gK&j!#gH%!#LK&E8QE!$]]%E9!#LK3!#Ky&!#Kk'9M!#KZ+]!#LN2!s?%!{k'!$KW%F!+2}&ExQEv!#LN2!#_^%F_eQF_!#G8G!$+R~!$+R~!$+R~!$+R?5O!$+R~!$+R~!$+R35!&S_%!#Lau!$+RGFR!#Lg2!%o5$F`O!#L\&:!#L\1=!sL&SFa!#L\4:O2SFb!#L\2aQFbO2SFcO2SFdQFc!s9%p!$,H&!#L\$!s~$!#La$yfzp!&:>&ip+02j!$+R1FRQF!$fP%FAQ5P!#L`~!#L`~!#L`,MQE!1Wg%Ec!uH'!#L`17Q:^QEaO1QC|O3Q5PQFGO4g03Zjp+038!1/jRQF1QDWp+01Lf8!&b}%2O!z{$!#Ag%f0O2SFeQ3[O!-W2%!#J-&!&Tn%1DfBQ9YO3SFfeSFgQFf!#J10!,$n$!#J1$VO2SFh!s_+@QFhO3SFieSFjQFi!#?d,l!#?d/m!#>U%!$#dCElQE!%Kg&EmO!#cx5SFlQFk!#fA,!-uB/D!-u:%F!/PICDZQD!-u:&D!-u:4TO4SFnQF!/PL6dO2SFoO1SFp!#>_,!s7$qO2SFr!#?p0`O1SFsO2SFtO1SFu!sZ-!$E@$Fv!#?o;iO2SFwO1SFx!s]-w!s]%y!#?u2gO2SFzQ6GQA~!#e@&m!#4J0SF{!#?v2j!+LP3F|!#?y/Ap!#?y0SF}!#eIc!$ay%F~!#?t&!'zY+D;O2SG0QDf!u/0G1Q9J!$CU'G!#@,$T!#@,+c!#@,&dQEpO2QDe!#@,+SG3Q9O!$$?'G4!#@3&!s4$5Q1gQE:Q1jQE9QE8!#7v+SG6Q9U!$$''G7!#@-%!#@<-XQE!$Eh%E!-Of1G8Q9[!#@''G9Q!#?_'9M!#?N'G:!#@B,SG;Q9b!sB,!%Ke&Ew!#@H$G!2&I$D!#\^$!s\,>!#@K%!#],&G?eSG@QG?!#;+G1DQ!%mW9@r!%m07;i!+K0';g!,XL+2f9Q!,YW&O!+Jn}?!%lu%!#@LB!&4z=!',j\;1!',j^7X!',jG!#BxO!v~;!%k{A7V!/hc+SGA!su,!#CUD!/iC+8!#CB{!''#<GB!{<K;uQ1gQ:Kf;O2SGC!s3$Lf=O2SG!+>b28O2f?O2SGEQ1gQ>rQ1hf8Q!'&j%>p!&2H$!/O=%CUf9!#CxK!#C~Z!'&U<GF!%kg';!-:P$GG!#Cd+>p!$g9%GH!'^L$GI!#Cg/!v%$J!-:P$GK!#Cj+GHQGJO2SGLO2SGMQGL!s9%p!$-<&7!#Ce$3[!t/$!#Cm$zf{!#Ch+p+02kp,2AF!-:1+!#?l$`!#kK$GNQ3[!%kb~!%kb~DYf9O6!#BB2Fep,1B!#B9'!#Au$!#AB$!#@6$!#?&-FpQFrQFuQ!#>/1FxQ!#=b'FzQF{QF|Q!#<RaF~QG1QG2QG3QG4QG6QG7QG8QG9QG;QG<QG>QG@QG?QGBQ!yh$GGQGIQGKQ!xk=p,1B!xlDB!xl/GN!v>%!xb~!xb~!xb%O?Q3o!#I7%8Q:^QF1O1QDWO3!1QiU!#EG%!$15'QD}Q!&Zr,!,sm$RQ1Df!s3$3SGOeQG!'T}&9m!#I'-mO3SGPeQGP!#G5+F!&lz/F!&lz%G!%KGCFVQF!&lz&FW!#G56QG!%KG,<2!t5/<!&8y%GR!t5C<2Q<!ub'<!&8y4VO4QGR!#HA5fO2SGS!#_w-GS!$-P4bO1O2SGT!sN0T!#`x?kO2SG!%L3/GU!#`x6i!#`x1!&j@+A5!$-J@l!#`}9C>!#8l,!#`uc!#_4'!#Gi$!&mW+!#F7$VQE!$-E3!#_0&3<QF>!#Gn'E!$-E&EXQF]O2QE!$-E1!#_:'!ut$!#FY$WQ1gQEyQ1jQExQEw!#`x0!#FM%!sD$w!#Gb-FCQF!#xs%FD!#`x3!#FK%!{1'CQ1!&l_/!#W;%!#a$1!s<+!s[%b!#G^%X!s7&GLQGH!#a$1!#;@'YeQGYQBlQ!&GJ,=!#<P%Z!#<P+@p!$BR%G[!#Y64=O2SG\!#Y61G[QG\O2SG]O2QG]!s6%p!#Z%&:!#3_$1Kf5f|f!yJ$kp+02n!&GJE3!/<;%!&$~~!&$~~!uH52!0~d%!#3'%!+I~$RQ1DfEQ>ZO3SG^eQG^!#5g&!&rp'fCQ9pO3SG_eQG_!#5g,o!#5g/q!#4X%`!#5gCoQFq!#5g&q!#4X3UO4QG`!#5g,!+S1/<!+S%%Ga!#5gC0Q<!$?\&<1!t54WO4QGa!#5g5gO2SGb!#4f/b!#5g4s!#5g$c!sN0c!#5g?lO2SGd!sW0d!#5g6j!#5g1kO2QBD!#5_>m!#5_9D!#oVo!$:1'!#5T$7!s1,XO2SGeQEy!#5_3!#5$%3<QF^!#5_+v!#5_&wQG:O2QEx!#5_1!#5,+1n!#T_%fQ1gQFEQ1jQFDQFC!#5_0!#5$'j!#4}%!#5_'bQF!#7Y%Fc!#5_4!#5&%!#4t'9M!#4c&!#5T1!s<+!#5C$J!#5T%!/Je&!&E_'!#bk$O2SG!#4i,<O2SGiO2QGh!#5x2hQGiO2SGjeQGjQCRQ!&83,>!#h,1Ap!$5K%Gk!#5u4>O2SGl!#5u2kQG!z5$mO2QGm!s6%p!#L:&!#5u$!s{$!#5z$}f~p!'c9&!&8H$!&80F3!&;c+!&80~!&80~!&80:ZO!&802\\Q3GQ2:Q1DQ1DO2SGnQ2?!s4%Q5VQ1KO4Q3GQ!s=/1Ip,1BQ6AO2SGo!s5+=O2SGp!sU7Q3[Q1sQ2X!#3k$q!s9,B!#Bg%rO4Q3\QGn!$4%&SGs!1<_&3<!u=3[O2O2SGtQF9!&9>'fw!#5r%;!'u>+FQ;=O3SGueQG!&1^&9vO!#G^,vO3SGveQG!%M-1Dp!',E%G!%M-2GwO1SG!%M-%G!%M-CGwQG!%M-&G!%M-4VO4QGy!#9z,;!#9z/<!t5&z!#9zC;QF<!#9z&<!t54XO4QGz!#8k5hO2SG{!#7j/{!#8k4R!wk%!%N:/G|!#8k?mO2SG!&38/G}O1SG~!#8n4k!#8n1lO2QC?!#8n>n!#8n:]!#8no!#F=&!#8c$!#hE+EwO2SH0QFE!#8n3!#87%3<QG=!#8n'FB!#8n%FCQ9M!#8&&O2QFD!#8v0!#8D,1n!s1&gQFdQ1jQFcQFb!#8s1!#F@&j!#F=%!#8s&GJQGL!t}%GL!#8s3!#8I&!#8;'9M!#7^&!#8s2!s<'!#8s$i!#G~-G]QG[!#8L2!#F<%H1eQH1!#|%J!s%/!%N,@!-Cq+aQ9x!#3/$!%N,'!s`@!/z80O!/35K!#iG$f<!#i/&3f<!&x|/!&yR0:4!sE/!0Uq1!&yO84!#j<&f!t$2!,6_0:2f<!-E3%;O2O4!t`+!s:%:O!sF,<O2!#jw~!#iQ$p!#jwI!&sVE!/,N%U!+~V'!#ks\!-??];1Q!->|]7X!-?}:AO6!#l3~!#l3+!$VDD!#l$-!#lw[!/4o%^!wt5!-I'P!t9@Bd!$WD0!#n#E6!0Ev,!wQ:BO6!#nF2!#nLvi3\5__x10!s5$\i3]!s5$!0Xz$]i3^!s5$!+7G$^pB!$3Cf!s%0j!/&f%Q1gf=Q1jf<f:!#8O,1h!&{-%SH!%``'}f;!#o;$Q1gQ28!-AP5<O2!-AM,;!'st$!/\4$f7!'t&0!4:Q&!&\R%1hf8!-A|&9f=!$Gp%!sS%{f:Q5UO2!#F$$f:!&]8-;O2O2SH3!#:e$1IQH3Q2O!,=;$O2fJ!#peQ!s+5!#pwZ\!s+$]!s+$^pB!$67A!uc+G!%p023!u?$SH4!uX,4!#od$H5QGp!v[$!sd,qQ!sO'H5QGr!#I>$n!w$&p+03?!#Ms1B!t1&SH6!#Ms4?O2SH7!#Ms1H6QH7O2SH8O2SH9QH8!s9%p!#Om&;p!$\b&<Q3[Q6=!#lT&:!#N,$Gf~p+01@!#N,,!%yO'p,2AB!#rQ$K!|l$v!uS,5V!v93!4AJ$H:!v9,!,vU%H;Q1K!v92oQ!sO'H;!vW8!sD-!vW/!#O@~!#O@}g03^IQGsQGtQ2OO3eO;Q5KQ!#MF%!#n<%<Q:^QGtO1QF9O3O3g03_kQ!1cK+3=!'Jt5!3Vw$1SH<QFXftO6!1d#,!s~&=Q!sC$!sy&a!1Yc%3!1]b%!sw3]!x5%=QFs!%zW'fmO;!1ZD$!sy&>Q:^QH=O1QFsO3!1ZT'!sC%?!tu6!1]P$1Q<6Q2dO1O!4AH$!#}=%p!-ER$O2SH>Q1j!,qy%!tV%?g03c=!0Gi$!#R\$c]SH@!#Ot%!s=&3SHAQ3<QHAO1O2Q!sE+2!t$$O3SHB!sE$!%QI+1k!/1P%kp+02cfKO3!/;v$lQ!'OI'l!'OI%cO!3pN%fKO2SHCO4f3O2!/xa+f3!sL%3SHD!+^x+d!uU0g!,?M$!uR&!,/W$!tX2!$u[$fNO3!,&z$!tX-o!tX&f!tX+NO2SHEO4SHFf1O2O3i3_2HipB113_pB0!3sH'p!%+#&!$Mc$p!&+L+2!0L6&fM!tV$!uA$0Q1lQHF!ts'!'yr,1!+_3,!tR%MO2SHGO2SH!$#r$!sl,N!,do2!t1/N!,#V$77!t-,g03d=!t0%fM!s@$fMQ8{!s2$!#S#%!'[A$!sg$PQArO3SHIeSHJQH!&hW&!$?w$A4p!#rV%HK!um&SHL!sb+NQHLO3SHMeSHNQHM!#V@5oO2SHO!#V@1HOO1SH!$Xu%H!#vnCHOQH!$Xu&H!$Xu4`O4SHRQH!#vq,B!#h0/B!#h0%HS!%B/C0QB!#h0&B!#h04bO4SHTQHS!#VF43!|n$UO1SHVQ!#UH'H!/1l$HW!#U|:36O2SHXO1SHY!s]-!#[m$HZ!#V#134O2SH[!#V&-3!1FR+E8!$?e1H\!#V5137!$?e3H!1AA&Ge!#>V,pSH^!#V;b!#<s$Cp!$/n%H_!#<k+@O2SH`O2SHa!uk&H_!#<v'!sL+AO2SHb!#=6-!sy%Ep!#sB%Hc!sS,BO2SH!z]$eO2SH!$@]0Hg!+M$'3!ws$<O2SHhQHbO2SHi!&by+H!#uZ%Hj!#52'H!$@z&HdQ9MQHcQ!t5%kO2QH!$A,-HlQ9O!sF,!'3b&!s4%n!#DL'!u>,Fp!#fc%Ho!u>,CO2SHpO2SH!/dG%HqQHpO!$@w+HrQ9UQHo!s<$SHs!sJ$p!#XJ-!sr+DO2SHt!t?,Gp!#A/&uQHtO2SH!2^=%Hv!#Xq/SHwQ9[Q!sL+x!v%'t!v<&y!s7&!'SZ'H!xD+z!tM,EO2SH{O!,gb/H|Q9bQHzQH{O2SH}!t$'{!#YO-!u#+I!xu+~!s},FO2SI0O2SI1QH~!t$+I!/g`&H~Q!sE%3eSI4QI3!#J_D!/<l2!-w0&:1O3SI5!#Yi+!+M7$!-w':9y!-vm6I6!+M[D!#XY%7!0Ta$7!s=5RO4SI7!sB8!s6&n!'S6%!#Y`0!sL3!s~3QO4SI8!s|6:2O4SI9!'3/%I:!#Y?Y!+MED!'SoB!'Sd$!+Kl+I;O7O8SI<!#Tyc!/by&;lQ;0!'/j+I=!#XQY!#[0E;l!#U#G!-y+$!/`W,SI>!tcZ@v!'VK$I?!sgZ:C!'VK$I@!#\F\!ucA0!/^g1SIA!t9Z80!'W^$IB!z4C!/e+N77O2SIC!tn-D!#Y4w!/>]UDQ8Q!'St,3!#7j,I!4ba%f1Q1I!/>r$O3SIFQ1gQ!/\:&!/\~$SIGQ!'TG$;O2SIHQ1gQ>lf=O2SII!s3%Q1jf8!/\i%SIJ!s;$nf@O2SIK!sw/7!1^r3!s+D!%3_a!#|I'H!$3C$IL!#UW+K!#<?&I!#G,$SIN!#UZ/HO2SIO!$Hm$IP!#=5+IMQIOO2SIQO2SIRQIQQ20QIM!sZ&!s0&AQIO!s8$fkf5fLfup!2kt&Ip!%kQ&6OBSIS!x|$!'xG+fjO2SITQ1jfj!vP&!'x+~!'x+n!#T/%O3O4QHHg03dYfMQ!#JV$!#Ix$!#HW$!#GK-HVQ!#F~1HYQ!#FY'H[QH\QH]Q!#EGaHaQHgQHiQHlQHmQHrQHsQHwQHxQH|QH}QI2Q!#>LI!#=G,!#;>D!#9~D!#9FD!#8'D!#7dD!#7ED!#6TD!#65,=k!#59~!#59PIEQIFQIGQIHQIIQIJQ!#3{0!-JV$!#3{~!#3{2Q!~2/!~$'!-L,~!-L,o!s+$!~$'2O6!#Xk/n!#Xk%eO1QHGO4SIU!#X/%g03!0FV$n!s7$QHG!~W~!~W~!z,@!'U#2DQ:p!'/a4I!'v,@!/]R&:uf6Q:s!#H`%!/]J]!/\ud!#E$$!'tR+IW!$fS];4Q7`O7SIX!sgC!%Oe~!%Oe+!tu;3!$gd083O8SIY!#5'm!-0if!/Z[&f2f1!/ZZ+8R!/ZZ&:M!#sc&Bp!+h]'If@O2Q:I!#5Eo!-/GBIZ!#BK'E!#B8'[QILQINQIP!#d>$!#[7$DO2SI\Q!#Ar$IM!#A`&!sa,f5fN!#Af06p+039!%N&'!#]v'BO2SI]!#6U~!#6Uu!#5p/;?Q60!#6U%gO1!#a2+0O2SI!3\y%!/W9'gO2SI_Q5uQI^O1SI`!/Zr@gO1QI_Q!/ZmB;DQ!/ZU$g!s'$!#ci$!t=&O<QI^QI!'P#&I`O2SIaO<!#7yS!/Z['o!#t-+j!s9-!#Z|$!u`+oO2SIb!s0%!/ZV/!3F_$!sU&I!#_y$O2O!/ZV+30O!/ZV/36O2SIc!#dF/7O2QG!#a=0Id!#d>29!#d>3Ie!$|}/FCO!$MH/SIf!#dFb!#aX&I!#aG&H!$\/+HpO2SIh!s4'!+6~1SIiQ9J!#a2&!#c<,!%}j$SI!#c<,u!#c<&tQ9M!#`Y'IkO2!s}$!$;z-!sC&!#c6&tO!$$Y+Q8d!#`;'IlO2SImQ1jQIl!s9$!$<8-!sL&Q1j!#`[%!#bl&I0QI1!uW%I1!$<83!#`;%!xZ'0!u?&n!#b?2J!~i+!#dZ,GO2SI!vP$q!$<e1IoQI!+KF+I!+KF/IQQIM!$<e1!#OX'reQIr!#7^G!#7g+d!#`nC@q!,-<-f9Q!/XU%@rO4f1Q!/Vs~!/VsC!0Dl%!0@p'Is!#>X/!/M'n!s+$!$yb;p!#<$,Q!/HN+3J!$']1Mp!#h&%It!$']4JO2SIu!$']&!sP$!zK&!#47%3!0Y\/ItQIuO2SIvO2SIwQIv!s9%!z1+Fp!#mI&EQ5!+Mt,NO2O!/HW'p!3M^&Kp!$SE'p+03:!/H];3M!&5j$!#:uL!#:oj!00u$S!s+$!/HGU!s-$!#JZ&5O6!#|_+!+Uu$fM!+aP$!#JN$h0!s@/!#JM~!#JM~!#JM=!s%+!#l{4!#JV,!,<697qQ7MO!/e96!#3W7;h!,;M2!,:~3!#KL/!%2>e!,:KG!#kW$!#HrB!,9y[@|!%2`^@v!%2`^:C!,9L^80!$GuG!,8lD!,8?[@{!$Ha0!,6f4!#8'~!#8':!#<MQuQ!,6j&f4f2O2SIx!#M$&;v!#M$&1p!,6_&;wfBO2Q!/\T$7!#M\&A2fF!s0%:LQ;y!$A1]!%2|m!#Mt-f0Q!#Mb-!#MS9Dp!$?~&!#:,'!s9$KO!,5q$3Cf5fK!#Mq77!#::+O!5:N$!#]T$]!#Nv%B!sw0J!#:>$!#]f~!#]fw!xZ$!,87'g03iZ!#LW%!3}T%eO4O!/e8$_f4f0f3O!5;&$\f0O1Q3<QHDO1!$6`%1kp+02l!+Ei$!$7:/IUf5!$773!-su$m!sU0!sj&mf5O2!$7,+p+02\f!,jC$D!+kl%!t'$OQ@nO3SIyeSIzQIy!$6K0qp!+Vx%I{p!%e5%I!+?i+MQI|O3SI}eSI~QI}!$6K5nO2SJ!-JF2J0O1SJ!$59%J!-JFCJ0QJ!$59&J!$594_O4SJ3QJ!-JI,I^!t@/I`!t8&!+@9C!#QK$Ia!t02aO4SJ5QJ4!$6C51O2SJ6O1SJ7!#Ck%5uQ!s7%8O2SJ9!$6F;5O2SJ:O1SJ;!s`-:O!sx$<!$6F23O2SJ=!#P~/4O2QG5!#Nm/J>!#P~26!#P~3J!0zi&GV!#3i,pSJ@!#Pvc!$KS%JA!#P]&!&`6&nQH`!#G+-!$4x&J!1H-1SJCQ9JQH_!sV$SJD!#Q%,!-H7$!#P~+h!#P~&bQ9M!sx'O2QJB!$59,JEQ9O!t=,F!#Q%&b!#7A$HfQ1jQHeQH!%hM,SJGQ9U!#S<'JH!sJ$!%hS/HpQ!$5D$hQHq!$480JIQ9[!$5D'JJQIj!zF'!,Yr-SJKQ9b!#S,'JLQ!$4R'IlQHz!sN,M!$3+&!#Rt%JNeSJOQJNQ!#:P'!1J&3!#Bu$nf1Q7v!#BjD7b!#BS+b!#=6N!tP,!#;t$0f!z{$PQ72!vI&h!2O&%JQQ1j!0]&$!#X,/!#:x/f0!#9G$Rp+03DfQ!#Is$!-hR,3Cf!-S3$fQp!#TL$!#oe~!#oey!#oc/m!#_;%dO1Q2xO4f4O2g03k?!#L5'df4Q2xQ!#7C$!#6e$!#5D$!#4@-J7Q!#3p1J;Q!#3K'J=QJ>QJ?Q!~AbJAQJCQJDQJEQJFQJGQJHQJIQJJQJKQJLQJMQ!zX$!#BHA!0OZ:!#o3'!0Nc/!0N9,!0M|2!$94&!#oM~^!$jT2!0H#zQ!0EH+3G!$,1$JRQ1jQI!0EK$SJSQ1hQIp!$+m$JT!#VS,!#\k$SJUO2SJVQJU!s9%p!$Ay&!#CL$f5p!3qP&!&mB$p+038!0EM33AO2SJW!#Bf~!#Bfv!|0~!|0~!|6?!#xC:!|B87QO4f6Q:yO4SJX!#x`1w!$BB76Q:tO4SJY!#T]}7^!#T]%SJZ!#PbB!#x+D!$,lg!$,J+!#wA~!#wA2Q!#t{,!}E%O2QJRQJSQJTQ1j!#;<$CO2Q!}w8fRf5fQ!}v8!#to/fQ!#MX~!#MXx!#:z~!#:z~!#:z6!$NW2q!0Fd,KO3SJ[O!1{pB!s+$JXf2Q:x!}l$!}WG!|lE!10$V!0@<$!$wN+6!#[]Zv!0a=^:C!0`U^80!0`U0!u~Xz!u~$!+xL'6SJ\!#3A~!$9[C;!-n,%f2f1O3!0~=+!&SB'!sD%5f6!sD-!s+D!$'<[f0!#4y+!#4m2!#5/$B!$&^&!#4m,!#?`'!#OK&p+03AfQO3O1!#4r~!#4ruSJ]!|,$!#n['!-%i$fLO3!#II%lnSJ^!s@-4fLQJ]O5O6i3`3Hne!xf$`f0O1i3a1sn200113a!0-{%2\1113[!t<$a!sQ$!$lU'DQH?!#PI%!tM+!--C$fI!$mc5j!#K9%aO1Q2RO4!$mV$!xr-!sy%>!#]%/j!sm%!#]%,n!#\I-Yf!#Z?&@!%c%+MQ@gO3SJ_eSJ`QJ_!#\I/@!tp$hO2SJa!t\%2SJ!+Ti+KQJbO3SJceSJdQJc!#\I5lO2SJe!#\I2eO1SJf!#[7%!,PKCJeQJ!&-O&Jf!#\I3]O4SJhQJg!tM,A!'kn/A!'kn%Ji!t8CA8QA!%f^&A9!#][8jQJi!#\Q+HOO1SJk!#Y6&PO2SJl!#\<;3O2SJmO1SJn!#\<,!s7$oO2SJp!#\?21O2SJq!#\?/2O2SJrQF!&C9/SJs!#\B24!#\B4t!#\B&!#3S-pSJu!#\Bb!%?E&J!%]x&G[!#\7'G!xq$wQH!0lv/SJxQ9J!%PE'Jy!#\2+Gl!#\216!#\2&7Q9M!#]V&O2QH!15A,SJzQ9O!#]s+{!#\2&7O!$-51!#]L&!31>%J|!s6$!#[`+}Q9U!sL,~Q1j!#]l%!#\E'bQJ!1Yb%JB!#\E0K!$-;$!#]_%K1QH!#\E&H!#\E/K2Q9b!#]R'K!zg'!#]U$!s4+qQH!0`u+K4!#\P&!#]K%K5eSK6QK5Q!#@b%!#\M2p!#\@C!%:7+7a!#;gH!t:&JPQJQ!#:/4f0fO!#8l$NO3!sc$v!#Gr%@fN!#[K~!#[K{!#7P&!-=Z$fJ!#7P$SK7Q!#8u$!s>&1fJQ!#6<$!#5^$!#4=$!#31-JkQ!~v2JnQ!~N+JqQJsQJtQ!}AbJvQJxQJyQJzQJ{QJ}QJ~QK0QK1QK2QK3QK4Q!yJ$!#R5D1!#GO69x!#GX&!1+w&:oQJ[!%If,!#GWA!#RM%5f8QCJO4f2Q>d!#RR,CI!1S4;!s6,!+y_$SK8!$$P~Q:<!$$PI!#Ei?!-7[$!#Ei'!#Hg\!1$rF!1K#[80!$%D^@w!$%DG!$$<,!#He-O!&OW~!&OWZIxQGCQGDQ!&2i&fA!&2a%RQ1Df7f8!#I#N!#I3T!&OcLp+03AQ!2uK+3E!$:u'Hz!$:f'H{!$:Y$Im!#nv$QH{p!$MJ&Ap+03?!#7_$@!#Iv&Ep!4l<%!$h>$!&O=$!&+C'!#J$-?fN!#J$~!#J$yO5!#~+&p!#Hn+!&\<&K7!#=B,!wt$0!-4{A!%:e$K9O2SK:Q<:Q<;Q!0ZQ$2OQ!0ZL$2OO2O3SK;O2SK<O2SK!-5D'!-jv/!t$2b!t$%!+ZS$SK?O2SK@!#IK%mSKA!-3r2K9QK!-`A$KAQ5z!sB3!tT$2SKB!#I:%;QKBQKBO3e!tP-JQ1:QK:O2!sq'<T!s~+!-in&K=!s]&!-]^$K:!0TN+K;O3SKCO3SKDg03nY!sD$;!s>$!sf,DQKB!/,FX!,zT/p!$$M$!,}?3p!$RQ%KEO2SKF!,}_7@!'\h%!%zJ$!s~435!-al&KG!-/W7!sO+!0NH&SKH!s;,>O2SKI!,|S2!vu$!,~C33BO2SKJ!u^>!uL,fO2SKKO2SK!,~^13@O2SKM!tn6!-j+&SKN!vD5e!ut/!sa47!sa+O!s;,!z}$P!sT60!sT+QO4SKR!#=?$S!/S\HyO!-kz+!t%54!t%+T!-$X-!sO58!sO+U!s;,=O2SKV!tA3HG!wS-SKWQ!0N^B3!x+'SKX!s;,!}K$Y!sT62!sT+ZO4SK[!wA/QK!y7$\O2SK]!t><6!sh+^!s;,;O2SK_!sT52o!sT+`O4SKa!uO%p+028!-$o%mQ2]f3!-s:D!'FE4!s%2MQ!6u&$SK!,WP3SK!6m$4Kd!-42%Kd!#5]$eg040>!-sA+!-42-!sf$!-rv+!sA0b!sA&K;O4SKf!-r{/!z#/!x;/!w?+K@O2Q!v51!#5L%!'I00@CO1SK!0R--Kh!v\5!-rT1KeO2SK!%k[%!-5$'AWO2QKi!-5$2Ke!-5$@!uP$O4O2SK!+Ia%!-5$$!s^$Kj!-rTVK`!z=/p!#Zv$O2SKk!#5s4J!3}2$K^!#5N-KXQ!{L/K]!#4v5CO2SKl!tR7iQ!#7+/p!#z`%KmQ!~/$KL!t4'UQ!}_4p!#XX$!{B&nO4SKoO!-4_;!sb1QHC!#3^,!#7p$!#3C&KHQ!#7H4HE!#7H-!~p;K_!t\&pQKMQKNO4Q<PQ!#5H$!yr%9Q!yK%nQ2]f4!-r`;K\QKCO3QK@f0O5!#PT~!#PTtQ!#VxD!$[i?!,C4$!,b5&Bh!&s&&|Q7UO3SKqO3SKrO3SKsQ7{QCQ!#M]&!#WPL!#CX$!%cL$0!,_a$K!,_a%Q1If1!%dv&!{q%uO!%cx%Q!sK'!#UE$v!&&z%O3!#X=0p+03@Q1KO2!tO$v!t=-P!t3+p!%a:$!t6,!t3+!%_?-!-KA$!t3%!$GC~!$GCw!ul92b!ul2K?!/mg'!sS5c!vA3!/n-UKQ!#5:2i!xG%w!#5:420Q@l!sI+O2QKO!#5D/!~7$!~z2!#Is7c!t1%!1pR$!#5i4DO2SKy!#3L9!#6z%KJ!#4H$KF!#4H/!#>u$!1\I$K{!#A|Hx!#5D-^!#5D/!#7f0!sV&!0o?&O4SK|O4SK}!#5J<!0Dp%K~Q!#7]%SL0Q>|Q!#74$!#5M$:!#5M%oQ2]f5!/8|<40jQHEQKKO2SL1Q!#Ly3!/</%Nf!w&$gO2SL2O2SL3O2SL4!#Lp&!%\g%N!~I';!sd30!#L=&!/OS+!sd+7!%`V+f!sg<O!/?X&!s^/5!/^/4NfNp!%a'&O2SL5O!/]k&!uY%6!/]k%f!/]k%f!#p;5kO2SL7!#p;1L7O1SL8!#o%$L9!#o%BL7QL8!#o%%L8O!#o%2\O4SL:QL!/rM,G}!t@/G~!t8&!-1<CG}QG~!t8&G~!t84^O4SL<QL;!#p;+J0O1SL=!#kS%J1O2SL>!#p;2A|O1SL?!sK&A}O2SL@!#o~20O2SLA!#o~/!st$BQE!'66/SLC!#o~23!#o~3LD!sJ&F\!#UJ,pSLE!#<5^!#\Q%!/lok8`Q8P!#_MD!2}2,!%;s$!#;sD!/li,f1Q1hf0!2ta%Q?:!#pJ'f!{<$FQ1jf2!%:y8!#;^%!2lN'n!#Kr%!s,$fsfu!$I`&p!#:Xn!$m}N2!#Wg$!}L$HEO2SLGQ=cfNQ=dfNQ!{}%!zq/L=Q!z^2L?Q!zK+LAQLCQLDQ!y>d!#bl2!$3e5!s/%IQ7t!#k1P!#j[04!$?#$4!$y',4!sI4!s6&n!sM/O!$?@6!sa;7v!sa3O!2@#Z!%RnH!/$C,!#ixZN!#l6AxQ!3Hv0!#m+`xQ7{!-'C%@t!3M7e80Q!3f[/!%GM+!#jyW!#ja&!#jF5!0k1'!$U;$Q1gf5Q8!-D]+4!-%2$!#CQ+3!sZ$c!%97&H2Q1jf4!%GCD!#jG<!#j/%f0QGZ!#8M+<O2SLH!&_:%<p+03=fcfd!&n]$!&nX$!3+O~!3+OF!#4-&!#?M5QLGQL!2xA&L5!/kq+L1!s5&!/kq+42MSLIQ1?g0437SLJQ?UQHE!/ZB$KK!}&$3SLKg043c!#BB&!tF+LKQL5!#eO?!#E@-!#D<-L0!#G+:!#I8%d!#I80!uB$KoO4SLL!#DL@!/gNB!#\g1!s85!s%$Cj!#\_,LM!#\r3LN!s95O!#],%L!#kd$LPg045FQLJ!/Pb21sQ!sf$!#],+!0l^-!t<$!/gP/2UO1!sF&CkO!/gM$LQ!#]E0!#IHHL4!#IH5K|!#WB$!vx/!#]a2MQ!#]Y+SLRO2SLS!#Hh6!#]\/LPO2SLT!#]\1KhO2QLT!#]\2LP!#]\@!ug$O4O2SLU!#]\-!s^$LU!#]\Wn!#OH2j!#H>$V!#OH4I{!zA%U!#O>/~QKm!w&3!#O>7!69}%SLW!#O>7EO2SLX!x$9!#P~&Kl!wx%Kk!tL'XQKYQKNO4SLYO4O4SLZ!/Q]>!#QJ$!#O$'!#QJ7S!#O$+L[!#]I>!vA%SL\!#P~'!~-Ae!~-3SL]O2QKzO4SL^!z7';Q!ym$30Q2]f6!#]~5!/gw'LI!|y$JQ?UQ2M!#4^%E!#4^$QL4f0O5fW!$6k+L2!#zf$L!3Xx'2NfPp!$?7%L_Q1!&0W%Q1{Q8d!#[$$8x!0kx&!s0$!#L'%D!4UB$!#N|,DQA!#:S+QQA6O3SL`eQL!,nF0Atp!$?k$p!&[|%La!s\+OQLaO3SLbeQLb!#O44!#Kj$c!#O42cO1SLd!#Mz%!1-~CLcQLd!#O4&d!#Mz3aO4SLfQL!-l7,A!2tB/A!2t:%L!$A[CA|QA!-8p&A!2t:4cO4SLhQL!-k'533O2SLiO1SLj!$?|+LiO1O2SL!2:o;37O2SLlO1SL!2:o,L!2:o$L!2:o'8!&Dn$8xO2SL!2&w,nQLo!s1+!s<-!xw%<!xw,!#?L0QIcQIdQIeQ!%GXaIgQ!%Fu$1IfH!z5-!$?m'7!$#+$SLp!&9F+IfI!u@&q!yw$NQ77Q9MQLq!ty&Q8d!s3'SLr!%G60!s>$Q9t!$@$%77O2!2hA/Lr!|>&r!ss'!$>/$1IfJ!to,SLseQLsQ9J!%Fc'3<QI!2j_+Io!ti&IpQIqO2QJU!tV1!%FC'!tU$!s1%gQI!$i<$QQI!,J-1!%FB%!sD$!,J-/!%AS'IO2SL!&+>,L!#^u&LuQLtO2SL!&+>%L!&+>0Q9[Q!sI&!u2&Lt!$A7-9M!%B#&Q!%HU1!s<'!ug%uQ!&'k6Np!&'[%Lw!ty,KO2SL!x/$yQLwO!%H|0LwQ!sB%zeQLz!$35G!&]r+!&'Q&7KO!2jv,!2j`'!2jL'I5!&^_<;c!s`69|!%>;+8D!s`2!&^jH!s+-:4!-X5-!s23!sO/2!sO;!0n`?I8f7Q!&,$9BWO!$re_!2dRD`Q!%K,1!#NEP!2^zH!%}I,!#PTC!u@:!$]sUIC!2iuV!'eL+:>O3!2im2IC!2@+&TO2O3Q6|!2imM!#UH_!2b^e3!$bMG!2g7[;q!%DNG!2cj,!$bzE!-ZN%|!wT$!w0+!$ACw!$A=`!2C]$8Q!2CT+Q1gQ!#au&!#:=%Lp!2bp5!2b+$!#;d'f9O2!&+R$!sm,!2bU&!2ai+H2!%BY&A1!%BY&A!0qf$:O!t&%f8Q1{f9!&,2$3!#Vw=!#W7T!+8xRp+03M!%V<1Pp!&+#%L{!%V<4MO2SL!1ws&jfR!3_h%!#@~&L{QL|O2SL}O2Q9MQ1IfR!#?M%~!ss%L}!sK%!tH%8dQ!s?&fRf5f8f9fSf{p!5hD&Np+03;!'HP+!#GI%!#H3'Q!#H31!#zN&F!s+$G!s+$H!s+$!#z`~!#z`8!2`<S!s+$!#zf&?@Q1?f0O2g0462f0O1O6i3b1!sF%bi3c3Rc!tC%!3/H&L2QL3!#zt'!#K[$!#zUTZ!#R32kO!#yC&!#Nb/H!&^`$KH!#R0-!#O6$!#O|2!#R06!7H\&M0!#R07FO2SM!#PK9!#Sf&K!#QJ%Kw!#QJ/KT!ss%SM2!#R,9}Q<y!#T9%!#R,'!#T97Q!#R,+M3!#R,>I!#R,$M!#Sm+!#R,@f!#R,3M5O2QLYO4SM6!#R,&<!#R,%1Q2]f7!#z^5!#^s8!#Tu:!uT3!tj$L_!xM,!#U;,!#Tl&!#Sb$SM7!#Se<!/IP?!+\%1!s>/!$=$1!#_T36MO1O1SM8!#\#'M9!#^n,M:O1!s$ASM;!#_9%M;O2O3SM<g047]g048I!$=#5M:!#^x2:~!#^x'1sQ!tM$!sF&12!2Z^$M=!#]|/!s/%!u%,!tU%>Q<=QM=QM!030$M?O4SM@!#_g%!vy'5e!$#r$9;SMA!w`$]QLWO3SMBQ2iQ2[!/T3,000SMC!wQ5!#_#1M<O2SM!1g'&!#_#&LSO2QMD!#_#2M<!#_#@!u#$O4O2SMEO!#_#,!s^$MEO3dg049!yy$!#^~1!}>;!zN82NfQp!$/0,!zW+!}e&!}>'!|4-!$4j$!|34!'][$!56c$;QMB!/H&%LSQ<BQM=Q1:QM?O3O3!s?,=VO3!/X:/1QMCg04;OQMBQLRQ2hQ2ZQ2O!x<$!,Ca&2h!'IU'2ZO2O9O4QMBQ5eQ5zQ5e!&dw$!w,$!xG%M5QM0O3f0O3!/\^%!sA+!#36:h!#360SMFO2SM!3a-9!$Ol%SMH!t3&!#8STG!#8S2n!#8S820QAx!sF+O2QK~O!$Pm6K!/VS%MIQ!#c-+!#8n?!$CW$MJO2SMK!#8q7IO2SML!yhDp!-Rl'<!$C8/GO2SMMQKX!$PU4l!sU%!z{%!#7y$!/Nf%!{/QT!ss+!{//pO!$OZ6KY!v@&NQK!$PB2Q2wO!$CNFm!si&OQM1!#=/$!#9|@i!yl3P!uo-!#eq%^!tC%!|y%?!|[%f1!#4@6p+034!7]\3i3d2KdpB113df1!{SHg!#;c2!y89!$4M%O3SMQ!/kl$!$<}%J!|s$!xN$!#I@$!5=o%!$6?'MKO2SMSO2SMT!5=x%0!4n&$MFQ=c!s+$dQMFQ!#cV$!#bJ-LjQ!#a}1LmQ!#aX'!$22'5!'>l036O2QG!0yf0!$2%18!'>l9H!#Il-p!$1{e!#[<7!#ZI'CG!s/&BSQ7LO3O3SMU!%qZ7!-F@';aO3SMV!s=39xO3SMW!s=38DO3SMX!/5>%!%r7J!#Yu0!%Mi'R!2tg-!';/,:w!s?21!sn@:4!sU2!s?+z!s?1O4SMY!$+mY7XQ7^O7SM!%;>C!'6g~!'6g+!//v-!t4:P!#];B!#U}?!&_u$Ks!$+}&!sS@KsQ!1p>0!#VEo?!#Us9gQ8Sf6O2SM[Q1gQ7eQ1hf5Q1uO2SM\O2Q7dQ;:Q!///'4!///&M]Q1jf5Q6PO2SM^!#io+1IQB!$NR,7!#6`2!/F,%M_!&MiP!%;-I!#U%'BQ1!4fm$!%op$>p!$,_&!'&>%!&&e$!#An$p!,d+&3!'ew$!'V|&=!w'$!$,x~!$,xCSM`!$+[$5eQ5fQMF!#7g&!0K5$Ma!#8F-MSQ!#8;,!#9N5j!wS1f0O2SMb!#8O1JQ=c!s+$dQM!0|4,J!172/J!$FA%Mc!%7VC6QJ!$FA&J!$FA4bO4QM!%8z,Jm!t50o!t5&d!t5DmQJo!t5'o!t54dO4QMd!#v,54O2SMe!'R_-M!6l[$!#v#:8O2SMf!sW0fO1SMg!'S8'!#u'i!#:LGMXQMU!&+r9!#:0'MW!#9c%!#9a<!#7{D!#7\D!#5yV6|Q!-{B/CM!$<|a@zQ6{!%'&c!/DIH@!$?$L!#9bfBk!tcABj!#98~!#989!#9-$1hf!4bB$M!0N,$f5!'6Y$gQ!3+0&!#gD$M]Q!#8z$BvQ1jQBu!#8S~03C!#8S'C!#8I'>p!'x@&!#8S&!#8N-+034!#8S~!#8SYh!#8S/PQ!#O|$i!5`i%!#=a&!#I]'1!#8$$j!5a1&!&UM$!ve%SMkQ1j!sI%!sX,!sG$SMl!sX$SMm!#Hq%MmQ1jf3f!#}|+5r!sa%f1n20!#Ll&12!s-%!#I/$Y!yF$[!y7'!8K4$Y!wa$[f0!#:55k!#>b2!'y93!$8e$Mof1O3SMpQ1jQMnQMo!xK%Nf=p+03L!#TA+C!x^$!sv$p!&BD&Ip!&/G&Gp!&BS&Ep!%`i&!sW$Bp!%/i&!y7$!yF,!t-$<!t-%f!-Y^$!'o,$9p!&/W&7Q2}p!49_Dp!4dq:O<SMq!%OY'35!%OY%lO1Q2wO4SMr!%?d$!/9&%fTO3SMsp!zt'!ta$!{0$0p!'ID%!&dr$m!w'&l!w',p!w:$2NfW!sQ$!s7%ig04=:SMtQ37!vn$2MO2SMuQ1gQ!ub%7O!7a,5p!4^^%!7N?4SMvQ!5wO&f=!,{S>LO!,{SEKO!,{S?<\O!,{15!2'y$!sL-`O!7;h<SMw!u#0!-C[53!zE$xO1SMy!to-!vf$JO!-Ca/O4SMz!sv0!-b022I!sX04SM{!sV0!/'M22H!sV3|!sV$of=!+9nTSM}Q1!6YF+p!12B$!&Xj%F!6[o%SM~!sK3E!sK+E!}l/SN!&<,$R!$d'%D!6LX$!sN&nO2O1O3SN1!sK0CQ1IQ3y!tJ&O3SN2!t:0!6J}$!s0$!6E|%SN3O2SN4O2SN5O2SN6O2SN7O2SN8O2SN9O2SN:O2SN;O2SN<O2SN=O2QMt!/pw$!3]\&!'NG+f=O3SN>Q!677/!s;%?!wT/!,,O4MO2QFF!wO$N@Q!6+a&f!6,I'SNA!sg/!,-K%SNB!xP,!,JT$SNCO2SNDO2SNEO2SNFO2SNGO2fOQMtQN>QNGf@!s1$?QNFf?!s1$@QNEfE!s1$AQNDf>!s1$BQNCfFfG!#]J&O4O4QMueQMt!}|-N!~>$9QMtQMvQN<p+025!s4$wQN;fH!s1$zQN:fI!s1${QN9fJ!s1$|QN8fK!s1$}QN7fD!s1$~QN!/N2'!#j:%1DfWQCEO3SNHeSNIQN!,,00Bx!|^&p!$jJ%N!+$v'fUQNJO3SNKeSNLQNK!$Bn5!xg$M!$Bn1NMO1SNN!#JR$NO!#JRBNMQN!+{~&NN!#JR3gO4SNPQNO!tM,M!2Jd/M!2J\%N!'J;CMfQM!-hT&Mg!t84iO4SNRQNQ!#Kg5!{9$SO1SNT!#K9+NSO1O2SNU!#Km;=O2SNVO1SNW!s]-!s7$XO2SNY!#`?2!|?$ZQ6GQLH!$>L%G\!#Bx0SN[!#`C2>!$kF3N!'IF&Jw!#8\,pSN]!%\Fb!&%i&N^!uH&I!$Db+I!,dI+L!&cW2N_Q9J!&_d'N`!$C\+!$@Q$!%\K+L!&cW&LtQ9M!$?u&O2!sz$!#:|&SNaQ9O!sC'SNb!vL&!$@H$gQIwQ1jQIvQIu!#FY+SNcQ9U!&[Q'Nd!sJ$u!$Ax-LxQL!+}-%Ly!%\80NeQ9[!$?x'Nf!t}'x!$AW1!$-<$Op!#lK%Ng!$-4+LO2SNhO!'Ff/NiQ9bQNgQNhO2SN!%]4&Nh!s}/L}QL{!sY,k!$AU&!$-e%NleSNmQNlQ!$p,o!$9-D!1rm'3s!1sq-Nn!#M]'Nn!#LeBSNo!}j$!$d6$hf0!6p/,8aQ1hf1!s8&!#KI-SNp!'Zr$dp!4Vh%B!&:Q&E!#K@%2c!s^&!%+'~!%+'vMtQN0QN5Q!#7W$!#6|$!#5[$!#4O-NTQ!#4&1NWQ!#3Z'NZQN[QN\Q!~RbN^QN_QN`QNaQNbQNcQNdQNeQNfQNiQNjQNkQ!z:~!z:AU!z2-q!z2,q!z2Er!z22!#A},!z7/!s=-!z<1s!1yv,7!z</D\!z<&!%0y/!zA~!zA|1QN4p+01U!s4$2QN3p+01Q!zT~!zT~!zT~!zT0!/Y'12!1Ho$!zd,t!zd,!&p~CSNu!zd-jf0!6gM+!2_3'!s8%!zZ1v!zZ%ep!6;}%!zZ+ER!'hY&!s^&!%[j~!%[jv4!s$9Q1gQ37f=Q38QM!7E5$!#S7@!6m9$p+!4hkMp!#V20O!8@TC!#Su<Q3L!tu'!#Sx?Q3O!sN2!7i&?MqO1SNw!-P>5Q3W!sD&x!sD8Y!sD&y!-Pb=!6OC,!#TF-!#T10Q3e!u$+!#T4-Q!#T1;Q3h!sX5!sV1!7Cm3!sV9!#SR0Q3q!uK&!-d4%N!7?F7N!#Cs%Ny!#8P2!#Be%w!6x|%Ny!#SH'!sD-x!#SC$QN!7?44!tK%!'%_%N{!78Y1!s$3eQ1EQMq!#_&$7!#NS$4efPQ78Q10QJ:Q1!$O8$0f!&`d$!#`m$SN|p!$Bf$SQ1;QMrO2g04=USN}!#]Y9!+p;%0QMeQ!sc%e!#LU$QMs!sc$?9SN~p!#]y/O6f<f;!#8F~!#8Fx!%|qX!#8I;!5g]F!#@FHKq!#8`%SO0O7!%}~O!#8[$JP!#@51If!4r=,S!#@?4!#kx$!$?I$Jp!$g8&@O!%~R'!#[8+3KO2!-%%+K!%ME%I!t,/3O!#@a~!#@ay!z}~!z}u!$i^Nq!+HR/!/T8$!$h[1!&[>?!3e;27Q!'l<$!$3u'BX!+GH'!0AY2!%9J1SO!&[X}`Q!'KR$S!5C@-!#z<U!0;[-7\QBfO3SO6!%XA3z!%XA$O7O3O3Q6!$e~&O6QBi!%8lK!'LEr!uN?O7!#|d/!$cF~!$cF'!zeDB!'z|$I!$bg$1OO2SO8Q!%Zu&O8!#se$f2O2SO!21?$!/vz+jQ1I!%:X-f6!#zCE!$b3a!#zU'O!$b,1Rp!'9'%O!/Ud5!uM$!/Ud2O:QO;O2SO<O2SO=QO<!s9%!t+&Kp!#uf&J!%}z&Op!7BW%3=O@p!#7@%jQO3p!$cQ$!#6q~!#6q~!#6q~!#6qkQ!#>pq!6#$E!1D+1O!'f\+O>!#>TRJP!#>I%!1>g%gQJQQ1h!1?l$!#>L=!zE,>!#>L0p!#}@&J!#>K'J!sr&!zF~!zF~!zF~!zFs!#WXT!25a,>v!#VWCO?Q!25d$1gQ!2Xq&1y!y=3SO@!y:%O!#4A$!#VH,1!2Xt-3N!y8+!5OP$!y8~!y8yp!3ZP'!#4b~!#4b~!#4bh!$LxE!5]=+|O3SOA!$M-GOA!+'@2O!&l|+OB!#5BHSOC!#5E+!#<T$2N!'%2%O!-t5%OD!4]M1!sJ$!'%B$O!7Me%OE!57+'!#5i2SOF!{X%Mfuf}!#M43Q2Nftp!#r#%O!7MO%OG!su&!{Z~!{Zwf]p+02@Od!s5$!s+$!tm%3!s8+013dQ!$^&%QQ=>!$Kk+R!wM$!s@%T!s@$!wj$!$\k%!$L^,Ma!s^0!$LK,Mb!s^2JQ!$;i,Mi!s^%!x_,!s=%j!s=%!&Qb&SOHQJP!sC'l!sC$SO!'id%QOI!$@c$3!xZ'g04@bSOJ!$;EC!01X%!tM&OH!y5$n!s+$oQMpQ1hQMoQMnO2Q!9P:%!4\M+33!+R>$mQ!4\J>!0;}%fVO!4\I&n!#\q,4Q2NfYp!$;F%4SOK!$d5$!4\C>!0[0&!+M`%4O2SOL!$jVWp!$gq1!-;}$!$jV7D!sF,O!&<`,K!3;S$!$jd7M1!$f_$OM!$i=+KO2SON!$hQ8D>!tL+O!$jY/OO2SOO!$gl8!u723!u72p!%+2%OPQMI!uL+MxO!&;~3K!1{Q$QMLQL\!tP'!$j]NZp!$9i%OQ!tS,<yQMO!$j`7L!2:k1!#K:$R!t,8fZ!v81!$jq:M!$nv%OS!s},LO2SOTQMN!$j~C!832,SO!7B{%!vF6l!u-2HO2SOVQK~!#Us&p+02EQ2[p+03:Q2]f@!$k$-SOW!|m$_i3e2I!}#$3e!xT$!9Y~~!9Y~g2lQ!9mQx!v/$!9jb$!9ju$!9hj$!9iq$!9i&$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#5D$I!s+$J!s+$!9m8$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$!xQ%X!s+$Y!#62/2Q1Up+02l!#63@!#59$fU!#63'm!#632Xp!/ep%4!#60E!#iZ$!zY%jO!74T'!#7p+!td&mQ!#7#$pQ2qQOLf0O6Q2nQ2rQOWf0!#G?%]pB012_pB013eQ10!9av~!9avub!9av2!{9~!{9~!{9~!{9R4Q1Tf1!1QP$n!{=A!031$fWO3QOUO4QOQ!z}H!0T$%!{+'!z}45Q1Tf!1j%%o!tPA!/ni$fXO3SOX!#lb%!$/<,SOY!|m%[p!%\M%OZO4SO[O!7BB5!u#=!/ow%4!u-&O2SO\!#D1%[f0Q5eQ2=Q5fQOYp!&Lk%!u?&!+m%$!u:>QOXQOY!5]B-!s8%O2SO]p!$zj%OZ!#wh&IQOY!#3@/!5dJ0!sT$5jQO]!5d83!+d5$!#xz+O!7>:0O[!7=k2SO^Q5m!u<0!tz%OZ!7B1,O^!v[D!09F%!v[$mO!7B10!wx&!$3w,SO_!w3%2SO`Q!7BA837f4!s]%!vv=!y5%!$S>$fZO3SOa!t;&!#sx/b!wA1aQObO2SOcp!&Vp%2Nf!wM'SOd!wM-b!wM?7!wM&c!wM57O!7BaT!tf&4QOd!z;%e!7B^P!/Yh&4!wP&O2SOf!z~&mf0Q=>Q!7BR'O`!#L/%h!w$%Ob!#KK&!s9&0QO!0Y-%!x0%Ob!t'%2!#M,%!sQ$OJQ!x6+!$KA%E!1Bc+\QE9O3SOgeQOg!$NW/EW!vB&!sb&SO!-1V+ZQOhO3SOieQOi!$NT5;O2SOj!$NT1OjO1SO!1BG%Ol!$MBBOjQO!/tj&O!1BG4lO4QOl!tJ,N!,iV/N!6%E%O!-1eCNVQN!/W'&N!6%E32nO4QO!-1b53>O2SO!/3'/O!6[0?3BO2SO!6[0/O!6[063@!%/X$JWQH!1T$0!$N11C!%/N9Ih!#;m,!,G<c!$J4%!$-j&!#n\+L|O2SOp!#nj+!#oJ$Qp!%9G%Oq!#oB+NO2SOrO2SOs!#q50Q9J!$J`&!$NL+L|!$NL0O!%ju&OrQ9MQOqQO!,+F$Os!%i:0!s@&!$NF%!s1%gQO=Q1jQO<QO!-ok1!#pk%!sD$;!%i:7PO2SO!%i:,Sp!#Pv&uQOtO2SO!%i:%O!%i:4!sI&!u:'t!$Na7Tp!#M]&!%h],QO2SOxO!%iV2OwQ!s<%!sw%x!%iV7Up!#QL&y!sw,RO2SOzO2QOyO!%iS0OyQOzO2SO{eQO{!#~pJ!&9z-!0y<+!5US%!&9z8!#}kD!#}$g!#|r-6z!t_%V!sB,Kr!#|d~!#|d>O0!#|:~!#|:Ph!#{}%K!z{$!#|0+Q!#;M&!#|-,hf5Q!19V$!#=>+|!#|1~!#|11T!#|11Wp!#ZS&}!#|14TO2SO~!#|12}QO~O2SP0O2QP0!s6%!t%&Kp!#nX&Nf5fSp!87x&!|T$B!#|-+!%`k&I!sQ$!#>r-!$F<~!$F<x!#D\&!#@s?!#C8$!#@9$fYO3QO_!#I2$\p!#`9%4O2QO\O3g04ABSP1Q2=!sm$!:='%!'DX$2:!t+&1Df0f0i3f1p!'F[%f!#d^$13f12!3qk$D!,bu'!s%&G!%Q$$DQ9r!s/+p!#SX$!s:$1ng04A_Q9sg04BESP2i3g2y'n0112n0003001013g!s'$SP!s^,QP2g04Bk!${g%P4QP2!s\;5!s\,9s!t:%CPQP4O1!sX;6i3h2x!tU%o!sE,h!s'$Q=>Q5pQ=>!sE/0000!uE%D!wE$;@!u^$!#E|$;Q1nO4!%J@0Q!,eD+n!sE$!vN&FC!s@0FBO4SP7g04DMSP8f1!-St$P9!w1,GnQ!s?$1s!0q+$SP!s@$Gnf!t3,g04E3SP;f1O1!t<$SP<!t6,P;QO1O1SP=Q1IQG\f!#h=$P>QP>i3i1rn0113i!v#,f!s'$i3j1q!x{3j13ii3k2b!v\%m!s[/113k!u],P7!u:19!u++!tj0=Q1{!tb-?QP?!t]9!tX7!t01:!s}+f1QP;!4]N$!s]7!u101!t/&ki3l1ai3m2a!uR$3l!sG,m!s'$f0!ss100013i!xO$D!#N}&!s4$sg04EP!zz'@O1SPAQ1LQ!s1%B!zU9!sk2PBQPA!sP9!zv9!:Gr/13f0!0y}$\QOeQOf!4[#$!#@#$d!#LH$3Q!~sG!:_P0!&7:%!vs3Y127!#3=<p!#Xv$!#7:$!wv&!#Sr-!vO%F1!vO'CO1g04FRSP!&8O$2!vO?!sp1PD!7K#&LQPC!~`;!v_J!#I+$\!#7/F;!~m$f[!#c9&3!6q],SPE!#7A$^p!$ue$O4O2!#Q<C!%$S%4p!#YC$!:LI%!x0%PE!sC%!x0+!s`&!x5,!s7%!x:0!s9/!x?/!s>&1!#v#%!xDG5e!sh+!#8H15QP3QP5QP6!#6[Qp+03=g04G3!s0$!#6_%5O1f]!%c-/000!wn_<!zJ$f\O3SPF!wq&4!#h+2_p!#S]$!wnH!xh%!wn%1!wn$!&Ns&!sM&PF!sM$!#J$%!s;&!t\%!-ee$f]!$=R$<!#|0%!sI0!-IJ$f^!#Hx$!tF%!:@@2p!4aw0p!4aGNO<SPGf!tN$!tv$AO!:@j67O2!#Tj%!,Le+3B!}d%HQ!,Lh%3!44D$!za%1kf:!}?$!:@p6PH!sL,;!}e%!'<g2!$Pz->O!%,4%3>!6KYB3!8_R93EO2SPI!%_D73!4ez&PJ!:@|+3`p+03!xx$!}m$]p+03\p+03!8_U+3GO2SPK!s6,?O2SPL!s6,FO2SPMp+03Zp+03Yp+03Xp!#GK&Vp!#Ou&Tp!#Qq&RQPJf7p!&$$&!#Fx$OO!x<$!#vT%M!:A4w!wU%!{v$!8fx,p!{o$!#Qz&2Nfdp!&ZR%PNp+036!$#`V!#~Q&QPLO2SPO!$#Y7H6p!&|L&!$#Y-O!&tz%PPO!'=1?!4^a'PQ!s;,VO2SP!#|S8QH:O!$#f8ZO2SPS!#|a8!$#f1>O2SPTO2SPU!#{m1XO2SP!'/E,O!2yg%PW!up1p!$<1$!#|g4O!vD%SP!'9v,!t8$!&xh,O!&P7%PZO4SP[!$$STe!tM+!$$P,!t,,T!t,&\O!'<w?!4d9'P]!s;,UO2SP^!tH343!$$gF!sk+!4h^'P_!s;,WO2SP`!tu-!2Ac$SPaO!$%&A3:!#h&0SPb!wA7!t8+N!tM+c!s;,SO2SPdQOS!$%7-P!}a&EQ2]fK!}a>12^pB012?!#7{8!#7vU!tM$O<!#7x$Ep+03@!#7x6!#9T%!,Qr$fe!+p?$!#8/2A!#8/$e!#8/'@!#8//!sj&!,N'$fhO3SPf!#8A<e!s^3!wI$AfiO3SPg!#8SD=!#8S'=!#8SC!4wO93D!%pn9!uO%O2SPh!#8P,!#8K7p+03ZQPMQPTQP!u9$!#7|Fp+03QQPh!#8%$!#7|$p+03!4vw$2W!yF&L!#8%~p!#Jx$!#8%-6!#8%-cp!&xF+5!$<{'P!''&$!z\7!4za<p!zp@!z\'!t`$D!z\8Pg!zN7E!zN%i!zN+D!zN7!&Q=$fl!'f2%Pj!zN9i!s^3!+lw$fm!'w<&!zK6A2Q1jf:!z>De!z>:HO2SP!2bC8!uB%O2SPl!zA-!wZ$bp+03ap!#?z0!s{,JO2QE<!s6,IO2SPmp!zu6p!zl;QPl!zX%!zl-!zX%[!zX&PQ!:c?~!:c?+!#:K;!s+$!$:9&!uc,!55]$Pn!#?&8_!sI&SPoO2SPpO2QPc!#>w-P_Q!#92-!sf/H4!#>O9[O!2T#9!#@X/!w2$O2SPqQP\O4QPU!tA']Q!#;O-M!'T|$O4SPr!#=HTfp!#?]$!#=H/!#AR$!#=7&PQQ!#A&44:!#<gFPd!#;6%sQPVQ!#@:2!#<?5;!#<?2!%B2$!#?r$!#;a$Q!yg&FQ2]fL!yg2!#;U&5!#3w8!#3rUp+02SO<SPu!#3z$Hp+03C!#3z8f!#3z6D!#3z$v!#3z'C!#3z6!,OA$fk!#3B%!#3w7!'DT&Pj!#;/<Q2Nfnp!#JX&!-Pp%Pw!#3wCd!#3w0!#KZ&!#3j2!4ZU%SPx!#3j,!#3e7p+03]QPm!z%,op!#L_$O2QPkp!#3_Ip+03TQPx!#3d$!#3_$p+03P!#3d$Z!x{&O!#3dv!#~o$H!/hr'feQH8O3SPyeQP!+d9,P!uP$9O2SPz!sR+cQPzO3SP{eQP{!$%u5DO2SP!6a=2P|O1SP!&l%%P!6a=CP|QP!&l%&P!&l%335O4QP!6a=5!y2$Q!+eM2Q0O1SQ!+eM%Q!+eMCQ0QQ!+24&Q1!tJ47O4QQ!6a:53GO2SQ3!$%Y-Q3!$&2?KO2SQ!407/Q4!$&26I!&2d1JO!#~d&Lx!$#x1!$&D1L!/M&?Nh!$Za/!$&Lc!#u;$!{N$PO2SQ5!#u3+U!~x%!tE$Q!1{x+!sF+VO2SQ!&UX/!ss%!|M$RO2SQ!7P9+3WO2SQ8O2SQ9!$&o4!s^%!}$$QO2SQ:Q!s~$!$&~'Q6!$&~0Q7!$&~%Q8Q9MQQ7QQ!-7r$Q9!$&~0!s@&!w@&Q!77]&!t~1!}i$SO2SQ;!t~,XO2SQ<O2SQ=O2SQ>Q1jQQ=QQ!7bF,Q9UQQ;!s9$!sD$<!$'X7YO2SQ?!t<,\p!#RI%Q@QQ?O2SQ!:Cx%QA!$'X3!sI&!ul'?!$'X7]!wr&SQ!6dF+3ZO2SQCO!$'X2QBQQ!-nF+Q!-nF$SQ!|d%!$'[,^!xN+!1'=+3[O2SQFO2QQE!sz+!$'[$QEQQ!}|$GeQQG!%'MN!-Ly1I!%'M>!$'X~!%y}&!$'B'!'Zm47\!%%R$QHO3O3SQI!$'^~!$'^1!u,@QH!+If/!%&8jBjQ7{Q!u]+!%}%o!$+~f!'^5$OO2SQJQO9O2Q1IQQJ!#CG'!7aP/!$,<-!{R%O|f5O3QG!;Oq&BuQ!&7g18!sf2!#=[J!$,`j]!$,`1`!#4F'K!$,`4]O2SQL!$,`1QKQQLO2SQMO2QQM!s6%!#3:'!#@k$!-AP$\p!9-]&^fPp+03K!-wR+!#DI$!#BX0!6NJ$!#GX4W!vR3!'a:~!'a:|H:QPb!#V2'H4Q1!&d}UP!&d}23AO2SQ!#_]&!#OD3h!sI+!'Ql$PX!#OA/sQPV!#MO8!wb2;!{V+!#OS4\!#OS;!#Q%%PS!#N-$PO!#N-/P!'st%!#O5Pgp!#ij-!#O5&c!#O5/!#Qh64X!#O5G!&S=$Q!#QI&>|Q!#Q&$!#NX$R!#H[%GQ2]fM!&dp4f1fL!&$D+!$/%&;O1Q34O4SQPQPpQ4:Q!&#>$Lp!1um%QQQ!%S,'FO!&#>9S!&#>8QRQ!%Nb'L!&#>>[O!&#>EZO!0{kG2!:FN6p!1~t%!s>7!:F`@SQS!u;0!&#R,QNO1SQT!tv-Wp!5O3%!&#E0QU!si0!&#E3X!%~m1QV!sV0!&#E3W!sV3W!sV$ofL!&#EUQXQ1!%~x0UO2SQY!%c$%U!&#H&QZ!sN3!3ah$!s0$!#5]-SQ!&8x$R!#K:$2S!&#H+!:F`+SQ\!sK0RQ!&#H'!2Wt$Q]!t:0VO!#ge%2V!&#H&Q^O2SQ_O2SQ`O2SQaO2SQbO2SQcO2SQdO2SQeO2SQfO2SQgO2SQh!&#H-LO!&#H2LO3SQiQ!&#H0!s;$j!wW/!&#H4\!&#H+QkQ!&#H'L!&#H'Ql!sg/!&#H&Qm!xS,!&#H%QnO2SQoO2SQpO2SQqO2SQrO2f^QMtQQiQQr!&#S$QjQQqfN!s1$kQQpfT!s1$lQQofM!s1$mQQnfUfV!#3%$!#3c%QQ!&#H,FO1QQ!x/$H!sX$RQQgp+02D!s4$SQQffW!s1$UQQefX!s1$VQQdfY!s1$WQQcfZ!s1$XQQbfS!s1$ZQQ!0Kg&J!,9E+fQJ|O3SQseSQtQQs!#Tn+QOp!-Xg%Q!'8''fdQQuO3SQveSQwQQ!-x[53EO2SQx!#SM2xO1SQy!#SM%!-wLCQxQQ!#VI&QyO!#SM26O4SQ{QQz!#Tt5GO2SQ!#V@2Q|O1SQ!#V@%Q!#V@CQ|QQ!#V@&Q!#V@48O4SR0QQ~!#Tw5HO2SR1O1SR2!#TI+R1O1O2SR3!#T};LO2SR4O1SR5!s]-!$4U$R6!#U'2JO2SR7Q6G!4]\+!#T>/000SR8!#U#2M!&#P3R9!sJ&Op!#8n,pSR:!#T}b!#SA%SR!,<U&Q!-]9&!#R]%Q>!t|1<Q9J!#S,&SR=!#Sz,8!#Sz1;!#Sz&<Q9M!#RW&O2QQ=!&#H,R>Q9O!sC'SR?!#T$&!-eW-Q!#RP$jQQAQQ?O!%~k+R@Q9U!#RS&SRA!sJ$?!#S\-QCQ8d!#Q|&SR!+\m%R!+\m1RCQ9[!sL,DQ!#R?'9M!#Qb&!#Rw,SREQ9b!#Q{'RF!uh'FQ!$WW6_p!#Wu%RG!#HM+\O2SRHO2QRG!s},I!#R}%RGQR!z^$JeSRKQRJQNoQ!%|y%!2CA$JO!%>e,Jr!#Iw%2!%|y~!%|y~tQQ[QQ`Q!#50$!#4_$!#3>$!}u/R2Q!}P2R5Q!}'+R7QR8QR9Q!{{bR;QR<QR=QR>QR?QR@QRAQRCQRDQREQRFQRIQ!w[&rQ!%z@%!2f/$F!w[/LB!$iK'!$SS~!$SS~!w`&\QQ_p+01d!s4$]QQ^p+01!ws~!wsyuQ!%wY%!%$^$!%H73np!+Ih%!$&C$3!%wc~!%wc~!%wc?LQ38QPGO1O!%wc,!#K\7Q2TQPu!%v}C!:aF?!t7&!#K_?Q3O!sN2!%v}?PGO1SR!:rp:!sD%!:rp:!sD%!:rpI!#Kq-!#Ki0Q3e!u$+!%v}8L!%v}5!sX4!sV1!%v}3!sV9!#K20Q3q!uK&!&=j%RO!%v}6R!%PH$QR!:qy9R!:qy&R!:qy6R!:qy&RO!%v}3!tK%!5IJ%RP!%v}FPGfLp!$GS,ef_!%v&%!#BB'DO2!%v4$35!s;%QQPO2Q!%vl'!#T%2!%vl'!#Cc'C!sh+4!$7U/!-cD$fcO3O2Q!%w#$!s9-6fKfJ!#5,~!#5,uOCQ!%Md&\!+b_'MO!%Mj5p!:Cl%3[O2SR!#Eg%RQ!%Mm~!%Mm|O;QPtf0O!sY$!%8b%!$Ut$f0f2!,az%]i3n4Hdz!/-#$n!sK,=!&11$J!sN'f0O!#hk$!s08!s+$_!s+'!%9s+i3o2k'!s2$of0!$Xy$3[010201!,-M$+03Nf]!#9_$!%Ob<!$_3%!s^$01!tF'!sV&mOB!'{s%L_O2!uh,OBi3p3sfE!sR$pQ1IQKx!/+}$!sJ-!sC%i3q5ZERO'!s5$qi3r4REL!s4%ri3s2m!t@%si3t2S!,y|$ti3u2W!xf$3ui3v2MU!s2$vi3w5Hl_st!s5$wi3x5Ha!s5'xi3y5Hn!s5'yi3z2W!'M6$zi3{4FRhi!s4${i3|3GO!t:%|i3}3SSP!s3$}i3~3FRs!s3$~i402E!v^$40i412E!uI$41i422B!t#$4!v|%!zT$3x!tE&432M!{2$43i444BIG!ud$44!8bF$3p!v9+453S!/'F$4!zC$2o!sA'!w=&9:O2g04HXQ!7_2%!#P}%8dQ99!#IF'!3_S%RRO!#T/&1QRRO3SRSeSRTQRS!+@E5OO2SRU!#R`1RUO1SR!19P%RW!#R`BRUQR!19P&R!19P4@O4SRXQRW!tM,>I!t@/>K!t8&!8/;C>IQ>!us'>K!t84BO4SRZQRY!#Sr+@RO1SR[!#40%@SO2SR\!#S`:2VO2SR]O1SR^!#S`,]!#S`$_!#S`12TO2SR`Q6GQQY!#PB%D!,d]2Ra!#S`12W!#S`4!96_0Di!$%d0SRc!#Shb!5Xg&Rd!t2&9oO2QBCQ;~!t|1eQ9J!5XG'RfQ3<Q?8!#SU':Z!#SU%;|Q9M!5/[&O2Q;}!#SU-gQ9O!5/x'RhQD1Q1gQ:WQ1jQ:VQ:!5B@,SRiQ9U!7;u'Rj!sJ$T!#SE-?;Q8dQ!4DZ%SR!:ee%Rk!#SE1lQ9[!sL,mQ@!52E&@!7^p/RnQ9b!4Du'Ro!sK'\!#S=-@dQ@b!sY,p!#Rq%!3`$%SRqeSRrQRqQ!%l/WID!#zj'ID!#z6BQ1DQ7:Q!&CN,!'vV112tf0Q@ifh!#Jk3Q@!0|`%@f!s\&!#<P~!#<PnWQ!#4^$!#3=$!~1/R[Q!}v2R^Q!}Q+R`QRaQRbQ!|AbRdQReQRfQRgQRhQRiQRjQRlQRmQRnQRoQRpQ!xp%O?Q!%pJ%!0L[$VO2S!#9/$!%pM52!-99'2g!%pM~!%pMu!%$b%lp!53s,p!84%&F!wu~!wup!$'0-!$'6>1!5f@;CIf2QK8O4f1Q!5dd~Q:<Q!-YG1!5`T~!5`T6Q>sf0QA7!zp&dQ!8|M,h!$'m'@i!$'^'@j!$'Q$AnQAm!3m^$!{~+bp!&_h&cp+02ef5fgf!|@%p!$Ii&Xp+02Y!5]-4!s]$!/_9$!sq+c!|K~!|Kv2O6!4r>OY!$#|/!4vc+|p!#Cn&O2!5#tG!5#U;O3eQ?Dg04JJQ?BO1O6Q?EQ8{p!5>n%!#7$~!#7$o!&%{b!&Z`_!5]-Q!&&f$!#=`&!5\Y4Q!#91-F[!{W&g!5\?~!5\?p!s+$WO3O6!#LL+62!4E+$46i473R!s3&7Q5jQ>;p!&~w$!#P?4!sf,82RD!sY$!t>$2_i492!vF%49i4:2Rc!s2$!tP$!#S&-4:i4;2Ec!s2$;!%,[%21110000101!<P|&!t6$li4<3Rq!uC$4<i4=3Rq!#OZ$=i4>3Rq!v;$4>!ss$=!s+$>!syA2]i4?4Rmsk!s`$?i4@2Rp!s2$@i4A2Rv!s2$A!s+,!u3'i4B3Rf!x2$4Bi4C3Rs!s^%!#7c$}!s+$|!tL'00!tL50!#W6%3t!tr+!sL?{!sr+1!sL>u!sLHv!sLG43!sL=!$Xo;1m!$Xo05^Q!:E8$l!:G#'kp!:97;5\Q5BQ5[p!:FYIp!4xr-!$9b/1!5+@%p!:WE5!:Oz'm!:NN8!:Oz,X!#7:$1n!#7:/i4D3H!9<q$4Di4E4Hpfx!s4$E!x9Ci4F4Hplz!sT$F!wMCi4G3Hpl!sS$G!sSEH4Hpre!sT$H!xvHz!xvH2!|R?!sL+1!sLH0!sLG3~!sLCi4I3HFt!sy$I!sSEJ3FRM!sS$J!vdEK2FI!sR$K!sRB!$dq$li4L2!tY&Li4M3!xz'Mi4N3!xY'Ni4O2!x8&Oi4P6prefi!sO%Pi4Q2!ye&Qi4R4jk37!s4$Ri4S4jk!/ii$4Si4T3jk3!s3$Ti4U3jk8!s3$Ui4V4jk4!tf$4Vi4W3pad!s3$W!<Mp<i4X5K_padi4Y6K_jk40i4Z5K_jk8i4[!s/$3i4\!sB$12i4]!s0$37i4^4K_p1i4_8K_!u@%i4`4K_pli4a5K_plzi4b5K_pfxi4c4K_Ftn0112Y0101<114X14Y14Z14[14\14]14^14_14`14a14b14cf>f!7Jb&!w0%!#e'$`!s+$!9p1$!:&H$!<_F$!ue$2!<bp$f!s+$g!s+$!<_<$i!s+$j!s+$!<_[$!<^3~!<^3~!<^3IpB013!v+%Zf0O4!s0%o").
Qed.


  Definition DNH (k : nat) : Prop :=
    forall m (x1 x5 x6 x7 x15 x16 x17 x21 x23 x24 x25 x26 x28 x29 x30 x31 : word) fc K
      (ws : list word) (big big' : list Z) (need e2 lo a z zm a' z' e2' : Z),
    midv K m fc e2 ->
    u32arr psegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    length big = 128%nat -> (forall i, (lo <= i < zm)%Z -> znth big i = wval ws i) ->
    (forall i, (zm <= i)%Z -> znth big i = 0%Z) ->
    (-1102 <= e2 < 0)%Z -> (0 <= lo <= a)%Z -> (lo <= 0)%Z -> (z <= zm <= 128)%Z -> (0 < zm)%Z -> need = (1 + (K_p1 K + 45) / 9)%Z ->
    dn_good (K_p1 K) t 0 (big, a, z, e2) ->
    fmt_fp_dn k (K_p1 K) t 0 (big, a, z, e2) = Some (big', a', z', e2') ->
    prov_G (K_p1 K) 0 (big', a', z', e2') ->
    ffp_G o0 w fl t (K_p1 K) (K_prefix K) (K_pl K) big' a' 0 z' = Some (o1, ret) ->
    evt psegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) (Z_to_bv 64 (-1)) (Z_to_bv 64 1000000000)
               (Z_to_bv 64 need) (Z_to_bv 64 102) (Z_to_bv 64 (4 * need)) x15 x16 x17
               (Z_to_bv 64 (K_p1 K)) (Z_to_bv 64 e2) (Z_to_bv 64 (Z.lor t 32)) x21 SPv
               x23 x24 x25 x26 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) x28 x29 x30 x31)
          (K_Ft K) (Z_to_bv 64 0x286b8) fc None m (seg_rom psegs)).

  Lemma L_dn : forall k, DNH k.
  Proof using AB AF GLO Ht Hta J256 L_0bc SPHI SPLO.
    induction k as [|k IH]; unfold DNH; intros until e2'; intros MV BIG LW LB REL ZERO He2 Ha Hlo0 Hzm Hzm0 Hneed DOK HDn PG HG; [discriminate HDn|].
    destruct K as [pad jk40 jk8 jk3 jk12 jk37 p1 prefix pl plz pfx Ft]. cbn [K_p1 K_prefix K_pl K_Ft] in Hneed, DOK, HDn, PG, HG.
    dest_midv2 MV. prune. pose proof (zr_word sp : (0 <= bv_unsigned sp < 2^64)%Z) as Rsp.
    assert (Rfw : (0 <= Fp < 2^64)%Z) by apply (zr_word fw).
    destruct (dn_good_now _ _ _ _ _ _ _ DOK ltac:(lia)) as [Daz Dnz].
    rewrite fmt_fp_dn_step in HDn. rewrite (proj2 (Z.ltb_lt e2 0)) in HDn by lia.
    destruct (fmt_fp_dn_body p1 t 0 (big, a, z, e2)) as [s1|] eqn:HB; [|discriminate HDn].
    pose proof (dn_good_next _ _ _ _ _ _ _ _ DOK ltac:(lia) HB) as DOK'.
    destruct (fmt_fp_dn_body_some _ _ _ _ _ _ _ _ HB) as (bigI & dI & cI & HI & Es1). clear HB. subst s1.
    assert (Rneed : (1 <= need < 2^31)%Z) by (rewrite Hneed; mlia).
    replace (1 + u32 (p1 + LDBL_MANT_DIG / 3 + 8) / 9)%Z with need in HDn, DOK'
      by (rewrite Hneed; unfold u32, LDBL_MANT_DIG; change (113 / 3)%Z with 37%Z; rewrite Z.mod_small by lia; lia).
    set (sh := Z.min 9 (- e2)) in *. assert (Hsh : (1 <= sh <= 9)%Z) by (subst sh; lia).
    pose proof (fmt_fp_dn_inner_res _ _ _ _ _ _ _ _ _ HI ltac:(lia)) as (-> & LBI & _ & SAME). rewrite LB in LBI.
    assert (Ra1 : (a <= dn_a1 bigI a <= z /\ dn_a1 bigI a <= a + 1)%Z).
    { unfold dn_a1. destruct (Z.eqb_spec (znth bigI a) 0) as [E|E]; [|lia]. split; [|lia].
      destruct (Z.eq_dec a z) as [Eaz|]; [|lia]. exfalso. rewrite SAME in E by lia. subst z. exact (Dnz eq_refl E). }
    assert (Rz1 : (z <= snd (dn_bz bigI z cI) <= z + 1)%Z) by (unfold dn_bz; destruct (negb (cI =? 0)); cbn [snd]; lia).
    assert (LB1 : length (fst (dn_bz bigI z cI)) = 128%nat) by (unfold dn_bz; destruct (negb (cI =? 0)); cbn [fst]; rewrite ?zupd_length; exact LBI).

    assert (J268 : forall m1 ws1 (x5' x6' x7' x16' x28' : word) zm1,
      midv (MidK pad jk40 jk8 jk3 jk12 jk37 p1 prefix pl plz pfx Ft) m1 fc e2 ->
      u32arr psegs m1 (bv_unsigned sp + -1056) ws1 -> length ws1 = 128%nat ->
      (forall i, (lo <= i < zm1)%Z -> znth (fst (dn_bz bigI z cI)) i = wval ws1 i) ->
      (forall i, (zm1 <= i)%Z -> znth (fst (dn_bz bigI z cI)) i = 0%Z) ->
      (snd (dn_bz bigI z cI) <= zm1 <= 128)%Z -> (0 < zm1)%Z ->
      evt psegs POST
        (MS (mkR x1 SPv gp tp x5' x6' x7' sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) (Z_to_bv 64 (-1)) (Z_to_bv 64 1000000000)
                 (Z_to_bv 64 need) (Z_to_bv 64 102) (Z_to_bv 64 (4 * need)) (Z_to_bv 64 sh) x16' (Z_to_bv 64 (4 * (dn_a1 bigI a - a)))
                 (Z_to_bv 64 p1) (Z_to_bv 64 e2) (Z_to_bv 64 (Z.lor t 32)) x21 SPv
                 x23 x24 x25 x26 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * snd (dn_bz bigI z cI))) x28' x29 x30 x31)
            Ft (Z_to_bv 64 0x2872c) fc None m1 (seg_rom psegs))).
    { intros m1 ws1 x5' x6' x7' x16' x28' zm1 MV1 BIG1 LW1 REL1 ZERO1 Hzm1 Hzm2.
      clear MI MU WM FRhi ST GOT SSP FRs E2 EB BF WF BIG REL ZERO. dest_midv2 MV1.
      set (a1 := dn_a1 bigI a) in *. set (z1 := snd (dn_bz bigI z cI)) in *. set (big1 := fst (dn_bz bigI z cI)) in *.
      zs. replace (bv_unsigned sp + -1056 + 4 * a + 4 * (a1 - a))%Z with (bv_unsigned sp + -1056 + 4 * a1)%Z by lia.

      assert (J1e4 : forall (x16'' x17'' : word) zf, zf = dn_zf t 0 need a1 z1 ->
        evt psegs POST
          (MS (mkR x1 SPv gp tp x5' x6' x7' sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a1)) (Z_to_bv 64 (-1)) (Z_to_bv 64 1000000000)
                   (Z_to_bv 64 need) (Z_to_bv 64 102) (Z_to_bv 64 (4 * need)) (Z_to_bv 64 sh) x16'' x17''
                   (Z_to_bv 64 p1) (Z_to_bv 64 e2) (Z_to_bv 64 (Z.lor t 32)) x21 SPv
                   x23 x24 x25 x26 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * zf)) x28' x29 x30 x31)
              Ft (Z_to_bv 64 0x286a8) fc None m1 (seg_rom psegs))).
      { intros x16'' x17'' zf Hzf.
        assert (Rzf : (0 <= zf <= z1)%Z).
        { rewrite Hzf. unfold dn_zf, CHR_f. destruct (Z.lor t 32 =? 102); [destruct (Z.ltb_spec0 need (z1 - 0))|destruct (Z.ltb_spec0 need (z1 - a1))]; lia. }
        rewrite <- Hzf in HDn, DOK'.
        zs. rewrite sx32_lit by lia. zs.
        replace (Z_to_bv 64 (bv_swrap 32 (Z.land e2 18446744073709551615 + sh))) with (Z_to_bv 64 (e2 + sh))
          by (f_equal; rewrite land_W64, swrap32_eq; mlia).
        zs. zs. if_cases Kend; zify_cond Kend; rewrite land_W64 in Kend.
        -
          assert (Ez : (e2 + sh = 0)%Z).
          { destruct (Z.eq_dec (e2 + sh) 0) as [|Hne]; [assumption|]. exfalso.
            replace ((e2 + sh) mod 2^64)%Z with (e2 + sh + 2^64)%Z in Kend by (apply Z.mod_unique with (q := (-1)%Z); subst sh; lia). subst sh; lia. }
          rewrite Ez in *. destruct k as [|k']; [discriminate HDn|].
          rewrite fmt_fp_dn_step in HDn. cbn [Z.ltb] in HDn. injection HDn as <- <- <- <-.
          eapply L_0bc with (K := MidK pad jk40 jk8 jk3 jk12 jk37 p1 prefix pl plz pfx Ft) (zm := zm1) (r := 0%Z) (lo := lo);
            [ mk_midv | exact BIG1 | exact LW1 | exact LB1 | exact REL1 | exact ZERO1 | dlia | dlia | dlia | dlia | dlia | dlia | left; reflexivity | dlia | exact PG | exact HG ].
        -
          assert (Hlt : (e2 + sh < 0)%Z).
          { destruct (Z.lt_ge_cases (e2 + sh) 0) as [|Hge]; [assumption|]. exfalso. rewrite Z.mod_small in Kend by (subst sh; lia). subst sh; lia. }
          eapply IH with (K := MidK pad jk40 jk8 jk3 jk12 jk37 p1 prefix pl plz pfx Ft) (zm := zm1) (lo := lo);
            [ mk_midv | exact BIG1 | exact LW1 | exact LB1 | exact REL1 | exact ZERO1 | subst sh; dlia | dlia | dlia | dlia | dlia | exact Hneed | exact DOK' | exact HDn | exact PG | exact HG ]. }

      assert (J278 : forall (x17' : word) b bp, b = (if Z.lor t 32 =? 102 then 0 else a1)%Z -> bp = (bv_unsigned sp + -1056 + 4 * b)%Z ->
        evt psegs POST
          (MS (mkR x1 SPv gp tp x5' x6' x7' sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a1)) (Z_to_bv 64 (-1)) (Z_to_bv 64 1000000000)
                   (Z_to_bv 64 need) (Z_to_bv 64 102) (Z_to_bv 64 (4 * need)) (Z_to_bv 64 sh) (Z_to_bv 64 bp) x17'
                   (Z_to_bv 64 p1) (Z_to_bv 64 e2) (Z_to_bv 64 (Z.lor t 32)) x21 SPv
                   x23 x24 x25 x26 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z1)) x28' x29 x30 x31)
              Ft (Z_to_bv 64 0x2873c) fc None m1 (seg_rom psegs))).
      { intros x17' b bp Hb Hbp. assert (Rb : (0 <= b <= a1)%Z) by (rewrite Hb; destruct (Z.lor t 32 =? 102); lia). subst bp.
        zs. replace (bv_unsigned sp + -1056 + 4 * z1 - (bv_unsigned sp + -1056 + 4 * b))%Z with ((z1 - b) * 2^2)%Z by lia.
        zs. rewrite signed_of_Z by lia. rewrite (Z.shiftr_div_pow2 _ 2) by lia. change (2^2)%Z with 4%Z. rewrite Z.div_mul by lia.
        zs. if_cases Kcap; zify_cond Kcap; rewrite !signed_of_Z in Kcap by lia.
        -
          eapply (J1e4 _ _ z1). unfold dn_zf, CHR_f. rewrite <- Hb. rewrite (proj2 (Z.ltb_ge need (z1 - b))) by lia. reflexivity.
        -
          zs. replace (bv_unsigned sp + -1056 + 4 * b + 4 * need)%Z with (bv_unsigned sp + -1056 + 4 * (b + need))%Z by lia.
          zs. eapply (J1e4 _ _ (b + need)%Z). unfold dn_zf, CHR_f. rewrite <- Hb. rewrite (proj2 (Z.ltb_lt need (z1 - b))) by lia. reflexivity. }
      zs. zs. if_cases Kf; zify_cond Kf.
      - eapply (J278 _ 0%Z); [ rewrite Kf; reflexivity | dlia ].
      - zs. eapply (J278 _ a1); [ destruct (Z.eqb_spec (Z.lor t 32) 102); [exfalso; lia | reflexivity] | reflexivity ]. }

    zs. replace (Z_to_bv 64 (bv_swrap 32 (0 - Z.land e2 18446744073709551615))) with (Z_to_bv 64 (- e2)) by (f_equal; rewrite land_W64, swrap32_eq; mlia).
    assert (J204 : evt psegs POST
        (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) (Z_to_bv 64 (-1)) (Z_to_bv 64 1000000000)
                 (Z_to_bv 64 need) (Z_to_bv 64 102) (Z_to_bv 64 (4 * need)) (Z_to_bv 64 sh) (Z_to_bv 64 9) x17
                 (Z_to_bv 64 p1) (Z_to_bv 64 e2) (Z_to_bv 64 (Z.lor t 32)) x21 SPv
                 x23 x24 x25 x26 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x286c8) fc None m (seg_rom psegs))).
    { zs. if_cases Kaz; zify_cond Kaz.
      -
        assert (Eaz : a = z) by lia.
        unfold BIG_FUEL in HI. rewrite fmt_fp_dn_inner_step in HI. rewrite (proj2 (Z.ltb_ge a z)) in HI by lia.
        injection HI as <- Eza <-.
        assert (Hnz : znth big a <> 0%Z) by (apply Dnz; exact Eaz).
        assert (Hazm : (a < zm)%Z) by (destruct (Z.lt_ge_cases a zm) as [|Hge]; [assumption|]; exfalso; apply Hnz; apply ZERO; lia).
        pose proof (u32arr_read psegs _ _ _ a _ _ BIG (nth_error_wnth ws a ltac:(lia) ltac:(lia)) ltac:(lia) eq_refl) as RD.
        zs. zs. zs.
        rewrite (seqz4_eq ws a (znth big a)) by (symmetry; apply REL; lia).
        replace (if znth big a =? 0 then 4 else 0)%Z with (4 * (dn_a1 big a - a))%Z by (unfold dn_a1; destruct (znth big a =? 0); lia).
        eapply J268 with (zm1 := zm); [ mk_midv | exact BIG | exact LW | | | cbn [dn_bz Z.eqb negb snd]; dlia | dlia ].
        + intros i Hi. cbn [dn_bz Z.eqb negb fst]. apply REL. lia.
        + intros i Hi. cbn [dn_bz Z.eqb negb fst]. apply ZERO. lia.
      -
        zs. zs. zs. zs. zs.
        rewrite ?(land_W64_small sh) by lia. rewrite ?(Z.mod_small sh 32) by lia. rewrite dn_mask_eq, dn_q9_eq by lia.
        eapply (L_dnin BIG_FUEL) with (lo := lo) (zm := zm) (K := MidK pad jk40 jk8 jk3 jk12 jk37 p1 prefix pl plz pfx Ft) (big' := bigI) (c' := cI);
          [ mk_midv | exact BIG | exact LW | exact LB | exact REL | exact ZERO | dlia | dlia | dlia | dlia | reflexivity | reflexivity | dlia | exact HI | ].
        intros m' ws' x7' x28' MV' BIG' LW' LBI' REL' ZERO' RcI.
        clear MI MU WM FRhi ST GOT SSP FRs E2 EB BF WF. dest_midv2 MV'.
        pose proof (u32arr_read psegs _ _ _ a _ _ BIG' (nth_error_wnth ws' a ltac:(lia) ltac:(lia)) ltac:(lia) eq_refl) as RD.
        zs. zs. zs.
        rewrite (seqz4_eq ws' a (znth bigI a)) by (symmetry; apply REL'; lia).
        replace (if znth bigI a =? 0 then 4 else 0)%Z with (4 * (dn_a1 bigI a - a))%Z by (unfold dn_a1; destruct (znth bigI a =? 0); lia).
        zs. if_cases Kc; zify_cond Kc.
        +
          subst cI.
          eapply J268 with (zm1 := zm); [ mk_midv | exact BIG' | exact LW' | | | cbn [dn_bz Z.eqb negb snd]; dlia | dlia ].
          * intros i Hi. cbn [dn_bz Z.eqb negb fst]. apply REL'. lia.
          * intros i Hi. cbn [dn_bz Z.eqb negb fst]. apply ZERO'. lia.
        +
          zs.
          pose proof (u32arr_store_ok psegs _ _ _ z _ BIG' ltac:(lia) eq_refl) as SOK.
          zs.
          pose proof (u32arr_write psegs _ _ _ z (Z_to_bv 64 cI) BIG' ltac:(lia)) as BIG2. clear BIG'.
          store_done.
          zs. zs.
          assert (Ebz : dn_bz bigI z cI = (zupd bigI z cI, (z + 1)%Z)) by (unfold dn_bz; rewrite (proj2 (Z.eqb_neq cI 0) Kc); reflexivity).
          replace (bv_unsigned sp + -1056 + 4 * z + 4)%Z with (bv_unsigned sp + -1056 + 4 * snd (dn_bz bigI z cI))%Z by (rewrite Ebz; cbn [snd]; lia).
          eapply J268 with (zm1 := Z.max zm (z + 1)); [ mk_midv | exact BIG2 | rewrite upd_length; exact LW' | | | rewrite Ebz; cbn [snd]; dlia | dlia ].
          * intros i Hi. rewrite Ebz. cbn [fst]. destruct (Z.eq_dec i z) as [->|Hne].
            -- rewrite znth_zupd_eq by (unfold zlength; lia). rewrite wval_upd_same by lia. rewrite unsigned_lit by lia. symmetry. apply Z.mod_small. lia.
            -- rewrite znth_zupd_neq by lia. rewrite wval_upd_other by lia. apply REL'. lia.
          * intros i Hi. rewrite Ebz. cbn [fst]. rewrite znth_zupd_neq by lia. apply ZERO'. lia. }

    zs. zs. if_cases K9; zify_cond K9.
    - replace (Z_to_bv 64 (- e2)) with (Z_to_bv 64 sh) by (f_equal; subst sh; lia). exact J204.
    - zs. replace (Z_to_bv 64 9) with (Z_to_bv 64 sh) at 1 by (f_equal; subst sh; lia). exact J204.
  Qed.


  Lemma L_0b8 : forall m (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x24 x25 x26 x28 x29 x30 x31 : word) fc K
      (ws : list word) (big : list Z) (e2 a r z zm : Z),
    midv K m fc e2 ->
    u32arr psegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    length big = 128%nat -> (forall i, (a <= i < zm)%Z -> znth big i = wval ws i) ->
    (-1102 <= e2 <= 0)%Z -> (0 <= a <= z)%Z -> (z <= zm <= 128)%Z -> (r < zm)%Z -> (r = 0 \/ r = 122)%Z -> (a <= r)%Z ->
    prov_F (K_p1 K) r (big, a, z, e2) ->
    ffp_F o0 w fl t (K_p1 K) (K_prefix K) (K_pl K) big a r z e2 = Some (o1, ret) ->
    evt psegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 (K_p1 K)) (Z_to_bv 64 e2) (Z_to_bv 64 (Z.lor t 32)) x21 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * r))
               (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) x24 x25 x26 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) x28 x29 x30 x31)
          (K_Ft K) (Z_to_bv 64 0x2857c) fc None m (seg_rom psegs)).
  Proof using AB AF DNB0 GLO Ht Hta J256 L_0bc SPHI SPLO.
    intros until zm; intros MV BIG LW LB REL He2 Haz Hz Hrzm Hr Har PF HF.
    destruct K as [pad jk40 jk8 jk3 jk12 jk37 p1 prefix pl plz pfx Ft]. cbn [K_p1 K_prefix K_pl] in PF, HF.
    pose proof (DNB _ _ _ PF) as DOK.
    dest_midv2 MV. prune. pose proof (zr_word sp : (0 <= bv_unsigned sp < 2^64)%Z) as Rsp.
    assert (Rfw : (0 <= Fp < 2^64)%Z) by apply (zr_word fw).
    unfold ffp_F in HF.
    destruct (fmt_fp_dn DN_FUEL p1 t r (big, a, z, e2)) as [[[[big' a'] z'] e2']|] eqn:HDn; [|discriminate HF].
    assert (PG : prov_G p1 r (big', a', z', e2')) by (exists (big, a, z, e2); split; [exact PF | exact HDn]).
    zs. if_cases Ke; zify_cond Ke; rewrite land_W64 in Ke.
    -
      assert (He : (e2 < 0)%Z).
      { destruct (Z.lt_ge_cases e2 0) as [|Hge]; [assumption|]. exfalso. rewrite Z.mod_small in Ke by lia. lia. }
      clear Ke.
      assert (Hr0 : r = 0%Z /\ a = r).
      { destruct PF as (b0 & z0 & e20 & PE0 & HU0). destruct PE0 as (yq & yq' & _ & Hr0 & _).
        destruct (Z.ltb_spec0 e20 0).
        - split; [exact Hr0|]. unfold UP_FUEL in HU0. rewrite fmt_fp_up_step in HU0.
          rewrite (proj2 (Z.ltb_ge 0 e20)) in HU0 by lia. injection HU0 as _ <- _ _. reflexivity.
        - exfalso. pose proof (fmt_fp_up_nonneg _ _ _ _ _ _ _ _ _ HU0 ltac:(lia)). lia. }
      destruct Hr0 as [Hr0 Ear].
      assert (ZF : zero_from big z).
      { destruct PF as (b0 & z0 & e20 & PE0 & HU0). destruct PE0 as (yq & yq' & _ & _ & HDG0).
        eapply fmt_fp_up_zero; [exact HU0|]. eapply fmt_fp_dig_zero; [exact HDG0 | lia | apply zero_from_zrepeat; lia]. }
      subst r.
      zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
      rewrite need_magic by lia.
      set (need := ((p1 + 45) / 9 + 1)%Z).
      assert (Rneed : (1 <= need < 2^31)%Z) by (subst need; mlia).
      rewrite (land_W64_small need) by lia. rewrite (Z.shiftl_mul_pow2 need 2) by lia.
      replace (need * 2^2)%Z with (4 * need)%Z by lia.
      replace (bv_unsigned sp + -1056 + 4 * 0)%Z with (bv_unsigned sp + -1056)%Z by lia.
      eapply (L_dn DN_FUEL) with (K := MidK pad jk40 jk8 jk3 jk12 jk37 p1 prefix pl plz pfx Ft) (zm := zm) (lo := a);
        [ mk_midv | exact BIG | exact LW | exact LB | exact REL | | dlia | dlia | dlia | dlia | dlia | subst need; cbn [K_p1]; lia
        | exact DOK | exact HDn | exact PG | exact HF ].
      intros i Hi. apply ZF. lia.
    -
      assert (He : (e2 = 0)%Z).
      { destruct (Z.eq_dec e2 0) as [|Hne]; [assumption|]. exfalso.
        replace (e2 mod 2^64)%Z with (e2 + 2^64)%Z in Ke by (apply Z.mod_unique with (q := (-1)%Z); lia). lia. }
      clear Ke. subst e2.
      unfold DN_FUEL in HDn. rewrite fmt_fp_dn_step in HDn. cbn [Z.ltb] in HDn. injection HDn as <- <- <- <-.
      assert (ZF : zero_from big z).
      { destruct PF as (b0 & z0 & e20 & PE0 & HU0). destruct PE0 as (yq & yq' & _ & _ & HDG0).
        eapply fmt_fp_up_zero; [exact HU0|]. eapply fmt_fp_dig_zero; [exact HDG0 | destruct (e20 <? 0); lia | apply zero_from_zrepeat; destruct (e20 <? 0); lia]. }
      eapply L_0bc with (K := MidK pad jk40 jk8 jk3 jk12 jk37 p1 prefix pl plz pfx Ft) (zm := zm) (r := r) (lo := a);
        [ mk_midv | exact BIG | exact LW | exact LB | exact REL | intros i Hi; apply ZF; lia | dlia | dlia | dlia | dlia | dlia | dlia | exact Hr | reflexivity | exact PG | exact HF ].
  Qed.

End FmtFp.
