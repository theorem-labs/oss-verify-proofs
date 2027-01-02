(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/P/F_fmt_fp_tf1.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 3 of its 599 lines of code are new or changed and 6 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/GzFP/P/F_fmt_fp_tf1.v of this fuzz target, with its module paths changed; 14 of its 599 lines of code are new or changed and 14 lines of the source are left out. *)
(* reloc-zl14g5 856a49c8b13449ac40fb350e29602c24 *)
                                                  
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
Ltac2 kr_t_F_fmt_fp_tf1 () := KReplay.lz_vm "#%PcI47Corelib4Init9Datatypes3nat00C!sE;7nat_indI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I45stdpp9bitvector;definitions2bv00K!tY+7Numbers7BinNums1N02!sD=8positive!sKI3!v0<6option00I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4GzFP1P<F_fmt_fp_pre4midK00I!ug=Z!sD/!tu24list00C;!ts~tf15FmtFp3emwC!v,s3Lib3Arr6u32arr!t-x5Image5psegsC56Stdlib6ZArith6BinInt1Z3addC!zX@;bv_unsigned!z_>Z03!z:G1!xC25Logic2eq!}?>6lengthK!}~@2!sEA1C!{8~_pre6K_jk37!w/<2le!v\@2!s`>t!x,=pow!vp83and00C4!s^&5Lists4List9nth_error!s|<6to_natK!#3,B1!yPA7Z_to_bv!wAt4Spec6Prelim4znth!#30<prod00!tPy!~~%:fmt_u_loopK!tUA!zBw=!#6T/7K_set37!#3Vw4Exec3evt!t+x6MState2MS!#5cxFrame3mkR!|Z=sub!#3+~!wh$K_F!|fE2C9!tUm6Common8PropExec7seg_romC!#3=66eq!#A%$!sB65False!#=,3!sC%4True!#@P-!sB41!t?89!s{$_indC!#BE95Riscv7Prelude5bvmapK!#@,~!#@,'1!#?G~!#?G+4finv!z7~!z7$5K_pad!|ix2FP4frm0!xN83not!xHA3Sem7reg_ge!#3`x4Step8rw_cells!#7J<list02I!#4+wCells4cell00K!t0~!t0$1!#?O?1!tN~!tN%5!#BJ~!#BJ'40!|B~!|B+fx!~c~!~c-2Fp!zXB!w~~!w~&2!vo~!vo'jk3!y4~!y4,1!uCw9F_fwritex5wfile!u@~p_lib2zb!#6S+!#I9$7ListDef5skipn!#6q13Nat3sub!#=82Peano2le0!|A~!|A%8K_prefix!#B#~!#B#%pl!t3~!t3+1!#:2w3Mem7mem_!#>9v!#Fn+5munch!#Xv~!#Xv,Wfp!uA~5wmono!uA~!uA-8hi!#>k$!uF~3stk!z~v5F_pad7got_ssp!t/|9ssp_guar!#E%x7ZBridge7zr_word!#Nr;;le_gt_cases!#\H8or00!se<=pow_le_mono_r!#X|'9micromega;ZifyClasses7rew_iff!#Y,<of_nat!smB5mkrel!#GS77iff_sym!t034Znat5Nat2Z7inj_iff!#N#72eq01!sc>6inj_leC!#8m8t!s`D!sH?9is_nonneg!v><>pow_po!sND:pow!sJ&I!vj5:ZM!vu,!s_$!z4$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eK!#Se4!#Cp,uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool!#Vm3!sF31!t@A=!t@0C!y7<4find!yt@2!yVF8!wQE2!wQI3K!uM@!{|0!syE5Psatz06!sOK2!tLN1!vT@3!vTF3!#m+;4negb!#`[<eq!sC>di!#hc~im4zupd!t0y!#@0$5CHR_!#:v<6modulo!#GFwmtFp_splitH?f!#iq'_step!t^<8eqb_spec!~/<7reflect!#=C=7div_mo!#>K<3mul!#>%<mod_pos_b!#3_?:comparison!#3e=!sL/2!#A8w9LiaTuning9zify_done!~|I1!#5kA2!w#Apos!#5`59SatDivModCZ_mod!#=5%!#=`&!sWBdiv!sW3!#@L58!#hJ$_!#tF<:mul!ss$le!z%=mul_comm!#jb~6v_addi!#uU@9bv_!#{}&!$+%B!#vHAD!#vH%_obligation_1!x6=add_0_!$#<x4StepD!#~O&_!tg'add!#feD5alu64K!sN@5Instr5aluop01!#m'H4sext!x^~c8alu!x`%!vqw8StepFast;sf_evt_step!vDHinstr08K!vDItree02!sSO!wF<!$4jA:fetch!#Ny$!shY8is_ecallI!u~M0!yDBDecodeC:d!s-$_any!x=~ast8sf_congTK!uzY>!$8P&result01!#xe~7v_mulhu!#?:<shiftr!#UF~eBinr64!$35'_lit!t>~ge6zr_lit!#HhD7!#F%E5!#u>E!#:_%!~;Hmulop04!xc~c7m!xc%!#3sMB!t^~c5!#9?$!#:V{F!#:V6_r!w%~c7!#91%!w%N:!#@I~6v_srli!~E<4lan!#`c~geA!~=/_land!#>PM7!#>PIz!#>P~!#>P&srli!xFN9!|I~c5v_mul!#6+~e6zr!#4kQ!#:P~c5m!uh$!|:~6v_subw!#Hj@8bv_swrap!#XfM3!#YcJ5!sOK7!sOK4!#;3=3Pol!#ZR7!#;127!#;xD3!sIE5!#JPH32!~~N2!szFlow3!$;i~c6w!yN$!~yN=!vLE4!~:t2SF;SFW1_lemmas:!{+$32_eq!#4W~5v_or!#9v<3lor!$J5Abv_wrap!#5B~e:zr_mod_any!z<N9!#?0~7alu!vY$!unw3ArrAu8arr_of_!$;3&!t9|5!t9$!t,|>!u@%store_ok!t6yMem2wa!#x<A;!#y'%_rev!sQB9and_morph!sOB6eq_iff!#_'8!t:%fl!#y|Dapp!#TKZ!vw+!sfY<write_to_mem!sjK6BvBase=Z_to_le_bytes!#30@:bv_extract!$@a=N0!$1Z|3le1!#L=|>!wN%!v$$_1'!v'A6!#`4%!#4P}9b_addsext!#YO~st=sf!~:&goal!#<UM7!#F:Hsize!y'z!u:+@sf_install!uB%I!#@GC4core00K!sOJ!u7~!#c3&pair_eq!t8~!#_-&trans!uG~!uG12!t8~ast:!#ff%mem!#;I{;!#;I$write!t3|3!#{,v!#6:&=!$@n%!|,%!t5x9Store!}E$!#A%&_frame_n!#<-A8or!#=BHmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#NYE6!vG~Fast>!$sx$!vE+!t<s!$Gi1Awfile!t<&below!uV~Fast7sf_hid!$;',7!#B~&MorphismsBsubrel!#w-$proper!sU?:respectfu!$=M83!$>S>AP!t-$!#8z$nce_!$8k+;setoid_ring>Algebra_syntax8equality!sS86Ncring;eq_not!u=$C5!u6+!#AN%6PosDef3Pos3ad!$&T<7pos_su!$0<=opp!u&9!tU%_initial4Zops!vf-Program6Basics4flip!sD=impl!wJ?F!wy/!wV7!sY5@!sY1f!sS@5flip2!sH?Iiff_flip_impl_!t'-!s\?NReflexive_partial_app!#4%$ism!xM?>!v{$plus_com!wIH2Z!{/@?eq!{U&_proxy!}A~Fast=munch!#:a$!#3pu3!$Mb'6inside!t0~;wmono!#<|}!vT,;stk!vR~!#V%%!#;u'of_!#Tz~rr:upd_!%'H$!#z:<eq_d!$8l36Specif7sum!$Cu$!trt!$=J-<znth_zupd_eq!t8~im7z!v,&!w9{B!%'i'_upd_sam!$6-<3max!#@I>@!$R3$_!%+A$_eq!$6x=ax_spec!v[~im=!wm,n!wnv!va'C!va1othe!$UvB9not!#E&&!{-0!%3Q,fst!sC=sn!#y\N5!sRG;branch_cond!#kvB!#vz&6bv_ltu!vyx!#MY/transMR!t7~!$1;,!#RB~ast<sf_!w2&pc!#j;=t!#BF<6ltb_lt!$Zx73and0!$>0<Bdiv_lt_upper!$F`$!#IOu!%320:pow10_suc!~O~lim;z!#97Fltb_g!$qG~!$to+8!t4~!t4'plz!x/~!x/%9le1_small!t9~!t9%;lor48_dig!$7wu!t;4div10_magi!zXu!#vr1>land_W64!vg&!z^;?!$<'$_!$Mx$w2".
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


  Lemma L_fmtu9f : forall (k : nat) Q m (x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 : word) fc K
      (estrp ppl fl2 a8v v440 : Z) (oc : list Z) (ws : list word) (y s : Z) (b : list Z) (y' s' : Z) (b' : list Z),
    emw K estrp ppl fl2 a8v v440 oc m fc ->
    u32arr psegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    length (K_jk37 K) = 37%nat ->
    (10 <= y)%Z -> (y < 10 ^ s)%Z -> (s <= 9)%Z -> (y < 2^32)%Z ->
    length b = 37%nat ->
    (forall i, (s <= i < 9)%Z -> nth_error (K_jk37 K) (Z.to_nat i) = Some (Z_to_bv 8 (znth b i))) ->
    fmt_u_loop k (y, s, b) = Some (y', s', b') ->
    (forall m1 bf1 q sq bq kq (x12' x13' x14' : word),
       emw (K_set37 K bf1) estrp ppl fl2 a8v v440 oc m1 fc -> u32arr psegs m1 (bv_unsigned sp + -1056) ws -> length bf1 = 37%nat ->
       (1 <= q <= 9)%Z -> (1 <= sq < s)%Z -> length bq = 37%nat ->
       (forall i, (sq <= i < 9)%Z -> nth_error bf1 (Z.to_nat i) = Some (Z_to_bv 8 (znth bq i))) ->
       fmt_u_loop kq (q, sq, bq) = Some (y', s', b') ->
       evt psegs Q
         (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 14757395258967641293) (Z_to_bv 64 q) (Z_to_bv 64 (sq - 1)) x12' x13' x14' x15 x16 x17
                  x18 x19 x20 (Z_to_bv 64 10) x22 x23 (Z_to_bv 64 (bv_unsigned sp + -405)) x25 x26 (Z_to_bv 64 99) x28 x29 x30 x31)
             (K_Ft K) (Z_to_bv 64 0x29268) fc None m1 (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 14757395258967641293) (Z_to_bv 64 y) (Z_to_bv 64 (s - 1)) x12 x13 x14 x15 x16 x17
               x18 x19 x20 (Z_to_bv 64 10) x22 x23 (Z_to_bv 64 (bv_unsigned sp + -405)) x25 x26 (Z_to_bv 64 99) x28 x29 x30 x31)
          (K_Ft K) (Z_to_bv 64 0x29240) fc None m (seg_rom psegs)).
  Proof using AB AF GLO J256 SPHI.
    ltac2:(KReplay.run1z (kr_t_F_fmt_fp_tf1 ()) [] "#8F>p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp'2p'3p'4g0000S10g000OQ!s-$10S11p-0pB1000g0027S12g002ZS13g0038S14Q!s%1g003]S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g004BS1=Q12Q13Q!sP%>O1S1?O1S1@!tH%S1AQ1<!s%a!t-%!tN$BO1S1Cg004dS1Dg006KS1EQ!s%-g006iS1FQ1EO1Q1FQ1<O1S1G!sG'!s?'!s4/g007IS1Hf=f<f;f:f9f8f7fTf>O9S1Ig0093S1Jg00:SS1KfUg00<4S1Lg00<QS1MQ1;p,2spO2S1Ng00=;S1O!v{5=YS1PQ18O1!s$/S1QO2S1Rf7O4S1Sg00>>S1T!x6%>XS1UQ1<f8O2g00?8S1VQ!s%~!s%~!s%~!s%~!s%3g00?WS1W!x$%XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^O1S1_O1S1`!sU%a!xh1!s$GS1b!s/'cO1!s$~!s$fS1d!s95eO3S1fQ!{7$Q1UQ1?g00@6S1gf@O1O2Q1bO3S1hg00A]S1ig00B9S1j!|D$P!s+$!#4?%kO1S1lO1S1mf9O2S1ng00BWS1of:g00C3S1pQ!sB%O2S1qQ1if:Q1j!sm$6O1S1rO1S1sO2S1tQ1of<Q1pQ!t8&!t2&u!s6$9O1S1vO2S1wO2S1x!u4-Ef;!u&+y!#3v$CPS1zQ1if>f0O2Q1of0Q!t4%{O2!sa$@g00CkS1|Q1?Q1gfHO1g00DIS1}f1O1O3g00DiS1~!v<%EKS20Q1>g00F1S21f>f1O2!s$$3!#6U$i201ipB1120S2!t2%=g00GSS23Q23!#55$O2S24!#5:&O2S25O1S26g00H3S27f`g00IZS28Q!sM,Q28!sc%f?f>O4f=O4S29O2Q1~Q25Q!sR:<f;O4f:O4O2S2:O3Q1A!sK$?O1S2;!#6y20!#8&,Hg00J:S2<fQf7O2fPfOfNfMfLfKf8fRO9Q1JQ1Kf9Q1RfKO4!y^/f9!wP'2=Q!wH$!x'$5O1!y5$2>Q1if9!wQ$O2S2?Q1zQ2>Q1of9fLO2!wb&!xE'!ss,@!t|$!x@$<!x@%!x6+Q!x1$f?Q!x#'Q!wz$Q!wu$Q21f<!wp3!wk'AQ1TQ26Q27f:!ve;=f<O4f;!ve%B!w9AMfLO4fKO4O2!yU$KcS2CQ1Kfqg00MAS2Dg00N`S2Efo!tm$;Q1RO2S2Fp,2gpp,2tpfnfmflp,2sp!sI'j!}&'P!s/'!s2~!s2v!}}%2GO1S2HO1S2IO1!s$~!s$>S2JO2S2K!vx%f>O2S2L!s3%g00P?S2Mf=!zo'!z`%N!#?a%hfgfffefdfc!w^'mO2S2Ofbfa!s8'LQ1NQ1O!uu'!s+$!ud/S2PO2S2QO2S2Rf`f_!xQ1!sV%!vA$S!sW'TO2S2Uf^f]f\f[OOg00P\S2VfYO1!sd-4!w6-!wH5!s//lO1S2WO1S2XO1S2Y!tl/Z!s,%[!s:/\O2S2]fZg00RAS2^!#CC$2_f@g00RcS2`Q1KO1O7!|l-!s+Ji214x14'!}F$1i224x13!s4%2i234x12!s4%3i242kq!s2$4i252b!s2%5i262s!s2%6i271!s1%7i283bf1!s3$8i292m!s2%9S2aQ!}I%aQ2DQ2Ef_Q!}40!w-$!}4&!y='AO2!w0&2Mf@!y5/f[fZfYfXfWfVfUfTfSQ2OfRfQQ2RfPfOQ2U!#68&OOQ2VfI!w{9!s%'2ZO1S2bO1S2cO1S2!#=Q'S2eO2S2ffJQ2_f`Q!w;^!wS=:2b!w5%:i2;2s!s2%;i2<2y!s2%<i2=1b!s1$=i2>1s!s1$>i2?1y!s1$?i2@2w!s=%@i2A2oc!s2$Ai2B4v440!s4$Bi2C3a8v!s3$Ci2D3fl2!s3$Di2E3ppl!s3$Ei2F5estrp!s5$Fi2G1K!s1$Gi2H2f!t%%Hi2I3x3!xN%Ii2J3x3!t5%Ji2K3x29!s3$Ki2L3x28!s3$Li2M3x26!s3$Mi2N3x25!s3$Ni2O3x23!s3$Oi2P3x2!ti%Pi2Q3x2!t%%Qi2R3x1!t%%Ri2S3x1!t%%Si2T3x17!s3$Ti2U3x1!t6%Ui2V3x1!t6%Vi2W3x14!s3$Wi2X3x1!tC%Xi2Y3x1!tC%Yi2Z2x!ss%Zi2[2x!sr%[i2\2x!sq%\i2]2x!uv%]i2^1m!s1$^i2_1Q!s1$_S2gi2`1kpB012`Q!#Q;,Q!#OqeCQ1DQ!#OW0!#?>+!#OJ?Q1IQ1SQ1fQ1hQ1nQ1qQ1tQ1xQ1yQ!#Ax$26Q27Q1WQ29O2Q2:O3Q2ag00TGS2h!sD-!#<~8Af@O4f?O4O2Q26Q1=Q25p-0f0g00TcS2ig00U@S2ji2a1on10112a000210!s#$i2b1e!vS$bg00U\S2k!#>?@>f=O4f<O4O2f1O6Q!t0$V8!#3y%b!#3y%`!#3y0_f^f]!#3y1B!#3y-A!#3y/\!#3{2Q2OfSfRQ2RfQfPQ2U!#C5&!#3y$JO1Q2ffKQ2_fa!#3?-f0O2i2c1HpB212ci2d4CONT!uf$di2e2HU!s2$ei2f4RELB!s4$fi2g2Lb!s2$gi2h4Hy32!s4$hi2i2Hs!s2$ii2j3Hy!s3%ji2k2Hy!s2$ki2l3LBF!s3$li2m2LW!s2$mi2n3BIG!s3$ni2o2MV!s2$o!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$!t{%C!s+$D!s+$E!s+$!tG%!t4%H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$!vQ%!vK%!u&%!uI%X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_Q10Q2g!}P~!}P{VfaO1!}T0!tB$Hf0fIfHfGfFfEfDfafKO9!#JF-Q1gf1!#Py'!tH$zQ1ifD!#IS7Q1gf4O1!#IX;D!#IX8Q1AQ!#LYAQ2<f<f7O2!#=U$f!|R$f8fW!#LT0PO4Q2=Q!#Kv0QO2O2Q2@Q!#Jg+!#J?ARfQO4fP!#J?$!~t&v!~t&t!~t1sfrfq!~t,LQ!#E`'mflfkfjfifhQ2OfgffQ2RfefdQ2Ufcfbfaf`!~Y%DO1Q2]f_Q2_f@!#>ra12!#9Y$!#:7$!#:J$!#:]$!#9}$!#:7$!#:I$!#;Q$9!uW&f!uW&d!uW1!tx$!#5M1F!#5M-E!#5M/`!#5~$!#5U+Q2OfWfVQ2R!#5[$U!x+'!ur%4!#5M$OQ2_fe!ur212d!s+$f!s+$!#?T$ofIQ2;!s%3!|K1g00VWQ13Q1kO1S2lQ1<O2!#S6$WCS2m!#c-,6f5f4f3f2f1f0O<!u50xfb!{s4Q2m!#cn/!sf-O<!|66[!|6;Q2mf?f>!#de1!su$O<S2nO1S2o!|W<[!|W_Q2m!~O+CfBfAf@!tY'O<S2p!|u$!zz+fgf8fn!|u1g!|u7h!|uTifhO4fg!|u/p+01N!zG%p+01L!zJ0p+0!sH%Jp+01I!}+7p+01!s`$Dp+01Cp+01Bp+01Ap+01@Q2Of~f}Q2Rf|f{Q2Ufzfyfxfw!zJ$Q2m!#Y8,J!#5o-O<S2q!}\%v!}\~!}\@1zg00XjS2rf|g00ZUS2sQ2n!z3%zg00\;S2tffO1!z:$2Q2lO1S2ug00]XS2v!z?$EQ1MQ2l!zT%mO3O1S2w!s@$<g00^1S2x!v$&!y+-!z_/O<S2yO1f1O2Q2xp,1Ff1O2S2z!zH0`!t`%^[S2{Q1Kf|!#Sz,!#Md1P!#oe$2|!#R'+O1S2}O2S2~g00`>S30g00`^S31g00b@S32!#Ub'cbS33O2S34O1S35Q30Q!sL$d@S36Q1cg00ebS37!vG'!sF$Q!sg'p,1wO2O1S38!s@2fd!s>%9!s>3c!s>%:!s>3bO2S3;O1!s>2!#UK3!#UH4P!s/1P!#4d$3<O1S3=!v'$3>!v:/!s$1S3?!t`%@!t`3aO2!t]4g00gIS3A!v,$S3B!sI6f`!s^9hoS3CO2O1g00jXS3DQ31O1O3S3EO3!s$64!~z$!xl=!uj'2GO1S3FO1S3!s0$HO1S3!#Z&%S3JO2S3K!xE+k8Q!xX%L!to'6Q1Yg00lZS3M!xS+!tj'!tU=!wJ+4Q3G!vl/NO2S3O!t+-ag00n@S3P!t+5!t&02Q!s[-bQ2o!sQ4g00ogS3Qf|Q3Cp,3fl0p,2j1p,2j2p,4lbfwp,1Bg011JS3Rf_O1g012mS3SQ1?g013KS3T!#eJ%_O2S3U!s3%p,2o0O2S3VO2p,5junk0O3O!#3:$13bS3WQ3VQ3UO2!~z$zQ1iQ33g014<S3X!x|&YO2!s>$YQ1j!w]&Z!#fi$!sY05eS3[!sY&\!sY&\!#>B-!sS$TQ1EQ3B!w9$j!{`:!{Z+:!wB%]!{E7^Q3YO2O3!tQ/7JS3_!tQ&`O2Q1oQ3`Q1pQ!#nB$2WO1S3aO2S3b!#;m%!s$6!#A,%~!#A,%|!#A,0{fzfy!#A,1^!#A,-]!#A,/xfwfvfuft!#D?$fpQ2OfofnQ2RfmflQ2U!#<>&OOf5Q2ffgQ2_f}!#OO/3Q2rf~Q2sQ2y!#7}%Q2tfi!#7x$2uQ!#7Q&Q!#7L'!#=X3!#7R$O<!#7I&!#7>4!zp%!#;V%~!zs'5!z|-cQ37Q2m!t#7f8f7O<S3c!#6L-!#6;3g!#4A$d!s>3fO2S3eO1S3f!sA3e!sY%g!s>'!#4}'!#7$2Q3AQ3cO1S3h!#4W-:Q!#46C!ui%!#3T&Q!#3J0Q3MQ!uL'!#3E7!sd&!~y0Q3P!s[5!sY3!~w21g!sY:3Q!t1&!~z?Q3RfbO1Q!~p$Q!~k+bO2S3iQ!~^6Q!~Y&i!}~1Q3X!vd&j!}y&jQ!~L5Q3[!sL&k!sL&k!~G:hQ1LQ3^Q3j!}b0Q3_!sg&l!}]&lQ!}J@!{X%j!{X>E!{Z9!{XIA!{XB!|[8f8O<S3m!{X@!zJ$S3n!s>'!{a+f!{74g!{77mO1S3o!{7/9!{7IA!{7@m!{7BA!{77m!{7@A!{77m!{7=A!{7Ec!{75cO2S3p!{7?p!{76!vd$q!zi&q!{7;!sL$r!sL&r!{7:o!{7'q!{75!sg$s!{7&s!{7>!#LB+C!#LB+A!#LB3@f~f}!#9b'3;!#9[+a!#9[/|!#:4$!#9c+Q2OfsfrQ2R!#9i$Ufo!#z6$OOf9Q2ffkQ2_p+01B!#b/0Q2tfl!|r>H!#P-8!|rID!|rB!#Q/7f;O<S3t!|r@k!|r%u!s>3jO2S3vO1S3w!sA3i!sY%x!};4n!};7tO1S3y!};/d!};ID!};@t!};BD!};7t!};@D!};7t!};=D!};Ef!};5fO2S3z!};?z!};6!vd${!|m&{!};;!sL$|!sL&|!};:y!};'{!};5!sg$}!};&}!};?!{L;I!{N9!{LIE!{L@p!{/@l!zT%!sf+!{8+w!zf4x!zf62pO1S40!zf/n!zfIE!zf?!u''!zf<E!zf6!s[4!sY3!zf5!sY9!zf%E!zfEg!zf5gO2S41!zf>41!zf5!vd%!y6$iQ42!zf:!sL%3!sL&3!zf940!zf&42!zf4!sg%4!zf%44!zf<!#8y+G!#8y+E!#8y3!#]m-!#9#'e!#9#+e!tp/p!#^7'f~f}!#95+Q2OfwfvQ2R!#9;$U!#K{&OOf=Q2ffo!#9,%F!#9,2!|U7!#^i1!|Y'O<S45!|XGH!#8~A!t+8f?O<S46!|u@o!|u$47!s>3nO2S48O1S4!#Z|3m!sY%:!}>4~!}>646O1S4;!}>/u!}>IH!}>?!uL'!}><H!}>6!s[4!sY3!}>5!sY9!}>%H!}>Ej!}>5jO2S4<!}>?<!}>5!vd%=!|p&=!}>:!sL%>!sL&>!}>:;!}>'=!}>4!sg%?!}>&?!}>=!vU/I!zY?45!z<@p!ya%!yX'!zE+!z3,!sA+:!ys75O1S4A!ys/~!ysII!ys@5!ysBI!ys75!ys@I!ys75!ys=I!ysEk!ys5kO2S4B!ys?B!ys6!vd$C!yM&C!ys;!sL$D!sL&D!ys:A!ys'C!ys5!sg$E!ys&E!ys:!#81+K!#81+I!#813Hp+01Gp+01F!#81+v!#81+i!#812!#oV<!#8E$Q2Of{fzQ2R!#8K$U!#J]&OOfAQ2ffs!#8=%J!#8=2{!t~,!#7I?!#p@5fCfBO<S4F!|3@rO2S4G!#hR4q!{^-!|Q+3!|Z4!|?0!t8$!s\,!#SFIL!#AI?m!#rm8fCO<S4H!|YBL!|Y7H!|Y@L!|Y7H!|Y=L!|YEn!|Y5nO2S4I!|Y?I!|Y6HO1S4J!|3&J!|Y;!sL$K!sL&K!#IN9A!sN$!|^'J!|^5!sl$L!|^&L!|^;!vX/M!x6@q!wqBM!#FY6q!wq@M!#FY6q!wq=M!wqEo!wq5oO2S4M!wq?M!wq52qO1S4N!wK&N!#FY:!sL$O!sL&O!wq<2q!wq,N!#F^4!sl$P!wq&P!wq8!#5O+O!#5O+M!#5O3Lp!#}v+!#5O&48!#5O+m!#5O2Ip!#6,1!#5c:Q2Op!#5f$Q2R!#5i$U!#G3&OOfEQ2ffw!#5[%N!#5[:O!#30AQ!$Y7/!#36'!$+E%!z:=P!z:7m!$4P%!sw4O<S4Q!zW@P!#3J6Q!zW=P!zWEr!zW5rO2S4R!zW?R!#3J5QO1S4S!z1&S!#3J:!sL$T!sL&T!#3J<Q!zW,S!#3J4!sl$U!zW&U!zW9!vV/Q!wN9S!wP9O<S4V!wN@Q!wN7V!wN=Q!wNEs!wN5sO2S4W!wN?W!wN6VO1S4X!w$&X!wN;!sL$!#xd%4Y!wN=V!wN,X!wN5!sl$Z!wN&Z!wN6!~},S!~},Q!~}4P!};$!}Y$!~},G!~},q!~}3Mp!#3[1!#39:!~}&!#3<$Q2Rp!#3?,Up!#B#+OOfIQ2ff{!#31%R!#31:S!ya9!$?a-!ye-!#3$3!y^1T!#9_6m!$W/&!su3O<S4[!y{=T!y{Ev!y{5vO2S4\!y{?\!y{6[O1S4]!yU&]!y{;!sL$^!sL&^!y{=[!y{,]!y{5!sl$_!y{&_!y{7!vq/U!vq9W!vs9O<S4`!vq=U!vqEw!vq5wO2S4a!vq?a!vq6`O1S4b!vK&b!vq;!sL$c!sL&c!vq=`!vq,b!vq5!sl$d!vq&d!vq4!}l,W!}l,U!}l4T!{v$!|<$!$&+1v!$&+-u!}s3!#:9$p!~Q,!~/;!}s&!~2%!}s&!~5'!}s$!#>K2OOfMQ2fp!#}3$!~#$V!~#;W!y?9!$aA/!yC,!~#9!y<%X!y<Ez!y<5zO2S4e!y<?e!y<52m!$c42!tq'O<S4fO1S4g!y3&g!yY;!sL$h!sL&h!yY=f!yY,g!yY5!sl$i!yY&i!yY5!v<+Y!v<E{!v<5{O2S4j!v<?j!v<8[!v>9O<S4kO1S4l!un&l!v<;!sL$m!sL&m!v<=k!v<,l!v<5!sl$n!v<&n!v<2!|m,[!|m,Y!|m4X!zd$!{&$!|m2z!|m/y!|m3!|$$!}R/!}%;!|m&!}+%!|m&!}/'!sk$!#<;2OOfQ!|m&D!|m&Z!|m2!xb%[!xbE}!xb5}O2!x_>!sJ%~!w{5!xf$!$Pf/!xl,O<S4oO1S4p!x@&p!xf;!sL$!$#F%4q!xf=o!xf,p!xf5!sl$r!xf&r!xf3!uB1p+01@!uE:_!uG9O<S4sO1S4t!tw&t!uE;!sL$u!sL&u!uE=s!uE,t!uE5!sl$v!uE&v!uE0!{',_!{',]!{'4\!x}$!y@$!{'2~!{'/}!{'3Yp!{h2!{?;!{'&!{B%!{'&!{E'!sW$!#9K2OOfU!{'&H!{'&^!{'3!wk1B!wk:bfa!$Wz4fWO<S4wO1S4x!wE&x!wk;!sL$y!sL&y!wk=w!wk,x!wk5!sl$z!wk&z!wk1!u'5c!u,9O<S4{O1S4!#}N%4|!u';!sL$}!sL&}!u'={!u',|!u'5!sl$~!u'&~!u'-!yn,c!yn,a!yn4`p+01!x'%!yn1p+01C!yq-!x/$!yt3]p!zY2!z0;!yt&!z3%!yt&!z6'!yt$!#6R2OOfY!yt&L!yt&b!yt2!wW2efd!w[7O<O1S50!w-%50!#[/:m!%$`&!sh3O<S51O1S52!si&2!wq<51!wq+3X!s4$!wv4!sq%3!wv%53!wv/!t`5g!tb9O<S54O1S55!t`&5!t`=4!t`04!t`7!sq$6!t`&6!t`+!yV,g!yV,e!yV4dp+01c!we$!yV5G!yV2F!yV3ap!zA2!yj;!yV&!ym%!yV&!yp'!#4}7OOf]!yV&P!yV&f!yV<!w4$i!%-V-!w8,!yV%7!w1&7!w1<2m!$`Z'!sj2O<S58!wN08!wN78O1S59!wN&9!wN,!t32k!t59O<S5:!t30:!t37:O1S5;!t3&;!t3&!xY,k!xY,i!xY4hp+01g!vh$!xY5K!xY2J!xY3ep!yD2!xm;!xY&!xp%!xY&!xs'!xY$!#3b2OOfa!xY&T!xY&j!xY3!v_-m!$eN/!vc+O<S5<!v_0<!v_62m!$>;$!sh5!y>%=!vy&=!vy'1zg018oS5>!w%&m!s;':PS5?g01<1S5@p,2m0!sE%3!sE%=[S5AQ1K!s@2!#N6+mQ!$`~7!$]f$O1O1S5BO1S5CO2S5Dg01?<S5EfoO1O4!t1%@kS5F!st+2M!st$!%0Z4!$Zf,1rO1S5G!$VB55HO2S5IQ1R!#Z91mg01BJS5J!#P2&!y>&g01CkS5K!#t>$!#Ou&S5LO4!uZ/5!#gv'2p,6canary!sW1MO4O!#B+5o!{1,m!{14lp+01k!y@$!{15O!{12N!{13ip!{t2!{E;!{1&!{H%!{1&!{K'!{1$!#5=2OOfe!{1&X!{1&n!{10]Q!y_+o!~z%5?Q!yU,20!y;%!yP0!s;'!vt'20Q5DQ5Efr!xy&Q!xt'20Q!x1620Q5JQ!w_020Q5KQ!wA2!t[41!t[71!t[21!t[&s!t[41!t[81!t[51!t[3!xt+23!xt+21!xt32!|e$o!w'$!xt5S!xt2R!xt3mp!y_2!y0;!xt&!y3%!xt&!y6'!xt$!#5X2OOfi!xt&\!xt%22!#5#1!w/13!w/74!w/24!w/&v!w/44!w/84!w/54!w/4!tD45!tD25!tD&w!tD45!tD85!tD55!tD1!xK,7!xK,5!xK44!v7$!vZ$!xK5W!xK2V!xK221p!y62!x_;!xK&!xb%!xK&!xe'!xK$!~r3OOfm!xK&`!xK&6!xK3!vp07!vp28!vp&z!vp48!vp88!vp58!vp2!sU/9!t,&{!t,49!t,89!t,59!t,/!wu,;!wu,9!wu48!ua$!v+$!wu5[!wu2Z!wu35p!x`2!x1;!wu&!x4%!wu&!x7'!wu$!}s3OOfq!wu&d!wu&:!#d892;!vY&}!vY4<!vY8<!vY5<!vY0!si/=!si8=!si5=!si,!wB,?!wB,=!wB4<!u3$!uQ$!wB5_!wB2^!wB39p!x,2!wV;!wB%!wY&!wB&!w\'Up!|j6OOfu!wB&h!wB&>!|93!v='?!v=8@!v=5@!v=-!sQ/A!sQ5A!sQ'!vf,!$\R+2!$\R32@!tW$!tu$!vf5c!vf2b!vf3=p!wQ2!vz;!vf&!v}%!vf%!w$+Up!{[6OOfy!vf&l!vf&B!{&;C!u}5D!u}'g01ENS5!#yQ$O!%%9$iQ33Q1N!#Fu$1N!$s#+1:O1S5OO2S5PO2O2S5QeQ5QQ!se$fw!se/3C!se%3CQ!sR%g01G3Q1up+01g!s5%XS5RQ1i!s;,S5SQ!u[%gQ1u!|=$!sH/h!sy$!yQ%1!#`N%!s@%iO2S5Tf0Q5Tf0pB012cf0O1!sT&i!sT$g01H2Q!#8@$j!wo'g01HYS5UQ1!%_=+!sw+V!%3[%TQ1Eg01I@S5WQ5VO1S5X!sg$PQ!#G^$S5YO3S5Zg01I`S5[!sq$E!sz%O1Q5W!sj%O!%2s$0g01J!sD%EQ5Wf1!sI$f0O1!t;&0f1f0O3g01Jb!s1$2O3!uK$?i2p1x!s1$pS5\Q5VQ5Xg01KES5]!st$XO2Q1bQ5YQ!s7&YO2S5^O<p+01]O4S5_Q5ZQ!ug0?p+01IO2S5`!ug-Q5WQ5`O1S5aQ!uU%bQ!uP?5\Q5`Q5a!tG'a!tX,!tM&AO4S5cQ5b!tM1!sB$nO2S5dQ1e!tM0dO1S5e!#L-&!z;$fO1S5gO3S5h!t]DdQ5e!t]'eO2Q1eQ5g!s7'!z,$i!th%eO4S5jQ5hQ5U!#cg120O2S5!$q}%5WQ3!xm$l!tm$kO1S5mO2S5n!tZ,3W!tU$ig01K_S5oQ3VQ5l!tD'lO2S5pQ5kQ5m!s:'mO2O<f!wc$qQ5nQ5Ug01LAS5r!we&!#la&2S5s!%r]U!s%~!s%~!s%~!s%ae!#S04!s$~!s$~!s$[S5t!#8&$5WQ5sO1S5!#8k$4Q!}T%vO1S5wO2S5x!{},5r!{}$og01LYS5yQ5sQ5u!{i'uO2Q5tQ5w!s7'wO2O<p,4J256O4S5zQ5xg01M;S5{!#7L+nO2S5|O1S5}!#9m%5WQ!s7%~O2S60Q!sT-23O2S61O1S62!sT,61O1O2S63!sQ,,2o!s9$4O1S65!sQ-!s7$6O2S67Q5{!~i%68!sG'lO2S69!sm'<p+025O2S6:O1S6;!sm-:!t@%<!sQ'?p+01RO2S6=O1S6>!sQ-!s7$?O2S6@Q5{!w4%6A!sG'uO2S6Bg01M`S6C!#:y$2!tn$DQ1oQ33!%kJ$6E!sW%p+027!#=+%3Q1p!sW&8O2O2!%A^-S6F!#>B&!se$GQ2jg01NHS6H!sZ&9f1O3pB!%[K$q2HapB012qS6IQ!sU$!sf'!t2'9O2S6J!t5-!sS$KQ6C!#?@&P!s%15!z#$6LO1S6MO1S6NO1S6OO1S6PO2S6Q!u<'!uz$R!t>&6P!uU0u!s7$S6S!uV3T!tn'!sd$UQ2jQ6H!sV%!uO,!uI'VQ!sH%!t1&S!u<3W!u<'vO2S6XQ!t\+1v!t\,w!tQ3YQ!tF/1v!tF5Z!tF0!sh0!sF$[!tF&3aO2S6\!tF,3a!tF+3b!tF3]!tF03a!tF5^!tF0!sh0!sF$_!tF&5OO2S6`!tF,!s7%a!tI&5P!tI3b!tI05O!tI5c!tI0!sh0!sF$d!yG,!y#%eO2S6f!tQ,6e!xo3!sH$g!tY3h!tY06e!tY5i!xd1g!tY3jQ3Dg01NlS6kO1Q1FQ6kO1g01OXS6lQ1E!s3$P6S6m!s3+TS6ng01Q8S6o!s;'QcS6pg01RBS6qQ6qg01RbS6rg01SBS6s!#EQ$SmS6tQ1EQ33O2S6ug01TPS6vQ!s<%!}^%wO4g01U7S6xO7S6yg01UWQ!t9&Q6rO2S6zg01V9f0f2Q5]g01VkS6{g01WKS6|O2Q1TQ!s6%kf0f2O2Q6|O3dg01XW!tM%f1O3O4S6}i2r4__ffpB212ri2s8__varmap!s8$si2t5__wit!s5$tQ6Ef0i2u7__arith!s<$uS6~i2v8__sat441!s;$vi2w!s8'2!s8$wi2x!s8'3!s8$xi2y!s8'4!s8$yi2z!s8'5!s8$zi2{!s8'6!s8${i2|!s8'7!s8$|i2}!s8'8!s8$}i2~!s8'9!s8$~i30!s8&50pB2130i31!s8'!u&$31i32!s8'!u&$32i335cstr!t[$33i34!s5$!t|$34i35!s5$!uE$35i36!s5$!sb%6i37!s5$!t'%7i38!s5$!tL%8i394cstr!s4$9i3:2J!s@%:i3;4LOC!s4%;i3<3LW!s3%<i3=4LBF!s4%=i3>3Lb!s3%>Q!#J2%!#Hi$!#G,$!#E_$zQ5xQ5}Q60Q62Q63Q65Q67Q68Q69Q6;Q6<Q6>Q6@Q6AQ6BQ6DQ6FQ6IQ6KQ6QQ6TQ6VQ6WQ6XQ6YQ6ZQ6[Q6\Q6]Q6^Q6_Q6`Q6bQ6cQ6dQ6fQ6hQ6iQ6j!z#$DQ!|f2Y6S70Q1Ef1O2S71Q!|f,YTS72!{N,pQ!|W$Q6rQ6n!s=9!|d&Z8S7!%[z$5O2S74Q!|_,uO2S75O4Q6xO7Q2^Q6qO1!sv@Q74g01Z[S76!sk'!#Ub&S77!sp&S78O8Q6zQ6}!yr$!x2$2s!s+$ti3?4__x1pB013?!sh$of0!#RH&f1!sw/9!#4<+3?f0p+02CfIO!|>%u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$!tZ%~!x|$!y&%!z7%!zL%!za%!zv%!{3%!|\$3!|P$3!|D$3!|8$3:!s+$;!s+$<!s+$=!s+$>O5Q1i!#>L'1jO2!s3%!#X}-Q!#T34jO2S7:!#QJ17:O1S7;!#QJ$7<!#OkB7:Q7;!#E+%7;!#QJ3^O4Q7<!#Rn5JO2S7=!tJ3=O1S7>!tJ&?!tJD=Q7>!tJ'>!tJ4BO4Q7?!#Rk5oO2S7@!#Rk17@O1S7AQ5gO3S7B!tJD@Q7A!tJ'A!#R[+!#RP%fO4Q7B!#RM5!yt$!$rW%!#RE$7CO1S7DO2S7E!#RE4Q!#R@+pQ7CQ7D!tC'DO2O<f!w#$E!#3Q&!#I2,!u[$FO1!#>'&WQ7FO1S7GO2!#I+/4O2S7HO1S7I!sQ-!s7$!wj$K!#4C/!#HL-6O2S7L!t00LO1!t,,!xV$SO2S7M!sK0M!sK$!#5%%!#G}&7O2Q!#Go-8!#?O'!#FV/000!#G$%!#GR':!#?C2!#GI8:!#HU/!sM$!#6A\p-!y1%EQ30Q6kg01[BS7Ng01[nS7O!#5U$\WS7P!sM$XO2S7QQ!s?$Q!s:&VQ1W!#3r$R!s9'WO2S7SO3S7TO3g01]@S7U!$Nw$6k!#]T$!#7U']lS7V!su$!s+51f2Q!#AZ%O4!s2>!sa60Q1Ef2O2S7W!skGO4!#8v&Q!#8qUQ!#8l$2|O2S7XQ76Q6w!#8a2!s}]18O2S7YQ6vQ7X!s}g6wQ76Q7Y!#9b'Z!su'g01^JS7[!sc7f4O6S7\O8O!#:9=!#:1$i3@4__x2!s4$@i3A4__p!#:M$A!z0,!#:I$m!|-$f1!ws%]Q1iQ1mf2O2f5!|;/!#:e-!s+$@!s+$Af0Q!#f[&2D!#8}&!s3&S7^p+02EfIp!#jr&;O!#Ch$!#;@~!#;@Wi3B2H!t$%B!#hf+n2001!&/j$!&/r$1!u|%212aQ5SQ!&12+Vp+02K!%qs$!%r%5p!$$-'O4p+01gO4S7_O!&1E$TQ26f0!%ri?p!#uo'!sf%e!%rr$!tx$ap+01YQ6{Q26g01^nS7`g01_LS7!sA$iQ33O2O1Q!#o-$K!t1:g01_iS7b!sY%!y-$!#p;$!$Xl,S7cO4g01`FS7d!tb$Q7cQ1Lg01ahS7eg01cJS7f!sj,O2O3!#rM$!uT$7_O2n!vq+0000S7gg01cj!ti$p!$'M0O4O!v=&Q7g!v>D!#y&%!v>$d!v>%g01eZp+01j!uz$g01f<S7h!#<n$!s>+3Q!vG%!sK%O2!s5&k!s5$Q6{Q!sX/l!sX%!td%!w:$Q7`f1!v}+P!tp:Q!vx%n!vx/!#B6,S7iO4Q!vs%lQ7iQ1LQ7eQ!vi%n!vi0S7j!v&D!#t&%!v&$l!s[%k!w>1!siD!#xZ$!si%i!si%l!%y|,2!${1+2!${132L!x='2J!#w44o!#w41n!#w42Ip+02Hp+02Gp+02Fp+0!t7%Dp+02Cp+02Bp!#xT$Op!#xJ'!#w4%>p!#|V$Up!#wy5OOp!%C=$fp+028!#w7%!${Y/pB112ef1!xa,m!xa$S7m!xd2Q6|O1Q7jQ!vz4!vH$!#GN4mO2S7n!#F&2nO1S7o!#F&%p!#D^CnQ7o!#CA&o!#F&3aO4S7qQ7p!#GQ5MO2S7r!tM3rO1S7s!tM&t!tMDrQ7s!tM's!tM4EO4S7uQ7t!#GT422O2S7v!#GT2vO1S7w!#GT%x!tMDvQ7!#hJ&7w!#GT3iO4S7yQ7x!#GW+7H!#GJ'!#E^$z!#GBBHQ7J!t1'!sX${O<f!vv$|Q7z!#GH4!uO%}O1S7~!#Et,}O1S80O2S81!sT07O2S82O1S83!sT,82!~c$84!#GK;9O2S85O1S86!s]-!s7$!sx$8!#GT/VO2S89O1S8:!sT-!s7$;O2S8<!#G]2:!#G]1!sL$=!#hQ2<!#hQ2!#Gj2=!#GjH=!#Gjng01f_S8!~V$G!#6]%!&'S'!}r&8?O1S8@!~2+2H!#:T$g@S8AQ1m!#7D$2H!#6g%!#6v$!s5&S8BO!&2f'g01g]S8C!sE'!#`+$hDg01hjO2S8DQ6EeS8EO!$KB,8BO2S8FQ1oQ8B!t1'2kg01iPS8Gp+02I!t9&HeQ8H!#C&%!#YR1!#H%%!#GZ%f!s6F1O4!#H%i6MO2S8Ig01k9S8JQ6u!#G/l8I!sr4!#G#83O6!#FzD!#Fd0TQ1Ef0!xr&K!#F[%!|x$Lf3!#FX9Af0!#;++!$S[+2!$S[32hp+02gp+02!$S[42KO2S8M!#;/-2!$S^,S8N!#;2$ep+02dp+02cp+02!zE$ap+02`p+0!#:=$^p+02!$Sa%2\p+02!$Sa%2Zp+02!$Sa%2Xp+02Wp+02Vp+02U!#;2$b!#;2%!$Sd%2!$Sd/p+02Kf!tj$AO!#ev$u!ur,j!ur,h!ur4!um&!u8$!ur4JO2S8O!ur0I!ur/P!ur%!umGp+02\!ur&[p+02Z!ur&Yp+02X!ur&!um-p+02T!ur%!$VX%2S!ur&i!ur/ei3C2H!#Je$C!#Io&212cp!#Ka~!#KaUpB012!&T,%f0O1Q2vQ7mO1!#?t1g01k`S8Q!#?y=g01l@p+01oQ1mQ!#>e$!#=D$!#;{$!#;#-7~Q81Q83Q!#:2186Q88Q8:Q!#9:&g01laS8!wZ$!&g3%8SQ8=Q6G!#5U%!#6K$=!sB&T!#rB18Ug01mRS8!x,$<!sL&W!#:%+<O2S8X!su-!yC$>!sO&Y!su3Z!#:s+!s`$[!#:v/=O2S8\!#:v2>!#|I38]!#:y2?!#t&38^!#:|8?O2S8_!#t718`!#k1_!#:}$!#8t&aQ!#:j-JQ1LQ!#:e-J!sM&b!#:h'!s8'c!#:h+S8dQ!#:f$JQ1mQ8EO3S8e!#:S,c!#^x$8c!#:P%S8fQ2kQ!#:N$K!sw&geS8hQ8g!#:N71!#9p_!#Xu%4!#Xu&8i!#lNH6u!s^2j!#9&BQ1E!#8i%!$n%%33!#8s$k!#8k-!#l+$Mp+02C!#l/&!yo,LO2S8le!}i$!#3Uwi3D!#th&!#3[$Di3E!s8'!#3g$E!s+$!#3ye!~zkQ8SQ8UQ8WQ8ZQ8[Q8]Q8^Q!{qcaQ8dQ8eQ8fQ!z:%6~!#BS$m!u4$!#7s|D!s+$!w+lO4!#5$-1o!#DH&!}L%0Q1m!#M\+5|!#Nv/~!#Nn$8n!$ARC|!sS$!$6k$~!#Nn3bO4Q8n!#P:5NO2S8o!#P:18oO1S8p!tJ&q!tJC8oQ8p!tJ&8p!tJ4FO4Q8q!#P753O2S8r!#P718rO1S8s!#P7$8!#Q^C8rQ8!#Q^&8s!#P73jO4Q8t!#pe55O2S8u!#pe-8uO1S8vO2S8w!#PIA8uQ8v!tC'!sX$xO<f!w&$w!|I&!#}5$!#Ov-8O2S8y!#o?-8yO1S8zO2!#Os;:O2S8{!sZ0{O1S8|!#pC1WO2S8}!sN0}!#pC,!#=K$!#<a$Q!#<Q/fp!#<Q,~!#OZ1!#=@$!#=f$Q8\!#=02?!s]%90!#P92C!#Od+!#=&/>O2S91!#=&%!#<#/!#Pp5@!#PpH@O2S9!#Psm!#<o%!#<6$!#<l/K!#<l2K!}~'!vd%!#;p%93!#<i+!~@&K!#<f&!#<c+9!%#D%93!sk'!#<`'L!sn&4eQ94Q!#5B~!#5Bw!u[-!v6%0!uF&5!uh&5!uh&g01nCS96!|S$!vu-!#nj$S97O2!#=F$!#<~$2O2i3F1zpB013Fg01na!sT'!#3a+7F!#4x-7G!#4p$98!#\]CF!sS$!#[R$G!#4p3cO4Q98!#6<5OO2S99!#6<199O1S9:!tJ&;!tJC99Q9:!tJ&9:!tJ4GO4Q9;!#6<54O2S9<!#6<19<O1S9=!#6<$9>!tJD<Q9=!tJ'=!#6<3kO4Q9>!#6<56O2S9?!#6<-9?O1S9!}D$A!#6<A9?Q9@!tC'!sX$BO<f!w&$A!#?_&IQ7K!#6</9O2S9CO1S9D!#5;+!s7%EO2S9F!#6B;;O2S9G!#5r-9GO1S9H!#6B1XO2S9I!sN0IO1S9J!#6E1!#5f6!{O$!#5f&K!#6E7!#6c$Q91!#6E2@!s]&L!#6E:>!#6E1?O2S9M!#6E%9!#`7AA!#6EHAO!#6BtK!#6B4L!#6B2!#5C&N!#6E'!s8'O!#6E3L!#6E5O!#3[%O!#6E3M!sn&PeQ9P!#6E~!#6Ez8AQ97!u;&Qg01oE!s6'O6Q1iQ9Qp!$2=$Q96Q1<g01ogS9R!#Z;+2O2S9Sg021JS9TQ13!';q$9Ug0222S9VQ9UQ33g022US9W!s4%O2O3S9!{r$YO2S9ZQ1<!x-$<f0!t%,3O2S9[!#z6%=S9\!tR%!#[O%1L!tM$Q9Y!wY$!sD&!#ja$!#4:&!sR&f0O2S9]Q!ss'3F!~w$<Q9SO!&rH$<Q9SQ9SO3e!s~+!#x1$23HS9^!u_%1O6!tJ+Q1MQ1;!sg%!tP%g023iS9_!td-6!t&'Z!t&%g025XS9`g026@S9aQ!vW$6lS9bQ9U!sv$XO3S9cO3S9dg027WS9e!ti$U!sA$!sx,dQ9SQ1<eO3g029<S9f!#_M%S!#_J%!%fP32Pp+0!#^8$!%fP+9[!#_=/!%?w/S9gp!#QY&!#w$-!#vQ:!#_=%!#vT$!#_=%!#vW&Up!$o{1+02=!#_=$J!#_=%<!#_=%!%fe'Q9VQ!%DV%!&bk7!&bq-!s5'2WO1S9h!$\f/9i!$\y39jQ9WQ1BQ9j!zI%kg02:fS9lQ9aQ9VQ2lQ1j!{0&mQ9W!s7&!sq$2O3!sI'!sA+m!s<%XO4S9!#yw$6O1S9oQ2Dg02;RS9p!w}$!s+?g02<?!'CN$9qQ1~!#9P%=O2Q9qO4!s8,JO2S9r!s;2NO2S9s!sv'!sf-C!sf&S9t!sV+,2gpO2S9u!tT1!s\-F!s\+v!s;%Q9gO2!sO2Q2U!sM+wO4!t]/QO2S9x!ua7!t3-H!sd+y!sw'KO2S9z!sR6B!sR+{!t6/PO2S9|!t08Q2O!sZ+}!sX,LO2S9~!t06?!sT':0!#oP%2_!wx=!s_-I!s_+1!v~+spO2S:!vO5R!sR+3!wT-t!sT$4!t0<E!s\+5!wT'[O2S:6!sR6@!sR+7!wY,Q2FO2S:8!u@BG!sb+9Q!t'8A!sG+:!wL/OO2S:;!s}<D!s\+<!s;,KO2S:=!sT6>!sT+>!wN%!$+d$J!#6z&!%?='PQ!'HY+O2S:?p!#3M6O7Q5]Q1=Q1CO1S:@!t7$CQ9kO2S:A!#8N$:@g02<lS:BQ1KQ2fO2Q:AO3dQ5]Q6{Q8QO2S:CQ!$X5%2=nS:DQ9kO1Q8Q!sM&1=Q23g02>nS:EQ1EO2S:FO1S:GQ1~Q:FQ28Q!s?$Q9nQ9oO4O2S:H!tM&Gg02?ZS:I!s{%:HO3dg02@KS:JQ1<!~{%B2S:KQ11Q2D!zU=!s+$:>Q:=!~~%:;Q:<O4Q!~I+:9!y$'!#8F,!&M@,S:LO2S:MO2Q!~23RO2S:N!t811Q9zQ9tO4Q!~L,!|{-MO2S:OQ!zI%O4S:P!|cB!#5-%S:QQ:2Q:3O4S:RQ!|%,!#4<%f0O2S:SQ::!tq$!{?3y!uZ/p!#L5%:TO2S:UQ9{O4Q!#3:':5Q9~Q:0O4S:VO4S:W!z/'KQ!yh%=!yh&S!#rN,2i3G1!#fn$GQ9`Q9aQ9[Q9cO3Q9[f0O5!#Ae&2C:Q9[!#5-$:XQ!#@u2g02D^S:YQ8A!tu$Q2JO2Q5OO2O2S:Z!#A2&!#L6%!sC$!#ND$2J!#?h%!t$%[O3S:\dQ:\Q2h!sF'!#A:/Q!t3$!s['!v6'5O2S:]O2f0!tE+!sU/!sI$!tb,S:^O2S:_!#A|'!#BP'4!t<8f0!uF/Q!s_-!#B]$:ZO2!t`&!wc%`g02E>S:a!sz$g02FnS:b!t/%!#T,+}!#Ri-80!#Ra$:c!#T,C}!sS$!#_6$0!#Ra3fO4Q:c!t5,6!$Tu/6?!t5&d!t5C6=!sS$!t5$6?!t54JO4Q:d!#Sp57O2S:e!#Sp1:eO1S:f!#Sp$:g!tJC:eQ:f!tJ&:f!#Sp3nO4Q:g!#Sp+9!$T`+9EO2S:h!#S[BCQ9E!#S[&!sX$iO<f!vX$h!#S[%!#l6$!#S[-<O2S:j!#RQ-:jO1S:k!#bq=>O2S:l!sZ0lO1S:m!#SU1[O2S:n!sN0n!#bq3!#RZ$!#R9+@O2!#S\2!$/n&!#SY5A!sd2A!sd0!z[$C!sd7!#S`'A!#S`1BO2S:o!#y'2CO!#SjAD!#Sj?7^!#S`sN!#S`4O!#S`2!#Rp'!ve%!s5%S:p!#S]3O!#S]4:p!#S]$:p!#S]3P!sn&qeQ:qQ!#x[t74Q6vg02HRS:r!s7$5Q1BO3S:s!#x6&:t!$3SB!#y8+g02I5S:u!sM9j!tZFQ!tU,;O3S:v!tU&O7!$3jDS:w!~p$of0Q1wO2Q8L!w'+f2O2S:xQ1of2!%;X%!yz/!#z%$S:y!#d+$!|<$!$:/$O!$p@$u!sp+p!#IK%:z!%:}$2Q!sv&!#zC}!s+$!#XBr2!#TG,!#;`-:`!#:K0ZO3eQ:[f0!$U{%c!sZ&:X!#;h23!#=L0{!#U@$IYS:|!#=y$JCS:}!#>E%4S:~g02Jo!#>U&!t[+:~Q:{!#U&$Q!#T}'T!#@5&!#Ao3!#AM1:U!#AC%S;0Q:8Q!#@VE!#Sg<!'@B4!s>:!'ng+S;1!#Sm3;2!s953!#T$%;!#[K$;4g02LSS;5Q:}!#S]3jQ!si$!#Sx6jQ!t?$!sA-s!sA,2X!sA%O4S;6Q9o!#GY+!vf/!vG%!#Dg7:ZO2!#DW':V!#KL+K!#KL3!u~%cO1S;7!u_+2S;8!w:8!#KT$!#KL';4O2S;9!#KL&Q!#KG$:?O2Q;9O3dQ!#K<&Q:DQ;4!#K7-!#Jw4!ua$O!sx$:!#Jw&Q:I!s^%;:!su$!#Jm%Q!#JhJ0Q9~!#Jh$9|Q:5!#Jh-!#H40!#Jh%4!#Jh,;;O2S;<!#Jh'S;=!#J8+SO2S;>!t;1QQ9zQ:<O4S;?Q!#K0+}Q9s!{C&O4S;@!#JaA!#Li%S;A!#Ja&!|7,!#Ll':]!xO&O4S;B!xv3:1Q:SQ9tO4S;C!#LH,vQ!#L;%S;D!y&,LQ!x[%>!x[&T!#JG-!#JB%!~i$Q:}Q:T!~d$Q:Z!#JE/M?Q2RQ:MO2S;EQ!#JE2Q!&\Y$;;O2O2S;F!#dB';G!#dB1Q2Q!#Gx&!sr$H!sX%IQ!sP8:L!sE%JQ;!#tG$<Q;!#K&&<Q;JQ;JO3eQ;Ig02NaQ:LQ2QO2!#d542RO2Q!t:%Q9_!ty$H!#50,;E!so&!#M@$!u_%3S;Kg02PR!uo'!sU,KQ;J!#5_2U!wJ&!xm/!x#8!xN&_O2!#QN'!ws%S;L!wvB!#5gB!#5^4!s%-!'Nu$S;M!#5J4N!s95O!#5]&O!#5]$Pg02R6!#b\/3FO1S;Q!#5G,N!#5G0jQ2SO1!sF-M!sF33<O1S;R!sI&;R!#5j&S!#5j/!vk&=Q!}F+!}52!vq%;FO2!}=+Q2_Q!vn,!#Z84!#5b0T!|,:!#5b0PO2S;U!#5b1;8O2Q;U!#5b3P!#5bAS!#5b'V!#5b/PO1Q;V!#5bW7Q:O!#5b%xQ9v!#YL/1!#5b5!&&',S;W!|'%!#5_%X!#5_+TO2S;Y!wQ1AQ9zQ:5O4S;Z!w\,9}Q:S!#4c%!#b|C!#7]%S;[!#5\4!#Xn46!tl%t!tl%\!|e4Q!uU0!#A0'6Q2JO2S;]!#Uu$;^O2S;_O2!#\b$!yY+:9!#7h&S;`!t1%a!yQ%MQ!y2%?!y2&U!#695!#3;';<O3Q;F!#66/RbQ:_Q1MQ13!'Q{$;bQ9VQ;b!}|'!%CY$;cQ9WQ;bQ;c!|~%d!#5O$eQ!#6i3:Yg02TES;fQ;^!~j-!s%~!s%o6OO1S;g!#3r-h!#4,2!s$}S;iO2S;j!w-%2S;k!#]Y'!$0R$;fQ:^Q!sL%lQ!#[{3f0!s`+mQ!sc'!#[v'!z<+;l!sM+n!#\1+_O2S;og02TcQ:^O1!#I]4;o!s^&Q;nO3e!#9f&e!s5&9`g02VRS;pQ:_g02W>!y_$;Q;dO3S;qO3S;rg02WiQ:_Q!yZ$!#:R'rQ;n!#:R2V!~41XQ!~F+!~52!|k/!#>%%WO!%p_$!~M'S;sQ2_Q!|GD!#v4EP!s+6!'_j&O1S;t!s1,u!xO5v!#:X&v!|X%wg02YNQ;p!#Hq6u!#I4;!t?$2O3Q;dO4S;x!#:0/!ub%!s2&!#4<<;k!#3q,!#3`$!v<'!#Ht5!#Hw$bO1S;yO1S;z!uL+2S;{!#449!#:@0wO2S;|!#:@2TO2Q;|!#:@3w!#:@Ax!#:@'}!#:@/wO1Q;}!#:@W:Q9s!#lf%NQ:9!#:@/Q!#:@56!#:@-~!#:@,!#:=+UO2S<0!{/1[Q9z!#;G$!#:W+!{'8~!{''t!{'&<1!#I3B!#<P$S<2!#I351!#:U27O2S<3!xs&O4S<!#ly3;AQ:S!#L#$!}#,yQ:;!|g$S<5!yK,NQ!xt%!&\U%2V!#:&8;pQ;_Q;qO3Q;k!#:&'EQ;^Q1E!$c5+W!wu,!uk/!tp8!{4&mO2!tx+!tgK!#kP/!#_{%6!#^|$<6!t_b9]O2S<7!#?o$<8!te[<g02Z:!y/&<6O2S<9Q2OO2S<:Q!#<m38A!u<&!$3\%<!$`T%<<O2S<=!#ox1!#eq$T!s1%!#KS&!t%$>O3S<?dQ<?!#ox%1m!#9e2!#ou0!tE&8!t=&@O2S<A!#p$$!#o{'8AQ<!$;P%<BO2S<C!wG2<;!t35f0!#cf&!sU-!#:o$<=!#:\'!v=&;O2S<DO2S<EQ:aQ<;g02[\!v-'Q!#os$7!#mU+8u!#os/v!#nd$<F!$QHCuQ8vQ8x!#n\1iO4S<GQ<F!$Du5!~h$H!$Du1<HO1S<I!tE&J!tEC<HQ<I!x&&<I!#p'3MO4S<KQ<J!uW-{!#oy-8|!#oq$<L!uWD{!sS$!#rL$|!#oq221O4S<MQ<L!#ot+:j!#ot':kO2S<N!#otA:jQ:k!#p|&kO2O<f!v^$OQ<N!$}/5:O2S<PO1S<Q!#nm+<PO1O2S<R!sQ0?O2S<SO1S<T!sQ-!s7$!wL$V!#pG;AO2S<WO1S<X!s`-!%B1$<Y!#pJ/^O2S<ZO1S<[!sQ-Z!sQ%\!#pP/!#oG$S<]!#g2+CO2S<^!#pV2!%[[%<!$S=1S<`!#p\%D!sG&a!sp,!{T$b!#pb2F!#pb5S<c!#pe+!s]$d!#ph/EO2S<e!#ph2FO2S<f!sp3g!#pn2G!$jp3<h!$E]8GO2S<i!#p~0S<j!#q%eQ!v<&k!#q+/R!#q+2R!sM&l!#q/'!s8'm!#q/+S<n!#q2%R!#q2&S<o!#q5+<!sW$pQ1oQ<m!w3&S<q!#q;+S!sz&reS<sQ<rQ:wQ!#m@&Up!$=W&K!#m@7TO2S<t!#m@%T!#m@~!#m@~S<uQ!#5d$!#4C$!#37$!~>/<QQ<RQ<TQ!}I2<XQ<YQ<[Q!|W+<]Q<`Q<aQ<cQ<dQ<gQ<hQ!yKb<kQ<nQ<oQ<qQ!wi%!$hC~!$hCx!#qD38AQ<E!#;x'=O3eQ<>!#q<3<:!sU-6!z}+vO3eQ!#q,&]@S<wQ!#?S$4S<xg02]l!s6&!tD,<xQ<v!#Nx2W!#A`P<D!#CA%S<y!#A]K!#q5HP!#Nz04Q!#N]+!#NR'<z!s95{!#Ne%<{O2O3S<|Q;5Q<w!#aR+14Q6LO1S<}O1S<~!#NX+!st$!#q%9t!#b@21PQ1lO1!#be-3H!#q3'=0!#O=/!vl;!vS%!#Hk'!vr&=!#R\,!vi'!#O=2PQ!#O,/=1!w08!#O,1<|O2S=2!#O,2{O2Q=2!#O,2<|!#O,@!uY$O4O2S=3!#O,-!s^$=3!#O,V9{Q:;!#O,$;>Q9y!#O,-!z1+!#O,-!&aA,S=4!#O,7VO2S=5!t50<2Q9z!#P4$!#OG+!#O,6=!&Hk&!#M|$O4S=6!#b\B!#Q=$S=7!#O,5Q!#O,28O2S=8!|Q&O4S=9!|x4[!y+'AO2Q9vO4S=:Q;YQ;C!y5,OQ!xn%A!xn&W!#q>;<wQ<D!~u$Q<=!#b-/_NQ<3!z:$S=;Q!$<]5a1S=<Q1B!wA&8Q<BO2S=!sW$>O2S=?!#^00!wf&!#J30!sh'f0!#It%<CO!&Q~&!sg'!#Jr+<!se;!tO$!#Kg$!s_1!#^m-!sS/7Q<<!sT%S=@!#KA'!ud%AQ:aQ<<Q:bQ<<!#;=~!#;=u1E!s%,!%bY%2aXS=BQ7SQ7N!%bA$g02bDS=C!s1&mS=!+Y=$mO2Q7SO3S=E!%bj0]O2S=F!sc+cVS=G!s1%d!%''$O!}'+H!sZ'[O2S=IO3S=J!s9'YO2S=K!'W5$Q7U!wr$!ts$Q!tn1Q!tN3\O2S=L!sC'IQ7Q!sk2!%d/&O3!%B41!s+6Wf4!%c3,!s21!%cr43O2S=M!sY;O4!%B~3!sk74O2S=N!sk;S=O!~K%P!$71B!$5o9!%0EF!%cy$PQ1r!wn%Q!$7E&=R!sfA=QQ6v!%eO+S=SO7S=T!$7zB!s=9g02d`S=U!%3<W!%Ev-O6S=V!%xfIYQ8Jg02eDS=W!zt%egS=X!s|&74O3Q=QO3!t$'8S=Y!%h,`5!w8,5GO2S=Z!v[+[!t$aYQ6vQ!$<I+=\!wMD!%hR'!yS^!vJ%74Q6wO3S=]!%IN&!yNA]!tz$!$<n0!%i\F!s+$@i3H4__x!#7n$Hi3I4__x4!s4$IQ!#5<-!$=7'!}`$^Q1of!&;?%=_O2S=`Q8?Q2i!#Oq%=a!#P\$f3!#PY'!%j3$!#P=,=bQ1iQ1u!}m%cQ1of4Q1wO2S=d!s@$mf5O2S=!%<C-Af!${n$S=fO2Q1oQ=f!$>d8!s+5!%k@0H!s+$If0!#R-%U!s}&gp+02T!s8%!#RZ$!s@'hf2f3f\p!#Q>+!&/^$u!tm/!sZ&T!sZ&!%fC$S=j!t{&j!$?i~!$?i~!$?i$!#=S$!xo$kQ!$RR$7Q<u!#Mh3!#>@&Q=kQ=A!#>l&@!#uW+=;!s5&9bQ1B!#@v$fJS=lg02g2S=mg02g^S=nQ<3O1Q=nQ<=!#9n$S=og02hF!#Ak&!tH+=oQ=@!#Ml2X!#CT%!#Dm-!#Cr-!#CY$!#DT%!#l[&<C!#mW,!#CoA!#Mi6P!#MiD!#N87!+Pn$S=p!#Ml,=q!#N#3=r!s95s!#N:%=sO2O3S=tg02iiQ=m!#MN%!#N+-!sf$!#Mi+!$mD-!t<$!sA,!s\0p!#Mz+u!#Mz/!vzP=?!vz6!#Mz2!#M}$yO1S=v!u\+2S=w!wI8!#N&1=tO2S=x!#N&1=1O2Q=x!#N&2=t!#N&Au!#N&'y!#N&-!s^$=y!#N&WtQ9|!#N&%YQ:1!#N&/[!#N&58!#N&-zO!#N&6WO2S={!t50=7Q9z!#O1$!#ND+!#N&7z!}V&!#Ly$!$1]C!#P7%S=|!#N#4!#P:0p!%,v$!#MU%!$c{4<2!t]0!#68$9!#60%}!tb%!#P:/:QQ:S!#Oz'!yT%PQ!y,%B!y,&X!#vB6!#3k%Q=lQ=mQ=nQ=8!#3\%C!#FL%=?!#vW,2MQ7fQ1LQ==!#}g3!s%[5v!}l3!s$AS=~O1S>0O!${$$4Q!s6%1O1S>2O2Q!s@%!#Nd$E!#:b%!vZ&>3f0!#NW+!#o=&9?!#pW-9@!#pO$>4!%4zC?Q9@Q9B!#pG1jO4Q>!$cj,8!%7U/8!&9n%>5!#pDC9!sS$!#pD$!&9n4NO4Q>5!u<-G!#qS-9H!#qS$>6!u<DG!sS$!$a>$H!#qS32O4Q>6!%785=O2S>!':_&lQ5WQ>7O1S>8O2S>9!#qeA>7Q>8!tC&!sX%:O<f!vX$9!#qe5;O2S>;!$aQ->;O1S><!&881@O2S>=!sN0=O1S>>!$b}=BO2S>?!sZ0?O1S>@!$b}1_O2S>A!sN0AO!$b}2!#pa$Q!#pQ/!z?$!#pQ$S>B!$bv7!#RX%<e!#q02!%n4$!$bl:E!$bl1FO2S>C!#q&%!#o|/!$bb5H!%7NHHO!%7NJ8RQ1L!#7@%LQ8AQ9N!#ga&>0O2S>DQ!}V$!t/%>D!s1,!s<,!#3c$!sj%N!#Dc+!so%S>E!sw/!s^$!uZ3!#r=K!#p`$!#r:/T!#r:+=i!#r,'!#F/%>FO!$d62T!$d64>!wI$GQ1oQ>!#v4&!#q|+!#GV%>HeQ>HQ8>!ub,V!ub,V!sK&I!ub4!%t'+>2!%n7$>J!%f'$1E!sq,W!sq,W!sq&K!wN1!%;Z&>2Q7bQ>L!vg&Q7f!s3'S>M!ud0!s>%Q8!&aK&>2O2e!un0M!#I=$>M!ss'!uk$!td,X!td,X!td&N!uW4S>OeQ>OQ!#Ms/!#\7+Q=B!#Yw&!#[P%Q=G!s+$!#[9'ZO2S>PO3S>QQ7S!#Z?$!#Zq'C!s+$D!v_%!#\W&>R!#[/0`O2!t&:^O2S>!sY$T!sH'LQ=I!+4L&!#\=4!sl1=FO3!s:&>P!tk4!tU3_!tU+>S!uk,=J!t<4!#\fG!#[`&6!#[Z/5O2S>Uf6!#[N,>V!&A@1!st7=Mf6!si&6O2S>WO4!sk/!t4,!sT%N!sC2!t<-XO!%y;E!#\ac!,c-%2S>Y!#V6G>Y!&Tu+!zU%!#Y4&!%z4D!s=:!#\^V>Z!#\^1!#\[H!#\P&jUS>[!wM$X!#Y5&!&Eb$WO2S>\!#Y@$>]O3!u`'!~z$^O3Q8J!sk%!s]&>Z!s`'IO2S>_O3Q>Y!#]C,!v1C!$pZ_!#a+'O7S>`!wD[!#`6JX!ur36wQ>\O3Q74!ugN!xDA]!zX$!&H}g!#`u$!#dw+>a!su`!%o}%!ti'S>b!vUJ4Q8JQ!z'%>YQ>^!vJ-!s$/!#_[F!#_S$!#_K$i3J4__x5!s4$Ji3K4__x6!s4$KQ!#8r41zQ8kQ1of1!#9z&>J!#_]'!#;l-f4Q8Af6!#9u/!#;X&f7O2f!%_7-1zQ!$vr&!sV&!#`O'6!#`O+8O2f4!s\/iQ8Af!$?f$f6!#@m$1uf8!s0&!sW$!sl&7Q2Mf8!tT$O!&+g2!#`EU!s+$J!s+$Kf0Q7b!#<r+Z!#<r+Z!#<r%c!#>X0d!#;_$>cp!&%=&ZQ7fQ!s>'!#AG$!sb'ef2f3f5f6fXfap+02PO=p!#a,%!#N9,Y!sU&f!#PK+!t]%Y!t],!sJ'g!#A&4!v6%ei3L2H!#`8$Li3M2H!#`J$Mi3N2H!#`h$N!s+$!#ap~B213Ei3O!%ur&!#aj$O!s+$!%urf=>g02k8Q==!$X?'!vd'!ya%Q=>O3!$G&%>!#7:$!$J1&Z!$PaE<Q9x!#YV$<0Q:Q!#YV-!#Vp1!wh%9!#YV,>!,Ck$!#YV2XO2S>i!t50=|Q9z!#Z]$!#Yp+!#YV6!sy%!#XS'O4S>j!$$ZB!#[f$S>k!#YY5[!#YY2:!t+$:9!t&%l!#Y\2=7!#Y\5:!zA&O2Q9yO4S>mQ=5Q<8!#YN+Q!#YN%C!#YN%Y!$MB=l!,nI&>3O2S>nQ9TQ9UQ!%XX$!#Wd$2SO1S>oO1S>pQ!%Xc$>pO2O3S>qO2O2S>rQ!$%25nES>s!y3&!u&%S>t!s`$S>uO2S>vO!$Mu0>p!#3y&Q>pg02nb!tf$!sW$wO3S>xdQ>x!ys'pQ1!$$v0>s!$Mw0!tG$!$O6%>yO2!$Mt1>sQ>y!u?%2S>z!$%}1>t!t,5f0!sU&Q!sU-!$%s$>vO!$Mq0>tO2S>{O2S>|Q:aQ>tg02oH!v&'!#Yr,y!#Yr/z!#Yr%}!#YrCy!sS$!#Yr$z!#Yr3lO4S>~Q>}!#Yu,I!#\3/J!t8%?0!#YuCI!sS$!#Yu$J!t84PO4S?1Q?0!%>d5=O2S?2!%>d1?2O1S?3!#[D$?!#]ZC?2Q?3!tM&?3!#[D34O4S?5Q?4!#[G+<S!#[:'<UO2S?6!#[2A<SQ<U!$P6&UO2O<flO4S?7Q?6!#[2+>7O1S?!'4y&>8O2S?9!#Z{/BO2S?:O1S?!'4y,!s7%<O2S?=!#[%;DO2S?>O1S??!s`->O1O2S?@!#[+/aO2S?AO1S?B!sQ-!s7$CO2S?D!#[5/!#Zt%?EQ>CQ6GQ8F!#=9-S?F!#Z~%!#Ze$S?G!#ZJ+GO2S?H!#[62!#UK&!sm1I!#[9+!s]$J!#[</HO2S?K!$M@2I!sm5L!#[I2J!$M=3?M!#[L8JO2S?N!$M=1?O!$M=e!#YU%?P!#Z%/U!#Z%,hO2Q=g!#{d,?Q!#Yw%U!$L{'?R!#W2+=gO2S?SQ1oQ=!#?7&S?T!#Y}+!#YX%?UeS?VQ?U!%?83!#QX%!#QO'!#Q8:y!#GvF!$#f,!#G#:Q1z!x@&1m!#{M%S?Wf!&fM$uQ?W!#{[~!#{[v3!#{>3>sQ>|!#8/'vO3eQ>w!$J$3>r!sU-3!#95&?X!$r/&310S?YQ>nQ!%jD'>qO3S?ZO3S?[g031\!sD$U!s>$!tR+?[Q?X!#{H2Z!#>E%!#?[-!#>c-!#>8$!#?B%!#qu&>{!#rn,!#>NA!$quH!$JN7!s>->oO1S?\!#od'?!,MB3S?^!s95_!#{>%?_O2O3S?`Q9lQ?Y!#z^5!sd$!#zy8!t:$2O3Q>qO4S?a!#z|/!vVQv!vV6!#D;%!$Ix,!#zt/?b!vu8!#zt1?`O2S?cO!#zt1wO2Q?c!#zt2?`!#zt@!uY$O4O2S?dO!#zt,!s^$?d!$r#W5Q:N!#HD$=5Q;A!#HD-!#EX1!#HD$:!#HD,?eO!#HD6YO2S?f!t50>kQ9z!#IK$!#H^+!#HD6?eO2S?g!#GA,O4S?h!#HGB!#JW$S?i!#HG4!#JZ0p!#qf%?j!#Gi%O4S?k!#HJ3|!#HJ5;!#HJ+:1O4S?l!#J`+;[Q:S!#JH'!yX%RQ!y9%!+F+%2Z!$rD8?YQ>{Q?ZO3Q>v!#zk,1LQ>pQ>tO2Q!#M`-[!xB,!v5/!u:/!tg2<7!tgN!#FY%g033@!t@&YQ2QQ!'r#$WfqO6g034kS?m!sE-!sB$O4g036J!#OX+!+QV%?eg0382S?nQ?gO1S?of0!uZ$0Q1b!s+$!#;b&!yx%;!yx/!%T$%?p!'a8&2O2i3P1n!tv$Pg039NS?q!sj,!yW%r!s[$eQ5WQ1bO1S?sO2S?!vj$zQ!sD,!zh$uO2g03:9S?vQ?rQ?t!s+$ug03:bS?w!s4$rQ5]p-0Q?rO2O3Q5[Q!#Zt%oQ1E!'e$%p!s4%Q1Eg03;HS?x!&~_$0O2S?yO1!sK$!-#P$pS?zQ?e!tR$!#F[$eO2Q?sQ5Yg03;fS?{!#G>&E!#G`%5W!t80!s1-!%a`&!v?'!t0'|!#H{,S?}O<O6!#J/,C!#J//E!#J/%~!#J/CCQ9EQ:i!#J#1mO4Q?~!$r%5YO2S@0!$r%1@0O1S@1!tB%@2!tBC@0Q@1!u[&@1!#KK3QO4Q@!';e,:l!#K;-:m!#K3$@3!t5C:l!sS$!$ps$m!#K335O4Q@3!#K0+>=!#K0'>>O2S@4!$#<B=Q>!';4&!sX%5O<fmO4Q@4!$#<5!sH$6O1S@7!#Ib+@6!{}$@8!sQ0CO2S@9!#~;-@9O1S@:!$#?=EO2S@!$$C/@;O1S@<!$#?1bO2S@!$$C/@=O1S@>!$#B1!&mX%!#JS/fp!&Yr+@?!$#B7!&mA$Q?K!s],8b!$#8:H!$#81IO!'9Z&!#It/!$#55K!$#5HKO!&7]t!#|E$!#J^/V!#J^+>I!#c@'!#Io%@@!#}a3V!#}a4@@O2S@AQ1oQ@!$~f$!#}a-!#|I%@BeQ@BQ!%btu5!&[q0@C!#m@`4Q!'J3+sO2S@D!t$+E!$Mve!#sp%4Q77O3S@F!#vfG@F!#vf+5YO2S@G!$N%/!%cqA@H!uD$iQ1uf0O2S@I!'8G%!uV$J!#;;-f!&4;,S@K!{;%@K!tD$!$LN3!t&$L!$ur$Xf`p+02MO!$uo2!$&K'!s~-!$%:%@M!s~&!#Nt~!#Ntv4Q9I!#\b$6!#__%?oO2O9!#Ge$g03<KS@N!#?d'?o!'C%'4Q6|O3!%VS%!&=h&!#EF&pO2S@OO2S@PQ9!xU$QQ!#cW$23Q1=Q1AO1S@RQ1<O2S@SQ28Q!s4$Q6{Q@RQ!t@+\f0!t?-1~Q1Ag03=KS@T!sE&g03>OS@U!sM'Q1MQ1>g03?LS@VQ1;g03@5S@WQ1>!tr,>pQ8TO2O2S@XO4!s/%YO3O2Q2^!tk&Z!&nq,100Q@XO4!tv,!tY$Q!tT&!ur0!y;%<!y;,!t+%[g03@SS@\Q@XO1O3O2S@]!s{$S@^!#f5&S@_!%ZD2@O!&@0&!sB&EQ@!$/T$TQ!vW?Q9]!vX3!t}+9]Q!ud&!u\9!t_'!#f:$2;Q@\!vY0!#6X$<!#I0'S@`O1S@aQ2;!teD@[!te<@[f0!tdBi3Q1l!ti$QQ96Q6{Q6|Q6{!tD8f0Q@]!uXB!#jH$!sa/!ta/[Q@PQ@a!tb%`O4S@b!#P/$@SQ@bQ@bO3S@ceQ!s&$!uY'!s[$!uY+f0O6Q!z\3Q!zW$Q!zR%@`!z?'dg03B0Q@`!#rh$!xj$33O2Q9^Q@O!&Dm6@PO!&F?+_!yB+6!wLB[Q@Q!wL:!sA$@d!wM:`O4!ul$eg03CYS@e!tS%Q9cO3S@fg03D>!s6$!&EE-!tW-g03EdS@g!tV,f!v8+@dO5!w+&h!t3%!w0'h!w3$SeO!#i'$<Q@XO!%c&&@XQ@X!$XX+!s5$!#[;2^!#RC<!s+%yQ<0!#T\$?fQ=7!#T\-?i!#T\5!-b',S@iO!#T\6\O2S@j!t;7qQ;>!#S^$@kQ9zQ<2!s^/[O2S@l!sR'!#Tz6!t?%S@mO2Q:QO!$PsF;Y!t?&n!#Tw4>k!#Tw2>!uG$;AO!&5p6!sy'!#X,%S@o!tq08!zJ%;[!uJ/ZO2S@p!sb&!#U[1!#72%~!uJ%q!#U\%!#WH%@rp+01U!#S_%G!#S_%]!#_RA!#_U1!s%5!#_U-4Q<}!#_%,@s!#_<2!s$3S@t!#_L%@tO2O3S@ug03GPg03H<!#_5%!%f3-!sx$!#_P5<~O!&Ii'@v!#_K%!ug'!#^c2!s%$2[O1S@w!tY+2S@x!v6'!}t&]Q@mQ@\Q@qO1O3S@y!#W&+S@z!#_%/@uO2S@{!#_%1?bO2Q@{!#_%2@u!#_%@!u7$O4O2S@|!#_%-!s^$@!'r&$3HhQ1K!t_'!t|&!#3G$m!#3G%}!~k,!#60?q!#60&~Q@yQ1AQ:KQ23g03JWSA0Q1AO2Q28Q!s1$g03K@!|'=!s+$:1Q=5!~_%@pQ=|!~_/!{G2!~_%!,]$,SA1!~_8]O2SA2!t50@nQ9z!#3f$!~y,!~A7A!s~$3O2SA4!}A+O4SA5!~GB!#4u%SA6!~G5!#4x0p!%E<$!}b&O4SA7!~J3@!~x0Q9!#~%$<2O4SA8Q!#4S'!#3G0!~/&9KO2SA9O2SA:!#4V,O4SA;p+01V!xi&?b!t+'oO2SA<!'7k$HQ2_O5f0O4!#Yn&!#eO%@zO2g03Ki!#:v%!#9@']Q!yS/~O5SA!%yb$AQ@yO2SA>Q@qQ@qf1O7!#fL;!v}/!v,/!ud2:S!uF-!uC&x!u,'!}?&^QA4Q@\QA:O1SA?O3SA@!#c/5!tb$g03MS!uD$q!s7+O:!uX&A=Q!u2/f0O6O5O!$[%$!uR%Q1T!s1%Q@y!#;O&!s5&Q1AeO3g03Pd!vF&_Q!wF+!u%,A@Q!tl,!#a|$2;Q30!-PR+!x8%AQ3D!/#P$ABO3SACQ2;!#dq+`!#j5EQQ={!|v&lQ>k!|v0k!|v6?!|v/D!|v8^O!|s1A6!|s$|O4Q!}5,!|s8DO2SAEO2SAF!{m+!#<9C!#3-&!|m4!#3-0p!$\G$!|>&!#<64@n!|j1!/%[$!~y1!#?a1!#HI-!#WB&SAG!#=C,!zN'W!xK&I!zN,_QAFf0O3!#hb3Qg03RM!#A_'!#h+$\QA1QAAf4!#gw8AD!#RS$AD!#ge,!#g`$Q!#g[-!#4u$H!sQ$1Q?sO2SA!,\Y%!s<+5YO2SAJO2Q?vQAHQAI!s+$JQ?w!s/$H!#gI%AH!#gIA?z!u'$!#cX&A1!#fy&Q!#e{2>7!#dg->8!#d_$AK!#cPB!$b^$>:!#dW021O4SALQAK!#e~5]O2SAM!#e~1AMO1SAN!tE&O!tECAMQAN!uL'N!#e~3UO4SAPQAO!uW-?!#f%->@!#f%$AQ!uWD?!sS$!#dy$@!#f%39O4SARQAQ!$fW5!|Z$!$2C+5WQASO1SATO2SAU!#fAAASQAT!uX'!sX$VO<fqO4SAWQAU!#fD%?;Q?=!#ew/GO2SAXO1SAY!#dv+!s7%ZO2SA[!#e};IO2SA\O1SA]!s`-!s7$^O2SA_!#f'/fO2SA`O1SAa!sT-!s7$bO2SAc!#f1/!'&@%Ad!#e$+K!&JO4M!$1k6Ae!#f>%!&se%AfQ8l!s`,>E!sV3g!#fD+LO2SAh!#fG/MO2!$2@2N!tB5i!#fT2!+;$4Aj!#fW8OO!#fW1SAk!#fZe!$IP%Al!#f]/Z!#f],cO2Q>e!$2=,Am!#fS%Z!$2='An!$bI,!+<O%>e!#67'o!#fV+[!t>&peSAqQApQ@HQ!#aC&\fdp+02Q!#aC:[!#:@-!,=|%Ar!#aC~!#aC~!{Z,\!+s`$TO6O8Q?mQ1K!#@h'?nQA3O1QACO3Q2Qg03T2SAs!s_'Q1}QA1O1QAAO4O4g03UO!#?d'?nQAEO1SAt!#?F0GO2Q!#?;$uf_f4O6!+yS$!#:\+tQAuO3O2!#w<'!ty%!sl0!#;h-A!$#=+ABO3O2O1SAv!#Ad%EQAv!w~+!'iQ,>!&ZQ/>!+0@%Aw!#67C=Q>>Q@5!#8h14O4QAw!#8e5`O2SAx!#8e2xO1SAy!tB&z!#8eCxQAy!#63&y!#8e3XO4QAz!tJ,@;!#8b-@<!#8b%{!#xtC;!sS$!#xt$<!#8b3<O4QA{!#8_+AX!#8R'!#7&$|!#8JBXQAZ!u='!sX$}O<ftO4QA|!#we5EO2SA~!#v6-A~O1SB0!$w{1JO2SB1O1SB2!sQ,!s7%3O2SB!'hh<LO2SB5!t0/B5O1SB6!#wh1iO2SB7!sN07O1SB8!#wh1!&XT%!#7;'N!#8Z4!&WT%B9!#wr7O!sg2OO2SB:!$D32!%g`%B;!#x4:O!#x41PO2SB<!#8n2QO!&\4AR!#xAHRO2SB=!#xDs\!v&%!#8e-]Q!%j;1]!v$&>!#xQ'!s8'?!#xQ3]!#xQ4B?O2SB@Q1oQB!'5B$!#xQ-^!sq&AeQBAQ1!$sq0!$s<+KQ7T!$p~%!$p|+SBB!%NeC=Mf3!$o_,!s2-SBC!$ps1!sA-D!#yne!$oO'SBE!%H-M!$g[W!+E?'4!s%E!$@U+!#_s5BFO2!#z&/!#yP%HO2O3SB!#yR&SBH!$heH!%Ip%!$l<$W!sz02P!sz%I!$i++77O3SBJO3SBK!$i4/!$i+LSBLQ!y]+!#zv$1O2SBM!s3$mf3O2SBNQ1iQBF!#zs$5HO2SB!~d$P!},'LQ1Lf3!tq$SBQ!$h}$!#t-,SBR!#{83!#{>'!$g5-SBS!#A,$!'i-$Q1Nfgp+02Vp,3GLO!+4]&!tE,!#uF'!+|z,SBTO2SBU!#A6~!#A6w!uM6!/<S/O!+Id52AO2SBV!#=b1BVO1SBW!#=b$BX!#<SBBVQBW!#;K%BW!#=b225O4QBX!tJ,?A!t=/?C!t5&Y!t5C?A!sS$!$:y$C!#>q3YO4QBY!$[z5FO2SBZ!$[z1BZO1SB[!#?-$B\!uYDZQB[!uY'[!#?-3=O4QB\!#Pg5!{S$]!#Pg-B]O1SB^O2SB_!#?CAB]QB^!tC'!sX$`O<fuO4QB_!#?C5!u^$a!#=i/aO1SBb!#?C1KO2SBcO1SBd!sQ-!s7$eO2SBf!#?C;MO2SBg!t00gO1SBh!#?C1jO2SBi!sN0iO!%8F2!#>W%!#>J/fp!#>J,!sl$k!#?95!#?W$QB<!s`,<l!#>w:P!#>w$:z!#>j%!#=m/!#>`5S!#>`HSO2SBl!#>`s]!#>`4^!#>`2!#=[&m!#>`'!s8'n!#>`3^!#>`5!,l3%Bn!#>]3_!sn&oeQBo!#7~+!#>7,!#=AD!#<lD!$~j@YQ76Q!$7Q+Bp!#=c~1!&t-43Q6O!,ue%6!+\tK!#<Z$BK!#<A%q!$^C0!$~JSSB!%m&,BMQ1if2!$82$Bs!#<G%4O2SBt!%^v$6!#]P%1L!#<9%4Q!{]$2Mf!&Yz-BuO!$8b-Bv!+mD3!#<LBw!#<L$!'~Y$Q1Nfhp!&/s&Wp,4SPHIO7p!#<R'!t^%!#:''_!tK/x!tZ/!tW$!#<\~!#<\y!uW2!,ek/!uT2g03W6SBy!#VI%c!-0B1p!$G;$!,ST,Bz!t&0C!#AG0{!#V8;!&9X%B|!#V;'SB!,iJ'!/C@$p+01@Q?q!,7M&LQ3OQ5WQ1aO1SB~O2SC0QB{O2SC1!sG&B{!uF-3OO2SC2O2SC3!sj09mO2SC4!sb&5QC2!uo$XfSC6QC1QC2Q!s<$!#i~,i!#i~/i!s=&?xQ1i!,6C%!$RA0C7QC0QC4g03YNSC8!|6,!s%,L!$R3:!s1-!#F5&5]!$Sa$Z!'7%$!s1$WQ1L!tK&!#wh&^!}O$PSC9!x#$O!#=+%3OO2QB~Q9mQ!$ScM?|Q1aQ9!$O}&9mO2O<OBQB{QB{!#>-&{O2O<Q?xQC!'S@$!#Au+!+er/?<!#Au$C:!#AuC:!sS$!#Au$<!#C+36O4QC:!#Yh,!#\;/@!#\;%C!'dXC@=!sS$!#Yh$!+eU4ZO4QC!'dX6GO2SC!'dX2C<O1SC!'dX%C!'dXCC<QC!$~:&C!'dX32>O4QC!'dX6IO2SC!'dX/C?O1SC@O2SC!'dXBC?QC!#n5&!sX%BO<fvO4QC!'dX&AYQA[!#Bb/LO2SCCO1SC!'dX,!s7%EO2SC!'dX<NO2SC!'dX/CGO1SC!'dX2kO2SC!'dX/CIO1SC!'dX2!#B'/<p!#BM5!#Bn$Q:z!#ZS2!%Ov$!#BW:Q!#ZP1RO2SC!$wZ&Bl!#Bd@T!#BdHTO2SCL!#Bds^!#Bd4_!#Bd2!#Ab%CM!#Bd'!s8'N!#Bd3_!#Bd4C!,Hw%CN!#Bd3`!sn&OeQCO!+gz,!+Do77W!#YA/CP!#B~Lg03[;SCQ!#AjT!#V_73!-S5$!s3%9m!s3$76Q!#VY'Q7\O7!#A<M!+cc,BM!#9]+1Lf1!t:$!t2$!s8+2PO2Q@KO2SCR!%?u$!#@U9!+ck&!#=Q0!/,Q/SCS!#@9,CTQ3O!+@q$aQ1Nfi!+B:'!tb%C4!sp0`!sp1U!#By'CU!#<11!#po~!#pozC3eO<!,QG$!#oC%cQ?nQB{O1QB}O3Q3OQBzO4Q!#@x'd!-VG:p+01d!-?#/3SCV!vj0!-hk/SCW!#A'5<_!#@v+CX!#@v'3f2f1p+01E!#@v0KQ5WQ1]O1SCYO2SCZQCWO2SC[!wk'!$X+,Q3!ye$\O2SC]!sj01j!&Dj$C^O2SC_!sj&`QC\O2QC6QC[QC\Q!s7$!#@y=C7QCZQC_Q!#@T^C9!v~$K!#?w&KO2QCYQC^!#?wR]QC!#Vj&C^!#?w%CWQC!#Zw&CW!#?w'\!#?w0@!%ks/@!'|B%Ca!#>hC9!sS$!#>h$!'|B327O4QCa!#t,5cO2SCb!#]I1CbO1SCc!tJ&!'PtCCbQCc!uP'c!#@43[O4QC!'Pt6HO2SC!'Pt2CeO1SC!'Pt%C!'PtCCeQC!'Pt&C!'Pt32?O4QC!'Pt,B1!#@#'B3O2SC!'PtBB1QB!%:>&B3O2O<fwO4QCh!#[z+B]!#>W'B^!#[e1MO2SCiO1SC!,=i'WQ!s7%kO2SCl!#@%;OO2SCm!#?Y/!/@y$!#?~-lO2SC!'Q%/CnO1SCo!#?~1!#?\6fp!&Z6+Cp!#su7!&[P$QC!$li,=i!#@1:R!#@11SO2SCq!#@1%CL!#@1@U!#@1HUO2SCr!#@1s_!#@14`!#@12`!#?A&!vW%!#?>&s!#@-3`!#@-5!/C8%Cs!#@-3a!sn&teQCt!#@-<!#?qNQ!#?llJ!#?l,C^!#?l~!t:$!t2$Q!#?ZW!,hF,SCuO2SCv!s8/wQ3K!#?]$bQ1Nfj!#?]2_QC!#[>%CT!sQ$!#?6~!#?6{]!#?62dQ?nQCWO1QCXO3Q3KQCV!#?6-e!-}4:p!,h\$!s9'!-|l2p!#51$!-|l3p!#NL$!s>/8M!s4,!/gO,8O!sc71^!s{:I!s>%!-},7SCx!xy0!/xd/SCy!#@w5>B!#@w,z!#@w'4f3f2p+01J!#@w/2~Q5WQ1dO1SC{O2SC|QCyO2SC}!sG&C!-H',Q2~O2SC~O2SD0!sj01!#{&,6!'Bx'SD1O2SD2!sy%D3QC~!#A-%}QC~Q!s7$!#A-A|QD2!#A-b2~!u]$]Q1E!u8$QC{QD1!#A-RdQD!$G[&D1!#A-&yQC!$3c&Cy!#A-'~!#A-0AS!#?j-AT!#?b$D!%PNC!$Cv$AV!#@~18O4QD4!#@~5dO2SD5!#@~1D5O1SD6!tB&7!tBCD5QD6!u]'6!#@~3\O4QD!&|E,A\!#@q-A^!#@i$D!+BACA\!sS$!t5$A^!#@i3@O4QD8!#@i,c!#@i+eO2SD!&/&BBcQB!%4L&!sX%:O<fxO4QD!&/&,C!&,q+C@!#@l1NO2SD;O1SD<Q!#?h'!s7%=O2SD>!#@l;PO2SD!&-s/D?O1SD!&-s2mO2SD!&-s/DAO1SDB!#@o1!#@8/>G!#@Z5!&&N%Cq!#@Z,h!#@Z:S!#@Z$<t!#@M&r!#@M@V!#@MHVO2SDC!#@Ms`!#@M4a!#@M2a!#@M0!#?]%DD!#@M3a!#@M4D!$TR%DD!#@M3b!sn&EeQDE!#@M~!#@MV2}!#@M,D1!#@M~!t:$!t2$!#@MX!-py/SD!-Ox,SDGQ2~!#@J$cQ1Nfk!#@J1D2QCv!#@J%w!sQ$!#@J~!#@JzD0!#@J2eQ?nQCyO1QCzO3Q2~QCx!#@J-fQ3?Q5M!ve0!-SP/SDH!#r7;!&:6&!#>C&D!+w''!05l%Q!#X90?Q5WQ1^O1SDJO2SDKQDHO2SDL!sG&DH!#X9-?O2SDMO2SDN!sj01j!0,H$DOO2SDP!sj&QQDM!#>1$DLQDMQ!s7$!#>1@DKQDP!#X9c?!uN$!#X9$?O2QDJQDO!#>1R^QD!#qw&DOO2O<SDROBQDHQD!&Bt&DH!#>4$w!uT$M!$_l%DMO2O3!#>B/~!#=--B!+&'%DS!#;oC~!sS$!#:g$!+&'329O4QDS!#>J5eO2SDT!#>J2TO1SDU!tJ&V!#>JCTQD!%h'&DU!#>J3]O4QDV!#XJ5!y\$W!#XJ1DWO1SDX!#>_%!$7&CDWQDX!tJ'X!#>_3AO4QDY!#>_+C!+&@+CEO2SDZ!#qCBCQC!+&@&!sX%[O<fyO4QDZ!#>_%B2QB!+&@0!{A$\!#=H/\O1SD]!%F$=QO2SD^!sZ0!|y$_!#>L1nO2SD`!sN0!/&<$!#>I-!#>#/?S!#>I5!%fq$Q<t!#>I+>I!#>I:T!#W}1UO2SD!,r@&!#=c/!#>V5W!#>VHWO2SDb!#>Vsa!#>V4b!#>V2b!#>V0!#=f&c!#>V3b!#>V5!+{N%Dc!#>V3!s8%SDdeQDd!,Rw,!$4ns!$3wD!$H},!#?@\!#X^%?O2!#?5&!{N$e!#?83!,6^85O6SDf!$IHT!#?]2!#?`$BNQBP!#><&PQBR!&1Z$!zG/!#?c9H!#?i=d!#?Z-gO2SD!,QU-Di!ut$p!,6V'Q1Nflp+02[!$IF%!$3r&!tf+DF!#3v$DG!sa$!#?|~!#?|{N!#?|2fQ?nQDHO1QDIO3!#?i$!#?|-g!#U=/!%jo/!%k51!s+$3<!$QG<!#Ut$j!#Y3,!$4>'Dk!x%0G!#A,0l!#A,58!#X@,D!,R|'!0Ok%S!#@{/DjQ!#@s$nQDlO2SDo!s?'l!#@s,DjO2SDpO2SD!sb2!|$$r!sb&sQDp!#@k%oQDpQ!s7$!#@kAnQDr!#@kbDjQDj!#;b&j!#@k'!#@&$lQD!-?5&Dl!#@&'p!th$!#@&$p!#@&2Ba!#@&/b!#>^%!+|\CBa!sS$!#@&$b!#@&3:O4QD!,O9,A!-Dn/A!t5'u!#A9C`!sS$!#V&$!t541^O4QDu!#?m5KO2SD!,PH2DvO1SD!,PH%D!,PHCDvQD!,PH&D!,PH32BO4QD!,PE,Ci!#?m+kO2SDy!#?mBiQC!'R9&!sX%zO<fzO4QDy!#?m&dQBf!#?m/PO2SD{O1SD|!#>l,!s7$}O2SD~!#?s;RO2SE0!#?K-E0O1SE!#q22oO2SE2!sN02!#?s3!#?Q/@A!#?s5!%\'%Da!#?s,K!#?s:U!#?s1VO2SE3!#?s&b!#?s@X!#?sHXO2SE4!#?ssb!#?s4c!#?s2!#>t%E5!#?v'!s8'6!#?v3c!#?v4E!-}E%E6!#?v3d!sn&7eQE7!#?v~!#?v~!#?v3!#5/$!#?k3!#?Pyr!#?Pj!/~h/SE!&u\-E9!uK$p!,Lp'Q1Nf!zU$\!#?M8rQD!/DZ%Di!sa$!#?M~!#?M{q!#?M2gQ?nQDlO1QDmO3QDjQDk!#?M-hQ5D!#qf+5tp!$?K$Q!-xc7!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO!-{9,!s$=SE:O3SE!%^S0H!zC1<!#Aj5@?!#Aj+E!%Sn'!0ib%\!#Aj/5DQ5W!-R@,!s%~!s%~!s%~!s%X5t!#GD@!s$~!s$~!s$/SE>O1SE?O2SE@QE<O2SEA!yj&E!%f6,Q5DO2SEBO2SEC!z501jQ5BO1SE!sG$E!sj&FQEB!#HE$EAQEBQ!s7$!#HE@E@QEE!#HEb5D!s%$]Q1E!u%$QE?QED!#b2QE>QE!sk'ED!#y=%E<QE!$S8&E<!#y=&EB!#y=1X!#Gf/Z!#Gf$EG!#GfCXQAZQA}!#Hm1;O4QEG!#aq5gO2SE!'t-2EHO1SE!'t-%E!'t-CEHQE!'t-&E!'t-4_O4QE!'t',B5!#Hu-B6!#Hm$E!%DYCB5!sS$!#KH$6!#Hm3CO4QEK!#Hm+D;!#Hm'D=O2SEL!#HmAD;QD!$U>&D=O2O<f{O4QEL!#Hj%CDQCF!#Hj/QO2SEMO1SEN!#Gc,M!#>?$O!#Hg;SO2SEP!#H?/PO!#Hd120O2SEQ!sK0Q!#Hd3!#HB5!#EE$!%|D%ERO2SE!#aq6!%}X$QE3!#H|,N!#H|:V!#H|1WO2SET!#H|%!#H1/!#H|5Y!#H|HYO2SEU!#H|sc!#H|4d!#H|2d!#aq0!#H1&V!#Hy3d!#Hy5V!#Hy%V!#Hy3!%AM$SEWeQEW!#yI_p!#H7B7\!#H:@!$mR$!#yL15CO2!&m7+!#y6Y@JQ5Rf3!#7m%C!/5\,!#yE$5!'_j%!#H+9!#G~%EE!#@a/f!#Go-XO2SEY!#Gq%Q1Np+02[!#y11EEQE!&lA%E9Q5D!#Gd~!#Gd|EC!#Gd2hQ?nQE<O1QE=O3Q5DQE;O4g03[_!#Gf%iQ1!%M7&!v_$8PO2SEZ!#D358c!#D3,!%H0'!1#8$p!-~X$!#7H']!#[j/^!#8W%!%$^D]QB^QB`!#9s1<O4QE\!#9s5hO2SE]!#9s2]O1SE!tB'_!#9sC]QE!$2{&E^!#9s3`O4QE_!uQ-g!#9s/h!#9s%`!uQDg!sS$!#9s$h!#9s3DO4QE`!#9s,\!#9s+]O2SEa!#9sB\QD]!#9s&]O2O<f|O4QEa!#9s&jQCl!#9s/RO2SEbO1SEc!#8r,!s7$dO2SEe!#9v;TO2SEf!#9Q/f!#9v3!}2$!%&t/Eg!#9v3!#9<5!#6B$!'2y%E!$3_2!#9s$!#:<$QET!#9s,g!#9s:W!#9s1!~n$i!#9s&U!#9s@Z!#9sHZO2SEj!#9ssd!#9s4e!#9s2e!#9s0!#9'&k!#9s3e!#9s5k!#9s%k!#9s3f!sn&leQEl!#X\/1!%B84!'6N,9oO2Q=K!'58'7!'6}+!-OE7!$gW-!%BL%O!%B@-O!-,1`>YQ8J!#:N&gO2!%%v2!%&zW!'e&,1P!#9^'m!t&J!'&k,!$7Gk1QO2O3!'-i&t!wO+>Y!wA%!#=R&!%A^'EmQ77O3!%,#+!#wV96O6SEn!#_+YI!#_25!#5w%Ef1Q5gO!#>6$uf3O2Q=e!$8X/3!uK$Q8AQ9of!/@=%LQBQQBuO2O2f7!#_dMI!#_j=g!#XM-!#>v-oQ1R!#>t$!-0R$Q5W!#5Y+iO2SEpO1SEqQ1NfKfop+02^O8p!#?=-1LQ1R!u9%!sd0hO!+uW$2QE!07A%1LQE!07D,!tI$!%,S~!%,Sx!ul5Dw!u]%Z!u],Z!u]5O<!1E0$!#@D%iQ?nQEZO1QE[O3!#@/&O4g03]!wz$j!/zUCp+02MO!/zX,C!1&82SEr!#A%&NO2SEs!#A%593!#A%,tf~f8g03_?SEu!#?U+1UQ1?QEtO2O!-jt+3O1SEvg03`fSE!,'O$E!1V,$12!z]$2pSExg03aUSEy!sF/0!'4P&O1Q!s@$!|L$!s7%g03b<SEzO4SE{O4SE|Q1ig03bUSE}Q!sn112?g03c@!%+k$cmQ1EQ3!,CX'!}F/f1f0!s0+2Q1jg03dU!&Z'%E~!tE$e6SF!/>H$2n0112?0003001012<!s'$!sg-F0f0f!xK$OQE~O1!sW9i3R2x'!sB$p!sB+3R!s'$pB!%0%,F1Q8AQ2Mg03eWSF!'Zo$EQ!wI'!/@,$!%0]1F3g03f4SF4O9O2SF5!vi7f]p-0!s%%g03g;SF6O4SF7O4SF8O4SF9Q6xg03gYSF:!vy2QF5!sp-hL!#5,'O1O2SF;QE{QF8Q!s^$!tD-!s-+F;QEzQF7g03i9p-0QEz!tX%QF6!v\%!uF/g03i[O4O8O8SF<!#4o2!0TO/SF=!zS,!{76O!{7+O2O1SF>O2SF?Q1LQF!&;F-F@g03jQ!y:+!ul,!y|'QF3QF5O4Q1Lg03kL!yv2!w|'QF2!sP$4g03l7O:QF=g03l^SFA!sk$=O2QF!&1/'f0O;SFBQ3CQ3CQ!sI%3CO2O=i3S5lemmapB013Sf9!#H`+C!'`C/C!'`C%FC!#H`B!%/H$C!'`C12=O4SFDQF!#L=-!%z:/B!%z:%FE!#IjC7!sS$!#Ij$8!#Jy3aO4SFFQFE!uB-!'`I/C!'`I%F!#`DCCG!sS$!#~X$!'`I4EO4SFHQFG!#K#,{!#K#+}O2SFI!#K#B{QD}!#K#&}O2O<f}O4SFJQFI!#K&%D<QD>!#K&/SO2SFKO1SFL!#I~+!s7%MO2SFN!#K&;UO2SFOO1SFP!s`-O!z\%Q!#K0/!{]$RO1SFS!sQ-R!sQ%T!#K6/!#]m%FU!#JZ0!+PV2FV!#K/%!#KM%FWQEi!sV-c!sV3X!#K5+XO2SFY!#K8/YO2SFZ!#K8&j!sc3[!#K;2[!%x:3F\!#K>8[O!%x:2F]!#K>e!#Jc%F^!#KA/f!#KA2f!#KA0!#JQ%F_!#KA+SF`!#KD%f!#KD&SFa!#KG+F!0Ie%F!$s?$O2SFb!#KJ+!''z$SFceSFdQFcQ!#:T,Q!%f69=O!%eg1=M!#JaD!$$\D!%No~!%No&76Q!#Jc4!#_}E!s[+!'MuZSFe!vy1MQBsQ=eQ1if3f!0+4%Bv!$%#;!#HG=SFf!%Mt$iQ3!xv$hQ1Nfpp!-MM&_p,2AF!#G]'1iQEoQ3C!+++~!+++yQEvQEwQExQE|!u>$}QF9Q6xQF<QF?QF@QFBp,1!s&$!#:y$p,1BO2O=!#:q'!#9m$!#8a$!#7U$!#6\4FLQ!#641FPQFQQFSQ!#5B'FUQFVQFWQFXQFYQF[QF\Q!~wbF^QF`QFaQFbQ!}C%FeQ!xK+!uO$!xL:B!xL1!ul%!+1S~!+1Sx?Q3Q!#Kf%jQ?nQEsO1QEtO3!#KRKErO9!#</%F>O!&%'&!#A4+!&%'-Bc!#?Y/e!#?Y%!%1<C!$nI$D!&:m2?O4QFg!#?N,!'Ez/C!'Ez%F!/]]CCI!sS$!#?N$!'Ez4cO4QFh!t5,D!&:R/D!&:R%Fi!t5CD?!sS$!#?R$!&:R4GO4QFi!#@Z+Eb!#@Z'EdO2SFj!#@ZAEbQEd!#fr&dO2!u4%@O4QFj!||'|QD~!#@Z/UO2SFk!#cW-Fk!#cW$!#@Q9WO2SF!,]E/Fl!#dU34O2SF!%3d/Fm!#dU3!&6:$QFZ!#dU2!&5;%Fn!#dU7!'Z>$!#?n+ZO2SFoQ!%L^1!%}U$SFp!#do:Z!#do1[O2SF!%3V&!#?q'\O!&$3A]!#dyH]O2SF!%3`tg!#dy4h!#@^2h!#@^0!s5%SF!%3`4h!#dy4F!%3`%F!%3`4!+@/%FteQFtQBLQ!%wv&kp+02jQ1Nfrp+02a!%wvC!1+e,SFu!#[h~!#[hz!uJ5L!#Qu-!%ws-C!'0E/C!'0E%Fv!#4RCCQCEQD[!#5Y1!~<$v!t,-!-{'/C!-z{%F!&8eCCn!sS$!#5Y$!-z{4dO4QF!&8m,D^!#5Y/_!#5Y%!$OrD^!sS$!#5Y$_!#5Y3HO4QF!$Or,FK!#5Y'!#Mp$!$OrBFKQFM!#:+&M!#5Y&AO4QF!$Or&ENQEO!#5Y/VO2SFz!#4[/z!#5Y?XO2SF!-Ok/F{!#5Y35O2SF|!sK0|!#5Y3!#4z%!#4m/!}\$!#4m&}!#5Y7!#5w$QF!%$;,B>!#5?:[!#5?1\O2SF~!#5?%F!%$HA^!#55H^O2SG0!#55sh!#554i!#552i!#550!#4E%G1!#553i!#554G1!#55$G1!#553j!sn&2eQG2QBrQ!%p_&lp+02kQ1Nfsp!&-<&b!%p_Dj!#5;,G3O!%p_~!%p_~!%p_<M!#n08!%p_&mJQ30Q24Q!/6U'5IQ1NO4!s=31Lp,1B!/l[$G4!s5'66O2SG5!sU7Q3CQ1jQ9h!vz%6!s9&>pO2SG7O4Q3DQ24!$Iy&SG8!082'n!u70!0EG/SG9!#bG5:p!#jX+G!'L6'!%q_$fj!#7+,i!#7+/k!#7+$G!%kVC!$]a$Dz!#831AO4QG!%kN,D!&0c/DB!t,&!/TXCDA!sS$!#6|$B!#833eO4QG!/TX,E0!#83-E!#u1$SG=!t5CE0!sS$!#E^$1!#833IO4QG=Q!%lH4TO2SG>!#8@'5WQG>O1SG?O2SG@!#8HAG>QG!%$<&G?!#8H&BO4QG@!#8H&cQEe!#8H/WO2SG!%8M/GA!#8H?YO2SGB!sW0B!#8H3!zi$C!sK0C!#8H3!#7i/B@!#835!&Do%F~!#83,m!#83:\!#831]O2SG!+:,&G0!#83@_!#83H_O!'@jti!#804j!#802j!#800!#7@&E!#803j!#805EO2SGFQ1oQGE!#833!$+O$SGGeQGGp!%9Uh!$?T[!'@+VBG!$`i0!#_>E!'BR'!%:?'!%:A[BsQ5!'hg&BO!#8_$f2!&-N'!-;p-GHO2SGIO!#{v&G!/,l,f2O2!+,6$!zc/p!$@c6!t=+G!%l70!$t$,SGJO2SGK!t9,!#sQ,SGLQG5!#H`$!sq+6Q!sT'GLQG7!y9%i!{S$!t%%Nftp+02aO5!v5$u!sb,5I!tU0!2#&,SGMO2SGN!tU,!#9V,SGOQ1N!tU24Q!sT'GO!ts8!sD-!ts/!#>{~!#>{wg03o7QG8QG!+&_+3eO;Q5?Q!#=4%!#]%%nQ?nQG9O1QG:O3O3g040YQ!0Nd,oQ?!#=[0!1Ic/O1SGP!#=]5B9!#=],QfgO6!0Oc,!tI&oQGPQGQ!tD&2!']a%3!0ZI%!tB0P!#>w0R!t@7j!t@-!%t_'!2M6%`O;!0Gx$!tI%30!ul$RO1QGSO3!0H0'!sC%1!uh3Q!uh1!tK6<m!tK+O3Q1Ag043kQ1Kf0Q2QQ!&d<&20Q1}!sz&!0Yl-1!sr0Cp!t5$4SGTfCO5!$G}$!so%!$h='!#}=$GTO2!s'%!13<-2hQ1!$F%%!tH,1!tH,!%ws,O1SGU!%YM0F!w$%VO4SGWO2Q1!0Gi%f2!tO/f0!t%,2!t%,T!uK<=g!uK'X!t}1pB013Pf0QEgg045VSGY!u%+GUQGVO4O6!tQ&1!uz0EgQ!tp$!ur5FR!u,,3!u,;3!u,,U!v01Z!$hQ0@!v0%[O4SG\!u3:!'eP$j!tx+!vK0Q1bQ!um3!&|9&!#@_&3!w1%1TQ10!sv$O!&}#$PSG]p+01k!xa'\O2SG^Q!vD+3QGZQG[!/[T&10QG^!#F9%!+xe&@M!2U^'SG_g047:f1!uq&X!#60-`O2g047ZSG!+?F&1QG`O3SGbQ2vQGbO1O2Q!sC+!/ZH%2!$95,SGcO3SGd!sU$d!$-6%!2Vv&!wA+8!wA,!$7:,SGe!yK2FnO2SGfO2O4Q1}f3O!2W34!/[\$2YQGeQ!/[\$FnO2O3f3!#7^$!0p3+f3QGeO3SGg!'Lf%Ar!vA,!t[%!2Dw,SGhf!2Y37!u;+;!u;,!2Bl,SGiO1SGj!#4I0n!yY%k!u>%1!u>=\QGi!u>&!&KD$SGl!2Yd+i3T2HipB113!2gu$!'&d&ArQ!&st,!3/^$!u\$@!t50!t\&?!t\%mO2!sG$TQ1@!/e8$!t^/GlQG!#;B%!zI%2a!'oZ+7e!&dG$Gn!#Ki&!t7'GkO2!sq/!+78$SGo!{6&!+6N$!te1G!v=$O2!u},[QGhQGnO3SGpQGh!zU$8:!s@-!',`8G!1>l%Gi!',`@GhO2SGq!sQ$h!',`$G!v]$zQ!s<+5YO2SGs!',`$GqQGr!s+$sQ?w!s/$q!%3n%G!27I$5!',`>Gh!sx$!#MO$!tJ$t!',c9!#7\1:Q1}QGhO1SGuQGmO4SGvO2SGw!$Vx1GwO1SGx!#Q[%y!#PLBGwQGx!t^'xO!#Q[-f6O4SGzQGy!tc1Ep!#]m%G{!tJ3{O1SG|!tJ&!+:uCG{QG!,_/&G|O!%6L2PO4SG~QG}Q!$Yk32<O2SH!'ne2H0O1SH!'ne%H!'neCH0QH!#S?&H1!tM44O4SH3QH!&`i1!sB$aO2SH4!%6g1H4O1SH5!#Tf$H!+oPCH4QH5!tM'5O!#Tf2XO4SH7QH!+oS6cO2SH!$aa%!#Ti$H8O1SH9O2SH:!#TiAH8QH!#y9&H9!#Ti&QO4SH;QH:!&^<5!ud$<O1SH=Q!#Sk'!s7%>O2SH?!sT0fO2SH@O1SHA!sT-!s7$BO2SHC!#UE6!{O-DQ1}QEX!#8N1!#QC$!+6?&!&J]$SHDO1SHE!t5-DO1O2SHFQ5{QEpO1SH!#T{&EqO2SHH!#V9/FO2SHIO1SHJ!sj-I!sj%K!#V?/!#Qr$Q!#UH'kO!&wS3!,^%$SHL!#gk7l!sg2lO2SHM!#vF2!&\#&!#Vu8!sZ$N!#Vx/!t@$O!#vF2n!sj3SHP!#W,2o!$8/3HQ!#W08oO!$8/2HR!#W3d3!+{L%HS!#W6-3:Q!#W603:!#W6/!s5&SHT!$8/,HU!#W9$!sC$!$8/$HV!#82+HT!#8Z$H!%=V$O2SHW!#W<'3!+JT%HXeSHYQHX!'1Z,3!|%$!te$!vJ$!'1]53!+%4-H!1b|%HZQ!'1]~!'1]3i3U5cstr!#P&$U!s+$!#PHei3V5LBF'!tF%V!'1{%!~C$[!#T\$OO6!#;p-g049d!sH,!ux$!#Ed$|Q1?QGvQGuO3g04;I!#:t'GuQGm!#=Z/5rQGjf0!#=E-5rQGuQ1b!v}$g04=5SH[!#=U'H\!w5$!#5N+!0YR&Q5yQGuQH\Q?{Q1E!#75&EQ1}!#=0-5WQ1EQ!sw$!tE'2pSH]g04=RSH^!#=K%GtO<!#8r,Q!#;a$!#:@$!#8w$!#7V$!#6E-H=QH?QHAQ!#5M1HEQHFQHGQHHQHJQ!#3s&g04>?SH_!uQ$3!#W8+o!s7+!#9d$!us&3O2SH`QG3O!sA$!#Wa$3!'fX$!sO&`Q3!sD$O2!s['MO2Q1E!#5,%!#4b$QHO!#4{2o!#476!#4x$n!#4x1nO2SHa!#4x130!#4x?n!#do1oO2SHb!#4u130O!$+=@31!#dyG3!}R$c!#d|r!#3@%!#4l/<!#4l2<!#4l0!/`E%Hd!#d|2!s@$!#d|1H!1dc%H!$}r'!#4c'!/a[%HeeQHe!$VA'!{D'!$j;3>P!',V,!$j$F!s+5W!',U:f3QBC!',M0!#f>B!#eiPDf!$F4C!+l_'=Z!&m>$Hf!#eM+!s}:En!s}G!+uG+!+vmE!t8:!$iM97O6SHg!tSAHfQ6v!&qj+!tQE!,RoD!$JB,!uvC6vQ!+%{+!$INXAi3W4__p!#7s$Wi3X4__p!#Og$X!zw65RQ1zf!#G|%f0Q@K!#52%f4Q8K!{k$1zf6Q1oQGH!#R=&=cQ!&qg$4Q5Y!#iN3!#iZ<!%LE%!s+$W!s+$X!$ke$!#=q$!'eb-HhQH!%Ka%Hh!#6`%o!}[$hO2!sS$p+03?fBfCfRp!1cP%35O:p!#>t%ofA!tk$!#>Q:!#g^pOi3Y4z!0\0%3Yi3Z4H!s4'Z!s+$!#>dk!s+$V!'IX,2:O2SHip+022O6O5O!+u{$Tf4f0f3O7pB!/qX-GgO1!#WF&|!sg&9Q1}f4!#4F$!#W<<pf5O!#W;6!15'$Zf4O!,Ao'!t&-:Q1}f5!t&$!#W0+p+020f4!#RF5ZO2SHj!#Pw2jO1SH!$#N%Hl!#OPCjQH!%^1&HkO!#Pw2NO4SHmQHl!tM,Hi!t@3iO1SHn!t@&o!t@DiQHn!t@'n!t@42O4SHpQHo!#R95_O2SHq!#R92qO1SHr!#R9%s!tMDqQHr!tM'rO!#R92VO4SHtQHs!#R9+H<O!#R+&!#Pb$u!#Q|B<QH!&or&H>!#Q|&OO4SHvQHu!#Q|5!uO$wO1SHxQ!#OS+!s7$yO2SHz!sT0dO2SH{O1SH!%bP,H{!~j%}!$$@;fO2SH~O1SI0!s]-~!s]$I1!#Q3/CO2SI2O1SI!04N,I!04N$I4!#Q3/!$D3%I5!#Ag+h!#Q6$G!+fa0I6!#BA+hO2SI7!#BD/i!#4d'!#OB'j!#BA2SI8!#P82k!#P83I9!#P88kO!#P82I:!#BGe!,aA%I;!#BJ/6!#BJ26!#BJ0!-EC%I<!#P8,I=!#BM%6!#P8'I>!#BP+I!zE$oQI!#C=&SI?!#BS+!-C~%I@eSIAQI!3m9$!$$NV!,6>WYQ8JQ!+@Z'O6SIB!#?vY!t6@@FQ!'I%-!tcD!#@,-SIC!#@0,!tLW!$b`$!tL,IC!$%iL!wU&!#>x$1!,{J%!#r''3!,i&+ID!#lY'!0gk/IEf2!xn$!'21%O!#Mj%f2f3O2SIF!,j&%s!|B3!#??-f0fQp+038fMfP!%C$'!sn$!yZ$f!0}%$fP!sn&!#Uy~!#Uy+!$b<h!#k['ZQAr!#pr&}O2SIGO3f4O2g04>a!sG'f4QIGQ!#:x$!#9d$!#8C$!#7G-HxQHzQH|Q!#6R1I0QI1QI3Q!#5`'I5QI6QI7QI8QI9Q!#3^aI;QI=QI>QI?Q!~&/!%8f5K!,Ga,SO3SIH!%8VMBC!%8VP!~2E!+N9D!%7B,!#3oV@FQ8J!}9,!0>J$!#InN!vi,IDQBMQBt!#?/%GHf4!}>-!#HoF!#_m$9!|a+p!2\A%2o!$WH'!,PU'!#I'$!-3x,fPO3O1!|o~!|or5!#^h'!#j''9Q1}QArO1SII!#{V0!},$JO2SIK!#yA$4O1O3g04@L!sb+II!s?&QIKQ?q!vI'0!s?,O3SIL!#HW$1!#\H,ArO2SIM!#^R%4O2SINO3SIOO1g04B9QILQI!'yVCIIQIM!#_aCH]QH^!#zU$!#CV%ArO2O<!u1+N!siIf4f4!sg%f4O2O<O<O3!#4+kH_Q33f@!#_x0!s6$!vU-f@O2SIPf@!#_u+f@!#_t-IP!#_t1fA!#Kj$!#a$$Fu!#a$1!s7$!w^/FuO2SIQQFu!#a$,Fu!t20Q!t2-`Q!#`x'!#n>%!#n1/fp!#n1:HNQHPQHQQ!#lXaHSQHUQHVQHWQHYQH!#UI+!%B/3!#6x4!-3g'J!#]]+IH!$P#$!#7$%!sX1!0qi'!,WM+L!%I;'=I!#^9%!#7e3O!,VkF5!s6&>Uf5!#7x-!,V^F!sW-!s22!sO0N!sO;!#90F!$E}m6uQ6v!#_7&Q!#_7$IR!#D?G!#^s$!sS+!#_d<!sl@IRQ76!0RZ,Hg!#^9F!uxQ!#_{98O6SIS!#HYF>\!u[D!t2:9O6!t/G!#bYO!#JqW\!ws16!#Jnv!x:%!vK+!v2;:O6!%Q+Ea!#A2~!#gq+!#A22!%PG]J!s+$A!s+$W!s+$Xi3[4__p!$>0$[!#5g>!#r\/!/e$%1Ef0QGH!#rP-HQ33!-61%!#96%f7!sQ&2f5!#dn&8!s9'!#8n+!s7%6QBu!#Bu,!#M2+!-w&,f7O2!4F3$iQ1uf!,v#%1mf7O2SIT!sp'f7!#CfB!#CxC!s+$!,UN-!#eu/!s+$[f0Q1ofUQ1s!tV$fU!#eg,fU!uO+A!u`$fUp!#}`%3=fCfAfBfDfQfT!#}q'3O?p!#Dy0f@fB!#Di>!#e|m\4z!1Bt%3\i3]4H!s4']!s+$Y!s+$!#f0$!%j~gO6O6i3^3Hne!z>$^!0|m'12>01021112b1113Pi3_2s!u7%_!sR$!$>g'EQG_!vH$!$@X36Q1}QG`!$131>fO2SIU!$B[&!$@C=WQG`!#Pg%>fO2O3!3r~9!+lJ1@MO2SIV!,QF2;hO1SIW!,Q>%IWO2O3SIXO2SIYO2SI!0&{&23!s/$<O2SI[Q28!s4%!-xG'IUO2SI\!+k'$!+N^$2!+Fw&G`!-N'+O2SI]QI\O4SI!+jW+I!+jW4MQI!+\|$I_Q5]Q!tB-!sK0!t#-!s>,>pQEh!t:%`O4SIa!{U%I[QIaQIaO3SIbeQIbe!sY,!+eh$IVO2!tF'9_!tS+6!sd&!tP+IZQI`O4!sr$!/FV&IV!,@1+IXO3SIcO3SIdQ9e!sB$U!s<$!sr6d!sr'QI[e!+d$,39!+L9<!+LE0!+Me'cO!/~l130O2SIe!s;24O2SIf!sf6i!sf&SIgO4SIhQ!/~b=l!sR+!+LX0G`O2SIj!+OS437O2SIk!u9Bn!s}+lQ!/~I7h!sG+m!t'/6O2SIn!sV'!+PA6G`!|5%!sz6e!sz+oO4O4SIp!/~>Lo!sb+q!/BJ5!sU4k!sU+r!tr/p!$kQ$!tl8f!sY+sO!+fT>!sW+m!sW+t!u~0>g!t0:g!sW+u!vr/5O2SIv!t5<j!s\+w!t5&I\!t,8d!sO+x!#Hw$SIyO4p+020!+RK%bQ2_f6!,GmJ!&[j1!&\&9!/A0-SI!-k'4I{!s95|!+gD%I|!#5^$}Q!023-!/Mb'1jQ!sd$!+g@+!sA0!-kI&IXO4SI~!/N,5!s+%!|o/!|T+I]!|I,IkQ!zI'!vP,!{:&!,Gj,!+g}+SJ0O2SJ1!vr5!,Gj1I}O2SJ!#@o%!+gg'@xO2QJ!-jd3I}!+gg@!uY$O4O2SJ!#Sk%!+gg$!s^$J!-jd&I[QI[!,GjJIx!zE,1O2SJ4!#4r$IvQIw!+\h-!{I'g04BbQ!#:3%O3!#4,58O2SJ!-jc0IqQ9zQIg!w1%!s@&!#3B7c!#3B%!}9%!~|D!#6q%SJ!+fI5I!+fI3!2U`$Iu!~<7Il!}y1!&&{$ImO4Q!#5E'!#3Q&g04C?!uz0!#4~$O!+\I$21Q!y0%cQ2_f7!+cX5!#:3'!#:q%jQIcO3QI\O4QI^f0O!$Mc$!zc&1!,UD,2MQG!'\&/QI]!,nw%!sI/!2u71<!+b_'3;!y&Fo!x;,2O2SJ7!y&&nQIrO4SJ8!y,-lQ:S!xq49O2SJ!#<E0J6!xq$wO4QJ!-IR?Ge!xq'!wn$SJ:!xtD!zs&SJ;!xt6t!xt3[O2SJ<!xK&!xw6q!tc0!$L:$!$|b$!te%!{+0!#='2fO2SJ=!{#-SJ>!y'%2!y'&dQ2_f8!+bA2!,mc%<!#B;/>!v%$SJ?!xs+J?QJ?O3SJ@eQ!s&'!s@-!+}j13;!vN6!x+2!u4/2MQG!&XQ/!~<,J9Q!wO'J>O4SJA!uJ=!+yh?!,Z#6!s2,!+yk0!s226O!#9;/JB!s3/CO1!s$ASJD!#9k%JDO2O3SJEg04C\g04DHQ!-}A-3FO!-}A/!t&$2!-V{7!tR$!sA&13!/b'$JF!#9'/!u8+!/V,-!t_%GQ9WQJFQJG!t_%HO4SJI!#:e%!w$'6{!#3x$E:SJJ!wl$UQJ<O3SJKQ2fQ2]!1GB1JL!y|7SJM!#:6/JEO2SJN!#:61J1O2QJN!#:62JE!#:6@!u&$!#:6$O!#:6-!s^$JOO3dg04Eg!#:2+!uR0QJK!+u>%J1Q9bQJF!s2$HO3O3SJP!sB,A!ul$Q!,0=/1SJR!|d82SJSQJS!tB&JMO2!,\NSIs!#5$+3O2SJT!#5^%kQIi!#;b/q!|U3Ar!|U9!sv+:O2SJU!}O1;Q9zQIr!||%!s@&!+qJ7r!#49&m!#3j&V!#5xB!#7i$SJW!#5x5l!#5x2\O2SJX!#5B%O4SJY!#5{2J6!tf0F!%:<$IwO4SJZ!#8/+ItQ:S!#7o%!#;c&3!xd'!{3+XO3SJ[QJPQ!xK3p!'Tx$_f9!#<35J=QJ=f0O5g04GPQ!xF5!v4/!u9/!tp2!u?/IJ!#9q,!u$+!%B]$!tW92?QJRQJLg04I7QJKQJ0Q2eQ2\Q9o!~:$!%sM&2eO!+_~&2\O2O9O4O5QJKQ6{Q5]Q6{!$qO$!}&$J[f0O!vG%!s6%!vJ'!wi+^O2O3!+tZ$!#=p&?!{8FgQIn!{'%JUQIq!{'/JW!{'3BT!{'B=O2!t97qQIf!t3%9zQIl!sX/<O!+yd9B!-G[$IrO!#C}Gv!t-%!{24J;!{23_O2SJ\O2!}i$!#O;=!~;'!tc/CM!tc%t!u9/;!u9+!{k2!%$u%N!}S'w!yZ/6!{\%f1!#7Z6p!1;t$_f<!#>U-i3`4KbigpB113`!1Pk$!xz8]!#94$]!,JI$!yy&T!#bY&Q2T!-'h&UO2SJ^O3SJ_dSJ`QJ!,Fj&J^Q!#|$$6{g04JbSJaf0!-+F-p+02`!#?s$bO2SJc!t:$!}?$Ff1Q2Tf0!#Yh$6{QJa!tA,J\!s[%d!tj%!-/%$Jb!t<+!sS%f0O2SJe!sz/!+Sf$!-qf%`!/T@%`!$sX;=Q1}QBx!%,I2sO!$j}&Jf!$E\1JfO1SJg!$E\$J!%f#CJfQJ!2DM&JgO!$sb/9O4QJ!%e|,H!$tv/H!+h{%J!%e|CHw!sS$!$D6$!+h{32SO4QJi!$sG5?O2SJ!$IN2JjO1SJ!$IN%J!$INCJjQJ!$IN&J!$IN47O4QJl!$H15dO2SJm!$H11JmO1SJn!$H1$J!$IXCJmQJ!$IX&JnO!$H12[O4QJo!$H-,@O!$H-'BO2SJp!$H-B@QH!%KC&HB!$H-&TO4QJp!$&\&|QH}!$G[/iO2SJq!%Gq-JqO1SJr!%Hr8!zJ-GQ1}QFu!zJ2GE!zJ,s!s}0sO!%I=,!uh$lO2SJt!sK0tO!%Ib2IO2SJu!sK0uO!%Ib2!$cf%H!&b-2!$cY8!$dB$!$d]$QH!/V'231!sZ7!$Hr'o!$d5030O!$VU'c!$d$@2!$d$H2O!%I{s!$cJ%!$HY/=Q!$HY1=!$HY0!$c5%Jv!$c}3=!$c}4J!2=}%Jv!sk'!$HP'!108%JweQJw!/UL,3@p+0!va%6!$q_3p+03!3vn$!s0$!/&x~!/&x9!$Ybr2O2SJx!#930p!#9d$SJy!#9,$!#y{%z!sJ+!&AC%Jz!sF&of2!&=:$1000SJ{Q?y!sR,!sA$SJ|!sR$SJ}!wz&J}Q1of3f!yk+g04K?!t$%f!1q|-12!s-%!z[%!+Hq%!tb&J{!zI$^pB1!%;8$!u3%bf1O3SJ~Q1o!s8'!$_@$Dp+03Cf!xQ$A!x[+?!x~%!#<X'cO2SK!#b_&CvO2SK1!#?K/E6O2SK2O2SK!y%$:p+039p+038p+037!yS$p+035p+034p!yg'!tR$1p+03!%FB$p+02np+02!$}%$Q!s-%Ep!1jU6!#56'@Q1}QC!#56+K2O2O4SK4p!0s?0p!1jj0O<SK5p+02jp+02ip+!1XZ0!'HM+E5QCu!#w&%aQCu!#w&%!uj%6O3SK7p+!1UK/g04K_SK8Q2r!vy$2EO2SK9Q1zQ2tp+02!4B67!tn$!4/q7SK:Q!2gQ&f@!'y@=2D!'y@@jO2O1SK;!sA6!4A<$K<!sA6!4K~$K=!sA'@!sJ6!4T|$K>!sA,?jO!'yV6f!'yV'SK?O!',X3O4SK@!uc/!+<5<2B!+<50O4SKA!sa0!+Vj22A!%Cd0SKB!vv0!%D:0K4!sT3CQ1zQ3Qf@!&+AGeO!3LG2!s<%2SKD!3LM3SKEQ!3J4'KDO2SKFQ1zQ1zQ91!$R>$2>!3>:%SKG!sA&8\!sA&!5@70KH!#4K%!tA%!}\$3^p!,[+%3SKI!s~$M!/f$%!4/O&SKJO2SKKO2SKLO2SKMO2SKNO2SKOO2SKPO2SKQO2SKRO2SKSO2SKTO2QK8!,1n$!$C:$z!%Qs,f@O3SKUQ!2}</!s;%V!w@/!'6a32EO2QE:!w=%WQ!2t6&f@!%Oj&SKX!sg/!'7]%SKY!xl,!'P?$SKZO2SK[O2SK\O2SK]O2SK^O2fRQK8QKUQK^fC!s1$VQK]fB!s1$WQK\fI!s1$XQK[fA!s1$YQKZfJfK!#M_&O4O4QK9eQK8!~7-KTp+01o!sX$:QKS!%J6$K8QK@QKRfL!s1$AQKQfM!s1$BQKPfN!s1$CQKOf=!s1$EQKNfG!s1$FQKMp+01S!s4$GQKL!#K>2K4O2SK_!#HA1K_O1SK`!#HA$K!+@#CK_QK`!#Em%K`!#Jq0<O4SKbQKa!$l55bO2SKc!tJ3cO1SKd!tJ&e!tJDcQK!&1#&Kd!#Ie3VO4SKfQKe!#K45BO2SKg!tM3gO1SKh!tM&!#LXCKgQK!%D$&Kh!tM4:O4SKjQKi!#K75gO2SKk!#K71KkO1SKl!#K7$Km!tMDkQK!'S,&Kl!#K73^O4SKnQKm!#K:+Jq!#K:'JrO2SKo!#K:AJqQJ!$Oj&Jr!#K:&WO4SKpQKo!$lB5!uO$qO1SKr!#II+KqO1O2SKs!sQ0lO2SKtO1SKu!sQ-t!sQ%v!#KeAJQ1}QGJ!#Ke1HL!#Ke'KwO1SK!$mo,Kw!t$%y!#Kk/oO2SKzO1SK{!sQ-z!sQ%|!#Kq/LO2SK}O1SK!1{3,K}!sQ$L0!#Kw-!#K&%SL1!#Fn+1!%?E333!#KP5SL2!#L/$3!-l~$SL3!sj,2O!0l}234!sj84!#L?'32O2SL5!#LB/!${q+!#K\'4!sj56!#LO25!$n33L7!#LR85!#LR2SL8!#LUe!1D}%L9!#LX/@!#LX2@!#LX0!00R%L:!$n3,L;!#L[%@!$n3'L<Q!#L^'L:!v@%L!%@8&SL=!#La+A!sw&>eSL?QL>Q1!-1TV!-zT\!-0w'3Z!&t$'O7SL@!$H7'L@!$GBBQ1!/Um,0O2SLAQ1if!3U~-8k!-/U$!s8%!x<,!1g5&^p!'Y[$p!#OB'GD!#?>%!3wx&!#O8~!#O8~13VQK8QKHQKKQ!#:_$!#9>$!#7u$!#6T$!#5X-KrQKsQKuQ!#4f1KxQKyQK{QK|QK~Q!#3+'L1QL2QL3QL4QL5QL6QL7Q!|2bL9QL;QL<QL=Q!zVx78O7SL!$j,+LB!y|J!yr'!$'S/!yw$79!yp7!%dB$!yp/F~!yp&!4~L/!yu~!yu~!yu,IQKJp+01G!yz~!yz~!yzw!%:^E!,,T-2WO!,,T+O7SL!$qA+LC!z\Nof0!3W`+!/'l'!s8%!z^5_p!,`w$pB!#]l22^!#]l&2^!se&!#]l~!#]l~13V!#Kw-!#L'/1zQ2rf@Q2sQK!}B$Q!#WJ@!4`]$p+!2El9!#C\+BQ1}QDg!#C\1Ek!#C\$p+02Ap!1N[5p+02<!4j{Df!5,l?!u@&!#XV1!#XD'!#X2'!#Wx4!#Wf-!#]v$3A!su$SLDO2O1Q!#WY8Q!#WVDQ3M!tf+!#WY-Q!#WV;Q3P!sX5!sV0!4-54!sV9!#VY$!#VN'!#AP$3X!uO&E!#Jh$LE!3mp9!sL%!+#H%LF!#8J2!#Lb$LD!#Vb$QLEO2!#h?-3_!sg&G!#Bg%G!3{R1!s$3eQ1HQ!#`#B!#_<$lO9eSLHfHp+02[f<!#6{~!#6{~L>!';FBI!%P:5=EO3SLIO!%P?=!/|S[EnQ=S!$j7E!/y2`!+Ir%TO2SLJQ6v!2aE+!tGD!%M`N8i!$h6a!'9W4zf4Q=_O2Q=b!#jq$f3O!$f>&5O2SLKQ=eQ=e!#NF-!s+8!'9CC!#Pq'C!#Kr%LO2QLLp+03B!s=%!#MA$!sE'Mf2f3fPp!4$y%39!%LT+i!#Mo+!1?_$SLN!#:t~!#:t~B213Vg04L:p!'z@&1pQ1mQCuO2SLO!#Bf~!#Bf~L>!0H[~!0H[4!#G3r!0^s%!%EJ&bO!%OM$op+02d!%g^'Fp!/ZF&1mQLOO2g04Lf!sW$!#Gg~!#Gg~!#GgZ!%9%,!#GX@7!&EH/SLP!#G;F@I!~U$!#=H$f1O2SLQ!#G+33Bp!3{F$SLR!sg$u!s[-p+03A!#}h~!#}h~!#}h&6O5!yn~!yn~!yn^E!ynI!%Jq$!%cK+!#N$Fif0!$xm&QI!-gL$!yk937!#Mq+!%`G&!,e2,SLS!sc$!#UT~!#UT~13V!#EI~!#EI~!#EIM!3&I'QQ=!+w|%!#EFs=RQEn!#EFf!#DGD!0>EPt!#DitQ=^f4!#Di$=cQ=dQ=eQ1of5!3MN3!#D_VoQL!-8T$!#DR0!#DE$!#DC'6!#DH1oQLN!tM$!}@~!}@~!}@%!&$5$H<QG]p!&Ic$UQ1EQK7O2g04NRp!$15&K6O3O6SLTf;fd!5t|Kp+02Np!2$$5!#XB+IQ1}QGM!&547!1}D%!#XL'!2x$<O<f7!$6[$!$59<f8p+035O!5v/-!s?$O!5v24!&F;%o!$RZ1!5vBM!tK,!u2%nO!/b_$+02G!5qw8f5!%kw3f<O2SLU!#}>1LUO1SLV!#}>$LW!#{oBLUQLV!#zd%LVO!$$1/2O4QLW!#~_1f@O2SLX!tD3XO1SLY!tD&Z!tDDXQL!3mz&LYO!&A~2QLZ!$O-;S!&J\'3!4E{-!y81I!0YT$4O2SL[!ty3[O1SL\!ty&]!tyD[QL\!ty'\!ty1OO4QL]!$'G435O2SL^!tG3^O1SL_!tG&!'t,CL^QL!'#u&L_O!$%x2iO4QL`!$'D5UO2SLa!tJ3aO1SLb!tJ&!1pqCLaQL!+SY&L!+Th4MO4QLc!$'A43:O2SL!3q>2LdO1SLe!$'A$Lf!tJDdQL!,&y&L!3q-,!$'A$31O4QLfQ!&Cm33!{t$!4e8%!&Cm$LgO1SLhO2SLi!$'SALgQL!$-,&Lh!$'S&jO4QLi!$'P4!u^%!1oq/LjO!$N=,!sK$?O2SLk!sK0k!sK/?fIO2SL!'9e/L!'9e$!$'f@^!{i,@!{i<!#X2$A!#5{,O2SL!':U/L!,G;/!v|$CO2SL!,G;/LnO!$Pf2`O2SLo!sK0oO!$Pf+!uz'fMO2SLp!sN0!5PS$!$+7$!/Yw$Q!$&Y'F!$+44H!$'H5!$+1%G!sd2G!$+-4!/Z/6!$+'+G!$QD1HO!$+$3!/Y~3!$'}2J!$QNHJO!$QNt!+YT%!$'t-U!$'t2U!$'t0!041%Lq!$QN3U!$QN4Lq!#h,%q!sk'!$'k'!/71%LreQL!,xn&!%ruT!#F79LP!#u?FBJ!%QE+!#E1'!sw_!%Lt+7!%q6P!vN$!#Uf&!$Wx$f0QIEO!#l<%LQQ7]!#O50!#EE$!#O;$WfafW!$Ts1!st'!5{j$f`!w:$O!&GG~!&GG2a5cstr!#DZ$ai3b!s5$!#Do$b!s+$!#EAq!s8%i3c4Lbq!tf%c!6=3%Ai3d3HU!3JF$di3e4REL!s4%ei3f3Lbq!s3$fi3g3Hs!s3%gi3h2H!s2%hi3i4LBF!sZ%ii3j4BIG!s4%ji3k3MV!s3%!6T/$!'nU$!$qo$!%&V$4!s+$5!s+$6!s+$7i3l3bf!#_a$li3m2m!s2%mO!v=%`p!wc+!s2%!s8,013`Q!$Vx%]Q8QO3Q!$k-9QJc!sF$!sZ$!$jb4d!sc%!$jO5e!s]/!$jE%!$Y7-y!s`%!{#,!s=%z!s=&i!3N5$!zp%SLsQ1i!'r}&!sO%|!sO$SLt!#3J%LtQI!&&x%g04P;!$XpC!'p3%!tP&L!6]$$!'vc%QJ!$-N&bQ2T!&MO$6f@QK4!$UM%K7p+03EQK0QK1QK3QLHQ1HQ2mQ2s!$WE>p!#{c:p!$W#-LuO1Q37QLuO1g04P[!s0$Q3M!s-&P!s-%K4Q3_!s9&X!s-&[!s['RA!s8&!s-&2V!s-$!#Ar$!#w%F!#M9%LuQK4!ux%!s\GfH!#wW~!#wW~!#_{&1!#Y1:L!#Y1+!#wF/!#w{B7R!#YX:!#YZO!0svD!0qjbYQ76QLJ!#wSv!#;]<@EO7!#Z+\!ww0=`Q=bQ1if3!$yN$!#wU$!#:m0!'hd$f5!&,%8!#Z7If0!#Y~6!#wE/9p!#<;5QL!',x%LN!&,a~!&,a3!#dR~!#dR~!#dRyQ!#r1b!&5}W7Q76Q!/R7O!'9?,!#rtJ!z+0I!5b4%IE!%`a$!{;/Q!#rs+!z`1S!#H@%Sp!#s%$!zb~!zb~!zb'!#aD$OA!s5$!#AGAn0112=01!%7:$f0O!ts%`i3n2!4#N%nOBi3o3sf!t|%!7'$'LQGc!%ar-!/z6+O!vP$3oi3p5RELB'!s5$pi3q4LBF!s4%qi3r2BF!s2$r!s+329i3s2ST!s8$si3t2WM!s2$ti3u2M!vO%ui3v5Hl_st!s5$vi3w5Ha!s5'wi3x5Hn!s5'xi3y2W!t=%!wx%ni3z4FRhi!s:$zi3{3GO!t@%{i3|3SSP!s3$|i3}3FR!z8$3}i3~2E!x1%~i402E!ua$4!vH%!y3$3w!t?&412MI!sD$1i424BFA!up$42QA?g04SgQA9Q!/%n$!/$M$!/#A$!-~04!-8J$!#3P-A]QA_QAaQ!-|h'AdQAeQAfQAgQAhQAiQAjQ!-z&aAlQAmQAnQAoQ!-xe$!#3JW!0PO,!%~dY!+Gy'!$5|$>pO2Q74O3SLv!#3`GLv!/^q,w!$V],!$GsQ!#T=$SLw!#T[+1LQ>p!$#t$x!#3K%x!t2%!#y>1QB?f\!$H+3QIJ!#4]%J!s\&!#4#~!#4#2!%rHf2O6O!s8%oOBi434sfE!tD$!47X$3oi443SOK!s9$4i453BFA!s3$5Q>ug04URQ>tQ!0=n$!0<b$!0;A$!0:H-?8Q?9!{t&!{n/??Q?@Q?BQ!08p'?EQ?FQ?GQ?IQ?JQ?LQ?MQ!061a?PQ?QQ?RQ?TQ!04i$!{nc>`!z8G!y~%!$Nv&!#_81!yk%EhfW!yk/ESQ1oQE!,h#$!yc~!yc~!#92%!1HD/9Q8AQ=}!#e%'!#9a4!s]+:YQ;^Q;cO2g04W?p+02!'3s,7!+v</7!'}b%L!'3EC!3g'$7{!#kU01hO4SLzQLy!#l|41TO2SL!'3@2L{O1SL!'3@%L!'3@CL{QL!'3@&L!'3@31LO4SL~QL!'3@,8!+wV/87!#lj$M!0G7C85!sS$!t8$87O!$q,20O4SM1QM0!#lm+>!+wY+><O2SM2!#lXA>;Q>!+|:&><O2O<fhO4SM3QM2!~F&9DQ9FQ@7Q@8!#kP6!tY$@O2SM4O1SM!4TQ,M4O1O2SM6Q5{!/>]$M!/z<&ANO2SM8!%<%/!$Cz%M9Q:!'p2,B|!#M20SM:!%;}%!$E$%M;Q!1kw/bp!0y<'!s`3<!%<'+CO2SM=Q6EQ<!&y022E!s`5>!#ia12F!$n`3M?!#id/!1ka/!sF$@!#i]d!/&r&MA!'_,/Q!#i`+B;O2!'Q9$!$n?&MB!'^q%Q!$n?'MCQ1zQBkQ1oQB!'_Y&SMD!'^l+!1k?%MEeSMFQME!1jC-Tp!$#@&J!#f$-Cq!$A}%S!1?e~!1?e~O6Q;jg04XlQ;^!#b_%7bQ;]!uG$!#?]2!11ii!s%>>1O!s$dSMG!{4%013FQ!#5m$!#4L$!#3@$!~GGM5QM6QM7Q!}g+M9QM:QM;QM<QM=QM>QM?Q!{GcV!2At%P!2At$MHQMG!#4|$33QMH!s1,GO2SM!4?f&7b!s]&R!s]&J!sG&!3=`3>!sO&Q!2]-$!t'$!&Qq'MG!1#,$MLO!1#,&M!3`A&MGQMKO2Q7fQ!t++!0~S1!s>$!0~S+MG!0~S1M!/F3%MM!sB$!#sE&!t`&S!t`,SMNeQMN!#@m4!&=x51!0~K4!+nF,!sy$!0|X,!&M$-!sN/!u~$!&LK&O!0|v,7!0|\&>TQ!1[/$!0|X%SMO!tG,>P!sX1QO!0~=1MO!#bE-O!'+\G!0{l0>V!0|84M!0|8:!&M_9!&NH&6Q!0}:5!0|kH!#b\:!1W`N!+n{&!0vP&=QO3Q>\!$mo+!0y9Z!#NlE>_!#NV&I!$^yE!ud;!1[4VtQ!y~&SMP!0}_X!0}K$Y!$_x&JO2O3SMQ!vp3MP!1[H$>_!vpN!#hpV!vp%MQ!#hpI!srGP!sr38jO8!u4E!$E#r!$v-^!u:+O!0{5a!s+$!&Ll$K!s+$A!#5U8!0yv'!0zT&!-|0$!1[G-!#7&'f6!&KP$QML!0{Q28Af!3,9$SM!2,k&MGf3O2f8!so/!#7p$RO2Q!#9t&f5!#9[1!$e8$!,\'$f6!2s~$IT!tR,!4rP$f7!#8T%!sb/!s+D!&LZBKp!$H4,7f!#9R%X!uO&S!}7&T!#8?$MTQEhQ>Np+!3}-%XQ7bQ!sL&!0zj%7f_p!$Dt&NO>pB!#Xt0!#<h'W!#:]-U!#;/%U!uY&!#D4$L!s+$!#ae$!0z;~!0z;,!s+$!0z/l;^g04Z[Q;]Q5O!#B#~!#B#cMAQMBQMCQMDQ!#I3$!#Xe2!#;B%!#;7'!#4ME!#`6%O!,+o+!~1:Q6af!wZ$2uQ6a!#Iz~!#Izv3O6!#X>-!s-;i462RqpB2146i472Rd!s2$7i483R!$1$$48pB!4+A&3Pf0O1i491rn10212=149!&S60f2!#lS%n!sc$!#w[$ei4:3Hs!ua$4:i4;3Rf!vR$4;i4<3Rsp!s3$<!t2$|!s+${!+zB%!$,B&101!7[#&!t^$!#mx$s!sL'1!sL?z!sr+1!sL>t!sLHu!sLG41!sL=!5[~+nQ!5[~'l!5[~3!5U@-!4KZ3NO!4KZ0!+?n/p!5[yIp!5O~$Op!5Ui'!5GP%!5j5$!5GP%!5p|2OOfd!5Ch%W!01g$1m!%yr-ei4=3H!4Z^$4=i4>4Hpfx!s4$>!wsCi4?3Hpl!sS$?!w-Ci4@4Hpr!zV$4@!sTEA3LOC!sS$A!xWHy!sLHr!uJ+!x}?0!sLG3~!sLH}!sLCi4B3HFt!tG$B!sSEC3FRM!sS$C!vcED2FI!sR$D!{GCf}!{D%f{!{A0!6Nd$!{81f]!{5-f!%?U/!7<62foQ2OfnfmQ2RflfkQ2U!5j<&!7Ns%nO1Q2fffQ2_f|!zW0!u:$d!s+$f!s+$!z#$2oi4E2!vM&Ei4F3!zm'Fi4G3plz!s3$Gi4H2!zY&Hi4I6prefi!sO%Ii4J2!{X&Ji4K4jk37!s4$Ki4L4jk12!s4$Li4M3jk3!s3$Mi4N3jk8!s3$Ni4O4jk4!w-$4Oi4P3pa!ty$4P!7WE<i4Q5K_padi4R6K_jk40i4S5K_jk8i4T!s/$3i4U!sB$12i4V!s0$37i4W4K_p1i4X8K_!u@%i4Y4K_pli4Z5K_plzi4[5K_pfxi4\4K_Ftn0112^0101<114Q14R14S14T14U14V14W14X14Y14Z14[14\f;f8f2f0!+'\$!w@&!wL%!wF%g!s+$h!s+$i!s+$j!s+$!$BO$!wd%m!s+$n!s+$!7gz~!7gz~!7gzOi4]2I!t^$4!s>%`!v`+`o").
Qed.


  Lemma L_zfillf : forall (k : nat) Q m (x1 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word) fc K
      (estrp ppl fl2 a8v v440 : Z) (oc : list Z) (ws : list word) (s : Z) (b b' : list Z),
    emw K estrp ppl fl2 a8v v440 oc m fc ->
    u32arr psegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    length (K_jk37 K) = 37%nat -> (1 <= s <= 9)%Z -> (Z.to_nat s <= k)%nat ->
    length b = 37%nat -> length b' = 37%nat ->
    (forall i, (s <= i < 9)%Z -> nth_error (K_jk37 K) (Z.to_nat i) = Some (Z_to_bv 8 (znth b i))) ->
    (forall i, (0 <= i < s)%Z -> znth b' i = CHR_0) -> (forall i, (s <= i)%Z -> znth b' i = znth b i) ->
    (forall m1 bf1,
       emw (K_set37 K bf1) estrp ppl fl2 a8v v440 oc m1 fc -> u32arr psegs m1 (bv_unsigned sp + -1056) ws -> length bf1 = 37%nat ->
       (forall i, (0 <= i < 9)%Z -> nth_error bf1 (Z.to_nat i) = Some (Z_to_bv 8 (znth b' i))) ->
       evt psegs Q
         (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 14757395258967641293) (Z_to_bv 64 (bv_unsigned sp + -405)) x11 (Z_to_bv 64 (bv_unsigned sp + -405)) x13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 (Z_to_bv 64 (bv_unsigned sp + -405)) x25 (Z_to_bv 64 48) x27 x28 x29 x30 x31)
             (K_Ft K) (Z_to_bv 64 0x292c4) fc None m1 (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 14757395258967641293) x10 x11 (Z_to_bv 64 (bv_unsigned sp + -405 + s)) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 (Z_to_bv 64 (bv_unsigned sp + -405)) x25 (Z_to_bv 64 48) x27 x28 x29 x30 x31)
          (K_Ft K) (Z_to_bv 64 0x29298) fc None m (seg_rom psegs)).
  Proof using AB AF GLO J256 SPHI SPLO.
    induction k as [|k IH]; intros until b'; intros MV BIG LW LBF Hs Hk Lb Lb' RELB Z1 Z2 CONT; [lia|].
    destruct K as [pad jk40 jk8 jk3 jk12 jk37 p1 prefix pl plz pfx Ft]. cbn [K_p1 K_prefix K_pl K_Ft K_jk12 K_jk37] in LBF, RELB, CONT |- *.
    dest_emw2 MV. prune. pose proof (zr_word sp : (0 <= bv_unsigned sp < 2^64)%Z) as Rsp.
    assert (Rfw : (0 <= Fp < 2^64)%Z) by apply (zr_word fw).
    zs.
    pose proof (u8arr_of_rw_cells _ _ _ _ _ BF) as BFA. clear BF.
    pose proof (u8arr_store_ok psegs _ _ _ (s - 1)%Z _ BFA ltac:(rewrite LBF; lia) eq_refl) as SOK.
    zs. change (le1 (Z_to_bv 64 48)) with [Z_to_bv 8 48].
    pose proof (u8arr_write psegs _ _ _ (s - 1)%Z (Z_to_bv 8 48) BFA ltac:(rewrite LBF; lia)) as BFA'. clear BFA. store_done.
    pose proof (rw_cells_of_u8arr _ _ _ _ BFA') as BF. rewrite upd_length, LBF in BF. clear BFA'.
    assert (LBF' : length (upd jk37 (Z.to_nat (s - 1)) (Z_to_bv 8 48)) = 37%nat) by (rewrite upd_length; exact LBF).
    assert (RELB' : forall i, (s - 1 <= i < 9)%Z -> nth_error (upd jk37 (Z.to_nat (s - 1)) (Z_to_bv 8 48)) (Z.to_nat i) = Some (Z_to_bv 8 (znth b' i))).
    { intros i Hi. destruct (Z.eq_dec i (s - 1)) as [->|Hne].
      - rewrite nth_error_upd_same by (rewrite LBF; lia). rewrite Z1 by lia. reflexivity.
      - rewrite nth_error_upd_other by lia. rewrite Z2 by lia. apply RELB. lia. }
    zs. replace (Z_to_bv 64 (bv_unsigned sp + -405 + s + -1)) with (Z_to_bv 64 (bv_unsigned sp + -405 + (s - 1))) by (f_equal; lia).
    zs. if_cases Kmore; zify_cond Kmore.
    - eapply IH with (K := MidK pad jk40 jk8 jk3 jk12 (upd jk37 (Z.to_nat (s - 1)) (Z_to_bv 8 48)) p1 prefix pl plz pfx Ft) (b := b') (b' := b')
        (oc := oc) (estrp := estrp) (ppl := ppl) (fl2 := fl2) (a8v := a8v) (v440 := v440);
        [ mk_emw | exact BIG | exact LW | exact LBF' | dlia | dlia | exact Lb' | exact Lb' | exact RELB' | intros; apply Z1; dlia | intros; reflexivity | exact CONT ].
    - replace (s - 1)%Z with 0%Z in RELB', BF |- * by lia. zs.
      eapply (CONT _ (upd jk37 (Z.to_nat 0) (Z_to_bv 8 48)));
        [ unfold K_set37; cbn [K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft]; mk_emw
        | exact BIG | rewrite upd_length; exact LBF | ].
      intros i Hi. replace (Z.to_nat (s - 1)) with (Z.to_nat 0) in RELB' by lia. apply RELB'. lia.
  Qed.


  Lemma L_fint : forall (k : nat) Q m (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x23 x25 x28 x29 x30 x31 : word) fc K
      (estrp ppl fl2 a8v v440 : Z) (oc : list Z) (ws : list word) (big : list Z) (lo a' r rp zm d d' : Z) (o' : list Z),
    emw K estrp ppl fl2 a8v v440 oc m fc ->
    u32arr psegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    length big = 128%nat -> (forall i, (lo <= i < zm)%Z -> znth big i = wval ws i) ->
    (0 <= lo <= a')%Z -> (a' <= d <= r)%Z -> (r < zm <= 128)%Z -> rp = (bv_unsigned sp + -1056 + 4 * r)%Z ->
    (forall i, (0 <= znth big i < 1000000000)%Z) ->
    length (K_jk37 K) = 37%nat ->
    fmt_fp_fint k big a' r (d, oc) = Some (d', o') ->
    (length o' <= length o1)%nat ->
    (forall m1 bf1 (x1' x5' x6' x7' x10' x11' x12' x13' x14' x15' x16' x17' x28' x29' x30' x31' : word),
       emw (K_set37 K bf1) estrp ppl fl2 a8v v440 o' m1 fc -> u32arr psegs m1 (bv_unsigned sp + -1056) ws -> length bf1 = 37%nat ->
       evt psegs Q
         (MS (mkR x1' SPv gp tp x5' x6' x7' sp (Z_to_bv 64 14757395258967641293) x10' x11' x12' x13' x14' x15' x16' x17'
                  x18 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * d')) (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a')) (Z_to_bv 64 10) (Z_to_bv 64 rp) x23
                  (Z_to_bv 64 (bv_unsigned sp + -405)) x25 (Z_to_bv 64 48) (Z_to_bv 64 99) x28' x29' x30' x31')
             (K_Ft K) (Z_to_bv 64 0x294a8) fc None m1 (seg_rom psegs))) ->
    forall x1, evt psegs Q
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 14757395258967641293) x10 x11 x12 x13 x14 x15 x16 x17
               x18 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * d)) (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a')) (Z_to_bv 64 10) (Z_to_bv 64 rp) x23
               (Z_to_bv 64 (bv_unsigned sp + -405)) x25 (Z_to_bv 64 48) (Z_to_bv 64 99) x28 x29 x30 x31)
          (K_Ft K) (Z_to_bv 64 0x29234) fc None m (seg_rom psegs)).
  Proof using AB AF GLO J256 ROOM SPHI SPLO.
    induction k as [|k IH]; intros until o'; intros MV BIG LW LB REL Hlo Hd Hr Hrp ALLW LB37 HF Hroom CONT x1; [discriminate HF|].
    destruct K as [pad jk40 jk8 jk3 jk12 jk37 p1 prefix pl plz pfx Ft]. cbn [K_p1 K_prefix K_pl K_Ft K_jk12 K_jk37] in LB37, CONT |- *.
    pose proof (zr_word sp : (0 <= bv_unsigned sp < 2^64)%Z) as Rsp.
    assert (Rfw : (0 <= Fp < 2^64)%Z) by apply (zr_word fw).

    rewrite fmt_fp_fint_step in HF. rewrite (proj2 (Z.leb_le d r)) in HF by lia.
    unfold fmt_fp_fint_body, fmt_u, FMT_U_FUEL in HF.
    destruct (fmt_u_loop 21 (znth big d, 9%Z, zrepeat 0%Z 37)) as [[[y0 s'] b']|] eqn:HUL; [|discriminate HF]. cbv beta iota zeta in HF.
    pose proof (ALLW d) as Rv.
    pose proof (fmt_u_loop_res _ _ _ _ _ _ _ HUL ltac:(lia)) as (Hy0 & Hs' & Lb' & Hb'1 & Hb'2).
    pose proof (ndig_fuel_le 21 (znth big d) 9 ltac:(lia) ltac:(lia) ltac:(change (10^9)%Z with 1000000000%Z; lia)) as Hnd.
    pose proof (ndig_fuel_nonneg 21 (znth big d)) as Hnd0.
    assert (Lb : length b' = 37%nat) by (rewrite Lb'; reflexivity). clear Lb'. rename Lb into Lb'.
    assert (MI : mem_inv psegs m) by (destruct MV as ((MI & _) & _); exact MI).
    pose proof (u32arr_read psegs _ _ _ d _ _ BIG (nth_error_wnth ws d ltac:(lia) ltac:(lia)) ltac:(lia) eq_refl) as RD.
    zs. rewrite zx32_wval. rewrite <- (REL d) by lia.
    set (v := znth big d) in *.

    assert (J00 : forall m2 bf2 (sf : Z) (bfin : list Z) (x11' x12' x13' x14' : word),
      emw (MidK pad jk40 jk8 jk3 jk12 bf2 p1 prefix pl plz pfx Ft) estrp ppl fl2 a8v v440 oc m2 fc ->
      u32arr psegs m2 (bv_unsigned sp + -1056) ws -> length bf2 = 37%nat ->
      (0 <= sf <= 9)%Z -> length bfin = 37%nat ->
      (forall i, (sf <= i < 9)%Z -> nth_error bf2 (Z.to_nat i) = Some (Z_to_bv 8 (znth bfin i))) ->
      (if negb (d =? a') then fmt_fp_zfill ZFILL_FUEL (s', b') else if s' =? 9 then Some (s' - 1, zupd b' (s' - 1) CHR_0) else Some (s', b'))%Z = Some (sf, bfin) ->
      evt psegs Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 14757395258967641293) (Z_to_bv 64 (bv_unsigned sp + -405 + sf)) x11' x12' x13' x14' x15 x16 x17
                 x18 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * d)) (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a')) (Z_to_bv 64 10) (Z_to_bv 64 rp) x23
                 (Z_to_bv 64 (bv_unsigned sp + -405)) x25 (Z_to_bv 64 48) (Z_to_bv 64 99) x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x292c4) fc None m2 (seg_rom psegs))).
    { intros m2 bf2 sf bfin x11' x12' x13' x14' MV2 BIG2 LB37b Hsf Lbfin REL2 HZF.
      rewrite HZF in HF. cbv beta iota in HF.
      clear dependent m. dest_emw2 MV2. dest_wfile WF.
      zs. zs. cbv beta. zs. rewrite FLG. zs. if_cases Kfe; zify_cond Kfe; [exfalso; lia|].
      zs. zs. replace (Z_to_bv 64 (bv_unsigned sp + -396 - (bv_unsigned sp + -405 + sf))) with (Z_to_bv 64 (9 - sf)) by (f_equal; lia).
      zs.

      pose proof (u8arr_of_rw_cells _ _ _ _ _ BF) as BFA.
      pose proof (bytes_at_slice _ _ _ (Z.to_nat sf) (Z.to_nat (9 - sf)) (proj1 BFA) ltac:(rewrite LB37b; lia)) as SRC. clear BFA.
      rewrite (rel_slice9 bf2 bfin sf REL2 ltac:(rewrite LB37b; lia) ltac:(rewrite Lbfin; lia) ltac:(lia)) in SRC.
      rewrite Z2Nat.id in SRC by lia.
      set (obs := zsub bfin sf (9 - sf)) in *.
      assert (Lobs : length obs = Z.to_nat (9 - sf)) by (subst obs; apply zsub_length; lia).
      set (pbs := zb obs) in *. assert (Lpbs : length pbs = Z.to_nat (9 - sf)) by (subst pbs; rewrite zb_length; exact Lobs).
      set (c0 := zb oc) in *. assert (Lc0 : length c0 = length oc) by (subst c0; apply zb_length).
      set (jk := skipn (length oc - length o0) junk0) in *.
      assert (Ljk : (length jk = length junk0 - (length oc - length o0))%nat) by (subst jk; apply skipn_length).
      pose proof (fint_extends _ _ _ _ _ _ _ _ HF) as EXT. apply extends_length in EXT. unfold out in EXT. rewrite app_length, Lobs in EXT.
      destruct (stk_split psegs _ _ (bv_unsigned sp + -1056 - 64) _ ST ltac:(lia)) as [STlo STf]. clear ST.
      zs.
      lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
        eapply evt_cut;
        [ eapply fwritex_callR;
          [ exact FC | exact BUF | exact FLG | exact LBF | exact Bpos | exact Bhi | exact SEPfb
          | exact SRC
          | rewrite Lpbs, Z2Nat.id by lia; reflexivity
          | rewrite Lpbs, Ljk; lia
          | exact STf
          | hyp
          | lia | lia | lia | lia | lia | lia | lia | lia | lia ]
        | clear FC BUF STf; post_call segs m ]
      end.
      norm_rsegs.
      match goal with X : stk _ _ (bv_unsigned sp + -1056 - 64)%Z _ |- _ =>
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof (stk_merge psegs mm _ _ _ STlo X ltac:(lia)) as ST end; clear STlo X end.
      lazymatch goal with X : wfile _ _ _ _ _ _ _ (c0 ++ pbs) _ |- _ =>
        subst c0 pbs; rewrite <- zb_app in X; subst jk; rewrite skipn_skipn, zb_length, Lobs in X;
        replace (Z.to_nat (9 - sf) + (length oc - length o0))%nat with (length (oc ++ obs) - length o0)%nat in X by (rewrite app_length, Lobs; lia) end.
      match goal with X : bytes_at _ _ (bv_unsigned sp + -405 + sf)%Z _ |- _ => clear X end.
      unfold out in HF.
      zs. zs. replace (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * d + 4)) with (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * (d + 1))) by (f_equal; lia).
      zs. if_cases Kend; zify_cond Kend.
      -
        destruct k as [|k']; [discriminate HF|]. rewrite fmt_fp_fint_step in HF. rewrite (proj2 (Z.leb_gt _ _)) in HF by lia.
        injection HF as <- <-.
        eapply CONT; [ unfold K_set37; cbn [K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft]; mk_emw | exact BIG2 | exact LB37b ].
      - eapply IH with (K := MidK pad jk40 jk8 jk3 jk12 bf2 p1 prefix pl plz pfx Ft) (oc := oc ++ obs) (estrp := estrp) (ppl := ppl) (fl2 := fl2) (a8v := a8v) (v440 := v440) (lo := lo) (zm := zm) (r := r);
          [ mk_emw | exact BIG2 | exact LW | exact LB | exact REL | dlia | dlia | dlia | exact Hrp | exact ALLW | exact LB37b | exact HF | exact Hroom | exact CONT ]. }

    assert (Jc8 : forall m2 bf2 (x10' x12' x13' x14' : word),
      emw (MidK pad jk40 jk8 jk3 jk12 bf2 p1 prefix pl plz pfx Ft) estrp ppl fl2 a8v v440 oc m2 fc ->
      u32arr psegs m2 (bv_unsigned sp + -1056) ws -> length bf2 = 37%nat ->
      (forall i, (s' <= i < 9)%Z -> nth_error bf2 (Z.to_nat i) = Some (Z_to_bv 8 (znth b' i))) ->
      evt psegs Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 14757395258967641293) x10' (Z_to_bv 64 s') x12' x13' x14' x15 x16 x17
                 x18 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * d)) (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a')) (Z_to_bv 64 10) (Z_to_bv 64 rp) x23
                 (Z_to_bv 64 (bv_unsigned sp + -405)) x25 (Z_to_bv 64 48) (Z_to_bv 64 99) x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x2928c) fc None m2 (seg_rom psegs))).
    { intros m2 bf2 x10' x12' x13' x14' MV2 BIG2 LB37b REL2.
      clear dependent m. pose proof MV2 as MV. dest_emw2 MV2.
      zs. zs. if_cases Kda; zify_cond Kda.
      -
        assert (Ed : d = a') by lia. rewrite (proj2 (Z.eqb_eq d a') Ed) in J00. cbn [negb] in J00.
        zs. zs. if_cases K9; zify_cond K9.
        +
          rewrite (proj2 (Z.eqb_neq s' 9) K9) in J00.
          zs. eapply J00; [ exact MV | exact BIG2 | exact LB37b | dlia | exact Lb' | exact REL2 | reflexivity ].
        +
          rewrite (proj2 (Z.eqb_eq s' 9) K9) in J00.
          zs.
          pose proof (u8arr_of_rw_cells _ _ _ _ _ BF) as BFA. clear BF.
          pose proof (u8arr_store_ok psegs _ _ _ (s' - 1)%Z _ BFA ltac:(rewrite LB37b; lia) eq_refl) as SOK.
          zs. change (le1 (Z_to_bv 64 48)) with [Z_to_bv 8 48].
          pose proof (u8arr_write psegs _ _ _ (s' - 1)%Z (Z_to_bv 8 48) BFA ltac:(rewrite LB37b; lia)) as BFA'. clear BFA. store_done.
          pose proof (rw_cells_of_u8arr _ _ _ _ BFA') as BF. rewrite upd_length, LB37b in BF. clear BFA'.
          zs. replace (Z_to_bv 64 (bv_unsigned sp + -405 + s' + -1)) with (Z_to_bv 64 (bv_unsigned sp + -405 + (s' - 1))) by (f_equal; lia).
          eapply J00; [ mk_emw | exact BIG2 | rewrite upd_length; exact LB37b | dlia | rewrite zupd_length; exact Lb' | | reflexivity ].
          intros i Hi. destruct (Z.eq_dec i (s' - 1)) as [->|Hne].
          * rewrite nth_error_upd_same by (rewrite LB37b; lia). rewrite znth_zupd_eq by (unfold zlength; rewrite Lb'; lia). reflexivity.
          * rewrite nth_error_upd_other by lia. rewrite znth_zupd_neq by lia. apply REL2. lia.
      - rewrite (proj2 (Z.eqb_neq d a')) in J00 by lia. cbn [negb] in J00.
        destruct (fmt_fp_zfill_res ZFILL_FUEL s' b' ltac:(lia) ltac:(unfold ZFILL_FUEL; lia)) as (bz & HZ & Lbz & Z1 & Z2).
        rewrite HZ in J00.
        zs. if_cases K0; zify_cond K0.
        +
          assert (Hs'0 : (s' = 0)%Z) by (apply Bool.andb_false_iff in K0; destruct K0 as [K0|K0]; apply Z.ltb_ge in K0; lia).
          zs. eapply J00; [ exact MV | exact BIG2 | exact LB37b | dlia | rewrite Lbz; exact Lb' | | rewrite Hs'0; reflexivity ].
          intros i Hi. rewrite Z2 by lia. apply REL2. lia.
        + assert (Hs'0 : (0 < s')%Z) by lia.
          eapply (L_zfillf ZFILL_FUEL) with (K := MidK pad jk40 jk8 jk3 jk12 bf2 p1 prefix pl plz pfx Ft) (b := b') (b' := bz)
            (oc := oc) (estrp := estrp) (ppl := ppl) (fl2 := fl2) (a8v := a8v) (v440 := v440);
            [ exact MV | exact BIG2 | exact LW | exact LB37b | dlia | unfold ZFILL_FUEL; dlia | exact Lb' | rewrite Lbz; exact Lb' | exact REL2
            | intros; apply Z1; [dlia | unfold zlength; rewrite Lb'; dlia] | exact Z2 | ].
          intros m3 bf3 MV3 BIG3 LB3 REL3.
          replace (Z_to_bv 64 (bv_unsigned sp + -405)) with (Z_to_bv 64 (bv_unsigned sp + -405 + 0)) at 1 by (f_equal; lia).
          eapply J00; [ unfold K_set37 in MV3; cbn [K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft] in MV3; exact MV3
                      | exact BIG3 | exact LB3 | dlia | rewrite Lbz; exact Lb' | exact REL3 | reflexivity ]. }

    assert (Jb8 : forall m2 bf2 q sq bq kq (x12' x13' x14' : word),
      emw (MidK pad jk40 jk8 jk3 jk12 bf2 p1 prefix pl plz pfx Ft) estrp ppl fl2 a8v v440 oc m2 fc ->
      u32arr psegs m2 (bv_unsigned sp + -1056) ws -> length bf2 = 37%nat ->
      (1 <= q <= 9)%Z -> (1 <= sq <= 9)%Z -> length bq = 37%nat ->
      (forall i, (sq <= i < 9)%Z -> nth_error bf2 (Z.to_nat i) = Some (Z_to_bv 8 (znth bq i))) ->
      fmt_u_loop kq (q, sq, bq) = Some (y0, s', b') ->
      evt psegs Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 14757395258967641293) (Z_to_bv 64 q) (Z_to_bv 64 sq) x12' x13' x14' x15 x16 x17
                 x18 (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * d)) (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a')) (Z_to_bv 64 10) (Z_to_bv 64 rp) x23
                 (Z_to_bv 64 (bv_unsigned sp + -405)) x25 (Z_to_bv 64 48) (Z_to_bv 64 99) x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x2927c) fc None m2 (seg_rom psegs))).
    { intros m2 bf2 q sq bq kq x12' x13' x14' MV2 BIG2 LB37b Hq Hsq Lbq REL2 HU.
      clear dependent m. dest_emw2 MV2.
      destruct kq as [|kq']; [discriminate HU|]. rewrite fmt_u_loop_step in HU.
      rewrite (proj2 (Z.eqb_neq q 0)) in HU by lia. cbn [negb] in HU.
      destruct kq' as [|kq'']; [discriminate HU|]. rewrite fmt_u_loop_step in HU.
      rewrite (Z.div_small q 10) in HU by lia. cbn [Z.eqb negb] in HU. injection HU as _ Es' Eb'.
      rewrite (Z.mod_small q 10) in Eb' by lia.
      zs. rewrite lor48_digit by lia. zs. zs.
      pose proof (u8arr_of_rw_cells _ _ _ _ _ BF) as BFA. clear BF.
      pose proof (u8arr_store_ok psegs _ _ _ (sq - 1)%Z _ BFA ltac:(rewrite LB37b; lia) eq_refl) as SOK.
      zs. rewrite le1_small by lia.
      pose proof (u8arr_write psegs _ _ _ (sq - 1)%Z (Z_to_bv 8 (48 + q)) BFA ltac:(rewrite LB37b; lia)) as BFA'. clear BFA. store_done.
      pose proof (rw_cells_of_u8arr _ _ _ _ BFA') as BF. rewrite upd_length, LB37b in BF. clear BFA'.
      replace (Z_to_bv 64 (sq + -1)) with (Z_to_bv 64 s') by (f_equal; lia).
      eapply Jc8; [ mk_emw | exact BIG2 | rewrite upd_length; exact LB37b | ].
      intros i Hi. subst b'. rewrite <- Es' in *.
      destruct (Z.eq_dec i (sq - 1)) as [->|Hi1].
      { rewrite nth_error_upd_same by (rewrite LB37b; lia). rewrite znth_zupd_eq by (unfold zlength; rewrite Lbq; lia). unfold CHR_0. reflexivity. }
      rewrite nth_error_upd_other by lia. rewrite znth_zupd_neq by lia. apply REL2. lia. }

    pose proof (rw_cells_CB_length _ _ _ _ _ ltac:(destruct MV as (_ & _ & _ & _ & _ & _ & BF & _); exact BF)) as LB37'.
    zs. if_cases K10; zify_cond K10.
    -
      zs. zs. if_cases Kz; zify_cond Kz.
      +
        rewrite Kz in HUL. rewrite fmt_u_loop_step in HUL. cbn in HUL. injection HUL as _ Es' Eb'.
        replace (Z_to_bv 64 9) with (Z_to_bv 64 s') by (f_equal; lia).
        eapply Jc8 with (bf2 := jk37); [ exact MV | exact BIG | exact LB37 | ].
        intros i Hi. lia.
      + eapply Jb8 with (bf2 := jk37) (bq := zrepeat 0%Z 37) (kq := 21%nat); [ exact MV | exact BIG | exact LB37 | subst v; dlia | dlia | reflexivity | intros; lia | exact HUL ].
    -
      zs.
      replace (Z_to_bv 64 8) with (Z_to_bv 64 (9 - 1)) by reflexivity.
      eapply (L_fmtu9f 21) with (K := MidK pad jk40 jk8 jk3 jk12 jk37 p1 prefix pl plz pfx Ft) (b := zrepeat 0%Z 37)
        (oc := oc) (estrp := estrp) (ppl := ppl) (fl2 := fl2) (a8v := a8v) (v440 := v440);
        [ exact MV | exact BIG | exact LW | exact LB37 | dlia | change (10 ^ 9)%Z with 1000000000%Z; subst v; dlia | dlia | subst v; dlia | reflexivity | intros; lia | exact HUL | ].
      intros m2 bf2 q sq bq kq x12' x13' x14' MV2 BIG2 LB2 Hq Hsq Lbq REL2 HU2.
      clear dependent m. pose proof MV2 as MV. dest_emw2 MV2.
      zs. replace (Z_to_bv 64 (sq - 1 + 1)) with (Z_to_bv 64 sq) by (f_equal; lia).
      zs. if_cases Kq; zify_cond Kq; [|exfalso; lia].
      eapply Jb8; [ unfold K_set37 in MV; cbn [K_pad K_jk40 K_jk8 K_jk3 K_jk12 K_jk37 K_p1 K_prefix K_pl K_plz K_pfx K_Ft] in MV; exact MV
                  | exact BIG2 | exact LB2 | exact Hq | dlia | exact Lbq | exact REL2 | exact HU2 ].
  Qed.

End FmtFp.
