(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/B/F_fmt_fp_ta98.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 56 of its 432 lines of code are new or changed and 55 lines of the source are left out. *)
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
Ltac2 kr_t_F_fmt_fp_ta98 () := KReplay.lz_vm "#%3cI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit5GzFPA3Lib5Fcsr05fcsr0!t$lB1A<F_fmt_fp_pre4midK00!uP<4list!sF/!w$4Z00C;!tjk=!tj+ta985FmtFp4midw!xQ>Z01C!v;d4GzFP3Lib3Arr6u32arrC!x;n6ImageA5bsegsC56Stdlib6ZArith6BinInt1Z3addC!{V@;bv_unsigned!v2@3!{8G1!xf25Logic2eq!y$>3nat00C!{q<lengthK!se@2!sEA!te93and00!vZ<2le!sB>t!y9j4Spec6Prelim4znthC!}Nvlib4wval!xO@2!x&9or!vB>3mul!sC=opp!sC=powC!w\8not!s\=sub!sC=lor!w\o!#34$5CHR_f!ty9iff!t\<4land!#5]<prod00!t}j1P<!tz$_splitH6ffp_H3C!#80x8K_prefix!t-z4K_pl!~-<!#;`&1K!vyA!#7in4Exec3evt!#:6~Fp;!uz'ost!u4n6MState2MS!s{n5Frame3mkR!#9U@7Z_to_bv!yB}FtC!#AZs3fcv!z@D2C9!tFc6Common8PropExec7seg_romC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK!#CN~1!#Bh~Fp4fin!y1{5K_pad!{Yn2FP4frm0!wcA3Sem7reg_ge!}{o4Step8rw_cells!#5R<list02I!~GnCells4cell00K!s~y1!s~z5!yqz6K_jk40!zw}jk8!{|~lz!t'~fx!#39~Fp2Fp!{dB!yd{2!x^~k3!zi~k12!t+~k37!t+m9F_fwritex5wfile!u-wlib2zb!#?w|p!#V<oMem7mem_!#;og!#CE15munch!}f~tFp3Wfp!u/uwmono!u/~tFp8hi!#<[$!u4t3stk!#>Yto!t|k!}B,X_Layout7got_ssp!t&w9ssp_guar!#C1n7ZBridge7zr_word!#TS28Zbitwise1Z<add_lor_land!#T{;;land_nonneg!sK<:lor!sJ'4!sJ&9micromega;ZifyClasses7rew_!#V;>6of_nat!smB5mkrel!#WA77iff_sym!t034Znat5Nat2Z7inj_iffK!#[=7eq01!t$3Peano2lt!s{>6inj_!sH@9is!vgC>pow_po!sN'!#]-74True!#]0=:pow!sf+!vd4:ZM!vo,!s_$!z/$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sR66VarMap1t03!sD@2!sD@1I!sD?!v@75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKi!#_#>uni!t\?4kind!vD8!t|39!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!#in<!v>%!uvG5!sJF6!tYE3!uKI!t`G3!y'<8B!sJ&!sH6!|8-CZ!sT$Checker_sou!y`?bool!#xB-!sF81!t@A=!t@0!sR6!|P&4find!#<6l=!#ER-3<zboxed_intro!#p_;3orb!sC<4neg!#k$=eqb!#==i!#k$,8ALT_FORM!#sC9x!#zKn!vP16!vP%00!wY{9!wY&eq!#==78eq_ind_r!w9=b2z!#oX=tb!u0z47palt_eq!x^u7INT_MAXI!t$t4flow!#pdk!t#-:!#PJ&en!t'j!#qi74!#gyt4v_!#ulk!#H%-Binr64!#~y'_lit!t4v6zr_lit!#9QH5!#:CD7!#f;D5alu64K!sN@5Instr5aluop09!w{u6alu!w}q8StepFast;sf_evt_stepK!$4xC1!#r<@D!#r<%_obligation_1!vYHinstr0:K!#oOG4tree02!sSO1!xW;?!s<2>!sc$!sE+:fetch_word!#>OA2!t0Z8is_ecallI!vFM!#n2A7DecodeC:d!s-$_any!yQw8sf_congTK!upY>machine_result01I!snY=!sn'state00!#w-uv_addiw!{dA9bv_!#5T$!sNA8bv_swrap!#w}H4sext!#4VH32!#4VM1!szFlow3!#zvvw!vn%!~yN;!#Xj<modulo!#H259SatDivModCZ_mo!#ZO&!#VmB7div_mo!#[D<3div!sC<=mod_pos_b!#K+?:comparison!#K2=!sL/2K!#XF<!#h1n9LiaTuning9zify_doneK!#L[?!#W//!#O^D!#X+%5!sOK7!sOK4!#>/=3Pol!#P{G7!#>tD!#??E4!#L&75False!#Egk2SF;SFW1_lemmas:swrap32!#J{:6!#J{$!~,u5v_lui!}W=shiftl!#6;Dconcat!tnvb_lui!#3sM1!#F9zor!#DKuv_sltu!#7tD2w0!uNv:!tM%_b2z!t+n!$9[%6w0!#If$!#:tK5!w#u8alu!w%%!|Hwsub!uUN!#<{v!uU$ub!zXxaddi!y,n4StepD!#Ps'!#K5&add!xezadd!#3?N8!sRN5!sRG;branch_cond03!#D_H6bv_lts!#Ii~!#OnA6!wZ&!tPv<sf_!v2&pc!#9i<ltb_l!#W$oSFModel;!z9&of_Z!#>ED6!#<w79False_i!#yW=!u7$ge!se85proj2!#4;w!w{q!}d$F!}d7_r!#4vy!~hx6v_andi!$K`Abv_wrap!#7sM:!#4czn!#4cH!#3c/2!#3cL!#ldl!#?/-;z!$&S$_lit!{^=!#q-+4Bool!s'$=negb_true!$%{?7eqb_n!#i8f!#j@8:!u4$t_m33!t1{9andn32_70!#Os73and0!v@7>!v@$f!#3}$!$,>>eqb_eq!$A$i!#kP31!t#{2C!t#n!$dl%7zrepea!$eoo!$a9%fmt_u!s~u!$[7&e!$Q_l!t+-9EPAD_FUEL!w3v4zup!u&wCHR_minus!t&u8CHR_pl!t%q!v,&2u8!}Z<9ltb_spec!$oi<7reflect!$k0?ax!sC<8max!t1$!#Qdxubw!t#vw!t#$!#HOM=!#]lM!#\IC2!sGC3!#PLxl!$oC<4lx!#x9wA!#x3-!$@v$!t3u9!uR$_b2z!#B/M4!#R|zl!#zkzb2z!#I?x!#`vv!#H0$nd!|rN3!vVn!#Oj'7sf_btg!$o;uC!#Kj&!%$T,C3!#Im$7tactics<f_equal_help!#BJ'5Lists4List9nth_erro!$1<<6to_nat!#DUz8sgtz_max".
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

  Hypothesis L_aec :
    forall m (x1 x5 x6 x7 x14 x15 x16 x17 x19 x26 x31 : word) (fc : fcsr0) K
      (ws : list word) (big : list Z) (lo a r rp z zm e p2 t2 a8 palt : Z),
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
    Z.lor t2 32 <> CHR_f ->
    (let? len := fmt_fp_len t2 (1 + p2 + palt) e in
     match len with
     | Ret v => Some (o0, v)
     | Cont (l, ebuf0, estr) => ffp_H4 o0 w fl t2 p2 (K_prefix K) (K_pl K) big a r z l ebuf0 estr
     end) = Some (o1, ret) ->
    evt bsegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) (Z_to_bv 64 (-1)) (Z_to_bv 64 2147483647) (Z_to_bv 64 (p2 + palt + 1)) (Z_to_bv 64 70) x14 x15 x16 x17
               (Z_to_bv 64 p2) x19 (Z_to_bv 64 6442328) (Z_to_bv 64 e) (Z_to_bv 64 rp)
               (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) (Z_to_bv 64 (Z.land t2 18446744073709551583)) (Z_to_bv 64 (Z.lor p2 a8)) x26 (Z_to_bv 64 p2)
               (Z_to_bv 64 fl) (Z_to_bv 64 t2) (Z_to_bv 64 a8) x31)
          (K_Ft K) (Z_to_bv 64 0xc0518) fc None m (seg_rom bsegs)).

  Hypothesis L_bb4 :
    forall m (x1 x5 x6 x7 x10 x14 x15 x16 x19 x26 x31 : word) (fc : fcsr0) K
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

  Lemma L_a98 : forall m (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x24 x25 x26 x27 x31 : word) (fc : fcsr0) K
      (ws : list word) (big : list Z) (lo a r rp z zm e p2 t2 a8 : Z),
    midw K m fc 0%Z ->
    u32arr bsegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    length big = 128%nat -> (forall i, (lo <= i < zm)%Z -> znth big i = wval ws i) ->
    (forall i, (zm <= i)%Z -> znth big i = 0%Z) ->
    (0 <= lo <= a)%Z -> (lo <= r)%Z -> (a <= zm)%Z -> (0 <= z <= zm)%Z -> (zm <= 128)%Z -> (r < zm)%Z -> (r = 0 \/ r = 122)%Z -> rp = (bv_unsigned sp + -1056 + 4 * r)%Z ->
    (forall i, (0 <= znth big i < 1000000000)%Z) ->
    (-2^20 <= e < 2^20)%Z -> (0 <= p2 < 2^21)%Z -> (0 <= t2 < 256)%Z ->
    (a < z -> znth big (z - 1) <> 0)%Z -> (Z.lor t2 32 <> CHR_f -> z <= a -> a = r)%Z ->
    (0 <= a8 <= 8)%Z -> (a8 = 0%Z <-> Z.land fl 8 = 0%Z) ->
    ffp_H3 o0 w fl t2 p2 (K_prefix K) (K_pl K) big a r z e = Some (o1, ret) ->
    evt bsegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * a)) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 p2) x19 (Z_to_bv 64 6442328) (Z_to_bv 64 e) (Z_to_bv 64 rp)
               (Z_to_bv 64 (bv_unsigned sp + -1056 + 4 * z)) x24 x25 x26 x27 (Z_to_bv 64 fl) (Z_to_bv 64 t2) (Z_to_bv 64 a8) x31)
          (K_Ft K) (Z_to_bv 64 0xc04c4) fc None m (seg_rom bsegs)).
  Proof using J256 L_aec L_bb4 RIP IFX CTX0 CKB0.
    ltac2:(KReplay.run1z (kr_t_F_fmt_fp_ta98 ()) [] "#6^~p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip'2p'3p'4g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q!sP%<O1S1=O1S1>pB1000Q1:!s%Vg002]g0047S1?g005US1@Q1:O1Q1@g0065S1AO1Q1A!s%>g006SS1Bf<fPf=g0086S1CO4g008Tg009jS1DfQg00;CS1Eg00;`S1FQ19p,2spO2S1Gg00<JS1H!vG5<hS1IQ!v9%JO1!s$-2S1Kf<!t6$=MS1Lg00=gS1Mg00>FS1NQ1:f=O2g00>fS1OQ!s%~!s%~!s%~!s%~!s%3g00?ES1P!{X%QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1X!xS%S1Y!xb0!s$HS1Z!s/'[O1!s$~!s$vS1\O3Q1LQ1MQ1NQ1Af=O2Q!s;%Ag00?dS1]g00@?S1^f>f0!{G$@[S1_f0f9O2O2!sd$Ag00A7S1`f@f1!sJ$BOfAf1O2O3!#38$i201ipB1120!}~$^f:f0!sd'Q1`!sT%Q1C!sW'!sR']Q1^Q1Cf?O2Q1^f?f>!tD%^f@f>!s/'<O2!sP,!s<&>f=!sP'>g00CkS1a!~F$8O1S1bO1S1cO2Q1_fBf?!u&$DIS1d!t`%fC!tY$!s3,!sa%I!s+'!s%%!#6Q%eO1S1fO1S1g!s7%hO1O3!uS'fCQ1EQ1Kg00DcS1i!sr$4O1S1jfDO2O2!w3$!u5+Q1`fIf0O2S1k!tm$Q1k!tM'!s%;I!s+-!tn+!t}22!u112Q!u,%lO1S1mO1!s$V2O2!wk/g00E@S1ng00E]S1o!u''!vC&p!u;-I!s?/qO1S1rO1S1sO1S1tO2S1uO1S1vfB!wf&Q1u!x9%!xQ'BO2S1w!sB&oQ!t'&IQ!sn%xO1S1yO2S1z!s]+!sS'!tR%!xl${O1S1|!sH%_fJfG!xs$F:S1}!zU,Mg00FSS1~fH!sc$3!uo%!y4$O1!#;T&}!{l+G0S20fD!sR$7O1S2!{u%GMS22O3O1Q1^fIfL!y3+MfL!{X-!ss$!u['D!z{%!sr%5O1S23O2!st$HeS24!sg&E!zg-g00I>S25p,2flQ23O2S26!ty%!t>%;g00I\S27Q1@Q!#<Z%O2S28O1S29g00J<S2:p,2o0p,1w!sn$fGfHg00KYS2;fRO1g00M9S2<fRO1fPfNfMfKfIO<g00NUS2=Q28g00O7S2>!t4-p,2o1p,3retO4O2S2?O3Q1?Q1Bf0fhfUQ1CO!uI$29Q!tP4JfKQ2;f1O1Q2<f1O1fSfQ!tJ$LO<Q2?O3g00OWS2@Q1Dg00PkS2Ap,2m0!t}$RUS2Bg00SjS2Cfig00U?S2DQ19Q1KO2S2Ep,2gpp,2tpfhfgffp,2spQ!sI&EQ1KQ1iQ1jfR!}f$2fefdfcfbfaf`f_f^!sP%fLO2f]!s\'a!}V1!}G2!}M5!s/2!s2%!|1%2FO1S2GO1S2H!s7%IO!}UDS2JO2S2K!tj&MO2!s0&P!s0'!uP0O!uP&\f[fZfY!sH%!wD$O2S2L!sb&K!sl+JO2fXOOg00UeS2Mf2O1!up4I!uy7!s>22Q2HO1S2N!u0/O!s/'PO1S2QO1S2R!uR-2S2Sg00WAS2TfW!xQ$XWS2UQ1:O1S2Vfjg00Y9S2WQ1DO1O7O3i212HHpB1121i222MV!s2$2fS!zb$=O1S2XQ!s%2!#EO3ZSQ11Q1qO1S2YQ1:O2Q1Bg00[?S2Zf;f:f9f8f7f6f5f4f3f2f1f0O<p+01@fl!{I@afbQ2;Q2Zf<!so9O<S2[!{g$Q2[O1fj!zh$efc!{h&Q1]g00\]S2\p+0!te$^@S2]Q2Zf=!s{9O<S2^O1O2!sb%_]S2_Q2TfnO1O1Q1]Q10Q2YO1S2`!#59'Q1FQ2Y!#=Q$a!#6n$2aO3O1S2b!sH$:g00a0S2cQ2MQ2Zf?f>!tN7O<S2dO1f1O2Q2cp,1Ff!xG$e!#>o+31k!wk$!uQ&aZS2fQ1D!uT$!zz$GQ!#I93!ys$5O1S2gO1S2h!yL1ig00c3S2jg00cSS2kg00dkS2l!zy'CO2S2mO1S2nQ2jQ!sG$fCS2oQ1[g00g[S2pQ!vR&!sF$Q!sb'p,1wO2O1S2q!s@5t!s@%r!s@'oQ1Wg00i9S2s!su5LO1S2t!s7-KO1S2u!s}2g00jVS2v!sf$S2!tK$!sI5l3S2x!sI&y!sI6!ye$!sD$z!sg9mPS2{O2!|s$o1S2|Q2kO1O3S2}O3!s$64Q1]Q!wnA!#5U&!#5,$~O1S30!wn031!wC+oQQ!wV$32!vZ-Rg010iS33!vZ+!td'!tO@!#3},!t?34!t+-Yg012FS35!t+5!t&C!uP+GO1S36O1S37!t5/8!t5-Zg013dS39!t59g015BS3:!t7%2{p,3fl0p,2j1p,2j2p,4lbfwp,1Bg016\S3;p,2o0O1p,5junk0O9!}y$!#E,&2;!xW%3<O2Q1^Q3<Q1a!wJ%3=!#A]'!sT+z!sL%2z!#A+0!sI/w!#Eu$2w!#Ba,8O1S3>O2S3?!sW+LQ1AQ2y!vL$!#Gm42Q!}x6!s%%4O1S3@!wp-!s$4S3AQ3<!#Gi$!tf&g0186S3B!ud&C!ts%3C!#Dr%!s$9Q2@Q1DQ!#>s'Q2BQ2C!wB&!#>\,p+01A!#7u$~!#>b:j!sy%f}f|f{fzfyfxfwfv!#;~%dO2S3DfuQ!#=0'e!#<B'hO2S3E!sy6g!sy&tfsfrfqQ!#<~'cO2S3F!s3&bO2S3GfpOOf3Q2SQ2TfoO1Q2Vp+01CQ!#;T,f1Q!#8t$DQ2]Q2d!#8R%Q!#8M$qO!#8M%2`Q!#7{&Q!#7v'BfAf@!#7|4O<!#7s&e!#O$/3!|A0EQ2i!{j'n!{s-[Q2pQ2Z!t#7f6f5O<S3H!#5|-!#6b'!#6Q/Q2sQ!sN1!#6D'!#6<2Q2v!sQ$S3I!#5l7x!sD&J!#629!sD%K!sD%!#5`FEQ!#5+&Q!#4z0Q33!u'+!#4u;EQ!#4Q0Q35!s[5!sY4!#3u/Q39!sY:!#3k$E!#3k@Q!#3fE!v3%L!#3f%LQ!#3^53K!sD&K!#3^;3I!}i&IQ!#3K23JQ1EQ3AQ3L!~R0Q3B!tK&M!sb&M!~MA!{R+r!{R@C!{T9!{RIF!{RB!|U8f6O<S3N!{RJN!{RMNO1S3O!{R;!sD$P!{R;!sD$Q!{RMF!{R@N!{RBF!{R7N!{R@F!{R7N!{R=F!{Rf!v3$R!{4&R!{R8Q!sD&Q!{R=O!zn&O!{R5P!{R'R!{R5!tK$S!sb&S!{R>!#:w<F!#:w3Ep+0!vn%C!#:z:n!s|%p+01Bp!#;R,!#;3&Q3Efy!#:y+i!#:y'lO2S3T!sx6k!sx%!#;j$fu!#:y+gO2S3U!s3&fO2ftOOf7!#:v%s!#:v'G!#:v/0!~5&t!~5@FfEfD!~;5!~5II!~5BD!#3<8O<S3V!~5JV!~5MVO1S3W!~5;!sD$X!~5;!sD$Y!~5MI!~5@V!~5BI!~57V!~5@I!~57V!~5=I!~5f!v3$Z!}o&Z!~58Y!sD&Y!~5=W!}Q&W!~55X!~5'Z!~55!tK$[!sb&[!~5?!{A;G!{C9!{AIJ!{AB!|D8f:O<S3\!{AJ\!{AM\O1S3]!{A;!sD$^!{A;!sD$_!{AMJ!{A@\!{ABJ!{A7\!{A@J!{A7\!{A=J!{Af!v3$`!z{&`!{A8_!sD&_!{A=]!z]&]!{A5^!{A'`!{A5!tK$a!sb&a!{A<!#:N<J!#:N3Ip+01Hp+01G!#:N:r!s|%p+01Fp!#;%1!#:b2Q3Tf}!#:Z+m!#:Z'pO2S3b!t+6o!t+%!#ON&!#:Z+k!sb+jO2fxOOf;!#:W%w!#:W'K!#:W2!~,7IfH!~17O<S3c!~0GM!~0B!t+8f=O<S3d!~0Jd!~0MdO1S3e!~0;!sD$f!~0;!sD$g!~0MM!~0@d!~0BM!~07d!~0@M!~07d!~0=M!~0f!v3$h!}j&h!~08g!sD&g!~0=e!}L&e!~05f!~0'h!~05!tK$i!sb&i!~0=!vC/N!zN?3c!z1Jc!z1McO1S3j!z1;!sD$k!z1;!sD$l!z1MN!z1@c!z1BN!z17c!z1@N!z17c!z1=N!z1f!v3$m!yk&m!z18l!sD&l!z1=j!yM&j!z15k!z1'm!z15!tK$n!sb&n!z1:!#99<N!#993Mp+01Lp+01K!#99:v!s|%p+01Jp!#9l1!#9M5Q3bp!#am$!#9?&q!#8['tO2S3o!t26s!t2,!#Mh+!#9E+o!sh+nO2f|OOf?!#9E%{!#9E'O!#9E2!y;'P!#8QAKfJ!#9]6O<S3p!}FJp!}FM!sQ$!}C9!sA;<!sA-!}=GQ!}=?2ZfL!ui9O<S3q!}ZBQ!}Z7q!}Z@Q!}Z7q!}Z=Q!}ZfqO1S3r!}<&r!}Z72<!sL&s!sL&s!#lU<v!sQ&t!}-&t!}j42x!sI$!}o'r!}o5!sg$u!sg&u!}o;!vV/R!x4BM!x69O<S3v!x4BR!x47v!x4@R!x47v!x4=R!x4fvO1S3w!wf&w!x4;!sL$x!sL&x!x4@!sQ$y!wK&y!x48v!x4,w!x45!sg$z!sg&z!x48!#6{<R!#6{3Qp+01Pp+01O!#6{:zO!#5o'Np!#7V1!#775Q3op!#]q$!#6{&u!#69'xO2S3{!t26w!t2,!#J=2!#7%+s!sn+r!#7N%OOfC!#7+$p+01@!#7/'S!#7/:T!{8BOfN!{<7O<!{5BU!{562ZfP!sw9O<S3|!{R@U!{R7|!{R=U!{Rf|O1S3}!{+&}!{R;!sL$~!sL&~!{R@|O1S40!zi%40!{R8|!{R,}!{R5!sg$1!sg&1!{R9!vT/V!wL9Q!wN9O<S42!wL@V!wL6!sY9!wL%V!wLe42O1S43!v~%43!wL:!sL%4!sL&4!wL?!sQ%5!vc&5!wL742!wL+43!wL4!sg%6!sg&6!wL6!#3v<V!#3v3U!}<$!}Z$!#3v:~O!~j+Rp!#4Q1!#425Q3{p!#WA$!#3v&y!#3-'|O2S47!t26{!t2,!#Dz2!#3v+w!sn+v!#4I%OOfG!#3v+D!#3v'W!#3v:X!zP9SfR!zT7!#3m3!zM1Y!zM62ZfT!su9O<S48!zj=Y!zjf8O1S49!zD&9!zj;!sL$:!sL&:!zj@!sQ$;!z%&;!zj88!zj,9!zj5!sg$<!sg&<!zj7!vo/Z!vo9U!vq9O<S4=!vo=Z!vof=O1S4!$RY$Q4>!vo;!sL$!$SQ$Q4?!vo@!sQ$@!v-&@!vo8=!vo,>!vo5!sg$A!sg&A!vo4!~Y=Z!~Y4Y!{w$!|=$!~Y:p+01CO!}P+!|i$!#37-!~p6Q47p!#Pd$!~\'}!}l'p+01AO2S4B!t89@!t8,!#@a2!~b,{!~b+z!#35%OOfK!~b,H!~b+[!~b;\!y|9WfV!z$7!~b9!yy%]!yye2ZfX!tI9O<S4CO1S4!$Qi$Q4D!z>;!sL$E!sL&E!z>@!sQ$F!yU&F!z>8C!z>,D!z>5!sg$G!sg&G!z>5!v:+^!v:hY!v<9O<S4HO1S4I!ul&I!v:;!sL$J!sL&J!v:@!sQ$K!uQ&K!v:8H!v:,I!v:5!sg$L!sg&L!v:2!}P=^!}P4]!ze$!{'$!}P>GO!|>+Zp!~-2!}d6Q4Bp!#K9$K!}F,B!}S/EO2S4M!t;9D!t;,!#>>2!}S+p!}{%!}V&~!~%&OOfO!}V,L!}V+_!}V2!yM%`!yMh!$Sw%!yS3O<S4NO1S4O!y#&O!yM;!sL$P!sL&P!yM@!sQ$Q!xd&Q!yM8N!yM,O!yM5!sg$R!sg&R!yM3!uS5]!uU9O<S4SO1S4T!u,&T!uS;!sL$U!sL&U!uS@!sQ$V!tj&V!uS8S!uS,T!uS5!sg$!#~8%4W!uS0!{x=b!{x4a!y2$!yM$!{x>KO!zc+^p!|V2!|46Q4Mp!#G;$!{x-F!{x/IO2S4X!t;9H!t;,!#;Z2!{x0D!sw/C!|Q&OOfS!{{,P!{{+c!{{2!xi2_f^!xm7O<O1S4!$&a%4Y!xf:2Z!$_?$!sh5O<S4ZO1S4[!si&[!y'@!sQ$\!xB&\!y'8Z!y'+2;!s4$!y05!sl$!#|#%4]!y01!u05a!u29O<S4^O1S4!#};%4_!u0@!sQ$`!tB&`!u08^!u00^!u07!sl$!#}M%4!#}M-!{8=f!{84ep+01d!xb$!{8>O!y{,bp!{n2!{L6Q4!{@$Z!{80J!z?/MO2S4b!t;9L!t;,!#9B2!{80H!sw/G!{i&OOfW!{8,T!{8+g!{8<!xF$!$fo,!xJ/!{8%c!xC&c!xC?2Z!$g^0!sm,O<S4dO1S4!#ws%4e!x`8d!x`0d!x`7!sl$f!sl&f!x`/!t[5e!t]9O<S4gO1S4h!sm&h!t[8g!t[0g!t[7!sl$!#yZ%4!#yZ+!z;=j!z;4ip+01h!we$!z;>S!x~,fp!zq2!zO6Q4!s8$^!z;0N!yB/QO2S4j!t;9P!t;,!#7]2!z;0L!sw/K!zl&OOf[!z;,X!z;+k!z;<!wq$gff!wu7!z;%!$xw%4k!wn72Z!$o:$!se5O<S4l!x30l!x37lO1S4m!t1&m!x3,!t32i!t59O<S4n!t30n!t37nO1S4o!t3&o!t3&!y>=n!y>4mp+01l!vh$!y>>W!u2%S4!sZ$!s9$!yw/!yU6Q4!sL$b!yA0RO2S4q!s6,UO2S4r!tA9T!yD,!#5i2!yD0P!yD/O!yu&OOf_!yD,\!yD+o!yD3!wO-kfj!wS7O<S4s!wO0s!wO62Zfl!sh9!z%%!#sL%4t!wi'1]g019RS4u!#Qj$2!s;+:iS4vg01<@S4w!x0$!sE%3!sE%=bS4xQ1D!s@2!#R['22!vh$!$lS4!$aS$qO1S4yO1S4z!$aH,2S4{g01?9S4|fmO1O4!t;%@`S4}!s~,~!s~$a!$bY6!$gI'@O1S4~O1O1S50!$bW12S51Q1K!t+'B5S52!t+'g01CNS53!#Tf&!#{O%g01DjS54!#{O$!#TQ&S55O4Q!sc,Q5!#a&'lp,6canary!sW16O4O!#?e+!|0;22!|0321p+020!yT$!|0>[!zm,np!|f2!|A6Q4rp!#>s$!|,-V!{1/YO2S57!t;9X!t;,!#7X2!|&0TO2S58!s6,SO2S5!s0$aOOfc!|0,`!|0'23!|00]Q!z^+4!#4i$4vQ!zT-5!z:%!zO15!zO25Q4{Q4|fp!yn&Q!yi+5Q!x~,!x<,5Q53Q!xO15Q54Q!x12!t[46!t[76!t[26!t[&q!t[46!t[86!t[56!t[3!yd=6!yd45!vj$p+023!yd>_!xO+2!s'$!zB/!yx6Q57p!#>D$!yd-Z!yd/]O2S5:!t;9\!yd,!#7{2!yd0XO2S5;!s6,W!z@&OOfg!ya,d!ya+7!#6k1!wt18!wt79!wt29!wt&t!wt49!wt89!wt59!wt4!tD4:!tD2:!tD&u!tD4:!tD8:!tD5:!tD1!y8=:!y849!v<$!v_$!y8>c!y8,6p!yn2!yL6Q5:p!#>>$!y8-^!y8/aO2S5<!t;9`!y8,!#5-2!y80\!sw/[!yi&OOfk!y5,h!y5+;!y53!wZ0<!wZ2=!wZ&x!wZ4=!wZ8=!wZ5=!wZ2!t,/>!t,&y!t,4>!t,8>!t,5>!t,/!x_=>!x_4=!uf$!v1$!x_>g!x_,:p!y=2!xs6Q5!sx$2!x_0b!wf/eO2S5=!t;9d!t;,!#4%2!x_0`!sw/_!y8&OOfo!x_,l!x_+?!#ku92@!wC&{!wC4A!wC8A!wC5A!wC0!si/B!si8B!si5B!si,!x+=!$zv32A!u8$!uV$!x+>k!vo,>p!xb2!x@6Q5!sG$6!x+0f!w3/iO2S5>!t;9h!t;,!~u3!x+0d!sw/c!x]&OOfs!x++20!x++C!}e3!w#'D!w#8E!w#5E!w#-!sQ/F!sQ5F!sQ'!wP=!$kO32E!t\$!tz$!wP>o!v;,Bp!x-2!wd6Q5!s8$:!wP0jO2S5?!s6,!$XC'!t;3l!t;,!}f3!wP0h!wP/g!x%&OOfw!wP,4!wP+!$l&2!vT+H!vg5I!vg'g01FHS5@!v8$O!%9]$^Q1CQ1!#rI%1G!#Rd%S5AeQ5AQ!sR$fw!sR/2{!sR%2{!sR&g01Gcp!#?x&lO!%Pg'EQ!#3:$!s>'S5BQ!zK$!s8+O2Q!$9/$!sI,CO3g01HKp!#3s&!vv$4!tK'5!s>/O2Q1d!s@%!s=$O2!s3,mO2S5D!tn&I0p!#4o&n!su0!s>0!zQ%!sh'20!su/nO2S5E!su'TS5F!u\$!%Ti%!xJ$O2S5GQ!%U+'Ag01J;S5HQ5GO1S5IQ1cO3S5Jg01J[S5K!sd$A!sm%O1Q5H!s]%O1!s?$Mg01K@!vi&5Hf1!sI$f0O1!t-&Mf1f0!vK$K]!s1$2O3i241ypB0124i251x!s1$5S5LQ5GQ5Ig01L@S5!tE$5IO2Q1\Q1cQ!s7%1cO2S5N!%Ai$kO4Q5JQ!u\0:!{r$O2S5O!u\-Q5HQ5OO1S5P!uW&QQ!uR?5LQ5OQ5P!tD&5P!tU,!tJ&mO4Q5QQ5Fg01LZS5R!tL$=!#rh'2S5S!%]/U!s%~!s%~!s%~!s%a\!#U,1!s$~!s$~!s$^S5T!#5_$5HQ5SO1S5UQ1|O2S5V!{g,5R!{b$_g01M2Q5SQ5U!{_'UO2Q5TQ1|!}6'|O2O<p,4J256O4S5WQ5Vg01MTS5X!#3m+<O2S5YO1!#4p%5HQ5YO1O2Q!sK+,2o1O2S5ZO1S5[!sN-!s7$\O2S5]!sT0!|a$^O1S5_!sT-!s7$`O2S5a!sT'!~`$@O2S5b!tO0b!tO'!u~%c!sA'UO2S5dg01N9S5e!%[q,IQ1fO1S5!s'$gO1S5hO2S5iQ1_Q1CQ1pO2S5j!sm'!#ji%1C!%@{%!sS%kO2!%ZZ-S5l!#:k&!sd$mg01NaS5ng01O=S5!s`&f1O3pB0000i262HapB0126S5pQ5mQ5n!tA'!t'/!sF$qQ!u7%2!vy$rQ!tl+21!tl2!sH%s!tl3t!t/&!tW%21!tW,!tQ'u!tQ1s!tQ3v!tQ&1yO2S5w!tQ,1y!tQ,z!tF3x!tF01y!tF5y!tF0!sh0!sF$z!tF'tO2S5{!tF-t!tF,u!tF3|!tF1t!tF5}!tF1u!tF3~!tF&3>O2S60!tF,3>!tF+3?O2S61!tI062!tI03>!tI463!tI03?!tI264!ui'aQ!zb$65O2S66!tQ,65!xd2!sH%7!u|268!tY065!tY59!tY0!sh0!sF$:p-0p-!%l#$!s%-2jg01OaS6;g01PMS6<g01Q9S6=!#?`$QbS6>!sR$UO2S6?Q!s?$Q!s:&TO2S6@!s4'PO2S6AO3S6BO3g01RKS6CO2S6DQ2jQ6;Q!s/]|Q6;!$T$%!s$-Q1@!s>$g01S7S6E!th$!s+9g01SUS6FQ1Af5O2f5g01T3S6GQ1AO1O4S6Hf5Q!s5+!s202!s2-1!s{'!s8%f3!s625!s65!tB$4O2S6IO4S6JO4O4O4g01TQS6K!sM$g01ToS6Lg01USS6M!s;'V>S6Ng01V]S6OQ6Og01W=S6Pg01W]S6QQ!sQ&Q6NQ!sG$Q!sB$XAS6R!sB;eS6S!v/%YPS6T!x$$!wl$Ug01Z3S6Vg01ZZS6W!sA$3O2S6X!t~$[=S6YO7S6Zg01[]S6[!t27Q!tI9Q!tD$Q6UQ6VQ!t&&!%mW%2S6\O4Q!t&%]!sfNI!sf+^!sf+_O7O7Q2UQ6OO1Q6L!sr9Q!u0b7O2S6`!tC&g01\AS6a!sc9]Q!tbJ!tK>g01\eS6b!tV$XQ6`!|n$]HS6cQ!s<&\Q6^O3S6d!tc&!uyx^Q6cQ6U!w3+e!sVB!vK$5fO2S6f!sa0!tnF!ys:_g01]oS6g!sE7f7O6S6h!t+]]Q!t#:8O6S6i!t#/!sh:Z!v1BX!y\$!wl'O7O8!s$,g01^S!sc,PO2S6jg01_5S6kf0f2Q5Mg01_gS6lg01`GS6mO2S6nQ1LQ!s9%gf0f2O2Q6mO3dg01a!tD$1Cf1O3S6oO4S6pi274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1pB012:i2;4__x2!s4$;i2<4__x3!s4$<i2=4__x4!s4$=i2>4__x5!s4$>i2?4__p!sl%?i2@4__p!sl%@!#:99!#Sd%f0O2S6q!#SZ'f!~P$r!s3&2O2S6sO2!#T=,f5!#U#$6s!s6&3O2S6t!#TG$!#VQ%f2f6O2Q1Ef3!#7B$uO3Q!%w7'5!%~x-!%v|+!tO'6O2S6vf9!s:%6vf;!s0'Q1^f6Q1Ef7f8!#ZM%!#=^,!s+>12:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@f0Q1_p+02FQ1!%`m$p+02DQ23O2!#W{$2F!s8$O2Q!#fE$!#^A%!#WH$!sB'S6wfEfFfG!#Y&'op+023O=i2A7__arith!xl$Ai2B8__sat257!s8$Bi2C!s8'8!s8$Ci2D!s8'9!s8$Di2E!s8&60!s8$Ei2F!s8'1!s8$Fi2G!s8'2!s8$Gi2H!s8'3!s8$Hi2I!s8'4!s8$Ii2J!s8'5!s8$Ji2K!s8'6!s8$Ki2L!s8'!u&%Li2M!s8'!u&%Mi2N5cstr!t7%Ni2O!s5$!tX%Oi2P!s5$!ty%Pi2Q!s5$!uB%Qi2R4cstr!s4$Ri2S2J!s@%Si2T3LW!s3%Ti2U3LB!s3%Ui2V2H!su%Vi2W2H!s>%Wi2X1H!s1$X!#^Z+5B!xJ$Q5BQ5C!#[s%b2Q6l!#8Z$cWS6xg01d4S6yg01dRS6z!x4$Q1CO2O1Q6yQ6zQ!&#+%g01doO2!sB&S6{O2!$;$&Q1Cn010!s#$20000O1g01fJS6|!}<%g01fdS6}f0!tL%Q6x!t'%p+020!t=+!sy@2i2Y1!#M8$YO2Q!t%'Q!s|:1!s|J!sw%!#fS<!%,A32Mp+02Lp+02K!#fS<27!#e>+Jp+02Ip+02Hp+02G!|R+!#gE,!#eB'21!#g0%!#f]-22!#ed,25!#fZ924!tB,!#gj2!#fZ-20!#fZ-o!sW%=OOp+01@!#f]+<!#f]'!%,i2!w<=3!w<Jg01hEf1!sh64!shHS6~f0!#6Z'1Q6~O3g01igS7!tm%!s~45!s~H!yj$!sz$0g01jES71g01jbS72Q!#ex'6!w2,1O3i2Z4palt!y_$Zg01k!w8$5p!$&/%flQ!#eu4=O2S73!#c?173O1S74!#c?$75!#c?B73Q74!#ZM%74O!#c?2oO4S76Q75!#df5?O2S77!tM37O1S78!tM&9!tMD7Q78!tM'8!tM321O4S7:Q79Q5WQ5VQ!#[|-@O2S7;O1S7<!#4Y&HQ!s7%!v7$>Q5[Q5]Q5_Q!#[51DO2S7?O1S7@!s`-!s7$AO2S7BQ5cQ5dQ5iQ5lQ5pQ5qQ5rQ5tQ5uQ5vQ5wQ5xQ5yQ5zQ5{Q5|Q5}Q5~Q60Q62Q63Q64Q66Q68Q69Q6:!#?6%!#PG%!#P7&!#NK%1O2S7CQ!#N;%!#DRRZ!#DR:3O6!#DO-ZO8S7DQ6jQ6!#B7$!#:&$!#9v$9!#B+$!#AD$S7E!#A6&]Q6qf1O2Q6r!#>Z3?S7F!#>?'J!#YX$!#4S&7O!#:g$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#9k$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$UQ!zp%!yO/7<Q!y#27@Q!xWsQ7EQ!v5%^p+02HQ23!v5%H!}}$!v5~!v5Hp+01]O6f2f0O6!#4O%2Q71Q!#4E-!#3x$!#4E&Q!#5_:6!#5_-S7G!#5b@]Q6qQ1^f0!$R+-S7H!#5D$Q7GQ6l!t3$!#Fp%!t>$!sT,!#8I4!$E;,!sR%1!#83<7!$jH%7I!tL/i2[5E!#6p$112[!$Fr&f!%$P+3!#5I+7;!#5<-7=!#54%J!#54C;Q7=!#54&=!#5432O4S7KQ7!#tC6BO2S7L!#6[2LO1S7M!tM&N!tMDLQ7M!tM'M!tM44O4S7OQ7N!#6[5CO2S7PO1S7Q!#5y,PO1O2S7R!#6X;GO2S7SO1S7T!s]-!s7$UO2S7V!}#r!#6R3!#^%$!#6M+!#[]\!#\|$!yG'S7W!#Vh&7X!sfA7WQ6VQ!sV+O7!#6u:!$$:,!t5,Y!s9$!{2'!zn,f!#Hr$!#3C~!#3C@B012[!|3,CO3Q!zz%!yY/7QQ!y427TQ!xd~!xdt!#\>'7ZQ7X!x&H!|9$[Q7Y!wk~!wkPi2\1bn0112\00020101f2O!#OV$\f3f1O6Q1]Q6tQ1^f3!y{/!#8=;7!#FvN29Q6lQ29Q7!$Ry$~g01l_S7\!{N/]f0!#;b$8O2Q2=Q28Q!&N_30Q1H!sW%4O2S7^Q1;g01n9S7_Q27Q27!t?$!sY%O2S7`Q1AO2S7aO1S7bQ29g01oRS7c!u9&E!s%$!tR%!tI&!tT'9O3Q7_Q7aQ29f0!t_<f0!tY%dQ27Q!t>$!sV&!tY/Q29f1g020oS7e!s]$!&G~'p!$6C&>p!$yE-!#X[%p+0!#P=$Af1f0f2O>i2]2p1i2^1li2_5ebuf0n200112]00012012^12_i2`2p0i2a4estr!sH&`!sH']12ai2b3leni2c1vn10112b00021012c1012`Q2UQ28O1S7f!sF%5!sF$!sO%!xV01Q2?O3i2d1z!z/$dp+01Df4f2!#?=$!xn27]f4!w'%7O2Q!x4$Q!wd$Q!w_%6!w_57O2!sZ'8!w_1!w@FQ!w;7<!w@'!$}U+!#S?$!$@L$p+02@!w;'!w#7!vq7!ve9!v]J!|y$:g02!#SY-8O2S7g!s6,6O2S7hO2S7iQ1:Q1LQ1:f0!#Te%!#C6$9!vN&O2S7jO!#d'$\!}~%!sx$!#>\&!$RB&20f0Q1F!s1$!t5'7O2S7!$Bh%Q!sl+d!sl,6!sl5!tJ$f0!sY35M!sK38!u?&O2S7lO2!tJ&!uL%mg023cS7n!sJ$g025IS7o!t@%!#9S~!#9S>!#Nh5!#N^_!#kHET!tC$3O2S7p!#nS5!t&[g026cS7qg027JS7r!s<$!#@e$pO2S7sQ19O3S7t!tB+S7uO8!#P4@S7vQ!#II0!#JL$!s8$rQ1_f1!$Af&7w!#PE-S7xf!y#$K!y#&!s|$!#;q~!#;q?!{T$6!zL'gO2S7yQ!zG%8Q!zB%8!zB~!zB~!zBU7qQ!y4%7sQ11Q1xO1S7zO3S7{!y1-|!zP+!y<G}!y<-_f0Q!&ir$S7~Q!y,280!y,%Mp+02:!y,~!y,P!#5B/Q7yQ7!$H&$7lO3e!sE&7i!s5%g027mS81g028US82Q7gQ7hO3S83g029A!s6&!s~,83Q7lQ1:eO3g02:ZS84!#g^1Cp+02!%Q%32Up+0!#e,$S!#g[=!}4$O2S85p+02Rp+02Qp+02Pp+02Op+02Np!#hP0!#8Y+9O2S86p+02J!#ga/:O2S87!s6,=O2S88!tN9<!tN'!sP$!#i%2Q2L!v/$kp+02E!#gV$H!#gV+!%Q@'2!%Q@'g02<:S8:!zZ$7O1S8;Q1a!&T_0!&iI1!s82!sA/!&_j%S8<!$@L38=!s95>g02<]S8?Q8;Q8>O2O3S8@g02=PS8AQ82Q8:Q2YQ1aQ36O1S8BQ8?!s7&!sv$2O3!sI,4~O1S8C!sI-<!sI31gO1S8D!sI&8DO2O3O4S8EQ1jQ2Bg02><S8F!y^$!s+?g02>i!&hQ$8GQ2=!#TP%EO2Q8GO4!s8,MO2S8H!s;2SO2S8I!sv'!sf&Q89!sd&!sQ+,2gpO2S8J!tO1!t?-J!sY&S8K!s;,QO2S8L!sT6F!sT+M!t4-+02VO2S8N!uc7!sd-K!sd+O!u$'5O2S8P!u?37j!u?3+02UO2S8Q!t'8Q87!t%+R!sX,OO2S8S!t'4g!sR+T!$5w$Q2V!ws=!u6-L!s_+U!v~+s!v~$V!sT6I!sT+W!wV-t!sV$X!u=9!v@-Y!so,PO2S8Z!sR4!t\,[!vG,Q2EO2S8\!u@>Q86!s`+]!t4,RO2S8^!u>6G!sT+_!wU/TO2S8`!t0:8!sZ+a!sX,NO2S8b!wU4k!xZ+!s$%!#3x%!#4i$!&un02RO1S8c!~_+2S8d!#4G<O7Q5MQ!'9S$8;O1S8eO1S8fQ2=Q8eQ8@O2S8gO2Q1LQ8fg02?VS8hQ1DQ2SO2Q8gO3dQ5MQ6lg02@XS8iO2S8jQ!$/h%2A8S8kQ8@O1Q8i!sR&1;Q27g02B8S8l!#RN$8mO1S8n!tD$mQ2>Q!s?$Q8EQ1jO4O2S8o!tR&ng02BdS8p!s{&oO3dg02CUS8qQ!':r%2E2S8rg02F:S8sQ2B!zx=!s+%MQ8b!#3D$!wt,!yZ+!#8n6=!#8n$!w\+S8tQ!#3G+OQ8^Q8_!s?%u!xK,WO2S8v!tI1U!t5?!%Xc%O2S8w!tf2f0O2S8x!yX&yO4Q!#3a2!u70p!$['%8z!z4+{Q8ZQ8]O4S8|!~@F!#6^%S8}Q8VQ8KO4Q!}Y,YQ8LQ!|r&!|g3RQ!#7+3p+02H!tW+~O4Q!#4c:!u3+>!w4+S90Q8SQ!#4G&S91!{v%IQ!{O+E!{O+X!#}H,2i2e1!#z=$eQ81Q82Q86Q7kO3Q7jf0O5!#R/'GAS92Q86g02H[S93Q11!&n@$94Q8:Q94Q1CQ8?!s/%O2O3S95O2S96O2S97Q!#RF2g02ICS98Q8;!$dG$2:!#_Z$99O2S9:O2S9;!#RW49!#Qi2!sh'f!$+X%2O2S9<Q!sb+!#Qr0!t>/9!sW-=!#Qx'8!t~$>!#JR%9!#JR%9!#}=5AO2S9?!#l919?O1S9@!#l9$9A!#l9B9?Q9@!#l9%9@!#l933O4Q9A!#m]5!vG$B!tJ3BO1S9C!tJ&D!tJDBQ9C!tJ'C!tJ45O4Q9D!#mZ5DO2S9EO!$Xd,9EO1S9FO2!#mW;HO2S9G!sZ0!yQ$HO2!#wRr}Q!#KA&Np!~?%pB!#KA~!#KAU!zD'Q9>!zB+Q9=!#KI+97!s5%g02IjS9I!sU$9g02JUS9Jg02K=S9Kg02KiS9LQ86O1Q9IQ94Q8;Q95O3S9MO3O3S9Ng02LQS9OQ86Q95!tY-9NQ9=!#Kt$Q!#Ko2!#3}/uQ!#7F4!#6y3!#[b/!xa$8!#8[/Q8NQ8|O4S9P!#6T$!#4PHQ8:Q!#J52I!#J+>!%<20S9Q!#Iq39RQ!#Il$9R!#4T$Sg02MkS9T!#H{,IQ2~O1S9UO1S9V!#IN+!sv$!#IN+!#Ii'8C!s<$!wA%W!#II$!#9%6!#;X4!vd19;!#@c,Q8vQ!vM5!#@o2IQ!#@g/9X!#8>>Q5MQ!#@W'9SO2S9Y!#@W&Q!#@R$8dO2Q9YO3dQ!#@B&Q8kQ9S!#@=-!#?}4!ul$O4O2S9Z!#?}&Q8p!s^%9Z!su$!#?s%Q8rQ!#?iG_Q8S!#?i%Q!z-9!#>Z1>!#?i1!w4-UQ8IQ8yO!#J9/XO2S9[!tC1}!t/?A!#?c'9\!{h?;p!#S{$!tZ0!|T2!#=e3<!sT+S9]Q8LQ8RO!#K-F!#C-%S9^Q8VQ8O!#?l2^!#?l:{Q8`Q8W!#A^F?!tj-_!#A[&O!#HF'JQ!z6+F!z6+Y!#?N-!#?I%!#4z&Q9JQ9KQ9LQ87O1Q!#4]$Q9;!#?Y'AQ1~g02NWS9`Q1EQ9!#IK1!s%_{!~s3!~y'aO1S9b!sD;cO1S9d!#v#%2Q!s6%eO1S9fO2Q!s@%!$=x%!xr$f0!#?j+!#>|3BO2S9g!#=X2gO1S9h!#=X%i!#=XCgQ9h!#=X&h!$+76Q9i!$-m,!#@;/7A!t5&j!$,FC?Q7A!$,F&A!t546O4Q9j!#>g5EO2S9k!#>3/kO1S9l!#>g=IO2S9m!sZ0mO1!#>drg02O7S9n!#tQ$p+02NQ1C!x3&S9oQ!x@$!tQ%9!%&J'!s<$S9p!s4'`!se,P!se/q!sO&rO2S9s!$SL-g02OhS9t!s_,O!s_,!tC&!'@P&9fQ1CO3S9uO1S9v!s<'q!sb$iQ9fg02PIS9wQ!t?&O2Q9rO!'Wq'g02PfS9x!sE%Q5Mg02QMg02R3O!$l?&9fO2eS9y!$67$9sQ1_Q9r!st&g02RYS9zg02S5S9{!u',Q!u'2S9|eQ9!$MJ&1A!$j4$g02TTS9}!$kV0RO2S9~Q6AO3Q6<!sB%g02U@!s-&i!ur%O2!sI$S:0!se'?!sR+VRS:1!s1%W;S:!}+%!$#8%2S:3!t9'SO2S:4O!s6+QO2S:5!$k^%6C!vP$!$l-$!ts+!s~$Q:3Q9~O3!ts1Q!tY,@!s8'4!sN$!sv0!$lu+!$-F+!$k5$FQ1Af2O2S:6!$kj+!s+5!sM$3O2S:7f3!$lE,!s2FO4!#mcZ!$iIB\Q7q!#sk%!x_$:8!#mX+:9!$cQC!s=8g02W\S::!$1KT:8!$f$06S:;!tR,!u?@b!s+-XQ6UO3!uM'dO2S:<O3Q!$i#&g02X@S:=!t@'!$ju$JO2O3Q6\O3!tL'8S:>!uxC!#pt,!#y0Ccg02XcS:?!w@&:<!t:+S:@!$e]$!$I%E;!s+$<Q!}K+!#wp,!~?%S:AQ9ug02YFS:B!$wn%:C!#3p%!~L$f2!#5/,:D!#4&'f4O2f3!#3s+!t'$sQ1_f2Q1zO2S:EO2S:!#9p$Af3Q1~f4!sl$O3!$b;Ff0Q9w!#3w+S!tT/G!~}%9`Q!s1&!sH$f2f3p+02@O!$_H$!#<w,RQ1~!#7T/R!#6s2!tg%e!s_$V!s+$W!s+$X!s+$!#PCei2f!$`k&!$b]$!$iP$!$L'N9:g02YcS:HQ99O1!$Hy&p+02:Q9:O3g02[DS:I!#?e&Q1A!$\h6!#Dw;!s+%~Q8Z!#HB%N!#E9,P!#`c&:J!#G{,}!#aR:f0O2S:KO2S:L!#Dd$:!#lg1YO2S:!#EL09^!#HI>B!#HI':O!tB8!#HI%<p!#u-%:PO2S:Q!#HO+!#I`+aQ8^Q8{!uG%R!#H/D!#KL$S:SQ8VQ8U!#H/2I!#H/99]Q8Q!#aM%!#IsB@!#H/+:T!#Is-S:U!#H2$K!#H2+G!#H2'Z!$^|-!$1V,:g02[`g02]8Q!#`:$1sO1S:VQ8:Q:VQ1aQ9aO1S:WQ8?Q:VQ:WO2O3S:X!#F^$2GO1S:YO2O1S:ZQ!$3l31HQ9c!#<^$[!#`4'!#_P$:[!#Of$!s1$Q:[!#W}+:Z!s5&!#Wx,]XQ8;Q:VQ94Q:XQ2D!#aw'5O3S:\g02^@Q:X!{X+:Q:\Q:[!#W`F!s+$!zo59]!ws$:NQ!xj'!w%I!#W33!#z#4!s/'!#Jc+S:]!#Jh3:^!#W%%:^!w;%_g02_X!#yF,yO1S:`!#Vv+!sk$2O3Q:XO2S:a!#V`;!ud2!y{%:[O2S:b!uo@!#VU2!s%%IQ2QO1S:cO1S:d!u9+2S:e!zI?!#Ve/:_O2S:f!#Ve19XO2Q:f!#Ve2:_!#Ve@!uq$O4O2S:g!#Ve-!s^$:g!#VeWW!|}$G!}\0GQ8w!#5I'h!vr,9^Q8xQ8a!#4{0ZO2S:i!wO1S!#4{>C!#4{+j!tA,!#4{4=p!#nb%:kO2S:l!#4{+!#6:'90Q8I!xI$S:mO4S:n!#4~D!#80$S:oQ8VQ8}!#4~2`!#V/:aQ8N!#V_$!#Y+2!#4~3A!#4~,p!#6m+O4S:q!z2%LQ!y[+!&K&'2[!#V25!~N$!#nJ+Q92Q:QQ96O2S:rQ!#4I3!#e4':k!#mh$:sO2S:tO2S:u!#mh0Q:PQ!#RU%:Q9<Q!sF+!#mL8!sU$!#mJ&:vO!#mJ&:QO2S:wQ7nQ:Pg02`DS:x!#:&+!#mZ%<!#T8+9E!#T8-9F!#T8$:y!#UGCEQ9F!#UG&F!#T86S:zQ:y!#mH5FO2S:{!#Vn1:{O1S:|!tM&}!tMC:{Q:!%HR&:|!tM48O4S:~Q:}!#Ub5GO2S;0O1S;!#U1,;0O1O2S;!#Ue<KO2S;3O1S;4!s]-!s7$5O2S;6!#mT|Qp!#b/$pB!#mT~!#mTD!yT&:Q!xH%!w#/;1Q!vZ2;4Q!v2uvQ!$C&&Op!$<{~!$<{M4!#pb<:w!#pb+:v!#?c,r!s5&!#ba4:Q!#ba'S;7Q9OQ:Q!#p;0;7Q:v!#?YL!#9#0:b!#9#%S;8Q:iQ!#7H&!#5_H!#oiE2!s;337O1S;9O1S;:!#?^,;;!#?q3;<!#?q%;<O2O3S;=Q!#oo'!$:R-!sa$!#o_,!sA'8B!s]%>!#ob$;?!#@$5!ul%!v?0SQ!#;>4:u!#:|/:m!#<R$!vF/!#@32IQ!#?{/;@!#9F>!#?{/;=O2S;A!#?{1:eO2Q;A!#?{2;=!#?{@!ul$O4O2S;B!#?{-!s^$;B!#?{WKQ8^!#?{$!#<Y+GQ9\!v@'!yw+:SQ:bQ90!#?x0[O2S;C!w;1o!#?x>D!#?x';DQ8yO4!wz,9_Q8`!{%&!#?BD!#OV%;EQ8VQ9^!#?B2Q!#MB:0Q8v!#Mr$:!#nKBBO2S;!$>Q';G!#A7&O!#nN'MQ!xz+I!xz+\!#nNG:l!#nN+:u!#nN/!#VC%:s!#V91!#;x&A!#C<%>p!%\l%;H!#lr69k!#></l!#<m$;I!#><CkQ9l!#><&l!#<m37O4Q;I!#l],S!#l]/U!t5&!$tLDSQ7!%_a&7U!t549O4Q;J!#=y5HO2S;K!#l%-;K!#l%$!#=s9LO2S;L!sW0L!#lZ,!#ke&!vs&!$_}$O!#]#-;M!#ko-;MO2Q!#kd3!sd&Gp!$Fc%!#[@0!%@K0!#;yk!#lP&!tK&Rp!$B+$!#\e3!#lD&!sS/Sp!$G/%;!#nR-;OQ!#_b&Q9wQ;O!#la'`!s3'S;P!#_w,9x!s>%Q!#lL&!vC&!tU$_Q;P!sg+zQ!#lJ&!tP&!|E$R!t}4S;QeQ;Q!%Y[:!#jf&B!#jP6!#kG$WO2S;R!#k126?O3!#jo+!s/%9~Q!#kp&!#ktF6@!#kt=!tJ%VO2S;S!#mc,@!#l#J!#ku:Hf5Q:7O4S;T!%YN2!sG%J!s=/O!#kdE!#jhD!#h8D!$bQ`!#j7$WQ1AQ36O2S;U!s4&9UO2S;V!#il+!%Q6[h!tWA;VQ6VQ!$cw7!t6Qi!t6BUQ7qQ!$]`,!t6+!#k&&!#k-P!s+$=!s+$>!s+$?!s+$!%O_9:AQ!#k/'!#ju-!w:$W!#jx6^f2Q1Ef4f5!#FZ%1]f8!%NJ$!$e@'f:Q1_f6!#kH$;XO!+HL&5Q1~f6!#kE>!%NfY^!%~>%VO!%~>+2TO2!#l''!#3X%V!s>&S;Y!#5&-Z!#l,'T!sL$Q9`Q!s;&Q;Yf2f3fWp!%DT&CO<!wB$!#<Y0Up!$W<%;[!#lT-Q;[!#lR~!#lR7!s+$!#lFT:tQ:HQ:s!#lA+Q:kQ:tO3Q:I!zh$HQ!#l8WOQ8I!#Dp$!#B/+GQ:O!#Dp4oQ:bQ9!$Mr$;\!#Ds+\O2S;]!s|0;E!#Ds>E!#Ds+^Q:MO4Q!#EZ':TQ8QQ90O4S;_!#DvF!#F|$S;`Q8VQ:SO4S;a!#Dy0N!#Dy:_Q9[!#]m$!#K>1!#Dy4CO2S;b!#Dy'c!#Fh+S;dO4S;e!#E#$N!#E#+J!#E#']!#kC=a^S;fg02c7S;!$wa%Q;HO2S;hO2Q!#]K3!%;u1!{X$=O2S;iO2O1S;jO2S;k!#]T&S;l!#^J%2m!sr+Q;f!su+;iO2S;mO2Q!s[,!sX'!t>/!$x?$mO2S;n!s4&;hO2S;oO2!#Mi$pQ!t:&AQ1CQ1!$MS0!sl$!$y/';m!xk$1!tD/!$x|%!{'&!sb4!%^:%!sZ3!#_c-!v8+;H!tb'qO2Q;oQ7nQ;HQ!#_P$!#HA$!#Xz%>!$6-5FO2S;r!#^>1;rO1S;s!#G@%t!#G@B;rQ;s!#G@%;sO!#^>6;uQ;t!#Ia,!&4T-Q9H!t8&v!#IaCGQ9H!#Ia&H!t84:O4S;wQ;v!#HU5IO2S;xO1S;y!#H#,!s7$zO2S;{!#H^;MO2S;|O1S;}!s`-|!w:%~!#_P|Sp!#uV$pB!#_P~!#_PK<Q!x3%!w#/;yQ!vW2;}Q!v2u!#_P+Q!tX$!#_P~!#_PO;nQ7nQ1CQ7o!}A$!v?~!v??!%=8Y7!#F{B!#D:$t!%B9G7[Q61!%=&+S<!s/%!$Up~!$UpF;pQ;qO3eQ;fQ2m!#7l$<1g02c\!s6'!sR+<1!sR'gg02e:S<2O6Q81g02fSS<3Q;gQ;hO3S<4g02g?!s6&!sg-4Q;q!#d=E;\Q!#>~4;!$Ql3;m!#a0+;CQ!#>^$S<5Q2VQ!#<oH!#dS6!#dV12!#dn92Q!#dR$S<6!#dL3<7!s958!#d_%<8O2O3S<9Q8AQ<!#dG&:Y!#db+!sd$!$wk,!$x-,!t:$2O3Q;>O4S<:!#dd/!uo%!vT0!#A00!vT&kO2!#A8,;d!#^;&N!#dV3!#dY$cO1S<!#g%+2S<<!#@a>!#d^/<9O2S<=O!#d^0;@O2Q<=!#d^2<9!#d^@!uf$O4O2S<>O!#d^,!s^$<>!#d^WUQ8`!#Fl%!#Cz'GQ:j!#Fl3;EQ:bQ:TO!#d^/]O2S<?!w;1`!#Fi>F!#Fi'<@!{63!sW%!#CP$@p!$VV+!{J+!{z':pQ8N!#HH%O4S<A!#G;B!#IG$S<BQ8VQ:oO4S<C!#G;0x!y%$S<D!#G>4:TQ:N!#ei$!#gA1!#G>4DO2S<!$~S&S<F!#I3'<!s6$H!z&'OQ!y[+K!y[+^!#e?581Q!#3_%mO3Q;kf0O5!#LO$f<!#LN?!v35!ui2:!$p4-!thN!#I$/Q92Q:[Q93Q!$nM+a!#32,!s%'5g!~h,IO1S<JO1S<KO1S<L!$n|%<L!~w%M!y4%NQ!$5S4!t$7!s%M!tB%O!#4I2!s$7S<!,+L$<QO2S<R!$6h/AQ!$X_k!s%;!u$+PO1S<SO1S<TO1S<UO1!s$aS<V!#X+&Q<V!$&e&[O2S<WO3S<XdS<YQ<X!#SI%<V!#KD2!$rU-!&}O$3!t$$!}^%!vH+!#KQ$AQ!v^%Z!t@'Q!sf'!x7a!s%E2Q<T!v&C!s$AS<!,0}$2S<\O3S<]dQ<]!v5'Q!v5,:K!ul3:Q<R!w'&:Q<R!sE$eQ<\f0!$GI%XQ<W!s3-!sO&N!sO&!#ph5[O1S<^!$n$+<M!#eZ$S<_Q9OQ:[Q!|C$!#?L'_Q<R!#?L?!~zD!#5+,f=O2S<`!#;z'S<a!#37N!#|uB2!s;-!{i5!s>'<K!w`/!$a`3S<c!s95d!#?W&d!#3^$e!#}8+2a!#?9,c!#?T/!$><-!t7$2O3!w7$S<f!#?T0!vb-!v1%!#9&1!vb%<RO2S<g!#95'<!$m{%!vX%!#?W2IQ!#?O0h!#70>!#?O0eO2S<i!#?O1<<O2Q<i!#?O3e!#?OAf!#?O'j!#?O/eO1Q<j!#?OW}Q8Q!#?O$!#<3+GQ;D!#?O4`Q:bQ:p!z'%k!#?R+^O2S<l!zu1B!#?R>!'VV%O2!t>,!#?O4Ap!%C&+!tZ&S<mQ!#@c';GQ8v!#A-%O4S<n!#?RB!#B,$S<oQ8VQ;E!#}_1!|h/>O2S<p!|h-q!y]4pQ8xQ:S!#A3-!uB7p!$fu%<r!#?a's!#AY&S<t!z1,PQ!yj+!'Wg'2_!#?^5<_Q<R!%,_/hZS<uQ<RQ<`O2S<vQ!#=64~Q<Q!,<0$S<w!#;{'!#8N-!#9h$!{{%xO3S<ydQ<y!#6V5!sx'!%Xm0f?O2S<!'~v%!tD0!%RB$<{!#^~0f>!sx5Q<Q!%Xw%!sT-!#7_%wO!#`k&<pO2S<|Q7nf>Q7of!#^Z,;x!#]3-;z!#]3$<!$=]C;xQ;z!#^E&z!#]33;O4Q<}!t5-!&+y/;5!t5&~!t5D3Q;5!t5'5!t54=O4Q<~!#^?5LO2S=0!$#=-=0!$#n?PO2S=1!sW01O!$mJsQ!%[H~!%[H8!%s3,S=2!%SnMQ1AQ7H!%SY1f0fSfO!%/5~!%/5Y!{q$Q<!,@2$<wO3eQ<x!#@#4v!|H0=!|v$=3O3e!#XH$j2S=4!~u&3S=5g02j^S=6!#30&!tC+=5Q=3!#?}@!#6Z,!#5b7<g!#5b'!#5'$S=7!#5-F!#X5B!#?}7!#@':!sM%8!#?M%=8O1S=9!#?]'=:O1S=!$>/4=!%R>4==!#@0%==O2O3S=>Q8AQ=4!$W6+2~O1S=?!#?x+=!%QV0!#@V-=!$>h0!#YG-!tm$!t0$@O4S=A!$>j5<kQ!#<I'!#;D1!#@V%wO2!#;L'Q2VQ!w@,!#@S2!vH-2PO1S=BO1S=CO1S=D!uu+2S=E!#:#>!#@k/=>O2S=F!#@k2hO2Q=F!#@k2=>!#@k@!uv$O4O2S=G!#@k-!s^$=G!#@kV9^Q8N!#@k%!#=='GQ;^!#@k3<BQ:bQ;!#?M$=H!#@k+_O2S=I!wZ1!$>w?H!#@kF!%pX$!#@k0=J!xY,;cQ8x!#BJ%!#yQD!#CF$S=KQ8VQ;`!#@h7<z!#@^+=L!}z3;G!}z$oO4Q!#[|1!#@^4FO2S=M!#@^&=N!#Be&S=O!t+%P!z?%QQ!y`+M!y`+`!#YA8!#4X%pO3Q<w!#@l/l8S=QQ;g!#Wq2<OO1S=R!#WJ%=!%9r$=SO2S=T!#z/6!${W+=U!#ym'=V!#ym5=Qf0Q!sk$!sP,!#yb/1EQ1C!sH$O2Q=V!#@2%=U!#Pk'=U!sa$e!sV,;n!sV&g02mQS=W!sh+!#7+'QQ2m!tE,eQ;gQ!#i=%Q9K!uw$I!uq$9Q=SO3O3S=Xg02o6S=Y!sD$4!s>%!sv+XQ=U!#iIE=HQ!{E+!z@2!yO&{O2!zH+S=ZQ2VQ!xQI!#8+<!#7l=!s%4!xW%!,_J'S=!&~}3S=!$gy4=!$gy&=!$gy$=_g030QS=`Q9K!#7L6]!#iR;!t?$2O3Q=SO4S=!$h:0!v-%!s2&!|e7!vc%=UO2S=b!|p+!|9%O4S=c!vf%!#7R2IQ!#7:+S=dO2S=e!|[?!#7=0_O2S=!$h02=EO2Q=!$h03=!$h0A=!$h0'=!$h0/!s^$=!$h0W:SQ8v!#7=$!#3t+GQ<@!#7=4oQ:bQ;cO!#iS/`O2S=h!{,1K!#7:>I!#7:&S=!#jk,!#7=4!&,+$!#7=/!|+,<F!t11~Q<Qf@!s|%jO2!#93%O4S=k!#7WB!#:2$S=lQ8VQ<B!#QA=!$u]%!#7^%m!yw4cQ8x!#R'$!#T01!#7^4GO2S=n!#7^'oQ9[!~6$S=!~;&p+01RQ!y~+N!y~+a!#7[5=XQ=Uf0O5!#3d3!{9'!zo?!~y:2!#30<!#DE1!s/7!,Xn-S=q!s3/rO1!s$AS=s!#37&s!#37$tg031=S=ug031iS=v!~y&!#C}/r!#3</!%LH-!tN$!sA&11!#D`%w!~@0!uP02!$z/$=x!th5yQ8?Q=wQ=y!th%zO4S={!#45%!w4'6lQ1:g032[S=|Q19Q<{Q;FO3S=}!#D76!#6w1!s//!s%'!'ex/!s$8S=~O2S>0!t/9=CO1S>!sS,>2O2S>3!&JU1>4!#5,LtO2S>5!#5,2eO2Q>5!#5,3t!#5,A{!#5,&>6!#5,/tO1Q>6O3dg033HS>7Q!#5/4!~@/!}K8=b!}K+!|l0f0!|kF4!x;%Q=}g034eS>8Q19Q=eQ9IQ=w!s2$zO3O3Q!s?+!wF&jO2S>9O!w%/101Q>4g035JS>:Q=}Q=dQ=~Q>2Q1j!yk$!#XH&!x:%;!s4&>2O2O9O4Q=}Q6lQ5MQ6lf0O2S><!w&&!y|%=jQ;bO3f0O3!u+$!sA-!#5}-B!#R&$r!sP&!$CCS;`Q:i!#9$$!#8G+GQ=i!#9$3!sB+!#9X%S>=Q:bQ=N!#990cO2S>>!t>7GQ9[!s`&?!#9J>L!#9J'>!#{w96w!#9>-!tI+bO2S>A!yT'o!#9K5C!s}%BO2Q<sO!#IyF:!#9H%>CQ8VQ=l!#9H=C!#9H,!zx3=NQ=bQ<o!t}/aO2S>D!t?3!#9R1J!u`+S>EQ;CQ<FO!$b],U!{8%f1Q>0Q!~a3!{x&Q!{x+d!#zs-i2g3KovpB112gf1!yx<!$|N$<EO3S>FQ6mO!,v]$!,v`$!sZ$7!,en$2S>G!sF&_f2f1!$^1&S>HQ1_!sI%!sX,!sG$S>I!sX$S>J!$Q;%>JQ1_f3f!$^o'g036k!sc%f1n20!uX'1!uY$000i2h1m!~=$hi2i1n!s1$iS>K!tu&>!,hu$h!s+$iS>Lf0Q93Q19Q>BO2S>M!s4&=MO2S>Nf1O3S>OQ1_Q>MQ>NO2!#f&%!sL%!v8/DO2S>P!yi%!#fG$_!t&+!x/+HO2S>RO2S>S!#44%df0Q>Pg037KS>TQ>P!$Ds5OO2S>U!$Ds1>UO1S>V!#dE$>W!#dEB>UQ>V!#3|&V!#dE3AO4S>XQ>W!$}Z5QO2S>Y!tM3YO1S>Z!tM&[!tMDYQ>Z!tM'Z!tM4CO4S>\Q>[!#eo5!vM$]O1S>^!#eA+>]O!yH$_!#eu;VO2S>`O1S>a!s]-`!s]%b!#e{~!#e{J!#e2,!&U:Ug038jS>cQ1A!&;6/5gO!zs$dO2S>eQ6VQ!%Ha%TQ!$#x&>fQ6XO3S>g!#fg%!#g<@>gQ7qQ>!'0$-!&;vA>h!t^$H!$g#&nQ5kO1S>i!|:&!wJ$!,$u%>jQ5kO!$j1-!sh$kf0fYfU!#g^~!#g^I6!tt$P!~w'nO2S>l!~g+>!vA$1_!uP&FO2S>mf0!~<,!~U$Q>T!s-%!~;5PO2S>n!|l3nO1S>o!|l&p!|lDnQ>o!|l'o!|l4BO4S>qQ>p!~;6!|l$!$QW2>rO1S>!$QW%>!$QWC>rQ>!$QW&>!$QW4DO4S>uQ>t!~;6SO2S>vO1S>w!}\-v!}\%x!~;<WO2S>yO1S>z!s]-!s7${O2S>|!~>~!~>L!%SD-!&`RU!}s%6X!}ZH!&Fv$!}Z-S>}!}]E~!}]$~!}]&>i!-84$_f1!}I&S?!$ev/S?1!{6%]p!#?s$!st$!}R~!}RI!}0%EO2S?!&tN$O2g039MS?!#G%U=KQ<?!#G%$!#F7+GQ>@!#G%<!#GY%S?4Q:b!#CB;I!#CB+?5!#F%0fO2S?6!ta7GQ;C!sZ&7!#GL>O!#GL'?8!tP8!#Yp%Ip!$+F+!#GX3eO2S?9!se&>!$eH0>!&JO$!t%2>R!sm+!#GdE;]!uA&:Q8VQ>C!#Gd=F!#Gd=?5Q=bQ>=!u1/dO2S?;!t?3!wH2MO2S?<!wK+=Q<lQ=o!#Gg-XQ>!#GN&!+L#'2!+L#/!#7g5QO2S?>!#6@1?>O1S??!#6@$?@!#6@B?>Q??!#6@%??!#AU7?AQ?@!#7g5SO2S?!&/z2?BO1S?!&/z%?!&/zC?BQ?!&/z&?!&/z4EO4S?EQ?!&/}6TO2S?FO1S?G!#70+?FO1O2S?H!#7g;XO2S?IO1S?J!s]-I!s]%K!#7dp!$ub$!$ue+!'Wc%!$}I'5!$}I0OQ1!&xh$?LQ6AO3O3S?MQ6C!$}D-S?N!%jF2!'VU%2!s6;!s<2:6!'Wf$!s=$7C!'Wq-!|[&!$'iB!%h9??Q1AQ>fQ;VO3S?OQ7q!$|@%4zO2S?P!#9K&!${+Y!'0u84O6S?Q!$|WG!&yv'?R!tTs5O6S?S!tTA?P!$|u/S?T!tT/!s~96O6S?U!$}7Q!$|}%i2j4__p!#u=$j!zO31_Q>j!#Ro$]f3!$|c%!',1,?VQ1]f5Q:EO2S?Wf7!$|/E!${u%!s+$jf0Q:B!${q+^O!${~%f[O2f[!s9$fE!${;$KO!uA%!#=l~!#=lA!s-$g!s+4X!v[$gQ!#V3$>FQ8i!#V|4>G!s=&^f1f!vZ$X!#Vv%?YQ1^f0f!~8$Z!sU'I!sU$S?[!#Vp%?[!wE$f3!#Vp,9lS?\!#Vs>!#b,$!s+$5S?]!tb&?Y!wC$4!s+$5S?^Q>OQ1^Q>NQ>M!#J^+l!sU$^!#V&0Q?!#=d%_!#Jg0G!#Jg%GQ!#T[$!#S:->^Q!#Rm1>aQ!#RHs>~Q!#D4&\p!#@e$!wd$!#D4~!#D4E^!v4&Q!vw+?_!vw%!ts$!#NO-Q?2Q>T!s+$qQ>pQ!#Ka->wQ!#K<1>zQ!#Jls>hQ>kf0fZfV!v\~!v\SH!z3$Q:I!#_z$Q!&{3$FO2S?`!xX&S?a!#hM%!&{\&f0!&{J5I!%/4%1!&{J+JO2f!+gH$2K!&{JhOp!&g'%!+bc+2Xp!%1l&!%0o$!&{J~!&{J3!yv$\fAQ8ig03:LS?b!#3l%?a!#4C&!v%$!vx&GO2S?c!#3n&!zh'Q?`O2S?d!sa&72Q?c!v_&!sk$!#4V&\Q!w\+Q!#DI$!#C$-?GQ!#B[1?JQ!#B6r!#5>%!$ut3!%?e,!#@a&S?e!#@^_!$E/$!#@d'!&$V,S?f!&$2L!si'!#^P-1aQ<SO1S?gO2S?hQ7W!&%_2!#>'F!v&&1^f0Q>jO2S?iQ1^f1Q1~Q1~Q?!,gH,f2!#^+2!#=M$f0!#<y'O!'JQ~!'JQF?deO4!$4S$29!~=3H!~=5IO2fF!'Lc%!~=iN!~B'!+mu+2Wp!&s</R!~=}!'-S,!$ki%=TO2S?jQ!$:P3!yN%!%4]+!$g#O!#Ch%O2Q?!%3M0A!s~&!'I|%Q?g!$fz,IQ!$e4'?mO3S?ndQ?n!#;>&g!tB,:K!s~3:Q?k!$;G'?k!sE$eQ?m!$e4@?j!sO&!$e41!$e+-!$;5$O3S?o!$e+%=S!$<#,?oQ?k!%biK!s+/>=Q=!%>P%!#WD'!#X'1!#X\1N!#X\&!#WB%S?p!#ZU+?:!#ZD>KO2S?q!#Uz'r!#Xp0hO2S?s!#X+8!#[|%S?t!ti?Q!#ZG+u!uB9!#ZG$Kp!$5f+!#ZG3!y0$!&&xBLO2S?w!u@+x!td1~Q<Qf!$G&%Q>E!vD%y!#ZaC<l!su&zQ8VQ?7!#Za=HO2S?{!#Zd<rQ=b!#[K$!#^92!uA4O!u|+S?|Q=hQ!#_#$O4S?}!#ZW$ZQ>3!#ZW%V!#ZW'i!$jcJI!$0w3!s>4!$@h,?~!$0o3@0!s951!$4W%@!$PJ$@2!$j^+!$jC-!sa$!$j^8!t7$!$@`%3S@3!&%t;!{E2!v\%?kO2S@4Q!{&&?sQ!xN'!vS,!x{&!$5C,!$2g+O2S@5!vr=!$2S1@2O2S@6!$2S1>3O2Q@6!$2S2@2!$2S@!ua$O4O2S@7!$2S-!s^$@7!$@ZV>?Q=h!#3K%!z,+GQ?8!#3%&@8!vb-tQ8xQ?x!}+1iO2S@9!w?1z!~J?R!~J+@!{B9!~J&Lp!$'a&!~J,!#3l'?=!}o6!~w'!xJ%S@;!}oD!#6@%S@<!}o$:O4S@=!}r<IO2S@>!}r=xQ=bQ?!tv$!#45BP!}r,@?Q>D!#3s&@@O4S@A!zH%[Q!z%+W!z%+j!$@]5?oQ?k!$Q/-3:gQ?qQ?{O2S@BQ!$P^4E!w$$!vP%S@C!$Pb'@D!$P;1p+02K!$i4%!su%E!sZ%FQ!sR9!#6=$S@GQ@D!#<J%@G!#<J'@GQ@GO3eQ@Fg03<?fH!s[$O2O6!yD-!t<%qO2Q!t<%Q=!#Y{$!s5%!#<&&@B!sr&!$Ps$!uf%3S@Hg03=f!uv'!sU,HQ@G!#<YK!{_2@4!{_'@9Q@;O4S@IQ2VQ!wqIQ!%:oP!#6k0;9!#68$J!#6K4K!s95L!#6^&!%-v$@MQ8A!$PC+!$`N-!sd$!%xS,!$PC,!t:$!$a+5:YO!'3o$@N!#6t/!v&%!v]0!|T7@C!|J0@@O!#mw%[!#6q3!$Be'BO1S@OO1S@PO!#7%,Q!{~?!#7%0MO2S@R!#7%1@5O2Q@R!#7%3M!#7%AN!#7%'S!#7%/MO1Q@S!#7%WCQ>!$zM$!#3<,!#CN?!,7q%!#5l+!zg,z!zg$=!#7H0jO2S@T!we1<!t/?S!#7H+U!t`9!#7H$M!}r'!tZ-!#8Y1!#5P4N!#5P,V!#7k5!#8@&!|}%O4S@W!#7kB!#:`$S@XQ8VQ?tO4S@YQ8XQ!%;}6?=Q=b!#C%$!#F12!ty4Q!ty-ZQ>A!#9O'[!zw'\Q!zH+!,;\'2k!$a\89KQ?wQ@>O3Q@C!#7S/?@Q?q!%:L3I!s%12!%:L,!~I%\O1S@]!$az%@]!~N%^!w~%_Q!#8B3!'ql$L!t&9!s83!s%^!%8^VS@`!s73a!u?%b!%;+1@a!#9B%AQ@ag03@Y!yQ$HQ1JO1S@cO2S@dO3S@edQ@e!#Oc%@a!#Q#225!#9\&<!'`n$!$~7'!vE%MQ!tO'f!$~:0!vb&!st3f0!sW&Q!sW-!#;D%bO!$~=&?wO2S@g!'+}%L!%WI%L!#|+5UO2S@h!#z]1@hO1S@i!#z]$@!&kpC@hQ@i!vU'i!#z]3GO4Q@j!tJ,>y!t=/>{!t5&k!$4UCyQ>{!$4U&{!t54IO4Q@k!#{i5XO2S@l!$~#-@lO!$~X>\O2S@!&l|/@!&l|uQ!'S^~!'S^8!#_X%|O2!%tn4!'SME@n!se$!'SM,!$|k$!'SJ1@o!#n^$a!#7+%!sj$!'SJ~!'SJS5Q@g!|U+bO3eQ@d!#Yk3@_!}_0K!}_+p!$~{&3A?S@qQ?q!$n3+@^O3S@rO3S@sg03Ak!sD$4!s>$!#DO+sQ@p!#DO?!#:%4!#9_$!s8&Y!#<C1p+02M!#:o'8[O4S@t!#A2%!#99I!$nDE2!#7f9!s;-@!$n4,S@uO!#6|3v!s95w!#Dw&w!#9O$xQ=`Q@qQ!%#,+HO1S@y!#Dd,v!#Dd/1aQ1mO1!sF-u!sF&@^O4S@z!#Dq0!#=|9!#=k$!#=81@b!#A3,XQ!vs7!#E#2IQ!#Do0{!#=M>!#Do0xO2S@|!#Do2QO2Q@|!#Do3x!#DoAz!#Do'}!#Do/xO1Q@}!#DoV?4Q>A!#Do%!#@`'GQ?u!#DM3@<Q@4Q@V!#@S$~!#DP+kO2SA0!w>3!#DP=!,P-%O!$~e?Np!$\W+!#VN&A1Q!#Ea'?|!#D,5!#D}&!#FC$O4SA2!#D,A!#Gd%SA3!y@$y!#_c<!&}t&fKO2SA4O2SA5!}O'A6!#DZ4@VQ=bQ?:!#FUFR!u\+SA7Q>>!#F>%SA8!zR']Q!z3+Y!z3+l!#DZ8@qQ?wQ@rO3Q@b!&X;,!%#37!{E%2gO1SA9O1SA:O1SA;!#DG%A;!}v$A<O2SA=O!%#C5A;O2SA>!#UZ'A?!%#>:!sf$!sP,!%#>5A!,j9$A!$<d$:QA>!#UQ'A>!sa$!%#>0!sV&!%#9$!s3$!%#90!t@+!%#9>A<O3O3SA@Q!%#4'!s9$!sq'A@QA>!#8#?!y{;!yj&!xb1@f!#4+/!yP'A8O4SAA!x[G!#7|B!#eb4!s%7A!&O4-AB!#7i3AC!s95D!#7|%AD!y+%EQ!%#:-!$r|-!sd$!%#:8!t:$2O3QA<O4SAF!#eX5@~Q!#3W'!~R8A>O2SAG!~F+Q2VQ!v[,!#7d2!#7g$OO1SAH!uE+2SAI!|_?!#7l/AEO2SAJ!#7l2{O2QAJ!#7l2AE!#7l@!ui$O4O2SAK!#7l-!s^$AK!#7lW7Q>>!#7l$!#3r+GQ@:!#7l4XQ@4Q?|!#3e$L!#7l+lO2SAM!z~3!#7l=U!#7lFOp!$IZ$!#7l/N!xL,@?Q8x!#9K%!#eFC!#:G%SAO!|f6!#C]-N!#C]&AP!tE-Q!#8$AOfLO2SARO2SASO!#e~;|Q=bQ?tO4Q!#Xe1!#7}4S!#7},TQ?;!zn&SAUO4SAV!zn%^Q!zG+Z!zG+m!#8$5A@QA>!#7u0A5!#7u33!#Ak$9!-E~-3SAWO2SAXO2SAYQ!#fO5QAR!sV-2SAZ!#7w+[!#7P2A4QAX!#7P$[!#7P%!sB/!sn0\!#7h+\QA\!#7h/!#R5$A5O2!sv'=W!t'+!#6}'Y!s]&!#7`$A5!#7`,WO3SA]O3SA^Q=Y!sB$4!s<$!sd,^QA\!#f5EALQ!{c+!z^2AG!z^+SA_Q2VQ!x$I!#HKH!#7M94yO1SA`O1SAa!#7-4!%ac4Ac!#7A&c!x^%d!#7A/!#f8-Ab!#eu81aQ!t:$2O3QAWO4SAe!#7A/!ur%!vS0!|`7AZ!|I0AU!vW%f!vO%!#7A2IQ!#79+SAgO2SAh!{s?!#7<0dO2SA!%aV2AIO2QA!%aV3Ad!#7<Ae!#7<'!%aV/!s^$A!%aVW?:Q?;!#7<%!#31'GQ@U!#7<3A3Q@4Q@?O!#eQ/mO2SAk!w91O!#79>V!#79&SA!%5$'!#7<6Pp!$'W+!tZ'!{e+@ZQAG!#8p%O4SAm!#7<B!#9o%!#79@O!#79'n!#79,o!#e?:@?Q=bQ?zO4Q!#Jy1!#6d4T!#6d,pQ?9!#Kj&AqO!#Gc%_Q!yl+[!yl+n!#e?;ASQA]O3QAZ!%7K7!{2'!zh?Q!%7KJI!~a:IQ9!#d8'SA!%7&DA!%7&&A!%7&$AtQ=ug03CF!~F&!#Sr-A!%6z0!#C?'=?!s<'!%6m+lO1SAuO1SAvQ!%6J$Av!t0%wO4SAx!#3&%!v3'!%15$6yg03D8SAyQ19QAPQA>O3O1SAz!#B{8!v@22OO1SA!'Ry%SA|O1SA}!uc/~O2SB!%6:7!s%$!sX$B1O1SB2!s[+B3O2SB4!%6B1B5!#3uLtO2SB!$&m2AhO2QB!$&m3A!%6BA!vW$O4O2SB!$&m/!s^$B7O3dQ!%6=7!}E5!|S%!s8&!#@f2!'Oz&fMO!$We/!#7J0!|7,!%6c'!|6?!%6c&Az!%6E%Ah!%6^+Aw!%6^,AhQ!%6S5B5Q>!sd$AgQA~QB3!%6N%Aw!#g/%A~O2!s1&B3!%6K%AzQ6lQ!%6A'6yQ!ys&n!ys&!%6F0!sF+!#43-Q!#aV&!sX-!$nKS@<Q?!%HP%!#7C+GQAl!#7|3!sB+!#8T'4QA!&33030O2SB8!t;7GQ?9!s]%!#8@=YO!#HS?;N!#81-!#9O'oO2SB!#JF&ApQAGQA7O!#HQF?6!#8;FR!#8;&B:!#RK/!sY&!zc:SfP!zc>!tW/ATQ=bQA3!uJ/nO2SB!$n+BW!v,+Q?sQ@ZO!$m~,bQ!%6g&B0Q!#3-2!{|&^!{|'31!{|-3i2k2KfpB112k!%6f'!z@8P!z@1SB<!%6N$!{^&;!#GT%AQA;!#GE&>O2SB=O3SB>dSB?QB>!#sR$QB=!#pe%!t;%6z!%s\-!t>&S!t>$SB!%N&$BA!&S$$SBB!tE$!#sp$f1QA;!+k7&!sr2!x/$A;!s[%C!tz%!#ul$BA!tL2f0!sO+D!t+/0QB@Q7nQB@g03De!td'!#te5\O2SBE!#te1BEO1SB!'4E%BG!#sVBBEQB!'4E&B!'4E4NO4QBG!$qh5^O2SBH!tJ3HO1SB!,a9%B!&uDCBHQBI!tJ'I!tJ4PO4QB!&uD6_O2SB!&uD/B!&uD@cO2SB!&uD/BLO1SBM!#t}s!+i4~Q!#}#%SBN!%&,GBN!&MqM!v8%!#~-$_Q@a!+OX%!+d,~!+d,FO3O2SBO!|z2B@!|I+P!|I$g03FDSBQ!sL0!~0%T!uK%A;O2SBRO1SBS!%Bq%!sQ%!sN'U!sN/T!$]=-!sO%BR!$k+$BU!t3,BTO1SBV!}t&!$k0%F_QBRO1f0O4QBUQ1!$lJ06z!%DH%BW!$_6%!'g[%f2f1O3SBX!07Z&SBY!sC,1f0O3SBZO!#6+'z!%D^%B[!tf&\!t}&B\!s],3f2O3SB]!sz'g03G@!$ltJ!u1&B!$lq/f0!vN&V!zJ&^QA;!u0%_!'iw+!s<$O3SB`O1!#5V%!s\%W!s\&!$+Q$!tu'0!sT&bO1!#5['!sV+!}s$cg03G!$Y6$!#5_5`O2SBd!#4;2dO1SBe!#4;%f!#4;CdQBe!#4;&e!#4;3RO4QBf!#5_5bO2SB!'rk2BgO1SB!'rk%B!'rkCBgQB!'rk&B!'rk4TO4QBi!#5_5!v9$j!#5-/jO1SBk!#5b=gO2SB!$+7/Bl!$'^u@nQ!$%9&lp!#BW$!~0$!$%9~!$%9ASBmO6!zb-c!z4&n!|c%!&u-'X!,ct%!#rJ&36!#L~$oO1SBpO3SBqf1Q!$j7$!{?+Y!zg$!sx&r!sv0Z!,d[$BsQ!sd%t!#3^+!sJ+Y!sJ&u!sJ&v!t'0Z!t',!}~+IDSBw!sa%!{w5!zS$x!zS3xO1SBy!zS&z!zSDxQBy!zS'y!zS7SB{QBz!{z6dO2SB|!tM3|O1SB}!tM&!&41CB|QB}!tM'}!tM4VO4SC0QB!&446eO2SC1O1SC2!{L,C1O1O2SC3!|$<iO2SC4O1SC5!s]-!s7$6O2SC7!%1HsQ!$4l@!,7E%!,Sb$6nQ6oO!,K,$!,7Q<C8Q!,7+,nQ1|!$iG$np+02[!$kY~!$kYFO2f0O4O1i2l1E!u$$lQ1}QBqO1SC9eQC9p,5L_aecp+038p+037p+036p+035p+034p+02o!uH+mp!#3f&kp+02hp+02f!xq$Q2Zp!-=}?p!-KE?O<SC!#Di$p+02bp!$70&`p+02!vz$^p!%D2&\p+02[p+0!tA%Yp+02XfWg03JfSC;!0//$!uD$24O2SC<Q1!/~[%p!zk$!zh$=!s;$!/`0/!ta$!/_h7SC>Q!-=%,38!/N@:p!,7`$!s9'!/Mx8p!,I~&!s9%!/Mu;p!-7C%!/MW,5?O1!sL6!/Wy@SC?!u42!/@E9p!,K|$Q!/@$/SC@!sd3!/43/p!,KN&!/$2+SCA!sY3!/%&/p!-/|%!sY0BQ!-}T&38!-w,TSCCQ1]Q1]Q5D!${\$1!/Wq&SCD!sA&!%4:&!-2l$!sK$!/Wx/SCE!sP3!-_n$!s0$!+qJ&CF!#E4%1A!z~$Q1EQ3!s1$mO2O3SCG!tU$E!s^&!/W{&SCHO2SCIO2SCJO2SCKO2SCLO2SCMO2SCNO2SCOO2SCPO2SCQO2SCRO2QC;!-RG'38O!-Pj&2j!$uj&AO2SCSQ2!%?-$!-?|$GO!wi$!s=/1E!vY$5`O2!s2+\O2!sO7Q2{Q1aQ=xO1!sS$!s6&2N!vD$4Q2|QCS!,q5&SCTp,!-G?$38O3SCUQ!-L32!s>%V!y%24{!y%,5T!}c&!{B+!-Xx/!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!|{0!s$:SCW!|2%XQ!-Dm,38!-@l&SCYQ!-@D,38!#hA5!#iD2IQ!$^q4!#hY'CZ!tu'u!tn,SC[O4SC\!t6/2JQ56O4SC]O2SC^O2SC_O2SC`O2SCaO2fsQC;QCUQCafo!s1$VQC`fk!s1$XQC_fg!s1$YQC^fc!s1$\QC]f_f^!#^9&O4O4QC<e!sC$=QCRp+01`!s4$>QCQp+01\!s4$?QCPp+01X!s4$@QCOp+01T!s4$AQCNp+01P!s4$BQC!/7J$!s4$CQCLp+01H!s4$DQCKQ!#BF$!#@}-C2Q!#@X1C5Q!#@0rQ1!,%o~!,%o=3=!$Ms,SCb!$Mv'Cb!$MvCCcQ1!,$[/!-~>+6r!%-M$!s8%!$N,/C!%?B%Bp!-b-$!sy$!%-9~!%-9@C;QCEQCJ!xh~!xhv!%l:,=2!woEeQ!%j>'!w`'!#;C,!we1f!we%Ap!-oq$!so$!we~!weFFQCI!we~!wev7u!$WNNCg!|V-_f!/X0'!$WN1Ch!w`%@p!-zq$!sj$!w`~!w`FGQCHfw!#63~!#63~!#63R!,1`-:VO3SCi!%>T&CjO7SCk!#6<+k!xdEl!xd21uO2SCmO!,7t/!#Dp$!xv1n!xv%Cp!/#}$!s|$!#Pw~!#Pw@4!s$9Q1]!#NM&Q2]QC:!#E%$]Q!#N>6!0/H$p!-g]Ip!#P^5!0:sG!#N|<Q2p!tq'!s<&!/uy<!sN1!/uy?C:O1SCoO!/ua6x!sD&p!sD8<!sD&q!#OF?Q!#OCGQ33!u'+!/hH:!#OC3Q35!s[5!sY4!/QG3!sY9!#Na'!#[3$2;!uT&!/u-%C!/u-7Cq!sD&q!#:K-!sI1!/,;%Co!//S3Cp!#N\$QC!/tq4!tK%s!sb&s!/Ot3!s$1eQ1BQC!#QU$p+02eQ1CO4ep!%Ob/Tp!'Hq&R!#5e~!#5eB!#5h5!%LyE!#Du_!-<`'CtO7SC!#;@+Cu!%L:HSC!,FS$!#5c&?Z!#5Y'?X!%L$6SCwf0p!#]>&6p+02f!#_V~!#_VF!xc~!xcyCt!wo,t!woKx!t=&?ZQ!%co&!w_1y!w_%4!w_+e!w_~!w_~!w_fCxQ!v,'1!zk'2d!v,~!v,~!v,gvQ!}m'!v,$2p+02c!}m~!}m~!}mi!#F9U!#U+J1c!#U+'SCz!~G,z!#ElD{!sf$^f0!sk$!#P:%c!#EY2|!x8,2b!#KQ~!#KQG!#<_~!#<_w!%%1E!#<E+}!x-,}!#7OJ~!#<@&_!%t1$!&L2$!%a>7SD0!}M-4p+02aO!-%c~!-%cH!%W9$!-;~Fp+02BfUf0f@Odi2m3Kf'!sm$m!s+$k!s+-X!s84!s>+012kQ!$3F%<!$2N$!$?x:BB!$3z%!$?I6BC!sc%!$?14BD!s]/0QB@Q!$6,,BP!tC&!$5p&BS!$3|%!s4%T!$4i,!s:'R!&Q6$D!$3p&BV!$5c,g03KA!$56+D!1XY'!$56&BW!$6\$B!%zQ&D2QB!%zH&B[!t&&!tA'D3QB]!t$,cSD4!$4LCh!s+$i!tG&D2!z/$!&R&%QB_QB`!vE'a!s+$b!v:,cQBmO6QBn!v/&!$'#'X!$'#+QBv!tk&BqQB!-5=%Q!$'1$X!$'15aO2SD5!$%b1D5O1SD6!$%b$D7!$%bBD5QD6!$%b%D6O!$%b2SO4QD7!tJ,B!-+s/B!-+k%D8!$&qCLQB!-+k&B!-+k4UO4QD8!$&n5dO2SD9!$39-D9!$BN?hO2SD:!sW0:!$3ju!$%c0m!$%c'mp+02Z!$%c~!$%cLQBq!%z+%6zQ!$2=$2SD;Q!%yx'!%nV'6l!s2%O1SD<!-G'$D<!%zb&\Q!%nm3[O2fXO2SD=O2SD>p!$J/%D?Q2=Q7bg03LCQ7a!%ki-SD@!sC+M\SDAQ7aQ2>!%o@&!#wY$!%o;%!,~p$72!&0=%\!#wa$D=!s3'D=!$[`1DBg03O5Q1CQ:YO2SDCO4Q:YO4O2O2!%ya11;Q7`QD<g03PP!t9+!t%$!++j$1n!t6%!u`$\!$Pj1D!t0$3!%q<1!vS$!t#-Qhg03SF!uM1f1!,~-$!sb7!w7CaO2f^O2SDDO!sJ$:Y!%uo$!#in-SD!0#Y,SDFO2SDGO2Q!w?'Q!w:@1EQDDQDGO2g03TbSDHQDHf0QDE!vB0b!vB$g03V:g03WV!-;P3DFg03Y!u'$`!#X~%DF!wO7i2n1p!%sl%n00012112a12_Q2U!zI&I!%s_1n00!sW8!sO8!$]^0!%vPe`p!$1@&!#`X+ip+02gp!$2Y&d!%vP~!&%Y+@Q6mQ!&%T'D;!#;=%!$=s&!$=X$!~U&s!~U$!#<Z-D4!~k'!zN$6!~k6!zJ@ZO2fWO2SDJ!#5I$[!yzL!~62[!~6&J!sl+J!||4!}~=!x@f_!xE+!#em+!$7n,p+02c!%{j~?!#B5$6lQD?!#7<8!~{$!v{X]O2SDK!x+'!x/0\O2fYO2SDL!sO&QDL!#6O2M!wB~!wB$!|W$bp!#j;/j!wG+!|a$e!|\~!|\-0Q8i!|\-?!#E|%!$<S$!{k&DLO2SDNO!&330\QD>O2SDO!sb&72QDN!vr'8!&33/!#;k'!#B%,j!#B%/k!#B%%P!#B%CjQBk!#B%&k!#B%8P!$G@5eO2SDQ!#D\2QO1SDR!tJ&S!#D\CQQDR!#D\&R!tJ4WO4QDS!#CM5fO2SDT!#Bt/T!#CM?jO2SDU!sW0U!#CMt!&J#3!&QS39~Q?M!+OU%!#Rw&O!+OQ7:7O!,;NZ!&MDB6^!-I:2!&NoX?U!t6B\!+LK:!#k/QhQCj!sd/!&8fJ?h!,;q/7WQ6\O3Q6^!#r>%!&8^$!+MxU!+Ml&B!&Oe7AQ?VQ?WQ1]f7!,9C%uO2SD!+Kf$f3!&98&!#6G-f4O2!+Mk&!#W&'!s+/!+L~6!&O{21^Q1vp+031O!+Lx+3!/LE'fmO2fm!s9$!sK$fip!$Io&^O!,7w$!#]:~!#]:@DO!&:A-!#816Zp!$Kc%!#z{+!$LB$!$L=+^QDB!#Gz%>!1ni%3ZG!#:a+g03ZjSDW!,JW$!#6Y&DKO2!#;0+^O2SDXQ6lQ!sN/_O2!ti>!#>8F!#<@$f1!#<27`O2f]O2SDYp!#T7&ZQDY!#JL7!uP%!#6r%1EQDDg03[MSD[!tz&bO2O!-tr%f!#AI$D!s=&QDD!#H02!yS$1f1!ua,`O2SD\!udcDZ!t}1!#Vm4iO2SD]!#972]O1SD^!#97%_!#97C]QD^!#97&^!#973[O4SD`QD_!#:^5kO2SDa!tM3aO1SDb!tM&c!tMDaQDb!tM'b!tM4]O4SDdQDc!#:a5lO2SDeO1SDf!#:3,!s7$gO2SDh!#:j:30O2SDiO1SDj!s`-i!#Ne$k!#:p$g03[jSDl!xA&jO2SDmQ1dQ1]!xW,!%:K%1AQ!yQ+!sO$n!s0%!/&h'!s5$!#R'%!sU%nQ!/'0$O2SDo!sd,!vq$p!vi$!#<?n!#6V+!#<?4!+eS':5!+eS%SDqQ6CO2SDr!#<P+SDs!#<S1!s+&I!/>s1!#<eGa!#;lo!/7R$!,NV$4O2SD!$u=-!$vcUDt!-[3/Q6hO!/:ta!+Eq%!tg+!#<xIb!s+37WQ6X!&NM%SDu!/;O$Dv!,Qb'QDuQDt!#=1/!#=/Q=!#=5/!+c{5dQ1]f!/3D&2f3!{L,f!-}/$!#<s$!|3%f!wU$w!#6i+!#=I02!,PL$SDx!sO%yQ1EQDx!sh$3!#=UE=!#=[-!-kj'=!|j$!}\+39O2!s,$f=fup+038f>fH!&fT/!#=?dfi2o4z!/3?&oi2p4H!s4'!wC%!#n[NB012!$uT$^f0O1Q1}QD\!$nX$!#9H_Y!#9H0!#8#$!#6^-DfQ!#661DjQ!#5i&QDmQDoQ!#4N~!{%$s!#ID6!+qo5!&sA%4Q6IO4f4!,^J[!#4;O!~DF;!-gL'DzQ?U!#43=hQ6e!#3aF!,^[9DzO6!#3PH!#3%$Du!~v~!#;`+f3!-`-$!&qZ$!#3/%!#;6'QDwQ!,\T&!#;T&yQDx!~OY^!~8$!#<I,f=!~Q%3!~Q~!~Q&!s+$o!s+$!~A_if0O1i2q1rn10212\12q01!#Xh$^1112i!-ke+i2r2!/=1%r!#6S+DL!#?$+]!w&%M!-}31DX!#G\7]O2fZO2SD{p!&u]%D{!#GY11A!#3}=!#Li$p!$F|-!#eO%p!#Jz'f!#HE0!uj$d!#I<$D{!u/,!&4m$D|!#{0&!t@:\!tE+!$H9'!#55%p!#]V&`QD|!#5?0!&6m&\LQ?k!%A12^f[O!%A1,SD}O2SD~O2SE0Q1!,Jt9!#Q6+p+02_f\!si0E!%Ay%SE2!#]l&Q!&]P-!&2r%kO2SE3O3SE4dQE4!&]F5!tB1!+4&0!tM,`f]!tM15O2SE6!tR%!&55'!u0/E!#S/%SE!+MV0AQE1!tL;Q?g!&6,$O2Q!s]-!%bb$E2O2!tk0E!tW$8O2SE9Q7nQE1Q7oQE1!#L55gO2SE:!#Jf1E:O1SE;!#Jf$E<!#JfBE:QE!'[J&E;!#Jf3YO4QE!,N7,C4!t=/C!#}3%E=!t5CC4QC!#}3&C6!#MD6QE=!#Kr5jO2SE>!#^|-E>!#_U?nO2SE?!sW0?O1SE@!#_X'!#Ka'hO2!#K^2h!#K^4hO2SE!tZ$h!#K^0h!#K^-EA!#7N,!sa'iO2SEBQ!#>3y!'2W,!$4FD!&oB-!#^@P]Q?Q!#^~\ZQ?S!-k:E!%BXE!,t#1\O3Q7WO3SECO!%BfFEC!%Bf1!'0MX!wH1iQ1]Q6sf!y-&6s!/VU$!/$Q'EQ6u!#3e-D!#IU$ED!$R2%!#_UE!/U'136!/U'&f!1IB,fs!sA$f]fop+02cO!uB%!#=G~!#=GKO2!&:T3!#6O/!-7K&E2O3eQE3!&:\3E!#986D}!#7-&E!&md2=4Q9LQ?kO1SEFQ9LQD~!$Xe$SEGg03]eQ?kQD~!td-EGQEE!&mhW!%Ta'A0!%XD,p+033O2SE!-a4139O2SEI!%W'81!%Xr0b!#9{'!%Z?;B!&bQ$SEJQ@4!%V<;_!sk+SEKO4O4SE!%|/+3<O2SEM!uJ9!sK+1!sg+N!u%?e!u%,!uW7!#@s$_p!#BJ&!%jp+EO!t:,;O2SEP!%X`A`O2SE!,tG&SERQAG!sR<^!uv-S!$cG%!%[u@!tZ+!s_,T!%\&A^!%Xp%!%\#>E8!%[a;EKQ=!&sP,Ak!%^;23:O2SEU!v5BcO2SEV!u'+W!se,4O2SEX!s_<]!u0-!wX%Y!%\M$nQB!'wU&jO!%\4&=!%mF>I!s21!%x{7IQ=:O1SEZ!%$23E!2j93SE\!%m:%E\O2O3SE]g03_>!+B=+!&18-!sf$!&oj8E!0xA&=@O4SE^!&185ELQ!{r+EOQ!zE+E!-hi%!#C3$!y\/EYO4SE!%21%!{{&!%xu,!%l7,E!zr$a!vk=!%k~1E]O2SEbO!%k~0B4O2QEb!%k~2E]!%k~@!ud$O!xs$cO!%k~,!s^$Ec!%xuV!zk,M!#5;$EX!s-&!&^>9!#331c!#56;ENQ@4QER!zG%d!{',=O2SEe!wx1T!t2?f!t2'SEf!tc9!#4B$`!#3-'!#4B,gQ!#5n2!|E4aO2SEh!|~+iQ8xQ!#6b$!#3jC!#8i%SEj!#3`A_!#3`F6!#3`<R!#3`/B;!sl'!#6bCdO2SE!-lQ&SEl!wN,5O2SEm!{n+SEn!#33$oQ!{F+k!{F+>!%zO5!#=D1!#=<$E8!,PK%E2!%z_7!|t'!|R?Q!+3+k!#4l0!2bU-O1SEo!s3/pO1!s$ASEq!#4q&q!#4q$rQ=uQ!+3#7!st$!&?%,!%{F,!tD$!%{032!uO3!+2o5Es!%{K%E!%|U$EtO4SEu!#5X%!vw'!%uu$!'|W$E2QEQO3SEvQ!+1d:B!t$$w!t3,xO2SEy!$6=1Ez!#5HLrO2SE{!#5H1EaO2QE{!#5H3r!#5HAu!#5H'|!#5H/rO1QE|!%zH;!|D&dQ!#3o'!~g/Ei!}$'7O2!~I0!{j+!%z&'!{i?!%z&&Ev!%yi%Ea!%z&+EtO!%z&+Ea!%z&6EzQ>!sd$E`Q=~QEx!%z&%EtQ!+1G'Ex!%yz%EvQ!%yz-!xO&7QEh!+1=>!#ZM7bf_O!%uC1O2QEV!+1\Z!#4F+!%y'-p+037O2SE}!#9H%!#8B'GQEf!#8~3!sB,!#9x$SE~Q@4QEWO!#Ax/@O2SF0!tM9Em!s`%F1!#9E>i!#9E'F!#Fa?!#`L$!#7[0!tU+?O2SF3!yf'l!se0!w:8cf`!w:/SF!/rf%SF5!#H89p!%\j%F!-~m'F!%{nH!ts+!s_,8!#:=Ab!#:=E!sV%!u-%!#:E:WQ=bQEN!vH/>O2SF!&VBBgO2SF!%}F&SF;!se,8O2SF<QEi!uq%!}U$2!$,r$!+3^%!#4[2!}o&n!}o+A!%{u0s4Kov!$^$$s!+3_7!x-8af^!|B6F6O3SF=!$Kv$>KQ!+1u,F5O2SF>!s4&EkO2SF?f1O3SF@Q1_QF>QF?O2Q!'sZVEJQF<!|d%F!'@PHgO!#C-:F1!|u$l!{F1AO2SFA!tC0F8!t/?j!|d,B!z$:!|d$dp!#Rt+!tZ'F!&;lBeO2SFC!y5+D!|}Edfa!|}1EO2SFFO2SFGO2SFHO2!#3a%!#CjD!#4n$SFI!|SBc!|SME!|S?l!|S$TO4Q!#3h'!v7;hO2SF!/8Q'FKQEIQ!#3+&!|9%3!'t0+!2gE'3B!{x/!#io%FGQ1!+8r8fO2SFL!u$$:B!|F%!#jQ-!wg$!sb%!wR9efb!wR1!,8`$FNf0!sy:Q!,cI'FF!,cA1SFO!tv'!tj&!sh31_QFO!yL&!#k45mO2SFP!#k41FPO1SFQ!#i}$FR!#i}BFPQFQ!#=7%FQO!#i}2_O4QFR!$8@5oO2SFS!tJ3SO1SFT!tJ&U!tJDSQFT!tJ'T!tJ4aO4QFU!#kI430O2SFV!#jp-FVO1SFW!#kL<34O2SFX!sZ0XO1!#kI4nO!#kI3!s9$!#kI0nO2SFY!s0%!#kI/n!#kI-FY!#kI5oO2Q!#kF=!,{i%!z5033fp!#7X0!yV&Z!,{s-FZO!,{s4!sn15fr!sn6!,{}7!$k:Q!,{e%!t=1<fy!u,8[!,{r5!s`1=fz!s`8!$^1$!,{y&F\!,{y,!s3&SF]O!,{y/!s>$!,{y1F!1Rq%F]!,{y4!tW1>f{!tW8^!t;&_eQF_!$K{51!$<N+g03_jg03`V!s9$hg03a7Q1AQ!-hu%aQ12Q<SO1!zM$13Q!-i5+I!s%^2Q<!36'E!s$-2O4!,|\>XO2!$>e2;R!,}}'6@!-in'!$T@&!sp5!,~g'!,}L'!,~\':5Q?L!%D\+!,}Y$3!$U+;!$2U05!s6:7C!,}E2!sQ<!,~/$!$3j&5Q6I!#9p&!%?wZ!#sGEf!$?<-!#t~C!$2n9!-i]O!$Ty7?PQ;V!#tk%O3Q!-ih/Q!-ic1A!1yv$6f!'g&-!$AD^!'h=%f!tE%!+&i'A`O2SF`!$AZ3!t0V?PQ6VQ?O!srK!x>\;V!t1'!+'?^!t6E!+,x+!+&y0!t6Q!-&'AF`Q7qQ!%V3'!++1D9O6!-&C+!-&GiB!$[Y9!s%&]Q6tf5O2Q!-n`/!#wk$D!#:{&1EQ;W!$Du-Q1_Q1~f5!sE$f2O2Q1^f4Q!'$H$!$F/%!0R4,!#8I,!s=%!-&d$]f<!-&x%uO2O2f>!#|$7!s+;!$:o<!-&o/!s+$!+,x,v!#L>'aQ1_!#=z8@f}!#:P7b!#:P%c!#<k%wQ!s9&QFcf}!s`$!t+$f2f3fKfgfyp!%%j&nO?!x%$AQ:B!-&L:!$G^gt!-ox%7!$:v$!0Z%$!$<E^sQFGQ:HQFFO1SFdO6!#R0&CO2!++]%e!#F[+De!#FN-Dg!#FF%e!$W`CeQDg!$W`&gO!#FF2^O4SFfQF!t8-E!/0F/E!/IS%Fg!$52C?QE!/IS&E!/IS4`O4SFhQFg!$3~5oO2SFiO1SF!$X8,!s7%kO2SFl!#Ga;3O2SFmO1SFn!s`-!s7$!s{$p!#Gj2mO2SFq!#Gm2mO!#Gm3!sO$r!s0%!#Gm/m!#Gm/r!$Xp+FsQFYQ!$4-lQ1!%emn!#6O>!+\<$CiO2!+Q10CjO7SF!%R?+!+PjD!#5R%!~o$f0O2QC!vf$uQ!+P`0!%A_$!y-$i!%Ft/!$0M~!$0MH!}=+H!}=$QFG!#Th&O!uS,>i!+=M$_f0!+]\'012dQ!|Z%!{N/FjQ!z~2FnQ!zV+FqQ!yMD!#N572fo!#6I7v!#N5/v!#N5C4fqO!#N5~!#N51;fx!t=;!#N2+F[!#Ma0[!#Ma-!s3%SFw!#Ma1[!#Ma5!3G3%Fw!#Ma0!#NM'xeQFx!$wm0!+/;7!$U+<3!+IG$3!s=57O4!/4i1!+/~,!$x?zXQ7qQ!/4\,!#I/Y!$>`K!#I&7!#GL$2HO2SFy!#GZ&uO2SFz!#I@0!#Ghf!t\%!ui+!sr,ZO8!#IuaFyQ!+4'-Fz!u$6!#6kV!+kc-X!v#$SF{!$B5GF{!+kX3!$zsW!#F-/]f3!#bn%!|2%!$B+'!}q-!+G@$!}n4!#3d$6t!#3-/!${@&<Qf!1Sv'1^Q>iQ1~f3!#4U%|!}P&|!+ls2!#E`B?!-I?&!#4}8?f|!#3f:SF}O2f|!sL$QF}f2f<ff!$CB&!ts/Q9`Q!#Y;%!t|&~!t|&~!t|&!#E?}!s+$!#E3_QFGQFdO6O2f0!#|2$212s!s+$!%TM$sQ!#qC$F=!%3y$?]Q?^QF@Q1^QF?QF>!0G%%:g03aXSG0Q;g!#El$1!-D69!&;1=!s%g9e!#[iE!s$@SG1g03c0SG!0w;&f!u+$!#]13!'fe3G3O2QG!#t9$1SG4O2SG5!$X|&SG6!'KP5G0f0QFLO2Q!sP,!':~/!vT%G2Q;n!yg$QG!$W;&FCO2SG7!y}&O1O2SG8Q!t4&!-FQ;QG2f0!ts$SG9!ss-L!u1-!t\/!#lm&!v$%eQG3O2SG:!t&;Q1C!sm$QG9!sp55!-Fz3G1QG2QG:!tI-SG;O2QG7g03cNSG<!tE$O1!-=@4!#Auv!#@FR!-;h%!$O/~!$O/RG8QG;O3eQG0Q2m!y<&=g03e3!s6'!sR,=!sR&!'QE+g03fPSG>!}~&3SG?g03g<!~6'!sb,?QG;!$NYWENQE!+=C%!#vL+!#{q?!1be%!#{q68Q@4QFDO4O4SG@!#{t+BO2SG!#{t1I!t2?!0ID%O2SG!#{t?!$ep$!t]0SGCQ!#}01!sa+F!0,&'G!#{j0F!'&&$!#}|$!#{8C!$#B%SGE!#{8Ad!#{8LM!sL%!#{87FDQ=bQEj!#~IFi!t<+SGFQEU!#}\'SGG!#{8$4QEy!#{8$30!#{8'C!'EpD!$Ks:I!#8J6xO1SG!'CD+G!#mL3SG!+,L4GK!$>?%GKO2O3SGLQ8AQG>!$>?5G!++v0!'VB-!t:$!$>Z6!,I]$GMO4SGN!$LF5G@Q!zc+!y[/!yB+G5!y:2!vq,!{+&!$?S,!$>2+O2SGO!w8=!$=v1GLO2SGPO!$=v1yO2QGP!$=v2GL!$=v@G!+,+'GQO!$=v,!s^$GQ!$L@VETQE!'E{$!zK-GQF!~m6IQ@4QG!~m&!09n+3CO2SGS!wB1!-`~?l!~m,T!{`8Q!$ry-!~m2U!xD,F;Q8x!#4O%!$-VD!+<p%GV!~DBe!~DL!#Fl&2ffc!#Fl0!~Z<G!~Z%~O4!#5+;!~Z+j!~Z-WQEP!zj+SGX!zg%5Q!zH+1!zH+D!'Fk8!#9m%LO3QG5!'VY,<uQ;g!{r%!'V'4~Q1C!#?5/!vA%g!#@9%Y!#?B%SGZO1SG[O2SG\O2SG]!#BN2!#Bu,<u!t-+!sX%^O2Q!sX-!#c@$!#`j,1CQ;nO3SG_dQG_!$uM%!#Ba4!$uG3!u-5h!u-&`!#Dx,!xZ&O2!uj0GaO2SGbO2SGc!#C41G[!tH5!-bo&2Q!sU-!#Bq$G]O!#D7&G^O2SGdQ7nQG[g03hVQG!$Z>$6!sv5QG!#O?$G]O3eQ;n!,zx4uQ2m!x#%!s]04!wX%e!'j%1=4!xV&3SGfQ=6!xd'!#?[+fQGe!#?[EGRQ!~L+!}D2!#6V%^O2!}L0!zmIQ!,{+\!s%/IQ=8O1SG!+4r,SGh!#:;4i!s95j!#:N&j!#9Q$k!,zo/!#:N/i!#:N<h!sA0!s\0!2Om%O4SGl!#:P6!vxD]!vx<!#:P2!s%$A}O1SG!4EW+2SGn!#36>!#:X0kO2SGo!#:X1GOO2QGo!#:X3k!#:XAl!#:X'p!#:X/kO1QGp!#:XWjQE!/aV$!#6I,GQFB!#:X3GEQ@4QF;!#6:$q!#:X+DO2SGr!wJ1V!#:X>m!#33&SG!'|0,!#:X4!%cF$!#9</SGt!xL,FKQ8x!#<:%!#:XD!#=6$SGu!#:XAf!#:XTgfd!#:XIF;Q=bQF1O4QG!#:XBk!tR+SGvQEM!zr+SGw!zo%6Q!zH+2!zH+E!#:X8!#4h%^O3QG]!+@^/j0QG]QF:O2SGxQ!+?o5Q25QGb!#8D%yQG`O2SGzO2SG{!#:@/A!sO$\!sO&|!#8/225!#9Q'F!+0t&G!-<Z1QGY!s]5QGy!#8f&{!#TY725QG|QGY!yj%}!#8y'!uJ%~Q!#TR$g!-}|$!#9;$]O2SH0QG<QG\!/b},!sv+H0QG~!tB%}O!/KN'Gx!s5&!'~s$!vU%3SH1g03kH!ve'!st+H1QG}!#8[FqQ!|O+!{G2!#4a%cO2!{O0!xpI!#8[Q!#\'-!s5'!#Kv,H2!#8;3H3!s954!#8N%H4O2O3SH5Q8A!+48+!#7p-!sd$!#838!t:$2O3QGMO4SH6!#866!vSD{!vS<!#862IQ!#8-+SH7O2SH8!|g?!#81/H5O2SH9!#812nO2QH9!#812H5!#81@!ua$O4O2SH:!#81-!s^$H:!#81W~QE!$pw%!#3z+GQG!#815VQ@4QF!$~%$H!$X_,EO2SH<!wE1u!#81>!3}\%O!$^'?!%LZ$!#8-0H=!xD-FQ8x!#9h%!#8-D!#:d$SH>!#8-Ag!#8-Thfe!#8--SH?O2SH@!#84<KQ=bQF8O4Q!#O91!#844l!tX+QEe!zm+SH!+&{$27Q!zH+3!zH+F!#818@qQGcQFJO3QG{!/Lk,E!#x[$!$[7@H;Q!xP+!wK2:L!wK0!tiL!#7Q&!#5Q_!wQ%E!,k9$!~+3SHB!~/%!}e?!#5\3I!#5P3!s%IBoO1SH!+1]3!#5S-D!s95E!#5f&E!#5f$Fg03lb!#Fr5!sc$!#5e%7z!s8$CO1SHGQ8?Q7zQHG!sg%HO2SHI!#5h%!uw'!#5$2!s%+!uf'A!0A/5SHJO2SHK!#5ALFO2SHL!#5A1H8O2QHL!#5A3F!#5AAI!#5A'M!#5A/FO1QHM!$pvA!zn>!yO0!,x\$!z~8!$p~&!|h@4!$p\%H8Q9I!w^$9QHHO3O3QHKg03mNQH7QHJ!wh$!/2U&HJO2O5O4g03njp+039!%[O$!#3a+F!~]%39O!1_>$39!&IT%!sH4:!u7$1:!$f0TF1QEe!#8G%!0o8,GT!#8G4uQ@4QGF!vA%!#8D&!x[$!/Zn1y!#8D>o!#8DF!&7T$!#7$0!x8+GW!sX0D!2EE$F!%%OI!#;+%!#8N@h!#8NTiff!#IV0SHO!#]3<FQ=bQFIO4Q!#M+1!#8K4m!#8K+F9!zc+!z]%8Q!}O+!2L>'3!2L>/i2u3x17!ze$ug040!/ug$!t-&O1SHPQHP!u=%!u4'!ux$O2feO2SHQQH!,Yf&1:!$%#%HP!$cH-FV!$A5-FW!$A5$H!$c3DVQFW!t%&FWO!$A52bO4QH!$c353!vz$!$c32HSO1SH!$c3%H!$c3CHSQH!$c3&H!$c34dO4QH!$c363O2SH!$c3/H!47p$!$BM:7O2SHW!sW0WO!$c04!&#~$!$BA/!s9%!$BA/31O2SHX!s0%!$BA-31!#`U-HX!$c04!vT%!$BKr1!&\r@!$1P>DuQ6cQ!%M4,!$1HD!t@&1!$P''!%n/+0O2!&\[$EQ1E!&\g&!}B+3!$0%-f0!$/9%!$A}~!$A}S8!#8I/HQO2QH@!#8=2!}[3iO2ffO2SHZ!#8LZ8QF!%%Q%!#46+GQGs!#8L3H>Q@4QG!%%'1G!#7m+!#4r;!#:D+<O2SH[!#4}+!#8t<30!#8tF!#|D-!#8t'!#:&&Gv!#8t0p!sL$!#:]$!#8tDe!#8tFi!#8t6!+676GWQ=bQGE!#:d-!s~7p!#M+&!#8=%3!#:t'!#8=$9!#8=+5!#8='H!#Gt3\p,5L_bb4!wi$p+03Fp+03Ep+03Dp+03CQ=Up+03>p+03=p!$Jw%!'Q~$7p!'Y='!'/?%Cp!2`jIp!2eP0O<SH\p!&q#%!&fb$!w}$!'Z8;!%/+$p!#O\&gffQHZQDnQ:Y!y[,;O2QDCQ!'Y%'Gp!/U<%H]Q!'Y%,34!#F;$^Q!'Y%62:!'Y%8H_Q!',=-G!'Y%>BO!'Y%EA!'0}@87O!'0O,86!s40zO!'Xm=H`!tx2!'Xm=@!'0M2SHa!sd3!'Xm3?!'/r0SHb!sY3!'Xm22>!sY3cQ!'Xm'G!'XmUH!#;V$!$Kc%p!/MG$!$VR%<!'Xw&He!sK3;!sK+;!#Bn0f!sP3:O!'Xw%2:!'Xw&Hg!sH$L!$Y^%9Q!'Xw&2!0%v$Hh!sh0=!sh+=!'Y%&HiO2SHjO2SHkO2SHlO2SHmO2SHnO2SHoO2SHpO2SHqO2SHrO2SHs!'Y%1G!#=q$4vQ!'WO,GO3SHtQ!'WO3!s>$u!wc2!'WO4CO2Q!'TA%HvQ!'TA-G!'TA'HwQ!'TA-GQCZQC[O4SHx!s</!'SG&HyO2SHzO2SH{O2SH|O2SH}O2p+01!}X$HtQH}f~!s1$uQH|fz!s1$vQH{fv!s1$wQHzfr!s1$xQHyfnfm!#5G&!#7u$]e!sC$^QHs!%I:$C;QH_QHrp+01k!s4$`QHqp+01g!s4$aQHpp+01c!s4$bQHop+01_!s4$cQHnp+01[!s4$dQHmp+01W!s4$eQH!2%b5!#BP$~!#EC2~O1SI0!#EC$I1!#ECC~QI0!#EC%I0!#EC3cO4SI2QI!%pQ,Fm!#Gy/!-4M%I3!#GyCmQF!-4M&F!-4M4eO4SI4QI3!#FX54O2SI5O1SI6!#F&+I5O1O2SI7!#F^;8O2SI8O1SI9!s]-8!s]%:!#Fd22O2SI;!#Fg22!#F8+Y!s6%!#FZ/2!#FZ/!%&d+SI<!#F]+3O2SI=!#F]nCcQ!'UG&Sp!2tS$pB!#D^~!#D^N!zq$fQHkQ!yP%!xD/I6Q!ww2I9Q!wR+I;QI<Q!vIreQ!'T'&Rp!2|H$!tu$!vI~!vIRgQHj!vI~!vINgQ!'Rl&Qp!3+q$!tu$!vI~!vIRhQHip+01G!vN~!vNNlQ!'PD&Tp!3<#$!tz$!#Nt~!#NtL4!s$9Q!'PP'GQ2]QH!4^P$1]Q!#Ee6!'PP+Ep!',00p!#HAI!'PPHG!'PP>H!4d$IH!4d$LH\O1SI>!'PP9!sD%?!'PP9!sD%@!'PPLG!'PP>H!4d$A!#F~3Q35!s[5!sY4!'PP3!sY9!#FD0Q2;!uT&AO2Q1^QIA!'PP6I@!sD&@!#FA-!sI1!2l%%I>!'PP3I?!#F5$QIAO!'PP2!tK%!5Pa$QIB!'PPFH!#N#'34Q!'PP'!s'$!&7u+!+%5$!#3:~!#3:L!'C7+F!u0+!2>\0!#6g~!#6gF!vE~!vEM!'I]+E!vE+6!vE~!vE~!vE~!vE-B!yi+5!vE~!vE~!vE~!}'-!vE$Cp+034!vE~!vE~!vE~C{Q!'KI&!vE$3!#D-~!#D-S!v@~!v@M~Q!'IN&B!#4J'2!y_~!y_Tp!+<t0p!-&O&Vp!'e&5p+02Qfd!#sr&ZO2!w+~!w+L!%Az/!&fw$DrQ!&|A4Dq!%O#&?NO!19j5!%'D%!-NZJ:6!-N=U!&Y}r!%GX+!%+IB6c!sS,!&ZL<!-NGB!so%!2xF,!%Hu[!-N'H!%Hu67|!&D<c!&Zg-!#z9'f0f!#z$&f!s9+!#yt+1]f4QDVO2Q:F!%$9?!&D5+Fa!#[=%!$\H$!s0$f=f>p+02n!16z&!s+$!#6'~!#6'F5@p+03;O1!~:$MQ1YO!1H,,!$?e%!+U=$!5o[%?3!#I8,!#IM$Q:!42c%:YQ!%w;$!#I=+H[Q1EQ34!,ps%!wK$!sb$:Y!%;S+!sB$!wA%>g040mQ1=!4S&$p!'Vp:p!#PfDO<O1g041Kf1O1O!,>q$!3]2$<Q1`QD!xq$!s$$!#Q#/O2O2f0f@O1O2i2v3Hne!y`$vf;OmQHO!$^Y+p+03:!s5,OBQGzg041!+My$!#d8,i!#d8/!'6:%IC!#d8CiQF!'6:&F!'6:4aO4QIC!$,351O2SID!#fn1IDO1SIE!tJ&F!tJCIDQIE!#fn&EO!#fn5QIF!#eY52O2SI!1i;/IG!$,3?6O2SIH!sW0H!$,36!yC$!#eJ0!6#[+!#dq'0O2SII!s0%!#eW/0!#eW-II!~=,HXQ!#:12!3E1'2!3=E$IJO1SIKO2!3=G+I!4I$%!3=G'IKO2SIL!%A42!3=D,IK!3=D2!3=A/!sb0!sC$!%Iz~!%Iz6!%I%,!%J,\!/#C-IJO1O3SIM!%J@2!%?uEIM!%:M,!%J\DFu!#4A&nQIL!#\9%1_f1!vv$!vx0!%Je%Ap!$$7$!sp$!#73pti2w!%UN&!&iR$w!s+$!%J}]OBi2x3sf!te%xOB!s-1!s+$!%7T/!2Wj%1!2Wj%0!&k'%!sJ%\OB!s`01!s`'!s2+!s+%!'f%7!'fA>!tD:k!tD3!s-C!tR-!-`i;!t::g!t:CQ;jf9O6!s5+!1&3';HQ1C!#8L$!#7y+!sb2!sS'p!#}0$!sUB!s+$1i2y5R!2jM$212yi2z5H!s5+z!s+$[!uI$!s+%Z!'fW$!'fU'1!'V:$5000i2{2e!%3o${i2|3Rpa!s3$|i2}3Rf!y|%}i2~3Rs!y}%~i303SSPpB0130i313GOT!s3$1!t57!&0x$!tU$Xi322S!sR%!/<S%n21!sR<34FRhi!sT$3!t$+1!sT;42WM!sR$4!sRE52MU!sR$5!sRE62MI!sR$6!sR=!3,@<1!2Dc30p!+:P+!3lm<Z!#?,$p!40qDp+01fQ58p+01eQ2KQ4rQ5;Q!4:a$!4@r2Q2LQ59Q4qp+01`OOfb!3uX+_!$5Q&22!$5Q-ei373H!3<L$37i384Hpfx!s4$8!x2E94Hplz!sT$9!w2E:3Hpl!sS$:!sSE;4Hpre!sT$;!sTE<2WF!sR$<!sRE=2B!sR%=!uW+!sR<>2EB!sR$>!sRE?2E2!sR$?!sRE@3FRs!sS$@!sSEA3HFt!sS$A!sSEB3FR!|8%B!v%EC2F!{d%C!{dV1A!4Bf3@f~f}!{^:f!&BH%!5up0fuQ3FftQ2KQ3DQ!5a&&!s^0!$cN%!5uU$fpQ2LQ3G!sN%faO2foOOQ2MQ!,:p$S!6-B%!{R%1!&51/!#Hd$!'#M$2i3D2!vt&Di3E3!{\'Ei3F3!{;'Fi3G2!zr&Gi3H6prefi!sO%!2|>$]i3I4jk37!s:$Ii3J4jk1!xv%Ji3K3jk3!s3$Ki3L3jk8!s3$Li3M4jk4!wO$3Mi3N3pad!s3$N!62i<i3O5K_padi3P6K_jk40i3Q5K_jk8i3R!s/$3i3S!sB$12i3T!s0$37i3U4K_p1i3V8K_!u:%i3W4K_pli3X5K_plzi3Y5K_pfxi3Z4K_Ftn0112h0101<113O13P13Q13R13S13T13U13V13W13X13Y13ZfFf!-om&1i3[6Ha8iff!uK$[i3\3Ha!us%\i3]3Ha!w$%]i3^3Hn!s3%^i3_3Ht!v\%_i3`3H!3I`$3`i3a2H!~m%ai3b4ALLW!s4$bi3c3Hrp!s3$ci3d2Hr!s2$di3e4Hrzm!s4$ei3f3H!s3&fi3g2H!tB%g!u#$6i3h4Hlo!sa%hi3i3Hlo!s3$ii3j4ZERO!s4$ji3k3REL!s3$ki3l2L!#3#$li3m2!tb&mi3n3BIG!s3$!/OJ$2i3o2!uw&oi3p2!u\&pi3q2!u[&qi3r1!uZ%ri3s2!t|&!&:h%i3t2!u]&!2>X$q!s+$Yi3u2!ty&ui3v3bi!uI$3vi3w2w!#3k$wi3x1K!s1$xi3y2fc!s2$yi3z3x3!#8K$zi3{3x2!{/%{i3|3x26!s3$|i3}3x25!s3$}i3~3x!,47$3~i403x19pB01!{3%2ui413x1!s`$41i423x1!s`$42i433x1!s`$43i443x1!|&$44i453x!|D%45i463x1!tc$46i473x1!t%$47i482x!to$48i492x!t4%9i4:2!3P=$4:i4;2!3Q%$4!#Zt$ho").
Qed.

End FmtFp.
