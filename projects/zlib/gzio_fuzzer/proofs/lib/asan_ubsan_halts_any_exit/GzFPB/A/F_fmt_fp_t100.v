(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/B/F_fmt_fp_t100.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 46 of its 368 lines of code are new or changed and 45 lines of the source are left out. *)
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.Lib Require Import ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import R_m2s I_consts I_qck F_achk F_fpA_kit F_ifrexpl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_fmt_fp_t100 () := KReplay.lz_vm "#$r$I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit5GzFPA3Lib5Fcsr05fcsr0!t$lB1A<F_fmt_fp_pre4midK00!uP<4list!sF/!w$4Z00C;!tjk=!tj+t1005FmtFp3emwC56Stdlib6ZArith6BinInt1Z3addC!v9zK_pl!tG<4land!z7>Z!yjI1!u3e4GzFP3Lib3Arr6u32arrC!zFn6ImageA5bsegsC!}D@;bv_unsigne!v:A!|Y35Logic2eq!zI>3nat00C!}:<lengthK!se@2!sEA1!te83and00!xx<2le!sB>t!zy=pow!}-=prod00!y4j1P<!|Y$_splitH6ffp_H6K!#4}B1K!tmA!z{o4Exec3evt!#3S~Fp;!~>'ost!u4n6MState2MS!s{n5Frame3mkR!}+A7Z_to_bv!#5^|FtC!#:ws3fcv!z@D2C9!tFc6Common8PropExec7seg_romC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK!#<k~1!{X~tFp4fin!y1{5K_pad!{Yn2FP4frm!#842!#7-%not!w|A3Sem7reg_ge!~<o4Step8rw_cellsK!#Ab@2I!~`nCells4cell00K!s~y1!#=??1!tDz5!zPz6K_jk40!{V~fx!}f~tFp2Fp!yxB!wZ{2!vT}jk3!x_~k12!t+~k37!t+m9F_fwritex5wfile!u-wlib2zb!#6A+5Lists7ListDef5skipn!#6_13Nat3sub!#F~2Peano2le0!|`{8K_prefix!#@K|p!#MzoMem7mem_!#<Cg!#Cq15munch!#ST~Fp3Wfp!u/uwmono!u/~tFp8hi!#<n$!u4t3stk!#Nd<sub!#?1to!uAk!#3^+X_Layout7got_ssp!t&w9ssp_guar!#Czn7ZBridge7zr_wordK!#T2;!#TM82or!#TL=;land_nonnegC4!sK&9micromega;ZifyClasses7rew_iff!sr<6of_nat!smB5mkrel!#F@77iff_sym!t034Znat5Nat2Z7inj_iff!u|82eq01!sc>6inj_leC!#7l8t!s`D!sH?9is!ve'!v>;>pow_po!sN'!wt84True!wv>:pow!sf+!w-4:ZM!w9,!s_$!z:$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula06!sh6=Ring!t]+7!sQ'0C!su;5eKind!#[9<uni!t\?4kind01!t|F3!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203K!usA1!vZ<8B!t\&C!y'@CZ!sT$Checker_sou!w7?bool!#mT-!sF81!t@A=!t@0C!z#<4fin!#hxm=!#@s/9land_le_r!{n@2!y-F8!sJF5!y#E2!#5V76eq_!u}h4GzFP4Spec!#@d%!#W,l!s|-6CHR_sp!#lr=xor!tEu8LEFT_ADJ!#?{<max!yb{6pad_idK!{\@!#6{/2!~[D5Psatz06!sOK2!tLN1!{Y@3!ziE3!w,=opp!#=^8f_equal!#3a;:comparison!#3g=!sL/1!sLH2!sLH3C5!sL'!#Zi&6PosDef3Pos7!sP%e!#pX;7CompOp!{^=5max_r!sE<8max_spec!vZ88!~b%_r!#fYt5v_lui!#CE<shiftl!#jk@9bv_!#to&!$#_B1!sqAD!#k^%_obligation_1!#hEH4sext!twEconcat!vgvb!vg$!#IZl8StepFast;sf_evt_stepK!v%@5Instr5instr01K!vUItree02!sSO!wW<?!s<2>!sc$!sE+:fetch!#Kw6!#?#22!t0Z8is_ecallI!vFM0!yuBDecodeC:d!s-$_any!xSw8sf_congTK!upY>machine_result01I!snY=!sn'state00!z/N6!sRHmsize04!vbw?sf_install_load!~kA6bv_ad!sKB:bv_extract!#lb=N!{yM6BvBase@le_bytes_to!{w$I!#q[C4cor!wWD!sO,!#64I9bvmap_s!#r[o!wX0load8_direc!t2x=sf_addr_ztobv!#8#t9b_addsex!u4x6!u4$1!t%w7sf_refl!}yN5!sRG;branch_cond03!y}I6bv_lts!#68~!vbx<sf_!ue&pc!#Fs<ltb!#Ay<ltb_l!ySo7SFModel;!#BS$_of_Z!#VKH!#Q<E7!sIE6!#E{79False_!#ZM4!sE%5!sE$!#]\=!vF$ge!}wu6v_add!#Fb<7add_0_r!whn4StepD!$=,&_!#FS&add!$&kD5alu64!}kHaluop01!vQu8alu!vS$!#3BM8!sRN3!#5Fzbtgt!#DjY=ov_read!#=-$!ton!#~n$6c!s~s3Mem3le8!syr8load_u64!{vs@!#qy&!w,%at!w&t7cell!t#w5csize!w/r2wa!#:Qz!x1$goal!#=fS1!#=fLeq!#;;<3!sC?6eqb_eq!#X9;trans!#d;;!#rj5!t$+9add_assoc!z{t!#7j&lit_self!x{oArrA!$;1&_of_u8!$P^g!t/04u32!#|'m!$/a/?!u#$!u0$!$Ri$!x&13Nat3mul!uHr;u32s_!$Q9$!~PoFrame;stk_release!#AHD4!#3xs:!x{%size!#|&A;!#|q%_rev!w?7add!#j3=u!#|d88!sw%fl!tKB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#~dDa!#e9,5!uB$8PeanoNa!uc<!#~g2!sI/!si7mul!siCmul!#H>H!#xUE5!#WLEn!#WqE!$HwG2w!#M<n!$T0%6ret_pc!t#u;!t#%_fold!u,vw1_lit!#F4M!#AHoExec8evt_done!$-89x!$15:ex!$>\n!$3s1!$5}$!#MD;eqb_neq!#?@S2!#pK;4neg!$8?n!$54&Binr64!$dL'_lit!t4v;zr_!$#2$it!#6J75proj!$%I+4Bool!s'$=negb_true_iff!sG6>!sG$f!#S^$ff!w9T4".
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
  Proof.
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
  Proof.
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

  Lemma L_100 : forall m (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (fc : fcsr0) K
      (ws : list word) (estrp a8v v440 l : Z) (oc : list Z),
    emw K estrp (K_pl K + l) (Z.land fl 73728) a8v v440 oc m fc ->
    u32arr bsegs m (bv_unsigned sp + -1056) ws -> length ws = 128%nat ->
    (1 <= l < 2^24)%Z ->
    ffp_H6 oc w fl (K_pl K) l = Some (o1, ret) ->
    evt bsegs POST
      (MS (mkR x1 SPv gp tp x5 x6 x7 sp x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 (Z_to_bv 64 w) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          (K_Ft K) (Z_to_bv 64 0xc0b2c) fc None m (seg_rom bsegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_fmt_fp_t100 ()) [] "#3v1p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp'2p'3p'4g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q15!s\%<O1pB1!t=$=Q1:!s%ng002]S1>g0047S1?g005US1@Q1:O1g0065S1AQ!s%,@Q1A!s?%SS1Bf6f4g0085S1Cg008RS1Df6O1f1O2g009nS1Ep,2flg00:LS1FQ!v=4!s%8g00:jS1GQ!vN%HO1S1I!v%%JO1S1KO1!s$5S1LO2S1Mf3f2f0fRf7O9g00;Og00<eS1NfSQ!tu$>>S1OQ19p,2spO2S1Pg00>hS1Q!tX4GQ!wn%R!t3,SO1S1TO1S1UO2S1Vf6O4g00?FS1Wg00?`S1Xg00@?S1YQ1:f7!v%$@_S1ZQ!s%~!s%~!s%~!s%~!s%3g00A>S1[!x4%\O1S1]O1S1^!xG'_O1S1`!xW,aO1!s$SS1b!s/'cO1!s$QS1d!s95e!s95f!s93!s$cS1g!s95hO3g00A]S1ig00B8S1jQ1FQ13O1f4!{8$BTS1k!~]$C0S1lQ!~;&!#5>%mQ!~K0G!s?+nO1S1oO1S1pO1S1qO2S1rO2O2Q1WQ1;g00CMS1s!#3p&Q1AO2S1tO1S1ug00CmS1vf4p,1wp,2flQ1Df:O1f5O5g00EJS1wQ1tg00ElS1x!sl-p,2o1p,3retO4O2S1yO3Q1?Q1Bf0f:Q1CQ1Df0O1f7O2Q1Mf9f8f6fXf=O9!th$uQ1vf7!tF01O1f8O5Q1y!vK$FLS1zQ1Ng00G`S1{p,2m0O1g00IJS1|g00J_S1}fYg00L4S1~Q19Q1VO2S20p,2gpp,2tpfXfWfVp,2spfUfTfSfRfQfPfOfNfMfLfKfJQ!sa$p,1wO2S21fIfHfGfFfEfDfCfBfAf@OOg00LZS22f2O1!sW%!wX-G!s%$2!s+'!s882Q!wh$23O1S24!y2-25O1S26!s2%7!yO02S28g00N6S29f?!ur$OLS2:Q1:O1S2;fZg00OnS2<Q1NO1O7O3i202HHpB1120i212MV!s2$1f;!x'$<O1S2=Q!s%2!#:1/Ag00QHQ11!u3'!z$%2>O1S2?Q1:O2S2@Q1Bg00R4S2Af;f:!xN$7f6f5f4f3f2f1f0O<S2BfQ!xz%Q2BO1fN!x{%PfOfMfofT!x{/N!x{/Q2Af<!t#9O<O1fO!y>&Q!|^$SRS2Cfqg00U5S2!sc$=!se9O<S2EO1O2!s_%VRS2FQ29fVO1O1Q1iQ10Q2?O1S2Gg00WeS2H!tp$AQ1OQ2?f0O2!xf&!v-%IO1S2JO!xC$K!sP$:g00X>S2LQ22Q2Af?f>!t[7O<S2M!#=p$Q2Lp,1Ff!x^$NO3!#@%$i221k!x&$!tz&XhS2OQ1Nfq!vp$PQ!#<N85!yX/S2PO1S2QO2S2Rg00ZAS2Sg00ZaS2Tg00\9S2U!{5%g00]QS2!|N$WO1S2XQ2SQ!sL$]oS2YQ1cg00_GS2ZQ!va&!sF$Q2UQ2!t9$[!s7,!sx$fSO2O1!s;2Q1Cf5fPO2!sB8MO2S2\O1S2]!sB4!#5V1!|m/G!s;1!}?2p!v$%^!|i0!s$8S2_O2S2`O1S2a!uD3R!u$6g00`eS2b!v0$S2c!sI6fQ!s^9bBS2dO2!~3$ccS2eQ2TO1O3S2fO3!s$64Q1iQ!xo>!uz+nO1S2gO1S2hO1S2iO1S2jO1S2k!uY%lO2S2m!xK+dCQ!x^%n!tr'YQ1]g00e[S2o!xY+!tm'!tX=!#5@,2h!t9%p!vu'qO2S2r!t/-ag00g8S2s!t/5!t,@!s++oO1S2tO1S2u!x+,vO2S2w!t5-bg00hVS2x!t59g00j4S2yfqQ2dp,3fl0p,2j1p,2j2p,4lbfwp,1Bg00kNS2zfO!wu$lhS2{Q1<g00mFS2|Q1YQ1AfOO2S2}!s3%p,2o0O2S2~O2p,5junk0O3O9!tC%m]S30Q2~Q2}O2Q1i!s%$jQ2Vg00n7S31!yf%32O2Q1jQ3!#3z$nO1S33!#=r$!sY,Q1D!sT&4!sT&4!#?@&!sQ+WQ1AQ2c!vl$F!|@:!#3M1GQ1HO1S35O!|<=36Q32O2O3!u6/oWS37!t`&8O2Q1kQ38Q1lQ!#@R'2IO1S39O1S3:O2S3;!~k$!s$8Q1zQ1NQ!#>;'Q1|Q1}fqQ!#=y/pfofn!#=y$mflfkfjfifhfgfffefdfcfbQ21faf`f_f^f]f\f[fZfYfXOOf3Q28Q29fWO1Q2;frQ!#<:,f1Q2CfsQ2DQ2M!#9'%Q!#8~$YO!#8~%2GQ!#8G&Q!#8B'BfAf@!#8H4O<!#8?&!#84'!#8/'!{X&tQ2R!z~'X!{/-cQ2ZQ2!s|8f6f5O<S3<!#7:-!#723VO2O1S3=!#7558fS!#750!#6z'!#5Z3U!sl%>!sl32bQ3<O1S3?!#5X6T!s;%!#5-CtQ!#4F&Q!#4<0Q2oQ!uV'!#478tQ!#3e0Q2s!sX5!sV1!#3-/Q2x!sV;yft!~|AQ2zfRO1Q!~r$Q!~m+RO2S3@Q!~`6Q!~[%3@!~$231!vd&A!~$&AQ!~N9!sL%B!sL&B!~N93?Q1CQ36Q3A!}Z0Q37!sg&C!}U&CQ!}:A!{['Z!{[@C!{]9!{[Fu!{[B!{]:O<S3D!{[@W!#?g9!zQ%!{X?!|752bQ3DO1S3E!s_-3>!{=Fu!{=@D!{=?u!{=7D!{==u!{=7!sV9yfu!{=ES!{=5SO2S3F!{=?F!{=6!vX$G!zo&G!{=;!sL$H!sL&H!{=:E!{='G!{=5!sg$I!{=&I!{=>!#9O9u!#9O0tfsfr!#9O$q!#9\$!#9W2Q21!#9Z&!#9W-OOf7!#9O%[!#9O$v!#9O/0!|`&\!|`@!#Q9/!{h,!|`Fx!|`BD!}d9O<S3J!|`@Z!#8O$K!|c6<!|}$!#9=GY!sl%L!|r7JO1S3M!#9=6X!#9=Ix!|~@J!|~?x!|~7J!|~=x!|~7!sV9yfx!|~EV!|~5VO2S3N!|~?N!|~6!vd$O!|X&O!|~;!sL$P!sL&P!|~:M!|~'O!|~5!sg$Q!|~&Q!|~@!{J:G!{L9!{JFy!{JB!|J8f:O<S3R!{J@[!#9+9=!z@$!#9+?K!{87RO1S3!#Rj-3L!{+Fy!{+@R!{+?y!{+7R!{+=y!{+7!sV9yfy!{+EW!{+5WO2S3T!{+?T!{+6!vX$U!z^&U!{+;!sL$V!sL&V!{+:S!{+'U!{+5!sg$W!{+&W!{+<!#9&9y!#9&0xfwfv!#9&$u!#97$!#922Q21!#Kf2faf`OOf;!#9&%_!#9&$z!#9&2!|O7!#c45f?f>O<S3X!|RD|!|RB!t%8f=O<S3Y!|R@^!#80$Z!|U6@!|o$!#8vG]!sl%[!|d7YO1S3\!#8v6\!#8vI|!|p@Y!|p?|!|p7Y!|p=|!|p7!sV9yf|!|pEZ!|p5ZO2S3]!|p?]!|p6!vd$^!|J&^!|p;!sL$_!sL&_!|p:\!|p'^!|p5!sg$`!|p&`!|p>!vO'}!zW?3X!z:@_!yL%a!z:6A!y3$!#7i?Z!z'7XO1S3b!#7i-[!ywF}!yw@X!yw?}!yw7X!yw=}!yw7!sV9yf}!ywE[!yw5[O2S3c!yw?c!yw6!vX$d!yQ&d!yw;!sL$e!sL&e!yw:b!yw'd!yw5!sg$f!yw&f!yw:!#7g9}!#7g0|f{fz!#7g$y!#7t$!#7o2Q21!#\W6OOf?!#7g%c!#7g$~!#7g2OQ1Np+01@!#6vAKfJ!#t57<S3g!{b@a!#@J9Cf^!{_B!si+`!si72bQ!tH%!{h,a!{hEp+01A!{k?2A!#w%$!uc5O<S3h!|0>!t%&!|35h!|3<!sY&!|65!sY9y!sV&!|9C^!|95^O2S3i!|9?i!|96hO1S3j!{k&j!|9;!sL$k!sL&k!#fi9b!sN$!|>'j!|>5!sl$l!|>&l!|><!vX-B!x6BM!x89O<S3m!x6BB!x67m!x6@B!x67m!x6=B!x6E_!x65_O2S3n!x6?n!x66mO1S3o!wh&o!x6;!sL$p!sL&p!x6=m!x6,o!x65!sl$q!x6&q!x68!#5L8!v3&!#5O,!{U$p+01@f~!#5U$}!#5b$!#5]2Q21!#X]6OOfC!#5U%gO1Q2;p+01C!#5X:D!yeB!$&~,!yi/O<!ybBE!yb62A!$'w0!sw,O<S3r!z#@E!z#7r!z#=E!z#Eb!z#5bO2S3s!z#?s!z#6rO1S3t!yY&t!z#;!sL$u!sL&u!z#=r!z#,t!z#5!sl$v!z#&v!z#:!vV-F!wN9Q!wP9O<S3w!wN@F!wN7w!wN=F!wNEc!wN5cO2S3x!wN?x!wN6wO1S3y!w$&y!wN;!sL$z!sL&z!wN=w!wN,y!wN5!sl${!wN&{!wN6!~M=F!~M4E!}@$!}^$!~P$!~s$!~f/!~a3Q21!#R46OOfG!~Y&k!~Y+G!~Y;H!y19!$6X5fIfHO<!y-@I!y-62A!$7O8fIO<S3|!yK=I!yKEf!yK5fO2S3}!yK?}!yK6|O1S3~!x}&~!yK;|O1S40!sL%40!yK=|!yK,~!yK5!sl$1!yK%41!yK8!vq-J!vq9!$;D9O<S42!vq=J!vqEg!vq5gO2S43!vq>43!vq542O1S4!$%<%44!vq:!sL%5!sL&5!vq<42!vq+44!vq4!sl%6!vq&6!vq4!}<=J!}<4I!{{$!|A$!}<+Fp!}U2!}P;Q21!#Km6OOfK!}H&o!}H+K!}H;L!x`9WfV!xd7!}H:!x]$M!x]Ej!x]5jO2S47!x]?7!x]52A!$Bz$!tq5O<S48O1S49!xT&9!xz;!sL$:!sL&:!xz=8!xz,9!xz5!sl$;!xz&;!xz6!v<'N!v<Ek!v<5kO2S4<!v<?<!v<8Y!v>9O<S4=O1S4>!un&>!v<;!sL$?!sL&?!v<==!v<,>!v<5!sl$@!v<&@!v<2!|6=N!|64M!zi$!{/$!|6+Jp!|O2!|JGQ21!#FZ6OOfO!|B&s!|B+O!|B3!x7$P!x7Em!x75mO2!x4>!sJ%n!wP4!x;%!$3z'!xA1O<S4AO1S4!$+;%4B!x;;!sL$C!sL&C!x;=A!x;,B!x;5!sl$D!x;&D!x;4!uB1o!uB:]!uD9O<S4EO1S4F!tt&F!uB;!sL$!$#4%4G!uB=E!uB,F!uB5!sl$H!uB&H!uB0!zU=R!zU4Q!y#$!yB$!zU+Np!zn2!ziJQ21p!#Bb>OOfS!za&w!za+S!za2!wI/q!wI:!$:i3!wO%O<S4IO1S4J!v{&J!wI;!sL$K!sL&K!wI=I!wI,J!wI5!sl$L!wI&L!wI2!u'4a!u,9O<S4MO1S4N!t]&N!u';!sL$!#{\%4O!u'=M!u',N!u'5!sl$P!u'&P!u'-!yL=V!yL4Up+01T!x,$!yL+Rp!ye2!y`J!yL&!#>rGOOfW!yX&{!yX+W!yX2!w>2!$-[1!$A4'<O1S4Q!vm&Q!w;:2A!$/E4!sh%O<S4RO1S4S!si&S!wX=R!#F^+1!s4$!w]5!sq$T!w]&T!w]0!t`4e!tb9O<S4UO1S4!#yD%4V!t`=U!t`0U!t`7!sq$!#yN%4!#yN+!y==Z!y=4Yp+01X!wj$!y=+Vp!yV2!yQJ!y=&!#;yPOOf[!yF%p+01@!yI+[!yI;!w#%!#zz1!$5-'!yI$X!v|&X!v|<2A!#{f4!sj%O<S4Y!wA0Y!wA7YO1S4Z!wA&Z!wA-!t31i!t59O<S4[!t30[!t37[O1S4\!t3&\!t3&!xL=^!xL4]p+01\!vm$!xL+Zp!xe2!x`J!xL&!#9pPOOf_!xL,D!xL+_!xL3!vR-!$M55faf`O<S4]!vR0]!vR62A!$Mw8fa!y1%^!vl&^!vl+ig0113S4_!#Kr%b!s;'2JS4`g013aS4a!w3$!sE%3!sE%5CS4bQ1N!s@2!#Lc+bQ!$^E8GQ1G!$`+$4cO1S4!$lu'S4eO1S4fO2S4gg016ZS4hfmO1O4!tA%8AS4i!t+'g019VS4j!t1$F!$S%6J!$Rm14kO2S4lQ1V!sw':3S4m!sw-;LS4!#d['!#qQ%g01<hS4o!#qQ$!#NR&S4pO4Q!sc,Q4o!s^+p,6canary!sW1qO4O!#A7Eb!{+4ap+01`!yM$!{++^p!{E2!{@J!{+&!#;PPOOfc!{+,H!{++c!{+0]Q!yZ+d!~h%4`Q!yP-e!y6%!yK1e!yK2eQ4gQ4hfp!xd&Q!x_+eQ!x%,!w?,eQ4nQ!wR1eQ4oQ!w43!t[3f!t[7f!t[2f!t[&q!t[4f!t[8f!t[5f!t[3!xg=f!xg4e!vj$p+01c!xg+bp!y$2!x{J!xg&!#:zPOOfg!xg,L!xg+g!#4m1!vz1h!vz7i!vz2i!vz&t!vz4i!vz8i!vz5i!vz5!tD3j!tD2j!tD&u!tD4j!tD8j!tD5j!tD1!x>=j!x>4i!v<$!v_$!x>+fp!xW2!xRJ!x>&!#:lPOOfk!x>,P!x>+k!x>3!vc0l!vc2m!vc&x!vc4m!vc8m!vc5m!vc3!t,-n!t,&y!t,4n!t,8n!t,5n!t,/!wh=n!wh4m!uf$!v1$!wh+jp!x%2!w|J!wh&!#7PPOOfo!wh,T!wh+o!#b9920!vL&{!vL321!vL721!vL421!vL1!si-2!si82!si52!si,!w5<22!w53!v?$2!yz$o!w5+np!wN2!wIJ!w5&!#5vPOOfs!w5,X!w5'23!{w3!v0'4!v085!v055!v0/!sQ-6!sQ56!sQ'!vY=6!vY45!t\$!tz$!vY'22!vr3!vmJ!vY&!#49POOfw!vY,\!vY+7!vY3!u]'8!up59!up'g01>FS4!$Zj$O!$~#$!#L\$!#U^%1P!$na,8O1S4sO2S4tO2O2S4ueQ4uQ!se$fw!se/2d!se%2dQ!sR%g01?aS4v!t,'MO2S4wQ1jQ1MQ1LO2S4xQ!%&G%!tR+Ef1f0!sd&@<S4y!s?%f!tJ$z!s3&1O2S4{O2S4|!$IB$Q4yQ4{!sD&0O2S4}O2!sy,2f1O2O2!%@6%4~Q4|!sC,3f2!sC,g01@V!tQ%f0n20010!s#$12!s-%0i231bpB0123i241a!s1$4!u=&4~pB1123!s+$4f0!%'H%Lg01A;S5!#KB$XQ1YQ1:!xV$O2S51Q!#=\$WQ1Ag01AbS52Q51O1S53!#H<&8O1S54O1S55O3S56g01BBS57!st$A!s}%O1Q5!%4X$AO1!s?$Xg01Bg!#L_%52f1!sI$f0O1!t>&X!u`$3g01CD!w>&3i251y!uL$5i261x!s1$6S58Q51Q5!sR$gS59!sy$3O2Q1hQ55Q!s7&5O2S5:O<p!~@$4S5;Q56Q5!#`V/!{%%2S5<!wi%52Q2~O1S5=Q52Q5<O1S5>O2S5?Q!uW+30!uR$jg01DAS5@Q2~Q5=!tD'=O2S5AQ5<Q5>!s:'>O2O<fYO4S5BQ5?Q50g01DcS5C!tT$<!#i-'2S5D!%=IU!s%~!s%~!s%~!s%ahO1!s$~!s$~!s$kS5E!#6=$52Q5DO1S5F!~[&!~V%GO1S5HO2S5I!{},5C!{}$kg01E;Q5DQ5F!{f'FO2Q5EQ5H!s7'HO2O<p,4J256O4S5JQ5Ig01E]S5K!}O,^O2S5LO1S5M!#5x%52Q5LO1O2S5NQ!sQ+,2o!s9$OO1S5P!sQ-O!sQ%QQ5K!~5&R!sD'!}]$S!sj':p+01fO2S5TO1S5U!sj-T!sj%VQ5K!v&&W!sD'FO2S5Xg01FBS5Y!#:C&G!s%13!vo%ZO1S5[O1S5\O1S5]O1S5!uV$_Q1kQ2VQ1mO2S5`!t&'!#ZN%2V!#;E%!sS%a!#8i&!#94%5b!#91&!sd$cg01FjS5dg01GFS5e!s`%f1O3pB!#9#$72H!#8u$7S5fQ5cQ5d!tA'!t'/!sF$gQ!uL,7O1S5hO2S5iQ!tt,h!tt3!sH$j!tt3k!t7&!t_&h!t_,!tY'l!tY1j!tY3m!tY&3:O2S5n!tQ,3:!tQ+3;!tF3o!tF03:!tF5p!tF0!sh0!sF$q!tF&4sO2S5r!tF,4s!tF+4t!tF3s!tF04s!tF5t!tF0!sh0!sF$u!wA,!yG%vO2S5w!wA-v!wA3!sH$x!tY3y!wA1v!tY5z!wA1x!tY3{!tY'qO2S5|!tQ,1q!tQ,r!tF3}!tF01q!tF5~!tF0!sh0127S60p-0Q2eg01GjS61O1Q1@Q61O1g01HVS62!%YX%1I4S63!s3+Rg01J6S64!s8'JaS65g01K@S66Q66g01K`S67g01L@S68Q!sQ&Q65Q!sG$Q67f2O6g01LdS69!sF7g01MHS6:!#A\$N3S6;Q1AQ2VO2S6<g01NVS6=Q!s<%1LO2S6>O4g01O=S6?O7S6@O7g01O]!t+,7O2S6Ag01P?f0f2Q59g01Q1S6Bg01QQS6CO2Q1WQ!s6$R1f0f2O2Q6CO3dg01R]!tO%f1O3O4S6Di284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__p1!wd$;p-0Q4yf0!wc'!u8$E!wh$12;!s>'p,2flO2O1i2<7__arith!st$<i2=8__sat441!s8$=i2>!s8'2!s8$>i2?!s8'3!s8$?i2@!s8'4!s8$@i2A!s8'5!s8$Ai2B!s8'6!s8$Bi2C!s8'7!s8$Ci2D!s8'8!s8$Di2E!s8'9!s8$Ei2F!s8&50!s8$Fi2G!s8'!u&%Gi2H!s8'!u&%Hi2I5cstr!u#%Ii2J!s5$!sD%Ji2K!s5$!se%Ki2L!s5$!t-%Li2M4cstr!s4$Mi2N2J!s@%Ni2O4LOC!s4%Oi2P3LW!s3%PO3i2Q1H!s3$Qg01S<!#I=&Q!#I84_O2S6F!#I8,Q52Q6FO1S6GQ55O3S6HQ!#Hv>58Q6FQ6G!#==%6G!#Gy+!#Gn%WO4Q6H!#Gk5[O2S6I!#Gk%=!tG$IO1S6JO2S6K!#Gc4Q!#G^+AQ6IQ6J!tC'JO2O<fXO4Q6KQ5JQ5IQ!#>S-]O2S6LO1!#4^&2Q6LO1O2Q5PQ5QQ5RQ!#=m1eO2S6M!sW0MO1S6NO2Q5WQ5XQ5_Q5bQ5fQ5gQ5iQ5kQ5lQ5mQ5nQ5oQ5pQ5qQ5rQ5sQ5tQ5uQ5wQ5yQ5zQ5{Q5|Q5}Q5~Q!#4^$1AQ2eQ!#4\1T^S6OQ1Af1O2S6PQ!#4\+U<S6Q!#3g9U`S6R!sB7Q!#4B8Q6:!v^$<Q6=g01VDS6S!xV$3O2S6TO4Q!#4$$UQ!#5J93O6O7Q2:Q66O1Q6UO8Q6AQ6D!z;$!|W%!|K%:i2R4__x!#33$R!#39+!#SC$4}f1O2Q4{!#7v,R!#3@+k!{$%5jO2!s0$p,3HflO!|a%<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$!tk%E!s+$F!s+$G!s+$!|@%I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!w}3Q!#9V%!ws'Q6@!v+;Q6Ef!}e%<O4!#[g%wQ4xO2g01VgS6VQ1;!%_H&O1S6Wg01WC!|D$g01XYS6Xp,1wQ!#~]$!#QJ'6Yg01Z!vC%g01ZPO2S6ZO5Q6W!}h$u!s}-Q1uf0Q1wQ1tQ!%`]/f0g01[kS6[!t1-C!#H+&6!t6$]O4O2Q2:Q1tO1i2S1on10112600021012S00Q1yO3!xX$Sf{!t7$!t1%!~Z&g01\H!s2$Q!uC&6YQ6ZQ!#Sz%!#RT$!~&%MQ5N!}c1UQ5V!}At!s%%Q!%^='2SQ61g01]gS6^g01^SS6_!#=V$_<S6`!sM$]O2S6aQ!s?$Q!s:&!vA$b!s:1ZQ1[O1O2!s6'[O2S6cO3S6dO3O3g01_eS6e!$H[$61O1O3S6f!~q-`QS6g!sw$!~w$2O2S6hf1!s5&!}h$iO4!z;,!#3'7Q!~~X!#?z$!$+N&S6jQ6=Q!#31%G!s<+k!#36%!#33:5O6S6l!#36-!tqn<!ta-2!ta+m!taB6O6S6n!ta]!s|97O6S6o!u#BT!u#$j!#6b'p!tT/!s`Dg01`oS6q!s7$mQ6kO3!sp&O8O8!#7,<!#6}$i2T4__x2!s4$Ti2U4__x!}a%U!#7A$i2V4__p!sH%Vi2W4__p!sH%WS6r!|;6!#d1$!y;&f2O2f!$U,%4zf5!s0$f7Q1jf2!$3/0jf3Q1Cf4f5!#cK+!s+2!#8Y&T!s+$U!#8e$!s+$!%iF$WS6sf0!#_D$aRS6tQ5xO1S6u!%l5%6vQ!#i=$!$8P,Q1kp+021!#Jc$!#j%%1Vp,1wp+01lfep,2HwO!vU%!#9Y~!#9Y?O6O6!#7_&!#7O4!#6;%!#7M$6YO2!#mX$yO3g01aoS6w!s_$A!#8F&tQ1Af0Q!%r`/!s9$f0i2X1pi2Y1li2Z1zn200112X!#g`$12Y12Zg01bLS6!#ii&6x!#8l$AQ6xQ6\g01c2g01cXS6yg01d>S6zi2[2y'n011250003001012[!s'$!s`&!#9O$Dp!#Eb&{Q6zg01dd!#fN$S6|Q6z!sh@6{Q6yQ!tC$eIQ6|O1!sU9i2\2x!t[%6!sB,\!s'$!v`%!s,$!sG/0000!#:v$S!#:v&X00i2]1e!{q$]!w\;\Q!#<'/Bp!#E\$O2S6}!wk&f0!xI&AQ6}!%v;%3Q!wy&!#=8'!w~'!s7%!x'5!s>'f1!wy7p+01^!u75!u2A]Q!#=t%1yf1!tr&!#=O+]!#^y$3!s=2^!s=/A!ut1Ep!#mA$O2!u],V!sL4Fp+01aO2S6~O2!uR$W!zZ$!sZ'!u'$Zf0Q6~g01ej!wy%~!#LB+6M!#L5-6N!#L,$70!#L,CM!sS$!#Jh$N!#L,3]O4Q70!#L,5aO2S71!#L,-71O1S72O2S73!#L,A71Q72!tC&72O2O<f^O4Q73!#L,5cO2S74!#KT-74!#L,?kO2S75!sW05!sW%WQ5Xg01fI!w?-Np+01iO2S76O2Q4yQ1iQ1k!sG$!s8$!x@076O2S77Q76O!$f4&jQ76!#6h$!sQ&77!s5$!$J`$!xR0Op+01jO2S78!xR%!#CBiQ6rQ6sf0Q!#89']!#8938!#89'8!{-&1wp+023fl!#894!#83_i2^!#UZ&!#Kh$^i2_4z!#W~&_i2`4H!s4'`!s+$!#8aN3!#3>+~!|''g01fkS79Q1:g01gIg01hag01iAS7:Q11Q39O1S7;g01iiS7<Q7;Q1mg01jLS7=!s4%O2O3S7>O!#=7$oO1S7?O2O1S7@Q1:!tA$:f0!%3M&!$A<35GO1S7A!#l|%7B!s,%CO2S7D!}t&3!{W$:Q7D!yB&:Q7DQ7DO3e!s5'@!s5%g01k?S7EQ11!#gn$7F!$AU$kjQ7F!t~$1!tr&GQ7>Q1~Q7GQ2VO2O!~S$Hg01lRQ7>O!#4p&:Q7HQ7DQ1:e!vM$mjS7I!$%x1}p+02C!$%u3Bp+02Ap+02@!$%u'?p+02>p+02=p+02<p+0!$$a$:p+029!y}'27p+026p!$&c'!$%u$23p!$&aNO!|F$E!$%x+i!$%x'D!$%x&Q7<Q7F!#md0!%{N4IO1S7JO1S7!&==3S7LQ7=!v|$L!xy%Mg01oJQ7<Q2?Q2JQ7=Q2?Q1FQ!sc$2O3Q7>O2S7N!tD$4O1S7OQ1|g0206S7P!w:$!s+?g020c!&-=$7QQ1w!#4l%jO2Q7QO4!s8+29O2S7R!s;2@O2S7S!sv'!sf,22!sf&S7TO4S7U!s@&,2gpO2S7V!tW1!s_-5!s_+W!s;,=O2S7X!sT51n!sT+YO4S7Z!tj/!{\$[!un7!t=-7!sg+\!s;,?O2S7]!sT60!sT+^!t8/BO2S7_!t28Q21!sZ+`!sX,;O2S7a!uG6l!sT+bO4O4S7cO4S7dQ2;!x5=!to-8!se+e!w8+s!w8$f!sT6!ti,gO4S7h!sY+t!sY$i!t5<4!s_+j!s;,<O2S7k!uJ6m!sT+l!#Y^$!v7%0O2S7m!uGB6!sb+n!s^&7DO2S7o!t66o!sR+p!wd/AO2S7q!t0<3!s\+r!s;,:O2S7s!t26k!sT+tO4S7uO4S7v!wp%w!~~%!#7A8GQ27O1S7xO1S7y!~O+2S7z!#3U<O7Q59Q!&L[$7FO1S7{O1S7|Q1wQ7{Q7MO2S7}!#7m$7|g021PS7~Q1NQ!xw%}O3dQ59Q6Bg022RS80O2S81Q!#nK%232S82Q7MO1Q80!sR&1;Q1sg0242S83Q1AO2S84O1S85Q1wQ84Q1xQ!s?$Q7NQ7OO4O2S8!#@0%85g024^S87!s{&6O3dg025OS88Q!&Me%26lS89g0284S8:Q1|!{?=!s+%tQ7s!#3}$7qQ7rO4S8;Q!#3H+n!w|,>O2S8<Q7p!y},!vn$O2S8=!s{1eQ7SQ7gO4Q!#3%+`Q7kQ!zb%S8>O4S8?!}-B!#5f%S8@Q7fQ7TO4S8AQ7iQ7ZO4S8BQ!{F3!#3k%f!wO$CQ7^O4Q!#3@+jQ7aQ7bO4S8DO4O4O4p+01FQ!y:+j!y:+E!$<c,2i2a1tpB012a!#<O$f0O5Q!#<H2!z_'!z0?!#:_32!s%7!#:t-G!sA7!s82!s;-5ZO1S8EO1S8FO1S8GO1S8H!#;G,8I!s3/!$Zp1O1S8!#;z48!#;z&8!#;z$8Mg029;S8Ng029gS8OQ6C!#<0%3:!#<0+8!#<0%S8P!sD&1FQ15O1S8Q!sL-J!#<V&<Q7G!s8$IO1S8R!tC$GQ8R!sj%SO5S8TQ7O!{9-!#7^4hQ!#6U9Q2`!#3a&8U!zG/V!y[$!#3j$8W!#3j8GQ!#3Z/8X!#3Z>S8YQ59Q!#3M'8MO2S8Z!#3M&Q!#3H$7zO2Q8ZO3dQ!#38&Q82Q8!#33/!~s5!ux$!~s%[!~s'Q87!s^&[!~n%:SS8\Q1N!tb'!to$g02<7S8]!&Vv&Q7E!w6$9Q8SO3O3S8^Q1`Q2=g02<\S8_Q19g02=ES8`!s1&cS8af0O1O4S8bi2b2bs!{|$bS8cQ2`Q1:Q89!#55$>cS8dQ1=O2S8e!u5$dQ1=g02?LS8fg02@5S8g!xq$:Q8Pf0!wu&!~q/!~>87o!~4+8DO4S8h!~$$5!~$%!uU$Q7z!x0&7OO2S8iO3!~>0!sS$2EO4O!#a0$6Q89Q8:Q8YO2S8jg02@eS8k!$Gy%D!%W`:p+01OO!%W@;p!$5P$O!%WC5p!$iO&cO2O2S8lO1S8!%J;'!%WO;p!#w[$!sx4!uq$!s>:d!%gA=S8nQ1fQ2`Q8^fs!#:;%2TO1Q1w!tO%!$Hq$2BIS8oQ8^!$hN;!#3w$pO1S8qO1S8r!#3>$sO1S8tO2Q1CQ2RQ52Q1fO1!sy$CkS8u!zF&G!z@$g02EGS8vQ1PQ8tQ2QQ1f!#V:%8tO2O5O5O:g02FbS8wQ8jO1O;!#7&3!}w'!}X?!#7&E!#Jl-!#7&F2Q8HO1S8x!#62+y!#6?-zO!#6R3{!s95|!#6e&|!#5H$}Q8NQ!#6[-1F!#LK$8~!#6=,{!#6c%90!sL&!#6[/z!#6[3yO1S91!#6[%9!sb&2O5S93!#6[;!#5{%!}@/!#6[08!#G~&!}V$p!#?2%uO4O4S9!s'$5p!#CD:GQ7xO1S96!v&+2S97!#6`?98!#6`0}O2S99!#6`18XO2Q99!#6`3}!#6`@!u}$O4O2S9:!#6`/}O1Q9:!su$!#6[3Q!#6V692!|t$9;Q1`Q8cQ8l!#5x%!#5h,Q8fQ!#5^'90!#5^7!s8&A!#:y+8UQ7XQ7Y!v~%<Q7mQ!#5^68XQ!#5SK98O2S9=Q!#5N08nQ1dQ8lQ9;!#3$68mO2O2Q8oQ9;!~{:2Q5[O1S9>!{J$9?!s,%@O1S9A!~x0dO1O2Q!~s-92O3Q!~n%9A!~n$!#Gg$AQ9A!~n'Q8wQ9=!~i8!z0'!ya?!~iC!#V`-2!~iFGQ!~a-9B!~;-9CO!~N39D!s95E!~a&9E!}N%F!~a64cO1S9G!~C,!so$!sU$H!~a6!tH$!~a09BO1S9I!~a'I!sb%JO5S9K!~a1!s+/U!#J2,!#V9%Q2\O2S9L!zH&Q7[Q7cO4Q2;Q!~S%M!~S9GQ!~K,S9NO2S9O!~NAP!~N09FO2S9Q!~N297O2Q9Q!~N39F!~NBK!~N+R!~N/!s^$9R!~NOJ!~N%S!~N&2\!~NCH!~N8!~/%!#6l=!#?--I!#=|&2S9T!#7'-!#A[,O4S9U!~{397!~{NPO2S9V!~{6eQ2\Q9S!#>}7]!~{+S!~{7GQ8p!xt,WO1S9X!~p0e!~p4J!~p,X!~p$e!~p'X!~p0V!~p8!#d%OQ7DQ2\p!#c}?Q8lp+025Q2`!#cyYS9Y!|1;!#3w/GQ25O1S9Z!vM'[!#3<-!}<$]!#5=V!s552!tP4!sP-2IO1S9!&aN,S9_O1!s$AS9`!#5'&`!#3p$ag02H>S9bg02Hj!#4a&!#@b,!s{$!#4a%!s8&^O1S9c!sI&9c!so%dQ7<Q11Q2gO1S9e!#5M%!s/$!sG%fO4S9g!#5&%!#4<&6B!#Xv$I\S9hQ19Q8lQ21O3S9i!wM7GQ9[O1S9j!uG,kO2S9l!#@Z5!sK/mO2S9nn!$h&&20000S9o!#\|B!#5;+aO2S9p!#5;2]O2Q9p!#5;3a!#5;Ag!#5;'q!#5;/aO1Q9q!#PE$JIS9r!#4a&!#\$9!#[a19L!#[T&8=Q8>!#8J%UO4S9sp+01Ff0!#YQ@pB0125!wZ%Q9i!#4J&]Q7EQ9e!s2$fO3S9tO3!sB,8iO3!vw-101Q9og02KfS9uQ9iQ9\Q9kQ9mQ7OQ9eQ9!#Jg&9kO!#z-&9mO2O9O4Q9iQ6BQ59Q6Bf0O2S9v!vu&!y3%9T!y3$f0O3!tt$!sA-!#7,-Kp!#OU%2!sU,!$t'5!#7{5!s+/YQ7X!#7h$8=Q7nO4!w3,8@!w3$T!#_a0GO2S9w!#8z87a!#X=$9xQ7[Q7j!s^/FO2S9y!sR'`Q7]Q7^!#^Q$!#_yBk!s|&zQ7fQ7WO4!#Em0!#a+$O4!#:aMLp+01g!#:a${!#:a-r!u%/EO2S9!v`+\Q!#bg'!#`V&I!y\%f1Q9lQ!}03!zD&m!zD+H!$vT-i2c3KltpB112cf1!xT<Jp!#T1%2S9}!#3;%~Q6CO!|s$!$8-%!#f{%MGS:0!$1V%:1!sK&k!$tT$!$Zk%:2Q1k!sI%!tA&:0!sG%S:3!sX$S:4!sR%Q:4Q1k!$tu$!s8%g02M!$2^%!$/>%!ue%!$ts,d1m!|n$di2e1n!s1$eS:5!tz&:!$Vt$d!s+$eS:6f0Q7:!{Z${O2S:7!s4&2!t^$8f1O3S:9Q1kQ:7Q:8O2!$-_%!sL%!vE/Mp+01hO2S::O2S:;O2S:<!tD$kf0!sa$!$-f$S:=f0Q::g02NDS:>Q::!$T+5lO2S:?!$T+1:?O1S:@!$-}$:A!$-}B:?Q:@!~X&:@O!$-}2dO4S:BQ:A!$/$5!u>$!%\5%!$/$$:CO1S:DO2S:E!$/$A:CQ:D!tF'DO2O<feO4S:FQ:E!$/'5jO2S:GO1S:H!$-U+!s7%IO2S:J!$/4:22O2S:KO1S:L!s`-KO!x&$M!$I{p!yV&2SQ61Q6^!$I80^O2!s7'bQ6cO3O3Q!$I#$!sU2aQ6d!sB+!$IC&O3!$P6+!$I=$hf!$PA'!$I-y!$Hv$!$G'+!sS@mg02OcS:Ng02PJS:O!s<$!$Iq$mO2S:PQ11!&|0$!$EB'!$G_[UQ!$Fo0!uTUg02PmS:Q!z>$!tz$!to%5]O!~,$RO2S:S!uw$!$GL$TQ6mO3S:T!v,H:TQ:NQ:R!u`+!$G|D!s+$TS:UQ!$G86!$48$f!$EH$O!$G@${Q1jf1!sI'!s='1jQ6tQ5aO1S:VQ1Cf2f3O2S:!%V|%:WQ5a!$GS5!$GM'S:Xf0p!$-Y%1bp+028fqO!$dN$!$FI~!$FI@2O6!u5$:!#6`-:8!vH$kQ78f0!#6;&f0p,1wQ:>!s,$!#654!zL$Y!#652YO1S:Z!#65%[!#65CYQ:Z!#4m&Z!#653eO4S:\Q:[!#655iO2S:]!#65/]O1S:^O2S:_!#65B]Q:^!tF'^O2O<ffO4S:`Q:_!#655kO2S:!xx$b!#5S,a!#5S$c!#62;!yF$dO1S:e!s]-d!s]%f!#62t!$^H3P!#4~v!~K6\O1O3O2!~E$!~7,!#3aaQ!#3>%!#30H6!#304!#3-@!~z,6u!#AW$jf!&+=4jQ:V!#3;+!~P212R!|3%!$@I$!$mc$!~9rS:g!s/$!~<P!$D9&g02QPS:h!#JHUgQ7S!#GO$9wQ8@!#JH-9zQ9LQ7W!#JH0JO2S:i!#Ha88<!#IJ$:jQ9yQ7\!s^/IO2S:!$3<'`Q7_Q7r!#JHH]!s|&lQ7fQ7e!#JH2!#KZ$!#JHI78O2S:m!#J<-n!tu/HO2S:n!tQ4!$-W$S:oQ7q!#MS%!#JM&LQ9l!#J4$20!#J4'!&+_/!#6S5nO2S:p!#6S2pO1S:q!#6S%r!#6SCpQ:q!#53&q!#6S3fO4Q:r!#6P+:G!#6C'!#D3$s!#6;BGQ:I!t-'IO2O<fgO4Q:s!#685lO2S:t!$Ls-:tO!$ML=24O2S:u!sW0uO1!$rPu!$^{5!$fg+!#DK&!s+5if3!#D]+!#Di-!s>03!s[1!s>%f3Q6h!sO1!#EHE!#5K?!#B2$SQ1AQ2gO2S:v!$eT&6O2S:wO3Q:N!s9'!vy$x!#6L&!$f}vjQ6=Q:w!#7W'!$h5~Q:v!t6+!$gb]!$gGA:x!$gG/!t6/!$hD88O6!$fz$!#E~H!s+$!$fl%!s+$V!s+$Wi2f4__p4!s4$fS:y!zp91kQ1Cf!$fg$0!#:Q'!#Fk&3O2f4!s<+2V!s7$6!s7$f8!$fs%!#;6+f:!$fv7!$f|I!s+$fS:zf0g02QoS:{!$U^+d!t6,!$U^%?!$U^'?!sG$p,1wfEp+02:fs!#<=$;!vL$!#GP~!#GPA!s-$c!s+4Q!wZ$c!#Zb&~Q80!#Z=3Q:!#d\$Q1j!wd%!#Z/&|Q1jf0!#?8$!sO%3!sO$S:}!#Y~&}Q1j!#K3$!#Y~'RL!#Y~>!#ci$!s+$6S:~!tY&:|!wY$5!s+$6S;0Q:9Q1jQ:8Q:7!#Ip2j!#Z9'!#;T%6O2O2S;1!#J'8!#Wq$!#Vc-:HQ!#V;1:LQ:MQ!#@LT!$b1$:<!tq+;!$e:$!s>$!#Kd+S;2f0Q76Q:>!s+$\Q:[Q!#I6-:bQ!#Hi1:eQ!#HDs:UQ!#ON&>p!%Y9%29fr!#ON~!#ONLj!$av+!$]+%2RlS;3Q:mQ7:Q7G!#}J%2V!#}B%2VO2O3S;4O2S;5O2S;6Q!$\d4Cp!%mP&kO2S;7O2S;8!$\L&S;9!t;%!sT+Q78Q;5O2O2Q!sB&AQ7!z6%W!sN+f0O2S;:Q!so+!#O}$:Q:mO!$]=&:mQ:mO3e!sz&2VO2g02TES;;Q78!$\S$!tB'1OQ19!sc%!tJ%g02TfS;<!t\+!$]$&;6!s|%g02VKS;=g02W3S;>!vC$!#|i&;4O3S;?O3S;@g02W_S;A!sG$G!sA$!ss,@Q:m!$]u$!$HN4!#FI:!s+%TQ7q!#ES$:nQ:o!#H@-!#EF+!#l+$S;BQ9LQ7nO4O4S;C!#E}+KO2S;D!s]0:lQ9wQ7eO4S;EQ!#Hq+`!#GH+!#H9D!#J&$S;FQ7f!#J,%!#H9,8=!#J,&!#H9@;!$WE';GQ7o!#J$$!#Is'9x!#Is-S;H!#Gn$MQ9n!#Gn%1!#Gn'L!#yqAG!#y\6GQ!'un-S;IO!#yA2;J!#yA%;J!{o%Kg02Y:S;LQ;>!#x|%!#xt'1FQ!si$!#y?+!#yZ'8!&UI$;!u>$M!$-r5;CQ!wm+!w\/;G!w\3!u}-l!u}=!#x&1;!xv$NO!#x&1nO2Q;N!#x&2;K!#x&@!u7$O!~q$OO!#x&,!s^$;O!su$!$U4%!#x$>!s+0r!xY$!{S$kQ9x!{S/:j!{B$\!xs%P!{B,LO2S;Q!ve1FQ:n!zN$S;RQ!{_27QQ8C!#uD+W!{PI!}:%S;SQ7f!}=&!{P-9|!}++T!#t0MQ!#Lz&;UO2S;VO2S;W!t7&X!{p$eO4!xt,9z!xt'S;!$<2$;Z!xt%N!xt,2!xt+M!#{73aQ;=Q;>Q;8Q!#4c$[Q;8!$Uk$9!vV$3!sA$5O2S;\Q!#80,;V!#7n+]!#7n2;7!#7n'!sB%AQ;7!#7n+;:!se,!#7d&!~P$!sE&8Q;8!#7d%;7Q2VO2Q;;Q;7!#7_6!s^$!t;'<!tH+!#6e'\!sr&;[Q;AQ;8!#7/4[Q;8!#7/E;PQ!yj+!yY/;X!yK/S;^!}B$!wLH!#4AB!$-z4!$'b$!'iE3S;!$-{3S;!$-k&;!$-k$;aQ!#4K-!$m7-;!$-d&9d!#48%b!#48/!uJ%!s2&!{44;XQ;W!zV+!zE%!ut'!$,o4!uQ/!$2c&!u+/cO2S;d!zx?!#4n0aO2S;e!#4n2lO2Q;e!#4n3!$,rA!um$!#4n$f!#4n/aO1Q;f!#4nWj!}W$Q!v;%9zO4S;g!#4q,lQ9L!vZ$O4S;h!#4q+MO2S;!#^c0;SQ:kQ:oO4S;jQ!#561!#3S7Rp!#kD$O2S;!$h]';l!#4J+!#5;D!#6z$S;mQ7fQ9xO4S;n!#5>0y!#7$'o!y04lQ8C!#>C$!|=,B!|='S;p!yA,OQ!xc+3!xc+N!#4]<VQ;?O3Q;V!#4Z'A!$|K$Q1A!#cKB;hQ!vy+!vh>;:O2S;!#84&r!vT9!uk6rQ;q!uk+!uZP!#5h&!#45V!u32!xu$!%#U%2S;sO2S;t!uA&u!#;+8!~86uQ;t!~84S;v!~;%!}]?Q!$z~5!$>H1!~m4!s%9!#5^02i!#392!s$9S;w!s95x!#5h&x!#5h$yg02Yf!#5g&V!#5g,w!#C4+11!$=J$;z!#4v0!uD2!s55G!#zz$!s$@S;{Q7=Q;zQ;{!tb%|O2S;}!#6}%!w0'!#6E5!#8g1!s//!s%'4!+4t4;~!s,$<0!s,%!s?,<2O2S<3!#6vLyO2S<4!#6v1;dO2Q<4!#6v3y!#6vA}!#6v&<5!#6v/yO1Q<5O3dQ!$=e=!~,;;u!#Bc,<6!}lB!{Q$!}l/S<7O4S<8O4S<9!}u$!$>@&!#4P?5!$=s%;dQ7EQ;z!s2$|O3O3Q<3g02ZRQ;cQ<2!xb$|!#j;%<2O2O5O4!#BS+2`!#BS$<!+DK$WQ1;!%&Y$<;Q1;Q2=Q<;g02[nS<<!$L8%Nf0Q1`!${|'8bO2S<=Q2;!%TY1b0!%U]$:!&Jk+2S<>!#CU'<?!#CU22_!#B@&!sB&;Q2=O1S<@Q1w!$k-$]3!&Kd0O1S<AO2Q<@Q1WQ!u'-f0Q!tc;!tR+S!tO%!su+!uy&<;Q8C!sL,3Q59Q<;Q<>!yJ%!s1$!sE$eQ8_Q19Q8`!s+$ag02^K!tk0O4g02_^!s:/6!tw'!v\%!sg0Q<!#kK$2!t,&!w:+MQ2`!w;$g02a6!s;,_Q4qQ1[!&Np11`Q2`fCQ!$Po4!vY02S<BO2S<C!xf&2TO1g02bW!s{%O2Q<BO3!$P?$XQ1`!#G_%XQ1`g02d0!wP3!sR':g02eG!x?&52!%WG%O1S<!%7G+2`Q<DO3eO<!#H942`!#H9/!y+'6!xP2!v</<:!zQ%!xa?e!|@&2`!#KI$<EQ8uQ2`!#Hx0!{U$fY!t$,E!$WB$O5S<F!sn&!xs&F!xv$;!#IG6!~$&Q!#5@'!~%6Q!$_1X39O1S<G!#6o1<HO!#7&2<!$]F$FQ<!$]F$<J!$^Y2!$^Q-!sg$!sM$KQ!$z713:!#V:&5S<L!$^-;!#EF1<>!#EF%Q;iQ<6O4S<MQ2;Q!#5@$N!v>%!#9g2GQ!#8z+O2S<O!#5`>S<!$]{0<JO2S<!$]{2<3O2Q<!$]{3<J!#8z@!u_$!#8z$!$]{/!s^$<!$]{8N!yD+!#3Y/!$]f=<K!$]f'!s+<WQ8=!#IP$;DQ;BO4S<S!w0,;FQ9LQ8@!#9t$T!#IP+NO2S<U!wh1mQ:i!#H+$<V!#:k,u!#H+,<W!#H{D!#K/$S<XQ7f!#K2$<Y!#H{0w!#K2&<Z!#;H8:oO4!#<1+:j!#<1&S<[O4S<\O4S<]!$_g&P!}p&<3!$_g,24!y&$!$_g$O!$_g3<PO2S<^f0Q8wQ<^!$]u7!zD'!y}?Q!%,VJ!#EL:!~78!s/$5\!}^%!#SZ,S<`!s3/!+QF3S<b!s95c!~F'!$['$<d!~F37?!~F-b!~F'eQ!$iq4!t@$!$iq/<`O1S<f!#kU%<f!sb%gO5S<h!~i0!~<%!xX0!#O$0<>!yz&Q7mQ<7!y5%i!~f9!vG'<0O1S<jO1S<k!ug,lO2S<m!~yAn!~y1dO2S<o!~y3OO2Q<o!~y4d!~yBh!~y+p!~y0dO1Q<p!~y:!$iv6<gO3O3S<q!#3<Qe!#3<7!~u2<>!~u&Q<UQ<WO4S<rQ2;Q!|f6O!|fNnO2S<s!$iO+NQ4g!%'k+5Ep+01Z!%'k+!&gq0!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!'P@/!s$:S<tO3Q5E!xX,<qfMQ<CQ8oQ<!+G[08GO1S<uO1S<vO2Q1CQ4gQ52Q5!+DU$!$lT,<g!$lT'<vQ4fQ5E!#Ig&v!$lT-<s!#5]8!};&!|a?Q!$j/V!sD'!+LF$S<!#S13!s$3S<!#SA&<!#SA$<yQ9bg02h:!#@A6w!#oR/!#5<'7?!#bC$fO4S<z!#4S%!u['!$iB&hlS<{!}H$!wP&!zf,3S<|!#Ri8!#48$}!t},~O2S=0!#@U6!#4]+=1O2S=2!$iN1=!#DH=!#Rb1<yO2S=!#Rb2<mO2Q=!#Rb3<!#RbA!v/$O4O2S=!#Rb/!s^$=!#Rb<!#3B$!#3u/Y!#8,3e!#8,'\!#\{&P!#R+'4!u_+O!#R+5!$iF$<|!#4A&mQ!$i8,<m!$i86=3Q9uQ<|Q<lQ<~Q=1!$i32<~!$i3'=1!$i3%<|Q6BQ!$i%'<|f0O3S=6Q6BQ=6!$E-UeQ9w!#B}$<UQ;FO4S=7!#7-+<XQ<>Q9zO!$E1/QO2S=8!st7QQ9|!#B<$=9Q;iQ:jO4S=:!sa,PO2S=!#V^'u!#f%&O!#e:D9y!t#&<Q7fQ:lO4S==!x139xO!#{|5!#C:$;B!u:/OO2S=>!sG'S!#uM'=?O!#bh'SQ!$h/&=0Q!{i3!y,&7!y,+R!#c%-i2g2KcpB112g!$h-'<|!$ga9iYS=@!$ga%=A!sK&WQ1Af2f1O3S=B!$4^%=!#RK$A!&Z@$S=D!t$&=@!$gm%=E!$gm$=F!$4m%=F!sX&3f2O3S=G!$4s'j6!$4sCd!s+$eS=H!u&&=C!$gi/=If0!#RT$!#Xs-=JQ=J!u-%!+&j$AQ!s9$O3S=L!#ZZ'!#8M%!$/\,!#of5!#`2&2gO1S=MO1S=N!#6p/=OO1S=P!#Cf%=PO!u[$QO2O2S=RQ!$0:32RO2S=S!%eQ1=S!#U0'=SQ=S!%eQ+=R!s5&;=Q;>!#A61=QO3O3S=TQ;A!#:l'!s;$!#v4&=TQ=S!$-=W:oQ:!$q0%=UQ=;Q;mO4S=V!}R,=9Q<>!|p$O4S=!%`',SO2S=X!|T:!~K%S=YQ=>!~N$!s^,!v9$Z!|B-D!#M4$=[O4S=\O4S=]!}[B:n!t,&^Q7fQ;S!#~+1<>!#Oh$=_O4S=`!#Mr9lO4Q!#3e'<X!#O['=aO4S=b!}T'UQ=!};'9!};+T!#>0A!#>&=!z952Q=O!z&/!+ux3S=!#gb4=e!#>B%=e!zK%f!#yG/1m!#>@+!sd$!$-l,!#L8,!t:$2O3Q=!vm$g!#Kr/!wM/=!%cK%!{&$S=hQ=bO4S=iO4S=j!vE%!#=u5!#>B'O2S=k!vd=!#=a1=fO2S=l!#=a1=0O2Q=l!#=a2=f!#=a@=!%$1'=m!#=a-!s^$=m!#y=V9xQ:i!z@&nQ=8Q<XO4S=o!|C-<!|C$!%Ty$=p!{c,TO2S=!%bs0=^!}-$SO4Q!|]+;uQ;Q!{'&rO4S=sO4S=t!{}C!~$'u!{}$m!{}5!#;o$vO4S=wQ8C!sg0!#:]%FO4Q!}U+!t%+!#YS%S=x!}f,yO4S=z!|6'VQ!xP+:!xP+U!#@R3a!#4[$!%]@7!y`'!yA?!#aFE!s52G!sA:!s;+!,-B+=!%Ll,S=|O!}'4}!s95~!}>'~!}>$>0!%M463O1!}'-}!#V[%>1!}d7|!#V[2={O1S>2!#9s%>2!sb%3O5S>4!#bF5!#7J',2raO2S>5Q=\O4S>6Q2;Q!}i$>7!}i9!v71;~O1S>8O1S>9O1S>:O1S>;!ur+2S><!~1?S>=!~40>0O2S>>!~43kO2Q>>!~43>0!~4A!up$!~4$>?!~4/!s^$>?!#V\7T!#GN%=S!#<J+>!#Q#$>@!#VZ&2raQ!#VV@>1!#VV'!}H/=wQ=hQ=zO4S>A!#V:&V!tA'k!#V:-!|-%!#V:$U!#V:3>=O2S>B!#V:+T!#V:5`O2Q<tO3S>C!&oSQ!s%~!s%~!s%w5E!~+4>!%Lj4>!sL6F!s95G!s95!#n'4>!$EQ4>!%ia4>!%ia4>L!s95M!s95N!s95O!s95P!{L%>@fSQ!#uS72r!#cg$2Q8oQ>@!#Yf,5O1S>QO2S>R!#Ya+>PO!%^{$jVS>S!|1$@!#zM,RQ>2O2S>TO2S>!#3z&>RO2Q!sS5!#u1$=SO2S>V!#5A$2Q>UQ8u!}l$G!}f$Q;<!s|'O6Q6wQ1AQ!#{g&O1S>WQ>T!u&'CQ2Q!sn&S>Xg02k4S>YQ1AQ>XQ>Tg02kPS>ZQ1P!sO&3O4O6O6!#[o%>QQ4fQ>P!#R~%>Q!#[o->B!#[o7!#6[&!#5t>!#jNH!#:R'!#:d7T!x@,[!xS5\!s95]!#:H%>]!#98$^!#:H2!#DH-!sg$!sM$_!#:C5>[!#:C21SO1S>`!#:C&!$@4$>aO5S>!$?e0!#9}$!#@N4=^!#:U&3s0eO2S>cQ;SO4S>dQ7iQ=_O4S>eQ!#EQ&>fO4S>g!#EQ:!#:F0h!#:F@i!#:F0^O2S>j!#:F1><O2Q>j!#:F3^!#:FA!$?k'>k!#:F/^O1Q>k!#:FLa!#:F$l!#:F&3s0e!#:GB_!#iw1=pQ>5Q=sO4S>mQ2;Q!#:G4><!#:GMiO2S>n!#:G1>CQ>O!tn&>l!#3i:!#gC$!#3j'l!#3j,6O1S>oO2S>p!#3j,OO1!#38+l!#3e0`O2S>qO2S>r!#3e&p!sS8>V!zX%2Q>r!#3Z,a!#3Z+`!#3Z0>WQ>q!#3R0!sf$S>sQ!#3M%sQ>qQ!#3H+`!#3H2oQ4fQ>O!#3H&o!#3H/n!#3H8!{=&!zv?!#G-K!#3H=!sV2!,?Y'S>t!#3>-uO!#3Q3v!s95w!#3d&w!~Y%x!#G-6H!#G--!sl$!sR$y!#3i6u!#3i2>tO1S>z!#3i&z!sb%{O5S>|!#G-8>5!s81Y!#3i+1eO2S>}!#bj$>~Q=ZQ=[O4S?0O4S?1!|+$fO4S?2!#GQ;GQ>:O1S?3!u}+2S?4!#3q??5!#3q0xO2S?6!#3q2hO2Q?6!#3q3x!#3qA|!#3q&?7!#3q/xO1Q?7!#3qL{O3O3S?8!#3q+1!#3qCy!#3q'!#3`$!#8-5uQ>c!#\M$?9Q7iQ=vO4S?:!#G\'?;!#4;3h!#4;L?5O2S?<!#4;5N!u8&?8!#4;<1!#4;,?8!#4;,pO1S?=O2S?>!#4;,N!#4;,?8!#4;0zO2S??O2S?!#@f&?>!sS8>V!{&%2Q?@!#4;,{!#4;+z!#4;3??!#4;0!sf$S?A!#4;%?AQ??!#4;,z!#4;1?=Q4fQ>!&S7&?=!#4;-?<!#4;7!{g'!{@?!#@]E!#4+-!#4;0!&K4%?B!#3Z3?!%n[4?D!#3m%?D!~]$?E!#@S3!%`?,?!%mz%S?F!#3h5!t@$!#3h/7AO1S?G!#3h%?G!sb%HO5S?I!#3h/!#3#$!{W&eQ=h!{W6!&>='!#{r$!$T_%?J!#b[&S?KQ=8Q=aO4S?LO4S?MO4S?N!#@a:!#3n0O!#3n@!$7Z0?EO2S?!$7Z2?4O2Q?!$7Z3?E!#3n@!v%$!#3n$!$7Z/!s^$?R!#3nK?H!#3n$S!#3n+2!#3nB?F!#@a7!s80^Q>}!#Dh$?TQ=XQ=rO4S?UO4S?VQ2;Q!#3n4?4!#3nMPO2S?W!#3n5M!u8&?S!#3n<2!#3n-!%n<-7O1S?XO2S?Y!#3n,M!#3n-S!#3n/?GO2S?ZO2S?[!#3n&Y!sS8>V!{0%2Q?[!#3n+?H!#3n'!sD$!#3n1Z!#3n/!sf%S?\!#3n&\Q?Z!#3n+?G!#3n2XQ4fQ>M!#3n&!%ol/?W!#3n8!{_&!{@?Q!$CSJ!#3n6!sS32!$U$'S?!$U1,S?!$eg4?!$eg4?!$eg&?!#LY$?a!#@~535!#@~-?!$eo%S?b!#4<6^!#4<2?]O1S?c!#4<&!$9n$?dO5S?e!$DN;!#qq-!#4643!#46+f!#g6'?gO4S?hQ>5Q!#A4$i!|5$MO4S?j!#a_>GQ>9O1S?kO1S?l!v;+2S?m!#4L@!$9,0?aO2S?!$9,2?OO2Q?!$9,3?!$ftA!v9$!#4L$!$9,/!s^$?p!#4LLd!#4L$!$9''3s3!#4LCb!#4L'!#3q$!s2&:!#8o2!#8S$;FO4S?rQ=ZQ=yO4S?sO4S?t!#4L3O!#4LMnO2S?u!#4L5L!u8&?q!#4L<3!#4L-!$5},<GO1S?vO2S?w!#4L,L!#4L-q!#4L0cO2S?xO2S?y!#4L&w!sS8>V!{@%2Q?y!#4L,d!#4L+c!#4L4x!#4L0!&?U$?z!#4L&zQ?x!#4L,c!#4L2vQ4fQ>L!#4L&!$7d/?u!#4L8!{o&!{@?Q7!&Ls[!sS4!$F,$S?!#nO-?!#nO4?!#nO4?!#nO&?!#nO$@!#nO3!&L:-?!#nJ&@!#nJ6?!#nJ3?{O1S@!#nJ&@!#nJ$@3O5S@!#nJ0!#3K$!{[/!#Zf$!#4H:4!#4H'@5!#}W'@6O4S@7Q=hQ?LO4S@8O4S@9!#AX;!#42-@:!#42?@;!#42/@0O2S@<!#422mO2Q@<!#422@!#n[A@!#n['@=!#42-!s^$@=!#42K@!#n[$@>!#42+4!#42B@1!$F47!#z;-!#8I%lO4S@?O4S@@Q>5Q?UO4S@AQ2;Q!#425m!#42L@;O2S@B!#425K!u8&@>!#42<4!#42,@>!#42+23O1S@CO2S@D!#42,K!#42,@>!#42/@2O2S@EO2S@F!s?&@D!sS8>V!{0%2Q@F!#42+@!#h9+@2!#423@E!#42/!sf%S@G!#42%@GQ@E!#42+@!#h#2@CQ4fQ>K!#42%@C!#42-@!#h#8!{_'!{@?!#[]H!#42H!s;%!&@p$O1O1S@!&Yg-@!#o24@!#o24@K!#4<%@K!#31$L!$^]3!%5n,@!&Y&%S@M!#4<5@I!#4<2@HO1S@N!#4<&N!sb%OO5S@P!#AX5!#@r$!#4<%~!$$t5!#4<'5!#4<+Q!$%#'@RO4S@SO4S@TQ2;Q!#4<$U!#[f=?kO1S@V!v-+2S@W!#4D@X!#4D0LO2S@Y!#4D1@:O2Q@Y!#4D3L!#4DAP!#4D'Z!#4D/LO1Q@Z!#4DLO!#4D$[!#4D+5!#4DCM!#4D'!#3i$!w]09!#8g+!#8K$:jO4S@\O4S@]Q=hQ?sO4S@^!#4D2@:!#4DMXO2S@_!#4D5J!u8&@[!#4D<5!#4D-[!#4D+8GO1S@`O2S@a!#4D,J!#4D-[!#4D0NO2S@bO2S@c!#4D&a!sS8>V!{8%2Q@c!#4D,O!#4D+N!#4D4b!#4D0!sf$S@d!#4D&dQ@b!#4D,N!#4D2`Q4fQ>!'Sa&@`!#4D/_!#4D8!{g&!{@?!#[fH!#4DB9@!#3_-!-184@!-183S@g!#4,&g!~z%h!#hd62!&KB$@i!#Nl-!st$!sZ$j!#4:6e!#4:29@O1S@k!#4:&k!sb%lO5S@m!#4:/!#3C$!s2&7!#J9+!#[U$!#4@:6!#4@+n!$?Q'@oO4S@pO4S@qO4S@r!#AP:!#420s!#42@t!#420hO2S@u!#422WO2Q@u!#423h!#42Am!#42'v!#42/hO1Q@v!#42Ll!#42$w!#42+6!#42Cj!#AP1!#A-$!wC&T!$<'+@Q!$<''@!w+$yO4S@zQ2;Q!#425W!#42MtO2S@{!#425I!u8&@w!#42<6!#42-w!#42+18O1S@|O2S@}!#42,I!#42-w!#420kO2S@~O2SA!$K7&@}!sS8>V!{0%2QA0!#42,l!#42+k!#424~!#420!sf$SA1!#42%A1Q@~!#42,k!#422|Q4fQ>!%m@&@|!#42/{!#428!{_&!{@?!#\&H!#42CW!#3d,A2!#3w3A3!s954!#42%A4!~r$A5!&XK6d!#4&-!sl$!sR$6!#4&5!tE$!#4&0WO1SA7!#4&%A7!sb%8O5SA9!#[p;!s+%!$Nt$!#3v47!#3v'A:O4SA;Q7VQ?gO4SA<Q>5Q@SO4SA=!{{$qO4SA>p!$>Q@GQ>8O1SA?O1SA@O1SAA!vC+2SAB!#4B?AC!#4B/A5O2SAD!#4B2sO2QAD!#4B2A5!#4B@!vA$O4O2SAE!#4B-!s^$AE!#4BKA8O3O3SAF!#4B+7!#4BBA6!#AN+z!#8e,]!#8e,r!#F#+@n!#Ec'AGO4SAHO4SAI!#4B3s!#4BLACO2SAJ!#4B5H!u8&AF!#4B<7!#4B,AF!#4B,JO1SAKO2SAL!#4B,H!#4B,AF!#4B/A7O2SAMO2SA!%;$&AL!sS8>V!{H%2QAN!#4B+A8!#4B'!sD$!#4B0AM!#4B/!sf%SAO!#4B&OQAM!#4B+A7!#4B1AKQ4fQ>!+,e&AK!#4B-AJ!#4B7!{w'!{@?Q!$7mM!#4B<8s!#3t-P!#4/4Q!s95R!#4B&!'#l$AS!#4B3q!#3w,Q!#4=&T!#4=6P!#4=28sO1SAU!#4=&U!sb%VO5SAW!#4=/!#3F$!#4C5^Q>c!#4C58!#4C+X!$QS$@6O4SAYQ=hQ@pO4SAZO4SA[!#A>:!#3z0\!#3z@]!#3z0SO2SA^!#3z1ABO2QA^!#3z3S!#3zAW!#3z'_!#3z/SO1QA_!#3zLV!#3z$`!#3z+8!#3zCT!%/4=!$W6$!#8A$aQ7VQ@?O4SAbQ>5Q@yO4SAcQ2;Q!#3z4AB!#3zM]O2SAd!#3z5G!u8&A`!#3z<8!#3z-`!#3z,2Q!%6o$SAeO2SAf!#4#,G!#4#-`!#4#0UO2SAgO2SAh!#4#&f!sS8>V!{2%2QAh!#4#,V!#4#+U!#4#4g!#4#0!sf$SAi!#4#&iQAg!#4#,U!#4#2eQ4fQ>!'|O&Ae!#4#/d!#4#8!{d&!{E?Q!$8LM!#4#<!sV/8!$LB'SAj!#3p-kO!#4'3l!s95m!#4>&!'Q@$An!#AZ52t!#AZ/l!#4C&o!#4C6k!#4C2AjO1SAp!#4C&p!sb%qO5SAr!#AZ5!#@t$!|%0YQ>}!#4C59!#4C+s!$^:$@RO4SAtO4SAu!|<$ZO4SAv!#[o=!#AG$!$}P+2SAx!#4K@y!#4K0nO2SAz!#4K2\O2QAz!#4K3n!#4KAr!#4K'{!#4K/nO1QA{!#4KLq!#4K$|!#4K+9!#4KCo!#4K'!#3p$!#4Q5uQ>cQ!#8O'\O4SA}Q=hQ!#AD$~!#4H3\!#4HMyO2SB0!#4H5F!u5&A|!#4H<9!#4H-|!#4H/12Q@!%WS%SB1O2SB!%,B,>F!#4M-|!#4M0pO2SB3O2SB4!s?&B2!sS8>V!{<%2QB4!#4M,q!#4M+p!#4M3B3!#4M0!sf$SB5!#4M%B5QB3!#4M,p!#4M1B1Q4fQ>!+HF&B1!#4M-B0!#4M8!{n&!{G?Q!$8^J!#4ME<u!w;%!'0U+1SB!-^\0!s9$8!s959!#4C%B9O2O3SB:!#4C6h!#4C-!sl$!sR$;!#4C5!tE$!#4C/B6O1SB<!#4C%B<!sb%=O5SB>!#A`0u!{s,!#@}$!{y/!$#6$!#4I2!%7R$!#4J$O4SB?Q=8Q@o!s3%@O4SBA!#A^;!#49-B!#NZ@B!#NZ0B:O2SB!#NZ2AxO2QB!#NZ3B:!#49@!u|$O4O2SB!#NZ/!s^$B!#NZLB=O3O3SB!#NZ'!v:$!#4:AB;!#A_1!#A=$!#4:/^Q>}Q!#8F$XQ@xO4SBGO4SBHQ2;Q!#4:5x!#4:LBCO2SBI!#4:5E!u6'B!#NY;!%=>%!#4<&B!#NZ,24O1SBJO2SBK!#42,E!#42,B!#NZ0B<O2SBLO2SBM!#42&K!sS8>V!{'%2QBM!#42+B=!#42'!sD$!#421L!#42/!sf%SBN!#42&NQBL!#42+B<!#422JQ4fQ>!%<:&BJ!#42/I!#427!{_'BB!#[vb!#AYK!%+?&SB!$}B-B!#Nl4B!#Nl4B!#Nl&B!#Nl$B!#Nl4FQ=M!#47/!#Nq&B!#Nq6B!#Nq3BOO1SB!#Nq&B!#Nq$BVO5SBW!#\0;A;!$#;2!#4151!#41-XO4Q>5QAt!%5^$B@!%%Z&!#[}8GQA!';_$BY!v,+2SBZ!#4>@[!#4>0SO2SB\!#4>1BBO2QB\!#4>3!#NvAB!#Nv'B]!#4>/SO1QB]!#4>L!#Nv$B^!#4>,!$S'CB!#Nw+!#3f$!wL&}!#8]+B?Q=ZQAGO4SB_O4SB`!#402B!#NfMB[O2SBa!#405D!u$'B^!#40=!$Rt-B!'M<,2pO1SBbO2SBc!#40,D!#40-^!#400UO2SBdO2SBe!#40&c!sS8>V!z|%2QBe!#40,!#Nc+B!#Nc4Bd!#400!#Nc$Bf!#40&fQBd!#40,!#Nc2BbQ4fQ>!&uf&Bb!#40/a!#40$!%l9&=S!%8[22PO1SBg!}1'!#tW$BhO2SBiO2SBjQ!%8,+!'ju$!%kb&Bk!%kb3RQBi!ut%k!u$-g!&Zu'!u^%2VO2SBl!sX'gO2SBm!+&x'Bl!sP$!&0k%!tA/ZSBn!&18%1PQ!s2&!sH%QBk!uv$!'lh&!sf%!'9-$!sh%!x#'1PO2g02l3SB!+|{$O1O6QBlQ;;Q1P!s3%mf0O!+Su$Q!xI1!uS%!x8&i!&1Q,Bj!t5+!%~S$!|}0h!|}%pQ;A!y$'h!%:^,B!tr%!%:`K!#Xi$!#4|&!#>0$qQ2;QB`!%-K&!#4S'!%-K5!#9Q9!#9,-!#Fr7!s>12!#92,SBr!#9+4s!s95t!#9?&t!y|%u!%7[;!sd$!%7[+!sA0r!sA&BhO4SBv!#8n/!u~%!#4H'7fQB_!%1Y+!#E@4!#8$0w!vS=!%7J1BuO2SBx!#7}2ZO2QBx!#7}3u!#7}Av!#7}'y!#7}/uO1QBy!su$!%7JRzQ;D!#Um$BzQ=ZQA:!&?T$!yL'!sS/=u!#Du+!%7C&@Q!%Jx&!%JTE!%8]&B{!#Rz-!so&5!%8Z+!%6r+B?!#{7,n!#{7&!%J3+WQ!wS+;!wS+V!wS,!%6M'!|J&f0O5g02mT!#8y%UQ1Vg02o5SB|p+028O1g030I!sE-p!'D_&1O5O5!,30+UQ1V!%--+1YQ1<Q!sk+O2!s20!,n:-6V!&iJ&!sV'9!sJ$1X!t&,W!t&/f0!sN&:!sr3!uR$ef0g0320SB}Q1^!&gR+9O2SB~O2SC!sF$G!t8'6!t5,V!u90C0!t^0!u&9!t%$:!t}2X!sn0!tV$f0!uy+;!u,;Q1hp+022!ta/W!sq5Q1hO2SC1!u|;g033bSC2!t[+4l!uN11!tW9SC3fSf0!&m~42;O2SC4!&m~1C4O1SC5!&m~$C6!&m~BC4QC!,&R&C5O!&m~123O4QC!,&U527O2SC7O!&}P,C7O1SC8O2SC9!&n;AC7QC8!tC'8O2O<ftO4QC9!&n;4!y6$C:O!&mb,C!vy%!&n;:AO2SC;!sW0;O1SC<!&n>rQ!&}DA!'0@?35?Q!'/q%;Q1AQ4!$4Q$C=!'050!'2R$!#J_$C>!&jJ'!&{ZCjQ4jf0!s|$SC?Q1Cf0!sm$SC@O2!&{<&Q1PO1SC!&]X$!&]|~!&]|@8!,<V+!{{%CQ1VQ52g035bSCBQC!$+5$2!|R$7>SC!%Ww%Q2R!sS/7iQC1!+Zl$CDO1SCEO2SCFO3SCG!sW31Cg038@SCHQ7O!,33$CI!#CP$CJO2SCKO!+Df$A!|I'AO!+_w$!#IJ%!s9,!x=%8]Q=DO!+e&$!&fE&CLQ2RQ2R!{P&2RO2SCMQCFQCKg039;SCN!t0'!s%/C!t70!s19C!sS&!t%$g039a!tY+:D!&mf$0!+Q<$!sX$!%Z3&CO!ut$V!ta&1VO2QCEQCJg03:hSCP!#33&!t'%2!}s$!tP9X!sj&!,7m%!#L[%SCQQCDQCJQCN!sr$X!sx/g03;M!s}&52!wL%;mQC1QCI!sW;<P!sW,CHg03=0Q1^!w}$!tN$7O!#4d-BQ1[!~U$!w9%VO2OBO<OBO<!#6?5<O2SCR!#6?2RO1SCS!#6?%T!#6?CRQCS!#4z&S!#6?34O4QCT!#6?58O2SCU!#6?/UO1SC!zA$W!#6?BUQC!uZ'CVO2O<fuO4QCW!#6?5:O2SCX!#5f/XO1SCY!#6B=BO2SCZ!sZ0ZO1SC[!#6B~!#6BQ!#5|22!'Z,$C\g03=SSC]!sG&C>!s/%g03>!s^%;!yM+!s1%55O2O3Q6<O3O3!#6bL!#Oi%f0!tI$SC^Q1CQC@QCJO2O!,BW$RQ!#6\~!#6\G4QCG!#Pt%CFQ1A!#6k+[Q4lf0!#@v%Zf1Q2Rf0O6!sG,ZQ4lQ2RO4Q!#@D'[!s9%!#@D&!+$93f!+$9?2=!+$9<_!zj&!-X\G!}s&O!+#s6]!s>92;!+$3>C_f0p+01K!#3+5>O2SC`!#3+2`O1SCa!#3+%b!#3+C`QCa!}g'a!#3+36O4QCb!#3++CX!~w+CYO2SCc!~oCXQCY!t-'Y!~o$wO4QCc!~o6<O2SCd!~;0d!#B0?DO2SCe!sW0eO1SCf!~l~!~lT!#Ap$C\!#AZNC?QC^!#AF&Q!#A?~!#A?R[!#A?%!'nc$CBQC_!#A:&Q!#A5+m!sI,1gO1SCgO2SChO3SCi!sJ31FQ9?O1SCjO2SCk!#@mICLQ2mQ2m!#<>&mO2SClQChQCkQ!#@L^CO!#AR%CMQCgQCjQ!#?bMCQQ1!sZ$!{W&jO2!#=z;?O2SCm!}t3mO1SCn!}t&o!}tDmQCn!t;'n!}t47O4QCo!#=z5;O2SCp!#=z/pO1SCqO2SCr!~1CpQC!'=X&Cq!~1$xO4QCr!~16=O2SCs!}X0sO1SCt!~4>EO2SC!'<S/CuO1SCv!#=z~!#=zbl!#=z$wQ!#=u+\!sB&!xt$!#=UXlO2SCx!zU$^!sn&!#=U~!#=UQi!#=U&hQ!#=U-^!#=U3m!#=U0]Q4lQ2m!#=U-^!s9%!#;d&!-`p/p!'j>$!&79-SCy!#;]$J!|g,C;!|Z/C<!|R&z!|RD;!sS$!u@%<!|R49O4QCz!#;H,s!#;H+tO2SC{!|=CsQCt!t-'t!|=$zO4QC{!|=6!~r$|!{a0|!#;H?GO2SC}!sW0}O1SC~!#;H~!#;HYw!#;HRx!#;H~!#;H[^!#;H&m!#;H&y!#;H5r!sI,1_O1SD0O2SD1O3SD2!sJ31F!+Q/$D3O2SD4!#;HMrQ2r!#;H&rO2SD5QD1QD4!#;HcmQ2mQClQD0QD3!#;HR_QD!&,b$AQD3!#;H4CZ!}_0[!}_%D!#aHDZ!sS$!|W%[!}_4:O4QD!#aH6>O2SD!#aH/D7O1SD8O2SD!#aHBD7QD!#aH&D!#aH${O4QD!#aH6@O2SD!#aH/D:O1SD;!}w>HO2SD<!sZ0<O1SD=!#;3~!#;3bqO2O3SD>!#;3,w!sB&!x_$!#;3XqO2SD?!z@$x!sn&!#;3~!#;3PD!'@3$AQD1Q!#;3-a!#;33r!#;30`Q4lQ2r!#;3-a!s9%!#;&,ap!'gZ$!#j{,D@!#;$$I!|G-e!|G0f!|G&!'xMCCe!sS$!|G%f!|G4<O4QD!'xJ,D:!|:+D;O2SDB!|2C:QD;!|2';!|2$}O4QDB!|26BO2SDC!{V0C!#;$?JO2SDD!sW0DO1SDE!#;$~!#;$XD>!#;$QD?!#;$~!#;$[a!#;$&r!#;$%D@!#;$5w!sI,1aO1SDFO2SDGO3SDH!sJ37?O2SDI!#:xMwQ2w!#:x&wO2SDJQDGQDI!#:xcrQ2rQD5QDFQ7?!#:xRaQ7?!td&7?!#:x5u!}W0v!}W&K!}WDu!sS$!}W%v!}W4=O4QDK!#:x5AO2SDL!#:x/LO1SDMO2SDN!}lCLQD!%SA&DM!}l$~O4QDN!}l6CO2SDO!};0OO1SDP!}o>KO2SDQ!sZ0QO1SDR!#:x~!#:xbv!#:x$S!#:x+D>!#en&?!#:x[vO2SDTQ1CQD!&Wx&!#:x~!#:xQH!#:x&GQ!#:x-d!#:x3w!#:x0cQ4lQ2w!#:x-d!s9%!#:x,bp!+z5%!#:x,U!#:x$H!|G-}!|G0~!|G&V!|GD}!sS$!|G%~!|G4?O4QDV!#:x,O!#:x+PO2SD!#o5BDOQD!&&t&DPO2!'nb$AO4QD!#o86EO2SD!#o8/DX!#:{?!}_$Y!sW0!/Nd$!#:x~!#:xVS!#:xRT!#:x~!#:x[d!#:x&w!#:x&U!#:x44g!sI,1bO1SDZO2SD[O3SD\!sJ31FQ7JO1SD]O2SD^!#;$L4gQ4g!yq&4gO2SD_QD[QD^!#;$cwQ2wQDJQDZQD]!#;$RbQD]!{W']!#;$4D<!}_/D=!}_&`!}_CD<!sS$!s~%=!}_4@O4QD`!#;$5DO2SDa!#;$/aO1SDbO2SD!#n:BDaQDb!tC'b!}t'BO4QD!#n=6FO2SD!#n=/DdO1SDe!}w>NO2SDf!sZ0f!}w~!}wV!#;$14!&xC$Dg!#;$,S!#Nz&]!#;$Z4fO2SDhQ1CQDT!sn&!#;$~!#;$Q\!#;$&[Q!#;$-g!#;$24g!#;$0fQ4lQ4g!#;$-g!s9%!#;$+5Ep!,6e%<tO3SDif0ff!|?-D!|?0E!|?&j!|?DD!sS$!u,%E!|?4!{'$j!#:x,d!#:x+eO2SDk!|&CdQD!+a5&De!|&'DO4QDk!|&6HO2SDl!{N0l!#:x?PO2SDm!sW0m!#:x~!#:x[g!#:xRh!#:x~!#:x[g!#:x%!$Xs$CBQDi!#:x4!$Wb$!sI%!&K5:>!$bJ4DnO1SDoO2SDpO3SDq!su31FQ4eO1SDrO2SDs!#;KL1PQ1!#B>&1PO2QDpQDs!#;Hb!#<I$D_QDoQDr!#;HQDnQD!#e&&Dr!#;H5Q!~/0R!~/&t!~/DQ!sS$!s~%R!~/4CO4QDt!#;H5GO2SDu!#;H/uO1SDvO2SDw!~DCuQD!#Pg&Dv!~D'EO4QDw!~D6IO2SDx!}k0x!~D@QO2SDy!sW0y!#;E~!#;EUT!#;/,g!#;/&r!#;/Tf0Q1CQDh!sc&!#:|~!#:|Qq!#:|&pQ!#:|-j!#:|21P!#:|0!-hg$P!'Oh,!&Sx$;5O2SDzQ!$b-&g03>]SD{Q19f0g03?BSD|Q19g03?gSD}O2SD~O3g03@LSE0!&TG&!&s[&!$bZ/!,x-'E1!t-+Q!t%$QDzQ!s}$f0O2O3Q!so9A!&v_&!&ak$E!,fD'!sl';:!sl%QE!t4$3!sp6Z!$bn'!&_'$!se-f0Q!sY8!u<'!s>+Q!&vJ,!sS55!sS1O!$cm%!se-!sZ-e!tI%!t]%E3!vg$Ae!sE'!'M#&E2O2QBo!s=-CQE2!'nf'E2!,\t,!vn+!uB3eQD}g03CCO6!$lV$!x_&?O3SE4!'3L$raQ!'nl2!sv%E4QD~O3SE5!u}0!+#2U!$\}&=8Q7!,Yf/`O2SE6!s;2gO2SE7!$^W?!sx+!s[+^!%6'&E8!$^r'!sC+iO2SE9!$]l&!s\-bO2SE!to/!+$_%E;!$_EG!sn+_!tL+<!$_O:!t2,!'fk%E=!t0$!,Wp'B?!sv,hO2SE!sZ'@!,Oy,!{j$?!ss-Z!ss&@!$`3&SEAp+01l!$`6+!-p5'2k!$h8;!%=/05!&al4EB!$gI%EBO2O3SECg03D\!$g,%!'c]'5HO!$gC,!&mx2!+=2%3!+->$ED!$gH%!u$'!y|,!u/<O7SEEQ!$fo-ECO2SEFO!$fo1wO2QEF!$fo2EC!$fo@!ta$O4O2SEGO!$fo,!s^$EG!$foVE@QE?!{H%E>!{;@E<!zx5jO2SEH!xw'!z0-cO2SEIQ!y[%!zgD!|r&SEJ!z]D!t0+UO2SEK!s^&L!zj4!|^,nQE:Q!|@'O4SEMp+01m!'8I'Q!x5+l!$gN5!#3d-!$gS$3EH!#3d0EEg03FaSENQ!wA$g03G;SEO!s4%Q!s/~!s/72@Q2@!s8$>Q1>!s/$=!s%$i!yF$!'wUF!w]+:!v}&!+,,+31O2SEQ!#5i038O2SER!#5iQoO2SE!+5@%ET!yr43:O2!x1'!s\,33O2SEU!su6dO2SEV!su&W!#5vO30O2SE!+}A%!z?LeO2SEY!t?&Z!#6';39O2SE!,^4&!#6',32O2SE\!w5-I!ss&]O!$o8+2=!#3~3a!zo'3<!$sl,!-tz$,2ra!$z\&!,5&%!09k$p,3s0ep!&U&$;s!0Ub0p,3s2!sC$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9e!%6g%!%%d%!0r|&OOf2!t{0f1!tx$f0!|f-!/-9$!/-N'f0O3SE^!s;$!/%K'!s;%_!s;$_Q1Nf!wf$`Q1!0Y?&!#8B%aQ!-|;&f0!#Dj&SEb!sN$yf0!/WJC!-'F$!/WM,5O!/WF1SEcO9SEdQ1ig03GUSEef0!';T-Ef!0?<1f4!0>q7O!s$0SEgO2i2h2m'pB012hO2i2i3fc!s5%iO2i2j2F!,bC$jO2i2k2t6!s4$kO2i2l2t!$d%$lO2i2m2t!#G{$mO2i2n2t!#C}$nO2i2o2a7!s4$oO2i2p2a!sl%pO2i2q2a!sl%qO2i2r2a!sl%rO2i2s2a!sl%sO2i2t2a!#5f$tO2i2u2a!$eU$uO2i2v2t!sB%vO2i2w2t!sB%wO2i2x2t!#R$$xp+02iQ!#5x&!#5j~!#5j~7Q!#;s&SEhQ!#38&!~/+7O2SEi!#5]QnO2SEj!s{&k!#5]'!#38+QQE\Q!~r'!#5$8ET!#4e:!#5`$!#;`0R!sH'nQEQQEP!#3t-<!#3t3`!#3t';!#3tFp+039!#3w~!#3wTEg!#=d%h!s-&i!s-&j!s-&k!s-&l!s-&m!s-&n!s-&o!s-&p!s-&q!s-&r!s-&sO!|++!s-$uO!{x+!s-$wp+02h!{d~!{d8!{[eEJQ!#=7%!{J,6O2SEl!{JRmO2SEm!{J&n!{J,R!{J-!zH,!{J:k!{J<]!{J5i!{J-XQEh!{J/;!{J4_!{J+:!{JK8!~O$!{M~!{M~!{Msp+02g!{E~!{E/!{<f<Q!#6n%!{<,5O2SEo!{<RlO2SEp!{<&q!{<,i!{<-!z:,!{<:n!{<<P!{<5l!{<-SQEJ!{</:!{<4^!{<+9!{<K7!~A$!v0$!{?~!{?~!{?i!'ix+!{;~!{2h8Q!#6V%!{2,4O2SEr!{2RkO2SE!+|M%Et!{2,l!{2-!z0,!{2:q!{2<h!{25o!{2-jQE<!{2/9!{24]!{2+8!{2K!{,&+034!{22!xM+!{9~!{9~!{9P!{1~!#H#p!zI+]!#c3'uQ!#6]%QEU!{6IEH!sa&v!{%,o!{%-!z#,!{%:t!{%<J!{%5r!{%-mQE8!{%/8!{%4!/HQ'37!{%K!z|&+033!{%;!{2,!{0~!{0~!{0Ep+02b!z|o!zsw\!zs+wQ!#6F%QE\!zsJ9!sa&x!zs,r!zs-!yq,!zs:v!zs<<!zs5U!zs-pQEu!zs/7!zs4[!zs+6!zsK!zn&+032!zsDp+02m!zv~!zv~!zv<p+02a!znf!zew[!ze+y!#6&&QEQ!zeJ>!sa&z!ze,U!ze-!yc,!ze:x!ze<8!ze5\!ze-sQEw!ze/6!ze4Z!ze+5!zeK!z`&+031!zeHlp+02k!zh~!zh~!zh2p+02`!z`]!zWwZ!zW+{!#5f&QEX!zWJ7!sa&|!zW,\!zW-!yU,!zW:z!zW<u!zW5Q!zW-HQEy!zW/5!zW4Y!zW+4!zWK!zR&+030!zWHkp+02jp+02i!zZ~!zZ~!zZ$p+02_!zRT!zIwY!zI+}!#5J&QES!#MfQfO2SE~!sn%F0!zV,Q!zV-!yT,!zV:|!zV<w!zV5!%c\,E9QE{!zV/4!zV4X!zV+3!zVK!zQ&+02o!zVH!zQ%p+02hp+02g!zY~!zYyp+02^!zQK!zHwX!zH'F1!#5;&QEj!$''@Z!z&,!&eo,!y$-!z&9F0!z&<y!z&5S!z&->QE}!z&/3!z&4W!z&+2!z&K!y}&+02n!z&H!y}-p+02fp+0!z#%!z,~!z,kp+02T!y}B!ytwW!yt+2Q!#4Y%QEm!ytAW!yt,S!yt-!xr,!#4x9Z!yt<{!yt5j!yt-7QF1!yt/2!yt4V!yt+1!ytJ!yo'+02m!ytH!yo4+02d!ytap+02Z!yw~012mp+02S!yo9!yfwV!yf+3Q!$/>%QEp!yfA]!yf,j!yf-!xd,!yf:W!yf<}!yf5m!yf-~QF2!yf/1!yf4U!yf+0!yfK!ya&+02l!yfH!ya4+02c!yfeYp+02X!yixp+02R!ya0!#i2eLQ!$6n%QEs!y=AP!y=,m!y=-!x;,!y=:]!y=;!yu%!y=1p!y=-YQF3!y=/0!y=4T!y='2o!y=K!y8&+02k!y=H!y84+02b!y=eXp+02Wp+02V!y@np+02QQEN!y/g=!$:i&QEH!y/Ah!y/,p!y/-!x,,!y/:P!y/<2!y/5s!y/-VQ!$DZ$!y/&1o!y/4S!y/+n!y/K!y&&+02j!y/H!y&4+02a!y/e!y&%p+02Up!{H$!y2c!$Le%N!xy^;!$Ds&QE9!xyAJ!xy,s!xy-!ww,!xy:h!xy<3!xy5H!xy-!$Kd+!xy%n!xy4R!xy+m!xyK!#T{,!xyH!xt4+02`!xye!xt-p!{:$O!uX5!$B|;!$Bm$!$B^$!$BT$!$BH$!$B8$Ed!s+$!$A-2p+020!$A1E!z&3p+02P!yz$!yq4!$Ng%!w]4!$No7!w]A!#R&-!w]G!wX4+02_!w]e!wX-p!yv$O!uX?!w`G2F!sY,O1!wlG1o!wlNp+02kQ4v!w[&EE!w,A!#O,-!w,G!w$4+02^!w,e!w$-!v9%O!$Z_NF4!$Kk2!sH$O3SF5Q1!0Qx1!s>%6Q!$Kq&!s9%2SF7!wd0PO1O1SF8Q!0I4-k!$Kz'F9Q!1%Z&2k!$K}KEcO9SF:!xW$!un$k!v{+O2SF;!xj6n!xj8SF<O2SF=O2SF>O2SF?O2SF@O2SFAO2SFBO2Q59Q8:QF4O2Q4vQF5QFBfr!s1$6QFAfn!s1$7QF@fv!s1$8QF?p+01c!s4$9QF>f1!s1$:QF=Q6V!/Rg,2I!s3'!uy&l!1#DD0O!1#D30O!1#D4i2y2o!$KW$yp!1%o%o1fZO6!tZ$;QF<Q4v!0Fo+kQ1F!&KI92!$bj0!s+$2!+1Z3!s$1!%|D,!&A3,!t<-2_Q4qO4fbfaO4QF;ep+01_!#:4&!s$M!$\|&QEEO2eO4OBi2z3sf!$r0$zi2{2ST!s2${!s+$Qi2|4FRhi!s4$|!s@1}2B!$rb$}!s>1~2E!$s:$~!s>0302E2pB2130!s>113FRs!s?$1!s?125FRbig!sA$2!s+5O!t4%zOB!s$=!sH%!s+$!,uJ$!,xv$gQ!$dz$<|Q8!,xv5=A!s=%2HQ=B!2bb'FC!s7$DO!$e`&=E!sM$SFD!+k,%FD!sH$G!sY'g03I3!,xsKFE!tV&F!+j~$!,xs&FFQ=K!t#$LO1Q!-8FV8@!+ej&Q=>!+eg%!+^J'xQ!'g6%!+\H4=<Q<U!+ea1;u!'M6&O!#BK;=YQ7f!+]B$!#BK'!+qQ%!+sK$!+fq8jO4!'Ad+;m!+ru-!#BY$TQ=2!#6$%8!#7:'!1']2!$~t$=JO2O1O2!xi5n0112301!+w#$f0O1!sJ-3!yM/OBQ;Uf:O6!s7,!yf-!-#j;!t/:c!t/'!x-7!-l?&!-kV>O7!$ta5!-d_%Q!-ua'!-d`5!&kr<!s58G!sD4GQ2!+~I+FG!#4y>!sI%H!$pt%FHO2O3SFIQ9bg03I!&k4&!,%8-!sv$!$p|+!,dZ-2j!sA,9eQCjQ!-ko$!%x`$SFJO4SF!-ys&!v$'!,%S%3JFSFLQ<{Q19Q2\Q7DO3O1SFMQ9]!&jn9!ul'2!-y]+FN!s1,OO2SFP!,%91FQ!w>=!&Z21FIO2SFR!$rA19OO2QFR!$rA2FI!$rA@F!-yv'FS!$rA-!s^$FSO!,Tu@!s+6b!-fx&Q7_!-fu$!+$w+\Q9L!-fh%Q9!sp18@!-AZ&Q!/H[+`!/,>+!#3%::oQ7f!-f&$!#3%-!/I^+!,q}@9}!#bd%Q7o!/Ig2W!/BF+!#3?&Gf!-fI&!1S>'2F!|f-!#FE$!,'G&FM!&l|%9OQ!-mg'FJO3!-md+O!,'R6FQQ9uQFMQ9NQ9\QFOQ!,'R$F!'a$&9\O2SFT!s4&FO!,'U%FMQ!,'U-FMf0O3SFU!s3$U!,'UUp!-Hj&!wt$\!x:/:o!x:$r!w&$!-Fy19z!,c3&Q!-m4+`!-kc+!x:;;B!x:$n!x:2!-Gb'!x:B:;!x:/jO4Q!-mz+e!-mz-!x:%JQ!-kw']Q!}F3!xT&n!xT+I!#6<-i333KlapB1133!,&o'FM!,&J$!w\%7!0Bv%!s1$!+^0%7DO2SFVO3SFWdSFXQFW!%1L%FV!%1?%6BQFLQ=@!,Tm&!xX$Yf0O2O1SFZ!t0$!y{$Zf1Q7C!/tP&!s]+FY!tH$O1SF[!t]%!&n+$FY!t/2f0!sO+\!s|/0Q1Mg03Jd!s-%LJ!0?@+!%9`,!05mC!-B/9@!%9dA>Q:N!-V<,9O!-cM,!%9^9Q1iQ6EQ1kQ1L!0fT%f!06v%i346__sat!s6$34i35!s6%1!s6$5O3O2SF]!va21M!v8$SF^O1SF_!,/%$F`g03MiSFaQF`!sU'^!#C>%b!#C>&bQF`!#C9'NDSFcQF^O1f0O4!sC$EQFF!w$$Q7Cf1O3SFdQ!2h@+!tF$3SFeO1f!uS$33!#>N&!s2'!s+/!#>f$33!z=,80O3Q!ym<Z!sF$!yS:[!sc%!yC6\!s]/!u2$!vP/_!uy&fQFaQFf!v8,!vT%g!v8'gQFf!v8,eSFh!v8-gQ=HQ=IQFdQFe!%5d?!,re;`!,rIKlQ7o!,rI3SF!,@a%FP!#DG%!,C>[G!#A&212!#AB28qO1SF!'HN-F!'HN3!s$3SFl!#AC&!&;2$Fm!#AC$OG!#A$%!+M%-Fk!#AC/!'}T-F!#AC01FQ8rO1SFn!#AK%Fn!t,%oO4SFp!#AK%F!,Cx-QFL!-z<%;kQ21!#AF$q!#AF6GQ!#A/-rO2SFs!#A/2t!w7=!#A/2mO2SF!'oJ2FPO2QF!'oJ3Fm!#A/Ap!#A/'!'oJ/!s^$Fv!#A/A<TQ!,[V'!,[E-7`!,[E+!zF/!,ZY4!#:[1!&RP-S!#9q$2O2SFw!#:r,!,[-&<[!#:d+!,DAPFq!#?_%FP!#?x,o!#?x,FP!#?x7tQ9uQFqQFOQ9\QFr!#?x&oQ!#?m+r!#?m&qQ!#?m/!yC'Fw!yC&!/-L0!sF+!uy/Up!/p^$O2SFx!s]/!#@SG!,Dc19L!#P>&!#Q4'=:!'jn,`!,D#>!,C]1!#Qj'!x>NVp!/p\$O2SFy!x>-;B!#SO$!,Cl89]Q!|;3!xX&!,Cl:363KgepB1136!#?|+!v}7Tp!/ow$O2!}v+z!#>l$Fa!s^,:!-O]&FxO2Q:8O2SF{O1SF!,Dh&!sO$!sL,y!sL+}!#9&%1000!sv'{!#8x%~!t/,F}O1SG0!#?e%!#8w$cQF{!#8f&~Q:~Q;0f0!/'l5Wp!/#^$!vu$G1Q!/+Q%G2Q!-Q}$G1!-Q}B!sn%Y!|J%2SG3!sq%!&j8&!-u9B27O2SG5!&PO1G5O1SG6!%W|$G7!%W|BG5QG6!|O&G6!%W|21oO4SG8QG7!%X#53O2SG9!%X#-G9O1SG:O2SG;!%X#AG9QG:!tF':O2O<fpO4SG<QG;!%X#55O2SG=O1SG>!%WQ+!s7%?O2SG@!%X0;=O2SGAO1SGB!s`-AO1O2SGC!-UX[!x65X!v2+D!x6%E!xn+G4Q;2f0QG3Q:>QG!-jx528O2SG!0^b2GFO1SG!0^b%G!0^bCGFQG!'a9&G!0^b320O4SGIQG!0^e5!z>%J!x:0JO1SGKO2SGL!x:CJQG!+?H&GK!x:$qO4SGMQGL!x:66O2SGNO1SGO!wX-N!wX%P!x73C`O1SGQ!sP&CaO2SGR!-Xu|Ip!/K4%2Df}!-Xu~!-XuRG3O2f!t:$36!s+3!#Ho%6pB013!#G@'z!#H]%!#6O'!#gJ&!s4%}!#5L-!#5y'6CO3SGS!s7&G0!#6F-Fh!#5q+GSQ:5Q:6QG2Q1kQG1!/'7-GEQ:=f0QGD!{V$DQ!#3I$!~;/G>Q!}k2GBQGC!xG}Hp!/PP%2Cf|!/-f~!/-fNGD!/-f7!#3W$Z!#5O'T!/-u:!~,%!|w/GOQ!|R2GQQGR!#5>UkQG3!-}>$!#kqQ!':f$=!-S</=YQ9LQ;FO4O4QEK!#@o0uQ=8!,I}$!,K9+`!':tDB{Q7fQ<X!#kc2U!':c&!#AWFGTO2!#AH-!,LM/=9!';76F!+2\&!';78!#8+,B~!#7w1B~O1SGU!#7w%!&54CB~QGU!#6W&U!#7w31O4QG!&54,G=!#7g'!#;\$!&54BG=QG!&@]&G?O2O<frO4QG!&51,C7!%m3'C8!%m_4C!%xp+Cn!%mMs:yQ:zf0Q!-qc-o!%\g+!-qc%J!-qc'J!sG$!-qc+Ef~!-qc~!-qcQ!#7^B!#p}8!sP&3!#qi$!#Z/H!sp:3!sp'i373J88!s;$7!#yX0i384Eret!sB$8!su$8i393E!$#<$39!#re'Q!s0,!s+$0i3:4Rfl!ub%:i3;3Rfw!s3$;i3<3Rsp!s3$<i3=3SSP!su$=i3>3GOT!s3$>!#yX$!#yV'1012!#KD%pB0!#tE&{!sL'1!sL?|!sr+1!sL9i3?2WM!tF$?!sRE@2MU!sR$@!sREA2MI!sR$A!sR=!1Tr<a!1Tr3!1Ko-,2!1Pc$!1dXUp!2#s$1p!1y&SOOfb!0J6+G!#5L&1b!#5L-ei3B3H!1'/$3Bi3C4Hpfx!s4$C!wxCi3D3Hpl!sS$D!w#EE4Hpre!sT$E!sTEF3LOC!sS$F!sSEG2WF!sR$G!sRC!s+$}!uP+!sL?~!sLG30!sLH1!sLCi3H3H!%XX$3H!sSEI3FR!{l%I!v<EJ2F!{@%J!{@Sfp!{=0!2I>$!{4$!1r=:Q21!2'D6OOQ22Q2EO1!2#{%!$^M$fq!zJ0!u#$!u,%!$4{$ji3K3!zN'Ki3L3plz!s3$Li3M2!z:&Mi3N6prefi!sO%Ni3O2!{9&Oi3P4jk37!s4$Pi3Q4jk12!s4$Qi3R3jk3!s3$Ri3S3jk!#6:$Si3T4jk4!tZ$3Ti3U4padb!s4$U!3W-<i3V5K_padi3W6K_jk40i3X5K_jk8i3Y!s/$3i3Z!sB$12i3[!s0$37i3\4K_p1i3]8K_!uA%i3^4K_pli3_5K_plzi3`5K_pfxi3a4K_Ftn0112d0101<113V13W13X13Y13Z13[13\13]13^13_13`13af4f!#Eg&0i3b2H!v]%bi3c2LW!s2$ci3d3BIG!s3$!'C&$1i3e2oc!s8$!wh%Yi3f4v4!v<&fi3g3a8v!s3$gi3h5estrp!s5$hi3i2ws!s2$ii3j1K!s1$ji3k2f!sy%ki3l3x3!wt%li3m3x3!t#%mi3n3x29!s3$ni3o3x2!we%oi3p3x2!xB%pi3q3x2!#<|$qi3r3x!$4A$3ri3s3x24!s3$si3t3x2!x[%ti3u3x2!xu%ui3v3x!z6%3vi3w3x1!tC%wi3x3x1!tC%xi3y3x1!tC%yi3z3x1!tC%zi3{3x1!tC%{i3|3x1!tC%|i3}3x1!tC%}i3~3x!z:&~i403x1!um$40i413x1!tP$41i422x!tO$42i432x!tA$43i442x!t@$44i452x!t?$45i462!1/c$4!%c|$do").
Qed.

End FmtFp.
