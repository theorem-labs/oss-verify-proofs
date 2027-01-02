                                                  

(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs D_kit D_libiface L_libA Zlib_iface Zh_needs.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zh_iface () := "C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z8leb_specC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3lebI47Corelib4Init9Datatypes8BoolSpec00K47Corelib7Numbers7BinNums8positive02C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3addI47Corelib4Init5Logic3and00K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega:ZMicromega;ZArithProof03K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr03C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK46Stdlib9micromega=RingMicromega7Formula01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface5mcostK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums1Z01K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4bool00I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4bool01K46Stdlib9micromega=RingMicromega3Op205c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8Zh_iface6ZH_MCAc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8Zh_iface6ZH_MCBc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8Zh_iface9mcost_affK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega5Tauto8GFormula03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec4ZApi6ZH_MAXc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8Zh_iface6ZH_MC1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Definition ZH_DATALEN : Z := 0x5f93c0.
Definition ZH_DATA : Z := 0x5f93e0.
Definition zh_statics (m : mem) (D len : Z) : Prop :=
  rw_cells bsegs m ZH_DATALEN [C8 (wz len)] /\ rw_cells bsegs m ZH_DATA [C8 (wz D)].

Definition ZH_CALLS_MAX : Z := 2 * (2 * (ZH_MAX + ZB_MAX) + 16).

Definition ZH_MCA : Z := 128.
Definition ZH_MCB : Z := 134217728.
Definition ZH_MC1 : Z := ZH_MCA * ZH_MAX + ZH_MCB.
Lemma mcost_aff : forall n, 0 <= n -> 0 <= mcost n <= ZH_MCA * n + ZH_MCB.
Proof.
ltac2:(KReplay.run1 (kr_t_Zh_iface ()) [] "p'0h04__x1h11Hh27__arithh34__ffh48__varmaph55__with62Hnh71bi001bh82b0h91np;2p;1p;3p;4p;7p;8g0000j20Tg000Lj13Tg0011j17Tg001Oj2WTg0021j2:Tg002Mj2@Tg002jR0j3KTg003Nj12Tg0043j24Tg004Pj29Tg004mj2;Tg005Hj2DTg0061j1CTg006Pj3XTg0079j2VTg007ej2UTg008Qj1TTg0091j3PTg009Qj1OTg00:1j2NTg00:Oj1MTg00:mj1LTg00;Xj2?Tg00<;j2JTg00<^j1ITg00=@j3=Tg00=cj3>Tg00>Fj2HTg00>hj2GTg00?Bj2QTg00?nj3FTg00@Hj3RTg00@gj4STg00AYj4ETg00BDj1\Tg00C`j7[Tg00DDj7ZTg00Dhj8YTf0R1#2#2p=<%21#2#2#2p=1g00ELR2f1R3g00EjP1CEp=8P3g00FQR4g00G0R5P5g00GPR6P1g00H0F[p=61?21p=5f2R7P4P5P5P6P3P1FZp=Bf3R8P4P5P5P6P7P3P1GYp=Ag00HPR4/01R9g00HnR:#3#3#3#3#3#<#1#1#7R;,W3103;1:;31@3;3K1@7;g00ISR<P0108;1:;8P<P2P3%2:R8#2R0#1R=#2R>#1#1#1#1#1#7R?%7=R=%78R8f5R@'4%30#<#3#<#1#1#1#7R0'9'4n0100000020000RA,04%7>R>/4@/9?,0A';P3f4RA/0;g00J3RBg00J_RC,D2RD%CC#C,D29X2Dg00K>'V'U%TB3PRD%OBRB1N23RC%M2RE%L2RF1?24RG1J2:R:'8,6F%I5R5%5?RH,8G,6F%5>==2:=>2HRI,8H,6F5BFCA1HF6R6P1P7g00KjRH,G<1Q17=F<HdAR243CSRHb3b4b5X02104?14>3/9?R>,0?';\9^02P1f6R9P@O2b2W1P1O11:;APDPBPCPEPFP2%5;g00LJP:CE,6FP5%5=%58==2:%505>25=2R:,8G,6F18:I,6F5BFCAP6PHb3b4b5X021:;11483/90,4=R=,0410=>';[^02P1P9P3O2b2W1P1O1n200210000001021100011000b8b7%\3R1,04g00M1/43g00NN'9,01';eW6X92o"). Qed.
Lemma mcost_le_MC1 : forall n, 0 < n <= ZH_MAX -> 0 <= mcost n <= ZH_MC1.
Proof.
intros n [Hn1 Hn2]. pose proof (mcost_aff n ltac:(lia)) as [H1 H2].
unfold ZH_MC1, ZH_MCA, ZH_MCB, ZH_MAX in *. split; lia. Qed.
Definition ZH_TD_COST : Z := 1 + (5 * ZH_MC1 + 16) + ZA_END_COST + ZA_DEFLATE_COST * ZH_CALLS_MAX.
Definition ZH_TI_COST : Z := 1 + (ZH_MC1 + 16) + ZA_END_COST + (2 * ZH_MC1 + 64) + ZA_INFLATE_COST * ZH_CALLS_MAX.
Definition ZH_TEST_STACK : Z := 0x1000 + ZA_STACK.

Definition ZH_TI_INFL_RA : Z := 0x852d0.

Section ZhIface.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).

Definition zh_env (Σ : rts RT) (m : mem) (sp : word) (lo : Z) : Prop :=
  ART RT Σ m /\ mem_inv bsegs m /\ stk bsegs m lo (bv_unsigned sp)
  /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + ZH_TEST_STACK <= bv_unsigned sp
  /\ bv_unsigned sp + 16 <= USTACK_TOP /\ bv_unsigned sp mod 16 = 0 /\ bv_unsigned sp <= rt_sp0 RT Σ
  /\ rt_frames RT Σ = [] /\ io_ssp m.

Definition test_deflate_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (C cl D : Z) (d : list Z) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz C -> a1 = wz cl -> tp = wz TP_A ->
  zh_statics m D (zlength d) -> bytes_at bsegs m D (to_bytes d) -> Forall (fun c => 0 <= c < 256) d ->
  1 <= zlength d <= ZH_MAX -> cl = z_bound za (zlength d) -> 0 < D -> in_chunk (rt_live RT Σ) D (zlength d) ->
  bytes_at bsegs m C (to_bytes (zrepeat 0 cl)) -> 0 < C -> In (C, cl) (rt_live RT Σ) ->
  (D + zlength d <= C \/ C + cl <= D) ->
  zh_env Σ m sp lo -> LIB_A m ->
  Z.of_nat (length (rt_live RT Σ)) + 5 <= LIVE_MAX -> ZH_TD_COST <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_test_deflate m)))
    (fun c => exists (Σ' : rts RT) (out : list Z) (v : word),
       test_deflate_pure za d cl = Some out
       /\ ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms
            /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
            /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(C, C + cl)] m m'
            /\ bytes_at bsegs m' C (to_bytes out)) c
       /\ rt_live RT Σ' = rt_live RT Σ /\ rt_frames RT Σ' = [] /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - ZH_TD_COST <= rt_credit RT Σ').

Definition test_inflate_cpsA : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (C cl U D : Z) (d comprc : list Z) (lo : Z),
  fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  a0 = wz C -> a1 = wz cl -> a2 = wz U -> a3 = wz (zlength d) -> tp = wz TP_A ->
  zh_statics m D (zlength d) -> bytes_at bsegs m D (to_bytes d) -> Forall (fun c => 0 <= c < 256) d ->
  1 <= zlength d <= ZH_MAX -> cl = z_bound za (zlength d) -> 0 < D -> in_chunk (rt_live RT Σ) D (zlength d) ->
  bytes_at bsegs m C (to_bytes comprc) -> zlength comprc = cl -> 0 < C -> In (C, cl) (rt_live RT Σ) ->
  bytes_at bsegs m U (to_bytes (zrepeat 0 (zlength d))) -> 0 < U -> In (U, zlength d) (rt_live RT Σ) ->
  (D + zlength d <= C \/ C + cl <= D) -> (D + zlength d <= U \/ U + zlength d <= D) -> (U + zlength d <= C \/ C + cl <= U) ->
  ERR_rep m -> zh_env Σ m sp lo ->
  In [ZA_IINIT_RA; bv_unsigned ra] SITE_TRACES -> In [ZA_UPDW_RA; ZH_TI_INFL_RA; bv_unsigned ra] SITE_TRACES -> bv_unsigned s0 <= bv_unsigned sp ->
  Z.of_nat (length (rt_live RT Σ)) + 3 <= LIVE_MAX -> ZH_TI_COST <= rt_credit RT Σ ->
  cpsE bsegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_test_inflate m)))
    (evw 2 (test_inflate_stderr za d comprc (zlength d) cl))
    (fun c => exists (Σ' : rts RT) (leaked : list (Z * Z)) (v : word),
       ASTA RT Σ' (PMfd F0 fs0) (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms
            /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
            /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) ([(U, U + zlength d)] ++ IO_FP) m m'
            /\ ERR_rep m' /\ (forall so, OUT_rep so m -> OUT_rep so m')) c
       /\ rt_live RT Σ' = leaked ++ rt_live RT Σ /\ leak_ok leaked /\ rt_frames RT Σ' = [] /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - ZH_TI_COST <= rt_credit RT Σ').

End ZhIface.
