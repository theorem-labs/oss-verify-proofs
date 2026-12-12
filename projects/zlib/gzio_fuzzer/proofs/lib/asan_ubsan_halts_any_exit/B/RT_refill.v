(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/B/RT_refill.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 27 of its 210 lines of code are new or changed and 16 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS MState ITree Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import R_cache_defs R_prim_defs R_thread R_m2s R_leaves R_poison R_setshadow R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc R_refill R_refill_ic R_getfrom R_getfrom_A R_popfree R_popfree_B R_popfree_T R_mmapfixed R_prim_lists R_prim_kit R_ensurefa R_ensurefa_B R_getfrom_M R_getfrom_B1 R_getfrom_B2 R_prim_poison RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep RT_malstate RT_freelift RT_geo0 RT_fkit RT_freestate RT_freeA RT_freeC RT_freeA2 RT_refillstmt RT_refillst RT_refillwf RT_rfkit RT_refillart RT_rfbytes RT_refillrun RT_refillslow RT_refillnew RT_refillslowB RT_refillslowM RT_refillslowB2 RT_count RT_sys_stmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RT_refill () := KReplay.lz_vm "#$3'C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1B9RT_refill5RfCps6rc_c31I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z02!sD=8positive03!sKG1!tR>t!sB<6of_natC!uQ19Datatypes6lengthI!u:?0C9!w:e8RT_state4r_fl!sxp2pr!uv<3div!t;fA;R_sizeclass8MaxCount!w}G2!uap5r_mfa!ud=mul!sC=add!t[g;!|L+st7rf_newc!}Lw9rc_budget!vap9layout_ok!s}p3lay!swe2AS8AsanAcct7A_bytes!|:qaw!svp7CREDIT!#3%p8rt_eager!s|g=!zm-mt8!s1%Σ!yjqEAGER_MAX!s}e3Lib5RzCPS3cps!svi6ImageA5bseg!yfliface4ASTA!sxg6!wm$p3R!sui!xd-low7rr_svc1!t$g<!t$+run7rf_post!#5Vv<rc_slow_nums!#?K?1!#7}r6rf_msz!#AG72eq!#AF=6modulo!t_i_prim_defs2rb!}gp4l_SB!#5_pr_muse!#?p=pow!sC=sub!x3xfa!s}g>!|\0M6rm_new!xSs8round_faC!z678eq_ind_rK!w}o5regst!|Pi!#Fa-s!#Ha34Znat5Nat2Z9is_nonnegC4!sK&9micromega9SatDivModCZ_mod!sP&!sW'!yX;>pow_po!t#'!}q84True!}s>:pow!tgJdiv!tg1K!#32:!#Mm2!#KB+:comparison!tc>7!sL%eK!sm;4list01I!u$5:ZM!s1';!s|%!xH$00I!srA0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula04!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE3!sIE2!tbD3Op201K!uqA1!vX<8B!uJ&C!z,@CZ!sT$Checker_sou!w5?bool00K!sFA1!t@A=!t@0C!y}<4fin!#Omtset_reg!s~s@!#J#&_!t/'!#BFu5rfΣ1!#@@s!#<hh!#ED/6rr_geo!#:Jo3l_T!#A?pl_ACEIL!#Dk8or!#\=liface8SEGTOP_!#KKhLayout?K_LOW_SHADOW_!#FLh!t%&@K_HIGH!t&'hi!wBp5l_PR!#FVe!#Q:+7cps_seq!}/w2K1I!z8q!w%$A00!s}p5secst!#d4q3sec!swp8sec_nres!#9]<prod!#=l7!#;h53!#HR76!#HR$!#BiA!#<s6!#Bi:!#=GD5Psatz06!sOK2!tl<3nat!sEC1!u2N1!#C5E8!w5I5!td<6option02!#Va{vc1_r!#[^g!#]Q,AS!#9Lp9rtA_allo!#Q+g!#R-1!#[e%2I4ELinuxProcessSemantics?!s<25S!~v$Model!#:mq4ARTM!tVK>Riscv!sE+=machine!vP%!#LT3!#NQ&x!u%g!xY,5nretA!w\uB7rr_eff1!t{i4Exec3evt!yVv8rr_!s/$!#<hoast_!t~j6D!#YW$asegs_wx!szn;!sz%be!}Qj;RT_freeliftBfl_ASTA_mat_stable!#?nx2!#PhD!#|m<7div_mod!#;x73no!#}3<=mod_pos_bou!#<D=!#Xv-2!#Y^7!#Zw$!|8j9LiaTuning9zify_done!#;\M3!#=?J!#UH>3Pol!#TT-!#ik53!#<lE7!xFE5!sIE7!tV>N!#@P7!tV35!#7175False!#BpE!vO&5!sOK7!taF3!#?6}2!#?6i1B?!#8a02!#8b%2!t&w9!#7l%B2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Lemma artm_eager : forall Σ Σ' mo, lay Σ' = lay Σ -> sec Σ' = sec Σ -> rt_eager Σ <= rt_eager Σ' -> ARTM_A Σ mo -> ARTM_A Σ' mo.
Proof.
  intros Σ Σ' mo E1 E2 HE (A1 & A2 & A3 & A4 & A5). unfold ARTM_A, rt_maps, artm_sys, confined0 in *. rewrite E1, E2.
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [lia | exact A5].
Qed.

Section RfCps.
Variables (Σ : rtsA) (PMc : Model -> Prop) (m : mem) (c lo : Z) (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
          (F : bvmap 5 word) (fc : bv 32) (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis HW0 : rt_wf0 Σ.
Hypothesis HA : ARTc Σ m.
Hypothesis Hc : 1 <= c <= 30.
Hypothesis Hca : ca Σ c = [].
Hypothesis HROOM : refill_room Σ c.
Hypothesis HPR : pot_room Σ.
Hypothesis MI : mem_inv bsegs m.
Hypothesis ST : stk bsegs m lo (bv_unsigned sp).
Hypothesis HLO : l_ACEIL (lay Σ) <= lo.
Hypothesis HLO2 : lo + 0x400 <= bv_unsigned sp.
Hypothesis HSP : bv_unsigned sp <= 2 ^ 47.
Hypothesis FC : fixed_commit_node.
#[local] Notation usp := (bv_unsigned sp).
#[local] Notation L := (lay Σ).
#[local] Notation T := (l_T (lay Σ)).
#[local] Notation SB := (l_SB (lay Σ)).
#[local] Notation r := (pr Σ c).
#[local] Notation S := (ClassSize c).
#[local] Notation au := (ClassSize c * Z.of_nat (length (r_st (pr Σ c)))).
#[local] Notation mu := (r_muser (pr Σ c)).
#[local] Notation nf := (Z.of_nat (length (r_fl (pr Σ c)))).
#[local] Notation n := (MaxCount c / 2).
#[local] Notation msz := (rf_msz (pr Σ c) c).
#[local] Notation newc := (rf_newc (pr Σ c) c).
#[local] Notation new := (round_fa (4 * (Z.of_nat (length (r_fl (pr Σ c))) + rf_newc (pr Σ c) c))).
#[local] Notation entry := (refill_entry_st ra sp gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                             (l_T (lay Σ)) c m).
#[local] Notation post := (rf_post Σ c lo ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m).
#[local] Notation svc1 := (rr_svc1 Σ m c lo ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc).
#[local] Notation svc2 := (rr_svc2 Σ m c lo ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc).

Lemma rc_c31 : 1 <= c <= 31.
Proof using Hc.
  clear - Hc. lia.
Qed.

Definition rfΣ1 : rtsA := set_reg Σ c (mkReg (r_muser (pr Σ c) + rf_msz (pr Σ c) c) (r_mfa (pr Σ c)) (r_st (pr Σ c)) (r_fl (pr Σ c))).

Definition K1 (ms' : machine_state) : Prop := exists ms0, svc1 ms0 /\ ms' = nretA ms0 (rr_eff1 Σ c).
Definition K2 (ms' : machine_state) : Prop := exists ms0, svc2 ms0 /\ ms' = nretA ms0 (rr_eff2 Σ c).

Lemma rc_budget : layout_ok (lay Σ) /\ A_bytes (aw Σ) <= CREDIT0 /\ A_bytes (aw Σ) + rt_eager (refillΣ Σ c) <= EAGER_MAX.
Proof using HW0 Hc Hca HROOM HPR.
  pose proof rc_c31 as Hc31.
  pose proof HW0 as (HL & HR & _ & HS & _).
  assert (W : rt_wf0 (refillΣ Σ c)) by (eapply refill_wf0; eassumption).
  pose proof (rt_wf0_eager Σ HW0) as E0.
  pose proof (rt_wf0_eager (refillΣ Σ c) W) as E1.
  pose proof (rt_eager_nonneg Σ HR HS) as N0.
  replace (aw (refillΣ Σ c)) with (aw Σ) in E1 by reflexivity.
  assert (M0 : 0 <= MCOST_PRIM * Z.of_nat (length (live Σ))) by (unfold MCOST_PRIM; lia).
  assert (M1 : 0 <= MCOST_PRIM * Z.of_nat (length (live (refillΣ Σ c)))) by (unfold MCOST_PRIM; lia).
  unfold EAGER_MAX, CREDIT0 in *.
  split; [exact HL|]. split; lia.
Qed.

Lemma rc_slow_nums : nf < n -> 0 < msz /\ msz mod 4096 = 0 /\ (rb SB c + mu) mod 4096 = 0 /\ SB <= rb SB c + mu
  /\ rb SB c + mu + msz <= SB + 2 ^ 37 /\ rt_eager (refillΣ Σ c) = rt_eager Σ + msz + (rf_mfa r c - r_mfa r)
  /\ r_mfa r <= rf_mfa r c /\ r_mfa r mod 4096 = 0 /\ 0 <= r_mfa r.
Proof using HW0 Hc HROOM.
  pose proof rc_c31 as Hc31.
  intros Hslow. pose proof (rr_slow_nums Σ c HW0 Hc HROOM Hslow) as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9 & N10 & N11).
  pose proof (rn_regwf Σ c HW0 Hc31) as HWc. pose proof (rf_mfa_facts r c HWc) as (A1 & _).
  pose proof (rr_geo Σ HW0) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G12 & _).
  destruct (rf_slow r c Hc31 HWc Hslow) as (E1 & _).
  pose proof (rt_eager_refill Σ c Hc31) as ER. rewrite E1 in ER. cbn [r_muser r_mfa] in ER.
  unfold rb. split; [lia|]. split; [clear - N2; lia|]. split; [clear - G12 N9; lia|]. split; [clear - N7 Hc31; lia|].
  split; [clear - N3 Hc31; lia|]. split; [clear - ER; lia|]. split; [exact A1|]. split; [clear - N11; lia | clear - N10; lia].
Qed.

Lemma rc_fast : n <= nf -> cps bsegs (ASTA RTA Σ PMc (eq entry)) (ASTA RTA (refillΣ Σ c) PMc post).
Proof using FDO MST HW0 HA Hc Hca HROOM MI ST HLO HLO2 HSP.
  pose proof rc_c31 as Hc31.
  intros Hfast.
  assert (W1 : forall ms, eq entry ms -> evt bsegs post ms)
    by (intros ms <-; exact (rr_fast Σ m c lo ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc HW0 HA Hc Hca HROOM MI ST HLO HLO2 HSP
                               t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 Hfast)).
  eapply (cps_conseq bsegs); [exact (ast_evt bsegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) _ _ _ (fl_ASTA_mat_stable Σ PMc MST) W1)
                             | intros cf Hcf; exact Hcf |].
  intros cf Hcf. unfold ASTA. cbn [rt_allow ARTM RTA]. eapply AST_conseq; [exact Hcf | intros ms X; exact X |].
  intros mo (HM & HP). split; [|exact HP]. apply (artm_eager Σ); [reflexivity | reflexivity | | exact HM].
  rewrite (rt_eager_refill Σ c Hc31). destruct (rf_fast r c Hfast) as (E1 & _). rewrite E1. cbn [r_muser r_mfa]. lia.
Qed.

Lemma rc_front : nf < n -> cps bsegs (ASTA RTA Σ PMc (eq entry)) (ASTA RTA Σ PMc svc1).
Proof using MST HW0 HA Hc Hca HROOM MI ST HLO HLO2 HSP.
  intros Hslow.
  assert (W1 : forall ms, eq entry ms -> evt bsegs svc1 ms)
    by (intros ms <-; exact (rr_slowA Σ m c lo ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc HW0 HA Hc Hca HROOM MI ST HLO HLO2 HSP Hslow
                               t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6)).
  exact (ast_evt bsegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) _ _ _ (fl_ASTA_mat_stable Σ PMc MST) W1).
Qed.

Lemma rc_svc1_regs : forall ms, svc1 ms -> ms_svc_pending ms = Some (Z_to_bv 64 222)
  /\ areg ms 10 = Z_to_bv 64 (rb SB c + mu) /\ areg ms 11 = Z_to_bv 64 msz /\ areg ms 12 = Z_to_bv 64 3 /\ areg ms 13 = Z_to_bv 64 50
  /\ areg ms 15 = Z_to_bv 64 0 /\ K1 (nretA ms (mkEffect (Z_to_bv 64 (rb SB c + mu)) [] [(Z_to_bv 64 (rb SB c + mu), Z_to_bv 64 msz)])).
Proof.
  intros ms H. pose proof H as (t0' & t1' & t2' & a6' & t3' & t4' & t5' & t6' & m1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & -> & _).
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  exists (MSsvc (rmap_regs (Z_to_bv 64 pfa_retB1) (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (usp - 32)) - 128)) - 64))
                          gp (Z_to_bv 64 tpA) t0' t1' t2' a6' (rb SB c + mu) msz (Z_to_bv 64 str_regiondata) (Z_to_bv 64 (ClassSize c))
                          (Z_to_bv 64 INST) (Z_to_bv 64 1152921504606846976) (Z_to_bv 64 1500)
                          (Z_to_bv 64 16140901064495857663) s10 s11 t3' t4' t5' t6') F
                (Z_to_bv 64 mmap_ecall_pc) (Z_to_bv 64 222) fc None m1 (seg_rom bsegs)).
  split; [exact H | reflexivity].
Qed.

Lemma rc_svc2_regs : forall ms, svc2 ms -> ms_svc_pending ms = Some (Z_to_bv 64 222)
  /\ areg ms 10 = Z_to_bv 64 (fa SB c + r_mfa r) /\ areg ms 11 = Z_to_bv 64 (new - r_mfa r) /\ areg ms 12 = Z_to_bv 64 3
  /\ areg ms 13 = Z_to_bv 64 50 /\ areg ms 15 = Z_to_bv 64 0
  /\ K2 (nretA ms (mkEffect (Z_to_bv 64 (fa SB c + r_mfa r)) [] [(Z_to_bv 64 (fa SB c + r_mfa r), Z_to_bv 64 (new - r_mfa r))])).
Proof.
  intros ms H. pose proof H as (t0' & t1' & t2' & a6' & t3' & t4' & t5' & t6' & m2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & -> & _).
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  exists (MSsvc (rmap_regs (Z_to_bv 64 efs_retB) (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (usp - 32)) - 128 - 64)) - 48))
                          gp (Z_to_bv 64 tpA) t0' t1' t2' a6' (fa SB c + r_mfa r) (new - r_mfa r)
                          (Z_to_bv 64 str_freearray) (Z_to_bv 64 S) (Z_to_bv 64 INST) (Z_to_bv 64 1152921504606846976) (Z_to_bv 64 1500)
                          (Z_to_bv 64 16140901064495857663) s10 s11 t3' t4' t5' t6') F
                (Z_to_bv 64 mmap_ecall_pc) (Z_to_bv 64 222) fc None m2 (seg_rom bsegs)).
  split; [exact H | reflexivity].
Qed.

Lemma rc_slow1 : nf < n -> 4 * (nf + newc) <= r_mfa r ->
  cps bsegs (ASTA RTA Σ PMc svc1) (ASTA RTA (refillΣ Σ c) PMc post).
Proof using FDO MST HW0 HA Hc Hca HROOM HPR MI ST HLO HLO2 HSP FC.
  intros Hslow Hno. pose proof rc_budget as (B1 & B2 & B3). pose proof (rc_slow_nums Hslow) as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
  assert (EMF : rf_mfa r c = r_mfa r) by (unfold rf_mfa; rewrite (proj2 (Z.ltb_ge _ _) Hno); reflexivity).
  eapply (cps_seq bsegs).
  - apply (FC Σ (refillΣ Σ c) PMc svc1 K1 (rb SB c + mu) msz FDO MST eq_refl eq_refl eq_refl eq_refl); try assumption.
    + rewrite N6, EMF. clear. lia.
    + exact rc_svc1_regs.
  - assert (W1 : forall ms, K1 ms -> evt bsegs post ms)
      by (intros ms (ms0 & H & ->); exact (rr_slowB1 Σ m c lo ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc HW0 HA Hc Hca HROOM MI ST
                                             HLO HLO2 HSP Hslow Hno ms0 H)).
    exact (ast_evt bsegs SEGTOP_A asegs_wx asegs_below (rtA_allow (refillΣ Σ c)) _ _ _ (fl_ASTA_mat_stable (refillΣ Σ c) PMc MST) W1).
Qed.

Lemma rc_slow2 : nf < n -> r_mfa r < 4 * (nf + newc) ->
  cps bsegs (ASTA RTA Σ PMc svc1) (ASTA RTA (refillΣ Σ c) PMc post).
Proof using FDO MST HW0 HA Hc Hca HROOM HPR MI ST HLO HLO2 HSP FC.
  ltac2:(KReplay.run1z (kr_t_RT_refill ()) [] "#%?rp%1p%2p%3p%4p%5p'2p'3g0000g001KS1!s-$fS11g002BS12g002`S13O1p,1cO2S14Q1!s2$Q!sC$3ES15Q!s%,3O1O1S16!s,%7O1S18O2S19O!sT$jS1:g004Fg004fg005FS1;g005dg0076p,2Σ!t8'<O1S1=O2S1>O1S1?g008FS1@g008cS1A!sN$1!tV%:<S1B!tM+CO2S1DO2Q!t<$:aS1EQ!su%Fg00<4S1GQ12Q1BQ!s[-HO1g00<QS1IQ!t;$<nQ1<!t[%O2O2S1J!u;$>FQ!vF$?dg00A;S1K!u+$!sk%LQ10Q!v]$BLg00CbS1M!sE-Ng00E!sr$OQ11Q1IQ!s9$FGS1Pg00G]!uw0QO1S1R!tC$I8S1SO2S1TO2S1UO2!t6$LQ1Ug00JOg00K_S1Vg00M2S1Wg00NDS1X!su&3PMcg00OSS1Y!t0'mp,1cp,2lop,2rap,2spp,2gpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fcOES1ZO4S1[Q1WQ1XQ1Q!tW+Pm!u^+!tPw2fcp,1mODS1\O4S1]O3S1^f!vO&!vX$OQ1TQ!s:%OQ1Tg00RFf:O1!sC$:g00SgS1_g00TE!xs+S1`O2S1a!xm%U\S1bQ!z{$V6S1cQ1`!yj-!s%;HO1S1dO1S1eO1S1fO1!s$/S1gO1S1hO2S1iQ1_O3S1j!ta$bQ1;Q1cQ1Ig00VVg00WiQ!z80k!ts'lg00Y;S1m!{Y&nO2S1oQ!s|%p!s|&q!zf%Q1kQ1oO2S1r!s7'IQ1oQ1`O2!s1$kg00ZPS1sQ1C!uU$5!u=$5!u@&tO1S1uO1S1vO1S1wO2S1xO2S1yO2S1z!u1-R!su$IQ1P!u&&!t2$S1{g00ZmS1|g00[J!w2-}Q1F!},%~O3S20!tn'FQ1}O2S21!v61F!uW%22!uW%23!sS$_!sk$S24O2S25O2S26O2S27O2S28O2S29O2S2:O2S2;!|b&aQ2;!y0&!s1%0Q1jQ2:!s:&!s1%0Q1qQ29!s:&!s1%0Q1rQ28!s:&!s1%0Q1zQ27!s:&!s1%0Q20Q26!s:%!s1&0Q21Q25!s:&!s1%0Q23Q24!s:&3Q24g00\a!|H-3HW0p,2Hcp,5HROOMf[fZO7!v7-}g00^;Q1JO1S2<O3S2=!vf&2<Q!xC36O1S2>O1S2?O1S2@O2S2AO2S2B!sZ$:Q1FQ2<O2S2C!wB0!sq0uO1S2DO2S2EO2S2F!wU&G!wU$J!sf&HO2S2IO2S2JO2S2K!wA%2=Q2K!ue&!s1%0Q2BQ2J!s:&!s1%0Q2CQ2I!s:&!s1%0Q2GQ2H!s:&GQ2Hg00_TS2L!tq$|!z72IQ1mg00`!{I%n!{T&Fg00aG!|C$Q1=O4S2MO1Q1EQ2MO1O2O!sT+!zU%2N!t&$bQ1;f0Q1{O3i201zpB0120g00bYQ1>O1!zE'?O2g00c>S2O!zk%fBO!zb+!zx$P!s4&2!t+$QpB1000S2Rg00coS2S!w$$wO2S2T!wS$_Q1CO2S2U!sl'wO2!s?'xO2!sf'V!s/'W!sN'!s\$Xg00dWS2Yg00e3S2Z!t,%f1O3pB0000i212Ha!uE$1S2[Q2XQ2Y!si'!t-+pB1!sF$\Q!to&2Q!#>N/!#<M'2]!#5;'2^O2Q!u,+!s4$!u,&!y\$2^O2S2_!u8,`!s/%!tP&!tx%2^!tx,!tr%!to0!se,!to%Q2OQ!#5Z%!u9'oO2Q!w:+1p!sV-!t:$!uD$!{j%a!t{-@!t{+2A!tp,b!s/'c!ts1@!ts3S2d!tv1A!vg3e!tI'!|R$f!tI-D!tI,!|i$g!tC'h!s/'i!tL1D!tL5j!tL1!sn$k!tO1lQ2OQ2<!sC&m!sQ'<O2Q2k!s4'FO2S2n!vP/S2o!w'$`!w'0`!w'0i!w'1g00eWQ!#CN+C!s^,!s:&O2Q2X!s:'D!sd1f4g00fHS2pg00fbS2qg00gHQ!{H&!yy$eS2rO1S2sQ2hf7Q!s3%tQ2bf;!s3$Q2`f>!s=&uQ2V!~0$!s%&g00giS2vg00hIS2wO1g00i5S2xQ!s3'US2yQ1;Q!s+$g00j3S2zQ1;f4O2S2{f2g00jQS2|Q1;O1O4f1Q!sF%3O2S2}O4S2~g00joS30!sI$g00kMS31g00l1S32!s;'l\S33g00m;S34Q34g00m[S35g00n;S36!tM%nfS37!s1%oIS38!s1&lS39!uI$3O2S3:Q!s?$!s+'!s@%!}\&2S3!s9+5!s9+<O3S3=!s>'HO2S3>O3O3!si';Q!s6%g010OS3?!s>':Q3<O3O4g0116S3@O7g011VQ!uM&Q35O2S3Ag0128f0f2Q2pg012jS3Bg013JS3!y#$bQ!s6%jf0f2O2Q3CO3dg014!wt%_f1O3O4S3Di224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!|%$5i264__x2!s4$6i274__x3!s4$7i284__x4!s4$8!y:/!#;J&|Q1If0!#@p$f1f2O2f3!#9$%f1!s1,!u7$O3!|x$5!s+$6!s+$7!s+$8f0Q1F!|P$n!#:L+O4i297__arith!u0$9i2:7__sat43!s7$:i2;!s7&1!s7$;i2<!s7%38!s7$<i2=!s7&6!s7$=i2>!s7&2!s7$>i2?!s7&!s{%?i2@!s7&4!s7$@i2A!s7&5!s7$A!sp'B!s=&7!s7$B!t@'C!s=&9!s7$Ci2D!ts&0!s7$D!ty'E!s=&!tW%E!uI'F!s=&!tL%Fi2G4cstr!s4$G!w?&2NQ1{O3eQ1Pg0155!#AR'Q2MO3O1g016M!s;/fmO4O6!w}'Pg017nS3EO1!sn$S3FeQ3FQ2p!sE$IQ1l!#IIE!s%X2>!#Ip0!s$OS3GO2S3H!|+%1;g019HQ!#Iw'3IQ3H!}E$:[!#Of&HW0!#F]%:Q1_g01<3!#J\/3JO2S3K!#C]/3J!#7q%_O3S3!#R7%Q1I!s?'S3Mg01=D!so1NO2S3O!sS&3NQ2_O2S3P!sd'!vlk5!s%:!sA>!s%%7O1!s$wQ!uo%QQ10g01>YS3R!uw$M!ui4g!sY'S3SO1O2Q11g01?3S3TQ3JO2O2S3UQ10Q!sh'g01@I!sN'AdS3V!sN+W!sN2C@!wS1X!#<@%IQ3X!wBL5!s2:BQ!u#$!u2&YO1!s$F2S3Z!t|+[!y+'VQ3XO2S3\!s7'XQ1kO2S3]!y{,1y!z<%3ZO2S3^!zX01k!#K7,eO1S3!y{$`O2S3a!zn&b!t#$Z!w^&!{~$dO2S3eO2S3fO2S3gO2S3!{-$iO2S3jO2S3!tT$lO2S3mO2S3n!|C%3KQ3n!#J{$!s1&0Q3LQ3m!s:&!s1%0Q3OQ3l!s:&!s1%0Q3PQ3k!s:&!s1%0Q3QQ3j!s:&!s1%0Q3UQ3i!s:&!s1%0Q3WQ3h!s:&!s1%0Q3[Q3g!s:&!s1%0Q3\Q3f!s:&!s1%0Q3]Q3e!s:&!s1%0Q3^Q3d!s:&!s1%0Q3bQ3c!s:&bQ3cg01DSS3oQ1VQ!#ZY'3E!#ZY&1EgS3pO4S3qQ1]p,2FC!z-$!sI+Q1ZQ3p!#VB$p,3FDOp,3MST!#=t$G>S3rQ1KQ3E!#Cd$pQ2xg01HUS3sO1g01IjS3t!sE-1;g01K;S3u!sZ3LQ!#<s$O2O1S3vQ1M!sH+!#O]${!s+$1Q1{f0O!#=p$0!#=N%2vQ2wO1Q!#CS%!#CH$!#B{%!zj$wf1Q!#C>'S3xQ!#C$%Q31!#@O+3Q34!s%$5Q36Q!#B3+:Q3;O3S3yg01M1S3zQ3yO4Q3@O7Q3AQ3!#;A$!#;6$!#<\$!#?B$5!#?d$!#?B&1!#>r$!|T${Q3{O2!#>x-f0Q1`!#>f,!su%9Q1P!u}$fbO6!v#4IQ1Nf0O2Q1S!v/'S3|g01MXS3}!sL$RQ3|p+01VQ1~f}O6!s^+Q1~!s_&Q!sQ&}!s}/!s+${Q1|f0!#S$&3~!t80f0Q2<fq!sy0!sZ&Q2<!#ZG$40O2S41!t7'1;!s%2g01N4S42Q2wg01NTS43g01O@S44!sD%OiS45!s1%PRS46Q46g01Q1S47O1O1S48O2S49Q!sV$Q!sQ$Q46Q!sD$2S4:!s9'7O2S4;O3S4<O3g01QPS4=O2!yO'O3!yQ3!s+%{f2!y\&6O2S4>!#Ij$!ys-5O2S4?f3!ys,O4!yr'g01R<S4@!yw9!z6@!#I='!#kI&O2S4Ag01R`S4B!sF&2]O2S4C!zH&g01SGS4DQ34O1Q!tDX!{T+!s/%=Q37!v[$CQ4AO3!#JB$zQ3>!{b'!t;'!s|J=!sf2O8O8!|NG!#I+$!#H|$i2H4__x!s@%Hi2I4__x!sH%IQ!yu4Q1:f5f4!#;|&f!zf%If2f3O2Q1|f5f6!#l{$!sK-2Q1If3f4!s=$5!#Q[0!#Ia:!s+$H!s+$I!#Im$2<Q1S!~00Q1Nfkf1O!#I9$9i2J2B!ud%J!s+%!~I/p+01[p+01Wp+01Rp+01Np+01Jp+01Fp+01Bg01SiOGQ!#8&$3qg01UJQ3Tg01VZS4E!sr$g01X1S4F!#m<~!#m<14Gg01YLS4H!#As$ZBS4I!#9l$f0O3!#9M$f0O1O2i2K2mo!x+$KS4JO4S4KQ1]g01[TS4LQ3pf0!u:$\[S4MQ4LQ4!#F6$!#o\~!#o\/f0OFS4NQ1bQ4Lf2g01]5S4Of0g01^G!#KQ'O2S4PO2S4QO3O2i2L3ms!#ZC$Lg01_bS4RQ1VQ4Gf2O3f0!u=&!s~+4Q!s_%!uR~!uR71OF!tO&5Q4Of1Q4PO2O3Q!t{+6!t{$!t`~!t`33!t`+8Q4Of4!t`'2!xh$4Of5!s8$!s3$!ts'0O3i2M2ms!w6$Mg01a1!u#~!u#0!#kz+A!#l#%3Hca!#l,&p,2MIp,2STp,3HLOp,4HLO2p,3HSPp+01jp+01if5f1OSf9f0O6i2N2H!yP%Ni2O1H!s1$Of1f0O2n20010!s#$12!s/&!sQ%!z%%!sL%i2P1x!sQ112P!sQ1!|Z$!|l%!vg,1O3!#5<,Mg01bMS4SQ1V!#3\$caS4Tg01e5S4UQ!#3g%Q3pQ4JQ!~S$fLS4V!#Dh'!#DV$O3f0O:i2Q2W!#Ws$Q!#4_%4K!#y>31goS4WO4!#E`&Q3E!sD+Q4GQ4WQ1IQ3IQ1FO2Q40!#Ef1Q!#Ea$1Q!#E,+Q3sO1Q3t!s;-1;Q3u!s6-!#E@$!s6'!#B?2f0Q40O2Q1R!#EH'!sJ&~!sJ&41!#Ed,!sB%2<!sB+Q3~!#F%11!#F/8~!#EhOy!#=1%3<!#`;%S4XQ3zQ4X!#EnM!s+$!#<F%!tk0!#Pq%{Q1|!#;q$O2S4YQ4Y!#F00!#^&42<!#FB04!#FB&}fpO6Q1R!#EX$!#;,0V!#;2+!v;:!#H},!#@fW;Q4BQ3:!#@ENg01iFS4Z!t`$_O2S4[!sk$!w<%!#J/$!#@U'!#I{N:!}[%!#p0&|!#b=$!#mL/!#J/,FQ2<fiO!sv%9Q!#sr&O2Q24Q2R!s[%Q2fQ2iQ2jQ2lQ2mQ!#l$$40!#l$-!{'$!#l$+c!sE'S4\O2S4]!#l601iiS4^!sJ'g01jJS4_!#T_&h!#TA$4`O1S4a!s<&4!#d]$G!sE$@!t,,bO2Q4\!#dU%!t'%jcS4!tO&!}\$qg01kJO2S4d!v5'hO2eS4eO3Q10Q4]Q1:Q4\!s=$!t]$l0S4fg01lLS4g!t:,heQ4hQ4^!#oU&Q!u&+2E!u&&iO1!s9'<!u#&2EQ1@!#p0'4jO2Q2F!u#,Q4c!sC%Q4dQ2g!tb&2nQ1:Q2F!s[$O2Q4fQ4g!sk,keQ4kQ4^!$$V'4lQ!vI+1F!vI0!sI+mO2Q22!tH,S4nQ4!$%A%Q4eO3S4o!tJ$Q!tJ$2!v-&S4p!tM&!sp+qeS4rQ4qf0Q2YQ2Xf=!#Q-$i2R1!#xQ$RQ2XQ2k!z$$RQ2uQ2h!~a1!s%-!#N]&mfS4sQ!#NX&nRS4t!s1%o;!s-&\!#m{&4u!#NJ,!s%/8O1S4vO1S4wO1S4xO1S4yO1S4zO2S4{O3S4|!#O30yO2S4}!s:'t!s+$!t++vO2S4~O3S50!sH'9!sQ4:O3S51Q4;!#L2$O3O3Q!u?'!tu-z!u0$52!s?'!tV2xO2!s71wO2S53!s:&50Q49!t-/3Q4<Q4=O2S54!#tl$!#Px@!#Pb,8O2f4!#P_+f2Q4>O4S55!#Q2'!#Q$$!sS$7O2S56!#Q,-!#5z:!s=9g020:S57!#6UT!#5s%hO2S58Q3?Q4[!#5h&6S59!#P+I>Q!#sh&g020^S5:!vm$8!#Rb&dO2S5;O3!#6p1!#RFA!s=:!u]Vg021AS5<!uh-CO2S5=g021dS5>Q1uO1O3S5?!uz2!uwI4C!uw+Q!ur&?!ur'6O2S5@O3!#vw%!urIg022BS5A!x?V[Q3z!#;n,!x#A:Q4BQ58!te'7S5B!w\[!yBK!#W4&3>O3!vT48Q4AO3Q3:!y=N!t=A<!x?0S5C!sua;!su0!uiJ:!tR2DO8!s$,!#CkR!s+$!#Jp$Ii2S4__x!s@%Si2T4__x!sH%TQ!#8X;`g022fS5E!#:@%5F!#:r$f4!#:q'f8O2f!#:d,Q4iQ!sV'!sS&6!#<h'!#5B$!sS-!#mF%_f2O2S5GQ1:f!#;-'5HQ!t>'Q1|f8f7O2!tE,9O2S5I!ss1!t<'_O3S5JQ!s%$!#Zm1!s+;!#[,C!s+$S!s+$Tf0Q4mQ4jQ4b!#d%$Q2FQ22Q4\f6f9f;f<fvp+01HO>!#[C&U!#{U$1!x#%Ui2V!s7&!#M<$Vi2W2z!#~_$W!#BA&\!u@$ei2X2H!#}3$Xi2Y2H!#~B$Yi2Z2H!#}b$Zi2[2H!#HM$[i2\2H!y1%\i2]2H!tB%]i2^2H!t=%^!s+$N!s+$Oi2_6!tZ$!#~$$_i2`!tj&!#~$$`!tp%!u/'a!sC&!t0%a!#M6&!$Cd$kQ1Gp,1c!#r?,fO1S5KO2S5LO2O2Q3GO2S5M!s[$!#rp'!#_+$O2S5N!#FE%_O!$'E$0!#G+'ftO3S5OQ2R!$5z%!s|%P!$5z+5K!#H8'5L!$7E'5!$<:&5R!$5w/5K!$5w35S!$5w/5LO2S5T!y;-1S5U!t_$kQ3`O2S5V!#H1&k!#HJ'!s?%!$<]&3aO2S5X!z,/S5Y!u8&3_O2S5Z!u8,3_!u8+!sm%[!sY'\!s/']!u;03_!u;5^!sH&5W!u01_!u0$IQ5M!w2&!$7S/5!$7S0cQ!sE&S5!u8$b!u8/Q4^!sE'!#Ff+5`!#Ff/!se+cO2Q5a!#H00!sC$Q!#Ih&5bQ1:Q5a!~X&!#F]%!sg+deQ5dQ4^!w<'!#I^+3`!~K&e!#I^'1k!tT&3`Q1@!wo,fO2!wR$!tT/!sC$Q4dQ5[!tX'XQ1:Q3a!s[$!tX+!sk+geQ5gQ4lQ4nQ4oQ4pQ!#HF0<!#HF$!#HA+!wI$12Rf=!$9g$5\f3!sR&B!sR4T!sR&C!sR&Q!#7?;1!#Ht%!#FV,|!#G-3}O!#F+'!s/'4~!sL49O3Q51!#GQ6!#GA+{!s\353O!sy59Q4:!sn-!#G-A!#F],!#G3-9O2f5!#G3,3Q!#Fl^Q!#EnUQ!#Ei2tO2!#BrQ!#EfmQ!#Ea$5=Q5>Q1e!#EQ$h!#EQXA!uZ4hQ5;O3Q4C!uRN!#C~~!#C~$8!s+34A!u#&3!v-2fO!zx$S5iO3!#H}%!#9U$jO3!#De:!#H0$!#Dek!#IG$!#Cn4!u{;!#E++!#Ccl!#C[$!#CS$i2b4__x9!s4$!#5h$!s%:!#CS05If3!#5t,5e!#CL27!#6V'!}[$6!sS/!#C0-!#>G$If9Q1Gf5Q!#>4,!#CG0:!#D92!t4$8Q1_O3!tA,_O3!#CKy!s+$b!#CQ$5fQ5!#8]$aQ1FQ22p,1cQ5af9f<f>f?fHp+01MO?!wZ$!#A^$!$@w$=!s+$W!s+$@!s+$!sJ%!#CK&5!$4?$e!s;$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$!#By/!s+$>!s}-!t1%!$BY%!s+$!$BN%Q3Ifa!$+a'!#B=%1Q1kQ5N!#h`'!#As$5PQ5RQ5SQ5UQ5VQ5YQ5ZQ5]Q5^Q5_f1!$L~$5kQ5\f5!#:$&p-!#iF,!#9q%3!#8G,4!#SA$3C!s-&l!sQ$!$9hH!$9B?2Q4:O3!#Zk%Q!$'J0S5l!#9K1!$1n$}!#8}D!#RwF<!~1K!#T&VZ!v?'3!u[$3zQ3;!t>&g024US5m!se7f5O6!#P[Nz!#6L53:Q5iO3Q!#5{$<O3S5n!#5b'!#47Ni2c4__p!$MY$c!y905GQ!$Cx+3O!$M&$!$&R$f2!#3&+2Q1Gf3!#3&/4O2S5o!$&eGcf0Q19Q1F!#K8$kf}p+01jO!#M6$9!|3-?!|WG!|Q13HQ!|Q&IQ5N!#rt%y!#rX+TQ2WQ2[Q2\!|_02aQ2cQ2dQ2eQ5kQ2bQ2sQ5QQ2tQ2V!vA01;Q!z~/~!#oZ`>Q3z!#;b/2?O1!#;&'!{%Z!zB:6O6!#XJDz!{J'8O2!#[{'!#>?N5n!#q5&>!#B[$3!{5-:!#>F0v!#>F$!{+X!#<=,c!wg311f3Q2AO2Q10f5!z{&8!zk$!y0&o!$2u$!#Fj$!{8%x!#r>/!#:8B!{'$4!#VE$!{-'vp+01kO7!{--B!zn-!{4I!to%1I!{0$!#|/$!{%&e!{P&g0259OGQ4LQ4W!#~Z$!$0C,!$2c~!$2c0f0OFS5pQ!$0C%Q!$0>$26Z!$0>-5qO2S5rO3!}9&!$+@&1\!$02/!sm+4Q!sS%!uA~!uA7!$0235q!$02,1\!$02%!t`~!t`3!$023!t`&!$02,5q!$02-1\f0!#Ys%Mg0286!$0+~!$0+~!~?%!$/$$!$/yO!$/tF!|@'!vQ'!$/t1Q!$/o&Q4TQ!$/e$1QO1Q4WQ4H!zR$I!$/3$!$;&2!t0$KQ1\Q4V!$/4'!$0&-!~=$QO6O6O6i2d4_H1!tk%di2e3G1!sh%e!u@+1!uf8Oi2f3_H!#JE$f!sS'1!sS<g3_H!#5{$g!t$Eh3_H!#6V$h!sSEi3_H!wp%i!tUEj3_H!#7d$j!t$Ek3_H!#8?$k!t$El3_H!{[%l!sSEm3_H!w-%m!tUEn3_H!#AZ$n!sSEo3_!$7v%o!sSEp2_!#Oh$p!sR?!#fb$q3HF!#8o$qi2r2E!#g/$ri2s3NW!vq%si2t3NW!vQ%t!|?BOi2u3NW!vQ%u!tzEv3NW!vQ%v!sSEw3NW!vQ%w!uPEx2N!{,%xi2y2N!zd%y!u5Ez2N!zc%z!sRE{2N!zb%{!u3E|2N!vn%|!sRE}2N!w5%}!sRE~2N!w4%~!sRD302N!w3$30!sRE12N!w2$31!w2C!sX$Ji322B!t+%2!vXD332B!t+%3!sR?!x8$345Hgrow!sU$4i355Hsl!s5&5i364Hc3!zu$36o").
Qed.

Theorem refill_core : cps bsegs (ASTA RTA Σ PMc (eq entry)) (ASTA RTA (refillΣ Σ c) PMc post).
Proof using FDO MST HW0 HA Hc Hca HROOM HPR MI ST HLO HLO2 HSP FC.
  destruct (Z_lt_ge_dec nf n) as [Hslow|Hfast]; [|apply rc_fast; lia].
  eapply (cps_seq bsegs); [exact (rc_front Hslow)|].
  destruct (Z_lt_ge_dec (r_mfa r) (4 * (nf + newc))) as [Hgrow|Hno]; [exact (rc_slow2 Hslow Hgrow) | exact (rc_slow1 Hslow ltac:(lia))].
Qed.

End RfCps.

Theorem refill_ok : fixed_commit_node -> refill_stmt.
Proof.
  intros FC Σ PMc ra sp gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c lo
    FDO MST Hc Hca HPR HA MI ST HLO HLO2 HSP.
  pose proof (ART_wf Σ m HA) as HW. pose proof (proj1 (rt_wf_split Σ) HW) as (HW0 & HRC).
  pose proof (carved_room Σ c HW ltac:(lia) Hca) as HROOM.
  pose proof (ART_c Σ m HA) as HAc.
  eapply (cps_conseq bsegs); [exact (refill_core Σ PMc m c lo ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6
                                       FDO MST HW0 HAc Hc Hca HROOM HPR MI ST HLO HLO2 HSP FC) | intros cf Hcf; exact Hcf |].
  intros cf Hcf. unfold ASTA in *. eapply AST_conseq; [exact Hcf | | intros mo X; exact X].
  intros ms (m' & RET & AC & MI' & WM' & ST' & MW).
  exists m'. split; [exact RET|].
  split; [apply c_ART; [apply (proj2 (rt_wf_split (refillΣ Σ c))); split;
                          [exact (refill_wf0 Σ c ltac:(lia) HW0 Hca HROOM HPR) | exact (refill_count Σ c ltac:(lia) HW0 HRC)] | exact AC]|].
  split; [exact MI'|]. split; [exact WM'|]. split; [exact ST'|].

  pose proof (geo_of_wf0 Σ HW0) as HG. pose proof (rr_sp Σ lo sp HLO HLO2) as Hsp. assert (Hc31 : 1 <= c <= 31) by lia.
  intros a Ha. apply MW.
  refine (kv_client Σ (W_R (l_T (lay Σ)) (l_SB (lay Σ)) c (ClassSize c * Z.of_nat (length (r_st (pr Σ c)))) (bv_unsigned sp)) [] [] []
           (bv_unsigned sp) HG (rz_img Σ c _ HG Hc31 Hsp) (rz_grant Σ c _ HG Hc31 Hsp) (rz_slot Σ c _ HG Hc31 Hsp)
           (rz_shad_app Σ c _ HG Hc31 Hsp) (rz_secmap Σ c _ HG Hc31 Hsp) (rz_stack Σ c _ HG Hc31 Hsp) _ (live Σ) _ _ Ha).
  - apply Forall_forall. intros x _. exact I.
  - intros p n Hin. pose proof HW0 as (_ & _ & (_ & _ & V3 & _) & _). destruct (V3 p n Hin) as [(c' & i' & Hc' & Hn & Ep)|(s & Hs & Hq & Hn & Ep)].
    + left. exists c', i'. split; [exact Hc'|]. split; [exact Hn|]. split; [exact Ep|]. intros [].
    + right. destruct (In_nth_error _ _ Hs) as (k & Hk). exists k, s. split; [exact Hk|]. split; [exact Hq|]. split; [exact Hn|].
      split; [exact Ep | intros []].
Qed.
