(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/RT_refill.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 26 of its 216 lines of code are new or changed and 223 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS MState ITree Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_defs D_kit R_sizeclass R_cache_defs R_prim_defs
  R_thread R_m2s R_leaves R_poison R_setshadow R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc
  R_refill R_refill_ic R_getfrom R_getfrom_A R_popfree R_popfree_B R_popfree_T R_mmapfixed R_prim_lists R_prim_kit
  R_ensurefa R_ensurefa_B R_getfrom_M R_getfrom_B1 R_getfrom_B2 R_prim_poison
  RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep RT_malstate RT_freelift RT_geo0 RT_fkit RT_freestate RT_freeA RT_freeC
  RT_freeA2 RT_refillstmt RT_refillst RT_refillwf RT_rfkit RT_refillart RT_rfbytes RT_refillrun RT_refillslow RT_refillnew
  RT_refillslowB RT_refillslowM RT_refillslowB2 RT_count RT_sys_stmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RT_refill () := KReplay.lz_vm "#$-WC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1A9RT_refill5RfCps6rc_c31I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z02!sD=8positive03!sKG1!tR>t!sB<6of_natC!uQ19Datatypes6lengthI!u:?0C9!w4_8RT_state4r_fl!srj2pr!uj<3div!t5a;R_sizeclass8MaxCount!wkG2!uUj5r_mfa!uX=mul!sC=add!uuc!|-'st7rf_newc!}$q9rc_budget!vOj9layout_ok!swj3lay!sq_2AS8AsanAcct7A_bytes!{bkaw!spj7CREDIT!~?k8rt_eager!sva=!z=-mt8!s1%Σ!y@kEAGER_MAX!sw_3Lib5RzCPS3cps!spc6ImageA5aseg!y<fiface4ASTA!sra6!wO$p3R!soc!x@-low7rr_svc1!sza<!sz+run7rf_post!#4Tp<rc_slow_nums!#=}?1!#6ol6rf_msz!#?s72eq!#?r=6modulo!tYc_prim_defs2rb!}'j4l_SB!#4cjr_muse!#>>=pow!sC=sub!wsrfa!swa>!|+0M6rm_new!x5m8round_faC!yj78eq_ind_rK!wei5regst!{xc!#Dc-s!#F]34Znat5Nat2Z9is_nonnegC4!sK&9micromega9SatDivModCZ_mod!sP&!sW'!y:;>pow_po!t#'!}A84True!}C>:pow!tgJdiv!tg1K!~Z;!#Ki2!#I>+:comparison!tc>7!sL%eK!sm;4list01I!u$5:ZM!s1';!s|%!xB$00I!srA0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula04!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE3!sIE2!tbD3Op201K!uqA1!vX<8B!uJ&C!z,@CZ!sT$Checker_sou!w5?bool00K!sFA1!t@A=!t@0C!y}<4fin!#N%nset_reg!sxm@!#H_&_!t%'!#AVo5rfΣ1!#?Vm!#<8b!#DB/6rr_geo!#9~i3l_T!#@Ojl_ACEIL!#Ci8or!#Ygfiface8SEGTOP_!#I}bLayout?K_LOW_SHADOW_!#E>b!s{&@K_HIGH!s|'hi!w&j5l_PR!#EH_!#OH+7cps_seq!|Kq2K1I!yfk!vi$A00!swj5secst!#a-k3sec!sqj8sec_nres!#8O<prod!#<^7!#:Z53!#G876!#G8$!#A[A!#;e6!#A[:!#<9D5Psatz06!sOK2!tl<3nat!sEC1!u2N1!#B#E8!w5I5!td<6option02!#Touvc1_r!#YNa!#[5,AS!#8Vj9rtA_allo!#ORa!#PN1!#YU%2I4ELinuxProcessSemantics?!s<25S!~R$Model!#9qk4ARTM!tPK>Riscv!sE+=machine!vD%!#K$3!#L}&x!t{a!xA,5nretA!wJoB7rr_eff1!toc4Exec3evt!y8p8rr_!s/$!#;fiast_!trd6D!#WS$asegs_wx!sth;!st%be!|sd;RT_freeliftBfl_ASTA_mat_stable!#>Zr2!#N^D!#x_<7div_mod!#:|73no!#x}<=mod_pos_bou!#;H=!#Vl-2!#WT7!#Xm$!{fd9LiaTuning9zify_done!#:ZM3!#<=J!#S8>3Pol!#RD-!#f}53!#;jE7!x@E5!sIE7!tV>N!#?N7!tV35!#6M75False!#AnE!vO&5!sOK7!taF3!#>4w2!#>4c1A?!#7}02!#7~%2!s|q9!#76%B2".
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
Hypothesis MI : mem_inv asegs m.
Hypothesis ST : stk asegs m lo (bv_unsigned sp).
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

Lemma rc_fast : n <= nf -> cps asegs (ASTA RTA Σ PMc (eq entry)) (ASTA RTA (refillΣ Σ c) PMc post).
Proof using FDO MST HW0 HA Hc Hca HROOM MI ST HLO HLO2 HSP.
  pose proof rc_c31 as Hc31.
  intros Hfast.
  assert (W1 : forall ms, eq entry ms -> evt asegs post ms)
    by (intros ms <-; exact (rr_fast Σ m c lo ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc HW0 HA Hc Hca HROOM MI ST HLO HLO2 HSP
                               t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 Hfast)).
  eapply (cps_conseq asegs); [exact (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) _ _ _ (fl_ASTA_mat_stable Σ PMc MST) W1)
                             | intros cf Hcf; exact Hcf |].
  intros cf Hcf. unfold ASTA. cbn [rt_allow ARTM RTA]. eapply AST_conseq; [exact Hcf | intros ms X; exact X |].
  intros mo (HM & HP). split; [|exact HP]. apply (artm_eager Σ); [reflexivity | reflexivity | | exact HM].
  rewrite (rt_eager_refill Σ c Hc31). destruct (rf_fast r c Hfast) as (E1 & _). rewrite E1. cbn [r_muser r_mfa]. lia.
Qed.

Lemma rc_front : nf < n -> cps asegs (ASTA RTA Σ PMc (eq entry)) (ASTA RTA Σ PMc svc1).
Proof using MST HW0 HA Hc Hca HROOM MI ST HLO HLO2 HSP.
  intros Hslow.
  assert (W1 : forall ms, eq entry ms -> evt asegs svc1 ms)
    by (intros ms <-; exact (rr_slowA Σ m c lo ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc HW0 HA Hc Hca HROOM MI ST HLO HLO2 HSP Hslow
                               t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6)).
  exact (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) _ _ _ (fl_ASTA_mat_stable Σ PMc MST) W1).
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
                (Z_to_bv 64 mmap_ecall_pc) (Z_to_bv 64 222) fc None m1 (seg_rom asegs)).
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
                (Z_to_bv 64 mmap_ecall_pc) (Z_to_bv 64 222) fc None m2 (seg_rom asegs)).
  split; [exact H | reflexivity].
Qed.

Lemma rc_slow1 : nf < n -> 4 * (nf + newc) <= r_mfa r ->
  cps asegs (ASTA RTA Σ PMc svc1) (ASTA RTA (refillΣ Σ c) PMc post).
Proof using FDO MST HW0 HA Hc Hca HROOM HPR MI ST HLO HLO2 HSP FC.
  intros Hslow Hno. pose proof rc_budget as (B1 & B2 & B3). pose proof (rc_slow_nums Hslow) as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
  assert (EMF : rf_mfa r c = r_mfa r) by (unfold rf_mfa; rewrite (proj2 (Z.ltb_ge _ _) Hno); reflexivity).
  eapply (cps_seq asegs).
  - apply (FC Σ (refillΣ Σ c) PMc svc1 K1 (rb SB c + mu) msz FDO MST eq_refl eq_refl eq_refl eq_refl); try assumption.
    + rewrite N6, EMF. clear. lia.
    + exact rc_svc1_regs.
  - assert (W1 : forall ms, K1 ms -> evt asegs post ms)
      by (intros ms (ms0 & H & ->); exact (rr_slowB1 Σ m c lo ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc HW0 HA Hc Hca HROOM MI ST
                                             HLO HLO2 HSP Hslow Hno ms0 H)).
    exact (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow (refillΣ Σ c)) _ _ _ (fl_ASTA_mat_stable (refillΣ Σ c) PMc MST) W1).
Qed.

Lemma rc_slow2 : nf < n -> r_mfa r < 4 * (nf + newc) ->
  cps asegs (ASTA RTA Σ PMc svc1) (ASTA RTA (refillΣ Σ c) PMc post).
Proof using FDO MST HW0 HA Hc Hca HROOM HPR MI ST HLO HLO2 HSP FC.
  ltac2:(KReplay.run1z (kr_t_RT_refill ()) [] "#%?tp%1p%2p%3p%4p%5p'2p'3g0000g001ES1!s-$`S11g002<S12g002ZS13O1p,1cO2S14Q1!s2$Q!sC$3?S15Q!s%,3O1O1S16!s,%7O1S18O2S19O!sT$dS1:g004@g004`g005@S1;g005^g006jp,2Σ!t8'<O1S1=O2S1>O1S1?g0084S1@g008QS1A!sN$1!tV%9dS1B!tM+CO2S1DO2Q!t<$:IS1EQ!su%Fg00;VS1GQ12Q1BQ!s[-HO1g00<3S1IQ!t;$<PQ1<!t[%O2O2S1J!u;$=bQ!vF$?:g00@KS1K!u+$!sk%LQ10Q!v]$AVg00BfS1M!sE-Ng00D0O2S1OQ11Q1IQ!s9$E?S1Pg00FO!uw0QO1S1R!tC$GdS1SO2S1TO2S1UO2!t6$LQ1Ug00I5g00J?S1Vg00KLS1Wg00LXS1X!su&3PMcg00MaS1Y!t0'mp,1cp,2lop,2rap,2spp,2gpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fcOES1ZO4S1[Q1WQ1XQ1Q!tW+O5!u^+!tPw2fcp,1mODS1\O4S1]O3S1^f!vO&!vX$OQ1TQ!s:%OQ1Tg00PHf:O1!sC$:g00QcS1_g00RA!xs+S1`O2S1a!xm%SRS1bQ!z{$SlS1cQ1`!yj-!s%;HO1S1dO1S1eO1S1fO1!s$/S1gO1S1hO2S1iQ1_O3S1j!ta$bQ1;Q1cQ1Ig00TLg00UYQ!z80k!ts'lg00VeS1m!{Y&nO2S1oQ!s|%p!s|&q!zf%Q1kQ1oO2S1r!s7'IQ1oQ1`O2!s1$kg00X4S1sQ1C!uU$5!u=$5!u@&tO1S1uO1S1vO1S1wO2S1xO2S1yO2S1z!u1-R!su$IQ1P!u&&!t2$S1{g00XQS1|g00Xn!w2-}Q1F!},%~O3S20!tn'FQ1}O2S21!v61F!uW%22!uW%23!sS$_!sk$S24O2S25O2S26O2S27O2S28O2S29O2S2:O2S2;!|b&aQ2;!y0&!s1%0Q1jQ2:!s:&!s1%0Q1qQ29!s:&!s1%0Q1rQ28!s:&!s1%0Q1zQ27!s:&!s1%0Q20Q26!s:%!s1&0Q21Q25!s:&!s1%0Q23Q24!s:&3Q24g00Z?!|H-3HW0p,2Hcp,5HROOMf[fZO7!v7-}g00[SQ1JO1S2<O3S2=!vf&2<Q!xC36O1S2>O1S2?O1S2@O2S2AO2S2B!sZ$:Q1FQ2<O2S2C!wB0!sq0uO1S2DO2S2EO2S2F!wU&G!wU$J!sf&HO2S2IO2S2JO2S2K!wA%2=Q2K!ue&!s1%0Q2BQ2J!s:&!s1%0Q2CQ2I!s:&!s1%0Q2GQ2H!s:&GQ2Hg00\fS2L!tq$|!z72IQ1mg00]D!s1$n!{T&Fg00^S!|C$Q1=O4S2MO1Q1EQ2MO1O2!{w&n!zU'2N!t&$bQ1;f0Q1{O3i201zpB0120g00__Q1>O1!zE'?O2g00`DS2O!zk%fBO!zb+!zx$P!s4&2!t+$QpB1000S2Rg00a5S2S!w$$wO2S2T!wS$_Q1CO2S2U!sl'wO2!s?'xO2!sf'V!s/'W!sN'!s\$Xg00a]S2Yg00b9S2Z!t,%f1O3pB0000i212Ha!uE$1S2[Q2XQ2Y!si'!t-+pB1!sF$\Q2OQ!#3l%!sK'oO2Q!uL+1p!sY-000Q!uG&2Q!#>~/!#<}'2]!#5k'2^O2Q!u]+!s4$!u]&!z4$2^O2S2_!uh,`!t0'!u$$!uP%2^!uP,!uJ%!uG0!se,!uG%!uD$`!uD0`!uD0i!uD8!|B%a!t{-@!t{+2A!tp,b!s/'c!ts1@!ts3S2d!tv1A!w?3e!tI'!}&$f!tI-D!tI,!}A$g!tC'h!s/'i!tL1D!tL5j!tL1!sn$k!tO1lg00b]Q!#Bm+C!vR,!s:&O2Q2X!s:'D!vX3OQ2<!t%&m!t7'<O2Q2k!s4'FO2S2n!s\/S2of3g00cNS2pg00chS2qg00dNQ!{H&!yI$eS2rO1Q2hf6Q!s0%bf:!s0&`f>!s0$S2sQ2V!~&$!s%&g00doS2tg00eOS2uO1g00f;S2vQ!s3'[S2wQ1;Q!s+$g00g9S2xQ1;f4O2S2yf2g00gWS2zQ1;O1O4f1Q!sF%3O2S2{O4S2|g00h5S2}!sI$g00hSS2~g00i7S30!s;'ibS31g00jAS32Q32g00jaS33g00kAS34!tM%klS35!s1%lOS36!s1%m2S37!uI$3O2S38Q!s?$!s+'!s@%!|~&2S39!s9'5!s9+:O3S3!sQ+HO2S3<O3O3!si'9Q!s6%g00mUS3=!s>'8Q3:O3O4g00n<S3>O7g00n\Q!uM&Q3!t^$?g00o>f0f2Q2pg0100S3@g010PS3AO2Q1bQ!s6$10f0f2O2Q3AO3dg011\!t^$_f1O3O4S3Bi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!{K$5i264__x2!s4$6i274__x3!s4$7i284__x4!s4$8!y:/!#;D&|Q1If0!#@j$f1f2O2f3!#8z%f1!s1,!u7$O3!|B$5!s+$6!s+$7!s+$8f0Q1FQ1`Q1n!#:F+O4i297__arith!u0$9i2:7__sat43!s7$:i2;!s7&0!s7$;i2<!s7%37!s7$<i2=!s7&5!s7$=i2>!s7&2!s7$>i2?!s7&!s{%?i2@!s7&4!s7$@!s_'A!s=&6!s7$A!t/'B!s=&8!s7$Bi2C!s7&9!s7$C!th'D!ty&1!s7$Di2E!s7&!tW%E!uI'F!s=&!tL%Fi2G4cstr!s4$G!w?&2NQ1{O3eQ1Pg012;!#AL'Q2MO3O1g013M!s;/fmO4O6!w}'Pg014hS3CO1!sn$S3DeQ3DQ2p!sE$IQ1l!#ICE!s%X2>!#Ij0!s$OS3EO2S3F!|+%1;g016<Q!#Iq'3GQ3FO3g017I!#O`&HW0!#FW%:Q1_g018[!#JV/3!~5$I!#CW/3H!#;@%_O3S3JQ!#J8'!s?&S3Kg019f!so1LO2S3M!sS&3LQ2_O2S3N!sd'!vlk5!s%:!sA>!s%%7O1!s$wQ!uo%OQ10g01;5S3P!uw$K!ui4g!sY'S3QO1O2Q11g01;OS3RQ3HO2O2S3SQ10Q!sh'g01<_!sN'>4S3T!sN+U!sN2?J!wS1V!#<s%IQ3V!wBL5!s2:BQ!u#$!u2&WO1!s$F2S3X!t|+Y!y+'TQ3VO2S3Z!s7'VQ1kO2S3[!y{,1y!z<%3XO2S3\!zX01k!#K1,eO1S3]O2S3^O2S3_!zn&`!t#$X!w^&aO2S3bO2S3!|0$dO2S3eO2S3fO2S3gO2S3!{8$iO2S3jO2S3!t^$l!|C%3IQ3l!#Ju$!s1&0Q3JQ3k!s:&!s1%0Q3MQ3j!s:&!s1%0Q3NQ3i!s:&!s1%0Q3OQ3h!s:&!s1%0Q3SQ3g!s:&!s1%0Q3UQ3f!s:&!s1%0Q3YQ3e!s:&!s1%0Q3ZQ3d!s:&!s1%0Q3[Q3c!s:&!s1%0Q3\Q3b!s:&!s1%0Q3`Q3a!s:&`Q3ag01@WS3mQ1VQ!#ZS'3C!#ZS&1AeS3nO4S3oQ1]p,2FC!z-$!sI+Q1ZQ3n!#V<$p,3FDOp,3MST!#=t$C6S3pQ1KQ3C!#D?$pQ2vg01DGS3qO1g01EVS3r!sE-1;g01FaS3s!sZ3H1!#<s$O2O1S3tQ1M!sH+!#OW${!s+$1Q1{f0O!#=p$0!#=N%2tQ2uO1Q!#CS%!#CH$!#B{%!zj$uf1Q!#C>'S3vQ!#C$%Q2~!#@O+1Q32!s%$3Q34Q!#B3+8Q39O3S3wg01HQS3xQ3wO4Q3>O7Q3?Q3BpB212!#;6$!#<\$!#?B$5!#?d$!#?B&1!#>r$!|T$yQ3yO2!#>x-f0Q1`!#>f,!su%9Q1P!u}$fbO6!v#4IQ1Nf0O2Q1S!v/'S3zg01I8S3!sL%RQ3zp+01VQ1~f}O6!s^+Q1~!s_&Q!sQ&}!s}/!s+${Q1|f0!#Rz&3|!t80f0Q2<fq!sy0!sZ&Q2<!#ZA$3}O2S3!t7+1;!s%2g01ITS40Q2ug01J4S41g01J`S42!sD%KIS43!s1%L2S44Q44g01LQS45O1O1S46O2S47Q!sV$Q!sQ$Q44Q!sD$2S48!s9'5O2S49O3S4:O3g01M0S4;O2!yO'O3!yQ3!s+%yf2!y\&!t6$<!#Ij$!ys-!s~$=f3!ys,O4!yr'g01M\S4>!yw8!z6A!#I='!#kC&O2S4?g01N@S4@!sF&2]O2S4A!zH&g01NgS4BQ32O1Q!tDX!{T+!s/%;Q35!v[$AQ4?O3!#JB$xQ3<!{b'!t;'!s|J;!sf2O8O8!|NG!#I+$!#H|$i2H4__x!s@%Hi2I4__x!sH%IQ!yu4Q1:f5f4!#;|&f!zf%If2f3O2Q1|f5f6!#lu$!sK-2Q1If3f4!s=$5!#R60!#Ia:!s+$H!s+$I!#Im$2<Q1S!~00Q1Nfkf1O!#Gw$9i2J2B!ud%J!s+%!~I/p+01[p+01Wp+01Rp+01Np+01Jp+01Fp+01Bg01OIOGQ!#8&$3og01PdQ3Rg01QnS4C!sr$g01S?S4D!#m6~!#m614Eg01TTS4F!#As$UJS4G!#9l$f0O3!#9M$f0O1O2i2K2mo!x+$KS4HO4S4IQ1]g01VVS4JQ3nf0!u:$W]S4KQ4JQ4!#F6$!#oV~!#oV/f0OFS4LQ1bQ4Jf2g01X7S4Mf0g01YC!#KQ'O2S4NO2S4OO3O2i2L3ms!#Ye$Lg01ZXS4PQ1VQ4Ef2O3f0!u=&!s~+4Q!s_%!uR~!uR71OF!tO&5Q4Mf1Q4NO2O3Q!t{+6!t{$!t`~!t`33!t`+8Q4Mf4!t`'2L!xk$Mf5!s8$!s3$!ts'0O3i2M2ms!w6$Mg01[a!u#~!u#0!#kt+A!#ky%3Hca!#l#&p,2MIp,2STp,3HLOp,4HLO2p,3HSPp+01jp+01if5f1OSf9f0O6i2N2H!yP%Ni2O1H!s1$Of1f0O2n20010!s#$12!s/&!sQ%!z%%!sL%i2P1x!sQ112P!sQ1MQ!|l+!vg,1O3!#5<,Mg01]7S4QQ1V!#3\$^ES4Rg01_SS4SQ!#3g%Q3nQ4HQ!~S$`dS4T!#Dh'!#DV$O3f0O:i2Q2W!#Ux$Q!#4_%4I!#y831bAS4UO4!#E`&Q3C!sD+Q4EQ4UQ1IQ3GQ1FO2Q3}!#Ef1Q!#Ea$1Q!#E,+Q3qO1Q3r!s;-1;Q3s!s6-!#E@$!s6'!#B?2f0Q3}O2Q1R!#EH'!sJ&~!sJ&3~!#Ed,!sB%2<!sB+Q3|!#F%11!#F/8|!#EhOw!#=1%3:!#`;%S4VQ3xQ4V!#EnM!s+$!#<F%!tk0!#Pq%yQ1|!#;q$O2S4WQ4W!#F00!#^&42<!#FB04!#FB&}fpO6Q1R!#EX$!#;,0V!#;2+!v;:!#H},!#@fW9Q4@Q38!#@ENg01cRS4X!t`$_O2S4Y!sk$!w<%!#J/$!#@U'!#I{N:!}[%!#oR&|!#b=$!#ln/!#J/,FQ2<fiO!sv%9Q!#sl&O2Q24Q2R!#k3&fQ2iQ2jQ2lQ2mQ2oQ2OQ3}!#oO-!{'$!#oO+c!sE'S4ZO2S4[!#@s-g01d5S4\!sJ'g01dVS4]!#T_&h!#TA$4^O1S4_!s<&3}Q1IQ1G!sE$@!t,,`O2Q4Z!#dU%!t'&oS4a!sH%!}\$qg01eVO2S4b!v5'hO2eS4cO3Q10Q4[Q1:Q4Z!s=$!t]$f<S4dg01fXS4e!t:,feQ4fQ4\!#n9&Q!u&+2E!u&&gO1!s9'<!u#&2EQ1@!#nl'4!v{$F!u#,Q4a!sC%Q4bQ2ge!tb%2nQ1:Q2F!s[$O2Q4dQ4e!sk,ieQ4iQ4\!$$P'4jQ!vI+1F!vI0!sI+kO2Q22!tH,S4lQ4a!sF%Q4cO3S4m!tJ$Q!tJ$2!v-&S4n!tM&!sp+oeS4pQ4of0Q2YQ2Xf=!#Q-$i2R1!#xK$RQ2XQ2k!z$$RQ2sQ2h!~a1!s%-!#N]&glS4qQ!#NX&hXS4r!s1%iA!s-&b!#m{&4s!#NJ,!s%/6O1S4tO1S4uO1S4vO1S4wO1S4xO2S4yO3S4z!#O30wO2S4{!s:'r!s+$!t++tO2S4|O3S4}!sH'7!sQ48O3S4~Q49!#L2$O3O3Q!u?'!tu-x!u0$50!s?'!tV2vO2!s71uO2S51!s:'}Q47!t-/1Q4:Q4;O2S5!~>$!#PxB!#Pb,8O2f4!#P_+f2Q4<O4S53!#Q2'!#Q$$!sS$7O2S54!#Q,-!#5z:!s=9g01j@S55!#6UT!#5s%hO2S56Q3=Q4Y!#5h&6S5!#P+J<Q!#sh&g01jdS58Q1;Q56!#Rb&dO2S59O3!#6p1!#RFA!s=:!u]Vg01kGS5:!uh-CO2S5!s?$jS5<Q1!xD$S5=!uz2!uwI4A!uw+Q!ur&=!ur'6O2S5>O3!#vw%!urIg01lHS5?!x?VYQ3x!#;n,!x#A8Q4@Q56!te'7S5@!w\[!yBK!#W4&3<O3!vT46Q4?O3Q38!y=N!t=A:!x?0S5A!sua9!su0!uiJ8!tR2BO8!s$,!#CkR!s+$!#Jp$Ii2S4__x!s@%Si2T4__x!sH%TQ!#8X;^g01llS5C!#:@%5D!#:r$f4!#:q'f8O2f!#:d,Q4gQ!sV'!sS&6!#<h'!#5B$!sS-!#mF%_f2O2S5EQ1:f!#;-'5FQ!t>'Q1|f8f7O2!tE,9O2S5G!ss1!t<'_O3S5HQ!s%$!#Zm1!s+;!#[,C!s+$S!s+$Tf0Q4kQ4hQ4`!#d%$Q2FQ22Q4Zf6f9f;f<fvp+01HO>!#[C&U!#{U$1!x#%Ui2V!s7&!#M<$Vi2W2z!#~_$W!uj&4Z!u@$ei2X2H!#~G$Xi2Y2H!#}P$Yi2Z2H!#~N$Zi2[2H!#HM$[i2\2H!y1%\i2]2H!tB%]i2^2H!t=%^!s+$N!s+$Oi2_6!tZ$!#~$$_i2`!tj&!$#u$`!tp%!u/'a!sC&!t0%a!#M6&!$C^$kQ1Gp,1c!#r?,fO1S5IO2S5JO2O2Q3EO2S5K!s[$!#rp'!#_+$O2S5L!#FE%_O!$'E$0!#G+'ftO3S5MQ2R!$5D%!s|%N!$5D+5I!#H8'5J!$6g'5O!s/'P!$5A/5I!$5A35Q!$5A/5JO2S5R!y;-1S5S!t_$kQ3^O2S5T!#H1&k!#HJ+!s?$!tb'3_O2S5V!z,/S5W!u8&3]O2S5X!u8,3]!u8+!sm%Y!sY'Z!s/'[!u;03]!u;5\!sH&5U!u01]!u0$IQ5K!w2&^!#JQ-5^!#JQ1!sE&S5!u8$`!u8/Q4\!sE'!#Ff+5^!#Ff/!se+aO2Q5_!#H00!sC$Q!#Ih&5`Q1:Q5!#J#$!#H+'!sg+beQ5bQ4\!w<'!#I^+3^!~K&c!#I^'1k!tT&3^Q1@!wo,dO2!wR$!tT/!sC$Q4bQ5Y!#I^%5VQ1:Q3!wD%!tX+!sk+eeQ5eQ4jQ4lQ4mQ4nQ!#HF0<!#HF$!#HA+!wI$12Rf=!$9g$5Zf3!sR&B!sR4R!sR&C!sR&O!#7?;1!#Ht%!#FV,z!#G-3{O3!s:&!#F5+|!sL47O3Q4~!#GQ6!#GA+y!s\351!t&+!sy,7Q48!sn-!#G-A!#F],!#G3-9O2f5!#G3,3Q!#Fl^Q!#EnUQ!#Ei2tO2!#BrQ!#EfmQ!#Ea$5;Q5<Q1e!#EQ$f!#EQX?!uZ4fQ59O3Q4A!uRN!#C~~!#C~$6!s+34?!u#&39!v-1fO1O3O3S5gO3!#H}%!#9U$hO3!#De:!#H0$!#Dek!#IG$!#Cn4!u{;!#E++!#Ccl!#C[$!#CS$i2b4__x9!s4$!#5h$!s%:!#CS05Gf3!#5t,5c!#CL27!#6V'!}[$6!sS/!#C0-!#>G$If9Q1Gf5Q!#>4,!#CG0:!#D92!t4$8Q1_O3!tA,_O3!#CKy!s+$b!#CQ$5dQ5!#8]$_Q1FQ22p,1cQ5_f9f<f>f?fHp+01MO?!wZ$!#A^$<!s+$!$A6$W!s+$!$AY$!sJ%!#CK&5!$4?$e!s;$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$!#By/!s+$>!s}-!$Bd%!s+$!$BY%!s+$BQ3Gfa!$+a'!#B=%1Q1kQ5L!#h`'!#As$5NQ5PQ5QQ5SQ5TQ5WQ5XQ5[Q5\Q5]f1!$L~$5iQ5Zf5!#:$&p-0Q!#9q21!#8G,2!#SA$mI!s-%n!s?$!$9hI!$9B?2Q48O3!#Zk%Q!$'J0S5j!#9K1!$1n${!#8}D!#RwF:!~1K!#T&VX!v?'3!u[$3xQ39!t>&g01n[S5k!se7f5O6!#P[Nx!#6L538Q5gO3Q!#5{$:O3S5l!#5b'!#47Ni2c4__p!$MY$c!y905EQ!$Cx+3O!$M&$!$&R$f2!#3&+2Q1Gf3!#3&/4O2S5m!$&eGcf0Q19Q1F!#K8$kf}p+01jO!#M6$9!|3-?!|WG!|Q13FQ!|Q&IQ5L!#rt%y!#rX+TQ2WQ2[Q2\!|_02aQ2cQ2dQ2eQ5iQ2bf4!|R'f7!$Vs%V!vI01;Q!{-/|!#ob`<Q3x!#;j/2?O1!#;2'!{1Z!zJ:6O6!#XRDx!{R'8O2!#\''!#>GN5l!#q=&<!#Bc$3!{=-8!#>N0v!#>N$!{4X!#<E,c!wg311f3Q2AO2Q10f5!{'&8!zs$!y8&m!$2}$4!s:%!{@$x!#rF/!#:@B!{3$4!#VM$!{6'vp+01kO7!{6-<!zv-!{<I!to%1I!{8$!#|7$!{1&e!{X&g01o?OGQ4JQ4U!#~b$!$0K,!$2k~!$2k0f0OFS5nQ!$0K%Q!$0F$20Z!$0F-5oO2S5pO3!}A&L!$$_%1\!$0:/!sm+4Q!sS%!uA~!uA7!$0:35o!$0:,1\!$0:%!t`~!t`3!$0:3!t`&!$0:,5o!$0:-1\f0!#Y{%Mg0220!$04~!$04~!~?%!$/0$!$0%O!$/|F!|@'!vQ'!$/|1Q!$/w&Q4RQ!$/m$1QO1Q4UQ4F!zR$G!$/;$!$;22!t0$KQ1\Q4T!$/<'!$02-!~=$QO6O6O6i2d4_H1!tk%di2e3G1!sh%e!u@+1!uf8Oi2f3_H!#JM$f!sS'1!sS<g3_H!#5{$g!t$Eh3_H!#6V$h!sSEi3_H!wp%i!tUEj3_H!#7d$j!t$Ek3_H!#8?$k!t$El3_H!{[%l!sSEm3_H!w-%m!tUEn3_H!#Ab$n!sSEo3_!$7~%o!sSEp2_!#Op$p!sR?!#fj$q3HF!#8i$qi2r2E!#g7$ri2s3NW!vq%si2t3NW!vQ%t!|?BOi2u3NW!vQ%u!tzEv3NW!vQ%v!sSEw3NW!vQ%w!uPEx2N!{,%xi2y2N!zd%y!u5Ez2N!zc%z!sRE{2N!zb%{!u3E|2N!vn%|!sRE}2N!w5%}!sRE~2N!w4%~!sRD302N!w3$30!sRE12N!w2$31!w2C!sX$Ji322B!t+%2!vXD332B!t+%3!sR?!x8$345Hgrow!sU$4i355Hsl!s5&5i364Hc3!zu$36o").
Qed.

Theorem refill_core : cps asegs (ASTA RTA Σ PMc (eq entry)) (ASTA RTA (refillΣ Σ c) PMc post).
Proof using FDO MST HW0 HA Hc Hca HROOM HPR MI ST HLO HLO2 HSP FC.
  destruct (Z_lt_ge_dec nf n) as [Hslow|Hfast]; [|apply rc_fast; lia].
  eapply (cps_seq asegs); [exact (rc_front Hslow)|].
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
  eapply (cps_conseq asegs); [exact (refill_core Σ PMc m c lo ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6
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
