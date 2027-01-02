(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/RT_refill.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 26 of its 216 lines of code are new or changed and 223 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/RT_refill.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS MState ITree Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit R_sizeclass R_cache_defs R_prim_defs
  R_thread R_m2s R_leaves R_poison R_setshadow R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc
  R_refill R_refill_ic R_getfrom R_getfrom_A R_popfree R_popfree_B R_popfree_T R_mmapfixed R_prim_lists R_prim_kit
  R_ensurefa R_ensurefa_B R_getfrom_M R_getfrom_B1 R_getfrom_B2 R_prim_poison
  RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep RT_malstate RT_freelift RT_geo0 RT_fkit RT_freestate RT_freeA RT_freeC
  RT_freeA2 RT_refillstmt RT_refillst RT_refillwf RT_rfkit RT_refillart RT_rfbytes RT_refillrun RT_refillslow RT_refillnew
  RT_refillslowB RT_refillslowM RT_refillslowB2 RT_count RT_sys_stmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_refill () := KReplay.lz_vm "#$6'C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only1A9RT_refill5RfCps6rc_c31I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z02!sD=8positive03!sKG1!tR>t!sB<6of_natC!uQ19Datatypes6lengthI!u:?0C9!w>i8RT_state4r_fl!s|t2pr!u~<3div!t?k;R_sizeclass8MaxCount!x1G2!uit5r_mfa!ul=mul!sC=add!v1m!|`'st7rf_newc!}d{9rc_budget!vmt9layout_ok!t%t3lay!s{i2AS8AsanAcct7A_bytes!|Zuaw!szt7CREDIT!#3Ut8rt_eager!t$k=!{5-mt8!s1%Σ!z-uEAGER_MAX!t%i3Lib5RzCPS3cps!szm6ImageA5aseg!z&piface4ASTA!s|k6!x%$p3R!sym!x|-low7rr_svc1!t+k<!t++run7rf_post!#6:z<rc_slow_nums!#@G?1!#8iv6rf_msz!#BG72eq!#BF=6modulo!tcm_prim_defs2rb!~7t4l_SB!#6?tr_muse!#@t=pow!sC=sub!xC|fa!t%k>!||0M6rm_new!xgw8round_faC!zN78eq_ind_rK!x5s5regst!|pm!#G}-s!#J%34Znat5Nat2Z9is_nonnegC4!sK&9micromega9SatDivModCZ_mod!sP&!sW'!yl;>pow_po!t#'!~984True!~;>:pow!tgJdiv!tg1K!#3R:!#O52!#Lb+:comparison!tc>7!sL%eK!sm;4list01I!u$5:ZM!s1';!s|%!xL$00I!srA0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula04!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE3!sIE2!tbD3Op201K!uqA1!vX<8B!uJ&C!z,@CZ!sT$Checker_sou!w5?bool00K!sFA1!t@A=!t@0C!y}<4fin!#P}xset_reg!t&w@!#Jw&_!t3'!#Bvy5rfΣ1!#@lw!#=0l!#F$/6rr_geo!#:bs3l_T!#Aotl_ACEIL!#EO8or!#]ypiface8SEGTOP_!#LGlLayout?K_LOW_SHADOW_!#G8l!t,&@K_HIGH!t-'hi!wRt5l_PR!#GBi!#RN+7cps_seq!}W{2K1I!zTu!w9$A00!t%t5secst!#f8u3sec!s{t8sec_nres!#:I<prod!#>X7!#<T53!#IF76!#IF$!#CUA!#=_6!#CU:!#>3D5Psatz06!sOK2!tl<3nat!sEC1!u2N1!#CyE8!w5I5!td<6option02!#Wu~svc1_r!#]-k!#_%,AS!#:$t9rtA!sG$!#R0k!#S61!#]5%2I4ELinuxProcessSemantics?!s<25State5Model!#;Mu4ARTM!tZK>Riscv!sE+=machine!vX%!#MT3!#OQ&x!u,k!xi,5nretA!whyB7rr_eff1!u'm4Exec3evt!yjz8rr_!s/$!#=Lsast_!u-n6D!#Zw$asegs_wx!s~r;!s~%be!}un;RT_freeliftBfl_ASTA_mat_stable!#@^|2!#R4D!$#Y<7div_mod!#<X73no!$#w<=mod_pos_bou!#<|=!#ZB-2!#[&7!#\C$!|Tn9LiaTuning9zify_done!#<@M3!#={J!#Vp>3Pol!#U|-!#k_53!#=PE7!xJE5!sIE7!tV>N!#A47!tV35!#7Y75False!#CTE!vO&5!sOK7!taF3!#?r~svc2!#?rm1A?!#9102!#92%2!t-{9!#88%B2".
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
  ltac2:(KReplay.run1z (kr_t_RT_refill ()) [] "#%?tp%1p%2p%3p%4p%5p'2p'3g0000g001OS1!s-$jS11g002FS12g002dS13O1p,1cO2S14Q1!s2$Q!sC$3IS15Q!s%,3O1O1S16!s,%7O1S18O2S19O!sT$nS1:g004Jg004jg005JS1;g005hg007>p,2Σ!t8'<O1S1=O2S1>O1S1?g008RS1@g008oS1A!sN$1!tV%:LS1B!tM+CO2S1DO2Q!t<$;1S1EQ!su%Fg00<HS1GQ12Q1BQ!s[-HO1g00<eS1IQ!t;$=BQ1<!t[%O2O2S1J!u;$>^Q!vF$@@g00A[S1K!u+$!sk%LQ10Q!v]$C0g00DJS1M!sE-Ng00E^O2S1OQ11Q1IQ!s9$G7S1Pg00HQ!uw0QO1S1R!tC$J0S1SO2S1TO2S1UO2!t6$LQ1Ug00KKg00L_S1Vg00N6S1Wg00OLS1X!su&3PMcg00P_S1Y!t0'mp,1cp,2lop,2rap,2spp,2gpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fcOES1ZO4S1[Q1WQ1XQ1Q!tW+R=!u^+!tPw2fcp,1mODS1\O4S1]O3S1^f!vO&!vX$OQ1TQ!s:%OQ1Tg00SZf:O1!sC$:g00U?S1_g00U]!xs+S1`O2S1a!xm%W8S1bQ!z{$WRS1cQ1`!yj-!s%;HO1S1dO1S1eO1S1fO1!s$/S1gO1S1hO2S1iQ1_O3S1j!ta$bQ1;Q1cQ1Ig00X2g00YIQ!z80k!ts'lg00Z_S1m!{Y&nO2S1oQ!s|%p!s|&q!zf%Q1kQ1oO2S1r!s7'IQ1oQ1`O2!s1$kg00\8S1sQ1C!uU$5!u=$5!u@&tO1S1uO1S1vO1S1wO2S1xO2S1yO2S1z!u1-R!su$IQ1P!u&&!t2$S1{g00\US1|g00]2!w2-}Q1F!},%~O3S20!tn'FQ1}O2S21!v61F!uW%22!uW%23!sS$_!sk$S24O2S25O2S26O2S27O2S28O2S29O2S2:O2S2;!|b&aQ2;!y0&!s1%0Q1jQ2:!s:&!s1%0Q1qQ29!s:&!s1%0Q1rQ28!s:&!s1%0Q1zQ27!s:&!s1%0Q20Q26!s:%!s1&0Q21Q25!s:&!s1%0Q23Q24!s:&3Q24g00^M!|H-3HW0p,2Hcp,5HROOMf[fZO7!v7-}g00_kQ1JO1S2<O3S2=!vf&2<Q!xC36O1S2>O1S2?O1S2@O2S2AO2S2B!sZ$:Q1FQ2<O2S2C!wB0!sq0uO1S2DO2S2EO2S2F!wU&G!wU$J!sf&HO2S2IO2S2JO2S2K!wA%2=Q2K!ue&!s1%0Q2BQ2J!s:&!s1%0Q2CQ2I!s:&!s1%0Q2GQ2H!s:&GQ2Hg00aHS2L!tq$|!z72IQ1mg00af!s1$n!{T&Fg00c?!|C$Q1=O4S2MO1Q1EQ2MO1O2!{w&n!zU'2N!t&$bQ1;f0Q1{O3i201zpB0120g00dUQ1>O1!zE'?O2g00e:S2O!zk%fBO!zb+!zx$P!s4&2!t+$QpB1000S2Rg00ekS2S!w$$wO2S2T!wS$_Q1CO2S2U!sl'wO2!s?'xO2!sf'V!s/'W!sN'!s\$Xg00fSS2Yg00foS2Z!t,%f1O3pB0000i212Ha!uE$1S2[Q2XQ2Y!si'!t-+pB1!sF$\Q!to&2Q!#>N/!#<M'2]!#5;'2^O2Q!u,+!s4$!u,&!y\$2^O2S2_!u8,`!s/%!tP&!tx%2^!tx,!tr%!to0!se,!to%g00gSQ!#>q+CO2!uA'!s:&O2Q2X!s:'D!sd-!tH$OQ1`!wm$!sH'`O2Q!wx+1i!sV52<Q!{h%a!ta'<!sd+!s?%b!s4'FO2S2c!sg/S2d!vn&!}<%e!vM-@!vM+2A!vB,f!s/'g!vE1@!vE3S2h!vH1A!x93i!tI'!}|$j!tI-D!tI,!u8$k!tC'l!s/'m!tL1D!tL5n!sH'b!tD1o!w'$o!w'0o!w'0p!w'1f2g00hDS2pg00h^S2qg00iDQ!{H&!yy$eS2rO1Q2lf5Q2rO1S2sQ2ff;!s3$Q2`f>!s0&V!~&$!s%&g00ieS2tg00jES2uO1g00k1S2vQ!s3'QS2wQ1;Q!s+$g00koS2xQ1;f4O2S2y!tj$lMS2zQ1;O1O4f1Q!sF%3O2S2{O4S2|g00lkS2}!sI$g00mIS2~g00mmS30!s;'nXS31g00o7S32Q32g00oWS33g0107S34!tM$10bS35!s1%1ES36!s1&hS37!uI$3O2S38Q!s?$!s+'!s@%!}V&2S39!s9'5!s9+:O3S3!sQ+HO2S3<O3O3!si'9Q!s6%g012KS3=!s>'8Q3:O3O4g0132S3>O7g013RQ!uM&Q3!t^$?g0144f0f2Q2pg014fS3@g015FS3AO2Q1bQ!s6%ff0f2O2Q3AO3dg016R!t^$_f1O3O4S3Bi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!zQ$5i264__x2!s4$6i274__x3!s4$7i284__x4!s4$8!y:/!#;D&|Q1If0!#@j$f1f2O2f3!#8z%f1!s1,!u7$O3!{S$5!s+$6!s+$7!s+$8f0Q1FQ1`Q1n!#:F+O4i297__arith!u0$9i2:7__sat43!s7$:i2;!s7&1!s7$;i2<!s7%36!s7$<i2=!s7&4!s7$=i2>!s7&2!s7$>i2?!s7&!s{%?!sN'@!s=&5!s7$@!sv'A!s=&7!s7$Ai2B!s7&8!s7$Bi2C!s7&9!s7$Ci2D!ts&0!s7$D!ty'E!s=&!tW%E!uI'F!s=&!u#%Fi2G4cstr!s4$G!w?&2NQ1{O3eQ1Pg0171!#AL'Q2MO3O1g018M!s;/fmO4O6!w}'Pg01:2S3CO1!sn$S3DeQ3DQ2p!sE$IQ1l!#ICE!s%X2>!#Ij0!s$OS3EO2S3F!|+%!~C$;PQ!#Iq'3GQ3F!}E$<g!#O`&HW0!#FW%:Q1_g01>C!#JV/3!~5$I!#CW/3H!#7,%_O3S3JQ!#J8'!s?&S3Kg01?X!so1LO2S3M!sS&3LQ2_O2S3N!sd'!vlk5!s%:!sA>!s%%7O1!s$wQ!uo%OQ10g01A1S3P!uw$K!ui4g!sY'S3QO1O2Q11g01AKS3RQ3HO2O2S3SQ10Q!sh'g01Be!sN'DDS3T!sN+U!sN2Ed!wS1V!#<4%IQ3V!wBL5!s2:BQ!u#$!u2&WO1!s$F2S3X!t|+Y!y+'TQ3VO2S3Z!s7'VQ1kO2S3[!y{,1y!z<%3XO2S3\!zX01k!#K1,eO1S3]O2S3^O2S3_!zn&`!t#$X!w^&aO2S3bO2S3!|0$dO2S3eO2S3fO2S3gO2S3!{8$iO2S3jO2S3!t^$l!|C%3IQ3l!#Ju$!s1&0Q3JQ3k!s:&!s1%0Q3MQ3j!s:&!s1%0Q3NQ3i!s:&!s1%0Q3OQ3h!s:&!s1%0Q3SQ3g!s:&!s1%0Q3UQ3f!s:&!s1%0Q3YQ3e!s:&!s1%0Q3ZQ3d!s:&!s1%0Q3[Q3c!s:&!s1%0Q3\Q3b!s:&!s1%0Q3`Q3a!s:&`Q3ag01G;S3mQ1VQ!#ZS'3C!#ZS&1HSS3nO4S3oQ1]p,2FC!z-$!sI+Q1ZQ3n!#V<$p,3FDOp,3MST!#=t$InS3pQ1KQ3C!#H;$pQ2vg01KIS3qO1g01LbS3r!sE-1;g01N7S3s!sZ3OQ!#<s$O2O1S3tQ1M!sH+!#OW${!s+$1Q1{f0O!#=p$0!#=N%2tQ2uO1Q!#CS%!#CH$!#B{%!zj$uf1Q!#C>'S3vQ!#C$%Q2~!#@O+1Q32!s%$3Q34Q!#B3+8Q39O3S3wg01P1S3xQ3wO4Q3>O7Q3?Q3BpB212!#;6$!#<\$!#?B$5!#?d$!#?B&1!#>r$!|T$yQ3yO2!#>x-f0Q1`!#>f,!su%9Q1P!u}$fbO6!v#4IQ1Nf0O2Q1S!v/'S3zg01PXS3!sL%RQ3zp+01VQ1~f}O6!s^+Q1~!s_&Q!sQ&}!s}/!s+${Q1|f0!#Rz&3|!t80f0Q2<fq!sy0!sZ&Q2<!#ZA$3}O2S3!t7+1;!s%2g01Q4S40Q2ug01QTS41g01R@S42!sD%RiS43!s1%SRS44Q44g01T1S45O1O1S46O2S47Q!sV$Q!sQ$Q44Q!sD$2S48!s9'5O2S49O3S4:O3g01TPS4;O2!yO'O3!yQ3!s+%yf2!y\&!t6$<!#Ij$!ys-!s~$=f3!ys,O4!yr'g01U<S4>!yw8!z6A!#I='!#kC&O2S4?g01U`S4@!sF&2]O2S4A!zH&g01VGS4BQ32O1Q!tDX!{T+!s/%;Q35!v[$AQ4?O3!#JB$xQ3<!{b'!t;'!s|J;!sf2O8O8!|NG!#I+$!#H|$i2H4__x!s@%Hi2I4__x!sH%IQ!yu4Q1:f5f4!#;|&f!zf%If2f3O2Q1|f5f6!#lu$!sK-2Q1If3f4!s=$5!#QU0!#Ia:!s+$H!s+$I!#Im$2<Q1S!~00Q1Nfkf1O!#Gw$9i2J2B!ud%J!s+%!~I/p+01[p+01Wp+01Rp+01Np+01Jp+01Fp+01Bg01ViOGQ!#8&$3og01XNQ3Rg01YbS4C!sr$g01[=S4D!#m6~!#m614Eg01\\S4F!#As$]RS4G!#9l$f0O3!#9M$f0O1O2i2K2mo!x+$KS4HO4S4IQ1]g01^hS4JQ3nf0!u:$_oS4KQ4JQ4!#F6$!#oV~!#oV/f0OFS4LQ1bQ4Jf2g01`IS4Mf0g01a_!#KQ'O2S4NO2S4OO3O2i2L3ms!#Xk$Lg01c>S4PQ1VQ4Ef2O3f0!u=&!s~+4Q!s_%!uR~!uR71OF!tO&5Q4Mf1Q4NO2O3Q!t{+6!t{$!t`~!t`33!t`+8Q4Mf4!t`'2L!xk$Mf5!s8$!s3$!ts'0O3i2M2ms!w6$Mg01dQ!u#~!u#0!#kt+A!#ky%3Hca!#l#&p,2MIp,2STp,3HLOp,4HLO2p,3HSPp+01jp+01if5f1OSf9f0O6i2N2H!yP%Ni2O1H!s1$Of1f0O2n20010!s#$12!s/&!sQ%!z%%!sL%i2P1x!sQ112P!sQ1MQ!|l+!vg,1O3!#5<,Mg01f1S4QQ1V!#3\$gIS4Rg01haS4SQ!#3g%Q3nQ4HQ!~S$j<S4T!#Dh'!#DV$O3f0O:i2Q2W!#Ws$Q!#4_%4I!#y831kcS4UO4!#E`&Q3C!sD+Q4EQ4UQ1IQ3GQ1FO2Q3}!#Ef1Q!#Ea$1Q!#E,+Q3qO1Q3r!s;-1;Q3s!s6-!#E@$!s6'!#B?2f0Q3}O2Q1R!#EH'!sJ&~!sJ&3~!#Ed,!sB%2<!sB+Q3|!#F%11!#F/8|!#EhOw!#=1%3:!#`;%S4VQ3xQ4V!#EnM!s+$!#<F%!tk0!#Pq%yQ1|!#;q$O2S4WQ4W!#F00!#^&42<!#FB04!#FB&}fpO6Q1R!#EX$!#;,0V!#;2+!v;:!#H},!#@fW9Q4@Q38!#@ENg01m>S4X!t`$_O2S4Y!sk$!w<%!#J/$!#@U'!#I{N:!}[%!#p&&|!#b=$!#kt/!#J/,FQ2<fiO!sv%9Q!#sl&O2Q24Q2R!#nW&aQ2dQ2OQ3}!#k0-!zw$!#k0+c!sE'S4ZO2S4[!#@g-Q2jQ2mQ2nQ2og01maS4\!sV'g01nBS4]!#T_&h!#TA$4^O1S4_!s<&3}Q1IQ1G!sE$@!t9,`O2Q4Z!#dU%000g01n[S4a!sH%!}\$qg01oBO2S4b!v5'hO2eS4cO3Q10Q4[Q1:Q4Z!s=$!t]$ohS4dg020DS4e!t:,feQ4fQ4\!#q]&Q!u&+2E!u&&gO1!s9'<!u#&2EQ1@!#r8'4!v{$F!u#,Q4a!sC%Q4bQ2ke!tb%2cQ1:Q2F!s[$O2Q4dQ4e!sk,ieQ4iQ4\!$$P'4jQ!vI+1F!vI0!sI+kO2Q22!tH,S4lQ4a!sF%Q4cO3S4m!tJ$Q!tJ$2!v-&S4n!tM&!sp+oeS4pQ4of0Q2YQ2Xf;!#Q-$i2R1!#xK$RQ2X!#qd$12Rf<!#p?%l!~e1!s%-!#Na%21bS4q!#N+$g022NS4r!s1%37!s-&X!#n#&4s!#NN,!s%/6O1S4tO1S4uO1S4vO1S4wO1S4xO2S4yO3S4z!#O70wO2S4{!s:'r!s+$!t++tO2S4|O3S4}!sH'7!sQ48O3S4~Q49!#L6$O3O3Q!u?'!tu-x!u0$50!s?'!tV2vO2!s71uO2S51!s:'}Q47!t-/1Q4:Q4;O2S5!~B$!#P|B!#Pf,8O2f4!#Pc+f2Q4<O4S53!#Q6'!#Q+$!sS$7O2S54!#Q1-!#5~:!s=9g0246S55!#6YT!#5w%hO2S56Q3=Q4Y!#5l&6S5!#P0J<Q!#sl&g024ZS58Q1;Q56!#Rf&dO2S59O3!#6t1!#RJA!s=:!u]Vg025=S5:!uh-CO2S5!s?$`S5<Q1!xD$S5=!uz2!uwI4A!uw+Q!ur&=!ur'6O2S5>O3!#v{%!urIg026>S5?!x?VYQ3x!#;r,!x#A8Q4@Q56!te'7S5@!w\[!yBK!#W8&3<O3!vT46Q4?O3Q38!y=N!t=A:!x?0S5A!sua9!su0!uiJ8!tR2BO8!s$,!#CoR!s+$!#Jt$Ii2S4__x!s@%Si2T4__x!sH%TQ!#8X;^g026bS5C!#:D%5D!#:v$f4!#:u'f8O2f!#:h,Q4gQ!sV'!sS&6!#<l'!#5B$!sS-!#mJ%_f2O2S5EQ1:f!#;2'5FQ!t>'Q1|f8f7O2!tE,9O2S5G!ss1!t<'_O3S5HQ!s%$!#Zq1!s+;!#[1C!s+$S!s+$Tf0Q4kQ4hQ4`!#d,$Q2FQ22Q4Zf6f9f;f<fvp+01HO>!#[G&U!#{Y$1!#|/$Ui2V6!s7$!#|P$Vi2W2z!#~b$W!ui&4Z!u?$ei2X2H!#}A$Xi2Y2H!#~V$Yi2Z2H!#}p$Zi2[2H!#HP$[i2\2H!y0%\i2]2H!yB%]i2^2H!#NV$^!s+$N!s+$O!tO%!te'_!tv&!sO%_i2`!s7&!sl%`i2a!s7&!t1%a!#M:&!$Cb$kQ1Gp,1c!#rC,fO1S5IO2S5JO2O2Q3EO2S5K!s[$!#rt'!#_0$O2S5L!#FU%_O!$'I$0!#G0'ftO3S5MQ2R!$4N%!s|%N!$4N+5I!#H<'5J!$5q'5O!s/'P!$4K/5I!$4K35Q!$5q/5JO2S5R!y;-1S5S!t_$kQ3^O2S5T!#HA&k!#HZ+!s?$!tb'3_O2S5V!z,/S5W!u8&3]O2S5X!u8,3]!u8+!sm%Y!sY'Z!s/'[!u;03]!u;5\!sH&5U!u01]!u0$IQ5K!w2&^!#Ja-5^!#Ja1!sE&S5!u8$`!u8/Q4\!sE'!#Fj+5^!#Fj/!se+aO2Q5_!#H40!sC$Q!#Il&5`Q1:Q5!#J'$!#H0'!sg+beQ5bQ4\!w<'!#Ib+3^!~K&c!#Ib'1k!tT&3^Q1@!wo,dO2!wR$!tT/!sC$Q4bQ5Y!#Ib%5VQ1:Q3!wD%!tX+!sk+eeQ5eQ4jQ4lQ4mQ4nQ!#HJ0<!#HJ$!#HE+!wI$12Rf=!#HE$5Zf3!sR&B!sR4R!sR&C!sR&O!#7?;1!#Ht%!#FV,z!#G-3{O3!s:&!#F5+|!sL47O3Q4~!#GQ6!#GA+y!s\351!t&+!sy,7Q48!sn-!#G-A!#F],!#G3-9O2f5!#G3,3Q!#Fl^Q!#EnUQ!#Ei2tO2!#BrQ!#EfmQ!#Ea$5;Q5<Q1e!#EQ$f!#EQX?!uZ4fQ59O3Q4A!uRN!#C~~!#C~$6!s+34?!u#&39!v-1fO1O3O3S5gO3!#H}%!#9U$hO3!#De:!#H0$!#Dek!#IG$!#Cn4!u{;!#E++!#Ccl!#C[$!#CS$i2b4__x9!s4$!#5h$!s%:!#CS05Gf3!#5t,5c!#CL27!#6V'!}[$6!sS/!#C0-!#>G$If9Q1Gf5Q!#>4,!#CG0:!#D92!t4$8Q1_O3!tA,_O3!#CKy!s+$b!#CQ$5dQ5!#8]$_Q1FQ22p,1cQ5_f9f<f>f?fHp+01MO!$AP$!#C:$A!s+$<!s+$W!s+$=!s+$!sJ%!#CL&5!$4C$e!s;$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$!#Bz4>!s}-!t1%!$Bh%!s+$!tU%BQ3Gfa!$+e'!#B=%1Q1kQ5L!#hd'!#As$5NQ5PQ5QQ5SQ5TQ5WQ5XQ5[Q5\Q5]f1!$M>$5iQ5ZQ2sQ5Op-0Q!#9m21!#8C,2!#S=$7?!s-&h!sQ$!$9hH!$9B?2Q48O3!#Zg%Q!$'J0S5j!#9G1!$1n${!#8yD!#RsF:!~,K!#S~VX!v?'3!u[$3xQ39!t>&g028QS5k!se7f5O6!#PWNx!#6H538Q5gO3Q!#5w$:O3S5l!#5^'!#43Ni2c4__p!$MY$c!y905EQ!$Cx+3O!$M&$!$&R$f2!~~,2Q1Gf3!~~04O2S5m!$&eGcf0Q19Q1F!#K4$kf}p+01jO!#M3$9!|/-?!|SG!|M13FQ!|M&IQ5L!#rt%y!#rX+TQ2WQ2[Q2\!|[02eQ2gQ2hQ2iQ5iQ2ff4!#CP&f7!$Vf&!vI01;Q!{-/|!#ob`<Q3x!#;f/2?O1!#;-'!{1Z!zJ:6O6!#XNDx!{R'8O2!#\#'!#>CN5l!#q=&<!#B_$3!{=-8!#>J0v!#>J$!{4X!#<A,c!wg311f3Q2AO2Q10f5!{'&8!zs$!y8&m!$2}$4!s:%!{@$x!#rF/!#:<B!{3$4!#VI$!{6'vp+01kO7!{6-A!zv-!{<I!to%1I!{8$!#|7$!{1&e!{X&g0295OGQ4JQ4U!#~b$!$0K,!$2k~!$2k0f0OFS5nQ!$0K%Q!$0F$2:Z!$0F-5oO2S5pO3!}A&L!$$_%1\!$0:/!sm+4Q!sS%!uA~!uA7!$0:35o!$0:,1\!$0:%!t`~!t`3!$0:3!t`&!$0:,5o!$0:-1\f0!#Yw%Mg02<:!$04~!$04~!~?%!$/0$!$0%O!$/|F!|@'!vQ'!$/|1Q!$/w&Q4RQ!$/m$1QO1Q4UQ4F!zR$G!$/;$!$;22!t0$KQ1\Q4T!$/<'!$02-!~=$QO6O6O6i2d4_H1!tk%di2e3G1!sh%e!u@+1!uf8Oi2f3_H!#JI$f!sS'1!sS<g3_H!#5{$g!t$Eh3_H!#6V$h!sSEi3_H!wp%i!tUEj3_H!#7d$j!t$Ek3_H!#8?$k!t$El3_H!{[%l!sSEm3_H!w-%m!tUEn3_H!#Ab$n!sSEo3_!$7~%o!sSEp2_!#Ol$p!sR?2!sR$q3HF!#9;$qi2r2E!#fc$ri2s3NW!vq%si2t3NW!vQ%t!|?BOi2u3NW!vQ%u!tzEv3NW!vQ%v!sSEw3NW!vQ%w!uPEx2N!{,%xi2y2N!zd%y!u5Ez2N!zc%z!sRE{2N!zb%{!u3E|2N!vn%|!sRE}2N!w5%}!sRE~2N!w4%~!sRD302N!w3$30!sRE12N!w2$31!w2C!sX$Ji322B!t+%2!vXD332B!t+%3!sR?!x8$345Hgrow!sU$4i355Hsl!s5&5i364Hc3!zu$36o").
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
