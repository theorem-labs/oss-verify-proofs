(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM3AJKB — the B end layer at JM, BUDGET-INDEXED (       ,           ;           s2, the B K forms).  NEW.
    [m3BJK] proves       's RtM3DefsJKB.m3B_stmtJK from the four B K cuts: the plan part (       's
    RtM3DefsPKB.plan_chain_stmtJKB), then the mode dispatch: streaming-file mode is [m2_file_stmtJKB]; whole-file mode
    is [m2_whole_stmtJKB] (RtM2WholeJKB) then [m2_mem_stmtJKB].  Every path ends at mm_postJKB, which is m3_postJKB at
    0.  g-residue's RtM3AJK composition (the floors kcr -> kcr - pcost -> (file) kcr - pcost - fscost, or (whole)
    kcr - pcost - wcost -> kcr - pcost - wcost - mscost; [HCOST] puts each end at or above kcr - hcost) with
              's RtM3B B differences: the plan part's fake-stack call runs from the save area (fsstk below sp - 1632
    from d1d's 1696), the file cut's callees sit 16 bytes higher than the whole cut's, and the saved registers are
    UB_rt_entry_plan's lfb_saved.  KFIX F1 at B: the entry facts [RtHarnCfB.harn_ent_ok ra s0 sp] give the mem and
    file cuts' premise directly and the whole cut's [harn_sv_ok (lfb_saved ..) sp] by its witnesses.  The cuts are
    Section hypotheses, as in RtM3AJK; so is JM_evt ([JMEVT]). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2DefsB AsanUbsan.ZL2W.RtM2MemDefsB
  AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.UB_rt_entry_plan AsanUbsan.ZL2W.RtM3DefsPB AsanUbsan.ZL2W.RtM3DefsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtPlanOk Core.ZL2W.RtPlanDFlush.
(* RT_iface is Required, not Imported: its entry constants (e_malloc : Z, ...) would shadow RtMProg's effects *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.GzCallJB
  AsanUbsan.ZL2W.RtM2KitB2J.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtM3DefsPKB
  AsanUbsan.ZL2W.RtM3DefsJKB AsanUbsan.ZL2W.RtHarnCfB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section M3CompJKB.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : RT_iface.rt_sig.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable cstk : rt_callee -> Z.
Variable hstk : rt_hcallee -> Z.
Variable fcstk : Z.
Variable fsstk : Z.
Variable ffr : Cl -> St -> Z -> Prop.
Variable ffresh : Cl -> St -> mem -> Z -> Prop.
Variable ffrel : St -> mem -> Prop.
Variable ffcells : Cl -> Z -> list (Z * Z).
Variable ffheld : Cl -> St -> mem -> Z -> Prop.
Variable glk : Z -> Z -> RT_iface.rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable hcost : nat -> list Z -> Z.
Variable pcost : Z.
Variable wcost : rt_plan -> list Z -> Z.
Variable mscost : rt_plan -> nat -> list Z -> Z.
Variable fscost : rt_plan -> nat -> list Z -> Z.
Variable hneed : Z.
(** cin (route (a)): the data's chunk, stack- and state-free *)
Variable cin : Cl -> Z -> Z -> Prop.

Hypothesis MON : rt_eff_spec_monad e.
Hypothesis JMEVT : JM_evt_stmt step nexit silent MR RT (St := St).
Hypothesis glk_mono : forall k k' R Σ c s m O sp tp lo, k' <= k -> glk k R Σ c s m O sp tp lo -> glk k' R Σ c s m O sp tp lo.
(** ZL2.RtGluePlan.plan_decode_suffix, unfolded (suf): the instance passes it *)
Hypothesis PDS : forall c, exists pre, c = pre ++ snd (plan_decode c).
(** the run's bound covers the plan part and either mode's bound; the mode bounds are nonnegative *)
Hypothesis HCOST : forall (fuel : nat) (d : list Z) (pl : rt_plan) (r : list Z), plan_decode d = (pl, r) ->
  pcost + (if p_file pl then fscost pl fuel r else wcost pl r + mscost pl fuel r) <= hcost fuel d.
Hypothesis HW0 : forall pl r, 0 <= wcost pl r.
Hypothesis HM0 : forall pl fuel r, 0 <= mscost pl fuel r.
Hypothesis HF0 : forall pl fuel r, 0 <= fscost pl fuel r.
(** the four B K cuts *)
Hypothesis PCHK : RtM3DefsPKB.plan_chain_stmtJKB step nexit silent MR RT env frame client fsstk ffr ffresh ffrel ffcells
  ffheld glk pcost cin.
Hypothesis MWK : RtM3DefsJKB.m2_whole_stmtJKB step nexit silent MR RT e z env frame client cstk ffr ffrel ffcells ffheld
  glk wcost hneed cin.
Hypothesis MMK : RtM3DefsJKB.m2_mem_stmtJKB step nexit silent MR RT e z env frame client hstk fsstk ffr ffrel ffcells
  ffheld glk mscost hneed cin.
Hypothesis MFK : RtM3DefsJKB.m2_file_stmtJKB step nexit silent MR RT e z env frame client cstk hstk fcstk fsstk ffr ffrel
  ffcells ffheld glk fscost hneed.

Local Notation envGk k R := (GzCallJB.envGJ RT (glk k R)).

Lemma envGk_monoL : forall k k' R Σg c s m O sp tp lo, k' <= k -> envGk k R Σg c s m O sp tp lo -> envGk k' R Σg c s m O sp tp lo.
Proof. intros k k' R Σg c s m O sp tp lo H (Σ & G & Q). exists Σ. split; [exact (glk_mono k k' R Σ c s m O sp tp lo H G)| exact Q]. Qed.

(** the harness's return, as the M2 cuts give it, is M3's post at 0 (RtM3B.mm_m3B's text) *)
Lemma mm_m3BJK : forall c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s' ms',
  mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s' ms' ->
  m3_postB env frame ffr ffrel ffcells rax sp0 gp tp s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x c s00 m00 lo 0 s' ms'.
Proof.
  intros until ms'. unfold mm_postB, m3_postB.
  intros (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & m & F0 & FC & -> & H).
  exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m, F0, FC. split; [reflexivity| exact H].
Qed.

Theorem m3BJK : RtM3DefsJKB.m3B_stmtJK step nexit silent MR RT e z env frame client cstk hstk fcstk fsstk ffr ffresh ffrel
  ffcells glk hcost hneed cin.
Proof using step nexit silent MR RT St ptr Cl e z env frame client cstk hstk fcstk fsstk ffr ffresh ffrel ffcells ffheld glk hcost pcost wcost mscost fscost hneed cin MON JMEVT glk_mono PDS HCOST HW0 HM0 HF0 PCHK MWK MMK MFK.
  unfold RtM3DefsJKB.m3B_stmtJK.
  intros kcr rrm fuel ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
    D SZ bs Σ HKC HRM ENV EG FRM AL SPB L0 L1 CS HS HFC HFS HD HSZ HDL DAT LEN CLI CIN ACC ZF FRESH SZ29 HENT.
  (* the plan's floor, from HCOST at the input's own decode *)
  pose proof (HCOST fuel (map (fun b => bv_unsigned b) bs) (fst (plan_decode (map (fun b => bv_unsigned b) bs)))
                (snd (plan_decode (map (fun b => bv_unsigned b) bs))) (surjective_pairing _)) as HC0.
  assert (HPC : pcost <= kcr).
  { pose proof (HW0 (fst (plan_decode (map (fun b => bv_unsigned b) bs))) (snd (plan_decode (map (fun b => bv_unsigned b) bs)))).
    pose proof (HM0 (fst (plan_decode (map (fun b => bv_unsigned b) bs))) fuel
                  (snd (plan_decode (map (fun b => bv_unsigned b) bs)))).
    pose proof (HF0 (fst (plan_decode (map (fun b => bv_unsigned b) bs))) fuel
                  (snd (plan_decode (map (fun b => bv_unsigned b) bs)))).
    destruct (p_file (fst (plan_decode (map (fun b => bv_unsigned b) bs)))); lia. }
  unfold rt_fuzz_one.
  apply (PCHK kcr rrm Z (fun pl rest => e_bind e (if p_file pl then mstream_file e z pl fuel rest
                                          else e_bind e (moneshot e z pl rest) (fun _ => mstream_mem e z pl fuel rest))
                                 (fun _ => e_ret e 0))
           (RtM3DefsJKB.m3_postJKB RT env frame ffr ffrel ffcells glk (kcr - hcost fuel (map (fun b => bv_unsigned b) bs))
              rrm ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo)
           ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo D SZ bs
           Σ);
    try assumption.
  - (* the plan part's fake-stack call runs from the save area: d1d's 1696 gives plan_chain_stmtJKB's 1632 *)
    lia.
  - intros s' Σ' ms' pl0 rest EPD PP EG'.
    (* file mode takes plan_postB (cin dropped) *)
    pose proof (RtM3DefsPKB.plan_postKB_B env frame client ffr ffrel ffcells ffheld cin _ _ _ _ _ _ _ _ _ _ _ _ _ PP)
      as PPA.
    rewrite EPD in HC0. cbn [fst snd] in HC0.
    (* the rest of the input (the file name, on the file path) within the cap: plan_decode keeps a suffix *)
    assert (RL : Z.of_nat (length rest) <= 2 ^ 29).
    { pose proof (PDS (map (fun b => bv_unsigned b) bs)) as SF.
      rewrite EPD in SF. cbn [snd] in SF. destruct SF as (pre & EQ). apply (f_equal (@length Z)) in EQ.
      rewrite length_app, !length_map in EQ. lia. }
    pose proof (plan_decode_ok (map (fun b => bv_unsigned b) bs)) as POK. rewrite EPD in POK. cbn [fst] in POK.
    pose proof (plan_decode_iflush (map (fun b => bv_unsigned b) bs)) as IFK. rewrite EPD in IFK. cbn [fst] in IFK.
    cbv beta. apply (JM_ebind step nexit silent MR RT e MON).
    destruct (p_file pl0) eqn:PF; cbv iota in HC0.
    + (* streaming-file mode *)
      assert (HFC0 : fscost pl0 fuel (map (fun b => bv_unsigned b) rest) <= kcr - pcost) by lia.
      eapply JM_mono.
      * apply (MFK (kcr - pcost) rrm fuel c s m sp gp tp lo bs pl0 rest ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s' ms'
                 Σ'); try assumption.
        (* the file cut's callees sit 16 bytes higher than the whole cut's (rt_xmalloc's frame) *)
        intros k. specialize (CS k). lia.
      * intros r s'' Σ'' ms'' H. apply (JM_eret step nexit silent MR RT e MON JMEVT). eapply evt_mono; [exact H|].
        intros ms3 (H3 & G3). split; [apply mm_m3BJK; exact H3|].
        exact (envGk_monoL (kcr - pcost - fscost pl0 fuel (map (fun b => bv_unsigned b) rest))
                 (kcr - hcost fuel (map (fun b => bv_unsigned b) bs)) rrm Σ'' c s'' (ms_mem ms3) [] sp tp lo
                 ltac:(lia) G3).
    + (* whole-file mode: the one-shot pass, then the in-memory stream *)
      pose proof (HM0 pl0 fuel (map (fun b => bv_unsigned b) rest)) as HM00.
      assert (HWC0 : wcost pl0 (map (fun b => bv_unsigned b) rest) <= kcr - pcost) by lia.
      apply (MWK (kcr - pcost) rrm _ (mstream_mem e z pl0 fuel (map (fun b => bv_unsigned b) rest)) _ c s m sp gp tp lo
               bs pl0 rest (lfb_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) s' ms' Σ'); try assumption.
      { (* KFIX F1: the saved registers are the entry's, so harn_sv_ok holds by its witnesses *)
        exists ra, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11. split; [reflexivity| exact HENT]. }
      intros st3 Σ3 ms3 P N RI CINP EG3.
      assert (HMC0 : mscost pl0 fuel (map (fun b => bv_unsigned b) rest)
                     <= kcr - pcost - wcost pl0 (map (fun b => bv_unsigned b) rest)) by lia.
      eapply JM_mono.
      * apply (MMK (kcr - pcost - wcost pl0 (map (fun b => bv_unsigned b) rest)) rrm fuel c s m sp gp tp lo pl0 P N rest
                 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st3 ms3 Σ3); assumption.
      * intros r s'' Σ'' ms'' H. apply (JM_eret step nexit silent MR RT e MON JMEVT). eapply evt_mono; [exact H|].
        intros ms4 (H4 & G4). split; [apply mm_m3BJK; exact H4|].
        exact (envGk_monoL (kcr - pcost - wcost pl0 (map (fun b => bv_unsigned b) rest)
                              - mscost pl0 fuel (map (fun b => bv_unsigned b) rest))
                 (kcr - hcost fuel (map (fun b => bv_unsigned b) bs)) rrm Σ'' c s'' (ms_mem ms4) [] sp tp lo
                 ltac:(lia) G4).
Qed.

End M3CompJKB.
