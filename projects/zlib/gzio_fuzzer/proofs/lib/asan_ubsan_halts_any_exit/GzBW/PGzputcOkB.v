(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac Arr SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall GzZFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzKeepB WalkB KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzLeafB GzWalkAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import KitBW. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzCreditA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzWriteContractsB PGzzeroB PGzwriteB PGzputcB. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import PGzputcAE.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** GzB/GzReadKitB's [pg_cb1A] over bsegs. *)
Lemma pg_cb1A : forall m a b, rw_cells bsegs m a [CB 1 [b]] -> rw_cells bsegs m a [C1 b].
Proof. intros m a b [[_ Hb] Hw]. split; [split; [exact (conj I I)| exact Hb]| exact Hw]. Qed.

Section Head.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis SM0 : stack_malloc_contract RT 0.
Variables (Σ : rts RT) (PMc : Model -> Prop).
Variables (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem).
Variables (usp lo : Z).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis HA0 : ART RT Σ m.
Hypothesis MI0 : mem_inv bsegs m.
Hypothesis STK0 : stk bsegs m lo usp.
Hypothesis LOU : lo + 112 + RT_STACK <= usp.
Hypothesis USPH : usp + 16 <= USTACK_TOP.
Hypothesis USP16 : usp mod 16 = 0.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis FRMAX : (length (rt_frames RT Σ) < FRAMES_MAX)%nat.
Hypothesis CRED : 1 <= rt_credit RT Σ.
Hypothesis TPA : tp = wz TP_A.

(** What the head leaves at the NULL test: the runtime with the fake frame [f] pushed, the frame from [sp1] (its
    slot at [sp1 + 16] holding [f]) and the saved registers at [usp - 72], the fake frame's descriptor and the local
    byte's shadow, and the client's memory at [Σ] unchanged. *)
Definition GPC_H (Σ1 : rts RT) (sp1 f : Z) (m3 : mem) : Prop :=
  rt_frames RT Σ1 = (f, 0%nat) :: rt_frames RT Σ /\ rt_live RT Σ1 = rt_live RT Σ /\ rt_sp0 RT Σ1 = rt_sp0 RT Σ
  /\ rt_vsh RT Σ1 = rt_vsh RT Σ
  /\ rt_credit RT Σ1 = rt_credit RT Σ - 1
  /\ ART RT Σ1 m3 /\ mem_inv bsegs m3 /\ wmono bsegs m m3
  /\ (sp1 = usp - 96 \/ sp1 = usp - 112) /\ sp1 mod 32 = 0
  /\ 0 < f /\ f mod 64 = 0 /\ f + 64 <= rt_sp0 RT Σ - STACK_WIN /\ (f + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= f)
  /\ stk bsegs m3 lo sp1
  /\ (exists j0 jg, rw_cells bsegs m3 sp1 [CB 16 j0; C8 (wz f)]
                   /\ rw_cells bsegs m3 (sp1 + 24) [CB (Z.to_nat (usp + -72 - (sp1 + 24))) jg])
  /\ rw_cells bsegs m3 (usp + -72) (gpc_saved ra s0 s1 s2 s3 s4 s5 s6 s7)
  /\ (exists str, rw_cells bsegs m3 f (ggc_hd GPC_B str)) /\ rw_cells bsegs m3 (f ≫ 3 + 2147450880) ggc_sh
  /\ agree_on (aclient (rt_live RT Σ) (rt_frames RT Σ) usp) m m3.

Lemma gpc_head : forall t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                         s10 s11 t3 t4 t5 t6 F fc GPC_B m)))
    (fun cf => exists (Σ1 : rts RT) (sp1 f : Z) (m3 : mem) (str : Z) (t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word) F',
       (* 1.4 (the re-walked PGzputcB): s2 := f, s3 := c (a1), s4 := the state (a0), s5 := f, s6 := shad f,
          s7 := SHB; a0 = -1, a1 = str, a2 = GPC_B, a3 = -13 (1.3.1: a0 = f .. a4 = -13, s2 = c, s3 = state, s6 = SHB) *)
       ASTA RT Σ1 PMc (eq (MS (mkR (wz GPC_RA1) (wz sp1) gp tp t0' t1' t2' (wz usp) (wz sp1) (wz (-1)) (wz str)
                                   (wz GPC_B) (wz (-13)) a4' a5' a6' a7' (wz f) a1 a0 (wz f) (wz (f ≫ 3 + 2147450880)) (wz SHB)
                                   s8 s9 s10 s11 t3' t4' t5' t6')
                              F' (wz GPC_D) fc None m3 (seg_rom bsegs))) cf
       /\ GPC_H Σ1 sp1 f m3).
Proof.
  intros. intros T c Hc Hk.
  pose proof (af_sp0_range RT AF Σ m HA0) as SP0R. pose proof (af_sp0_win RT AF Σ m HA0) as SPW.
  assert (A32 : usp mod 32 = 0 \/ usp mod 32 = 16) by (clear - USP16; Z.div_mod_to_equations; lia).
  assert (EUSP : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; ul).
  assert (CC : client_consts m) by exact (af_client_consts RT AF Σ m HA0).
  assert (LOS : 0x7fff7f800000 <= lo) by ul.

  assert (MID : forall (sp1 : Z) (m1 : mem) (j0 jx jg : list byte),
    (sp1 = usp - 96 \/ sp1 = usp - 112) -> sp1 mod 32 = 0 ->
    munch [(sp1, usp)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 -> stk bsegs m1 lo sp1 ->
    rw_cells bsegs m1 sp1 [CB 16 j0; CB 8 jx] -> rw_cells bsegs m1 (sp1 + 24) [CB (Z.to_nat (usp + -72 - (sp1 + 24))) jg] ->
    rw_cells bsegs m1 (usp + -72) (gpc_saved ra s0 s1 s2 s3 s4 s5 s6 s7) ->
    forall cf, ASTA RT Σ PMc (eq (entry_st (wz GPC_RA1) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz 64) (wz 0xd1d78)
                                   (wz 1) a3 a4 a5 a6 a7 s2 a1 a0 s5 s6 (wz SHB) s8 s9 s10 s11 t3 t4 t5 t6 F fc
                                   (e_stack_malloc 0) m1)) cf ->
    rz bsegs cf T).
  { intros sp1 m1 j0 jx jg HSP SP32 MU1 WM1 MI1 ST1 SL1 GAP1 SAV1 cf Hcf. clear A32.
    assert (EUB : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; ul).
    assert (ART1 : ART RT Σ m1).
    { apply (af_frame RT AF Σ m m1 sp1 HA0 ltac:(ul)); [| exact WM1]. intros a Ha. apply MU1. cbn [outside]. split; [| exact I].
      intros R. apply Ha. left. ul. }
    eapply (cps_realizes bsegs _ _ _ cf).
    { eapply (SM0 Σ PMc (wz GPC_RA1) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz 64) (wz 0xd1d78) (wz 1) a3 a4 a5 a6 a7
                s2 a1 a0 s5 s6 (wz SHB) s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 lo FDO MST).
      - left; reflexivity.
      - rewrite TPA. reflexivity.
      - exact FRMAX.
      - exact CRED.
      - exact ART1.
      - exact MI1.
      - unfold call_ok. rewrite EUB. split; [exact ST1|]. split; [exact LOW|]. split; [ul|]. split; [ul|].
        clear - SP32. Z.div_mod_to_equations. lia. }
    { exact Hcf. }
    intros cf2 (Σ1 & f & Hc2 & FRS1 & LV1 & SP1 & VS1 & CR1 & F0' & F64 & FUT).
    destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PR2 & WF2 & WS2) & Hc2').
    clear Hc2.
    destruct RS2 as (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F2 & ->).
    rewrite EUB in ST2, PR2.
    change (fs_size 0) with 64 in WF2, WS2, FUT. change (64 - 8) with 56 in WF2. change (64 / 8) with 8 in WS2.
    assert (INF : In (f, 0%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
    pose proof (af_frames_range RT AF Σ1 m2 f 0 ART2 INF) as (_ & FR1' & _ & FRA).
    change (fs_size 0) with 64 in FR1', FRA. rewrite SP1 in FR1'.
    pose proof (af_frames_hi RT AF Σ1 m2 f 0 ART2 INF) as FPL. change (fs_size 0) with 64 in FPL.

    set (AC := aclient (rt_live RT Σ) (rt_frames RT Σ) usp).
    assert (ACL : forall x, AC x -> usp <= x \/ x < lo).
    { intros x Hx. exact (aclient_low' RT AF Σ m _ _ usp lo x HA0 LOW (fun e H => H) (fun e H => H) Hx). }
    assert (AG01 : agree_on AC m m1).
    { apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn [outside]. split; [| exact I]. destruct (ACL x Hx); ul. }
    assert (AG12 : agree_on AC m1 m2).
    { apply (agree_of_pres _ _ _ _ _ _ PR2). intros x Hx.
      apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) usp); [exact Hx| intros e He; exact He| intros e He; exact He| lia]. }

    destruct (wr_at_rw_CB m2 f 24 (wr_at_sub m2 f 56 f 24 WF2 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jh & HDR).
    destruct (wr_at_rw_CB m2 (shad f) 8 WS2 ltac:(lia)) as (js8 & SHF).
    change (Z.to_nat 24) with 24%nat in HDR. change (Z.to_nat 8) with 8%nat in SHF.
    assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    unfold shad, SHB in SHF. rewrite <- E3 in SHF.
    assert (STKL : forall y, sp1 <= y < usp -> aclient (rt_live RT Σ) (rt_frames RT Σ) sp1 y) by (intros y Hy; left; ul).
    assert (SL2 : rw_cells bsegs m2 sp1 [CB 16 j0; CB 8 jx]).
    { apply (rw_cells_agree_nw bsegs m1 m2 _ _ SL1). apply (agree_of_pres _ _ _ _ _ _ PR2). intros y Hy. apply STKL.
      cbn [cells_size csize Nat.add] in Hy. lia. }
    assert (GAP2 : rw_cells bsegs m2 (sp1 + 24) [CB (Z.to_nat (usp + -72 - (sp1 + 24))) jg]).
    { apply (rw_cells_agree_nw bsegs m1 m2 _ _ GAP1). apply (agree_of_pres _ _ _ _ _ _ PR2). intros y Hy. apply STKL.
      cbn [cells_size csize] in Hy. rewrite Nat.add_0_r, Z2Nat.id in Hy by lia. lia. }
    assert (SAV2 : rw_cells bsegs m2 (usp + -72) (gpc_saved ra s0 s1 s2 s3 s4 s5 s6 s7)).
    { apply (rw_cells_agree_nw bsegs m1 m2 _ _ SAV1). apply (agree_of_pres _ _ _ _ _ _ PR2). intros y Hy. apply STKL.
      unfold gpc_saved in Hy. cbn [cells_size csize Nat.add] in Hy. lia. }
    change [CB 16 j0; CB 8 jx] with ([CB 16 j0] ++ [CB 8 jx]) in SL2.
    apply rw_cells_app in SL2 as (SLa & SLb). cbn [cells_size csize Nat.add] in SLb. change (Z.of_nat 16) with 16 in SLb.

    eapply (cps_realizes bsegs _ _ T cf2). 2: exact Hc2'.
    { eapply (asta_evt' RT AF Σ1 PMc _ _ MST). intros ms0 <-.
      replace (ret_pc (wz GPC_RA1)) with (wz GPC_RA1) by (symmetry; apply ret_pc_even; unfold GPC_RA1; lia).
      exact (gzputc_wfr sp1 usp f gp tp w0 w1 w2 e1 e2 e3 e4 e5 e6 e7 s2 a1 a0 s5 s6 s8 s9 s10 s11 w3 w4 w5 w6 F2 fc m2
               jx jh js8 F0' F64 ltac:(ul) SP32 ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul) FPL SLb HDR SHF MI2). }
    cbv beta. intros cf3 Hc3.
    destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & (m3 & str & -> & MU3 & WM3 & MI3 & SLb3 & HDR3 & SHF3) & Hc3').
    clear Hc3.
    assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; ul]).
    assert (Hf8 : 8 * (f ≫ 3) <= f < 8 * (f ≫ 3) + 8) by (rewrite E3; Z.div_mod_to_equations; lia).
    assert (ART3 : ART RT Σ1 m3).
    { apply (ART_of_munch RT AF Σ1 m2 m3 _ lo ART2 ltac:(rewrite SP1; exact LOW) MU3 WM3).
      apply wclient_cons; [intros x Hx; left; ul|].
      apply wclient_cons; [intros x Hx; right; right; right; left; exists f, 0%nat; split; [exact INF| change (fs_size 0) with 64; lia]|].
      apply wclient_cons; [| apply wclient_nil].
      intros x Hx; right; right; right; right; exists f, 0%nat; split; [exact INF|].
      change (fs_size 0) with 64. rewrite (shad_add f 64) by lia. change (64 / 8) with 8. unfold shad, SHB. rewrite <- E3. lia. }
    assert (AG23 : agree_on AC m2 m3).
    { apply (agree_of_munch _ _ _ _ MU3). intros x Hx. cbn [outside].
      destruct (newframe_apart RT AF Σ Σ1 m2 f 0 usp x ART2 FRS1 LV1 SP1 ltac:(ul) Hx) as [N1 N2].
      change (fs_size 0) with 64 in N1, N2. rewrite (shad_add f 64) in N2 by lia. change (64 / 8) with 8 in N2.
      unfold shad, SHB in N2. rewrite <- E3 in N2.
      destruct (ACL x Hx) as [K|K]; clear - N1 N2 K HSP LOU; repeat split; ul. }
    assert (AG03 : agree_on AC m m3) by (eapply agree_trans; [eapply agree_trans; [exact AG01| exact AG12]| exact AG23]).
    assert (SLa3 : rw_cells bsegs m3 sp1 [CB 16 j0]).
    { eapply (rw_cells_transport bsegs _ m2 m3); [exact SLa| exact MU3| exact WM3|]. cbn [cells_size csize Nat.add disjoint_from]. ul. }
    assert (GAP3 : rw_cells bsegs m3 (sp1 + 24) [CB (Z.to_nat (usp + -72 - (sp1 + 24))) jg]).
    { eapply (rw_cells_transport bsegs _ m2 m3); [exact GAP2| exact MU3| exact WM3|]. cbn [cells_size csize disjoint_from].
      rewrite Nat.add_0_r, Z2Nat.id by lia. ul. }
    assert (SAV3 : rw_cells bsegs m3 (usp + -72) (gpc_saved ra s0 s1 s2 s3 s4 s5 s6 s7)).
    { eapply (rw_cells_transport bsegs _ m2 m3); [exact SAV2| exact MU3| exact WM3|]. unfold gpc_saved.
      cbn [cells_size csize Nat.add disjoint_from]. ul. }
    assert (STK3 : stk bsegs m3 lo sp1) by (eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn [disjoint_from]; ul]).
    apply Hk. exists Σ1, sp1, f, m3, str, w0, w1, w2, e4, e5, e6, e7, w3, w4, w5, w6, F2. split; [exact Hc3'|].
    unfold GPC_H. split; [exact FRS1|]. split; [exact LV1|]. split; [exact SP1|]. split; [exact VS1|]. split; [exact CR1|].
    split; [exact ART3|]. split; [exact MI3|]. split; [eapply wmono_trans; [eapply wmono_trans; [exact WM1| exact WM2]| exact WM3]|].
    split; [exact HSP|]. split; [exact SP32|]. split; [exact F0'|]. split; [exact F64|]. split; [ul|].
    split; [exact FPL|]. split; [exact STK3|].
    split; [exists j0, jg; split; [apply (proj2 (rw_cells_app m3 sp1 [CB 16 j0] [C8 (wz f)])); split; [exact SLa3|];
                                    cbn [cells_size csize Nat.add]; change (Z.of_nat 16) with 16; exact SLb3| exact GAP3]|].
    split; [exact SAV3|]. split; [exists str; exact HDR3|]. split; [exact SHF3| exact AG03]. }

  destruct A32 as [A32|A32].
  - pose proof (gzputc_wpro0 usp lo ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  F fc m STK0 ltac:(ul) LOS ltac:(ul) A32 CC MI0) as W.
    eapply (cps_realizes bsegs _ _ T c (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : _ = ms0) => eq_ind _ (evt bsegs _) W ms0 E)) Hc).
    intros cf1 Hc1. destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & j1 & j2 & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1').
    clear Hc1 W.
    change (rw_cells bsegs m1 (usp + -96) (([] ++ [C8 (wz 0); CB 8 j1] ++ [CB 8 j2]) ++ gpc_saved ra s0 s1 s2 s3 s4 s5 s6 s7))
      in FR1.
    apply rw_cells_app in FR1 as (FRa & SAV1). cbn [cells_size csize Nat.add app] in SAV1.
    replace (usp + -96 + Z.of_nat 24) with (usp + -72) in SAV1 by lia.
    apply (rw_cells_merge bsegs m1 _ [] [C8 (wz 0); CB 8 j1] [CB 8 j2]) in FRa.
    cbn [app cells_size csize cells_bytes cbytes Nat.add] in FRa.
    replace (usp - 96) with (usp + -96) in MU1 by lia.
    apply (MID (usp + -96) m1 _ j2 [] ltac:(lia) ltac:(clear - A32; Z.div_mod_to_equations; lia) MU1 WM1 MI1 ST1 FRa);
      [| exact SAV1| exact Hc1'].
    replace (Z.to_nat (usp + -72 - (usp + -96 + 24))) with 0%nat by lia. apply rw_cells_CB0; ul.
  - pose proof (gzputc_wpro16 usp lo ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  F fc m STK0 ltac:(ul) LOS ltac:(ul) A32 CC MI0) as W.
    eapply (cps_realizes bsegs _ _ T c (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : _ = ms0) => eq_ind _ (evt bsegs _) W ms0 E)) Hc).
    intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & jg0 & j1 & j2 & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1').
    clear Hc1 W.
    change (rw_cells bsegs m1 (usp + -112)
              ([CB 16 jg0] ++ (([C8 (wz 0)] ++ [CB 8 j1; CB 8 j2]) ++ gpc_saved ra s0 s1 s2 s3 s4 s5 s6 s7))) in FR1.
    apply rw_cells_app in FR1 as (FRa & FR1). cbn [cells_size csize Nat.add] in FR1.
    replace (usp + -112 + Z.of_nat 16) with (usp + -112 + 16) in FR1 by lia.
    apply rw_cells_app in FR1 as (FRb & SAV1). cbn [cells_size csize Nat.add app] in SAV1.
    replace (usp + -112 + 16 + Z.of_nat 24) with (usp + -72) in SAV1 by lia.
    apply rw_cells_app in FRb as (FRb & GAP1). cbn [cells_size csize Nat.add] in GAP1.
    replace (usp + -112 + 16 + Z.of_nat 8) with (usp + -112 + 24) in GAP1 by lia.
    apply (rw_cells_merge bsegs m1 _ [] [CB 8 j1; CB 8 j2] []) in GAP1.
    cbn [app cells_size csize cells_bytes cbytes Nat.add] in GAP1.
    pose proof (rw_C8_CB m1 _ _ FRb) as FRb'.
    assert (SL1 : rw_cells bsegs m1 (usp + -112) [CB 16 jg0; CB 8 (cells_bytes [C8 (wz 0)])]).
    { apply (proj2 (rw_cells_app m1 (usp + -112) [CB 16 jg0] [CB 8 (cells_bytes [C8 (wz 0)])])). split; [exact FRa|].
      cbn [cells_size csize Nat.add]. change (Z.of_nat 16) with 16. exact FRb'. }
    replace (usp - 112) with (usp + -112) in MU1 by lia.
    apply (MID (usp + -112) m1 _ _ (cells_bytes [CB 8 j1; CB 8 j2]) ltac:(lia)
             ltac:(clear - A32; Z.div_mod_to_equations; lia) MU1 WM1 MI1 ST1 SL1); [| exact SAV1| exact Hc1'].
    replace (Z.to_nat (usp + -72 - (usp + -112 + 24))) with 16%nat by lia. exact GAP1.
Qed.

End Head.

(** The tail: from the body's end (B: GPC_E), the release's first half, the frame's release in the runtime
    ([af_frame_release]: its flag byte), the second half, to gzputc's return, at the runtime with the frame popped
    ([ggc_tail] with gzputc's registers: the result in a1, the fake frame in s4, its shadow in s5). *)
Section Tail.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ2 : rts RT) (PMc : Model -> Prop).
Variables (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 : word).
Variables (usp lo f : Z) (fr : list (Z * nat)).
Hypothesis MST : mat_stable PMc.
Hypothesis FRS2 : rt_frames RT Σ2 = (f, 0%nat) :: fr.
Hypothesis LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo.
Hypothesis LOU : lo + 112 + RT_STACK <= usp.
Hypothesis USPH : usp + 16 <= USTACK_TOP.
Hypothesis F0 : 0 < f.
Hypothesis F64 : f mod 64 = 0.
Hypothesis FLO : f + 64 <= lo.
Hypothesis FPL : f + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= f.

(* 1.4 (the re-walked wep1 / wep2): the result v is in a0 (1.3.1: a1, with f in a0); f sits in s2 and s5,
   its shadow in s6 (1.3.1: s4, s5); a1 leaves as the flag pointer fl (1.3.1: v). *)
Lemma gpc_tail : forall (v ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m4 : mem) (jh js : list byte),
  ART RT Σ2 m4 -> mem_inv bsegs m4 ->
  rw_cells bsegs m4 f [CB 8 jh] -> rw_cells bsegs m4 (f ≫ 3 + 2147450880) [CB 8 js] ->
  rw_cells bsegs m4 (usp + -72) (gpc_saved cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7) ->
  cps bsegs (ASTA RT Σ2 PMc (eq (MS (mkR ra sp gp tp t0 t1 t2 (wz usp) s1 v a1 a2 a3 a4 a5 a6 a7 (wz f) s3 s4 (wz f)
                                         (wz (f ≫ 3 + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                    F (wz GPC_E) fc None m4 (seg_rom bsegs))))
    (fun cf => exists (Σ3 : rts RT) (m6 : mem) (fl : Z),
       ASTA RT Σ3 PMc (eq (MS (mkR cra (wz usp) gp tp t0 t1 t2 cs0 cs1 v (wz fl) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6
                                   cs7 s8 s9 s10 s11 t3 t4 t5 t6)
                              F (ret_pc cra) fc None m6 (seg_rom bsegs))) cf
       /\ rt_frames RT Σ3 = fr /\ rt_live RT Σ3 = rt_live RT Σ2 /\ rt_sp0 RT Σ3 = rt_sp0 RT Σ2
       /\ rt_vsh RT Σ3 = rt_vsh RT Σ2
       /\ rt_credit RT Σ3 = rt_credit RT Σ2
       /\ ART RT Σ3 m6 /\ mem_inv bsegs m6 /\ wmono bsegs m4 m6
       /\ munch [(f, f + 8); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8); (fl, fl + 1)] m4 m6
       /\ ~ aclient (rt_live RT Σ2) (rt_frames RT Σ2) USTACK_TOP fl /\ 0 < fl /\ fl + 1 <= rt_sp0 RT Σ2 - STACK_WIN
       /\ rw_cells bsegs m6 (usp + -72) (gpc_saved cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7)).
Proof.
  intros until js. intros ART4 MI4 HD4 SH4 SAV4. intros T c Hc Hk.
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (af_sp0_range RT AF Σ2 m4 ART4) as SP0R. pose proof (af_sp0_win RT AF Σ2 m4 ART4) as SPW.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; ul]).
  assert (INF : In (f, 0%nat) (rt_frames RT Σ2)) by (rewrite FRS2; left; reflexivity).
  eapply (cps_realizes bsegs _ _ T c). 2: exact Hc.
  { eapply (asta_evt' RT AF Σ2 PMc _ _ MST). intros ms0 <-.
    exact (gzputc_wep1 f v ra sp gp tp t0 t1 t2 (wz usp) s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m4
             jh js F0 F64 ltac:(ul) FPL HD4 SH4 MI4). }
  (* the walk's end *)
  cbv beta. intros c5 Hc5.
  destruct (ASTA_unpack RT Σ2 _ _ c5 Hc5) as (ms5 & (m5 & -> & MU5 & WM5 & MI5 & HD5 & SH5) & Hc5'). clear Hc5.
  assert (ART5 : ART RT Σ2 m5).
  { apply (ART_of_munch RT AF Σ2 m4 m5 _ lo ART4 LOW2 MU5 WM5).
    apply wclient_cons; [intros x Hx; right; right; right; left; exists f, 0%nat; split; [exact INF| change (fs_size 0) with 64; lia]|].
    apply wclient_cons; [| apply wclient_nil].
    intros x Hx; right; right; right; right; exists f, 0%nat; split; [exact INF|].
    change (fs_size 0) with 64. rewrite (shad_add f 64) by lia. change (64 / 8) with 8. unfold shad, SHB. rewrite <- E3. lia. }
  destruct (af_frame_release RT AF Σ2 m5 f 0 fr ART5 FRS2) as (Σ3 & fl & FL1 & FLN & FL0 & FLH & RF & CONT).
  change (fs_size 0) with 64 in RF. replace (f + 64 - 8) with (f + 56) in RF by lia.
  assert (SAV5 : rw_cells bsegs m5 (usp + -72) (gpc_saved cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7)).
  { eapply (rw_cells_transport bsegs _ m4 m5); [exact SAV4| exact MU5| exact WM5|]. unfold gpc_saved.
    cbn [cells_size csize Nat.add disjoint_from]. ul. }
  eapply (cps_realizes bsegs _ _ T c5). 2: exact Hc5'.
  { eapply (asta_evt' RT AF Σ2 PMc _ _ MST). intros ms0 <-.
    exact (gzputc_wep2 f fl usp v cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 ra sp gp tp t0 t1 t2 s1 (wz (-11)) a2 a3 a4 a5 a6 a7
             s3 s4 (wz f) (wz (f ≫ 3 + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5 (Z_to_bv 8 1)
             F0 ltac:(ul) FL0 ltac:(ul) ltac:(ul) RF FL1 SAV5 MI5). }
  (* the return *)
  cbv beta. intros c6 Hc6.
  destruct (ASTA_unpack RT Σ2 _ _ c6 Hc6) as (ms6 & (m6 & -> & MU6 & WM6 & MI6 & FL6 & SAV6) & Hc6'). clear Hc6.
  destruct (CONT m6 MU6 WM6 FL6) as (ART6 & FRS3 & LV3 & SP3 & VS3 & CR3 & AL3 & ARTM3).
  apply Hk. exists Σ3, m6, fl.
  split; [exact (ASTA_switch RT Σ2 Σ3 PMc _ _ Hc6' AL3 ARTM3)|].
  split; [exact FRS3|]. split; [exact LV3|]. split; [exact SP3|]. split; [exact VS3|]. split; [exact CR3|].
  split; [exact ART6|]. split; [exact MI6|]. split; [exact (wmono_trans bsegs _ _ _ WM5 WM6)|].
  split.
  { intros a Ha. cbn [outside] in Ha. destruct Ha as (O1 & O2 & O3 & _).
    rewrite (MU6 a ltac:(cbn [outside]; split; [exact O3| exact I])).
    apply MU5. cbn [outside]. split; [exact O1|]. split; [exact O2| exact I]. }
  split; [exact FLN|]. split; [exact FL0|]. split; [exact FLH| exact SAV6].
Qed.

Lemma gpc_tailw : forall (v ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m4 : mem) (jh js : list byte),
  ART RT Σ2 m4 -> mem_inv bsegs m4 ->
  rw_cells bsegs m4 f [CB 8 jh] -> rw_cells bsegs m4 (f ≫ 3 + 2147450880) [CB 8 js] ->
  rw_cells bsegs m4 (usp + -72) (gpc_saved cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7) ->
  cps bsegs (ASTA RT Σ2 PMc (eq (MS (mkR ra sp gp tp t0 t1 t2 (wz usp) s1 v a1 a2 a3 a4 a5 a6 a7 (wz f) s3 s4 (wz f)
                                         (wz (f ≫ 3 + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                    F (wz GPC_EW) fc None m4 (seg_rom bsegs))))
    (fun cf => exists (Σ3 : rts RT) (m6 : mem) (fl : Z),
       ASTA RT Σ3 PMc (eq (MS (mkR cra (wz usp) gp tp t0 t1 t2 cs0 cs1 v (wz fl) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6
                                   cs7 s8 s9 s10 s11 t3 t4 t5 t6)
                              F (ret_pc cra) fc None m6 (seg_rom bsegs))) cf
       /\ rt_frames RT Σ3 = fr /\ rt_live RT Σ3 = rt_live RT Σ2 /\ rt_sp0 RT Σ3 = rt_sp0 RT Σ2
       /\ rt_vsh RT Σ3 = rt_vsh RT Σ2
       /\ rt_credit RT Σ3 = rt_credit RT Σ2
       /\ ART RT Σ3 m6 /\ mem_inv bsegs m6 /\ wmono bsegs m4 m6
       /\ munch [(f, f + 8); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8); (fl, fl + 1)] m4 m6
       /\ ~ aclient (rt_live RT Σ2) (rt_frames RT Σ2) USTACK_TOP fl /\ 0 < fl /\ fl + 1 <= rt_sp0 RT Σ2 - STACK_WIN
       /\ rw_cells bsegs m6 (usp + -72) (gpc_saved cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7)).
Proof.
  intros until js. intros ART4 MI4 HD4 SH4 SAV4. intros T c Hc Hk.
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (af_sp0_range RT AF Σ2 m4 ART4) as SP0R. pose proof (af_sp0_win RT AF Σ2 m4 ART4) as SPW.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; ul]).
  assert (INF : In (f, 0%nat) (rt_frames RT Σ2)) by (rewrite FRS2; left; reflexivity).
  eapply (cps_realizes bsegs _ _ T c). 2: exact Hc.
  { eapply (asta_evt' RT AF Σ2 PMc _ _ MST). intros ms0 <-.
    exact (gzputc_wep1w f v ra sp gp tp t0 t1 t2 (wz usp) s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m4
             jh js F0 F64 ltac:(ul) FPL HD4 SH4 MI4). }
  (* the walk's end *)
  cbv beta. intros c5 Hc5.
  destruct (ASTA_unpack RT Σ2 _ _ c5 Hc5) as (ms5 & (m5 & -> & MU5 & WM5 & MI5 & HD5 & SH5) & Hc5'). clear Hc5.
  assert (ART5 : ART RT Σ2 m5).
  { apply (ART_of_munch RT AF Σ2 m4 m5 _ lo ART4 LOW2 MU5 WM5).
    apply wclient_cons; [intros x Hx; right; right; right; left; exists f, 0%nat; split; [exact INF| change (fs_size 0) with 64; lia]|].
    apply wclient_cons; [| apply wclient_nil].
    intros x Hx; right; right; right; right; exists f, 0%nat; split; [exact INF|].
    change (fs_size 0) with 64. rewrite (shad_add f 64) by lia. change (64 / 8) with 8. unfold shad, SHB. rewrite <- E3. lia. }
  destruct (af_frame_release RT AF Σ2 m5 f 0 fr ART5 FRS2) as (Σ3 & fl & FL1 & FLN & FL0 & FLH & RF & CONT).
  change (fs_size 0) with 64 in RF. replace (f + 64 - 8) with (f + 56) in RF by lia.
  assert (SAV5 : rw_cells bsegs m5 (usp + -72) (gpc_saved cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7)).
  { eapply (rw_cells_transport bsegs _ m4 m5); [exact SAV4| exact MU5| exact WM5|]. unfold gpc_saved.
    cbn [cells_size csize Nat.add disjoint_from]. ul. }
  eapply (cps_realizes bsegs _ _ T c5). 2: exact Hc5'.
  { eapply (asta_evt' RT AF Σ2 PMc _ _ MST). intros ms0 <-.
    exact (gzputc_wep2 f fl usp v cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 ra sp gp tp t0 t1 t2 s1 (wz (-11)) a2 a3 a4 a5 a6 a7
             s3 s4 (wz f) (wz (f ≫ 3 + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5 (Z_to_bv 8 1)
             F0 ltac:(ul) FL0 ltac:(ul) ltac:(ul) RF FL1 SAV5 MI5). }
  (* the return *)
  cbv beta. intros c6 Hc6.
  destruct (ASTA_unpack RT Σ2 _ _ c6 Hc6) as (ms6 & (m6 & -> & MU6 & WM6 & MI6 & FL6 & SAV6) & Hc6'). clear Hc6.
  destruct (CONT m6 MU6 WM6 FL6) as (ART6 & FRS3 & LV3 & SP3 & VS3 & CR3 & AL3 & ARTM3).
  apply Hk. exists Σ3, m6, fl.
  split; [exact (ASTA_switch RT Σ2 Σ3 PMc _ _ Hc6' AL3 ARTM3)|].
  split; [exact FRS3|]. split; [exact LV3|]. split; [exact SP3|]. split; [exact VS3|]. split; [exact CR3|].
  split; [exact ART6|]. split; [exact MI6|]. split; [exact (wmono_trans bsegs _ _ _ WM5 WM6)|].
  split.
  { intros a Ha. cbn [outside] in Ha. destruct Ha as (O1 & O2 & O3 & _).
    rewrite (MU6 a ltac:(cbn [outside]; split; [exact O3| exact I])).
    apply MU5. cbn [outside]. split; [exact O1|]. split; [exact O2| exact I]. }
  split; [exact FLN|]. split; [exact FL0|]. split; [exact FLH| exact SAV6].
Qed.

End Tail.

(** The contract: gzputc's walk between head and tail, by its model path. *)
(** 1.4: errno's cell (musl's TLS word at TP_A - 164) is the client's static memory, so the release's flag
    byte (never the client's) misses it. *)
Lemma gpc_errno_static : forall x, TP_A - 164 <= x < TP_A - 160 -> client_static x.
Proof.
  intros x Hx. unfold TP_A in Hx. split.
  - exists 0x6043d0, 0x6265f8. split; [cbn [CLIENT_STATIC In]; right; right; right; left; reflexivity| lia].
  - intros (lo' & hi' & Hin & Hr). unfold RT_STATIC in Hin. cbn [In] in Hin.
    repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; lia|]). exact Hin.
Qed.

(** 1.4: the head's pad0 bytes at offset 8 are again's (GzBW/PGzflushB's [pad0_len_le] / [pad0_again], word
    for word). *)
Lemma gpc_pad0_len_le : forall {ptr DS IS : Type} (g : gzst ptr DS IS) (pad0 : list byte),
  (length (pad0_14 g pad0) <= 16)%nat.
Proof.
  intros ptr DS IS g pad0. unfold pad0_14. rewrite !length_app, length_le4, length_firstn.
  destruct (g_mode g =? GZ_READ); [rewrite length_le4| rewrite length_firstn]; rewrite length_firstn; lia.
Qed.

Lemma gpc_pad0_again : forall {ptr DS IS : Type} (g : gzst ptr DS IS) (pad0 : list byte),
  length (firstn 4 (skipn 12 (pad0_14 g pad0))) = 4%nat ->
  firstn 4 (skipn 8 (pad0_14 g pad0)) = le4 (Z_to_bv 64 (g_again g)).
Proof.
  intros ptr DS IS g pad0 H0.
  assert (H : length (pad0_14 g pad0) = 16%nat).
  { pose proof (gpc_pad0_len_le g pad0). rewrite length_firstn, length_skipn in H0. lia. }
  clear H0. unfold pad0_14 in *.
  set (A1 := firstn 4 pad0) in *.
  set (M := if g_mode g =? GZ_READ then le4 (Z_to_bv 64 (g_junk g)) else firstn 4 (skipn 4 pad0)) in *.
  set (R := firstn 4 (skipn 12 pad0)) in *.
  assert (LA : (length A1 <= 4)%nat) by (unfold A1; rewrite length_firstn; lia).
  assert (LM : (length M <= 4)%nat).
  { unfold M. destruct (g_mode g =? GZ_READ); [rewrite length_le4; lia| rewrite length_firstn; lia]. }
  assert (LR : (length R <= 4)%nat) by (unfold R; rewrite length_firstn; lia).
  rewrite !length_app, length_le4 in H.
  assert (LA' : length A1 = 4%nat) by lia.
  assert (LM' : length M = 4%nat) by lia.
  try rewrite <- !app_assoc. rewrite skipn_app, skipn_all2 by lia. rewrite LA'. cbn [app].
  change (8 - 4)%nat with 4%nat. rewrite skipn_app, skipn_all2 by lia. rewrite LM'. cbn [app].
  change (4 - 4)%nat with 0%nat. rewrite skipn_O.
  rewrite firstn_app, firstn_all2 by (rewrite length_le4; lia). rewrite length_le4.
  change (4 - 4)%nat with 0%nat. rewrite firstn_O, app_nil_r. reflexivity.
Qed.

Section Main.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis HlawA : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis SM0 : stack_malloc_contract RT 0.

Local Notation owned := (GzContracts.owned dblocks iblocks).

(** The finish: from the body's end, the tail, then the contract's post, at a credit [cr] with the refund [rf] ([ggc_finish] with gzputc's frame). The env comes back by [law_A_keep] from the entry ([Σ], [m]) and the current
    point ([Σ2], [m4]): the fake frame is fresh at [Σ], the flag byte is outside the client's memory at [Σ2]. *)
Lemma gpc_finish : forall (cr : Z) (rf : option G * Z -> Z) (lv : nat) (R : option G * Z -> St -> mem -> word -> Prop)
    (f0 : option G) (r : option G * Z) (s s' : St) (c : Cl) (Σ Σ2 : rts RT)
    (PMc : Model -> Prop) (mo0 : Model) (m m4 : mem) (fA lo : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' sp' t0 t1 t2 s1' a1 a2 a3 a4 a5 a6 a7 s3' s4' s7' t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32)
    (v : word) (jh js : list byte) (cf4 : config),
  fdfs_only PMc -> mat_stable PMc ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned f0) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo + 112 + RT_STACK <= bv_unsigned sp ->
  rt_frames RT Σ2 = (fA, 0%nat) :: rt_frames RT Σ -> rt_sp0 RT Σ2 = rt_sp0 RT Σ -> rt_vsh RT Σ2 = rt_vsh RT Σ ->
  rt_credit RT Σ - cr + rf r <= rt_credit RT Σ2 -> (length (rt_live RT Σ2) <= length (rt_live RT Σ) + lv)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ2) (owned f0) (owned (fst r)) ->
  0 < fA -> fA mod 64 = 0 -> fA + 64 <= rt_sp0 RT Σ - STACK_WIN -> (fA + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= fA) ->
  (forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) x -> ~ (fA <= x < fA + 64) /\ ~ (shad fA <= x < shad fA + 8)) ->
  ART RT Σ2 m4 -> mem_inv bsegs m4 ->
  env_A addr env cl_live cl_frames RT Σ2 c s' m4 (owned (fst r)) sp tp lo -> frame c s s' m m4 sp ERRNO_IV ->
  errno_cellA m4 ->
  stk bsegs m4 lo (bv_unsigned sp + -72) ->
  rw_cells bsegs m4 (bv_unsigned sp + -72) (gpc_saved ra s0 s1 s2 s3 s4 s5 s6 s7) ->
  rw_cells bsegs m4 fA [CB 8 jh] -> rw_cells bsegs m4 (fA ≫ 3 + 2147450880) [CB 8 js] ->
  (forall m', keeps bsegs (fp_of addr (owned (fst r))) m4 m' -> wmono bsegs m4 m' -> errno_cellA m' -> R r s' m' v) ->
  frm0 fc' ->
  (* 1.4: the body ends with v in a0, fA in s2 and s5, its shadow in s6 (gpc_tail's 1.4 entry) *)
  ASTA RT Σ2 (pin PMc mo0) (eq (MS (mkR ra' sp' gp tp t0 t1 t2 (wz (bv_unsigned sp)) s1' v a1 a2 a3 a4 a5 a6 a7 (wz fA) s3' s4'
                                         (wz fA) (wz (fA ≫ 3 + 2147450880)) s7' s8 s9 s10 s11 t3 t4 t5 t6)
                                    F' (wz GPC_E) fc' None m4 (seg_rom bsegs))) cf4 ->
  implMA bsegs node nstep obsF (mret r) s'
    (fun r s'' cf' => exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
                  (fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5
                                s6 s7 s8 s9 s10 s11 c s m lo ERRNO_IV [] (fun r => owned (fst r)) R r s'' ms'
                              /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr + rf r <= rt_credit RT Σ'
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned f0) (owned (fst r)))
    cf4.
Proof.
  intros until cf4. intros FDO MST Henv0 HA0 Hcall LOU FRS2 SP2 VS2 CR2 LV2 LK2 F0 F64 FLO FPL FRESH HA4 MI4 Henv4 Hfr4
    Hec4 STK4 SAV4 HD4 SH4 HR Hfc HC4.
  pose proof Hcall as (ST0 & LOW & _ & USPH & _).
  pose proof (af_sp0_win RT AF Σ m HA0) as SPW.
  pose proof (af_sp0_range RT AF Σ m HA0) as SP0R.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
  assert (FLO' : fA + 64 <= lo) by lia.
  assert (E3 : fA ≫ 3 = fA / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  apply implMA_ret_cps with
    (P' := fun c' => exists (Σ3 : rts RT) (m6 : mem) (fl : Z),
       ASTA RT Σ3 (pin PMc mo0) (eq (MS (mkR ra (wz usp) gp tp t0 t1 t2 s0 s1 v (wz fl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                              s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                         F' (ret_pc ra) fc' None m6 (seg_rom bsegs))) c'
       /\ rt_frames RT Σ3 = rt_frames RT Σ /\ rt_live RT Σ3 = rt_live RT Σ2 /\ rt_sp0 RT Σ3 = rt_sp0 RT Σ2
       /\ rt_vsh RT Σ3 = rt_vsh RT Σ2
       /\ rt_credit RT Σ3 = rt_credit RT Σ2
       /\ ART RT Σ3 m6 /\ mem_inv bsegs m6 /\ wmono bsegs m4 m6
       /\ munch [(fA, fA + 8); (fA ≫ 3 + 2147450880, fA ≫ 3 + 2147450880 + 8); (fl, fl + 1)] m4 m6
       /\ ~ aclient (rt_live RT Σ2) (rt_frames RT Σ2) USTACK_TOP fl /\ 0 < fl /\ fl + 1 <= rt_sp0 RT Σ2 - STACK_WIN
       /\ rw_cells bsegs m6 (usp + -72) (gpc_saved ra s0 s1 s2 s3 s4 s5 s6 s7)).
  - eapply cps_conseq.
    + exact (gpc_tail RT AF Σ2 (pin PMc mo0) ra s0 s1 s2 s3 s4 s5 s6 s7 usp lo fA (rt_frames RT Σ)
               (pin_mat_stable PMc mo0 MST) FRS2 LOW2 LOU ltac:(ul) F0 F64 FLO' FPL
               v ra' sp' gp tp t0 t1 t2 s1' a1 a2 a3 a4 a5 a6 a7 s3' s4' s7' s8 s9 s10 s11 t3 t4 t5 t6 F' fc' m4 jh js
               HA4 MI4 HD4 SH4 SAV4).
    + intros c0 <-. exact HC4.
    + intros c' H. exact H.
  - intros c' (Σ3 & m6 & fl & HC6 & FRS3 & LV3 & SP3 & VS3 & CR3 & HA6 & MI6 & WM6 & MU6 & FLN & FL0 & FLH & SAV6).
    destruct (asta_unpin RT Σ2 PMc mo0 _ cf4 HC4) as [_ Ho4].
    destruct (asta_unpin RT Σ3 PMc mo0 _ c' HC6) as [HC6' Ho6].
    split; [exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho4) Ho6)|].
    (* the writes of the tail: outside the owned blocks and outside the client's memory at both states *)
    pose proof Henv4 as (_ & _ & OWN & CLL2 & _ & BD4).
    pose proof Henv0 as (_ & _ & _ & _ & CLF0 & _).
    assert (INF : In (fA, 0%nat) (rt_frames RT Σ2)) by (rewrite FRS2; left; reflexivity).
    pose proof (af_frames_range RT AF Σ2 m4 fA 0 HA4 INF) as (_ & _ & _ & FRA). change (fs_size 0) with 64 in FRA.
    pose proof (af_fshadow_apart RT AF Σ2 m4 fA 0 HA4 INF) as (FSA & _). change (fs_size 0) with 64 in FSA.
    rewrite (shad_add fA 64) in FSA by lia. change (64 / 8) with 8 in FSA.
    assert (Hsh : 0 <= fA ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; ul]).
    unfold shad, SHB in FSA, FRESH. rewrite <- E3 in FSA, FRESH.
    assert (KEEP : keeps bsegs (fp_of addr (owned (fst r))) m4 m6).
    { intros x Hx. split; [| intros Hw; exact (WM6 _ Hw)].
      destruct (outside_dec (fp_of addr (owned (fst r))) (bv_unsigned x)) as [O|(lo' & hi' & Hin & Hr)];
        [exfalso; exact (Hx O)|].
      unfold fp_of in Hin. apply in_map_iff in Hin as (pn & Epn & Hpn). injection Epn as Eq1 Eq2.
      rewrite Forall_forall in OWN. pose proof (OWN pn Hpn) as Hl.
      pose proof (FRA _ _ Hl) as D1. pose proof (FSA _ _ Hl) as D2.
      assert (D3 : ~ (addr (fst pn) <= fl < addr (fst pn) + snd pn)).
      { intros Hf. apply FLN. right; right; left. exists (addr (fst pn)), (snd pn). split; [exact Hl| exact Hf]. }
      apply MU6. cbn [outside]. subst lo' hi'. repeat split; lia. }
    assert (STK6 : stk bsegs m6 lo usp).
    { apply (stk_merge bsegs m6 lo (usp + -72) usp); [| | ul].
      - eapply stk_transport_disjoint; [exact STK4| exact MU6| exact WM6|]. cbn [disjoint_from]. ul.
      - pose proof (stk_of_rw_cells bsegs _ _ _ SAV6) as S. unfold gpc_saved in S. cbn [cells_size csize Nat.add] in S.
        replace (usp + -72 + Z.of_nat 72) with usp in S by lia. exact S. }
    assert (AGR : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                    aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned sp) (bv_unsigned a) ->
                    outside (fp_of addr (owned (fst r))) (bv_unsigned a) -> m6 a = m4 a).
    { intros a Hc0 Hc2 _. apply MU6. cbn [outside]. destruct (FRESH _ Hc0) as [N1 N2].
      assert (N3 : bv_unsigned a <> fl).
      { intros Efl. rewrite Efl in Hc2. apply FLN. destruct Hc2 as [H|[H|[H|[H|H]]]].
        - exfalso. fold usp in H. ul.
        - right; left; exact H.
        - right; right; left; exact H.
        - right; right; right; left; exact H.
        - right; right; right; right; exact H. }
      repeat split; lia. }
    destruct (HlawA Σ Σ2 c s m (owned f0) sp tp lo s' m4 m6 (owned (fst r)) sp Henv0 HA0 (Z.le_refl _) Henv4 HA4 AGR WM6
                MI6 STK6) as [Henv6 Hfr6].
    exists Σ3. split.
    + apply (asta_mono RT Σ3 (fun _ => True) _ _ c' (asta_true RT Σ3 PMc _ c' HC6')). intros ms <-. split.
      * unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
        split; [split; [exact Henv6| split; [exact (proj1 (proj2 Henv4))|
                  split; [rewrite LV3; exact OWN| split; [rewrite LV3; exact CLL2| split; [rewrite FRS3; exact CLF0| rewrite LV3; exact BD4]]]]]|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr4 (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr6 (Z.le_refl _) (fun _ _ => I)))|].
        split; [apply keeps_nil|].
        (* 1.4: errno's cell, past the release's writes (the fake frame, its shadow, the flag byte) *)
        assert (Hec6 : errno_cellA m6).
        { refine (errno_munch m4 m6 _ Hec4 MU6 WM6 _). cbn [disjoint_from].
          pose proof (af_frames_range RT AF Σ2 m4 fA 0 HA4 INF) as (_ & _ & FR3 & _). change (fs_size 0) with 64 in FR3.
          assert (FLE : fl + 1 <= TP_A - 164 \/ TP_A - 160 <= fl).
          { destruct (Z_lt_le_dec fl (TP_A - 164)) as [L|L]; [left; lia|].
            destruct (Z_lt_le_dec fl (TP_A - 160)) as [L2|L2]; [|right; lia].
            exfalso. apply FLN. right; left. exact (gpc_errno_static fl (conj L L2)). }
          unfold TP_A, SEGTOP_A in *. split; [lia|]. split; [lia|]. split; [lia| exact I]. }
        exact (HR m6 KEEP WM6 Hec6).
      * cbn [ms_mem]. split; [exact HA6|]. split; [exact MI6| exact STK6].
    + split; [exact FRS3|]. split; [rewrite CR3; exact CR2|]. split; [rewrite SP3; exact SP2|
      split; [rewrite VS3; exact VS2| split; [rewrite LV3; exact LV2| rewrite LV3; exact LK2]]].
Qed.

Lemma gpc_finishw : forall (cr : Z) (rf : option G * Z -> Z) (lv : nat) (R : option G * Z -> St -> mem -> word -> Prop)
    (f0 : option G) (r : option G * Z) (s s' : St) (c : Cl) (Σ Σ2 : rts RT)
    (PMc : Model -> Prop) (mo0 : Model) (m m4 : mem) (fA lo : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' sp' t0 t1 t2 s1' a1 a2 a3 a4 a5 a6 a7 s3' s4' s7' t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32)
    (v : word) (jh js : list byte) (cf4 : config),
  fdfs_only PMc -> mat_stable PMc ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned f0) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo + 112 + RT_STACK <= bv_unsigned sp ->
  rt_frames RT Σ2 = (fA, 0%nat) :: rt_frames RT Σ -> rt_sp0 RT Σ2 = rt_sp0 RT Σ -> rt_vsh RT Σ2 = rt_vsh RT Σ ->
  rt_credit RT Σ - cr + rf r <= rt_credit RT Σ2 -> (length (rt_live RT Σ2) <= length (rt_live RT Σ) + lv)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ2) (owned f0) (owned (fst r)) ->
  0 < fA -> fA mod 64 = 0 -> fA + 64 <= rt_sp0 RT Σ - STACK_WIN -> (fA + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= fA) ->
  (forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) x -> ~ (fA <= x < fA + 64) /\ ~ (shad fA <= x < shad fA + 8)) ->
  ART RT Σ2 m4 -> mem_inv bsegs m4 ->
  env_A addr env cl_live cl_frames RT Σ2 c s' m4 (owned (fst r)) sp tp lo -> frame c s s' m m4 sp ERRNO_IV ->
  errno_cellA m4 ->
  stk bsegs m4 lo (bv_unsigned sp + -72) ->
  rw_cells bsegs m4 (bv_unsigned sp + -72) (gpc_saved ra s0 s1 s2 s3 s4 s5 s6 s7) ->
  rw_cells bsegs m4 fA [CB 8 jh] -> rw_cells bsegs m4 (fA ≫ 3 + 2147450880) [CB 8 js] ->
  (forall m', keeps bsegs (fp_of addr (owned (fst r))) m4 m' -> wmono bsegs m4 m' -> errno_cellA m' -> R r s' m' v) ->
  frm0 fc' ->
  (* 1.4: the body ends with v in a0, fA in s2 and s5, its shadow in s6 (gpc_tail's 1.4 entry) *)
  ASTA RT Σ2 (pin PMc mo0) (eq (MS (mkR ra' sp' gp tp t0 t1 t2 (wz (bv_unsigned sp)) s1' v a1 a2 a3 a4 a5 a6 a7 (wz fA) s3' s4'
                                         (wz fA) (wz (fA ≫ 3 + 2147450880)) s7' s8 s9 s10 s11 t3 t4 t5 t6)
                                    F' (wz GPC_EW) fc' None m4 (seg_rom bsegs))) cf4 ->
  implMA bsegs node nstep obsF (mret r) s'
    (fun r s'' cf' => exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
                  (fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5
                                s6 s7 s8 s9 s10 s11 c s m lo ERRNO_IV [] (fun r => owned (fst r)) R r s'' ms'
                              /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr + rf r <= rt_credit RT Σ'
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned f0) (owned (fst r)))
    cf4.
Proof.
  intros until cf4. intros FDO MST Henv0 HA0 Hcall LOU FRS2 SP2 VS2 CR2 LV2 LK2 F0 F64 FLO FPL FRESH HA4 MI4 Henv4 Hfr4
    Hec4 STK4 SAV4 HD4 SH4 HR Hfc HC4.
  pose proof Hcall as (ST0 & LOW & _ & USPH & _).
  pose proof (af_sp0_win RT AF Σ m HA0) as SPW.
  pose proof (af_sp0_range RT AF Σ m HA0) as SP0R.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
  assert (FLO' : fA + 64 <= lo) by lia.
  assert (E3 : fA ≫ 3 = fA / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  apply implMA_ret_cps with
    (P' := fun c' => exists (Σ3 : rts RT) (m6 : mem) (fl : Z),
       ASTA RT Σ3 (pin PMc mo0) (eq (MS (mkR ra (wz usp) gp tp t0 t1 t2 s0 s1 v (wz fl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                              s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                         F' (ret_pc ra) fc' None m6 (seg_rom bsegs))) c'
       /\ rt_frames RT Σ3 = rt_frames RT Σ /\ rt_live RT Σ3 = rt_live RT Σ2 /\ rt_sp0 RT Σ3 = rt_sp0 RT Σ2
       /\ rt_vsh RT Σ3 = rt_vsh RT Σ2
       /\ rt_credit RT Σ3 = rt_credit RT Σ2
       /\ ART RT Σ3 m6 /\ mem_inv bsegs m6 /\ wmono bsegs m4 m6
       /\ munch [(fA, fA + 8); (fA ≫ 3 + 2147450880, fA ≫ 3 + 2147450880 + 8); (fl, fl + 1)] m4 m6
       /\ ~ aclient (rt_live RT Σ2) (rt_frames RT Σ2) USTACK_TOP fl /\ 0 < fl /\ fl + 1 <= rt_sp0 RT Σ2 - STACK_WIN
       /\ rw_cells bsegs m6 (usp + -72) (gpc_saved ra s0 s1 s2 s3 s4 s5 s6 s7)).
  - eapply cps_conseq.
    + exact (gpc_tailw RT AF Σ2 (pin PMc mo0) ra s0 s1 s2 s3 s4 s5 s6 s7 usp lo fA (rt_frames RT Σ)
               (pin_mat_stable PMc mo0 MST) FRS2 LOW2 LOU ltac:(ul) F0 F64 FLO' FPL
               v ra' sp' gp tp t0 t1 t2 s1' a1 a2 a3 a4 a5 a6 a7 s3' s4' s7' s8 s9 s10 s11 t3 t4 t5 t6 F' fc' m4 jh js
               HA4 MI4 HD4 SH4 SAV4).
    + intros c0 <-. exact HC4.
    + intros c' H. exact H.
  - intros c' (Σ3 & m6 & fl & HC6 & FRS3 & LV3 & SP3 & VS3 & CR3 & HA6 & MI6 & WM6 & MU6 & FLN & FL0 & FLH & SAV6).
    destruct (asta_unpin RT Σ2 PMc mo0 _ cf4 HC4) as [_ Ho4].
    destruct (asta_unpin RT Σ3 PMc mo0 _ c' HC6) as [HC6' Ho6].
    split; [exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho4) Ho6)|].
    (* the writes of the tail: outside the owned blocks and outside the client's memory at both states *)
    pose proof Henv4 as (_ & _ & OWN & CLL2 & _ & BD4).
    pose proof Henv0 as (_ & _ & _ & _ & CLF0 & _).
    assert (INF : In (fA, 0%nat) (rt_frames RT Σ2)) by (rewrite FRS2; left; reflexivity).
    pose proof (af_frames_range RT AF Σ2 m4 fA 0 HA4 INF) as (_ & _ & _ & FRA). change (fs_size 0) with 64 in FRA.
    pose proof (af_fshadow_apart RT AF Σ2 m4 fA 0 HA4 INF) as (FSA & _). change (fs_size 0) with 64 in FSA.
    rewrite (shad_add fA 64) in FSA by lia. change (64 / 8) with 8 in FSA.
    assert (Hsh : 0 <= fA ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; ul]).
    unfold shad, SHB in FSA, FRESH. rewrite <- E3 in FSA, FRESH.
    assert (KEEP : keeps bsegs (fp_of addr (owned (fst r))) m4 m6).
    { intros x Hx. split; [| intros Hw; exact (WM6 _ Hw)].
      destruct (outside_dec (fp_of addr (owned (fst r))) (bv_unsigned x)) as [O|(lo' & hi' & Hin & Hr)];
        [exfalso; exact (Hx O)|].
      unfold fp_of in Hin. apply in_map_iff in Hin as (pn & Epn & Hpn). injection Epn as Eq1 Eq2.
      rewrite Forall_forall in OWN. pose proof (OWN pn Hpn) as Hl.
      pose proof (FRA _ _ Hl) as D1. pose proof (FSA _ _ Hl) as D2.
      assert (D3 : ~ (addr (fst pn) <= fl < addr (fst pn) + snd pn)).
      { intros Hf. apply FLN. right; right; left. exists (addr (fst pn)), (snd pn). split; [exact Hl| exact Hf]. }
      apply MU6. cbn [outside]. subst lo' hi'. repeat split; lia. }
    assert (STK6 : stk bsegs m6 lo usp).
    { apply (stk_merge bsegs m6 lo (usp + -72) usp); [| | ul].
      - eapply stk_transport_disjoint; [exact STK4| exact MU6| exact WM6|]. cbn [disjoint_from]. ul.
      - pose proof (stk_of_rw_cells bsegs _ _ _ SAV6) as S. unfold gpc_saved in S. cbn [cells_size csize Nat.add] in S.
        replace (usp + -72 + Z.of_nat 72) with usp in S by lia. exact S. }
    assert (AGR : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                    aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned sp) (bv_unsigned a) ->
                    outside (fp_of addr (owned (fst r))) (bv_unsigned a) -> m6 a = m4 a).
    { intros a Hc0 Hc2 _. apply MU6. cbn [outside]. destruct (FRESH _ Hc0) as [N1 N2].
      assert (N3 : bv_unsigned a <> fl).
      { intros Efl. rewrite Efl in Hc2. apply FLN. destruct Hc2 as [H|[H|[H|[H|H]]]].
        - exfalso. fold usp in H. ul.
        - right; left; exact H.
        - right; right; left; exact H.
        - right; right; right; left; exact H.
        - right; right; right; right; exact H. }
      repeat split; lia. }
    destruct (HlawA Σ Σ2 c s m (owned f0) sp tp lo s' m4 m6 (owned (fst r)) sp Henv0 HA0 (Z.le_refl _) Henv4 HA4 AGR WM6
                MI6 STK6) as [Henv6 Hfr6].
    exists Σ3. split.
    + apply (asta_mono RT Σ3 (fun _ => True) _ _ c' (asta_true RT Σ3 PMc _ c' HC6')). intros ms <-. split.
      * unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
        split; [split; [exact Henv6| split; [exact (proj1 (proj2 Henv4))|
                  split; [rewrite LV3; exact OWN| split; [rewrite LV3; exact CLL2| split; [rewrite FRS3; exact CLF0| rewrite LV3; exact BD4]]]]]|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr4 (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr6 (Z.le_refl _) (fun _ _ => I)))|].
        split; [apply keeps_nil|].
        (* 1.4: errno's cell, past the release's writes (the fake frame, its shadow, the flag byte) *)
        assert (Hec6 : errno_cellA m6).
        { refine (errno_munch m4 m6 _ Hec4 MU6 WM6 _). cbn [disjoint_from].
          pose proof (af_frames_range RT AF Σ2 m4 fA 0 HA4 INF) as (_ & _ & FR3 & _). change (fs_size 0) with 64 in FR3.
          assert (FLE : fl + 1 <= TP_A - 164 \/ TP_A - 160 <= fl).
          { destruct (Z_lt_le_dec fl (TP_A - 164)) as [L|L]; [left; lia|].
            destruct (Z_lt_le_dec fl (TP_A - 160)) as [L2|L2]; [|right; lia].
            exfalso. apply FLN. right; left. exact (gpc_errno_static fl (conj L L2)). }
          unfold TP_A, SEGTOP_A in *. split; [lia|]. split; [lia|]. split; [lia| exact I]. }
        exact (HR m6 KEEP WM6 Hec6).
      * cbn [ms_mem]. split; [exact HA6|]. split; [exact MI6| exact STK6].
    + split; [exact FRS3|]. split; [rewrite CR3; exact CR2|]. split; [rewrite SP3; exact SP2|
      split; [rewrite VS3; exact VS2| split; [rewrite LV3; exact LV2| rewrite LV3; exact LK2]]].
Qed.

(** The model, the callees and the instance laws the body uses. *)
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Variable gfuel : nat.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis Hpc : pc_of FGzputc = GPC_B.
Hypothesis Hpcz : pc_of FGz_zero = GPC_GZZ.
Hypothesis Hpcw : pc_of FGz_write = GPC_GZW.
Hypothesis Hstk : 112 + RT_STACK <= stack_of FGzputc /\ 112 + stack_of FGz_zero <= stack_of FGzputc
                  /\ 112 + stack_of FGz_write <= stack_of FGzputc.
Variable wr_ok : St -> Z -> Prop.
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Hypothesis Hres : (fk_of FGz_zero + 1 <= fk_of FGzputc)%nat /\ (fk_of FGz_write + 1 <= fk_of FGzputc)%nat
                  /\ (lv_of FGz_error + lv_of FGz_zero + lv_of FGz_write <= lv_of FGzputc)%nat /\ 0 <= cr_of FGz_init.
Variables (C KC : Z) (phi : DS -> Z) (PHI0 : Z).
Hypothesis HC : 0 <= C.
Hypothesis HKC : 0 <= KC.
Hypothesis Hphi : forall d, 0 <= phi d.
Hypothesis HPHI0 : 0 <= PHI0.
(** cl_push laws 1-5 and 8 (GzAH/HarnessDefsP's [cl_push_laws], word for word): gzputc hands its callees
    the client with its own fake frame pushed, so that their frame law keeps the frame (its local byte's shadow). *)
Variable cl_push : Cl -> Z * nat -> Cl.
Hypothesis Hpush_live : forall c fk, cl_live (cl_push c fk) = cl_live c.
Hypothesis Hpush_frames : forall c fk, cl_frames (cl_push c fk) = fk :: cl_frames c.
Hypothesis Hpush_env : forall c fk s m O sp tp lo, env c s m O sp tp lo -> fst fk + fs_size (snd fk) <= lo ->
  Forall (fun iv => snd iv <= fst fk \/ fst fk + fs_size (snd fk) <= fst iv) (fp_of addr O) ->
  SEGTOP_A <= fst fk ->
  env (cl_push c fk) s m O sp tp lo.
Hypothesis Hpop_env : forall c fk s m O sp tp lo, env (cl_push c fk) s m O sp tp lo -> env c s m O sp tp lo.
Hypothesis Hpop_frame : forall c fk s s' m m' sp X, frame (cl_push c fk) s s' m m' sp X -> frame c s s' m m' sp X.
Hypothesis Hkeptf : forall c s s' m m' sp X f k (x : word), frame c s s' m m' sp X -> In (f, k) (cl_frames c) ->
  (f <= bv_unsigned x < f + fs_size k - 8 \/ 0 <= f /\ shad f <= bv_unsigned x < shad (f + fs_size k)) ->
  outside X (bv_unsigned x) -> m' x = m x.
Hypothesis Hzero : gz_zero_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
                     frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Hypothesis Hwrite : gz_write_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
                      frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
(** 1.4: gzputc first calls gz_error(state, Z_OK, NULL) on a writing handle (GzBW/PGzputsB's hypotheses:
    gz_error's address, its stack, frames and credit; its contract; the bound on its other blocks; errno's cell). *)
Hypothesis Hpc_e : pc_of FGz_error = 0x88d4c.
Hypothesis Hstk_e : 112 + stack_of FGz_error <= stack_of FGzputc.
Hypothesis Hfk_e : (fk_of FGz_error + 1 <= fk_of FGzputc)%nat.
Hypothesis Hcr_e : 0 <= cr_of FGz_error.
Hypothesis HERR : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis Hdblen : forall d, (length (dblocks d) <= 6)%nat.
Hypothesis Hiblen : forall i, (length (iblocks i) <= 6)%nat.
Hypothesis Hclkeep : law_client_keep frame client.
Hypothesis Hcl_errno : forall c s sp, client c s sp (TP_A - 164) 4.
(** The owned blocks are 8-aligned (ASan's allocator gives 16; PGzgetcOkB's [Halign]). *)
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).

Local Notation gzh := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rapi := (res_api bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation CBA := (cr_bytesa C KC phi PHI0 (cr_of FGz_init)).

(** gzputc's world inside its body, at runtime state [Σc], state [st], memory [mm] and handle [g1], from the entry's
    [Σ], [s], [m] and handle [g0]: the env at the entry's sp, the client framed since the entry, the handle, the
    runtime with the fake frame [fA] pushed, the credit left for the rest at least [CBA g1 1] (the slow path's
    gz_write) and gz_zero's live chunks at most, the frame from [sp1], the saved registers, and the local byte's
    shadow (1: one byte addressable). *)
Definition GPI (CP : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (usp lo sp1 fA : Z) (tp : word) (g0 g1 : G)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 : word) : Prop :=
  env_A addr env cl_live cl_frames RT Σc c st mm (owned (Some g1)) (wz usp) tp lo
  /\ frame c s st m mm (wz usp) ERRNO_IV
  /\ gzh st mm (addr (g_self g1)) (Some g1) /\ addr (g_self g1) = addr (g_self g0)
  /\ ART RT Σc mm /\ mem_inv bsegs mm
  /\ rt_frames RT Σc = (fA, 0%nat) :: rt_frames RT Σ /\ rt_sp0 RT Σc = rt_sp0 RT Σ /\ rt_vsh RT Σc = rt_vsh RT Σ
  /\ rt_credit RT Σ - CP + CBA g1 1 <= rt_credit RT Σc
  /\ (length (rt_live RT Σc) <= length (rt_live RT Σ) + lv_of FGz_error + lv_of FGz_zero)%nat
  /\ live_keep addr (rt_live RT Σ) (rt_live RT Σc) (owned (Some g0)) (owned (Some g1))
  /\ stk bsegs mm lo sp1
  /\ (exists j0 jg, rw_cells bsegs mm sp1 [CB 16 j0; C8 (wz fA)]
                   /\ rw_cells bsegs mm (sp1 + 24) [CB (Z.to_nat (usp + -72 - (sp1 + 24))) jg])
  /\ rw_cells bsegs mm (usp + -72) (gpc_saved ra s0 s1 s2 s3 s4 s5 s6 s7)
  /\ bytes_at bsegs mm (fA ≫ 3 + 2147450880 + 4) [Z_to_bv 8 1]
  /\ w_okA g0 g1 /\ wr_ok st (g_fd g1) /\ sz_ok (Some g1) /\ errno_cellA mm.

(** The contract's post, at gzputc's credit [CP] with the refund. *)
Definition gpc_Q (CP : Z) (Σ : rts RT) (c : Cl) (s : St) (m : mem) (lo : Z) (f0 : option G) (file : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : option G * Z -> St -> config -> Prop :=
  fun r s'' cf' => exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
               (fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5
                             s6 s7 s8 s9 s10 s11 c s m lo ERRNO_IV [] (fun r => owned (fst r)) (fun r0 q0 n0 w0 => rapi f0 1 file r0 q0 n0 w0 /\ sz_keep f0 (fst r0) /\ errno_cellA n0) r s'' ms'
                           /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - CP + cr_backo C KC phi (fst r) <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzputc)%nat
    /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned f0) (owned (fst r)).

Lemma gpc_land_range : forall cv, 0 <= Z.land cv 255 < 256.
Proof.
  intros cv. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
Qed.

Lemma gpc_byte : forall cv, Z_to_bv 8 cv = Z_to_bv 8 (Z.land cv 255).
Proof.
  intros cv. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. rewrite Z.mod_mod by lia. reflexivity.
Qed.

(** The slow path, from B's GPC_SLOW (nothing allocated, or no room in [in]): the byte stored into the fake frame's byte
    32, gz_write(state, buf, 1) with the client [cl_push c (fA, 0)] (its frame law keeps the byte's shadow), its
    return, the release and gzputc's return; the result c & 255 if gz_write wrote the byte, else -1. *)
Lemma gpc_slow : forall (CP cv : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (usp lo sp1 fA : Z)
    (g0 g1 : G) (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  fdfs_only PMc -> mat_stable PMc -> in_int cv -> 0 <= usp -> usp + 16 <= USTACK_TOP ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g0)) (wz usp) tp lo -> ART RT Σ m ->
  call_ok RT Σ m (wz usp) lo -> lo + 112 + RT_STACK <= usp -> lo <= usp - stack_of FGzputc ->
  usp <= rt_ceil RT Σ -> (length (rt_frames RT Σ) + fk_of FGzputc <= FRAMES_MAX)%nat -> CP <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of FGzputc) <= LIVE_MAX -> gz_room (Some g0) 1 ->
  0 < fA -> fA mod 64 = 0 -> fA + 64 <= rt_sp0 RT Σ - STACK_WIN -> (fA + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= fA) ->
  (forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) usp x -> ~ (fA <= x < fA + 64) /\ ~ (shad fA <= x < shad fA + 8)) ->
  (sp1 = usp - 96 \/ sp1 = usp - 112) -> sp1 mod 32 = 0 ->
  GPI CP Σ Σc c s st m mm usp lo sp1 fA tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 ->
  frm0 fc ->
  ASTA RT Σc (pin PMc mo0)
    (* 1.4: s2 = fA, s3 = cv, s4 = the state, s5 = fA, s6 = shad fA, s7 = SHB (PGzputcB's body file) *)
    (eq (MS (mkR ra' (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 (wz fA) (wz cv)
                 (wz (addr (g_self g0))) (wz fA) (wz (fA ≫ 3 + 2147450880)) (wz SHB) s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz GPC_SLOW) fc None mm (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF
    (gbind gops (gz_write gops gfuel g1 [Z.land cv 255] 1)
       (fun x => let '(g2, put) := x in gret gops (Some g2, if put =? 1 then Z.land cv 255 else -1))) st
    (gpc_Q CP Σ c s m lo (Some g0) (addr (g_self g0)) ra (wz usp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof.
  intros CP cv Σ Σc c s st m mm usp lo sp1 fA g0 g1 PMc mo0 cf ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hfd Hms Hcv USP0 USPT Henv HART Hcall LOU Hlo Hceil Hfk Hcr
    Hlvr Hroom F0 F64 FLO FPL FRESH HSP SP32 HW Hfc HA.
  destruct HW as ((Henv1 & Htp1 & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & Eself1 & ART1 & MI1 & FRS1 & SP1 & VS1
                  & CR1 & LV1 & LK1 & STK1 & (j0 & jg & SL1 & GAP1) & SAV1 & SHB1 & Hwok1 & Hwr1 & Hszo1 & Hec1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hcall as (ST0 & LOW & LRT & USPH & USP16).
  pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  assert (EUSP : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; ul).
  rewrite EUSP in LRT, USPH, USP16, ST0.
  assert (ESP1 : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; destruct HSP; subst sp1; ul).
  assert (LOW1 : rt_sp0 RT Σc - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
  assert (FLO' : fA + 64 <= lo) by lia.
  assert (E3 : fA ≫ 3 = fA / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (INF : In (fA, 0%nat) (rt_frames RT Σc)) by (rewrite FRS1; left; reflexivity).
  pose proof (af_frames_range RT AF Σc mm fA 0 ART1 INF) as (_ & _ & _ & FRA). change (fs_size 0) with 64 in FRA.
  pose proof (af_frames_wr RT AF Σc mm fA 0 ART1 INF) as (WF & WS). change (fs_size 0) with 64 in WF.
  change (64 - 8) with 56 in WF.
  destruct (Hwok1) as (Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1).
  destruct (Hapi1 g1 eq_refl) as (Hsrc1 & Hwa1 & _).
  destruct (Hwa1 (eq_trans Emd1 Hmw0)) as (Hfresh1 & Hroom1 & Hsi1 & Hmsg1 & Hout1 & Hflat1 & Hsw1).
  pose proof Hgzf1 as Hgzf1'. destruct Hgzf1' as [[Hfile1 _] Hok1]. destruct (Hok1 g1 eq_refl) as [Hgok1 [Hnz1 Hhi1]].
  set (A := addr (g_self g0)) in *.
  (* the local byte: writable (the fake frame's), stored by the walk *)
  destruct (wr_at_rw_CB mm (fA + 32) 1 (wr_at_sub mm fA 56 (fA + 32) 1 WF ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia))
    as (jb & HB1).
  change (Z.to_nat 1) with 1%nat in HB1.
  assert (Ljb : length jb = 1%nat) by (destruct HB1 as [[Hwf _] _]; cbn in Hwf; intuition lia).
  destruct jb as [|b [|b' jb]]; [cbn in Ljb; lia| | cbn in Ljb; lia].
  pose proof (pg_cb1A mm (fA + 32) b HB1) as HB1'.
  eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σc PMc mo0 _
            (fun ms => exists m5 : mem,
               ms = entry_st (wz GPC_RAW) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz A) (wz (fA + 32)) (wz 1) a3 a4 a5
                      a6 a7 (wz fA) (wz cv) (wz A) (wz fA) (wz (fA ≫ 3 + 2147450880)) (wz SHB) s8 s9 s10 s11 t3 t4 t5 t6 F fc
                      GPC_GZW m5
               /\ rw_cells bsegs m5 (fA + 32) [C1 (Z_to_bv 8 cv)]
               /\ munch [(fA + 32, fA + 33)] mm m5 /\ wmono bsegs mm m5 /\ mem_inv bsegs m5) cf Hms HA).
  { intros ms <-. exact (gzputc_wslow A fA cv b ra' (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                           (wz (fA ≫ 3 + 2147450880)) (wz SHB) s8 s9 s10 s11 t3 t4 t5 t6 F fc mm F0 ltac:(ul) HB1'
                           MI1). }
  intros ms5 c5 (m5 & -> & HB5 & MU5 & WM5 & MI5) HA5.
  (* 1.4: errno's cell, past the store (the fake frame lies apart from the image's TLS) *)
  pose proof (af_frames_range RT AF Σc mm fA 0 ART1 INF) as (_ & _ & FR3 & _). change (fs_size 0) with 64 in FR3.
  assert (Hec5 : errno_cellA m5).
  { refine (errno_munch mm m5 _ Hec1 MU5 WM5 _). cbn [disjoint_from]. unfold TP_A, SEGTOP_A in *. split; [lia| exact I]. }
  (* the store was in the fake frame: the runtime, gzputc's frame and the handle stay *)
  assert (ART5 : ART RT Σc m5).
  { apply (ART_of_munch RT AF Σc mm m5 _ lo ART1 LOW1 MU5 WM5).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; left. exists fA, 0%nat.
    split; [exact INF| change (fs_size 0) with 64; lia]. }
  assert (AW : forall a0 cs, rw_cells bsegs mm a0 cs -> lo <= a0 -> rw_cells bsegs m5 a0 cs).
  { intros a0' cs Hc Ha. eapply (rw_cells_transport bsegs _ mm m5); [exact Hc| exact MU5| exact WM5|].
    cbn [disjoint_from]. split; [lia| exact I]. }
  pose proof (AW _ _ SL1 ltac:(destruct HSP; subst sp1; ul)) as SL5.
  pose proof (AW _ _ GAP1 ltac:(destruct HSP; subst sp1; ul)) as GAP5.
  pose proof (AW _ _ SAV1 ltac:(destruct HSP; subst sp1; ul)) as SAV5.
  assert (STK5 : stk bsegs m5 lo sp1)
    by (eapply stk_transport_disjoint; [exact STK1| exact MU5| exact WM5| cbn [disjoint_from]; lia]).
  assert (SHB5 : bytes_at bsegs m5 (fA ≫ 3 + 2147450880 + 4) [Z_to_bv 8 1]).
  { eapply (bytes_at_transport bsegs _ mm m5); [exact SHB1| exact MU5|]. cbn [length Z.of_nat disjoint_from].
    split; [| exact I]. rewrite E3. ul. }
  assert (KEEP5 : keeps bsegs (fp_of addr (owned (Some g1))) mm m5).
  { intros x Hx. split; [| intros Hw; exact (WM5 _ Hw)].
    destruct (outside_dec (fp_of addr (owned (Some g1))) (bv_unsigned x)) as [O|(lo' & hi' & Hin & Hr)];
      [exfalso; exact (Hx O)|].
    unfold fp_of in Hin. apply in_map_iff in Hin as (pn & Epn & Hpn). injection Epn as Eq1 Eq2. subst lo' hi'.
    rewrite Forall_forall in Hlive1. pose proof (FRA _ _ (Hlive1 pn Hpn)) as D1.
    apply MU5. cbn [outside]. split; [lia| exact I]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st mm m5 _ g1 Hgzf1 Hsrc1
                KEEP5) as Hgzf5.
  (* the env at sp1, at m5, by law_A_keep from the entry *)
  assert (HenvS1 : env_A addr env cl_live cl_frames RT Σc c st mm (owned (Some g1)) (wz sp1) tp lo).
  { split; [| split; [exact Htp1| split; [exact Hlive1| split; [exact Hcl1| split; [exact Hcf1| exact Hbd1]]]]].
    apply (Lpush c st mm mm (owned (Some g1)) (wz usp) (wz sp1) tp lo Henv1); [rewrite ESP1, EUSP; destruct HSP; subst sp1; ul| | |].
    - apply munch_refl.
    - apply wmono_refl.
    - exact MI1. }
  assert (AGR5 : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz sp1)) (bv_unsigned a) ->
                   aclient (rt_live RT Σc) (rt_frames RT Σc) (bv_unsigned (wz sp1)) (bv_unsigned a) ->
                   outside (fp_of addr (owned (Some g1))) (bv_unsigned a) -> m5 a = mm a).
  { intros a Hc0 _ _. apply MU5. cbn [outside]. split; [| exact I].
    rewrite ESP1 in Hc0. destruct Hc0 as [Hs|Hr].
    - destruct HSP; subst sp1; ul.
    - destruct (FRESH (bv_unsigned a) (or_intror Hr)) as [N1 _]. lia. }
  destruct (HlawA Σ Σc c s m (owned (Some g0)) (wz usp) tp lo st mm m5 (owned (Some g1)) (wz sp1) Henv HART
              ltac:(rewrite ESP1, EUSP; destruct HSP; subst sp1; lia) HenvS1 ART1 AGR5 WM5 MI5
              ltac:(rewrite ESP1; exact STK5)) as [Henv5 Hfr5].
  (* gz_write's client: the fake frame pushed *)
  set (c' := cl_push c (fA, 0%nat)).
  assert (HenvC : env_A addr env cl_live cl_frames RT Σc c' st m5 (owned (Some g1)) (wz sp1) tp lo).
  { split; [| split; [exact Htp1| split; [exact Hlive1| split; [| split]]]].
    - apply (Hpush_env c (fA, 0%nat) st m5 (owned (Some g1)) (wz sp1) tp lo Henv5); [cbn [fst snd]; change (fs_size 0) with 64; lia| |
        cbn [fst]; exact (proj2 (af_frames_align RT AF Σc mm fA 0 ART1 INF))].
      apply Forall_forall. intros iv Hiv. unfold fp_of in Hiv. apply in_map_iff in Hiv as (pn & <- & Hpn).
      cbn [fst snd]. change (fs_size 0) with 64. rewrite Forall_forall in Hlive1. destruct (FRA _ _ (Hlive1 pn Hpn)); lia.
    - unfold c'. rewrite Hpush_live. exact Hcl1.
    - unfold c'. rewrite Hpush_frames. intros x [<-|Hx]; [exact INF| exact (Hcf1 x Hx)].
    - unfold c'. rewrite Hpush_live. exact Hbd1. }
  assert (Hin_c' : In (fA, 0%nat) (cl_frames c')) by (unfold c'; rewrite Hpush_frames; left; reflexivity).
  pose proof (Hwrite g1 A (fA + 32) 1 [Z.land cv 255] ltac:(lia) eq_refl
                ltac:(constructor; [pose proof (gpc_land_range cv); lia| constructor])
                (eq_trans Emd1 Hmw0) ltac:(intros g' E; injection E as <-; pose proof (Hroom g0 eq_refl) as Hr0;
                                         unfold gz_used in Hu1; destruct (g_seek g0 =? 0), (g_seek g1 =? 0); lia)
                Hfresh1 Hmsg1 Hout1 Hsrc1 Hroom1 Hszo1
                (* 1.4: a pending skip is a counted seek (gz_ok's seek law, as PGzputsB) *)
                ltac:(rewrite (gz_ok_seek g1 Hgok1); intros Hk; destruct (Z.eqb_spec (g_skip g1) 0);
                      [contradiction| discriminate])) as HCw.
  rewrite Hpcw in HCw.
  rewrite gbind_mbind.
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  - exact HCw.
  - exact HenvC.
  - split; [split; [rewrite Eself1 in Hgzf5; exact Hgzf5| reflexivity]|].
    split.
    { pose proof (rw_cells_bytes_at bsegs _ _ _ HB5) as Hb. cbn [cells_bytes cbytes app] in Hb.
      unfold gz_bytes. cbn [map]. rewrite <- gpc_byte. exact Hb. }
    split; [reflexivity|]. split; [reflexivity|].
    split; [right; split; [lia| exists fA, 0%nat; split; [exact Hin_c'| change (fs_size 0) with 64; lia]]|].
    split; [exact Hwr1|]. split; [ul| split; [ul| exact Hec5]].
  - cbv beta. constructor; [| constructor]. cbv beta iota. intros _. split.
    + intros i Hi. assert (i = 0) by lia. subst i. exists (Z_to_bv 8 1). split.
      * unfold shad. replace ((fA + 32 + 0) / 8 + SHB) with (fA ≫ 3 + 2147450880 + 4); [exact SHB5|].
        rewrite E3. unfold SHB. replace (fA + 32 + 0) with (fA / 8 * 8 + 32) by (Z.div_mod_to_equations; lia).
        rewrite Z.div_add_l by lia. Z.div_mod_to_equations. lia.
      * unfold sh_ok. right. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn.
        split; [lia|]. replace (fA + 32 + 0) with (8 * (fA / 8 + 4)) by (Z.div_mod_to_equations; lia).
        rewrite Z.mul_comm, Z.mod_mul by lia. lia.
    + right; left. exists fA, 0%nat. split; [exact INF| change (fs_size 0) with 64; lia].
  - rewrite ESP1. destruct Hstk as (_ & _ & HSw). destruct HSP; subst sp1; lia.
  - rewrite ESP1. clear - SP32. Z.div_mod_to_equations. lia.
  - exact Hfc.
  - exact (pin_fdfs_only PMc mo0 Hfd).
  - exact (pin_mat_stable PMc mo0 Hms).
  - exact ART5.
  - unfold call_ok. rewrite ESP1. split; [exact STK5|]. split; [exact LOW1|].
    split; [destruct HSP; subst sp1; ul|]. split; [destruct HSP; subst sp1; ul|]. clear - SP32. Z.div_mod_to_equations. lia.
  - rewrite ESP1, (rt_ceil_vsh RT Σ Σc VS1). destruct HSP; subst sp1; lia.
  - rewrite FRS1. cbn [length]. destruct Hres as (_ & Hfw & _). lia.
  - pose proof (cr_alloc_nonneg C PHI0 HC HPHI0 (cr_of FGz_init) g1 (proj2 (proj2 (proj2 Hres)))).
    pose proof (gz_Phi_nonneg C KC phi HC HKC Hphi g1 ltac:(gz_ok_parts Hgok1; lia) ltac:(gz_ok_parts Hgok1; lia)).
    lia.
  - destruct Hres as (_ & _ & Hlv & _). lia.
  - exact HA5.
  - intros [g3 put] st' cf' (Σ3 & HC3 & FRS3 & CR3 & SP3 & VS3 & LV3 & LK3).
    cbv beta in CR3. unfold cr_back in CR3. cbn [fst] in CR3.
    destruct (asta_eq RT Σ3 _ _ cf' HC3) as (ms3 & (Hpost & Haft) & HC3').
    destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FF3 & fc3 & m6 &
                       -> & Hfc3 & (Henv6 & Htp6 & Hlive6 & Hcl6 & Hcf6 & Hbd6) & Hfr6 & Hkp6 & HR6).
    destruct Haft as (ART6 & MI6 & STK6). rewrite ESP1 in STK6. cbn [ms_mem fst snd] in *.
    destruct HR6 as (((Ea0 & Hgzf6) & Hfresh6 & Hmsg6 & Hout6) & Hwb6 & Eu6 & Hput & Edir6 & Ep6 & Hfl6 & Hszk6 & Hec6).
    cbv beta iota. rewrite gret_mret.
    replace (ret_pc (wz GPC_RAW)) with (wz GPC_RAW) in HC3'
      by (symmetry; apply ret_pc_even; unfold GPC_RAW; lia).
    (* back in gzputc: its frame from sp1 kept (law_frame_above); the env at the entry's sp, for the client c *)
    assert (AGF : forall a0 cs, rw_cells bsegs m5 a0 cs -> sp1 <= a0 -> rw_cells bsegs m6 a0 cs).
    { intros a0' cs Hc Ha. apply (rw_cells_agree_nw bsegs m5 m6 _ _ Hc). intros y1 Hy1.
      apply (Labove c' st st' m5 m6 (wz sp1) ERRNO_IV y1 Hfr6); [rewrite ESP1; lia|].
      unfold ERRNO_IV. cbn [outside]. split; [| exact I]. destruct HSP; subst sp1; unfold TP_A; ul. }
    pose proof (AGF _ _ SL5 ltac:(lia)) as SL6.
    pose proof (AGF _ _ GAP5 ltac:(destruct HSP; subst sp1; lia)) as GAP6.
    pose proof (AGF _ _ SAV5 ltac:(destruct HSP; subst sp1; lia)) as SAV6.
    assert (STKF6 : stk bsegs m6 sp1 (usp + -72)).
    { apply (stk_merge bsegs m6 sp1 (sp1 + 24) (usp + -72)); [| | destruct HSP; subst sp1; lia].
      - pose proof (stk_of_rw_cells bsegs _ _ _ SL6) as S. cbn [cells_size csize Nat.add] in S. exact S.
      - pose proof (stk_of_rw_cells bsegs _ _ _ GAP6) as S. cbn [cells_size csize] in S.
        rewrite Nat.add_0_r, Z2Nat.id in S by (destruct HSP; subst sp1; lia).
        replace (sp1 + 24 + (usp + -72 - (sp1 + 24))) with (usp + -72) in S by lia. exact S. }
    assert (STK6' : stk bsegs m6 lo (usp + -72))
      by (apply (stk_merge bsegs m6 lo sp1 (usp + -72)); [exact STK6| exact STKF6| destruct HSP; subst sp1; ul]).
    assert (STK6s : stk bsegs m6 sp1 usp).
    { apply (stk_merge bsegs m6 sp1 (usp + -72) usp); [exact STKF6| | destruct HSP; subst sp1; lia].
      pose proof (stk_of_rw_cells bsegs _ _ _ SAV6) as S. unfold gpc_saved in S. cbn [cells_size csize Nat.add] in S.
      replace (usp + -72 + Z.of_nat 72) with usp in S by lia. exact S. }
    pose proof (Lpop c st' m6 (owned (Some g3)) (wz usp) (wz sp1) tp lo s m (owned (Some g0))
                  (Hpop_env c (fA, 0%nat) st' m6 _ _ tp lo Henv6) (proj1 Henv)
                  ltac:(rewrite ESP1, EUSP; destruct HSP; subst sp1; lia) ltac:(rewrite ESP1, EUSP; exact STK6s)) as Henv7.
    assert (Henv7A : env_A addr env cl_live cl_frames RT Σ3 c st' m6 (owned (Some g3)) (wz usp) tp lo).
    { split; [exact Henv7| split; [exact Htp6| split; [exact Hlive6| split; [| split]]]].
      - unfold c' in Hcl6. rewrite Hpush_live in Hcl6. exact Hcl6.
      - intros x Hx. apply Hcf6. unfold c'. rewrite Hpush_frames. right. exact Hx.
      - unfold c' in Hbd6. rewrite Hpush_live in Hbd6. exact Hbd6. }
    assert (Hfr7 : frame c s st' m m6 (wz usp) ERRNO_IV).
    { apply (Ltrans _ _ _ _ _ _ _ _ _ Hfr1).
      apply (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ (wz usp) _ [] ERRNO_IV Hfr5
                                         ltac:(rewrite ESP1, EUSP; destruct HSP; subst sp1; lia) (fun _ _ => I))).
      exact (Lmono _ _ _ _ _ (wz usp) _ ERRNO_IV ERRNO_IV (Hpop_frame c (fA, 0%nat) _ _ _ _ _ _ Hfr6)
               ltac:(rewrite ESP1, EUSP; destruct HSP; subst sp1; lia) (fun x H => H)). }
    (* the fake frame and its shadow, writable for the release *)
    assert (INF3 : In (fA, 0%nat) (rt_frames RT Σ3)) by (rewrite FRS3; exact INF).
    destruct (af_frames_wr RT AF Σ3 m6 fA 0 ART6 INF3) as [Wf6 Ws6]. change (fs_size 0) with 64 in Wf6, Ws6.
    change (64 - 8) with 56 in Wf6. change (64 / 8) with 8 in Ws6.
    unfold shad, SHB in Ws6. rewrite <- E3 in Ws6.
    destruct (wr_at_rw_CB m6 fA 8 (wr_at_sub m6 fA 56 fA 8 Wf6 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jh6 & HD6).
    destruct (wr_at_rw_CB m6 (fA ≫ 3 + 2147450880) 8 Ws6 ltac:(lia)) as (js6 & SH6).
    change (Z.to_nat 8) with 8%nat in HD6, SH6.
    assert (Hput' : put = 0 \/ put = 1) by (destruct Hput as [->| ->]; [left| right]; reflexivity).
    (* gz_write's return: the result, then the release and the return *)
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ3 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
              (asta_pin RT Σ3 _ _ cf' HC3')).
    { intros ms <-. rewrite Ea0.
      (* 1.4: gz_write's return goes to the duplicated release at GPC_EW (gpc_finishw) *)
      exact (gzputc_wwret A put cv (wz GPC_RAW) (wz sp1) gp tp u0 u1 u2 (wz usp) (wz sp1) b1 b2 b3 b4 b5 b6 b7 (wz fA)
               (wz A) (wz fA) (wz (fA ≫ 3 + 2147450880)) (wz SHB) s8 s9 s10 s11 u3 u4 u5 u6 FF3 fc3 m6 Hput'). }
    intros c7 HA7x. destruct (ASTA_unpack RT Σ3 _ _ c7 HA7x) as (ms7 & (a2x & ->) & HA7). clear HA7x.
    unfold gpc_Q.
    eapply (gpc_finishw CP (fun r => cr_backo C KC phi (fst r)) (lv_of FGzputc) (fun r0 q0 n0 w0 => rapi (Some g0) 1 A r0 q0 n0 w0 /\ sz_keep (Some g0) (fst r0) /\ errno_cellA n0) (Some g0)
              (Some g3, if put =? 1 then Z.land cv 255 else -1) s st' c Σ Σ3 (fun _ => True) (cfg_model cf') m m6 fA lo)
      with (v := wz (if put =? 1 then Z.land cv 255 else -1)).
    + exact fdfs_only_true.
    + exact mat_stable_true.
    + exact Henv.
    + exact HART.
    + exact Hcall.
    + rewrite EUSP. exact LOU.
    + rewrite FRS3, FRS1. reflexivity.
    + rewrite SP3. exact SP1.
    + rewrite VS3. exact VS1.
    + cbv beta. cbn [fst]. pose proof Hwb6 as (Em3x & _).
      erewrite cr_backo_write by exact (eq_trans Em3x (eq_trans Emd1 Hmw0)). unfold cr_back. lia.
    + destruct Hres as (_ & _ & Hlv & _). lia.
    + exact (live_keep_trans _ _ _ _ _ _ _ LK1 LK3).
    + exact F0.
    + exact F64.
    + exact FLO.
    + exact FPL.
    + rewrite EUSP. exact FRESH.
    + exact ART6.
    + exact MI6.
    + exact Henv7A.
    + exact Hfr7.
    + exact Hec6.
    + rewrite EUSP. exact STK6'.
    + rewrite EUSP. exact SAV6.
    + exact HD6.
    + exact SH6.
    + intros m' K' WM' Hec'. cbn [fst snd]. split; [| split; [intros _; exact (Hszk6 Hszo1)| exact Hec']].
      destruct Hwb6 as (Emd3 & Efd3 & Hsr3 & Hsi3 & Hsw3). destruct (Hsr3 Hsrc1 Hroom1) as [Hsrc3 Hroom3].
      unfold res_api, res_file. cbn [fst snd].
      split; [split; [rewrite gzw_wz; reflexivity|
                      exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st' st' m6 m' _ g3
                               Hgzf6 Hsrc3 K')]|].
      split; [destruct (put =? 1); [pose proof (gpc_land_range cv); lia| lia]|].
      split.
      * split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
        split; [rewrite Emd3; exact Emd1|]. split; [rewrite Efd3; exact Efd1|]. split; lia.
      * apply api_of_wA; [rewrite Emd3, Emd1; exact Hmw0| exact Hfresh6| exact Hmsg6| exact Hout6| exact Hsrc3
                         | exact Hroom3| exact (Hfl6 Hflat1)| exact (Hsi3 Hsi1)| exact (Hsw3 Hsw1)].
    + exact Hfc3.
    + rewrite EUSP. exact HA7.
Qed.

(** The model's fast path of gzputc: with [in] allocated and room in it, the byte put at [have] (next_in pointed at
    [in] first if nothing is pending), avail_in and x.pos up by one; [None] otherwise. *)
Definition gpc_fast (g1 : G) (cv : Z) : option G :=
  if negb (g_size g1 =? 0) then
    let g2 := if s_ain (g_strm g1) =? 0 then set_src (SrcIn 0) g1 else g1 in
    let have := in_off g2 + s_ain (g_strm g2) in
    if have <? g_size g2 then
      Some (set_pos (x_pos (g_x g2) + 1)
              (set_ain (s_ain (g_strm g2) + 1) (set_inb (lset1 (b_data (g_in g2)) have (Z.land cv 255)) g2)))
    else None
  else None.

Lemma gpc_u8_C1 : forall (m : mem) a b, rw_cells bsegs m a [C1 b] -> u8arr bsegs m a [b].
Proof.
  intros m a b [[W B] R]. split.
  - cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B.
  - cbn [cells_size csize Nat.add] in R. exact R.
Qed.

Lemma gpc_C1_u8 : forall (m : mem) a b, u8arr bsegs m a [b] -> rw_cells bsegs m a [C1 b].
Proof.
  intros m a b [B R]. split; [split|].
  - cbn. tauto.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B.
  - cbn [cells_size csize Nat.add]. exact R.
Qed.

Lemma gpc_split1 : forall (l : list Z) k, 0 <= k < zlen l ->
  l = firstn (Z.to_nat k) l ++ [lget l k] ++ skipn (Z.to_nat (k + 1)) l.
Proof.
  intros l k H. unfold lget, zlen in *.
  rewrite <- (firstn_skipn (Z.to_nat k) l) at 1. f_equal.
  replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
  assert (Hn : (Z.to_nat k < length l)%nat) by lia. clear H. revert l Hn.
  induction (Z.to_nat k) as [|n IH]; intros l Hn; destruct l as [|x l]; cbn in *; try lia; [reflexivity|].
  apply IH. lia.
Qed.

Lemma gpc_set_src_same : forall (g : G) v, s_src (g_strm g) = v -> set_src v g = g.
Proof.
  (* 1.4: the record has more fields (junk, again); destruct without naming them *)
  intros g v E. subst v. destruct g. match goal with s : gzstrm _ _ |- _ => destruct s end. reflexivity.
Qed.

Lemma gpc_lset1_split : forall (l : list Z) k b, 0 <= k < zlen l ->
  lset1 l k b = firstn (Z.to_nat k) l ++ [b] ++ skipn (Z.to_nat (k + 1)) l.
Proof. intros l k b H. unfold lset1, lput. cbn [length]. f_equal. f_equal. f_equal. lia. Qed.

Lemma gpc_zlen_lset1 : forall (l : list Z) k b, 0 <= k < zlen l -> zlen (lset1 l k b) = zlen l.
Proof. intros l k b H. unfold lset1. apply lput_lenA; [lia | unfold zlen in *; cbn [length]; lia]. Qed.

(** From the test on size (B: GPC_P494), the handle [g1] with no seek pending: the fast path (the byte into [in], the
    release, gzputc's return), or the slow path ([gpc_slow]). *)
Lemma gpc_from494 : forall (CP cv : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (usp lo sp1 fA : Z)
    (g0 g1 : G) (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  fdfs_only PMc -> mat_stable PMc -> in_int cv -> 0 <= usp -> usp + 16 <= USTACK_TOP ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g0)) (wz usp) tp lo -> ART RT Σ m ->
  call_ok RT Σ m (wz usp) lo -> lo + 112 + RT_STACK <= usp -> lo <= usp - stack_of FGzputc ->
  usp <= rt_ceil RT Σ -> (length (rt_frames RT Σ) + fk_of FGzputc <= FRAMES_MAX)%nat -> CP <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of FGzputc) <= LIVE_MAX -> gz_room (Some g0) 1 ->
  0 < fA -> fA mod 64 = 0 -> fA + 64 <= rt_sp0 RT Σ - STACK_WIN -> (fA + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= fA) ->
  (forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) usp x -> ~ (fA <= x < fA + 64) /\ ~ (shad fA <= x < shad fA + 8)) ->
  (sp1 = usp - 96 \/ sp1 = usp - 112) -> sp1 mod 32 = 0 ->
  GPI CP Σ Σc c s st m mm usp lo sp1 fA tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 ->
  frm0 fc ->
  ASTA RT Σc (pin PMc mo0)
    (* 1.4: s2 = fA, s3 = cv, s4 = the state, s5 = fA, s6 = shad fA, s7 = SHB *)
    (eq (MS (mkR ra' (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 (wz fA) (wz cv)
                 (wz (addr (g_self g0))) (wz fA) (wz (fA ≫ 3 + 2147450880)) (wz SHB) s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz GPC_P494) fc None mm (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF
    (match gpc_fast g1 cv with
     | Some g2 => gret gops (Some g2, Z.land cv 255)
     | None => gbind gops (gz_write gops gfuel g1 [Z.land cv 255] 1)
                 (fun x => let '(g2, put) := x in gret gops (Some g2, if put =? 1 then Z.land cv 255 else -1))
     end) st
    (gpc_Q CP Σ c s m lo (Some g0) (addr (g_self g0)) ra (wz usp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof.
  intros CP cv Σ Σc c s st m mm usp lo sp1 fA g0 g1 PMc mo0 cf ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hfd Hms Hcv USP0 USPT Henv HART Hcall LOU Hlo Hceil Hfk Hcr
    Hlvr Hroom F0 F64 FLO FPL FRESH HSP SP32 HW Hfc HA.
  pose proof HW as HW0.
  destruct HW as ((Henv1 & Htp1 & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & Eself1 & ART1 & MI1 & FRS1 & SP1 & VS1
                  & CR1 & LV1 & LK1 & STK1 & (j0 & jg & SL1 & GAP1) & SAV1 & SHB1 & Hwok1 & Hwr1 & Hszo1 & Hec1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hcall as (ST0 & LOW & LRT & USPH & USP16).
  pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  assert (EUSP : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; ul).
  rewrite EUSP in LRT, USPH, USP16, ST0.
  assert (LOW1 : rt_sp0 RT Σc - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
  assert (FLO' : fA + 64 <= lo) by lia.
  destruct (Hwok1) as (Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1).
  destruct (Hapi1 g1 eq_refl) as (Hsrc1 & Hwa1 & _).
  assert (Hmw1 : g_mode g1 = GZ_WRITE) by (rewrite Emd1; exact Hmw0).
  destruct (Hwa1 Hmw1) as (Hfresh1 & Hroom1 & Hsi1 & Hmsg1 & Hout1 & Hflat1 & Hsw1).
  pose proof Hgzf1 as Hgzf1'. destruct Hgzf1' as [[Hfile1 Hrel1] Hok1]. destruct (Hok1 g1 eq_refl) as [Hgok1 [Hnz1 Hhi1]].
  pose proof Hgok1 as Hgo1. gz_ok_parts Hgo1.
  set (A := addr (g_self g0)) in *.
  assert (INA : In (A, 248) (rt_live RT Σc)).
  { rewrite Forall_forall in Hlive1. pose proof (Hlive1 _ (or_introl eq_refl)) as X. cbn [fst snd] in X.
    rewrite Eself1 in X. exact X. }
  pose proof (af_live_range RT AF Σc mm _ _ ART1 INA) as (HAp0 & HAe & _).
  pose proof (Halign _ _ _ _ _ _ _ Henv1) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  rewrite Eself1 in HA8.
  pose proof Hrel1 as Hrel1'.
  destruct Hrel1' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  rewrite Eself1 in Hhead, Hzs.
  unfold GZ_OFF_STRM in Hzs.
  unfold gpc_fast.
  destruct (Z.eq_dec (g_size g1) 0) as [Hs0|Hs0].
  - (* nothing allocated: the slow path *)
    rewrite (proj2 (Z.eqb_eq _ _) Hs0). cbv iota beta.
    rewrite Hs0 in Hhead.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
    { intros ms <-. eapply (gzputc_w494z RT AF A); [exact HAp0| exact HA8| ul| exact ART1| exact INA| exact Hhead| exact MI1]. }
    intros c2 HA2x. destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (a0x & a1x & a4x & ->) & HA2). clear HA2x.
    exact (gpc_slow CP cv Σ Σc c s st m mm usp lo sp1 fA g0 g1 PMc mo0 c2 ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             ra' t0 t1 t2 a0x a1x a2 a3 a4x a5 a6 a7 t3 t4 t5 t6 F fc Hfd Hms Hcv USP0 USPT Henv HART Hcall LOU Hlo Hceil
             Hfk Hcr Hlvr Hroom F0 F64 FLO FPL FRESH HSP SP32 HW0 Hfc HA2).
  - (* the buffers exist: room in [in] (the fast path), or not (the slow path) *)
    rewrite (proj2 (Z.eqb_neq _ _) Hs0). change (negb false) with true. cbv iota beta zeta.
    destruct Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
    destruct (F1 Hs0) as (pin & Epin & Einp).
    assert (Hdl : zlen (b_data (g_in g1)) = 2 * g_size g1) by (rewrite (Hinlen Hs0), Hmw1; reflexivity).
    assert (Hinr : 0 < inp /\ inp + 2 * g_size g1 < 2 ^ 63).
    { pose proof Hrng as R. unfold gz_fp, gz_allocs, fp_of in R. rewrite (zf_owned_split _ _ g1 pin Hs0 Epin) in R.
      cbn [map fst snd] in R. apply Forall_inv_tail in R. apply Forall_inv in R. cbn [fst snd] in R.
      rewrite <- Einp, Hdl in R. lia. }
    assert (Hsep_in : A + 248 <= inp \/ inp + 2 * g_size g1 <= A).
    { pose proof Hdisj as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (zf_owned_split _ _ g1 pin Hs0 Epin) in D.
      cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
      rewrite Eself1, <- Einp in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl in D1. lia. }
    (* next_in is [in] when something is pending ([in_off] is 0 then) *)
    assert (Eni : s_ain (g_strm g1) <> 0 -> ni = inp /\ s_src (g_strm g1) = SrcIn 0).
    { intros Ha. destruct (Hsrc1 Ha) as [off Eoff]. pose proof (F7 Ha) as E7. rewrite Eoff in E7.
      pose proof (Hflat1 Ha) as Eio. unfold in_off in Eio. rewrite Eoff in Eio. subst off. split; [lia| exact Eoff]. }
    pose proof (Hroom1 Hs0) as Hrm.
    assert (Eg1s : g_size (if s_ain (g_strm g1) =? 0 then set_src (SrcIn 0) g1 else g1) = g_size g1)
      by (destruct (s_ain (g_strm g1) =? 0); reflexivity).
    assert (Eh : in_off (if s_ain (g_strm g1) =? 0 then set_src (SrcIn 0) g1 else g1)
                 + s_ain (g_strm (if s_ain (g_strm g1) =? 0 then set_src (SrcIn 0) g1 else g1)) = s_ain (g_strm g1)).
    { destruct (Z.eqb_spec (s_ain (g_strm g1)) 0) as [E0|E0].
      - change (in_off (set_src (SrcIn 0) g1)) with 0.
        change (s_ain (g_strm (set_src (SrcIn 0) g1))) with (s_ain (g_strm g1)). lia.
      - rewrite (Hflat1 E0). lia. }
    rewrite Eh, Eg1s.
    destruct (Z.ltb_spec (s_ain (g_strm g1)) (g_size g1)) as [Hlt|Hge]; cbv iota.
    + (* room in [in]: the byte at [have] = avail_in, the release, gzputc's return *)
      assert (Eg1' : (if s_ain (g_strm g1) =? 0 then set_src (SrcIn 0) g1 else g1) = set_src (SrcIn 0) g1).
      { destruct (Z.eqb_spec (s_ain (g_strm g1)) 0) as [E0|E0]; [reflexivity|].
        symmetry. apply gpc_set_src_same. exact (proj2 (Eni E0)). }
      rewrite Eg1'.
      lazymatch goal with |- context [gret gops (Some ?G2, _)] => set (g2 := G2) end.
      assert (Hai : 0 <= s_ain (g_strm g1) < zlen (b_data (g_in g1))) by lia.
      pose proof Hdl as Hdl'. unfold zlen in Hdl'.
      assert (Eni' : (if s_ain (g_strm g1) =? 0 then inp else ni) = inp).
      { destruct (Z.eqb_spec (s_ain (g_strm g1)) 0) as [E0|E0]; [reflexivity| exact (proj1 (Eni E0))]. }
      (* [in] around [have]: the byte there as a cell *)
      pose proof Hmem as (Hinm & _). specialize (Hinm Hs0).
      rewrite (gpc_split1 (b_data (g_in g1)) (s_ain (g_strm g1)) Hai) in Hinm.
      unfold gz_bytes in Hinm. rewrite !map_app in Hinm.
      apply u8arr_appA in Hinm. destruct Hinm as [HinA Hinm].
      rewrite length_map, length_firstn in Hinm.
      replace (inp + Z.of_nat (Init.Nat.min (Z.to_nat (s_ain (g_strm g1))) (length (b_data (g_in g1)))))
        with (inp + s_ain (g_strm g1)) in Hinm by (unfold zlen in Hai; lia).
      apply u8arr_appA in Hinm. destruct Hinm as [HinB HinC].
      cbn [map length] in HinB, HinC. change (Z.of_nat 1) with 1 in HinC.
      pose proof (gpc_C1_u8 mm _ _ HinB) as BIN.
      assert (Eow : owned (Some g1) = [(g_self g1, GZ_STATE_SIZE)] ++ (pin, zlen (b_data (g_in g1)))
                                        :: zf_rest dblocks iblocks g1).
      { change (owned (Some g1)) with ((g_self g1, GZ_STATE_SIZE) :: gz_owned dblocks iblocks g1).
        rewrite (zf_owned_split _ _ g1 pin Hs0 Epin). reflexivity. }
      assert (INP : In (inp, zlen (b_data (g_in g1))) (rt_live RT Σc)).
      { pose proof Hlive1 as L. rewrite Eow in L. pose proof (Forall_inv (Forall_inv_tail L)) as X. cbn [fst snd] in X.
        rewrite <- Einp in X. exact X. }
      pose proof (af_live_range RT AF Σc mm _ _ ART1 INP) as (_ & HPe & _).
      (* the walk's arithmetic premises, each from the few facts it needs (lia is slow in this context) *)
      assert (Q1 : 0 < g_size g1 < 2 ^ 31) by (clear - Hsize Hs0; lia).
      assert (Q2 : 0 <= s_ain (g_strm g1) < 2 ^ 31) by (clear - Hsize Hlt Hai; lia).
      assert (Q3 : s_ain (g_strm g1) <> 0 -> ni + s_ain (g_strm g1) - inp = s_ain (g_strm g1))
        by (intros Ha; destruct (Eni Ha) as [E1 _]; clear - E1; lia).
      assert (Q4 : 0 <= s_ain (g_strm g1) < g_size g1) by (clear - Hlt Hai; lia).
      assert (Q5 : s_ain (g_strm g1) < zlen (b_data (g_in g1))) by (clear - Hai; lia).
      assert (Q6 : s_ain (g_strm g1) <> 0 -> 0 < ni < 2 ^ 63)
        by (intros Ha; destruct (Eni Ha) as [E1 _]; clear - E1 Hinr Hsize; lia).
      assert (Q7 : 0 < inp) by (clear - Hinr; lia).
      assert (Q8 : inp + zlen (b_data (g_in g1)) < 2 ^ 63) by (clear - Hinr Hdl; lia).
      assert (Q9 : inp + s_ain (g_strm g1) + 1 <= A \/ A + 248 <= inp + s_ain (g_strm g1))
        by (clear - Hsep_in Hlt Hai; lia).
      assert (Q10 : - 2 ^ 62 <= x_pos (g_x g1) < 2 ^ 62).
      { pose proof (Hroom g0 eq_refl) as Hr0. unfold gz_used in Hu1. unfold POS_MAX in *.
        clear - Hr0 Hu1 Hpos Hskip. destruct (g_seek g0 =? 0), (g_seek g1 =? 0); lia. }
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
      { intros ms <-. eapply (gzputc_wfast RT AF A) with (lo := lo) (ni := ni) (hv := s_ain (g_strm g1))
          (N := zlen (b_data (g_in g1))) (cv := cv);
          [exact HAp0| exact HA8| ul| exact ART1| exact LOW1| exact INA| exact INP| exact Hhead| exact Q1| exact Hzs
          | exact Q2| exact Q3| intros E; exact E| exact Q4| exact Q5| exact Q6| exact Q7| exact Q8| exact BIN| exact Q9
          | exact Q10| exact MI1]. }
      intros c2 HA2x.
      destruct (ASTA_unpack RT Σc _ _ c2 HA2x)
        as (ms2 & (a2x & a3x & a4x & a5x & a6x & a7x & t0x & m2 & -> & GH2 & ZS2 & BIN2 & MU2 & WM2 & MI2) & HA2).
      clear HA2x. rewrite Eni' in ZS2.
      (* the runtime: the stores were in the state block and in [in] *)
      assert (ART2 : ART RT Σc m2).
      { apply (ART_of_munch RT AF Σc mm m2 _ lo ART1 LOW1 MU2 WM2).
        apply wclient_cons; [intros y Hy; right; right; left; exists A, 248; split; [exact INA| lia]|].
        apply wclient_cons; [| apply wclient_nil]. intros y Hy. right; right; left.
        exists inp, (zlen (b_data (g_in g1))). split; [exact INP| lia]. }
      (* [in]'s new bytes *)
      assert (HinAll : u8arr bsegs m2 inp (gz_bytes (lset1 (b_data (g_in g1)) (s_ain (g_strm g1)) (Z.land cv 255)))).
      { rewrite (gpc_lset1_split _ _ _ Hai). unfold gz_bytes. rewrite !map_app.
        apply (proj2 (u8arr_appA _ _ _ _)). split.
        - eapply u8arr_transport; [exact HinA| exact MU2| exact WM2|]. rewrite length_map, length_firstn.
          cbn [disjoint_from]. clear - Hsep_in Hai Hdl Hlt. unfold zlen in *. split; [lia| split; [lia| exact I]].
        - rewrite length_map, length_firstn.
          replace (inp + Z.of_nat (Init.Nat.min (Z.to_nat (s_ain (g_strm g1))) (length (b_data (g_in g1)))))
            with (inp + s_ain (g_strm g1)) by (unfold zlen in Hai; lia).
          apply (proj2 (u8arr_appA _ _ _ _)). split.
          + cbn [map]. rewrite <- gpc_byte. exact (gpc_u8_C1 _ _ _ BIN2).
          + cbn [map length]. change (Z.of_nat 1) with 1.
            eapply u8arr_transport; [exact HinC| exact MU2| exact WM2|]. rewrite length_map, length_skipn.
            cbn [disjoint_from]. clear - Hsep_in Hai Hdl Hlt. unfold zlen in *. split; [lia| split; [lia| exact I]]. }
      assert (Hrel2 : GzRel.gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 (addr (g_self g1)) g2).
      { eapply (gz_rel_zin bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri
                 mm m2 g1 g2 nxt inp outp start skip ni inp no ti to how eof past rst ao pad0 pad1 p1 p2
                 nxt start skip no how eof past rst ao).
        - exact Hs0.
        - exact (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7 F8))))))).
        - exact Hmem.
        - exact Hz.
        - exact Hdisj.
        - exact Hrng.
        - eapply zf_hzin_keeps; [exact Hs0| exact Epin| exact Hdisj| | exact WM2].
          eapply munch_weaken; [| exact MU2]. intros y Hy. cbn [outside] in Hy |- *.
          rewrite Eself1, <- Einp in Hy. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hy.
          destruct Hy as (Hy1 & Hy2 & _). clear - Hy1 Hy2 Hai Hlt Hdl. unfold zlen in *.
          split; [lia| split; [lia| exact I]].
        - rewrite Eself1. exact GH2.
        - rewrite Eself1. unfold GZ_OFF_STRM. exact ZS2.
        - (* 1.4: gz_fields' ninth conjunct (next_in on a write handle) for the new handle: SrcIn 0 *)
          destruct F8 as [F8a F9].
          refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj _ (conj F8a _)))))))).
          + intros _. cbn. lia.
          + intros _. split; [| intros E; exfalso; exact (Hs0 E)].
            intros _. change (s_src (g_strm g2)) with (SrcIn 0). cbv iota. left. split; [lia|]. unfold zlen. lia.
        - exact HinAll.
        - intros _. exists 0. split; [reflexivity|]. split; [lia|].
          change (b_data (g_in g2)) with (lset1 (b_data (g_in g1)) (s_ain (g_strm g1)) (Z.land cv 255)).
          rewrite gpc_zlen_lset1 by lia. change (s_ain (g_strm g2)) with (s_ain (g_strm g1) + 1). lia.
        - reflexivity.
        - reflexivity.
        - change (b_data (g_in g2)) with (lset1 (b_data (g_in g1)) (s_ain (g_strm g1)) (Z.land cv 255)).
          apply gpc_zlen_lset1. lia.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity. }
      assert (Hok2 : gz_ok g2).
      { apply zw_ok_cp; [apply zw_ok_src; exact Hgok1| | |].
        - change (b_data (g_in (set_src (SrcIn 0) g1))) with (b_data (g_in g1)). apply gpc_zlen_lset1. lia.
        - change (s_ain (g_strm (set_src (SrcIn 0) g1))) with (s_ain (g_strm g1)). lia.
        - change (x_pos (g_x (set_src (SrcIn 0) g1))) with (x_pos (g_x g1)).
          pose proof (Hroom g0 eq_refl) as Hr0. unfold gz_used in Hu1. unfold POS_MAX in *.
          destruct (g_seek g0 =? 0), (g_seek g1 =? 0); lia. }
      assert (Hgzf2 : gzh st m2 A (Some g2)).
      { split; [split; [exact (eq_sym Eself1)| rewrite <- Eself1; exact Hrel2]|].
        intros g' E. injection E as <-. split; [exact Hok2| split; lia]. }
      (* the env and the client's memory at m2, by law_A_keep from the entry *)
      assert (STKu : stk bsegs mm lo usp).
      { apply (stk_merge bsegs mm lo (usp + -72) usp); [| | destruct HSP; subst sp1; ul].
        - apply (stk_merge bsegs mm lo sp1 (usp + -72)); [exact STK1| | destruct HSP; subst sp1; ul].
          apply (stk_merge bsegs mm sp1 (sp1 + 24) (usp + -72)); [| | destruct HSP; subst sp1; lia].
          + pose proof (stk_of_rw_cells bsegs _ _ _ SL1) as S. cbn [cells_size csize Nat.add] in S. exact S.
          + pose proof (stk_of_rw_cells bsegs _ _ _ GAP1) as S. cbn [cells_size csize] in S.
            rewrite Nat.add_0_r, Z2Nat.id in S by (destruct HSP; subst sp1; lia).
            replace (sp1 + 24 + (usp + -72 - (sp1 + 24))) with (usp + -72) in S by lia. exact S.
        - pose proof (stk_of_rw_cells bsegs _ _ _ SAV1) as S. unfold gpc_saved in S. cbn [cells_size csize Nat.add] in S.
          replace (usp + -72 + Z.of_nat 72) with usp in S by lia. exact S. }
      assert (STK2u : stk bsegs m2 lo usp)
        by (eapply stk_transport_disjoint; [exact STKu| exact MU2| exact WM2| cbn [disjoint_from]; ul]).
      assert (Hin_b : In (A, A + 248) (fp_of addr (owned (Some g1)))).
      { rewrite Eow. cbn [fp_of map app fst snd]. left. rewrite Eself1. reflexivity. }
      assert (Hin_c : In (inp, inp + zlen (b_data (g_in g1))) (fp_of addr (owned (Some g1)))).
      { rewrite Eow. cbn [fp_of map app fst snd]. right; left. rewrite <- Einp. reflexivity. }
      assert (AGR2 : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz usp)) (bv_unsigned a) ->
                       aclient (rt_live RT Σc) (rt_frames RT Σc) (bv_unsigned (wz usp)) (bv_unsigned a) ->
                       outside (fp_of addr (owned (Some g1))) (bv_unsigned a) -> m2 a = mm a).
      { intros a _ _ Ho. apply MU2. pose proof (outside_mem _ _ _ _ Hin_b Ho) as O1.
        pose proof (outside_mem _ _ _ _ Hin_c Ho) as O2. cbn [outside]. clear - O1 O2 Hai.
        split; [lia| split; [lia| exact I]]. }
      destruct (HlawA Σ Σc c s m (owned (Some g0)) (wz usp) tp lo st mm m2 (owned (Some g1)) (wz usp) Henv HART
                  (Z.le_refl _) (conj Henv1 (conj Htp1 (conj Hlive1 (conj Hcl1 (conj Hcf1 Hbd1))))) ART1 AGR2 WM2 MI2
                  ltac:(rewrite EUSP; exact STK2u)) as [Henv2 Hfr2].
      assert (Eog : owned (Some g2) = owned (Some g1)).
      { change (owned (Some g2)) with ((g_self g1, GZ_STATE_SIZE) :: gz_owned dblocks iblocks g2).
        change (owned (Some g1)) with ((g_self g1, GZ_STATE_SIZE) :: gz_owned dblocks iblocks g1).
        rewrite (zf_owned_split _ _ g2 pin Hs0 Epin), (zf_owned_split _ _ g1 pin Hs0 Epin).
        change (b_data (g_in g2)) with (lset1 (b_data (g_in g1)) (s_ain (g_strm g1)) (Z.land cv 255)).
        rewrite gpc_zlen_lset1 by lia. reflexivity. }
      (* gzputc's frame, the fake frame and its shadow at m2 *)
      assert (AW : forall a0 cs, rw_cells bsegs mm a0 cs -> lo <= a0 -> rw_cells bsegs m2 a0 cs).
      { intros a0' cs Hc Ha. eapply (rw_cells_transport bsegs _ mm m2); [exact Hc| exact MU2| exact WM2|].
        cbn [disjoint_from]. split; [lia| split; [lia| exact I]]. }
      pose proof (AW _ _ SL1 ltac:(destruct HSP; subst sp1; ul)) as SL2.
      pose proof (AW _ _ GAP1 ltac:(destruct HSP; subst sp1; ul)) as GAP2.
      pose proof (AW _ _ SAV1 ltac:(destruct HSP; subst sp1; ul)) as SAV2.
      assert (STK2' : stk bsegs m2 lo (usp + -72)).
      { apply (stk_merge bsegs m2 lo sp1 (usp + -72)); [| | destruct HSP; subst sp1; ul].
        - eapply stk_transport_disjoint; [exact STK1| exact MU2| exact WM2| cbn [disjoint_from]; ul].
        - apply (stk_merge bsegs m2 sp1 (sp1 + 24) (usp + -72)); [| | destruct HSP; subst sp1; lia].
          + pose proof (stk_of_rw_cells bsegs _ _ _ SL2) as S. cbn [cells_size csize Nat.add] in S. exact S.
          + pose proof (stk_of_rw_cells bsegs _ _ _ GAP2) as S. cbn [cells_size csize] in S.
            rewrite Nat.add_0_r, Z2Nat.id in S by (destruct HSP; subst sp1; lia).
            replace (sp1 + 24 + (usp + -72 - (sp1 + 24))) with (usp + -72) in S by lia. exact S. }
      assert (INF : In (fA, 0%nat) (rt_frames RT Σc)) by (rewrite FRS1; left; reflexivity).
      assert (E3 : fA ≫ 3 = fA / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
      destruct (af_frames_wr RT AF Σc m2 fA 0 ART2 INF) as [Wf2 Ws2]. change (fs_size 0) with 64 in Wf2, Ws2.
      change (64 - 8) with 56 in Wf2. change (64 / 8) with 8 in Ws2.
      unfold shad, SHB in Ws2. rewrite <- E3 in Ws2.
      destruct (wr_at_rw_CB m2 fA 8 (wr_at_sub m2 fA 56 fA 8 Wf2 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jh2 & HD2).
      destruct (wr_at_rw_CB m2 (fA ≫ 3 + 2147450880) 8 Ws2 ltac:(lia)) as (js2 & SH2).
      change (Z.to_nat 8) with 8%nat in HD2, SH2.
      (* the credit: the byte raises the potential by at most C + K *)
      assert (HPhi : gz_Phi C KC phi g2 <= CBA g1 1).
      { rewrite (gz_Phi_eq C KC phi g1 g2 1 eq_refl eq_refl eq_refl eq_refl).
        pose proof (gz_ind_range g1) as I1. pose proof (gz_ind_range g2) as I2.
        pose proof (cr_alloc_nonneg C PHI0 HC HPHI0 (cr_of FGz_init) g1 (proj2 (proj2 (proj2 Hres)))) as Al.
        assert (Hk : KC * (gz_ind g2 - gz_ind g1) <= KC * 1) by (apply Z.mul_le_mono_nonneg_l; lia).
        unfold cr_bytesa, cr_bytes. clear - Hk Al. lia. }
      unfold gpc_Q. rewrite gret_mret.
      eapply (gpc_finish CP (fun r => cr_backo C KC phi (fst r)) (lv_of FGzputc) (fun r0 q0 n0 w0 => rapi (Some g0) 1 A r0 q0 n0 w0 /\ sz_keep (Some g0) (fst r0) /\ errno_cellA n0) (Some g0)
                (Some g2, Z.land cv 255) s st c Σ Σc PMc mo0 m m2 fA lo)
        with (v := wz (Z.land cv 255)).
      * exact Hfd.
      * exact Hms.
      * exact Henv.
      * exact HART.
      * exact Hcall.
      * rewrite EUSP. exact LOU.
      * exact FRS1.
      * exact SP1.
      * exact VS1.
      * cbv beta. cbn [fst]. erewrite cr_backo_write by (first [exact Hmw1 | exact Hmw | exact Hmw0 | exact (eq_trans Emd3 Hmw) | exact (eq_trans Emd3 Hmw0) | assumption | congruence]).
        unfold cr_back. lia.
      * destruct Hres as (_ & _ & Hlv & _). lia.
      * cbn [fst]. rewrite Eog. exact LK1.
      * exact F0.
      * exact F64.
      * exact FLO.
      * exact FPL.
      * rewrite EUSP. exact FRESH.
      * exact ART2.
      * exact MI2.
      * cbn [fst]. rewrite Eog. exact (conj Henv2 (conj Htp1 (conj Hlive1 (conj Hcl1 (conj Hcf1 Hbd1))))).
      * exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono _ _ _ _ _ (wz usp) (wz usp) [] ERRNO_IV Hfr2 (Z.le_refl _) (fun _ _ => I))).
      * (* 1.4: errno's cell, past the stores into the state block and [in] (live chunks, apart from the TLS) *)
        refine (errno_munch mm m2 _ Hec1 MU2 WM2 _). cbn [disjoint_from].
        pose proof (af_live_range RT AF Σc mm _ _ ART1 INA) as (_ & _ & RA).
        pose proof (af_live_range RT AF Σc mm _ _ ART1 INP) as (_ & _ & RI).
        clear - RA RI Hai. unfold TP_A, SEGTOP_A in *. split; [lia| split; [lia| exact I]].
      * rewrite EUSP. exact STK2'.
      * rewrite EUSP. exact SAV2.
      * exact HD2.
      * exact SH2.
      * intros m' K' WM' Hec'. cbn [fst snd].
        split; [| split; [intros _ g' E Hm; injection E as <-; destruct (Hszo1 g1 eq_refl Hm) as [S X]; split; [exact S| change (x_pos (g_x g2)) with (x_pos (g_x g1) + 1); lia]| exact Hec']].
        unfold res_api, res_file. cbn [fst snd].
        split; [split; [rewrite gzw_wz; reflexivity|
                        exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st m2 m' _ g2
                                 Hgzf2 (fun _ => ex_intro _ 0 eq_refl) K')]|].
        split; [pose proof (gpc_land_range cv); lia|].
        split.
        -- split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
           split; [exact Emd1|]. split; [exact Efd1|].
           unfold gz_used in Hu1 |- *. change (x_pos (g_x g2)) with (x_pos (g_x g1) + 1).
           change (g_seek g2) with (g_seek g1). change (g_skip g2) with (g_skip g1).
           clear - Hu1 Hx1. destruct (g_seek g0 =? 0), (g_seek g1 =? 0); lia.
        -- apply api_of_wA.
           ++ exact Hmw1.
           ++ split; [intros E; exfalso; exact (Hs0 E)| exact (proj2 Hfresh1)].
           ++ exact Hmsg1.
           ++ exact Hout1.
           ++ intros _. exists 0. reflexivity.
           ++ intros _ _. change (in_off g2) with 0. change (s_ain (g_strm g2)) with (s_ain (g_strm g1) + 1).
              change (g_size g2) with (g_size g1). clear - Hlt. lia.
           ++ intros _. reflexivity.
           ++ exists 0. reflexivity.
           ++ exact Hsw1.
      * exact Hfc.
      * rewrite EUSP. exact HA2.
    + (* no room: the slow path *)
      assert (Ha0 : s_ain (g_strm g1) <> 0) by (clear - Hge Hs0 Hsize; lia).
      destruct (Eni Ha0) as [Eni0 Esrc0].
      assert (Hrm' : s_ain (g_strm g1) <= g_size g1).
      { specialize (Hrm Ha0). unfold in_off in Hrm. rewrite Esrc0 in Hrm. lia. }
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
      { intros ms <-. eapply (gzputc_wfull RT AF A) with (hv := s_ain (g_strm g1));
          [exact HAp0| exact HA8| ul| exact ART1| exact INA| exact Hhead| lia| exact Hzs| lia| lia| lia| lia| lia
          | exact MI1]. }
      intros c2 HA2x.
      destruct (ASTA_unpack RT Σc _ _ c2 HA2x)
        as (ms2 & (a0x & a1x & a2x & a3x & a4x & a5x & a6x & a7x & ->) & HA2). clear HA2x.
      exact (gpc_slow CP cv Σ Σc c s st m mm usp lo sp1 fA g0 g1 PMc mo0 c2 ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
               s11 ra' t0 t1 t2 a0x a1x a2x a3x a4x a5x a6x a7x t3 t4 t5 t6 F fc Hfd Hms Hcv USP0 USPT Henv HART Hcall LOU
               Hlo Hceil Hfk Hcr Hlvr Hroom F0 F64 FLO FPL FRESH HSP SP32 HW0 Hfc HA2).
Qed.

(** gz_zero's result keeps [w_okA] of the entry handle (GzBW/PGzflushB's [fl_wok_zero]). *)
(** 1.4: gz_zero's handle keeps [w_okA] (PGzflushB's [fl_wok_zero], word for word). *)
Lemma gpc_wok_zero : forall (g0 g g1 : G), w_okA g0 g -> g_skip g <> 0 -> gz_ok g ->
  fresh_ok g1 -> msg_ok g1 -> out_ok g1 -> w_back g g1 ->
  gz_used g1 <= x_pos (g_x g) + g_skip g -> x_pos (g_x g) <= x_pos (g_x g1) ->
  s_ain (g_strm g1) = 0 -> w_okA g0 g1.
Proof.
  intros g0 g g1 Hw Hsk Hgok Hfr Hmsg Hout Hwb Hu Hx Hs0.
  pose proof (gz_ok_seek g Hgok) as Es. replace (g_skip g =? 0) with false in Es by (symmetry; apply Z.eqb_neq; exact Hsk).
  assert (Ug : gz_used g = x_pos (g_x g) + g_skip g) by (unfold gz_used; rewrite Es; reflexivity).
  pose proof Hw as (_ & _ & _ & _ & Hu0 & _).
  eapply (w_ok_backA g0 g g1); [exact Hw | exact Hfr | exact Hmsg | exact Hout | exact Hwb | lia | exact Hx
                               | exact (fun _ H => False_ind _ (H Hs0))].
Qed.

(** A pending skip (1.4), from gz_error's return (GPC_RAE) with gz_error's handle [g1]: gz_zero(state) with the client
    [cl_push c (fA, 0)] (its frame law keeps the local byte's shadow); on -1 the release and gzputc's return, on 0 the
    test on size ([gpc_from494]) with gz_zero's handle.  The credit: gzputc's [cr_flusho] for [g1] (gz_error changes
    none of its terms) and [C]; gz_zero costs gz_init's part and the potential (the skip is counted, gz_ok's seek
    law), and gives back its result's potential. *)
Lemma gpc_seek : forall (CP cv : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (usp lo sp1 fA : Z)
    (g0 g1 : G) (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  fdfs_only PMc -> mat_stable PMc -> in_int cv -> 0 <= usp -> usp + 16 <= USTACK_TOP ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g0)) (wz usp) tp lo -> ART RT Σ m ->
  call_ok RT Σ m (wz usp) lo -> lo + 112 + RT_STACK <= usp -> lo <= usp - stack_of FGzputc ->
  usp <= rt_ceil RT Σ -> (length (rt_frames RT Σ) + fk_of FGzputc <= FRAMES_MAX)%nat -> CP <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of FGzputc) <= LIVE_MAX -> gz_room (Some g0) 1 ->
  0 < fA -> fA mod 64 = 0 -> fA + 64 <= rt_sp0 RT Σ - STACK_WIN -> (fA + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= fA) ->
  (forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) usp x -> ~ (fA <= x < fA + 64) /\ ~ (shad fA <= x < shad fA + 8)) ->
  (sp1 = usp - 96 \/ sp1 = usp - 112) -> sp1 mod 32 = 0 ->
  GPI CP Σ Σc c s st m mm usp lo sp1 fA tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 ->
  rt_credit RT Σ - CP + cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g1) + C <= rt_credit RT Σc ->
  (length (rt_live RT Σc) <= length (rt_live RT Σ) + lv_of FGz_error)%nat ->
  g_skip g1 <> 0 ->
  frm0 fc ->
  ASTA RT Σc (pin PMc mo0)
    (eq (MS (mkR ra' (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 (wz fA) (wz cv)
                 (wz (addr (g_self g0))) (wz fA) (wz (fA ≫ 3 + 2147450880)) (wz SHB) s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz GPC_RAE) fc None mm (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF
    (gbind gops (gz_zero gops gfuel g1)
       (fun x => let '(g2, r1) := x in
                 if r1 =? -1 then gret gops (Some g2, -1)
                 else match gpc_fast g2 cv with
                      | Some g3 => gret gops (Some g3, Z.land cv 255)
                      | None => gbind gops (gz_write gops gfuel g2 [Z.land cv 255] 1)
                                  (fun y => let '(g3, put) := y in
                                            gret gops (Some g3, if put =? 1 then Z.land cv 255 else -1))
                      end)) st
    (gpc_Q CP Σ c s m lo (Some g0) (addr (g_self g0)) ra (wz usp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof.
  intros CP cv Σ Σc c s st m mm usp lo sp1 fA g0 g1 PMc mo0 cf ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hfd Hms Hcv USP0 USPT Henv HART Hcall LOU Hlo Hceil Hfk Hcr
    Hlvr Hroom F0 F64 FLO FPL FRESH HSP SP32 HW CRs LVs Hsk Hfc HA.
  destruct HW as ((Henv1 & Htp1 & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & Eself1 & ART1 & MI1 & FRS1 & SP1 & VS1
                  & _ & _ & LK1 & STK1 & (j0 & jg & SL1 & GAP1) & SAV1 & SHB1 & Hwok1 & Hwr1 & Hszo1 & Hec1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hcall as (ST0 & LOW & LRT & USPH & USP16).
  pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  assert (EUSP : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; ul).
  rewrite EUSP in LRT, USPH, USP16, ST0.
  assert (ESP1 : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; destruct HSP; subst sp1; ul).
  assert (LOW1 : rt_sp0 RT Σc - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
  assert (FLO' : fA + 64 <= lo) by lia.
  assert (E3 : fA ≫ 3 = fA / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (Hsh0 : 0 <= fA ≫ 3) by (rewrite E3; apply Z.div_pos; lia).
  assert (INF : In (fA, 0%nat) (rt_frames RT Σc)) by (rewrite FRS1; left; reflexivity).
  pose proof (af_frames_range RT AF Σc mm fA 0 ART1 INF) as (_ & _ & _ & FRA). change (fs_size 0) with 64 in FRA.
  pose proof Hwok1 as (Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1).
  assert (Hmw : g_mode g1 = GZ_WRITE) by (rewrite Emd1; exact Hmw0).
  destruct (Hapi1 g1 eq_refl) as (Hsrc1 & Hwa1 & _).
  destruct (Hwa1 Hmw) as (Hfresh1 & Hroom1 & _ & Hmsg1 & Hout1 & Hflat1).
  pose proof (proj2 (proj2 (proj2 Hres))) as Hcri.
  set (A := addr (g_self g0)) in *.
  rewrite Eself1 in Hgzf1.
  pose proof Hgzf1 as Hgzf1'. destruct Hgzf1' as [[_ Hrel1] Hok1]. destruct (Hok1 g1 eq_refl) as [Hgok1 [Hnz1 Hhi1]].
  pose proof Hgok1 as Hgo1. gz_ok_parts Hgo1.
  assert (INA : In (A, 248) (rt_live RT Σc)).
  { rewrite Forall_forall in Hlive1. pose proof (Hlive1 _ (or_introl eq_refl)) as X. cbn [fst snd] in X.
    rewrite Eself1 in X. exact X. }
  pose proof (af_live_range RT AF Σc mm _ _ ART1 INA) as (HAp0 & HAe & _).
  pose proof (Halign _ _ _ _ _ _ _ Henv1) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  rewrite Eself1 in HA8.
  pose proof Hrel1 as Hrel1'.
  destruct Hrel1' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hfields as Hfs. destruct Hfs as (_ & _ & _ & _ & _ & Hfskip & _). subst skip.
  rewrite Hmw in Hhead.
  (* the walk to gz_zero's entry (no store at 1.4: gz_zero(state) clears the skip itself) *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
  { intros ms <-. eapply (gzputc_wtozeroE RT AF A);
      [exact HAp0| exact HA8| ul| exact ART1| exact INA| exact Hhead| exact Hsk| | exact MI1].
    unfold POS_MAX, in_int in *. lia. }
  intros c2 HA2x.
  destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (a1x & ->) & HA2). clear HA2x.
  (* gz_zero's client: at sp1, the fake frame pushed *)
  assert (HenvS : env c st mm (owned (Some g1)) (wz sp1) tp lo).
  { apply (Lpush c st mm mm (owned (Some g1)) (wz usp) (wz sp1) tp lo Henv1);
      [rewrite ESP1, EUSP; destruct HSP; subst sp1; ul| apply munch_refl| apply wmono_refl| exact MI1]. }
  set (c' := cl_push c (fA, 0%nat)).
  assert (HenvC : env_A addr env cl_live cl_frames RT Σc c' st mm (owned (Some g1)) (wz sp1) tp lo).
  { split; [| split; [exact Htp1| split; [exact Hlive1| split; [| split]]]].
    - apply (Hpush_env c (fA, 0%nat) st mm (owned (Some g1)) (wz sp1) tp lo HenvS);
        [cbn [fst snd]; change (fs_size 0) with 64; lia| |
         cbn [fst]; exact (proj2 (af_frames_align RT AF Σc mm fA 0 ART1 INF))].
      apply Forall_forall. intros iv Hiv. unfold fp_of in Hiv. apply in_map_iff in Hiv as (pn & <- & Hpn).
      cbn [fst snd]. change (fs_size 0) with 64. rewrite Forall_forall in Hlive1. destruct (FRA _ _ (Hlive1 pn Hpn)); lia.
    - unfold c'. rewrite Hpush_live. exact Hcl1.
    - unfold c'. rewrite Hpush_frames. intros y [<-|Hy]; [exact INF| exact (Hcf1 y Hy)].
    - unfold c'. rewrite Hpush_live. exact Hbd1. }
  assert (Hin_c' : In (fA, 0%nat) (cl_frames c')) by (unfold c'; rewrite Hpush_frames; left; reflexivity).
  (* the credit: the skip is counted (gz_ok's seek law), so gz_zero costs gz_init's part and the potential *)
  pose proof (gz_ok_seek g1 Hgok1) as Esk.
  replace (g_skip g1 =? 0) with false in Esk by (symmetry; apply Z.eqb_neq; exact Hsk).
  assert (Hskp : gz_skp g1 = g_skip g1) by (unfold gz_skp; rewrite Esk; reflexivity).
  pose proof (cr_zeroa_counted C KC phi PHI0 (cr_of FGz_init) g1 Hskp) as Ezc.
  rewrite (cr_flusho_write C KC phi PHI0 (cr_of FGz_init) g1 Hmw) in CRs. unfold cr_flusha in CRs.
  pose proof (cr_alloc_nonneg C PHI0 HC HPHI0 (cr_of FGz_init) g1 Hcri) as Hal1.
  pose proof (gz_Phi_nonneg C KC phi HC HKC Hphi g1 ltac:(gz_ok_parts Hgok1; lia) ltac:(gz_ok_parts Hgok1; lia)) as HPh1.
  assert (Hrm : x_pos (g_x g1) + g_skip g1 <= POS_MAX).
  { pose proof (Hroom g0 eq_refl) as Hr. unfold gz_used in Hu1. rewrite Esk in Hu1. change (1 =? 0) with false in Hu1.
    cbv iota in Hu1. clear - Hr Hu1. destruct (g_seek g0 =? 0); lia. }
  assert (Hsk0 : 0 < g_skip g1 < 2 ^ 63) by (unfold POS_MAX, in_int in *; lia).
  pose proof (Hzero g1 A Hsk0 Hmw Hrm Hfresh1 Hmsg1 Hout1 Hsrc1 Hroom1) as HZ.
  rewrite Hpcz in HZ.
  rewrite gbind_mbind.
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  - exact HZ.
  - exact HenvC.
  - split; [split; [exact Hgzf1| reflexivity]|]. split; [exact Hwr1| exact Hec1].
  - constructor.
  - rewrite ESP1. destruct Hstk as (_ & HSz & _). destruct HSP; subst sp1; lia.
  - rewrite ESP1. clear - SP32. Z.div_mod_to_equations. lia.
  - exact Hfc.
  - exact (pin_fdfs_only PMc mo0 Hfd).
  - exact (pin_mat_stable PMc mo0 Hms).
  - exact ART1.
  - unfold call_ok. rewrite ESP1. split; [exact STK1|]. split; [exact LOW1|].
    split; [destruct HSP; subst sp1; ul|]. split; [destruct HSP; subst sp1; ul|]. clear - SP32. Z.div_mod_to_equations. lia.
  - rewrite ESP1, (rt_ceil_vsh RT Σ Σc VS1). destruct HSP; subst sp1; lia.
  - rewrite FRS1. cbn [length]. destruct Hres as (Hfz & _). lia.
  - clear - Ezc CRs Hcr Hal1 HPh1 HC HKC. lia.
  - destruct Hres as (_ & _ & Hlv & _). lia.
  - exact HA2.
  - intros [g2 r1] st' cf' (Σ3 & HC3 & FRS3 & CR3 & SP3 & VS3 & LV3 & LK3).
    cbv beta in CR3. unfold cr_back in CR3. cbn [fst] in CR3.
    destruct (asta_eq RT Σ3 _ _ cf' HC3) as (ms3 & (Hpost & Haft) & HC3').
    destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FF3 & fc3 & m6 &
                       -> & Hfc3 & (Henv6 & Htp6 & Hlive6 & Hcl6 & Hcf6 & Hbd6) & Hfr6 & Hkp6 & HR6).
    destruct Haft as (ART6 & MI6 & STK6). rewrite ESP1 in STK6. cbn [ms_mem fst snd] in *.
    destruct HR6 as (((Ea0 & Hgzf6) & Hfresh6 & Hmsg6 & Hout6) & Hwb6 & Hu6 & Hr1 & _ & Hx6 & _ & Hsz6 & _ & _ & Hai6
                     & Hsz06 & Hec6).
    replace (ret_pc (wz GPC_RAZ)) with (wz GPC_RAZ) in HC3'
      by (symmetry; apply ret_pc_even; unfold GPC_RAZ; lia).
    pose proof (gpc_wok_zero g0 g1 g2 Hwok1 Hsk Hgok1 Hfresh6 Hmsg6 Hout6 Hwb6 Hu6 Hx6 Hai6) as Hw2.
    destruct Hwb6 as (Emd3 & Efd3 & Hsr3 & _). destruct (Hsr3 Hsrc1 Hroom1) as [Hsrc3 Hroom3].
    (* back in gzputc: its frame from sp1 kept; the env at the entry's sp, for the client c *)
    assert (AGF : forall a0 cs, rw_cells bsegs mm a0 cs -> sp1 <= a0 -> rw_cells bsegs m6 a0 cs).
    { intros a0' cs Hc Ha. apply (rw_cells_agree_nw bsegs mm m6 _ _ Hc). intros y1 Hy1.
      apply (Labove c' st st' mm m6 (wz sp1) ERRNO_IV y1 Hfr6); [rewrite ESP1; lia|].
      unfold ERRNO_IV. cbn [outside]. split; [| exact I]. destruct HSP; subst sp1; unfold TP_A; ul. }
    pose proof (AGF _ _ SL1 ltac:(lia)) as SL6.
    pose proof (AGF _ _ GAP1 ltac:(destruct HSP; subst sp1; lia)) as GAP6.
    pose proof (AGF _ _ SAV1 ltac:(destruct HSP; subst sp1; lia)) as SAV6.
    assert (STKF6 : stk bsegs m6 sp1 (usp + -72)).
    { apply (stk_merge bsegs m6 sp1 (sp1 + 24) (usp + -72)); [| | destruct HSP; subst sp1; lia].
      - pose proof (stk_of_rw_cells bsegs _ _ _ SL6) as S. cbn [cells_size csize Nat.add] in S. exact S.
      - pose proof (stk_of_rw_cells bsegs _ _ _ GAP6) as S. cbn [cells_size csize] in S.
        rewrite Nat.add_0_r, Z2Nat.id in S by (destruct HSP; subst sp1; lia).
        replace (sp1 + 24 + (usp + -72 - (sp1 + 24))) with (usp + -72) in S by lia. exact S. }
    assert (STK6' : stk bsegs m6 lo (usp + -72))
      by (apply (stk_merge bsegs m6 lo sp1 (usp + -72)); [exact STK6| exact STKF6| destruct HSP; subst sp1; ul]).
    assert (STK6s : stk bsegs m6 sp1 usp).
    { apply (stk_merge bsegs m6 sp1 (usp + -72) usp); [exact STKF6| | destruct HSP; subst sp1; lia].
      pose proof (stk_of_rw_cells bsegs _ _ _ SAV6) as S. unfold gpc_saved in S. cbn [cells_size csize Nat.add] in S.
      replace (usp + -72 + Z.of_nat 72) with usp in S by lia. exact S. }
    pose proof (Lpop c st' m6 (owned (Some g2)) (wz usp) (wz sp1) tp lo s m (owned (Some g0))
                  (Hpop_env c (fA, 0%nat) st' m6 _ _ tp lo Henv6) (proj1 Henv)
                  ltac:(rewrite ESP1, EUSP; destruct HSP; subst sp1; lia) ltac:(rewrite ESP1, EUSP; exact STK6s)) as Henv7.
    assert (Henv7A : env_A addr env cl_live cl_frames RT Σ3 c st' m6 (owned (Some g2)) (wz usp) tp lo).
    { split; [exact Henv7| split; [exact Htp6| split; [exact Hlive6| split; [| split]]]].
      - unfold c' in Hcl6. rewrite Hpush_live in Hcl6. exact Hcl6.
      - intros y Hy. apply Hcf6. unfold c'. rewrite Hpush_frames. right. exact Hy.
      - unfold c' in Hbd6. rewrite Hpush_live in Hbd6. exact Hbd6. }
    pose proof (Hpop_frame c (fA, 0%nat) _ _ _ _ _ _ Hfr6) as Hfr6c.
    assert (Hfr7 : frame c s st' m m6 (wz usp) ERRNO_IV).
    { apply (Ltrans _ _ _ _ _ _ _ _ _ Hfr1).
      exact (Lmono _ _ _ _ _ (wz usp) _ ERRNO_IV ERRNO_IV Hfr6c
               ltac:(rewrite ESP1, EUSP; destruct HSP; subst sp1; lia) (fun x H => H)). }
    (* the local byte's shadow, kept by gz_zero's frame law (the fake frame is the client's) *)
    assert (SHB6 : bytes_at bsegs m6 (fA ≫ 3 + 2147450880 + 4) [Z_to_bv 8 1]).
    { eapply bytes_at_agree; [exact SHB1|]. intros a Ha. cbn [length Z.of_nat] in Ha.
      apply (Hkeptf c' st st' mm m6 (wz sp1) ERRNO_IV fA 0 a Hfr6 Hin_c').
      - right. split; [lia|]. change (fs_size 0) with 64. rewrite (shad_add fA 64) by lia. change (64 / 8) with 8.
        unfold shad, SHB. rewrite <- E3. clear - Ha. lia.
      - unfold ERRNO_IV. cbn [outside]. split; [| exact I]. clear - Ha Hsh0. unfold TP_A. lia. }
    assert (INF3 : In (fA, 0%nat) (rt_frames RT Σ3)) by (rewrite FRS3; exact INF).
    (* gz_zero's return: -1 to the release, 0 to the test on size *)
    cbv beta iota.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ3 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
              (asta_pin RT Σ3 _ _ cf' HC3')).
    { intros ms <-. rewrite Ea0.
      exact (gzputc_wzret r1 (wz GPC_RAZ) (wz sp1) gp tp u0 u1 u2 (wz usp) (wz sp1) b1 b2 b3 b4 b5 b6 b7 (wz fA) (wz cv)
               (wz A) (wz fA) (wz (fA ≫ 3 + 2147450880)) (wz SHB) s8 s9 s10 s11 u3 u4 u5 u6 FF3 fc3 m6 Hr1). }
    intros c7 HA7x. destruct (ASTA_unpack RT Σ3 _ _ c7 HA7x) as (ms7 & (a1y & ->) & HA7). clear HA7x.
    destruct (Z.eqb_spec r1 (-1)) as [Er|Er].
    + (* gz_zero failed: -1 *)
      subst r1. change (-1 =? -1) with true in HA7 |- *. cbv iota in HA7 |- *.
      rewrite gret_mret. unfold gpc_Q.
      destruct (af_frames_wr RT AF Σ3 m6 fA 0 ART6 INF3) as [Wf6 Ws6]. change (fs_size 0) with 64 in Wf6, Ws6.
      change (64 - 8) with 56 in Wf6. change (64 / 8) with 8 in Ws6.
      unfold shad, SHB in Ws6. rewrite <- E3 in Ws6.
      destruct (wr_at_rw_CB m6 fA 8 (wr_at_sub m6 fA 56 fA 8 Wf6 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jh6 & HD6).
      destruct (wr_at_rw_CB m6 (fA ≫ 3 + 2147450880) 8 Ws6 ltac:(lia)) as (js6 & SH6).
      change (Z.to_nat 8) with 8%nat in HD6, SH6.
      eapply (gpc_finish CP (fun r => cr_backo C KC phi (fst r)) (lv_of FGzputc) (fun r0 q0 n0 w0 => rapi (Some g0) 1 A r0 q0 n0 w0 /\ sz_keep (Some g0) (fst r0) /\ errno_cellA n0) (Some g0)
                (Some g2, -1) s st' c Σ Σ3 (fun _ => True) (cfg_model cf') m m6 fA lo)
        with (v := wz (-1)).
      * exact fdfs_only_true.
      * exact mat_stable_true.
      * exact Henv.
      * exact HART.
      * exact Hcall.
      * rewrite EUSP. exact LOU.
      * rewrite FRS3, FRS1. reflexivity.
      * rewrite SP3. exact SP1.
      * rewrite VS3. exact VS1.
      * cbv beta. cbn [fst]. erewrite cr_backo_write by exact (eq_trans Emd3 Hmw).
        unfold cr_back. clear - CR3 CRs Ezc Hal1 HC HKC. lia.
      * destruct Hres as (_ & _ & Hlv & _). lia.
      * exact (live_keep_trans _ _ _ _ _ _ _ LK1 LK3).
      * exact F0.
      * exact F64.
      * exact FLO.
      * exact FPL.
      * rewrite EUSP. exact FRESH.
      * exact ART6.
      * exact MI6.
      * exact Henv7A.
      * exact Hfr7.
      * exact Hec6.
      * rewrite EUSP. exact STK6'.
      * rewrite EUSP. exact SAV6.
      * exact HD6.
      * exact SH6.
      * intros m' K' WM' Hec'. cbn [fst snd].
        split; [| split; [intros _; exact (sz_keep_of g1 g2 Emd3 Hsz6 Hsz06 Hx6 Hszo1)| exact Hec']].
        unfold res_api, res_file. cbn [fst snd].
        split; [split; [rewrite gzw_wz; reflexivity|
                        exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st' st' m6 m' _ g2
                                 Hgzf6 Hsrc3 K')]|].
        split; [clear; lia|].
        split; [| exact (proj1 Hw2)].
        destruct Hw2 as (_ & Emd & _ & Efd & Hu & Hx).
        split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
        split; [exact Emd|]. split; [exact Efd|]. clear - Hu Hx. lia.
      * exact Hfc3.
      * rewrite EUSP. exact HA7.
    + (* gz_zero done: the test on size, with gz_zero's handle *)
      assert (E0 : r1 = 0) by (destruct Hr1; [assumption| contradiction]).
      subst r1. change (0 =? -1) with false in HA7 |- *. cbv iota in HA7 |- *.
      pose proof Hgzf6 as Hgzf6'. destruct Hgzf6' as [[Hfile6 _] _].
      assert (Hal2 : cr_alloc C PHI0 (cr_of FGz_init) g2 <= cr_alloc C PHI0 (cr_of FGz_init) g1)
        by (apply (cr_alloc_le C PHI0 HC HPHI0); [exact Hcri| exact Hsz6]).
      assert (GPI3 : GPI CP Σ Σ3 c s st' m m6 usp lo sp1 fA tp g0 g2 ra s0 s1 s2 s3 s4 s5 s6 s7).
      { split; [exact Henv7A|]. split; [exact Hfr7|].
        split; [rewrite <- Hfile6; exact Hgzf6|]. split; [rewrite <- Hfile6; reflexivity|].
        split; [exact ART6|]. split; [exact MI6|].
        split; [rewrite FRS3; exact FRS1|]. split; [rewrite SP3; exact SP1|]. split; [rewrite VS3; exact VS1|].
        split.
        { unfold cr_bytesa, cr_bytes. clear - CR3 CRs Ezc Hal1 Hal2. lia. }
        split; [clear - LVs LV3; lia|].
        split; [exact (live_keep_trans _ _ _ _ _ _ _ LK1 LK3)|].
        split; [exact STK6|].
        split; [exists j0, jg; split; [exact SL6| exact GAP6]|].
        split; [exact SAV6|]. split; [exact SHB6|]. split; [exact Hw2|].
        split; [rewrite Efd3; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr6c Hwr1)|].
        split; [exact (sz_keep_of g1 g2 Emd3 Hsz6 Hsz06 Hx6 Hszo1)| exact Hec6]. }
      exact (gpc_from494 CP cv Σ Σ3 c s st' m m6 usp lo sp1 fA g0 g2 (fun _ => True) (cfg_model cf') c7
               ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz GPC_RAZ) u0 u1 u2 (wz (-1)) a1y b2 b3 b4 b5 b6 b7
               u3 u4 u5 u6 FF3 fc3 fdfs_only_true mat_stable_true Hcv USP0 USPT Henv HART Hcall LOU Hlo Hceil Hfk Hcr
               Hlvr Hroom F0 F64 FLO FPL FRESH HSP SP32 GPI3 Hfc3 HA7).
Qed.

(** 1.4: gz_error(state, Z_OK, NULL)'s helpers (GzBW/PGzputsB's [ps_*], word for word): what gzputc hands
    gz_error besides the state block and its message ([HERR]'s [Orest]), and the handle gz_error gives back. *)
Definition gpe_orest (g : G) : list (ptr * Z) :=
  (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
  ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: z_allocs dblocks iblocks g.

Lemma gpe_owned_perm : forall g : G,
  Permutation (owned (Some g)) ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ gpe_orest g).
Proof.
  intros g. cbn [GzContracts.owned]. unfold gz_allocs, gz_owned, gpe_orest, msg_allocs.
  apply perm_skip. destruct (g_msg g) as [[p bs]|]; cbn [app]; [|reflexivity].
  set (A := if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g)).
  set (pa := (fst (g_path g), zlen (snd (g_path g)) + 1)). set (Zl := z_allocs dblocks iblocks g).
  symmetry. replace (A ++ pa :: (p, zlen bs + 1) :: Zl) with ((A ++ [pa]) ++ (p, zlen bs + 1) :: Zl)
    by (rewrite <- app_assoc; reflexivity).
  apply Permutation_cons_app. rewrite <- app_assoc. reflexivity.
Qed.

Lemma gpe_orest_len : forall g : G, (forall i, s_z (g_strm g) = ZInf i -> (length (iblocks i) <= 6)%nat) ->
  (length (gpe_orest g) <= 9)%nat.
Proof.
  intros g Hi. unfold gpe_orest, z_allocs, buf_allocs. rewrite length_app. cbn [length].
  destruct (s_z (g_strm g)) eqn:E;
    try match goal with |- context [dblocks ?d] => pose proof (Hdblen d)
                      | |- context [iblocks ?i] => pose proof (Hi i eq_refl) end;
    destruct (g_size g =? 0); cbn [length app]; try rewrite length_app;
    destruct (b_ptr (g_in g)); destruct (b_ptr (g_out g)); cbn [length]; lia.
Qed.

Lemma gpe_api_err : forall (g g' : G), api_ok (Some g) -> g_mode g = GZ_WRITE -> err_result g Z_OK g' ->
  g_msg g' = None -> api_ok (Some g').
Proof.
  intros g g' Ha Hmw (h' & e' & mg' & -> & He & Hh) Hm g1 E. injection E as <-.
  cbn in Hm. subst mg'.
  destruct (Ha g eq_refl) as (Hsrc & Hwr & Her).
  destruct (Hwr Hmw) as (F1 & F2 & F3 & _ & F5 & F6 & F7).
  split; [exact Hsrc|]. split.
  - intros _. split; [exact F1|]. split; [exact F2|]. split; [exact F3|].
    split; [intros _; reflexivity|]. split; [exact F5|]. split; [exact F6| exact F7].
  - intros E. cbn in E. rewrite Hmw in E. unfold GZ_WRITE, GZ_READ in E. discriminate E.
Qed.

Lemma gpe_sz_err : forall (g g' : G), err_result g Z_OK g' -> sz_keep (Some g) (Some g').
Proof.
  intros g g' (h' & e' & mg' & -> & _ & _) H g1 E. injection E as <-. exact (H g eq_refl).
Qed.

Lemma gpe_cr_err : forall cri n (g g' : G), err_result g Z_OK g' ->
  cr_bytesa C KC phi PHI0 cri g' n = cr_bytesa C KC phi PHI0 cri g n /\ gz_used g' = gz_used g
  /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_direct g' = g_direct g /\ x_pos (g_x g') = x_pos (g_x g)
  /\ g_strm g' = g_strm g /\ g_self g' = g_self g /\ g_skip g' = g_skip g /\ g_seek g' = g_seek g
  /\ in_off g' = in_off g /\ g_size g' = g_size g /\ g_in g' = g_in g /\ g_out g' = g_out g
  /\ g_path g' = g_path g /\ g_reset g' = g_reset g /\ g_again g' = g_again g.
Proof.
  intros cri n g g' (h' & e' & mg' & -> & _ & _). repeat split.
Qed.

Lemma gpe_flusha_err : forall cri (g g' : G), err_result g Z_OK g' ->
  cr_flusha C KC phi PHI0 cri g' = cr_flusha C KC phi PHI0 cri g.
Proof.
  intros cri g g' (h' & e' & mg' & -> & _ & _). reflexivity.
Qed.

Lemma gpe_fields_err : forall (g g' : G) inp outp nxt start skip ni no how eof past rst ao,
  g_mode g = GZ_WRITE -> err_result g Z_OK g' ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_fields addr g' inp outp nxt start skip ni no how eof past rst ao.
Proof.
  intros g g' inp outp nxt start skip ni no how eof past rst ao Hmw (h' & e' & mg' & -> & _ & _)
         (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  unfold gz_fields, out_live, comp_live in *. cbn [set_msg set_err set_have set_x g_self g_x g_mode g_fd g_path g_size
    g_want g_in g_out g_direct g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg
    g_strm g_junk x_have x_next x_pos].
  split; [exact F1|]. split; [exact F2|].
  split; [intros Ho _; apply F3; [exact Ho| rewrite Hmw; unfold GZ_WRITE, GZ_READ; intros E; discriminate E]|].
  split; [exact F4|]. split; [exact F5|]. split; [exact F6|]. split; [exact F7|]. split; [exact F8| exact F9].
Qed.

Lemma gpe_gzf_err : forall (g g' : G) (s' : St) (m m' : mem) nxt inp outp start skip ni no ti to how eof past rst ao
    pad0 pad1 p1 p2,
  rw_cells bsegs m (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  api_ok (Some g) -> gz_ok g -> g_mode g = GZ_WRITE -> 0 < addr (g_self g) ->
  addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63 ->
  err_result g Z_OK g' -> g_msg g' = None ->
  keeps bsegs ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gpe_orest g)) m m' ->
  rw_cells bsegs m' (addr (g_self g)) (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1) ->
  gzh s' m' (addr (g_self g)) (Some g').
Proof.
  intros g g' s' m m' nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         Hzs Hfields Hmem Hz Hdisj Hrng Hapi Hgok Hmw Hnz Hhi Her Hm0 Hk Hhead.
  pose proof (gpe_cr_err 0 0 g g' Her) as (_ & _ & Emd & _ & Edr & _ & Estrm & Es & _ & _ & _ & Esz & Ein & Eout & Ep
                                           & Ers & _).
  split.
  - split; [exact (f_equal addr (eq_sym Es))|].
    eapply (gz_rel_move addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m' g g' nxt inp outp
              start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 Hzs Hmem Hz Hdisj Hrng
              (proj1 (Hapi g eq_refl)) Es Ein Eout Ep Estrm Esz Emd Edr).
    + unfold gz_live. rewrite Emd, Ers. reflexivity.
    + left. exact Hm0.
    + destruct Her as (h' & e' & mg' & -> & _ & _). cbn in Hm0. subst mg'. exact Hk.
    + exact Hhead.
    + exact (gpe_fields_err g g' inp outp nxt start skip ni no how eof past rst ao Hmw Her Hfields).
  - intros g1 E. injection E as <-. split; [| split; [exact Hnz| exact Hhi]].
    destruct Her as (h' & e' & mg' & -> & He & Hh). pose proof Hgok as Hg'. gz_ok_parts Hg'.
    unfold gz_ok, out_live in *. cbn [set_msg set_err set_have set_x g_self g_x g_mode g_fd g_path g_size g_want
      g_in g_out g_direct g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm
      x_have x_next x_pos].
    unfold in_int in *. destruct He as [He|He]; destruct Hh as [Hh|Hh]; subst e' h'; unfold Z_OK, Z_MEM_ERROR in *;
      repeat split; try lia; try assumption.
Qed.

Lemma gpe_envA_perm : forall (Σ : rts RT) c s m O O' sp tp lo, Permutation O O' ->
  env_A addr env cl_live cl_frames RT Σ c s m O sp tp lo -> env_A addr env cl_live cl_frames RT Σ c s m O' sp tp lo.
Proof.
  intros Σ c s m O O' sp tp lo HP (He & Ht & Hl & Hc & Hf & Hb).
  pose proof Hlaws as (_ & _ & _ & Lperm & _).
  split; [exact (Lperm _ _ _ _ _ _ _ _ HP He)|]. split; [exact Ht|].
  split; [exact (Permutation_Forall HP Hl)|]. split; [exact Hc|]. split; [exact Hf|].
  rewrite <- (Permutation_length HP). exact Hb.
Qed.

Lemma gpe_owned_err : forall (g g' : G), err_result g Z_OK g' -> g_msg g' = None ->
  owned (Some g') = (g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ gpe_orest g.
Proof.
  intros g g' (h' & e' & mg' & -> & _ & _) Hm. cbn in Hm. subst mg'. reflexivity.
Qed.

Lemma gpe_lk_perm : forall (L L' : list (Z * Z)) (O1 O O' : list (ptr * Z)), Permutation O1 O ->
  live_keep addr L L' O O' -> live_keep addr L L' O1 O'.
Proof.
  intros L L' O1 O O' HP H p k Hk HL HF. apply H; [exact Hk| exact HL| exact (Permutation_Forall HP HF)].
Qed.

(** gzputc's contract on the ASan image, in the refund form (1.4): the head (the frame and the fake frame), then NULL
    (-1), not writing or an error with no EAGAIN pending (-1), or gz_error(state, Z_OK, NULL) and then a pending skip
    ([gpc_seek]) or none (the test on size, [gpc_from494]). *)
Theorem gzputc_okA : gzputc_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
                       frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Proof.
  unfold gzputc_stmtAr, call_contract_Ar. intros f file cv Hcv Hroom Hapi Hszf.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as ([Hf Ha0] & Ha1 & Hwr & Hec).
  rewrite gzw_wz in Ha1. subst a1.
  rewrite Hpc in HA.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  pose proof (bv_unsigned_in_range 64 sp) as RSP.
  pose proof Hcall as (ST0 & LOW & LRT & USPH & USP16).
  (* sp as the word of its value everywhere, so the post is [gpc_Q] at [wz usp] *)
  set (usp := bv_unsigned sp) in * |-.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  rewrite ESP in Henv, Hcall, HA |- *.
  assert (USP0 : 0 <= usp) by (clear - RSP; lia).
  assert (EUSP : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; ul).
  assert (LOU : lo + 112 + RT_STACK <= usp) by (destruct Hstk as (Hs1 & _); lia).
  assert (FRMAX : (length (rt_frames RT Σ) < FRAMES_MAX)%nat) by (destruct Hres as (Hf0 & _); lia).
  pose proof (proj2 (proj2 (proj2 Hres))) as Hcri.
  assert (CRED : 1 <= rt_credit RT Σ).
  { destruct f as [g|]; [|cbn [cr_flusho] in Hcr; lia].
    destruct Hf as [_ Hok]. destruct (Hok g eq_refl) as [Hgok _]. pose proof Hgok as Hgo. gz_ok_parts Hgo.
    pose proof (cr_flusho_nonneg C KC phi PHI0 HC HKC Hphi HPHI0 (cr_of FGz_init) g Hcri ltac:(lia) ltac:(lia)). lia. }
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp.
  apply (implMA_rt RT nstep Hnobs _ _ _ _ PMc mo0 cf HAp); [| split; reflexivity].
  eapply cps_conseq;
    [exact (gpc_head RT AF SM0 Σ (pin PMc mo0) ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m usp lo
              (pin_fdfs_only PMc mo0 Hfd) (pin_mat_stable PMc mo0 Hms) HART MI ST0 LOU USPH USP16 LOW FRMAX CRED Htp
              t0 t1 t2 a0 (wz cv) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
    | intros c0 H; exact H |].
  intros c3 (Σ1 & sp1 & fA & m3 & str & t0' & t1' & t2' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & HA3 & HH).
  do 2 eexists. split; [exact HA3|].
  destruct HH as (FRS1 & LV1 & SP1 & VS1 & CR1 & ART3 & MI3 & WM3 & HSP & SP32 & F0 & F64 & FLO & FPL & STK3
                  & (j0 & jg & SL3 & GAP3) & SAV3 & (str' & HD3) & SH3 & AG03).
  assert (CL1 : incl (cl_live c) (rt_live RT Σ1) /\ incl (cl_frames c) (rt_frames RT Σ1)
                /\ (length (rt_live RT Σ1) <= length (cl_live c) + length (owned f))%nat)
    by (split; [rewrite LV1; exact Hcl| split; [rewrite FRS1; apply incl_tl; exact Hcf| rewrite LV1; exact Hbd]]).
  assert (FRESH : forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) usp x -> ~ (fA <= x < fA + 64) /\ ~ (shad fA <= x < shad fA + 8)).
  { intros x Hx. destruct (newframe_apart RT AF Σ Σ1 m3 fA 0 usp x ART3 FRS1 LV1 SP1 ltac:(ul) Hx) as [N1 N2].
    change (fs_size 0) with 64 in N1, N2. rewrite (shad_add fA 64) in N2 by lia. change (64 / 8) with 8 in N2. split; assumption. }
  (* gzputc's frame from sp1, the stack to usp *)
  assert (STK3' : stk bsegs m3 lo (usp + -72)).
  { apply (stk_merge bsegs m3 lo sp1 (usp + -72)); [exact STK3| | destruct HSP; subst sp1; ul].
    apply (stk_merge bsegs m3 sp1 (sp1 + 24) (usp + -72)); [| | destruct HSP; subst sp1; lia].
    - pose proof (stk_of_rw_cells bsegs _ _ _ SL3) as S. cbn [cells_size csize Nat.add] in S. exact S.
    - pose proof (stk_of_rw_cells bsegs _ _ _ GAP3) as S. cbn [cells_size csize] in S.
      rewrite Nat.add_0_r, Z2Nat.id in S by (destruct HSP; subst sp1; lia).
      replace (sp1 + 24 + (usp + -72 - (sp1 + 24))) with (usp + -72) in S by lia. exact S. }
  assert (STKu : stk bsegs m3 lo usp).
  { apply (stk_merge bsegs m3 lo (usp + -72) usp); [exact STK3'| | destruct HSP; subst sp1; ul].
    pose proof (stk_of_rw_cells bsegs _ _ _ SAV3) as S. unfold gpc_saved in S. cbn [cells_size csize Nat.add] in S.
    replace (usp + -72 + Z.of_nat 72) with usp in S by lia. exact S. }
  (* the env at m3, by law_A_keep from the entry *)
  assert (AGR3 : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz usp)) (bv_unsigned a) ->
                   aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz usp)) (bv_unsigned a) ->
                   outside (fp_of addr (owned f)) (bv_unsigned a) -> m3 a = m a)
    by (intros a H _ _; rewrite EUSP in H; exact (AG03 a H)).
  destruct (HlawA Σ Σ c s m (owned f) (wz usp) tp lo s m m3 (owned f) (wz usp) Henv HART (Z.le_refl _) Henv HART
              AGR3 WM3 MI3 ltac:(rewrite EUSP; exact STKu)) as [Henv3 Hfr3].
  (* 1.4: errno's cell, kept by the head (the client's static memory) *)
  assert (Hec3 : errno_cellA m3).
  { destruct Hec as [v Hv]. exists v. apply (GzCall.rw_cells_agree bsegs m m3 _ _ Hv). intros x Hx.
    cbn [cells_size csize Nat.add Z.of_nat] in Hx. apply AG03. right; left. apply gpc_errno_static. lia. }
  pose proof (Lmono _ _ _ _ _ (wz usp) (wz usp) [] ERRNO_IV Hfr3 (Z.le_refl _) (fun _ _ => I)) as Hfr3E.
  (* the fake frame's first word and its shadow, as 8-byte blocks; the local byte's shadow *)
  assert (HD3' : rw_cells bsegs m3 fA [CB 8 (cells_bytes [C8 (wz 0x41b58ab3)])]).
  { unfold ggc_hd in HD3. change [C8 (wz 0x41b58ab3); C8 (wz str'); C8 (wz GPC_B)]
      with ([C8 (wz 0x41b58ab3)] ++ [C8 (wz str'); C8 (wz GPC_B)]) in HD3.
    apply rw_cells_app in HD3 as (HD3a & _). exact (rw_C8_CB m3 fA _ HD3a). }
  assert (SH3' : rw_cells bsegs m3 (fA ≫ 3 + 2147450880) [CB 8 (cells_bytes ggc_sh)]).
  { pose proof SH3 as S. apply (rw_cells_merge bsegs m3 _ [] ggc_sh []) in S. exact S. }
  assert (SHB3 : bytes_at bsegs m3 (fA ≫ 3 + 2147450880 + 4) [Z_to_bv 8 1]).
  { pose proof SH3 as S. unfold ggc_sh in S.
    change [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 1);
            C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))]
      with ([C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15))]
            ++ [C1 (Z_to_bv 8 1)] ++ [C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))]) in S.
    apply rw_cells_app in S as (_ & S). cbn [cells_size csize Nat.add] in S. change (Z.of_nat 4) with 4 in S.
    apply rw_cells_app in S as (S & _).
    pose proof (rw_cells_bytes_at bsegs _ _ _ S) as Hb. cbn [cells_bytes cbytes app] in Hb. exact Hb. }
  destruct f as [g|].
  2:{ (* NULL: -1 *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file a0.
    unfold gzputc. cbv beta iota. rewrite gret_mret.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _ _ c3 Hms HA3).
    { intros ms <-. exact (gzputc_wnull (wz GPC_RA1) (wz sp1) gp tp t0' t1' t2' (wz usp) (wz sp1) (wz (-1)) (wz str)
                             (wz GPC_B) (wz (-13)) a4' a5' a6' a7' (wz fA) (wz cv) (wz fA) (wz (fA ≫ 3 + 2147450880))
                             (wz SHB) s8 s9 s10 s11 t3' t4' t5' t6' F' fc m3). }
    intros c4 HA4.
    eapply (gpc_finish (cr_flusho C KC phi PHI0 (cr_of FGz_init) None + C + 1 + cr_of FGz_error)
              (fun r => cr_backo C KC phi (fst r)) (lv_of FGzputc)
              (fun r0 q0 n0 w0 => rapi None 1 0 r0 q0 n0 w0 /\ sz_keep None (fst r0) /\ errno_cellA n0) None (None, -1)
              s s c Σ Σ1 PMc mo0 m m3 fA lo) with (v := wz (-1)).
    - exact Hfd.
    - exact Hms.
    - exact Henv.
    - exact HART.
    - exact Hcall.
    - rewrite EUSP. exact LOU.
    - exact FRS1.
    - exact SP1.
    - exact VS1.
    - cbv beta. cbn [fst cr_backo cr_flusho]. rewrite CR1. clear - HC Hcr_e. lia.
    - rewrite LV1. clear. lia.
    - exact (live_keep_eq _ _ _ _ LV1).
    - exact F0.
    - exact F64.
    - exact FLO.
    - exact FPL.
    - rewrite EUSP. exact FRESH.
    - exact ART3.
    - exact MI3.
    - split; [exact Henv3| split; [exact Htp| split; [constructor| exact CL1]]].
    - exact Hfr3E.
    - exact Hec3.
    - rewrite EUSP. exact STK3'.
    - rewrite EUSP. exact SAV3.
    - exact HD3'.
    - exact SH3'.
    - intros m' _ _ Hec'. split; [| split; [intros _; exact sz_ok_none| exact Hec']].
      unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite gzw_wz; reflexivity| exact I]|].
      split; [clear; lia|]. split; [exact (gz_step_same None 1 ltac:(lia))| intros g' Eg; discriminate Eg].
    - exact Hfc.
    - rewrite EUSP. exact HA4. }
  (* a handle: carried to m3 (its blocks are live, so the client's memory at Σ), its head cells *)
  assert (KEEP03 : keeps bsegs (fp_of addr (owned (Some g))) m m3).
  { intros x Hx. split; [| intros Hw; exact (WM3 _ Hw)].
    destruct (outside_dec (fp_of addr (owned (Some g))) (bv_unsigned x)) as [O|(lo' & hi' & Hin & Hr)];
      [exfalso; exact (Hx O)|].
    unfold fp_of in Hin. apply in_map_iff in Hin as (pn & Epn & Hpn). injection Epn as Eq1 Eq2. subst lo' hi'.
    apply AG03. right; right; left. exists (addr (fst pn)), (snd pn).
    split; [rewrite Forall_forall in Hlive; exact (Hlive pn Hpn)| lia]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m3 file g Hf
                (proj1 (Hapi g eq_refl)) KEEP03) as Hf3.
  pose proof Hf3 as Hf3'. destruct Hf3' as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  assert (Henv3' : env_A addr env cl_live cl_frames RT Σ1 c s m3 (owned (Some g)) (wz usp) tp lo).
  { split; [exact Henv3| split; [exact Htp| split; [rewrite LV1; exact Hlive| exact CL1]]]. }
  assert (INA0 : In (addr (g_self g), 248) (rt_live RT Σ1)) by (rewrite LV1; inversion Hlive; assumption).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  set (A := addr (g_self g)) in *.
  assert (INA : In (A, 248) (rt_live RT Σ1)) by exact INA0.
  pose proof (af_live_range RT AF Σ1 m3 _ _ ART3 INA) as (HAp0 & HAe & _).
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  pose proof Hrel as Hrel'.
  destruct Hrel' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                     p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hfields as (_ & _ & _ & _ & _ & Hfskip & _).
  (* 1.4: the head's pad bytes, with again at pad0's offset 8 *)
  assert (LP1 : length pad1 = 4%nat).
  { pose proof Hhead as [[Hwf _] _]. unfold gz_head in Hwf. cbn [cells_wf cell_wf] in Hwf. clear - Hwf. tauto. }
  assert (LPa : length (firstn 4 (skipn 12 (pad0_14 g pad0))) = 4%nat).
  { pose proof Hhead as [[Hwf _] _]. unfold gz_head in Hwf. cbn [cells_wf cell_wf] in Hwf. clear - Hwf. tauto. }
  assert (LP0 : length (pad0_14 g pad0) = 16%nat).
  { pose proof (gpc_pad0_len_le g pad0) as L. pose proof LPa as L2. rewrite length_firstn, length_skipn in L2. lia. }
  pose proof (gpc_pad0_again g pad0 LPa) as HAG.
  destruct (not_writing g) eqn:Enw.
  - (* not writing, or an error with no EAGAIN pending: -1 *)
    unfold gzputc. cbv beta iota. rewrite Enw. cbv iota. rewrite gret_mret.
    assert (Hmt : g_mode g <> GZ_WRITE \/ (g_err g <> 0 /\ g_again g = 0)).
    { unfold not_writing in Enw. apply orb_true_iff in Enw as [E|E].
      - left. apply negb_true_iff, Z.eqb_neq in E. exact E.
      - right. apply andb_true_iff in E as [E1 E2]. apply negb_true_iff, Z.eqb_neq in E1. apply Z.eqb_eq in E2.
        split; [exact E1| exact E2]. }
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _ _ c3 Hms HA3).
    { intros ms <-. eapply (gzputc_wnotw RT AF A);
        [exact HAp0| exact HA8| ul| exact ART3| exact INA| exact Hhead| lia| lia| exact LP0| exact LP1| exact HAG
        | lia| exact Hmt| exact MI3]. }
    intros c4 HA4x. destruct (ASTA_unpack RT Σ1 _ _ c4 HA4x) as (ms4 & (a2x & a3x & ->) & HA4). clear HA4x.
    eapply (gpc_finish (cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g) + C + 1 + cr_of FGz_error)
              (fun r => cr_backo C KC phi (fst r)) (lv_of FGzputc)
              (fun r0 q0 n0 w0 => rapi (Some g) 1 A r0 q0 n0 w0 /\ sz_keep (Some g) (fst r0) /\ errno_cellA n0)
              (Some g) (Some g, -1) s s c Σ Σ1 PMc mo0 m m3 fA lo)
      with (v := wz (-1)).
    + exact Hfd.
    + exact Hms.
    + exact Henv.
    + exact HART.
    + exact Hcall.
    + rewrite EUSP. exact LOU.
    + exact FRS1.
    + exact SP1.
    + exact VS1.
    + cbv beta. cbn [fst cr_backo cr_flusho]. destruct (Z.eqb_spec (g_mode g) GZ_WRITE) as [Ew|Ew]; cbv iota.
      * unfold cr_flusha, cr_back. rewrite CR1.
        pose proof (cr_alloc_nonneg C PHI0 HC HPHI0 (cr_of FGz_init) g Hcri) as Hal. clear - Hal HC HKC Hcr_e. lia.
      * rewrite CR1. clear - HC Hcr_e. lia.
    + rewrite LV1. clear. lia.
    + exact (live_keep_eq _ _ _ _ LV1).
    + exact F0.
    + exact F64.
    + exact FLO.
    + exact FPL.
    + rewrite EUSP. exact FRESH.
    + exact ART3.
    + exact MI3.
    + exact Henv3'.
    + exact Hfr3E.
    + exact Hec3.
    + rewrite EUSP. exact STK3'.
    + rewrite EUSP. exact SAV3.
    + exact HD3'.
    + exact SH3'.
    + intros m' K' WM' Hec'. split; [| split; [exact (sz_keep_refl _)| exact Hec']]. unfold res_api, res_file.
      cbn [fst snd].
      split; [split; [rewrite gzw_wz; reflexivity|
                      exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m3 m' _ g Hf3
                               (proj1 (Hapi g eq_refl)) K')]|].
      split; [clear; lia|]. split; [exact (gz_step_same (Some g) 1 ltac:(lia))| exact Hapi].
    + exact Hfc.
    + rewrite EUSP. exact HA4.
  - (* writing (1.4: no error, or an error with EAGAIN pending): gz_error(state, Z_OK, NULL), then the skip *)
    assert (Hmw : g_mode g = GZ_WRITE).
    { unfold not_writing in Enw. apply orb_false_iff in Enw as [E1 _]. apply negb_false_iff, Z.eqb_eq in E1. exact E1. }
    assert (Hea : g_err g = 0 \/ g_again g <> 0).
    { unfold not_writing in Enw. apply orb_false_iff in Enw as [_ E2]. apply andb_false_iff in E2 as [E|E].
      - left. apply negb_false_iff, Z.eqb_eq in E. exact E.
      - right. apply Z.eqb_neq in E. exact E. }
    pose proof Hhead as HheadW. rewrite Hmw in HheadW.
    unfold gzputc. cbv beta iota. rewrite Enw. cbv iota. rewrite gbind_mbind.
    (* the walk to gz_error's entry *)
    eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _
              (eq (entry_st (wz GPC_RAE) (wz sp1) gp tp t0' t1' t2' (wz usp) (wz sp1) (wz A) (wz 0) (wz 0) (wz (-13))
                     a4' a5' a6' a7' (wz fA) (wz cv) (wz A) (wz fA) (wz (fA ≫ 3 + 2147450880)) (wz SHB) s8 s9 s10 s11
                     t3' t4' t5' t6' F' fc GPC_ERR m3)) c3 Hms HA3).
    { intros ms <-. eapply (gzputc_wtoerr RT AF A);
        [exact HAp0| exact HA8| ul| exact ART3| exact INA| exact HheadW| lia| exact LP0| exact LP1| exact HAG| lia
        | exact Hea| exact MI3]. }
    intros ms4 c4 <- HA4.
    (* gz_error(state, Z_OK, NULL) by HERR, with Orest := gpe_orest g, the client [cl_push c (fA, 0)] at sp1 *)
    assert (ESP1 : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; destruct HSP; subst sp1; ul).
    assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
    assert (INF : In (fA, 0%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
    pose proof (af_frames_range RT AF Σ1 m3 fA 0 ART3 INF) as (_ & _ & _ & FRA). change (fs_size 0) with 64 in FRA.
    pose proof Henv3' as (_ & _ & Hlive3 & Hcl3 & Hcf3 & Hbd3).
    assert (HenvS : env c s m3 (owned (Some g)) (wz sp1) tp lo).
    { apply (Lpush c s m3 m3 (owned (Some g)) (wz usp) (wz sp1) tp lo Henv3);
        [rewrite ESP1, EUSP; destruct HSP; subst sp1; ul| apply munch_refl| apply wmono_refl| exact MI3]. }
    set (c' := cl_push c (fA, 0%nat)).
    assert (HenvC : env_A addr env cl_live cl_frames RT Σ1 c' s m3 (owned (Some g)) (wz sp1) tp lo).
    { split; [| split; [exact Htp| split; [exact Hlive3| split; [| split]]]].
      - apply (Hpush_env c (fA, 0%nat) s m3 (owned (Some g)) (wz sp1) tp lo HenvS);
          [cbn [fst snd]; change (fs_size 0) with 64; lia| |
           cbn [fst]; exact (proj2 (af_frames_align RT AF Σ1 m3 fA 0 ART3 INF))].
        apply Forall_forall. intros iv Hiv. unfold fp_of in Hiv. apply in_map_iff in Hiv as (pn & <- & Hpn).
        cbn [fst snd]. change (fs_size 0) with 64. rewrite Forall_forall in Hlive3. destruct (FRA _ _ (Hlive3 pn Hpn)); lia.
      - unfold c'. rewrite Hpush_live. exact Hcl3.
      - unfold c'. rewrite Hpush_frames. intros y [<-|Hy]; [exact INF| exact (Hcf3 y Hy)].
      - unfold c'. rewrite Hpush_live. exact Hbd3. }
    assert (Hin_c' : In (fA, 0%nat) (cl_frames c')) by (unfold c'; rewrite Hpush_frames; left; reflexivity).
    pose proof (gpe_orest_len g (fun i _ => Hiblen i)) as Hlen9.
    assert (Hpin : In (fst (g_path g), zlen (snd (g_path g)) + 1) (gpe_orest g)).
    { unfold gpe_orest. apply in_or_app. right. left. reflexivity. }
    assert (Hincl : incl (gpe_orest g) (gz_owned dblocks iblocks g)).
    { intros y0 Hy0. unfold gpe_orest in Hy0. unfold gz_owned. apply in_app_or in Hy0. apply in_or_app.
      destruct Hy0 as [Hy0|Hy0]; [left; exact Hy0| right]. destruct Hy0 as [Hy0|Hy0]; [left; exact Hy0| right].
      apply in_or_app. right. exact Hy0. }
    assert (HOr : Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g))
                    (fp_of addr (gpe_orest g))).
    { pose proof Hdisj as Hd. unfold gz_fp, gz_allocs, fp_of in Hd. cbn [map ivs_disjoint fst snd] in Hd.
      destruct Hd as [Hd _]. unfold fp_of. apply (incl_Forall (incl_map _ Hincl)).
      refine (Forall_impl _ _ Hd). intros [xa ya] Hxy. cbn in Hxy |- *. lia. }
    assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
    { intros p bs Em. rewrite Forall_forall in Hrng.
      assert (Hin : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g)).
      { unfold gz_fp, gz_allocs, gz_owned, fp_of. rewrite Em. cbn [map]. right. apply in_map_iff.
        exists (p, zlen bs + 1). split; [reflexivity|].
        apply in_or_app. right. right. apply in_or_app. left. left. reflexivity. }
      specialize (Hrng _ Hin). cbn [fst snd] in Hrng. unfold zlen in Hrng. lia. }
    destruct (Hapi g eq_refl) as (_ & Hwa0 & _). destruct (Hwa0 Hmw) as (_ & _ & _ & Hmok & _).
    pose proof (HERR g Z_OK None 0 (gpe_orest g) nxt inp outp start skip how eof past rst pad0 pad1
                  ltac:(unfold in_int, Z_OK; lia) Herr Hnz ltac:(unfold GZ_STATE_SIZE in *; lia) Hplen Hpin Hlen9 HOr
                  Hmok Hmr) as HE.
    cbv zeta in HE. rewrite Hpc_e in HE.
    eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
    16: exact HA4.
    { exact HE. }
    { apply (gpe_envA_perm Σ1 c' s m3 (owned (Some g))); [exact (gpe_owned_perm g)| exact HenvC]. }
    { split; [exact Hhead|]. split; [split; [exact (proj1 (proj1 (proj2 (proj2 (proj2 Hmem)))))| exact Hpath]|].
      split; [reflexivity|]. split; [rewrite ?gzw_wz; reflexivity| reflexivity]. }
    { constructor. }
    { rewrite ESP1. destruct HSP; subst sp1; lia. }
    { rewrite ESP1. clear - SP32. Z.div_mod_to_equations. lia. }
    { exact Hfc. }
    { exact (pin_fdfs_only PMc mo0 Hfd). }
    { exact (pin_mat_stable PMc mo0 Hms). }
    { exact ART3. }
    { unfold call_ok. rewrite ESP1. split; [exact STK3|]. split; [exact LOW1|].
      split; [destruct HSP; subst sp1; ul|]. split; [destruct HSP; subst sp1; ul|]. clear - SP32. Z.div_mod_to_equations. lia. }
    { rewrite ESP1, (rt_ceil_vsh RT Σ Σ1 VS1). destruct HSP; subst sp1; lia. }
    { rewrite FRS1. cbn [length]. lia. }
    { pose proof (cr_flusho_nonneg C KC phi PHI0 HC HKC Hphi HPHI0 (cr_of FGz_init) g Hcri ltac:(lia) ltac:(lia)).
      rewrite CR1. lia. }
    { destruct Hres as (_ & _ & Hlv & _). rewrite LV1. lia. }
    intros g' st1 cf1 (Σe & HAer & Hfre & Hcre & Hsp0e & Hvshe & Hlve & Hlke).
    destruct (asta_eq RT Σe _ _ cf1 HAer) as (ms5 & (Hpost & Haft) & HC5').
    destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FF3 & fc3 & m4 &
                       -> & Hfc3 & (Henv4 & Htp4 & Hlive4 & Hcl4 & Hcf4 & Hbd4) & Hfr4 & Hkp4 & HR4).
    destruct Haft as (ART4 & MI4 & STK4). rewrite ESP1 in STK4. cbn [ms_mem] in ART4, MI4, STK4.
    destruct HR4 as (Her4 & Hmo4 & Hn4 & Hh4 & _).
    pose proof (Hn4 eq_refl) as Hm4.
    replace (ret_pc (wz GPC_RAE)) with (wz GPC_RAE) in HC5' by (symmetry; apply ret_pc_even; unfold GPC_RAE; lia).
    cbv beta in Henv4, Hlive4, Hbd4, Hlke.
    rewrite <- (gpe_owned_err g g' Her4 Hm4) in Henv4, Hlive4, Hbd4, Hlke.
    (* gzputc's frame from sp1, kept (gz_error writes none of the client's memory) *)
    assert (AGF : forall a0 cs, rw_cells bsegs m3 a0 cs -> sp1 <= a0 -> rw_cells bsegs m4 a0 cs).
    { intros a0' cs Hc Ha. apply (rw_cells_agree_nw bsegs m3 m4 _ _ Hc). intros y1 Hy1.
      apply (Labove c' s st1 m3 m4 (wz sp1) [] y1 Hfr4); [rewrite ESP1; lia| exact I]. }
    pose proof (AGF _ _ SL3 ltac:(lia)) as SL4.
    pose proof (AGF _ _ GAP3 ltac:(destruct HSP; subst sp1; lia)) as GAP4.
    pose proof (AGF _ _ SAV3 ltac:(destruct HSP; subst sp1; lia)) as SAV4.
    assert (STKF4 : stk bsegs m4 sp1 (usp + -72)).
    { apply (stk_merge bsegs m4 sp1 (sp1 + 24) (usp + -72)); [| | destruct HSP; subst sp1; lia].
      - pose proof (stk_of_rw_cells bsegs _ _ _ SL4) as S. cbn [cells_size csize Nat.add] in S. exact S.
      - pose proof (stk_of_rw_cells bsegs _ _ _ GAP4) as S. cbn [cells_size csize] in S.
        rewrite Nat.add_0_r, Z2Nat.id in S by (destruct HSP; subst sp1; lia).
        replace (sp1 + 24 + (usp + -72 - (sp1 + 24))) with (usp + -72) in S by lia. exact S. }
    assert (STK4s : stk bsegs m4 sp1 usp).
    { apply (stk_merge bsegs m4 sp1 (usp + -72) usp); [exact STKF4| | destruct HSP; subst sp1; lia].
      pose proof (stk_of_rw_cells bsegs _ _ _ SAV4) as S. unfold gpc_saved in S. cbn [cells_size csize Nat.add] in S.
      replace (usp + -72 + Z.of_nat 72) with usp in S by lia. exact S. }
    pose proof (Lpop c st1 m4 (owned (Some g')) (wz usp) (wz sp1) tp lo s m (owned (Some g))
                  (Hpop_env c (fA, 0%nat) st1 m4 _ _ tp lo Henv4) (proj1 Henv)
                  ltac:(rewrite ESP1, EUSP; destruct HSP; subst sp1; lia) ltac:(rewrite ESP1, EUSP; exact STK4s)) as Henv5.
    assert (Henv5A : env_A addr env cl_live cl_frames RT Σe c st1 m4 (owned (Some g')) (wz usp) tp lo).
    { split; [exact Henv5| split; [exact Htp4| split; [exact Hlive4| split; [| split]]]].
      - unfold c' in Hcl4. rewrite Hpush_live in Hcl4. exact Hcl4.
      - intros y Hy. apply Hcf4. unfold c'. rewrite Hpush_frames. right. exact Hy.
      - unfold c' in Hbd4. rewrite Hpush_live in Hbd4. exact Hbd4. }
    pose proof (Hpop_frame c (fA, 0%nat) _ _ _ _ _ _ Hfr4) as Hfr4c.
    assert (Hfr5 : frame c s st1 m m4 (wz usp) ERRNO_IV).
    { apply (Ltrans _ _ _ _ _ _ _ _ _ Hfr3E).
      exact (Lmono _ _ _ _ _ (wz usp) _ [] ERRNO_IV Hfr4c
               ltac:(rewrite ESP1, EUSP; destruct HSP; subst sp1; lia) (fun _ _ => I)). }
    (* the local byte's shadow, kept by gz_error's frame law (the fake frame is the client's) *)
    assert (E3 : fA ≫ 3 = fA / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (SHB4 : bytes_at bsegs m4 (fA ≫ 3 + 2147450880 + 4) [Z_to_bv 8 1]).
    { eapply bytes_at_agree; [exact SHB3|]. intros a Ha. cbn [length Z.of_nat] in Ha.
      apply (Hkeptf c' s st1 m3 m4 (wz sp1) [] fA 0 a Hfr4 Hin_c'); [| exact I].
      right. split; [lia|]. change (fs_size 0) with 64. rewrite (shad_add fA 64) by lia. change (64 / 8) with 8.
      unfold shad, SHB. rewrite <- E3. clear - Ha. lia. }
    (* errno's cell (gz_error writes none of the client's memory) *)
    assert (Hec4 : errno_cellA m4).
    { destruct Hec3 as [ve Hve]. exists ve. apply (GzCall.rw_cells_agree bsegs m3 m4 _ _ Hve). intros xe Hxe.
      cbn [cells_size csize Nat.add Z.of_nat] in Hxe.
      exact (Hclkeep c' s st1 m3 m4 (wz sp1) [] (TP_A - 164) 4 xe Hfr4 (Hcl_errno c' s (wz sp1)) ltac:(lia) I). }
    (* gz_error's handle *)
    pose proof (gpe_gzf_err g g' st1 m3 m4 nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
                  Hzs Hfields Hmem Hz Hdisj Hrng Hapi Hgok Hmw Hnz Hhi Her4 Hm4 Hkp4 Hh4) as Hf4.
    pose proof (gpe_api_err g g' Hapi Hmw Her4 Hm4) as Hapi4.
    pose proof (gpe_cr_err (cr_of FGz_init) 1 g g' Her4) as (Ecr4 & Eu4 & Emd4 & Efd4 & Edr4 & Epos4 & Estrm4 & Es4
                                                             & Esk4 & Esq4 & Eio4 & Esz4 & _).
    assert (Eself4 : addr (g_self g') = A) by (rewrite Es4; reflexivity).
    assert (INA4 : In (A, 248) (rt_live RT Σe)).
    { rewrite Forall_forall in Hlive4. pose proof (Hlive4 _ (or_introl eq_refl)) as X. cbn [fst snd] in X.
      rewrite Eself4 in X. exact X. }
    set (CP := cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g) + C + 1 + cr_of FGz_error).
    assert (GPI0 : GPI CP Σ Σe c s st1 m m4 usp lo sp1 fA tp g g' ra s0 s1 s2 s3 s4 s5 s6 s7).
    { split; [exact Henv5A|]. split; [exact Hfr5|].
      split; [rewrite Eself4; exact Hf4|]. split; [exact Eself4|].
      split; [exact ART4|]. split; [exact MI4|].
      split; [rewrite Hfre; exact FRS1|]. split; [rewrite Hsp0e; exact SP1|]. split; [rewrite Hvshe; exact VS1|].
      split.
      { unfold CP. rewrite Ecr4. rewrite (cr_flusho_write C KC phi PHI0 (cr_of FGz_init) g Hmw).
        unfold cr_flusha, cr_bytesa, cr_bytes.
        pose proof (cr_alloc_nonneg C PHI0 HC HPHI0 (cr_of FGz_init) g Hcri) as Hal. rewrite CR1 in Hcre.
        clear - Hal Hcre HC HKC. lia. }
      split; [rewrite LV1 in Hlve; clear - Hlve; lia|].
      split; [rewrite LV1 in Hlke; exact (gpe_lk_perm _ _ _ _ _ (gpe_owned_perm g) Hlke)|].
      split; [exact STK4|].
      split; [exists j0, jg; split; [exact SL4| exact GAP4]|].
      split; [exact SAV4|]. split; [exact SHB4|].
      split.
      { split; [exact Hapi4|]. split; [exact Emd4|]. split; [exact Hmw|]. split; [exact Efd4|].
        split; [rewrite Eu4; lia| rewrite Epos4; lia]. }
      split; [rewrite Efd4; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr4c (Hwr g eq_refl Hmw))|].
      split; [exact (gpe_sz_err g g' Her4 Hszf)| exact Hec4]. }
    destruct (Z.eq_dec (g_skip g') 0) as [Hs0|Hs1].
    + (* no skip pending: to the test on size *)
      unfold gz_seek_pending. replace (negb (g_skip g' =? 0)) with false by (rewrite Hs0; reflexivity).
      cbv iota. rewrite gret_mret, gbind_mbind. apply implMA_mret_bind. cbv beta iota.
      change (0 =? -1) with false. cbv iota.
      pose proof Hh4 as Hh4'. unfold head_cells in Hh4'. rewrite Emd4, Hmw in Hh4'.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σe (fun _ => True) (cfg_model cf1) _ _ cf1 mat_stable_true
                (asta_pin RT Σe _ _ cf1 HC5')).
      { intros ms <-. eapply (gzputc_wto494E RT AF A);
          [exact HAp0| exact HA8| ul| exact ART4| exact INA4| exact Hh4'| | exact MI4].
        rewrite Hfskip, <- Esk4. exact Hs0. }
      intros c6 HA6x. destruct (ASTA_unpack RT Σe _ _ c6 HA6x) as (ms6 & (a0x & a1x & ->) & HA6). clear HA6x.
      exact (gpc_from494 CP cv Σ Σe c s st1 m m4 usp lo sp1 fA g g' (fun _ => True) (cfg_model cf1) c6
               ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz GPC_RAE) u0 u1 u2 a0x a1x b2 b3 b4 b5 b6 b7
               u3 u4 u5 u6 FF3 fc3 fdfs_only_true mat_stable_true Hcv USP0 USPH Henv HART Hcall LOU Hlo Hceil Hfk Hcr
               Hlvr Hroom F0 F64 FLO FPL FRESH HSP SP32 GPI0 Hfc3 HA6).
    + (* a skip pending: gz_zero first *)
      unfold gz_seek_pending.
      replace (negb (g_skip g' =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact Hs1).
      cbv iota.
      assert (CRs : rt_credit RT Σ - CP + cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g') + C <= rt_credit RT Σe).
      { unfold CP. rewrite (cr_flusho_write C KC phi PHI0 (cr_of FGz_init) g Hmw),
          (cr_flusho_write C KC phi PHI0 (cr_of FGz_init) g' (eq_trans Emd4 Hmw)),
          (gpe_flusha_err (cr_of FGz_init) g g' Her4).
        rewrite CR1 in Hcre. clear - Hcre. lia. }
      assert (LVs : (length (rt_live RT Σe) <= length (rt_live RT Σ) + lv_of FGz_error)%nat)
        by (rewrite LV1 in Hlve; exact Hlve).
      exact (gpc_seek CP cv Σ Σe c s st1 m m4 usp lo sp1 fA g g' (fun _ => True) (cfg_model cf1) cf1
               ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz GPC_RAE) u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7
               u3 u4 u5 u6 FF3 fc3 fdfs_only_true mat_stable_true Hcv USP0 USPH Henv HART Hcall LOU Hlo Hceil Hfk Hcr
               Hlvr Hroom F0 F64 FLO FPL FRESH HSP SP32 GPI0 CRs LVs Hs1 Hfc3 (asta_pin RT Σe _ _ cf1 HC5')).
Qed.

End Main.
