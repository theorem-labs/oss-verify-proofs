(* SPDX-License-Identifier: MIT *)
                                                  
(* reloc_lits: moved to the unpatched link (gzA2gzB-a2) *)
(** * GzBH.HarnessHeadP — the harness's head on gzio_fuzzer's PATCHED ASan build: from LLVMFuzzerTestOneInput's
    entry to the call of __asan_memcpy for the template, with the frame, the fake frame and the client's memory
    accounted for (the head's walk on the patched harness)

    [hwp_head] follows GzB/PGzgetcOkB.ggc_head: the prologue (either alignment of sp, GzAH/HarnessProP's
    [hwp_pro0] / [hwp_pro16]: a 256-byte frame), __asan_stack_malloc_2 on the both image (RT_iface's
    [stack_malloc_contract] 2: the frame has three variables and 160 bytes; its return keeps the caller's fcsr at
    the combined stage, RT_RETST=1), the fake frame's descriptor and shadow ([hwp_fr]), up to the jal to
    __asan_memcpy, with what the head leaves in [HWP_H]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessProP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Section Head.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
(** The both image's fake frame is of class 2 (160 bytes asked, three variables). *)
Hypothesis SM2 : stack_malloc_contract RT 2.
Variables (Σ : rts RT) (PMc : Model -> Prop).
Variables (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem).
Variables (usp lo : Z).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis HA0 : ART RT Σ m.
Hypothesis MI0 : mem_inv bsegs m.
Hypothesis STK0 : stk bsegs m lo usp.
Hypothesis LOU : lo + 272 + RT_STACK <= usp.
Hypothesis USPH : usp + 16 <= USTACK_TOP.
Hypothesis USP16 : usp mod 16 = 0.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis FRMAX : (length (rt_frames RT Σ) < FRAMES_MAX)%nat.
Hypothesis CRED : 1 <= rt_credit RT Σ.
(** The thread pointer: musl's builtin_tls on the patched build (.bss: the issued 0x600350, +0x180 with patches
    01-03, +0x40 more with patch 05). *)
Hypothesis TPA : tp = wz 0x604d18.

(** What the head leaves at __asan_memcpy's call: the runtime with the fake frame [f] (class 2) pushed, the frame
    from [sp1] (the shadow base at [sp1 + 80], its slot at [sp1 + 120] holding [f], the one at [sp1 + 128] cleared)
    and the saved registers at [usp - 104], the fake frame's descriptor and shadow, and the client's memory at [Σ]
    unchanged. *)
Definition HWP_H (Σ1 : rts RT) (sp1 f : Z) (m3 : mem) : Prop :=
  rt_frames RT Σ1 = (f, 2%nat) :: rt_frames RT Σ /\ rt_live RT Σ1 = rt_live RT Σ /\ rt_sp0 RT Σ1 = rt_sp0 RT Σ
  /\ rt_credit RT Σ1 = rt_credit RT Σ - 1
  /\ ART RT Σ1 m3 /\ mem_inv bsegs m3 /\ wmono bsegs m m3
  /\ (sp1 = usp - 256 \/ sp1 = usp - 272) /\ sp1 mod 32 = 0
  /\ 0 < f /\ f mod 64 = 0 /\ f + 256 <= rt_sp0 RT Σ - STACK_WIN /\ (f + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= f)
  /\ stk bsegs m3 lo sp1
  /\ (exists ja jc jb, rw_cells bsegs m3 sp1 [CB 80 ja; C8 (wz SHB); CB 32 jc; C8 (wz f); C8 (wz 0);
                                              CB (Z.to_nat (usp + -104 - (sp1 + 136))) jb])
  /\ rw_cells bsegs m3 (usp + -104) (hw_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
  /\ rw_cells bsegs m3 f hw_hd /\ rw_cells bsegs m3 (f ≫ 3 + 2147450880) hw_sh
  /\ agree_on (aclient (rt_live RT Σ) (rt_frames RT Σ) usp) m m3
  /\ rt_vsh RT Σ1 = rt_vsh RT Σ.

Lemma hwp_head : forall t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                         s10 s11 t3 t4 t5 t6 F fc HW_ENTRY m)))
    (fun cf => exists (Σ1 : rts RT) (sp1 f : Z) (m3 : mem) (t0' t1' t2' a6' a7' t3' t4' t5' t6' : word) F',
       ASTA RT Σ1 PMc (eq (entry_st (wz HW_RA_TPL) (wz sp1) gp tp t0' t1' t2' (wz usp) (wz sp1) (wz (f + 32))
                              (wz HW_TPL) (wz 12) (wz (-14)) (wz (-15)) (wz 2147450880) a6' a7'
                              (wz f) (wz (f ≫ 3 + 2147450880)) a0 a1 (wz f) (wz (f + 32)) (wz (-8)) s9 s10 s11
                              t3' t4' t5' t6' F' fc e_asan_memcpy m3)) cf
       /\ HWP_H Σ1 sp1 f m3).
Proof.
  intros. intros T c Hc Hk.
  pose proof (af_sp0_range RT AF Σ m HA0) as SP0R. pose proof (af_sp0_win RT AF Σ m HA0) as SPW.
  assert (A32 : usp mod 32 = 0 \/ usp mod 32 = 16) by (clear - USP16; Z.div_mod_to_equations; lia).
  assert (EUSP : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; ul).
  assert (CC : client_consts m) by exact (af_client_consts RT AF Σ m HA0).
  assert (LOS : 0x7fff7f800000 <= lo) by ul.

  (* from the call of __asan_stack_malloc_2, with the frame in one shape for both alignments *)
  assert (MID : forall (sp1 : Z) (m1 : mem) (ja jc jx jb : list byte),
    (sp1 = usp - 256 \/ sp1 = usp - 272) -> sp1 mod 32 = 0 ->
    munch [(sp1, usp)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 -> stk bsegs m1 lo sp1 ->
    rw_cells bsegs m1 sp1 [CB 80 ja; C8 (wz SHB); CB 32 jc; CB 8 jx; C8 (wz 0);
                            CB (Z.to_nat (usp + -104 - (sp1 + 136))) jb] ->
    rw_cells bsegs m1 (usp + -104) (hw_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
    forall cf, ASTA RT Σ PMc (eq (entry_st (wz HW_RA_SM) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz 160) (wz 1)
                                   a2 a3 a4 (wz SHB) a6 a7 s2 s3 a0 a1 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                                   (e_stack_malloc 2) m1)) cf ->
    rz bsegs cf T).
  { intros sp1 m1 ja jc jx jb HSP SP32 MU1 WM1 MI1 ST1 FR1 SAV1 cf Hcf. clear A32.
    assert (EUB : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; ul).
    assert (ART1 : ART RT Σ m1).
    { apply (af_frame RT AF Σ m m1 sp1 HA0 ltac:(ul)); [| exact WM1]. intros a Ha. apply MU1. cbn [outside]. split; [| exact I].
      intros R. apply Ha. left. ul. }
    eapply (cps_realizes bsegs _ _ _ cf).
    { eapply (SM2 Σ PMc (wz HW_RA_SM) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz 160) (wz 1) a2 a3 a4 (wz SHB) a6 a7
                s2 s3 a0 a1 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 lo FDO MST).
      - right; left; reflexivity.
      - rewrite TPA. reflexivity.
      - exact FRMAX.
      - exact CRED.
      - exact ART1.
      - exact MI1.
      - unfold call_ok. rewrite EUB. split; [exact ST1|]. split; [exact LOW|]. split; [ul|]. split; [ul|].
        clear - SP32. Z.div_mod_to_equations. lia. }
    { exact Hcf. }
    intros cf2 (Σ1 & f & Hc2 & FRS1 & LV1 & SP1 & VSH1 & CR1 & F0' & F64 & FUT).
    destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PR2 & WF2 & WS2) & Hc2').
    clear Hc2.
    destruct RS2 as (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F2 & ->).
    rewrite EUB in ST2, PR2.
    change (fs_size 2) with 256 in WF2, WS2, FUT. change (256 - 8) with 248 in WF2. change (256 / 8) with 32 in WS2.
    assert (INF : In (f, 2%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
    pose proof (af_frames_range RT AF Σ1 m2 f 2 ART2 INF) as (_ & FR1' & _ & FRA).
    change (fs_size 2) with 256 in FR1', FRA. rewrite SP1 in FR1'.
    pose proof (af_frames_hi RT AF Σ1 m2 f 2 ART2 INF) as FPL. change (fs_size 2) with 256 in FPL.

    set (AC := aclient (rt_live RT Σ) (rt_frames RT Σ) usp).
    assert (ACL : forall x, AC x -> usp <= x \/ x < lo).
    { intros x Hx. exact (aclient_low' RT AF Σ m _ _ usp lo x HA0 LOW (fun e H => H) (fun e H => H) Hx). }
    assert (AG01 : agree_on AC m m1).
    { apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn [outside]. split; [| exact I]. destruct (ACL x Hx); ul. }
    assert (AG12 : agree_on AC m1 m2).
    { apply (agree_of_pres _ _ _ _ _ _ PR2). intros x Hx.
      apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) usp); [exact Hx| intros e He; exact He| intros e He; exact He| lia]. }

    destruct (wr_at_rw_CB m2 f 24 (wr_at_sub m2 f 248 f 24 WF2 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jh & HDR).
    destruct (wr_at_rw_CB m2 (shad f) 20 (wr_at_sub m2 (shad f) 32 (shad f) 20 WS2 ltac:(lia) ltac:(lia) ltac:(lia))
                ltac:(lia)) as (js20 & SHF).
    change (Z.to_nat 24) with 24%nat in HDR. change (Z.to_nat 20) with 20%nat in SHF.
    assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    unfold shad, SHB in SHF. rewrite <- E3 in SHF.
    assert (STKL : forall y, sp1 <= y < usp -> aclient (rt_live RT Σ) (rt_frames RT Σ) sp1 y) by (intros y Hy; left; ul).
    assert (FR2 : rw_cells bsegs m2 sp1 [CB 80 ja; C8 (wz SHB); CB 32 jc; CB 8 jx; C8 (wz 0);
                                         CB (Z.to_nat (usp + -104 - (sp1 + 136))) jb]).
    { apply (rw_cells_agree_nw bsegs m1 m2 _ _ FR1). apply (agree_of_pres _ _ _ _ _ _ PR2). intros y Hy. apply STKL.
      cbn [cells_size csize Nat.add] in Hy. rewrite ?Nat.add_0_r, ?Nat2Z.inj_add, ?Z2Nat.id in Hy by (destruct HSP; subst sp1; lia).
      destruct HSP; subst sp1; lia. }
    assert (SAV2 : rw_cells bsegs m2 (usp + -104) (hw_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
    { apply (rw_cells_agree_nw bsegs m1 m2 _ _ SAV1). apply (agree_of_pres _ _ _ _ _ _ PR2). intros y Hy. apply STKL.
      unfold hw_saved in Hy. cbn [cells_size csize Nat.add] in Hy. destruct HSP; subst sp1; lia. }
    change [CB 80 ja; C8 (wz SHB); CB 32 jc; CB 8 jx; C8 (wz 0); CB (Z.to_nat (usp + -104 - (sp1 + 136))) jb]
      with ([CB 80 ja; C8 (wz SHB); CB 32 jc] ++ [CB 8 jx]
            ++ [C8 (wz 0); CB (Z.to_nat (usp + -104 - (sp1 + 136))) jb]) in FR2.
    apply rw_cells_app in FR2 as (FRa & FRbc). cbn [cells_size csize Nat.add] in FRbc.
    apply rw_cells_app in FRbc as (FRb & FRc). cbn [cells_size csize Nat.add] in FRb, FRc.
    replace (sp1 + Z.of_nat 120) with (sp1 + 120) in FRb, FRc by lia.
    (* the shadow base's cell at sp1 + 80, which the both image reads back after the call *)
    assert (F80 : rw_cells bsegs m2 (sp1 + 80) [C8 (wz 2147450880)]).
    { pose proof FRa as FRa'.
      change [CB 80 ja; C8 (wz SHB); CB 32 jc] with ([CB 80 ja] ++ [C8 (wz SHB)] ++ [CB 32 jc]) in FRa'.
      apply rw_cells_app in FRa' as (_ & FRa'). cbn [cells_size csize Nat.add] in FRa'.
      apply rw_cells_app in FRa' as (FRa' & _).
      replace (sp1 + Z.of_nat 80) with (sp1 + 80) in FRa' by lia. exact FRa'. }

    eapply (cps_realizes bsegs _ _ T cf2). 2: exact Hc2'.
    { eapply (asta_evt' RT AF Σ1 PMc _ _ MST). intros ms0 <-.
      replace (ret_pc (wz HW_RA_SM)) with (wz HW_RA_SM) by (symmetry; apply ret_pc_even; unfold HW_RA_SM; lia).
      exact (hwp_fr sp1 usp f gp tp w0 w1 w2 e1 e2 e3 e4 e5 e6 e7 s2 s3 a0 a1 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6 F2 fc m2
               jx jh js20 F0' F64 ltac:(ul) SP32 ltac:(ul) ltac:(destruct HSP; subst sp1; ul) ltac:(ul) ltac:(ul)
               ltac:(ul) FPL F80 FRb HDR SHF MI2). }
    cbv beta. intros cf3 Hc3.
    destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & (m3 & -> & MU3 & WM3 & MI3 & S80 & SLb3 & HDR3 & SHF3) & Hc3').
    clear Hc3.
    assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; ul]).
    assert (Hf8 : 8 * (f ≫ 3) <= f < 8 * (f ≫ 3) + 8) by (rewrite E3; Z.div_mod_to_equations; lia).
    assert (ART3 : ART RT Σ1 m3).
    { apply (ART_of_munch RT AF Σ1 m2 m3 _ lo ART2 ltac:(rewrite SP1; exact LOW) MU3 WM3).
      apply wclient_cons; [intros x Hx; left; destruct HSP; subst sp1; ul|].
      apply wclient_cons; [intros x Hx; right; right; right; left; exists f, 2%nat; split; [exact INF| change (fs_size 2) with 256; lia]|].
      apply wclient_cons; [| apply wclient_nil].
      intros x Hx; right; right; right; right; exists f, 2%nat; split; [exact INF|].
      change (fs_size 2) with 256. rewrite (shad_add f 256) by lia. change (256 / 8) with 32. unfold shad, SHB. rewrite <- E3. lia. }
    assert (AG23 : agree_on AC m2 m3).
    { apply (agree_of_munch _ _ _ _ MU3). intros x Hx. cbn [outside].
      destruct (newframe_apart RT AF Σ Σ1 m2 f 2 usp x ART2 FRS1 LV1 SP1 ltac:(ul) Hx) as [N1 N2].
      change (fs_size 2) with 256 in N1, N2. rewrite (shad_add f 256) in N2 by lia. change (256 / 8) with 32 in N2.
      unfold shad, SHB in N2. rewrite <- E3 in N2.
      destruct (ACL x Hx) as [K|K]; clear - N1 N2 K HSP LOU; repeat split; ul. }
    assert (AG03 : agree_on AC m m3) by (eapply agree_trans; [eapply agree_trans; [exact AG01| exact AG12]| exact AG23]).
    assert (FRa3 : rw_cells bsegs m3 sp1 [CB 80 ja; C8 (wz SHB); CB 32 jc]).
    { eapply (rw_cells_transport bsegs _ m2 m3); [exact FRa| exact MU3| exact WM3|]. cbn [cells_size csize Nat.add disjoint_from].
      destruct HSP; subst sp1; ul. }
    assert (FRc3 : rw_cells bsegs m3 (sp1 + 120 + Z.of_nat 8) [C8 (wz 0); CB (Z.to_nat (usp + -104 - (sp1 + 136))) jb]).
    { eapply (rw_cells_transport bsegs _ m2 m3); [exact FRc| exact MU3| exact WM3|]. cbn [cells_size csize Nat.add disjoint_from].
      rewrite ?Nat.add_0_r, ?Nat2Z.inj_add, ?Z2Nat.id by (destruct HSP; subst sp1; lia). destruct HSP; subst sp1; ul. }
    assert (SAV3 : rw_cells bsegs m3 (usp + -104) (hw_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
    { eapply (rw_cells_transport bsegs _ m2 m3); [exact SAV2| exact MU3| exact WM3|]. unfold hw_saved.
      cbn [cells_size csize Nat.add disjoint_from]. destruct HSP; subst sp1; ul. }
    assert (STK3 : stk bsegs m3 lo sp1) by (eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn [disjoint_from]; destruct HSP; subst sp1; ul]).
    apply Hk. exists Σ1, sp1, f, m3, w0, w1, w2, e6, e7, w3, w4, w5, w6, F2. split; [exact Hc3'|].
    unfold HWP_H. split; [exact FRS1|]. split; [exact LV1|]. split; [exact SP1|]. split; [exact CR1|].
    split; [exact ART3|]. split; [exact MI3|]. split; [eapply wmono_trans; [eapply wmono_trans; [exact WM1| exact WM2]| exact WM3]|].
    split; [exact HSP|]. split; [exact SP32|]. split; [exact F0'|]. split; [exact F64|]. split; [ul|].
    split; [exact FPL|]. split; [exact STK3|].
    split.
    { exists ja, jc, jb.
      apply (proj2 (rw_cells_app m3 sp1 [CB 80 ja; C8 (wz SHB); CB 32 jc]
                      [C8 (wz f); C8 (wz 0); CB (Z.to_nat (usp + -104 - (sp1 + 136))) jb])).
      split; [exact FRa3|]. cbn [cells_size csize Nat.add].
      apply (proj2 (rw_cells_app m3 (sp1 + Z.of_nat 120) [C8 (wz f)] [C8 (wz 0); CB (Z.to_nat (usp + -104 - (sp1 + 136))) jb])).
      split; [replace (sp1 + Z.of_nat 120) with (sp1 + 120) by lia; exact SLb3|].
      cbn [cells_size csize Nat.add]. replace (sp1 + Z.of_nat 120 + Z.of_nat 8) with (sp1 + 120 + Z.of_nat 8) by lia.
      exact FRc3. }
    split; [exact SAV3|]. split; [exact HDR3|]. split; [exact SHF3|]. split; [exact AG03| exact VSH1]. }

  destruct A32 as [A32|A32].
  - pose proof (hwp_pro0 usp lo ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  F fc m STK0 ltac:(ul) LOS ltac:(ul) A32 CC MI0) as W.
    eapply (cps_realizes bsegs _ _ T c (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : _ = ms0) => eq_ind _ (evt bsegs _) W ms0 E)) Hc).
    intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & j1 & j3 & j2 & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1').
    clear Hc1 W.
    apply rw_cells_app in FR1 as (FRa & SAV1). cbn [cells_size csize Nat.add] in SAV1.
    replace (usp + -256 + Z.of_nat 152) with (usp + -104) in SAV1 by lia.
    (* [C8 0; CB 72; C8 SHB; CB 40; C8 0; CB 16] -> [CB 80; C8 SHB; CB 32; CB 8; C8 0; CB 16] *)
    apply (rw_cells_split_CB bsegs _ _ [C8 (wz 0); CB 72 j1; C8 (wz SHB)] 40 j3 [C8 (wz 0); CB 16 j2] [32; 8]%nat)
      in FRa; [| reflexivity].
    cbn [mk_CB_cells app] in FRa.
    apply (rw_cells_merge bsegs m1 _ [] [_; _] [_; _; _; _; _]) in FRa.
    cbn [app cells_size csize cells_bytes cbytes Nat.add] in FRa.
    replace (usp - 256) with (usp + -256) in MU1 by lia.
    eapply (MID (usp + -256) m1 _ _ _ j2 ltac:(lia) ltac:(clear - A32; Z.div_mod_to_equations; lia) MU1 WM1 MI1 ST1);
      [| exact SAV1| exact Hc1'].
    replace (Z.to_nat (usp + -104 - (usp + -256 + 136))) with 16%nat by lia. exact FRa.
  - pose proof (hwp_pro16 usp lo ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  F fc m STK0 ltac:(ul) LOS ltac:(ul) A32 CC MI0) as W.
    eapply (cps_realizes bsegs _ _ T c (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : _ = ms0) => eq_ind _ (evt bsegs _) W ms0 E)) Hc).
    intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1)
      as (ms1 & (m1 & jg & j1 & j3 & j2 & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1').
    clear Hc1 W.
    apply rw_cells_app in FR1 as (FRa & SAV1). cbn [cells_size csize Nat.add] in SAV1.
    replace (usp + -272 + Z.of_nat 168) with (usp + -104) in SAV1 by lia.
    (* [CB 16; C8 0; CB 56; C8 SHB; CB 40; C8 0; CB 32] -> [CB 80; C8 SHB; CB 32; CB 8; C8 0; CB 32] *)
    apply (rw_cells_split_CB bsegs _ _ [CB 16 jg; C8 (wz 0); CB 56 j1; C8 (wz SHB)] 40 j3 [C8 (wz 0); CB 32 j2]
             [32; 8]%nat) in FRa; [| reflexivity].
    cbn [mk_CB_cells app] in FRa.
    apply (rw_cells_merge bsegs m1 _ [] [_; _; _] [_; _; _; _; _]) in FRa.
    cbn [app cells_size csize cells_bytes cbytes Nat.add] in FRa.
    replace (usp - 272) with (usp + -272) in MU1 by lia.
    eapply (MID (usp + -272) m1 _ _ _ j2 ltac:(lia) ltac:(clear - A32; Z.div_mod_to_equations; lia) MU1 WM1 MI1 ST1);
      [| exact SAV1| exact Hc1'].
    replace (Z.to_nat (usp + -104 - (usp + -272 + 136))) with 32%nat by lia. exact FRa.
Qed.

End Head.
