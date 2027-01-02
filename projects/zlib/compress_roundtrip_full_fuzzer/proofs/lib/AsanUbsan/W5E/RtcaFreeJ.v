(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                B carry (          ): W5E/RtcaFreeJ.v from W5D/RtcaFreeJ.v, source md5                                 ; tools                          *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(** * W5E.RtcaFreeJ — the FREEC / FREECH slots at       's RTCA (              ,           ;            FREEC / FREECH
      at RTCA, on FUZZJ's path).  NEW.            's W5E/RtcaMallocJ (      ) for free.
    The free cores at the instance the via-C tops run at (uncompress2 / compress2 / inflate call free while their own
    class 0 / 1 / 2 fake frames are up, so the RTBA forms do not transport):
    - [rtc_carry_off] (F0): ART_C across a run that writes W and unmaps G, both missing the class-5 box: W5BB/RTB_carry's
      rtb_carry with ART_C for ART_B (no [frames S = []] on either side; the layout's FSB_ok2 for geoB);
    - [rtca_freeK] (F1): W5E/FreeJA.rtbLD_freeK's machine part at RTCA, over the free's K contract free_contractKA, with
      RTB's [frames S = []] dropped and [frames S' = frames S] exported (ART_C by F0 over keep_to_munch's footprint;
      lay_link by RtbArA.lay_link_lay; drv_consts by fsb_drv_keep_k; rt_pres widened to the class-5 frames by
      RTC_smV.rt_pres_app5 with RtcaMallocV.fsb_box_cls5);
    - [freec_RTCA_ch] (F2): free_coreJch .. RTCA .. a_free_k from free_contractKA: W5E/FreeJch.freec_rtbld_ch's proof
      over F1, the model path by FreeJC.fmp_r6 at FreeJRtba.lay_pred (RTCA's lay_link is lay_pred of the layout, by
      conversion), the end state's frames / sp0 / vsh by RtcaMallocJ.rtc_lay_fields;
    - [freec_RTCA_closed_ch] (FREECH) and [freec_RTCA_closed] (FREEC, by FreeCoreJch.free_coreJ_of_ch): NO premise, the
      K contract from RT_freeKA.free_KA_of_pass at RT_drainPok.free_pass_closed (as FreeJClosed.freec_RTBA_closed). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Frame ubsan_halts.Lib.Exec
  Asan.Lib.RzCPS ubsan_halts.Lib.MState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_ok.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmkeep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_stackmalloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbmiss.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbgeo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbrun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freeKdef.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freeKA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drainPok.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_carry.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTC_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTC_smV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5D.JInstS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.MallocCoreJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.FreeCoreJch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.FreeJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.FreeJC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.FreeJRtba.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.RtcArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freeKdefP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drainPokP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5D.JInstSP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtPairSim Asan.ZL2.RtPairA
  Asan.ZL2.RtPairMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.FreeMtree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Local Notation St := Prog.PState.
Local Notation a_free_k := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_free_k.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac csz := repeat match goal with
  | |- context [Z.of_nat (cells_size ?cs)] =>
      let v := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with v
  end.

(** the class-5 box cells (          's RtcaMallocV.fsb_box_cls5, the same text; a local copy at B, so this text needs
    no row of the B malloc round) *)
Lemma rtcf_box_cls5 : forall (L : layoutA) (W : list ivl) (a n : Z),
  fsb_box L W -> 0 <= n -> cls5_cell (l_FSB L) a n -> disjoint_from W a n.
Proof.
  intros L W a n (A & B & C & D) Hn HC.
  unfold cls5_cell in HC. destruct HC as [H|[H|[H|H]]].
  - apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_fsbmiss.dsj_sub W _ _ _ _ A);
    lia.
  - apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_fsbmiss.dsj_sub W _ _ _ _ B);
    lia.
  - apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_fsbmiss.dsj_sub W _ _ _ _ C);
    lia.
  - apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_fsbmiss.dsj_sub W _ _ _ _ D);
    unfold shad; lia.
Qed.

(** the end state's RTCA fields (          's RtcaMallocJ.rtc_lay_fields, the same text; a local copy at B) *)
Lemma rtcf_lay_fields : forall (S S' : rtsA) (g : fsst), frames S' = frames S -> lay S' = lay S ->
  frames_C (S', g) = frames_C (S, g) /\ sp0_B (S', g) = sp0_B (S, g) /\ l_vsh (lay (fst (S', g))) = l_vsh (lay (fst (S, g))).
Proof.
  intros S S' g Hfr EL. unfold frames_C, frames_B, FSB_B, sp0_B. cbn [fst snd]. rewrite Hfr, EL.
  split; [reflexivity|]. split; reflexivity.
Qed.

(** ** F0: ART_C across a run that writes only W and unmaps only G, both missing the class-5 box
    (RTB_carry.rtb_carry's text, at ART_C: the A frames are whatever ART_A' says, on both sides) *)
Theorem rtc_carry_off : forall (S S' : rtsA) (g : fsst) (m m' : mem) (W G : list ivl),
  ART_C (S, g) m -> ART_A S' m' -> lay S' = lay S -> FSB_ok2 (l_FSB (lay S)) ->
  munch W m m' -> wmono_off G m m' -> fsb_box (lay S) W -> fsb_box (lay S) G ->
  ART_C (S', g) m'.
Proof.
  intros S S' g m m' W G H HA' EL FOK MU WO (A & B & C & D) (A' & B' & C' & D').
  pose proof FOK as (_ & _ & _ & G5).
  pose proof H as (HA & HI & FL & FF0 & OK & HH & BR).
  unfold FSB_B in HI, FL, FF0. unfold fs5_busy_rep, FSB_B in BR. cbn [fst snd] in HI, FL, FF0, OK, HH, BR.
  unfold ART_C, fs5_busy_rep, FSB_B. cbn [fst snd]. rewrite EL.
  pose proof OK as (OKL & _). change (NF 5) with 512 in OKL.
  split; [exact HA'|].
  split.
  { unfold fs_hintv in *. apply (rw_cells_transport_off G W m m' _ _ HI MU WO); csz;
      [apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_fsbmiss.dsj_sub W _ _ _ _ A)
      | apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_fsbmiss.dsj_sub G _ _ _ _
        A')]; lia. }
  split.
  { unfold fs_flags in *. apply (u8arr_transport_off G W m m' _ _ FL MU WO); rewrite length_map, OKL;
      [apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_fsbmiss.dsj_sub W _ _ _ _ B)
      | apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_fsbmiss.dsj_sub G _ _ _ _
        B')];
      unfold fl_base, flags_off; change (32768 - 2 ^ (15 - 5)) with 31744; lia. }
  split.
  { intros p Hp Hz. change (NF 5) with 512 in Hp. destruct (FF0 p ltac:(change (NF 5) with 512; exact Hp) Hz) as
      ((j1 & J1) & (j2 & J2)).
    change (fsz 5) with 2048 in *. change (2048 / 8) with 256 in *.
    pose proof (c5_frame_in (l_FSB (lay S)) p Hp) as (X1 & X2).
    pose proof (c5_shad_in (l_FSB (lay S)) p G5 Hp) as (Y1 & Y2).
    split; [exists j1 | exists j2]; (eapply rw_cells_transport_off; [eassumption | exact MU | exact WO | |]); csz;
      [apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_fsbmiss.dsj_sub W _ _ _ _ C)
      | apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_fsbmiss.dsj_sub G _ _ _ _ C')
      | apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_fsbmiss.dsj_sub W _ _ _ _ D)
      | apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_fsbmiss.dsj_sub G _ _ _ _
        D')];
      lia. }
  split; [exact OK|]. split; [exact HH|].
  rewrite Forall_forall in BR |- *. intros p Hp. destruct (BR p Hp) as (B1 & B2 & B3).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BB.RTC_smV.busy_from_lt _ _ _ Hp) as
    Lp.
  pose proof (c5_frame_in (l_FSB (lay S)) (Z.of_nat p) ltac:(lia)) as (X1 & X2).
  pose proof (c5_shad_in (l_FSB (lay S)) (Z.of_nat p) G5 ltac:(lia)) as (Y1 & Y2).
  split; [apply (wr_at_transport_off G m m' _ _ B1 WO);
          apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_fsbmiss.dsj_sub G _ _ _ _
            C'); lia|].
  split; [apply (wr_at_transport_off G m m' _ _ B2 WO);
          apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_fsbmiss.dsj_sub G _ _ _ _
            D'); lia|].
  apply (rw_cells_transport_off G W m m' _ _ B3 MU WO); csz;
    [apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_fsbmiss.dsj_sub W _ _ _ _ C)
    | apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_fsbmiss.dsj_sub G _ _ _ _ C')];
      lia.
Qed.

Section RtcaFreeJ.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}.
Context {LAY : layoutA}.
Local Notation RTCA := (@RtcArA.RTCA CE__ AR__ LAY).

(** ** F1: the machine part at RTCA *)
Theorem rtca_freeK : free_contractKA -> forall (S : rtsA) (g : fsst) PMc
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (p n lo : Z),
  vmkeep_stable PMc -> mat_stable PMc ->
  In (p, n) (live S) -> a0 = Z_to_bv 64 p -> tp = Z_to_bv 64 0x5fd150 ->
  ART RTCA (S, g) m -> mem_inv asegs m -> call_ok RTA S m sp lo -> unwind_ch m ra s0 sp ->
  cps asegs (ASTA RTCA (S, g) PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                                                 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_free m)))
    (fun c => exists (S' : rtsA) (v : word),
       ASTA RTCA (S', g) PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms
            /\ rt_after_f RTCA (S', g) (bv_unsigned sp) lo m m'
            /\ rt_pres (live_B (S', g)) (frames_C (S, g)) (bv_unsigned sp) m m') c
       /\ live S' = live_remove p (live S) /\ lay S' = lay S /\ frames S' = frames S /\ credit S' = credit S).
Proof.
  intros FKA S g PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    p n lo VKS MST Hin Ha0 Htp ART0 MI CALL UW.
  change (@ART_CA CE__ AR__ LAY (S, g) m) in ART0. destruct ART0 as (HC & HL & HD).
  pose proof HC as (HA & HI5 & FL5 & FF5 & OK5 & HH5 & BR5).
  destruct (sm_pre S m 0%nat (rtA_sp0 S - STACK_WIN) HA ltac:(left; reflexivity) (Z.le_refl _)) as
    (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FSOK & _).
  pose proof (ART_wf S m HA) as HW. apply rt_wf_split in HW as [(LO & _) _].
  eapply cps_conseq.
  { exact (FKA S PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p n lo
             VKS MST Hin Ha0 Htp HA MI CALL UW). }
  { intros c Hc. exact Hc. }
  intros c (S' & v & HAS & Hlive & Hfr & _ & _ & Hcr & EL).
  cbn [rt_live rt_frames rt_credit RTA] in Hlive, Hfr, Hcr. unfold rtA_live, rtA_frames, rtA_credit in Hlive, Hfr, Hcr.
  exists S', v. split; [|split; [exact Hlive|split; [exact EL|split; [exact Hfr| exact Hcr]]]].
  unfold ASTA in HAS |- *. eapply AST_conseq; [exact HAS| |intros mo Hmo; exact Hmo].
  intros ms (m' & RET & (HA' & MI' & STK) & PRES & (G & WO & FG & KP)).
  destruct (keep_to_munch (lay S) LO m m' KP) as (W & MU & FM).
  exists m'. split; [exact RET|]. split.
  - split; [|exact (conj MI' STK)].
    split; [exact (rtc_carry_off S S' g m m' W G HC HA' EL FSOK MU WO FM (fsb_miss_box _ _ FG))|].
    split; [exact (@lay_link_lay CE__ AR__ LAY (S, g) (S', g) EL HL)| exact (fsb_drv_keep_k (lay S) m m' KP HD)].
  - exact (rt_pres_app5 (live S') (frames S) S g (bv_unsigned sp) m m' W PRES MU FSOK
             (fun a k Hk HC5 => rtcf_box_cls5 (lay S) W a k FM Hk HC5) OK5).
Qed.


(** the same over the P contract: the post also keeps the runtime-map inclusion *)
Theorem rtca_freeKP : free_contractKAP -> forall (S : rtsA) (g : fsst) PMc
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (p n lo : Z),
  vmkeep_stable PMc -> mat_stable PMc ->
  In (p, n) (live S) -> a0 = Z_to_bv 64 p -> tp = Z_to_bv 64 0x5fd150 ->
  ART RTCA (S, g) m -> mem_inv asegs m -> call_ok RTA S m sp lo -> unwind_ch m ra s0 sp ->
  cps asegs (ASTA RTCA (S, g) PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                                                 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_free m)))
    (fun c => exists (S' : rtsA) (v : word),
       ASTA RTCA (S', g) PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms
            /\ rt_after_f RTCA (S', g) (bv_unsigned sp) lo m m'
            /\ rt_pres (live_B (S', g)) (frames_C (S, g)) (bv_unsigned sp) m m') c
       /\ live S' = live_remove p (live S) /\ lay S' = lay S /\ frames S' = frames S /\ credit S' = credit S
       /\ incl (rt_maps S') (rt_maps S)).
Proof.
  intros FKAP S g PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    p n lo VKS MST Hin Ha0 Htp ART0 MI CALL UW.
  change (@ART_CA CE__ AR__ LAY (S, g) m) in ART0. destruct ART0 as (HC & HL & HD).
  pose proof HC as (HA & HI5 & FL5 & FF5 & OK5 & HH5 & BR5).
  destruct (sm_pre S m 0%nat (rtA_sp0 S - STACK_WIN) HA ltac:(left; reflexivity) (Z.le_refl _)) as
    (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FSOK & _).
  pose proof (ART_wf S m HA) as HW. apply rt_wf_split in HW as [(LO & _) _].
  eapply cps_conseq.
  { exact (FKAP S PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p n lo
             VKS MST Hin Ha0 Htp HA MI CALL UW). }
  { intros c Hc. exact Hc. }
  intros c (S' & v & HAS & Hlive & Hfr & _ & _ & Hcr & EL & INC).
  cbn [rt_live rt_frames rt_credit RTA] in Hlive, Hfr, Hcr. unfold rtA_live, rtA_frames, rtA_credit in Hlive, Hfr, Hcr.
  exists S', v. split; [|split; [exact Hlive|split; [exact EL|split; [exact Hfr| split; [exact Hcr| exact INC]]]]].
  unfold ASTA in HAS |- *. eapply AST_conseq; [exact HAS| |intros mo Hmo; exact Hmo].
  intros ms (m' & RET & (HA' & MI' & STK) & PRES & (G & WO & FG & KP)).
  destruct (keep_to_munch (lay S) LO m m' KP) as (W & MU & FM).
  exists m'. split; [exact RET|]. split.
  - split; [|exact (conj MI' STK)].
    split; [exact (rtc_carry_off S S' g m m' W G HC HA' EL FSOK MU WO FM (fsb_miss_box _ _ FG))|].
    split; [exact (@lay_link_lay CE__ AR__ LAY (S, g) (S', g) EL HL)| exact (fsb_drv_keep_k (lay S) m m' KP HD)].
  - exact (rt_pres_app5 (live S') (frames S) S g (bv_unsigned sp) m m' W PRES MU FSOK
             (fun a k Hk HC5 => rtcf_box_cls5 (lay S) W a k FM Hk HC5) OK5).
Qed.

(** ** F2: FREECH at RTCA from the free's K contract (FreeJch.freec_rtbld_ch's proof over F1) *)
Theorem freec_RTCA_ch : free_contractKAP -> (forall (S S' : rtsA) (mo mo' : Model), ARTM_A S mo -> ARTM_A S' mo' -> lay S' = lay S ->
    kb_thp (m_kernel mo') = kb_thp (m_kernel mo)) ->
  free_coreJch nstep_ok nexit mem_node MRSp RTCA Prog.ps_so a_free_k.
Proof.
  intros FKAP KB [S g] ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st a
    n lo Hin Ha0 Htp HART MI CALL UW c HG.
  set (mo0 := cfg_model c).
  pose proof HG as (_ & _ & (ARTM0 & _) & _).
  pose proof HART as (HC & HL & HD).
  pose proof HC as (HA & _).
  pose proof (ART_wf S m HA) as W0.
  eapply J_path.
  - eapply cps_conseq.
    + exact (rtca_freeKP FKAP S g (vm_keep_star mo0) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
               s9 s10 s11 t3 t4 t5 t6 F fc m a n lo (vks_stable mo0) (vks_mat mo0)
               Hin Ha0 Htp HART MI CALL UW).
    + intros c1 <-. destruct HG as (G1 & G2 & (G3 & _) & G4).
      split; [exact G1|]. split; [exact G2|]. split; [split; [exact G3| exact (vks_refl mo0)]| exact G4].
    + intros c1 H1. exact H1.
  - intros mm _. apply fa_silent. exact
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.FreeMtree.mtree_free_k a st).
  - intros c' mm (S' & v & HAS & Hlive & EL & Hfr & Hcr & INC) HM.
    pose proof HAS as ((AW & MIv & _) & PM & (ARTM' & VK) & HZ).
    destruct (rtcf_lay_fields S S' g Hfr EL) as (EF & ES & EV).
    pose proof PM as (m'0 & _ & ((HC' & _ & _) & _ & _) & _).
    pose proof HC' as (HA'0 & _).
    pose proof (ART_wf S' m'0 HA'0) as W1.
    destruct (fmp_r6 (lay_pred (LAY := LAY)) (lay_pred_LR (LAY := LAY)) KB S S' mo0 (cfg_model c') mm st a HL HM ARTM0
                ARTM' EL VK W0 W1 INC) as (mm' & HP & HM').
    exists tt, st, mm'. split; [exact HP|]. split; [exact HM'|].
    exists (S', g), (restrict (HID (rt_allow RTCA (S', g)) (cfg_model c')) (cfg_ms c')).
    split.
    + destruct HAS as (A1 & _ & _ & A4). split; [exact A1|]. split; [reflexivity|]. split; [split; [exact ARTM'| exact I]| exact A4].
    + destruct PM as (m' & RET & AFT & PRES). exists v, m'.
      split; [exact RET|]. split; [exact AFT|]. split; [exact PRES|].
      split; [exact Hlive|]. split; [exact EF|]. split; [exact ES|]. split; [exact EV|]. split; [exact Hcr| reflexivity].
Qed.

(** ** FREECH and FREEC at RTCA: NO premise *)
Theorem freec_RTCA_closed_ch : (forall (S S' : rtsA) (mo mo' : Model), ARTM_A S mo -> ARTM_A S' mo' -> lay S' = lay S ->
    kb_thp (m_kernel mo') = kb_thp (m_kernel mo)) ->
  free_coreJch nstep_ok nexit mem_node MRSp RTCA Prog.ps_so a_free_k.
Proof. intros KB. exact (freec_RTCA_ch free_contractKAP_ok KB). Qed.

Theorem freec_RTCA_closed : (forall (S S' : rtsA) (mo mo' : Model), ARTM_A S mo -> ARTM_A S' mo' -> lay S' = lay S ->
    kb_thp (m_kernel mo') = kb_thp (m_kernel mo)) ->
  free_coreJ nstep_ok nexit mem_node MRSp RTCA Prog.ps_so a_free_k.
Proof. intros KB. exact (free_coreJ_of_ch nstep_ok nexit mem_node MRSp RTCA Prog.ps_so a_free_k (freec_RTCA_closed_ch KB)). Qed.
End RtcaFreeJ.
