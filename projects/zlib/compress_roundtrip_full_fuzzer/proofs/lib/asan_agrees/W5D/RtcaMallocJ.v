(** * W5D.RtcaMallocJ — the MALLC / MALLCH slots at       's RTCA (          ,           ;           s2).  NEW.
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
    The malloc cores at the instance the via-C tops run at (uncompress2 / compress2 / inflate call malloc while their
    own class 0 / 1 / 2 fake frames are up, so the RTBA forms do not transport):
    - [rtca_mallocV_core] (M1): MallocJA.rtbLD_mallocV's machine part at RTCA, over MallocJRtba.mallocV_closed, with
      RTB's [frames S = []] dropped and [frames S' = frames S] exported (ART_C's class-5 cells by RTC_smV.cls5_keep with
      RtcaMallocV.fsb_box_cls5; lay_link by RtbArA.lay_link_lay; drv_consts by fsb_drv_keep; rt_pres widened to the
      class-5 frames by RTC_smV.rt_pres_app5);
    - [mallc_RTCA] (M2): malloc_coreJ .. RTCA RMSA.a_malloc_k, MallocJA.mallc_rtbld's proof over M1 (the ceiling link
      from RTCA's lay_link, the frames / sp0 / vsh of the end state by [rtc_lay_fields]);
    - [mallc_RTCA_ch] (M3): malloc_coreJch at RTCA, MallocJch.mallc_rtbld_ch's proof over M1.
    The model halves (mj_prim / mj_sec / malloc_mrs_prim / malloc_mrs_sec) are the RTB ones, unchanged. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap.
Require LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Prelude.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA Arr Mem Cells Frame Exec RzCPS MState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes Decode Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.R_sizeclass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_fs_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_fs_ok.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_fsbmiss.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_malloc.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_mallocJcore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_stackmalloc.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_rec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_carry.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_MRSgrant.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTC_rec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTC_smV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocCoreJ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocCoreJch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtPairSim RtPairA RtPairMem.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAProgFree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocJRtba.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcaMallocV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_placeP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstSP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstSPA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocJPlace.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Stdio.
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module RNRa := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa expanded *)
(* kitfix4 alias stage: Module RPF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAProgFree expanded *)
(* kitfix4 alias stage: Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad expanded *)
Local Notation asegs := RtImageA.rta_psegs.
Local Notation mem := (word -> option byte).
Import ListNotations.
Open Scope Z_scope.

(** the end state's RTCA fields from the A state's: A frames and layout kept, class-5 state unchanged *)
Lemma rtc_lay_fields : forall (S S' : rtsA) (g : fsst), frames S' = frames S -> lay S' = lay S ->
  frames_C (S', g) = frames_C (S, g) /\ sp0_B (S', g) = sp0_B (S, g) /\ l_vsh (lay (fst (S', g))) = l_vsh (lay (fst (S, g))).
Proof.
  intros S S' g Hfr EL. unfold frames_C, frames_B, FSB_B, sp0_B. cbn [fst snd]. rewrite Hfr, EL.
  split; [reflexivity|]. split; reflexivity.
Qed.

Section RtcaMallocJ.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Context {LAY : layoutA}.
Local Notation RTCA := (@RtcArA.RTCA CE__ AR__ LAY).
(** (K) between two runtime states of one layout (ARTM2's kb conjunct gives it) *)
Hypothesis KB : artm_kbl.

(** ** M1: the machine part at RTCA *)
Theorem rtca_mallocV_core : forall (S : rtsA) (g : fsst) PMc
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (n lo : Z),
  vmgrow_stable PMc -> mat_stable PMc ->
  1 <= n <= MALLOC_NMAX -> a0 = Z_to_bv 64 n -> tp = Z_to_bv 64 0x5fa550 ->
  Z.of_nat (length (live S)) < LIVE_MAX -> mcost n <= credit S ->
  ART RTCA (S, g) m -> mem_inv asegs m -> call_ok RTA S m sp lo -> unwind_ch m ra s0 sp ->
  cps asegs (ASTA RTCA (S, g) PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                                                 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_malloc m)))
    (fun c => exists (S' : rtsA) (p : Z),
       ASTA RTCA (S', g) PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) fc m' ms
            /\ rt_after RTCA (S', g) (bv_unsigned sp) lo m m'
            /\ rt_pres (live_B (S, g)) (frames_C (S, g)) (bv_unsigned sp) m m'
            /\ wr_at asegs m' p n /\ acc asegs m' p n) c
       /\ live S' = (p, n) :: live S /\ lay S' = lay S /\ frames S' = frames S /\ credit S' = credit S - mcost n
       /\ 0 < p /\ p mod 16 = 0 /\ p + n < USTACK_TOP
       /\ (n <= 64512 \/ exists P, p = P + 6144 /\ grant_ok (lay S) P (smsz n)
             /\ Forall (fun e => apart P (smsz n) (bv_unsigned (fst e)) (bv_unsigned (snd e))) (rt_maps S)
             /\ In (Z_to_bv 64 P, Z_to_bv 64 (smsz n)) (rt_maps S'))).
Proof.
  intros S g PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n lo
    VGS MST Hn Ha0 Htp Hlen Hcr ART0 MI CALL UW.
  change (@ART_CA CE__ AR__ LAY (S, g) m) in ART0. destruct ART0 as (HC & HL & HD).
  pose proof HC as (HA & HI5 & FL5 & FF5 & OK5 & HH5 & BR5).
  pose proof CALL as (ST & LOW & LOR & SPT & SPA).
  change (rtA_sp0 S - STACK_WIN <= lo) in LOW.
  destruct (sm_pre S m 1%nat lo HA ltac:(lia) LOW) as (FC & FH & FL & OK & NB & HH & FF & TLS & (dtvbeg & Hdb & TGA) & TC
    & (tb & te & TT) & M2S & FSOK & HLO & FSL & HD0 & HDL & HX & HXL & HT & HTL).
  eapply cps_conseq.
  { exact (MallocJRtba.mallocV_closed S PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc m n lo VGS MST Hn Ha0 Htp Hlen Hcr HA MI CALL UW). }
  { intros c Hc. exact Hc. }
  intros c (S' & p & HAS & Hlive & Hfr & _ & _ & Hcr' & Hp0 & Hpm & Hpn & TL & EL).
  cbn [rt_live rt_frames rt_credit RTA] in Hlive, Hfr, Hcr'. unfold rtA_live, rtA_frames, rtA_credit in Hlive, Hfr, Hcr'.
  assert (D5 : forall W, fsb_miss (lay S) W -> forall a k, 0 <= k -> cls5_cell (l_FSB (lay S)) a k -> disjoint_from W a k)
    by (intros W FM a k Hk HC5; exact (RtcaMallocV.fsb_box_cls5 (lay S) W a k (fsb_miss_box _ _ FM) Hk HC5)).
  exists S', p.
  split; [|split; [exact Hlive|split; [exact EL|split; [exact Hfr|split; [exact Hcr'|
           split; [exact Hp0|split; [exact Hpm|split; [exact Hpn| exact TL]]]]]]]].
  unfold ASTA in HAS |- *. eapply AST_conseq; [exact HAS| |intros mo Hmo; exact Hmo].
  intros ms (m' & RET & (HA' & MI' & WM & STK) & PRES & WR & ACC & (W & MU & FM)).
  exists m'. split; [exact RET|]. split; [|split; [|split; [exact WR| exact ACC]]].
  - split; [|exact (conj MI' (conj WM STK))].
    destruct (cls5_keep S S' g m m' W EL FSOK (D5 W FM) MU WM HI5 FL5 FF5 OK5 BR5) as (HI' & FL' & FF' & BR').
    split; [exact (conj HA' (conj HI' (conj FL' (conj FF' (conj OK5 (conj HH5 BR'))))))|].
    split; [exact (@lay_link_lay CE__ AR__ LAY (S, g) (S', g) EL HL)|].
    exact (fsb_drv_keep W m m' MU (proj2 FM) HD).
  - exact (rt_pres_app5 (live S) (frames S) S g (bv_unsigned sp) m m' W PRES MU FSOK (D5 W FM) OK5).
Qed.

(** the same lift over the closed VP contract: the post keeps malloc_postVP's runtime-map facts *)
Theorem rtca_mallocV_coreP : forall (S : rtsA) (g : fsst) PMc
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (n lo : Z),
  vmgrow_stable PMc -> mat_stable PMc ->
  1 <= n <= MALLOC_NMAX -> a0 = Z_to_bv 64 n -> tp = Z_to_bv 64 0x5fa550 ->
  Z.of_nat (length (live S)) < LIVE_MAX -> mcost n <= credit S ->
  ART RTCA (S, g) m -> mem_inv asegs m -> call_ok RTA S m sp lo -> unwind_ch m ra s0 sp ->
  cps asegs (ASTA RTCA (S, g) PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                                                 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_malloc m)))
    (fun c => exists (S' : rtsA) (p : Z),
       ASTA RTCA (S', g) PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) fc m' ms
            /\ rt_after RTCA (S', g) (bv_unsigned sp) lo m m'
            /\ rt_pres (live_B (S, g)) (frames_C (S, g)) (bv_unsigned sp) m m'
            /\ wr_at asegs m' p n /\ acc asegs m' p n) c
       /\ live S' = (p, n) :: live S /\ lay S' = lay S /\ frames S' = frames S /\ credit S' = credit S - mcost n
       /\ 0 < p /\ p mod 16 = 0 /\ p + n < USTACK_TOP
       /\ ((n <= 64512 /\ rt_maps S' = rt_maps S) \/ exists P, 64512 < n /\ p = P + 6144 /\ grant_ok (lay S) P (smsz n)
             /\ Forall (fun e => apart P (smsz n) (bv_unsigned (fst e)) (bv_unsigned (snd e))) (rt_maps S)
             /\ In (Z_to_bv 64 P, Z_to_bv 64 (smsz n)) (rt_maps S')
             /\ place_at PMc S P (smsz n)
             /\ incl (rt_maps S') ((Z_to_bv 64 P, Z_to_bv 64 (smsz n)) :: rt_maps S))).
Proof.
  intros S g PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n lo
    VGS MST Hn Ha0 Htp Hlen Hcr ART0 MI CALL UW.
  change (@ART_CA CE__ AR__ LAY (S, g) m) in ART0. destruct ART0 as (HC & HL & HD).
  pose proof HC as (HA & HI5 & FL5 & FF5 & OK5 & HH5 & BR5).
  pose proof CALL as (ST & LOW & LOR & SPT & SPA).
  change (rtA_sp0 S - STACK_WIN <= lo) in LOW.
  destruct (sm_pre S m 1%nat lo HA ltac:(lia) LOW) as (FC & FH & FL & OK & NB & HH & FF & TLS & (dtvbeg & Hdb & TGA) & TC
    & (tb & te & TT) & M2S & FSOK & HLO & FSL & HD0 & HDL & HX & HXL & HT & HTL).
  eapply cps_conseq.
  { exact (MallocJRtba.mallocVP_closed S PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc m n lo VGS MST Hn Ha0 Htp Hlen Hcr HA MI CALL UW). }
  { intros c Hc. exact Hc. }
  intros c (S' & p & HAS & Hlive & Hfr & _ & _ & Hcr' & Hp0 & Hpm & Hpn & TL & EL).
  cbn [rt_live rt_frames rt_credit RTA] in Hlive, Hfr, Hcr'. unfold rtA_live, rtA_frames, rtA_credit in Hlive, Hfr, Hcr'.
  assert (D5 : forall W, fsb_miss (lay S) W -> forall a k, 0 <= k -> cls5_cell (l_FSB (lay S)) a k -> disjoint_from W a k)
    by (intros W FM a k Hk HC5; exact (RtcaMallocV.fsb_box_cls5 (lay S) W a k (fsb_miss_box _ _ FM) Hk HC5)).
  exists S', p.
  split; [|split; [exact Hlive|split; [exact EL|split; [exact Hfr|split; [exact Hcr'|
           split; [exact Hp0|split; [exact Hpm|split; [exact Hpn| exact TL]]]]]]]].
  unfold ASTA in HAS |- *. eapply AST_conseq; [exact HAS| |intros mo Hmo; exact Hmo].
  intros ms (m' & RET & (HA' & MI' & WM & STK) & PRES & WR & ACC & (W & MU & FM)).
  exists m'. split; [exact RET|]. split; [|split; [|split; [exact WR| exact ACC]]].
  - split; [|exact (conj MI' (conj WM STK))].
    destruct (cls5_keep S S' g m m' W EL FSOK (D5 W FM) MU WM HI5 FL5 FF5 OK5 BR5) as (HI' & FL' & FF' & BR').
    split; [exact (conj HA' (conj HI' (conj FL' (conj FF' (conj OK5 (conj HH5 BR'))))))|].
    split; [exact (@lay_link_lay CE__ AR__ LAY (S, g) (S', g) EL HL)|].
    exact (fsb_drv_keep W m m' MU (proj2 FM) HD).
  - exact (rt_pres_app5 (live S) (frames S) S g (bv_unsigned sp) m m' W PRES MU FSOK (D5 W FM) OK5).
Qed.

(** the ceiling link, from RTCA's lay_link *)
Lemma rtca_aceil : forall (B : rtsB), @lay_link CE__ AR__ LAY B -> l_ACEIL (lay (fst B)) <= alloc_ceiling.
Proof. intros B (E & _ & _ & HA & _). rewrite E. exact HA. Qed.

(** ** M2: MALLC at RTCA *)
Theorem mallc_RTCA : malloc_coreJ nstep_ok nexit mem_node MRSp RTCA Prog.ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k.
Proof.
  intros [S g] ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st n lo
    Hn Ha0 Htp Hlen Hcr HART MI CALL UW c HG.
  set (mo0 := cfg_model c).
  pose proof HG as (_ & _ & (ARTM0 & _) & _).
  pose proof HART as (HB & HL & HD).
  pose proof (rtca_aceil (S, g) HL) as HCe. cbn [fst] in HCe.
  pose proof alloc_ceiling_lt_2p47 as C47.
  eapply J_path.
  - eapply cps_conseq.
    + exact (rtca_mallocV_coreP S g (vm_grow mo0) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
               s9 s10 s11 t3 t4 t5 t6 F fc m n lo (vm_grow_from_stable mo0) (vm_grow_from_mat mo0)
               ltac:(rewrite MALLOC_NMAX_val; lia) Ha0 Htp Hlen Hcr HART MI CALL (unwind_ok_ch m ra s0 sp UW)).
    + intros c1 <-. destruct HG as (G1 & G2 & (G3 & _) & G4).
      split; [exact G1|]. split; [exact G2|]. split; [split; [exact G3| exact (mj_vg_refl mo0)]| exact G4].
    + intros c1 H1. exact H1.
  - intros mm _. apply mj_silent. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAProgFree.mtree_malloc_k n st).
  - intros c' mm (S' & p & HAS & Hlive & EL & Hfr & Hcr' & Hp0 & Hpm & Hpn & TL) HM.
    pose proof HAS as ((AW & MIv & _) & PM & (ARTM' & VG) & HZ).
    destruct (rtc_lay_fields S S' g Hfr EL) as (EF & ES & EV).
    assert (HSW' : sec_wf S').
    { destruct PM as (m'' & _ & ((AB & _) & _) & _). pose proof (ART_wf S' m'' (proj1 AB)) as (_ & _ & _ & X & _). exact X. }
    assert (QC : exists (Σ' : rts RTCA) (ms' : machine_state),
                   GH RTCA Σ' ms' c'
                   /\ (exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) fc m' ms'
                        /\ rt_after RTCA Σ' (bv_unsigned sp) lo m m'
                        /\ rt_pres (rt_live RTCA (S, g)) (rt_frames RTCA (S, g)) (bv_unsigned sp) m m'
                        /\ wr_at asegs m' p n /\ acc asegs m' p n
                        /\ rt_live RTCA Σ' = (p, n) :: rt_live RTCA (S, g)
                        /\ rt_frames RTCA Σ' = rt_frames RTCA (S, g)
                        /\ rt_sp0 RTCA Σ' = rt_sp0 RTCA (S, g) /\ rt_vsh RTCA Σ' = rt_vsh RTCA (S, g)
                        /\ rt_credit RTCA Σ' = rt_credit RTCA (S, g) - mcost n
                        /\ 0 < p /\ p mod 16 = 0 /\ p + n < USTACK_TOP /\ Prog.ps_so st = Prog.ps_so st)).
    { exists (S', g), (restrict (HID (rt_allow RTCA (S', g)) (cfg_model c')) (cfg_ms c')).
      split.
      - destruct HAS as (A1 & _ & _ & A4). split; [exact A1|]. split; [reflexivity|]. split; [split; [exact ARTM'| exact I]| exact A4].
      - destruct PM as (m' & RET & AFT & PRES & WR & ACC). exists m'.
        split; [exact RET|]. split; [exact AFT|]. split; [exact PRES|]. split; [exact WR|]. split; [exact ACC|].
        split; [exact Hlive|]. split; [exact EF|]. split; [exact ES|]. split; [exact EV|]. split; [exact Hcr'|].
        split; [exact Hp0|]. split; [exact Hpm|]. split; [exact Hpn| reflexivity]. }
    (* (K) between the slot's two ends *)
    assert (KE : kb_thp (m_kernel (cfg_model c')) = kb_thp (m_kernel mo0)) by exact (KB S S' mo0 (cfg_model c') ARTM0 ARTM' EL).
    pose proof (MRSp_MRS mm mo0 HM) as HM0.
    destruct (Z_le_gt_dec n 64512) as [Hsm|Hbg0].
    2: assert (Hbg : 64512 < n) by lia.
    + (* primary: the runtime maps are unchanged *)
      destruct TL as [(_ & EM)|(P & HP & _)]; [|lia].
      exists p, st, mm. split; [apply mj_prim; unfold USTACK_TOP in Hpn; lia|].
      split; [|exact QC].
      exact (MRSp_artm_same mm mo0 (cfg_model c') S S' HM
               (malloc_mrs_prim S S' mm mo0 (cfg_model c') HM0 ARTM0 ARTM' EL HSW' VG) KE ARTM0 ARTM' EM).
    + (* secondary *)
      destruct TL as [(Hle & _)|(P & _ & EP & GO & AP & IN & PLa & INC)]; [lia|].
      pose proof (malloc_mrs_sec S S' mo0 (cfg_model c') mm n P HM0 ARTM0 ARTM' MIv AW EL HSW' VG Hbg GO AP IN)
        as (C1 & C2 & C3 & C4 & C5 & MRS').
      pose proof GO as (G0 & G1 & G2 & _).
      pose proof (jc_smsz_ge n Hbg) as SG.
      pose proof (mj_smsz_lt n ltac:(lia)) as SL.
      assert (EPb : bv_unsigned (Z_to_bv 64 P) = P) by (apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.u64l; lia).
      rewrite EPb in C1, C2, C3.
      (* the placement premise at the model: the rule's answer at the grant-time config moves to mm *)
      destruct PLa as (mo & VGm & ARTMm & PLm).
      assert (PL8 : LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.linux_place_is (m_vmmaps mm)
                      (kb_thp (m_kernel mm)) (Z_to_bv 64 0) (smsz n) (Z_to_bv 64 P) = true).
      { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocJPlace.mjp_place_mm S mo0 mo mm (smsz n) P HM0 ARTM0 VGm ARTMm
                 (MRSp_M mm mo0 HM)); [| lia| exact (mj_smsz_al n)| exact PLm].
        rewrite (MRSp_K mm mo0 HM). symmetry. exact (KB S S mo0 mo ARTM0 ARTMm eq_refl). }
      exists p, st, (mg_model (Z_to_bv 64 P) (Z_to_bv 64 (smsz n)) mm). split; [|split; [|exact QC]].
      * rewrite EP. apply mj_sec; [rewrite SEC_NMAX_val; lia| lia| exact G1| lia|].
        apply mj_grant_step; [lia| exact (mj_smsz_al n)| exact C1| exact C2| exact C3| exact C4| exact (C5 _)| exact PL8].
      * (* MRSp at the end: the model's maps grow by the grant; every end map is the grant or an old one *)
        apply (MRSp_artm mm mo0 (mg_model (Z_to_bv 64 P) (Z_to_bv 64 (smsz n)) mm) (cfg_model c') S S' HM MRS' eq_refl KE
                 ARTM0 ARTM').
        { intros e He. change (vm_maps (m_vmmaps (mg_model (Z_to_bv 64 P) (Z_to_bv 64 (smsz n)) mm)))
            with ((Z_to_bv 64 P, Z_to_bv 64 (smsz n)) :: vm_maps (m_vmmaps mm)). right. exact He. }
        intros e He. destruct (INC e He) as [Ee|Ho]; [right| left; exact Ho].
        change (vm_maps (m_vmmaps (mg_model (Z_to_bv 64 P) (Z_to_bv 64 (smsz n)) mm)))
          with ((Z_to_bv 64 P, Z_to_bv 64 (smsz n)) :: vm_maps (m_vmmaps mm)). left. exact Ee.
Qed.

(** ** M3: MALLCH at RTCA (the chain form: unwind_ch for unwind_ok, so no conversion) *)
Theorem mallc_RTCA_ch : malloc_coreJch nstep_ok nexit mem_node MRSp RTCA Prog.ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k.
Proof.
  intros [S g] ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st n lo
    Hn Ha0 Htp Hlen Hcr HART MI CALL UW c HG.
  set (mo0 := cfg_model c).
  pose proof HG as (_ & _ & (ARTM0 & _) & _).
  pose proof HART as (HB & HL & HD).
  pose proof (rtca_aceil (S, g) HL) as HCe. cbn [fst] in HCe.
  pose proof alloc_ceiling_lt_2p47 as C47.
  eapply J_path.
  - eapply cps_conseq.
    + exact (rtca_mallocV_coreP S g (vm_grow mo0) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
               s9 s10 s11 t3 t4 t5 t6 F fc m n lo (vm_grow_from_stable mo0) (vm_grow_from_mat mo0)
               ltac:(rewrite MALLOC_NMAX_val; lia) Ha0 Htp Hlen Hcr HART MI CALL UW).
    + intros c1 <-. destruct HG as (G1 & G2 & (G3 & _) & G4).
      split; [exact G1|]. split; [exact G2|]. split; [split; [exact G3| exact (mj_vg_refl mo0)]| exact G4].
    + intros c1 H1. exact H1.
  - intros mm _. apply mj_silent. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAProgFree.mtree_malloc_k n st).
  - intros c' mm (S' & p & HAS & Hlive & EL & Hfr & Hcr' & Hp0 & Hpm & Hpn & TL) HM.
    pose proof HAS as ((AW & MIv & _) & PM & (ARTM' & VG) & HZ).
    destruct (rtc_lay_fields S S' g Hfr EL) as (EF & ES & EV).
    assert (HSW' : sec_wf S').
    { destruct PM as (m'' & _ & ((AB & _) & _) & _). pose proof (ART_wf S' m'' (proj1 AB)) as (_ & _ & _ & X & _). exact X. }
    assert (QC : exists (Σ' : rts RTCA) (ms' : machine_state),
                   GH RTCA Σ' ms' c'
                   /\ (exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) fc m' ms'
                        /\ rt_after RTCA Σ' (bv_unsigned sp) lo m m'
                        /\ rt_pres (rt_live RTCA (S, g)) (rt_frames RTCA (S, g)) (bv_unsigned sp) m m'
                        /\ wr_at asegs m' p n /\ acc asegs m' p n
                        /\ rt_live RTCA Σ' = (p, n) :: rt_live RTCA (S, g)
                        /\ rt_frames RTCA Σ' = rt_frames RTCA (S, g)
                        /\ rt_sp0 RTCA Σ' = rt_sp0 RTCA (S, g) /\ rt_vsh RTCA Σ' = rt_vsh RTCA (S, g)
                        /\ rt_credit RTCA Σ' = rt_credit RTCA (S, g) - mcost n
                        /\ 0 < p /\ p mod 16 = 0 /\ p + n < USTACK_TOP /\ Prog.ps_so st = Prog.ps_so st)).
    { exists (S', g), (restrict (HID (rt_allow RTCA (S', g)) (cfg_model c')) (cfg_ms c')).
      split.
      - destruct HAS as (A1 & _ & _ & A4). split; [exact A1|]. split; [reflexivity|]. split; [split; [exact ARTM'| exact I]| exact A4].
      - destruct PM as (m' & RET & AFT & PRES & WR & ACC). exists m'.
        split; [exact RET|]. split; [exact AFT|]. split; [exact PRES|]. split; [exact WR|]. split; [exact ACC|].
        split; [exact Hlive|]. split; [exact EF|]. split; [exact ES|]. split; [exact EV|]. split; [exact Hcr'|].
        split; [exact Hp0|]. split; [exact Hpm|]. split; [exact Hpn| reflexivity]. }
    (* (K) between the slot's two ends *)
    assert (KE : kb_thp (m_kernel (cfg_model c')) = kb_thp (m_kernel mo0)) by exact (KB S S' mo0 (cfg_model c') ARTM0 ARTM' EL).
    pose proof (MRSp_MRS mm mo0 HM) as HM0.
    destruct (Z_le_gt_dec n 64512) as [Hsm|Hbg0].
    2: assert (Hbg : 64512 < n) by lia.
    + (* primary: the runtime maps are unchanged *)
      destruct TL as [(_ & EM)|(P & HP & _)]; [|lia].
      exists p, st, mm. split; [apply mj_prim; unfold USTACK_TOP in Hpn; lia|].
      split; [|exact QC].
      exact (MRSp_artm_same mm mo0 (cfg_model c') S S' HM
               (malloc_mrs_prim S S' mm mo0 (cfg_model c') HM0 ARTM0 ARTM' EL HSW' VG) KE ARTM0 ARTM' EM).
    + (* secondary *)
      destruct TL as [(Hle & _)|(P & _ & EP & GO & AP & IN & PLa & INC)]; [lia|].
      pose proof (malloc_mrs_sec S S' mo0 (cfg_model c') mm n P HM0 ARTM0 ARTM' MIv AW EL HSW' VG Hbg GO AP IN)
        as (C1 & C2 & C3 & C4 & C5 & MRS').
      pose proof GO as (G0 & G1 & G2 & _).
      pose proof (jc_smsz_ge n Hbg) as SG.
      pose proof (mj_smsz_lt n ltac:(lia)) as SL.
      assert (EPb : bv_unsigned (Z_to_bv 64 P) = P) by (apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.u64l; lia).
      rewrite EPb in C1, C2, C3.
      (* the placement premise at the model: the rule's answer at the grant-time config moves to mm *)
      destruct PLa as (mo & VGm & ARTMm & PLm).
      assert (PL8 : LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.linux_place_is (m_vmmaps mm)
                      (kb_thp (m_kernel mm)) (Z_to_bv 64 0) (smsz n) (Z_to_bv 64 P) = true).
      { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocJPlace.mjp_place_mm S mo0 mo mm (smsz n) P HM0 ARTM0 VGm ARTMm
                 (MRSp_M mm mo0 HM)); [| lia| exact (mj_smsz_al n)| exact PLm].
        rewrite (MRSp_K mm mo0 HM). symmetry. exact (KB S S mo0 mo ARTM0 ARTMm eq_refl). }
      exists p, st, (mg_model (Z_to_bv 64 P) (Z_to_bv 64 (smsz n)) mm). split; [|split; [|exact QC]].
      * rewrite EP. apply mj_sec; [rewrite SEC_NMAX_val; lia| lia| exact G1| lia|].
        apply mj_grant_step; [lia| exact (mj_smsz_al n)| exact C1| exact C2| exact C3| exact C4| exact (C5 _)| exact PL8].
      * (* MRSp at the end: the model's maps grow by the grant; every end map is the grant or an old one *)
        apply (MRSp_artm mm mo0 (mg_model (Z_to_bv 64 P) (Z_to_bv 64 (smsz n)) mm) (cfg_model c') S S' HM MRS' eq_refl KE
                 ARTM0 ARTM').
        { intros e He. change (vm_maps (m_vmmaps (mg_model (Z_to_bv 64 P) (Z_to_bv 64 (smsz n)) mm)))
            with ((Z_to_bv 64 P, Z_to_bv 64 (smsz n)) :: vm_maps (m_vmmaps mm)). right. exact He. }
        intros e He. destruct (INC e He) as [Ee|Ho]; [right| left; exact Ho].
        change (vm_maps (m_vmmaps (mg_model (Z_to_bv 64 P) (Z_to_bv 64 (smsz n)) mm)))
          with ((Z_to_bv 64 P, Z_to_bv 64 (smsz n)) :: vm_maps (m_vmmaps mm)). left. exact Ee.
Qed.
End RtcaMallocJ.
