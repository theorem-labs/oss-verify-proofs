(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*             ,                   (           FREE's RTB lift, built on             's RTB_carry; no second bridge).
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
   NEW.  FREE at the product runtime RTB (g-residue's RTB_rec) and at every layout-guarded refinement of it, from the
   A runtime's FREE contract free_contractKA (RT_freeKdef): its post free_postL carries the footprint
   [fsb_run (lay Σ) m m'] (the class-5 box is kept, and the gone set G of the release misses the box) and the layout
   [lay Σ' = lay Σ].  The class-5 state g rides along unchanged:
   - [rtb_carry_k] (            ) carries ART_B to the post;
   - [rtb_pres_k2] is             's rtb_pres_k with the POST's live list (free removes the released chunk), by the
     same proof: the live cases read the new list, the class-5 frame cases read the box keep;
   - [rtb_free_core]: the lift with the post's A state named and [lay S' = lay S] exported;
   - [rtb_free] : free_contract RTB;  [rtbL_free L] : free_contract (RTB_Lf L) for every layout-only guard L;
   - the _ok forms by RT_iface.free_contract_ok_of.
   [RTB_Lf] is the same term as             's RTB_malloc.RTB_L (mkRTS with ART strengthened by L (lay (fst B))); the
   two convert, and       's RTBA closes the same way: exact (rtbL_free FKA (fun l => l_SB l = .. /\ l_PAB l = ..)).
   The A premise FKA : free_contractKA is RT_freeFin.rta_freeK DRAIN FC FCV. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Frame ubsan_halts.Lib.Exec
  Asan.Lib.RzCPS ubsan_halts.Lib.MState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmkeep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_fsbmiss.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_fsbgeo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_fsbrun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_freeKdef.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_carry.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Local Notation mem := (word -> option byte).
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** RTB with a layout-only guard on ART (the same term as RTB_malloc.RTB_L) *)
Definition RTB_Lf (L : layoutA -> Prop) : rt_sig :=
  mkRTS rtsB (fun B m => ART_B B m /\ L (lay (fst B))) (fun B mo => ARTM_A (fst B) mo) live_B frames_B
    (fun B => rtA_allow (fst B)) sp0_B (fun B => rtA_credit (fst B)) (fun B => l_vsh (lay (fst B))).

(** the RTB fields that read the layout and the class-5 state only *)
Lemma rtbf_lay_fields : forall (S S' : rtsA) (g : fsst), lay S' = lay S ->
  frames_B (S', g) = frames_B (S, g) /\ sp0_B (S', g) = sp0_B (S, g)
  /\ l_vsh (lay (fst (S', g))) = l_vsh (lay (fst (S, g))).
Proof.
  intros S S' g EL. unfold frames_B, FSB_B, sp0_B. cbn [fst snd]. rewrite EL. split; [reflexivity|]. split; reflexivity.
Qed.

(**             's rtb_pres_k, with the post's live list *)
Theorem rtb_pres_k2 : forall (S S' : rtsA) (g : fsst) (m m' : mem) (sp : Z),
  ART_B (S, g) m -> fsb_keep (lay S) m m' ->
  rt_pres (live S') (frames S) sp m m' -> rt_pres (live_B (S', g)) (frames_B (S, g)) sp m m'.
Proof.
  intros S S' g m m' sp H KP PR.
  destruct (keep_to_munch (lay S) (artb_layout S g m H) m m' KP) as (W & MU & (A & B & C & D)).
  intros a Ha.
  pose proof (geoB (S, g) m H) as (_ & _ & _ & _ & _ & G5). unfold FSB_B in G5. cbn [fst] in G5.
  unfold live_B in Ha. cbn [fst] in Ha.
  destruct Ha as [Ha|[Ha|[Ha|[Ha|Ha]]]].
  - apply PR. left. exact Ha.
  - apply PR. right. left. exact Ha.
  - apply PR. right. right. left. exact Ha.
  - destruct Ha as (f & k & Hin & Hx). destruct (frames_B_in (S, g) m f k H Hin) as (-> & p & _ & Hp & ->).
    unfold FSB_B in Hx. cbn [fst] in Hx. change (fs_size 5) with 2048 in Hx.
    pose proof (c5_frame_in (l_FSB (lay S)) (Z.of_nat p) ltac:(lia)) as (X1 & X2).
    apply MU. apply (disjoint_outside W (l_FSB (lay S) + 0x509000) 0x100000); [exact C| lia].
  - destruct Ha as (f & k & Hin & Hx). destruct (frames_B_in (S, g) m f k H Hin) as (-> & p & _ & Hp & ->).
    unfold FSB_B in Hx. cbn [fst] in Hx. change (fs_size 5) with (8 * 256) in Hx. rewrite shad_add8 in Hx.
    pose proof (c5_shad_in (l_FSB (lay S)) (Z.of_nat p) G5 ltac:(lia)) as (Y1 & Y2).
    apply MU. apply (disjoint_outside W (shad (l_FSB (lay S)) + 0xa1200) 0x20000); [exact D| lia].
Qed.

Section Lift.
Hypothesis FKA : free_contractKA.

Theorem rtb_free_core : forall (S : rtsA) (g : fsst) PMc
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (p n lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  In (p, n) (live S) -> a0 = Z_to_bv 64 p -> tp = Z_to_bv 64 0x5fa550 ->
  ART_B (S, g) m -> mem_inv asegs m -> call_ok RTA S m sp lo -> unwind_ch m ra s0 sp ->
  cps asegs (ASTA RTA S PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                          t3 t4 t5 t6 F fc e_free m)))
    (fun c => exists (S' : rtsA) (v : word),
       ASTA RTA S' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms
            /\ (ART_B (S', g) m' /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp))
            /\ rt_pres (live_B (S', g)) (frames_B (S, g)) (bv_unsigned sp) m m') c
       /\ live S' = live_remove p (live S) /\ lay S' = lay S /\ credit S' = credit S).
Proof.
  intros S g PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p n lo
    FDO MST Hin Ha0 Htp HB MI CALL UW.
  pose proof HB as (HA & FR & _).
  eapply cps_conseq.
  { exact (FKA S PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p n lo
             (fdfs_vmkeep PMc FDO) MST Hin Ha0 Htp HA MI CALL UW). }
  { intros c Hc. exact Hc. }
  intros c (S' & v & HAS & Hlive & Hfr & _ & _ & Hcr & EL).
  cbn [rt_live rt_frames rt_credit RTA] in Hlive, Hfr, Hcr. unfold rtA_live, rtA_frames, rtA_credit in Hlive, Hfr, Hcr.
  assert (FR' : frames S' = []) by (rewrite Hfr; exact FR).
  exists S', v. split; [|split; [exact Hlive|split; [exact EL|exact Hcr]]].
  unfold ASTA in HAS |- *. eapply AST_conseq; [exact HAS| |intros mo Hmo; exact Hmo].
  intros ms (m' & RET & (HA' & MI' & STK) & PRES & (G & WO & FG & KP)).
  exists m'. split; [exact RET|]. split.
  - split; [exact (rtb_carry_k S S' g m m' G HB HA' FR' EL KP WO (fsb_miss_box _ _ FG))|]. exact (conj MI' STK).
  - exact (rtb_pres_k2 S S' g m m' (bv_unsigned sp) HB KP PRES).
Qed.

Theorem rtb_free : free_contract RTB.
Proof.
  intros [S g] PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p n lo
    FDO MST Hin Ha0 Htp HB MI CALL UW.
  eapply cps_conseq.
  { exact (rtb_free_core S g PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m p n lo FDO MST Hin Ha0 Htp HB MI CALL UW). }
  { intros c Hc. exact Hc. }
  intros c (S' & v & HAS & Hlive & EL & Hcr).
  destruct (rtbf_lay_fields S S' g EL) as (EF & ES & EV).
  exists (S', g), v. split; [|split; [exact Hlive|split; [exact EF|split; [exact ES|split; [exact EV|exact Hcr]]]]].
  unfold ASTA in HAS |- *. eapply AST_conseq; [exact HAS| |intros mo Hmo; exact Hmo].
  intros ms H. exact H.
Qed.

Theorem rtbL_free : forall (L : layoutA -> Prop), free_contract (RTB_Lf L).
Proof.
  intros L [S g] PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p n lo
    FDO MST Hin Ha0 Htp (HB & HL) MI CALL UW.
  eapply cps_conseq.
  { exact (rtb_free_core S g PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m p n lo FDO MST Hin Ha0 Htp HB MI CALL UW). }
  { intros c Hc. exact Hc. }
  intros c (S' & v & HAS & Hlive & EL & Hcr).
  destruct (rtbf_lay_fields S S' g EL) as (EF & ES & EV).
  exists (S', g), v. split; [|split; [exact Hlive|split; [exact EF|split; [exact ES|split; [exact EV|exact Hcr]]]]].
  unfold ASTA in HAS |- *. eapply AST_conseq; [exact HAS| |intros mo Hmo; exact Hmo].
  intros ms (m' & RET & (HB' & MI' & STK) & PRES).
  exists m'. split; [exact RET|]. split; [|exact PRES].
  split; [split; [exact HB'|]|exact (conj MI' STK)].
  cbn [fst] in HL |- *. rewrite EL. exact HL.
Qed.

Corollary rtb_free_ok : free_contract_ok RTB.
Proof. exact (free_contract_ok_of RTB rtb_free). Qed.

Corollary rtbL_free_ok : forall (L : layoutA -> Prop), free_contract_ok (RTB_Lf L).
Proof. intros L. exact (free_contract_ok_of (RTB_Lf L) (rtbL_free L)). Qed.
End Lift.
