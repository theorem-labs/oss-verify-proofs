(** * W5D.FreeJA — the FREEC slot (      's A5InstA: [free_coreJ nstep_ok nexit mem_node MRS RT ps_so a_free_k]) at a
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      layout-guarded RTB with the driver constants, [RTB_LD L] (            ,           ;           "            
      takes FREEC's J step").  NEW.  The MALLC twin is             's              
    By ImplJAProofs.J_path:
    - the machine part is [rtbLD_freeK]: the A side's K contract (RT_freeKdef.free_contractKA) lifted to RTB_LD L, at
      PMc := [vm_keep_star mo0] (the machine's model after the free is a vm_keep run of its entry model): ART_B by
                  's rtb_carry_k, the layout guard by lay S' = lay S, the driver constants by fsb_drv_keep_k over the
      free's fsb_keep;
    - the model's free is silent ([mj_silent] from RtMSpecAProgFree.mtree_free_k);
    - the model path is the Section hypothesis [FMP] (OPEN): from any [mm] with [MRS mm mo0], a_free_k has an
      event-free path to an [mm'] with [MRS mm' mo'].  The model must release, with a_item's release arm, every
      secondary chunk the machine's free unmapped (drain or pass-through), since MRS's sub-map clause reads mm's
      entries against mo''s.              's        note: the release's madvise needs the chunk's shadow inside one of
      mm's maps, which today's MRS does not give; FMP is stated with what the J context supplies and closes once MRS
      carries that clause.
    The ceiling link (MallocJA's LC) is not needed: a_free_k grants nothing. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA Arr Mem Cells Frame Exec RzCPS MState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes Decode Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_fs_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmkeep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_fsbmiss.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_fsbrun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_freeKdef.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_freeKdefP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_rec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_carry.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_free.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstSP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocCoreJ.
(* r2 (                   ): no MallocJA import; fa_silent below is mj_silent's text *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtPairSim RtPairA RtPairMem.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAProgFree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module RPF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAProgFree expanded *)
(* kitfix4 alias stage: Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad expanded *)
Local Notation asegs := RtImageA.rta_psegs.
Local Notation mem := (word -> option byte).
Local Notation St := Prog.PState.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** ** 1. the machine's model across the free: a vm_keep run of its entry model *)

Inductive vm_keep_star (mo0 : Model) : Model -> Prop :=
| vks_refl : vm_keep_star mo0 mo0
| vks_step : forall mo mo', vm_keep_star mo0 mo -> vm_keep mo mo' -> vm_keep_star mo0 mo'.

Lemma vks_stable : forall mo0, vmkeep_stable (vm_keep_star mo0).
Proof. intros mo0 mo mo' K H. exact (vks_step mo0 mo mo' H K). Qed.

(** a materialization is a vm_keep step: the maps, the ledgers that charge them, and the frame are untouched *)
Lemma vm_keep_sbm : forall mo mo', same_but_materialized mo mo' -> vm_keep mo mo'.
Proof.
  intros mo mo' Hs. unfold same_but_materialized in Hs. rewrite Hs.
  split; [repeat split; reflexivity|]. split.
  - intros e _ _. apply Z.le_refl.
  - intros e He Hn. exfalso. exact (Hn He).
Qed.

Lemma vks_mat : forall mo0, mat_stable (vm_keep_star mo0).
Proof. intros mo0 mo mo' Hs H. exact (vks_step mo0 mo mo' H (vm_keep_sbm mo mo' Hs)). Qed.

(** ** 2. the machine part: free's K contract at RTB_LD L *)

Section FLift.
Hypothesis FKA : free_contractKA.

Theorem rtbLD_freeK : forall (L : layoutA -> Prop) (S : rtsA) (g : fsst) PMc
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (p n lo : Z),
  vmkeep_stable PMc -> mat_stable PMc ->
  In (p, n) (live S) -> a0 = Z_to_bv 64 p -> tp = Z_to_bv 64 0x5fa550 ->
  ART (RTB_LD L) (S, g) m -> mem_inv asegs m -> call_ok RTA S m sp lo -> unwind_ch m ra s0 sp ->
  cps asegs (ASTA (RTB_LD L) (S, g) PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                                                     s8 s9 s10 s11 t3 t4 t5 t6 F fc e_free m)))
    (fun c => exists (S' : rtsA) (v : word),
       ASTA (RTB_LD L) (S', g) PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms
            /\ rt_after_f (RTB_LD L) (S', g) (bv_unsigned sp) lo m m'
            /\ rt_pres (live_B (S', g)) (frames_B (S, g)) (bv_unsigned sp) m m') c
       /\ live S' = live_remove p (live S) /\ lay S' = lay S /\ credit S' = credit S).
Proof.
  intros L S g PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p n lo
    VKS MST Hin Ha0 Htp (HB & HL & HD) MI CALL UW.
  pose proof HB as (HA & FR & _).
  eapply cps_conseq.
  { exact (FKA S PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p n lo
             VKS MST Hin Ha0 Htp HA MI CALL UW). }
  { intros c Hc. exact Hc. }
  intros c (S' & v & HAS & Hlive & Hfr & _ & _ & Hcr & EL).
  cbn [rt_live rt_frames rt_credit RTA] in Hlive, Hfr, Hcr. unfold rtA_live, rtA_frames, rtA_credit in Hlive, Hfr, Hcr.
  assert (FR' : frames S' = []) by (rewrite Hfr; exact FR).
  exists S', v. split; [|split; [exact Hlive|split; [exact EL|exact Hcr]]].
  unfold ASTA in HAS |- *. eapply AST_conseq; [exact HAS| |intros mo Hmo; exact Hmo].
  intros ms (m' & RET & (HA' & MI' & STK) & PRES & (G & WO & FG & KP)).
  exists m'. split; [exact RET|]. split.
  - split; [|exact (conj MI' STK)].
    split; [exact (rtb_carry_k S S' g m m' G HB HA' FR' EL KP WO (fsb_miss_box _ _ FG))|].
    split; [cbn [fst] in HL |- *; rewrite EL; exact HL| exact (fsb_drv_keep_k (lay S) m m' KP HD)].
  - exact (rtb_pres_k2 S S' g m m' (bv_unsigned sp) HB KP PRES).
Qed.
End FLift.

(** the same lift over the P contract: the post also keeps the runtime-map inclusion *)
Section FLiftP.
Hypothesis FKAP : free_contractKAP.

Theorem rtbLD_freeKP : forall (L : layoutA -> Prop) (S : rtsA) (g : fsst) PMc
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (p n lo : Z),
  vmkeep_stable PMc -> mat_stable PMc ->
  In (p, n) (live S) -> a0 = Z_to_bv 64 p -> tp = Z_to_bv 64 0x5fa550 ->
  ART (RTB_LD L) (S, g) m -> mem_inv asegs m -> call_ok RTA S m sp lo -> unwind_ch m ra s0 sp ->
  cps asegs (ASTA (RTB_LD L) (S, g) PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                                                     s8 s9 s10 s11 t3 t4 t5 t6 F fc e_free m)))
    (fun c => exists (S' : rtsA) (v : word),
       ASTA (RTB_LD L) (S', g) PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms
            /\ rt_after_f (RTB_LD L) (S', g) (bv_unsigned sp) lo m m'
            /\ rt_pres (live_B (S', g)) (frames_B (S, g)) (bv_unsigned sp) m m') c
       /\ live S' = live_remove p (live S) /\ lay S' = lay S /\ credit S' = credit S
       /\ incl (rt_maps S') (rt_maps S)).
Proof using FKAP.
  intros L S g PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p n lo
    VKS MST Hin Ha0 Htp (HB & HL & HD) MI CALL UW.
  pose proof HB as (HA & FR & _).
  eapply cps_conseq.
  { exact (FKAP S PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p n lo
             VKS MST Hin Ha0 Htp HA MI CALL UW). }
  { intros c Hc. exact Hc. }
  intros c (S' & v & HAS & Hlive & Hfr & _ & _ & Hcr & EL & INC).
  cbn [rt_live rt_frames rt_credit RTA] in Hlive, Hfr, Hcr. unfold rtA_live, rtA_frames, rtA_credit in Hlive, Hfr, Hcr.
  assert (FR' : frames S' = []) by (rewrite Hfr; exact FR).
  exists S', v. split; [|split; [exact Hlive|split; [exact EL|split; [exact Hcr| exact INC]]]].
  unfold ASTA in HAS |- *. eapply AST_conseq; [exact HAS| |intros mo Hmo; exact Hmo].
  intros ms (m' & RET & (HA' & MI' & STK) & PRES & (G & WO & FG & KP)).
  exists m'. split; [exact RET|]. split.
  - split; [|exact (conj MI' STK)].
    split; [exact (rtb_carry_k S S' g m m' G HB HA' FR' EL KP WO (fsb_miss_box _ _ FG))|].
    split; [cbn [fst] in HL |- *; rewrite EL; exact HL| exact (fsb_drv_keep_k (lay S) m m' KP HD)].
  - exact (rtb_pres_k2 S S' g m m' (bv_unsigned sp) HB KP PRES).
Qed.
End FLiftP.

(** a tree of memory requests is silent at every model (MallocJA's mj_silent, the same text) *)
Lemma fa_silent : forall {R} (t : itree node R) mo, memtree t -> silent_tree nstep_ok mem_node t mo.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo H; cbn [memtree silent_tree] in *.
  - exact I.
  - destruct H as [Hn Hk]. split; [exact Hn|]. intros rsp mo' evs _. exact (IH rsp mo' (Hk rsp)).
  - intros bs. exact (IH bs mo (H bs)).
Qed.

(** ** 3. the slot *)

Section Wrap.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Hypothesis FKAP : free_contractKAP.
Variable L : layoutA -> Prop.

(** the model path (OPEN; see the header) *)
Hypothesis FMP : forall (S S' : rtsA) (mo0 mo' mm : Model) (st : St) (a : Z),
  L (lay S) -> MRSp mm mo0 -> ARTM_A S mo0 -> ARTM_A S' mo' -> lay S' = lay S -> vm_keep_star mo0 mo' -> rt_wf S ->
  rt_wf S' -> incl (rt_maps S') (rt_maps S) ->
  exists mm', tpath nstep_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_free_k a st) mm [] (Ok (tt, st)) mm' /\ MRSp mm' mo'.

Theorem freec_rtbld : free_coreJ nstep_ok nexit mem_node MRSp (RTB_LD L) Prog.ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_free_k.
Proof.
  intros [S g] ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st a n lo
    Hin Ha0 Htp HART MI CALL UW c HG.
  set (mo0 := cfg_model c).
  pose proof HG as (_ & _ & (ARTM0 & _) & _).
  pose proof HART as (HB & HL & HD).
  pose proof HB as (HA & _).
  pose proof (ART_wf S m HA) as W0.
  eapply J_path.
  - eapply cps_conseq.
    + exact (rtbLD_freeKP FKAP L S g (vm_keep_star mo0) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
               s9 s10 s11 t3 t4 t5 t6 F fc m a n lo (vks_stable mo0) (vks_mat mo0)
               Hin Ha0 Htp HART MI CALL (unwind_ok_ch m ra s0 sp UW)).
    + intros c1 <-. destruct HG as (G1 & G2 & (G3 & _) & G4).
      split; [exact G1|]. split; [exact G2|]. split; [split; [exact G3| exact (vks_refl mo0)]| exact G4].
    + intros c1 H1. exact H1.
  - intros mm _. apply fa_silent. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAProgFree.mtree_free_k a st).
  - intros c' mm (S' & v & HAS & Hlive & EL & Hcr & INC) HM.
    pose proof HAS as ((AW & MIv & _) & PM & (ARTM' & VK) & HZ).
    destruct (rtbf_lay_fields S S' g EL) as (EF & ES & EV).
    pose proof PM as (m'0 & _ & ((HB' & _ & _) & _ & _) & _).
    pose proof HB' as (HA'0 & _).
    pose proof (ART_wf S' m'0 HA'0) as W1.
    destruct (FMP S S' mo0 (cfg_model c') mm st a HL HM ARTM0 ARTM' EL VK W0 W1 INC) as (mm' & HP & HM').
    exists tt, st, mm'. split; [exact HP|]. split; [exact HM'|].
    exists (S', g), (restrict (HID (rt_allow (RTB_LD L) (S', g)) (cfg_model c')) (cfg_ms c')).
    split.
    + destruct HAS as (A1 & _ & _ & A4). split; [exact A1|]. split; [reflexivity|]. split; [split; [exact ARTM'| exact I]| exact A4].
    + destruct PM as (m' & RET & AFT & PRES). exists v, m'.
      split; [exact RET|]. split; [exact AFT|]. split; [exact PRES|].
      split; [exact Hlive|]. split; [exact EF|]. split; [exact ES|]. split; [exact EV|]. split; [exact Hcr| reflexivity].
Qed.
End Wrap.
