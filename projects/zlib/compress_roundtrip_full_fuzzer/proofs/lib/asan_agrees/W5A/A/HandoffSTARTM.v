(*                    (          s2,        s1): the bridge from TopA_start's main-entry hole (CPS) to       's
   W5D/DrvMainA1.STARTM (main's entry, a machine-state predicate), A5's at_mainA := exists Σ usp ap, STARTM ...
   Over the carried W5A/A/HandoffRT (gzio's A/HandoffRT through        's mover and             's carry rules):
   - [hs_startm_witness]: the real startup state satisfies STARTM (the witness rule for A5's precondition);
   - [hs_hole_startm]: the hole realizes T as soon as every STARTM machine state, with the startup's ASan accounting
     ASTA relating it to its configuration, realizes T.  It is HandoffRT.hs_hole_rt with START unpacked: START is
     STARTM's conjuncts plus ASTA at the entry state, so no conjunct is added or dropped.
   The implM -> realizes step (from rmain_stmtA to that hypothesis) is       's adequacy (          s2). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run Fs StackLayout.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim Canon Stdio.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_iodefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_xdefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.PropExec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.SpinAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.AxSymExec3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.AxSymExec3Sound.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanCore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlan.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanSound.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanInit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.HandoffKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.HandoffImage.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.HandoffA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_init.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_init_mem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.HandoffRT.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP.
Open Scope Z_scope.
(* kitfix4 alias stage: Module DM1 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1 expanded *)

Local Instance hsm_fx : PropExec.FPState := PropExec.fx0.

(*                     (lps         ): the 7706 launch and CALL B, as HandoffRT (Section over ph sp brk0 mbase inp draw
   with Hsp Hva Hve VLAUNCH LOK; cwd, Hcwd, Hchan); START ... cwd gives STARTM and ASTA at PMfd by D_defs.ASTA_PMc_PM.
   NEW (   ) [hs_hole_startm_run]: the hole over the run's list asegs ++ vt from main's STARTM form at every config c'
   with the run's ROM, its premises read at the image-ROM twin (AsmTopRtJ.main_realizes_run_atJ's form). *)
Section StartM.
Variables (A : atable) (nx0 : nat) (LIMIT : Z) (fs : Fs).
Variables (ph : PhdrInfo) (sp brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw).
Local Notation argv := (in_argv inp).
Local Notation envp := (in_envp inp).
Hypothesis Hsp : valid_sp sp.
Hypothesis Hva : valid_argv argv.
Hypothesis Hve : valid_envp envp.
Hypothesis VLAUNCH : valid_launch inp.
Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase draw) inp.
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment asegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis Hsegtop : img_hi A = SEGTOP_A.
Hypothesis Hshoff : shadow_off A = SHB.
Hypothesis Hlim : LIMIT = VMLIMIT.

#[local] Notation SINV := (SINV0 A ph sp brk0 mbase inp draw).
#[local] Notation argH := (argH0 sp inp draw).

Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok asegs A nx0 LIMIT SINV argH fs E ch R FULL model.
Hypothesis HT : hs_start_ok ch = true.
Hypothesis HTR : hs_rt_ok A ch = true.
Variable cwd : Fs.path.
Hypothesis Hcwd : m_cwd model = cwd.
Hypothesis Hchan : m_channel_reader model = true.

Variable LIB : mem -> Prop.
#[local] Notation Σ0 := (sigma0 A E ch model).
Hypothesis HLIB : LIB (mH FULL model (rtA_allow Σ0)).

(** START is STARTM's conjuncts plus the ASan accounting at the entry state *)
Lemma start_startm : forall c, START RTA OUT_repA ERR_repA XENVA LIB argv fs cwd c ->
  exists (Σ : rts RTA) (usp ap : Z) (ms : machine_state),
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1.STARTM RTA OUT_repA ERR_repA XENVA LIB argv Σ usp ap ms /\ ASTA RTA Σ (PMfd fds0 fs) (eq ms) c.
Proof.
  intros c HS. unfold START in HS.
  destruct HS as (Σ & usp & ap & gp & t0 & t1 & t2 & s0 & s1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5 & s6 & s7
                  & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & HA & Hart & Hinv & Hclx & Hargv & Hstk & Hsig & Husp).
  exists Σ, usp, ap.
  eexists. split; [|exact (ASTA_PMc_PM RTA Σ fds0 fs cwd _ c HA)].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1.STARTM.
  exists gp, t0, t1, t2, s0, s1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, F, fc, m.
  split; [reflexivity|].
  split; [exact Hart|]. split; [exact Hinv|]. split; [exact Hclx|]. split; [exact Hargv|].
  split; [exact Hstk|]. split; [exact Hsig|]. exact Husp.
Qed.

(** the witness: the real startup state is a STARTM state *)
Theorem hs_startm_witness :
  exists (Σ : rts RTA) (usp ap : Z) (ms : machine_state),
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1.STARTM RTA OUT_repA ERR_repA XENVA LIB argv Σ usp ap ms
    /\ ASTA RTA Σ (PMfd fds0 fs) (eq ms) (canon_cfg asegs R a_main FULL model).
Proof.
  apply start_startm.
  eapply hs_start_rt; eassumption.
Qed.

(** the bridge: TopA_start's main-entry hole from STARTM *)
Theorem hs_hole_startm : forall T,
  (forall (Σ : rts RTA) (usp ap : Z) (ms : machine_state) (c : config),
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1.STARTM RTA OUT_repA ERR_repA XENVA LIB argv Σ usp ap ms ->
     ASTA RTA Σ (PMfd fds0 fs) (eq ms) c ->
     realizes asegs c T) ->
  srealizes asegs (APS.cfg_of asegs R a_main FULL model) T.
Proof.
  intros T Hmain.
  eapply hs_hole_rt; try eassumption.
  intros c HS.
  destruct (start_startm c HS) as (Σ & usp & ap & ms & HM & HA).
  exact (Hmain Σ usp ap ms c HM HA).
Qed.

(**      the same bridge over the run's list asegs ++ vt *)
Theorem hs_hole_startm_run : forall (vt : list Segment) T,
  (forall (Σ : rts RTA) (usp ap : Z) (ms : machine_state) (c' : config),
     ms_rom (cfg_ms c') = seg_rom (asegs ++ vt) ->
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1.STARTM RTA OUT_repA ERR_repA XENVA LIB argv Σ usp ap ms ->
     ASTA RTA Σ (PMfd fds0 fs) (eq ms) (with_rom (seg_rom asegs) c') ->
     realizes (asegs ++ vt) c' T) ->
  srealizes (asegs ++ vt) (APS.cfg_of (asegs ++ vt) R a_main FULL model) T.
Proof.
  intros vt T Hmain.
  eapply hs_hole_rt_run; try eassumption.
  intros c' Hrom HS.
  destruct (start_startm _ HS) as (Σ & usp & ap & ms & HM & HA).
  exact (Hmain Σ usp ap ms c' Hrom HM HA).
Qed.
End StartM.
