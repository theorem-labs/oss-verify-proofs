(** * W5D.MallocJch (            ,           ;           s2, the malloc trace gap): the chain-form MALLC.  NEW.
    - [mallc_rtbld_ch]:       's W5D/MallocCoreJch.malloc_coreJch (malloc_coreJ with unwind_ch m ra s0 sp for
      unwind_ok ra s0 sp) at RTB_LD L: MallocJA.mallc_rtbld's proof without its one conversion unwind_ok_ch, since
      rtbLD_mallocV already takes unwind_ch;
    - [mallc_RTBA_ch]: MallocJRtba.mallc_RTBA's instance at RtbArA r4's RTBA (layout pinned to LAY) over it.
    Cut by                     +                  from MallocJA cf21d965 / MallocJRtba b6b30cb1. *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_fsbmiss.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_malloc.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_mallocJcore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_rec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_carry.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_MRSgrant.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocCoreJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtPairSim RtPairA RtPairMem.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAProgFree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module RNRa := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa expanded *)
(* kitfix4 alias stage: Module RPF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAProgFree expanded *)
(* kitfix4 alias stage: Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad expanded *)
Local Notation asegs := RtImageA.rta_psegs.
Local Notation mem := (word -> option byte).
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocJRtba.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocCoreJch.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_placeP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstSP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstSPA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocJPlace.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Stdio.
Import ListNotations.
Open Scope Z_scope.


Section WrapCh.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Hypothesis MV : malloc_contractVP.
Variable L : layoutA -> Prop.
(** the ceiling link (see the header) *)
Hypothesis LC : forall l, L l -> l_ACEIL l <= alloc_ceiling.
Hypothesis KB : artm_kbl.

Theorem mallc_rtbld_ch : malloc_coreJch nstep_ok nexit mem_node MRSp (RTB_LD L) Prog.ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k.
Proof.
  intros [S g] ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st n lo
    Hn Ha0 Htp Hlen Hcr HART MI CALL UW c HG.
  set (mo0 := cfg_model c).
  pose proof HG as (_ & _ & (ARTM0 & _) & _).
  pose proof HART as (HB & HL & HD).
  pose proof (LC _ HL) as HCe. cbn [fst] in HCe.
  pose proof alloc_ceiling_lt_2p47 as C47.
  eapply J_path.
  - eapply cps_conseq.
    + exact (rtbLD_mallocVP MV L S g (vm_grow mo0) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
               s9 s10 s11 t3 t4 t5 t6 F fc m n lo (vm_grow_from_stable mo0) (vm_grow_from_mat mo0)
               ltac:(rewrite MALLOC_NMAX_val; lia) Ha0 Htp Hlen Hcr HART MI CALL UW).
    + intros c1 <-. destruct HG as (G1 & G2 & (G3 & _) & G4).
      split; [exact G1|]. split; [exact G2|]. split; [split; [exact G3| exact (mj_vg_refl mo0)]| exact G4].
    + intros c1 H1. exact H1.
  - intros mm _. apply mj_silent. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAProgFree.mtree_malloc_k n st).
  - intros c' mm (S' & p & HAS & Hlive & EL & Hcr' & Hp0 & Hpm & Hpn & TL) HM.
    pose proof HAS as ((AW & MIv & _) & PM & (ARTM' & VG) & HZ).
    destruct (rtb_lay_fields S S' g EL) as (EF & ES & EV).
    (* r6: the end state's sec_wf, for RT_mallocJcore's SH1 step *)
    assert (HSW' : sec_wf S').
    { destruct PM as (m'' & _ & ((AB & _) & _) & _). pose proof (ART_wf S' m'' (proj1 AB)) as (_ & _ & _ & X & _). exact X. }
    (* the leaf: the ghost at (S', g) and the slot's post *)
    assert (QC : exists (Σ' : rts (RTB_LD L)) (ms' : machine_state),
                   GH (RTB_LD L) Σ' ms' c'
                   /\ (exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) fc m' ms'
                        /\ rt_after (RTB_LD L) Σ' (bv_unsigned sp) lo m m'
                        /\ rt_pres (rt_live (RTB_LD L) (S, g)) (rt_frames (RTB_LD L) (S, g)) (bv_unsigned sp) m m'
                        /\ wr_at asegs m' p n /\ acc asegs m' p n
                        /\ rt_live (RTB_LD L) Σ' = (p, n) :: rt_live (RTB_LD L) (S, g)
                        /\ rt_frames (RTB_LD L) Σ' = rt_frames (RTB_LD L) (S, g)
                        /\ rt_sp0 (RTB_LD L) Σ' = rt_sp0 (RTB_LD L) (S, g) /\ rt_vsh (RTB_LD L) Σ' = rt_vsh (RTB_LD L) (S, g)
                        /\ rt_credit (RTB_LD L) Σ' = rt_credit (RTB_LD L) (S, g) - mcost n
                        /\ 0 < p /\ p mod 16 = 0 /\ p + n < USTACK_TOP /\ Prog.ps_so st = Prog.ps_so st)).
    { exists (S', g), (restrict (HID (rt_allow (RTB_LD L) (S', g)) (cfg_model c')) (cfg_ms c')).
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
End WrapCh.

Section InstCh.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Context {LAY : layoutA}.
Hypothesis KB : artm_kbl.
Theorem mallc_RTBA_ch : malloc_coreJch nstep_ok nexit mem_node MRSp (@RTBA CE__ AR__ LAY) Prog.ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k.
Proof.
  exact (mallc_rtbld_ch mallocVP_closed
           (fun l => l = LAY /\ l_SB LAY = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_rb /\ l_PAB LAY = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_pab /\ l_ACEIL LAY <= alloc_ceiling /\ l_vsh LAY = nil)
           (fun l H => match H with conj E (conj _ (conj _ (conj HA _))) => eq_ind_r (fun x => l_ACEIL x <= alloc_ceiling) HA E end) KB).
Qed.
End InstCh.
