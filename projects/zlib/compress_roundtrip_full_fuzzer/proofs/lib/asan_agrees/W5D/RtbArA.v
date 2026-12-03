(** * W5D.RtbArA — A5 (      ,           ): RTB at an AsanRes instance, [RTBA].  NEW.
    Under            the ASan model's allocator acts (raw_mallocA / raw_freeA) read the runtime's two reservations
    through {AR__ : AsanRes}; AsmTopRtJ's Section (r7) sits at one AR, so MALLJ / FREEJ there say "the machine's
    malloc / free refine the model's at AR".  That holds only when the runtime's layout HAS those reservations: the
    record below is g-residue's RTB with ART strengthened by the LAYOUT LINK
      l_SB (lay (fst B)) = a_rb  /\  l_PAB (lay (fst B)) = a_pab,
    every other field RTB's (so ARTM / GH / sigma0_ok at RTBA are RTB's, by conversion).
    - [art_rtba_rtb]: ART at RTBA gives ART at RTB (RTB's laws apply as they are);
    - [rtba_of_rtb]: ART at RTB plus the link at a state gives ART at RTBA;
    - [startm_rtba]: at main, with        's class-5 fact, STARTM at RTA gives STARTM at RTBA at A5's instance
      AR_main (a_rb := l_SB (lay Σ), a_pab := l_PAB (lay Σ)), the link holding by reflexivity.
    The runtime never moves its layout (rtb_carry's [lay S' = lay S]), so the link is kept along every step.
    r3 (             ,             's        MALLC finding,           s3): the link gains the CEILING fact
      l_ACEIL (lay (fst B)) <= alloc_ceiling
    (the Section takes {CE__ : Ceiling}), so the model's mmap decoder (dec_mmap: a + len <= alloc_ceiling) accepts every
    grant the runtime's layout allows.  Witness: [aceil_of_asta] below derives it at main from ARTM's init_sp equation
    and the top's alloc_top <= alloc_ceiling, which        's start-up proves as an EQUALITY at the ceiling A5 picks.
    r4 (           g-residue's layout pin,       's form): the WHOLE layout is pinned to one run constant LAY (a
    Section Variable), `lay (fst B) = LAY`, and the layout facts are stated about LAY; plus `l_vsh LAY = []` (so
    l_ceil LAY = USTACK_TOP).  A5MainA picks LAY := lay Σ at main (witness eq_refl, and [startm_vsh]: STARTM's
    sigma0_ok has rt_vsh = []).  The layout never moves (rtb_carry), so every pin holds along the run.  Then ART at two
    states pins both states' cells against the same layout (g-residue's KS / KC / K5). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS Ceiling.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_fs_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_rec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbStartA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.InvMainGlueA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.BackingAlgebra.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.NodesA_madv.
Import ListNotations.
Open Scope Z_scope.
(* kitfix4 alias stage: Module DMH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1 expanded *)
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module IMG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.InvMainGlueA expanded *) Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section RTBA.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
(** r4: the run's layout (implicit, so the lemmas below infer it from an ART RTBA premise) *)
Context {LAY : layoutA}.

(** the layout link: the runtime's layout IS the run's (r4); its two reservations are the model's; r3: its allocation
    top is within the model's ceiling; r4: no real-stack frame is poisoned *)
Definition lay_link (B : rtsB) : Prop :=
  lay (fst B) = LAY /\ l_SB LAY = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_rb /\ l_PAB LAY = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_pab /\ l_ACEIL LAY <= alloc_ceiling /\ l_vsh LAY = [].

(** r2 (          s1, AF_DRV route (a)): ART also carries the driver's constant cells.  Four of them (the GOT
    entries for stderr / SSP / LLVMFuzzerInitialize, and the stderr variable) sit in WRITABLE segments, outside
    CLIENT_STATIC and RT_STATIC, so no contract's rt_pres keeps them; each contract's discharge at RTBA shows they are
    unchanged (its frame line), and the start-up shows they hold at main (       's witness). *)
Definition ART_BA (B : rtsB) (m : mem) : Prop := ART_B B m /\ lay_link B /\ drv_consts m.

Definition RTBA : rt_sig :=
  mkRTS rtsB ART_BA (fun B mo => ARTM_A (fst B) mo) live_B frames_B (fun B => rtA_allow (fst B)) sp0_B
    (fun B => rtA_credit (fst B)) (fun B => l_vsh (lay (fst B))).

Lemma art_rtba_rtb : forall (B : rtsB) (m : mem), ART RTBA B m -> ART RTB B m.
Proof. intros B m [H _]. exact H. Qed.

Lemma rtba_link : forall (B : rtsB) (m : mem), ART RTBA B m -> lay_link B.
Proof. intros B m (_ & H & _). exact H. Qed.

(** r2: the HTOP slot AF_DRV at RTBA *)
Lemma rtba_drv : forall (B : rtsB) (m : mem), ART RTBA B m -> drv_consts m.
Proof. intros B m (_ & _ & D). exact D. Qed.

Lemma rtba_of_rtb : forall (B : rtsB) (m : mem), ART RTB B m -> lay_link B -> drv_consts m -> ART RTBA B m.
Proof. intros B m H L D. exact (conj H (conj L D)). Qed.

(** the link is a fact about the layout alone *)
Lemma lay_link_lay : forall (B B' : rtsB), lay (fst B') = lay (fst B) -> lay_link B -> lay_link B'.
Proof. intros B B' E (H1 & H2). unfold lay_link. rewrite E. exact (conj H1 H2). Qed.

(** r3: the ceiling fact, read off the link *)
Lemma rtba_aceil : forall (B : rtsB) (m : mem), ART RTBA B m -> l_ACEIL (lay (fst B)) <= alloc_ceiling.
Proof. intros B m (_ & (E & _ & _ & H & _) & _). rewrite E. exact H. Qed.

(** r4: the layout, read off the link *)
Lemma rtba_lay : forall (B : rtsB) (m : mem), ART RTBA B m -> lay (fst B) = LAY.
Proof. intros B m (_ & (E & _) & _). exact E. Qed.

Lemma gh_rtba : forall (B : rtsB) (ms : machine_state) (c : config), GH RTB B ms c -> GH RTBA B ms c.
Proof. intros B ms c H. exact H. Qed.

(**         's art_unpin at RTBA (R3; written in         's STATE r1-0755, placed by         ; A twin of           
    0142174d): the runtime's model part ARTM_A reads the VM maps and the lazy list only, so a descriptor's stat unpin
    keeps it (X_open.open_ok's AU) *)
Lemma art_unpin_RTBA : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_iface.art_unpin RTBA.
Proof.
  intros B mo n H. change (ARTM_A (fst B) (with_fd_unpinned n mo)). change (ARTM_A (fst B) mo) in H.
  assert (VS : vm_same mo (with_fd_unpinned n mo)) by (unfold vm_same; repeat split; reflexivity).
  pose proof (eager_used_vm_same mo _ VS) as EU. destruct VS as (E1 & E2 & _ & _).
  unfold ARTM_A, artm_sys, lazy_in_maps_A, confined0, shadow_lazy, maps_zbound,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.NodesA_madv.noaccess_pos,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.BackingAlgebra.model_ivs_wf in *.
  rewrite EU, E1, E2. exact H.
Qed.
End RTBA.

(** main's STARTM carries the layout invariant (ART_A's rt_wf) *)
Lemma startm_layout : forall OUT ERR XENV LIB (argv : list (list byte)) (Σ : rtsA) (usp ap : Z) (ms : machine_state),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1.STARTM RTA OUT ERR XENV LIB argv Σ usp ap ms -> layout_ok (lay Σ).
Proof.
  intros OUT ERR XENV LIB argv Σ usp ap ms HS.
  destruct HS as (gp & t0 & t1 & t2 & s0 & s1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5 & s6 & s7
                  & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & _ & HART & _).
  destruct HART as (WF & _). destruct WF as (LO & _). exact LO.
Qed.

(** r3: the WITNESS of the ceiling fact at main.  ASTA's ARTM_A has vm_init_sp = l_sp0 (lay Σ) (artm_sys), lps's
    alloc_top is vm_init_sp - stack_max_size and l_ACEIL is l_sp0 - STACK_WIN, both 8 MiB, so l_ACEIL (lay Σ) IS the
    model's alloc_top; the top's alloc_top <= alloc_ceiling (an equality from        's start-up) then gives it. *)
Lemma aceil_of_asta : forall {CE : Ceiling} (Σ : rtsA) (PMc : Model -> Prop) (Pm : machine_state -> Prop) (c : config),
  ASTA RTA Σ PMc Pm c -> alloc_top (m_vmmaps (cfg_model c)) <= alloc_ceiling -> l_ACEIL (lay Σ) <= alloc_ceiling.
Proof.
  intros CE Σ PMc Pm c (_ & _ & (HM & _) & _) Ht.
  destruct HM as (_ & _ & _ & _ & (_ & _ & _ & Hsp & _)).
  unfold alloc_top, stack_max_size in Ht. unfold l_ACEIL, STACK_WIN. lia.
Qed.

(** r4: the WITNESS of `l_vsh LAY = []` at main: STARTM's sigma0_ok ends with rt_vsh = [] (D_defs l.124), and RTA's
    rt_vsh is l_vsh (lay Σ) *)
Lemma startm_vsh : forall OUT ERR XENV LIB (argv : list (list byte)) (Σ : rtsA) (usp ap : Z) (ms : machine_state),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1.STARTM RTA OUT ERR XENV LIB argv Σ usp ap ms -> l_vsh (lay Σ) = [].
Proof.
  intros OUT ERR XENV LIB argv Σ usp ap ms HS.
  destruct HS as (gp & t0 & t1 & t2 & s0 & s1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5 & s6 & s7
                  & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & _ & _ & _ & _ & _ & _ & HSIG & _).
  destruct HSIG as (_ & _ & _ & _ & _ & HV). exact HV.
Qed.

(** main at RTA (with the class-5 fact and, r2, the driver's constant cells; r3, the ceiling fact) is main at RTBA at
    A5's instance; r4: at the run's layout LAY := lay Σ *)
Theorem startm_rtba : forall {CE : Ceiling} OUT ERR XENV LIB (argv : list (list byte)) (Σ : rtsA) (usp ap : Z)
    (ms : machine_state) (HL : layout_ok (lay Σ)),
  l_ACEIL (lay Σ) <= alloc_ceiling ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1.STARTM RTA OUT ERR XENV LIB argv Σ usp ap ms -> C5_at Σ ms -> drv_consts (ms_mem ms) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1.STARTM (@RTBA CE (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.InvMainGlueA.AR_main Σ HL) (lay Σ)) OUT ERR XENV LIB argv (Σ, fs0_init 5) usp ap ms.
Proof.
  intros CE OUT ERR XENV LIB argv Σ usp ap ms HL HAC HS HC HDRV.
  pose proof (startm_vsh OUT ERR XENV LIB argv Σ usp ap ms HS) as HV.
  pose proof (startm_rtb OUT ERR XENV LIB argv Σ usp ap ms HS HC) as HB.
  destruct HB as (gp & t0 & t1 & t2 & s0 & s1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5 & s6 & s7
                  & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & Ems & HART & REST).
  assert (HD : drv_consts m) by (rewrite Ems in HDRV; exact HDRV).
  exists gp, t0, t1, t2, s0, s1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, F, fc, m.
  split; [exact Ems|]. split; [| exact REST].
  exact (conj HART (conj (conj eq_refl (conj eq_refl (conj eq_refl (conj HAC HV)))) HD)).
Qed.
