(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtWireHarnB
    The harness law [HFZ] of ZL2W/RtWireTop, PROVED at any count-aware kit (ZL2W/RtHeapInst2.rt_heap_kit2), at zlib
    1.4 (inflate_state's size 7176):
    - section 1, the run's heap laws at the kit, the outer blocks [O] beside the run's: [HMk_rt2] / [HFk_rt2] /
      [HP_rt2] with the kit's count premise threaded ([HMk_rt2]: the run's live blocks plus O fewer than NLIVE), and
      (lps #2049) malloc and free keep the working directory as RtMFoSF's [HMk] / [HFk] ask; the descriptor and stat
      pin laws [HFDm_rt2g] / [HPIN_rt2] / [HSTP_rt2] / [HUNP_rt2] at a frame that has them;
    - section 2, [HFZ_rt]: the round trip's harness at the reference payloads ([RtWireHarn.FOKr]), both modes, at
      RtWireModel's frame [HI] (the stat pins well formed, the files, lps's starting descriptor table): the memory mode
      by ZL2W/RtMFoSF.rt_fuzz_one_mem_fo (the table rides beside the heap), the file mode by
      RtMFoSF.rt_fuzz_one_file_fo_bytes at that table (two free descriptors, [FD2_fds0]), each with the junk relation
      discharged (ZL2/Z2JunkRI) and the budgets from RtWireHarn's plan bounds. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Fs Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState
  ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad ubsan_halts.Spec.MSafe ubsan_halts.Spec.KInv ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.MSafeFORt Core.ZL2.RtLoop
  Core.ZL2.RtGlueIface NoAsan.ZL2.RtMSpec Core.ZL2.RtHeapKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtHeapInst2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2W.RtMFoC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2W.RtMFoSF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2W.RtWireModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2W.RtWireHarn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtHeapFO.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2.Z2JunkRI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2.RtMNodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtCuSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Driver_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
Import ListNotations.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(** * 1. The run's heap laws at the count-aware kit *)
Section Laws2.
Context {CE__ : Ceiling}.
Variable BUD NLIVE : Z.
Variable K : rt_heap_kit2 BUD NLIVE.
Variable O : list (bptr * Z).

Definition unpick (X : list (gptr * Z)) : list (bptr * Z) := map (fun pn => (fst (fst pn), snd pn)) X.

Lemma hsum_unpick : forall X, NoAsan.ZL2W.RtMFoC.hsum X = hsumB (unpick X).
Proof.
  intros X. unfold NoAsan.ZL2W.RtMFoC.hsum, hsumB, unpick.
  induction X as [|[[b a] n] X IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma hsumB_app2 : forall A B, hsumB (A ++ B) = hsumB A + hsumB B.
Proof. intros A B. unfold hsumB. induction A as [|[b n] A IH]; cbn; lia. Qed.

(** the frame [G] with the descriptors, the files and (lps #2049) the working directory fixed *)
Definition Gf2 (G : PState -> Model -> Prop) (fds : list (word * FdEntry)) (F : Fs.Fs) (c : list byte)
  : PState -> Model -> Prop :=
  fun s mo => G s mo /\ m_fds mo = fds /\ m_fs mo = F /\ m_cwd mo = c.

Lemma Gf2_ok : forall G fds F c, frame_ok G -> frame_ok (Gf2 G fds F c).
Proof.
  intros G fds F c HG s s' mo mo' Hfa Hso Hvm (Hg & E1 & E2 & E3).
  pose proof Hvm as (Hfd & Hfs & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hcw & _).
  split; [exact (HG s s' mo mo' Hfa Hso Hvm Hg)|]. rewrite Hfd, Hfs, Hcw. split; [assumption| split; assumption].
Qed.

Definition Hrt2 (G : PState -> Model -> Prop) (X : list (gptr * Z)) : assn PState :=
  hk2_H BUD NLIVE K (unpick X ++ O) G.

Lemma mpick_fo2 : forall n (P : @assn PState) (Q : list Z -> @assn PState),
  0 <= n -> (forall bs s mo, P s mo -> length bs = Z.to_nat n -> Q bs s mo) -> mspec_fo P (Monad.mpick n) Q.
Proof.
  intros n P Q Hn HQ s mo HP. unfold Monad.mpick. cbn. intros bs. apply HQ; [exact HP|]. apply fit_length.
Qed.

Theorem HMk_rt2 : forall G, frame_ok G -> forall X n fds F c, 1 <= n -> NoAsan.ZL2W.RtMFoC.hsum X + n <= BUD - hsumB O
  ->
  Z.of_nat (length X) < NLIVE - Z.of_nat (length O) ->
  mspec_fo (fun s mo => Hrt2 G X s mo /\ m_fds mo = fds /\ m_fs mo = F /\ m_cwd mo = c) (g_malloc_s n)
    (fun r s mo => exists p, r = Some p /\ Hrt2 G ((p, n) :: X) s mo /\ m_fds mo = fds /\ m_fs mo = F
                             /\ m_cwd mo = c).
Proof.
  intros G HG X n fds F c Hn Hb Hc. unfold g_malloc_s.
  assert (Hb' : hsumB (unpick X ++ O) + n <= BUD) by (rewrite hsumB_app2, <- hsum_unpick; lia).
  assert (Hc' : Z.of_nat (length (unpick X ++ O)) < NLIVE) by (unfold unpick; rewrite length_app, length_map, Nat2Z.inj_add; apply Z.lt_add_lt_sub_r; exact Hc).
  eapply mspec_fo_bind.
  - eapply mspec_fo_conseq.
    + apply RtHeapFO.mspec_fo_of_mspec.
      exact (hk2_malloc BUD NLIVE K (unpick X ++ O) (Gf2 G fds F c) n (Gf2_ok G fds F c HG) Hn Hb' Hc').
    + intros s mo (HH & E1 & E2 & E3).
      exact (hk2_reG BUD NLIVE K _ _ _ s mo HH (conj (hk2_G BUD NLIVE K _ _ s mo HH) (conj E1 (conj E2 E3)))).
    + intros r s mo H. exact H.
  - intros r. cbv beta.
    destruct r as [b|].
    + eapply mspec_fo_bind.
      * apply (mpick_fo2 1 _ (fun bs s mo => exists p, Some b = Some p
                                 /\ hk2_H BUD NLIVE K ((p, n) :: unpick X ++ O) (Gf2 G fds F c) s mo)).
        { lia. }
        intros bs s mo H _. exact H.
      * intros bs. apply mspec_fo_ret. intros s mo (p & Ep & HH). injection Ep as <-.
        exists (b, hd 0 bs). split; [reflexivity|].
        pose proof (hk2_G BUD NLIVE K _ _ s mo HH) as (Hg & E1 & E2 & E3).
        split; [exact (hk2_reG BUD NLIVE K _ _ G s mo HH Hg)|]. split; [assumption| split; assumption].
    + apply mspec_fo_ret. intros s mo (p & Ep & _). discriminate Ep.
Qed.

Theorem HFk_rt2 : forall G, frame_ok G -> forall X p n fds F c,
  mspec_fo (fun s mo => Hrt2 G ((p, n) :: X) s mo /\ m_fds mo = fds /\ m_fs mo = F /\ m_cwd mo = c) (g_free_s p)
    (fun _ s mo => Hrt2 G X s mo /\ m_fds mo = fds /\ m_fs mo = F /\ m_cwd mo = c).
Proof.
  intros G HG X p n fds F c. unfold g_free_s.
  eapply mspec_fo_conseq.
  - apply RtHeapFO.mspec_fo_of_mspec.
    exact (hk2_free BUD NLIVE K (unpick X ++ O) (Gf2 G fds F c) (fst p) n (Gf2_ok G fds F c HG)).
  - intros s mo (HH & E1 & E2 & E3).
    exact (hk2_reG BUD NLIVE K _ _ _ s mo HH (conj (hk2_G BUD NLIVE K _ _ s mo HH) (conj E1 (conj E2 E3)))).
  - intros u s mo HH. cbv beta in HH. pose proof (hk2_G BUD NLIVE K _ _ s mo HH) as (Hg & E1 & E2 & E3).
    split; [exact (hk2_reG BUD NLIVE K _ _ G s mo HH Hg)|]. split; [assumption| split; assumption].
Qed.

Theorem HP_rt2 : forall G X Y s mo, Permutation X Y -> Hrt2 G X s mo -> Hrt2 G Y s mo.
Proof.
  intros G X Y s mo HPm HH. unfold Hrt2 in *.
  apply (hk2_perm BUD NLIVE K (unpick X ++ O) (unpick Y ++ O) G s mo); [|exact HH].
  apply Permutation_app_tail. unfold unpick. apply Permutation_map. exact HPm.
Qed.

(** the instance's facts: lps's invariant rides along, and a descriptor change that keeps it keeps the heap *)
Theorem HMI_rt2 : forall G X s mo, Hrt2 G X s mo -> minv mo /\ m_halted mo = None.
Proof. intros G X s mo HH. exact (hk2_minv BUD NLIVE K _ _ s mo HH). Qed.

Theorem HFDm_rt2 : forall G, (forall s m0 m1, G s m0 -> G s m1) ->
  forall X s mo fds, Hrt2 G X s mo -> minv (with_fds fds mo) -> Hrt2 G X s (with_fds fds mo).
Proof.
  intros G HG X s mo fds HH Hmi. destruct (hk2_minv BUD NLIVE K _ _ s mo HH) as [_ Hh].
  apply (hk2_model BUD NLIVE K _ _ s mo); [exact HH| exact Hmi| rewrite m_halted_with_fds; exact Hh|
    apply m_vmmaps_with_fds| reflexivity|]. exact (HG s mo _ (hk2_G BUD NLIVE K _ _ s mo HH)).
Qed.

(** lps #2049: the same at a frame that only keeps itself across a descriptor change *)
Theorem HFDm_rt2g : forall G, (forall s mo fds, G s mo -> G s (with_fds fds mo)) ->
  forall X s mo fds, Hrt2 G X s mo -> minv (with_fds fds mo) -> Hrt2 G X s (with_fds fds mo).
Proof.
  intros G HG X s mo fds HH Hmi. destruct (hk2_minv BUD NLIVE K _ _ s mo HH) as [_ Hh].
  apply (hk2_model BUD NLIVE K _ _ s mo); [exact HH| exact Hmi| rewrite m_halted_with_fds; exact Hh|
    apply m_vmmaps_with_fds| reflexivity|]. exact (HG s mo fds (hk2_G BUD NLIVE K _ _ s mo HH)).
Qed.

(** lps #2049, the stat pins (RtMFoSF's [HPIN] / [HSTP] / [HUNP]) at a frame that carries and keeps them *)
Theorem HPIN_rt2 : forall G, (forall s mo, G s mo -> NoAsan.ZL2.RtMNodes.PINS mo) -> forall X s mo, Hrt2 G X s mo ->
  NoAsan.ZL2.RtMNodes.PINS mo.
Proof. intros G HG X s mo HH. exact (HG s mo (hk2_G BUD NLIVE K _ _ s mo HH)). Qed.

Theorem HSTP_rt2 : forall G,
  (forall s mo id sp, G s mo -> NoAsan.ZL2.RtMNodes.PINS (with_statpin id sp mo) -> G s (with_statpin id sp mo)) ->
  forall X s mo id sp, Hrt2 G X s mo -> NoAsan.ZL2.RtMNodes.PINS (with_statpin id sp mo) -> Hrt2 G X s (with_statpin id
    sp mo).
Proof.
  intros G HG X s mo id sp HH Hp. destruct (hk2_minv BUD NLIVE K _ _ s mo HH) as [Hmi Hh].
  apply (hk2_model BUD NLIVE K _ _ s mo); [exact HH| exact (minv_statpin id sp mo Hmi)| exact Hh| reflexivity|
    reflexivity|]. exact (HG s mo id sp (hk2_G BUD NLIVE K _ _ s mo HH) Hp).
Qed.

Theorem HUNP_rt2 : forall G, (forall s mo n, G s mo -> G s (with_fd_unpinned n mo)) ->
  forall X s mo n, Hrt2 G X s mo -> Hrt2 G X s (with_fd_unpinned n mo).
Proof.
  intros G HG X s mo n HH. destruct (hk2_minv BUD NLIVE K _ _ s mo HH) as [Hmi Hh].
  apply (hk2_model BUD NLIVE K _ _ s mo); [exact HH| exact (minv_unpin n mo Hmi)| exact Hh| reflexivity|
    reflexivity|]. exact (HG s mo n (hk2_G BUD NLIVE K _ _ s mo HH)).
Qed.

End Laws2.

(* ------------------------------------------------------------------------- *)
(** * 2. The harness law HFZ, both modes *)
Section HFZ.
Context {CE__ : Ceiling}.
Variable BUD NLIVE : Z.
Variable K : rt_heap_kit2 BUD NLIVE.
Variable F : Fs.

Lemma Gok_mo : forall (s : PState) (m0 m1 : Model), NoAsan.ZL2W.RtWireModel.Gok s m0 -> NoAsan.ZL2W.RtWireModel.Gok s
  m1.
Proof. intros s m0 m1 H. exact H. Qed.

(** RtWireModel's frame [Gp] (stdout in range, the stat pins well formed) keeps itself as the file mode asks *)
Lemma Gp_fds : forall s mo fds, NoAsan.ZL2W.RtWireModel.Gp s mo -> NoAsan.ZL2W.RtWireModel.Gp s (with_fds fds mo).
Proof. intros s mo fds [H1 H2]. split; [exact H1| exact (NoAsan.ZL2.RtMNodes.PINS_with_fds mo fds H2)]. Qed.

Lemma Gp_pins : forall s mo, NoAsan.ZL2W.RtWireModel.Gp s mo -> NoAsan.ZL2.RtMNodes.PINS mo.
Proof. intros s mo [_ H2]. exact H2. Qed.

Lemma Gp_stp : forall s mo id sp, NoAsan.ZL2W.RtWireModel.Gp s mo -> NoAsan.ZL2.RtMNodes.PINS (with_statpin id sp mo) ->
  NoAsan.ZL2W.RtWireModel.Gp s (with_statpin id sp mo).
Proof. intros s mo id sp [H1 _] Hp. split; [exact H1| exact Hp]. Qed.

Lemma Gp_unp : forall s mo n, NoAsan.ZL2W.RtWireModel.Gp s mo -> NoAsan.ZL2W.RtWireModel.Gp s (with_fd_unpinned n mo).
Proof. intros s mo n [H1 H2]. split; [exact H1| exact (NoAsan.ZL2.RtMNodes.PINS_unpin mo n H2)]. Qed.

(** lps's starting descriptor table has two free descriptors (RtMFoSF.FD2), by computation *)
Lemma FD2_fds0 : NoAsan.ZL2W.RtMFoSF.FD2 NoAsan.ZL2W.RtWireModel.fds0.
Proof. split; [vm_compute; reflexivity| intros e; vm_compute; reflexivity]. Qed.

Lemma peaks_small : NoAsan.ZL2W.RtMFoC.C2PEAK + NoAsan.ZL2W.RtMFoC.U2PEAK <= 2 ^ 20.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.

Lemma isz_val : ubsan_halts.ZlibSpec.zmodel.InflateState.SIZEOF_inflate_state = 7176.   (* 7176 at zlib 1.4 *)
Proof. reflexivity. Qed.

Theorem HFZ_rt : forall (fuel : nat) (Y : list (bptr * Z)) (d : list Z),
  NoAsan.ZL2W.RtWireHarn.FOKr F fuel d -> Forall (fun c => 0 <= c < 256) d -> zlength d <
    ubsan_halts.W5P.P.Driver_rt.MAX_INPUT ->
  hsumB Y + 2 ^ 30 <= BUD -> Z.of_nat (length Y) + 16 <= NLIVE ->
  mspec_fo (@NoAsan.ZL2W.RtWireModel.HI CE__ BUD NLIVE K F Y) (NoAsan.ZL2.RtMSpec.rt_prog_s RtCuSpec.cu_spec
    RtCuSpec.u2win_spec fuel d)
    (fun r s mo => r = 0 /\ @NoAsan.ZL2W.RtWireModel.HI CE__ BUD NLIVE K F Y s mo).
Proof.
  intros fuel Y d HE Hb Hl HB HC. unfold NoAsan.ZL2.RtMSpec.rt_prog_s.
  pose proof (NoAsan.ZL2W.RtWireHarn.plan_rest_len d) as Hrl. pose proof (NoAsan.ZL2W.RtWireHarn.DPEAK_plan d) as Hdp.
  assert (Hrl' : rlen (snd (plan_decode d)) < 2 ^ 26) by (unfold rlen, zlength, ubsan_halts.W5P.P.Driver_rt.MAX_INPUT in
    *; lia).
  assert (Hrn : 0 <= rlen (snd (plan_decode d))) by (unfold rlen; lia).
  pose proof peaks_small as Hpk. pose proof isz_val as Hisz.
  assert (Hh0 : NoAsan.ZL2W.RtMFoC.hsum [] = 0) by reflexivity.
  destruct (p_file (fst (plan_decode d))) eqn:Hf.
  - (* the file mode, at lps's starting descriptor table *)
    eapply mspec_fo_conseq.
    + exact (@NoAsan.ZL2W.RtMFoSF.rt_fuzz_one_file_fo_bytes CE__ NoAsan.ZL2W.RtWireHarn.p0r RtCuSpec.cu_spec
      RtCuSpec.u2win_spec (@NoAsan.ZL2.Z2JunkRI.RIW gptr)
               (NoAsan.ZL2.Z2JunkRI.RI_initW NoAsan.ZL2W.RtWireHarn.p0r) (NoAsan.ZL2.Z2JunkRI.RI_noaskW
                 NoAsan.ZL2W.RtWireHarn.p0r) (NoAsan.ZL2.Z2JunkRI.RI_askW NoAsan.ZL2W.RtWireHarn.p0r)
                 (@NoAsan.ZL2.Z2JunkRI.RI_cntW gptr)
               (Hrt2 BUD NLIVE K Y NoAsan.ZL2W.RtWireModel.Gp) (BUD - hsumB Y) (NLIVE - Z.of_nat (length Y))
               (HMk_rt2 BUD NLIVE K Y NoAsan.ZL2W.RtWireModel.Gp NoAsan.ZL2W.RtWireModel.Gp_frame) (HFk_rt2 BUD NLIVE K
                 Y NoAsan.ZL2W.RtWireModel.Gp NoAsan.ZL2W.RtWireModel.Gp_frame)
               (HP_rt2 BUD NLIVE K Y NoAsan.ZL2W.RtWireModel.Gp)
               (HMI_rt2 BUD NLIVE K Y NoAsan.ZL2W.RtWireModel.Gp) (HFDm_rt2g BUD NLIVE K Y NoAsan.ZL2W.RtWireModel.Gp
                 Gp_fds)
               (HPIN_rt2 BUD NLIVE K Y NoAsan.ZL2W.RtWireModel.Gp Gp_pins) (HSTP_rt2 BUD NLIVE K Y
                 NoAsan.ZL2W.RtWireModel.Gp Gp_stp)
               (HUNP_rt2 BUD NLIVE K Y NoAsan.ZL2W.RtWireModel.Gp Gp_unp)
               fuel d [] F NoAsan.ZL2W.RtWireModel.fds0 FD2_fds0 Hf HE Hb ltac:(rewrite Hh0; lia) ltac:(rewrite Hh0;
                 lia)
               ltac:(cbn [length]; lia)).
    + intros s mo (Hh & Hfs & Hx). exact (conj Hh (conj Hfs Hx)).
    + intros r s mo [(Hh & Hfs & Hx) Hr]. exact (conj Hr (conj Hh (conj Hfs Hx))).
  - (* the memory mode: the heap with the files and lps's descriptor table beside it; the trace at one inode *)
    destruct (HE 0) as [tr HE0].
    set (H' := fun X s mo => Hrt2 BUD NLIVE K Y NoAsan.ZL2W.RtWireModel.Gp X s mo /\ m_fs mo = F /\
      NoAsan.ZL2W.RtWireModel.FDX NoAsan.ZL2W.RtWireModel.fds0 mo).
    assert (HMk' : forall X n fds F' c, 1 <= n -> NoAsan.ZL2W.RtMFoC.hsum X + n <= BUD - hsumB Y ->
              Z.of_nat (length X) < NLIVE - Z.of_nat (length Y) ->
              mspec_fo (fun s mo => H' X s mo /\ m_fds mo = fds /\ m_fs mo = F' /\ m_cwd mo = c) (g_malloc_s n)
                (fun r s mo => exists p, r = Some p /\ H' ((p, n) :: X) s mo /\ m_fds mo = fds /\ m_fs mo = F'
                                         /\ m_cwd mo = c)).
    { intros X n fds F' c Hn Hbx Hcx. apply mspec_fo_pointwise.
      intros s0 mo0 ((Hh0' & Hf0 & Hx0) & Hfd0 & Hfs0 & Hc0).
      eapply mspec_fo_conseq; [exact (HMk_rt2 BUD NLIVE K Y NoAsan.ZL2W.RtWireModel.Gp NoAsan.ZL2W.RtWireModel.Gp_frame
        X n fds F' c Hn Hbx Hcx)| |].
      - intros s mo [-> ->]. exact (conj Hh0' (conj Hfd0 (conj Hfs0 Hc0))).
      - intros r s mo (p & Ep & Hh & Hfd & Hfs & Hc). exists p. split; [exact Ep|].
        split; [split; [exact Hh| split; [congruence| intros g; rewrite Hfd, <- Hfd0; exact (Hx0 g)]]|].
        split; [exact Hfd| split; assumption]. }
    assert (HFk' : forall X p n fds F' c,
              mspec_fo (fun s mo => H' ((p, n) :: X) s mo /\ m_fds mo = fds /\ m_fs mo = F' /\ m_cwd mo = c)
                (g_free_s p) (fun _ s mo => H' X s mo /\ m_fds mo = fds /\ m_fs mo = F' /\ m_cwd mo = c)).
    { intros X p n fds F' c. apply mspec_fo_pointwise. intros s0 mo0 ((Hh0' & Hf0 & Hx0) & Hfd0 & Hfs0 & Hc0).
      eapply mspec_fo_conseq; [exact (HFk_rt2 BUD NLIVE K Y NoAsan.ZL2W.RtWireModel.Gp NoAsan.ZL2W.RtWireModel.Gp_frame
        X p n fds F' c)| |].
      - intros s mo [-> ->]. exact (conj Hh0' (conj Hfd0 (conj Hfs0 Hc0))).
      - intros u s mo (Hh & Hfd & Hfs & Hc).
        split; [split; [exact Hh| split; [congruence| intros g; rewrite Hfd, <- Hfd0; exact (Hx0 g)]]|].
        split; [exact Hfd| split; assumption]. }
    assert (HP' : forall X X' s mo, Permutation X X' -> H' X s mo -> H' X' s mo).
    { intros X X' s mo Hpm [Hh Hr]. exact (conj (HP_rt2 BUD NLIVE K Y NoAsan.ZL2W.RtWireModel.Gp X X' s mo Hpm Hh) Hr).
      }
    assert (HMB : NoAsan.ZL2W.RtMFoSF.MEMB (BUD - hsumB Y) (NLIVE - Z.of_nat (length Y))
                    (fst (plan_decode d)) (rlen (snd (plan_decode d))) []).
    { split; [| split].
      - intros Hcap. pose proof (NoAsan.ZL2W.RtWireHarn.rt_cbound_le (rlen (snd (plan_decode d))) Hrn) as [Hcb Hcb0].
        unfold RT_INPUT_CAP in Hcap. split; [exact Hcb0|]. rewrite Hh0. lia.
      - rewrite Hh0. lia.
      - cbn [length]. lia. }
    eapply mspec_fo_conseq.
    + exact (@NoAsan.ZL2W.RtMFoSF.rt_fuzz_one_mem_fo CE__ NoAsan.ZL2W.RtWireHarn.p0r RtCuSpec.cu_spec
      RtCuSpec.u2win_spec (@NoAsan.ZL2.Z2JunkRI.RIW gptr)
               (NoAsan.ZL2.Z2JunkRI.RI_initW NoAsan.ZL2W.RtWireHarn.p0r) (NoAsan.ZL2.Z2JunkRI.RI_noaskW
                 NoAsan.ZL2W.RtWireHarn.p0r) (NoAsan.ZL2.Z2JunkRI.RI_askW NoAsan.ZL2W.RtWireHarn.p0r)
                 (@NoAsan.ZL2.Z2JunkRI.RI_cntW gptr)
               H' (BUD - hsumB Y) (NLIVE - Z.of_nat (length Y)) HMk' HFk' HP'
               _ fuel d tr [] Hf HE0 HMB).
    + intros s mo (Hh & Hfs & Hx). exact (conj Hh (conj Hfs Hx)).
    + intros r s mo [(Hh & Hfs & Hx) Hr]. exact (conj Hr (conj Hh (conj Hfs Hx))).
Qed.

End HFZ.
