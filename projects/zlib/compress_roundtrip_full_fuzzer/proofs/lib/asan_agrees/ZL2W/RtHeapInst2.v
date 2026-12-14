(** * ZL2W.RtHeapInst2 (unit-d,           ;                 , pc-inflate's       ). NEW.
    The round trip's heap at its FULL budget: a COUNT-aware kit [rt_heap_kit2 BUD NLIVE] (ZL2/RtHeapKit's record
    with [length X < NLIVE] beside the byte budget, and the instance's three facts as fields), and its instance
    [rt_heap2] at BUD2 = 2^31 live bytes and NLIVE2 = 64 live blocks, on pc-inflate's count-based LB copy
    (Spec/LBC: QI2 at LBUDGET2 = 2^33, LIM2 = 2^33 + 2^24 <= lim).
    Why the count: LB's quota reserve PHI is per class; a byte-only law at 2^31 would need the quota BUD / loc c in
    every class (PHI = 170 GiB, ZL2W/RtPhiProbe); 64 per class costs PHI = 263 MB.
    The three joined facts are r1's (ZL2/RtHeapInst): KStepC's OWN, LB's QI2 (here), and PDMalloc's errno-free
    answer (HI.raw_malloc_N). *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import PropExec MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Spec.Prelim asan_agrees.Spec.Monad asan_agrees.Spec.MSafe asan_agrees.Spec.STree asan_agrees.Spec.Malloc asan_agrees.Spec.Prog asan_agrees.Spec.KInv asan_agrees.Spec.KStep asan_agrees.Spec.KStepC asan_agrees.Spec.Unforced
  plain_halts.Spec.MI_Cnt asan_agrees.Spec.LB_Logic plain_halts.Spec.LB_Tables asan_agrees.Spec.LB_Inv asan_agrees.Spec.LB_Sum asan_agrees.Spec.LB_Kernel asan_agrees.Spec.LB_StmtA asan_agrees.Spec.LB_Raw asan_agrees.Spec.LB_Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.LBC Require Import LB_Alloc2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtHeapKit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtHeapInst.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* kitfix4 alias stage: Module HI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtHeapInst expanded *)

(* ------------------------------------------------------------------------- *)
(** * 1. The count-aware kit *)
Section Kit2.
Context {CE__ : Ceiling}.

(** lps's initial model after set_tid_address, at a budget [lim] of at least LIM2: the launch's model with its vDSO
    state [v] installed ([Run.init_config]'s [with_vdso]) *)
Definition heap_entry2 (segs : list Segment) (mo : Model) : Prop :=
  exists brk0 mbase sp lim inp t v,
    mo = with_tid t (with_vdso v (init_model (segments_reserved segs) brk0 mbase sp lim inp))
    /\ 0 < bv_unsigned t < PID_MAX_ENVELOPE
    /\ valid_brk segs brk0 /\ 0 < reserved_top (segments_reserved segs)
    /\ reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling
    /\ bv_unsigned sp - stack_max_size = alloc_ceiling
    /\ reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33
    /\ LIM2 <= lim
    /\ mmap_base_min <= bv_unsigned mbase
    /\ in_channel_reader inp = true /\ valid_image inp.

Record rt_heap_kit2 (BUD NLIVE : Z) : Type := mkHeapKit2 {
  hk2_H : list (bptr * Z) -> (PState -> Model -> Prop) -> assn PState;
  hk2_malloc : forall X G n, frame_ok G -> 1 <= n -> hsumB X + n <= BUD -> Z.of_nat (length X) < NLIVE ->
    mspec (hk2_H X G) (raw_malloc n) (fun r s mo => exists p, r = Some p /\ hk2_H ((p, n) :: X) G s mo);
  hk2_free : forall X G p n, frame_ok G ->
    mspec (hk2_H ((p, n) :: X) G) (raw_free p) (fun _ => hk2_H X G);
  hk2_perm : forall X Y G s mo, Permutation X Y -> hk2_H X G s mo -> hk2_H Y G s mo;
  hk2_G : forall X G s mo, hk2_H X G s mo -> G s mo;
  hk2_reG : forall X G G' s mo, hk2_H X G s mo -> G' s mo -> hk2_H X G' s mo;
  hk2_init : forall segs mo G, heap_entry2 segs mo -> G (ps_init (reservedZ segs)) mo ->
    hk2_H [] G (ps_init (reservedZ segs)) mo;
  hk2_model : forall X G s mo mo', hk2_H X G s mo -> minv mo' -> m_halted mo' = None ->
    m_vmmaps mo' = m_vmmaps mo -> m_kernel mo' = m_kernel mo -> G s mo' -> hk2_H X G s mo';
  hk2_minv : forall X G s mo, hk2_H X G s mo -> minv mo /\ m_halted mo = None;
  hk2_other : forall X G s s' mo, hk2_H X G s mo -> ps_m s' = ps_m s -> ps_brk s' = ps_brk s -> G s' mo ->
    hk2_H X G s' mo
}.

End Kit2.

(* ------------------------------------------------------------------------- *)
(** * 2. The instance at 2^31 bytes and 64 blocks *)
Section Inst2.
Context {CE__ : Ceiling}.

Definition BUD2 : Z := 2 ^ 31.
Definition NLIVE2 : Z := 64.
Definition PQ2 (c : Z) : Z := 64.

Lemma PHI_PQ2 : PHI PQ2 + 2 * BUD2 <= LBUDGET2.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.

Lemma NG_PQ2 : NG PQ2 + 200 <= NMAX2.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.

Lemma PQ2_nonneg : forall c, 0 <= PQ2 c.
Proof. intros c. unfold PQ2. lia. Qed.

Lemma ROOMX_PQ2 : forall X n, Z.of_nat (length X) < NLIVE2 -> ROOMX X PQ2 n.
Proof.
  intros X n Hl. unfold NLIVE2 in Hl. split.
  - intros _. unfold LRX, PQ2.
    pose proof (zcount_le_len (fun xb : bptr * Z => negb (MMAP_THRESHOLD <=? snd xb) && (size_to_class (snd xb) =? size_to_class n)) X) as H.
    unfold zlen in H. lia.
  - intros _. unfold n63X, PQ2.
    pose proof (zcount_le_len (fun xb : bptr * Z => MMAP_THRESHOLD <=? snd xb) X) as H. unfold zlen in H. lia.
Qed.

Lemma PHIX_PQ2 : forall X n, Forall (fun xb : bptr * Z => 1 <= snd xb) X -> 1 <= n -> hsumB X + n <= BUD2 ->
  PHI PQ2 + R63X X + bigb n <= LBUDGET2.
Proof.
  intros X n HF Hn Hb. pose proof PHI_PQ2. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtHeapInst.R63_bound X HF). pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtHeapInst.bigb_bound n Hn).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtHeapInst.hsumB_nonneg X HF). lia.
Qed.

Definition hH2 (X : list (bptr * Z)) (G : PState -> Model -> Prop) : @assn PState := fun s mo =>
  OWN (map fst X) G s mo /\ QI2 X PQ2 s mo /\ Forall (fun xb : bptr * Z => 1 <= snd xb) X.

Lemma hH2_malloc : forall X G n, frame_ok G -> 1 <= n -> hsumB X + n <= BUD2 -> Z.of_nat (length X) < NLIVE2 ->
  mspec (hH2 X G) (raw_malloc n) (fun r s mo => exists p, r = Some p /\ hH2 ((p, n) :: X) G s mo).
Proof.
  intros X G n HG Hn Hb Hl s mo (HO & HQ & HF).
  assert (Ho : size_overflows n = false).
  { unfold size_overflows. apply Z.leb_gt. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtHeapInst.hsumB_nonneg X HF). unfold BUD2 in Hb. lia. }
  pose proof (ROOMX_PQ2 X n Hl) as HR. pose proof (PHIX_PQ2 X n HF Hn Hb) as HPh.
  eapply etwf_mono.
  - exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtHeapInst.mspec_join3 LBUDGET2 (raw_malloc n) _ _ (fun _ _ => True) _ _ _
             (raw_malloc_spec_c (map fst X) G n HG ltac:(lia)) (raw_malloc_LQ2 X PQ2 n ltac:(lia))
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtHeapInst.raw_malloc_N n _ Ho) s mo (conj HO (conj (conj HQ (conj HR HPh)) I))).
  - intros [r s'] mo' (H1 & H2 & H3). cbn [fst snd] in *. destruct r as [p|]; [| contradiction]. exists p.
    split; [reflexivity|].
    split; [exact (proj1 H1)|]. split; [exact (proj1 H2)|]. constructor; [cbn [snd]; lia| exact HF].
Qed.

Lemma hH2_free : forall X G p n, frame_ok G -> mspec (hH2 ((p, n) :: X) G) (raw_free p) (fun _ => hH2 X G).
Proof.
  intros X G p n HG s mo (HO & HQ & HF). apply Forall_cons_iff in HF as [_ HF].
  eapply etwf_mono.
  - exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtHeapInst.mspec_join2 LBUDGET2 (raw_free p) _ _ _ _ (raw_free_spec_c (map fst X) G p HG) (raw_free_LQ2 X PQ2 p n)
             s mo (conj HO HQ)).
  - intros [u s'] mo' (H1 & H2). split; [exact H1|]. split; [exact H2| exact HF].
Qed.

Lemma hH2_perm : forall X Y G s mo, Permutation X Y -> hH2 X G s mo -> hH2 Y G s mo.
Proof.
  intros X Y G s mo HP (HO & HQ & HF). split; [exact (OWN_perm _ _ G s mo (Permutation_map fst HP) HO)|].
  split; [exact (QI2_perm X Y PQ2 s mo HP HQ)|].
  apply Forall_forall. intros x Hx. apply (proj1 (Forall_forall _ _) HF).
  eapply Permutation_in; [apply Permutation_sym; exact HP| exact Hx].
Qed.

Lemma hH2_G : forall X G s mo, hH2 X G s mo -> G s mo.
Proof. intros X G s mo (HO & _ & _). exact (OWN_G _ _ s mo HO). Qed.

Lemma hH2_reG : forall X G G' s mo, hH2 X G s mo -> G' s mo -> hH2 X G' s mo.
Proof. intros X G G' s mo ((HL & Hnd & _) & HQ & HF) HG'. split; [|split; [exact HQ| exact HF]]. exact (conj HL (conj Hnd HG')). Qed.

Lemma QI2_tid : forall X P s mo t, QI2 X P s mo -> 0 < bv_unsigned t < PID_MAX_ENVELOPE -> QI2 X P s (with_tid t mo).
Proof.
  intros X P s mo t HQ Ht. destruct (QI2_minv _ _ _ _ HQ) as [Hmi Hh].
  apply (QI2_fds X P s mo); [exact HQ| apply m_vmmaps_with_tid| apply minv_with_tid; [exact Hmi| exact Ht]| | reflexivity].
  rewrite m_halted_with_tid. exact Hh.
Qed.

(** the vDSO setter rebuilds the VM subsystem's vDSO state only *)
Lemma minv_with_vdso2 : forall v m, minv m -> minv (with_vdso v m).
Proof. intros v m H. unfold minv in *. exact H. Qed.

Lemma hH2_init : forall segs mo G, heap_entry2 segs mo -> G (ps_init (reservedZ segs)) mo ->
  hH2 [] G (ps_init (reservedZ segs)) mo.
Proof.
  intros segs mo G (brk0 & mbase & sp & lim & inp & t & v & -> & Ht & Hbrk & Hpos & Hceil & Hsp & Htop & Hlim & Hmb & Hrdr
                    & Hvim) HG.
  pose proof Hbrk as (Hlo & Hhi & Hal).
  pose proof (minv_init (segments_reserved segs) brk0 mbase sp lim inp Hrdr Hvim) as MI0.
  split; [|split; [| constructor]].
  - split; [|split; [apply List.NoDup_nil| exact HG]].
    exists (led_init (reservedZ segs)). split; [apply creach_init|]. split; [|intros c []].
    assert (K0 : KL (led_init (reservedZ segs)) (ps_brk (ps_init (reservedZ segs)))
                    (init_model (segments_reserved segs) brk0 mbase sp lim inp)).
    { exact (KL_init segs brk0 mbase sp lim inp _ Hbrk Hpos Hceil Hsp Htop Hmb Hrdr Hvim). }
    apply (KL_vm_eq _ _ _ _ K0); [apply minv_with_tid; [exact (minv_with_vdso2 v _ MI0)| exact Ht]| | | | | | | |];
      rewrite ?m_halted_with_tid, ?m_vmmaps_with_tid; [exact (m_halted_init_model (segments_reserved segs) brk0 mbase sp lim inp)| reflexivity ..].
  - apply QI2_tid; [| exact Ht].
    assert (Q0 : QI2 [] PQ2 (ps_init (reservedZ segs)) (init_model (segments_reserved segs) brk0 mbase sp lim inp)).
    { apply QI2_init; [exact Hbrk| exact Hpos| exact Hceil| exact Hsp| exact PQ2_nonneg| | exact NG_PQ2| exact Htop
                      | exact Hlim| exact Hmb| exact Hrdr| exact Hvim].
      pose proof PHI_PQ2. unfold BUD2 in *. lia. }
    apply (QI2_fds [] PQ2 _ (init_model (segments_reserved segs) brk0 mbase sp lim inp));
      [exact Q0| reflexivity| exact (minv_with_vdso2 v _ MI0)| exact (m_halted_init_model (segments_reserved segs) brk0 mbase sp lim inp)| reflexivity].
Qed.

Lemma hH2_model : forall X G s mo mo', hH2 X G s mo -> minv mo' -> m_halted mo' = None ->
  m_vmmaps mo' = m_vmmaps mo -> m_kernel mo' = m_kernel mo -> G s mo' -> hH2 X G s mo'.
Proof.
  intros X G s mo mo' (((L & Hc & HK & Hi) & Hnd & _) & HQ & HF) Hmi Hh Hvm Hk HG.
  split; [|split; [exact (QI2_fds X PQ2 s mo mo' HQ Hvm Hmi Hh Hk)| exact HF]].
  split; [|split; [exact Hnd| exact HG]]. exists L. split; [exact Hc|]. split; [|exact Hi].
  apply (KL_vm_eq L _ mo); [exact HK| exact Hmi| exact Hh| rewrite ?Hvm, ?Hk; reflexivity ..].
Qed.

Lemma hH2_minv : forall X G s mo, hH2 X G s mo -> minv mo /\ m_halted mo = None.
Proof. intros X G s mo (_ & HQ & _). exact (QI2_minv _ _ _ _ HQ). Qed.

Lemma hH2_other : forall X G s s' mo, hH2 X G s mo -> ps_m s' = ps_m s -> ps_brk s' = ps_brk s -> G s' mo ->
  hH2 X G s' mo.
Proof.
  intros X G s s' mo (HO & HQ & HF) Hm Hb HG.
  split; [exact (OWN_other _ _ s s' mo HO Hm Hb HG)|]. split; [exact (QI2_other X PQ2 s s' mo HQ Hm Hb)| exact HF].
Qed.

Definition rt_heap2 : rt_heap_kit2 BUD2 NLIVE2 :=
  mkHeapKit2 BUD2 NLIVE2 hH2 hH2_malloc hH2_free hH2_perm hH2_G hH2_reG hH2_init hH2_model hH2_minv hH2_other.

End Inst2.
