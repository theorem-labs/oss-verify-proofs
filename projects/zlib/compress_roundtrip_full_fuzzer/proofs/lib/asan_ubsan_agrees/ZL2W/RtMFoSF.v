(** * ZL2W.RtMFoSF (unit-d,           ;                   a NEW lemma beside               's RtMFoS, which stays
      unedited). NEW.
    [14] rt14 twin of          's text (          s2): zoU and the dloop step at 1.4's deflate call, as rt14's
                A copy of            whose FILE mode holds at a heap that carries lps's invariant.
    RtMFoS's file mode asks HFD: the heap survives ANY descriptor table, which no heap carrying minv meets (fds 0-2
    are channels). Here:
    - [HMI]: the heap carries minv (and the run is not halted);
    - [HFDm]: the heap survives a descriptor change that keeps minv (every open / read / close of the file mode does:
      Lib/Nodes minv_open_insert / minv_update_file / minv_remove);
    - no [FD2 K] / [m_fds mo = K]: the opens read their free slot and range off the open's success branch and minv
      ([s_open_fo_m]); the file mode's pre and post are [H X /\ m_fs mo = F] ([FRs]), so the harness's calls chain
      (run_calls runs it up to 4 times per input).
    r2 (         , the count-aware heap law): the heap law is ZL2W/RtMFoC's: malloc succeeds while the live total
    is within [BUDGET] AND the live blocks number fewer than [NLIVE] (LB's quota reserve is per class; ZL2W/
    RtHeapInst2). Every budget fact has its count sibling: the stream invariant [INVm] carries [BNC] (bytes and
    count, with the inflate window's room), run_init takes 9 blocks over its X, the memory mode 9, the file mode 11.
    Both modes are used from this file. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Fs Specs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import RelSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import MState ITree Nodes Decode Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState Inflate HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import MSafeFORt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop ubsan_agrees.ZL2.DhRt ubsan_agrees.ZL2.D4dLoop ubsan_agrees.ZL2.D5Compress2 asan_ubsan_agrees.ZL2.I3Init asan_ubsan_agrees.ZL2.I4bRun plain_halts.ZL2.RtMProg asan_ubsan_agrees.ZL2.RtMSpec
  asan_ubsan_agrees.ZL2.RtMNodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtMFoC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_agrees.ZL2.DhRt14 ubsan_agrees.ZL2.D4d14 ubsan_agrees.ZL2.D4d14Twin ubsan_agrees.ZL2.RtDeflate14.   (* [14] *)
Import ListNotations.
Local Open Scope Z_scope.

Section S.
Context {CE__ : Ceiling}.
Local Notation St := Prog.PState.
Local Notation bptr := gptr.

(** a fresh block's bytes: every choice has the block's size *)
Lemma mpick_fo : forall n (P : @assn St) (Q : list Z -> @assn St),
  0 <= n -> (forall bs s mo, P s mo -> length bs = Z.to_nat n -> Q bs s mo) -> mspec_fo P (Monad.mpick n) Q.
Proof.
  intros n P Q Hn HQ s mo HP. unfold Monad.mpick. cbn. intros bs. apply HQ; [exact HP|]. apply fit_length.
Qed.

Variable p0 : bptr.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation Zc := (rzc_spec cu u2win).

(** the reference zops: Z2Inst.zo2 p0 [] (p0, []) (fun _ => RZ_OK) cu, by its text *)
Definition ii_ref (iwb : Z) : Z * istate bptr := (if iwb_okb iwb then RZ_OK else -2, iW [] p0 iwb).
Definition ic_ref (s : istate bptr) (inb : list Z) (ao fl : Z) : Z * istate bptr * Z * list Z :=
  let '(i1, used, outb, rc, _) := zstep ivar_ref s inb ao (Some (p0, [])) fl in (rc, i1, used, outb).
Definition zoU : zops :=
  DhRt14.zo14RT (istate bptr) ii_ref ic_ref (fun _ => RZ_OK)   (* [14] as rt14's ZL2/RtMFoS *)
       (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.i_tin bptr)
       (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.i_tout bptr) cu.

(** the answers of a call: code, bytes taken, bytes written *)
Definition ic_obs (a : Z * istate bptr * Z * list Z) : Z * Z * list Z :=
  (fst (fst (fst a)), snd (fst a), snd a).
Definition ic_st (a : Z * istate bptr * Z * list Z) : istate bptr := snd (fst (fst a)).

(** the junk relation and what pc-inflate's lemmas give of it (hypotheses until they land) *)
Variable RI : istate bptr -> istate bptr -> Prop.
Hypothesis RI_init : forall j p iwb, iwb_okb iwb = true -> RI (iW j p iwb) (iW [] p0 iwb).
Hypothesis RI_noask : forall s1 s2 inb ao fl, RI s1 s2 -> iask s1 inb ao fl = None ->
  ic_obs (ic_at s1 inb ao None fl) = ic_obs (ic_ref s2 inb ao fl) /\ RI (ic_st (ic_at s1 inb ao None fl)) (ic_st (ic_ref s2 inb ao fl))
  /\ iblocks (ic_st (ic_at s1 inb ao None fl)) = iblocks s1.
Hypothesis RI_ask : forall s1 s2 inb ao fl n w wj, RI s1 s2 -> iask s1 inb ao fl = Some n -> length wj = Z.to_nat n ->
  ic_obs (ic_at s1 inb ao (Some (w, wj)) fl) = ic_obs (ic_ref s2 inb ao fl)
  /\ RI (ic_st (ic_at s1 inb ao (Some (w, wj)) fl)) (ic_st (ic_ref s2 inb ao fl))
  /\ iblocks (ic_st (ic_at s1 inb ao (Some (w, wj)) fl)) = iblocks s1 ++ [(w, n)] /\ 1 <= n <= 32768.
Hypothesis RI_cnt : forall s1 s2, RI s1 s2 ->
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.i_tin bptr s1 = @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.i_tin bptr s2
  /\ @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.i_tout bptr s1 = @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.i_tout bptr s2.

(** the abstract heap (RtMFo's H / HM / HF / HP), with the frame the machine gives: malloc and free make only brk /
    mmap calls, so they leave the descriptor table and the file system as they were (the file mode reads between
    mallocs) *)
Variable H : list (bptr * Z) -> @assn St.
Variable BUDGET : Z.
Variable NLIVE : Z.
(*                (          , unit-d       ): 1 <= n, as RtMFo's HM: at n = 0 no finite heap meets the law *)
(* lps #2049: malloc and free also keep the working directory (Lib/Nodes vm_only), which the harness's open reads *)
Hypothesis HMk : forall X n fds F c, 1 <= n -> hsum X + n <= BUDGET -> Z.of_nat (length X) < NLIVE ->
  mspec_fo (fun s mo => H X s mo /\ m_fds mo = fds /\ m_fs mo = F /\ m_cwd mo = c) (g_malloc_s n)
    (fun r s mo => exists p, r = Some p /\ H ((p, n) :: X) s mo /\ m_fds mo = fds /\ m_fs mo = F /\ m_cwd mo = c).
Hypothesis HFk : forall X p n fds F c,
  mspec_fo (fun s mo => H ((p, n) :: X) s mo /\ m_fds mo = fds /\ m_fs mo = F /\ m_cwd mo = c) (g_free_s p)
    (fun _ s mo => H X s mo /\ m_fds mo = fds /\ m_fs mo = F /\ m_cwd mo = c).
Hypothesis HP : forall X Y s mo, Permutation X Y -> H X s mo -> H Y s mo.

(** a fact of the descriptor table and the file system only *)
Definition RFD (R : Model -> Prop) : Prop := forall mo mo', m_fds mo' = m_fds mo -> m_fs mo' = m_fs mo -> R mo -> R mo'.

(** unit-d (RtMFoSF): RtMNodes.s_open_fo with lps's invariant in place of the free slot's range: the range is read
    off the open's success branch (Lib/Nodes alloc_fd_range) *)
Lemma s_open_fo_m : forall name (P : @assn St) (Q : Z -> @assn St),
  (forall s mo, P s mo ->
     nsafe_rt (NOpen (map (Z_to_bv 8) name)) mo /\ minv mo
     /\ open_post (map (Z_to_bv 8) name) Q s mo) ->
  mspec_fo P (s_open name) Q.
Proof.
  intros name P Q HPQ. unfold s_open.
  eapply (mspec_fo_bind _ _ _ (fun a s mo => Q (match a with SVal v => v | SErr _ => -1 end) s mo)).
  - apply mspec_fo_sys. intros s mo HPs. destruct (HPQ s mo HPs) as (Hsafe & Hmi & HQ).
    split; [exact Hsafe|].
    intros rsp mo' evs Hst. cbn [nstep_rt] in Hst.
    unfold open_post in HQ.
    set (bs := map (Z_to_bv 8) name) in *.
    assert (Herr : forall E, 1 <= E <= 4095 -> rsp = efferr E -> Q (-1) s mo' ->
              exists a, dec_open rsp = Some a /\ Q (match a with SVal v => v | SErr _ => -1 end) s mo').
    { intros E HE -> HQE. exists (SErr E). split; [| exact HQE]. unfold dec_open. apply dec_plain_err. exact HE. }
    assert (Hor : forall ent unpin, open_ok_rel mo ent unpin rsp mo' -> open_or ent unpin Q s mo ->
              exists a, dec_open rsp = Some a /\ Q (match a with SVal v => v | SErr _ => -1 end) s mo').
    { intros ent unpin Hr [HR HS]. destruct Hr as [(e & He & E1 & ->) | (Hfree & -> & ->)].
      - exact (Herr e (openat_errnos_rng e He) E1 (HR e He)).
      - pose proof (alloc_fd_range mo Hmi Hfree) as Hrng.
        exists (SVal (bv_unsigned (alloc_fd (m_fds mo)))). split; [| exact (HS Hfree)].
        unfold dec_open. rewrite <- (Z_to_bv_bv_unsigned (alloc_fd (m_fds mo))) at 1.
        apply dec_plain_val; [lia|]. apply andb_true_iff. split; apply Z.leb_le; lia. }
    destruct (path_max <=? length bs)%nat.
    + destruct Hst as (_ & -> & [E1 | E1]).
      * exact (Herr ENAMETOOLONG ltac:(unfold ENAMETOOLONG; lia) E1 HQ).
      * exact (Herr ENOMEM ltac:(unfold ENOMEM; lia) E1 HQ).
    + destruct HQ as [HE HQ]. cbn [nstep] in Hst. unfold open_rel in Hst.
      destruct Hst as [_ [(e & He & E1 & ->) | Hres]].
      * exact (Herr e (open_errs_rng mo bs e He) E1 (HE e He)).
      * unfold resolved_rel in Hres.
        destruct (open_res_of mo bs) as [k [ino| |[|]|lk]|pa nm|k|pr| | |dd nm]; try contradiction;
          try exact (Hor _ _ Hres HQ);
          destruct Hres as [E1 ->];
          first [ exact (Herr ENOENT ltac:(unfold ENOENT; lia) E1 HQ)
                | exact (Herr ELOOP ltac:(unfold ELOOP; lia) E1 HQ)
                | exact (Herr ENOTDIR ltac:(unfold ENOTDIR; lia) E1 HQ) ].
  - intros a. apply mspec_fo_ret. intros s mo HQ. exact HQ.
Qed.

(** lps #2049: a fact of the descriptor table, the files and the working directory *)
Definition RFDc (R : Model -> Prop) : Prop :=
  forall mo mo', m_fds mo' = m_fds mo -> m_fs mo' = m_fs mo -> m_cwd mo' = m_cwd mo -> R mo -> R mo'.

Lemma RFD_c : forall R, RFD R -> RFDc R.
Proof. intros R HR mo mo' E1 E2 _ HRm. exact (HR mo mo' E1 E2 HRm). Qed.

Lemma malloc_Rc : forall X n R, RFDc R -> 1 <= n -> hsum X + n <= BUDGET -> Z.of_nat (length X) < NLIVE ->
  mspec_fo (fun s mo => H X s mo /\ R mo) (g_malloc_s n)
    (fun r s mo => exists p, r = Some p /\ H ((p, n) :: X) s mo /\ R mo).
Proof.
  intros X n R HR Hn Hb Hc. apply mspec_fo_pointwise. intros s0 mo0 [Hh HRm].
  eapply mspec_fo_conseq; [exact (HMk X n (m_fds mo0) (m_fs mo0) (m_cwd mo0) Hn Hb Hc)| |].
  - intros s mo [-> ->]. split; [exact Hh| split; [reflexivity| split; reflexivity]].
  - intros r s mo (p & E & Hh' & Ef & Es & Ec). exists p. split; [exact E|]. split; [exact Hh'|].
    exact (HR mo0 mo Ef Es Ec HRm).
Qed.

Lemma free_Rc : forall X p n R, RFDc R ->
  mspec_fo (fun s mo => H ((p, n) :: X) s mo /\ R mo) (g_free_s p) (fun _ s mo => H X s mo /\ R mo).
Proof.
  intros X p n R HR. apply mspec_fo_pointwise. intros s0 mo0 [Hh HRm].
  eapply mspec_fo_conseq; [exact (HFk X p n (m_fds mo0) (m_fs mo0) (m_cwd mo0))| |].
  - intros s mo [-> ->]. split; [exact Hh| split; [reflexivity| split; reflexivity]].
  - intros u s mo (Hh' & Ef & Es & Ec). split; [exact Hh'| exact (HR mo0 mo Ef Es Ec HRm)].
Qed.

Lemma malloc_R : forall X n R, RFD R -> 1 <= n -> hsum X + n <= BUDGET -> Z.of_nat (length X) < NLIVE ->
  mspec_fo (fun s mo => H X s mo /\ R mo) (g_malloc_s n)
    (fun r s mo => exists p, r = Some p /\ H ((p, n) :: X) s mo /\ R mo).
Proof. intros X n R HR. exact (malloc_Rc X n R (RFD_c R HR)). Qed.

Lemma free_R : forall X p n R, RFD R ->
  mspec_fo (fun s mo => H ((p, n) :: X) s mo /\ R mo) (g_free_s p) (fun _ s mo => H X s mo /\ R mo).
Proof. intros X p n R HR. exact (free_Rc X p n R (RFD_c R HR)). Qed.

(** RtMFo's HM and HF *)
Lemma heap_malloc : forall X n, 1 <= n -> hsum X + n <= BUDGET -> Z.of_nat (length X) < NLIVE ->
  mspec_fo (H X) (g_malloc_s n) (fun r s mo => exists p, r = Some p /\ H ((p, n) :: X) s mo).
Proof.
  intros X n Hn Hb Hc. eapply mspec_fo_conseq; [exact (malloc_R X n (fun _ => True) (fun _ _ _ _ _ => I) Hn Hb Hc)| |].
  - intros s mo Hh. exact (conj Hh I).
  - intros r s mo (p & E & Hh & _). exists p. exact (conj E Hh).
Qed.

Lemma heap_free : forall X p n, mspec_fo (H ((p, n) :: X)) (g_free_s p) (fun _ => H X).
Proof.
  intros X p n. eapply mspec_fo_conseq; [exact (free_R X p n (fun _ => True) (fun _ _ _ _ _ => I))| |].
  - intros s mo Hh. exact (conj Hh I).
  - intros u s mo [Hh _]. exact Hh.
Qed.

(** the heap with a fact [R] of the descriptors and files beside it: RtMFo's heap laws hold of it, so its lemmas
    (bind_malloc, bind_xmalloc, bind_free, free_fo) apply at [HRf R] *)
Definition HRf (R : Model -> Prop) (Y : list (bptr * Z)) : @assn St := fun s mo => H Y s mo /\ R mo.

Lemma HRf_M : forall R, RFD R -> forall X n, 1 <= n -> hsum X + n <= BUDGET -> Z.of_nat (length X) < NLIVE ->
  mspec_fo (HRf R X) (g_malloc_s n) (fun r s mo => exists p, r = Some p /\ HRf R ((p, n) :: X) s mo).
Proof. intros R HR X n Hn Hb Hc. exact (malloc_R X n R HR Hn Hb Hc). Qed.

Lemma HRf_F : forall R, RFD R -> forall X p n, mspec_fo (HRf R ((p, n) :: X)) (g_free_s p) (fun _ => HRf R X).
Proof. intros R HR X p n. exact (free_R X p n R HR). Qed.

Lemma HRf_Mc : forall R, RFDc R -> forall X n, 1 <= n -> hsum X + n <= BUDGET -> Z.of_nat (length X) < NLIVE ->
  mspec_fo (HRf R X) (g_malloc_s n) (fun r s mo => exists p, r = Some p /\ HRf R ((p, n) :: X) s mo).
Proof. intros R HR X n Hn Hb Hc. exact (malloc_Rc X n R HR Hn Hb Hc). Qed.

Lemma HRf_Fc : forall R, RFDc R -> forall X p n, mspec_fo (HRf R ((p, n) :: X)) (g_free_s p) (fun _ => HRf R X).
Proof. intros R HR X p n. exact (free_Rc X p n R HR). Qed.

Lemma HRf_P : forall R X Y s mo, Permutation X Y -> HRf R X s mo -> HRf R Y s mo.
Proof. intros R X Y s mo HPm [Hh HRm]. exact (conj (HP X Y s mo HPm Hh) HRm). Qed.

Lemma RFD_True : RFD (fun _ => True).
Proof. intros mo mo' _ _ _. exact I. Qed.

(** zalloc_s at the Spec instance, in range: the block (its abort never reached) *)
Lemma bind_zalloc : forall {A} X n (f : bptr -> @Monad.M St A) Q,
  1 <= n -> hsum X + n <= BUDGET -> Z.of_nat (length X) < NLIVE -> (forall p, mspec_fo (H ((p, n) :: X)) (f p) Q) ->
  mspec_fo (H X) (Monad.mbind (zalloc_s n) f) Q.
Proof.
  intros A X n f Q Hn Hb Hc Hf. unfold zalloc_s.
  replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  eapply (mspec_fo_bind _ _ _ (fun a s mo => H ((a, n) :: X) s mo)).
  - apply (bind_malloc H BUDGET NLIVE heap_malloc); [lia| exact Hb| exact Hc|]. intros p. apply mspec_fo_ret. intros s mo Hh. exact Hh.
  - intros a. exact (Hf a).
Qed.

(** the same, carrying a fact of the descriptors and files *)
Lemma bind_malloc_R : forall {A} X n R (f : option bptr -> @Monad.M St A) Q, RFD R -> 1 <= n -> hsum X + n <= BUDGET ->
  Z.of_nat (length X) < NLIVE ->
  (forall p, mspec_fo (fun s mo => H ((p, n) :: X) s mo /\ R mo) (f (Some p)) Q) ->
  mspec_fo (fun s mo => H X s mo /\ R mo) (Monad.mbind (g_malloc_s n) f) Q.
Proof.
  intros A X n R f Q HR Hn Hb Hc Hf. eapply mspec_fo_bind; [exact (malloc_R X n R HR Hn Hb Hc)|].
  intros a s mo (p & -> & Hh & HRm). exact (Hf p s mo (conj Hh HRm)).
Qed.

Lemma bind_zalloc_R : forall {A} X n R (f : bptr -> @Monad.M St A) Q, RFD R ->
  1 <= n -> hsum X + n <= BUDGET -> Z.of_nat (length X) < NLIVE ->
  (forall p, mspec_fo (fun s mo => H ((p, n) :: X) s mo /\ R mo) (f p) Q) ->
  mspec_fo (fun s mo => H X s mo /\ R mo) (Monad.mbind (zalloc_s n) f) Q.
Proof.
  intros A X n R f Q HR Hn Hb Hc Hf. unfold zalloc_s.
  replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  eapply (mspec_fo_bind _ _ _ (fun a s mo => H ((a, n) :: X) s mo /\ R mo)).
  - apply (bind_malloc_R X n R); [exact HR| lia| exact Hb| exact Hc|]. intros p. apply mspec_fo_ret. intros s mo Hh. exact Hh.
  - intros a. exact (Hf a).
Qed.

(** the room an inflate stream may still take: its window, until it has one *)
Definition slack (i : istate bptr) : Z := if (length (iblocks i) =? 1)%nat then 32768 else 0.
(** unit-d (RtMFoSF r2): the same in blocks *)
Definition slackc (i : istate bptr) : Z := if (length (iblocks i) =? 1)%nat then 1 else 0.
(** the inflate stream's blocks on top of [X], within the budget and the count, with the window's room *)
Definition BNC (i : istate bptr) (X : list (bptr * Z)) : Prop :=
  hsum (iblocks i ++ X) + slack i <= BUDGET /\ Z.of_nat (length (iblocks i ++ X)) + slackc i <= NLIVE.

Lemma hsum_app : forall X Y, hsum (X ++ Y) = hsum X + hsum Y.
Proof. intros X Y. unfold hsum. induction X as [|[p n] X IH]; simpl; lia. Qed.

Lemma iask_some_nowin : forall i inb ao fl n, iask i inb ao fl = Some n -> ii_w i = None.
Proof. intros i inb ao fl n E. unfold iask in E. destruct (negb (izc_ok inb ao)); [discriminate E|]. destruct (ii_w i); [discriminate E| reflexivity]. Qed.

(** one inflate call: the answers of the reference call, related states, the window block added at the first ask,
    within the room left; a fact [R] of the descriptors and files is kept *)
Lemma icall_fo : forall X s1 s2 inb ao fl R (Q : Z * istate bptr * Z * list Z -> @assn St), RFD R ->
  RI s1 s2 -> BNC s1 X ->
  (forall a s mo, ic_obs a = ic_obs (ic_ref s2 inb ao fl) -> RI (ic_st a) (ic_st (ic_ref s2 inb ao fl)) ->
     H (iblocks (ic_st a) ++ X) s mo -> R mo -> BNC (ic_st a) X -> Q a s mo) ->
  mspec_fo (fun s mo => H (iblocks s1 ++ X) s mo /\ R mo) (zc_icall Zc s1 inb ao fl) Q.
Proof.
  intros X s1 s2 inb ao fl R Q HRf HR [Hb Hc] HQ. cbn [rzc_spec zc_icall].
  destruct (iask s1 inb ao fl) as [n|] eqn:A.
  - assert (Hn : 1 <= n <= 32768).
    { destruct (RI_ask s1 s2 inb ao fl n p0 (repeat 0 (Z.to_nat n)) HR A ltac:(apply repeat_length)) as (_ & _ & _ & Hn).
      exact Hn. }
    assert (Hw : ii_w s1 = None) by exact (iask_some_nowin s1 inb ao fl n A).
    assert (Hsl : slack s1 = 32768) by (unfold slack, iblocks; rewrite Hw; reflexivity).
    assert (Hslc : slackc s1 = 1) by (unfold slackc, iblocks; rewrite Hw; reflexivity).
    apply bind_zalloc_R; [exact HRf| lia| lia| lia|]. intros w.
    eapply (mspec_fo_bind _ _ _
      (fun wj s mo => (H ((w, n) :: iblocks s1 ++ X) s mo /\ R mo) /\ length wj = Z.to_nat n)).
    { apply mpick_fo; [lia|]. intros bs s mo Hh Hl. exact (conj Hh Hl). }
    intros wj. apply mspec_fo_ret. intros s mo [[Hh HRm] Hl].
    destruct (RI_ask s1 s2 inb ao fl n w wj HR A Hl) as (E1 & E2 & E3 & _).
    apply HQ; [exact E1| exact E2| | exact HRm|].
    + rewrite E3. apply (HP ((w, n) :: iblocks s1 ++ X)); [| exact Hh].
      rewrite <- app_assoc. cbn [app]. apply Permutation_middle.
    + assert (Hi : iblocks s1 = [(ii_s s1, SIZEOF_inflate_state)]) by (unfold iblocks; rewrite Hw; reflexivity).
      unfold BNC, slack, slackc. rewrite E3. rewrite Hi. rewrite Hsl, Hi in Hb. rewrite Hslc, Hi in Hc.
      rewrite hsum_app in Hb |- *. rewrite length_app in Hc |- *.
      unfold SIZEOF_inflate_state in *. cbn [app length Nat.eqb]. cbn [hsum fold_right snd length] in Hb, Hc |- *.
      cbn [Nat.add Nat.eqb] in *. split; lia.
  - apply mspec_fo_ret. intros s mo [Hh HRm].
    destruct (RI_noask s1 s2 inb ao fl HR A) as (E1 & E2 & E3).
    apply HQ; [exact E1| exact E2| rewrite E3; exact Hh| exact HRm|]. unfold BNC, slack, slackc. rewrite !E3.
    exact (conj Hb Hc).
Qed.

(** ** The streams, generic in what inflate's bytes are checked against

    [srr0]: the Spec run and the RtLoop run agree on the deflate stream, the inflate stream (by RI), the unread
    inputs, the inflate count and the end flag.  The comparison source is related in the assertion, by [ESR]: the
    memory mode's (a pure fact) or the file mode's (the second descriptor's offset in the model). *)
Definition srr0 (mr : mrun Zc) (r : rrun zoU) : Prop :=
  snd (m_ds Zc mr) = r_ds zoU r /\ RI (m_is Zc mr) (r_is zoU r) /\ m_din Zc mr = r_din zoU r
  /\ m_iin Zc mr = r_iin zoU r /\ m_ik Zc mr = r_ik zoU r /\ m_end Zc mr = r_end zoU r.

(** the stream invariant: the inflate blocks live on top of [X], within the budget with the window room *)
Definition INVm (mr : mrun Zc) (X : list (bptr * Z)) : @assn St := fun s mo =>
  H (iblocks (m_is Zc mr) ++ X) s mo /\ BNC (m_is Zc mr) X.

Section G.
Variable fs : rt_fs.
Variable ESR : esrc -> @msrc bptr -> Model -> Prop.
Hypothesis ESR_fd : forall e m, RFD (ESR e m).
(** the blocks under the inflate stream's: the run's own and the caller's *)
Variable X : list (bptr * Z).
(** the expect step, by mode, at the inflate blocks [I] on top of [X] *)
Hypothesis EXP : forall fuel mr r q b r' I, srr0 mr r -> expect zoU fs fuel r q = ROk (b, r') ->
  mspec_fo (fun s mo => H (I ++ X) s mo /\ ESR (r_es zoU r) (m_es Zc mr) mo) (mexpect reff Zc fuel mr q)
    (fun res s mo => fst res = b /\ srr0 (snd res) r' /\ H (I ++ X) s mo /\ ESR (r_es zoU r') (m_es Zc (snd res)) mo
                     /\ exists e, snd res = mset_es Zc mr e).

Definition INVg (mr : mrun Zc) (r : rrun zoU) : @assn St := fun s mo =>
  INVm mr X s mo /\ ESR (r_es zoU r) (m_es Zc mr) mo.

Lemma minflate_call_g : forall pl fuel mr r go mv r', srr0 mr r ->
  inflate_call zoU pl fs fuel r = ROk (go, mv, r') ->
  mspec_fo (INVg mr r) (minflate_call reff Zc pl fuel mr)
    (fun res s mo => fst (fst res) = go /\ snd (fst res) = mv /\ srr0 (snd res) r' /\ INVg (snd res) r' s mo
       /\ m_ds Zc (snd res) = m_ds Zc mr /\ m_cbuf Zc (snd res) = m_cbuf Zc mr /\ m_obuf Zc (snd res) = m_obuf Zc mr).
Proof.
  intros pl fuel mr r go mv r' HS HE. pose proof HS as (D & I & E1 & E2 & E3 & E4).
  unfold inflate_call in HE. cbv zeta in HE. rewrite <- E2, <- E3 in HE.
  change (i_call zoU) with ic_ref in HE.
  destruct (ic_ref (r_is zoU r) (m_iin Zc mr) (st_out (istep pl (m_ik Zc mr))) (st_flush (istep pl (m_ik Zc mr))))
    as [[[c1 j1] u1] o1] eqn:IC.
  unfold chk in HE. destruct ((c1 =? RZ_OK) || (c1 =? RZ_BUF_ERROR) || (c1 =? RZ_STREAM_END)) eqn:K; cbn [rbind] in HE;
    [| discriminate HE].
  unfold minflate_call. cbv zeta. cbn [reff e_bind e_ret e_abort].
  apply mspec_fo_pointwise. intros sA moA ((Hh & Hb) & HR).
  eapply mspec_fo_bind.
  { eapply mspec_fo_pre.
    - apply (icall_fo X (m_is Zc mr) (r_is zoU r) _ _ _ (ESR (r_es zoU r) (m_es Zc mr))); [apply ESR_fd| exact I| exact Hb|].
      intros a s mo Eo Ra Ha HRa Ba. exact (conj Eo (conj Ra (conj Ha (conj HRa Ba)))).
    - intros s mo [-> ->]. exact (conj Hh HR). }
  intros [[[c2 j2] u2] o2]. rewrite IC. cbn [ic_obs ic_st fst snd].
  apply mspec_fo_pointwise. intros s0 mo0 (Eo & Ra & Ha & HRa & Ba). injection Eo as -> -> ->.
  unfold mchk. rewrite K. apply bind_ret_fo.
  match type of HE with rbind (expect zoU fs fuel ?r1 o1) _ = _ =>
    destruct (expect zoU fs fuel r1 o1) as [[b r2]| |] eqn:EX; cbn [rbind] in HE; try discriminate HE end.
  injection HE as <- <- <-.
  eapply mspec_fo_bind.
  { eapply mspec_fo_pre.
    - eapply (EXP fuel _ _ o1 b r2 (iblocks j2)); [| exact EX].
      split; [exact D|]. split; [exact Ra|]. split; [exact E1|]. split; [reflexivity|]. split; [reflexivity|].
      cbn; rewrite E4; reflexivity.
    - intros s mo [-> ->]. split; [exact Ha| exact HRa]. }
  intros [g2 mr2]. apply mspec_fo_pointwise. intros s1 mo1 (Eg & Hs2 & Hh2 & HR2 & e & Emr).
  cbn [fst snd] in Eg, Hs2, Hh2, HR2, Emr.
  subst g2 mr2. apply mspec_fo_ret. intros s mo [-> ->]. cbn [fst snd].
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Hs2|].
  split; [split; [split; [exact Hh2| exact Ba]| exact HR2]|]. split; [reflexivity|]. split; reflexivity.
Qed.

(** what a stream step gives back: its answer, the run relation, the invariant, the other blocks unmoved *)
Definition POSTS {A} (x : A) (r' : rrun zoU) (mr : mrun Zc) : (A * mrun Zc) -> @assn St :=
  fun res s mo => fst res = x /\ srr0 (snd res) r' /\ INVg (snd res) r' s mo
                  /\ m_ds Zc (snd res) = m_ds Zc mr /\ m_cbuf Zc (snd res) = m_cbuf Zc mr /\ m_obuf Zc (snd res) = m_obuf Zc mr.

Lemma feed_tail_g : forall pl fuel mr1 r1 rest1 stall last b r',
  srr0 mr1 r1 ->
  (forall mr r rest stall b r', srr0 mr r -> inflate_feed zoU pl fs fuel r rest stall last = ROk (b, r') ->
      mspec_fo (INVg mr r) (minflate_feed reff Zc pl fuel mr rest stall last) (POSTS b r' mr)) ->
  (if is_nil (r_iin zoU r1) && is_nil rest1 && (negb last || r_end zoU r1) then ROk (true, r1)
   else if r_end zoU r1 then RAb A14_feed_end
   else rbind (inflate_call zoU pl fs fuel r1) (fun x => match x with (go, moved, r2) =>
        if negb go then ROk (false, r2)
        else let stall' := if moved then 0 else stall + 1 in
             if RT_STALL_MAX <? stall' then RAb A15_feed_stall else inflate_feed zoU pl fs fuel r2 rest1 stall' last end))
  = ROk (b, r') ->
  mspec_fo (INVg mr1 r1)
    (if is_nil (m_iin Zc mr1) && is_nil rest1 && (negb last || m_end Zc mr1) then e_ret reff (true, mr1)
     else if m_end Zc mr1 then e_abort reff
     else e_bind reff (minflate_call reff Zc pl fuel mr1) (fun x => match x with (go, moved, r2) =>
        if negb go then e_ret reff (false, r2)
        else let stall' := if moved then 0 else stall + 1 in
             if RT_STALL_MAX <? stall' then e_abort reff else minflate_feed reff Zc pl fuel r2 rest1 stall' last end))
    (POSTS b r' mr1).
Proof.
  intros pl fuel mr1 r1 rest1 stall last b r' HS IH HE.
  pose proof HS as (D & I & E1 & E2 & E3 & E4). rewrite <- E2, <- E4 in HE.
  destruct (is_nil (m_iin Zc mr1) && is_nil rest1 && (negb last || m_end Zc mr1)).
  - injection HE as <- <-. apply mspec_fo_ret. intros s mo Hinv.
    split; [reflexivity|]. split; [exact HS|]. split; [exact Hinv|]. split; [reflexivity|]. split; reflexivity.
  - destruct (m_end Zc mr1); [discriminate HE|].
    unfold rbind in HE.
    destruct (inflate_call zoU pl fs fuel r1) as [[[go mv] r2]| |] eqn:IC; try discriminate HE.
    cbn [reff e_bind e_ret e_abort].
    eapply mspec_fo_bind; [exact (minflate_call_g pl fuel mr1 r1 go mv r2 HS IC)|].
    intros [[g1 m1] mr2]. apply mspec_fo_pointwise.
    intros s0 mo0 (Eg & Em & HS2 & Hinv2 & Kd & Kc & Ko). cbn [fst snd] in Eg, Em, HS2, Hinv2, Kd, Kc, Ko.
    subst g1 m1. cbv beta iota.
    destruct (negb go).
    + injection HE as <- <-. apply mspec_fo_ret. intros s mo [-> ->].
      split; [reflexivity|]. split; [exact HS2|]. split; [exact Hinv2|].
      split; [exact Kd|]. split; [exact Kc| exact Ko].
    + cbv zeta in HE |- *. destruct (RT_STALL_MAX <? (if mv then 0 else stall + 1)); [discriminate HE|].
      eapply mspec_fo_conseq; [exact (IH mr2 r2 rest1 _ b r' HS2 HE)| |].
      * intros s mo [-> ->]. exact Hinv2.
      * intros res s mo (P1 & P2 & P3 & P4 & P5 & P6).
        split; [exact P1|]. split; [exact P2|]. split; [exact P3|].
        split; [congruence|]. split; congruence.
Qed.

Lemma minflate_feed_g : forall pl fuel mr r rest stall last b r', srr0 mr r ->
  inflate_feed zoU pl fs fuel r rest stall last = ROk (b, r') ->
  mspec_fo (INVg mr r) (minflate_feed reff Zc pl fuel mr rest stall last) (POSTS b r' mr).
Proof.
  intros pl. induction fuel as [|fuel IH]; intros mr r rest stall last b r' HS HE; [discriminate HE|].
  cbn [inflate_feed] in HE. cbn [minflate_feed].
  pose proof HS as (D & I & E1 & E2 & E3 & E4).
  rewrite <- E2, <- E3 in HE.
  pose proof (fun mr r rest stall b r' H1 H2 => IH mr r rest stall last b r' H1 H2) as IH'.
  destruct (m_iin Zc mr) as [|i0 iin'] eqn:Ei; destruct rest as [|c0 rest']; cbv beta iota zeta in HE |- *.
  - exact (feed_tail_g pl fuel mr r [] stall last b r' HS IH' HE).
  - set (pc := Z.to_nat (Z.min (st_in (istep pl (m_ik Zc mr))) (rlen (c0 :: rest')))) in *.
    assert (HS1 : srr0 (mset_iin Zc mr (firstn pc (c0 :: rest'))) (set_iin zoU r (firstn pc (c0 :: rest')))).
    { split; [exact D|]. split; [exact I|]. split; [exact E1|]. split; [reflexivity|]. split; [exact E3|]. exact E4. }
    eapply mspec_fo_conseq; [exact (feed_tail_g pl fuel _ _ _ stall last b r' HS1 IH' HE)| |].
    + intros s mo Hinv. exact Hinv.
    + intros res s mo (P1 & P2 & P3 & P4 & P5 & P6). exact (conj P1 (conj P2 (conj P3 (conj P4 (conj P5 P6))))).
  - exact (feed_tail_g pl fuel mr r [] stall last b r' HS IH' HE).
  - exact (feed_tail_g pl fuel mr r (c0 :: rest') stall last b r' HS IH' HE).
Qed.

Lemma minflate_drain_g : forall pl fuel mr r stall b r', srr0 mr r ->
  inflate_drain zoU pl fs fuel r stall = ROk (b, r') ->
  mspec_fo (INVg mr r) (minflate_drain reff Zc pl fuel mr stall) (POSTS b r' mr).
Proof.
  intros pl. induction fuel as [|fuel IH]; intros mr r stall b r' HS HE; [discriminate HE|].
  cbn [inflate_drain] in HE. cbn [minflate_drain].
  pose proof HS as (D & I & E1 & E2 & E3 & E4).
  destruct (RI_cnt _ _ I) as [_ To].
  change (zc_itout Zc (m_is Zc mr)) with (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.i_tout bptr (m_is Zc mr)).
  change (zc_dtin Zc (m_ds Zc mr)) with (rt_dtin (snd (m_ds Zc mr))).
  change (i_tout zoU (r_is zoU r)) with (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.i_tout bptr (r_is zoU r)) in HE.
  change (d_tin zoU (r_ds zoU r)) with (rt_dtin (r_ds zoU r)) in HE.
  rewrite To, D, E4.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.i_tout (r_is zoU r) <? rt_dtin (r_ds zoU r)).
  - destruct (r_end zoU r); [discriminate HE|].
    unfold rbind in HE.
    destruct (inflate_call zoU pl fs fuel r) as [[[go mv] r2]| |] eqn:IC; try discriminate HE.
    cbn [reff e_bind e_ret e_abort].
    eapply mspec_fo_bind; [exact (minflate_call_g pl fuel mr r go mv r2 HS IC)|].
    intros [[g1 m1] mr2]. apply mspec_fo_pointwise.
    intros s0 mo0 (Eg & Em & HS2 & Hinv2 & Kd & Kc & Ko). cbn [fst snd] in Eg, Em, HS2, Hinv2, Kd, Kc, Ko.
    subst g1 m1. cbv beta iota.
    destruct (negb go).
    + injection HE as <- <-. apply mspec_fo_ret. intros s mo [-> ->].
      split; [reflexivity|]. split; [exact HS2|]. split; [exact Hinv2|].
      split; [exact Kd|]. split; [exact Kc| exact Ko].
    + cbv zeta in HE |- *. destruct (RT_STALL_MAX <? (if mv then 0 else stall + 1)); [discriminate HE|].
      eapply mspec_fo_conseq; [exact (IH mr2 r2 _ b r' HS2 HE)| |].
      * intros s mo [-> ->]. exact Hinv2.
      * intros res s mo (P1 & P2 & P3 & P4 & P5 & P6).
        split; [exact P1|]. split; [exact P2|]. split; [exact P3|].
        split; [congruence|]. split; congruence.
  - destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.i_tout (r_is zoU r) =? rt_dtin (r_ds zoU r)); [| discriminate HE].
    injection HE as <- <-. apply mspec_fo_ret. intros s mo Hinv.
    split; [reflexivity|]. split; [exact HS|]. split; [exact Hinv|]. split; [reflexivity|]. split; reflexivity.
Qed.

(** deflate steps move the deflate stream, but not its blocks *)
Definition POSTD {A} (x : A) (r' : rrun zoU) (mr : mrun Zc) : (A * mrun Zc) -> @assn St :=
  fun res s mo => fst res = x /\ srr0 (snd res) r' /\ INVg (snd res) r' s mo
                  /\ fst (m_ds Zc (snd res)) = fst (m_ds Zc mr) /\ m_cbuf Zc (snd res) = m_cbuf Zc mr
                  /\ m_obuf Zc (snd res) = m_obuf Zc mr.

Lemma mdloop_g : forall pl fuel mr r fl room stall x r', srr0 mr r ->
  dloop zoU pl fs fuel r fl room stall = ROk (x, r') ->
  mspec_fo (INVg mr r) (mdloop reff Zc pl fuel mr fl room stall) (POSTD x r' mr).
Proof.
  intros pl. induction fuel as [|fuel IH]; intros mr r fl room stall x r' HS HE; [discriminate HE|].
  cbn [dloop] in HE. cbn [mdloop].
  pose proof HS as (D & I & E1 & E2 & E3 & E4).
  change (d_call zoU) with (D4d14.rt_dcall14 D4d14Twin.deflate14c) in HE. rewrite <- RtDeflate14.deflate_tw in HE.   (* [14] *)
  rewrite <- D, <- E1 in HE.
  destruct (D4d14.rt_dcall14 RtDeflate14.deflate (snd (m_ds Zc mr)) (m_din Zc mr) room fl) as [[[c1 d1] u1] o1] eqn:DC.
  unfold chk in HE.
  destruct ((c1 =? RZ_OK) || (c1 =? RZ_BUF_ERROR) || (c1 =? (if fl =? RZ_FINISH then RZ_STREAM_END else RZ_OK))) eqn:K;
    cbn [rbind] in HE; [| discriminate HE].
  cbn [reff e_bind e_ret e_abort].
  cbn [rzc_spec zc_dcall]. rewrite DC. cbv beta iota zeta. apply bind_ret_fo. cbv beta iota.
  unfold mchk. rewrite K. apply bind_ret_fo. cbv zeta.
  match type of HE with rbind (inflate_feed zoU pl fs fuel ?r1 o1 0 ?lst) _ = _ =>
    destruct (inflate_feed zoU pl fs fuel r1 o1 0 lst) as [[g r2]| |] eqn:IF; cbn [rbind] in HE; try discriminate HE end.
  set (mr1 := mset_ds_din Zc mr (fst (m_ds Zc mr), d1) (skipn (Z.to_nat u1) (m_din Zc mr))).
  assert (HS1 : srr0 mr1 (set_ds_din zoU r d1 (skipn (Z.to_nat u1) (m_din Zc mr)))).
  { split; [reflexivity|]. split; [exact I|]. split; [reflexivity|]. split; [exact E2|]. split; [exact E3|]. exact E4. }
  eapply mspec_fo_bind.
  { eapply mspec_fo_pre; [exact (minflate_feed_g pl fuel mr1 _ o1 0 _ g r2 HS1 IF)|].
    intros s mo Hinv. exact Hinv. }
  intros [g1 mr2]. apply mspec_fo_pointwise.
  intros s0 mo0 (Eg & HS2 & Hinv2 & Kd & Kc & Ko). cbn [fst snd] in Eg, HS2, Hinv2, Kd, Kc, Ko. subst g1.
  assert (Kd' : fst (m_ds Zc mr2) = fst (m_ds Zc mr)) by (rewrite Kd; reflexivity).
  assert (Kc' : m_cbuf Zc mr2 = m_cbuf Zc mr) by (rewrite Kc; reflexivity).
  assert (Ko' : m_obuf Zc mr2 = m_obuf Zc mr) by (rewrite Ko; reflexivity).
  pose proof HS2 as (_ & _ & F1 & _).
  destruct (negb g).
  - injection HE as <- <-. apply mspec_fo_ret. intros s mo [-> ->].
    split; [reflexivity|]. split; [exact HS2|]. split; [exact Hinv2|]. split; [exact Kd'|]. split; [exact Kc| exact Ko].
  - destruct (c1 =? RZ_STREAM_END).
    + injection HE as <- <-. apply mspec_fo_ret. intros s mo [-> ->].
      split; [reflexivity|]. split; [exact HS2|]. split; [exact Hinv2|]. split; [exact Kd'|]. split; [exact Kc| exact Ko].
    + rewrite F1.
      destruct (negb (fl =? RZ_FINISH) && is_nil (r_din zoU r2) && negb (rlen o1 =? room)).
      * injection HE as <- <-. apply mspec_fo_ret. intros s mo [-> ->].
        split; [reflexivity|]. split; [exact HS2|]. split; [exact Hinv2|]. split; [exact Kd'|]. split; [exact Kc| exact Ko].
      * cbv zeta in HE |- *.
        destruct (RT_STALL_MAX <? _); [discriminate HE|].
        eapply mspec_fo_conseq; [exact (IH mr2 r2 fl room _ x r' HS2 HE)| |].
        -- intros s mo [-> ->]. exact Hinv2.
        -- intros res s mo (P1 & P2 & P3 & P4 & P5 & P6).
           split; [exact P1|]. split; [exact P2|]. split; [exact P3|].
           split; [congruence|]. split; congruence.
Qed.

Lemma mdeflate_step_g : forall pl fuel mr r p fl room b r', srr0 mr r ->
  deflate_step zoU pl fs fuel r p fl room = ROk (b, r') ->
  mspec_fo (INVg mr r) (mdeflate_step reff Zc pl fuel mr p fl room) (POSTD b r' mr).
Proof.
  intros pl fuel mr r p fl room b r' HS HE. unfold deflate_step, rbind in HE. unfold mdeflate_step.
  destruct (dloop zoU pl fs fuel (set_din zoU r p) fl (droom fl room) 0) as [[x r2]| |] eqn:DL; try discriminate HE.
  pose proof HS as (D & I & E1 & E2 & E3 & E4).
  assert (HS0 : srr0 (mset_din Zc mr p) (set_din zoU r p)).
  { split; [exact D|]. split; [exact I|]. split; [reflexivity|]. split; [exact E2|]. split; [exact E3|]. exact E4. }
  cbn [reff e_bind e_ret].
  eapply mspec_fo_bind.
  { eapply mspec_fo_pre; [exact (mdloop_g pl fuel (mset_din Zc mr p) _ fl (droom fl room) 0 x r2 HS0 DL)|].
    intros s mo Hinv. exact Hinv. }
  intros [x1 mr2]. apply mspec_fo_pointwise.
  intros s0 mo0 (Ex & HS2 & Hinv2 & Kd & Kc & Ko). cbn [fst snd] in Ex, HS2, Hinv2, Kd, Kc, Ko. subst x1.
  destruct x.
  - injection HE as <- <-. apply mspec_fo_ret. intros s mo [-> ->].
    split; [reflexivity|]. split; [exact HS2|]. split; [exact Hinv2|]. split; [exact Kd|]. split; [exact Kc| exact Ko].
  - injection HE as <- <-. apply mspec_fo_ret. intros s mo [-> ->].
    split; [reflexivity|]. split; [exact HS2|]. split; [exact Hinv2|]. split; [exact Kd|]. split; [exact Kc| exact Ko].
  - destruct ((fl =? RZ_PARTIAL_FLUSH) || (fl =? RZ_SYNC_FLUSH) || (fl =? RZ_FULL_FLUSH)).
    + eapply mspec_fo_conseq; [exact (minflate_drain_g pl fuel mr2 r2 0 b r' HS2 HE)| |].
      * intros s mo [-> ->]. exact Hinv2.
      * intros res s mo (P1 & P2 & P3 & P4 & P5 & P6).
        assert (Kd' : fst (m_ds Zc mr2) = fst (m_ds Zc mr)) by exact Kd.
        assert (Kc' : m_cbuf Zc mr2 = m_cbuf Zc mr) by exact Kc.
        assert (Ko' : m_obuf Zc mr2 = m_obuf Zc mr) by exact Ko.
        split; [exact P1|]. split; [exact P2|]. split; [exact P3|].
        split; [rewrite P4; exact Kd'|]. split; congruence.
    + injection HE as <- <-. apply mspec_fo_ret. intros s mo [-> ->].
      split; [reflexivity|]. split; [exact HS2|]. split; [exact Hinv2|]. split; [exact Kd|]. split; [exact Kc| exact Ko].
Qed.

(** the memory loop: (run, steps, finished) *)
Definition POSTM (r' : rrun zoU) (dk' : nat) (fin' : bool) (mr : mrun Zc)
    : (mrun Zc * nat * bool) -> @assn St :=
  fun res s mo => snd (fst res) = dk' /\ snd res = fin' /\ srr0 (fst (fst res)) r' /\ INVg (fst (fst res)) r' s mo
                  /\ fst (m_ds Zc (fst (fst res))) = fst (m_ds Zc mr) /\ m_cbuf Zc (fst (fst res)) = m_cbuf Zc mr
                  /\ m_obuf Zc (fst (fst res)) = m_obuf Zc mr.

Lemma mmem_loop_g : forall pl fuel mr r data off dk fin r' dk' fin', srr0 mr r ->
  mem_loop zoU pl fs fuel r data off dk fin = ROk (r', dk', fin') ->
  mspec_fo (INVg mr r) (mmem_loop reff Zc pl fuel mr data off dk fin) (POSTM r' dk' fin' mr).
Proof.
  intros pl. induction fuel as [|fuel IH]; intros mr r data off dk fin r' dk' fin' HS HE; [discriminate HE|].
  cbn [mem_loop] in HE. cbn [mmem_loop]. cbv zeta in HE |- *.
  destruct (off <? rlen data).
  - unfold rbind in HE.
    match type of HE with context [deflate_step zoU pl fs fuel r ?p ?f ?o] =>
      destruct (deflate_step zoU pl fs fuel r p f o) as [[bb r2]| |] eqn:DS end; try discriminate HE.
    cbn [reff e_bind].
    eapply mspec_fo_bind.
    { eapply mspec_fo_pre; [exact (mdeflate_step_g pl fuel mr r _ _ _ bb r2 HS DS)|]. intros s mo Hinv. exact Hinv. }
    intros [b1 mr2]. apply mspec_fo_pointwise.
    intros s0 mo0 (Eb & HS2 & Hinv2 & Kd & Kc & Ko). cbn [fst snd] in Eb, HS2, Hinv2, Kd, Kc, Ko. cbv beta iota.
    eapply mspec_fo_conseq; [exact (IH mr2 r2 data _ _ _ r' dk' fin' HS2 HE)| |].
    + intros s mo [-> ->]. exact Hinv2.
    + intros res s mo (P1 & P2 & P3 & P4 & P5 & P6 & P7).
      split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [exact P4|].
      split; [congruence|]. split; congruence.
  - injection HE as <- <- <-. apply mspec_fo_ret. intros s mo Hinv.
    split; [reflexivity|]. split; [reflexivity|]. split; [exact HS|]. split; [exact Hinv|].
    split; [reflexivity|]. split; reflexivity.
Qed.

End G.

Lemma mstream_done_fo : forall mr r total (P : @assn St), srr0 mr r -> stream_done zoU r total = ROk tt ->
  mspec_fo P (mstream_done reff Zc mr total) (fun _ => P).
Proof.
  intros mr r total P HS HE. pose proof HS as (D & I & E1 & E2 & E3 & E4).
  destruct (RI_cnt _ _ I) as [Ti To].
  unfold stream_done in HE. unfold mstream_done.
  change (zc_dtin Zc (m_ds Zc mr)) with (rt_dtin (snd (m_ds Zc mr))).
  change (zc_dtout Zc (m_ds Zc mr)) with (rt_dtout (snd (m_ds Zc mr))).
  change (zc_itout Zc (m_is Zc mr)) with (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.i_tout bptr (m_is Zc mr)).
  change (zc_itin Zc (m_is Zc mr)) with (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.i_tin bptr (m_is Zc mr)).
  change (d_tin zoU (r_ds zoU r)) with (rt_dtin (r_ds zoU r)) in HE.
  change (d_tout zoU (r_ds zoU r)) with (rt_dtout (r_ds zoU r)) in HE.
  change (i_tout zoU (r_is zoU r)) with (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.i_tout bptr (r_is zoU r)) in HE.
  change (i_tin zoU (r_is zoU r)) with (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.i_tin bptr (r_is zoU r)) in HE.
  rewrite D, Ti, To, E2, E4.
  destruct (negb (r_end zoU r)); [discriminate HE|].
  destruct (negb (_ && _ && _)); [discriminate HE|].
  destruct (negb (is_nil (r_iin zoU r))); [discriminate HE|].
  apply mspec_fo_ret. intros s mo HPr. exact HPr.
Qed.

(** ** run_init / run_end: the run's blocks *)

(** zalloc_s at any size: the block recorded at malloc's size (n ? n : 1) *)
Definition zsz (n : Z) : Z := if n =? 0 then 1 else n.

Lemma bind_zalloc0 : forall {A} X n R (f : bptr -> @Monad.M St A) Q, RFD R ->
  0 <= n -> hsum X + zsz n <= BUDGET -> Z.of_nat (length X) < NLIVE ->
  (forall p, mspec_fo (HRf R ((p, zsz n) :: X)) (f p) Q) ->
  mspec_fo (HRf R X) (Monad.mbind (zalloc_s n) f) Q.
Proof.
  intros A X n R f Q HR Hn Hb Hc Hf. unfold zalloc_s.
  eapply (mspec_fo_bind _ _ _ (fun a => HRf R ((a, zsz n) :: X))).
  - apply (bind_malloc (HRf R) BUDGET NLIVE (HRf_M R HR)); [unfold zsz; destruct (Z.eqb_spec n 0); lia| exact Hb| exact Hc|].
    intros p.
    apply mspec_fo_ret. intros s mo Hh. exact Hh.
  - intros a. exact (Hf a).
Qed.

(** the deflate blocks, newest first (deflateEnd's free order), at malloc's sizes *)
Definition dbl (wb ml : Z) (b : option dblk) : list (bptr * Z) :=
  match b with
  | Some (b0, b1, b2, b3, b4) =>
      let '(n0, n1, n2, n3, n4) := dsizes wb ml in [(b4, zsz n4); (b3, zsz n3); (b2, zsz n2); (b1, zsz n1); (b0, zsz n0)]
  | None => []
  end.

(** the run's own blocks besides the inflate ones: the two buffers, then the deflate blocks *)
Definition RB (pl : rt_plan) (mr : mrun Zc) : list (bptr * Z) :=
  [(m_obuf Zc mr, 65536); (m_cbuf Zc mr, 65536)] ++ dbl (s_wbits (p_set pl)) (s_mem (p_set pl)) (fst (m_ds Zc mr)).

Definition DPEAK (wb ml : Z) : Z := let '(n0, n1, n2, n3, n4) := dsizes wb ml in zsz n0 + zsz n1 + zsz n2 + zsz n3 + zsz n4.

Lemma dsizes_nn : forall wb ml, let '(n0, n1, n2, n3, n4) := dsizes wb ml in
  0 <= n0 /\ 0 <= n1 /\ 0 <= n2 /\ 0 <= n3 /\ 0 <= n4.
Proof.
  intros wb ml. unfold dsizes, SIZEOF_deflate_state.
  repeat split; try lia; apply Z.mul_nonneg_nonneg; try lia; apply Z.pow_nonneg; lia.
Qed.

Lemma length_dbl : forall wb ml b, length (dbl wb ml (Some b)) = 5%nat.
Proof. intros wb ml [[[[b0 b1] b2] b3] b4]. unfold dbl. destruct (dsizes wb ml) as [[[[n0 n1] n2] n3] n4]. reflexivity. Qed.

Lemma hsum_dbl : forall wb ml b, hsum (dbl wb ml (Some b)) = DPEAK wb ml.
Proof.
  intros wb ml [[[[b0 b1] b2] b3] b4]. unfold dbl, DPEAK. destruct (dsizes wb ml) as [[[[n0 n1] n2] n3] n4].
  cbn [hsum fold_right snd]. lia.
Qed.

Lemma DPEAK_nn : forall wb ml, 0 <= DPEAK wb ml.
Proof.
  intros wb ml. unfold DPEAK. pose proof (dsizes_nn wb ml) as Hnn.
  destruct (dsizes wb ml) as [[[[n0 n1] n2] n3] n4]. unfold zsz.
  repeat match goal with |- context [?a =? 0] => destruct (a =? 0) end; lia.
Qed.

(** deflateInit2 at the Spec instance, where DhRt answers Z_OK: the five blocks, the stream *)
Lemma dinit_fo : forall X lv wb ml stg ds0 R, RFD R -> rt_dinit lv wb ml stg = (RZ_OK, ds0) ->
  hsum X + DPEAK wb ml <= BUDGET -> Z.of_nat (length X) + 5 <= NLIVE ->
  mspec_fo (HRf R X) (zc_dinit Zc lv wb ml stg)
    (fun res s mo => exists b, res = (RZ_OK, (Some b, ds0)) /\ HRf R (dbl wb ml (Some b) ++ X) s mo).
Proof.
  intros X lv wb ml stg ds0 R HR E Hb Hc. cbn [rzc_spec zc_dinit]. cbv zeta. rewrite E. cbn [fst snd]. rewrite Z.eqb_refl.
  eapply (mspec_fo_bind _ _ _ (fun b => HRf R (dbl wb ml (Some b) ++ X))).
  - unfold dalloc_s, dbl. unfold DPEAK in Hb. pose proof (dsizes_nn wb ml) as Hnn.
    destruct (dsizes wb ml) as [[[[n0 n1] n2] n3] n4]. destruct Hnn as (H0 & H1 & H2 & H3 & H4).
    assert (Z0 : 0 <= zsz n0 /\ 0 <= zsz n1 /\ 0 <= zsz n2 /\ 0 <= zsz n3 /\ 0 <= zsz n4)
      by (unfold zsz; repeat split; match goal with |- context [?a =? 0] => destruct (a =? 0) end; lia).
    cbv beta iota zeta.
    apply bind_zalloc0; [exact HR| lia| lia| lia|]. intros b0.
    apply bind_zalloc0; [exact HR| lia| rewrite hsum_cons; lia| cbn [length]; lia|]. intros b1.
    apply bind_zalloc0; [exact HR| lia| rewrite !hsum_cons; lia| cbn [length]; lia|]. intros b2.
    apply bind_zalloc0; [exact HR| lia| rewrite !hsum_cons; lia| cbn [length]; lia|]. intros b3.
    apply bind_zalloc0; [exact HR| lia| rewrite !hsum_cons; lia| cbn [length]; lia|]. intros b4.
    apply mspec_fo_ret. intros s mo Hh. exact Hh.
  - intros b. apply mspec_fo_ret. intros s mo Hh. exists b. split; [reflexivity| exact Hh].
Qed.

(** inflateInit2 at the Spec instance, at a windowBits the reference accepts: the state block and its junk *)
Lemma iinit_fo : forall X iwb R, RFD R -> iwb_okb iwb = true -> hsum X + SIZEOF_inflate_state <= BUDGET ->
  Z.of_nat (length X) < NLIVE ->
  mspec_fo (HRf R X) (zc_iinit Zc iwb)
    (fun res s mo => exists p j, res = (RZ_OK, iW j p iwb) /\ HRf R ((p, SIZEOF_inflate_state) :: X) s mo).
Proof.
  intros X iwb R HR Hok Hb Hc. cbn [rzc_spec zc_iinit].
  apply bind_zalloc0; [exact HR| unfold SIZEOF_inflate_state; lia| exact Hb| exact Hc|]. intros p.
  eapply (mspec_fo_bind _ _ _ (fun j => HRf R ((p, zsz SIZEOF_inflate_state) :: X))).
  { apply mpick_fo; [unfold SIZEOF_inflate_state; lia|]. intros bs s mo Hh _. exact Hh. }
  intros j. rewrite Hok. apply mspec_fo_ret. intros s mo Hh. exists p, j. split; [reflexivity| exact Hh].
Qed.

(** run_init: the five deflate blocks, the inflate state, the two buffers; a fact [R] of the descriptors and files
    is kept *)
Lemma mrun_init_fo_R : forall pl es k tr r0 X R, RFD R ->
  run_init zoU pl es k tr = ROk r0 ->
  hsum X + DPEAK (s_wbits (p_set pl)) (s_mem (p_set pl)) + SIZEOF_inflate_state + 2 * 65536 + 32768 <= BUDGET ->
  Z.of_nat (length X) + 9 <= NLIVE ->
  mspec_fo (HRf R X) (mrun_init reff Zc pl)
    (fun mr s mo => srr0 mr r0 /\ m_es Zc mr = MWhole [] 0 /\ INVm mr (RB pl mr ++ X) s mo /\ R mo
       /\ hsum (iblocks (m_is Zc mr) ++ RB pl mr ++ X) + slack (m_is Zc mr)
          = hsum X + DPEAK (s_wbits (p_set pl)) (s_mem (p_set pl)) + SIZEOF_inflate_state + 2 * 65536 + 32768
       /\ Z.of_nat (length (iblocks (m_is Zc mr) ++ RB pl mr ++ X)) + slackc (m_is Zc mr) = Z.of_nat (length X) + 9).
Proof.
  intros pl es k tr r0 X R HR HE Hb Hc. unfold run_init in HE. cbv zeta in HE.
  set (st := p_set pl) in *.
  change (d_init zoU) with rt_dinit in HE. change (i_init zoU) with ii_ref in HE.
  destruct (rt_dinit (s_level st) (s_wbits st) (s_mem st) (s_strategy st)) as [dret ds0] eqn:DI.
  unfold chk in HE.
  destruct ((dret =? RZ_OK) || (dret =? RZ_OK) || (dret =? RZ_OK)) eqn:K1; cbn [rbind] in HE; [| discriminate HE].
  assert (Ed : dret = RZ_OK) by (rewrite !orb_diag in K1; apply Z.eqb_eq; exact K1). subst dret.
  destruct (ii_ref (s_iwbits st)) as [iret is0] eqn:II.
  destruct ((iret =? RZ_OK) || (iret =? RZ_OK) || (iret =? RZ_OK)) eqn:K2; cbn [rbind] in HE; [| discriminate HE].
  injection HE as <-.
  assert (Ei : iret = RZ_OK) by (rewrite !orb_diag in K2; apply Z.eqb_eq; exact K2).
  unfold ii_ref in II. injection II as Ec Es. subst is0.
  assert (Hok : iwb_okb (s_iwbits st) = true) by (destruct (iwb_okb (s_iwbits st)); [reflexivity| subst iret; discriminate]).
  pose proof (DPEAK_nn (s_wbits st) (s_mem st)) as Hd0.
  unfold mrun_init. fold st. cbv zeta. cbn [reff e_bind e_ret e_abort].
  eapply mspec_fo_bind.
  { apply (dinit_fo X _ _ _ _ ds0 R HR DI); [unfold SIZEOF_inflate_state in Hb; lia| lia]. }
  intros d1. apply mspec_fo_pointwise. intros s1 mo1 (b & -> & Hh1). cbv beta iota.
  unfold mchk. rewrite K1. apply bind_ret_fo.
  eapply mspec_fo_bind.
  { eapply mspec_fo_pre; [apply (iinit_fo (dbl (s_wbits st) (s_mem st) (Some b) ++ X) _ R HR Hok)|].
    - rewrite hsum_app, hsum_dbl. unfold SIZEOF_inflate_state in *. lia.
    - rewrite length_app, length_dbl. lia.
    - intros s mo [-> ->]. exact Hh1. }
  intros i1. apply mspec_fo_pointwise. intros s2 mo2 (p & j & -> & Hh2). cbv beta iota.
  unfold mchk. rewrite Z.eqb_refl. cbn [orb]. apply bind_ret_fo.
  apply (mspec_fo_pre _ (HRf R ((p, SIZEOF_inflate_state) :: dbl (s_wbits st) (s_mem st) (Some b) ++ X)));
    [| intros s mo [-> ->]; exact Hh2].
  apply (bind_xmalloc (HRf R) BUDGET NLIVE (HRf_M R HR)); [unfold RT_PIECE_MAX; lia| |
    cbn [length]; rewrite length_app, length_dbl; lia|].
  { unfold RT_PIECE_MAX. cbn [Z.eqb Pos.eqb]. rewrite hsum_cons, hsum_app, hsum_dbl. unfold SIZEOF_inflate_state in *. lia. }
  intros cb.
  apply (bind_xmalloc (HRf R) BUDGET NLIVE (HRf_M R HR)); [unfold RT_PIECE_MAX; lia| |
    cbn [length]; rewrite length_app, length_dbl; lia|].
  { unfold RT_PIECE_MAX. cbn [Z.eqb Pos.eqb]. rewrite !hsum_cons, hsum_app, hsum_dbl. unfold SIZEOF_inflate_state in *. lia. }
  intros ob.
  apply mspec_fo_ret. intros s mo [Hh HRm]. cbn [Z.eqb Pos.eqb] in Hh.
  split.
  { split; [reflexivity|]. split; [exact (RI_init j p (s_iwbits st) Hok)|]. repeat split. }
  split; [reflexivity|].
  assert (Ib : iblocks (iW j p (s_iwbits st)) = [(p, SIZEOF_inflate_state)]) by reflexivity.
  assert (EQ : hsum (iblocks (iW j p (s_iwbits st)) ++ ([(ob, 65536); (cb, 65536)] ++ dbl (s_wbits st) (s_mem st) (Some b)) ++ X)
               + slack (iW j p (s_iwbits st))
               = hsum X + DPEAK (s_wbits st) (s_mem st) + SIZEOF_inflate_state + 2 * 65536 + 32768).
  { unfold slack. rewrite Ib. cbn [length Nat.eqb].
    rewrite hsum_app, hsum_cons. cbn [app]. rewrite !hsum_cons, hsum_app, hsum_dbl.
    change (hsum []) with 0. unfold SIZEOF_inflate_state in *. lia. }
  assert (EQc : Z.of_nat (length (iblocks (iW j p (s_iwbits st)) ++ ([(ob, 65536); (cb, 65536)]
                    ++ dbl (s_wbits st) (s_mem st) (Some b)) ++ X)) + slackc (iW j p (s_iwbits st))
                 = Z.of_nat (length X) + 9).
  { unfold slackc. rewrite Ib. cbn [length Nat.eqb]. rewrite !length_app, length_dbl. cbn [length]. lia. }
  unfold INVm, BNC, RB. cbn [m_is m_obuf m_cbuf m_ds fst]. unfold st in *.
  split; [split; [| split; lia]|]; [| split; [exact HRm| split; [exact EQ| exact EQc]]].
  rewrite Ib.
  apply (HP ((ob, 65536) :: (cb, 65536) :: (p, SIZEOF_inflate_state) :: dbl (s_wbits (p_set pl)) (s_mem (p_set pl)) (Some b) ++ X));
    [| exact Hh].
  cbn [app]. eapply perm_trans; [apply perm_skip; apply perm_swap| apply perm_swap].
Qed.

Lemma mrun_init_fo : forall pl es k tr r0 X,
  run_init zoU pl es k tr = ROk r0 ->
  hsum X + DPEAK (s_wbits (p_set pl)) (s_mem (p_set pl)) + SIZEOF_inflate_state + 2 * 65536 + 32768 <= BUDGET ->
  Z.of_nat (length X) + 9 <= NLIVE ->
  mspec_fo (H X) (mrun_init reff Zc pl)
    (fun mr s mo => srr0 mr r0 /\ m_es Zc mr = MWhole [] 0 /\ INVm mr (RB pl mr ++ X) s mo).
Proof.
  intros pl es k tr r0 X HE Hb Hc.
  eapply mspec_fo_conseq; [exact (mrun_init_fo_R pl es k tr r0 X (fun _ => True) RFD_True HE Hb Hc)| |].
  - intros s mo Hh. exact (conj Hh I).
  - intros mr s mo (P1 & P2 & P3 & _). exact (conj P1 (conj P2 P3)).
Qed.

(** run_init's comparison source is its argument *)
Lemma run_init_es : forall pl es k tr r0, run_init zoU pl es k tr = ROk r0 -> r_es zoU r0 = es.
Proof.
  intros pl es k tr r0 HE. unfold run_init in HE. cbv zeta in HE.
  match type of HE with context [d_init zoU ?a ?b ?c ?d] => destruct (d_init zoU a b c d) as [dret ds0] end.
  unfold chk in HE.
  destruct ((dret =? RZ_OK) || (dret =? RZ_OK) || (dret =? RZ_OK)); cbn [rbind] in HE; [| discriminate HE].
  match type of HE with context [i_init zoU ?a] => destruct (i_init zoU a) as [iret is0] end.
  destruct ((iret =? RZ_OK) || (iret =? RZ_OK) || (iret =? RZ_OK)); cbn [rbind] in HE; [| discriminate HE].
  injection HE as <-. reflexivity.
Qed.

Lemma perm_end : forall (I O D Y : list (bptr * Z)), Permutation (I ++ (O ++ D) ++ Y) (D ++ I ++ O ++ Y).
Proof.
  intros I O D Y. rewrite <- (app_assoc O D Y), (app_assoc I O (D ++ Y)), (app_assoc I O Y).
  apply Permutation_app_swap_app.
Qed.

(** deflateEnd's frees at the Spec instance: the five blocks, from the front *)
Lemma dfree_fo : forall wb ml b Y R, RFD R -> mspec_fo (HRf R (dbl wb ml (Some b) ++ Y)) (dfree_s b) (fun _ => HRf R Y).
Proof.
  intros wb ml [[[[b0 b1] b2] b3] b4] Y R HR. unfold dbl, dfree_s. destruct (dsizes wb ml) as [[[[n0 n1] n2] n3] n4].
  cbv beta iota. cbn [app].
  eapply (bind_free (HRf R) (HRf_F R HR) (HRf_P R)); [apply Permutation_refl|].
  eapply (bind_free (HRf R) (HRf_F R HR) (HRf_P R)); [apply Permutation_refl|].
  eapply (bind_free (HRf R) (HRf_F R HR) (HRf_P R)); [apply Permutation_refl|].
  eapply (bind_free (HRf R) (HRf_F R HR) (HRf_P R)); [apply Permutation_refl|].
  apply (free_fo (HRf R) (HRf_F R HR) (HRf_P R) _ Y b0 (zsz n0)); [apply Permutation_refl| intros s mo Hh; exact Hh].
Qed.

(** inflateEnd at the Spec instance: the window, if any, then the state; Z_OK *)
Lemma iend_fo : forall i Y R, RFD R ->
  mspec_fo (HRf R (iblocks i ++ Y)) (zc_iend Zc i) (fun r s mo => HRf R Y s mo /\ r = RZ_OK).
Proof.
  intros i Y R HR. cbn [rzc_spec zc_iend]. unfold iblocks.
  destruct (ii_w i) as [w|]; cbn [try_free_s app].
  - eapply (bind_free (HRf R) (HRf_F R HR) (HRf_P R)); [apply perm_swap|].
    eapply (bind_free (HRf R) (HRf_F R HR) (HRf_P R)); [apply Permutation_refl|].
    apply mspec_fo_ret. intros s mo Hh. split; [exact Hh| reflexivity].
  - apply bind_ret_fo.
    eapply (bind_free (HRf R) (HRf_F R HR) (HRf_P R)); [apply Permutation_refl|].
    apply mspec_fo_ret. intros s mo Hh. split; [exact Hh| reflexivity].
Qed.

(** run_end at the Spec instance, where RtLoop's run_end answers: every block of the run freed, the heap as before
    run_init; a fact [R] of the descriptors and files is kept *)
Lemma mrun_end_fo_R : forall pl mr r fin X R, RFD R -> snd (m_ds Zc mr) = r_ds zoU r -> run_end zoU r fin = ROk tt ->
  mspec_fo (fun s mo => INVm mr (RB pl mr ++ X) s mo /\ R mo) (mrun_end reff Zc mr fin) (fun _ => HRf R X).
Proof.
  intros pl mr r fin X R HR Ed HE.
  destruct mr as [[db ds] is din iin ik en es cb ob]. cbn [m_ds snd] in Ed. subst ds.
  unfold run_end in HE. cbv zeta in HE.
  change (d_end zoU (r_ds zoU r)) with (rt_dend (r_ds zoU r)) in HE.
  unfold mrun_end, INVm, RB. cbn [reff e_bind e_ret e_abort e_free m_ds m_is m_cbuf m_obuf fst].
  apply (mspec_fo_pre _ (HRf R (dbl (s_wbits (p_set pl)) (s_mem (p_set pl)) db ++ iblocks is
                                ++ [(ob, 65536); (cb, 65536)] ++ X))).
  2: { intros s mo [[Hh _] HRm]. exact (conj (HP _ _ s mo (perm_end _ _ _ _) Hh) HRm). }
  eapply (mspec_fo_bind _ _ _
    (fun d s mo => HRf R (iblocks is ++ [(ob, 65536); (cb, 65536)] ++ X) s mo /\ d = rt_dend (r_ds zoU r))).
  { cbn [rzc_spec zc_dend fst snd]. destruct db as [b|].
    - eapply mspec_fo_bind; [apply (dfree_fo _ _ _ _ R HR)|]. intros []. apply mspec_fo_ret. intros s mo Hh.
      split; [exact Hh| reflexivity].
    - apply bind_ret_fo. apply mspec_fo_ret. intros s mo Hh. split; [exact Hh| reflexivity]. }
  intros d. apply mspec_fo_pure. intros ->.
  destruct fin; unfold chk in HE.
  - destruct ((rt_dend (r_ds zoU r) =? RZ_OK) || (rt_dend (r_ds zoU r) =? RZ_OK) || (rt_dend (r_ds zoU r) =? RZ_OK))
      eqn:K1; cbn [rbind] in HE; [| discriminate HE].
    unfold mchk. rewrite K1. apply bind_ret_fo.
    eapply mspec_fo_bind; [apply (iend_fo _ _ R HR)|]. intros iret. apply mspec_fo_pure. intros ->.
    rewrite Z.eqb_refl. cbn [orb]. apply bind_ret_fo. cbn [app].
    eapply (bind_free (HRf R) (HRf_F R HR) (HRf_P R)); [apply perm_swap|].
    apply (free_fo (HRf R) (HRf_F R HR) (HRf_P R) _ X ob 65536); [apply Permutation_refl| intros s mo Hh; exact Hh].
  - destruct ((rt_dend (r_ds zoU r) =? RZ_OK) || (rt_dend (r_ds zoU r) =? RZ_DATA_ERROR)
              || (rt_dend (r_ds zoU r) =? RZ_DATA_ERROR)) eqn:K1; cbn [rbind] in HE; [| discriminate HE].
    unfold mchk. rewrite K1. apply bind_ret_fo.
    eapply mspec_fo_bind; [apply (iend_fo _ _ R HR)|]. intros iret. apply mspec_fo_pure. intros ->.
    rewrite Z.eqb_refl. cbn [orb]. apply bind_ret_fo. cbn [app].
    eapply (bind_free (HRf R) (HRf_F R HR) (HRf_P R)); [apply perm_swap|].
    apply (free_fo (HRf R) (HRf_F R HR) (HRf_P R) _ X ob 65536); [apply Permutation_refl| intros s mo Hh; exact Hh].
Qed.

Lemma mrun_end_fo : forall pl mr r fin X, snd (m_ds Zc mr) = r_ds zoU r -> run_end zoU r fin = ROk tt ->
  mspec_fo (INVm mr (RB pl mr ++ X)) (mrun_end reff Zc mr fin) (fun _ => H X).
Proof.
  intros pl mr r fin X Ed HE.
  eapply mspec_fo_conseq; [exact (mrun_end_fo_R pl mr r fin X (fun _ => True) RFD_True Ed HE)| |].
  - intros s mo Hinv. exact (conj Hinv I).
  - intros u s mo [Hh _]. exact Hh.
Qed.


(** ** The memory mode: the comparison source is the data and the offset reached, on both sides *)
Definition ESRm (e : esrc) (m : @msrc bptr) (mo : Model) : Prop :=
  exists exp off, m = MWhole exp off /\ e = ESWhole exp off.

Lemma ESRm_fd : forall e m, RFD (ESRm e m).
Proof. intros e m mo mo' _ _ Hm. exact Hm. Qed.

Lemma mexpect_m : forall fs fuel mr r q b r' Y, srr0 mr r -> expect zoU fs fuel r q = ROk (b, r') ->
  mspec_fo (fun s mo => H Y s mo /\ ESRm (r_es zoU r) (m_es Zc mr) mo) (mexpect reff Zc fuel mr q)
    (fun res s mo => fst res = b /\ srr0 (snd res) r' /\ H Y s mo /\ ESRm (r_es zoU r') (m_es Zc (snd res)) mo
                     /\ exists e, snd res = mset_es Zc mr e).
Proof.
  intros fs fuel mr r q b r' Y HS HE. apply mspec_fo_pointwise. intros s0 mo0 [Hh (exp & off & Em & Er)].
  unfold expect in HE. unfold mexpect. rewrite Er in HE. rewrite Em.
  destruct (rlen exp - off <? rlen q); [discriminate HE|].
  destruct (leqb q (firstn (length q) (skipn (Z.to_nat off) exp))); [| discriminate HE].
  injection HE as <- <-. apply mspec_fo_ret. intros s mo [-> ->].
  split; [reflexivity|]. split; [exact HS|]. split; [exact Hh|]. split.
  - exists exp, (off + rlen q). split; reflexivity.
  - eexists; reflexivity.
Qed.

(** stream_mem: where RtLoop's stream_mem answers, every forced_only path of the Spec program returns, with the heap
    as it was *)
Lemma mstream_mem_fo : forall pl fs fuel data tr tr' X,
  stream_mem zoU pl fs fuel data tr = ROk tr' ->
  hsum X + DPEAK (s_wbits (p_set pl)) (s_mem (p_set pl)) + SIZEOF_inflate_state + 2 * 65536 + 32768 <= BUDGET ->
  Z.of_nat (length X) + 9 <= NLIVE ->
  mspec_fo (H X) (mstream_mem reff Zc pl fuel data) (fun _ => H X).
Proof.
  intros pl fs fuel data tr tr' X HE Hb Hc. unfold stream_mem in HE.
  destruct (run_init zoU pl (ESWhole data 0) 0%nat tr) as [r0| |] eqn:E0; cbn [rbind] in HE; try discriminate HE.
  destruct (mem_loop zoU pl fs fuel r0 data 0 0%nat false) as [[[r1 dk] fin]| |] eqn:ML; cbn [rbind] in HE;
    try discriminate HE.
  unfold mstream_mem. cbn [reff e_bind e_ret e_abort].
  eapply mspec_fo_bind; [exact (mrun_init_fo pl _ _ _ r0 X E0 Hb Hc)|].
  intros mr0. apply mspec_fo_pointwise. intros s0 mo0 (S0 & _ & Hinv0).
  set (XR := RB pl mr0 ++ X).
  pose proof (fun fuel' mr r q b r' I => mexpect_m fs fuel' mr r q b r' (I ++ XR)) as EXPm.
  eapply mspec_fo_bind.
  { eapply mspec_fo_pre;
      [exact (mmem_loop_g fs ESRm ESRm_fd XR EXPm pl fuel (mset_es Zc mr0 (MWhole data 0)) r0 data 0 0%nat false
                r1 dk fin S0 ML)|].
    intros s mo [-> ->]. split; [exact Hinv0|].
    exists data, 0. split; [reflexivity| exact (run_init_es _ _ _ _ _ E0)]. }
  intros [[mr1 dk1] fin1]. apply mspec_fo_pointwise.
  intros s1 mo1 (Edk & Efin & S2 & Hinv1 & Kd & Kc & Ko).
  cbn [fst snd mset_es m_ds m_cbuf m_obuf] in Edk, Efin, S2, Hinv1, Kd, Kc, Ko.
  subst dk1 fin1. cbv beta iota.
  destruct fin.
  - cbn [rbind] in HE.
    eapply (mspec_fo_bind _ _ _
      (fun r2 s mo => srr0 r2 r1 /\ INVg ESRm XR r2 r1 s mo /\ fst (m_ds Zc r2) = fst (m_ds Zc mr0)
                      /\ m_cbuf Zc r2 = m_cbuf Zc mr0 /\ m_obuf Zc r2 = m_obuf Zc mr0)).
    { apply mspec_fo_ret. intros s mo [-> ->].
      split; [exact S2|]. split; [exact Hinv1|]. split; [exact Kd|]. split; [exact Kc| exact Ko]. }
    intros mr2. apply mspec_fo_pointwise. intros s2 mo2 (S3 & [Hinv3 (exp & off & Em & Er)] & Kd3 & Kc3 & Ko3).
    destruct (stream_done zoU r1 (rlen data)) as [[]| |] eqn:SD; cbn [rbind] in HE; try discriminate HE.
    eapply mspec_fo_bind; [exact (mstream_done_fo mr2 r1 (rlen data) _ S3 SD)|].
    intros [].
    pose proof S3 as (Dq & _).
    rewrite Er in HE. rewrite Em. cbv beta iota.
    destruct (off =? rlen data) eqn:EO; cbn [rbind] in HE; [| discriminate HE].
    apply bind_ret_fo.
    destruct (run_end zoU r1 true) as [[]| |] eqn:RE; cbn [rbind] in HE; try discriminate HE.
    assert (ERB : RB pl mr2 = RB pl mr0) by (unfold RB; rewrite Kd3, Kc3, Ko3; reflexivity).
    eapply mspec_fo_pre; [exact (mrun_end_fo pl mr2 r1 true X Dq RE)|].
    intros s mo [-> ->]. rewrite ERB. exact Hinv3.
  - match type of HE with context [deflate_step zoU pl fs fuel r1 ?p ?f ?o] =>
      destruct (deflate_step zoU pl fs fuel r1 p f o) as [[bb r2]| |] eqn:DS end; cbn [rbind] in HE; try discriminate HE.
    eapply (mspec_fo_bind _ _ _
      (fun mr2 s mo => srr0 mr2 r2 /\ INVg ESRm XR mr2 r2 s mo /\ fst (m_ds Zc mr2) = fst (m_ds Zc mr0)
                       /\ m_cbuf Zc mr2 = m_cbuf Zc mr0 /\ m_obuf Zc mr2 = m_obuf Zc mr0)).
    { eapply mspec_fo_bind.
      { eapply mspec_fo_pre;
          [exact (mdeflate_step_g fs ESRm ESRm_fd XR EXPm pl fuel mr1 r1 _ _ _ bb r2 S2 DS)|].
        intros s mo [-> ->]. exact Hinv1. }
      intros [b2 mr2]. cbv beta iota. apply mspec_fo_ret. intros s mo (_ & S3 & Hinv3 & Kd3 & Kc3 & Ko3).
      cbn [fst snd] in S3, Hinv3, Kd3, Kc3, Ko3.
      split; [exact S3|]. split; [exact Hinv3|]. split; [congruence|]. split; congruence. }
    intros mr2. apply mspec_fo_pointwise. intros s2 mo2 (S3 & [Hinv3 (exp & off & Em & Er)] & Kd3 & Kc3 & Ko3).
    destruct (stream_done zoU r2 (rlen data)) as [[]| |] eqn:SD; cbn [rbind] in HE; try discriminate HE.
    eapply mspec_fo_bind; [exact (mstream_done_fo mr2 r2 (rlen data) _ S3 SD)|].
    intros [].
    pose proof S3 as (Dq & _).
    rewrite Er in HE. rewrite Em. cbv beta iota.
    destruct (off =? rlen data) eqn:EO; cbn [rbind] in HE; [| discriminate HE].
    apply bind_ret_fo.
    destruct (run_end zoU r2 true) as [[]| |] eqn:RE; cbn [rbind] in HE; try discriminate HE.
    assert (ERB : RB pl mr2 = RB pl mr0) by (unfold RB; rewrite Kd3, Kc3, Ko3; reflexivity).
    eapply mspec_fo_pre; [exact (mrun_end_fo pl mr2 r2 true X Dq RE)|].
    intros s mo [-> ->]. rewrite ERB. exact Hinv3.
Qed.

(** ** The memory mode at the top *)

(** the room the memory mode needs above [X]: oneshot's (when it runs) and the stream's *)
Definition MEMB (pl : rt_plan) (n : Z) (X : list (bptr * Z)) : Prop :=
  (n <= RT_INPUT_CAP -> 0 <= rt_cbound n /\ hsum X + (rt_cbound n + 1) + (n + 1) + C2PEAK + U2PEAK <= BUDGET)
  /\ hsum X + DPEAK (s_wbits (p_set pl)) (s_mem (p_set pl)) + SIZEOF_inflate_state + 2 * 65536 + 32768 <= BUDGET
  /\ Z.of_nat (length X) + 9 <= NLIVE.

Lemma moneshot_fo_u : forall pl data X, oneshot zoU pl data = ROk tt -> MEMB pl (rlen data) X ->
  mspec_fo (H X) (moneshot reff Zc pl data) (fun _ => H X).
Proof.
  intros pl data X HO [Hm [_ Hc9]].
  destruct (RT_INPUT_CAP <? rlen data) eqn:C.
  - unfold moneshot. cbv zeta. rewrite C. apply mspec_fo_ret. intros s mo Hh. exact Hh.
  - apply Z.ltb_ge in C. destruct (Hm C) as [Hc Hb].
    apply (moneshot_fo H BUDGET NLIVE heap_malloc heap_free HP cu u2win zoU);
      [intros; reflexivity| intros; reflexivity| intros; reflexivity| exact HO| exact Hc| exact Hb| lia|].
    intros s mo Hh. exact Hh.
Qed.

(** LLVMFuzzerTestOneInput where the plan reads from the buffer: where RtLoop's entry answers at zoU, every
    forced_only path of the Spec program returns 0, with the heap as it was *)
Theorem rt_fuzz_one_mem_fo : forall fs fuel d tr X,
  p_file (fst (plan_decode d)) = false -> rtl_entry zoU fs fuel d = ROk tr ->
  MEMB (fst (plan_decode d)) (rlen (snd (plan_decode d))) X ->
  mspec_fo (H X) (rt_fuzz_one reff Zc fuel d) (fun r s mo => H X s mo /\ r = 0).
Proof using All.
  intros fs fuel d tr X Hf HE Hb. unfold rtl_entry in HE. unfold rt_fuzz_one.
  destruct (plan_decode d) as [pl rest]. cbn [fst snd] in Hf, Hb. cbv beta iota in HE |- *.
  rewrite Hf in HE |- *. cbv beta iota in HE |- *.
  destruct (oneshot zoU pl rest) as [[]| |] eqn:HO; cbn [rbind] in HE; try discriminate HE.
  cbn [reff e_bind e_ret].
  eapply mspec_fo_bind.
  { eapply mspec_fo_bind; [exact (moneshot_fo_u pl rest X HO Hb)|].
    intros []. exact (mstream_mem_fo pl fs fuel rest [] tr X HE (proj1 (proj2 Hb)) (proj2 (proj2 Hb))). }
  intros []. apply mspec_fo_ret. intros s mo Hh. split; [exact Hh| reflexivity].
Qed.

(** lps #2049 (the harness's v6 file pass; declared here, after the memory mode, so that its theorems keep their
    hypotheses): the heap carries the good stat pins (RtMNodes.PINS), keeps a stat pin that keeps them (fstat's
    answer), and keeps a device descriptor's dropped pin (the device open's) *)
(** the file mode's descriptor laws, also declared after the memory mode (which makes no descriptor change, so its
    theorems need no such law, and a heap that also fixes the descriptor table can ride it): the heap carries lps's
    invariant, and survives a descriptor change that keeps it *)
Hypothesis HMI : forall Y s mo, H Y s mo -> minv mo /\ m_halted mo = None.
Hypothesis HFDm : forall Y s mo fds, H Y s mo -> minv (with_fds fds mo) -> H Y s (with_fds fds mo).
Hypothesis HPIN : forall Y s mo, H Y s mo -> PINS mo.
Hypothesis HSTP : forall Y s mo id sp, H Y s mo -> PINS (with_statpin id sp mo) -> H Y s (with_statpin id sp mo).
Hypothesis HUNP : forall Y s mo n, H Y s mo -> H Y s (with_fd_unpinned n mo).

(** ** The file mode: one regular file, read through two descriptors (lps #2049: the file is an inode [ino] of the
    files [F], its bytes [Fs.fs_ino_data F ino]; both descriptors hold that inode) *)
Section File.
Variable F : Fs.Fs.
Variable ino : Fs.ino.
Definition data : list byte := fs_ino_data F ino.
Definition dZ : list Z := map bv_unsigned data.
Definition fsR : rt_fs := mkFs (RFReg dZ) (fun _ => false).

(** a descriptor reading the file at [off] *)
Definition FDRr (mo : Model) (fdw : word) (off : Z) : Prop :=
  m_fs mo = F /\ 0 <= off <= Z.of_nat (length data)
  /\ exists w, fd_lookup (m_fds mo) fdw = Some (FdFile ino w) /\ bv_unsigned w = off.

Lemma map_rd_bytes : forall w want, 0 <= want < 2 ^ 64 ->
  map bv_unsigned (rd_bytes data w want) = firstn (Z.to_nat want) (skipn (Z.to_nat (bv_unsigned w)) dZ).
Proof.
  intros w want Hw. unfold rd_bytes, dZ. rewrite file_read_unguarded. unfold word_to_nat.
  rewrite unsigned_lit by exact Hw. rewrite skipn_map, firstn_map. reflexivity.
Qed.

(** read(fd, buf, want) on a descriptor reading the file: RtLoop's fs_read answer.  Past lps's position cap both
    answer None (-EINVAL; RtLoop's guard, window IH); otherwise the bytes, the descriptor moves by their count, every
    other descriptor and the files stay, and the heap does not see it *)
Lemma read_reg_fo : forall fd buf want off k (P : @assn St) (Q : option (list Z) -> @assn St),
  1 <= want <= RT_PIECE_MAX ->
  (forall s mo, P s mo -> FDRr mo (Z_to_bv 64 fd) off /\
     (fs_read fsR k off want = None -> Q None s mo) /\
     forall mo' bs, fs_read fsR k off want = Some bs -> m_fs mo' = m_fs mo ->
       (forall g, bv_eqb (Z_to_bv 64 fd) g = false -> fd_lookup (m_fds mo') g = fd_lookup (m_fds mo) g) ->
       (forall Y, H Y s mo -> H Y s mo') -> FDRr mo' (Z_to_bv 64 fd) (off + rlen bs) -> Q (Some bs) s mo') ->
  mspec_fo P (s_read fd buf want) Q.
Proof.
  intros fd buf want off k P Q Hw HP0.
  apply mspec_fo_pointwise. intros s0 mo0 HPs.
  destruct (HP0 s0 mo0 HPs) as ((Efs & Hoff & w & Ew & Uw) & HN & HQ).
  assert (Hw' : 0 <= want < 2 ^ 64) by (unfold RT_PIECE_MAX in Hw; lia).
  destruct (rw_pos_einvalb w want) eqn:EP.
  - apply s_read_einval_fo. intros s mo [-> ->]. exists ino, w. split; [exact Ew|]. split; [exact EP|].
    apply HN. unfold fs_read, fsR. cbn [fs_fail fs_file]. unfold rw_pos_einvalb in EP. rewrite Uw in EP. rewrite EP.
    reflexivity.
  - assert (EP' : off + want <= 2 ^ 63 - 1)
      by (unfold rw_pos_einvalb in EP; apply Z.ltb_ge in EP; rewrite Uw in EP; exact EP).
    apply s_read_fo. intros s mo [-> ->].
    split; [exact Hw'|].
    exists ino, w, data. split; [exact Ew|]. split; [rewrite Efs; reflexivity|]. split; [exact EP|].
    assert (Lb' : Z.of_nat (length (rd_bytes data w want))
                  = Z.of_nat (length (firstn (Z.to_nat want) (skipn (Z.to_nat off) dZ)))).
    { rewrite <- Uw, <- (map_rd_bytes w want Hw'), length_map. reflexivity. }
    rewrite (map_rd_bytes w want Hw'), Uw.
    set (bs := firstn (Z.to_nat want) (skipn (Z.to_nat off) dZ)) in *.
    assert (Lb : Z.of_nat (length bs) <= Z.of_nat (length data) - off).
    { unfold bs, dZ. rewrite length_firstn, length_skipn, length_map. lia. }
    assert (Lbw : Z.of_nat (length bs) <= want) by (unfold bs; rewrite length_firstn; lia).
    apply HQ.
    + unfold fs_read, fsR. cbn [fs_fail fs_file].
      replace (2 ^ 63 - 1 <? off + want) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
    + apply m_fs_with_fds.
    + intros g Eg. rewrite m_fds_with_fds, fd_lookup_insert, Eg. reflexivity.
    + intros Y Hh. apply HFDm; [exact Hh|]. destruct (HMI _ _ _ Hh) as [Hmi _].
      exact (minv_update_file _ _ _ _ _ Hmi Ew).
    + split; [rewrite m_fs_with_fds; exact Efs|]. split; [unfold rlen; lia|].
      exists (w + len_word (rd_bytes data w want))%bv. split.
      * rewrite m_fds_with_fds, fd_lookup_insert, (@bv_eqb_refl 64). reflexivity.
      * rewrite bv_add_unsigned. unfold len_word. rewrite unsigned_lit by lia.
        rewrite Lb', Uw. unfold rlen. apply bv_wrap_small. change (bv_modulus 64) with (2 ^ 64). lia.
Qed.

Lemma FDRr_fd : forall mo mo' fdw off, m_fs mo' = m_fs mo ->
  fd_lookup (m_fds mo') fdw = fd_lookup (m_fds mo) fdw -> FDRr mo fdw off -> FDRr mo' fdw off.
Proof.
  intros mo mo' fdw off Es Ef (E1 & E2 & w & Ew & Uw). split; [congruence|]. split; [exact E2|].
  exists w. split; [congruence| exact Uw].
Qed.

(** the two descriptors, fd1 (deflate's input) and fd2 (the check), and the check buffer [eb] *)
Section Fds.
Variable fd1 fd2 : Z.
Hypothesis Hfd12 : bv_eqb (Z_to_bv 64 fd2) (Z_to_bv 64 fd1) = false.
Hypothesis Hfd21 : bv_eqb (Z_to_bv 64 fd1) (Z_to_bv 64 fd2) = false.
Variable eb : bptr.
(** lps #2049: the table the run started with, [K2]; every descriptor but fd1 and fd2 keeps its entry *)
Variable K2 : list (word * FdEntry).

Definition OTH (mo : Model) : Prop :=
  forall g, bv_eqb (Z_to_bv 64 fd1) g = false -> bv_eqb (Z_to_bv 64 fd2) g = false -> fd_lookup (m_fds mo) g = fd_lookup K2 g.

Lemma OTH_fd : forall mo mo', m_fds mo' = m_fds mo -> OTH mo -> OTH mo'.
Proof. intros mo mo' E HO g E1 E2. rewrite E. exact (HO g E1 E2). Qed.

Lemma OTH_rd1 : forall mo mo', OTH mo ->
  (forall g, bv_eqb (Z_to_bv 64 fd1) g = false -> fd_lookup (m_fds mo') g = fd_lookup (m_fds mo) g) -> OTH mo'.
Proof. intros mo mo' HO Eo g E1 E2. rewrite (Eo g E1). exact (HO g E1 E2). Qed.

Lemma OTH_rd2 : forall mo mo', OTH mo ->
  (forall g, bv_eqb (Z_to_bv 64 fd2) g = false -> fd_lookup (m_fds mo') g = fd_lookup (m_fds mo) g) -> OTH mo'.
Proof. intros mo mo' HO Eo g E1 E2. rewrite (Eo g E2). exact (HO g E1 E2). Qed.

(** the file mode's comparison             at [off1]; fd2 at the RtLoop offset, the same buffer on both sides *)
Definition ESRf (off1 : Z) (e : esrc) (m : @msrc bptr) (mo : Model) : Prop :=
  FDRr mo (Z_to_bv 64 fd1) off1 /\ OTH mo
  /\ exists off2 buf, e = ESFile off2 buf /\ m = MFile fd2 eb buf /\ FDRr mo (Z_to_bv 64 fd2) off2.

Lemma ESRf_fd : forall off1 e m, RFD (ESRf off1 e m).
Proof.
  intros off1 e m mo mo' Ef Es (F1 & HO & off2 & buf & Ee & Em & F2).
  split; [exact (FDRr_fd mo mo' _ _ Es (f_equal (fun l => fd_lookup l _) Ef) F1)|].
  split; [intros g E1 E2; rewrite Ef; exact (HO g E1 E2)|].
  exists off2, buf. split; [exact Ee|]. split; [exact Em|].
  exact (FDRr_fd mo mo' _ _ Es (f_equal (fun l => fd_lookup l _) Ef) F2).
Qed.

Lemma mrun_eta : forall mr : mrun Zc, mr = mset_es Zc mr (m_es Zc mr).
Proof. intros [ds is din iin ik en es cb ob]. reflexivity. Qed.

(** the streaming-file expect: read fd2 into [eb] in pieces, compare *)
Lemma mexpect_file_f : forall XR n0, In (eb, n0) XR -> forall off1 fuel mr r q b r' I, srr0 mr r ->
  expect_file zoU fsR fuel r q = ROk (b, r') ->
  mspec_fo (fun s mo => H (I ++ XR) s mo /\ ESRf off1 (r_es zoU r) (m_es Zc mr) mo) (mexpect_file reff Zc fuel mr q)
    (fun res s mo => fst res = b /\ srr0 (snd res) r' /\ H (I ++ XR) s mo /\ ESRf off1 (r_es zoU r') (m_es Zc (snd res)) mo
                     /\ exists e, snd res = mset_es Zc mr e).
Proof.
  intros XR n0 Hin off1. induction fuel as [|fuel IH]; intros mr r q b r' I HS HE; [discriminate HE|].
  cbn [expect_file] in HE. cbn [mexpect_file].
  destruct q as [|q0 q'].
  - injection HE as <- <-. apply mspec_fo_ret. intros s mo [Hh HR].
    split; [reflexivity|]. split; [exact HS|]. split; [exact Hh|]. split; [exact HR|].
    exists (m_es Zc mr). apply mrun_eta.
  - apply mspec_fo_pointwise. intros s0 mo0 [Hh0 (F1 & HO & off2 & buf & Er & Em & F2)].
    rewrite Er in HE. rewrite Em. cbv beta iota zeta in HE |- *.
    destruct buf as [|c0 buf'].
    + assert (Hw : 1 <= Z.min (rlen (q0 :: q')) RT_PIECE_MAX <= RT_PIECE_MAX)
        by (unfold rlen, RT_PIECE_MAX; cbn [length]; lia).
      set (want := Z.min (rlen (q0 :: q')) RT_PIECE_MAX) in *.
      cbn [reff e_bind e_read e_ret e_abort].
      eapply (mspec_fo_bind _ _ _
        (fun got s mo => got = fs_read fsR (r_k zoU r) off2 want /\ H (I ++ XR) s mo
           /\ FDRr mo (Z_to_bv 64 fd1) off1 /\ OTH mo
           /\ FDRr mo (Z_to_bv 64 fd2) (match got with Some bs => off2 + rlen bs | None => off2 end))).
      { apply (read_reg_fo fd2 eb want off2 (r_k zoU r)); [exact Hw|].
        intros s mo [-> ->].
        split; [exact F2|]. split.
        - intros EN. split; [symmetry; exact EN|]. split; [exact Hh0|]. split; [exact F1| split; [exact HO| exact F2]].
        - intros mo' bs EB Es Eo HT F2'. split; [symmetry; exact EB|]. split; [exact (HT _ Hh0)|].
          split; [exact (FDRr_fd mo0 mo' _ _ Es (Eo _ Hfd12) F1)|].
          split; [exact (OTH_rd2 mo0 mo' HO Eo)| exact F2']. }
      intros got. apply mspec_fo_pointwise. intros s1 mo1 (Eg & Hh1 & F1' & HO' & F2').
      destruct (fs_read fsR (r_k zoU r) off2 want) as [bs|] eqn:FR; subst got.
      * destruct (rlen bs =? 0) eqn:Z0; [discriminate HE|].
        eapply mspec_fo_conseq; [eapply (IH _ _ _ b r' I); [| exact HE]; exact HS| |].
        -- intros s mo [-> ->]. split; [exact Hh1|]. split; [exact F1'|]. split; [exact HO'|].
           exists (off2 + rlen bs), bs. split; [reflexivity|]. split; [reflexivity| exact F2'].
        -- intros res s mo (P1 & P2 & P3 & P4 & e & P5).
           split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [exact P4|].
           exists e. exact P5.
      * injection HE as <- <-. apply mspec_fo_ret. intros s mo [-> ->].
        split; [reflexivity|]. split; [exact HS|]. split; [exact Hh1|].
        split; [split; [exact F1'|]; split; [exact HO'|]; exists off2, []; split; [exact Er|]; split; [exact Em| exact F2']|].
        exists (m_es Zc mr). apply mrun_eta.
    + destruct (leqb (firstn (Nat.min (length (c0 :: buf')) (length (q0 :: q'))) (q0 :: q'))
                     (firstn (Nat.min (length (c0 :: buf')) (length (q0 :: q'))) (c0 :: buf'))) eqn:LQ;
        [| discriminate HE].
      eapply mspec_fo_conseq; [eapply (IH _ _ _ b r' I); [| exact HE]; exact HS| |].
      * intros s mo [-> ->]. split; [exact Hh0|]. split; [exact F1|]. split; [exact HO|].
        exists off2, (skipn (Nat.min (length (c0 :: buf')) (length (q0 :: q'))) (c0 :: buf')).
        split; [reflexivity|]. split; [reflexivity| exact F2].
      * intros res s mo (P1 & P2 & P3 & P4 & e & P5).
        split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [exact P4|].
        exists e. exact P5.
Qed.

(** the expect step of the file mode, in the form the generic stream lemmas take (their EXP) *)
Lemma mexpect_f : forall XR n0, In (eb, n0) XR -> forall off1 fuel mr r q b r' I, srr0 mr r ->
  expect zoU fsR fuel r q = ROk (b, r') ->
  mspec_fo (fun s mo => H (I ++ XR) s mo /\ ESRf off1 (r_es zoU r) (m_es Zc mr) mo) (mexpect reff Zc fuel mr q)
    (fun res s mo => fst res = b /\ srr0 (snd res) r' /\ H (I ++ XR) s mo /\ ESRf off1 (r_es zoU r') (m_es Zc (snd res)) mo
                     /\ exists e, snd res = mset_es Zc mr e).
Proof.
  intros XR n0 Hin off1 fuel mr r q b r' I HS HE. apply mspec_fo_pointwise. intros s0 mo0 [Hh0 HR0].
  pose proof HR0 as (_ & _ & off2 & buf & Er & Em & _).
  unfold expect in HE. unfold mexpect. rewrite Er in HE. rewrite Em. cbv beta iota in HE |- *.
  eapply mspec_fo_pre; [exact (mexpect_file_f XR n0 Hin off1 fuel mr r q b r' I HS HE)|].
  intros s mo [-> ->]. exact (conj Hh0 HR0).
Qed.

(** stream_file's loop over fd1: read a piece into [rbuf], deflate it (the last, empty read: finish) *)
(** RtLoop fs_read refuses a read past 2^63 - 1, so a read that succeeds stays below it (r2,             the
    counters of RtMProg r2 mfile_loop wrap mod 2^64, which is the identity under this cap) *)
Lemma fs_read_cap : forall k off want bs, 0 <= want -> fs_read fsR k off want = Some bs ->
  off + want <= 2 ^ 63 - 1 /\ rlen bs <= want.
Proof.
  intros k off want bs Hw E. unfold fs_read in E.
  destruct (fs_fail fsR k); [discriminate E|].
  destruct (2 ^ 63 - 1 <? off + want) eqn:C; [discriminate E|]. apply Z.ltb_ge in C.
  destruct (fs_file fsR); try discriminate E. injection E as <-.
  split; [lia|]. unfold rlen. rewrite length_firstn. lia.
Qed.

Lemma mfile_loop_f : forall pl XR ne nr rbuf, In (eb, ne) XR -> In (rbuf, nr) XR ->
  (forall k, 1 <= st_in (dstep pl k) <= RT_PIECE_MAX) ->
  forall fuel mr r off1 total dk go r' total', srr0 mr r ->
  Z.of_nat dk <= off1 <= 2 ^ 63 - 1 -> 0 <= total <= off1 ->
  file_loop zoU pl fsR fuel r off1 total dk = ROk (go, r', total') ->
  mspec_fo (INVg (ESRf off1) XR mr r) (mfile_loop reff Zc pl fuel mr fd1 rbuf total dk)
    (fun res s mo => fst (fst res) = go /\ snd res = total' /\ srr0 (snd (fst res)) r'
       /\ (exists off1', INVg (ESRf off1') XR (snd (fst res)) r' s mo)
       /\ fst (m_ds Zc (snd (fst res))) = fst (m_ds Zc mr) /\ m_cbuf Zc (snd (fst res)) = m_cbuf Zc mr
       /\ m_obuf Zc (snd (fst res)) = m_obuf Zc mr).
Proof.
  intros pl XR ne nr rbuf Hine Hinr Hst.
  induction fuel as [|fuel IH]; intros mr r off1 total dk go r' total' HS Hdk Htot HE; [discriminate HE|].
  cbn [file_loop] in HE. cbn [mfile_loop]. cbv zeta in HE |- *.
  (* r2: the step slot index wraps mod 2^64, the identity below the file cap *)
  assert (Ek : Z.to_nat (Z.of_nat dk mod 2 ^ 64) = dk) by (rewrite Z.mod_small by lia; apply Nat2Z.id).
  rewrite Ek.
  cbn [reff e_bind e_read e_ret e_abort].
  apply mspec_fo_pointwise. intros s0 mo0 [[Hh0 Hb0] HR0].
  pose proof HR0 as (F1 & HO & HR2).
  eapply (mspec_fo_bind _ _ _
    (fun got s mo => got = fs_read fsR (r_k zoU r) off1 (st_in (dstep pl dk)) /\ INVm mr XR s mo
       /\ ESRf (match got with Some bs => off1 + rlen bs | None => off1 end) (r_es zoU r) (m_es Zc mr) mo)).
  { apply (read_reg_fo fd1 rbuf (st_in (dstep pl dk)) off1 (r_k zoU r)); [exact (Hst dk)|].
    intros s mo [-> ->].
    split; [exact F1|]. split.
    - intros EN. split; [symmetry; exact EN|]. split; [exact (conj Hh0 Hb0)| exact HR0].
    - intros mo' bs EB Es Eo HT F1'. split; [symmetry; exact EB|]. split; [exact (conj (HT _ Hh0) Hb0)|].
      split; [exact F1'|]. split; [exact (OTH_rd1 mo0 mo' HO Eo)|]. destruct HR2 as (off2 & buf & Ee & Emm & F2).
      exists off2, buf. split; [exact Ee|]. split; [exact Emm|].
      exact (FDRr_fd mo0 mo' _ _ Es (Eo _ Hfd21) F2). }
  intros got. apply mspec_fo_pointwise. intros s1 mo1 (Eg & Hinv1 & HR1).
  destruct (fs_read fsR (r_k zoU r) off1 (st_in (dstep pl dk))) as [bs|] eqn:FR; subst got.
  - set (r1 := add_ev zoU r (EvRead 1 (st_in (dstep pl dk)) (rlen bs))) in *.
    pose proof (fun fuel' mr' ra q b' rb I => mexpect_f XR ne Hine (off1 + rlen bs) fuel' mr' ra q b' rb I) as EXPf.
    destruct (rlen bs =? 0) eqn:Z0.
    + unfold rbind in HE.
      destruct (deflate_step zoU pl fsR fuel r1 [] RZ_FINISH (st_out (dstep pl dk))) as [[g2 r2]| |] eqn:DS;
        try discriminate HE.
      injection HE as <- <- <-.
      eapply mspec_fo_bind.
      { eapply mspec_fo_pre;
          [exact (mdeflate_step_g fsR (ESRf (off1 + rlen bs)) (ESRf_fd _) XR EXPf pl fuel mr r1 _ _ _ g2 r2 HS DS)|].
        intros s mo [-> ->]. exact (conj Hinv1 HR1). }
      intros [g3 mr3]. apply mspec_fo_pointwise. intros s2 mo2 (Eg3 & HS3 & Hinv3 & Kd & Kc & Ko).
      cbn [fst snd] in Eg3, HS3, Hinv3, Kd, Kc, Ko. subst g3. cbv beta iota.
      apply mspec_fo_ret. intros s mo [-> ->]. cbn [fst snd].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact HS3|].
      split; [exists (off1 + rlen bs); exact Hinv3|]. split; [exact Kd|]. split; [exact Kc| exact Ko].
    + (* r2: the running total wraps mod 2^64, the identity below the file cap *)
      pose proof (Hst dk) as Hw. apply Z.eqb_neq in Z0.
      destruct (fs_read_cap (r_k zoU r) off1 (st_in (dstep pl dk)) bs ltac:(lia) FR) as (Cap & Lb).
      assert (Lb0 : 0 <= rlen bs) by (unfold rlen; lia).
      rewrite (Z.mod_small (total + rlen bs) (2 ^ 64)) by lia.
      (* RtMProg r3 (          ,           s2b): the guard is dead here, below the file cap *)
      replace (2 ^ 63 - 1 <? total + rlen bs) with false by (symmetry; apply Z.ltb_ge; lia).
      unfold rbind in HE.
      destruct (deflate_step zoU pl fsR fuel r1 bs (st_flush (dstep pl dk)) (st_out (dstep pl dk))) as [[g2 r2]| |] eqn:DS;
        try discriminate HE.
      eapply mspec_fo_bind.
      { eapply mspec_fo_pre;
          [exact (mdeflate_step_g fsR (ESRf (off1 + rlen bs)) (ESRf_fd _) XR EXPf pl fuel mr r1 _ _ _ g2 r2 HS DS)|].
        intros s mo [-> ->]. exact (conj Hinv1 HR1). }
      intros [g3 mr3]. apply mspec_fo_pointwise. intros s2 mo2 (Eg3 & HS3 & Hinv3 & Kd & Kc & Ko).
      cbn [fst snd] in Eg3, HS3, Hinv3, Kd, Kc, Ko. subst g3. cbv beta iota in HE |- *.
      destruct g2.
      * assert (Hdk' : Z.of_nat (S dk) <= off1 + rlen bs <= 2 ^ 63 - 1) by lia.
        assert (Htot' : 0 <= total + rlen bs <= off1 + rlen bs) by lia.
        eapply mspec_fo_conseq; [exact (IH mr3 r2 _ _ _ go r' total' HS3 Hdk' Htot' HE)| |].
        -- intros s mo [-> ->]. exact Hinv3.
        -- intros res s mo (P1 & P2 & P3 & P4 & P5 & P6 & P7).
           split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [exact P4|].
           split; [congruence|]. split; congruence.
      * injection HE as <- <- <-. apply mspec_fo_ret. intros s mo [-> ->]. cbn [fst snd].
        split; [reflexivity|]. split; [reflexivity|]. split; [exact HS3|].
        split; [exists (off1 + rlen bs); exact Hinv3|]. split; [exact Kd|]. split; [exact Kc| exact Ko].
  - injection HE as <- <- <-. apply mspec_fo_ret. intros s mo [-> ->]. cbn [fst snd].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact HS|].
    split; [exists off1; exact (conj Hinv1 HR1)|]. split; [reflexivity|]. split; reflexivity.
Qed.

(** after the loop, when it ended GO: stream_done, the check buffer empty, and one more read of fd2 at end of file *)
Lemma mfile_tail_f : forall XR ne, In (eb, ne) XR -> forall off1 mr r total fin r', srr0 mr r ->
  file_tail zoU fsR r total = ROk (fin, r') ->
  mspec_fo (INVg (ESRf off1) XR mr r) (mfile_tail reff Zc mr total)
    (fun res s mo => fst res = fin /\ snd res = mr /\ srr0 mr r'
       /\ exists o1 o2, INVm mr XR s mo /\ FDRr mo (Z_to_bv 64 fd1) o1 /\ FDRr mo (Z_to_bv 64 fd2) o2 /\ OTH mo).
Proof.
  intros XR ne Hine off1 mr r total fin r' HS HE. unfold file_tail, rbind in HE. unfold mfile_tail.
  destruct (stream_done zoU r total) as [[]| |] eqn:SD; try discriminate HE.
  cbn [reff e_bind e_read e_ret e_abort].
  eapply mspec_fo_bind; [exact (mstream_done_fo mr r total _ HS SD)|]. intros [].
  apply mspec_fo_pointwise. intros s0 mo0 [[Hh0 Hb0] (F1 & HO & off2 & buf & Er & Em & F2)].
  rewrite Er in HE. rewrite Em. cbv beta iota in HE |- *.
  destruct (negb (is_nil buf)); [discriminate HE|].
  eapply (mspec_fo_bind _ _ _
    (fun got s mo => got = fs_read fsR (r_k zoU r) off2 RT_PIECE_MAX /\ INVm mr XR s mo
       /\ FDRr mo (Z_to_bv 64 fd1) off1 /\ OTH mo
       /\ FDRr mo (Z_to_bv 64 fd2) (match got with Some bs => off2 + rlen bs | None => off2 end))).
  { apply (read_reg_fo fd2 eb RT_PIECE_MAX off2 (r_k zoU r)); [unfold RT_PIECE_MAX; lia|].
    intros s mo [-> ->].
    split; [exact F2|]. split.
    - intros EN. split; [symmetry; exact EN|]. split; [exact (conj Hh0 Hb0)|]. split; [exact F1| split; [exact HO| exact F2]].
    - intros mo' bs EB Es Eo HT F2'. split; [symmetry; exact EB|]. split; [exact (conj (HT _ Hh0) Hb0)|].
      split; [exact (FDRr_fd mo0 mo' _ _ Es (Eo _ Hfd12) F1)|]. split; [exact (OTH_rd2 mo0 mo' HO Eo)| exact F2']. }
  intros got. apply mspec_fo_pointwise. intros s1 mo1 (Eg & Hinv1 & F1' & HO' & F2').
  destruct (fs_read fsR (r_k zoU r) off2 RT_PIECE_MAX) as [bs|] eqn:FR; subst got.
  - destruct (0 <? rlen bs); [discriminate HE|].
    injection HE as <- <-. apply mspec_fo_ret. intros s mo [-> ->].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact HS|]. exists off1, (off2 + rlen bs).
    split; [exact Hinv1|]. split; [exact F1'| split; [exact F2'| exact HO']].
  - injection HE as <- <-. apply mspec_fo_ret. intros s mo [-> ->].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact HS|]. exists off1, off2.
    split; [exact Hinv1|]. split; [exact F1'| split; [exact F2'| exact HO']].
Qed.

End Fds.

(** the descriptor table is [K] and the files are [F] *)
Definition FR (K : list (word * FdEntry)) (mo : Model) : Prop := m_fds mo = K /\ m_fs mo = F.

Lemma FR_fd : forall K, RFD (FR K).
Proof. intros K mo mo' Ef Es [E1 E2]. split; congruence. Qed.

(** unit-d (RtMFoSF): the file mode's frame, the files only *)
Definition FRs (mo : Model) : Prop := m_fs mo = F.
Lemma FRs_fd : RFD FRs.
Proof. intros mo mo' Ef Es E. unfold FRs in *. congruence. Qed.

Lemma perm_two : forall (a b : bptr * Z) I Rb Y, Permutation (a :: b :: I ++ Rb ++ Y) (I ++ Rb ++ a :: b :: Y).
Proof.
  intros a b I Rb Y. change (a :: b :: I ++ Rb ++ Y) with ([a; b] ++ I ++ Rb ++ Y).
  rewrite (app_assoc I Rb Y), (app_assoc I Rb (a :: b :: Y)).
  change (a :: b :: Y) with ([a; b] ++ Y). apply Permutation_app_swap_app.
Qed.

Lemma hsum_mid2 : forall (A B : list (bptr * Z)) (a b : bptr * Z) C,
  hsum (A ++ B ++ a :: b :: C) = hsum (A ++ B ++ C) + snd a + snd b.
Proof.
  intros A B [pa na] [pb nb] C. rewrite !hsum_app. change (hsum ((pa, na) :: (pb, nb) :: C)) with (na + (nb + hsum C)).
  cbn [snd]. lia.
Qed.

Lemma length_mid2 : forall (A B : list (bptr * Z)) (a b : bptr * Z) C,
  Z.of_nat (length (A ++ B ++ a :: b :: C)) = Z.of_nat (length (A ++ B ++ C)) + 2.
Proof. intros A B a b C. rewrite !length_app. cbn [length]. lia. Qed.

Lemma slackc_rng : forall i : istate bptr, 0 <= slackc i <= 1.
Proof. intros i. unfold slackc. destruct (length (iblocks i) =? 1)%nat; lia. Qed.

Lemma slack_nn : forall i : istate bptr, 0 <= slack i.
Proof. intros i. unfold slack. destruct (length (iblocks i) =? 1)%nat; lia. Qed.

Lemma bv_eqb_ne : forall K x y e, fd_lookup K x = Some e -> fd_lookup K y = None ->
  bv_eqb x y = false /\ bv_eqb y x = false.
Proof.
  intros K x y e Ex Ey. split.
  - destruct (bv_eqb x y) eqn:E; [| reflexivity]. apply bv_eqb_eq in E. subst y. congruence.
  - destruct (bv_eqb y x) eqn:E; [| reflexivity]. apply bv_eqb_eq in E. subst y. congruence.
Qed.

(** both descriptors read the file at some offset *)
Definition FDR2 (fd1 fd2 : Z) (mo : Model) : Prop :=
  (exists o1, FDRr mo (Z_to_bv 64 fd1) o1) /\ (exists o2, FDRr mo (Z_to_bv 64 fd2) o2).

Lemma FDR2_fd : forall fd1 fd2, RFD (FDR2 fd1 fd2).
Proof.
  intros fd1 fd2 mo mo' Ef Es [(o1 & F1) (o2 & F2)].
  split; [exists o1| exists o2]; (eapply FDRr_fd; [exact Es| rewrite Ef; reflexivity| eassumption]).
Qed.

End File.

Lemma has_slash_map : forall name, Forall (fun c => 0 <= c < 256) name -> existsb (Z.eqb 47) name = false ->
  path_has_slash (map (Z_to_bv 8) name) = false.
Proof.
  intros name Hb He. unfold path_has_slash. induction name as [|c name IH]; [reflexivity|].
  apply Forall_cons_iff in Hb as [Hc Hb']. cbn [existsb map] in He |- *. apply orb_false_iff in He as [E1 E2].
  rewrite (IH Hb' E2), orb_false_r.
  destruct (bv_eqb (Z_to_bv 8 c) slash_byte) eqn:E; [| reflexivity].
  apply bv_eqb_eq in E. unfold slash_byte in E. apply (f_equal bv_unsigned) in E. rewrite !Z_to_bv_unsigned in E.
  rewrite !bv_wrap_small in E by (change (bv_modulus 8) with 256; lia). subst c. rewrite Z.eqb_refl in E1. discriminate E1.
Qed.

(** ** The file mode at the top (lps #2049, the harness's v6 file pass)

    The name is resolved by the model from the working directory ([RtMNodes.open_post]): a folder, a device, a
    refusal, or a regular file's inode.  A folder or a device makes fstat answer "not regular", so the harness closes
    and returns before the run; a refusal returns at once.  Only a regular file is read, through two descriptors on
    the same inode (both opens meet the same files and working directory), so RtLoop's oracle is needed for the
    inodes only ([fsI]).  The opens are in Lib/Nodes' domain of NOpen: a name with no '/', below PATH_MAX, not
    "proc" or "sys" at the root (the harness's getcwd test), and a free descriptor ([FD2] of the table the file
    mode starts with, [FRk]). *)

(** the harness's name, as bytes, holds no '/' *)
Lemma slash_free_map : forall name, Forall (fun c => 0 <= c < 256) name -> existsb (Z.eqb 47) name = false ->
  forall b, In b (map (Z_to_bv 8) name) -> bv_eqb b path_slash_byte = false.
Proof.
  intros name Hb He b Hin. apply in_map_iff in Hin as (c & <- & Hc). rewrite Forall_forall in Hb.
  pose proof (Hb c Hc) as Rc.
  destruct (bv_eqb (Z_to_bv 8 c) path_slash_byte) eqn:E; [|reflexivity].
  apply bv_eqb_eq in E. unfold path_slash_byte in E. apply (f_equal bv_unsigned) in E. rewrite !Z_to_bv_unsigned in E.
  rewrite !bv_wrap_small in E by (change (bv_modulus 8) with 256; lia). subst c.
  assert (Ht : existsb (Z.eqb 47) name = true) by (apply existsb_exists; exists 47; split; [exact Hc| apply Z.eqb_refl]).
  congruence.
Qed.

Lemma path_eqb_map_inj : forall name l, Forall (fun c => 0 <= c < 256) name -> Forall (fun c => 0 <= c < 256) l ->
  Fs.path_eqb (map (Z_to_bv 8) name) (map (Z_to_bv 8) l) = true -> name = l.
Proof.
  intros name l Hn Hl E. apply Fs.path_eqb_eq in E. revert l Hl E.
  induction name as [|a name IH]; intros [|b l] Hl E; cbn [map] in E; try discriminate E; [reflexivity|].
  assert (Eab : Z_to_bv 8 a = Z_to_bv 8 b) by congruence.
  assert (Erest : map (Z_to_bv 8) name = map (Z_to_bv 8) l) by congruence.
  apply Forall_cons_iff in Hn as [Ha Hn']. apply Forall_cons_iff in Hl as [Hb Hl'].
  apply (f_equal bv_unsigned) in Eab. rewrite !Z_to_bv_unsigned in Eab.
  rewrite !bv_wrap_small in Eab by (change (bv_modulus 8) with 256; lia).
  subst b. f_equal. exact (IH Hn' l Hl' Erest).
Qed.

(** "proc" and "sys" reach /proc and /sys only from the root, which getcwd(buf, 2) tells apart (its answer is 2 bytes
    long exactly at the root) *)
Lemma at_outside_ok : forall name c, Forall (fun c => 0 <= c < 256) name ->
  (rt_sysproc name = true -> getcwd_len c <> 2%nat) -> at_outside c (map (Z_to_bv 8) name) = false.
Proof.
  intros name c Hb Hc. unfold at_outside.
  destruct (rt_sysproc name) eqn:Es.
  - destruct (Fs.path_eqb c root) eqn:E; [|reflexivity].
    apply Fs.path_eqb_eq in E. subst c. exfalso. exact (Hc eq_refl eq_refl).
  - unfold rt_sysproc in Es. apply orb_false_iff in Es as [E1 E2].
    destruct (Fs.path_eqb c root); [cbn [andb]| reflexivity].
    apply orb_false_iff. split.
    + destruct (Fs.path_eqb (map (Z_to_bv 8) name) proc_comp) eqn:E; [|reflexivity].
      change proc_comp with (map (Z_to_bv 8) [112; 114; 111; 99]) in E.
      apply path_eqb_map_inj in E; [| exact Hb| apply Forall_forall; intros x Hx; cbn in Hx; lia].
      subst name. vm_compute in E2. discriminate E2.
    + destruct (Fs.path_eqb (map (Z_to_bv 8) name) sys_comp) eqn:E; [|reflexivity].
      change sys_comp with (map (Z_to_bv 8) [115; 121; 115]) in E.
      apply path_eqb_map_inj in E; [| exact Hb| apply Forall_forall; intros x Hx; cbn in Hx; lia].
      subst name. vm_compute in E1. discriminate E1.
Qed.

(** the harness's open is in Lib/Nodes' domain of NOpen *)
Lemma nsafe_open_ok : forall name mo, Forall (fun c => 0 <= c < 256) name -> name <> [] ->
  existsb (Z.eqb 47) name = false -> at_outside (m_cwd mo) (map (Z_to_bv 8) name) = false ->
  fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None -> nsafe_rt (NOpen (map (Z_to_bv 8) name)) mo.
Proof.
  intros name mo Hb Hne He Ho Hf. cbn [nsafe_rt].
  destruct (path_max <=? length (map (Z_to_bv 8) name))%nat eqn:Lp; [exact I|].
  cbn [nsafe]. split; [destruct name; [exfalso; exact (Hne eq_refl)| discriminate]|].
  split; [exact (slash_free_map name Hb He)|].
  split; [apply Nat.leb_gt in Lp; exact Lp|].
  split; [exact Ho|].
  unfold LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.File.lowest_fd_none. rewrite Hf. reflexivity.
Qed.

(** the lowest free descriptor reads the table only through its lookups *)
Lemma alloc_fd_aux_ext : forall A B, (forall g, fd_lookup A g = fd_lookup B g) ->
  forall fuel c, alloc_fd_aux A c fuel = alloc_fd_aux B c fuel.
Proof.
  intros A B HE fuel. induction fuel as [|f IH]; intros c; cbn [alloc_fd_aux]; [reflexivity|].
  rewrite HE. destruct (fd_lookup B c); [apply IH| reflexivity].
Qed.

Lemma alloc_fd_ext : forall A B, (forall g, fd_lookup A g = fd_lookup B g) -> alloc_fd A = alloc_fd B.
Proof. intros A B HE. unfold alloc_fd. apply alloc_fd_aux_ext. exact HE. Qed.

Lemma fd_insert_ext : forall A B k e, (forall g, fd_lookup A g = fd_lookup B g) ->
  forall g, fd_lookup (fd_insert A k e) g = fd_lookup (fd_insert B k e) g.
Proof. intros A B k e HE g. rewrite !fd_lookup_insert, HE. reflexivity. Qed.

(** the descriptor table is [K0], up to its lookups *)
Definition FDX (K0 : list (word * FdEntry)) (mo : Model) : Prop := forall g, fd_lookup (m_fds mo) g = fd_lookup K0 g.

(** lps #2049: the file mode's frame, the files and the descriptor table *)
Definition FRk (F : Fs.Fs) (K0 : list (word * FdEntry)) (mo : Model) : Prop := m_fs mo = F /\ FDX K0 mo.

Lemma FRk_fd : forall F K0, RFD (FRk F K0).
Proof. intros F K0 mo mo' Ef Es [E1 E2]. split; [congruence|]. intros g. rewrite Ef. exact (E2 g). Qed.

(** two free descriptors: the lowest, and the lowest after it is taken *)
Definition FD2 (K : list (word * FdEntry)) : Prop :=
  fd_lookup K (alloc_fd K) = None
  /\ forall e, fd_lookup (fd_insert K (alloc_fd K) e) (alloc_fd (fd_insert K (alloc_fd K) e)) = None.

(** a free descriptor taken and given back leaves the table as it was *)
Lemma fdx_rm1 : forall K0 K a e, (forall g, fd_lookup K g = fd_lookup K0 g) -> fd_lookup K a = None ->
  forall g, fd_lookup (fd_remove (fd_insert K a e) a) g = fd_lookup K0 g.
Proof.
  intros K0 K a e HK Ha g. rewrite fd_lookup_remove, fd_lookup_insert.
  destruct (bv_eqb a g) eqn:E.
  - apply bv_eqb_eq in E. subst g. rewrite <- HK. symmetry. exact Ha.
  - apply HK.
Qed.

(** two free descriptors taken (the table otherwise as it was) and given back *)
Lemma fdx_rm2o : forall K0 K a1 a2 e1 e2 T, (forall g, fd_lookup K g = fd_lookup K0 g) -> fd_lookup K a1 = None ->
  fd_lookup (fd_insert K a1 e1) a2 = None ->
  (forall g, bv_eqb a1 g = false -> bv_eqb a2 g = false -> fd_lookup T g = fd_lookup (fd_insert (fd_insert K a1 e1) a2 e2) g) ->
  forall g, fd_lookup (fd_remove (fd_remove T a1) a2) g = fd_lookup K0 g.
Proof.
  intros K0 K a1 a2 e1 e2 T HK H1 H2 HT g.
  rewrite !fd_lookup_remove.
  destruct (bv_eqb a2 g) eqn:E2.
  { apply bv_eqb_eq in E2. subst g. rewrite fd_lookup_insert in H2.
    destruct (bv_eqb a1 a2); [discriminate H2|]. rewrite <- HK. symmetry. exact H2. }
  destruct (bv_eqb a1 g) eqn:E1.
  { apply bv_eqb_eq in E1. subst g. rewrite <- HK. symmetry. exact H1. }
  rewrite (HT g E1 E2), !fd_lookup_insert, E2, E1. apply HK.
Qed.

(** the RtLoop oracle of the inode [ino] of the files [F]: its bytes, no fs_fail at forced_only *)
Definition fsI (F : Fs.Fs) (ino : Fs.ino) : rt_fs := fsR F ino.

(** after the first open: refused (the program sees -1), or the lowest free descriptor of [K] holding a folder or a
    device, or a regular file's inode at offset 0 that the name resolves to ([r]) *)
Definition OP1 (F : Fs.Fs) (K0 : list (word * FdEntry)) (Y : list (bptr * Z)) (K : list (word * FdEntry)) (c : Fs.path)
    (r : Fs.Resolved) (v : Z) : @assn St := fun s mo =>
  (v < 0 /\ HRf (FRk F K0) Y s mo)
  \/ (exists e, v = bv_unsigned (alloc_fd K) /\ fd_lookup K (alloc_fd K) = None /\ 3 <= bv_unsigned (alloc_fd K) <= 4096
      /\ H Y s mo /\ m_fs mo = F /\ m_cwd mo = c /\ m_fds mo = fd_insert K (alloc_fd K) e
      /\ ((match e with FdDir _ | FdDevNull _ _ | FdUrandom _ _ => True | _ => False end)
          \/ exists k i, e = FdFile i (Z_to_bv 64 0) /\ r = Fs.RFound k (Fs.EFile i))).

(** an open that may give [ent] (with [unpin] for a device): every answer meets [OP1] *)
Lemma open_or_OP1 : forall F K0 Y mo s ent unpin r,
  H Y s mo -> minv mo -> m_fs mo = F -> FDX K0 mo ->
  match ent with FdDir _ => True | FdFile _ _ => True
               | FdDevNull _ wr => wr = false | FdUrandom _ wr => wr = false | _ => False end ->
  ((match ent with FdDir _ | FdDevNull _ _ | FdUrandom _ _ => True | _ => False end)
   \/ exists k i, ent = FdFile i (Z_to_bv 64 0) /\ r = Fs.RFound k (Fs.EFile i)) ->
  open_or ent unpin (OP1 F K0 Y (m_fds mo) (m_cwd mo) r) s mo.
Proof.
  intros F K0 Y mo s ent unpin r Hh Hmi Hf Hx Hent Hk. unfold open_or. split.
  - intros e He. left. split; [lia| exact (conj Hh (conj Hf Hx))].
  - intros Hfree. right. exists ent. split; [reflexivity|]. split; [exact Hfree|].
    split; [exact (alloc_fd_range mo Hmi Hfree)|].
    assert (Hmu : minv (if unpin then with_fd_unpinned (alloc_fd (m_fds mo)) mo else mo))
      by (destruct unpin; [apply minv_unpin|]; exact Hmi).
    assert (Hhu : H Y s (if unpin then with_fd_unpinned (alloc_fd (m_fds mo)) mo else mo))
      by (destruct unpin; [apply HUNP|]; exact Hh).
    split.
    { apply HFDm; [exact Hhu|].
      destruct unpin; [exact (minv_open_insert (with_fd_unpinned (alloc_fd (m_fds mo)) mo) ent Hmu Hfree Hent)
                      | exact (minv_open_insert mo ent Hmi Hfree Hent)]. }
    split; [rewrite m_fs_with_fds; destruct unpin; exact Hf|].
    split; [destruct unpin; reflexivity|].
    split; [reflexivity| exact Hk].
Qed.

(** stream_file at the oracle of every inode of the model's files: every forced_only path returns, with the heap and
    the descriptor table as they were *)
Theorem mstream_file_fo : forall pl fuel name tr X F K0,
  FD2 K0 ->
  Forall (fun c => 0 <= c < 256) name ->
  (forall k, 1 <= st_in (dstep pl k) <= RT_PIECE_MAX) ->
  (forall ino, exists tr', stream_file zoU pl (fsI F ino) fuel name tr = ROk tr') ->
  hsum X + (rlen name + 1) <= BUDGET ->
  hsum X + DPEAK (s_wbits (p_set pl)) (s_mem (p_set pl)) + SIZEOF_inflate_state + 4 * 65536 + 32768 <= BUDGET ->
  Z.of_nat (length X) + 11 <= NLIVE ->
  mspec_fo (HRf (FRk F K0) X) (mstream_file reff Zc pl fuel name) (fun _ => HRf (FRk F K0) X).
Proof.
  intros pl fuel name tr X F K0 HK0 Hby Hst HE Hbp Hbr Hcn.
  destruct ((rlen name =? 0) || existsb (Z.eqb 47) name || existsb (Z.eqb 0) name) eqn:Hbad.
  { unfold mstream_file. rewrite Hbad. apply mspec_fo_ret. intros s mo Hh. exact Hh. }
  assert (Hne : name <> []) by (intros ->; cbn in Hbad; discriminate Hbad).
  assert (Hsl : existsb (Z.eqb 47) name = false).
  { apply orb_false_iff in Hbad as [Hbad' _]. apply orb_false_iff in Hbad' as [_ E]. exact E. }
  unfold mstream_file. rewrite Hbad. cbn [reff e_bind e_ret e_abort e_open e_free e_close e_fstat e_getcwd].
  (* the getcwd test of "sys" and "proc" *)
  eapply (mspec_fo_bind _ _ _ (fun cw s mo => HRf (FRk F K0) X s mo
                                 /\ (cw = true -> rt_sysproc name = true -> getcwd_len (m_cwd mo) <> 2%nat))).
  { destruct (rt_sysproc name) eqn:Esp.
    - apply s_getcwd_fo. intros s mo Hh. split.
      + split; [exact Hh| intros E; discriminate E].
      + intros Hl. split; [exact Hh| intros _ _; exact Hl].
    - apply mspec_fo_ret. intros s mo Hh. split; [exact Hh| intros _ E; discriminate E]. }
  intros cw. destruct cw; cbn [negb]; [| apply mspec_fo_ret; intros s mo [Hh _]; exact Hh].
  cbv beta.
  (* the path copy, keeping the working directory's fact *)
  set (RC := fun mo => FRk F K0 mo /\ (rt_sysproc name = true -> getcwd_len (m_cwd mo) <> 2%nat)).
  assert (HRC : RFDc RC).
  { intros mo mo' E1 E2 E3 [Hk Hc]. split; [exact (FRk_fd F K0 mo mo' E1 E2 Hk)| rewrite E3; exact Hc]. }
  apply (mspec_fo_pre _ (HRf RC X)); [| intros s mo [Hh Hc]; exact (conj (proj1 Hh) (conj (proj2 Hh) (Hc eq_refl)))].
  apply (bind_xmalloc (HRf RC) BUDGET NLIVE (HRf_Mc RC HRC)); [unfold rlen; lia| | lia|].
  { replace (rlen name + 1 =? 0) with false by (symmetry; apply Z.eqb_neq; unfold rlen; lia). exact Hbp. }
  intros path.
  set (np := if rlen name + 1 =? 0 then 1 else rlen name + 1).
  set (Y1 := (path, np) :: X).
  set (bs := map (Z_to_bv 8) name) in *.
  (* the first open, at the model it meets *)
  apply mspec_fo_pointwise. intros s1 mo1 [Hh1 [[Hf1 Hx1] Hcw1]].
  unfold FDX in Hx1.
  destruct (HMI _ _ _ Hh1) as [Hmi1 _].
  assert (Hfr1 : fd_lookup (m_fds mo1) (alloc_fd (m_fds mo1)) = None).
  { rewrite (alloc_fd_ext _ _ Hx1), Hx1. exact (proj1 HK0). }
  assert (Hs1 : nsafe_rt (NOpen bs) mo1).
  { apply nsafe_open_ok; [exact Hby| exact Hne| exact Hsl| apply at_outside_ok; [exact Hby| exact Hcw1]| exact Hfr1]. }
  set (K := m_fds mo1) in *.
  eapply (mspec_fo_bind _ _ _ (OP1 F K0 Y1 K (m_cwd mo1) (open_res_of mo1 bs))).
  { apply s_open_fo_m. intros s mo [-> ->].
    split; [exact Hs1|]. split; [exact Hmi1|].
    unfold open_post. fold bs. destruct (path_max <=? length bs)%nat.
    { unfold OP1. cbv beta iota. left. split; [lia| exact (conj Hh1 (conj Hf1 Hx1))]. }
    split; [intros e He; unfold OP1; cbv beta iota; left; split; [lia| exact (conj Hh1 (conj Hf1 Hx1))]|].
    destruct (open_res_of mo1 bs) as [k [i| |[|]|lk]|pa nm|k|pr| | |dd nm] eqn:Er; cbn beta iota;
      first [ exact I
            | apply (open_or_OP1 F K0 Y1 mo1 s1); [exact Hh1| exact Hmi1| exact Hf1| exact Hx1| first [exact I| reflexivity] |];
              first [ left; exact I | right; exists k, i; split; reflexivity ]
            | unfold OP1; left; split; [lia| exact (conj Hh1 (conj Hf1 Hx1))] ]. }
  intros v. apply mspec_fo_pointwise.
  intros s2 mo2 [[Hv Hh2] | (e & -> & Hfr & Hrg & Hh2 & Hfs2 & Hc2 & Hk2 & Hkind)]; cbv beta.
  { (* refused: free the path, return *)
    replace (v <? 0) with true by (symmetry; apply Z.ltb_lt; exact Hv). cbv beta iota.
    apply (mspec_fo_pre _ (HRf (FRk F K0) Y1)); [| intros s mo [-> ->]; exact Hh2].
    apply (free_fo (HRf (FRk F K0)) (HRf_F _ (FRk_fd F K0)) (HRf_P _) _ X path np); [apply Permutation_refl|].
    intros s mo Hh. exact Hh. }
  set (a1 := alloc_fd K) in *. set (fd1 := bv_unsigned a1) in *.
  assert (W1 : Z_to_bv 64 fd1 = a1) by apply Z_to_bv_bv_unsigned.
  assert (L1 : fd_lookup (m_fds mo2) (Z_to_bv 64 fd1) = Some e).
  { rewrite Hk2, W1, fd_lookup_insert, (@bv_eqb_refl 64). reflexivity. }
  replace (fd1 <? 0) with false by (symmetry; apply Z.ltb_ge; lia). cbv beta iota.
  (* fstat of fd1, the S_ISREG test *)
  eapply (mspec_fo_bind _ _ _ (fun b s mo => H Y1 s mo /\ m_fs mo = F /\ m_cwd mo = m_cwd mo1 /\ m_fds mo = m_fds mo2
                                 /\ match e with FdDir _ | FdDevNull _ _ | FdUrandom _ _ => b = false | _ => True end)).
  { apply s_fstat_fo_p. intros s mo [-> ->]. split; [exact (HPIN _ _ _ Hh2)|]. split.
    - exists e. split; [exact L1|].
      destruct Hkind as [Hk | (k & i & -> & _)]; [destruct e; first [exact I | destruct Hk] | exact I].
    - intros b mo' Hb Hp' Hmo'. rewrite L1 in Hb.
      destruct Hmo' as [-> | (id & sp & ->)].
      + split; [exact Hh2|]. split; [exact Hfs2|]. split; [exact Hc2|]. split; [reflexivity| exact Hb].
      + split; [exact (HSTP _ _ _ _ _ Hh2 Hp')|]. split; [rewrite m_fs_with_statpin; exact Hfs2|].
        split; [rewrite m_cwd_with_statpin; exact Hc2|]. split; [apply m_fds_with_statpin| exact Hb]. }
  intros st1. apply mspec_fo_pointwise. intros s3 mo3 (Hh3 & Hfs3 & Hc3 & Hk3 & Hb3).
  assert (Hmi3 : minv mo3) by exact (proj1 (HMI _ _ _ Hh3)).
  (* closing fd1 and freeing the path: the end of the early exits after the first fstat *)
  assert (CLOSE1 : mspec_fo (fun s mo => s = s3 /\ mo = mo3)
                     (Monad.mbind (s_close fd1) (fun _ => g_free_s path)) (fun _ => HRf (FRk F K0) X)).
  { eapply (mspec_fo_bind _ _ _ (fun _ => HRf (FRk F K0) Y1)).
    - apply s_close_fo. intros s mo [-> ->]. split; [lia|].
      split; [rewrite Hk3, L1; discriminate|].
      split; [apply HFDm; [exact Hh3| apply minv_remove; [exact Hmi3| lia]]|].
      split; [rewrite m_fs_with_fds; exact Hfs3|].
      intros g. rewrite m_fds_with_fds, Hk3, Hk2, W1. exact (fdx_rm1 K0 K a1 e Hx1 Hfr g).
    - intros []. apply (free_fo (HRf (FRk F K0)) (HRf_F _ (FRk_fd F K0)) (HRf_P _) _ X path np); [apply Permutation_refl|].
      intros s mo Hh. exact Hh. }
  destruct Hkind as [Hnd | (k & i & -> & Er)].
  { (* a folder or a device: fstat answered false *)
    assert (Est : st1 = false) by (destruct e; first [exact Hb3 | destruct Hnd]). subst st1. cbn [negb].
    exact CLOSE1. }
  (* the regular file of inode i *)
  destruct st1; cbn [negb]; [| exact CLOSE1].
  clear CLOSE1.
  destruct (HE i) as [tr' HEi].
  set (K1 := fd_insert K a1 (FdFile i (Z_to_bv 64 0))) in *.
  assert (Hk3' : m_fds mo3 = K1) by (rewrite Hk3, Hk2; reflexivity).
  assert (L1' : fd_lookup K1 a1 = Some (FdFile i (Z_to_bv 64 0)))
    by (unfold K1; rewrite fd_lookup_insert, (@bv_eqb_refl 64); reflexivity).
  assert (Ea1 : a1 = alloc_fd K0) by exact (alloc_fd_ext K K0 Hx1).
  assert (Hx1' : forall g, fd_lookup K1 g = fd_lookup (fd_insert K0 (alloc_fd K0) (FdFile i (Z_to_bv 64 0))) g).
  { intros g. unfold K1. rewrite Ea1. apply fd_insert_ext. exact Hx1. }
  assert (Hfr1' : fd_lookup K1 (alloc_fd K1) = None).
  { rewrite (alloc_fd_ext _ _ Hx1'), Hx1'. exact (proj2 HK0 _). }
  assert (Hs3 : nsafe_rt (NOpen bs) mo3).
  { apply nsafe_open_ok; [exact Hby| exact Hne| exact Hsl| |].
    - rewrite Hc3. apply at_outside_ok; [exact Hby| exact Hcw1].
    - rewrite Hk3'. exact Hfr1'. }
  (* the second open: the same files and working directory, so the same inode *)
  eapply (mspec_fo_bind _ _ _
    (fun v s mo => (v < 0 /\ HRf (FR F K1) Y1 s mo)
       \/ (v = bv_unsigned (alloc_fd K1) /\ fd_lookup K1 (alloc_fd K1) = None /\ 3 <= bv_unsigned (alloc_fd K1) <= 4096
           /\ HRf (FR F (fd_insert K1 (alloc_fd K1) (FdFile i (Z_to_bv 64 0)))) Y1 s mo))).
  { apply s_open_fo_m. intros s mo [-> ->].
    split; [exact Hs3|]. split; [exact Hmi3|].
    destruct (open_res_of_frame mo1 mo3 bs ltac:(rewrite Hfs3; symmetry; exact Hf1) Hc3) as [Er3 _].
    unfold open_post. fold bs. destruct (path_max <=? length bs)%nat.
    { left. split; [lia| exact (conj Hh3 (conj Hk3' Hfs3))]. }
    split; [intros e0 He0; left; split; [lia| exact (conj Hh3 (conj Hk3' Hfs3))]|].
    rewrite Er3, Er. cbn beta iota. unfold open_or. cbn beta iota. split.
    - intros e0 He0. left. split; [lia| exact (conj Hh3 (conj Hk3' Hfs3))].
    - intros Hfree. pose proof (alloc_fd_range mo3 Hmi3 Hfree) as Hrng. rewrite Hk3' in Hfree, Hrng |- *.
      right. split; [reflexivity|]. split; [exact Hfree|]. split; [exact Hrng|].
      split.
      + apply HFDm; [exact Hh3|]. rewrite <- Hk3'. apply minv_open_insert; [exact Hmi3| rewrite Hk3'; exact Hfree| exact I].
      + split; [apply m_fds_with_fds| rewrite m_fs_with_fds; exact Hfs3]. }
  intros v. apply mspec_fo_pointwise. intros s4 mo4 [[Hv Hh4] | (-> & Hfr2 & Hrg2 & Hh4)]; cbv beta.
  { (* refused: free the path, close fd1 *)
    apply (mspec_fo_pre _ (HRf (FR F K1) Y1)); [| intros s mo [-> ->]; exact Hh4].
    eapply (bind_free (HRf (FR F K1)) (HRf_F (FR F K1) (FR_fd F K1)) (HRf_P (FR F K1))); [apply Permutation_refl|].
    replace (v <? 0) with true by (symmetry; apply Z.ltb_lt; exact Hv). cbv beta iota.
    apply s_close_fo. intros s mo [Hh [EK Ef]]. split; [lia|].
    split; [rewrite EK, W1, L1'; discriminate|].
    split; [apply HFDm; [exact Hh| apply minv_remove; [exact (proj1 (HMI _ _ _ Hh))| lia]]|].
    split; [rewrite m_fs_with_fds; exact Ef|].
    intros g. rewrite m_fds_with_fds, EK, W1. unfold K1. exact (fdx_rm1 K0 K a1 _ Hx1 Hfr g). }
  set (a2 := alloc_fd K1) in *. set (fd2 := bv_unsigned a2) in *.
  set (K2 := fd_insert K1 a2 (FdFile i (Z_to_bv 64 0))) in *.
  assert (W2 : Z_to_bv 64 fd2 = a2) by apply Z_to_bv_bv_unsigned.
  apply (mspec_fo_pre _ (HRf (FR F K2) Y1)); [| intros s mo [-> ->]; exact Hh4].
  eapply (bind_free (HRf (FR F K2)) (HRf_F (FR F K2) (FR_fd F K2)) (HRf_P (FR F K2))); [apply Permutation_refl|].
  replace (fd2 <? 0) with false by (symmetry; apply Z.ltb_ge; lia). cbv beta iota.
  destruct (bv_eqb_ne K1 a1 a2 _ L1' Hfr2) as [E12 E21].
  assert (H12 : bv_eqb (Z_to_bv 64 fd2) (Z_to_bv 64 fd1) = false) by (rewrite W1, W2; exact E21).
  assert (H21 : bv_eqb (Z_to_bv 64 fd1) (Z_to_bv 64 fd2) = false) by (rewrite W1, W2; exact E12).
  assert (L1K : fd_lookup K2 (Z_to_bv 64 fd1) = Some (FdFile i (Z_to_bv 64 0)))
    by (unfold K2; rewrite W1, fd_lookup_insert, E21; exact L1').
  assert (L2K : fd_lookup K2 (Z_to_bv 64 fd2) = Some (FdFile i (Z_to_bv 64 0)))
    by (unfold K2; rewrite W2, fd_lookup_insert, (@bv_eqb_refl 64); reflexivity).
  (* fstat of fd2 *)
  eapply (mspec_fo_bind _ _ _ (fun _ => HRf (FR F K2) X)).
  { apply s_fstat_fo_p. intros s mo [Hh [EK Ef]]. split; [exact (HPIN _ _ _ Hh)|]. split.
    - exists (FdFile i (Z_to_bv 64 0)). split; [rewrite EK; exact L2K| exact I].
    - intros b mo' _ Hp' [-> | (id & sp & ->)]; [exact (conj Hh (conj EK Ef))|].
      split; [exact (HSTP _ _ _ _ _ Hh Hp')|].
      split; [rewrite m_fds_with_statpin; exact EK| rewrite m_fs_with_statpin; exact Ef]. }
  intros st2. destruct st2; cbn [negb].
  2: { (* not reported regular: close both *)
    eapply (mspec_fo_bind _ _ _ (fun _ s mo => H X s mo /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd2) <> None
                                               /\ m_fs mo = F /\ m_fds mo = fd_remove K2 a1)).
    { apply s_close_fo. intros s mo [Hh [EK Ef]]. split; [lia|]. split; [rewrite EK, L1K; discriminate|].
      split; [apply HFDm; [exact Hh| apply minv_remove; [exact (proj1 (HMI _ _ _ Hh))| lia]]|].
      split; [rewrite m_fds_with_fds, fd_lookup_remove, H21; cbv beta iota; rewrite EK, L2K; discriminate|].
      split; [rewrite m_fs_with_fds; exact Ef| rewrite m_fds_with_fds, EK, W1; reflexivity]. }
    intros []. apply s_close_fo. intros s mo (Hh & Hl2 & Ef2 & EK2).
    split; [lia|]. split; [exact Hl2|].
    split; [apply HFDm; [exact Hh| apply minv_remove; [exact (proj1 (HMI _ _ _ Hh))| lia]]|].
    split; [rewrite m_fs_with_fds; exact Ef2|].
    intros g. rewrite m_fds_with_fds, EK2, W2. unfold K2, K1.
    exact (fdx_rm2o K0 K a1 a2 _ _ _ Hx1 Hfr Hfr2 (fun g _ _ => eq_refl) g). }
  (* the run: RtLoop's stream_file at the inode's oracle *)
  unfold fsI, stream_file in HEi. rewrite Hbad in HEi. unfold fs_open in HEi. cbn [fsR fs_fail fs_file negb andb] in HEi.
  match type of HEi with context [run_init zoU pl ?es ?k ?t] =>
    destruct (run_init zoU pl es k t) as [r0| |] eqn:E0; cbn [rbind] in HEi; try discriminate HEi end.
  destruct (file_loop zoU pl (fsR F i) fuel r0 0 0 0%nat) as [[[go r1] total]| |] eqn:FL; cbn [rbind] in HEi;
    try discriminate HEi.
  destruct (if go then file_tail zoU (fsR F i) r1 total else ROk (false, r1)) as [[fin r2]| |] eqn:FT;
    cbn [rbind] in HEi; try discriminate HEi.
  destruct (run_end zoU r2 fin) as [[]| |] eqn:RE; cbn [rbind] in HEi; try discriminate HEi.
  cbv beta.
  (* run_init, rbuf, eb *)
  eapply mspec_fo_bind; [exact (mrun_init_fo_R pl _ _ _ r0 X (FR F K2) (FR_fd F K2) E0 ltac:(lia) ltac:(lia))|].
  intros mr0. apply mspec_fo_pointwise. intros s5 mo5 (S0 & _ & [Hh5 Hb5] & HFR5 & EQ0 & EQc).
  pose proof (slack_nn (m_is Zc mr0)) as Hsl0. pose proof (slackc_rng (m_is Zc mr0)) as Hslc.
  apply (mspec_fo_pre _ (HRf (FR F K2) (iblocks (m_is Zc mr0) ++ RB pl mr0 ++ X)));
    [| intros s mo [-> ->]; exact (conj Hh5 HFR5)].
  apply (bind_xmalloc (HRf (FR F K2)) BUDGET NLIVE (HRf_M (FR F K2) (FR_fd F K2))); [unfold RT_PIECE_MAX; lia| | lia|].
  { change (if RT_PIECE_MAX =? 0 then 1 else RT_PIECE_MAX) with 65536. lia. }
  intros rbuf.
  apply (bind_xmalloc (HRf (FR F K2)) BUDGET NLIVE (HRf_M (FR F K2) (FR_fd F K2))); [unfold RT_PIECE_MAX; lia| |
    cbn [length]; lia|].
  { change (if RT_PIECE_MAX =? 0 then 1 else RT_PIECE_MAX) with 65536. rewrite hsum_cons. lia. }
  intros eb.
  change (if RT_PIECE_MAX =? 0 then 1 else RT_PIECE_MAX) with 65536.
  set (XR := RB pl mr0 ++ (eb, 65536) :: (rbuf, 65536) :: X).
  assert (Hine : In (eb, 65536) XR) by (unfold XR; apply in_or_app; right; left; reflexivity).
  assert (Hinr : In (rbuf, 65536) XR) by (unfold XR; apply in_or_app; right; right; left; reflexivity).
  (* the loop *)
  eapply mspec_fo_bind.
  { eapply mspec_fo_pre;
      [exact (mfile_loop_f F i fd1 fd2 H12 H21 eb K2 pl XR 65536 65536 rbuf Hine Hinr Hst fuel
                (mset_es Zc mr0 (MFile fd2 eb [])) r0 0 0 0%nat go r1 total S0 ltac:(cbn; lia) ltac:(lia) FL)|].
    intros s mo [Hh [EK Ef]]. cbn [mset_es m_is m_es]. split; [split|].
    - apply (HP ((eb, 65536) :: (rbuf, 65536) :: iblocks (m_is Zc mr0) ++ RB pl mr0 ++ X)); [apply perm_two| exact Hh].
    - change (m_is Zc (mset_es Zc mr0 (MFile fd2 eb []))) with (m_is Zc mr0). unfold BNC, XR. split.
      + rewrite hsum_mid2. cbn [snd]. lia.
      + rewrite length_mid2. lia.
    - rewrite (run_init_es _ _ _ _ _ E0). split; [|split].
      + split; [exact Ef|]. split; [lia|]. exists (Z_to_bv 64 0).
        split; [rewrite EK; exact L1K| apply unsigned_lit; lia].
      + intros g _ _. rewrite EK. reflexivity.
      + exists 0, []. split; [reflexivity|]. split; [reflexivity|].
        split; [exact Ef|]. split; [lia|]. exists (Z_to_bv 64 0).
        split; [rewrite EK; exact L2K| apply unsigned_lit; lia]. }
  intros [[go' mr1] total']. apply mspec_fo_pointwise.
  intros s6 mo6 (Ego & Etot & S1 & (off1' & Hinv1) & Kd & Kc & Ko).
  cbn [fst snd mset_es m_ds m_cbuf m_obuf] in Ego, Etot, S1, Hinv1, Kd, Kc, Ko. subst go' total'. cbv beta iota.
  (* the tail *)
  eapply (mspec_fo_bind _ _ _
    (fun res s mo => fst res = fin /\ snd res = mr1 /\ srr0 mr1 r2
       /\ exists o1 o2, INVm mr1 XR s mo /\ FDRr F i mo (Z_to_bv 64 fd1) o1 /\ FDRr F i mo (Z_to_bv 64 fd2) o2
                        /\ OTH fd1 fd2 K2 mo)).
  { destruct go.
    - eapply mspec_fo_pre; [exact (mfile_tail_f F i fd1 fd2 H12 eb K2 XR 65536 Hine off1' mr1 r1 total fin r2 S1 FT)|].
      intros s mo [-> ->]. exact Hinv1.
    - injection FT as <- <-. apply mspec_fo_ret. intros s mo [-> ->].
      destruct Hinv1 as [Hinv1 (F1 & HO & off2 & buf & _ & _ & F2)].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact S1|]. exists off1', off2.
      split; [exact Hinv1|]. split; [exact F1| split; [exact F2| exact HO]]. }
  intros [fin' mr2]. apply mspec_fo_pointwise. intros s7 mo7 (Ef7 & Em7 & S2 & o1 & o2 & Hinv2 & F1 & F2 & HO2).
  cbn [fst snd] in Ef7, Em7. subst fin' mr2. cbv beta iota.
  (* run_end, the frees, the closes *)
  set (R3 := fun mo => FDR2 F i fd1 fd2 mo /\ OTH fd1 fd2 K2 mo).
  assert (R3_fd : RFD R3).
  { intros mo mo' Ef Es [HR1 HR2]. exact (conj (FDR2_fd F i fd1 fd2 mo mo' Ef Es HR1) (OTH_fd fd1 fd2 K2 mo mo' Ef HR2)). }
  pose proof S2 as (Dq & _).
  assert (ERB : RB pl mr1 = RB pl mr0) by (unfold RB; rewrite Kd, Kc, Ko; reflexivity).
  eapply mspec_fo_bind.
  { eapply mspec_fo_pre;
      [exact (mrun_end_fo_R pl mr1 r2 fin ((eb, 65536) :: (rbuf, 65536) :: X) R3 R3_fd Dq RE)|].
    intros s mo [-> ->]. split; [rewrite ERB; exact Hinv2|].
    split; [split; [exists o1; exact F1| exists o2; exact F2]| exact HO2]. }
  intros [].
  eapply (bind_free (HRf R3) (HRf_F _ R3_fd) (HRf_P _)); [apply perm_swap|].
  eapply (bind_free (HRf R3) (HRf_F _ R3_fd) (HRf_P _)); [apply Permutation_refl|].
  eapply (mspec_fo_bind _ _ _ (fun _ s mo => H X s mo /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd2) <> None
                                             /\ m_fs mo = F
                                             /\ forall g, fd_lookup (fd_remove (m_fds mo) (Z_to_bv 64 fd2)) g
                                                          = fd_lookup K0 g)).
  { apply s_close_fo. intros s mo [Hh [[(o1' & F1') (o2' & F2')] HO]].
    destruct F1' as (Ef1 & _ & w1 & Ew1 & _). destruct F2' as (_ & _ & w2 & Ew2 & _).
    split; [unfold fd1; lia|]. split; [congruence|].
    split; [apply HFDm; [exact Hh| apply minv_remove; [exact (proj1 (HMI _ _ _ Hh))| unfold fd1; lia]]|].
    split; [rewrite m_fds_with_fds, fd_lookup_remove, H21; cbv beta iota; rewrite Ew2; discriminate|].
    split; [rewrite m_fs_with_fds; exact Ef1|].
    intros g. rewrite m_fds_with_fds, W1, W2.
    refine (fdx_rm2o K0 K a1 a2 (FdFile i (Z_to_bv 64 0)) (FdFile i (Z_to_bv 64 0)) (m_fds mo) Hx1 Hfr Hfr2 _ g).
    intros g' E1 E2. rewrite <- W1 in E1. rewrite <- W2 in E2. exact (HO g' E1 E2). }
  intros []. apply s_close_fo. intros s mo (Hh & Hl2 & Ef2 & HX2).
  split; [unfold fd2; lia|]. split; [exact Hl2|].
  split; [apply HFDm; [exact Hh| apply minv_remove; [exact (proj1 (HMI _ _ _ Hh))| unfold fd2; lia]]|].
  split; [rewrite m_fs_with_fds; exact Ef2|].
  intros g. rewrite m_fds_with_fds. exact (HX2 g).
Qed.

(** ** M1: LLVMFuzzerTestOneInput at forced_only, the file mode

    Where RtLoop's entry answers at the reference zops zoU and at the oracle of every inode of the model's files,
    and the descriptor table has two free descriptors, every forced_only path of the Spec program returns 0, with
    the heap and the table as they were. *)
Theorem rt_fuzz_one_file_fo : forall fuel d X F K0,
  FD2 K0 ->
  p_file (fst (plan_decode d)) = true ->
  (forall ino, exists tr, rtl_entry zoU (fsI F ino) fuel d = ROk tr) ->
  Forall (fun c => 0 <= c < 256) (snd (plan_decode d)) ->
  (forall k, 1 <= st_in (dstep (fst (plan_decode d)) k) <= RT_PIECE_MAX) ->
  hsum X + (rlen (snd (plan_decode d)) + 1) <= BUDGET ->
  hsum X + DPEAK (s_wbits (p_set (fst (plan_decode d)))) (s_mem (p_set (fst (plan_decode d)))) + SIZEOF_inflate_state
    + 4 * 65536 + 32768 <= BUDGET ->
  Z.of_nat (length X) + 11 <= NLIVE ->
  mspec_fo (HRf (FRk F K0) X) (rt_fuzz_one reff Zc fuel d) (fun r s mo => HRf (FRk F K0) X s mo /\ r = 0).
Proof.
  intros fuel d X F K0 HK0 Hf HE Hby Hst Hbp Hbr Hcn.
  assert (HE' : forall ino, exists tr', stream_file zoU (fst (plan_decode d)) (fsI F ino) fuel (snd (plan_decode d)) []
                                        = ROk tr').
  { intros ino. destruct (HE ino) as [tr E]. exists tr. unfold rtl_entry in E.
    destruct (plan_decode d) as [pl rest]. cbn [fst snd] in *. cbv beta iota in E. rewrite Hf in E. exact E. }
  unfold rt_fuzz_one.
  destruct (plan_decode d) as [pl rest]. cbn [fst snd] in *. cbv beta iota. rewrite Hf. cbv beta iota.
  cbn [reff e_bind e_ret].
  eapply mspec_fo_bind; [exact (mstream_file_fo pl fuel rest [] X F K0 HK0 Hby Hst HE' Hbp Hbr Hcn)|].
  intros []. apply mspec_fo_ret. intros s mo Hh. split; [exact Hh| reflexivity].
Qed.

(** ** The plan's facts, from plan_decode *)

Lemma nth_forall : forall {A} (P : A -> Prop) l d i, Forall P l -> P d -> P (nth i l d).
Proof.
  intros A P l. induction l as [|a l IH]; intros d i Hl Hd; destruct i as [|i]; cbn [nth]; [exact Hd| exact Hd| |].
  - apply Forall_cons_iff in Hl as [Ha _]. exact Ha.
  - apply Forall_cons_iff in Hl as [_ Hl]. exact (IH d i Hl Hd).
Qed.

Lemma piece_of_rng : forall c max, 0 < max -> 1 <= fst (piece_of c max) <= max.
Proof.
  intros c max Hm. unfold piece_of. destruct (rd8 c) as [s c1]. cbv beta iota zeta. destruct (rd16 c1) as [v c2].
  cbv beta iota zeta. cbn [fst]. pose proof (Z.mod_pos_bound (1 + Z.shiftr v (s mod 17) - 1) max Hm). lia.
Qed.

Lemma steps_of_rng : forall n fl c, Forall (fun st => 1 <= st_in st <= RT_PIECE_MAX) (fst (steps_of n fl c)).
Proof.
  induction n as [|n IH]; intros fl c; cbn [steps_of]; [constructor|].
  destruct (piece_of c RT_PIECE_MAX) as [i c1] eqn:E1. cbv beta iota zeta.
  destruct (piece_of c1 RT_PIECE_MAX) as [o c2] eqn:E2. cbv beta iota zeta.
  destruct (rd8 c2) as [f c3]. cbv beta iota zeta.
  destruct (steps_of n fl c3) as [rest c4] eqn:E4. cbv beta iota zeta. cbn [fst].
  constructor.
  - cbn [st_in]. pose proof (piece_of_rng c RT_PIECE_MAX ltac:(unfold RT_PIECE_MAX; lia)) as R. rewrite E1 in R. exact R.
  - specialize (IH fl c3). rewrite E4 in IH. exact IH.
Qed.

(** every deflate step of a decoded plan takes 1 to RT_PIECE_MAX bytes of input *)
Lemma dstep_rng : forall d k, 1 <= st_in (dstep (fst (plan_decode d)) k) <= RT_PIECE_MAX.
Proof.
  intros d k. unfold plan_decode.
  destruct (settings_decode d) as [s c1]. cbv beta iota zeta.
  destruct (rd8 c1) as [m c2]. cbv beta iota zeta.
  destruct (rd8 c2) as [bd c3]. cbv beta iota zeta.
  destruct (steps_of RT_STEPS dflush_of c3) as [ds c4] eqn:E4. cbv beta iota zeta.
  destruct (rd8 c4) as [bi c5]. cbv beta iota zeta.
  destruct (steps_of RT_STEPS iflush_of c5) as [is c6]. cbv beta iota zeta. cbn [fst].
  unfold dstep. cbn [p_d p_nd]. apply nth_forall.
  - pose proof (steps_of_rng RT_STEPS dflush_of c3) as R. rewrite E4 in R. exact R.
  - cbn [st_in]. unfold RT_PIECE_MAX. lia.
Qed.

(** the input after the plan is a suffix of the input *)
Lemma rd8_fa : forall (P : Z -> Prop) c, Forall P c -> Forall P (snd (rd8 c)).
Proof. intros P [|b c] Hc; [constructor|]. apply Forall_cons_iff in Hc as [_ Hc]. exact Hc. Qed.

Lemma rd16_fa : forall (P : Z -> Prop) c, Forall P c -> Forall P (snd (rd16 c)).
Proof.
  intros P c Hc. unfold rd16. pose proof (rd8_fa P c Hc) as H1. destruct (rd8 c) as [lo c1]. cbv beta iota zeta.
  pose proof (rd8_fa P c1 H1) as H2. destruct (rd8 c1) as [hi c2]. exact H2.
Qed.

Lemma piece_of_fa : forall (P : Z -> Prop) c max, Forall P c -> Forall P (snd (piece_of c max)).
Proof.
  intros P c max Hc. unfold piece_of. pose proof (rd8_fa P c Hc) as H1. destruct (rd8 c) as [s c1]. cbv beta iota zeta.
  pose proof (rd16_fa P c1 H1) as H2. destruct (rd16 c1) as [v c2]. exact H2.
Qed.

Lemma steps_of_fa : forall (P : Z -> Prop) n fl c, Forall P c -> Forall P (snd (steps_of n fl c)).
Proof.
  intros P. induction n as [|n IH]; intros fl c Hc; cbn [steps_of]; [exact Hc|].
  pose proof (piece_of_fa P c RT_PIECE_MAX Hc) as H1. destruct (piece_of c RT_PIECE_MAX) as [i c1]. cbv beta iota zeta.
  pose proof (piece_of_fa P c1 RT_PIECE_MAX H1) as H2. destruct (piece_of c1 RT_PIECE_MAX) as [o c2]. cbv beta iota zeta.
  pose proof (rd8_fa P c2 H2) as H3. destruct (rd8 c2) as [f c3]. cbv beta iota zeta.
  pose proof (IH fl c3 H3) as H4. destruct (steps_of n fl c3) as [rest c4]. exact H4.
Qed.

Lemma settings_decode_fa : forall (P : Z -> Prop) c, Forall P c -> Forall P (snd (settings_decode c)).
Proof.
  intros P c Hc. unfold settings_decode.
  pose proof (rd8_fa P c Hc) as H1. destruct (rd8 c) as [b0 c1]. cbv beta iota zeta.
  pose proof (rd8_fa P c1 H1) as H2. destruct (rd8 c1) as [b1 c2]. cbv beta iota zeta.
  pose proof (rd8_fa P c2 H2) as H3. destruct (rd8 c2) as [b2 c3]. cbv beta iota zeta.
  pose proof (rd8_fa P c3 H3) as H4. destruct (rd8 c3) as [b3 c4]. cbv beta iota zeta.
  pose proof (rd8_fa P c4 H4) as H5. destruct (rd8 c4) as [b4 c5]. cbv beta iota zeta.
  pose proof (rd8_fa P c5 H5) as H6. destruct (rd8 c5) as [b5 c6]. exact H6.
Qed.

Lemma plan_decode_fa : forall (P : Z -> Prop) d, Forall P d -> Forall P (snd (plan_decode d)).
Proof.
  intros P d Hd. unfold plan_decode.
  pose proof (settings_decode_fa P d Hd) as H1. destruct (settings_decode d) as [s c1]. cbv beta iota zeta.
  pose proof (rd8_fa P c1 H1) as H2. destruct (rd8 c1) as [m c2]. cbv beta iota zeta.
  pose proof (rd8_fa P c2 H2) as H3. destruct (rd8 c2) as [bd c3]. cbv beta iota zeta.
  pose proof (steps_of_fa P RT_STEPS dflush_of c3 H3) as H4. destruct (steps_of RT_STEPS dflush_of c3) as [ds c4].
  cbv beta iota zeta.
  pose proof (rd8_fa P c4 H4) as H5. destruct (rd8 c4) as [bi c5]. cbv beta iota zeta.
  pose proof (steps_of_fa P RT_STEPS iflush_of c5 H5) as H6. destruct (steps_of RT_STEPS iflush_of c5) as [is c6].
  exact H6.
Qed.

(** M1 with the plan's facts discharged from the input bytes *)
Theorem rt_fuzz_one_file_fo_bytes : forall fuel d X F K0,
  FD2 K0 ->
  p_file (fst (plan_decode d)) = true ->
  (forall ino, exists tr, rtl_entry zoU (fsI F ino) fuel d = ROk tr) ->
  Forall (fun c => 0 <= c < 256) d ->
  hsum X + (rlen (snd (plan_decode d)) + 1) <= BUDGET ->
  hsum X + DPEAK (s_wbits (p_set (fst (plan_decode d)))) (s_mem (p_set (fst (plan_decode d)))) + SIZEOF_inflate_state
    + 4 * 65536 + 32768 <= BUDGET ->
  Z.of_nat (length X) + 11 <= NLIVE ->
  mspec_fo (HRf (FRk F K0) X) (rt_fuzz_one reff Zc fuel d) (fun r s mo => HRf (FRk F K0) X s mo /\ r = 0).
Proof using All.
  intros fuel d X F K0 HK0 Hf HE Hby Hbp Hbr Hcn.
  exact (rt_fuzz_one_file_fo fuel d X F K0 HK0 Hf HE (plan_decode_fa _ d Hby) (dstep_rng d) Hbp Hbr Hcn).
Qed.

End S.
