(** * ZL2W.RtPlainLawsRt (unit-d,           ; step 1 of row 1's back half, the laws G1 and G2 share). NEW.
    A4's allocator laws at lps's runtime relation [nstep_rt] (Lib/NodesRt) in place of A4's granted relation
    [nstep_ok], and the plain allocator's instance:
    - [sspec_rt]: RtPairA's [sspec] at nstep_rt: from [P], under [Phi] along the tree, every nstep_rt path (a
      forced refusal included) is silent, ends [Ok] in [Q], keeps the stdout buffer and every model part but the
      address space; and some path exists ([STOT] at nstep_rt);
    - [alloc_laws_rt]: RtPairA's [alloc_laws] with [sspec_rt], its two MALLOC fields with A4 r5b's budget (as in
      RtPairAN.alloc_laws_ang): at nstep_rt a refusal is an answer, so past the budget raw_malloc answers None, and a
      budget-free demonic malloc law is false; the frame law [lawR_obs] at nstep_rt;
    - [HRt X := hH2 X (fun _ _ => True)] (ZL2W/RtHeapInst2's demonic heap: its malloc / free specs are Spec/MSafe
      [mspec]s over EVERY Lib/Nodes path, which at a memory request is nstep_rt's);
    - [plain_laws_rt]: alloc_laws_rt PhiPl HRt alP;
    - [HRt_entry]: HRt [] at the plain entry model moE (ZL2W/RtPlainPair) under heaps_entry's premises. *)

From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Spec.Prelim asan_agrees.Spec.Monad asan_agrees.Spec.MSafe asan_agrees.Spec.STree asan_agrees.Spec.Malloc asan_agrees.Spec.MallocCtrl asan_agrees.Spec.Prog asan_agrees.Spec.KInv asan_agrees.Spec.KStep
  asan_agrees.Spec.MI_Tree asan_agrees.Spec.MI_Inv plain_halts.Spec.MI_Kit plain_halts.Spec.MI_Arith asan_agrees.Spec.MI_List asan_agrees.Spec.MI_Geom asan_agrees.Spec.MI_Ext asan_agrees.Spec.MI_TF2 asan_agrees.Spec.MI_WFree2 asan_agrees.Spec.MI_WGroup asan_agrees.Spec.MI_WSlot asan_agrees.Spec.MI_WMalloc asan_agrees.Spec.MI_WEnframe2 plain_halts.Spec.MI_Cnt asan_agrees.Spec.MI_Sim asan_agrees.Spec.MI_Contracts
  asan_agrees.Spec.LB_Logic asan_agrees.Spec.LB_Kernel asan_agrees.Spec.LB_Embed plain_halts.Spec.LB_Tables asan_agrees.Spec.LB_Inv asan_agrees.Spec.LB_Sum asan_agrees.Spec.LB_Bound asan_agrees.Spec.LB_Tree asan_agrees.Spec.LB_StmtA asan_agrees.Spec.LB_WFree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Unforced LB_Raw LB_WMalloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.LBC Require Import Unforced2 LB_KCount2 LB_Embed2 LB_Mmc LB_Cnt2 LB_Raw2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtMSpec RtPairSim RtPairA RtPairMem RtPairSimN RtPairAN RtHeapKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtHeapInst2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtImage.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtWireTop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainP1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainTop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainPair.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(* kitfix4 alias stage: Module PP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain expanded *)
(* kitfix4 alias stage: Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtImage expanded *)
(* kitfix4 alias stage: Module WT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtWireTop expanded *)
(* kitfix4 alias stage: Module P1 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainP1 expanded *)
(* kitfix4 alias stage: Module RPT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainTop expanded *)
(* kitfix4 alias stage: Module PR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainPair expanded *)

Local Notation psegs := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtImage.rt_psegs.

(** ** 1. The laws at nstep_rt *)

Definition sspec_rt {A} (Phi : node -> Model -> Prop) (P : PState -> Model -> Prop) (m : Monad.M PState A)
    (Q : A -> PState -> Model -> Prop) : Prop :=
  forall s mo, P s mo -> tglob nstep_rt Phi (m s) mo ->
    STOT nstep_rt nexit (m s) mo (fun a s' mo' => Q a s' mo' /\ Prog.ps_so s' = Prog.ps_so s /\ obs_eq mo mo').

Record alloc_laws_rt (Phi : node -> Model -> Prop) (H : list (Prog.bptr * Z) -> PState -> Model -> Prop)
    (al : rt_alloc) : Prop := {
  lawR_dm : forall X n, 1 <= n <= PAIR_NMAX -> hsumP X + n <= PAIR_BUDGETA -> Z.of_nat (length X) < PAIR_NLIVE ->
    sspec_rt Phi (H X) (al_dm al n) (fun r s mo => exists b, r = Some b /\ H ((b, n) :: X) s mo);
  lawR_df : forall X b n, sspec_rt Phi (H ((b, n) :: X)) (al_df al b) (fun _ => H X);
  lawR_gm : forall X n, 1 <= n <= PAIR_NMAX -> hsumP X + n <= PAIR_BUDGETA -> Z.of_nat (length X) < PAIR_NLIVE ->
    sspec_rt Phi (H X) (al_gm al n) (fun r s mo => exists p, r = Some p /\ H ((fst p, n) :: X) s mo);
  lawR_gf : forall X p n, sspec_rt Phi (H ((fst p, n) :: X)) (al_gf al p) (fun _ => H X);
  lawR_perm : forall X Y s mo, Permutation X Y -> H X s mo -> H Y s mo;
  lawR_so : forall X s mo so, H X s mo -> H X (Prog.set_so_ps so s) mo;
  lawR_obs : forall X s mo n rsp mo' evs, H X s mo -> obs_node n -> Phi n mo -> nstep_rt n mo rsp mo' evs ->
    H X s mo'
}.

(** ** 2. A memory-only tree at nstep_rt *)

Lemma rt_mem_nstep : forall n mo rsp mo' evs, mem_node n -> nstep_rt n mo rsp mo' evs -> nstep n mo rsp mo' evs.
Proof. intros n mo rsp mo' evs Hn H. destruct n; try contradiction; exact H. Qed.

Lemma memtree_path_rt : forall {R} (t : itree node R) mo tr r mo',
  memtree t -> tpath nstep_rt t mo tr r mo' -> tr = [] /\ obs_eq mo mo' /\ tpath nstep t mo tr r mo'.
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo tr r mo' Ht Hp; cbn [memtree tpath] in Ht, Hp |- *.
  - destruct Hp as (<- & -> & ->). split; [reflexivity|]. split; [apply obs_eq_refl0| auto].
  - destruct Ht as [Hn Hk]. destruct Hp as (rsp & mo1 & evs & tr' & Hst & Hp & ->).
    pose proof (rt_mem_nstep n mo rsp mo1 evs Hn Hst) as Hst'.
    destruct (mem_nstep_obs n mo rsp mo1 evs Hn Hst') as [-> O1].
    destruct (IH rsp mo1 tr' r mo' (Hk rsp) Hp) as (-> & O2 & Hp').
    split; [reflexivity|]. split; [exact (obs_eq_trans0 _ _ _ O1 O2)|].
    exists rsp, mo1, [], []. split; [exact Hst'|]. split; [exact Hp'| reflexivity].
  - destruct Hp as [bs Hp]. destruct (IH bs mo tr r mo' (Ht bs) Hp) as (-> & O & Hp').
    split; [reflexivity|]. split; [exact O|]. exists bs. exact Hp'.
Qed.

Lemma memtree_noexit_rt : forall {R} (t : itree node R) mo tr, memtree t -> ~ texit nstep_rt nexit t mo tr.
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo tr Ht Hx; cbn [memtree texit] in Ht, Hx.
  - exact Hx.
  - destruct Ht as [Hn Hk]. destruct Hx as [(code & mo' & Hx & _)|(rsp & mo' & evs & tr' & _ & Hx & _)].
    + exact (mem_nexit n mo code mo' Hn Hx).
    + exact (IH rsp mo' tr' (Hk rsp) Hx).
  - destruct Hx as [bs Hx]. exact (IH bs mo tr (Ht bs) Hx).
Qed.

(** an nsafe memory request always has an nstep_rt answer (a forced refusal is one), so a path exists *)
Lemma memtree_exists_rt : forall {R} (t : itree node R) mo (P : R -> Model -> Prop), memtree t -> twf t mo P ->
  exists r mo', tpath nstep_rt t mo [] r mo'.
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo P Ht HS; cbn [memtree twf] in Ht, HS.
  - exists r0, mo. cbn [tpath]. auto.
  - destruct Ht as [Hn Hk]. destruct HS as [Hsafe HSk].
    destruct (mem_nstep_exists n mo Hn Hsafe) as (rsp & mo1 & evs & Hst).
    destruct (mem_nstep_obs n mo rsp mo1 evs Hn Hst) as [-> _].
    destruct (IH rsp mo1 P (Hk rsp) (HSk rsp mo1 [] Hst)) as (r & mo2 & Hp).
    exists r, mo2. cbn [tpath]. exists rsp, mo1, [], []. split; [destruct n; try contradiction; exact Hst|].
    split; [exact Hp| reflexivity].
  - destruct (IH [] mo P (Ht []) (HS [])) as (r & mo2 & Hp). exists r, mo2. cbn [tpath]. exists []. exact Hp.
Qed.

(** an MSafe spec of a memory-only program is an sspec_rt, with the stdout buffer carried by the post *)
Lemma sspec_rt_of_mspec : forall {A} (Phi : node -> Model -> Prop) (P : PState -> Model -> Prop) (m : Monad.M PState A)
    (Q : A -> PState -> Model -> Prop),
  mtree m ->
  (forall s mo, P s mo -> etwf (m s) mo (fun p mo1 => Q (fst p) (snd p) mo1 /\ Prog.ps_so (snd p) = Prog.ps_so s)) ->
  sspec_rt Phi P m Q.
Proof.
  intros A Phi P m Q Hm HM s mo HP _. pose proof (HM s mo HP) as H. unfold etwf in H.
  split; [| split].
  - intros tr r mo' Hp. destruct (memtree_path_rt (m s) mo tr r mo' (Hm s) Hp) as (-> & O & Hp').
    pose proof (twf_tpath (m s) mo _ [] r mo' H Hp') as Hr. cbv beta in Hr.
    destruct r as [|[a s']]; [destruct Hr|].
    split; [reflexivity|]. exists a, s'. split; [reflexivity|]. destruct Hr as [HQ Hso]. exact (conj HQ (conj Hso O)).
  - intros tr. exact (memtree_noexit_rt (m s) mo tr (Hm s)).
  - left. exact (memtree_exists_rt (m s) mo _ (Hm s) H).
Qed.

(** ** 3. The plain allocator's laws at nstep_rt, on RtHeapInst2's demonic heap *)

Section Plain.
Context {CE__ : Ceiling}.

Definition HRt (X : list (Prog.bptr * Z)) : PState -> Model -> Prop := fun s mo => hH2 X (fun _ _ => True) s mo.

Lemma budget_rt : forall X n, hsumP X + n <= PAIR_BUDGETA -> Z.of_nat (length X) < PAIR_NLIVE ->
  hsumB X + n <= BUD2 /\ Z.of_nat (length X) < NLIVE2.
Proof.
  intros X n Hb Hl. change (hsumB X) with (hsumP X). unfold BUD2, NLIVE2, PAIR_BUDGETA, PAIR_NLIVE in *. lia.
Qed.

Lemma hH2_Gso : forall X s mo, HRt X s mo -> hH2 X (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.Gso s) s mo.
Proof. intros X s mo H. exact (hH2_reG X _ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.Gso s) s mo H eq_refl). Qed.

Lemma rt_dm : forall X n, 1 <= n <= PAIR_NMAX -> hsumP X + n <= PAIR_BUDGETA -> Z.of_nat (length X) < PAIR_NLIVE ->
  sspec_rt OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.PhiPl (HRt X) (al_dm alP n) (fun r s mo => exists b, r = Some b /\ HRt ((b, n) :: X) s mo).
Proof.
  intros X n Hn Hb Hl. destruct (budget_rt X n Hb Hl) as [Hb' Hl']. change (al_dm alP n) with (Prog.raw_malloc n).
  apply sspec_rt_of_mspec; [apply mtree_raw_malloc|]. intros s mo HH.
  pose proof (hH2_malloc X (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.Gso s) n (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.frame_ok_Gso s) ltac:(lia) Hb' Hl' s mo (hH2_Gso X s mo HH)) as H.
  eapply etwf_mono; [exact H|]. intros [r s'] mo1 (p & -> & H1). cbn [fst snd].
  split; [exists p; split; [reflexivity| exact (hH2_reG _ _ (fun _ _ => True) s' mo1 H1 I)]| exact (hH2_G _ _ _ _ H1)].
Qed.

Lemma rt_free : forall X b n, sspec_rt OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.PhiPl (HRt ((b, n) :: X)) (Prog.raw_free b) (fun _ => HRt X).
Proof.
  intros X b n. apply sspec_rt_of_mspec; [apply mtree_raw_free|]. intros s mo HH.
  pose proof (hH2_free X (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.Gso s) b n (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.frame_ok_Gso s) s mo (hH2_Gso _ s mo HH)) as H.
  eapply etwf_mono; [exact H|]. intros [u s'] mo1 H1. cbn [fst snd].
  split; [exact (hH2_reG _ _ (fun _ _ => True) s' mo1 H1 I)| exact (hH2_G _ _ _ _ H1)].
Qed.

Lemma rt_df : forall X b n, sspec_rt OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.PhiPl (HRt ((b, n) :: X)) (al_df alP b) (fun _ => HRt X).
Proof. intros X b n. change (al_df alP b) with (Prog.raw_free b). exact (rt_free X b n). Qed.

Lemma rt_gf : forall X p n, sspec_rt OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.PhiPl (HRt ((fst p, n) :: X)) (al_gf alP p) (fun _ => HRt X).
Proof. intros X p n. change (al_gf alP p) with (Prog.raw_free (fst p)). exact (rt_free X (fst p) n). Qed.

(** the harness's malloc: Prog's block, then a picked address *)
Lemma rt_gm : forall X n, 1 <= n <= PAIR_NMAX -> hsumP X + n <= PAIR_BUDGETA -> Z.of_nat (length X) < PAIR_NLIVE ->
  sspec_rt OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.PhiPl (HRt X) (al_gm alP n) (fun r s mo => exists p, r = Some p /\ HRt ((fst p, n) :: X) s mo).
Proof.
  intros X n Hn Hb Hl. destruct (budget_rt X n Hb Hl) as [Hb' Hl']. change (al_gm alP n) with (g_malloc_s n).
  apply sspec_rt_of_mspec; [apply mtree_g_malloc_s|]. intros s mo HH.
  assert (M : mspec (hH2 X (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.Gso s)) (g_malloc_s n)
                (fun r s' mo1 => exists p, r = Some p /\ hH2 ((fst p, n) :: X) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.Gso s) s' mo1)).
  { unfold g_malloc_s. eapply mspec_bind; [exact (hH2_malloc X (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.Gso s) n (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.frame_ok_Gso s) ltac:(lia) Hb' Hl')|].
    intros [b|]; cbv beta iota.
    - eapply mspec_bind;
        [apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.mspec_pick1 (fun s2 mo2 => exists p, Some b = Some p /\ hH2 ((p, n) :: X) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.Gso s) s2 mo2))|].
      intros bs. apply mspec_ret. intros s2 mo2 (p & E & H2). injection E as <-.
      exists (b, hd 0 bs). split; [reflexivity| exact H2].
    - apply mspec_ret. intros s2 mo2 (p & E & _). discriminate E. }
  pose proof (M s mo (hH2_Gso X s mo HH)) as H.
  eapply etwf_mono; [exact H|]. intros [r s'] mo1 (p & -> & H1). cbn [fst snd].
  split; [exists p; split; [reflexivity| exact (hH2_reG _ _ (fun _ _ => True) s' mo1 H1 I)]| exact (hH2_G _ _ _ _ H1)].
Qed.

Lemma rt_perm : forall X Y s mo, Permutation X Y -> HRt X s mo -> HRt Y s mo.
Proof. intros X Y s mo HP HH. exact (hH2_perm X Y _ s mo HP HH). Qed.

Lemma rt_so : forall X s mo so, HRt X s mo -> HRt X (Prog.set_so_ps so s) mo.
Proof. intros X s mo so HH. exact (hH2_other X _ s (Prog.set_so_ps so s) mo HH eq_refl eq_refl I). Qed.

Lemma rt_obs : forall X s mo n rsp mo' evs, HRt X s mo -> obs_node n -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.PhiPl n mo -> nstep_rt n mo rsp mo' evs ->
  HRt X s mo'.
Proof.
  intros X s mo n rsp mo' evs HH Hn _ Hst.
  destruct (hH2_minv _ _ _ _ HH) as [Hmi Hh].
  destruct (obs_rt_kl n mo rsp mo' evs Hn Hmi Hh Hst) as ([Hh' Hmi'] & Hvm).
  exact (hH2_model X _ s mo mo' HH Hmi' Hh' Hvm (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngR.obs_rt_kernel n mo rsp mo' evs Hn Hst) I).
Qed.

(** THE PLAIN LAWS AT nstep_rt *)
Theorem plain_laws_rt : alloc_laws_rt OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.PhiPl HRt alP.
Proof.
  constructor; [exact rt_dm| exact rt_df| exact rt_gm| exact rt_gf| exact rt_perm| exact rt_so| exact rt_obs].
Qed.

(** the demonic heap at the plain entry model *)
Lemma HRt_entry : forall v inp t b mb sp, 0 < bv_unsigned t < PID_MAX_ENVELOPE ->
  valid_brk psegs b -> bv_unsigned sp - stack_max_size = alloc_ceiling ->
  mmap_base_min <= bv_unsigned mb -> in_channel_reader inp = true -> valid_image inp ->
  HRt [] OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainTop.sP0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainPair.moEv v b mb sp inp t).
Proof.
  intros v inp t b mb sp Ht Hb Hsp Hmb Hcr Hvi. destruct OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainP1.entry_common as (E1 & E2 & E3).
  (*         (lps 7706): the real entry carries the run's vDSO draw; heap_entry2 has it *)
  assert (H2 : heap_entry2 psegs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainPair.moEv v b mb sp inp t)).
  { exists b, mb, sp, Equivalence.ShippedBudgets.lim_source, inp, t, v.
    split; [reflexivity|]. split; [exact Ht|]. split; [exact Hb|]. split; [exact E1|].
    split; [exact E2|]. split; [exact Hsp|]. split; [exact E3|]. split; [exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtWireTop.lim2_source_ok|].
    split; [exact Hmb| split; [exact Hcr| exact Hvi]]. }
  exact (hH2_init psegs _ (fun _ _ => True) H2 I).
Qed.

End Plain.
