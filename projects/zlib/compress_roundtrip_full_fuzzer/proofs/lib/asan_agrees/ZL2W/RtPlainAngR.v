(** * ZL2W.RtPlainAngR (unit-d,           ;           s1, A4 r5b). NEW.
    A4 r5b's ANGELIC plain law, PROVED: [plain_laws_ang : alloc_laws_ang PhiPl HPa alP] (ZL2.RtPairAN r5b, b3b282f8).
    - [raw_malloc_A] / [raw_free_A]:       's raw_malloc_L2 / raw_free_L2 (Spec/LBC/LB_Raw2), ANGELIC: from QI2 and the
      placement invariant RtPlainAngV.PLA, SOME granted path of Prog.raw_malloc / raw_free ends Ok with PLA kept
      (        , team-lead R6-iv: RtPlainAngV.membedA3P, for malloc at Spec/LBC/LB_MapCapRaw.raw_malloc_cap's
      tight budget with its request cap mcapL (1 <= n <= 2^30, the pair law's PAIR_NMAX; PHI PQ2 <= 2^28 + 2^24:
      PHI_PQ2_le), for free at LBUDGET2 (free's tree has no map-creating mmap: RtPlainAngC.mcapL_mmc0));
    - the angelic invariant [HPa X] = RtHeapInst2's demonic heap [hH2 X (fun _ _ => True)] AND [PLA]. Each law's post
      comes from the DEMONIC law (RtHeapInst2.hH2_malloc / hH2_free) applied to the one path (an nstep_ok path of a
      memory-only tree is an nstep path, ZL2.RtPairMem.memtree_path, which also gives obs_eq); PLA from the angelic run;
    - r5b's budget premises map one to one: hsumP X + n <= PAIR_BUDGETA (2^31) is RtHeapInst2's hsumB X + n <= BUD2,
      and length X < PAIR_NLIVE (64) is its length X < NLIVE2. *)

From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngE.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngV.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngC.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.LBC.LB_MapCapRaw.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(* kitfix4 alias stage: Module PP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain expanded *)
(* kitfix4 alias stage: Module AE := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngE expanded *)
(* kitfix4 alias stage: Module AV := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngV expanded *)
Module AC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngC.
Module MCR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.LBC.LB_MapCapRaw.

Section RA.
Context {CE__ : Ceiling}.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** ** 1. raw_malloc / raw_free, ANGELIC (the qtree2 derivations are LB_Raw2's, word for word) *)

Theorem raw_malloc_A X P n s mo : 1 <= n <= 2 ^ 30 -> PHI P <= 2 ^ 28 + 2 ^ 24 -> QI2 X P s mo -> ROOMX X P n ->
  PHI P + R63X X + bigb n <= LBUDGET2 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngV.PLA mo ->
  exists r s' mo', tpath nstep_ok (raw_malloc n s) mo [] (Ok (r, s')) mo' /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngV.PLA mo'.
Proof.
  intros Hn HPhi HQ HRX HB HPL.
  (*          (R6-iv): the qtree2 at the tight budget AND the angelic cap, from Spec/LBC/LB_MapCapRaw *)
  destruct (MCR.raw_malloc_cap X P n s mo Hn HPhi HQ HRX HB) as (L & Bs & HK & HL & HN & HBs & QT2 & HC).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngV.membedA3P (cmalloc (ps_m s) n) (fun _ _ => True) LB_Raw.GT Bs L s mo HBs LB_Raw.frame_ok_GT QT2 HC
              HK HL HN I HPL)
    as ([st' p] & s1 & mo1 & _ & Hpok & _ & _ & _ & _ & _ & _ & _ & HPL1 & _).
  exists (match p with Some slot => Some (slot, fresh_off st' slot n) | None => None end), (set_m st' s1), mo1.
  split; [| exact HPL1].
  unfold raw_malloc. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngE.tp_mbind; [apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngE.tp_get|]. cbv beta.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngE.tp_mbind; [exact Hpok|]. cbv beta iota.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngE.tp_mbind; [apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngE.tp_upd| cbv beta; apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngE.tp_ret].
Qed.

Theorem raw_free_A X P p n s mo : QI2 ((p, n) :: X) P s mo -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngV.PLA mo ->
  exists s' mo', tpath nstep_ok (raw_free p s) mo [] (Ok (tt, s')) mo' /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngV.PLA mo'.
Proof.
  intros [(st & L & BL & LS & Est & INV & SI & HAQ & HK & HL & HN & HP) [HB HNG]] HPL.
  assert (Hin : In (fst p, n) (map bs BL)) by (eapply Permutation_in; [exact HP| left; reflexivity]).
  apply in_map_iff in Hin as ([[c off] n'] & Ebs & Hk). unfold bs in Ebs. cbn in Ebs.
  assert (Ec : c = fst p) by congruence. assert (En : n' = n) by congruence. subst n'.
  rewrite R63X_cons in HB. pose proof (bigb_nonneg n) as BBn.
  pose proof (R63X_eq _ _ HP) as R63E. rewrite R63X_cons in R63E.
  pose proof (lcnt_le_NG st L BL LS P INV SI HAQ HNG) as HCNT.
  assert (QT : qtree LBUDGET2 L (cfree (ps_m s) (Some (fst p))) (fun _ _ => True)).
  { rewrite <- Est, <- Ec.
    eapply (qtree_of_full pans0 pupd0 pans0_range (RR := FREL)).
    - exact (free_fq st L BL LS P c off n LBUDGET2 INV SI HAQ Hk ltac:(unfold LBUDGET2, KLIM2, PGSZ in *; lia)).
    - exact (free_control pans0 pupd0 st (aadd c (UNIT * off)) c tt (INVL_hdr_ok pans0 pupd0 st L BL LS c off n INV Hk)).
    - intros; exact I. }
  assert (QT2 : qtree2 LBUDGET2 L (cfree (ps_m s) (Some (fst p))) (fun _ _ => True)).
  { apply (qtree2_of_mmc _ LBUDGET2 L _ 0 QT (mmc_cfree _ _)); lia. }
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngV.membedA3P (cfree (ps_m s) (Some (fst p))) (fun _ _ => True) LB_Raw.GT LBUDGET2 L s mo ltac:(lia)
              LB_Raw.frame_ok_GT QT2 (AC.mcapL_mmc0 _ L (mmc_cfree _ _)) HK HL HN I HPL)
    as (st' & s1 & mo1 & _ & Hpok & _ & _ & _ & _ & _ & _ & _ & HPL1 & _).
  exists (set_m st' s1), mo1. split; [| exact HPL1].
  unfold raw_free. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngE.tp_mbind; [apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngE.tp_get|]. cbv beta.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngE.tp_mbind; [exact Hpok|]. cbv beta. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngE.tp_upd.
Qed.

(** a pick path: any choice *)
Lemma tp_pick : forall (step : node -> Model -> resp -> Model -> list event -> Prop) k bs (s : PState) mo,
  tpath step (Monad.mpick k s) mo [] (Ok (Monad.fit k bs, s)) mo.
Proof. intros. cbn [Monad.mpick tpath]. exists bs. cbn [tpath]. auto. Qed.

(** ** 2. The angelic invariant and its seven laws *)

Definition HPa (X : list (bptr * Z)) : PState -> Model -> Prop :=
  fun s mo => hH2 X (fun _ _ => True) s mo /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngV.PLA mo.

Lemma budget_map : forall X n, hsumP X + n <= PAIR_BUDGETA -> Z.of_nat (length X) < PAIR_NLIVE ->
  hsumB X + n <= BUD2 /\ Z.of_nat (length X) < NLIVE2.
Proof.
  intros X n Hb Hl. change (hsumB X) with (hsumP X). unfold BUD2, NLIVE2, PAIR_BUDGETA, PAIR_NLIVE in *. lia.
Qed.

(**          (R6-iv): the heap instance's reserve is at most 2^28 + 2^24 (Spec/LBC/LB_MapCapRaw.raw_malloc_cap's
    premise;         's PhiProbe measured the bracket) *)
Lemma PHI_PQ2_le : PHI PQ2 <= 2 ^ 28 + 2 ^ 24.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.

Lemma angP_dm : forall X n, 1 <= n <= PAIR_NMAX -> hsumP X + n <= PAIR_BUDGETA -> Z.of_nat (length X) < PAIR_NLIVE ->
  sspecA (HPa X) (al_dm alP n) (fun r s mo => exists b, r = Some b /\ HPa ((b, n) :: X) s mo).
Proof.
  intros X n Hn Hb Hl s mo [HH HPL]. change (al_dm alP n) with (raw_malloc n).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.size_ok n Hn) as [H0 Ho]. destruct (budget_map X n Hb Hl) as [Hb2 Hl2].
  pose proof HH as (HO & HQ & HF).
  destruct (raw_malloc_A X PQ2 n s mo ltac:(unfold PAIR_NMAX in Hn; lia) PHI_PQ2_le HQ (ROOMX_PQ2 X n Hl2)
              (PHIX_PQ2 X n HF ltac:(lia) Hb2) HPL)
    as (r & s' & mo' & Hpok & HPL').
  destruct (memtree_path _ mo [] _ mo' (mtree_raw_malloc n s) Hpok) as (_ & O & Hp).
  pose proof (hH2_malloc X (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.Gso s) n (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.frame_ok_Gso s) ltac:(lia) Hb2 Hl2 s mo
                (hH2_reG X _ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.Gso s) s mo HH eq_refl)) as HD.
  pose proof (twf_tpath _ _ _ _ _ _ HD Hp) as HQ'. cbv beta iota in HQ'. cbn [fst snd] in HQ'.
  destruct HQ' as (b & -> & HH').
  exists (Some b), s', mo'. split; [exact Hpok|].
  split; [exists b; split; [reflexivity| split; [exact (hH2_reG _ _ _ s' mo' HH' I)| exact HPL']]|].
  split; [exact (hH2_G _ _ _ _ HH')| exact O].
Qed.

Lemma angP_gm : forall X n, 1 <= n <= PAIR_NMAX -> hsumP X + n <= PAIR_BUDGETA -> Z.of_nat (length X) < PAIR_NLIVE ->
  sspecA (HPa X) (al_gm alP n) (fun r s mo => exists p, r = Some p /\ HPa ((fst p, n) :: X) s mo).
Proof.
  intros X n Hn Hb Hl s mo HPs.
  destruct (angP_dm X n Hn Hb Hl s mo HPs) as (r & s' & mo' & Hpok & (b & -> & HPa') & Hso & O).
  change (al_dm alP n s) with (raw_malloc n s) in Hpok.
  exists (Some (b, hd 0 (Monad.fit 1 []))), s', mo'. change (al_gm alP n) with (g_malloc_s n).
  split; [| split; [exists (b, hd 0 (Monad.fit 1 [])); split; [reflexivity| exact HPa']| split; [exact Hso| exact O]]].
  unfold g_malloc_s. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngE.tp_mbind; [exact Hpok|]. cbv beta iota.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngE.tp_mbind; [apply (tp_pick nstep_ok 1 [])| cbv beta; apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngE.tp_ret].
Qed.

Lemma angP_df : forall X b n, sspecA (HPa ((b, n) :: X)) (al_df alP b) (fun _ => HPa X).
Proof.
  intros X b n s mo [HH HPL]. change (al_df alP b) with (raw_free b).
  pose proof HH as (HO & HQ & HF).
  destruct (raw_free_A X PQ2 b n s mo HQ HPL) as (s' & mo' & Hpok & HPL').
  destruct (memtree_path _ mo [] _ mo' (mtree_raw_free b s) Hpok) as (_ & O & Hp).
  pose proof (hH2_free X (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.Gso s) b n (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.frame_ok_Gso s) s mo (hH2_reG _ _ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.Gso s) s mo HH eq_refl)) as HD.
  pose proof (twf_tpath _ _ _ _ _ _ HD Hp) as HH'. cbv beta iota in HH'. cbn [fst snd] in HH'.
  exists tt, s', mo'. split; [exact Hpok|].
  split; [split; [exact (hH2_reG _ _ _ s' mo' HH' I)| exact HPL']|].
  split; [exact (hH2_G _ _ _ _ HH')| exact O].
Qed.

Lemma angP_gf : forall X p n, sspecA (HPa ((fst p, n) :: X)) (al_gf alP p) (fun _ => HPa X).
Proof. intros X p n. change (al_gf alP p) with (raw_free (fst p)). exact (angP_df X (fst p) n). Qed.

Lemma angP_perm : forall X Y s mo, Permutation X Y -> HPa X s mo -> HPa Y s mo.
Proof. intros X Y s mo HP [HH HPL]. split; [exact (hH2_perm X Y _ s mo HP HH)| exact HPL]. Qed.

Lemma angP_so : forall X s mo so, HPa X s mo -> HPa X (set_so_ps so s) mo.
Proof. intros X s mo so [HH HPL]. split; [exact (hH2_other X _ s (set_so_ps so s) mo HH eq_refl eq_refl I)| exact HPL]. Qed.

(*          (          ), lps 7706: RtHeapInst2.hH2_model also asks that the kernel build is kept. An observation
   node's step keeps it (the case split of Lib/Nodes.nstep_kernel, here over obs_node and with no nsafe; one script
   for every obs_node case, so it serves the 5-node and the DECIDE (c) 8-node obs_node) *)
Local Ltac obs_kernel_tac H mo :=
  lazymatch type of H with
  | nstep (NWritev _ _) _ _ _ _ => cbn [nstep] in H; destruct H as (-> & _); reflexivity
  | nstep (NRead ?fd _ _) _ _ _ _ =>
      cbn [nstep] in H; destruct H as [_ H];
      destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [ent|]; [destruct ent|];
      try contradiction;
      first [ (destruct H as [_ ->]; reflexivity)
            | (match type of H with context [if ?b then _ else _] => destruct b end;
               cbv zeta in H; destruct H as [_ ->]; reflexivity) ]
  | nstep (NClose _) _ _ _ _ =>
      cbn [nstep] in H; destruct H as (_ & _ & H); destruct (fd_lookup _ _); destruct H as [_ ->]; reflexivity
  | nstep (NIoctl _ _) _ _ _ _ => cbn [nstep] in H; destruct H as (_ & _ & ->); reflexivity
  | nstep (NFstat _ _) _ _ _ _ =>
      cbn [nstep] in H; destruct H as (e & _ & H);
      destruct (check_fstat_shape _ _ _ _ _ _ _ H) as [-> | (id & sp & ->)]; reflexivity
  | nstep (NGetcwd _ _) _ _ _ _ => cbn [nstep] in H; destruct H as (_ & -> & _); reflexivity
  | nstep (NOpenR ?path) _ _ _ _ =>
      cbn [nstep] in H; destruct H as [_ H]; destruct (orel0x_cases path) as [(Hne & Hl) | Hs];
      [ apply orel0x_plain in H; [|exact Hne|exact Hl];
        destruct H as [(e & _ & _ & ->) | Hr]; [reflexivity|];
        unfold oarm_rel in Hr; rewrite Z.eqb_refl in Hr;
        destruct (ores_of 0 mo path) as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
          cbn [resolved_rel] in Hr; try contradiction; try (destruct Hr as [_ ->]; reflexivity);
          unfold open_ok_rel in Hr; destruct Hr as [(e & _ & _ & ->) | (_ & _ & ->)]; reflexivity
      | destruct (orel0x_short path mo _ _ Hs H) as [-> _]; reflexivity ]
  | context [nstep (NOpen ?path) _ _ _ _] =>
      destruct (path_max <=? length path)%nat; [destruct H as (_ & -> & _); reflexivity|];
      cbn [nstep] in H; destruct H as [_ H]; destruct H as [(e & _ & _ & ->) | Hr]; [reflexivity|];
      unfold resolved_rel in Hr;
      destruct (open_res_of mo path) as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
        try contradiction; try (destruct Hr as [_ ->]; reflexivity);
        try unfold open_ok_rel in Hr; destruct Hr as [(e & _ & _ & ->) | (_ & _ & ->)]; reflexivity
  end.

Lemma obs_rt_kernel : forall n mo eff mo' evs, obs_node n -> nstep_rt n mo eff mo' evs -> m_kernel mo' = m_kernel mo.
Proof.
  intros n mo eff mo' evs Hn H. destruct n; try contradiction; cbn [nstep_rt] in H.
  all: obs_kernel_tac H mo.
Qed.

Lemma angP_obs : forall X s mo n rsp mo' evs, HPa X s mo -> obs_node n -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.PhiPl n mo -> nstep_ok n mo rsp mo' evs ->
  HPa X s mo'.
Proof.
  intros X s mo n rsp mo' evs [HH HPL] Hn _ [Hst _].
  destruct (hH2_minv _ _ _ _ HH) as [Hmi Hh].
  destruct (obs_rt_kl n mo rsp mo' evs Hn Hmi Hh Hst) as ([Hh' Hmi'] & Hvm).
  split; [exact (hH2_model X _ s mo mo' HH Hmi' Hh' Hvm (obs_rt_kernel n mo rsp mo' evs Hn Hst) I)|].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngV.PLA in *. rewrite Hvm. exact HPL.
Qed.

(** THE ANGELIC PLAIN LAW (A4 r5b's cut-cover) *)
Theorem plain_laws_ang : alloc_laws_ang OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.PhiPl HPa alP.
Proof.
  constructor; [exact angP_dm| exact angP_df| exact angP_gm| exact angP_gf| exact angP_perm| exact angP_so| exact angP_obs].
Qed.

End RA.
