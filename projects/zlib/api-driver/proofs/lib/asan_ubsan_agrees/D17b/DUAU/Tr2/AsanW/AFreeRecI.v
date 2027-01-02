(*                      (                        , owner; split                                ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/AFreeRecI.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                                (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines decided by hand: REVIEW-DEC 65536 / 1048576 are values (65536 also the image floor,         on AU as on DUA), unchanged. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*                      (                            ; handed over by             ,                                         ):
   r2 port (ASan pin         ) of         D17b/AsanW/AFreeRecI.v (0 replay lines):             's relabel_a1 + repath_a1 +
   declines_a1 base          (builtin_tls cells as AHeapP.fake_untouched's (addr! (ATP - 8)) / (ATP + 8) / (ATP + 0x28));
              the AddrEval import (addr!). Statements =        's. *)
(* reloc14 a5695ffb036dfb5b5597f2dd12ab838d *)
(* mmap-port (AFreeRec,          ): the instance's two munch-only frame laws that AFreeRec's Section takes (W2's
   continuation carries no wmono, W8 unmaps):
   - afake_mframe_AFAKE : AFreeRec.afake_mframe AFAKE (AFake_iface.afake_frame without wmono: every component is a
     cell or a writable range outside W, so munch keeps its bytes and its writable view);
   - adepot_mframe_I : ARecycleS.adepot_mframe at the instance's holes (ADepot.adepot_frame without wmono).
   NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Step Frame Arr Tac InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (*            addr! (D2 .. D4) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg ABase ALayout FsKit AFake_iface ADepot_iface ADepot F_adepot.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARep AHeapP ASec F_afree_arep ARecycleS AFreeRec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ADorecD ARepFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.

(** the fake hole: AFake_iface.afake_frame with ADorecD.cells_munchD for its cells and writable ranges *)
Lemma afake_mframe_AFAKE : afake_mframe AFAKE.
Proof.
  intros L LB m m' W (G & CE & (h0 & h1 & h2 & hs & HS) & LOG & NGC & DC1 & DC2 & FL & LV) MU UT T48.
  pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11). unfold FAKESZ in *.
  pose proof (ablk_lin _ _ G2) as (GL1 & GL2 & GL3 & GL4). unfold AIMG_HI in GL1.
  destruct G5 as (G5s & G5i & G5). destruct G7 as (G7s & G7i & G7). unfold iclr, sclr, AIMG_LO, AIMG_HI, KLS in G5s, G5i, G7s, G7i.
  assert (DF : disjoint_from W (al_fake L) 11571200) by (apply AFake_iface.disjoint_from_Forall; eapply Forall_impl; [|exact UT]; cbv beta; intros iv (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9); exact X1).
  assert (DS : disjoint_from W (shad (al_fake L)) (shlen 11571200)) by (apply AFake_iface.disjoint_from_Forall; eapply Forall_impl; [|exact UT]; cbv beta; intros iv (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9); exact X2).
  assert (DD : disjoint_from W (al_dtls L) 4096) by (apply AFake_iface.disjoint_from_Forall; eapply Forall_impl; [|exact UT]; cbv beta; intros iv (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9); exact X3).
  assert (D1 : disjoint_from W AddrAU.d__ZN14__interception19real___tls_get_addrE 8) by (apply AFake_iface.disjoint_from_Forall; eapply Forall_impl; [|exact UT]; cbv beta; intros iv (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9); exact X4).
  assert (D2 : disjoint_from W (addr! (ATP - 8)) 16) by (apply AFake_iface.disjoint_from_Forall; eapply Forall_impl; [|exact UT]; cbv beta; intros iv (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9); exact X5).
  assert (D3 : disjoint_from W (addr! (ATP + 8)) 8) by (apply AFake_iface.disjoint_from_Forall; eapply Forall_impl; [|exact UT]; cbv beta; intros iv (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9); exact X6).
  assert (D4 : disjoint_from W (addr! (ATP + 0x28)) 8) by (apply AFake_iface.disjoint_from_Forall; eapply Forall_impl; [|exact UT]; cbv beta; intros iv (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9); exact X7).
  assert (D5 : disjoint_from W (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x89) 1) by (apply AFake_iface.disjoint_from_Forall; eapply Forall_impl; [|exact UT]; cbv beta; intros iv (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9); exact X8).
  assert (D6 : disjoint_from W AddrAU.d__ZN11__sanitizer17current_verbosityE 4) by (apply AFake_iface.disjoint_from_Forall; eapply Forall_impl; [|exact UT]; cbv beta; intros iv (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9); exact X9).
  assert (DT : disjoint_from W (al_t L + 48) 16) by (apply AFake_iface.disjoint_from_Forall; eapply Forall_impl; [|exact T48]; cbv beta; intros iv HT; lia).
  split; [exact G|].
  split.
  { destruct CE as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8). unfold afake_cells.
    repeat lazymatch goal with |- _ /\ _ => split end;
      try (eapply ADorecD.cells_munchD; [eassumption| exact MU| cbn [cells_size csize Nat.add];
             first [assumption | eapply FsKit.disjoint_from_sub; [exact DD| lia| lia| lia]]]).
    destruct C8 as (bs8 & C8). exists bs8. eapply ADorecD.cells_munchD; [exact C8| exact MU|].
    cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact DT. }
  split.
  { exists h0, h1, h2, hs. eapply ADorecD.cells_munchD; [exact HS| exact MU| cbn; eapply FsKit.disjoint_from_sub; [exact DF| lia| lia| lia]]. }
  split; [eapply ADorecD.cells_munchD; [exact LOG| exact MU| cbn; eapply FsKit.disjoint_from_sub; [exact DF| lia| lia| lia]]|].
  split; [eapply ADorecD.cells_munchD; [exact NGC| exact MU| cbn; eapply FsKit.disjoint_from_sub; [exact DF| lia| lia| lia]]|].
  split.
  { destruct DC1 as (bs1 & DC1). exists bs1. eapply ADorecD.cells_munchD; [exact DC1| exact MU|].
    cbn [cells_size csize]. unfold AFake_iface.FAKESZ. rewrite Nat.add_0_r, Z2Nat.id by lia.
    eapply FsKit.disjoint_from_sub; [exact DF| lia| lia| lia]. }
  split.
  { destruct DC2 as (bs2 & DC2). exists bs2. eapply ADorecD.cells_munchD; [exact DC2| exact MU|].
    cbn [cells_size csize]. unfold AFake_iface.FAKESZ. rewrite Nat.add_0_r, Z2Nat.id by (rewrite ARepFrame.shlen_div; Z.div_mod_to_equations; lia).
    exact DS. }
  split.
  - intros c pos b Hc Hp Hb NZ. pose proof (fk_flag_range L c pos Hc Hp).
    rewrite (munch_outside_range W m m' (al_fake L) 11571200) in Hb by (assumption || lia). eauto.
  - intros c F n Hin. destruct (LV c F n Hin) as (Hc & Hn & pos & Hp & HF & Hb). split; [exact Hc|]. split; [exact Hn|].
    exists pos. split; [exact Hp|]. split; [exact HF|]. pose proof (fk_flag_range L c pos Hc Hp).
    rewrite (munch_outside_range W m m' (al_fake L) 11571200) by (assumption || lia). exact Hb.
Qed.

(** ADepot.rw_cells_agree / stk_agree without wmono: the writable view is read from the memory too *)
Lemma rw_cells_agreeM : forall m m' A cs,
  rw_cells asegs m A cs -> (forall x, A <= x < A + Z.of_nat (cells_size cs) -> m' (wa x) = m (wa x)) ->
  rw_cells asegs m' A cs.
Proof.
  intros m m' A cs [[WF B] (W0 & W1 & W)] E. pose proof (cells_bytes_length cs WF) as L.
  split; [split; [exact WF|]|].
  - eapply ADepot.bytes_at_agree; [exact B|]. rewrite L. exact E.
  - split; [lia|]. split; [lia|]. intros i Hi. unfold wview. rewrite E by lia. apply W. exact Hi.
Qed.

Lemma stk_agreeM : forall m m' lo hi,
  stk asegs m lo hi -> (forall x, lo <= x < hi -> m' (wa x) = m (wa x)) -> stk asegs m' lo hi.
Proof.
  intros m m' lo hi (H0 & H1 & H) E. split; [lia|]. split; [lia|]. intros a Ha.
  destruct (H a Ha) as [Hw (b & Hb)]. split.
  - unfold wview in *. rewrite E by lia. exact Hw.
  - exists b. unfold mrd in *. rewrite E by lia. exact Hb.
Qed.

(** the depot: ADepot.adepot_frame with the munch-only agreements *)
Lemma adepot_mframe_I : adepot_mframe (F_afree_arep.AHQ adepot_iface ASEC_of AFAKE).
Proof.
  intros L m m' W HD MU FA. cbn [ah_depot F_afree_arep.AHQ ADEPOT adepot_iface] in HD |- *.
  destruct HD as (D & WF & DC & LY).
  exists D. split; [exact WF|]. split; [| exact LY].
  pose proof LY as (_ & _ & LN0 & LN1 & LS0 & LS1 & _). unfold AIMG_HI in *.
  pose proof WF as (N1 & LK & HD & ND & CMP & TF0 & TFB & NB).
  pose proof (CNT_nonneg (al_U L) (dhs D) (Z.to_nat (dN D))) as CN.
  assert (OUT : forall x, (AddrAU.d__ZN11__sanitizerL10stackStoreE <= x < AddrAU.d__ZZN11__sanitizer17StackTracePrinter9GetOrInitEvE18stacktrace_printer \/ al_nodes L <= x < al_nodes L + 1048576 \/ al_store L <= x < al_store L + 8388608) ->
                         m' (wa x) = m (wa x)).
  { intros x Hx. apply (munch_point W m m' x MU); [lia|].
    clear - FA Hx. induction FA as [| [lo hi] W Hiv FA IH]; cbn; [exact I|]. split; [| exact IH].
    intros Hin. destruct (Hiv x Hin) as (A & B & C). cbn in *. lia. }
  destruct DC as (C1 & C2 & C3 & C4 & C5 & CT & CN' & SK1 & SK2).
  unfold SSTF, SSPTR, SSST, NUNIQ, MAP1, TAB in *.
  split; [eapply rw_cells_agreeM; [exact C1| intros x Hx; apply OUT; unfold SSTF, SSPTR, SSST, NUNIQ, MAP1, TAB in Hx; cbn in Hx; lia]|].
  split; [eapply rw_cells_agreeM; [exact C2| intros x Hx; apply OUT; unfold SSTF, SSPTR, SSST, NUNIQ, MAP1, TAB in Hx; cbn in Hx; lia]|].
  split; [eapply rw_cells_agreeM; [exact C3| intros x Hx; apply OUT; unfold SSTF, SSPTR, SSST, NUNIQ, MAP1, TAB in Hx; cbn in Hx; lia]|].
  split; [eapply rw_cells_agreeM; [exact C4| intros x Hx; apply OUT; unfold SSTF, SSPTR, SSST, NUNIQ, MAP1, TAB in Hx; cbn in Hx; lia]|].
  split; [eapply rw_cells_agreeM; [exact C5| intros x Hx; apply OUT; unfold SSTF, SSPTR, SSST, NUNIQ, MAP1, TAB in Hx; cbn in Hx; lia]|].
  split. { intros b Hb. eapply rw_cells_agreeM; [exact (CT b Hb)| intros x Hx; apply OUT; unfold SSTF, SSPTR, SSST, NUNIQ, MAP1, TAB in Hx; cbn in Hx; lia]. }
  split. { intros i Hi. eapply rw_cells_agreeM; [exact (CN' i Hi)| intros x Hx; apply OUT; unfold SSTF, SSPTR, SSST, NUNIQ, MAP1, TAB in Hx; cbn in Hx; lia]. }
  split. { eapply stk_agreeM; [exact SK1| intros x Hx; apply OUT; lia]. }
  eapply stk_agreeM; [exact SK2| intros x Hx; apply OUT; lia].
Qed.
End CANSEC1.
