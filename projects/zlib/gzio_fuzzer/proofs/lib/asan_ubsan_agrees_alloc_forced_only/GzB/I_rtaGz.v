(* SPDX-License-Identifier: MIT *)
                                                  
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface RT_state RT_rep RT_artfacts RT_icfacts TopA_iodefs I_consts I_qck R_m2s I_strnlenw I_strlen R_isPoisoned F_achk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import IcptGz I_readH I_writeH I_amemmovew I_memmoveL I_strrchr I_strrchrL.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Open Scope Z_scope.

(* RT_iclifts.rta_shw, from RT_icfacts' four range classes *)
Lemma rta_shw_g : forall Σ m p n, ART RTA Σ m -> 0 < n -> rng_class RTA Σ p n -> qc_words m p n /\ region_in_mem p n.
Proof.
  intros Σ m p n HA N [(p0 & k0 & I & L1 & L2) | [(f & k & I & L1 & L2) | [(L1 & L2) | (L1 & L2)]]].
  - exact (rta_shw_live Σ m HA p0 k0 p n I L1 L2 ltac:(lia)).
  - exact (rta_shw_frame Σ m HA f k p n I L1 L2 ltac:(lia)).
  - exact (rta_shw_stack Σ m HA p n L1 L2 ltac:(lia)).
  - exact (rta_shw_img Σ m HA p n L1 L2 ltac:(lia)).
Qed.

Lemma rta_io : forall Σ m, ART RTA Σ m ->
  Forall (fun p => rw_cells bsegs m (fst p) (snd p)) io_rw /\ Forall (fun p => ro_cells bsegs m (fst p) (snd p)) io_ro.
Proof.
  intros Σ m HA. pose proof (ART_consts Σ m HA) as C. unfold consts_rep, icells_rep in C.
  repeat match goal with X : _ /\ _ |- _ => destruct X end.
  split; assumption.
Qed.

(* asan_inited as the __asan_memmove fast path reads it, through its GOT cell *)
Lemma rta_inited_got : forall Σ m, ART RTA Σ m ->
  ro_cells bsegs m 0xc95d8 [C8 (Z_to_bv 64 0xd2a59)] /\ ro_cells bsegs m 0xd2a59 [C1 (Z_to_bv 8 1)].
Proof.
  intros Σ m HA. pose proof (ART_consts Σ m HA) as C. unfold consts_rep, icells_rep in C.
  repeat match goal with X : _ /\ _ |- _ => destruct X end.
  split; assumption.
Qed.

Lemma ro_row : forall m a cs, Forall (fun p => ro_cells bsegs m (fst p) (snd p)) io_ro -> In (a, cs) io_ro -> ro_cells bsegs m a cs.
Proof. intros m a cs F I. rewrite Forall_forall in F. exact (F (a, cs) I). Qed.

Lemma rw_row : forall m a cs, Forall (fun p => rw_cells bsegs m (fst p) (snd p)) io_rw -> In (a, cs) io_rw -> rw_cells bsegs m a cs.
Proof. intros m a cs F I. rewrite Forall_forall in F. exact (F (a, cs) I). Qed.

Local Ltac in_rows := cbv [io_ro io_rw]; cbn [In]; repeat (first [left; reflexivity | right]).

Lemma rta_m2s : forall Σ m, ART RTA Σ m -> m2s_cells m.
Proof. intros Σ m HA. exact (proj2 (proj2 (proj2 (proj2 (rta_icells_all Σ m HA))))). Qed.

Lemma rta_inited : forall Σ m, ART RTA Σ m -> rw_cells bsegs m g_asan_inited [C1 (Z_to_bv 8 1)].
Proof.
  intros Σ m HA. destruct (rta_icells_all Σ m HA) as (_ & _ & _ & (_ & _ & _ & _ & _ & AI & _) & _). exact AI.
Qed.

Lemma rta_rd : forall Σ m, ART RTA Σ m ->
  rw_cells bsegs m g_asan_inited [C1 (Z_to_bv 8 1)] /\ rw_cells bsegs m g_REAL_read [C8 (Z_to_bv 64 e_musl_read)] /\ m2s_cells m.
Proof.
  intros Σ m HA. split; [exact (rta_inited Σ m HA)| split; [| exact (rta_m2s Σ m HA)]].
  apply (rw_row m); [exact (proj1 (rta_io Σ m HA))| unfold g_REAL_read, e_musl_read; in_rows].
Qed.

Lemma rta_wr : forall Σ m, ART RTA Σ m ->
  rw_cells bsegs m g_asan_inited [C1 (Z_to_bv 8 1)] /\ ro_cells bsegs m 0xca7b8 [C8 (Z_to_bv 64 0xc727c)] /\ m2s_cells m.
Proof.
  intros Σ m HA. split; [exact (rta_inited Σ m HA)| split; [| exact (rta_m2s Σ m HA)]].
  apply (ro_row m); [exact (proj2 (rta_io Σ m HA))| in_rows].
Qed.

Lemma rta_mm : forall Σ m, ART RTA Σ m -> amm_inited m /\ m2s_cells m.
Proof. intros Σ m HA. split; [exact (rta_inited_got Σ m HA)| exact (rta_m2s Σ m HA)]. Qed.

(* the REAL(strrchr) cell; the flag byte is the caller's until io_ro carries it *)
Lemma rta_sr : forall Σ m, ART RTA Σ m -> ro_cells bsegs m 0x1639a5 [C1 (Z_to_bv 8 1)] ->
  icells_sn m /\ icells_sl m /\ srr_cells m /\ m2s_cells m.
Proof.
  intros Σ m HA FLG.
  destruct (rta_icells_all Σ m HA) as (_ & _ & _ & ICS & M2S).
  split; [exact ICS| split; [exact (rta_icells_sl Σ m HA)| split; [split; [exact FLG|]| exact M2S]]].
  apply (ro_row m); [exact (proj2 (rta_io Σ m HA))| in_rows].
Qed.

(* frx_cell_gz (GzFPB/BridgeB), the REAL(frexpl) cell *)
Lemma rta_frx : forall Σ m, ART RTA Σ m -> ro_cells bsegs m 0xca7a8 [C8 (Z_to_bv 64 0xba714)].
Proof. intros Σ m HA. apply (ro_row m); [exact (proj2 (rta_io Σ m HA))| in_rows]. Qed.

(* a CS_ACC range in the image is checkable: acc from static_acc, each byte's shadow word and the range's region from
   RT_icfacts.rta_shw_img *)
Lemma rta_chkr_cs : forall Σ m p q, ART RTA Σ m -> In (p, q) CS_ACC -> 0x10000 <= p -> p < q -> q <= SEGTOP_A ->
  q - p <= 2^40 -> chkr m p (q - p).
Proof.
  intros Σ m p q HA I P0 PQ QS QB.
  pose proof (ART_shadow Σ m HA) as (_ & _ & _ & SA).
  unfold static_acc in SA. rewrite Forall_forall in SA. pose proof (SA (p, q) I) as AC. cbn [fst snd] in AC.
  split; [exact AC| split; [| split; [exact (proj2 (rta_shw_img Σ m HA p (q - p) P0 ltac:(lia) ltac:(lia)))| exact QB]]].
  intros i Hi. destruct (rta_shw_img Σ m HA (p + i) 1 ltac:(lia) ltac:(lia) ltac:(lia)) as (QW & _).
  destruct (QW ltac:(lia)) as (w1 & _ & W1 & _). exists w1. exact W1.
Qed.

Local Ltac cs_in := cbv [CS_ACC]; cbn [In]; repeat (first [left; reflexivity | right]).
Local Ltac rod_cs HA p q := exact (rta_chkr_cs _ _ p q HA ltac:(cs_in) ltac:(lia) ltac:(lia)
                                     ltac:(unfold SEGTOP_A; lia) ltac:(lia)).

(* rod_chk_fp_gz (GzFPB/BridgeB): fmt_fp's six read-only strings, at GzFPA/A/F_fpA_kit's addresses *)
Lemma rta_rod : forall Σ m, ART RTA Σ m ->
  chkr m 79898 18 /\ chkr m 82472 1 /\ chkr m 0x16fcc 3 /\ chkr m 0x18ecc 3 /\ chkr m 0x1dfa9 3 /\ chkr m 0x1ea2d 3.
Proof.
  intros Σ m HA.
  split; [rod_cs HA 0x1381a 0x1382c|]. split; [rod_cs HA 0x14228 0x14229|]. split; [rod_cs HA 0x16fcc 0x16fcf|].
  split; [rod_cs HA 0x18ecc 0x18ecf|]. split; [rod_cs HA 0x1dfa9 0x1dfac| rod_cs HA 0x1ea2d 0x1ea30].
Qed.

(* ARTM_A reads the vm maps, the eager budget and artm_sys, never the file system *)
Lemma rta_with_fs : forall Σ mo fs, ARTM RTA Σ mo -> ARTM RTA Σ (with_fs fs mo).
Proof. intros Σ mo fs H. exact H. Qed.

Theorem rta_read_heap : read_icontract_heap RTA.
Proof. eapply read_heap_ok; first [exact rta_art_facts | exact rta_rd | exact rta_shw_g | exact rip_proof]. Qed.

Theorem rta_write_fileW : write_icontract_fileW RTA.
Proof. eapply write_fileW_ok; first [exact rta_art_facts | exact rta_wr | exact rta_shw_g | exact rta_with_fs | exact rip_proof]. Qed.

Theorem rta_write_fileA : write_icontract_fileA RTA.
Proof. eapply write_fileA_ok; first [exact rta_art_facts | exact rta_wr | exact rta_shw_g | exact rta_with_fs | exact rip_proof]. Qed.

Theorem rta_read_heap_any : read_icontract_heap_any RTA.
Proof. eapply read_heap_any_ok; first [exact rta_art_facts | exact rta_rd | exact rta_shw_g | exact rip_proof]. Qed.

Theorem rta_write_fileA_nc : write_icontract_fileA_nc RTA.
Proof. eapply write_fileA_nc_ok; first [exact rta_art_facts | exact rta_wr | exact rta_shw_g | exact rta_with_fs | exact rip_proof]. Qed.

Theorem rta_asan_memmove : memmove_icontract RTA e_asan_memmove.
Proof. eapply asan_memmove_lift; first [exact rta_art_facts | exact rip_proof | exact rta_mm | exact rta_shw_g]. Qed.

Theorem rta_memmove : memmove_icontract RTA e_memmove.
Proof. eapply memmove_lift; first [exact rta_art_facts | exact rip_proof | exact rta_mm | exact rta_shw_g]. Qed.

Theorem rta_strrchr : (forall Σ m, ART RTA Σ m -> ro_cells bsegs m 0x1639a5 [C1 (Z_to_bv 8 1)]) -> strrchr_icontract RTA.
Proof.
  intros FLG. eapply strrchr_lift; first [exact rta_art_facts | exact rip_proof | exact rta_shw_g
                                        | intros Σ m HA; exact (rta_sr Σ m HA (FLG Σ m HA))].
Qed.
