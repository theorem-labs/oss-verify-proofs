(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/ADorecD.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                              (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; FrameShA is NOT ported to AU (                     ): its Require is re-pointed to the placed AU D17b.DUAU.Tr2.AsanW ARepFrame, AU's     home of shad_div (same statement and proof;                       ). REVIEW-HEX 0x7fff8000 / 0x10007fff8000 / 0x7fff7f800000: ASan shadow-layout constants (shadow offset 0x7fff8000, kHighMemBeg 0x10007fff8000, and the bounds derived from them; the same mapping on the AU runtime), kept with             rows as the DUA text's; REVIEW-DEC: 65536 =         (the image floor on AU as on DUA, or a size) and 1048576 = 2^20 are values, unchanged. VALUE CORRECTION (the AU build,       ;                        ): the RELRO page's shadow block, written in the DUA text as Z.shiftr (d_configuration_table - 736) 3 + 0x7fff8000 (.. + 1024; on ASan configuration_table - 736 lies in the RELRO page, seg2_lo + 0x300), is AU ARepFrame's rt3_hulls block (addr! (ASHOFF + AddrAU.seg2_lo / 8)) (.. + 1024): on AU configuration_table lies at seg2_lo + 0xd80, so the DUA spelling names another range (2 occurrence(s)). The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(* reloc14 68d84a6b3dbb1ca8b21dc4b2642c3e30 *)
(*            (W4's free-list piece (d), ADorecS r2 arep_secstepA): AREP with both holes off, across W8's footprint
   (lda_W), with no wmono (W8 unmaps the chunk). ARepExt.AREP_frame_ext's frame, munch-only:
   - every component of AREP is aknown, below ATOP, and apart from the instance window and the thread's stats;
   - every nonempty range of lda_W is at or above ATOP (the call's stack), inside the instance window, inside the
     stats, or nowhere aknown (the secondary pointer array, the chunk, its shadow, the chunks' header words: the
     clear lemmas of ASecFrame);
   - the instance cells and the stats are the caller's, at the new memory.
   The munch-only primitives are mmap-port's (F_alda.v), renamed and guarded at length 0; the component frames are
   ARepFrame's, munch-only. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr RunConst ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg AProto ABase ARep ARepQ AHeapP ASec ARecycleS ADorecS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ALayout ACanary ARepFrame ARepExt ASecFacts ASecFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepFrame.   (* r2 ARepFrame imports shad_div from FrameShA (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (*              addr! for the RELRO shadow block *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.

(** ** munch-only primitives: outside W, munch keeps the memory, so the read and the writable views *)
Lemma wr_at_munchD : forall W m m' A n, wr_at asegs m A n -> munch W m m' -> (0 < n -> disjoint_from W A n) ->
  wr_at asegs m' A n.
Proof.
  intros W m m' A n (Ha & Hn & H) Hm Hd. split; [lia|]. split; [lia|].
  intros i Hi. unfold wview. rewrite Hm; [apply H; exact Hi|].
  eapply disjoint_outside; [exact (Hd ltac:(lia))|]. rewrite wa_unsigned by lia. lia.
Qed.
Lemma cells_munchD : forall W m m' A cs, rw_cells asegs m A cs -> munch W m m' ->
  disjoint_from W A (Z.of_nat (cells_size cs)) -> rw_cells asegs m' A cs.
Proof.
  intros W m m' A cs [[Hwf Hb] Hw] Hm Hd. split; [split; [exact Hwf|]|].
  - eapply bytes_at_transport; [exact Hb| exact Hm|]. rewrite cells_bytes_length by assumption. exact Hd.
  - eapply wr_at_munchD; [exact Hw| exact Hm| intros _; exact Hd].
Qed.
Lemma junk_munchD : forall W m m' A n, junk_at m A n -> munch W m m' ->
  (0 < n -> disjoint_from W A n) -> junk_at m' A n.
Proof.
  intros W m m' A n [bs H] MU D. exists bs.
  pose proof H as H0. destruct H0 as [[[HL _] [B0 [B1 B]]] [W0 [W1 WR]]]. cbn in HL, B1, W1.
  destruct (Z.lt_ge_cases 0 n).
  - eapply cells_munchD; [exact H | exact MU |]. cbn [cells_size csize]. rewrite Nat.add_0_r.
    rewrite Z2Nat.id by lia. exact (D ltac:(lia)).
  - assert (bs = []) as -> by (destruct bs; [reflexivity| cbn in HL; lia]).
    split; [split; [cbn; lia|]|]; unfold bytes_at, wr_at; cbn.
    + split; [lia|]. split; [lia|]. intros i Hi. lia.
    + split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.
Lemma fill_munchD : forall W m m' A n v, fill_at m A n v -> munch W m m' ->
  (0 < n -> disjoint_from W A n) -> fill_at m' A n v.
Proof.
  intros W m m' A n v H MU D. unfold fill_at in *.
  destruct (Z.lt_ge_cases 0 n).
  - eapply cells_munchD; [exact H | exact MU |]. cbn [cells_size csize]. rewrite Nat.add_0_r.
    rewrite Z2Nat.id by lia. exact (D ltac:(lia)).
  - pose proof H as HH. destruct HH as [[[HL _] [B0 [B1 B]]] [W0 [W1 WR]]]. cbn in HL, B1, W1.
    replace (Z.to_nat n) with 0%nat in * by lia. cbn [repeat] in *.
    split; [split; [cbn; lia|]|]; unfold bytes_at, wr_at; cbn.
    + split; [lia|]. split; [lia|]. intros i Hi. lia.
    + split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.
Lemma u64arr_munchD : forall W m m' A ws, u64arr asegs m A ws -> munch W m m' ->
  disjoint_from W A (8 * Z.of_nat (length ws)) -> u64arr asegs m' A ws.
Proof.
  intros W m m' A ws [B Wr] Hm Hd. split.
  - eapply bytes_at_transport; [exact B| exact Hm|]. rewrite u64s_length. rewrite Nat2Z.inj_mul. exact Hd.
  - eapply wr_at_munchD; [exact Wr| exact Hm| intros _; exact Hd].
Qed.
Lemma u32arr_munchD : forall W m m' A ws, u32arr asegs m A ws -> munch W m m' ->
  (0 < 4 * Z.of_nat (length ws) -> disjoint_from W A (4 * Z.of_nat (length ws))) -> u32arr asegs m' A ws.
Proof.
  intros W m m' A ws [B Wr] Hm Hd. destruct ws as [|w ws'].
  - destruct B as (B0 & B1 & _). split; [split; [lia| split; [exact B1| intros i Hi; cbn in Hi; lia]]|].
    destruct Wr as (W0 & W1 & _). split; [lia|]. split; [exact W1|]. intros i Hi. cbn in Hi. lia.
  - assert (Hd' : disjoint_from W A (4 * Z.of_nat (length (w :: ws')))) by (apply Hd; cbn [length]; lia).
    split.
    + eapply bytes_at_transport; [exact B| exact Hm|]. rewrite u32s_length. rewrite Nat2Z.inj_mul. exact Hd'.
    + eapply wr_at_munchD; [exact Wr| exact Hm| intros _; exact Hd'].
Qed.
Lemma azero_munchD : forall W m m' A n, azero m A n -> munch W m m' ->
  (0 < n -> disjoint_from W A n) -> azero m' A n.
Proof.
  intros W m m' A n [Z0 WR] MU D. split.
  - intros i Hi. rewrite <- (Z0 i Hi). pose proof WR as (W0 & W1 & _).
    pose proof (MU (wa (A + i))) as E. rewrite wa_unsigned in E by lia. apply E.
    eapply disjoint_outside; [apply D; lia | lia].
  - eapply wr_at_munchD; [exact WR | exact MU | exact D].
Qed.
Lemma arelro_munchD : forall W m m', arelro m -> munch W m m' -> disjoint_from W ARELRO_LO (ARELRO_HI - ARELRO_LO) ->
  arelro m'.
Proof.
  intros W m m' R MU D i Hi. rewrite <- (R i Hi). apply MU. unfold ARELRO_LO, ARELRO_HI in *.
  rewrite wa_unsigned by lia. eapply disjoint_outside; [exact D| lia].
Qed.
End CANSEC1.

(** ** ARepFrame's component frames, munch-only *)
Section CANSEC2. Context {rc : runConstT}.
Section FramesD.
Variables (L : alayout) (W : list (Z * Z)) (m m' : amem).
Hypothesis MU : munch W m m'.

Ltac xcellD := eapply cells_munchD; [eassumption | exact MU | cbn -[Z.add Z.mul]; assumption].

Lemma arep_rt_munchD : arep_rt L m -> Forall (fun p => disjoint_from W (fst p) (snd p)) (rt_hulls L) -> arep_rt L m'.
Proof.
  intros RT CLR. unfold rt_hulls in CLR. dforall CLR.
  destruct RT as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18
                  & R19 & R20 & R21 & R22 & R23 & R24 & R25 & R26 & R27 & R28).
  unfold arep_rt. repeat lazymatch goal with |- _ /\ _ => split end.
  (*      the 28 independent cell goals in three sentences (was one sentence of 1.96 s u) *)
  1-10: xcellD. 1-9: xcellD. all: xcellD.
Qed.

Lemma arep_rt2_munchD : arep_rt2 m -> disjoint_from W (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x104) 1 -> disjoint_from W (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x90) 8 -> disjoint_from W AddrAU.d__ZN14__interception11real_memchrE 8 ->
  arep_rt2 m'.
Proof. intros (R1 & R2 & R3) D1 D2 D3. split; [xcellD|]. split; xcellD. Qed.

Lemma arep_rt3_munchD : arep_rt3 m -> Forall (fun p => disjoint_from W (fst p) (snd p)) rt3_hulls -> arep_rt3 m'.
Proof.
  intros RT CLR. unfold rt3_hulls in CLR. dforall CLR.
  destruct RT as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18
                  & R19).
  unfold arep_rt3. repeat lazymatch goal with |- _ /\ _ => split end.
  (*      the 19 independent cell goals in two sentences (was one sentence of 1.88 s u) *)
  1-10: first [apply premap_canary_any | xcellD]. all: first [apply premap_canary_any | xcellD].
Qed.

Lemma ashadow_avail_munchD : forall st st' c,
  ashadow_avail L st m c ->
  c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c) ->
  c_mapped_free_array (get_cls st' c) = c_mapped_free_array (get_cls st c) ->
  (0 < shlen (K_FREEARR_OFF - c_mapped_user (get_cls st c)) ->
     disjoint_from W (shad (aregion L c + c_mapped_user (get_cls st c))) (shlen (K_FREEARR_OFF - c_mapped_user (get_cls st c)))) ->
  (0 < shlen (K_FREEARR_MAX - c_mapped_free_array (get_cls st c)) ->
     disjoint_from W (shad (afreearr L c + c_mapped_free_array (get_cls st c))) (shlen (K_FREEARR_MAX - c_mapped_free_array (get_cls st c)))) ->
  ashadow_avail L st' m' c.
Proof.
  intros st st' c [Z1 Z2] E1 E2 D1 D2. unfold ashadow_avail. cbv zeta. rewrite E1, E2.
  split; [eapply azero_munchD; [exact Z1 | exact MU | exact D1] | eapply azero_munchD; [exact Z2 | exact MU | exact D2]].
Qed.

Lemma aregion_cells_munchD : forall st st' c,
  aregion_cells L st m c ->
  c_num_freed (get_cls st' c) = c_num_freed (get_cls st c) ->
  c_mapped_free_array (get_cls st' c) = c_mapped_free_array (get_cls st c) ->
  c_allocated_user (get_cls st' c) = c_allocated_user (get_cls st c) ->
  c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c) ->
  disjoint_from W (aregion_info L c) 128 ->
  aregion_cells L st' m' c.
Proof.
  intros st st' c RC E1 E2 E3 E4 D. unfold aregion_cells in *. cbv zeta in *. rewrite E1, E2, E3, E4.
  destruct RC as (A1 & A2 & A3 & A4 & A5).
  pose proof (disjoint_from_sub W _ _ (aregion_info L c) 16 D ltac:(lia) ltac:(lia) ltac:(lia)) as Da.
  pose proof (disjoint_from_sub W _ _ (aregion_info L c + 16) 48 D ltac:(lia) ltac:(lia) ltac:(lia)) as Db.
  pose proof (disjoint_from_sub W _ _ (aregion_info L c + 64) 4 D ltac:(lia) ltac:(lia) ltac:(lia)) as Dc.
  pose proof (disjoint_from_sub W _ _ (aregion_info L c + 68) 1 D ltac:(lia) ltac:(lia) ltac:(lia)) as Dd.
  pose proof (disjoint_from_sub W _ _ (aregion_info L c + 72) 56 D ltac:(lia) ltac:(lia) ltac:(lia)) as De.
  split; [xcellD|]. split; [xcellD|]. split; [eapply junk_munchD; [exact A3 | exact MU | intros _; exact Dc]|].
  split; [xcellD|]. eapply junk_munchD; [exact A5 | exact MU | intros _; exact De].
Qed.

(** guarded at a zero-size free array (ARepFrame's afreearray_frame takes the range unguarded) *)
Lemma afreearray_munchD : forall st st' X c,
  afreearray L st X m c ->
  c_num_freed (get_cls st' c) = c_num_freed (get_cls st c) ->
  c_mapped_free_array (get_cls st' c) = c_mapped_free_array (get_cls st c) ->
  Z.of_nat (length (xc_free (x_cls X c))) = c_num_freed (get_cls st c) -> 0 <= c_num_freed (get_cls st c) ->
  (0 < c_mapped_free_array (get_cls st c) -> disjoint_from W (afreearr L c) (c_mapped_free_array (get_cls st c))) ->
  4 * c_num_freed (get_cls st c) <= c_mapped_free_array (get_cls st c) ->
  (0 < shlen (c_mapped_free_array (get_cls st c)) ->
     disjoint_from W (shad (afreearr L c)) (shlen (c_mapped_free_array (get_cls st c)))) ->
  afreearray L st' X m' c.
Proof.
  intros st st' X c FA E1 E2 LEN POS D LE DS. unfold afreearray in *. cbv zeta in *. rewrite E1, E2.
  destruct FA as (A1 & A2 & A3).
  split; [| split].
  - eapply u32arr_munchD; [exact A1 | exact MU |]. rewrite length_map. intros Hp.
    eapply disjoint_from_sub; [exact (D ltac:(lia)) | lia | lia | lia].
  - eapply junk_munchD; [exact A2 | exact MU |]. intros Hp. eapply disjoint_from_sub; [exact (D ltac:(lia)) | lia | lia | lia].
  - eapply junk_munchD; [exact A3 | exact MU | exact DS].
Qed.

Lemma acache_cells_munchD : forall st st' X c,
  acache_cells L st X m c ->
  c_count (get_cls st' c) = c_count (get_cls st c) -> a_cinit st' = a_cinit st ->
  disjoint_from W (acache_addr L c) 80 ->
  acache_cells L st' X m' c.
Proof.
  intros st st' X c [tail (A1 & A2 & A3)] E1 E2 D. unfold acache_cells. cbv zeta.
  rewrite E1, (max_count_eq st st' c E2), E2. exists tail.
  split; [| split; [| exact A3]].
  - eapply cells_munchD; [exact A1 | exact MU |]. cbn [cells_size csize Nat.add].
    eapply disjoint_from_sub; [exact D | lia | lia | lia].
  - eapply u32arr_munchD; [exact A2 | exact MU |]. rewrite length_app, length_map. intros _.
    eapply disjoint_from_sub; [exact D | unfold acache_addr; lia | lia | lia].
Qed.

Lemma aslot_busy_munchD : forall b,
  aslot_busy L m b -> xb_fits b ->
  disjoint_from W (xb_alloc L b) (size_of_class (xb_class b)) ->
  aslot_busy L m' b.
Proof.
  intros b SB FIT D. unfold aslot_busy, xb_fits in *. cbv zeta in *. unfold xb_hdr, xb_user in *.
  set (AB := xb_alloc L b) in *. set (S := size_of_class (xb_class b)) in *. set (n := xb_n b) in *. set (rz := rz_size n) in *.
  destruct (xb_st b).
  - destruct FIT as (N & RZ & FIT). destruct SB as (LH & [stb [E HDR]] & UJ). split; [| split].
    + intros H16. destruct (LH H16) as [LC J]. split.
      * eapply cells_munchD; [exact LC | exact MU |]. cbn [cells_size csize Nat.add]. eapply disjoint_from_sub; [exact D | lia | lia | lia].
      * eapply junk_munchD; [exact J | exact MU |]. intros Hp. eapply disjoint_from_sub; [exact D | lia | lia | lia].
    + exists stb. split; [exact E|]. eapply cells_munchD; [exact HDR | exact MU |]. cbn [cells_size csize Nat.add].
      eapply disjoint_from_sub; [exact D | lia | lia | lia].
    + eapply junk_munchD; [exact UJ | exact MU |]. intros Hp. eapply disjoint_from_sub; [exact D | lia | lia | lia].
  - destruct FIT as (N & RZ & FIT). destruct SB as (LH & [stb [E HDR]] & UJ). split; [| split].
    + intros H16. destruct (LH H16) as [LC J]. split.
      * eapply cells_munchD; [exact LC | exact MU |]. cbn [cells_size csize Nat.add]. eapply disjoint_from_sub; [exact D | lia | lia | lia].
      * eapply junk_munchD; [exact J | exact MU |]. intros Hp. eapply disjoint_from_sub; [exact D | lia | lia | lia].
    + exists stb. split; [exact E|]. eapply cells_munchD; [exact HDR | exact MU |]. cbn [cells_size csize Nat.add].
      eapply disjoint_from_sub; [exact D | lia | lia | lia].
    + eapply junk_munchD; [exact UJ | exact MU |]. intros Hp. eapply disjoint_from_sub; [exact D | lia | lia | lia].
  - eapply junk_munchD; [exact SB | exact MU | intros _; exact D].
Qed.

Lemma aslots_munchD : forall st st' X c,
  aslots L st X m c ->
  ndist st' c = ndist st c ->
  c_allocated_user (get_cls st' c) = c_allocated_user (get_cls st c) ->
  c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c) ->
  (forall k, 0 <= k < ndist st c ->
       disjoint_from W (aslot_addr L c k) (size_of_class c)
    /\ (forall b, busy_of X c k = Some b -> xb_class b = c /\ xb_slot b = k /\ xb_fits b)) ->
  (0 < c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c) ->
   disjoint_from W (aregion L c + c_allocated_user (get_cls st c)) (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c))) ->
  aslots L st' X m' c.
Proof.
  intros st st' X c [SL UND] E0 E1 E2 OTH DU. unfold aslots. cbv zeta. rewrite E0, E1, E2. split.
  - intros k Hk. destruct (OTH k Hk) as (D & WFB). specialize (SL k Hk).
    destruct (busy_of X c k) as [b|].
    + destruct (WFB b eq_refl) as (C1' & K1 & FIT1).
      eapply aslot_busy_munchD; [exact SL | exact FIT1 |].
      unfold xb_alloc. rewrite C1', K1. exact D.
    + eapply junk_munchD; [exact SL | exact MU | intros _; exact D].
  - eapply junk_munchD; [exact UND | exact MU | exact DU].
Qed.

Lemma aslot_shadow_munchD : forall st st' X c,
  aslot_shadow L st X m c ->
  ndist st' c = ndist st c ->
  c_allocated_user (get_cls st' c) = c_allocated_user (get_cls st c) ->
  c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c) ->
  (forall k, 0 <= k < ndist st c -> disjoint_from W (shad (aslot_addr L c k)) (shlen (size_of_class c))) ->
  (0 < shlen (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c)) ->
   disjoint_from W (shad (aregion L c + c_allocated_user (get_cls st c))) (shlen (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c)))) ->
  0 <= shlen (size_of_class c) ->
  aslot_shadow L st' X m' c.
Proof.
  intros st st' X c [SL UND] E0 E1 E2 OTH DU POS. unfold aslot_shadow. cbv zeta. rewrite E0, E1, E2. split.
  - intros k Hk. specialize (SL k Hk).
    eapply cells_munchD; [exact SL | exact MU |]. cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by exact POS.
    exact (OTH k Hk).
  - eapply fill_munchD; [exact UND | exact MU | exact DU].
Qed.
End FramesD.
End CANSEC2.

(** ** lda_W's ranges, and the disjointness every component of AREP needs from them *)
Section CANSEC3. Context {rc : runConstT}.
Section LdaW.
Variables (L : alayout) (st : astate) (cs : list achunk) (mb ms n : Z) (sp : word) (STK : Z).
Hypothesis SWF : asec_wf L st cs.
Hypothesis CIN : In (CSec mb ms n) cs.
Hypothesis HSTK : ATOP <= bv_unsigned sp - STK.

Let ALO : alayout_ok L := proj1 SWF.
Let WL := lda_W L st cs mb ms (AINSTANCE + 688) sp STK.

Lemma swf1_of : forall ch, In ch cs -> sec_wf1 L ch.
Proof. intros ch Hin. pose proof SWF as (_ & _ & _ & _ & _ & F & _). rewrite Forall_forall in F. exact (F ch Hin). Qed.

Lemma sec_ms_ge : forall mb0 ms0 n0, sec_wf1 L (CSec mb0 ms0 n0) -> 4096 <= ms0.
Proof.
  intros mb0 ms0 n0 W1. cbn [sec_wf1] in W1. destruct W1 as (G1 & G2 & G3 & G4 & G5 & G6 & _).
  pose proof (sec_facts n0 ltac:(unfold AREQMAX in *; lia) G6) as (_ & _ & _ & _ & _ & NSE & _ & MSR & _).
  rewrite <- G4 in MSR. pose proof (rounded_size_ge n0) as RG. lia.
Qed.

(** every nonempty range of lda_W *)
Lemma ldaW_class : forall iv, In iv WL -> fst iv < snd iv ->
     ATOP <= fst iv
  \/ (AINSTANCE <= fst iv /\ snd iv <= AINSTANCE + 728)
  \/ (al_t L + 2800 <= fst iv /\ snd iv <= al_t L + 3168)
  \/ (forall a, fst iv <= a < snd iv -> ~ aknown L a).
Proof.
  intros iv IN NE. unfold WL, lda_W in IN. apply in_app_iff in IN. destruct IN as [IN|IN].
  - pose proof SWF as (_ & PA & (NR1 & NR2) & _). pose proof (swf1_of _ CIN) as W1.
    cbn [In] in IN. destruct IN as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; cbn [fst snd] in *.
    + left. lia.
    + right; left. lia.
    + right; left. unfold AINSTANCE in *. lia.
    + right; right; right. intros a Ha K. apply (clear_ptr L ALO a); [lia| exact K].
    + right; right; left. lia.
    + right; right; right. intros a Ha K. exact (clear_chunk L ALO mb ms n a W1 Ha K).
    + right; right; right. intros a Ha K. apply (clear_chunk_shadow L ALO mb ms n a W1); [rewrite shlen_div in Ha; lia| exact K].
  - unfold sec_hdr_W in IN. apply in_flat_map in IN. destruct IN as (ch & CH & IN).
    destruct ch as [c0 n0|mb0 ms0 n0]; cbn in IN; [destruct IN|].
    destruct IN as [<-|[]]. cbn [fst snd] in *. right; right; right. intros a Ha K.
    pose proof (swf1_of _ CH) as W1. pose proof (sec_ms_ge _ _ _ W1) as MS.
    apply (clear_chunk L ALO mb0 ms0 n0 a W1); [lia| exact K].
Qed.

Let WF := List.filter nonempty WL.

(** a range of AREP's: aknown, below ATOP, apart from the instance window and the stats *)
Lemma Kd : forall A k, 0 < k -> A + k <= ATOP ->
  (A + k <= AINSTANCE \/ AINSTANCE + 728 <= A) -> (A + k <= al_t L + 2800 \/ al_t L + 3168 <= A) ->
  (forall a, A <= a < A + k -> aknown L a) -> disjoint_from WF A k.
Proof.
  intros A k K0 K1 K2 K3 K4. apply ARepExt.disjoint_from_Forall. apply Forall_forall. intros iv IN.
  unfold WF in IN. apply List.filter_In in IN. destruct IN as [IN NE]. unfold nonempty in NE. apply Z.ltb_lt in NE.
  destruct (ldaW_class iv IN NE) as [C|[C|[C|C]]]; [lia|lia|lia|].
  destruct (Z_le_gt_dec (A + k) (fst iv)) as [D|D]; [left; exact D|].
  destruct (Z_le_gt_dec (snd iv) A) as [D'|D']; [right; exact D'|].
  exfalso. apply (C (Z.max A (fst iv))); [lia|]. apply K4. lia.
Qed.

(** the regions AREP lives in *)
Lemma Kimg : forall A k, 0 < k -> AIMG_LO <= A -> A + k <= AIMG_HI -> (A + k <= AINSTANCE \/ AINSTANCE + 728 <= A) ->
  disjoint_from WF A k.
Proof.
  intros A k K0 K1 K2 K3. pose proof atop_range as ATR. pose proof (ao_t L ALO) as (_ & OT1 & OT2 & _ & OTi).
  apply Kd; [exact K0| unfold AIMG_HI in *; lia| exact K3| unfold iclr, AIMG_LO, AIMG_HI in *; lia|].
  intros a Ha. unfold aknown. left. left. split; [unfold AIMG_LO in *; lia| unfold AINSTANCE in *; lia].
Qed.
Lemma Kt : forall A k, 0 < k -> al_t L <= A -> A + k <= al_t L + 4096 -> (A + k <= al_t L + 2800 \/ al_t L + 3168 <= A) ->
  disjoint_from WF A k.
Proof.
  intros A k K0 K1 K2 K3. pose proof (ao_t L ALO) as (_ & OT1 & OT2 & _ & OTi).
  apply Kd; [exact K0| lia| unfold iclr, AIMG_LO, AIMG_HI, AINSTANCE in *; lia| exact K3|].
  intros a Ha. unfold aknown. do 5 right. left. lia.
Qed.
Lemma Kctx : forall A k, 0 < k -> al_ctx L <= A -> A + k <= al_ctx L + 65536 -> disjoint_from WF A k.
Proof.
  intros A k K0 K1 K2. pose proof (ao_ctx L ALO) as (_ & OC1 & OC2 & _ & OCi). pose proof (ad_t_ctx L ALO) as D.
  unfold adisj in D.
  apply Kd; [exact K0| lia| unfold iclr, AIMG_LO, AIMG_HI, AINSTANCE in *; lia| lia|].
  intros a Ha. unfold aknown. do 6 right. left. lia.
Qed.
Lemma Kres : forall A k, 0 < k -> al_res L <= A -> A + k <= al_res L + 137439023104 -> disjoint_from WF A k.
Proof.
  intros A k K0 K1 K2. pose proof (ao_res L ALO) as (_ & OR1 & OR2 & _ & _). pose proof (ao_res_hi L ALO) as ORH.
  pose proof (ad_t_res L ALO) as D. unfold adisj in D.
  apply Kd; [exact K0| lia| unfold AINSTANCE; lia| lia|].
  intros a Ha. unfold aknown. do 7 right. left. lia.
Qed.
(*              the RELRO globals' shadow block in          's r2 spelling (ARep / ARepFrame / ARepExt: the shadow of
   configuration_table - 736, 1024 bytes); 11-15 had its numerals *)
Lemma Kgsh : forall A k, 0 < k -> (addr! (ASHOFF + AddrAU.seg2_lo / 8)) <= A ->
  A + k <= (addr! (ASHOFF + AddrAU.seg2_lo / 8 + 1024)) -> disjoint_from WF A k.
Proof.
  intros A k K0 K1 K2. pose proof atop_range as ATR. pose proof (ao_t L ALO) as (_ & OT1 & OT2 & OTs & _).
  apply Kd; [exact K0| lia| unfold AINSTANCE; lia| unfold sclr, KLS in OTs; lia|].
  intros a Ha. unfold aknown. left. right. left. split; [unfold KLS; lia|].
  rewrite shad_div. unfold AIMG_HI, ASHOFF. lia.
Qed.
(** the size classes' shadows (regions 1 .. 31) *)
Lemma Kregsh : forall X0 X1 A k, 0 < k -> al_space_beg L + K_REGION <= X0 -> X1 <= al_space_beg L + K_SPACE_SIZE ->
  shad X0 <= A -> A + k <= shad X1 -> disjoint_from WF A k.
Proof.
  intros X0 X1 A k K0 K1 K2 K3 K4. pose proof atop_range as ATR.
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4). pose proof (ao_t L ALO) as (_ & OT1 & OT2 & OTs & _).
  assert (B0 : shad (al_space_beg L) + 536870912 <= shad X0).
  { rewrite !shad_div. unfold K_REGION, K_ALIGN in *. change (2^32) with 4294967296 in K1. clear -K1 SP3. Z.div_mod_to_equations. lia. }
  assert (B1 : shad X1 <= shad (al_space_beg L) + 17179869184).
  { rewrite !shad_div. unfold K_SPACE_SIZE, K_ALIGN in *. change (2^37) with 137438953472 in K2. clear -K2 SP3. Z.div_mod_to_equations. lia. }
  assert (B2 : shad (al_space_beg L) + 17179869184 <= 0x10007fff8000).
  { rewrite shad_div. unfold K_SPACE_SIZE, K_SPACE_EXTRA, ASHOFF in *. change (2^37) with 137438953472 in SP2.
    clear -SP2 SP4 ATR. Z.div_mod_to_equations. lia. }
  assert (B3 : 0x7fff8000 <= shad (al_space_beg L)).
  { rewrite shad_div. unfold ASHOFF. pose proof (Z.div_pos (al_space_beg L) 8 ltac:(lia) ltac:(lia)). lia. }
  apply Kd; [exact K0| lia| unfold AINSTANCE; lia| unfold sclr, KLS in OTs; lia|].
  intros a Ha. unfold aknown. right. left. lia.
Qed.
(** the stack's shadow above ATOP *)
Lemma Kstksh : forall k, 0 < k -> shad ATOP + k <= shad (al_top L) -> disjoint_from WF (shad ATOP) k.
Proof.
  intros k K0 K1. pose proof atop_range as ATR. pose proof ATOP_al16 as ATA.
  pose proof (ao_stack L ALO) as (S1 & S2 & S3 & S4). pose proof (ao_t L ALO) as (_ & OT1 & OT2 & OTs & _).
  assert (B1 : shad (al_top L) <= 0x10007fff8000).
  { rewrite shad_div. unfold ASHOFF. change (2^47) with 140737488355328 in S3. clear -S3. Z.div_mod_to_equations. lia. }
  assert (B2 : 0x7fff8000 + 0x7fff7f800000 / 8 <= shad ATOP).
  { rewrite shad_div. unfold ASHOFF. clear -ATR. Z.div_mod_to_equations. lia. }
  apply Kd; [exact K0| lia| unfold AINSTANCE; lia| unfold sclr, KLS in OTs; lia|].
  intros a Ha. unfold aknown. do 3 right. left. lia.
Qed.

(** the depot hole's frame condition, over every nonempty range of lda_W *)
Lemma depot_clear : Forall (fun iv => forall a, fst iv <= a < snd iv ->
                       ~ (AddrAU.d__ZN11__sanitizerL10stackStoreE <= a < AddrAU.d__ZZN11__sanitizer17StackTracePrinter9GetOrInitEvE18stacktrace_printer) /\ ~ (al_nodes L <= a < al_nodes L + 1048576)
                       /\ ~ (al_store L <= a < al_store L + 8388608)) WF.
Proof.
  apply Forall_forall. intros iv IN a Ha.
  unfold WF in IN. apply List.filter_In in IN. destruct IN as [IN NE]. unfold nonempty in NE. apply Z.ltb_lt in NE.
  pose proof atop_range as ATR.
  pose proof (ao_nodes L ALO) as ON. pose proof (aobj_img _ _ ON ltac:(lia)) as ONI. destruct ON as (_ & ON1 & ON2 & _).
  pose proof (ao_store L ALO) as OS. pose proof (aobj_img _ _ OS ltac:(lia)) as OSI. destruct OS as (_ & OS1 & OS2 & _).
  pose proof (ao_t L ALO) as (_ & OT1 & OT2 & _ & OTi).
  pose proof (ad_t_nodes L ALO) as DTN. pose proof (ad_t_store L ALO) as DTS. unfold adisj in DTN, DTS.
  destruct (ldaW_class iv IN NE) as [C|[C|[C|C]]].
  - unfold AIMG_HI in *. lia.
  - unfold AINSTANCE, AIMG_HI in *. lia.
  - unfold iclr, AIMG_LO, AIMG_HI in *. lia.
  - specialize (C a Ha). split; [| split]; intros Hd; apply C; unfold aknown.
    + left. left. unfold AIMG_HI, AINSTANCE. lia.
    + do 8 right. left. exact Hd.
    + do 9 right. left. exact Hd.
Qed.
End LdaW.

(** ** piece (d) *)
Theorem arep_secstep : arep_secstepA.
Proof.
  intros H L st X m m' cs mb ms n sp STK AR HL HDM SWF CIN HSTK MU0 INST' STATS'.
  pose proof SWF as (ALO & _).
  pose proof (munch_filter_nonempty _ m m' MU0) as MU. clear MU0.
  pose proof (Kimg L st cs mb ms n sp STK SWF CIN HSTK) as KI. pose proof (Kt L st cs mb ms n sp STK SWF CIN HSTK) as KT.
  pose proof (Kctx L st cs mb ms n sp STK SWF CIN HSTK) as KC. pose proof (Kres L st cs mb ms n sp STK SWF CIN HSTK) as KR.
  pose proof (Kgsh L st cs mb ms n sp STK SWF CIN HSTK) as KG. pose proof (Kregsh L st cs mb ms n sp STK SWF CIN HSTK) as KRS.
  pose proof (Kstksh L st cs mb ms n sp STK SWF CIN HSTK) as KSS. pose proof (depot_clear L st cs mb ms n sp STK SWF CIN HSTK) as DPC.
  set (WF := List.filter nonempty (lda_W L st cs mb ms (AINSTANCE + 688) sp STK)) in *.
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (ao_t L ALO) as OT. pose proof (ao_ctx L ALO) as OC. pose proof (ao_res L ALO) as ORS.
  pose proof (ao_res_hi L ALO) as ORH. unfold aobj, sclr, KLS in OT, OC, ORS. pose proof (ao_space L ALO) as RSP.
  pose proof atop_range as ATR.
  destruct AR as (WFX & RT & INST & THR & CLS & HQ & HS & HD & HRO & RT2 & AVL & RT3).
  pose proof WFX as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ & CINIT).
  split; [exact WFX|].
  split. { eapply arep_rt_munchD; [exact MU | exact RT |]. unfold rt_hulls, ATP88, ATSD.
           repeat (apply Forall_cons; [cbn [fst snd]; first [apply KI; clear; unfold AIMG_LO, AIMG_HI, AINSTANCE, GOT_PGSZ, GOT_CFLAGS, ATP; lia | apply KC; clear; lia] |]).
           apply Forall_nil. }
  split; [exact INST'|].
  split.
  { destruct THR as (T0 & T40 & CACHES & CSTATS & _ & UNW & TFS & TSH). unfold athread.
    split; [eapply cells_munchD; [exact T0 | exact MU | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply KT; clear; lia]|].
    split; [eapply cells_munchD; [exact T40 | exact MU | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply KT; clear; lia]|].
    split. { intros c Hc. eapply acache_cells_munchD; [exact MU | exact (CACHES c Hc) | reflexivity | reflexivity |].
             unfold acache_addr. unfold K_NUM_CLASSES in Hc. apply KT; clear -Hc; lia. }
    split; [eapply junk_munchD; [exact CSTATS | exact MU | intros _; apply KT; clear; lia]|].
    split; [exact STATS'|].
    split; [eapply cells_munchD; [exact UNW | exact MU | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply KT; clear; lia]|].
    split; [destruct TFS as (fs & TF1 & TF2); exists fs; split; [eapply cells_munchD; [exact TF1 | exact MU | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply KT; clear; lia] | exact TF2]|].
    eapply wr_at_munchD; [exact TSH | exact MU |]. intros POS. apply KSS; [exact POS|].
    pose proof ATOP_al16 as ATA. rewrite <- shad_add_shlen by (clear -ATA; Z.div_mod_to_equations; lia).
    replace (ATOP + (al_top L - ATOP)) with (al_top L) by lia. lia. }
  split.
  { intros c Hc. destruct (CLS c Hc) as (REG & FARR & SLOTS & SHADOW).
    destruct (PERC c Hc) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & QLENF & QLENC & QCNTB & QND & QRANGE).
    pose proof (size_of_class_facts c Hc) as [QS QS16]. pose proof (aregion_mod L c SAL) as RM. unfold K_NUM_CLASSES in Hc.
    assert (RI : al_res L <= aregion L c /\ aregion L c + K_REGION <= al_space_beg L + K_SPACE_SIZE
                 /\ al_space_beg L + K_SPACE_SIZE + 4096 <= al_res L + 137439023104).
    { unfold aregion, K_REGION, K_SPACE_SIZE. change (2^37) with 137438953472. clear -Hc RSP. lia. }
    assert (RL : al_space_beg L + K_REGION <= aregion L c) by (unfold aregion, K_REGION; change (2^32) with 4294967296; clear -Hc; lia).
    destruct RI as (RI1 & RI2 & RI3). unfold K_REGION, K_SPACE_SIZE in RI2, RI3, RL. change (2^37) with 137438953472 in RI2, RI3.
    change (2^32) with 4294967296 in RI2, RL.
    split; [| split; [| split]].
    - eapply aregion_cells_munchD; [exact MU | exact REG | reflexivity | reflexivity | reflexivity | reflexivity |].
      apply KR; unfold aregion_info, ARI_STRIDE, K_SPACE_SIZE; change (2^37) with 137438953472; clear -Hc RSP; lia.
    - eapply afreearray_munchD; [exact MU | exact FARR | reflexivity | reflexivity | exact QLENF | exact Q5 | | clear -Q6; lia |].
      + intros POS. apply KR; unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX in *; [clear -POS; lia | clear -RI1; lia | clear -RI2 RI3 Q6; lia].
      + intros POS. apply (KRS (afreearr L c) (afreearr L c + c_mapped_free_array (get_cls st c))); [exact POS | | | lia |].
        * unfold afreearr, K_REGION, K_FREEARR_OFF. change (2^32) with 4294967296. clear -RL. lia.
        * unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX, K_SPACE_SIZE in *. change (2^37) with 137438953472. clear -RI2 Q6. lia.
        * rewrite <- shad_add_shlen by (unfold afreearr, K_FREEARR_OFF; clear -RM; Z.div_mod_to_equations; lia). lia.
    - eapply (aslots_munchD L WF m m' MU st _ X c); [exact SLOTS | reflexivity | reflexivity | reflexivity | |].
      + intros k Hk. pose proof (slot_in_region L st c k ltac:(clear -QS; lia) (proj1 Q1) Hk) as (P5 & P4 & P0).
        split.
        * apply KR; [clear -QS; lia | clear -P5 RI1; lia | clear -P4 Q1 Q2 RI2 RI3; unfold K_FREEARR_OFF in *; lia].
        * intros b Hb. pose proof Hb as Hb'. unfold busy_of in Hb'. apply find_some in Hb'. destruct Hb' as [HIn HP].
          apply andb_true_iff in HP. destruct HP as [HP1 HP2]. apply Z.eqb_eq in HP1. apply Z.eqb_eq in HP2.
          split; [exact HP1|]. split; [exact HP2|]. exact (awf_fits L st X b WFX HIn).
      + intros POS. apply KR; [clear -POS; lia | clear -Q1 RI1; lia | clear -Q1 Q2 RI2 RI3; unfold K_FREEARR_OFF in *; lia].
    - eapply (aslot_shadow_munchD L WF m m' MU st _ X c); [exact SHADOW | reflexivity | reflexivity | reflexivity | | | apply shlen_nonneg; clear -QS; lia].
      + intros k Hk. pose proof (slot_in_region L st c k ltac:(clear -QS; lia) (proj1 Q1) Hk) as (P5 & P4 & P0).
        pose proof (slot_aligned L c k SAL ltac:(unfold K_NUM_CLASSES; clear -Hc; lia)) as AL.
        assert (SP : 0 < shlen (size_of_class c)) by (rewrite shlen_div; clear -QS; Z.div_mod_to_equations; lia).
        apply (KRS (aslot_addr L c k) (aslot_addr L c k + size_of_class c));
          [exact SP | unfold K_REGION; change (2^32) with 4294967296; clear -P5 RL; lia | | lia |].
        * unfold K_SPACE_SIZE. change (2^37) with 137438953472. clear -P4 Q1 Q2 RI2. unfold K_FREEARR_OFF in *. lia.
        * rewrite <- shad_add_shlen by (clear -AL; Z.div_mod_to_equations; lia). lia.
      + intros POS. apply (KRS (aregion L c + c_allocated_user (get_cls st c)) (aregion L c + c_mapped_user (get_cls st c)));
          [exact POS | unfold K_REGION; change (2^32) with 4294967296; clear -Q1 RL; lia | | lia |].
        * unfold K_SPACE_SIZE. change (2^37) with 137438953472. clear -Q1 Q2 RI2. unfold K_FREEARR_OFF in *. lia.
        * replace (aregion L c + c_mapped_user (get_cls st c))
            with (aregion L c + c_allocated_user (get_cls st c) + (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c))) by lia.
          rewrite <- shad_add_shlen by (pose proof (mod16_of_class _ _ Q3 QS16 ltac:(clear -QS; lia)) as AM; clear -AM RM; Z.div_mod_to_equations; lia).
          lia. }
  split; [exact I|].
  split; [exact I|].
  split; [exact (HDM L m m' WF HD MU DPC)|].
  split; [eapply arelro_munchD; [exact HRO | exact MU | apply KI; clear; unfold ARELRO_LO, ARELRO_HI, AIMG_LO, AIMG_HI, AINSTANCE; lia]|].
  split; [eapply arep_rt2_munchD; [exact MU | exact RT2 | | |]; apply KI; clear; unfold AIMG_LO, AIMG_HI, AINSTANCE, GOT_PGSZ, GOT_CFLAGS, ATP; lia|].
  split; [| eapply arep_rt3_munchD; [exact MU | exact RT3 |]; unfold rt3_hulls;
            repeat (apply Forall_cons; [cbn [fst snd]; first [apply KI; clear; unfold AIMG_LO, AIMG_HI, AINSTANCE, GOT_PGSZ, GOT_CFLAGS, ATP; lia | apply KG; clear; first [lia | apply Z.leb_le; vm_compute; reflexivity]] |]); apply Forall_nil].
  intros c Hc. destruct (PERC c Hc) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & _). unfold K_NUM_CLASSES in Hc.
  pose proof (aregion_mod L c SAL) as RM.
  assert (RI2 : aregion L c + K_REGION <= al_space_beg L + K_SPACE_SIZE).
  { unfold aregion, K_REGION, K_SPACE_SIZE. change (2^37) with 137438953472. clear -Hc. lia. }
  assert (RL : al_space_beg L + K_REGION <= aregion L c) by (unfold aregion, K_REGION; change (2^32) with 4294967296; clear -Hc; lia).
  unfold K_REGION, K_SPACE_SIZE in RI2, RL. change (2^37) with 137438953472 in RI2. change (2^32) with 4294967296 in RI2, RL.
  eapply (ashadow_avail_munchD L WF m m' MU st); [exact (AVL c ltac:(unfold K_NUM_CLASSES; clear -Hc; lia)) | reflexivity | reflexivity | |].
  - intros POS. apply (KRS (aregion L c + c_mapped_user (get_cls st c)) (aregion L c + K_FREEARR_OFF));
      [exact POS | unfold K_REGION; change (2^32) with 4294967296; clear -Q1 RL; lia | | lia |].
    + unfold K_SPACE_SIZE, K_FREEARR_OFF. change (2^37) with 137438953472. clear -RI2. lia.
    + replace (aregion L c + K_FREEARR_OFF) with (aregion L c + c_mapped_user (get_cls st c) + (K_FREEARR_OFF - c_mapped_user (get_cls st c))) by lia.
      rewrite <- shad_add_shlen by (clear -RM Q4; unfold K_USER_MAP in *; Z.div_mod_to_equations; lia). lia.
  - intros POS. apply (KRS (afreearr L c + c_mapped_free_array (get_cls st c)) (afreearr L c + K_FREEARR_MAX)); [exact POS | | | lia |].
    + unfold afreearr, K_FREEARR_OFF, K_REGION. change (2^32) with 4294967296. clear -Q5 Q6 RL. lia.
    + unfold afreearr, K_SPACE_SIZE, K_FREEARR_OFF, K_FREEARR_MAX. change (2^37) with 137438953472. clear -RI2. lia.
    + replace (afreearr L c + K_FREEARR_MAX) with (afreearr L c + c_mapped_free_array (get_cls st c) + (K_FREEARR_MAX - c_mapped_free_array (get_cls st c))) by lia.
      rewrite <- shad_add_shlen by (unfold afreearr, K_FREEARR_OFF; clear -RM Q7; unfold K_FREEARR_MAP in *; Z.div_mod_to_equations; lia). lia.
Qed.
End CANSEC3.
