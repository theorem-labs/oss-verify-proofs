(*                      (                        , owner; split                                ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/F_afree_icptRC.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                                     (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines decided by hand: REVIEW-SIZE AddrAU.img_hi * k (k in 0 / 1; 1 line(s)) is the disjunction form of an image-top ADDRESS bound, kept by name; REVIEW-HEX 0x10007fff8000: ASan shadow-layout constants (the same mapping on the AU runtime), kept with             rows as the DUA text's; REVIEW-DEC 65536 / 1048576 are values (65536 also the image floor,         on AU as on DUA), unchanged. SPEED-ONLY EDITION 2 (   ,                   ; SUPERSEDES edition 1         ): the two `first [..]` disjunction closers of free_from_refill_torec_spec (2.26 s u as one sentence) are six goal-addressed sentences, one closer each (       icptp1 / icptp2); statements and names unchanged (Set Printing All Check equal before / after). The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*                         (                     , W4-freechain): the r2 port of        's D17b/AsanW/F_afree_icptRC.v to
   D17b/DUA/Tr2/AsanW/F_afree_icptRC.v (         0 replay lines by grep -c). Through                    (nothing dropped) and
   relabel_a1 / repath_a1; statements and proofs kept, with these r2 edits only (symbol + offset, no 11-15 value kept;
                  , counts in brackets):
   - the local band lemmas' image top AddrAU.img_hi (2)
   - the SHB assert's low bound (addr! (shad AddrAU.img_hi)) (1)
   - the SHB assert's high bound (addr! LibA.Shadow.KHIGH) (1)
   - the internal-allocator placeholder SIZE (relabel misnamed it UnwindSlow + 0x188) as (addr! (AddrAU.dz__ZN11__sanitizerL26internal_alloc_placeholderE - 16)) (1)
   -      (edition 2, superseding         ): the ADEPOT frame's window sweep (2.82 s u) in four sentences (do 4, do 2,
     do 2, the rest), and the Put-from-refill call's premise closer (2.94 s u) in three (shapes, Z equations, disjunctions).
   Section hypotheses: none. *)
(* reloc14 be759ceda391e9e234aace3726f55cb6 *)
(* mmap-port (Q, the torec walks;           item 2): __asan_free's overflow walk resumed after the batch refill,
   F_afreeC_iface.free_from_refill_torec_stmt. The same composition as F_afree_icptR.free_from_refill_spec, with Put on
   its overflow branch (F_afree_tailRC.put_from_refill_torec_spec): the walk ends at Recycle's entry with Put's frame
   live at sp-2128-80 and __asan_free's own frame and trace buffer untouched; there is no epilogue. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg AProto ABase ABytes AQConst ADepot_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit AKit2 AKitQ F_apoison F_aalloc_s F_aalloc1 F_afree_iseg F_afree_front F_afree_tail F_aenqueueR F_afree_tailR F_afree_icpt F_afree_icptC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_afreeC_iface F_afree_tailRC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (*               addr! for the r2 spellings *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* the local kit of F_afree_icptR, as is *)
Local Ltac band_lin :=
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Lemma sclr_int : forall a n, sclr a n -> 0 <= a -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof. intros a n H G1 G2. unfold sclr, KLS in H. destruct H; [exists 0 | exists 1]; lia. Qed.
Local Lemma iclr_int : forall a n, iclr a n -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ 4096 <= a /\ a + n <= 65536 + k * 18446744073709551616 /\ AddrAU.img_hi * k <= a.
Proof. intros a n H G2. unfold iclr, AIMG_LO, AIMG_HI in H. destruct H as [? [?|?]]; [exists 0 | exists 1]; lia. Qed.
Local Lemma ablk_int {rc : runConstT} : forall lo hi, ablk lo hi ->
  exists k, 0 <= k <= 1 /\ AddrAU.img_hi <= lo /\ 17594333495296 * k <= lo /\ hi <= 2147446784 + k * 18446744073709551616 /\ hi <= ATOP.
Proof. intros lo hi H. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; lia. Qed.
Local Ltac band_int H :=
  let k := fresh "k" H in let A := fresh "KA" H in let B := fresh "KB" H in let C := fresh "KC" H in let D := fresh "KD" H in
  let G1 := fresh "G" in let G2 := fresh "G" in
  lazymatch type of H with
  | sclr ?a ?n =>
      assert (G1 : 0 <= a) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia); assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (sclr_int a n H G1 G2) as (k & A & B & C); clear G1 G2
  | iclr ?a ?n =>
      assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (iclr_int a n H G2) as (k & A & B & C & D); clear G2
  | 4096 <= ?a /\ (?a + ?n <= _ \/ _ <= ?a) =>
      assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (iclr_int a n H G2) as (k & A & B & C & D); clear G2
  | ablk ?lo ?hi => let E := fresh "KE" H in destruct (ablk_int lo hi H) as (k & A & B & E & C & D)
  end.
Local Ltac ub H := let X := fresh "Y" in pose proof H as X; unbox X.

Section CANSEC1. Context {rc : runConstT}.
Section WithDepot.
Variable DI : ADepotIface.

Lemma free_from_refill_torec_spec : F_afreeC_iface.free_from_refill_torec_stmt DI.
Proof.
  unfold F_afreeC_iface.free_from_refill_torec_stmt.
  intros until trt. cbv zeta.
  intros ST CEIL LO MI SS TB LTB FRS FRP FRE QK HD FC IDR N AL HLO HHI HCE SH QC NB QB QBN FST LST T0 T1 TAL DHT STATS LSJ UW FL IAS IAM
         FULL SB CR CH LCH CNT NTH IXS STS HBE BJ SBP B0 BL1 DTB DTL DBL DHB DHL RB ES DK DS DEP N0 N1 R0 R1 DTN DTS SP47
         RIMG RSTK RT RH RSH NI SI TI. band_lin.
  band_int TI. pose proof (ablk_lin _ _ HLO) as (HL1 & HL2 & HL3 & HL4). unfold AIMG_HI in HL1. band_int HLO. band_int T0. band_int N0. band_int R0.
  assert (RUP : n <= rup n 8 <= n + 7 /\ rup n 8 mod 8 = 0) by (clear -N; unfold rup; Z.div_mod_to_equations; lia).
  assert (SHB : (addr! (shad AddrAU.img_hi)) <= shad (hm + 16) /\ shad (hm + 16) + shlen (rup n 8) <= (addr! LibA.Shadow.KHIGH) /\ 0 < shlen (rup n 8)).
  { clear -N HLO HL1 HHI HCE. unfold shad, shlen, ASHOFF, rup in *. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold Q_MAX in *. Z.div_mod_to_equations. lia. }
  pose proof (dk_preC_pure _ g RNG L t lst hm (qb + (n + 8192)) m DK DS TI ltac:(unfold AIMG_HI; lia) NI SI
                DHL DTL ltac:(cbn [ek_seps] in ES; destruct full; [destruct ES as (_ & _ & _ & S4); destruct FULL as (_ & _ & _ & _ & L0 & _); exact (proj1 (proj2 (S4 eq_refl))) | destruct FULL as [_ ->]; unfold AIMG_HI in *; lia])
                ltac:(cbn [ek_seps] in ES; destruct full; [destruct ES as (_ & _ & _ & S4); exact (proj2 (proj2 (S4 eq_refl))) | destruct FULL as [_ ->]; unfold AIMG_HI in *; lia])
                ltac:(destruct full; [destruct FULL as (_ & _ & _ & _ & L0 & _) | destruct FULL as [_ ->]]; unfold AIMG_HI in *; lia)
                ltac:(destruct full; [destruct FULL as (_ & _ & _ & _ & L0 & L1 & _) | destruct FULL as [_ ->]]; unfold AIMG_HI in *; atop_facts; lia)
                ltac:(destruct full; [destruct FULL as (_ & _ & _ & _ & L0 & _); right | destruct FULL as [_ ->]; left]; unfold AIMG_HI in *; lia))
    as (DF1 & DF2 & DF3 & DF4 & DG0 & DG1 & DG2).
  cbn [ek_seps] in ES. destruct ES as (SB1 & SB2 & SB3 & SL).
  assert (PL2 : lst = 0 \/ 0x10007fff8000 <= lst) by (destruct full; [destruct FULL as (_ & _ & _ & _ & L0 & _); right; exact L0 | destruct FULL as [_ E0]; left; exact E0]).
  assert (PLB : lst + 8192 <= ATOP) by (destruct full; [destruct FULL as (_ & _ & _ & _ & _ & L1 & _); exact L1 | destruct FULL as [_ E0]; rewrite E0; atop_facts; lia]).
  pose proof (qsz_int lst ltac:(clear -PL2; lia) ltac:(clear -PLB; atop_facts; lia)) as (zq & QZ0 & QZ1 & QZ2 & QZ3).
  unfold AIMG_HI, AFREE_SYM, AFREE_PC in *.
  word_range sp SPR.
  box DHT. box DTN. box DTS. box DTB. box DTL. box DBL. box DHB. box DHL. box SB1. box SB2. box SB3. box DF1. box DF2. box DF3. box DF4. box DG2. box PL2.
  set (sp1 := Z_to_bv 64 (bv_unsigned sp + -2128)) in *.
  assert (Hsp : bv_unsigned sp1 = bv_unsigned sp + -2128) by (subst sp1; apply unsigned_lit; lia).
  replace (bv_unsigned sp + -2272) with (bv_unsigned sp1 + -144) in * by lia.
  replace (bv_unsigned sp + -2208) with (bv_unsigned sp1 + -80) in * by lia.
  (* Put from the refill on its overflow branch, to Recycle's entry: F_afree_tailRC *)
  pose proof (F_afree_tailRC.put_from_refill_torec_spec (rc := rc)) as PTS. unfold F_afreeC_iface.put_from_refill_torec_stmt in PTS.
  eapply evtF_cut.
  { eapply (PTS full g t hm lst b RNG (Z_to_bv 64 (AddrAU.f____interceptor_free + 0x1a8)) sp1 gp tp sp (Z_to_bv 64 (hm + 16)) (Z_to_bv 64 (t + 208)) sp1
              (Z_to_bv 64 (AddrAU.f____interceptor_free + 0x138)) (Z_to_bv 64 1) sp1 (Z_to_bv 64 (bv_unsigned sp + -81)) s6 s7 s8 s9 s10 s11
              ra0 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m n nb fst0 qb b1 actx lo nx bsz cnt spacebeg maxc csz stj idxw chunks hs j0).
    all: try lazymatch goal with
         | |- stk _ _ _ _ => first [exact ST | exact IAS]
         | |- mem_inv _ _ => exact MI
         | |- if _ then _ else _ => exact FULL
         | |- F_afreeC_iface.dk_preC _ _ _ _ _ _ _ _ => exact DK
         | |- @eq word _ _ => reflexivity
         | |- ex _ => exact BJ
         | |- rng _ _ _ => solve_rng
         | |- rw_cells _ _ _ [C1 _; C1 _; C2 _; C4 _; C8 _] => exact HD
         | |- rw_cells _ _ (shad _) _ => exact SH
         | |- rw_cells _ _ (_ + 80) _ => exact QC
         | |- rw_cells _ _ (_ + 2128) _ => exact CR
         | |- rw_cells _ _ (_ + 2784) _ => exact STS
         | |- rw_cells _ _ (_ + -80) _ => exact FRP
         | |- iclr _ _ => exact TI
         | |- rw_cells _ _ (_ + -144) _ => exact FRE
         | |- u32arr _ _ _ _ => exact CH
         | |- nth_error _ _ = _ => exact NTH
         end.
    (*              (    ): the arithmetic premises in their own sentences (2.94 s u as one with the shapes above) *)
    all: try lazymatch goal with |- @eq Z _ _ => first [exact HBE | lia] end.
    (*               speed edition 2: each disjunction goal closed by its own unbox + lia_keep1 (       icptp1 / icptp2), highest goal
       position first; the two first [..] sentences (2.26 s u, mostly failing alternatives) before *)
    27: (ub DHL; lia_keep1). 26: (ub DHB; lia_keep1). 25: (ub DBL; lia_keep1).
    24: (ub DTL; lia_keep1). 23: (ub DTB; lia_keep1). 15: (ub DHT; lia_keep1).
    all: try eassumption. all: try (unfold AIMG_HI, Q_MAX in *; lia).
    all: match goal with |- ?G => idtac "REMQ" G end. }
  cbv beta. intros ms2 PP. unfold F_afreeC_iface.put_torec_post in PP.
  destruct PP as (t0b & t1b & t2b & xs0 & xs1 & xs2 & xs3 & xs4 & xs5 & xs6 & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & m2
                  & -> & MUp & WMp & MIp & STp & FRp & SH2 & HD2 & QC2 & EKP & DKP).
  (* __asan_free's cells below Put's frame survive Put's walk *)
  cbn [ek_b] in MUp.
  xport FC MUp WMp ltac:(ub DHT; ub DHB; ub DHL; ub DF1; lia_keep4).
  xport STATS MUp WMp ltac:(rewrite LSJ; ub DTB; ub DTL; ub DF2; lia_keep3).
  xport UW MUp WMp ltac:(ub DTB; ub DTL; ub DF2; lia_keep3).
  xport FL MUp WMp ltac:(ub DG2; ub PL2; lia_keep2). xport IAS MUp WMp ltac:(ub DG2; ub PL2; lia_keep2).
  xport SS MUp WMp ltac:(lia). xport TB MUp WMp ltac:(rewrite LTB; lia). xport FRS MUp WMp ltac:(lia).
  assert (IAM2 : forall j, 0 <= j < 32768 -> bytes_at asegs m2 ((AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x8) + 8 * j) (le8 (Z_to_bv 64 0))).
  { (intros j Hj; eapply bytes_at_agree; [exact (IAM j Hj)|];
    intros i Hi; apply MUp; cbn [outside]; rewrite length_le8 in Hi; rewrite wa_unsigned by lia; ub DG2; ub PL2; lia_keep2). }
  clear IAM.
  assert (DEP2 : ADEPOT DI L m2).
  { eapply (adi_frame DI); [exact DEP | exact MUp | exact WMp |].
    (*              (    ): the window sweep in two sentences (2.82 s u as one) *)
    do 4 (apply Forall_cons; [cbn [fst snd]; intros q Hq;
      first [lia | ub DTN; ub DTS; lia_keep2 | ub SB2; ub SB3; lia_keep2 | ub DF3; ub DF4; ub DG2; lia_keep3
            | destruct full; [destruct (SL eq_refl) as (_ & S6 & S7); lia | destruct FULL as [_ LST0]; lia] ] |]).
    do 2 (try (apply Forall_cons; [cbn [fst snd]; intros q Hq;
      first [lia | ub DTN; ub DTS; lia_keep2 | ub SB2; ub SB3; lia_keep2 | ub DF3; ub DF4; ub DG2; lia_keep3
            | destruct full; [destruct (SL eq_refl) as (_ & S6 & S7); lia | destruct FULL as [_ LST0]; lia] ] |])).
    do 2 (try (apply Forall_cons; [cbn [fst snd]; intros q Hq;
      first [lia | ub DTN; ub DTS; lia_keep2 | ub SB2; ub SB3; lia_keep2 | ub DF3; ub DF4; ub DG2; lia_keep3
            | destruct full; [destruct (SL eq_refl) as (_ & S6 & S7); lia | destruct FULL as [_ LST0]; lia] ] |])).
    (repeat (apply Forall_cons; [cbn [fst snd]; intros q Hq;
      first [lia | ub DTN; ub DTS; lia_keep2 | ub SB2; ub SB3; lia_keep2 | ub DF3; ub DF4; ub DG2; lia_keep3
            | destruct full; [destruct (SL eq_refl) as (_ & S6 & S7); lia | destruct FULL as [_ LST0]; lia] ] |]); apply Forall_nil). }
  clear DEP.
  subst sp1. rewrite ?unsigned_lit in STp by lia. rewrite ?unsigned_lit in MUp by lia. rewrite ?unsigned_lit in FRp by lia.
  rewrite ?unsigned_lit by lia.
  apply rw_cells_of_u64arr in TB. rewrite LTB in TB.
  assert (MU : munch [(bv_unsigned sp - 4096, bv_unsigned sp); (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE, AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + (addr! (AddrAU.dz__ZN11__sanitizerL26internal_alloc_placeholderE - 16))); (AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE, AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE + 4);
               (t + 3168, t + 3169); (hm, hm + 4); (hm + 16, hm + 24); (t + 2800, t + 2800 + 368);
               (ADEPOT_LO, ADEPOT_HI); (al_nodes L, al_nodes L + 1048576); (al_store L, al_store L + 8388608);
               (shad (hm + 16), shad (hm + 16) + shlen (rup n 8)); (t + 80, t + 112); (t + 2128, t + 2132); (t + 2784, t + 2792);
               (lst, lst + qsz lst); (ek_b (EkNew full nx bsz cnt maxc csz stj idxw chunks spacebeg b hs) lst, ek_b (EkNew full nx bsz cnt maxc csz stj idxw chunks spacebeg b hs) lst + 8192);
               ((AddrAU.d__ZN6__asanL8instanceE + 0x370), (AddrAU.d__ZN6__asanL8instanceE + 0x370) + 4); ((AddrAU.d__ZN6__asanL8instanceE + 0x378), (AddrAU.d__ZN6__asanL8instanceE + 0x378) + 32); (dk_glst g lst, dk_glst g lst + 8)]%Z m m2).
  { eapply munch_weaken; [| exact MUp]. cbn [ek_b]. solve_sub_fp sp. }
  apply evtF_done.
  unfold F_afreeC_iface.free_torec_post. cbv beta.
  exists id. do 26 eexists. exists m2, sj. eexists. eexists. exists junk2.
  cbv zeta.
  split; [reflexivity|].
  split; [exact MU|]. split; [exact WMp|]. split; [exact MIp|]. split; [exact STp|]. split; [exact IDR|].
  split; [exact FRp|]. split; [exact SS|]. split; [reflexivity|]. split; [exact TB|]. split; [reflexivity|]. split; [exact FRS|].
  split; [exact HD2|]. split; [exact FC|]. split; [exact SH2|]. split; [exact QC2|]. split; [exact EKP|]. split; [exact DKP|].
  split; [exact STATS|]. split; [exact LSJ|]. split; [exact UW|]. split; [exact FL|]. split; [exact IAS|]. split; [exact IAM2|].
  exact DEP2.
  Unshelve. all: try exact ST; try exact STp.
Qed.
End WithDepot.
End CANSEC1.
