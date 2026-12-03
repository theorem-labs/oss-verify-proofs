(*                      (claim                ,                  ; api r2         , ASan pin         , lps         ): DRAFT
   of D17b/DUA/Tr2/D6A/SfOcc6a.v = THE r2 PORT of         D17b/D6A/SfOcc6a.v (181 lines, replay count 0): stack_free_occ6a_5,
   the instance closer of AsanLawsA_r2's al_stack_free.                nothing to map;               20 import lines, 9
   qualified names. Literals kept: 2147450880 (= r2 ShadowA.SHB), 11571200 /         (= r2 AFake_iface.FAKESZ and its shadow
   length), 36864 (AFake_iface's flag-area end), 17592186044416 (= 2^47 / 8). Inputs: AFake_sf5 / SmKit6a (mine, published),
   Sm6a_0 / FrameRelA (mine, drafts), AFake_arep / AInstance / AInstanceF (           ), AHeapP (placed). *)
(*                AU EDITION (claim               ,                   ): relabel_au of            over the placed DUA text (its md5 is in my INDEX row; 13 path rewrites, no AddrA name). Its one REVIEW line (the decimal in the change at the SHR assert = the shadow length of AFake_iface.FAKESZ) is a SIZE, the same on AU (the AU AFake_iface has the same FAKESZ, the AU ShadowA the same SHB); kept, with an             row carried by value. No value change. Statements unchanged. *)
(* reloc14 2f0e258dbfe5e01d1bc3ef31169e031e *)
(* mmap-port (         ): the proof of D6A/FrameFreeOccA.stack_free_occ6a for class 5 over the heap instance
   (AHEAP_P AHI). The evt walk AFake_sf5.stack_free5_cspec already runs at the kit's states in the footprint, so no
   register bridge is needed: the walk at the caller's RNG (its stack premise is the SM_STK window; the frame's last word,
   its flag and its shadow lie in afake_rng), then the release of D6A/Sf6a_5 (the stack and shadow writes are client
   writes on the still-live frame, AInstanceF.AHI_frame, then FrameRelA.fake_release_AHI clears it from the list). The
   caller keeps the frame LAST in its list; the heap predicate does not depend on the list's order (AHEAP_AHI_perm). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Step Mem Frame Arr MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AImg AFake_iface AFake_arep AHeapP AInstance AInstanceF FsKit ALayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA RTlsA ShadowWrA FrameRelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a FrameA Sm6a_0 FrameFreeOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SmKit6a AFake_sf5.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Module SF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AFake_sf5.
Module SK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SmKit6a.
Module AE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.
Module XF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : runConstT}.

(* the heap instance's predicate reads its block list only through membership and NoDup *)
Lemma AHEAP_AHI_perm : forall L RNG st LB LB' m, Permutation LB LB' ->
  AHP.AHEAP_P AIN.AHI L RNG st LB m -> AHP.AHEAP_P AIN.AHI L RNG st LB' m.
Proof.
  intros L RNG st LB LB' m P (ALO & ARNG & [X [AR (B1 & B2 & B3 & B4)]] & HFK).
  assert (AF : AFI.AFAKE L LB m) by exact HFK.
  split; [exact ALO|]. split; [exact ARNG|]. split.
  - exists X. split; [exact AR|]. split; [|split; [|split]].
    + intros p A n Hin. apply B1. eapply Permutation_in; [apply Permutation_sym; exact P| exact Hin].
    + intros cls A n Hin. apply (B2 cls A n). eapply Permutation_in; [apply Permutation_sym; exact P| exact Hin].
    + eapply Permutation_NoDup; [| exact B3]. unfold AB.hb_ids. apply Permutation_flat_map. exact P.
    + eapply Permutation_NoDup; [exact P| exact B4].
  - assert (AF' : AFI.AFAKE L LB' m).
    { destruct AF as (G & C & H0 & H88 & H96 & D1 & D2 & FL & LV).
      refine (conj G (conj C (conj H0 (conj H88 (conj H96 (conj D1 (conj D2 (conj _ _)))))))).
      - intros c pos b Hc Hp Hm Hb. eapply Permutation_in; [exact P| exact (FL c pos b Hc Hp Hm Hb)].
      - intros c F n Hin. apply LV. eapply Permutation_in; [apply Permutation_sym; exact P| exact Hin]. }
    exact AF'.
Qed.

Theorem stack_free_occ6a_5 : stack_free_occ6a (AHP.AHEAP_P AIN.AHI) 5.
Proof.
  intros L RNG st LB m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc F
    Hc AHPL MI FW SPLO SPHI SHZ MAP A0 RIMG RFK RSTK.
  assert (AHP0 : AHP.AHEAP_P AIN.AHI L RNG st (AB.mkABlock (AB.ABFake 5) F (AFI.fk_fsize 5) :: LB) m).
  { eapply AHEAP_AHI_perm; [| exact AHPL]. apply Permutation_sym, Permutation_cons_append. }
  change (AFI.fk_fsize 5) with 2048 in AHP0, FW |- *. change (2048 / 8) with 256.
  replace (F + 2048 - 8) with (F + 2040) in FW by lia.
  pose proof AHP0 as (ALO & ARNG & [X [AR BL]] & HFK).
  cbn [AIN.AHI OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARep.ah_fake] in HFK.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ALayout.alayout_stack L ALO) as (SK1 & SK2 & SK3).
  pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.RunDraw.atop_range as ATR.
  unfold SM_STK in *.
  (* the frame and its flag, from the fake-stack part of the representation *)
  pose proof (AFI.afake_lb L _ m 5 F 2048 HFK (or_introl eq_refl))
    as (Hc5 & _ & _ & F64 & FLO1 & FHI1 & FAB & FT & pos & Hp & HF & EF & FRG).
  pose proof (AFI.afake_flag L _ m 5 F 2048 HFK (or_introl eq_refl)) as FB.
  set (fl := AFI.fflag L 5 F) in *.
  pose proof HFK as (GE & _ & _ & _ & _ & _ & DC2 & _).
  destruct GE as (G1 & G2 & G3 & _).
  pose proof G2 as G2c. unfold AB.ablk, AB.AIMG_HI, AB.KLS in G2c.
  assert (SHE : forall x, AE.shad x = shadow_of x)
    by (intros; unfold AE.shad, AE.ASHOFF, shadow_of, SHB; lia).
  assert (SHF : AE.shad F = 2147450880 + F / 8) by (unfold AE.shad, AE.ASHOFF; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (SHS : AE.shad (AB.al_fake L) = 2147450880 + AB.al_fake L / 8) by (unfold AE.shad, AE.ASHOFF; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  destruct RFK as (RF1 & RF2 & _).
  unfold AFI.FAKESZ in *.
  assert (SHR : AE.shad (AB.al_fake L) <= AE.shad F /\ AE.shad F + 256 <= AE.shad (AB.al_fake L) + AE.shlen 11571200).
  { rewrite SHF, SHS. change (AE.shlen 11571200) with 1446400. clear - FLO1 FHI1 F64 G1. Z.div_mod_to_equations. lia. }
  destruct (SK.c8s_of_dc6a 32 m (AE.shad F) ltac:(rewrite SHF; pose proof (Z.div_pos F 8 ltac:(lia) ltac:(lia)); lia)
              ltac:(apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.FsKit.dc_sub m _ _ _ _ DC2); lia)) as (js & JL & JS).
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.AREP_cells _ _ _ L st X m AR)
    as (RG & RSB & _ & _ & _ & RLY & _ & _ & _ & _).
  assert (STK : Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m ((bv_unsigned sp) - 4096) (bv_unsigned sp)).
  { replace (bv_unsigned sp) with ((bv_unsigned sp) - 4096 + 4096) at 2 by lia. apply sm_mapped_stk; [exact MAP | lia | lia]. }
  assert (FLB : AB.al_fake L + 4096 <= fl < AB.al_fake L + 36864) by exact FRG.
  assert (LO16 : bv_unsigned sp - 4096 <= bv_unsigned sp - 16) by lia.
  assert (ALO4 : ATOP <= bv_unsigned sp - 4096) by lia.
  pose proof (SF.stack_free5_cspec RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                FR fc m ((bv_unsigned sp) - 4096) F fl (Z_to_bv 8 1) js MI STK LO16 ALO4 RG RSB RLY A0) as K.
  specialize (K ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH,
                             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KEND; clear - G2c FLO1 FHI1 ATR; lia)).
  specialize (K ltac:(lia) ltac:(lia) FW ltac:(lia) ltac:(lia) FB JL JS).
  specialize (K ltac:(rewrite SHF; clear - G2c FLB FLO1 FHI1 ATR; Z.div_mod_to_equations; lia)
                ltac:(rewrite SHF; clear - FLO1 FHI1 G3 ATR; Z.div_mod_to_equations; lia)).
  assert (R1 : XF.rng RNG ((bv_unsigned sp) - 4096) ((bv_unsigned sp) - ((bv_unsigned sp) - 4096))) by (replace ((bv_unsigned sp) - ((bv_unsigned sp) - 4096)) with 4096 by lia; exact RSTK).
  assert (R2 : XF.rng RNG (F + 2040) 8) by (eapply XF.rng_sub'; [exact RF1| lia]).
  assert (R3 : XF.rng RNG fl 1) by (eapply XF.rng_sub'; [exact RF1| lia]).
  assert (R4 : XF.rng RNG (AE.shad F) 256) by (eapply XF.rng_sub'; [exact RF2| lia]).
  specialize (K RIMG R1 R2 R3 R4).
  eapply XF.evtF_mono; [exact K|].
  cbv beta. intros ms' Q. unfold SF.sf5_cpost in Q.
  destruct Q as (y0 & y1 & y2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y3 & y4 & y5 & y6 & m' & -> & MU & WM & MI' & ST' & FB' & SH').
  assert (FLM : m' (Z_to_bv 64 fl) = Some (Z_to_bv 8 0)) by (apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.FsKit.rw_C1_high m' fl _ FB'); lia).
  (* the memory map only grows *)
  assert (GROW : forall x, m x <> None -> m' x <> None).
  { intros x Hx. lazymatch type of MU with Frame.munch ?W _ _ => destruct (SK.outside_or_in6a W (bv_unsigned x)) as [O|(l & hh & IN & R)] end;
      [rewrite (MU x O); exact Hx|].
    pose proof (bv_unsigned_in_range 64 x) as XR.
    rewrite <- (MState.Z_to_bv_bv_unsigned x). change (Z_to_bv 64 (bv_unsigned x)) with (Mem.wa (bv_unsigned x)).
    cbn [In] in IN. destruct IN as [E|[E|[E|[]]]]; injection E as <- <-.
    - eapply SK.stk_some6a; [exact ST' | lia | lia].
    - eapply SK.rwc_some6a; [exact FB' | cbn [cells_size csize Nat.add Z.of_nat]; lia | lia].
    - eapply SK.rwc_some6a; [exact SH' | rewrite SK.cells_size_c8s6a, repeat_length; cbn [Nat.mul Nat.add Z.of_nat]; lia |
        rewrite SHF in *; pose proof (Z.div_pos F 8 ltac:(lia) ltac:(lia)); lia]. }
  unfold sfocc_post, SM_STK. change (AFI.fk_fsize 5) with 2048. change (2048 / 8) with 256. fold fl.
  exists y0, y1, y2, b0, b1, b2, b3, b4, b5, b6, b7, y3, y4, y5, y6, m'.
  split; [reflexivity|].
  split.
  { intros x Hx. apply MU. cbn [Frame.outside]. unfold stk_out in Hx. cbn [app in_franges] in Hx.
    rewrite !SHE. repeat split; try exact I; intro; apply Hx; lia. }
  split; [exact GROW|].
  split.
  { unfold stk_shz0, shz0 in SHZ |- *. eapply Arr.u8ro_transport; [exact SHZ | exact MU |].
    rewrite repeat_length. cbn [Frame.disjoint_from]. rewrite !SHE. unfold shadow_of, SHB, nshz in *.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
    assert (SPD : ((bv_unsigned sp) - 4096) / 8 + 2147450880 + (((bv_unsigned sp) - 4096 + 4096 - 1) / 8 - ((bv_unsigned sp) - 4096) / 8 + 1) <= (bv_unsigned sp) / 8 + 2147450881)
      by (Z.div_mod_to_equations; lia).
    assert (FS8 : (F + 2048) / 8 <= ((bv_unsigned sp) - 4096) / 8) by (apply Z.div_le_mono; lia).
    assert (F8 : 8 * (F / 8) <= F) by (apply Z.mul_div_le; lia).
    assert (SP8 : (bv_unsigned sp) / 8 <= 2 ^ 47 / 8) by (apply Z.div_le_mono; lia).
    assert (SPL : 8 * (((bv_unsigned sp) - 4096) / 8) <= (bv_unsigned sp) - 4096) by (apply Z.mul_div_le; lia).
    assert (FD : F / 8 + 256 <= (F + 2048) / 8) by (clear - F64; Z.div_mod_to_equations; lia).
    change (2 ^ 47 / 8) with 17592186044416 in SP8.
    repeat split; try exact I; lia. }
  split; [exact MI'|].
  split.
  { (* the release: the stack and shadow writes first, on the still-live frame, then the flag clear *)
    set (m2 := fun x : word => if bv_eqb x (Z_to_bv 64 fl) then m x else m' x).
    assert (H2 : AHP.AHEAP_P AIN.AHI L RNG st (AB.mkABlock (AB.ABFake 5) F 2048 :: LB) m2).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceF.AHI_frame L RNG st _ m m2
               [((bv_unsigned sp) - 16, (bv_unsigned sp)); (AE.shad F, AE.shad F + 256)] AHP0).
      - intros x Hx. cbn [Frame.outside] in Hx. destruct Hx as (O1 & O2 & _). unfold m2.
        destruct (bv_eqb x (Z_to_bv 64 fl)) eqn:E; [reflexivity|].
        apply MU. cbn [Frame.outside]. split; [exact O1|]. split; [|split; [exact O2| exact I]].
        intros (I1 & I2).
        assert (Ex : x = Z_to_bv 64 fl) by (rewrite <- (MState.Z_to_bv_bv_unsigned x); f_equal; lia).
        subst x. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.bv_eqb_refl in E. discriminate.
      - intros x Hx. unfold m2. unfold wview in *.
        destruct (bv_eqb x (Z_to_bv 64 fl)); [exact Hx|].
        destruct (m' x) eqn:E1; [discriminate|].
        destruct (m x) eqn:Em; [exfalso; apply (GROW x); [rewrite Em; discriminate| exact E1]| exact Hx].
      - constructor; [|constructor; [|constructor]]; cbn [fst snd].
        + left. left. lia.
        + right. right. right. right. exists 5, F, 2048. split; [left; reflexivity|].
          rewrite SHF. unfold AE.ASHOFF. clear - F64. Z.div_mod_to_equations. lia. }
    pose proof (fake_release_AHI L RNG st LB m2 m' 5 F H2) as REL.
    apply REL.
    - intros x Hx. cbn [in_franges] in Hx. unfold m2.
      destruct (bv_eqb x (Z_to_bv 64 fl)) eqn:E; [|reflexivity].
      exfalso. apply Hx. right. right. left. unfold bv_eqb in E. apply Z.eqb_eq in E.
      rewrite E, Z_to_bv_unsigned, bv_wrap_small; [change (AFI.fflag L 5 F) with fl; lia|].
      unfold bv_modulus. lia.
    - intros x Hx. unfold m2 in Hx. destruct (bv_eqb x (Z_to_bv 64 fl)) eqn:E; [|exact Hx].
      unfold bv_eqb in E. apply Z.eqb_eq, bv_eq in E. subst x. rewrite FLM. discriminate.
    - exact FLM. }
  (* the poisoned shadow *)
  destruct SH' as [[_ SBA] _]. rewrite SHE in SBA.
  assert (E5 : cbytes (C8 (Z_to_bv 64 SF.F5W)) = repeat (Z_to_bv 8 245) 8).
  { apply (nth_ext _ _ (Z_to_bv 8 0) (Z_to_bv 8 0)); [reflexivity|].
    intros k Hk. change (length (cbytes (C8 (Z_to_bv 64 SF.F5W)))) with 8%nat in Hk.
    do 8 (destruct k as [|k]; [apply bv_eq; vm_compute; reflexivity|]). lia. }
  rewrite (SK.cells_bytes_rep6a (Z_to_bv 64 SF.F5W) (Z_to_bv 8 245) 32 E5) in SBA.
  exact SBA.
Qed.

End FXG.
