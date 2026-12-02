(*                      (                      ,                    /       ; api r2         , ASAN+UBSAN pin
              , lps         ): D17b/DUAU/Tr2/FrameRelA.v = relabel_au r14 (                 , TOOLS         ) of the
   placed DUA                          (        ,          , replay 0), byte for byte the tool's output below this
   comment (paths only; 0 REVIEW lines). SpineA's FREL at the AU instance: fake_release_AHI :
   FrameA.fake_release_a (AHeapP.AHEAP_P AInstance.AHI). It uses AInstanceF.AHI_frame from          's AU
   AsanW/AInstanceF (        , published          ): PROVISIONAL (   ) until AInstanceF and its unplaced closure are
   placed.              gets NO AU edition (                  ,      the AU epilogue is                       ).
   Complement check (             ,                   ): 0 hits; LAYOUT-LIT (                     ): 0 SUSPECT. *)
(*                      (claim              ,                  ; api r2         , ASan pin         , lps         ): DRAFT of
   D17b/DUA/Tr2/FrameRelA.v = THE r2 PORT of         D17b/DUA/FrameRelA.v (71 lines, replay count 0).                nothing
   to map (no program address);               13 import lines, 16 qualified names. BY HAND: NO functional_extensionality
   (    /    ,                  ): the 11-15 last step `replace m' with (write_to_mem ..); apply functional_extensionality`
   is replaced by AInstanceF.AHI_frame with NO written range (W = []): its munch premise is then pointwise agreement and its
   client-range premise is empty, so it carries AHEAP_P from write_to_mem m2 .. to m' (no new lemma). Waits on the
   AInstance chain (           ): ARep is placed; AFake_arep, AInstance, AInstanceF, AInstanceM are not. *)
(*           (ASan line, heap side,           ): D6A/FrameA.fake_release_a for the heap instance's predicate
   (AsanW/AHeapP.AHEAP_P AsanW/AInstance.AHI). The epilogue may have changed the frame's bytes, their shadow (f5) and
   cleared the slot flag: first the frame and shadow writes, made while the frame is still a live fake block (client
   addresses, AInstanceF.AHI_frame), then the flag clear (AFake_arep.fake_release_P). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem Frame RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase ARep AFake_iface AFake_arep AHeapP AInstance AInstanceF AInstanceM AMalloc_iface AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a FrameA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section R. Context {rc : runConstT}.

Lemma fk_fsize_mod8 : forall c, 0 <= c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c mod 8 = 0.
Proof.
  intros c Hc. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize.
  rewrite Z.pow_add_r by lia. change (2 ^ 6) with 64.
  rewrite <- Z.mul_mod_idemp_l by lia. reflexivity.
Qed.

Theorem fake_release_AHI :
  fake_release_a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AHeapP.AHEAP_P OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstance.AHI).
Proof.
  intros L RNG st LB m m' c F H AG NN FL.
  set (n := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c) in *.
  set (fa := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L c F) in *.
  (* the frame's facts from the fake-stack part of the representation *)
  pose proof H as (_ & _ & _ & HFK). cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstance.AHI OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARep.ah_fake] in HFK.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_lb L _ m c F n HFK (or_introl eq_refl))
    as (Hc & _ & Npos & F64 & _).
  assert (N8 : n mod 8 = 0) by (apply fk_fsize_mod8; lia).
  (* m2: m' with the flag byte as it was *)
  set (m2 := fun x : word => if bv_eqb x (Z_to_bv 64 fa) then m x else m' x).
  assert (H2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AHeapP.AHEAP_P OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstance.AHI
                 L RNG st (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) F n :: LB) m2).
  { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceF.AHI_frame L RNG st _ m m2 [(F, F + n); (shadow_of F, shadow_of F + n / 8)] H).
    - (* munch *)
      intros x Hx. cbn [outside] in Hx. destruct Hx as (O1 & O2 & _). unfold m2.
      destruct (bv_eqb x (Z_to_bv 64 fa)) eqn:E; [reflexivity|].
      apply AG. cbn [in_franges]. intros [I1|[I2|[I3|[]]]]; [lia|lia|].
      (* x is the flag byte, which the bv_eqb test excluded *)
      assert (Ex : x = Z_to_bv 64 fa) by (rewrite <- (Z_to_bv_bv_unsigned _ x); f_equal; lia).
      subst x. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.bv_eqb_refl in E. discriminate.
    - (* wmono *)
      intros x Hx. unfold m2. unfold wview in *.
      destruct (bv_eqb x (Z_to_bv 64 fa)); [exact Hx|].
      destruct (m' x) eqn:E1; [discriminate|].
      destruct (m x) eqn:E0; [exfalso; apply (NN x); [rewrite E0; discriminate| exact E1]| exact Hx].
    - (* both ranges are client addresses: the live fake frame and its shadow *)
      constructor; [|constructor; [|constructor]]; cbn [fst snd].
      + left. right. right. exists c, F, n. split; [left; reflexivity|]. lia.
      + right. right. right. right. exists c, F, n. split; [left; reflexivity|].
        unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
        rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.fake_release_P _ _ _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstance.AHI_laws
                L RNG st LB m2 c F n H2) as H3.
  (* r2: no functional_extensionality. m' and write_to_mem m2 (wa fa) [0] agree at every address; AHI_frame with no written
     range (W = []) carries the heap predicate across *)
  assert (EQ : forall x, m' x = write_to_mem m2 (wa fa) [Z_to_bv 8 0] x).
  { intros x. cbn [write_to_mem]. unfold m2, wa.
    destruct (bv_eqb x (Z_to_bv 64 fa)) eqn:E.
    - unfold bv_eqb in E. apply Z.eqb_eq, bv_eq in E. subst x. exact FL.
    - reflexivity. }
  apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceF.AHI_frame L RNG st LB _ m' [] H3).
  - intros x _. exact (EQ x).
  - intros x Hx. unfold wview in *. rewrite EQ. exact Hx.
  - constructor.
Qed.

End R.
