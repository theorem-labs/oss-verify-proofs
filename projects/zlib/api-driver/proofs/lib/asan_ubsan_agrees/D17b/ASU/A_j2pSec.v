(* The secondary allocator at main's entry (ASec.ASEC_of at the initial state): well-formedness, the empty pointer array, the instance's cells by name, the first region's zero shadow, and a zero shadow outside the start-up hulls. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ASec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AHeapP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ALayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pStk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pFldC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pShd. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pKb.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pLay.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pSh0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pExit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Section JSEC.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.
  Variable U : list (list Z).
  Hypothesis HU : (length U <= 4096)%nat.

  Lemma j_ashz : ASec.ashz (jL (bv_unsigned (en_sp en)) V U) [] m.
  Proof using HAT HU J.
    intros x Hx HH _.
    pose proof (j_v208 en inp w V m mo J) as (B208 & B209).
    pose proof (j_usp en inp w V m mo J) as (R & _). pose proof (j_Vsp _ _ _ _ _ _ J) as SP.
    pose proof (j_V _ _ _ _ _ _ J 6%nat) as B6.
    assert (B6' : 16 * V 6%nat <= 4095) by (rewrite (j_V6 _ _ _ _ _ _ J); Z.div_mod_to_equations; lia).
    pose proof (j_V _ _ _ _ _ _ J 0%nat) as B0. pose proof (j_V _ _ _ _ _ _ J 10%nat) as B10.
    unfold ABase.AIMG_HI, ABase.KLS, K_HIGH_MEM in Hx. rewrite HAT in Hx.
    unfold ASec.astartup_hulls, ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes,
      ABase.al_store, ABase.al_fake, ABase.al_ptr_array, jL in HH.
    cbn [ABase.al_V] in HH.
    rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222 in HH.
    rewrite ?jV_239, ?jV_240, ?jV_241, ?jV_258 in HH.
    rewrite ?jV_323, ?jV_406, ?jV_485 in HH.
    rewrite ?jV_486, ?jV_503, ?jV_584 in HH.
    repeat (match goal with H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H end).
    cbn [fst snd] in *.
    destruct (Z_lt_le_dec x (32768 * V 0%nat + 4096 * V 10%nat + -8388608)) as [Lx | Gx].
    -
      apply (j_shad_zero en inp w V m mo J);
        [ first [ (clear - Hx Lx B208 B209 SP R B6 B6' B0 B10; lia) | lia ]
        | first [ (clear - Hx Lx B208 B209 SP R B6 B6' B0 B10; lia) | lia ] |].
      intros bn Hin. unfold asan_vis_app in Hin.
      repeat (destruct Hin as [<- | Hin];
              [ cbn [fst snd zv]; intro Hb;
                first [ clear - Hb Hx Lx B209 SP R B6 B6'; lia
                      | match goal with N : ~ (_ <= x < _) |- False => apply N; clear - Hb B209; lia end ] |]).
      destruct Hin.
    -
      apply (j_stack_sh0 en inp w V m mo J). unfold j_shlo, shad, ASHOFF.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - Gx Hx SP R B6 B6'. Z.div_mod_to_equations. lia.
  Qed.

  Lemma j_asec_inst : ASec.asec_inst (jL (bv_unsigned (en_sp en)) V U) m.
  Proof using J.
    unfold ASec.asec_inst, ABase.al_ptr_array, jL. cbn [ABase.al_V]. rewrite jV_239.
    repeat (match goal with |- _ /\ _ => split end).
    - jsym1 en inp w V m mo J.
    - let z := eval vm_compute in (kval (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__ZN6__asanL8instanceE + 0x80) 1)
        in exists (Z_to_bv 8 z). jauto en inp w V m mo J.
    - exists (kbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__ZN6__asanL8instanceE + 0x88) 32).
      change 32%nat with (length (kbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__ZN6__asanL8instanceE + 0x88) 32)) at 1.
      jauto en inp w V m mo J.
    -
      exists (repeat (Z_to_bv 8 0) 512).
      change (Z.to_nat 512) with (length (repeat (Z_to_bv 8 0) 512)) at 1.
      apply (j_img_cells en inp w V m mo J);
        [ vm_compute; reflexivity | vm_compute; reflexivity | cbn; repeat split; exact I
        | vm_compute; reflexivity | vm_compute; intro; discriminate | vm_compute; intro; discriminate ].
    -
      pose proof (j_find en inp w V m mo J
                    (MRo (ZLit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__ZN6__asanL8instanceE + 0x2a9)) 3 (ZLit 0))
                    ltac:(vm_compute; reflexivity)) as H.
      cbn [mfact_ok zv] in H.
      apply (rw_cells_recast asegs m _ [CB 3 (word_to_le_bytes 3 (Z_to_bv 64 0))]).
      + change 3%nat with (length (word_to_le_bytes 3 (Z_to_bv 64 0))) at 1.
        apply ro_rw_cells; [exact H | vm_compute; reflexivity].
      + cbn; repeat split; exact I.
      + vm_compute. reflexivity.
      + reflexivity.
    - exists (kbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__ZN6__asanL8instanceE + 0x2c0) 16).
      change 16%nat with (length (kbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__ZN6__asanL8instanceE + 0x2c0) 16)) at 1.
      jauto en inp w V m mo J.
  Qed.

  Lemma j_asec : ASec.ASEC_of (jL (bv_unsigned (en_sp en)) V U) (jst (jL (bv_unsigned (en_sp en)) V U)) jX m.
  Proof using HAT HU J.
    pose proof (j_space_rng en inp w V m mo J U) as (S1 & S2).
    pose proof (j_space_ok en inp w V m mo J HAT U) as (SAL & S3 & S4).
    unfold ASec.ASEC_of. replace (AHeapP.sec_chunks_of (jst (jL (bv_unsigned (en_sp en)) V U))) with (@nil achunk)
      by reflexivity.
    unfold ASec.ASECc. repeat (match goal with |- _ /\ _ => split end).
    - unfold ASec.asec_wf, jst, ainit. cbn [a_ptr_array a_nres a_nsec length Z.of_nat].
      repeat (match goal with |- _ /\ _ => split end); try reflexivity; try lia.
      + exact (j_alayout_ok en inp w V m mo J HAT U HU).
      + constructor.
      + exact ASec.sec_disjoint_nil.
    - exists []. unfold jst, ainit. cbn [a_nsec a_nres map]. repeat (match goal with |- _ /\ _ => split end).
      + constructor.
      + unfold u64arr. cbn [u64s length]. jpvar V J 226%nat P.
        unfold ABase.al_ptr_array, jL. cbn [ABase.al_V]. rewrite jV_239. split.
        * apply bytes_at_nil. lia.
        * unfold wr_at. cbn [Z.of_nat]. split; [lia|]. split; [lia|]. intros i Hi. exfalso. lia.
      + exists []. apply rw_cells_nil0; [reflexivity|]. jpvar V J 226%nat P.
        unfold ABase.al_ptr_array, jL. cbn [ABase.al_V]. rewrite jV_239. lia.
      + intros i ch H. destruct i; discriminate H.
    - exact j_asec_inst.
    - unfold ASec.aprim0, K_REGION. change (2 ^ 32) with 4294967296. unfold shlen.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      apply (j_azero_space en inp w V m mo J HAT U); [lia | unfold K_ALIGN in SAL; Z.div_mod_to_equations; lia
                                                    | Z.div_mod_to_equations; lia
                                                    | unfold K_SPACE_SIZE; Z.div_mod_to_equations; lia].
    - exact j_ashz.
  Qed.
End JSEC.
