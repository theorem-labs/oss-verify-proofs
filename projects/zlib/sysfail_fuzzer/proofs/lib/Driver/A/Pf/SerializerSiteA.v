(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA SerializerLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerAllocEntryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_vnvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_entryA A_serKeptA ArmFrameEntSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require SerializerClassTwoA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
Section Entry.
Context {rc:runConstT}.
  Lemma allocate : forall (Q : machine_state -> Prop) (m : word -> option byte) F K SPE RNG d st c LA LBL errv
      (x1 x3 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    spctx_okSA F K SPE -> fpA F RNG -> MemInvAo LR HP AI F RNG d st m c LA LBL errv ->
    (forall (m' : word -> option byte) (f : Z) (jg : list byte)
            (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       A_serKeptA.ser_keepA (LBa F LA LBL) (vnv_entW (ac_L F) (ac_lo F) (ac_sp F)) m m' -> wmono psegsAS m m' ->
       
       mem_inv psegsAS m' -> stk psegsAS m' (ac_lo F) (ac_sp F-160) ->
       shbase_ok psegsAS m' -> uar_on psegsAS m' -> rw_cells psegsAS m' A_entryA.A_UARGOT [C8 (Z_to_bv 64 A_UAR)] ->
       stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A ->
       ((f = 0 /\ (AMalloc_iface.AHEAP AI) (ac_L F) RNG (psa_m st) (LBa F LA LBL) m')
        \/ (0 < f /\ f mod 64 = 0
            /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk f (f + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 2)
            /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake (ac_L F) <= f
            /\ f + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 2
                 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake (ac_L F) + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ
            /\ (AMalloc_iface.AHEAP AI) (ac_L F) RNG (psa_m st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake 2) f
                                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 2) :: (LBa F LA LBL)) m'
            /\ shz0 psegsAS m' f (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 2)
            /\ shw psegsAS m' f (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 2)
            /\ exists (j0 j1 j2 : word) (jk : list byte),
                 rw_cells psegsAS m' f
                   [C8 j0; C8 j1; C8 j2; CB (Z.to_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 2 - 32)) jk;
                    C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fflag (ac_L F) 2 f))])) ->
       rw_cells psegsAS m' ((ac_sp F) + -160) [C8 (Z_to_bv 64 0)] ->
       rw_cells psegsAS m' ((ac_sp F) + -152) [CB 48 jg] ->
       rw_cells psegsAS m' ((ac_sp F) + -104) (ser_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       Q (MS (mkR y1 (Z_to_bv 64 (ac_sp F-160)) x3 (Z_to_bv 64 RATP_A) y5 y6 y7 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_sp F-160)) (Z_to_bv 64 f)
                  y11 y12 y13 y14 y15 y16 y17 x18 x13 x11 x12 x10 (Z_to_bv 64 SHB) x24 x25 x26 x27 y28 y29 y30 y31)
             FRG (Z_to_bv 64 A_SER_SMRET) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F)) x3 (Z_to_bv 64 RATP_A) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FRG (Z_to_bv 64 A_SER) fc None m (seg_rom psegsAS)).

  Proof.
    intros until fc. intros CTX FP MO CONT.
    pose proof (ASpKitFSA.spctx_s1SA F K SPE CTX) as (SP & SP32).
    pose proof (ASpKitFSA.al_top_speSA F K SPE CTX) as TOP.
    pose proof (proj1 CTX) as (A32 & LO & ROOM & SAB & AB47 & _ & _ & _ & FKR & FKA & _).
    destruct FP as (RST & _ & RI & _ & RF & _).
    destruct MO as (_ & _ & _ & _ & _ & HA & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & ST & _ & RTC & SZ & _).
    destruct RTC as (SHB0 & UAR & UG & _).
    pose proof (ArmFrameEntSA.lb_ablk_LBa AI _ _ _ F LA LBL m HA FKA) as LK.
    pose proof ATOP_range as (TP & _). assert (IM : AddrAS.img_hi <= ATOP_MIN) by (vm_compute; easy).
    eapply (SerializerAllocEntryA.ser_entryA AI SerializerClassTwoA.stack_malloc_two Q m (ac_L F) RNG (psa_m st) (LBa F LA LBL) (ac_sp F) (ac_sp F-160) (ac_lo F) ARM_STACK_A);
     try first [eassumption | solve [unfold ARM_STACK_A in *;Z.div_mod_to_equations;lia] | solve [destruct SP;lia]].
    intros until y31. intros M G FK MI' ST' B U UG' Z OUT FR0 GAP SAV.
    eapply CONT; try eassumption.
    - unfold A_serKeptA.ser_keepA. intros. eapply A_serKeptA.ser_kept_eq;eassumption.
    - apply wmono_grow; exact G.
  Qed.
End Entry.
