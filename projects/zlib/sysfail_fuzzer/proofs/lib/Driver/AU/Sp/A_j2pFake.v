(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainExport. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Cells Step Frame Arr InitMem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ALayout. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require FsKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pBase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pStk. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pKb. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pRep2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pLay.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Lemma rwc_at : forall (m : mem) A A' cs, rw_cells asegs m A cs -> A = A' -> rw_cells asegs m A' cs.
Proof. intros m A A' cs H <-. exact H. Qed.

Lemma zbyte : forall (m : mem) A n k, rw_cells asegs m A [CB (Z.to_nat n) (zeros n)] -> 0 <= k < n ->
  mrd asegs m (wa (A + k)) = Some (Z_to_bv 8 0).
Proof.
  intros m A n k H Hk. pose proof (rw_zeros_sub asegs m A n k 1 H ltac:(lia) ltac:(lia) ltac:(lia)) as [[_ B] _].
  destruct B as (_ & _ & B). specialize (B 0%nat ltac:(vm_compute; lia)).
  change (nth_error (cells_bytes [CB (Z.to_nat 1) (zeros 1)]) 0) with (Some (Z_to_bv 8 0)) in B.
  change (Z.of_nat 0) with 0 in B. rewrite Z.add_0_r in B. exact B.
Qed.

Section JFAKE.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.
  Variable U : list (list Z).
  Hypothesis HU : (length U <= 4096)%nat.
  Local Notation LL := (jL (bv_unsigned (en_sp en)) V U).

  Ltac jconj := repeat (match goal with |- _ /\ _ => split end).

  Lemma j_fake_eq : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake LL = 4096 * V 377%nat.
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake, jL. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_V]. unfold jV. cbn [Nat.eqb]. reflexivity. Qed.
  Lemma j_dtls_eq : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ALayout.al_dtls LL = 4096 * V 310%nat.
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ALayout.al_dtls, jL. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_V]. unfold jV. cbn [Nat.eqb]. reflexivity. Qed.
  Lemma j_t_eq : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_t LL = 4096 * V 227%nat.
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_t, jL. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_V]. unfold jV. cbn [Nat.eqb]. reflexivity. Qed.

  Lemma j_afake_geom : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_geom LL.
  Proof.
    pose proof (j_alayout_ok en inp w V m mo J HAT U HU) as AO.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ALayout.ao_fake _ AO) as F. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ALayout.ao_dtls _ AO) as D. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ALayout.ao_t _ AO) as T.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ALayout.ad_fake_dtls _ AO) as FD. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ALayout.ad_t_dtls _ AO) as TD.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ALayout.ad_t_fake _ AO) as TF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_geom, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ALayout.aobj, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ALayout.adisj in F, D, T, FD, TD, TF.
    destruct F as (F1 & F2 & F3 & F4 & F5). destruct D as (D1 & D2 & D3 & D4 & D5). destruct T as (T1 & T2 & T3 & T4 & T5).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.sclr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.iclr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in *.
    jconj; lia.
  Qed.

  Lemma j_afake_cells : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_cells LL m.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_cells. jconj.
    - jauto en inp w V m mo J.
    - apply rw_cells_cons2; [jauto en inp w V m mo J|].
      exact (j_find en inp w V m mo J (MCell (ZLit (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_builtin_tls + 0xc8)) 8 (ZMul (ZLit 4096) (ZV 377))) ltac:(vm_compute; reflexivity)).
    - exact (j_find en inp w V m mo J (MCell (ZLit (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_builtin_tls + 0xd0)) 8 (ZMul (ZLit 4096) (ZV 310))) ltac:(vm_compute; reflexivity)).
    - jauto en inp w V m mo J.
    - rewrite j_dtls_eq. jsym1 en inp w V m mo J.
    - jauto en inp w V m mo J.
    - jauto en inp w V m mo J.
    - rewrite j_t_eq. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.FsKit.dc_at.
      exists (cells_bytes [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_builtin_tls + 0x800));
                           C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_builtin_tls + 0x8dc))]).
      apply (rw_cells_recast asegs m _ [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_builtin_tls + 0x800));
                                        C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_builtin_tls + 0x8dc))]).
      + apply rw_cells_cons2; jsym1 en inp w V m mo J.
      + cbn; repeat split; first [exact I | reflexivity].
      + vm_compute. reflexivity.
      + reflexivity.
  Qed.

  Lemma j_afake : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.AFAKE LL [] m.
  Proof.
    pose proof (j_find en inp w V m mo J (MZeroC (ZMul (ZLit 4096) (ZV 377)) 88) ltac:(vm_compute; reflexivity)) as FZ0.
    pose proof (j_find en inp w V m mo J (MZeroC (ZAdd (ZMul (ZLit 4096) (ZV 377)) (ZLit 96)) 11571104)
                  ltac:(vm_compute; reflexivity)) as FZ96.
    pose proof (j_find en inp w V m mo J (MZeroC (ZAdd (ZMul (ZLit 512) (ZV 377)) (ZLit 2147450880)) (shlen OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ))
                  ltac:(vm_compute; reflexivity)) as FSH.
    cbn [mfact_ok zv] in FZ0, FZ96, FSH.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.AFAKE. jconj.
    - exact j_afake_geom.
    - exact j_afake_cells.
    - exists (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (repeat (Z_to_bv 8 0) 64). rewrite j_fake_eq.
      apply (rw_cells_recast asegs m _ _ _ FZ0).
      + cbn; repeat split; first [exact I | reflexivity].
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
    - rewrite j_fake_eq. jsym1 en inp w V m mo J.
    - rewrite j_fake_eq. pose proof (rw_zeros_sub asegs m _ _ 0 1 FZ96 ltac:(lia) ltac:(lia) ltac:(lia)) as Z1.
      rewrite Z.add_0_r in Z1. apply (rw_cells_recast asegs m _ _ _ Z1).
      + cbn; repeat split; exact I.
      + vm_compute. reflexivity.
      + reflexivity.
    - rewrite j_fake_eq. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.FsKit.dc_at. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ - 4096) with 11567104.
      exists (zeros 11567104).
      pose proof (rw_zeros_sub asegs m _ _ 4000 11567104 FZ96 ltac:(lia) ltac:(lia) ltac:(lia)) as Z1.
      apply (rwc_at _ _ _ _ Z1). ring.
    - rewrite j_fake_eq. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.FsKit.dc_at.
      exists (zeros (shlen OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ)). apply (rwc_at _ _ _ _ FSH).
      unfold shad, ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    -  
      intros c pos b Hc Hp Hm Hb. exfalso. apply Hb.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_flag, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_flags in Hm. rewrite j_fake_eq in Hm.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FK_NCLS in Hc. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_nframes in Hp.
      assert (P1 : 1 <= 2 ^ (14 - c) <= 16384).
      { split.
        - pose proof (Z.pow_pos_nonneg 2 (14 - c) ltac:(lia) ltac:(lia)). lia.
        - change 16384 with (2 ^ 14). apply Z.pow_le_mono_r; lia. }
      assert (P2 : 2 ^ (15 - c) = 2 * 2 ^ (14 - c)).
      { replace (15 - c) with (Z.succ (14 - c)) by lia. apply Z.pow_succ_r. lia. }
      pose proof (zbyte m _ _ (4096 + (32768 - 2 ^ (15 - c)) + pos - 96) FZ96 ltac:(lia)) as Z0.
      replace (4096 * V 377%nat + 96 + (4096 + (32768 - 2 ^ (15 - c)) + pos - 96))
        with (4096 * V 377%nat + 4096 + (32768 - 2 ^ (15 - c)) + pos) in Z0 by ring.
      unfold mrd in Z0. rewrite Hm in Z0. injection Z0 as E. exact E.
    - intros c F n H. destruct H.
  Qed.
End JFAKE.
