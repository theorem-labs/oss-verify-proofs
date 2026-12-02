(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.St Require Import MainExport. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.St Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Cells Step Frame Arr InitMem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ALayout. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ARep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ARepQ. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ASec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ADepot. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AHeapP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstance.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require SASpInv. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_mainStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_j2pBase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_j2pStk. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_j2pImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_j2pRep1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_j2pRep2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_j2pRep3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_j2pRep4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_j2pRep5. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_j2pRep6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_j2pLay. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_j2pSh0. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_j2pSec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_j2pDep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_j2pFake.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).
Local Notation AMALLOC_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC.
Local Notation AFREE_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC.

                                                                                                               
                    
Definition A_J2P_U : list (list Z) :=
  ArmStmtSA.ATRACES_A
  ++ map (fun r => [AMALLOC_PC; r]) A_mainStmt.A_MN_MALLOC_RAS
  ++ map (fun r => [AFREE_PC; r]) A_mainStmt.A_MN_FREE_RAS
  ++ map (fun r => [AMALLOC_PC; r; A_mainStmt.A_MN_TR_RA]) SASpInv.SA_TR_MALLOC_RAS
  ++ map (fun r => [AMALLOC_PC; r]) SASpInv.SA_TR_MALLOC_RAS
  ++ [[AFREE_PC; SASpInv.SA_TR_FREE_RA; A_mainStmt.A_MN_TR_RA]; [AFREE_PC; SASpInv.SA_TR_FREE_RA];
      [AMALLOC_PC; A_mainStmt.A_DZ_MALLOC_RA]; [AMALLOC_PC]; [AFREE_PC];
      ArmStmtSA.sync_trace_prefix; ArmStmtSA.sync_trace_prefix ++ [A_mainStmt.A_MN_TR_RA]].

Lemma A_J2P_U_len : (length A_J2P_U <= 4096)%nat.
Proof. apply Nat.leb_le. vm_compute. reflexivity. Qed.
Lemma A_J2P_U_bud : 3 + ADepot.BUD A_J2P_U (fun _ => 0) 0 < 1048576.
Proof. apply Z.ltb_lt. vm_compute. reflexivity. Qed.
Lemma A_J2P_U_cnt : 1 + ADepot.CNT A_J2P_U (fun _ => 0) 0 < 65536.
Proof. apply Z.ltb_lt. vm_compute. reflexivity. Qed.

                                             
Definition RESV_of (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout) : list (Z * Z) :=
  [(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH);
   (4096 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_V L 221%nat, 4096 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_V L 221%nat + 137439023104);
   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_ptr_array L, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_ptr_array L + AsanCtrl.K_PTRARR_RESERVE);
   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_t L, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_t L + 4096); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_ctx L, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_ctx L + 65536);
   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_nodes L, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_nodes L + 1048576); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_store L, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_store L + 8388608);
   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + 11571200); (4096 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_V L 323%nat, 4096 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_V L 323%nat + 4096);
   (4096 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_V L 91%nat, 4096 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_V L 91%nat + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.St.AsanPlanCore.A_RESV91_LEN);
   (4096 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_V L 220%nat, 4096 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_V L 220%nat + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.St.AsanPlanCore.A_DEPOT_LEN);
   (4096 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_V L 258%nat, 4096 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_V L 258%nat + 4096);
   (4096 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_V L 503%nat, 4096 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_V L 503%nat + 4096);
   (4096 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_V L 584%nat, 4096 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_V L 584%nat + 4096)].

Lemma aresv_of : forall L RESV, incl (RESV_of L) RESV -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok L RESV.
Proof.
  intros L RESV HI.
  assert (P : forall lo hi, In (lo, hi) (RESV_of L) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.pcov RESV lo hi).
  { intros lo hi Hin x Hx. exists (lo, hi). split; [apply HI; exact Hin | exact Hx]. }
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok. repeat (match goal with |- _ /\ _ => split end).
                                                                                           
  8-15: apply P; unfold RESV_of; repeat (first [left; reflexivity | right]).
  1-7: apply P; unfold RESV_of; repeat (first [left; reflexivity | right]).
Qed.

                                                                                   
Lemma rng0 : forall (RNG : footprint) x, (forall b, 0 <= b < 2 ^ 64 -> RNG b 0%nat) -> 0 <= x < 2 ^ 64 -> rng RNG x 0.
Proof.
  intros RNG x H0 Hx. split; [lia|]. split; [lia|]. intros b j H1 H2.
  assert (j = 0%nat) by lia. subst j. apply H0. lia.
Qed.

 
Definition open_row_present (r : list Z) : bool :=
  match r with
  | pc :: caller :: tail =>
      if (pc =? AFREE_PC) && (caller =? SASpInv.SA_TR_FREE_RA) then
        if in_dec (list_eq_dec Z.eq_dec) (ArmStmtSA.open_trace_prefix ++ tail) A_J2P_U then true else false
      else true
  | _ => true
  end.
Lemma open_rows_checked : forallb open_row_present A_J2P_U = true.
Proof. vm_compute. reflexivity. Qed.

 
Definition sync_row_present (r : list Z) : bool :=
  match r with
  | pc :: caller :: tail =>
      if (pc =? AFREE_PC) && (caller =? SASpInv.SA_TR_FREE_RA) then
        if in_dec (list_eq_dec Z.eq_dec) (ArmStmtSA.sync_trace_prefix ++ tail) A_J2P_U then true else false
      else true
  | _ => true
  end.
Lemma sync_rows_checked : forallb sync_row_present A_J2P_U = true.
Proof. vm_compute. reflexivity. Qed.

Section JHEAP.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.
  Local Notation usp := (bv_unsigned (en_sp en)).
  Local Notation LL := (jL (bv_unsigned (en_sp en)) V A_J2P_U).

  Ltac jconj := repeat (match goal with |- _ /\ _ => split end).

  Lemma j_inU : forall t, In t A_J2P_U -> In t (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U LL).
  Proof. intros t H. exact H. Qed.

  Lemma j_open_rows : ArmStmtSA.open_trace_rows LL.
  Proof.
    intros tail recorded. pose proof (proj1 (forallb_forall _ _) open_rows_checked _ recorded) as has.
    change (open_row_present (AFREE_PC :: SASpInv.SA_TR_FREE_RA :: tail) = true) in has.
    unfold open_row_present in has. rewrite !Z.eqb_refl in has.
    destruct (in_dec (list_eq_dec Z.eq_dec) (ArmStmtSA.open_trace_prefix ++ tail) A_J2P_U);
      [assumption|discriminate].
  Qed.

  Lemma j_amp_traces : ArmStmtSA.atraces_okA LL.
  Proof.
    split.
    - apply Forall_forall. intros t Ht. apply j_inU. unfold A_J2P_U. apply in_or_app. left. exact Ht.
    - split; [|exact j_open_rows]. intros tail recorded. pose proof (proj1 (forallb_forall _ _) sync_rows_checked _ recorded) as has.
      change (sync_row_present (AFREE_PC :: SASpInv.SA_TR_FREE_RA :: tail) = true) in has.
      unfold sync_row_present in has. rewrite !Z.eqb_refl in has.
      destruct (in_dec (list_eq_dec Z.eq_dec) (ArmStmtSA.sync_trace_prefix ++ tail) A_J2P_U) as [included|absent];
        [exact included|discriminate].
  Qed.

  Lemma j_amp_mtr : forall r, In r A_mainStmt.A_MN_MALLOC_RAS -> In [AMALLOC_PC; r] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U LL).
  Proof.
    intros r Hr. apply j_inU. unfold A_J2P_U. apply in_or_app. right. apply in_or_app. left.
    apply (in_map (fun r => [AMALLOC_PC; r])). exact Hr.
  Qed.

  Lemma j_amp_ftr : forall r, In r A_mainStmt.A_MN_FREE_RAS -> In [AFREE_PC; r] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U LL).
  Proof.
    intros r Hr. apply j_inU. unfold A_J2P_U. do 2 (apply in_or_app; right). apply in_or_app. left.
    apply (in_map (fun r => [AFREE_PC; r])). exact Hr.
  Qed.

  Lemma j_amp_trm : forall r, In r SASpInv.SA_TR_MALLOC_RAS ->
    In (AMALLOC_PC :: r :: SASpInv.atr_unwSA LL (Z_to_bv 64 (usp - 128)) (Z_to_bv 64 A_mainStmt.A_MN_TR_RA)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U LL).
  Proof.
    intros r Hr. apply j_inU. unfold SASpInv.atr_unwSA. destruct (_ <? _).
    - replace (bv_unsigned (Z_to_bv 64 A_mainStmt.A_MN_TR_RA)) with A_mainStmt.A_MN_TR_RA by (vm_compute; reflexivity).
      unfold A_J2P_U. do 3 (apply in_or_app; right). apply in_or_app. left.
      apply (in_map (fun r => [AMALLOC_PC; r; A_mainStmt.A_MN_TR_RA])). exact Hr.
    - unfold A_J2P_U. do 4 (apply in_or_app; right). apply in_or_app. left.
      apply (in_map (fun r => [AMALLOC_PC; r])). exact Hr.
  Qed.

  Lemma j_amp_trf :
    In (AFREE_PC :: SASpInv.SA_TR_FREE_RA :: SASpInv.atr_unwSA LL (Z_to_bv 64 (usp - 128)) (Z_to_bv 64 A_mainStmt.A_MN_TR_RA))
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U LL).
  Proof.
    apply j_inU. unfold SASpInv.atr_unwSA. destruct (_ <? _).
    - replace (bv_unsigned (Z_to_bv 64 A_mainStmt.A_MN_TR_RA)) with A_mainStmt.A_MN_TR_RA by (vm_compute; reflexivity).
      unfold A_J2P_U. do 5 (apply in_or_app; right). cbn. tauto.
    - unfold A_J2P_U. do 5 (apply in_or_app; right). cbn. tauto.
  Qed.

  Lemma j_amp_zal : In [AMALLOC_PC; A_mainStmt.A_DZ_MALLOC_RA] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U LL) /\ In [AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U LL)
                    /\ In [AFREE_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U LL).
  Proof. jconj; apply j_inU; unfold A_J2P_U; do 5 (apply in_or_app; right); cbn; tauto. Qed.

  Lemma j_arelro : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ARep.arelro m.
  Proof.
    intros i Hi. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_HI in Hi.
    apply (j_img_none en inp w V m mo J OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_LO OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_HI ltac:(vm_compute; reflexivity)). rewrite wa_unsigned by lia.
                                                                                                                   
                                                         
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_HI in *. lia.
  Qed.

                                                               
  Lemma j_arng : forall RNG, (forall b, 0 <= b < 2 ^ 64 -> RNG b 0%nat) ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_t LL) 4096 -> rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_ctx LL) 65536 ->
    rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_nodes LL) 1048576 -> rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_store LL) 8388608 ->
    rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_space_beg LL + K_SPACE_SIZE) K_SPACE_EXTRA ->
    rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake LL) 11571200 -> rng RNG (shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake LL)) (shlen 11571200) ->
    rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ALayout.al_dtls LL) 4096 ->
    rng RNG (shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_space_beg LL) - 4096) (shlen K_SPACE_SIZE + 4096) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AHeapP.arng LL RNG (jst LL).
  Proof.
    intros RNG H0 R1 R2 R3 R4 R5 R6 R7 R8 R9 R10.
    pose proof (j_space_rng en inp w V m mo J A_J2P_U) as (S1 & S2).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AHeapP.arng. split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
    split; [exact R5|]. split; [exact R6|]. split; [exact R7|]. split; [exact R8|]. split; [exact R9|].
    split.
    { intros c Hc. cbv zeta. unfold get_cls, jst, ainit. cbn [a_cls]. rewrite lookup_empty.
      cbn [default aclass0 c_mapped_user c_mapped_free_array].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ARep.afreearr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ARep.aregion, K_REGION, K_FREEARR_OFF, shlen, K_NUM_CLASSES in *.
      change (Z.shiftr 0 3) with 0. change (2 ^ 32) with 4294967296. change (2 ^ 64) with 18446744073709551616 in H0.
      change (2 ^ 47) with 140737488355328 in S2.
      split; [|split; [|split]].
      - apply rng0; [exact H0|]. change (2 ^ 64) with 18446744073709551616. lia.
      - apply rng0; [exact H0|]. change (2 ^ 64) with 18446744073709551616.
        unfold shad, ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - apply rng0; [exact H0|]. change (2 ^ 64) with 18446744073709551616. lia.
      - apply rng0; [exact H0|]. change (2 ^ 64) with 18446744073709551616.
        unfold shad, ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    split.
    { unfold jst, ainit. cbn [a_nres]. apply rng0; [exact H0|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_ptr_array, jL. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_V]. unfold jV. cbn [Nat.eqb].
      pose proof (j_V _ _ _ _ _ _ J 226%nat) as B. change (2 ^ 64) with 18446744073709551616 in B |- *.
      jpvar V J 226%nat P. lia. }
    split; [constructor|].
    intros c Hc. eapply rng_sub; [exact R10| |].
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ARep.aregion, shad, ASHOFF, K_REGION, K_NUM_CLASSES in *. rewrite !Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. change (2 ^ 32) with 4294967296. Z.div_mod_to_equations. lia.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ARep.aregion, shad, ASHOFF, shlen, UWIN, K_REGION, K_SPACE_SIZE, K_NUM_CLASSES in *.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. change (2 ^ 32) with 4294967296.
      change (2 ^ 37) with 137438953472. Z.div_mod_to_equations. lia.
  Qed.

                                                                         
  Lemma j_arep : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ARep.AREP AInstance.AHI LL (jst LL) jX m.
  Proof.
    pose proof A_J2P_U_len as HU.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ARep.AREP. split; [eapply j_awf; eauto|]. split; [eapply j_arep_rt; eauto|].
    split; [eapply j_ainstance; eauto|]. split; [eapply j_athread; eauto|].
    split.
    { intros c Hc. split; [eapply j_aregion_cells; eauto|]. split; [eapply j_afreearray; eauto|].
      split; [eapply j_aslots; eauto | eapply j_aslot_shadow; eauto]. }
    split; [cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ARep.ah_quar AInstance.AHI]; eapply j_aquar; eauto|].
    split; [cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ARep.ah_sec AInstance.AHI]; eapply j_asec; eauto|].
    split; [cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ARep.ah_depot AInstance.AHI]; exact (j_adepot en inp w V m mo J HAT A_J2P_U HU A_J2P_U_bud A_J2P_U_cnt)|].
    split; [exact j_arelro|]. split; [eapply j_arep_rt2; eauto|].
    split; [intros c Hc; eapply j_ashadow_avail; eauto | eapply j_arep_rt3; eauto].
  Qed.

                                                                                
  Lemma j_aheap : forall RNG, (forall b, 0 <= b < 2 ^ 64 -> RNG b 0%nat) ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_t LL) 4096 -> rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_ctx LL) 65536 ->
    rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_nodes LL) 1048576 -> rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_store LL) 8388608 ->
    rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_space_beg LL + K_SPACE_SIZE) K_SPACE_EXTRA ->
    rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake LL) 11571200 -> rng RNG (shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake LL)) (shlen 11571200) ->
    rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ALayout.al_dtls LL) 4096 ->
    rng RNG (shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_space_beg LL) - 4096) (shlen K_SPACE_SIZE + 4096) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AHeapP.AHEAP_P AInstance.AHI LL RNG (jst LL) [] m.
  Proof.
    intros RNG H0 R1 R2 R3 R4 R5 R6 R7 R8 R9 R10. pose proof A_J2P_U_len as HU.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AHeapP.AHEAP_P. split; [exact (j_alayout_ok en inp w V m mo J HAT A_J2P_U HU)|].
    split; [exact (j_arng RNG H0 R1 R2 R3 R4 R5 R6 R7 R8 R9 R10)|].
    split; [exists jX; split; [exact j_arep | eapply j_ablocks; eauto]|].
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ARep.ah_fake AInstance.AHI]. exact (j_afake en inp w V m mo J HAT A_J2P_U HU).
  Qed.
End JHEAP.
