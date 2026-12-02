(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SnapshotContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From Stdlib Require List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SnapshotWalkAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.

From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA DslZlibDS ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslRunD DslPrimD DslMonad KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vop_libA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_ser_callS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_VNoteSite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SnapshotReport.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Definition target {rc : runConstT} resv := DslZlibDSA.zlib_targetSA resv (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io)
  (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)
  ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS.
Definition value := A_vop_libA.ser_valSA ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS.

Definition object i (d : DS) := nthN (Z.to_N i) (d_h d) h_empty.
Definition position i kd := s "snap slot="%string ++ udecN (Z.to_N i) ++ s " kind="%string ++ sdecZ kd.
Definition refused i kd := position i kd ++ s " ser=-"%string ++ [10].
Definition reported i kd n h tr := position i kd ++ s " ser="%string ++ udecN n ++ s "/"%string ++ hex16 h
    ++ (if tr : bool then s " trunc"%string else []) ++ [10].
Definition accepted (stream : list Z) := firstn (Z.to_nat 4194304) stream.
Definition truncated (stream : list Z) := negb (zlength stream <=? 4194304).
Definition bit (stream : list Z) := if zlength stream <=? 4194304 then 0 else 1.
Definition closed stream := SnapshotWalkAU.obj_closeA (fnv64 (accepted stream)) (bit stream).
Definition message i kd stream := reported i kd (N.of_nat (List.length (accepted stream))) (closed stream) (truncated stream).
Lemma slot {rc : runConstT} resv i (d : DS) st :
  let e := object i d in
  let note line := DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz line d st in
  DslRunD.snap_slotD psa_so set_so_psa (target resv) (Z.to_N i) d st =
  if h_kind e =? 0 then Monad.mret (tt,d) st
  else match value d (h_p e) (h_n e) with
       | None => note (refused i (h_kind e))
       | Some stream => note (message i (h_kind e) stream) end.
Proof.
  intros e note. unfold DslRunD.snap_slotD, DslPrimD.handle_at. rewrite A_vop_libA.bindD_pure_evalSA.
  cbn [fst snd]. fold (object i d). fold e. destruct (h_kind e =? 0); [reflexivity|].
  assert (BE : forall (A B : Type)
    (r : DslMonad.MD ModelA.PStateA AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj A)
    (k : A -> DslMonad.MD ModelA.PStateA AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj B)
    dn sn x, r dn sn = Monad.mret x sn -> DslMonad.bindD r k dn sn = k (fst x) (snd x) sn).
  { intros A B r k dn sn x E. unfold DslMonad.bindD, Monad.mbind. cbv beta. rewrite E. reflexivity. }
  assert (SER : forall k p n dn sn, DslRunD.dtD_serialize (target resv) k p n dn sn =
      Monad.mret (value dn p n,dn) sn).
  { intros k p n dn sn. unfold target. cbn [DslZlibDSA.zlib_targetSA DslZlibDS.zlib_targetS DslRunD.dtD_serialize].
    unfold DslZlibDS.z_serS, value, A_vop_libA.ser_valSA. destruct p as [[bs|bs|z ds|z ist|g|fd]|]; try reflexivity;
      unfold DslPrimD.tget; rewrite A_vop_libA.bindD_pure_evalSA; reflexivity. }
  rewrite (BE _ _ _ _ _ _ _ (SER _ _ _ _ _)). cbn [fst snd].
  destruct (value d (h_p e) (h_n e)) as [stream|].
  - destruct (SnapshotReport.close DslZlib.Lz stream eq_refl) as (NC & HC & TC).
    change (DslRunD.dtD_limits (target resv)) with DslZlib.Lz. cbn [Monad.mret] in *. unfold note, message, reported, position.
    rewrite NC, HC, TC. unfold closed, accepted, bit, truncated, SnapshotWalkAU.obj_closeA. repeat rewrite <- app_assoc.
    reflexivity.
  - unfold refused,position,note. repeat rewrite <- app_assoc. reflexivity.
Qed.

Lemma count (d : DS) c pay cfg :
  vm_rel HP pay cfg d c -> Z.of_N (DslRunD.count_live (d_h d)) = SnapshotWalkAU.liveA_count 0 (mv_h c).
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
  generalize (mv_h c), HS. clear HS. unfold DslRunD.count_live.
  induction (d_h d) as [|e hs IH]; intros [|[[kd p] n] mh] H; cbn [hs_rel] in H; try contradiction.
  - reflexivity.
  - destruct H as [[Ek _] HS]. subst kd. cbn [SnapshotWalkAU.liveA_count]. unfold SnapshotWalkAU.liveA_hit. cbn [Z.eqb orb andb].
    destruct (negb (h_kind e =? 0)) eqn:EB.
    + rewrite list_basics.list.filter_cons_True by (rewrite EB; exact I). cbn [lengthN]. rewrite N2Z.inj_succ, (IH mh HS). rewrite andb_true_r. lia.
    + rewrite list_basics.list.filter_cons_False by (rewrite EB; exact id). rewrite (IH mh HS). rewrite andb_true_r. lia.
Qed.
Lemma lookup {rc : runConstT} F RNG (d : DS) st m c i :
  MemInvAc LR HP AI F RNG d st m c -> 0 <= i < 16 ->
  exists p n, nth_error (mv_h c) (Z.to_nat i) = Some (h_kind (object i d),p,n) /\
    n = h_n (object i d) /\ 0 <= h_kind (object i d) <= 64.
Proof.
  intros MC IR. apply MemInvAc_iff in MC. destruct MC as (LA & LBL & er & MC).
  pose proof MC as (_ & REL & WF & _ & _ & _ & LIB & _).
  destruct (SAU_ser_callS_proof.slot_factsLSAU LR HP F d c m _ LA LBL i REL WF LIB IR) as (kd & p & n & E & -> & _ & _ & N & G).
  exists p,n; auto.
Qed.
Lemma note_invariants {rc : runConstT} F RNG K (d : DS) st m line :
  dconstSAU K d -> dinv d -> MemInvA LR HP AI F RNG (SAU_VNoteSite.vnote_dSAU false line d) st m ->
  dconstSAU K (SAU_VNoteSite.vnote_dSAU false line d) /\ dinv (SAU_VNoteSite.vnote_dSAU false line d) /\
  d_out_bytes (SAU_VNoteSite.vnote_dSAU false line d) = d_out_bytes d + zlength line.
Proof.
  intros DC DI (c & MC). apply MemInvAc_iff in MC. destruct MC as (LA & LBL & er & _ & _ & WF & _).
  destruct DI as [_ DL DA D0 DB ID]. unfold SAU_VNoteSite.vnote_dSAU in *.
  destruct (d_terse d); [|destruct (262144 <? d_out_written d + zlength line)].
  all: split; [exact DC|]; split; [constructor; assumption|reflexivity].
Qed.
