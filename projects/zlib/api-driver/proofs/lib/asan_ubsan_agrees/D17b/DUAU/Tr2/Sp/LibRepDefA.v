(*                      (                        ;                       one home,    ;            's YES          ): a small
   shared AU kit, PROVED, no hypothesis, generic over LibRepA's four srep variables (as LibRepAP). Tree path
   D17b/DUAU/Tr2/Sp/LibRepDefA.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepDefA.
   WHY: after a Z_OK deflateReset (sites/au/deflateReset_siteO_r2: MemInvAc at the slot re-filed with the OLD n) an inlined
   arm calls dsl_hset(V, K_DEF, s, s, n & ~DEF_USED), and sites/au/hset_siteA_r2 takes deflate_push_siteA_r2.MemInvAcR at the
   slot with the NEW n. LibRepA.librepA reads a K_DEF slot's n only through zt_slot_okA (DU.ZtInvU.def_hdr_ok t n ds), which
   the cleared DEF_USED bit keeps when the stream is at INIT or GZIP (after a Z_OK reset: DU/Sp/A_deffU.reset_m_init).
   USERS: the AU arms 8 (def_header: au8_rs -> dsl_hset), 9 (def_prime) and 13 (def_reset).
   - [lr_def_hn_clearA]: the AU twin of DU                                                 (the plain-root statement
     DP/Tr2/Sites/LibRepDef_r2.LR_DEF_HN_CLEAR_stmt, at librepA): LibRepAP.LU_SAME_A_ok at the same memory and word, the
     slot's table agreement by A_refileA.zt_slot_ok_refileA with A_deffU.dho_set_n / wb_clear_used;
   - [minvc_hn_clearA]: MemInvAc at d -> deflate_push_siteA_r2.MemInvAcR at d' (the slot's n cleared), d' the D-state
     hset_siteA_r2 is given (sd_h d (set_nthN slot (d_h d) e')). Nothing about the arm's registers. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DState ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require LibRepDef_r2_proof.   (* set_nth_nth_same, full name *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP A_refileA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require deflate_push_siteA_r2.   (* MemInvAcR *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Module LRA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.
Module DST := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.

(** the slot's entry with DEF_USED cleared in its n (dsl.c's [hn & ~(size_t)DEF_USED]) *)
Definition def_e_clearA (z : zstrm) (ds : deflate_state) (n : Z) : handle zobj :=
  {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := Z.land n (Z.lnot DEF_USED) |}.

Section LibRepDefA.
  Context {rc : runConstT}.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  #[local] Abbreviation LIB := (LRA.librepA srep_defA srep_infA trepA tfpA).

  (** LR_DEF_HN_CLEAR at librepA: clearing DEF_USED in a K_DEF slot's n is invisible to the representation when the stream
      is at INIT or GZIP (DU Tr2/Sites/LibRepDef_r2_proof.LR_DEF_HN_CLEAR_ok, over LibRepA) *)
  Theorem lr_def_hn_clearA : LRA.rep_lawsA srep_defA srep_infA trepA tfpA ->
    forall (m : mem) (d : DS) ps LA LBL (slot : N) z ds n,
      LIB m d ps LA LBL -> (slot < 16)%N ->
      nthN slot (DST.d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} -> 0 <= n < 2^64 ->
      (ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE) ->
      LIB m (DST.sd_h d (set_nthN slot (DST.d_h d) (def_e_clearA z ds n))) ps LA LBL.
  Proof.
    intros RL m d ps LA LBL slot z ds n [HA LX] SLT NTH NR ST. exists HA.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof NTH as NTHn. rewrite nthN_nth in NTHn.
    pose proof LX as (STC & (TR & SR) & LBLR & PERM & STA & L4 & H16 & PS16 & WA & ZI & BTA).
    set (e' := def_e_clearA z ds n).
    set (i := N.to_nat slot) in *.
    assert (HIN : In (nth i (DST.d_h d) h_empty) (DST.d_h d)) by (apply nth_In; lia).
    rewrite set_nthN_set_nth. fold i.
    rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepDef_r2_proof.set_nth_nth_same ps i 0) by lia.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LU_SAME_A_ok srep_defA srep_infA trepA tfpA RL
             m m d ps LA LBL HA i e' (nth i ps 0) LX SLT').
    - (* the slot's blocks *) rewrite NTHn. apply Permutation_refl.
    - (* the memory is the same *) intros a _ _. split; [reflexivity| exact (fun H => H)].
    - (* the slot's representation: the same payload at the same word *)
      pose proof (SR i SLT') as SRi. rewrite NTHn in SRi. unfold LRA.slot_repA in SRi |- *.
      subst e'. unfold def_e_clearA. cbn [h_kind h_p h_n] in SRi |- *. exact SRi.
    - (* the stream apart from the tables' footprint *)
      intros _ a FS TF. apply (STA i a SLT'); [rewrite NTHn; reflexivity| exact FS| exact TF].
    - (* the word differs from every other occupied slot's *)
      intros _ j Hj Nij Pj. intros E. apply (WA j i Hj SLT' Nij Pj); [rewrite NTHn; discriminate| exact E].
    - (* the table agreement at the cleared n *)
      subst e'. unfold def_e_clearA.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileA.zt_slot_ok_refileA d (nth i (DST.d_h d) h_empty) z ds z ds
               (Z.land n (Z.lnot DEF_USED)) ZI HIN); [rewrite NTHn; reflexivity| reflexivity|].
      rewrite NTHn. cbn [h_n]. intros D.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.A_deffU.dho_set_n _ n _ ds D);
        [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.A_deffU.wb_clear_used| exact ST].
    - (* a stream: no byte payload *) subst e'. unfold def_e_clearA, LRA.bytes_tfp_newA. cbn [h_p]. exact I.
  Qed.

  (** the step sites/au/hset_siteA_r2 is given after a Z_OK deflateReset: MemInvAc at d -> MemInvAcR at the slot with n
      cleared (every other conjunct at d) *)
  Theorem minvc_hn_clearA : LRA.rep_lawsA srep_defA srep_infA trepA tfpA ->
    forall (hp : option zobj -> Z -> Prop) (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface)
           (glob_shzA : mem -> Prop) (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS)
           (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (m : mem)
           (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (slot : N) z ds n,
      MemInvAc LIB hp AI glob_shzA F RNG d s m c -> (slot < 16)%N ->
      nthN slot (DST.d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} -> 0 <= n < 2^64 ->
      (ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflate_push_siteA_r2.MemInvAcR LIB hp AI glob_shzA
        (DST.sd_h d (set_nthN slot (DST.d_h d) (def_e_clearA z ds n))) F RNG d s m c.
  Proof.
    intros RL hp AI glob_shzA F RNG d s m c slot z ds n (LA & LBL & errv & H) SLT NTH NR ST.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflate_push_siteA_r2.MemInvAcR, MemInvAc.
    exists LA, LBL, errv.
    destruct H as (V & REL & WF & CH & SCR & HP & LR & REST).
    split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact CH|]. split; [exact SCR|]. split; [exact HP|].
    split; [exact (lr_def_hn_clearA RL m d (pws c) LA LBL slot z ds n LR SLT NTH NR ST)| exact REST].
  Qed.
End LibRepDefA.
