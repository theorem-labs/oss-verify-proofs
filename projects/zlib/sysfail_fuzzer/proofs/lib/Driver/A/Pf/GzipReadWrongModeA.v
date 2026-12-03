(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Walk FP RunConst ZBridge Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA RTlsA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA GzRepsCA GzStateA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA ArmGzLeafRetSA ArmReadKitSA ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Pf Require A_A04_cur.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrLeafPfA GzRdOpsKNrLeafPfA GzipGetcCallerA GzErrorCallA
  GzipReadSiteA SA_A37_proof SA_A39_walk SA_A39_model SA_A39_steps SA_A39_proof.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Module Site := GzipReadSiteA.
Module Walk := GzRdOpsNrLeafPfA.
Module Model := SA_A39_model.
Module Arm := SA_A39_proof.
Section Read.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition rejected_model (guard : Z -> gzst -> Prop) : Prop :=
  forall len g (d:DS) st, guard len g ->
    SA_A39_steps.rd39_mRD resv len g d st = Monad.mret ((-1,([]:list Z),g),d) st.

Definition serious (_ : Z) (g : gzst) : Prop :=
  GzReadM.gz_serious g=true /\ gz_again g=0 /\ gz_have g=0.

Local Lemma immediate_model :
  rejected_model (fun len g => gz_mode g<>GZ_READ \/ serious len g).
Proof.
  intros len g d st guard. unfold SA_A39_steps.rd39_mRD. rewrite ZliftSKitP.zliftS_gs0. unfold GzReadM.gzread_m.
  destruct (gz_mode g =? GZ_READ) eqn:mode.
  1: (apply Z.eqb_eq in mode;destruct guard as [wrong|(bad & idle & empty)];[contradiction|rewrite bad,idle,empty]).
  all: change (Monad.mret ((-1,([]:list Z),g),ZliftSKitP.zexit (ZHooksS.gs0 d) d) st=Monad.mret ((-1,([]:list Z),g),d) st);
    now rewrite ZliftSKitP.zexit_gs0.
Qed.

Lemma serious_model : rejected_model serious.
Proof. intros len g d st bad. apply immediate_model. now right. Qed.

Definition rejected_machine (guard : Z -> gzst -> Prop) : Prop :=
  forall (len : Z) (g : gzst) (m : mem) (L : N -> option (AsanCtrl.aptr*Z*Z)) (p : Z) (R : ExecF.footprint) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fr : bvmap 5 word) (fc : bv 32),
    guard len g -> 0<=len<=32768 -> 0<p<2^64 ->
    GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m L p g ->
    mem_inv psegsAS m -> stk psegsAS m lo (bv_unsigned sp) ->
    Walk.nrl_geoA 80 (bv_unsigned sp) lo -> Walk.nrl_fpA R 80 (bv_unsigned sp) ->
    p+248<=bv_unsigned sp-80 -> shbase_ok psegsAS m -> GzHandleSA.gz_blkA m p -> GzHandleSA.gz_fpA R p ->
    ExecF.evtF psegsAS R
      (GzRdOpsKNrLeafPfA.gzread_nr_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc
        (wz SA_A39_walk.SA39_SCIO) (wz len) a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 m lo)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) (wz SA_A39_walk.SA39_SCIO) (wz len) a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          fr (wz AddrAS.f_gzread) fc None m (seg_rom psegsAS)).

Theorem rejected_call guard : rejected_model guard -> rejected_machine guard -> Site.call resv guard.
Proof.
  intros model native.
  intros F FB R d0 s m0 m c0 sv idx e g p t0 t1 t2 a3 a4 a5 a6 a7 s6 s10 s11 t3 t4 t5 t6 fr fc
    (ok & sp & block & len & reserved) inv0 room gzip file bits (fp & mem & (lo & mid & frame) & fake) kept0 found kit pin frm
    src size cursor reject.
  set (d:=Model.rd39_d4 d0) in *. set (c:=Model.rd39_c3 c0 (to_bytes (d_prog d0))) in *.
  pose proof (Model.rd39_dinv d0 inv0 cursor) as inv. fold d in inv.
  pose proof src as (pos & slot & number & kind & payload & selected & ptr).
  assert (point:DslState.h_p (DslBytes.nthN idx (d_h d) DslState.h_empty)=Some (ZO_gz g)) by (rewrite selected;exact payload).
  destruct (GzipGetcCallerA.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & represented).
  destruct (GzErrorCallA.handle_cells F FB R d s m c idx g p block mem inv (proj1 pos) slot point ptr)
    as (_ & shadow & geom & gzfp & below & _ & _ & stack).
  pose proof opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mem0 & _).
  pose proof ok as (align & low & deep & high & ceil & _ & _ & atop & _).
  pose proof fp as (rstack & _ & image & _). pose proof (@ATOP_lo rc) as floor.
  assert (space:ac_lo F+4096<=ac_s1 F-80) by (unfold ARM_STACK_A,SA_DS_FRAME in *;lia).
  assert (lit:bv_unsigned (wz (ac_s1 F))=ac_s1 F) by (apply unsigned_lit;unfold ATOP_MIN in floor;unfold SA_DS_FRAME in sp;lia).
  assert (st:stk psegsAS m (ac_lo F) (ac_s1 F)) by (eapply ArmGzLeafRetSA.stk_subGL;[exact stack|unfold SA_DS_FRAME in sp;lia]).
  assert (geometry:Walk.nrl_geoA 80 (ac_s1 F) (ac_lo F)).
  { unfold Walk.nrl_geoA. unfold SA_DS_FRAME in sp. unfold HIGHMEM_LO,ATOP_MIN in *.
    assert (image_hi:AddrAS.img_hi < 17594333495296) by (vm_compute;congruence).
    Z.div_mod_to_equations;lia. }
  assert (footprint:Walk.nrl_fpA R 80 (ac_s1 F)).
  { split;[exact image|]. eapply ExecF.rng_sub';[exact rstack|unfold SA_DS_FRAME in sp;lia]. }
  eapply (SA_A37_proof.implMDA_run37 R _ (fun x:DS=>((-1,([]:list Z),g),x)));[intros;apply model;exact reject|].
  unfold arm_regsSA. eapply ExecF.evtF_cut.
  { eapply native with (g:=g) (lo:=ac_lo F);
      try solve [eassumption|exact (proj1 (proj1 represented))|rewrite lit;assumption|rewrite lit;lia]. }
  intros ms (b3 & b4 & mm & -> & changed & mem' & stack' & writes).
  rewrite lit in changed,stack'. replace (ret_pc (wz SA_A39_walk.SA39_RET_READ)) with (wz SA_A39_walk.SA39_RET_READ)
    by (apply bv_eq;vm_compute;reflexivity).
  assert (changes:munch [(ac_s1 F-80,ac_s1 F)] m mm).
  { intros x outside. apply changed. exact (proj1 outside). }
  destruct (ArmReadKitSA.arm_minv_stackSA lr hp AI ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame)
    ltac:(operation_frame) ltac:(operation_frame) F FB R d s m mm c lo mid sv 80 ok sp block len fp mem frame fake
    ltac:(lia) space changes writes mem' stack') as (memory & frame' & fake' & kept).
  assert (entry:{| DslState.h_kind:=K_GZ;DslState.h_p:=Some (ZO_gz g);DslState.h_n:=DslState.h_n e |}=e)
    by (destruct e;cbn in *;subst;reflexivity).
  assert (ident:Arm.hs39 idx (DslState.h_n e) g d=d).
  { unfold Arm.hs39. rewrite entry,<-selected,A_A04_cur.set_nthN_nthN_id4c by (rewrite (vw_h_len _ (di_wf _ inv));lia).
    destruct d;reflexivity. }
  apply ExecF.evtF_done. unfold Arm.rd_post39. cbn [fst snd]. rewrite ident.
  split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_refl|]. exists fc,mm,c. split.
  - unfold Arm.ret39,arm_regsSA. repeat eexists.
  - split;[exact frm|]. split;[lia|]. split;[exact (conj fp (conj memory (conj (ex_intro _ lo (ex_intro _ mid frame')) fake')))|].
    split;[eapply ASpPresSA.presFA_trans;eassumption|]. split.
    + split;[exact room|]. split;[exact gzip|]. split;[exact (ArmKitPA.mf_monoA 0 9 _ _ (Model.rd39_mf d0 cursor) ltac:(lia))|exact inv].
    + split;[unfold Arm.gzh39;rewrite entry;auto|intros impossible;lia].
Qed.
Theorem call : Site.call resv (fun _ g=>gz_mode g<>GZ_READ).
Proof.
  apply rejected_call.
  - intros len g d st wrong. apply immediate_model. now left.
  - intros len g m L p R lo ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      fr fc wrong width pos represented mem stack geo fp apart shadow block hfp.
    eapply (GzRdOpsKNrLeafPfA.gzread_nr_modeA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA) with (p:=p) (g:=g) (lo:=lo);
      first [eassumption|apply unsigned_lit;lia|left;exact apart|lia].
Qed.
End Read.
