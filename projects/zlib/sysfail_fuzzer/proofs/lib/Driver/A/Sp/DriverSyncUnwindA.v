(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Step SysStep ZBridge MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DispatchSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpKitBSA ASpKitFSA SA_fr_R.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Gap.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Definition prefix := [ABase.AFREE_PC; AddrAS.f_inflateSync + 0x5dc; AddrAS.f_dsl_step + 0x2074].
Definition at_call F m := exists tail,
  ABase.uchain m (ABase.al_top (ac_L F)) ABase.AFREE_PC (ac_s1 F) (ac_sp F) (ABase.UDEPTH - 1) tail
  /\ In (prefix ++ tail) (ABase.al_U (ac_L F)).

Lemma frame_word m base cs parent ret : rw_cells psegsAS m base (cs ++ [C8 parent; C8 ret]) ->
  let pos := base + Z.of_nat (cells_size cs) in
  bytes_at psegsAS m pos (le8 parent) /\ bytes_at psegsAS m (pos + 8) (le8 ret).
Proof.
  intros pair pos. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app in pair.
  destruct pair as [_ pair]. fold pos in pair.
  pose proof (ASpKitBSA.rw_cells_takeSA _ _ _ 1 pair) as first.
  pose proof (ASpKitBSA.rw_cells_skipSA _ _ _ 1 pair) as last.
  change (rw_cells psegsAS m pos [C8 parent]) in first.
  change (rw_cells psegsAS m (pos+8) [C8 ret]) in last.
  apply rw_cells_bytes_at in first,last. cbn [cells_bytes cbytes] in first,last.
  now rewrite app_nil_r in first,last.
Qed.

Definition outer F (parent : word) m := exists tail,
  ABase.uchain m (ABase.al_top (ac_L F)) ABase.AFREE_PC (ac_sp F) (bv_unsigned parent) 26 tail
  /\ In (prefix ++ SA_DRET :: tail) (ABase.al_U (ac_L F)).

Lemma outer_frame F parent m m' :
  outer F parent m ->
  (forall a, bv_unsigned parent - 16 <= a < ABase.al_top (ac_L F) -> m' (wa a) = m (wa a)) ->
  outer F parent m'.
Proof.
  intros (tail & chain & row) same. exists tail; split; [eapply ABase.uchain_frame; eassumption|exact row].
Qed.

Lemma dispatch_frame F FB lo mid parent s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m :
  ac_sp F = ac_s1 F + SA_DS_FRAME -> ac_sp F mod 32 = 0 ->
  ac_sp F + 16 < ABase.al_top (ac_L F) ->
  dframeA F FB lo mid (DispatchSA.dsl_savesA (wz SA_DRET) parent s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) m ->
  outer F parent m -> at_call F m.
Proof.
  intros frame aligned below saved (tail & chain & row).
  set (cs := [CB 88 lo; C8 (wz FB); C8 (wz FB); CB 16 mid; C8 s11; C8 s10; C8 s9; C8 s8;
    C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1]).
  change (rw_cells psegsAS m (ac_s1 F) (cs ++ [C8 parent; C8 (wz SA_DRET)])) in saved.
  destruct (frame_word _ _ _ _ _ saved) as [fp ra]. change (Z.of_nat (cells_size cs)) with 208 in *.
  change SA_DS_FRAME with 224 in frame. replace (ac_s1 F+208) with (ac_sp F-16) in fp by lia.
  replace (ac_s1 F+208+8) with (ac_sp F-8) in ra by lia.
  exists (SA_DRET::tail). split; [|exact row].
  replace (SA_DRET::tail) with ((if SA_DRET =? ABase.AFREE_PC then [] else [SA_DRET])++tail) by reflexivity.
  eapply ABase.uc_step with (fp:=bv_unsigned parent).
  - lia.
  - lia.
  - Z.div_mod_to_equations. lia.
  - change (0 < 27)%nat. lia.
  - rewrite Z_to_bv_bv_unsigned. exact fp.
  - exact ra.
  - split; [apply Z.leb_le|apply Z.ltb_lt]; reflexivity.
  - apply bv_unsigned_in_range.
  - exact chain.
Qed.

Section Caller.
Context {rc : runConstT}.
Lemma from_run_frame F SPE k slots sv m :
  sprivSA F SPE k slots sv m -> unw_okSA F SPE sv ->
  0 <= SPE < 2^64 -> SPE mod 16 = 0 -> ac_sp F < SPE ->
  In (prefix ++ SA_DRET :: atr_unwSA (ac_L F) (wz SPE) (sv1 sv)) (ABase.al_U (ac_L F)) ->
  outer F (wz SPE) m.
Proof.
  intros priv (user_pc & _ & different & stop & _) bounds align above row.
  exists (atr_unwSA (ac_L F) (wz SPE) (sv1 sv)). split; [|exact row].
  unfold atr_unwSA. rewrite (unsigned_lit SPE bounds).
  destruct (Z.ltb_spec (SPE+16) (ABase.al_top (ac_L F))) as [read|done].
  - set (cs := [C8 (sv27 sv); C8 (sv26 sv); C8 (sv25 sv); C8 (sv24 sv); C8 (sv23 sv); C8 (sv22 sv);
                C8 (sv21 sv); C8 (sv20 sv); C8 (sv19 sv); C8 (sv18 sv); C8 (sv9 sv)]).
    pose proof (SA_fr_R.sprivSA_savesSA _ _ _ _ _ _ priv) as saved.
    change (rw_cells psegsAS m (SPE-104) (cs ++ [C8 (sv8 sv); C8 (sv1 sv)])) in saved.
    destruct (frame_word _ _ _ _ _ saved) as [fp ra]. change (Z.of_nat (cells_size cs)) with 88 in *.
    replace (SPE-104+88) with (SPE-16) in fp by ring. replace (SPE-104+88+8) with (SPE-8) in ra by ring.
    replace [bv_unsigned (sv1 sv)] with ((if bv_unsigned (sv1 sv) =? ABase.AFREE_PC then [] else [bv_unsigned (sv1 sv)])++[])
      by (rewrite (proj2 (Z.eqb_neq _ _) different); reflexivity).
    eapply ABase.uc_step with (fp:=bv_unsigned (sv8 sv)); first [eassumption|rewrite Z_to_bv_bv_unsigned; assumption|
      apply bv_unsigned_in_range|solve [clear -align; Z.div_mod_to_equations; lia]|solve [clear -read; lia]|
      solve [split; [exact user_pc|apply bv_unsigned_in_range]]|discriminate|idtac].
    apply ABase.uc_stop. unfold atr_cstopSA in stop. rewrite (unsigned_lit SPE bounds) in stop. tauto.
  - apply ABase.uc_stop. lia.
Qed.
End Caller.

Definition before_dispatch F (parent : word) m :=
  0 <= ac_sp F /\ ac_sp F + 16 <= bv_unsigned parent /\ ac_sp F + 16 < ABase.al_top (ac_L F)
  /\ ABase.al_top (ac_L F) <= 2^47 /\ outer F parent m.

Lemma before_step {rc : runConstT} F K SPE k slots sv m :
  spctx_okSA F K SPE -> sprivSA F SPE k slots sv m -> unw_okSA F SPE sv ->
  before_dispatch F (wz SPE) m.
Proof.
  intros context priv unwind. pose proof context as (ok & _ & _ & base & align & limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & sp0 & _).
  pose proof ok as (_ & floor & room & cap & upper & _).
  pose proof (@ATOP_lo rc). pose proof (spctx_tr_stackSA F K SPE context) as enough.
  assert (large : 512 <= SPE) by (unfold TR_STACK_SA, SA_TR_FRAME, ARM_STACK_A in enough,room; lia).
  assert (space : ac_sp F + 512 <= SPE).
  { destruct (sa_tr_s1_cases SPE large align) as [[off|off] _]; rewrite <-base in off; lia. }
  all: assert (positive : 0 <= ac_sp F) by (unfold ARM_STACK_A in room; lia);
    pose proof (ASpKitFSA.al_top_speSA _ _ _ context) as top;
    assert (bounded : ABase.al_top (ac_L F) <= 2^47)
      by (unfold ABase.al_top,page_round_up_Z; rewrite <-sp0; unfold SA_START_OFF;
          rewrite page_size_4096; clear -upper limit; Z.div_mod_to_equations; lia);
    unfold before_dispatch; rewrite unsigned_lit by lia;
    split; [exact positive|]; split; [lia|]; split; [lia|]; split; [exact bounded|].
  all: apply from_run_frame with (k:=k) (slots:=slots) (sv:=sv); try assumption; try lia.
  all: pose proof unwind as (_ & _ & _ & _ & _ & free);
    destruct ok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & rows);
    apply (proj1 (proj2 rows)); exact free.
Qed.

 
Definition ready {rc : runConstT} AI F FB sv m := forall m',
  presFA AI (arm_ctxA F FB) (winArmSA F FB) m m' ->
  (exists lo mid, dframeA F FB lo mid sv m') -> at_call F m'.

Lemma arm_ready {rc : runConstT} AI F FB m m' parent s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo mid :
  before_dispatch F parent m -> actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
  presFA AI F (fun _ => False) m m' -> ABase.ablk FB (FB + AFake_iface.fk_fsize SA_DS_FKC) ->
  dframeA F FB lo mid (DispatchSA.dsl_savesA (wz SA_DRET) parent s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) m' ->
  ready AI F FB (DispatchSA.dsl_savesA (wz SA_DRET) parent s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) m'.
Proof.
  intros (positive & space & top & bound & chain) ok offset before fb_region _ m2 following (lo2 & mid2 & saved).
  pose proof ok as (align & above & stk & _ & _ & _ & _ & _ & _ & all_fake & frame & _).
  destruct frame as (cl & listed & size).
  pose proof (ABase.ablk_lin _ _ (all_fake _ listed)) as (_ & _ & frame_limit & _).
  pose proof (ABase.ablk_lin _ _ fb_region) as (_ & _ & fb_limit & _).
  cbn [ABase.ab_addr ABase.ab_size] in frame_limit. change (AFake_iface.fk_fsize SA_DS_FKC) with 1024 in fb_limit.
  eapply dispatch_frame; [exact offset|exact align|exact top|exact saved|].
  eapply outer_frame; [exact chain|]. intros a interval.
  assert (ca : ac_sp F <= a < 2^47) by lia.
  assert (off : ~ winArmSA F FB a).
  { unfold winArmSA,winVA,V_A,SA_DS_LOC,SA_DS_FKN,ARM_STACK_A in *; lia. }
  rewrite (proj1 (following a ltac:(lia) (or_introl (conj ca off)))).
  apply (proj1 (before a ltac:(lia) ltac:(left; tauto))).
Qed.
