(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ShzArithA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A28_probe.
Import ListNotations.
Open Scope Z_scope.
Local Notation D := TrampSysStmt2SAU.UNLINK_DEPTH_A.
Local Notation T := (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent).
Local Notation E := (TrampSysStmt.SYS_END AddrAUS.d_fabsent).
Local Notation sp F := (wa (ac_s1 F)).
Local Notation W1 F := [(bv_unsigned (sp F) - D, bv_unsigned (sp F)); (T,E); TrampSysStmt2SAU.stk_shadow_ivlA (sp F) D].
Local Notation W2 F := [(bv_unsigned (sp F) - 0, bv_unsigned (sp F)); (T,E)].
Local Definition footprint31 (s : Z) := [(s-D,s); (T,E); ((s-D)/8+SHB,(s-1)/8+SHB+1)].
Local Definition bounds31 {rc : runConstT} s := ATOP + 1024 <= s-D /\ s + SAU_DS_FRAME <= 2^47.

Local Lemma stack_bounds31 {rc : runConstT} F : actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> bounds31 (ac_s1 F).
Proof.
  intros (_ & A & B & C & H & _) EQ. unfold bounds31, ARM_STACK_A, SAU_DS_FRAME in *.
  change D with 4112. lia.
Qed.

Local Lemma join_writes31 {rc : runConstT} F m m1 m2 : bounds31 (ac_s1 F) ->
  munch (W1 F) m m1 -> munch (W2 F) m1 m2 -> munch (footprint31 (ac_s1 F)) m m2.
Proof.
  intros (B & H) U V. pose proof (@ATOP_lo rc). unfold SAU_DS_FRAME in H.
  assert (SP : bv_unsigned (sp F) = ac_s1 F) by (apply wa_unsigned; change D with 4112 in B; lia).
  unfold TrampSysStmt2SAU.stk_shadow_ivlA in U. rewrite !SP in U,V.
  rewrite shadow_of_div, nshz_val in U by (change D with 4112 in *; lia).
  replace (ac_s1 F - D + D - 1) with (ac_s1 F - 1) in U by lia.
  intros x O. cbn [footprint31 outside] in O. destruct O as (X & Y & Z & _).
  transitivity (m1 x); [apply V|apply U]; cbn [outside]; repeat split; try exact I; lia.
Qed.

Local Ltac zones31 s :=
  pose proof (@ATOP_lo _) ; pose proof (@ATOP_hi _);
  pose proof (div8_bounds (s-D)); pose proof (div8_bounds (s-1));
  unfold bounds31, SAU_DS_FRAME, SHB, ABase.ablk, ABase.KLS, ABase.AIMG_HI,
    TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *; change D with 4112 in *.

Local Lemma heap_apart31 {rc : runConstT} s l h : bounds31 s -> ABase.ablk l h -> l <= h ->
  disjoint_from (footprint31 s) l (h-l).
Proof.
  intros B K H. pose proof (ABase.ablk_lin l h K). cbn [footprint31 disjoint_from]. zones31 s. repeat split; try exact I; lia.
Qed.
Local Lemma heap_shadow_apart31 {rc : runConstT} s l h : bounds31 s -> ABase.ablk l h -> l < h ->
  disjoint_from (footprint31 s) (shadow_of l) (shadow_of (h-1)+1-shadow_of l).
Proof.
  intros B K H. pose proof (ABase.ablk_lin l h K). cbn [footprint31 disjoint_from]. rewrite !shadow_of_div.
  pose proof (div8_bounds l); pose proof (div8_bounds (h-1)). zones31 s. repeat split; try exact I; lia.
Qed.
Local Lemma heap_byte31 {rc : runConstT} s l h a : bounds31 s -> ABase.ablk l h -> l <= a < h ->
  outside (footprint31 s) a /\ outside (footprint31 s) (shadow_of a).
Proof.
  intros B K H. split.
  - eapply disjoint_outside; [apply (heap_apart31 s l h B K); lia|lia].
  - eapply disjoint_outside; [apply (heap_shadow_apart31 s l h B K); lia|].
    rewrite !shadow_of_div. pose proof (div8_bounds l); pose proof (div8_bounds a); pose proof (div8_bounds (h-1)); lia.
Qed.
Local Lemma real_apart31 {rc : runConstT} s : bounds31 s -> disjoint_from (footprint31 s) s 224.
Proof. intros B. cbn [footprint31 disjoint_from]. zones31 s. repeat split; try exact I; lia. Qed.
Local Lemma above_byte31 {rc : runConstT} s a : bounds31 s -> s + SAU_DS_FRAME <= a < 2^47 ->
  outside (footprint31 s) a /\ outside (footprint31 s) (shadow_of a).
Proof.
  intros B H. cbn [footprint31 outside]. rewrite shadow_of_div. pose proof (div8_bounds a).
  zones31 s. repeat split; try exact I; lia.
Qed.
Local Lemma image_byte31 {rc : runConstT} s a : bounds31 s -> a <= ABase.AIMG_HI -> ~(T <= a < E) -> outside (footprint31 s) a.
Proof. intros B H N. cbn [footprint31 outside]. zones31 s. repeat split; try exact I; lia. Qed.

Lemma unlink_frames31SA {rc : runConstT} librep hp AI F FB RNG d s m c LA LBL errv lo mid sv m1 m2 :
  actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> ABase.ablk FB (FB + AFake_iface.fk_fsize SAU_DS_FKC) ->
  MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv ->
  length sv = 13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
  munch (W1 F) m m1 -> munch (W2 F) m1 m2 -> wmono psegsAUS m m2 ->
  dframeA F FB lo mid sv m2 /\ dfkA FB m2 /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m2.
Proof.
  intros OK EQ FK MO L DF FF U V MON. pose proof (stack_bounds31 F OK EQ) as B.
  pose proof (join_writes31 F m m1 m2 B U V) as MU. change (AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in FK.
  split; [exact (dframeA_keepSA F FB lo mid sv m m2 _ L DF MU MON (real_apart31 _ B))|]. split.
  - eapply dfkA_keepSA; [exact FF|exact MU|exact MON| |].
    + replace 864 with ((FB+864)-FB) by lia. apply heap_apart31; [exact B|eapply ABase.ablk_sub; [exact FK|lia|lia]|lia].
    + pose proof (heap_shadow_apart31 _ FB (FB+1024) B FK ltac:(lia)) as DS.
      eapply A_hsiteSA.disjoint_from_subA; [exact DS|lia| |lia].
      rewrite !shadow_of_div. pose proof (div8_bounds FB); pose proof (div8_bounds (FB+1024-1)); lia.
  - intros a Ha C. split; [apply MU; rewrite wa_unsigned by lia|exact (MON _)].
    pose proof MO as (_ & _ & _ & _ & _ & HEAP & _).
    pose proof (actx_site_pushA F FB OK FK) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKALL & _).
    destruct C as [[R _]|[(b & Hb & R)|[(b & Hb & R & _)|[((iv & Hi & R) & N)|(p & [R|(b & Hb & R)] & _ & ->)]]]].
    + change (ac_sp F <= a < 2^47) in R. rewrite EQ in R. exact (proj1 (above_byte31 _ _ B R)).
    + assert (Hb' : In b (ac_lb (arm_ctxA F FB) ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (blkA_range AI _ _ _ (arm_ctxA F FB) LA LBL m b HEAP Hb') as (K & _).
      exact (proj1 (heap_byte31 _ _ _ _ B K R)).
    + exact (proj1 (heap_byte31 _ _ _ _ B (FKALL _ Hb) R)).
    + apply image_byte31; [exact B|pose proof (AMalloc_iface.AI_aci_img AI iv Hi); lia|].
      intro Tab. apply N. left. unfold A_DSLC_LO, A_DSLC_HI, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *; lia.
    + change (ac_sp F <= p < 2^47) in R. rewrite EQ in R. exact (proj2 (above_byte31 _ _ B R)).
    + exact (proj2 (heap_byte31 _ _ _ _ B (FKALL _ Hb) R)).
Qed.

Local Notation blockbyte bs a := (exists b, In b bs /\ ab3_addr b <= a < ab3_addr b + ab3_size b).
Lemma unlink_lib_keeps31SA {rc : runConstT} librep hp AI F FB RNG d s m c LA LBL errv m1 m2 :
  actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv ->
  munch (W1 F) m m1 -> munch (W2 F) m1 m2 -> wmono psegsAUS m m2 ->
  LibRepA.keepsA m m2 (fun a => blockbyte LBL a \/ blockbyte (lib_arenaA LA) a \/
    (LibRepA.statics_rngA a \/ LibRepA.ihdr_rangeA a) \/
    (exists p, (blockbyte LBL p \/ blockbyte (lib_arenaA LA) p) /\ a = shadow_of p)).
Proof.
  intros OK EQ MO U V MON. pose proof (stack_bounds31 F OK EQ) as B.
  pose proof (join_writes31 F m m1 m2 B U V) as MU. pose proof MO as (_ & _ & _ & _ & _ & HEAP & _).
  assert (BOUT : forall a, blockbyte LBL a \/ blockbyte (lib_arenaA LA) a ->
    outside (footprint31 (ac_s1 F)) a /\ outside (footprint31 (ac_s1 F)) (shadow_of a)).
  { intros a H.
    assert (Full : exists b, In b (ac_lb (arm_ctxA F FB) ++ LA ++ LBL) /\ ab3_addr b <= a < ab3_addr b + ab3_size b).
    { destruct H as [(b & Hb & R)|(b & Hb & R)]; exists b; split; try exact R;
        apply in_or_app; right; apply in_or_app.
      - right. exact Hb.
      - left. apply In_lib_arenaA. exact Hb. }
    destruct Full as (b & Hb & R).
    exact (heap_byte31 _ _ _ _ B (proj1 (blkA_range AI _ _ _ (arm_ctxA F FB) LA LBL m b HEAP Hb)) R). }
  intros a Ha H. split; [apply MU; rewrite wa_unsigned by lia|exact (MON _)].
  destruct H as [H|[H|[S|(p & P & ->)]]].
  - exact (proj1 (BOUT _ (or_introl H))).
  - exact (proj1 (BOUT _ (or_intror H))).
  - apply image_byte31; [exact B| |exact (proj1 (sysw_apart_statics28A a S))].
    unfold LibRepA.statics_rngA, LibRepA.ihdr_rangeA in S. unfold ABase.AIMG_HI. lia.
  - exact (proj2 (BOUT _ P)).
Qed.
