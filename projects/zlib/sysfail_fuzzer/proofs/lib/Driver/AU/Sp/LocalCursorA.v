(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA SAUSpFrame StackA StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import OpenFrameAU ShzArithA ArmReadLemA A_minvA ASpKitSAU ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU A_sitesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Section Frame.
Context {rc : runConstT}.
Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
Variable hp : option zobj -> Z -> Prop.
Variable AI : AMalloc_iface.AMallocIface.
Definition writes F depth := [(V_A F + 16,V_A F + 24);(ac_s1 F-depth,ac_s1 F)].
Hypothesis LR_FRAME05 : forall m m' d ps LA LBL, librep m d ps LA LBL ->
  (forall a, 0 <= a < 2^64 ->
     ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
      \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
      \/ A_DSLC_LO <= a < A_DSLC_HI
      \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)
                      \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b))
                     /\ a = shadow_of a')) ->
     m' (Mem.wa a) = m (Mem.wa a) /\
     (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)) ->
  arena_blocks_ofA d LA -> librep m' d ps LA LBL.
Hypothesis LR_VM05 : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
  d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
Hypothesis GS_FRAME05 : forall m m', glob_shzSAU m ->
  (forall a, ABase.in_ranges (AMalloc_iface.aci AI) a ->
    m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a)) /\
    (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)) -> glob_shzSAU m'.
Hypothesis ACI_FILE05 : exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
Hypothesis ACI_BUF05 : exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

Definition operand_writes_to F depth ceiling := [(V_A F,V_A F+SAU_V_SIZE);(ac_s1 F-depth,ceiling)].

Lemma operand_region F FB RNG d d' s m m' c c' depth ceiling LA LBL errv :
  actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> ABase.ablk FB (FB+1024) ->
  MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv ->
  0 <= depth <= 32768 -> ac_s1 F <= ceiling <= ac_sp F -> VAT psegsAUS m' (V_A F) c' ->
  vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
  mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
  d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
  d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
  d_steps d' = d_steps d ->
  munch (operand_writes_to F depth ceiling) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
  MemInvAo librep hp AI (arm_ctxA F FB) RNG d' s m' c' LA LBL errv /\
  disjoint_from (operand_writes_to F depth ceiling) FB 864 /\ disjoint_from (operand_writes_to F depth ceiling) (shadow_of FB) 108 /\
  presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m'.
Proof.
  intros AOK SP FBK MO depth_ok ceil_ok VAT' REL' WF' car handles arena dh dt blocks prog cfg sched alloc steps MU WM MI'.
  pose proof (proj1 (arm_site_ofSA F FB AOK FBK)) as SITE.
  pose proof MO as (V & REL & WF & _ & SCR & HP & _ & _ & SO & _ & _ & _ & _ & _ & _ & _ & _ & ST & _ & _ & SZ & _).
  pose proof AOK as (_ & LO & LS & SPAB & AB47 & _ & _ & _ & _ & _ & _ & _ & _ & _ & RV & IMG & _).
  pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
  unfold ARM_STACK_A in LS. unfold SAU_DS_FRAME in SP.
  assert (VT : V_A F + SAU_V_SIZE <= ATOP).
  { change (V_A (arm_ctxA F FB) + SAU_V_SIZE <= ATOP). eapply A_sitesA.zV_top; [exact SITE|exact HP]. }
  assert (WA : warmA (arm_ctxA F FB) (operand_writes_to F depth ceiling) []).
  { apply warmA_cons_V; [apply Z.le_refl|apply Z.le_refl|].
    apply warmA_cons_stk; [change (ac_lo F + 4096 <= ac_s1 F - depth); lia|change (ceiling <= ac_sp F); lia|apply warmA_nil]. }
  assert (HA : win_amem (operand_writes_to F depth ceiling)).
  { eapply (win_vs_amem F (ac_s1 F-depth)); [|exact RV|unfold HIGHMEM_LO; lia|lia].
    constructor; [left; cbn [fst snd]; unfold SAU_V_SIZE; lia|]. constructor; [right; cbn [fst snd]; lia|constructor]. }
  assert (SI : scr_ivsA LA []) by (intros iv []).
  assert (DJ : forall A n, A + n <= ac_lo F -> (A + n <= V_A F \/ V_A F + SAU_V_SIZE <= A) -> disjoint_from (operand_writes_to F depth ceiling) A n).
  { intros A n H1 H2. cbn [operand_writes_to disjoint_from]. unfold SAU_V_SIZE in *. repeat split; lia. }
  assert (DJI : forall A n, A + n <= AddrAUS.img_hi -> disjoint_from (operand_writes_to F depth ceiling) A n).
  { intros. apply DJ; [lia|left; lia]. }
  destruct (arm_fb_apartSA librep hp AI F FB RNG d s m c LA LBL errv AOK MO) as (_ & FBA).
  assert (FBtop : 0 <= FB /\ FB + 1024 <= ATOP).
  { change (ABase.ablk FB (FB+1024)) in FBK. unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in FBK. lia. }
  assert (FAKE : disjoint_from (operand_writes_to F depth ceiling) FB 864) by (apply DJ; [lia|lia]).
  assert (FSH : disjoint_from (operand_writes_to F depth ceiling) (shadow_of FB) 108).
  { apply disjoint_from_band; [exact HA| |]; rewrite shadow_of_div; unfold SHB,HIGHMEM_LO; Z.div_mod_to_equations; lia. }
  assert (ST' : stk psegsAUS m' (ac_lo F) (ac_sp F)) by (eapply A_dkitF.stk_wmonoA; [exact ST|lia|exact WM]).
  assert (SO' : stdout_file m' (psa_so s)) by (eapply ASpPresSAU.stdout_file_munchA; [exact SO|exact MU|apply DJI; lia|apply DJI; lia]).
  assert (SZ' : stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A).
  { unfold stk_shz0. eapply shz0_munch_band; [exact SZ|exact MU|exact HA| | |]; unfold ARM_STACK_A; lia. }
  assert (SCR' : scratch_okA m' d' LA).
  { eapply scratch_okA_munchD; [exact SCR|exact dt|exact MU|apply DJI; lia..|].
    intros b Hb. assert (IN : In b (ac_lb (arm_ctxA F FB) ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
    pose proof (V_apart_blk AI _ 0 RNG s LA LBL m HP SITE b IN) as D.
    pose proof (blkA_range AI _ RNG (psa_m s) (arm_ctxA F FB) LA LBL m b HP IN) as (_ & _ & T).
    apply DJ; [lia|exact D]. }
  assert (OUT : forall x, 0 <= x < ABase.AIMG_HI -> outside (operand_writes_to F depth ceiling) x).
  { intros x X. cbn [operand_writes_to outside]. unfold ABase.AIMG_HI in X. repeat split; lia. }
  assert (GZ : forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g).
  { clear - MO. unfold MemInvAo in MO. repeat match type of MO with _ /\ _ => destruct MO as [? MO] end. assumption. }
  pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SYS & SB & _).
  destruct (statics_keepSA m m' (operand_writes_to F depth ceiling) _ MU WM OUT SYS SB) as (SYS' & SB').
  split.
  - exact (minvo_close_armA librep hp AI LR_FRAME05 LR_VM05 GS_FRAME05 ACI_FILE05 ACI_BUF05 (arm_ctxA F FB) RNG d d' s s m m'
      (operand_writes_to F depth ceiling) [] c c' LA LBL errv MO SITE MU WM WA SI MI' ST' SO' eq_refl SZ' SCR' VAT' REL' WF'
      car handles arena dh dt blocks prog cfg sched alloc ltac:(rewrite dt;exact SYS') SB' ltac:(rewrite dh, steps;exact GZ)).
  - exact (conj FAKE (conj FSH (presF_armA AI (arm_ctxA F FB) RNG s LA LBL m m' _ _ HP SITE MU WM WA SI))).
Qed.

Lemma operand_open_to F FB RNG d d' s m m' c c' depth ceiling LA LBL errv :
  actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> ABase.ablk FB (FB+1024) ->
  MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv -> dfkA FB m ->
  0 <= depth <= 32768 -> ac_s1 F <= ceiling <= ac_sp F -> VAT psegsAUS m' (V_A F) c' ->
  vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
  mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
  d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
  d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
  d_steps d' = d_steps d ->
  munch (operand_writes_to F depth ceiling) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
  MemInvAo librep hp AI (arm_ctxA F FB) RNG d' s m' c' LA LBL errv /\
  dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.
Proof.
  intros ok top fake inv fk depth_ok bound vat rel wf ca ch da dh dt db dp dc ds dn nsteps mu wm mi.
  destruct (operand_region F FB RNG d d' s m m' c c' depth ceiling LA LBL errv
    ok top fake inv depth_ok bound vat rel wf ca ch da dh dt db dp dc ds dn nsteps mu wm mi)
    as (inv' & data & shadow & kept).
  split;[exact inv'|]. split;[exact (dfkA_keepSA FB m m' _ fk mu wm data shadow)|].
  eapply presFA_weakenSA;[|exact kept]. intros x inside;now right.
Qed.

Definition operand_writes F depth := [(V_A F,V_A F+SAU_V_SIZE);(ac_s1 F-depth,ac_s1 F)].

Lemma operand_state F FB RNG d d' s m m' c c' sv lo mid depth LA LBL errv :
  actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> ABase.ablk FB (FB+1024) -> length sv = 13%nat ->
  MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv -> dframeA F FB lo mid sv m ->
  0 <= depth <= 32768 -> VAT psegsAUS m' (V_A F) c' ->
  vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
  mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
  d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
  d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
  d_steps d' = d_steps d ->
  munch (operand_writes F depth) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
  MemInvAo librep hp AI (arm_ctxA F FB) RNG d' s m' c' LA LBL errv /\
  dframeA F FB lo mid sv m' /\
  disjoint_from (operand_writes F depth) FB 864 /\ disjoint_from (operand_writes F depth) (shadow_of FB) 108 /\
  presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m'.
Proof.
  intros ok top fake len inv frame depth_ok vat rel wf ca ch da dh dt db dp dc ds dn nsteps mu wm mi.
  destruct (operand_region F FB RNG d d' s m m' c c' depth (ac_s1 F) LA LBL errv
    ok top fake inv depth_ok ltac:(unfold SAU_DS_FRAME in top;lia) vat rel wf ca ch da dh dt db dp dc ds dn nsteps mu wm mi)
    as (inv' & data & shadow & kept).
  pose proof (proj1 (arm_site_ofSA F FB ok fake)) as site.
  pose proof inv as (_ & _ & _ & _ & _ & heap & _).
  pose proof (A_sitesA.zV_top AI (arm_ctxA F FB) RNG s LA LBL m site heap) as vm_top.
  change (V_A F+SAU_V_SIZE<=ATOP) in vm_top.
  pose proof ok as (_ & low & floor & stack & _).
  pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
  assert (real:disjoint_from (operand_writes F depth) (ac_s1 F) 224).
  { cbn [operand_writes disjoint_from]. unfold SAU_DS_FRAME,SAU_V_SIZE,ARM_STACK_A,ATOP_MIN in *. repeat split;lia. }
  exact (conj inv' (conj (dframeA_keepSA F FB lo mid sv m m' _ len frame mu wm real)
    (conj data (conj shadow kept)))).
Qed.

Lemma operand_open F FB RNG d d' s m m' c c' sv lo mid depth LA LBL errv :
  actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> ABase.ablk FB (FB+1024) -> length sv = 13%nat ->
  MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv -> dframeA F FB lo mid sv m -> dfkA FB m ->
  0 <= depth <= 32768 -> VAT psegsAUS m' (V_A F) c' ->
  vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
  mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
  d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
  d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
  d_steps d' = d_steps d ->
  munch (operand_writes F depth) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
  MemInvAo librep hp AI (arm_ctxA F FB) RNG d' s m' c' LA LBL errv /\
  dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.
Proof.
  intros ok top fake len opened frame fk span vat rel wf ca ch da dh dt db dp dc ds dn nsteps mu wm mi.
  destruct (operand_state F FB RNG d d' s m m' c c' sv lo mid depth LA LBL errv
    ok top fake len opened frame span vat rel wf ca ch da dh dt db dp dc ds dn nsteps mu wm mi)
    as (opened' & frame' & data & shadow & kept).
  split;[exact opened'|]. split;[exact frame'|]. split;[exact (dfkA_keepSA FB m m' _ fk mu wm data shadow)|].
  eapply presFA_weakenSA;[|exact kept]. intros x inside;now right.
Qed.

Lemma advance_open F FB RNG d s m m' c sv lo mid pc' depth LA LBL errv :
  actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> ABase.ablk FB (FB+1024) -> length sv = 13%nat ->
  MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv -> dframeA F FB lo mid sv m -> dfkA FB m ->
  0 <= depth <= 32768 -> d_pc d <= pc' <= d_fe d -> VAT psegsAUS m' (V_A F) (set_pc c pc') ->
  munch (writes F depth) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
  MemInvAo librep hp AI (arm_ctxA F FB) RNG (sd_pc d pc') s m' (set_pc c pc') LA LBL errv /\
  dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.
Proof.
  intros ctx sp fake len inv df fk dep pc cell mu wm mi.
  pose proof inv as (_ & rel & wf & _).
  eapply operand_open; [exact ctx|exact sp|exact fake|exact len|exact inv|exact df|exact fk|exact dep|exact cell| | |reflexivity ..| |exact wm|exact mi].
  - vm_rel_fromA rel.
  - destruct wf; constructor; dvcbnA; try assumption; lia.
  - eapply munch_weaken; [|exact mu]. intros x H. cbn [operand_writes writes outside] in *.
    unfold SAU_V_SIZE in H. intuition lia.
Qed.


Lemma advance F FB RNG d s m m' c sv lo mid pc' depth :
  actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> ABase.ablk FB (FB+1024) -> length sv = 13%nat ->
  MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
  0 <= depth <= 32768 -> d_pc d <= pc' <= d_fe d -> VAT psegsAUS m' (V_A F) (set_pc c pc') ->
  munch (writes F depth) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
  MemInvAc librep hp AI (arm_ctxA F FB) RNG (sd_pc d pc') s m' (set_pc c pc') /\
  dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.
Proof.
  intros ctx sp fake length closed frame fk dep pc cell writes_ok mono mi.
  apply MemInvAc_iff in closed as (LA & LBL & er & inv).
  destruct (advance_open F FB RNG d s m m' c sv lo mid pc' depth LA LBL er ctx sp fake length inv frame fk dep pc cell writes_ok mono mi)
    as (inv' & rest). split;[apply MemInvAc_iff;now exists LA,LBL,er|exact rest].
Qed.
End Frame.
