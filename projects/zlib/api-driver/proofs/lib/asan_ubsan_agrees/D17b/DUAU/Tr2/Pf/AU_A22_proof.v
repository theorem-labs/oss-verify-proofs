(* PROOF-ONLY EDITION: ONE new bullet at the inflateSync call, for EDITION 2 of the AU inflateSync site statement (its
   new premise `d_alloc_n d + 1 < 2^31`): lia over RM2 (arm_room's `d_alloc_n d + ARM_TICKS_MAX < 2^31`) and the
   mfa_alloc_n fields of want_inf's `mfA 1` and stage's `mfA 0`. No statement changed. *)
(*                                                                                                                             
                                                                                                                               
                                                                                                             
                                                                                                                        
                                                                                                                
                                                                             
                                                                                                                      
                                                                                                                              
                                                                                                                         
                                                                                                                      
                                                                                                                          
                                                          
                                                                                                                       
                                                                                                                        
                                                                                                                       
                                                                                                                             
                                                                                                                            
                                                                                                                         
                                                                                                                        
                                                                                                                
                                                                       *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateSync ZApiMisc.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure ASpPureL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA ShadowA StackA ShadowWrA ASpFrame LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require VmCells VmRepA DState ArmSpecA DslMonad DslRunD DslZlibD DslZlibDA ZArmsGen BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_ksiteS A_ksiteA AFpZoneA ShadowKitA A_hsiteA A_notemsgS MsgsTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Op22_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require want_inf_siteA_r2 stage_siteAo_r2 inflateSync_siteA_r2 note_siteA_r2 acct_tailK_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require acct_tailK_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A22.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_libF AU_A21_lib AU_A02_proof AU_A22_walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_cstrWA A_hnslotA A_zallocA A_refileIG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A26_frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ipushLA RelroCellsA A_wdsiteA A_hclearA ASpPres A_hsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require inflate_push_siteA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irStmt A_isyncStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A16_proof AU_A22_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKit25A ArmKitM2A LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.
Local Notation wz z := (Z_to_bv 64 z).

Lemma AU22_ENTRY_arm : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_walk.AU22_ENTRY = A_ARM_ENTRY 22.
Proof. vm_compute. reflexivity. Qed.
Lemma AU22_ACCT_generic : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_walk.AU22_ACCT
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_GENERIC.
Proof. vm_compute. reflexivity. Qed.

(*                                                                                                                      
                               *)
Lemma sci_slot22 {rc : runConstT} : forall F (m : word -> option byte), pslotsA F m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 440)
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE)].
Proof.
  intros F m (s & SC & R1 & R2 & R3 & R4).
  assert (E2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_sci s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE)
    by (unfold slots_ctxA in SC; cbv zeta in SC; tauto).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells in R4.
  cbn [map] in R4.
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_; _; _; _; _; _; _] _) R4) as [_ R4b].
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_] _) R4b) as [_ R4c].
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_] _) R4c) as [_ R4d].
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_] _) R4d) as [R440 _].
  rewrite E2 in R440.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in R440.
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in R440.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.rw_cells_eqaddrA; [exact R440| lia].
Qed.

(*                                                                                                                   *)
Lemma shb_slot22 {rc : runConstT} : forall F (m : word -> option byte), pslotsA F m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 392)
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)].
Proof.
  intros F m (s & SC & R1 & R2 & R3 & R4).
  assert (E : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_shoff s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
    by (unfold slots_ctxA in SC; cbv zeta in SC; tauto).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells in R4.
  cbn [map] in R4.
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_; _; _] _) R4) as [_ R4b].
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_] _) R4b) as [R392 _].
  rewrite E in R392. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in R392.
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in R392.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.rw_cells_eqaddrA; [exact R392| lia].
Qed.

(** the arm's op-word store into scratch run 3, [s1 + 360, s1 + 368), lies between slot runs 3 ([s1 + 240, s1 + 360)) and 4
    ([s1 + 368, s1 + 480)): pslotsA is kept *)
Lemma pslotsA_spill22 {rc : runConstT} : forall F (m m' : word -> option byte), ac_s1 F = ac_sp F -> pslotsA F m ->
  munch [(ac_sp F + 360, ac_sp F + 360 + 8)] m m' -> pslotsA F m'.
Proof.
  intros F m m' S1 (s & SC & R1 & R2 & R3 & R4) MU.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_runs_size s) as (Z1 & Z2 & Z3 & Z4).
  exists s. split; [exact SC|]. unfold slots_cellsA.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *.
  rewrite S1 in *.
  split; [|split; [|split]].
  - apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m m' _ _ R1 MU).
    intros x Hx. rewrite Z1 in Hx. cbn [outside]. split; [lia| exact I].
  - apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m m' _ _ R2 MU).
    intros x Hx. rewrite Z2 in Hx. cbn [outside]. split; [lia| exact I].
  - apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m m' _ _ R3 MU).
    intros x Hx. rewrite Z3 in Hx. cbn [outside]. split; [lia| exact I].
  - apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m m' _ _ R4 MU).
    intros x Hx. rewrite Z4 in Hx. cbn [outside]. split; [lia| exact I].
Qed.

(*                                                                                                                         *)
Lemma shz0_byte22 : forall (m : word -> option byte) P len o,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m P len -> P mod 8 = 0 -> 0 <= P -> P + len <= 2 ^ 60 ->
  0 <= o -> o mod 8 = 0 -> o + 8 <= len ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (P + o)) [Z_to_bv 8 0].
Proof.
  intros m P len o SZ P8 P0 PT O0 O8 OL.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m P len (P + o) 8 P0
                ltac:(lia) ltac:(lia) ltac:(lia) PT SZ) as S1.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 in S1.
  assert (N1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (P + o) 8 = 1%nat).
  { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    replace ((P + o + 8 - 1) / 8) with ((P + o) / 8) by (clear - P8 O8 P0 O0; Z.div_mod_to_equations; lia).
    replace ((P + o) / 8 - (P + o) / 8 + 1) with 1 by lia. reflexivity. }
  rewrite N1 in S1. exact S1.
Qed.

(*                                                                                                                  *)
Lemma dlen_slot22 {rc : runConstT} : forall F (m : word -> option byte), pslotsA F m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 368) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (ac_fr F + 160))].
Proof.
  intros F m (s & SC & R1 & R2 & R3 & R4).
  assert (E : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_dlen223 s = ac_fr F + 160)
    by (unfold slots_ctxA in SC; cbv zeta in SC; tauto).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells in R4.
  cbn [map] in R4.
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_] _) R4) as [R368 _].
  rewrite E in R368. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in R368. exact R368.
Qed.

(** a block-table update keeps an mf frame (ArmKitM2A.hstore_mf0's proof, for sd_blocks: mf reads neither d_h nor d_blocks) *)
Lemma mf_blocks22 : forall k (d0 d : DS) bl,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf k d0 d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 0 d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d bl).
Proof.
  intros k d0 d bl F. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pc _ _ _ F).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

(*                                                                                                                       
                                                                                                                          
                *)
Lemma bremsA_incl22 : forall Fr (bl : list (N * (aptrA * Z))), incl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bremsA Fr bl) bl.
Proof.
  induction Fr as [|b Fr IH]; intros bl; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bremsA]; [apply incl_refl|].
  eapply incl_tran; [apply IH|]. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bremA_remove. clear.
  induction bl as [|[b' pq] bl IH]; cbn; [apply incl_refl|].
  destruct (b' =? b)%N; [apply incl_tl, incl_refl|].
  intros x [<-|Hx]; [left; reflexivity| right; apply IH; exact Hx].
Qed.
Lemma ids_ok_bremsA22 : forall Fr (bl : list (N * (aptrA * Z))) n,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ids_ok bl n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ids_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bremsA Fr bl) n.
Proof.
  induction Fr as [|b Fr IH]; intros bl n [Fa Nd]; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bremsA]; [split; assumption|].
  apply IH. split.
  - apply Forall_forall. intros x Hx. rewrite Forall_forall in Fa. apply Fa.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bremA_remove in Hx. apply (bremsA_incl22 [b] bl).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bremsA].
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bremA_remove. exact Hx.
  - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.NoDup_bremA. exact Nd.
Qed.
Lemma dinv_blocks22 : forall (d : DS) bl, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ids_ok bl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d bl).
Proof. intros d bl [W L A H0 B I] IO. constructor; cbn; try assumption. destruct W; constructor; cbn; assumption. Qed.

(*                                                                             *)
Lemma regs_sp22 : forall F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6, ac_s1 F = ac_sp F ->
  mkR ra (wz (ac_sp F)) gp tp t0 t1 t2 s0 (wz (ac_sp F)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (ac_fr F + 160)) s6
      (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F))) (wz 1) s9 (wz (V_A F)) (wz (V_A F + 576)) t3 t4 t5 t6
  = arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6.
Proof. intros. unfold arm_regsA. rewrite H. reflexivity. Qed.

(*                                                                                                                            
                                                                                                                           
                                                                                                                           
                                                                 *)
Lemma strm_facts22 {rc : runConstT} : forall AI glob_shzA F RNG (d : DS) s m c LA LBL errv (slot : N) z ist hnv pv,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo LIBA HPA AI glob_shzA F RNG d s m c LA LBL errv ->
  (slot < 16)%N ->
  nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} ->
  nthN slot (pws c) 0 = pv ->
  (exists ni ai, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m pv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 ni]
                 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (pv + 8) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 ai])
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (pv + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (zs_total_in z))]
  /\ 0 <= zs_total_in z < 2^64
  /\ (exists ma, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.zmsg_infA (zs_msg z) ma
                 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (pv + 48) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz ma)])
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m pv 112
  /\ 0 < pv /\ pv mod 8 = 0 /\ pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_walk.strm_clr22 pv
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG pv 112
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of pv) 14
  /\ (exists no ao, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (pv + 24) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 no]
                    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (pv + 32) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 ao])
  /\ (exists ps As ns, In (ps, As, ns) (ac_lb F ++ LA ++ LBL)
                       /\ In (ps, As, ns) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA LA)
                       /\ pv = As + 16 /\ 16 + 112 <= ns
                       /\ As + ns <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP
                       /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= As
                           \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= As)).
Proof.
  intros AI glob_shzA F RNG d s m c LA LBL errv slot z ist hnv pv MO SLT NTH PWS.
  pose proof MO as (_ & _ & _ & _ & _ & HP & LR & _).
  destruct LR as (HA & LX). pose proof LX as (_ & (_ & SLOTS) & _).
  assert (SLTi : (N.to_nat slot < 16)%nat) by lia.
  assert (NTHi : nth (N.to_nat slot) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) h_empty
                 = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
    by (rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.nthN_nth; exact NTH).
  assert (PWi : nth (N.to_nat slot) (pws c) 0 = pv) by (rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.nthN_nth; exact PWS).
  pose proof (SLOTS (N.to_nat slot) SLTi) as SR. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.slot_repA in SR.
  rewrite NTHi, PWi in SR.
  cbn [h_kind h_p h_n OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.kind_ofA] in SR.
  destruct SR as (_ & _ & ILA & SRS).
  destruct ILA as ([[ps As] ns] & INs & EPV & SBSZ). unfold ab3_addr, ab3_size in EPV, SBSZ. cbn [fst snd] in EPV, SBSZ.
  assert (INL : In (ps, As, ns) (ac_lb F ++ LA ++ LBL))
    by (apply in_or_app; right; apply in_or_app; left; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIG.pay_arena_InA; exact INs).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA_hz,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA_x_hz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA_at_hz in SRS.
  destruct SRS as (st' & _ & S & W & h & ZS & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (SHZ & _ & _)).
  destruct ZS as (_ & _ & _ & _ & TIC & _ & _ & _ & (ma & ZM & MSG) & (ni & ai & no & ao & rs & NIC & AIC & NOC & AOC & _)
                  & TIR & _ & _ & _ & PV0 & PV8 & _).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m _ HP INL) as (BK & _ & BT).
  unfold ab3_addr, ab3_size in BK, BT. cbn [fst snd] in BK, BT.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m ps As ns pv 112 HP
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l _ _ _ _ INL) ltac:(lia) ltac:(lia) ltac:(lia))
    as (_ & _ & RQ & RQS).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
  pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
  pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_hi rc) as AH.
  rewrite Z.add_0_r in NIC.
  split; [exists ni, ai; split; [exact NIC| exact AIC]|].
  split; [exact TIC|]. split; [exact TIR|]. split; [exists ma; split; [exact ZM| exact MSG]|].
  split; [exact SHZ|]. split; [exact PV0|]. split; [exact PV8|].
  split; [lia|].
  split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_walk.strm_clr22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO; lia|].
  split; [exact RQ|].
  split.
  { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in RQS.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RQS| |];
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB;
      rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
  split; [exists no, ao; split; [exact NOC| exact AOC]|].
  exists ps, As, ns. split; [exact INL|]. split; [exact INs|]. split; [lia|]. split; [lia|]. split; [lia|].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO. lia.
Qed.

Section Arm22AI.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  Hypothesis Z22 : zstepD 22%N = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops.Op22_r2.op_inf_sync_r2
                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD
                                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa.
  Hypothesis want_inf_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.want_inf_siteA_r2_stmt RESV LIBA HPA AI glob_shzA.
  Hypothesis STAGE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.stage_siteAo_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis ISYNC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateSync_siteA_r2.inflateSync_siteA_r2_stmt RESV LIBA HPA AI glob_shzA.
  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis NMSG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.note_msg_siteAo_stmt LIBA HPA AI glob_shzA.
  Hypothesis MSGB_A : forall m msg p, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m -> 10 <= msg <= 27 ->
    In p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.MsgA.msgA_addrs msg) ->
    0 < p /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz psegs m p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg msg) + 1) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg msg) + 1) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.msg_strA m p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg msg)).
  Hypothesis MSGS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.MsgsTopA.msgs_lawA glob_shzA.
  Hypothesis acct_post_generic_r2A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_generic_r2A_stmt LIBA HPA AI glob_shzA.
  Hypothesis LRF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA LIBA.
  Hypothesis LRV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA LIBA.
  Hypothesis GSF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis ACIF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_file_factA AI.
  Hypothesis ACIB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_buf_factA AI.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.

  Theorem sync_A_r2 : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIBA HPA AI glob_shzA 22%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK S1SP S1TOP FP [c MIc] PSL PSC DI ROOM RESVOK NOK NLE NSK NB0 -> -> -> -> FRM.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG d s m c) MIc)
      as (LA & LBL & errv & MO).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind RNG _ _ s
              (fun p s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG'
                 (fun ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                    /\ arm_postA LIBA HPA AI glob_shzA F 22 d m (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0
                         (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 22) (fst p) (snd p)) s' RNG' ms'') ms')).
    2: { intros p s' RNG' ms' H. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPureL.accountD_eqA.
         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify. cbv beta.
         apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret. exact H. }
    match goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step ?T 22%N d] =>
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step T 22%N d) with (zstepD 22%N d) end.
    rewrite Z22. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops.Op22_r2.op_inf_sync_r2.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC & SMF3 & UZ2 & UZ1 & RV & VIM & VAB & SMF0 & SMF23 & ATR).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    destruct ROOM as (RM & PROG0). pose proof RM as (RM1 & RM2 & RM3).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_sepA F AOK S1SP) as SEP.
    unfold V_A, A_V_OFF, A_V_SIZE in SEP.
    unfold arm_regsA. rewrite <- AU22_ENTRY_arm. rewrite S1SP.
    (* ==== +0x1fc4: want_inf(V, NULL) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.implMDA_walk.
      { intros P HPw. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_walk.au22A_s0. exact HPw. }
      eapply (want_inf_siteA_r2 F RNG d s m c LA LBL errv 0).
      - exact AOKs.
      - exact FP.
      - exact MO.
      - exact DI.
      - exact SMF0.
      - exact SMF3.
      - apply atraces_inA; [exact ATR| left; reflexivity].
      - exact PROG0.
      - exact RM.
      - exact RESVOK.
      - exact S1SP.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in *.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub _ _ (ac_sp F - ARM_STACK_A) ARM_STACK_A);
          [| | | | | exact SZ0]; unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.WI_STACK_A, KILL_STACK_A in *; lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw in *.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub _ _ (ac_sp F - ARM_STACK_A) ARM_STACK_A);
          [| | | | | exact SW]; unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.WI_STACK_A, KILL_STACK_A in *; lia.
      - left. reflexivity.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_walk.AU22_RET_WI. vm_compute. reflexivity.
      - exact FRM. }
    cbv beta. intros [w d1] s1 RNG1 ms1 [FPK1 PO1].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.wiA_postA in PO1. cbv beta iota in PO1.
    destruct PO1 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR1 & fc1 & m1 & c1 & pv
                     & -> & FRM1 & MC1 & PR1 & DI1 & MF1 & BW1 & HNC1 & WRES).
    cbn [fst snd].
    (* ==== t <- tget ==== *)
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG1 _ (fun d0 => (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d0, d0)));
      [intros s0'; reflexivity|].
    cbn [fst snd].
    (* ---- the facts at m1, both branches ---- *)
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_hi rc) as AH.
    unfold ARM_STACK_A in ALS.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & TOP47 & _).
    (*       the frame side facts once, in a small context (as AU_A20's NWs / NWf / TOP) *)
    assert (TOP536 : ac_s1 F + 536 <= 2^47) by (clear - S1TOP TOP47; lia).
    assert (NWs : forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a)
      by (intros a Ha Hw; unfold winVA, V_A, A_V_OFF, A_V_SIZE in Hw; lia).
    assert (NWf : forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ winVA F a)
      by (intros a Ha Hw; unfold winVA, V_A, A_V_OFF in Hw; clear - Ha Hw; lia).
    assert (FP1 : fpA F RNG1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIBA HPA glob_shzA F RNG RNG1 RNG1 d1 s1 m1 c1 AOKs MC1 FPK1 FP).
    assert (PR1V : presFA AI F (winVA F) m m1).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F); [| exact PR1].
      intros x [X|[X _]]; [exact X| exfalso; apply X; reflexivity]. }
    assert (PSL1 : pslotsA F m1).
    { exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) m m1 S1SP TOP536 NWs PR1V PSL). }
    assert (PSC1 : pscratchA F m1).
    { exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pscratchA_presFA AI F (winVA F) m m1 AOK S1SP TOP536 NWs NWf PR1V PSC). }
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG1 d1 s1 m1 c1) MC1)
      as (LA1 & LBL1 & errv1 & MO1).
    pose proof MO1 as (V1 & REL1 & WF1 & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1 & SPC1 & MI1
                       & STK1 & AUX1 & RTC1 & SZ01 & SW1 & SHZV1 & GLOB1 & VH1 & PEN1).
    pose proof SCR1 as (T11 & T21 & T31 & T41 & LA01 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA1
                        & C11 & C21 & C31 & C41 & J11 & J21 & J31).
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA1 ++ LBL1)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA1; apply in_or_app; right; right; right; right; left; reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA1 LBL1 m1 _ HP1 IN1L) as (BK1 & _ & BT1).
    unfold ab3_addr, ab3_size in BK1, BT1. cbn [fst snd] in BK1, BT1.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK1.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.sc_bases as (SCB1 & _ & _ & _).
    pose proof (sci_slot22 F m1 PSL1) as S440. rewrite S1SP in S440.
    assert (SCI1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE + 1192)
                     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A1 + 16))]) by (rewrite SCB1; exact C11).
    pose proof PSC1 as (_ & _ & (j360 & SC360) & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_cstrWA.rw_cells_CB8_C8A m1 _ j360 SC360) as S360.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3 in S360. rewrite S1SP in S360.
    pose proof FP1 as (FSTK1 & FSTKS1 & FIMG1 & FIMGS1 & FFK1 & FV1 & FVS1 & FFR1 & FFRS1).
    destruct w as [[[[slot hnv] z] ist]|].
    2: { (* ===== want_inf gave NULL: ret DSL_SKIP ; li s4,2 ; j +0x35f0, the generic fold with rc 2 ===== *)
      subst pv.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
      change DSL_SKIP with 2.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_walk.au22A_s1 FR1 fc1 (ac_sp F) (V_A F) _ RNG1 m1 0
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE (A1 + 16));
        [lia| lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE; lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE; lia| lia| lia
        | exact S440| exact SCI1| exact S360
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| lia| lia]
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| lia| lia]
        | rewrite SCB1; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG1| lia| lia]
        | exact MI1
        | intros _
        | intros PNZ; exfalso; apply PNZ; reflexivity
        | intros PNZ; exfalso; apply PNZ; reflexivity].
      rewrite AU22_ACCT_generic. erewrite regs_sp22 by exact S1SP.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono; [| intros ms'' H''; split; [exact FPK1| exact H'']].
      eapply (acct_post_generic_r2A LRF LRV GSF ACIF ACIB F RNG1 22%N d d1 m m1 s1 c1 2).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA.
      split; [exact AOK|]. split; [exact S1SP|]. split; [exact S1TOP|]. split; [exact FP1|].
      split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [lia|]. split; [cbn; lia|].
      split; [exact MC1|]. split; [exact PSL1|]. split; [exact PSC1|].
      split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F);
              [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.winVA_arm F)| exact PR1V]|].
      split; [exact DI1|]. split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.arm_frame_mfA1 d d1 MF1)| exact FRM1]. }
    (* ===== a stream ===== *)
    destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
    rewrite T11. cbn [negb].
    assert (PRG1 : 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d1))
      by (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_prog _ _ _ MF1); exact PROG0).
    (* ---- +0x1fd0: the NULL tests, op word to slot S1 + 360 (scratch run 3), stage_bytes(V, sc_in, 8192, K_ZBUF) ---- *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_walk.au22A_s1 FR1 fc1 (ac_sp F) (V_A F) _ RNG1 m1 pv
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE (A1 + 16));
      [lia| lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE; lia
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE; lia| lia| lia
      | exact S440| exact SCI1| exact S360
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| lia| lia]
      | rewrite SCB1; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG1| lia| lia]
      | exact MI1
      | intros PZ; lia
      | intros _ SZ; lia
      | ].
    intros _ _ m2 R360 MU2 WM2 MI2.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    replace (ac_sp F + 368) with (ac_sp F + 360 + 8) in MU2 by lia.
    assert (MO2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo LIBA HPA AI glob_shzA F RNG1 d1 s1 m2 c1 LA1 LBL1 errv1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.minvo_hnA LIBA HPA AI glob_shzA LRF GSF
                  F RNG1 d1 s1 m1 m2 c1 LA1 LBL1 errv1 (ac_sp F + 360) AOKs MO1 MU2 WM2 MI2 ltac:(lia) ltac:(lia)).
    assert (C11' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_in
                     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A1 + 16))]).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m1 m2 _ _ C11 MU2).
      intros x Hx. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in Hx.
      cbn [outside]. split; [lia| exact I]. }
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (STAGE F RNG1 d1 s1 m2 c1 LA1 LBL1 errv1 0%nat (A1 + 16) K_ZBUF (ac_sp F)).
      - exact AOKs.
      - exact FP1.
      - exact MO2.
      - exact DI1.
      - exact PRG1.
      - lia.
      - exact C11'.
      - lia.
      - right; reflexivity.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.STAGE_STACK_A, ARM_STACK_A; lia.
      - lia.
      - apply Z.mod_divide; [lia|]. destruct (proj1 (Z.mod_divide (ac_sp F) 32 ltac:(discriminate)) A32) as (k32 & Hk32).
        exists (2 * k32). lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_walk.AU22_RET_STAGE. vm_compute. reflexivity.
      - exact FRM1. }
    cbv beta. intros [inb d2] st2 RNG2 ms2 (FPLE2 & ES2 & PO2). subst st2.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.stage_postAo in PO2.
    destruct PO2 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR3 & fc3 & m3 & c3
                     & -> & FRM3 & MO3 & MVH3 & MVA3 & DK3 & MF3 & DI3 & ILEN & IRNG & IBY & PR23 & MU3 & WM3).
    assert (CAP : Z.of_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.scr_capA 0%nat) = 8192) by reflexivity.
    rewrite CAP in ILEN, MU3.
    (* ---- the frames of the op spill, m1 -> m2 ---- *)
    pose proof (pslotsA_spill22 F m1 m2 S1SP PSL1 MU2) as PSL2.
    pose proof PSC1 as ((j1s & SC1s) & (j2s & SC2s) & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2 in SC1s, SC2s.
    rewrite S1SP in SC1s, SC2s.
    assert (SC1s' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m2 (ac_sp F + 112) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 64 j1s]).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m1 m2 _ _ SC1s MU2).
      intros x Hx. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in Hx.
      cbn [outside]. split; [lia| exact I]. }
    assert (SC2s' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m2 (ac_sp F + 232) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j2s]).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m1 m2 _ _ SC2s MU2).
      intros x Hx. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in Hx.
      cbn [outside]. split; [lia| exact I]. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_frame.c8_cb8_26 m2 _ _ R360) as (j3s & SC3s).
    assert (PSC2 : pscratchA F m2).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_frame.pscratchA_munch26 F _ m1 m2 j1s j2s j3s AOK S1SP ltac:(lia) MU2 WM2).
      - constructor; [| constructor]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_frame.win26. cbn [fst snd].
        right; right; right. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1. rewrite S1SP. exact SC1s'.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2. rewrite S1SP. exact SC2s'.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3. rewrite S1SP. exact SC3s.
      - exact PSC1. }
    (* ---- after stage, m2 -> m3 ---- *)
    assert (PSL3 : pslotsA F m3).
    { exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) m2 m3 S1SP TOP536 NWs PR23 PSL2). }
    assert (PSC3 : pscratchA F m3).
    { exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pscratchA_presFA AI F (winVA F) m2 m3 AOK S1SP TOP536 NWs NWf PR23 PSC2). }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le (ac_L F) _ _ FPLE2) as FPK12.
    assert (MC3 : MemInvAc LIBA HPA AI glob_shzA F RNG2 d2 s1 m3 c3)
      by exact (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG2 d2 s1 m3 c3)
                  (ex_intro _ LA1 (ex_intro _ LBL1 (ex_intro _ errv1 MO3)))).
    assert (FP3 : fpA F RNG2)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIBA HPA glob_shzA F RNG1 RNG2 RNG2 d2 s1 m3 c3 AOKs MC3 FPK12 FP1).
    pose proof FP3 as (FSTK3 & _ & FIMG3 & _).
    pose proof MO3 as (V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & SPC3 & MI3
                       & STK3 & AUX3 & RTC3 & SZ03 & SW3 & SHZV3 & GLOB3 & VH3 & PEN3).
    pose proof SCR3 as (_ & _ & _ & _ & LA03 & p1' & p2' & p3' & p4' & A1' & A2' & A3' & A4' & j1' & j2' & j3' & ELA3 & C13 & _).
    assert (EA1 : A1' = A1).
    { rewrite ELA1 in ELA3. apply (f_equal (@rev _)) in ELA3. rewrite !rev_app_distr in ELA3. cbn [rev app] in ELA3. congruence. }
    rewrite EA1 in C13.
    pose proof (sci_slot22 F m3 PSL3) as S440'. rewrite S1SP in S440'.
    pose proof (shb_slot22 F m3 PSL3) as S392. rewrite S1SP in S392.
    assert (SCI3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE + 1192)
                     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A1 + 16))]) by (rewrite SCB1; exact C13).
    assert (NTH3 : nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d2) h_empty
                   = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
      by (pose proof DK3 as (_ & _ & _ & DH3 & _); rewrite DH3; exact NTH).
    assert (PWS3 : nthN slot (pws c3) 0 = pv) by (unfold pws; rewrite MVH3; exact PWSL).
    destruct (strm_facts22 AI glob_shzA F RNG2 d2 s1 m3 c3 LA1 LBL1 errv1 slot z ist hnv pv MO3 SLT NTH3 PWS3)
      as ((ni3 & ai3 & NI3 & AI3) & TI3 & TIR3 & (ma3 & ZM3 & MSG3) & SHZ3 & PV03 & PV83 & PVT3 & CLR3 & RQ3 & RQS3
          & (no3 & ao3 & NO3 & AO3) & (psS & AsS & nsS & INS & INSa & EPS & NSS & BTS & BKS)).
    assert (SZ24 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m3 pv 24)
      by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m3 pv 112); [| | | | | exact SHZ3]; lia).
    assert (ZL0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; lia).
    (* ---- +0x2004: back from stage_bytes; the stream set-up and its stores; inflateSync's entry ---- *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_walk.au22A_s2a FR3 fc3 (ac_sp F) (V_A F) _ RNG2 m3 pv
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE (A1 + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb));
      [exact (wz 0)| lia| lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE; lia
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE; lia| lia| lia| exact PV83| lia| lia
      | exact S392| exact S440'| exact SCI3| exact SZ24
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK3| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK3| lia| lia]
      | rewrite SCB1; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG3| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RQS3| lia| lia]
      | ].
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_walk.au22A_s2b FR3 fc3 (ac_sp F) (V_A F) _ RNG2 m3 pv (A1 + 16)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb) ni3 ai3);
      [lia| lia| lia| lia| exact PV83| lia| lia| exact CLR3| exact NI3| exact AI3| exact SZ24
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RQ3| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RQS3| lia| lia]
      | exact MI3
      | ].
    intros m4 NI4 AI4 SZ4 MU4 WM4 MI4.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    (* ---- the invariant across the two cursor stores (m3 -> m4): A_ipushLA.cur_closeA, as AU_A20 l.3600-3642 ---- *)
    pose proof LAWS as [LWsf LWff LWgs LWfile LWbuf LWrseg LWbufh LWdslc LWerrno LWrt LWspine LWauxv LWssp].
    destruct LR3 as (HA3 & LX3).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in BKS.
    assert (HP4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s1)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA1 LBL1) m4).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP3| exact MU4| exact WM4|].
      constructor; [| constructor]; cbn [fst snd].
      right; left; eexists; (split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l _ _ _ _ INS)|]);
        cbn; clear - EPS NSS; lia. }
    assert (AEF4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m4 d2).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsiteA.wd_aef_cells_munch _ m3 m4 d2 AEF3 MU4 WM4).
      constructor; [cbn; clear - EPS BKS; lia| constructor]. }
    assert (RT4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m4).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.rt_cellsA_munch _ m3 m4 RTC3 MU4 WM4).
      intros x Hx. cbn [outside]. clear - Hx EPS BKS. split; [lia| exact I]. }
    assert (ST4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk psegs m4 (ac_lo F) (ac_sp F)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.stk_munchA; [exact STK3| exact MU4| exact WM4|].
      cbn [disjoint_from]. clear - EPS NSS BTS ALO. split; [lia| exact I]. }
    assert (CUR4 : exists ni ai no ao : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.zs_curwA m4 pv ni ai no ao).
    { do 4 eexists. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.zs_curwA. rewrite Z.add_0_r.
      split; [exact NI4|]. split; [exact AI4|].
      split; (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m3 m4); [eassumption| exact MU4|];
              intros x Hx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in Hx;
              cbn [outside]; split; [lia| exact I]). }
    assert (ZP : forall a, 0 <= a < 2^64 ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA1 LBL1) (ac_sp F) a ->
                 ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.cur_ivlA pv a ->
                 m4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
                 /\ (wview psegs m3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None ->
                     wview psegs m4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)).
    { intros a Ha _ NC. split; [| apply WM4].
      apply MU4. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by (clear - Ha; lia).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.cur_ivlA in NC. cbn [outside]. clear - NC. split; [lia| exact I]. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ipushLA.cur_closeA AI glob_shzA GSF
                LWfile LWbuf LWdslc LWerrno OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroCellsA.got_std_lawA_ok
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroCellsA.stdc_lawA_ok LWauxv LWssp LWbufh LWrseg
                F RNG2 d2 s1 m3 m4 c3 LA1 LBL1 errv1 HA3 slot z ist hnv pv (ac_sp F)
                AOKs MO3 LX3 DI3 SLT NTH3 PWS3 ltac:(lia) ltac:(lia)
                ZP HP4 AEF4 MI4 RT4 ST4 CUR4)
      as (MO4 & PR34 & LX4).
    (* ---- the call's inputs at m4: sc_in's cell and the staged bytes (sc_in's block apart from the stream's, as AU_A20
       l.3670-3693) ---- *)
    pose proof HP3 as HPa. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa in HPa.
    rewrite ELA1, <- app_assoc in HPa.
    rewrite ELA1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflate_push_siteA_r2_proof.pay_arena_tail20 in INSa.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflate_push_siteA_r2_proof.blk_apart_split20 AI _ _ _ _ _ _ _ _ _ _ _ HPa INSa
                  (or_intror (or_intror (or_intror (or_introl eq_refl))))) as DSI.
    unfold ab3_addr, ab3_size in DSI. cbn [fst snd] in DSI.
    assert (IBY4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m4 (A1 + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes inb)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.bytes_at_munchD; [exact IBY| exact MU4|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes. rewrite length_map. cbn [disjoint_from].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in ILEN. clear - ILEN DSI EPS NSS. repeat split; lia. }
    assert (C14 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_in
                    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A1 + 16))]).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m3 m4 _ _ C13 MU4).
      intros x Hx. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in Hx.
      cbn [outside]. clear - Hx BKS EPS. split; [lia| exact I]. }
    pose proof MO4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ04 & SW4 & _).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A16_proof.stk_room_subA m4 (ac_sp F) ARM_STACK_A
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isyncStmt.ISYNC_STACK_A
                ltac:(split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isyncStmt.ISYNC_STACK_A,
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.IR_STACK_A,
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK; lia
                             | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateSync_siteA_r2.ISYNC_STACK_A_room])
                ltac:(unfold ARM_STACK_A; lia) ltac:(lia) SZ04 SW4) as (SZIS & SWIS).
    (* ---- +0x2058: inflateSync(s) ---- *)
    cbn [fst].
    pose proof (ISYNC F RNG2 d2 s1 m4 c3 LA1 LBL1 errv1 slot hnv z ist (A1 + 16) inb) as HIS.
    rewrite PWS3 in HIS.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply HIS.
      - exact AOKs.
      - exact FP3.
      - exact MO4.
      - exact DI3.
      - exact RESVOK.
      - (* the site's EDITION 2 premise: the schedule counter's headroom, from arm_room (RM2) through want_inf (mfA 1)
           and stage (mfA 0) *)
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_alloc_n _ _ _ MF1) as AN1.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_alloc_n _ _ _ MF3) as AN3.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_TICKS_MAX in RM2. clear - AN1 AN3 RM2. lia.
      - exact S1SP.
      - exact SZIS.
      - exact SWIS.
      - apply atraces_inA; [exact ATR|]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irStmt.A_IR_RA_ZF, ATRACES_A. cbn [In].
        repeat (first [left; reflexivity | right]).
      - apply atraces_inA; [exact ATR|]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isyncStmt.A_ISYNC_RA_ZF, ATRACES_A. cbn [In].
        repeat (first [left; reflexivity | right]).
      - exact SLT.
      - exact NTH3.
      - exact C14.
      - exact IBY4.
      - exact IRNG.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *; lia.
      - rewrite Z.add_0_r. exact NI4.
      - exact AI4.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_walk.AU22_RET_SYNC. vm_compute. reflexivity.
      - exact FRM3. }
    cbv beta. intros [[ist' zr] d4] st4 RNG4 ms4 (FPK4 & PO4).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateSync_siteA_r2.isyncA_postA in PO4.
    destruct PO4 as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & FR5 & fc5 & m5 & fr
                     & -> & FRM5 & RCR & ED4 & FRL & MC5 & PR45 & CONS & NIC5 & AIC5 & TIC5 & TIR5).
    rewrite PWS3 in NIC5, AIC5, TIC5.
    (* ---- the model: hstore slot K_INF (the new stream) hnv ---- *)
    cbv beta iota.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.hstore.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_modify_bind. cbv beta.
    set (d5 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d4
                 (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d4)
                    {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |})) in *.
    (* ---- the frames and the stream at m5 ---- *)
    assert (MC5' : MemInvAc LIBA HPA AI glob_shzA F RNG4 d5 st4 m5 c3) by exact MC5.
    assert (FP5 : fpA F RNG4)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIBA HPA glob_shzA F RNG2 RNG4 RNG4 d5 st4 m5 c3 AOKs MC5' FPK4 FP3).
    pose proof FP5 as (FSTK5 & _ & FIMG5 & _).
    assert (PR35 : presFA AI F (winVA F) m3 m5)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI F _ m3 m4 m5 PR34 PR45).
    assert (PSL5 : pslotsA F m5).
    { exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) m3 m5 S1SP TOP536 NWs PR35 PSL3). }
    pose proof (shb_slot22 F m5 PSL5) as S392'. rewrite S1SP in S392'.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG4 d5 st4 m5 c3) MC5')
      as (LA5 & LBL5 & errv5 & MO5).
    assert (LENH : (N.to_nat slot < length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d2))%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat slot) (length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d2))) as [H|H]; [exact H|].
      exfalso. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.nthN_nth, nth_overflow in NTH3 by exact H.
      apply (f_equal h_p) in NTH3. cbn in NTH3. discriminate NTH3. }
    assert (NTH5 : nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d5) h_empty
                   = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}).
    { subst d5. rewrite ED4. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h
                                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks].
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.nthN_nth, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nthN_set_nth.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.nth_set_nth_same. exact LENH. }
    destruct (strm_facts22 AI glob_shzA F RNG4 d5 st4 m5 c3 LA5 LBL5 errv5 slot (zr_strm zr) ist' hnv pv MO5 SLT NTH5 PWS3)
      as (_ & _ & _ & (ma5 & ZM5 & MSG5) & SHZ5 & _ & _ & _ & CLR5 & RQ5 & RQS5 & _ & _).
    assert (SZ245 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m5 pv 24)
      by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m5 pv 112); [| | | | | exact SHZ5]; lia).
    (* ---- +0x205c: back from inflateSync; the note's arguments; dsl_note's entry ---- *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_walk.au22A_s3 FR5 fc5 (ac_sp F) (V_A F) _ RNG4 m5 pv
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb));
      [lia| lia| lia| lia| exact PV83| lia
      | exact S392'| exact TIC5| exact AIC5| exact SZ245
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK5| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RQ5| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RQS5| lia| lia]
      | ].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    (* ---- +0x20a4: dsl_note(V, "inf_sync in=%lu rc=%d left=%lu tin=%lu\n", in_n, rc, left, tin) ---- *)
    assert (OB5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d5 + 239 < 2^63).
    { assert (EOB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d2)
        by (unfold d5; rewrite ED4; reflexivity).
      rewrite EOB.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_out_bytes _ _ _ MF1) as OBM1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_out_bytes _ _ _ MF3) as OBM3.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in RM3.
      lia. }
    assert (CON5 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb - zr_consumed zr < 2^32) by lia.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (note_siteA_r2 F RNG4 d5 st4 m5 c3 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_lib.FMT_inf_syncA
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_lib.sync_line_r2A (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb)
                   (zr_rc zr) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb - zr_consumed zr) (zs_total_in (zr_strm zr)))
                [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i (zr_rc zr);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb - zr_consumed zr);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu (zs_total_in (zr_strm zr))]
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_walk.AU22_FMT (ac_sp F) []).
      - exact AOKs.
      - exact FP5.
      - exact MC5'.
      - exact SMF0.
      - exact SMF3.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A, ARM_STACK_A. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength. cbn [List.length Z.of_nat]. lia.
      - lia.
      - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil. lia.
      - exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_lib.fmt_static_inf_syncA.
      - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA app].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.zx32. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
        split; [split; [lia| apply Z.mod_small; lia]|].
        split; [split; [exact RCR| apply Z.mod_mod_divide; exists (2^32); reflexivity]|].
        split; [split; [lia| rewrite (Z.mod_small (_ - _) (2^64)) by lia; rewrite (Z.mod_small (_ - _) (2^32)) by lia;
                         apply Z.mod_small; lia]|].
        split; [split; [exact TIR5| apply Z.mod_small; exact TIR5]| exact I].
      - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_lib.line_inf_syncA; [lia| exact RCR| lia| exact TIR5].
      - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_lib.fp_calls_inf_syncA.
      - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_lib.sync_line_r2A_len.
      - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_lib.sync_line_r2A_bytes.
      - exact OB5.
      - exact FRM5. }
    cbv beta. intros [[] d6] st6 RNG6 ms6 [FPK6 PO6].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_postA in PO6.
    destruct PO6 as (r0 & r1 & r2 & nq0 & nq1 & nq2 & nq3 & nq4 & nq5 & nq6 & nq7 & r3 & r4 & r5 & r6 & FR6 & fc6 & m6
                     & -> & FRM6 & Ed6 & MC6 & PR56 & MU6 & WM6 & KP6).
    cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
    set (d6 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_lib.sync_line_r2A (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb)
                    (zr_rc zr) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb - zr_consumed zr) (zs_total_in (zr_strm zr))) d5) in *.
    match type of MC6 with MemInvAc _ _ _ _ _ _ _ _ _ ?cc => set (c6 := cc) in * end.
    (* ---- the stream at m6 (the reopened invariant) ---- *)
    assert (FP6 : fpA F RNG6)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIBA HPA glob_shzA F RNG4 RNG6 RNG6 d6 st6 m6 c6 AOKs MC6 FPK6 FP5).
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG6 d6 st6 m6 c6) MC6)
      as (LA6 & LBL6 & errv6 & MO6).
    pose proof MO6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI6 & _ & _ & _ & _ & _ & _ & GLOB6 & _ & _).
    assert (NTH6 : nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d6) h_empty
                   = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}).
    { unfold d6. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.vnote_d_same true
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_lib.sync_line_r2A (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb)
           (zr_rc zr) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb - zr_consumed zr) (zs_total_in (zr_strm zr))) d5) as (_ & E3 & _).
      rewrite E3. exact NTH5. }
    assert (PWS6 : nthN slot (pws c6) 0 = pv) by exact PWS3.
    destruct (strm_facts22 AI glob_shzA F RNG6 d6 st6 m6 c6 LA6 LBL6 errv6 slot (zr_strm zr) ist' hnv pv MO6 SLT NTH6 PWS6)
      as (_ & _ & _ & (ma6 & ZM6 & MSG6) & SHZ6 & _ & _ & _ & _ & RQ6 & RQS6 & _ & _).
    assert (MSGN : zs_msg (zr_strm zr) = MSG_NULL -> ma6 = 0).
    { intros E. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.zmsg_infA in ZM6. rewrite E in ZM6.
      destruct ZM6 as [[_ ->]|[R _]]; [reflexivity| unfold MSG_NULL in R; clear - R; lia]. }
    assert (MSGT : zs_msg (zr_strm zr) <> MSG_NULL ->
                   0 < ma6 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.msg_strA m6 ma6
                                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg (zs_msg (zr_strm zr)))).
    { intros E. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.zmsg_infA in ZM6.
      destruct ZM6 as [[X _]|[R IN]]; [contradiction|].
      destruct (MSGB_A m6 _ ma6 MI6 R IN) as (P0 & K).
      destruct (MSGS m6 MI6 GLOB6 _ ma6 R IN) as (SZ & AW).
      split; [exact P0| exact (K SZ AW)]. }
    assert (PC5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d5 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d5).
    { assert (E1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d2)
        by (unfold d5; rewrite ED4; reflexivity).
      assert (E2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d2)
        by (unfold d5; rewrite ED4; reflexivity).
      rewrite E1, E2. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_pc _ _ _ MF3).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_fe _ _ _ MF3). lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_lib.sync_line_r2A_len
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb) (zr_rc zr)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb - zr_consumed zr) (zs_total_in (zr_strm zr))) as LL5.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_mf
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_lib.sync_line_r2A
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb) (zr_rc zr)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb - zr_consumed zr) (zs_total_in (zr_strm zr)))
                  d5 (proj2 LL5) PC5) as MF56.
    fold d6 in MF56.
    assert (OB6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d6 + 239 < 2^63).
    { assert (EOB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d2)
        by (unfold d5; rewrite ED4; reflexivity).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_out_bytes _ _ _ MF56).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_out_bytes _ _ _ MF1).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_out_bytes _ _ _ MF3).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in RM3. lia. }
    (* ---- +0x20a8: note_msg(V, s) ---- *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_walk.au22A_s4 FR6 fc6 (ac_sp F) (V_A F) _ RNG6 m6 pv).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbn [snd].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (NMSG F RNG6 d6 st6 m6 c6 LA6 LBL6 errv6 (zr_strm zr) pv ma6 (ac_sp F)).
      - exact AOKs.
      - exact FP6.
      - exact MO6.
      - exact SMF0.
      - exact SMF3.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A, ARM_STACK_A. lia.
      - lia.
      - apply Z.mod_divide; [lia|]. destruct (proj1 (Z.mod_divide (ac_sp F) 32 ltac:(discriminate)) A32) as (k32 & Hk32).
        exists (2 * k32). lia.
      - exact MSG6.
      - rewrite Z.add_mod by lia. rewrite PV83. reflexivity.
      - lia.
      - left. lia.
      - lia.
      - exact (shz0_byte22 m6 pv 112 48 SHZ6 PV83 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(reflexivity) ltac:(lia)).
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RQ6| lia| lia].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RQS6| |];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB;
          rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
      - exact MSGN.
      - exact MSGT.
      - exact OB6.
      - exact FRM6. }
    cbv beta. intros [[] d7] st7 RNG7 ms7 [FPK7 PO7].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_nsiteSo.note_postAo in PO7.
    destruct PO7 as (s70 & s71 & s72 & mq0 & mq1 & mq2 & mq3 & mq4 & mq5 & mq6 & mq7 & s73 & s74 & s75 & s76 & FR7 & fc7 & m7
                     & -> & FRM7 & Ed7 & MO7 & PR67 & REST7).
    cbn [snd] in Ed7. subst d7. cbn [snd] in MO7.
    destruct REST7 as (MU7 & WM7 & KP7).
    set (lnm := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.nm_lineA (zr_strm zr)) in *.
    set (d7 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true lnm d6) in *.
    match type of MO7 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo _ _ _ _ _ _ _ _ _ ?cc _ _ _ =>
      set (c7 := cc) in * end.
    assert (MC7 : MemInvAc LIBA HPA AI glob_shzA F RNG7 d7 st7 m7 c7)
      by exact (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG7 d7 st7 m7 c7)
                  (ex_intro _ LA6 (ex_intro _ LBL6 (ex_intro _ errv6 MO7)))).
    assert (FP7 : fpA F RNG7)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIBA HPA glob_shzA F RNG6 RNG7 RNG7 d7 st7 m7 c7 AOKs MC7 FPK7 FP6).
    pose proof FP7 as (FSTK7 & _ & FIMG7 & _).
    pose proof MO7 as (V7 & REL7 & WF7 & CH7 & SCR7 & HP7 & LR7 & AEF7 & SO7 & PAY7 & CFG7 & IB17 & IB27 & IB37 & ERR7 & SPC7 & MI7
                       & STK7 & AUX7 & RTC7 & SZ07 & SW7 & SHZV7 & GLOB7 & VH7 & PEN7).
    assert (NTH7 : nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d7) h_empty
                   = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}).
    { unfold d7. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.vnote_d_same true lnm d6) as (_ & E3 & _).
      rewrite E3. exact NTH6. }
    assert (PWS7 : nthN slot (pws c7) 0 = pv) by exact PWS3.
    destruct (strm_facts22 AI glob_shzA F RNG7 d7 st7 m7 c7 LA6 LBL6 errv6 slot (zr_strm zr) ist' hnv pv MO7 SLT NTH7 PWS7)
      as ((ni7 & ai7 & NI7 & AI7) & _ & _ & _ & SHZ7 & _ & _ & _ & CLR7 & RQ7 & RQS7 & (no7 & ao7 & NO7 & AO7)
          & (psS7 & AsS7 & nsS7 & INS7 & INSa7 & EPS7 & NSS7 & BTS7 & BKS7)).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in BKS7.
    assert (SZ247 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m7 pv 24)
      by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m7 pv 112); [| | | | | exact SHZ7];
          clear - PV03 PVT3 AH; lia).
    (* ---- the frames m2 -> m7: slots, scratch, the op word at s1 + 360, dlen at s1 + 368 ---- *)
    assert (PR27 : presFA AI F (winVA F) m2 m7).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PR23|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PR34|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PR45|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PR56| exact PR67]. }
    assert (PSL7 : pslotsA F m7).
    { exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) m2 m7 S1SP TOP536 NWs PR27 PSL2). }
    assert (PSC7 : pscratchA F m7).
    { exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pscratchA_presFA AI F (winVA F) m2 m7 AOK S1SP TOP536 NWs NWf PR27 PSC2). }
    assert (S360' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m7 (ac_sp F + 360) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (Z.of_N 22))]).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI F (winVA F) m2 m7); [exact PR27| | exact R360].
      intros a Ha. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add Z.of_nat] in Ha.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_stk; [clear - Ha TOP536 S1SP; lia|].
      apply NWs. rewrite S1SP. clear - Ha; lia. }
    pose proof (dlen_slot22 F m7 PSL7) as S368. rewrite S1SP in S368.
    (* ---- ret (rc_okZ rc) ---- *)
    cbv beta. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
    (* ---- +0x20b4: the ASan re-checks, next_in := NULL, avail_in := 0, s6 / s5 reloads, s8 := 1, j +0x35f0 ---- *)
    (*       s5's side facts first, each in a small context *)
    assert (S5A : 0 <= ac_sp F /\ ac_sp F + 536 <= 2^47 /\ pv + 24 <= 2^47 /\ pv + 16 <= ac_sp F)
      by (clear - ALO ALS AL S1SP TOP536 PVT3 AH; lia).
    destruct S5A as (S5A0 & S5A1 & S5A2 & S5A3).
    assert (R5a : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG7 pv 16)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RQ7| |]; clear; lia).
    assert (R5b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of pv) 3)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RQS7| |]; clear; lia).
    assert (R5c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG7 (ac_sp F + 360) 16)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK7| |]; clear - ALS S1TOP S1SP; lia).
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A22_walk.au22A_s5 FR7 fc7 (ac_sp F) (V_A F) _ RNG7 m7 pv (zr_rc zr)
              ni7 ai7 (wz (Z.of_N 22)) (wz (ac_fr F + 160)));
      [exact RCR| exact S5A0| exact S5A1| exact PV03| exact S5A2| exact PV83| exact CLR7| left; exact S5A3| exact NI7| exact AI7
      | exact SZ247| exact S360'| exact S368| exact R5a| exact R5b| exact R5c| exact MI7| ].
    intros m8 z10 NI8 AI8 MU8 WM8 MI8.
    (* ---- the D-state chain: dinv and the arm frame ---- *)
    assert (DI4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d4).
    { rewrite ED4. apply dinv_blocks22; [exact DI3|]. apply ids_ok_bremsA22.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.di_ids _ DI3). }
    assert (DI5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d5)
      by (unfold d5; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.hstore_dinv; [exact DI4| reflexivity| unfold K_INF; lia| exact HNR]).
    assert (DI6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d6)
      by (unfold d6; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_dinv; [exact (proj2 LL5)| exact OB5| exact DI5]).
    assert (DI7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d7)
      by (unfold d7, lnm; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_dinv;
          [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A16_proof.nm_line_lenSD| exact OB6| exact DI6]).
    assert (MFa : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 1 d d1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A16_proof.mf_of_mfA _ _ _ MF1).
    assert (MFb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 0 d1 d2)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A16_proof.mf_of_mfA _ _ _ MF3).
    assert (MFc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 0 d2 d4)
      by (rewrite ED4; exact (mf_blocks22 0 d1 d2 _ MFb)).
    assert (MFd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 0 d4 d5)
      by (unfold d5; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.hstore_mf0 0 d2 d4 _ MFc)).
    assert (MFe : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 1 d5 d6)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A16_proof.mf_of_mfA _ _ _ MF56).
    assert (PC6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d6 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d6).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pc _ _ _ MFe) as Q1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_fe _ _ _ MFe) as Q2. clear - Q1 Q2. lia. }
    assert (MFf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 1 d6 d7)
      by (unfold d7, lnm; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A16_proof.mf_of_mfA _ _ _
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_mf _ d6
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A16_proof.nm_line_lenSD _) PC6))).
    assert (AF7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d7).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_arm_frame.
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans 1 2); [exact MFa| | lia| lia].
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans 0 2); [exact MFb| | lia| lia].
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans 0 2); [exact MFc| | lia| lia].
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans 0 2); [exact MFd| | lia| lia].
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans 1 1); [exact MFe| exact MFf| lia| lia].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX. lia. }
    (* ---- the invariant across the two clears (m7 -> m8): cur_closeA again ---- *)
    destruct LR7 as (HA7 & LX7).
    assert (HP8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st7)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA6 LBL6) m8).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP7| exact MU8| exact WM8|].
      constructor; [| constructor]; cbn [fst snd].
      right; left; eexists; (split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l _ _ _ _ INS7)|]);
        cbn; clear - EPS7 NSS7; lia. }
    assert (AEF8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m8 d7).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsiteA.wd_aef_cells_munch _ m7 m8 d7 AEF7 MU8 WM8).
      constructor; [cbn; clear - EPS7 BKS7; lia| constructor]. }
    assert (RT8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m8).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.rt_cellsA_munch _ m7 m8 RTC7 MU8 WM8).
      intros x Hx. cbn [outside]. clear - Hx EPS7 BKS7. split; [lia| exact I]. }
    assert (ST8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk psegs m8 (ac_lo F) (ac_sp F)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.stk_munchA; [exact STK7| exact MU8| exact WM8|].
      cbn [disjoint_from]. clear - EPS7 NSS7 BTS7 ALO. split; [lia| exact I]. }
    assert (CUR8 : exists ni ai no ao : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.zs_curwA m8 pv ni ai no ao).
    { do 4 eexists. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.zs_curwA. rewrite Z.add_0_r.
      split; [exact NI8|]. split; [exact AI8|].
      split; (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m7 m8); [eassumption| exact MU8|];
              intros x Hx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in Hx;
              cbn [outside]; split; [lia| exact I]). }
    assert (ZP8 : forall a, 0 <= a < 2^64 ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA6 LBL6) (ac_sp F) a ->
                  ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.cur_ivlA pv a ->
                  m8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
                  /\ (wview psegs m7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None ->
                      wview psegs m8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)).
    { intros a Ha _ NC. split; [| apply WM8].
      apply MU8. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by (clear - Ha; lia).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.cur_ivlA in NC. cbn [outside]. clear - NC. split; [lia| exact I]. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ipushLA.cur_closeA AI glob_shzA GSF
                LWfile LWbuf LWdslc LWerrno OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroCellsA.got_std_lawA_ok
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroCellsA.stdc_lawA_ok LWauxv LWssp LWbufh LWrseg
                F RNG7 d7 st7 m7 m8 c7 LA6 LBL6 errv6 HA7 slot (zr_strm zr) ist' hnv pv (ac_sp F)
                AOKs MO7 LX7 DI7 SLT NTH7 PWS7 ltac:(lia) ltac:(lia)
                ZP8 HP8 AEF8 MI8 RT8 ST8 CUR8)
      as (MO8 & PR78 & LX8).
    assert (MC8 : MemInvAc LIBA HPA AI glob_shzA F RNG7 d7 st7 m8 c7)
      by exact (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG7 d7 st7 m8 c7)
                  (ex_intro _ LA6 (ex_intro _ LBL6 (ex_intro _ errv6 MO8)))).
    (* ---- the frames at m8 ---- *)
    assert (PSL8 : pslotsA F m8).
    { exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) m7 m8 S1SP TOP536 NWs PR78 PSL7). }
    assert (PSC8 : pscratchA F m8).
    { exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pscratchA_presFA AI F (winVA F) m7 m8 AOK S1SP TOP536 NWs NWf PR78 PSC7). }
    assert (PR12 : presFA AI F (fun a => winVA F a \/ (ac_sp F + 360 <> 0 /\ ac_sp F + 360 <= a < ac_sp F + 360 + 8)) m1 m2)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.presFA_hnA AI F RNG1 s1 LA1 LBL1 m1 m1 m2 (ac_sp F + 360)
                  AOKs HP1 MU2 WM2 ltac:(lia) ltac:(lia)).
    assert (PRA08 : presFA AI F (winArmA F) m m8).
    { assert (WA : forall x, winVA F x -> winArmA F x) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.winVA_arm F).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans;
        [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F); [exact WA| exact PR1V]|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans.
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F); [| exact PR12].
        intros x [X|[_ X]]; [left; exact X|]. right; right; right; left.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3. rewrite S1SP. lia. }
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans;
        [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F); [exact WA| exact PR27]|].
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F); [exact WA| exact PR78]. }
    assert (FPK07 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG7).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPK1|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPK12|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPK4|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPK6| exact FPK7]. }
    (* ---- +0x35f0: the generic fold with rc_okZ rc ---- *)
    rewrite AU22_ACCT_generic.
    replace (if zr_rc zr =? 0 then 0 else 1) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ (zr_rc zr))
      by (symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A16_proof.rc_okZ_casesSD).
    erewrite regs_sp22 by exact S1SP.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono; [| intros ms'' H''; split; [exact FPK07| exact H'']].
    eapply (acct_post_generic_r2A LRF LRV GSF ACIF ACIB F RNG7 22%N d d7 m m8 st7 c7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ (zr_rc zr))).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA.
    split; [exact AOK|]. split; [exact S1SP|]. split; [exact S1TOP|]. split; [exact FP7|].
    split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|].
    split; [rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A16_proof.rc_okZ_casesSD; destruct (zr_rc zr =? 0); lia|].
    split; [cbn; lia|].
    split; [exact MC8|]. split; [exact PSL8|]. split; [exact PSC8|]. split; [exact PRA08|].
    split; [exact DI7|]. split; [exact AF7| exact FRM7].
  Qed.

  (** the row statement (RA-1 edition 2), by the budget lift     *)
  Variable exit_kitA : mem -> Prop.
  Hypothesis BK22 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 22%N.
  Hypothesis BKK22 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 22%N.

  Theorem AU_A22_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A22.AU_A22_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
                           AI glob_shzA exit_kitA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A22.AU_A22_stmt.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.arm_stmtAxB_of0; [exact BK22| exact BKK22|].
    exact sync_A_r2.
  Qed.
End Arm22AI.
