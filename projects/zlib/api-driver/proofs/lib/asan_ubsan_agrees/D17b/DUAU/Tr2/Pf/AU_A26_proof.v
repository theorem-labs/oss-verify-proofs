(*                      (             ;         R1, R3,    ,    ,    ,     ,     ): THE PROOF of                  (ASan+UBSan arm
   26, dsl.c OP_CHECKSUM, inlined in target_run of the r2 ASAN+UBSAN pin; AU_A26_stmt = ArmStmtA.arm_stmtAxB 26 at the RA-1
   instance LibRepA.librepA .. / LibRepA.hpA), symbol plus offset. Top theorem: AU_A26_proof (Section ArmAU26I).
   Route (                 ; the 11-15 shape Both D17b/Both/DUA/Sp/A26A.v a26A_atZA + A26_tailA.p26A_tailA,       unreplayed):
   the entry (MemInvAc -> A_minvA.MemInvAo -> the AX8 invariant A8_axA.ax8A with pre = []), the model split
   (A26_modelA.op_checksumA_split; the scratch test by scratch_okA), Seg.AU_A26_walk.au26_e (slot 360 := op, a real-frame store:
   Pf.AU_A26_frame + A_okitA.minvc_rfA), Pf.AU_A26_stage.stage26 (Sp/A26_axA.ax26A_stage with the site's presFA handed on),
   au26_b0, Pf.AU_A26_bnd.au26_bnd (the cut), au26_b2, Pf.AU_A26_calls.au26_calls (the twenty checksum calls, CKA), the
   invariant re-closed (A_okitA.munch_hybA: the real-frame words by A_okitA.minvc_rfA, the stack below sp by
   Sp/A26_axA.ax8A_stkW), then Pf.AU_A26_tail.tail26 (the three notes and the accounting join); the RA-1 instance and
   ArmBudA.arm_stmtAxB_of0 with BK26 / BKK26 (   ), as          's Pf/AU_A21_proof.v.
   SECTION HYPOTHESES (each a published AU statement or law at the free librep / hp / AI / glob_shzA):
     STAGE (sites/au stage_siteAo_r2), CKA (sites/au CkCallA_r2,          's proof 9cb4f27a), note_siteA_r2 (sites/au),
     acct_post_generic_r2A + LRF LRV GSF ACIF ACIB (sites/au acct_post_r2), LRA (LibRepA.lib_lawsA's ll_arenaA; at the instance
     LibRepAP.lr_arenaA_ok), GS_CK (the crc tables' zero shadow from glob_shzA: the 11-15 arm's GS_CK, A26A.v l.133; at the
     composition's glob_shzA := GlobShzA.glob_shz_tabA it is [gs_ck_globA] at the end of this text), Z26 (11-15 A26A.v
     l.107), BK26 / BKK26 (   ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc DeflateState InflateState.
Import -(notations) ZIface ZApiMisc DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel CkMathCrc CkMathAdler CkMultmodp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Monad AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure ASpPureL A26_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA ShadowA StackA ShadowWrA LayoutA ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require VmCells VmRepA DState ArmSpecA DslMonad DslRunD DslZlibD DslZlibDA ZArmsGen DslPrimD ZArmsD BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require CkZAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_bounded.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit RtCellsHeapA RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_hsiteA A8_axA A26_axA A_okitA ASpKit ASpKitB A_ksiteA ArmKitM1A
  AFpZoneA ArmTopKitA A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require stage_siteAo_r2 note_siteA_r2 acct_tailK_r2 acct_post_r2 CkCallA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.   (* RA-1 ed.2: the AU instance *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require GlobInstA.   (* gs_ck_globA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A26 AU_A26_walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_libF AU_A26_frame AU_A26_stage AU_A26_bnd AU_A26_calls AU_A26_tail.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Lemma AU26_ENTRY_arm : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A26_walk.AU26_ENTRY = A_ARM_ENTRY 26.
Proof. vm_compute. reflexivity. Qed.

(**     copy (11-15 P_infO_lib.v l.111, via           seg/U_A26_proof.v rw_cells_nilU26): no frame cells *)
Lemma rw_cells_nil26 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

(**     copy (11-15 Both DUA/Sp/A26A.v l.80): sc_in's payload is a scratch interval *)
Lemma scr_in26 : forall (LA LA0 : list ablk3) p1 p2 p3 p4 A1 A2 A3 A4,
  LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.scr_ivsA LA [(A1 + 16, A1 + 16 + 8192)].
Proof.
  intros LA LA0 p1 p2 p3 p4 A1 A2 A3 A4 ->. intros iv [<-|[]].
  exists (p1, A1, 8208). unfold ab3_addr, ab3_size. cbn [fst snd]. split; [| lia].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.scr_tailA. rewrite length_app. cbn [length].
  replace (length LA0 + 4 - 3)%nat with (S (length LA0)) by lia.
  rewrite skipn_app, skipn_all2 by lia. replace (S (length LA0) - length LA0)%nat with 1%nat by lia.
  cbn. right; right; left; reflexivity.
Qed.

(**     copy (11-15 Both DUA/Sp/A26_tailA.v l.93): the scratch's last four blocks are fixed by the arena *)
Lemma last4_inj26 : forall {X} (l1 l2 : list X) a b c e a' b' c' e',
  l1 ++ [a; b; c; e] = l2 ++ [a'; b'; c'; e'] -> e = e' /\ c = c' /\ b = b' /\ a = a'.
Proof.
  intros X l1 l2 a b c e a' b' c' e' E.
  replace (l1 ++ [a; b; c; e]) with ((((l1 ++ [a]) ++ [b]) ++ [c]) ++ [e]) in E by (rewrite <- !app_assoc; reflexivity).
  replace (l2 ++ [a'; b'; c'; e']) with ((((l2 ++ [a']) ++ [b']) ++ [c']) ++ [e']) in E
    by (rewrite <- !app_assoc; reflexivity).
  apply app_inj_tail in E as [E Ee]. apply app_inj_tail in E as [E Ec]. apply app_inj_tail in E as [E Eb].
  apply app_inj_tail in E as [_ Ea]. auto.
Qed.

(**     copies (          seg/U_A26_proof.v l.121-129; 11-15 PA_a26.v l.442-453): the staged bytes as numbers; the cks models
    are the zmodel values *)
Lemma to_bytes_unsigned26 : forall l, Forall (fun b => 0 <= b < 256) l -> map bv_unsigned (to_bytes l) = l.
Proof.
  intros l FB. unfold to_bytes. rewrite map_map. induction FB as [|x l Hx FB IH]; cbn; [reflexivity|]. f_equal; [| exact IH].
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.unsigned_lit8. exact Hx.
Qed.
Lemma adler26_agree : forall l, Forall (fun b => 0 <= b < 256) l -> adler32_z_model 1 l = adler32_m (adler32_m 0 None) (Some l).
Proof. intros l FB. cbn [adler32_m]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.CkZAgree.adler32_z_agree; [apply adler_ok_1| exact FB]. Qed.
Lemma crc26_agree : forall adr l, Forall (fun b => 0 <= b < 256) l -> crc32_z_model adr 0 l = crc32_m (crc32_m 0 None) (Some l).
Proof. intros adr l FB. cbn [crc32_m]. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.CkZAgree.crc32_m_agree adr 0 l FB). reflexivity. Qed.
Lemma Forall_firstn26 : forall {X} (P : X -> Prop) k l, Forall P l -> Forall P (firstn k l).
Proof. intros X P k l H. revert k. induction H as [|x l Hx H IH]; intros [|k]; cbn; constructor; auto. Qed.
Lemma Forall_skipn26 : forall {X} (P : X -> Prop) k l, Forall P l -> Forall P (skipn k l).
Proof. intros X P k l H. revert k. induction H as [|x l Hx H IH]; intros [|k]; cbn; auto. Qed.

(** sc_in's static base: slot 440 (the slot record's ta_sci) *)
Lemma slot440_26 : forall F (m : mem), pslotsA F m ->
  rw_cells psegs m (ac_s1 F + 440) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE)].
Proof.
  intros F m (s & SC & _ & _ & _ & R4).
  assert (E : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_sci s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE)
    by (clear - SC; unfold slots_ctxA in SC; cbv zeta in SC; repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in R4.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_frame.rw_cells_mid psegs m (ac_s1 F + 368)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells
                   [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_dlen223 s; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_line s;
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_fmt3 s; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_shoff s;
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_varena s; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_scw s;
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_scd s; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_sco s;
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_rep s])
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_sci s])
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells
                   [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_vp80 s; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_vh s;
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_fnvp s; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_fnvb s])
                72 eq_refl R4) as R.
  replace (ac_s1 F + 368 + 72) with (ac_s1 F + 440) in R by lia. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells map] in R.
  rewrite E in R. exact R.
Qed.

Local Ltac retpc26 X := rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even X)
  by (vm_compute; first [reflexivity| split; [discriminate| reflexivity]]).

Section Arm26AU.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  Hypothesis STAGE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.stage_siteAo_r2_stmt librep hp AI glob_shzA.
  Hypothesis CKA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.CkCallA_r2.ck_callA_r2.
  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt librep hp AI glob_shzA.
  Hypothesis acct_post_generic_r2A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_generic_r2A_stmt librep hp AI glob_shzA.
  Hypothesis LRF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA librep.
  Hypothesis LRV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA librep.
  Hypothesis LRA : forall m d ps LA LBL b p A n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d = (p, n) :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena b ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h b -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t b ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis GSF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis ACIF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_file_factA AI.
  Hypothesis ACIB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_buf_factA AI.
  Hypothesis GS_CK : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.CkCallA_r2.ck_tabsA m.
  (** the arm family has op_checksum at index 26 *)
  Hypothesis Z26 : zstepD 26%N = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.op_checksum OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa.

  (** the AX8 invariant across a window in target_run's real frame (above sp, below the auxv): A_okitA.minvc_rfA for the
      opened invariant, the librep over the old arena by the law LRV (pre = [], so d's tables are d2's) *)
  Lemma ax8A_rf26 : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps K (d : DS) s (m m' : mem) c errv W lo hi,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m c [] errv ->
    actx_okA F -> munch W m m' -> wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.win_rf lo hi W -> ac_sp F <= lo -> lo <= hi -> hi <= ac_ab F ->
    presFA AI F (winArmA F) m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m' c [] errv.
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps K d s m m' c errv W lo hi AX AOK MU WM MI' HW L1 L12 L2 PR.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    cbn [app] in MO.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV & VIM & _).
    pose proof (FKA _ INF) as VBK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in VBK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in VBK.
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR. unfold ARM_STACK_A in ALS.
    assert (MO' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep hp AI glob_shzA F RNG d s m' c LA2 LBL errv).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_okitA.minvc_rfA librep hp AI glob_shzA LRF GSF F RNG d s m m' c LA2 LBL errv W lo hi);
        [exact MO| exact AOK| exact MU| exact WM| exact MI'| exact HW| exact L1| exact L12| exact L2| exact VIM|].
      unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    pose proof MO' as (_ & _ & _ & _ & _ & _ & LR' & _).
    split; [exact MO'|]. split; [apply rw_cells_nil26; lia|]. split; [exact FSZ|]. split; [exact SPL4|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR0| exact PR]|].
    split; [exact EH|]. split; [exact ET|]. split; [exact EB|]. split; [exact EA|]. split; [exact MF|]. split; [exact DI|].
    split; [exact PWS|]. split; [| exact ABO2].
    rewrite <- PWS. apply (LRV m' d d2 (pws c) LA2 LBL LR'); [symmetry; exact EH| symmetry; exact ET| symmetry; exact EB| rewrite EA; reflexivity].
  Qed.

  (** cells at or above sp outside V ride across presFA over winVA (ArmTopKitA.keeps_presFA) *)
  Lemma keepVA26 : forall F (m m' : mem) A cs, actx_okA F -> presFA AI F (winVA F) m m' -> rw_cells psegs m A cs ->
    ac_sp F <= A -> A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) <= 2^47 -> rw_cells psegs m' A cs.
  Proof.
    intros F m m' A cs AOK PR RC L H.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.keeps_presFA AI F m m' AOK PR) as (KS & _ & _).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|]. intros x Hx. apply KS. lia.
  Qed.

  Theorem cksum_AU26 : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA 26%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK S1SP S1TOP FP [c MIc] PSL PSC DI ROOM RESVOK NOK NLE NSK NB0 -> -> -> -> FRM.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG d s m c) MIc)
      as (LA & LBL & errv & MO).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF23 & ATR).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR. unfold ARM_STACK_A in ALS.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.s1_top47A AI F RNG _ _ m HP S1TOP) as T47.
    pose proof ROOM as (RM & PROG0). pose proof RM as (RM1 & RM2 & RM3).
    (* ---- the scratch: sc_in's payload block (p1, A1, 8208) ---- *)
    pose proof SCR as (ZIN & _ & _ & _ & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & CIN & _).
    assert (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right. cbn; tauto. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m _ HP IN1) as (B1 & _ & T1).
    unfold ab3_addr, ab3_size in B1, T1. cbn [fst snd] in B1, T1.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l _ _ _ _ IN1) as INB1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p1 A1 8208 HP INB1)
      as (_ & (_ & _ & _ & A16) & _).
    (* ==== the model: accountD after op_checksum; the scratch test passes ==== *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind RNG _ _ s
              (fun p s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG'
                 (fun ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                    /\ arm_postA librep hp AI glob_shzA F 26 d m (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0
                         (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 26) (fst p) (snd p)) s' RNG' ms'') ms')).
    2: { intros p s' RNG' ms' H. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPureL.accountD_eqA.
         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify. cbv beta.
         apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret. exact H. }
    match goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step ?T 26%N d] =>
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step T 26%N d) with (zstepD 26%N d) end.
    rewrite Z26, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.op_checksumA_split.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG _
              (fun d0 : DS => (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d0, d0))); [intros s00; reflexivity|].
    cbn [fst snd]. rewrite ZIN. cbn [negb].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.s26A_bodyM.
    unfold arm_regsA. rewrite S1SP. rewrite <- AU26_ENTRY_arm.
    (* ==== +0x21e8: sc_in ; slot 360 := op ; stage_bytes(V, sc_in, 0x2000, 1) ==== *)
    pose proof PSC as (PC1 & PC2 & (j360 & PC3) & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_frame.cb8_c8_26 m _ j360 PC3) as W360.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3 in W360. rewrite S1SP in W360.
    pose proof (slot440_26 F m PSL) as S440. rewrite S1SP in S440.
    assert (SCC : rw_cells psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE + 1192)
                    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A1 + 16))])
      by (rewrite (proj1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.sc_bases); exact CIN).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A26_walk.au26_e FR fc (ac_sp F) (V_A F)
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE (A1 + 16));
      [ exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_tail.ctx26 F RNG (A1 + 16) AOK S1SP S1TOP FP ltac:(lia) ltac:(lia))
      | lia | exact MI | exact S440 | exact SCC | exact W360 | ].
    intros m1 MU1 WM1 MI1 C360. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    (* ---- the frame facts at m1 (a real-frame store) ---- *)
    assert (WIN1 : Forall (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_frame.win26 F) [(ac_sp F + 360, ac_sp F + 368)]).
    { constructor; [| constructor]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_frame.win26. cbn [fst snd]. lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_frame.presFA_munch26 AI F _ m m1 RNG _ _ AOK S1SP HP
                  (incl_appl _ (incl_refl _)) MU1 WM1 WIN1) as PR1.
    assert (AX0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A librep hp AI glob_shzA F RNG m d d LA LBL (pws c) (ac_sp F) [] 0 d s m c [] errv).
    { split; [exact MO|]. split; [apply rw_cells_nil26; lia|]. split; [cbn; lia|]. split; [lia|].
      split; [intros a Ha HC; split; [reflexivity| auto]|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [constructor; try reflexivity; try lia; exists []; reflexivity|].
      split; [exact DI|]. split; [reflexivity|]. split; [exact LR|].
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.arena_chain_blocks_ofA _ _ _ _ CH). }
    assert (AX1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A librep hp AI glob_shzA F RNG m d d LA LBL (pws c) (ac_sp F) [] 0 d s m1 c [] errv).
    { eapply (ax8A_rf26 F RNG m d d LA LBL (pws c) 0 d s m m1 c errv _ (ac_sp F + 360) (ac_sp F + 368));
        [exact AX0| exact AOK| exact MU1| exact WM1| exact MI1| | lia| lia| lia| exact PR1].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.win_rf, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.win_in.
      constructor; [cbn [fst snd]; lia| constructor]. }
    assert (CIN1 : rw_cells psegs m1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_in [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A1 + 16))]).
    { eapply rw_cells_transport; [exact CIN| exact MU1| exact WM1|].
      cbn [disjoint_from cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add]. change (Z.of_nat 8) with 8. lia. }
    assert (PSL1 : pslotsA F m1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_frame.pslotsA_munch26 F _ m m1 S1SP MU1 WM1 WIN1 PSL).
    assert (PSC1 : pscratchA F m1).
    { destruct PC1 as (jA & CA). destruct PC2 as (jB & CB2).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_frame.c8_cb8_26 _ _ _ C360) as (jC & CC).
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_frame.pscratchA_munch26 F _ m m1 jA jB jC AOK S1SP T47 MU1 WM1 WIN1);
        [| | | exact PSC].
      - eapply rw_cells_transport; [exact CA| exact MU1| exact WM1|].
        cbn [disjoint_from cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add]. change (Z.of_nat 64) with 64.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1. lia.
      - eapply rw_cells_transport; [exact CB2| exact MU1| exact WM1|].
        cbn [disjoint_from cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add]. change (Z.of_nat 8) with 8.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3. rewrite S1SP. exact CC. }
    (* ==== stage_bytes(V, sc_in, 8192, K_RAW) (Pf.AU_A26_stage.stage26) ==== *)
    change (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_stage_bytes)
      with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.A_STAGE).
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_stage.stage26 librep hp AI glob_shzA LRF STAGE F RNG m d d LA LBL
              (pws c) (ac_sp F) [] 0 d s m1 c errv (A1 + 16));
      [ exact AX1 | exact AOKs | exact FP | exact PROG0 | lia | exact CIN1 | lia | lia
      | exact (scr_in26 LA LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA)
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.STAGE_STACK_A, ARM_STACK_A; lia
      | clear - A32; Z.div_mod_to_equations; lia
      | vm_compute; reflexivity
      | exact FRM | ].
    intros inb d3 RNG3 m3 c3 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 FR3 fc3 FPK3 AX3 MVH MVA DK INL IBY0 BY3 FC3 PR3 WM3.
    cbv beta.
    retpc26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A26_walk.AU26_RET_ST.
    assert (FP3 : fpA F RNG3)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG3 RNG _ _ m AOKs HP FPK3 FP).
    assert (NP3 : 0 < zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d3))
      by (destruct DK as (KPg & _); rewrite KPg; exact PROG0).
    (* ==== +0x220c: s5 := n ; dsl_u8(V) .. +0x2224: the cut (Pf.AU_A26_bnd.au26_bnd) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.implMDA_walk.
    { intros P HPw. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A26_walk.au26_b0. exact HPw. }
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_bnd.au26_bnd librep hp AI glob_shzA LRF LRV GSF ACIF ACIB F RNG3 m d d
              LA LBL (pws c) (ac_sp F) [] 0 d3 s m3 c3 [] errv (lengthN inb));
      [ exact AX3 | exact AOKs | exact FP3 | exact NP3 | lia | lia | ].
    intros m4 lo hi y1 y11 y12 y13 y14 y15 AX4 KS4 MU4 WM4 LOR HIR CUTE.
    set (ct := fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.boundedDA (lengthN inb) d3)) in *.
    set (d4 := snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.boundedDA (lengthN inb) d3)) in *.
    cbv beta.
    retpc26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A26_walk.AU26_RET_U2.
    assert (LN : Z.of_N (lengthN inb) = zlength inb)
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslLemmas.lengthN_length, nat_N_Z; unfold Prelim.zlength; reflexivity).
    assert (NN : 0 <= zlength inb) by (unfold Prelim.zlength; lia).
    assert (CUT1 : Z.of_N ct = (lo + 256 * hi) mod (zlength inb + 1)).
    { rewrite CUTE. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_bounded.cap_clamp, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_bounded.DSL_BUF_MAX.
      rewrite LN. replace (65536 <? zlength inb) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
    assert (CTL : 0 <= Z.of_N ct <= zlength inb).
    { rewrite CUT1. pose proof (Z.mod_pos_bound (lo + 256 * hi) (zlength inb + 1) ltac:(lia)). lia. }
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.implMDA_walk.
    { intros P HPw. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A26_walk.au26_b2; [lia| exact LOR| exact HIR| exact HPw]. }
    rewrite <- CUT1.
    (* ---- the arithmetic the calls take, in small contexts; then the mod facts leave the context (     lia over them in the
       arm's context took 6 .. 28 s u) ---- *)
    assert (HL0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= ac_lo F + 4096)
      by (clear - AR ALO; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO; lia).
    assert (FLO0 : ac_lo F + 4096 + 176 <= ac_sp F) by (clear - ALS; lia).
    assert (SPH0 : ac_sp F + 480 <= 2^47) by (clear - T47 S1SP; lia).
    assert (DLO0 : A1 + 16 + 8192 <= ac_lo F + 4096) by (clear - T1 ALO; lia).
    assert (SCLO0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE + 1200 <= ac_lo F + 4096)
      by (clear - AR ALO; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE; lia).
    assert (IMG0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= ac_lo F + 4096) by (clear - AR ALO; lia).
    assert (D80 : (A1 + 16) mod 8 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (SHLO0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A1 + 16) + 1024 <= ac_lo F + 4096).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
      rewrite Z.shiftr_div_pow2 by (clear - B1; lia). change (2 ^ 3) with 8. clear - T1 B1 AR ALO. Z.div_mod_to_equations. lia. }
    assert (DPOS : 0 < A1 + 16) by (clear - B1; lia).
    assert (DTOP : A1 + 16 + 8192 < 2^64) by (clear - T1 AR; lia).
    assert (LOSP : ac_lo F + 4096 <= ac_sp F) by (clear - ALS; lia).
    assert (SPA : 0 <= ac_sp F <= 2^64) by (clear - ALS ALO AR T47 S1SP; lia).
    assert (SPZ : ac_sp F <= ac_sp F + 360) by (clear; lia).
    assert (S47 : ac_sp F + 360 + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (Z.of_N 26))]) <= 2^47)
      by (clear - T47 S1SP; cbn; lia).
    clear A32 FR32 CUTE CUT1.
    (* ---- the facts the calls take, at m4 ---- *)
    pose proof AX4 as (MO4 & _ & _ & _ & PR04 & EH4 & ET4 & EB4 & EA4 & MF4 & DI4 & PWS4 & LR4 & ABO4). cbn [app] in MO4.
    pose proof MO4 as (_ & _ & _ & _ & SCR4 & HP4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI4 & STK4 & _ & RTC4 & _ & _ & _ & GLOB4 & _).
    pose proof SCR4 as (_ & _ & _ & _ & LA0' & p1' & p2' & p3' & p4' & A1' & A2' & A3' & A4' & j1' & j2' & j3' & ELA' & CIN4 & _).
    rewrite ELA in ELA'. destruct (last4_inj26 _ _ _ _ _ _ _ _ _ _ ELA') as (E1 & _).
    injection E1 as Ep EA1. subst p1' A1'.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p1 A1 8208 HP4 INB1)
      as (_ & _ & BRNG4 & BSHR4 & _).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m4 p1 A1 8208 (A1 + 16) 8192 HP4 INB1
                ltac:(lia) ltac:(lia) ltac:(lia)) as (SHZ4 & _ & _ & _).
    assert (SZ4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m4 (A1 + 16) 8192).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_frame.shz_shz0_26; [clear - B1; lia| clear; lia| exact D80| reflexivity| exact SHZ4]. }
    assert (RDS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A1 + 16)) 1024).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact BSHR4| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB;
        rewrite !Z.shiftr_div_pow2 by (clear - B1; lia); change (2 ^ 3) with 8; clear - A16 B1; Z.div_mod_to_equations; lia. }
    clear A16.
    destruct (stk_split psegs m4 (ac_lo F) (ac_lo F + 4096) (ac_sp F) STK4 ltac:(clear - LOSP; lia)) as [STLL4 STH4].
    pose proof FP3 as (FSTK3 & FSTKS3 & FIMG3 & FIMGS3 & _).
    assert (CR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.CkCallA_r2.ck_rngA RNG3 (ac_lo F + 4096) (ac_sp F)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.CkCallA_r2.ck_rngA. split; [exact FIMG3|]. split; [exact FIMGS3|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK3| clear; lia| clear - S1TOP S1SP LOSP; lia]. }
    assert (PSL3 : pslotsA F m3) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.pslotsA_keepA AI F m1 m3 AOK S1SP T47 PR3 PSL1).
    assert (PSC3 : pscratchA F m3) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.pscratchA_keepA AI F m1 m3 AOK S1SP T47 PR3 PSC1).
    assert (PSL4 : pslotsA F m4)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.pslotsA_keepA AI F m3 m4 AOK S1SP T47 (proj2 KS4) PSL3).
    assert (PSC4 : pscratchA F m4)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.pscratchA_keepA AI F m3 m4 AOK S1SP T47 (proj2 KS4) PSC3).
    pose proof PSC4 as ((jw & CW) & (jx & CX) & (jy & CY) & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3 in CW, CX, CY.
    rewrite S1SP in CW, CX, CY.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_frame.cb64_words26 _ _ _ CW)
      as (w112 & w120 & w128 & w136 & w144 & w152 & w160 & w168 & W112 & W120 & W128 & W136 & W144 & W152 & W160 & W168).
    replace (ac_sp F + 112 + 8) with (ac_sp F + 120) in W120 by lia.
    replace (ac_sp F + 112 + 16) with (ac_sp F + 128) in W128 by lia.
    replace (ac_sp F + 112 + 24) with (ac_sp F + 136) in W136 by lia.
    replace (ac_sp F + 112 + 32) with (ac_sp F + 144) in W144 by lia.
    replace (ac_sp F + 112 + 40) with (ac_sp F + 152) in W152 by lia.
    replace (ac_sp F + 112 + 48) with (ac_sp F + 160) in W160 by lia.
    replace (ac_sp F + 112 + 56) with (ac_sp F + 168) in W168 by lia.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_frame.cb8_c8_26 _ _ _ CX) as W232.
    pose proof (slot440_26 F m4 PSL4) as S440_4. rewrite S1SP in S440_4.
    assert (SCC4 : rw_cells psegs m4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE + 1192)
                     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A1 + 16))])
      by (rewrite (proj1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.sc_bases); exact CIN4).
    assert (BY4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m4 (A1 + 16) (to_bytes inb)).
    { destruct VLOC as (cf & INF & VSZ).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INB1
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as DV.
      cbn in DV. pose proof (FKA _ INF) as FKk.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKk.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKk.
      assert (LTB : length (to_bytes inb) = length inb) by (unfold to_bytes; apply length_map).
      eapply bytes_at_transport; [exact BY3| exact MU4|]. rewrite LTB. cbn [disjoint_from].
      unfold V_A, A_V_OFF, A_V_SIZE in VSZ |- *. unfold Prelim.zlength in INL.
      clear - DV FKk VSZ INL T1 AR ALO ALS. lia. }
    assert (L4 : (4 <= length LA)%nat) by (rewrite ELA, length_app; cbn [length]; lia).
    (* ==== +0x2254 .. +0x23e4: the twenty checksum calls (Pf.AU_A26_calls.au26_calls) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_calls.au26_calls FR3 fc3 (ac_sp F) (V_A F)
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE (A1 + 16) (ac_lo F + 4096) (to_bytes inb)
              (zlength inb) (Z.of_N ct) CKA).
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_tail.ctx26 F RNG3 (A1 + 16) AOK S1SP S1TOP FP3 DPOS DTOP).
    - unfold to_bytes, Prelim.zlength. rewrite length_map. reflexivity.
    - exact INL.
    - exact CTL.
    - exact HL0.
    - exact FLO0.
    - exact SPH0.
    - exact DLO0.
    - exact SCLO0.
    - exact D80.
    - exact SHLO0.
    - exact IMG0.
    - exact STH4.
    - exact MI4.
    - exact (proj1 RTC4).
    - exact (GS_CK m4 GLOB4).
    - exact CR.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact BRNG4| clear; lia| clear; lia].
    - exact RDS.
    - exact SZ4.
    - exact S440_4.
    - exact SCC4.
    - exact BY4.
    - exact W168.
    - exact W160.
    - exact W152.
    - exact W144.
    - exact W232.
    - exact W136.
    - exact W112.
    - exact W120.
    - exact W128.
    - intros m5 z5 z6 z7 z17 z28 z29 z30 z31 MU5 WM5 MI5 ST5 SB5 S440_5 SCC5 BY5 R168 R160 R152 R144 R232 R136 R112 R120 R128.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      (* ---- the invariant at m5: the real-frame words (minvc_rfA), then the stack below sp (ax8A_stkW) ---- *)
      assert (COV : forall x, outside [(ac_lo F + 4096, ac_sp F)] x ->
                       outside [(ac_sp F + 112, ac_sp F + 176); (ac_sp F + 232, ac_sp F + 240)] x ->
                       outside [(ac_lo F + 4096, ac_sp F); (ac_sp F + 112, ac_sp F + 176); (ac_sp F + 232, ac_sp F + 240)] x)
        by (intros x O1 O2; cbn [outside] in O1, O2 |- *; clear - O1 O2; tauto).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_okitA.munch_hybA _ _ _ m4 m5 MU5 WM5 MI4 MI5 COV)
        as (mi & MUa & WMa & MIi & MUb & WMb & _).
      assert (WINa : Forall (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_frame.win26 F)
                       [(ac_sp F + 112, ac_sp F + 176); (ac_sp F + 232, ac_sp F + 240)]).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_frame.win26.
        constructor; [cbn [fst snd]; clear; lia| constructor; [cbn [fst snd]; clear; lia| constructor]]. }
      assert (WINc : Forall (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_frame.win26 F)
                       [(ac_lo F + 4096, ac_sp F); (ac_sp F + 112, ac_sp F + 176); (ac_sp F + 232, ac_sp F + 240)]).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_frame.win26.
        constructor; [cbn [fst snd]; clear - ALO; lia| constructor; [cbn [fst snd]; clear; lia| constructor; [cbn [fst snd]; clear; lia| constructor]]]. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_frame.presFA_munch26 AI F _ m4 mi RNG3 _ _ AOK S1SP HP4
                    (incl_appl _ (incl_refl _)) MUa WMa WINa) as PRa.
      assert (AXa : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A librep hp AI glob_shzA F RNG3 m d d LA LBL (pws c) (ac_sp F) [] 0
                      d4 s mi (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc c3
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_u16.u16_pc c3
                                    (to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d3)))) [] errv).
      { eapply (ax8A_rf26 F RNG3 m d d LA LBL (pws c) 0 d4 s m4 mi _ errv _ (ac_sp F + 112) (ac_sp F + 240));
          [exact AX4| exact AOK| exact MUa| exact WMa| exact MIi| | clear; lia| clear; lia| clear - AAB; lia| exact PRa].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.win_rf, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.win_in.
        constructor; [cbn [fst snd]; clear; lia| constructor; [cbn [fst snd]; clear; lia| constructor]]. }
      assert (STF : stk psegs m5 (ac_lo F) (ac_sp F)).
      { pose proof AXa as (MOa & _). cbn [app] in MOa.
        pose proof MOa as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STKa & _).
        destruct (stk_split psegs mi (ac_lo F) (ac_lo F + 4096) (ac_sp F) STKa ltac:(clear - LOSP; lia)) as [STLa _].
        eapply stk_merge; [| exact ST5| clear - LOSP; lia].
        eapply stk_transport_disjoint; [exact STLa| exact MUb| exact WMb|]. cbn [disjoint_from]. clear; lia. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A26_axA.ax8A_stkW librep hp AI glob_shzA LRF LRV LRA GSF ACIF ACIB F RNG3 m d d
                    LA LBL (pws c) (ac_sp F) [] [] 0 d4 s mi m5 _ [] errv (ac_lo F + 4096) AXa AOKs L4 (Z.le_refl _) LOSP MUb WMb MI5 STF
                    (rw_cells_nil26 m5 (ac_sp F) SPA) eq_refl) as AX5.
      pose proof AX5 as (MO5 & _). cbn [app] in MO5.
      pose proof (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG3 d4 s m5 _)
                    (ex_intro _ LA (ex_intro _ LBL (ex_intro _ errv MO5)))) as MC5.
      (* ---- the frame facts at m5 ---- *)
      assert (PSL5 : pslotsA F m5)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_frame.pslotsA_munch26 F _ m4 m5 S1SP MU5 WM5 WINc PSL4).
      assert (PSC5 : pscratchA F m5).
      { destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_frame.words_cb64_26 m5 (ac_sp F + 112) _ _ _ _ _ _ _ _ R112
                    ltac:(replace (ac_sp F + 112 + 8) with (ac_sp F + 120) by (clear; lia); exact R120)
                    ltac:(replace (ac_sp F + 112 + 16) with (ac_sp F + 128) by (clear; lia); exact R128)
                    ltac:(replace (ac_sp F + 112 + 24) with (ac_sp F + 136) by (clear; lia); exact R136)
                    ltac:(replace (ac_sp F + 112 + 32) with (ac_sp F + 144) by (clear; lia); exact R144)
                    ltac:(replace (ac_sp F + 112 + 40) with (ac_sp F + 152) by (clear; lia); exact R152)
                    ltac:(replace (ac_sp F + 112 + 48) with (ac_sp F + 160) by (clear; lia); exact R160)
                    ltac:(replace (ac_sp F + 112 + 56) with (ac_sp F + 168) by (clear; lia); exact R168)) as (jW & CW5).
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_frame.c8_cb8_26 _ _ _ R232) as (jX & CX5).
        assert (CY5 : rw_cells psegs m5 (ac_sp F + 360) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 jy]).
        { eapply rw_cells_transport; [exact CY| exact MU5| exact WM5|].
          cbn [disjoint_from cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add]. change (Z.of_nat 8) with 8. clear; lia. }
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_frame.pscratchA_munch26 F _ m4 m5 jW jX jy AOK S1SP T47 MU5 WM5 WINc);
          [| | | exact PSC4];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3; rewrite S1SP; assumption. }
      assert (PR05 : presFA AI F (winArmA F) m m5).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA;
          [| exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_frame.presFA_munch26 AI F _ m4 m5 RNG3 _ _ AOK S1SP HP4
                      (incl_appl _ (incl_refl _)) MU5 WM5 WINc)].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA;
          [| exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.presFA_armA_of_VA AI F m3 m4 (proj2 KS4))].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA;
          [exact PR1| exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.presFA_armA_of_VA AI F m1 m3 PR3)]. }
      assert (S360 : rw_cells psegs m5 (ac_sp F + 360) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (Z.of_N 26))]).
      { eapply rw_cells_transport; [| exact MU5| exact WM5|].
        - eapply (keepVA26 F m3 m4); [exact AOK| exact (proj2 KS4)| | exact SPZ| exact S47].
          eapply (keepVA26 F m1 m3); [exact AOK| exact PR3| exact C360| exact SPZ| exact S47].
        - cbn [disjoint_from cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add]. change (Z.of_nat 8) with 8. clear; lia. }
      (* ---- the call values are the model's ---- *)
      assert (IBY : Forall (fun b => 0 <= b < 256) inb) by exact IBY0.
      set (cut := Z.of_N ct) in *.
      assert (EF1 : map bv_unsigned (firstn (Z.to_nat cut) (to_bytes inb)) = zfirstn cut inb)
        by (unfold zfirstn; rewrite firstn_map; rewrite <- (to_bytes_unsigned26 inb IBY) at 2; unfold to_bytes; rewrite !firstn_map; reflexivity).
      assert (EF2 : map bv_unsigned (skipn (Z.to_nat cut) (to_bytes inb)) = zskipn cut inb)
        by (unfold zskipn; rewrite skipn_map; rewrite <- (to_bytes_unsigned26 inb IBY) at 2; unfold to_bytes; rewrite !skipn_map; reflexivity).
      assert (FB1 : Forall (fun b => 0 <= b < 256) (zfirstn cut inb)) by (unfold zfirstn; apply Forall_firstn26; exact IBY).
      assert (FB2 : Forall (fun b => 0 <= b < 256) (zskipn cut inb)) by (unfold zskipn; apply Forall_skipn26; exact IBY).
      assert (Eva : adler32_z_model 1 (map bv_unsigned (to_bytes inb)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_a inb)
        by (rewrite (to_bytes_unsigned26 inb IBY); apply adler26_agree; exact IBY).
      assert (Evc : crc32_z_model (A1 + 16) 0 (map bv_unsigned (to_bytes inb)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_c inb)
        by (rewrite (to_bytes_unsigned26 inb IBY); apply crc26_agree; exact IBY).
      assert (Eva1 : adler32_z_model 1 (map bv_unsigned (firstn (Z.to_nat cut) (to_bytes inb))) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_a1 inb cut)
        by (rewrite EF1; apply adler26_agree; exact FB1).
      assert (Eva2 : adler32_z_model 1 (map bv_unsigned (skipn (Z.to_nat cut) (to_bytes inb))) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_a2 inb cut)
        by (rewrite EF2; apply adler26_agree; exact FB2).
      assert (Evc1 : crc32_z_model (A1 + 16) 0 (map bv_unsigned (firstn (Z.to_nat cut) (to_bytes inb))) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_c1 inb cut)
        by (rewrite EF1; apply crc26_agree; exact FB1).
      assert (Evc2 : crc32_z_model (A1 + 16 + cut) 0 (map bv_unsigned (skipn (Z.to_nat cut) (to_bytes inb))) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_c2 inb cut)
        by (rewrite EF2; apply crc26_agree; exact FB2).
      assert (Rc1 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_c1 inb cut < 2^32)
        by (rewrite <- Evc1; apply crc32_z_model_range; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_calls.bytes_map_unsignedA26).
      assert (Rc2 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_c2 inb cut < 2^32)
        by (rewrite <- Evc2; apply crc32_z_model_range; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_calls.bytes_map_unsignedA26).
      assert (Evac : adler32_combine_model (adler32_z_model 1 (map bv_unsigned (firstn (Z.to_nat cut) (to_bytes inb))))
                       (adler32_z_model 1 (map bv_unsigned (skipn (Z.to_nat cut) (to_bytes inb)))) (zlength inb - cut)
                     = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_ac inb cut).
      { rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.CkZAgree.adler32_combine_agree, Eva1, Eva2.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_ac. rewrite LN. reflexivity. }
      assert (Evgen : crc32_combine_gen (zlength inb - cut) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_gen inb cut).
      { rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.CkZAgree.crc32_combine_gen_agree.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_gen. rewrite LN. reflexivity. }
      assert (Rgen : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_gen inb cut < 2^32).
      { rewrite <- Evgen. unfold crc32_combine_gen, crc32_combine_gen64.
        replace (zlength inb - cut <? 0) with false by (symmetry; apply Z.ltb_ge; clear - CTL; lia). apply x2nmodp_range_any. }
      assert (Evcc : crc32_combine (crc32_z_model (A1 + 16) 0 (map bv_unsigned (firstn (Z.to_nat cut) (to_bytes inb))))
                       (crc32_z_model (A1 + 16 + cut) 0 (map bv_unsigned (skipn (Z.to_nat cut) (to_bytes inb)))) (zlength inb - cut)
                     = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_cc inb cut).
      { rewrite Evc1, Evc2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.CkZAgree.crc32_combine_agree by exact Rc1.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_cc. rewrite LN. reflexivity. }
      assert (Evcg : crc32_combine_op (crc32_z_model (A1 + 16) 0 (map bv_unsigned (firstn (Z.to_nat cut) (to_bytes inb))))
                       (crc32_z_model (A1 + 16 + cut) 0 (map bv_unsigned (skipn (Z.to_nat cut) (to_bytes inb))))
                       (crc32_combine_gen (zlength inb - cut))
                     = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_cg inb cut).
      { rewrite Evc1, Evc2, Evgen, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.CkZAgree.crc32_combine_op_agree by (first [exact Rc1| exact (proj1 Rgen)]).
        reflexivity. }
      assert (Ra : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_a inb < 2^32)
        by (rewrite <- Eva; apply adler32_z_model_range; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_calls.bytes_map_unsignedA26).
      assert (Rc : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_c inb < 2^32)
        by (rewrite <- Evc; apply crc32_z_model_range; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_calls.bytes_map_unsignedA26).
      assert (Ra1 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_a1 inb cut < 2^32)
        by (rewrite <- Eva1; apply adler32_z_model_range; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_calls.bytes_map_unsignedA26).
      assert (Ra2 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_a2 inb cut < 2^32)
        by (rewrite <- Eva2; apply adler32_z_model_range; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_calls.bytes_map_unsignedA26).
      assert (Rac : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_ac inb cut < 2^32).
      { rewrite <- Evac. apply adler32_combine_model_range; apply adler32_z_model_ok;
          first [exact adler_ok_1 | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_calls.bytes_map_unsignedA26]. }
      assert (Rcc : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_cc inb cut < 2^32).
      { rewrite <- Evcc. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_calls.crc32_combine_range26;
          [rewrite Evc1; exact (proj1 Rc1)| rewrite Evc2; exact (proj1 Rc2)]. }
      assert (Rcg : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_cg inb cut < 2^32).
      { rewrite <- Evcg. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_calls.crc32_combine_op_range26;
          [rewrite Evc1; exact (proj1 Rc1)| rewrite Evc2; exact (proj1 Rc2)]. }
      assert (Eagb : Z.b2z ((adler32_z_model 1 (map bv_unsigned (to_bytes inb))
                               =? adler32_combine_model (adler32_z_model 1 (map bv_unsigned (firstn (Z.to_nat cut) (to_bytes inb))))
                                    (adler32_z_model 1 (map bv_unsigned (skipn (Z.to_nat cut) (to_bytes inb)))) (zlength inb - cut))
                            && (crc32_z_model (A1 + 16) 0 (map bv_unsigned (to_bytes inb))
                                =? crc32_combine (crc32_z_model (A1 + 16) 0 (map bv_unsigned (firstn (Z.to_nat cut) (to_bytes inb))))
                                     (crc32_z_model (A1 + 16 + cut) 0 (map bv_unsigned (skipn (Z.to_nat cut) (to_bytes inb)))) (zlength inb - cut))
                            && (crc32_z_model (A1 + 16) 0 (map bv_unsigned (to_bytes inb))
                                =? crc32_combine_op (crc32_z_model (A1 + 16) 0 (map bv_unsigned (firstn (Z.to_nat cut) (to_bytes inb))))
                                     (crc32_z_model (A1 + 16 + cut) 0 (map bv_unsigned (skipn (Z.to_nat cut) (to_bytes inb))))
                                     (crc32_combine_gen (zlength inb - cut))))%bool
                     = if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_agree inb cut then 1 else 0).
      { rewrite Evac, Evcc, Evcg, Eva, Evc. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_agree.
        rewrite !Z.eqb_refl. cbn [andb]. reflexivity. }
      (* ==== the tail (Pf.AU_A26_tail.tail26) ==== *)
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_tail.tail26 librep hp AI glob_shzA note_siteA_r2 acct_post_generic_r2A
                LRF LRV GSF ACIF ACIB F RNG RNG3 d d4 s m m5 _ inb ct (A1 + 16));
        [ exact AOK | exact S1SP | exact S1TOP | exact FP | exact FPK3 | exact DPOS | exact DTOP | exact NOK | exact NLE | exact NSK
        | exact RM | exact MC5 | exact PSL5 | exact PSC5 | exact PR05 | exact MF4 | exact DI4
        | rewrite LN; exact INL | rewrite LN; exact (proj2 CTL)
        | symmetry; exact LN | exact Eva | exact Evc | exact Eva1 | exact Eva2 | exact Evc1 | exact Evc2 | exact Evac | exact Evcc
        | exact Evgen | exact Evcg | exact Eagb
        | exact Ra | exact Rc | exact Ra1 | exact Ra2 | exact Rc1 | exact Rc2 | exact Rac | exact Rcc | exact Rgen | exact Rcg
        | exact S360 | exact R232 | exact R136 | exact R128 | exact FC3 ].
  Qed.
End Arm26AU.

(** ---- the row statement, RA-1 EDITION 2 (                , placed             ): taken AT THE AU INSTANCE
   librep := LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA, hp := LibRepA.hpA (         's
   Pf/AU_A21_proof.v form). cksum_AU26 stays at the free librep / hp; every Section hypothesis below is the same published
   statement taken at that instance (the composition discharges it there). ---- *)
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.

Section ArmAU26I.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.

  Hypothesis STAGE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.stage_siteAo_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis CKA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.CkCallA_r2.ck_callA_r2.
  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis acct_post_generic_r2A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_generic_r2A_stmt LIBA HPA AI glob_shzA.
  Hypothesis LRF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA LIBA.
  Hypothesis LRV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA LIBA.
  Hypothesis LRA : forall m d ps LA LBL b p A n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d = (p, n) :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena b ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h b -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t b ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks b -> LIBA m b ps LA LBL -> LIBA m d ps ((p, A, n) :: LA) LBL.
  Hypothesis GSF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis ACIF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_file_factA AI.
  Hypothesis ACIB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_buf_factA AI.
  Hypothesis GS_CK : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.CkCallA_r2.ck_tabsA m.
  Hypothesis Z26 : zstepD 26%N = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.op_checksum OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa.
  Hypothesis BK26 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 26%N.
  Hypothesis BKK26 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 26%N.

  Theorem AU_A26_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A26.AU_A26_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A26.AU_A26_stmt.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.arm_stmtAxB_of0; [exact BK26| exact BKK26|].
    eapply cksum_AU26; eassumption.
  Qed.
End ArmAU26I.

(** GS_CK at the composition's glob_shzA := D6A.GlobShzA.glob_shz_tabA: the three crc tables are rows of GlobShzA.ASAN_GLOBALS_A
    (whole granules, outside RELRO), so Sp/GlobInstA.glob_row_shz0 gives their zero shadow *)
Lemma gs_ck_globA : forall (m : mem), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.glob_shz_tabA m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.CkCallA_r2.ck_tabsA m.
Proof.
  intros m G. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.CkCallA_r2.ck_tabsA.
  split; [| split];
    (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.GlobInstA.glob_row_shz0;
       [exact G| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.GlobInstA.in_globs_tac| lia| reflexivity]).
Qed.
