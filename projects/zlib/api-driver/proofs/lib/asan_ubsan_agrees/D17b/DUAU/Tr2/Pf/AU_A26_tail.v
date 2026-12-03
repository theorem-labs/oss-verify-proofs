(*                      (             ): THE TAIL of arm 26 on the r2 ASan+UBSan pin, from au26_calls' hand-over (the note-1 call
   at dsl_note, ra = target_run+0x2438) to the arm's post: the three notes (Sites.note_siteA_r2), the walk pieces au26_n1 / n2
   between them, au26_l (+0x2480 -> +0x28d4 -> +0x35f0), and the accounting join (Sites.acct_post_r2.acct_post_generic_r2A).
   The 11-15 shape: Both D17b/Both/DUA/Sp/A26_tailA.v p26A_tailA l.304-470 (      unreplayed); the frame facts by ArmTopKitA's keeps
   (every note's post keeps presFA over winVA and every byte at or above sp). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc DeflateState InflateState.
Import -(notations) ZIface ZApiMisc DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure ASpPureL A26_modelA A26_linesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA ShadowA ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require VmCells VmRepA DState ArmSpecA DslMonad DslRunD DslZlibD DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_zfmts Printf_zconvs Printf_zlines26.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit RtCellsHeapA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_hsiteA A_ksiteS AFpZoneA ArmTopKitA A8_axA ArmKit25A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 acct_tailK_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A26_walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_libF AU_A21_lib AU_A26_frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(**     copy (11-15 Both DUA/Sp/A26_tailA.v l.84, over the AU note site's vnote_dA, the same text): what a note keeps *)
Lemma vnote_dA_keep26 : forall l (d : DS), let d' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l d in
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d + zlength l.
Proof.
  intros l d. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA. cbv zeta.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_terse d); [repeat split; reflexivity|].
  destruct (262144 <? _); repeat split; reflexivity.
Qed.

(** a graded frame of the model is an arm frame (A_ksiteS.mfA has ArmKit25A.mf's fields) *)
Lemma arm_frame_of_mfA26 : forall k (d d' : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA k d d' ->
  239 * k <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d'.
Proof.
  intros k d d' M HK. destruct M.
  apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_arm_frame k); [constructor; assumption| exact HK].
Qed.

(** cells at or above sp ride across a step that keeps every byte there *)
Lemma keep_ge_sp26 : forall (m m' : mem) sp A cs, rw_cells psegs m A cs -> wmono psegs m m' ->
  (forall a, sp <= a < 2^64 -> m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)) ->
  sp <= A -> rw_cells psegs m' A cs.
Proof.
  intros m m' sp A cs RC WM KP LA. pose proof (rw_cells_bound _ _ _ _ RC) as (B0 & B1).
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|]. intros x Hx.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep.
  split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd; rewrite (KP x ltac:(lia)); reflexivity| intros W; apply WM; exact W].
Qed.

(** s5's reload: slot 368 is F + 160 (the slot record's ta_dlen223) *)
Lemma slot368_26 : forall F (m : mem), pslotsA F m -> rw_cells psegs m (ac_s1 F + 368) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (ac_fr F + 160))].
Proof.
  intros F m (s & SC & _ & _ & _ & R4).
  assert (E : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_dlen223 s = ac_fr F + 160)
    by (clear - SC; unfold slots_ctxA in SC; cbv zeta in SC; repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in R4.
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4 map] in R4.
  destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_app psegs m _ [_] _) R4) as [R _].
  rewrite E in R. exact R.
Qed.

Local Ltac retpc26 X := rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even X)
  by (vm_compute; first [reflexivity| split; [discriminate| reflexivity]]).
Local Ltac lu26 := split; [lia| rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit by lia; reflexivity].

Section TailAU26.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt librep hp AI glob_shzA.
  Hypothesis acct_post_generic_r2A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_generic_r2A_stmt librep hp AI glob_shzA.
  Hypothesis LRF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA librep.
  Hypothesis LRV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA librep.
  Hypothesis GSF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis ACIF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_file_factA AI.
  Hypothesis ACIB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_buf_factA AI.

  (** the walk pieces' context from the arm's footprint *)
  Lemma ctx26 : forall F R D, actx_okA F -> ac_s1 F = ac_sp F ->
    ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> fpA F R -> 0 < D -> D + 8192 < 2^64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A26_walk.au26_ctx R (ac_sp F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE D.
  Proof.
    intros F R D AOK S1 TOP FP D0 DB.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    unfold ARM_STACK_A in ALS. pose proof FP as (FSTK & _ & FIMG & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A26_walk.au26_ctx, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG| lia| lia].
  Qed.

  (** the generic accounting tail with the loop's file written out at s1 = sp (one rewrite in a small goal;      in the
      tail's context the same rewrite took 2.1 s u) *)
  Lemma acct26 : forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (k : N) (d d4 : DS) (m0 m4 : mem)
      (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (rcv : Z)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ac_s1 F = ac_sp F ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA librep hp AI glob_shzA F RNG k d d4 m0 m4 s c rcv fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_goalA librep hp AI glob_shzA F RNG k d d4 m0 s rcv s0)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A)
            t0 t1 t2 s0 (wz (ac_sp F)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz rcv) (wz (ac_fr F + 160)) (wz (Z.of_N k))
            (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F))) (wz 1) s9 (wz (V_A F)) (wz (V_A F + 576))
            t3 t4 t5 t6)
         FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_GENERIC) fc None m4
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG k d d4 m0 m4 s c rcv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc S1 PRE.
    pose proof (acct_post_generic_r2A LRF LRV GSF ACIF ACIB F RNG k d d4 m0 m4 s c rcv
                  ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc PRE) as H.
    unfold arm_regsA in H. rewrite S1 in H. exact H.
  Qed.

  (** THE TAIL: from the note-1 call (au26_calls' hand-over, the call values as the model's) to the arm's post *)
  Lemma tail26 : forall (F : actxA) (RNG RNG5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d d4 : DS)
      (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (m m5 : mem) (c4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc)
      (inb : list Z) (ct : N) (D : Z) (s0 y5 y6 y7 y17 y28 y29 y30 y31 : word)
      (vn va vc va1 va2 vc1 vc2 vac vcc vgen vcg agb : Z) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) ->
    fpA F RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG5 ->
    0 < D -> D + 8192 < 2^64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_room d ->
    MemInvAc librep hp AI glob_shzA F RNG5 d4 s m5 c4 -> pslotsA F m5 -> pscratchA F m5 -> presFA AI F (winArmA F) m m5 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 0 d d4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d4 ->
    Z.of_N (lengthN inb) <= 8192 -> Z.of_N ct <= Z.of_N (lengthN inb) ->
    (* the call values as the model's (the hand-over carries them in the cks forms) *)
    vn = Z.of_N (lengthN inb) -> va = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_a inb ->
    vc = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_c inb ->
    va1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_a1 inb (Z.of_N ct) ->
    va2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_a2 inb (Z.of_N ct) ->
    vc1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_c1 inb (Z.of_N ct) ->
    vc2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_c2 inb (Z.of_N ct) ->
    vac = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_ac inb (Z.of_N ct) ->
    vcc = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_cc inb (Z.of_N ct) ->
    vgen = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_gen inb (Z.of_N ct) ->
    vcg = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_cg inb (Z.of_N ct) ->
    agb = (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_agree inb (Z.of_N ct) then 1 else 0) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_a inb < 2^32 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_c inb < 2^32 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_a1 inb (Z.of_N ct) < 2^32 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_a2 inb (Z.of_N ct) < 2^32 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_c1 inb (Z.of_N ct) < 2^32 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_c2 inb (Z.of_N ct) < 2^32 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_ac inb (Z.of_N ct) < 2^32 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_cc inb (Z.of_N ct) < 2^32 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_gen inb (Z.of_N ct) < 2^32 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_cg inb (Z.of_N ct) < 2^32 ->
    rw_cells psegs m5 (ac_sp F + 360) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz 26)] ->
    rw_cells psegs m5 (ac_sp F + 232) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz va1)] ->
    rw_cells psegs m5 (ac_sp F + 136) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz va2)] ->
    rw_cells psegs m5 (ac_sp F + 128) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz vgen)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG5
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.s26A_tailM inb ct d4) s
      (fun p s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG'
         (fun ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
            /\ arm_postA librep hp AI glob_shzA F 26 d m (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0
                 (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 26) (fst p) (snd p)) s' RNG' ms'') ms')
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A26_walk.AU26_RET_N1)
            (wz (ac_sp F)) (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) y5 y6 y7 s0 (wz (ac_sp F))
            (wz (V_A F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A26_walk.AU26_FMT1)
            (wz vn) (wz (Z.of_N ct)) (wz va) (wz vc) (wz agb) y17
            (wz vc) (wz vac) (wz vcc) (wz va) (wz vc1)
            (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F)))
            (wz vc2) (wz vcg) (wz (V_A F)) (wz (V_A F + 576))
            y28 y29 y30 y31)
         FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_note) fc None m5
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG RNG5 d d4 s m m5 c4 inb ct D s0 y5 y6 y7 y17 y28 y29 y30 y31 vn va vc va1 va2 vc1 vc2 vac vcc vgen vcg agb FR fc
           AOK S1SP S1TOP FP FPK5 D0 DB NOK NLE NSK ROOM MC5 PSL5 PSC5 PR05 MF4 DI4 NB CTL
           Evn Eva Evc Eva1 Eva2 Evc1 Evc2 Evac Evcc Evgen Evcg Eagb
           Ra Rc Ra1 Ra2 Rc1 Rc2 Rac Rcc Rgen Rcg S360 S232 S136 S128 FC.
    subst vn va vc va1 va2 vc1 vc2 vac vcc vgen vcg agb.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF23 & ATR).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR. unfold ARM_STACK_A in ALS.
    pose proof ROOM as (RM1 & RM2 & RM3).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_TICKS_MAX in RM2, RM3.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_out_bytes _ _ _ MF4) as MOB4.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_pc _ _ _ MF4) as MPC4.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_fe _ _ _ MF4) as MFE4.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG5 d4 s m5 c4) MC5)
      as (LA5 & LBL5 & errv5 & MO5).
    pose proof MO5 as (_ & _ & _ & _ & _ & HP5 & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.s1_top47A AI F RNG5 _ _ m5 HP5 S1TOP) as T47.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG5 RNG5 _ _ m5 AOKs HP5 FPK5 FP) as FP5.
    assert (NN : 0 <= Z.of_N (lengthN inb)) by lia.
    assert (CT0 : 0 <= Z.of_N ct) by lia.
    (* ==== note 1: "checksum n=%lu cut=%lu adler=%08lx crc=%08lx agree=%d\n" ==== *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.s26A_tailM.
    set (l1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.s26A_line1 inb (Z.of_N ct)).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_linesA.line26_1_ok inb (Z.of_N ct)) as (LL1 & LB1). fold l1 in LL1, LB1.
    assert (OB4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d4 + 239 < 2^63) by lia.
    set (agb := if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_agree inb (Z.of_N ct) then 1 else 0).
    assert (AGB : 0 <= agb <= 1) by (subst agb; destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_agree inb (Z.of_N ct)); lia).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (note_siteA_r2 F RNG5 d4 s m5 c4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_checksum_n l1
                [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu (Z.of_N (lengthN inb));
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu (Z.of_N ct);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_a inb);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_c inb);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i agb]
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A26_walk.AU26_FMT1 (ac_sp F) []).
      - exact AOKs.
      - exact FP5.
      - exact MC5.
      - exact SMF0.
      - exact SMF3.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A, ARM_STACK_A. lia.
      - unfold Prelim.zlength. cbn [List.length Z.of_nat]. lia.
      - clear - A32. Z.div_mod_to_equations. lia.
      - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil. lia.
      - vm_compute. reflexivity.
      - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA app].
        split; [lu26|]. split; [lu26|]. split; [lu26|]. split; [lu26|]. split; [lu26| exact I].
      - unfold l1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.s26A_line1, nl. fold agb.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zconvs.zline_checksum; lia.
      - vm_compute. reflexivity.
      - exact LL1.
      - exact LB1.
      - exact OB4.
      - exact FC. }
    cbv beta. intros [r6 d6] s6 RNG6 ms6 (FPK6 & PO6).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_postA in PO6.
    destruct PO6 as (n0 & n1 & n2 & n3 & n4 & n5 & n6 & n7 & n8 & n9 & n10 & n11 & n12 & n13 & n14 & FR6 & fc6 & m6 & -> & FC6 & ED6
                     & MC6 & PR56 & MU56 & WM56 & KP56).
    cbn [snd] in ED6. subst d6. cbn [fst snd]. cbn [snd] in MC6.
    set (d6 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l1 d4) in *.
    match type of MC6 with MemInvAc _ _ _ _ _ _ _ _ _ ?cc => set (c6 := cc) in * end.
    pose proof (vnote_dA_keep26 l1 d4) as (K1h & K1t & K1p & K1c & K1f & K1o). fold d6 in K1h, K1t, K1p, K1c, K1f, K1o.
    retpc26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A26_walk.AU26_RET_N1.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG6 d6 s6 m6 c6) MC6)
      as (LA6 & LBL6 & errv6 & MO6).
    pose proof MO6 as (_ & _ & _ & _ & _ & HP6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI6 & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK5 FPK6) as FPK06.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG6 RNG6 _ _ m6 AOKs HP6 FPK06 FP) as FP6.
    (* ==== +0x2438: note 2's arguments ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.implMDA_walk.
    { intros P HPw. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A26_walk.au26_n1;
        [ exact (ctx26 F RNG6 D AOK S1SP S1TOP FP6 D0 DB) | exact MI6
        | eapply keep_ge_sp26; [exact S232| exact WM56| exact KP56| lia]
        | eapply keep_ge_sp26; [exact S136| exact WM56| exact KP56| lia]
        | exact HPw ]. }
    (* ==== note 2: "  adler_z=%08lx a1=%08lx a2=%08lx comb=%08lx\n" ==== *)
    set (l2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.s26A_line2 inb (Z.of_N ct)).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_linesA.line26_2_ok inb (Z.of_N ct)) as (LL2 & LB2). fold l2 in LL2, LB2.
    assert (OB6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d6 + 239 < 2^63) by (rewrite K1o; unfold zlength in *; lia).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (note_siteA_r2 F RNG6 d6 s6 m6 c6 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_adler_z l2
                [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_a inb);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_a1 inb (Z.of_N ct));
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_a2 inb (Z.of_N ct));
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_ac inb (Z.of_N ct))]
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A26_walk.AU26_FMT2 (ac_sp F) []).
      - exact AOKs.
      - exact FP6.
      - exact MC6.
      - exact SMF0.
      - exact SMF3.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A, ARM_STACK_A. lia.
      - unfold Prelim.zlength. cbn [List.length Z.of_nat]. lia.
      - clear - A32. Z.div_mod_to_equations. lia.
      - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil. lia.
      - vm_compute. reflexivity.
      - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA app].
        split; [lu26|]. split; [lu26|]. split; [lu26|]. split; [lu26| exact I].
      - unfold l2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.s26A_line2, nl.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zlines26.zline_adler_z; lia.
      - vm_compute. reflexivity.
      - exact LL2.
      - exact LB2.
      - exact OB6.
      - exact FC6. }
    cbv beta. intros [r7 d7] s7 RNG7 ms7 (FPK7 & PO7).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_postA in PO7.
    destruct PO7 as (w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & w8 & w9 & w10 & w11 & w12 & w13 & w14 & FR7 & fc7 & m7 & -> & FC7 & ED7
                     & MC7 & PR67 & MU67 & WM67 & KP67).
    cbn [snd] in ED7. subst d7. cbn [fst snd]. cbn [snd] in MC7.
    set (d7 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l2 d6) in *.
    match type of MC7 with MemInvAc _ _ _ _ _ _ _ _ _ ?cc => set (c7 := cc) in * end.
    pose proof (vnote_dA_keep26 l2 d6) as (K2h & K2t & K2p & K2c & K2f & K2o). fold d7 in K2h, K2t, K2p, K2c, K2f, K2o.
    retpc26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A26_walk.AU26_RET_N2.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG7 d7 s7 m7 c7) MC7)
      as (LA7 & LBL7 & errv7 & MO7).
    pose proof MO7 as (_ & _ & _ & _ & _ & HP7 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI7 & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK06 FPK7) as FPK07.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG7 RNG7 _ _ m7 AOKs HP7 FPK07 FP) as FP7.
    (* ==== +0x2458: note 3's arguments ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.implMDA_walk.
    { intros P HPw. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A26_walk.au26_n2;
        [ exact (ctx26 F RNG7 D AOK S1SP S1TOP FP7 D0 DB) | exact MI7
        | eapply keep_ge_sp26; [eapply keep_ge_sp26; [exact S128| exact WM56| exact KP56| lia]| exact WM67| exact KP67| lia]
        | exact HPw ]. }
    (* ==== note 3: "  crc_z=%08lx c1=%08lx c2=%08lx comb=%08lx gen=%08lx op=%08lx\n" ==== *)
    set (l3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.s26A_line3 inb (Z.of_N ct)).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_linesA.line26_3_ok inb (Z.of_N ct)) as (LL3 & LB3). fold l3 in LL3, LB3.
    assert (OB7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d7 + 239 < 2^63) by (rewrite K2o, K1o; unfold zlength in *; lia).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (note_siteA_r2 F RNG7 d7 s7 m7 c7 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_crc_z l3
                [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_c inb);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_c1 inb (Z.of_N ct));
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_c2 inb (Z.of_N ct));
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_cc inb (Z.of_N ct));
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_gen inb (Z.of_N ct));
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.ck26_cg inb (Z.of_N ct))]
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A26_walk.AU26_FMT3 (ac_sp F) []).
      - exact AOKs.
      - exact FP7.
      - exact MC7.
      - exact SMF0.
      - exact SMF3.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A, ARM_STACK_A. lia.
      - unfold Prelim.zlength. cbn [List.length Z.of_nat]. lia.
      - clear - A32. Z.div_mod_to_equations. lia.
      - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil. lia.
      - vm_compute. reflexivity.
      - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA app].
        split; [lu26|]. split; [lu26|]. split; [lu26|]. split; [lu26|]. split; [lu26|]. split; [lu26| exact I].
      - unfold l3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A26_modelA.s26A_line3, nl.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zlines26.zline_crc_z; lia.
      - vm_compute. reflexivity.
      - exact LL3.
      - exact LB3.
      - exact OB7.
      - exact FC7. }
    cbv beta. intros [r8 d8] s8 RNG8 ms8 (FPK8 & PO8).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_postA in PO8.
    destruct PO8 as (v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11 & v12 & v13 & v14 & FR8 & fc8 & m8 & -> & FC8 & ED8
                     & MC8 & PR78 & MU78 & WM78 & KP78).
    cbn [snd] in ED8. subst d8. cbn [fst snd]. cbn [snd] in MC8.
    set (d8 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l3 d7) in *.
    match type of MC8 with MemInvAc _ _ _ _ _ _ _ _ _ ?cc => set (c8 := cc) in * end.
    retpc26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A26_walk.AU26_RET_N3.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG8 d8 s8 m8 c8) MC8)
      as (LA8 & LBL8 & errv8 & MO8).
    pose proof MO8 as (_ & _ & _ & _ & _ & HP8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI8 & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK07 FPK8) as FPK08.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG8 RNG8 _ _ m8 AOKs HP8 FPK08 FP) as FP8.
    (* ---- the frame facts at m8 ---- *)
    assert (PSL8 : pslotsA F m8).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.pslotsA_keepA AI F m7 m8 AOK S1SP T47 PR78).
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.pslotsA_keepA AI F m6 m7 AOK S1SP T47 PR67).
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.pslotsA_keepA AI F m5 m6 AOK S1SP T47 PR56 PSL5). }
    assert (PSC8 : pscratchA F m8).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.pscratchA_keepA AI F m7 m8 AOK S1SP T47 PR78).
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.pscratchA_keepA AI F m6 m7 AOK S1SP T47 PR67).
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.pscratchA_keepA AI F m5 m6 AOK S1SP T47 PR56 PSC5). }
    assert (PR08 : presFA AI F (winArmA F) m m8).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA;
        [| exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.presFA_armA_of_VA AI F m7 m8 PR78)].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA;
        [| exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.presFA_armA_of_VA AI F m6 m7 PR67)].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA;
        [exact PR05| exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.presFA_armA_of_VA AI F m5 m6 PR56)]. }
    assert (S368 : rw_cells psegs m8 (ac_sp F + 368) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (ac_fr F + 160))])
      by (rewrite <- S1SP; exact (slot368_26 F m8 PSL8)).
    assert (S360' : rw_cells psegs m8 (ac_sp F + 360) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz 26)]).
    { eapply keep_ge_sp26; [| exact WM78| exact KP78| lia].
      eapply keep_ge_sp26; [| exact WM67| exact KP67| lia].
      eapply keep_ge_sp26; [exact S360| exact WM56| exact KP56| lia]. }
    (* ---- the model side: the arm frame, dinv ---- *)
    assert (MF46 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 1 d4 d6)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_mf; [exact (proj2 LL1)| lia]).
    assert (MF67 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 1 d6 d7)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_mf; [exact (proj2 LL2)| rewrite K1c, K1f; lia]).
    assert (MF78 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 1 d7 d8)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_mf; [exact (proj2 LL3)| rewrite K2c, K2f, K1c, K1f; lia]).
    assert (MF08 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA (0 + 1 + 1 + 1) d d8).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.mfA_trans; [| exact MF78| lia| lia].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.mfA_trans; [| exact MF67| lia| lia].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.mfA_trans; [exact MF4| exact MF46| lia| lia]. }
    assert (DI8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d8).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_dinv; [exact (proj2 LL3)| exact OB7|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_dinv; [exact (proj2 LL2)| exact OB6|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_dinv; [exact (proj2 LL1)| exact OB4| exact DI4]. }
    (* ==== ret DSL_OK ; +0x2480: rc := 0, s5 := slot 368, s8 := 1, s6 := op ; the accounting tail ==== *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A26_walk.au26_l;
      [ exact (ctx26 F RNG8 D AOK S1SP S1TOP FP8 D0 DB) | exact MI8 | exact S368 | exact S360' | ].
    change (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A26_walk.AU26_ACCT)
      with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_GENERIC).
    change DSL_OK with 0.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono;
      [| intros ms'' H''; split; [exact FPK08| exact H'']].
    eapply (acct26 F RNG8 26%N d d8 m m8 s8 c8 0); [exact S1SP|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA.
    split; [exact AOK|]. split; [exact S1SP|]. split; [exact S1TOP|]. split; [exact FP8|].
    split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|].
    split; [lia|]. split; [cbn; lia|].
    split; [exact MC8|]. split; [exact PSL8|]. split; [exact PSC8|]. split; [exact PR08|].
    split; [exact DI8|].
    split; [eapply arm_frame_of_mfA26; [exact MF08| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX; lia]|].
    exact FC8.
  Qed.
End TailAU26.
