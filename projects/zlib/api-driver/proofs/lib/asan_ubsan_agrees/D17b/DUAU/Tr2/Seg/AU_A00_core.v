(*                       the CORE pieces of AU arm 0 (the AU arm frame facts the walk's premises need), in the style of
   sites/au acct_tailK_r2_proof.v's tail_slotsA / tail_rngA. Grown lemma by lemma toward info_A_r2_core (arm_stmtA 0). *)
From Stdlib Require Import Strings.String.   (* first: List's names (length, ...) below win *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame ShadowA StdioFilesA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_hsiteA A_zallocA ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a CalleeI6a CalleeF6a Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require PropExec Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A00_lib AU_A00_walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 report_siteGP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslZlibD KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require MState FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Op0_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require P_A00_line.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmTopKitA ASpPres AFpZoneA ArmReadA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require acct_post_r2 acct_tailK_r2 zlibVersion_seg_r2 zlibCompileFlags_seg_r2
  compressBound_seg_r2 dsl_u32_specA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure ASpPureL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslRunD DslZlibDA ZArmsGen DslPrimD DslMonad VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz z := (Z_to_bv 64 z).

Section CoreA0.
  Context {rc : runConstT}.
  Variable librep : mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj ->
                    list Z -> list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z) ->
                    list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z) -> Prop.

  (** the band slot arm 0 loads at +0x6ec (ld a1,224(s1)): run 2's last word (s1 + 176 + 6 * 8), ASpFrame.ta_kfffff =         *)
  Lemma au0_slotK : forall F m, pslotsA F m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 224) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz 0xfffff)].
  Proof.
    intros F m (s & SC & _ & R2 & _ & _).
    unfold slots_ctxA in SC. cbv zeta in SC.
    destruct SC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HK & _).
    unfold ASpFrame.wcells, ASpFrame.slotsA_run2 in R2. cbn [map] in R2.
    match type of R2 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ _ ?L =>
      assert (E : L = firstn 6 L ++ skipn 6 L) by (symmetry; apply firstn_skipn) end.
    rewrite E in R2. apply Startup_kit.rw_cells_app in R2. destruct R2 as [_ R2]. cbn [firstn skipn] in R2.
    rewrite HK in R2. unfold ASpFrame.A_KFFFFF in R2.
    match type of R2 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?A _ =>
      replace (ac_s1 F + 224) with A by (unfold ASpFrame.A_SLOT_RUN2; cbn; lia) end.
    exact R2.
  Qed.

  (** the footprint facts of arm 0's own walk: the band slot (s1 + 224, inside fpA's stack range [ac_lo, al_top)), V,
      the stack below sp down to the floor, the image *)
  Lemma au0_rngA : forall F RNG, actx_okA F -> ac_s1 F = ac_sp F ->
    ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ac_s1 F + 224) 8
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ac_lo F) (ac_sp F - ac_lo F)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (V_A F) A_V_SIZE.
  Proof.
    intros F RNG AOK ES TOP FP.
    destruct FP as (FP1 & _ & FIMG & _ & _ & FPV & _).
    destruct AOK as (_ & _ & A3 & _). unfold ARM_STACK_A in A3.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FP1| lia| lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FP1| lia| lia]|].
    split; [exact FIMG| exact FPV].
  Qed.
End CoreA0.

(* ===================================================================== *)
(** ** the invariant after the u32 walk (V's pc cell and dsl_u32's window below sp): 11-15 A_infoA.v l.793-860's pattern *)
(* ===================================================================== *)
Module AM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.
Module AH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.
Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.
Module AMI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.
Module NS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.
Module O0 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops.Op0_r2.
Module PAL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.P_A00_line.
Module KF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.
Module DB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.
Module W0 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A00_walk.
Module L0 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A00_lib.
Module TK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.
Module AFZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.
Module PRS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.

(* ===================================================================== *)
(** ** the r2 info line (Op0_r2.info_line_r2, image-free): length and bytes (P_A00_proof's info_line_r2_len / _bytes, restated
    here so that this file does not import the plain walk proof; udecZ's length as PA_model's udecZ_length) *)
(* ===================================================================== *)
Lemma au0_udigits_len : forall f v, (length (DB.udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [DB.udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma au0_udecZ_len : forall v, (1 <= length (DB.udecZ v) <= 24)%nat.
Proof.
  intros v. unfold DB.udecZ, DB.dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (DB.udigits_aux v 24) with (if v =? 0 then [] else DB.udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (au0_udigits_len 23 (v / 10)). lia.
Qed.
Lemma au0_line_len : forall slen, 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (O0.info_line_r2 slen) <= 239.
Proof.
  intros slen. pose proof (au0_udecZ_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m slen)) as L2.
  unfold O0.info_line_r2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength. rewrite !length_app.
  generalize dependent (DB.udecZ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m slen)). intros u L2.
  repeat match goal with
         | |- context [@length Z ?x] =>
             tryif is_var x then fail else (let n := eval vm_compute in (@length Z x) in change (@length Z x) with n)
         end.
  lia.
Qed.
Lemma au0_line_bytes : forall slen, Forall (fun ch => 0 <= ch < 256) (O0.info_line_r2 slen).
Proof.
  intros slen. unfold O0.info_line_r2.
  repeat first [apply KF.bytes_ok_app| apply KF.bytes_ok_udecZ| apply KF.bytes_ok_s| apply KF.bytes_ok_nil].
  all: vm_compute; repeat (apply Forall_cons; [split; [discriminate| reflexivity]|]); apply Forall_nil.
Qed.
(** a sub-range of a shz range is shz (11-15 A_infoA.v l.263 shz_subIA, AU ShadowA names) *)
Module SA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.
Lemma au0_shz_sub : forall m P len P' len', SA.shz psegs m P len -> 0 <= P -> P <= P' -> 0 < len' -> P' + len' <= P + len ->
  SA.shz psegs m P' len'.
Proof.
  intros m P len P' len' (r & RL & U) P0 L1 L2 L3.
  set (g0 := Z.shiftr P 3). set (gl := Z.shiftr (P + len - 1) 3).
  set (g0' := Z.shiftr P' 3). set (gl' := Z.shiftr (P' + len' - 1) 3).
  assert (EQ : g0 = P / 8 /\ gl = (P + len - 1) / 8 /\ g0' = P' / 8 /\ gl' = (P' + len' - 1) / 8).
  { subst g0 gl g0' gl'. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. repeat split. }
  destruct EQ as (E0 & El & E0' & El').
  assert (M1 : g0 <= g0') by (rewrite E0, E0'; apply Z.div_le_mono; lia).
  assert (M2 : gl' <= gl) by (rewrite El, El'; apply Z.div_le_mono; lia).
  assert (M3 : g0' <= gl') by (rewrite E0', El'; apply Z.div_le_mono; lia).
  assert (NL : Z.of_nat (SA.nshz P len) = gl - g0 + 1) by (unfold SA.nshz; fold g0 gl; rewrite Z2Nat.id; lia).
  assert (NL' : Z.of_nat (SA.nshz P' len') = gl' - g0' + 1) by (unfold SA.nshz; fold g0' gl'; rewrite Z2Nat.id; lia).
  exists (if gl' =? gl then r else 0). split.
  - destruct (Z.eqb_spec gl' gl) as [Eg|Eg]; [| left; reflexivity].
    destruct RL as [R0|(R1 & R2)]; [left; exact R0| right; split; [exact R1|]].
    rewrite El, El' in Eg. Z.div_mod_to_equations. lia.
  - unfold u8ro, SA.shadow_of in *. destruct U as (UA & UL & UB).
    unfold SA.shz_bytes in *. rewrite length_app, repeat_length in UL. cbn [length] in UL.
    split; [lia|]. split.
    { rewrite length_app, repeat_length. cbn [length]. lia. }
    intros i Hi. rewrite length_app, repeat_length in Hi. cbn [length] in Hi.
    replace (Z.shiftr P' 3 + SA.SHB + Z.of_nat i) with (Z.shiftr P 3 + SA.SHB + Z.of_nat (Z.to_nat (g0' - g0) + i)) by (fold g0 g0'; lia).
    rewrite (UB (Z.to_nat (g0' - g0) + i)%nat) by (rewrite length_app, repeat_length; cbn [length]; lia).
    assert (HN : (Nat.pred (SA.nshz P len) = Z.to_nat (gl - g0))%nat) by (clear - NL M1 M2 M3; lia).
    assert (HN' : (Nat.pred (SA.nshz P' len') = Z.to_nat (gl' - g0'))%nat) by (clear - NL' M3; lia).
    rewrite HN, HN'.
    destruct (Nat.lt_ge_cases i (Z.to_nat (gl' - g0'))) as [Li|Li].
    + rewrite nth_error_app1 by (rewrite repeat_length; clear - Li M1 M2 M3; lia).
      rewrite nth_error_app1 by (rewrite repeat_length; clear - Li; lia).
      rewrite !nth_error_repeat by (clear - Li M1 M2 M3; lia). reflexivity.
    + assert (Ei : i = Z.to_nat (gl' - g0')) by (clear - Li Hi HN' M3; lia). subst i.
      rewrite (nth_error_app2 (repeat (Z_to_bv 8 0) (Z.to_nat (gl' - g0')))) by (rewrite repeat_length; clear; lia).
      rewrite repeat_length, Nat.sub_diag. cbn [nth_error].
      destruct (Z.eqb_spec gl' gl) as [Eg|Eg].
      * rewrite nth_error_app2 by (rewrite repeat_length; clear - Eg M1 M2 M3; lia). rewrite repeat_length.
        replace (Z.to_nat (g0' - g0) + Z.to_nat (gl' - g0') - Z.to_nat (gl - g0))%nat with 0%nat by (clear - Eg M1 M2 M3; lia).
        reflexivity.
      * rewrite nth_error_app1 by (rewrite repeat_length; clear - Eg M1 M2 M3; lia).
        rewrite nth_error_repeat by (clear - Eg M1 M2 M3; lia). reflexivity.
Qed.

Lemma au0_cbm_range : forall n, 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m n < 2^64.
Proof.
  intros n. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
Qed.

Section MinvA0.
  Context {rc : runConstT}.
  #[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
  #[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
  #[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  (** the A_minvA Section hypotheses, word for word (=          's sites/au acct_post_r2 lr_frame_lawA .. aci_buf_factA) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (AM.lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (AM.lib_arenaA LA) a') /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
       /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
    AM.arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, AB.in_ranges (AMI.aci AI) a ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
         = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
       /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None ->
           wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv (AMI.aci AI)
    /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (AMI.aci AI)
    /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF + 1024 <= snd iv.

  (** V's place: in target_run's fake frame, in one of the two fake areas (11-15 A_infoA.v l.721 VPL) *)
  Lemma au0_vplA : forall F, actx_okA F ->
    (AddrAU.img_hi <= V_A F /\ V_A F + A_V_SIZE <= AB.KLS)
    \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= V_A F /\ V_A F + A_V_SIZE <= ATOP).
  Proof.
    intros F AOK.
    destruct AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA & (cf & INF & VSZ) & _).
    pose proof (FKA _ INF) as VBK. cbn [AB.ab_addr AB.ab_size] in VBK.
    unfold AB.ablk, AB.AIMG_HI in VBK. unfold AB.KLS in *.
    unfold V_A, A_V_OFF, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *. lia.
  Qed.

  (** after the u32 walk: V's pc cell (V + 16 .. + 24) and dsl_u32's window (sp - 48, sp) changed; the cursor moved to p *)
  Lemma au0_minv_u32 : forall F RNG (d : DS) s m m1 c LA LBL errv p,
    actx_okA F -> AM.MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    munch [(V_A F + 16, V_A F + 24); (ac_sp F - 48, ac_sp F)] m m1 -> wmono psegs m m1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m1 -> stk psegs m1 (ac_lo F) (ac_sp F) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT psegs m1 (V_A F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc c p) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_op_off d <= p <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d ->
    MemInvAc librep hp AI glob_shzA F RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_pc d p) s m1
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc c p)
    /\ presFA AI F (winVA F) m m1.
  Proof.
    intros F RNG d s m m1 c LA LBL errv p AOK MO MU WM MI1 ST1 V1 PR.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    fold (AM.LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & _).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    pose proof (au0_vplA F AOK) as VPL. unfold AB.KLS in VPL.
    set (W := [(V_A F + 16, V_A F + 24); (ac_sp F - 48, ac_sp F)]) in MU.
    assert (WA : AM.warmA F W []).
    { subst W. apply AM.warmA_cons_V; [lia| unfold A_V_SIZE; lia|].
      apply AM.warmA_cons_stk; [unfold ARM_STACK_A in *; lia| lia|]. apply AM.warmA_nil. }
    assert (DIMG : forall A0 n0, 0 <= A0 -> A0 + n0 <= AddrAU.img_hi -> 0 <= n0 -> disjoint_from W A0 n0).
    { intros A0 n0 H1 H2 H3. subst W. cbn [disjoint_from]. unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in VPL.
      repeat split; try exact I; lia. }
    assert (SO1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.stdout_file m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s)).
    { eapply (AH.stdout_file_munchA W m m1); [exact SO| exact MU| exact WM| |]; apply DIMG; lia. }
    assert (SZ1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m1 (ac_sp F) ARM_STACK_A).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0,
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, u8ro in *.
      eapply bytes_at_transport; [exact SZ0| exact MU|].
      rewrite repeat_length, AM.nshz_val by (unfold ARM_STACK_A in *; lia).
      subst W. cbn [disjoint_from]. rewrite AM.shadow_of_div.
      unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *.
      clear - VPL ALO ALS AR A32 AAB AB47.
      repeat split; try exact I; Z.div_mod_to_equations; lia. }
    assert (INV : In (AB.mkABlock (AB.ABFake cf) (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf))
                     (AM.LBa F LA LBL)) by (apply AM.In_LBa_fk; exact INF).
    assert (SCR1 : scratch_okA m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_pc d p) LA).
    { eapply (AH.scratch_okA_munchA W m m1 d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_pc d p) LA);
        [exact SCR| reflexivity| exact MU| exact WM| | | | |].
      1-4: apply DIMG; lia.
      intros [[pb A0] k] Hb. unfold ab3_addr, ab3_size. cbn [fst snd].
      assert (INH : In (to_ablock (pb, A0, k)) (AM.LBa F LA LBL))
        by (apply AM.In_LBa_l; apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (AMI.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INH INV ltac:(discriminate)) as DB.
      pose proof (AMI.AI_block_bounds AI _ _ _ _ _ _ HP INH) as (BB1 & BB2 & BB3).
      cbn [AB.ab_addr AB.ab_size to_ablock fst snd] in DB, BB1, BB2, BB3.
      subst W. cbn [disjoint_from]. unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *.
      repeat split; try exact I; lia. }
    split.
    - apply (AM.minvc_close_armA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
               F RNG d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_pc d p) s s m m1 W [] c
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc c p) LA LBL errv MO AOKs MU WM WA);
        [ intros iv [] | exact MI1 | exact ST1 | exact SO1 | reflexivity | exact SZ1 | exact SCR1 | exact V1
        | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A00_lib.vm_rel_set_pcA; exact REL
        | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A00_lib.vm_wf_sd_pcA; [exact WF| exact PR] | .. ];
        try reflexivity; destruct c; reflexivity.
    - exact (AM.presF_armA AI F RNG s LA LBL m m1 W [] HP AOKs MU WM WA (fun iv H => match H with end)).
  Qed.

  (** (11-15 A_infoA.v l.304 stk_wmonoIA, restated) *)
  Lemma au0_stk_wmonoA : forall (m m' : mem) lo hi, stk psegs m lo hi -> AddrAU.img_hi <= lo -> wmono psegs m m' ->
    stk psegs m' lo hi.
  Proof.
    intros m m' lo hi (S0 & S1 & S2) HI WM. split; [exact S0|]. split; [exact S1|]. intros a Ha.
    destruct (S2 a Ha) as (W0 & _). pose proof (WM _ W0) as W1. split; [exact W1|].
    assert (A0 : bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = a)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned; lia).
    rewrite ref_wview_overlay in W1 by lia. rewrite ref_mrd_overlay by lia.
    destruct (m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)) as [b|]; [exists b; reflexivity| contradiction].
  Qed.

  (** the invariant after the strlen interceptor (11-15 A_infoA.v strlen_closeA, at sp = ac_sp F: r2 has no dsl_step frame):
      it changed only [sp - 4096, sp) and that window's shadow *)
  Lemma au0_strlen_closeA : forall F RNG (d : DS) s m m' c LA LBL errv,
    actx_siteA F -> AM.MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out (ac_sp F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK) m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m' (ac_sp F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK ->
    (forall x, m x <> None -> m' x <> None) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
    MemInvAc librep hp AI glob_shzA F RNG d s m' c /\ presFA AI F (winVA F) m m'
    /\ munch [(ac_sp F - 4096, ac_sp F);
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_sp F - 4096),
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_sp F - 4096) + 512)] m m'
    /\ wmono psegs m m'.
  Proof.
    intros F RNG d s m m' c LA LBL errv AOK MO AG SZ' GR MI'.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    fold (AM.LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    unfold ARM_STACK_A in *.
    set (sp := ac_sp F) in *.
    assert (S8 : sp mod 8 = 0) by (subst sp; clear - A32; Z.div_mod_to_equations; lia).
    assert (SHS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 4096)
                  = (sp - 4096) / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) by apply AM.shadow_of_div.
    set (W := [(sp - 4096, sp);
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 4096),
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 4096) + 512)]).
    assert (MU : munch W m m').
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.agree_out_munch _ m m' AG) as X.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out,
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.fr_ivs in X.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in X.
      rewrite AM.nshz_val in X by lia. replace (sp - 4096 + 4096) with sp in X by lia.
      replace ((sp - 1) / 8 - (sp - 4096) / 8 + 1) with 512 in X by (clear - S8; Z.div_mod_to_equations; lia).
      exact X. }
    assert (WM : wmono psegs m m') by (apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.wmono_grow psegs); exact GR).
    assert (WA : AM.warmA F W []).
    { subst W. apply AM.warmA_cons_stk; [subst sp; lia| subst sp; lia|].
      apply AM.warmA_cons_stksh; [| |apply AM.warmA_nil]; rewrite ?SHS, !AM.shadow_of_div; subst sp;
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *; clear - A32 ALS ALO AR; Z.div_mod_to_equations; lia. }
    assert (DIMG : forall A0 n0, 0 <= A0 -> A0 + n0 <= AddrAU.img_hi -> 0 <= n0 -> disjoint_from W A0 n0).
    { intros A0 n0 H1 H2 H3. subst W. cbn [disjoint_from]. rewrite SHS. subst sp.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *.
      repeat split; try exact I; Z.div_mod_to_equations; lia. }
    assert (DBLK : forall A0 n0, AB.ablk A0 (A0 + n0) -> 0 <= n0 -> disjoint_from W A0 n0).
    { intros A0 n0 H1 H2. unfold AB.ablk, AB.KLS, AB.AIMG_HI in H1.
      subst W. cbn [disjoint_from]. rewrite SHS. subst sp. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *.
      repeat split; try exact I; Z.div_mod_to_equations; lia. }
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as VBK. cbn [AB.ab_addr AB.ab_size] in VBK.
    assert (V' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT psegs m' (V_A F) c).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|].
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vcells_size.
      apply DBLK; [| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE; lia].
      eapply AB.ablk_sub; [exact VBK| |];
        unfold V_A, A_V_OFF, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE in *; lia. }
    split.
    { apply (AM.minvc_close_armA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
               F RNG d d s s m m' W [] c c LA LBL errv MO AOK MU WM WA).
      - intros iv [].
      - exact MI'.
      - exact (au0_stk_wmonoA m m' _ _ STK ltac:(lia) WM).
      - eapply (AH.stdout_file_munchA W m m'); [exact SO| exact MU| exact WM| |]; apply DIMG; lia.
      - reflexivity.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, u8ro in SZ0, SZ' |- *.
        eapply (AH.bytes_at_zero_patchA m m' W); [exact SZ0| exact SZ'| exact MU|].
        intros x Hx Hn. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, ARM_STACK_A in Hx, Hn |- *.
        rewrite AM.nshz_val in Hx, Hn by lia. rewrite !AM.shadow_of_div in Hx, Hn.
        subst W. cbn [outside]. rewrite SHS. subst sp. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *.
        repeat split; try exact I; Z.div_mod_to_equations; lia.
      - eapply (AH.scratch_okA_munchA W m m' d d LA); [exact SCR| reflexivity| exact MU| exact WM| | | | |].
        1-4: apply DIMG; lia.
        intros b Hb. pose proof (AM.blkA_range AI _ _ _ F LA LBL m b HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb))
          as (BK & BS & BT).
        apply DBLK; [exact BK| lia].
      - exact V'.
      - exact REL.
      - exact WF.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity. }
    split; [exact (AM.presF_armA AI F RNG s LA LBL m m' W [] HP AOK MU WM WA (fun iv H => match H with end))|].
    split; [exact MU| exact WM].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** strlen(the version string) through the interceptor at sp = ac_sp F: CalleeF6a.strlen_run6aF's premises from the
      invariant and the string's ROM facts (11-15 A_infoA.v l.450-492 strlen_okA_ofA; the 11-15 names ZSTRS_A / zstr_okA /
      rslackA / GS_STR / RTSL kept word for word, with r2 values: the r2 AU version string AddrAU.d_zutil____str__9, "1.4") *)
  (* ------------------------------------------------------------------ *)
  Definition rslackA (A : Z) (n : nat) : list byte :=
    map (fun i => match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (A + Z.of_nat i)) with
                  | Some b => b | None => Z_to_bv 8 0 end) (seq 0 n).
  Lemma rslackA_length : forall A n, length (rslackA A n) = n.
  Proof. intros. unfold rslackA. rewrite length_map, length_seq. reflexivity. Qed.

  (** the asan_globals rows arm 0 reads: the version string "1.4" (4 bytes with its NUL) *)
  Definition ZSTRS_A : list (Z * Z) := [(AddrAU.d_zutil____str__9, 4)].

  Definition zstr_okA (m : mem) (P : Z) (str : list Z) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m P
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes str ++ Z_to_bv 8 0 :: rslackA (P + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength str + 1) 7)
    /\ ~ In (Z_to_bv 8 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes str) /\ Forall (fun b => 0 <= b < 256) str.

  (** the image globals' shadow over those rows, and the strlen interceptor's runtime slots (11-15 A_infoA l.372 / l.375) *)
  Hypothesis GS_STR : forall m P n, glob_shzA m -> In (P, n) ZSTRS_A ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz psegs m P n
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m P n.
  Hypothesis RTSL : forall L RNG st LB m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeI6a.rt_real_slots m.

  Lemma zstrs_rangeA : forall P n, In (P, n) ZSTRS_A -> AddrAU.img_lo <= P /\ 1 <= n /\ P + n + 8 <= AddrAU.img_hi /\ P mod 32 = 0.
  Proof. intros P n H. unfold ZSTRS_A in H. cbn [In] in H. destruct H as [H|[]]. injection H as <- <-. lia. Qed.

  (** the version string in the AU image's ROM, with strlen's slack (11-15 A_infoA.v l.230 zver_romA) *)
  Lemma au0_zver_romA : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m ->
    zstr_okA m AddrAU.d_zutil____str__9 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zlibVersion_m
    /\ In (AddrAU.d_zutil____str__9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zlibVersion_m + 1) ZSTRS_A.
  Proof.
    intros m MI. split; [split; [| split]|].
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.ro_bytes_at; [exact MI| lia| vm_compute; intros H; discriminate H
                             | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Image.ro_bytes_b_sound; vm_compute; reflexivity].
    - cbv; intros H; decompose [or] H; try discriminate; contradiction.
    - cbv; repeat first [apply Forall_nil| apply Forall_cons; [split; [discriminate| reflexivity]|]].
    - unfold ZSTRS_A. left. reflexivity.
  Qed.

  (** CalleeF6a.strlen_run6aF's premises at sp (A_tr_IA.strlen_okA's list, r2 AU names) *)
  Definition au0_strlen_preA (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (sp s : Z) (str slack : list byte) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (Z_to_bv 64 s) (length str + S (length slack))
      = Some (str ++ Z_to_bv 8 0 :: slack)
    /\ ~ In (Z_to_bv 8 0) str
    /\ (- (s + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack)
    /\ 0 <= s /\ s + Z.of_nat (length str) + 1 + Z.of_nat (length slack) < 2 ^ 64
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m s (Z.of_nat (length str) + 1)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m s (Z.of_nat (length str) + 1)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeI6a.rt_real_slots m
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK
    /\ sp <= 2 ^ 47
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK)
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK
    /\ (s + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK \/ sp <= s)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (addr! (AddrAU.img_hi - AddrAU.img_lo))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK)
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG s (Z.of_nat (length str) + 1 + Z.of_nat (length slack))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG s (Z.of_nat (length str) + 1).

  Lemma au0_strlen_okA : forall F RNG (d : DS) s m c LA LBL errv P str,
    actx_siteA F -> fpA F RNG -> AM.MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    zstr_okA m P str -> In (P, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength str + 1) ZSTRS_A ->
    au0_strlen_preA RNG m (ac_sp F) P (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes str)
      (rslackA (P + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength str + 1) 7).
  Proof.
    intros F RNG d s m c LA LBL errv P str AOK FP MO (BA & NN & FB) IN.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    fold (AM.LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & AFR & ABUF & ATOPF & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    pose proof (zstrs_rangeA P _ IN) as (PR1 & PR2 & PR3 & PR4).
    destruct (GS_STR m P (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength str + 1) GLOB IN) as (SHZ & AW).
    assert (LS : Z.of_nat (length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes str)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength str)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; rewrite length_map; reflexivity).
    pose proof (rslackA_length (P + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength str + 1) 7) as LK.
    pose proof (RTSL _ _ _ _ _ HP) as RS.
    unfold au0_strlen_preA.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
    split.
    { assert (E : (length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes str)
                   + S (length (rslackA (P + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength str + 1) 7)))%nat
                  = length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes str ++ Z_to_bv 8 0
                              :: rslackA (P + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength str + 1) 7))
        by (rewrite length_app; reflexivity).
      rewrite E. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_rdn psegs m P _ 0 _ BA (le_n _)) as R.
      cbn [skipn] in R. rewrite firstn_all, Z.add_0_r in R. exact R. }
    rewrite LS, LK. change (Z.of_nat 7) with 7.
    unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *.
    split; [exact NN|].
    split; [pose proof (Z.mod_pos_bound (- (P + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength str + 1)) 8 ltac:(lia)); lia|].
    split; [lia|]. split; [lia|].
    split; [exact SHZ|]. split; [exact AW|]. split; [exact RTC|]. split; [exact RS|].
    split; [exact MI|]. split; [lia|]. split; [lia|].
    split. { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in *.
             eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m (ac_sp F - 131072) 131072);
               [| | | | | exact SZ0]; lia. }
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.stk_mapped; [exact STK| | |]; lia. }
    split; [left; lia|].
    split; [exact FIMG|].
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]. }
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG| lia| lia]. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMGS| |];
      rewrite ?AM.shadow_of_div, ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB; Z.div_mod_to_equations; lia.
  Qed.

  (** the AU note site (         's sites/au note_siteA_r2, unopened: R3 /     ) *)
  Hypothesis NSITE : NS.note_siteA_r2_stmt librep hp AI glob_shzA.

  (** arm 0's call of the note site (11-15 A_infoA NOTE0 for r2): the format .str.37 "info flags=%08lx cbound=%lu\n",
      a2 = flags, a3 = compressBound(slen); no stacked argument *)
  Lemma au0_noteA : forall F2 RNG (d : DS) s m c (sl sp : Z)
      (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    actx_siteA F2 -> fpA F2 RNG -> MemInvAc librep hp AI glob_shzA F2 RNG d s m c ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F2) (ac_fk F2) 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F2) (ac_fk F2) 3 ->
    ac_sp F2 - ARM_STACK_A + NS.NOTE_STACK_A <= sp -> sp <= ac_sp F2 -> sp mod 16 = 0 ->
    0 <= sl < 2^20 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d + 239 < 2^63 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.znote OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa (O0.info_line_r2 sl) d) s
      (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F2) RNG RNG'
                            /\ NS.note_postA librep hp AI glob_shzA F2 d c (O0.info_line_r2 sl) m sp x1 x8 x9 x18 x19 x20 x21
                                 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz sp) (wz (ac_gp F2)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A)
            x5 x6 x7 x8 x9 (wz (V_A F2)) (wz W0.AU0_FMT)
            (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zlibCompileFlags_m)
            (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m sl)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
            x25 x26 x27 x28 x29 x30 x31)
         FR (wz NS.A_DSL_NOTE) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F2 RNG d s m c sl sp x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MC SF0 SF3 SPL SPH S16 SLR OB FRM.
    pose proof (au0_cbm_range sl) as CBR.
    assert (FLR : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zlibCompileFlags_m < 2^32)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zlibCompileFlags_m; lia).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). pose proof (@ATOP_lo rc) as AL.
    unfold ARM_STACK_A, NS.NOTE_STACK_A in *.
    eapply (NSITE F2 RNG d s m c PAL.ZF_info_r2 (O0.info_line_r2 sl)
              [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zlibCompileFlags_m;
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m sl)]
              W0.AU0_FMT sp [] x1 x5 x6 x7 x8 x9
              (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zlibCompileFlags_m)
              (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m sl))
              x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc);
      [ exact AOK | exact FP | exact MC | exact SF0 | exact SF3 | exact SPL
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; lia | exact S16
      | cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil; lia
      | vm_compute; reflexivity
      | cbn [NS.args_staticA app NS.arg_staticA]
      | unfold O0.info_line_r2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.nl; apply PAL.zline_info_r2; [exact FLR| exact CBR]
      | vm_compute; reflexivity
      | apply au0_line_len
      | apply au0_line_bytes
      | exact OB | exact FRM ].
    split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]|].
    split; [split; [exact CBR| rewrite unsigned_lit by lia; reflexivity]| exact I].
  Qed.

  (** the program's place for the u32 read (AVfr_lib.vrd_factsA's buffer argument, at actx_okA: the input buffer block's
      AI_block facts with IB1..IB3; vrd_factsA's spctx_okA is not needed): below the floor, in the footprint, its shadow too *)
  Lemma au0_prog_factsA : forall F RNG (d : DS) s m c,
    actx_okA F -> MemInvAc librep hp AI glob_shzA F RNG d s m c ->
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog c + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len c <= ac_lo F
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog c)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len c)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (SA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog c))
         (Z.of_nat (SA.nshz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog c) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len c))).
  Proof.
    intros F RNG d s m c AOK MC PLP.
    destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & _).
    pose proof REL as (E1 & E2 & _).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (BUFF : exists Ab nb, ab3_addr (ac_buf F) = Ab /\ ab3_size (ac_buf F) = nb
                   /\ AB.ablk Ab (Ab + nb) /\ Ab + nb <= ATOP /\ Ab mod 16 = 0
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG Ab nb
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad Ab)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (nb + 7))).
    { clear - HP HbL. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
      assert (INH : In (AB.mkABlock (AB.ABHeap pb) Ab nb) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
      pose proof (AMI.AI_block AI _ _ _ _ _ pb Ab nb HP INH) as (NB & (ABK & N0 & ATP & A16) & BRNG & BSRNG & _).
      exists Ab, nb. exact (conj eq_refl (conj eq_refl (conj ABK (conj ATP (conj A16 (conj BRNG BSRNG)))))). }
    destruct BUFF as (Ab & nb & EAb & Enb & ABK & ATP & A16 & BRNG & BSRNG).
    rewrite EAb in IB1, IB3. rewrite Enb in IB3.
    unfold AB.ablk, AB.KLS, AB.AIMG_HI in ABK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in IB2, IB3, E2, PLP.
    split; [rewrite E1, E2; clear - IB1 IB2 IB3 ATP ABK ALO AR; lia|].
    split.
    { rewrite E1, E2. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact BRNG| clear - IB1 IB2 IB3; lia| clear - IB1 IB2 IB3; lia]. }
    rewrite E1, E2. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact BSRNG| |];
      clear - ABK A16 IB1 IB2 IB3 ATP PLP;
      rewrite ?AM.nshz_val by lia; rewrite ?AM.shadow_of_div;
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen, SA.SHB;
      rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
  Qed.

  (** the version string's length, 3 ("1.4"), where a site premise names it *)
  Local Ltac zl3 := change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zlibVersion_m) with 3.

  (** the AU report site (my          report_siteGP_r2, unopened: R3 /     ; placed l0bi) *)
  Hypothesis RSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.report_siteGP_r2.report_siteGP_r2_stmt librep hp AI glob_shzA.

  (** arm 0's call of the report site after strlen (11-15 A_infoA l.896's RSITE call for r2): what = "  version" (.str.38),
      rc 0, p = zlibVersion_m at .str.9 of zutil.c, n = its length *)
  Lemma au0_reportA : forall F2 RNG (d : DS) s m c (sp : Z)
      (x1 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    actx_siteA F2 -> fpA F2 RNG -> MemInvAc librep hp AI glob_shzA F2 RNG d s m c ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F2) (ac_fk F2) 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F2) (ac_fk F2) 3 ->
    ac_sp F2 - ARM_STACK_A + NS.NOTE_STACK_A <= sp -> sp <= ac_sp F2 -> sp mod 16 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d + 239 < 2^63 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.zreport OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa (DB.s "  version"%string) 0
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zlibVersion_m d) s
      (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F2) RNG RNG'
         /\ NS.note_postA librep hp AI glob_shzA F2 d c
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.report_line (DB.s "  version"%string) 0
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zlibVersion_m) m sp
              x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz sp) (wz (ac_gp F2)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A)
            x5 x6 x7 x8 x9 (wz (V_A F2)) (wz W0.AU0_STR_VERSION) (wz 0) (wz AddrAU.d_zutil____str__9)
            (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zlibVersion_m))
            x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.report_siteGP_r2.A_DSL_REPORT) fc None m
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F2 RNG d s m c sp x1 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MC SF0 SF3 SPL SPH S16 OB FRM.
    destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA _ RNG _ s m _) MC) as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _ & _ & _ & _ & _ & _ & GLOB & _).
    pose proof (au0_zver_romA m MI) as ((BA & NN & FB) & IN).
    destruct (GS_STR m _ _ GLOB IN) as (SHZ & _).
    pose proof FP as (_ & _ & FIMG & FIMGS & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zlibVersion_m)
      with 3 in *.
    unfold ARM_STACK_A, NS.NOTE_STACK_A in *.
    eapply (RSITE F2 RNG d s m c (DB.s "  version"%string) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zlibVersion_m
              W0.AU0_STR_VERSION AddrAU.d_zutil____str__9 0 sp (wz 0)
              x1 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc);
      [ exact AOK | exact FP | exact MC | exact SF0 | exact SF3 | exact SPL | exact SPH | exact S16
      | vm_compute; reflexivity
      | vm_compute; intros Hc; discriminate Hc
      | lia
      | rewrite unsigned_lit by lia; reflexivity
      | exact FB
      | exact (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app psegs _ _ _ _) BA))
      | zl3; eapply au0_shz_sub; [exact SHZ| lia| lia| lia| lia]
      | lia | zl3; lia | zl3; left; lia
      | zl3; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG| lia| lia]
      | zl3; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMGS| |];
          unfold SA.shadow_of, SA.nshz, SA.SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          Z.div_mod_to_equations; lia
      | exact OB | exact FRM ].
  Qed.

  (* ===================================================================== *)
  (** ** THE COMPOSITION (      DP/Tr2/Pf/P_A00_proof.info_r2_core's route, AU vocabulary) *)
  (* ===================================================================== *)
  (** the strlen interceptor's run (CalleeF6a.strlen_run6aF, my AsanCalleeF6a.strlen_run6aF_ok) in AU_A00_walk.au0_s6's form *)
  Hypothesis strlen_run6aF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.strlen_run6aF.

  Lemma au0_strlen_runA : forall RNG m sp S1 vA
      (x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word) FR fc,
    au0_strlen_preA RNG m sp AddrAU.d_zutil____str__9
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zlibVersion_m)
      (rslackA (AddrAU.d_zutil____str__9 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zlibVersion_m + 1) 7) ->
    0 <= sp < 2^64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.strlenF_post (wz W0.AU0_RET_STRLEN) (wz sp) x3 x4
         x8 (wz S1) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zlibVersion_seg_r2.A_ZVERSION) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 FR fc m
         (Z.of_nat (length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zlibVersion_m))))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz W0.AU0_RET_STRLEN) (wz sp) x3 x4 x5 x6 x7 x8 (wz S1)
            (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zlibVersion_seg_r2.A_ZVERSION)
            x11 x12 x13 x14 x15 x16 x17 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zlibVersion_seg_r2.A_ZVERSION)
            x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
         FR (wz AddrAU.f___interceptor_trampoline_strlen) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros RNG m sp S1 vA x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 FR fc
           (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19) SPR.
    change psegs with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
    eapply strlen_run6aF; rewrite ?unsigned_lit by lia.
    all: try first [ exact H2 | exact H3 | exact H4 | exact H5 | exact H6 | exact H7 | exact H8 | exact H9 | exact H10
                   | exact H11 | exact H12 | exact H13 | exact H14 | exact H15 | exact H16 | exact H17 | exact H18 | exact H19
                   | reflexivity ].
    exact H1.
  Qed.

  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  (**      the row's op-0 model is ZArmsGen.op_info_r2 *)
  Hypothesis Z0 : zstepD 0%N = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.op_info_r2 (St:=OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (ptr:=aptrA)
                                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa.
  (** the walk's call sites (R3 /     , as AU_A00_walk's Section hypotheses) and the accounting tail's arm-level corollary *)
  Hypothesis zlibVersion_seg_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zlibVersion_seg_r2.zlibVersion_seg_r2_stmt.
  Hypothesis zlibCompileFlags_seg_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zlibCompileFlags_seg_r2.zlibCompileFlags_seg_r2_stmt.
  Hypothesis compressBound_seg_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.compressBound_seg_r2.compressBound_seg_r2_stmt.
  Hypothesis dsl_u32_specA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u32_specA_r2.dsl_u32_specA_r2_stmt.
  Hypothesis acct_post_generic_r2A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_generic_r2A_stmt librep hp AI glob_shzA.

  Theorem info_A_r2_core : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA 0%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK ES1 TOP FP [c MC] PSL PSCR DI ROOM RSV NOK NLE NSK NB0 -> -> -> -> FRM.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof ROOM as ((RPC & RTK & ROB) & RPL).
    destruct (au0_prog_factsA F RNG d s m c AOK MC RPL) as (PLO & RPR & RPRS).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG d s m c AOKs MC RPL)
      as (WFC & PRE & PB & SHB0 & SZV & SZP & RVV & RP & VIM' & PL).
    destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOPA & FKR & FKA & VFK & SMF3 & U2 & U1 & RV & VIM
                       & VAB & SMF0 & SMF2 & ATR).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    pose proof (au0_rngA F RNG AOK ES1 TOP FP) as (R224 & RSTK & RIMG & RVA).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (au0_slotK F m PSL) as C224.
    pose proof (proj1 (TK.v_below_spA F AOK)) as VB.
    pose proof (TK.s1_top47A AI F RNG _ _ m HP TOP) as T47.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vw_cur _ WF) as CUR.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    set (P := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d)) in *.
    (* ==== the model: bindD (zstepD 0) accountD; op_info_r2's dsl_u32 ==== *)
    apply AH.implMDA_bindD_cps.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 0%N d)
      with (zstepD 0%N d).
    rewrite Z0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.op_info_r2.
    eapply (AH.implMDA_run_bind RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u32 L0.u32DA);
      [intros st0; apply L0.dsl_u32_runA|].
    destruct (L0.u32DA_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (UV & UD).
    fold P in UV, UD. rewrite UV, UD. cbv beta zeta.
    (* the cursor after the read *)
    pose proof PRE as (_ & _ & _ & _ & _ & PCFE & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.u32_bounds
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_frame_end c) P (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_pc c) PCFE)
      as (_ & UB).
    assert (PCB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_op_off d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.u32_pc c P
                  <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.u32_pc; rewrite E3, E5 in UB |- *; lia).
    assert (PCB' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.u32_pc c P)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.u32_pc; rewrite E3, E5 in UB |- *; lia).
    (* ==== the machine: target_run+0x6d4 .. the note's call (AU_A00_walk.au0_h) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    unfold arm_regsA. change (A_ARM_ENTRY 0) with W0.AU0_ENTRY.
    eapply (W0.au0_h zlibVersion_seg_r2 zlibCompileFlags_seg_r2 compressBound_seg_r2 dsl_u32_specA_r2 _ RNG (ac_sp F) (ac_s1 F) (V_A F) c P
              (ac_lo F) m FR fc);
      [ exact (wz 0)   (* au0_h's dead binder x9 *)
      | exact V | exact PB | exact MI | exact PRE | exact STK
      | unfold ARM_STACK_A in ALS; lia | lia
      | right; pose proof (au0_vplA F AOK) as VPL; unfold AB.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in VPL;
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE, A_V_SIZE, ARM_STACK_A in *; lia
      | exact PLO | exact PL | exact SHB0 | exact SZV | exact SZP | exact RVV | exact RP | exact VIM'
      | exact RSTK | exact RIMG
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub;
          [exact FV| lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE, A_V_SIZE; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FVS| lia|];
          unfold V_A, A_V_OFF in *; rewrite !AM.nshz_val by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE, A_V_SIZE; lia);
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE, A_V_SIZE; clear - FR32; Z.div_mod_to_equations; lia
      | exact RPR | exact RPRS
      | lia | exact C224 | exact R224 | lia
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE, A_V_SIZE in *; lia
      | ].
    intros m1 y14 y15 y16 y17 V1 PB1 MI1 ST1 SHB1 SZV1 SZP1 MU1 WM1.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    destruct (au0_minv_u32 F RNG d s m m1 c LA LBL errv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.u32_pc c P) AOK MO MU1 WM1 MI1 ST1 V1 PCB)
      as (MC1 & PR01).
    (* ==== the note ==== *)
    apply AH.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (au0_noteA F RNG _ s m1 _ (Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.u32_val c P) 1048575) (ac_sp F));
        [ exact AOKs | exact FP | exact MC1 | exact SMF0 | exact SMF3
        | unfold ARM_STACK_A, NS.NOTE_STACK_A; lia | lia | clear - A32; Z.div_mod_to_equations; lia
        | apply W0.land20_rangeA
        | cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_pc];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in ROB; lia
        | exact FRM ]. }
    cbv beta. intros [[] d6] s6 RNG6 ms6 (FPK6 & PO6).
    destruct PO6 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MC6
                     & PR6 & MU6 & WM6 & KP6).
    cbn [fst snd] in Ed6, MC6 |- *. subst d6.
    pose proof (AFZ.fpA_fpk_minvc AI librep hp glob_shzA F RNG RNG6 RNG6 _ _ _ _ AOKs MC6 FPK6 FP) as FP6.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W0.AU0_RET_NOTE) by (unfold W0.AU0_RET_NOTE; first [lia| reflexivity]).
    (* ==== target_run+0x710: strlen(version) ; the report's arguments (AU_A00_walk.au0_s6) ==== *)
    destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG6 _ s6 m6 _) MC6) as (LA6 & LBL6 & errv6 & MO6).
    pose proof MO6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI6 & _).
    pose proof (au0_zver_romA m6 MI6) as (ZS6 & ZIN6).
    pose proof (au0_strlen_okA F RNG6 _ s6 m6 _ LA6 LBL6 errv6 _ _ AOKs FP6 MO6 ZS6 ZIN6) as SOK6.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (W0.au0_s6 _ RNG6 (ac_sp F) (ac_s1 F) (V_A F)
              (Z.of_nat (length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zlibVersion_m)))
              m6 FR6 fc6);
      [ split; [lia| vm_compute; reflexivity] | unfold ARM_STACK_A in ALS; lia
      | apply au0_strlen_runA; [exact SOK6| unfold ARM_STACK_A in ALS; lia] | ].
    intros m7 z5 z6 z7 z15 z16 z17 z28 z29 z30 z31 AO7 SZ7 MP7 MI7.
    destruct (au0_strlen_closeA F RNG6 _ s6 m6 m7 _ LA6 LBL6 errv6 AOKs MO6 AO7 SZ7 MP7 MI7) as (MC7 & PR67 & MU7 & WM7).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    replace (Z.of_nat (length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zlibVersion_m)))
      with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zlibVersion_m)
      by (vm_compute; reflexivity).
    (* ==== the report ==== *)
    set (l1 := O0.info_line_r2 (Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.u32_val c P) 1048575)) in *.
    set (d2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_pc d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.u32_pc c P)) in *.
    assert (LL1 : 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l1 <= 239) by apply au0_line_len.
    assert (OB2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d)
      by reflexivity.
    pose proof (L0.vnote_dA_pcfe true l1 d2) as (P6 & F6 & O6).
    assert (OB6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes (NS.vnote_dA true l1 d2) + 239 < 2^63)
      by (rewrite O6, OB2; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in ROB; lia).
    apply AH.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (au0_reportA F RNG6 _ s6 m7 _ (ac_sp F));
        [ exact AOKs | exact FP6 | exact MC7 | exact SMF0 | exact SMF3
        | unfold ARM_STACK_A, NS.NOTE_STACK_A; lia | lia | clear - A32; Z.div_mod_to_equations; lia
        | exact OB6 | exact FRM6 ]. }
    cbv beta. intros [[] d8] s8 RNG8 ms8 (FPK8 & PO8).
    destruct PO8 as (p0 & p1 & p2 & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & p3 & p4 & p5 & p6 & FR8 & fc8 & m8 & -> & FRM8 & Ed8 & MC8
                     & PR8 & MU8 & WM8 & KP8).
    cbn [fst snd] in Ed8, MC8 |- *. subst d8.
    pose proof (AFZ.fpA_fpk_minvc AI librep hp glob_shzA F RNG6 RNG8 RNG8 _ _ _ _ AOKs MC8 FPK8 FP6) as FP8.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W0.AU0_RET_REP) by (unfold W0.AU0_RET_REP; first [lia| reflexivity]).
    (* ==== ret DSL_OK ; the accounting (accountD 0 DSL_OK) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_retD.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbn [fst snd].
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPureL.accountD_eqA.
    apply (AH.implMDA_run RNG8 _ (fun d0 => (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 0) 0 d0)));
      [intros st0; reflexivity|].
    cbv beta.
    (* the facts the tail's acct_preA asks *)
    set (l2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.report_line (DB.s "  version"%string) 0
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zlibVersion_m) in *.
    assert (LL2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l2 <= 239) by (subst l2; vm_compute; intros Hc; discriminate Hc).
    assert (DI2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d2) by (apply L0.dinv_sd_pcA; [exact DI| exact PCB]).
    assert (DI6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv (NS.vnote_dA true l1 d2))
      by (apply L0.vnote_dA_dinv; [lia| rewrite OB2; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in ROB; lia| exact DI2]).
    assert (DI8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv (NS.vnote_dA true l2 (NS.vnote_dA true l1 d2)))
      by (apply L0.vnote_dA_dinv; [exact LL2| exact OB6| exact DI6]).
    assert (AF8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d (NS.vnote_dA true l2 (NS.vnote_dA true l1 d2)))
      by (subst d2; apply L0.arm_frame_info0A; [lia| lia| exact LL2]).
    assert (PR08 : presFA AI F (winVA F) m m8).
    { eapply (PRS.presFA_trans AI); [exact PR01|].
      eapply (PRS.presFA_trans AI); [exact PR6|].
      eapply (PRS.presFA_trans AI); [exact PR67| exact PR8]. }
    (* ==== target_run+0x73c: j +0x282c ; li s4,0 ; j +0x35f0, then the accounting tail (acct_post_generic_r2A, rc 0) ==== *)
    eapply W0.au0_s8.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono.
    { eapply (acct_post_generic_r2A LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG8 0%N d _ m m8 s8 _ 0).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA.
      split; [exact AOK|]. split; [exact ES1|]. split; [exact TOP|]. split; [exact FP8|].
      split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [lia|]. split; [lia|].
      split; [exact MC8|].
      split; [exact (TK.pslotsA_keepA AI F m m8 AOK ES1 T47 PR08 PSL)|].
      split; [exact (TK.pscratchA_keepA AI F m m8 AOK ES1 T47 PR08 PSCR)|].
      split; [eapply (PRS.presFA_weaken AI F (winVA F) (winArmA F) m m8 PR08); intros a Ha; left; exact Ha|].
      split; [exact DI8|]. split; [exact AF8| exact FRM8]. }
    cbv beta. intros ms' G. split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPK6| exact FPK8]|].
    exact G.
  Qed.
End MinvA0.
