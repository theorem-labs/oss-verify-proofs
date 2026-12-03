(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpPresSA ArmReadLemA A_minvA ASpKitSA ASpKitFSA ASpCloseSA AFpZoneSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import SA_tr_J SA_tr_V.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require Import SA_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_fmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_vop_libA A_nsiteS A_vsiteA A_runsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitSSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_Vchk_lib SA_Vkit SA_Vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_V4_SUB14_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).
Module PLm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.

 
Lemma udecZ_lenS14 : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v.
  assert (UA : forall f w, (length (udigits_aux w f) <= f)%nat).
  { induction f as [|f IH]; intros w; cbn [udigits_aux length]; [lia|].
    destruct (w =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (w / 10)). lia. }
  unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (UA 23%nat (v / 10)). lia.
Qed.

 
Lemma slot_kindS14 : forall (hp : option zobj -> Z -> Prop) (d : DS) c i kd p n,
  hs_rel hp (d_h d) (mv_h c) -> vm_wf d -> 0 <= i < 16 -> nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) ->
  kd = h_kind (nthN (Z.to_N i) (d_h d) h_empty) /\ 0 <= kd <= 64.
Proof.
  intros hp d c i kd p n HS WF IR NTH.
  pose proof (hs_rel_length _ _ _ HS) as HL. pose proof (vw_h_len _ WF) as DL.
  assert (Hi : (Z.to_nat i < length (mv_h c))%nat) by (apply nth_error_Some; congruence).
  pose proof (hs_rel_nth hp _ _ (Z.to_nat i) h_empty (0, 0, 0) HS ltac:(lia)) as HR.
  rewrite (nth_error_nth _ _ (0, 0, 0) NTH) in HR. cbn [h_rel] in HR. destruct HR as (E1 & _).
  assert (ZN : N.to_nat (Z.to_N i) = Z.to_nat i) by (apply Nat2Z.inj; rewrite N_nat_Z, Z2N.id, Z2Nat.id by lia; reflexivity).
  rewrite nthN_nth, ZN.
  assert (IN : In (nth (Z.to_nat i) (d_h d) h_empty) (d_h d)) by (apply nth_In; lia).
  pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) _ IN) as [KR _].
  split; [exact E1| lia].
Qed.

 
Lemma u32DSA_inS14 : forall (d : DS), d_pc d + 5 <= d_fe d ->
  u32DSA (sd_pc d (d_pc d + 1)) = (znth (d_prog d) (d_pc d + 1) + 256 * znth (d_prog d) (d_pc d + 2)
                                   + 65536 * (znth (d_prog d) (d_pc d + 3) + 256 * znth (d_prog d) (d_pc d + 4)),
                                   sd_pc d (d_pc d + 5)).
Proof.
  intros d L5. unfold u32DSA, u16DSA, u8DSA.
  do 4 (rewrite ?sd_pc_sd_pcSA, ?d_fe_sd_pcSA, ?d_pc_sd_pcSA, ?d_prog_sd_pcSA;
        repeat match goal with |- context [d_fe d <=? ?x] => replace (d_fe d <=? x) with false by (symmetry; apply Z.leb_gt; lia) end;
        cbv beta iota zeta).
  rewrite ?sd_pc_sd_pcSA, ?d_fe_sd_pcSA, ?d_pc_sd_pcSA, ?d_prog_sd_pcSA.
  replace (d_pc d + 1 + 1 + 1 + 1 + 1) with (d_pc d + 5) by lia.
  replace (d_pc d + 1 + 1 + 1 + 1) with (d_pc d + 4) by lia.
  replace (d_pc d + 1 + 1 + 1) with (d_pc d + 3) by lia.
  replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia.
  reflexivity.
Qed.

 
Lemma rw_cells_tlS14 {rc : runConstT} : forall m A c l, rw_cells psegsAS m A (c :: l) -> rw_cells psegsAS m (A + Z.of_nat (cells_size [c])) l.
Proof. intros m A c l H. change (c :: l) with ([c] ++ l) in H. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app in H. exact (proj2 H). Qed.
Lemma rw_cells_hd2S14 {rc : runConstT} : forall m A c1 c2 l, rw_cells psegsAS m A (c1 :: c2 :: l) -> rw_cells psegsAS m A [c1; c2].
Proof. intros m A c1 c2 l H. change (c1 :: c2 :: l) with ([c1; c2] ++ l) in H. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app in H. exact (proj1 H). Qed.

Section SegV4SA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
   
  Hypothesis VSITE : vnote_siteA_stmt librep hp AI.

  Lemma implMDA_evalDvS14 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s (x : A * DS) Q ms,
    ma d s = Monad.mret x s -> implMDA RNG (f (fst x) (snd x)) s Q ms -> implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s x Q ms E H. unfold bindD.
    eapply (ImplAKit.implMDA_bind RNG _ _ s (fun a s' RNG' ms' => a = x /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - pose proof (ImplAKit.implMDA_ret RNG x s (fun a s' RNG' ms' => a = x /\ s' = s /\ RNG' = RNG /\ ms' = ms) ms) as R.
      unfold implMDA in R |- *. rewrite E. apply R. apply ExecF.evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). exact H.
  Qed.
  Lemma implMDA_prefixvS14 : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    ExecF.evtF psegsAS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof. intros A RNG c s Q ms H. unfold implMDA in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'. Qed.

   
  Local Ltac vmid_side :=
    lazymatch goal with
    | |- fmt_staticA _ _ = true => vm_compute; reflexivity
    | |- PLm.fp_calls _ _ _ = [] => vm_compute; reflexivity
    | |- args_staticA _ [] => exact I
    | |- Forall _ _ => repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ
                                    | apply bytes_ok_cons; [lia|]| apply bytes_ok_nil
                                    | lazymatch goal with |- context [pass_fail ?b] => unfold pass_fail; destruct b end]
    | |- 0 <= _ < 2^64 => vm_compute; split; congruence
    | |- _ mod 2 = 0 => vm_compute; reflexivity
    | |- presFA _ _ _ ?m ?m => apply presFA_refl
    | |- _ => idtac
    end.

  

  Lemma slots_countS14 : forall F K SPE RNG k s sv m, spctx_okSA F K SPE -> fpA F RNG -> sprivSA F SPE k s sv m ->
    rw_cells psegsAS m (ac_sp F + 40) [C8 (wz (V_A F + 96)); C8 (wz (V_A F + 80))]
    /\ rw_cells psegsAS m (ac_sp F + 240) [C8 (wz (V_A F + 104)); C8 (wz (V_A F + 88))]
    /\ rng RNG (ac_sp F + 40) 16 /\ rng RNG (ac_sp F + 240) 16
    /\ (ac_sp F + 256 <= V_A F + 16 \/ V_A F + 24 <= ac_sp F + 40).
  Proof.
    intros F K SPE RNG k s sv m SP FP ((X & sh & sn & st0 & pad & B) & _).
    close_ctxSA F K SPE SP.
    pose proof (frame_ctxSA F K SPE RNG SP FP) as (_ & _ & FRNG).
    unfold sa_tr_slot_cells in B.
    pose proof B as B1. do 5 apply rw_cells_tlS14 in B1. apply rw_cells_hd2S14 in B1.
    pose proof B as B2. do 30 apply rw_cells_tlS14 in B2. apply rw_cells_hd2S14 in B2.
    match type of B1 with rw_cells _ _ ?a _ => replace a with (ac_sp F + 40) in B1 by (cbn; lia) end.
    match type of B2 with rw_cells _ _ ?a _ => replace a with (ac_sp F + 240) in B2 by (cbn; lia) end.
    replace (V_A F + 96) with (ac_fr F + 128) by (unfold V_A, SA_V_OFF; lia).
    replace (V_A F + 80) with (ac_fr F + 112) by (unfold V_A, SA_V_OFF; lia).
    replace (V_A F + 104) with (ac_fr F + 136) by (unfold V_A, SA_V_OFF; lia).
    replace (V_A F + 88) with (ac_fr F + 120) by (unfold V_A, SA_V_OFF; lia).
    split; [exact B1|]. split; [exact B2|].
    split; [eapply ExecF.rng_sub'; [exact FRNG| unfold SA_TR_FRAME in *; lia]|].
    split; [eapply ExecF.rng_sub'; [exact FRNG| unfold SA_TR_FRAME in *; lia]|].
    right. unfold V_A, SA_V_OFF, SA_V_SIZE, ARM_STACK_A in *. lia.
  Qed.

   
  Local Ltac cnt_reads_S14 FB E3 :=
    lazymatch goal with |- implMDA _ (bindD _ _ ?d0) _ _ _ =>
    lazymatch goal with |- context [zbyte_at ?pl (mv_pc ?c0)] =>
      set (sel := zbyte_at pl (mv_pc c0)) in *;
      set (want := u32_atA pl (mv_pc c0 + 1)) in *;
      pose proof (zbyte_at_range pl (mv_pc c0)) as SR; fold sel in SR;
      pose proof (u32_atA_range pl (mv_pc c0 + 1)) as WR; fold want in WR;
      eapply (implMDA_evalDvS14 _ _ _ d0 _ (sel, sd_pc d0 (d_pc d0 + 1)));
      [ rewrite dsl_u8_evalSA; unfold u8DSA; replace (d_fe d0 <=? d_pc d0) with false by (symmetry; apply Z.leb_gt; lia);
        subst sel; rewrite E3, (zbyte_at_to_bytesSA _ _ FB) by lia; reflexivity |];
      cbn [fst snd];
      eapply (implMDA_evalDvS14 _ _ _ (sd_pc d0 (d_pc d0 + 1)) _ (want, sd_pc d0 (d_pc d0 + 5)));
      [ rewrite dsl_u32_evalSA, u32DSA_inS14 by lia; subst want; unfold u32_atA; rewrite E3;
        rewrite !(zbyte_at_to_bytesSA _ _ FB) by lia;
        replace (d_pc d0 + 1 + 1) with (d_pc d0 + 2) by lia; replace (d_pc d0 + 1 + 2) with (d_pc d0 + 3) by lia;
        replace (d_pc d0 + 1 + 3) with (d_pc d0 + 4) by lia; reflexivity |];
      cbn [fst snd];
      eapply (implMDA_evalDvS14 _ _ _ (sd_pc d0 (d_pc d0 + 5)) _ (sd_pc d0 (d_pc d0 + 5), sd_pc d0 (d_pc d0 + 5))); [reflexivity|];
      cbn [fst snd]
    end end.

   
   
   
  Lemma V_slot_proofSA : V_check_stmtSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI 5.
  Proof.
    unfold V_check_stmtSA. intros F K SPE RNG d st m k s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc
      SP FPA MI SPR SINV DC DI AR FRM PC1 SUB -> -> -> ->.
    pose proof MI as MI0. destruct MI as (c & MC). pose proof MC as MC0.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    close_ctxSA F K SPE SP.
    pose proof MO as (V & REL & WF & _ & _ & _ & _ & _ & _ & PAY & _ & _ & _ & _ & _ & _ & MEMI & STK & _).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
    unfold aroomSA in AR. destruct AR as (AR1 & AR2 & AR3).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FB.
    eapply (implMDA_bindDnSA _ _ _ d st (fun r st' RNG' ms' => chk_midSA librep hp AI F SPE RNG k s sv m r st' RNG' ms' /\ dconstSA K (snd r)));
      [| intros ok d3 st3 RNG3 ms3 [H3 DC3];
         exact (chk_finishSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG k s sv m ok d3 st3 RNG3 ms3 SP FPA DC3 H3)].
    unfold vop_checkD, fr_avail.
    eapply (implMDA_evalDvS14 _ _ _ d st (Z.to_N (d_fe d - d_pc d), d)); [reflexivity|]. cbn [fst snd]. cbv zeta.
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE, DSL_VOP_SLOT. cbn [Z.eqb Pos.eqb]. cbv iota.
    apply implMDA_prefixvS14.
    unfold SA_V_ENTRY. cbn [Z.eqb Pos.eqb]. change SA_V_SLOT with SA_W_SLOT.
    replace (wz (ac_pay F)) with (wz (mv_prog c)) by (rewrite E1; reflexivity).
    replace (wz (d_fe d)) with (wz (mv_frame_end c)) by (rewrite E5; reflexivity).
    replace (wz (d_pc d - 1)) with (wz (mv_pc c - 1)) by (rewrite E3; reflexivity).
    replace (wz (d_pc d)) with (wz (mv_pc c)) by (rewrite E3; reflexivity).
    assert (PL0 : 0 < zlength (d_prog d)) by lia.
    destruct (vop_ctx_ofSA librep hp AI F K SPE RNG d st m c SP FPA MC0 PL0) as (VCX & _ & _).
    pose proof VCX as (IMG & VB & VAL & V0 & WFC0 & MEMI0 & RV0 & U8 & PLEN & PCFE & FEPL & SZP & AMP & RP & RPS & SEP & SEPS
                       & SZV & RVS & VSS & SHB & PPOS & PLO & RSTK).
    eapply (trSA_V5s RNG _ F SPE c (to_bytes (d_prog d)) m FR fc);
      [ exact IMG | exact VB | exact VAL | exact V0 | exact WFC0 | exact MEMI0 | exact RV0 | exact U8 | exact PLEN | exact PCFE
      | exact FEPL | exact SZP | exact AMP | exact RP | exact RPS | exact SEP | exact SEPS | exact SZV | exact RVS | exact VSS | | | ].
    -  
      intros y10 LT. rewrite E5, E3 in LT.
      eapply trSA_Nfail. apply ExecF.evtF_done.
      replace (2 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb]. cbv iota.
      eapply (vnote_midSA librep hp AI VSITE F K SPE RNG d st m m k s sv c FMT_expect_slot_short _ [] SA_FMT_SLOT_SHORT
                SA_K_R_SHORT false).
      all: try lazymatch goal with
        | |- Printf_lines.renders _ _ _ => apply Printf_lines.line_expect_slot_short
        end.
      all: vmid_side.
      all: try lazymatch goal with
        | |- spctx_okSA _ _ _ => exact SP
        | |- fpA _ _ => exact FPA
        | |- sprivSA _ _ _ _ _ _ => exact SPR
        | |- dconstSA _ _ => exact DC
        | |- MemInvAc _ _ _ _ _ _ _ _ _ => exact MC0
        | |- frm0 _ => exact FRM
        | |- d_out_bytes _ + 239 < 2^63 => lia
        | |- d_n_fail _ + 2 < 2^63 => lia
        | |- 1 <= zlength _ <= 239 => unfold zlength; rewrite ?length_app; cbn [length DslBytes.s]; lia
        end.
      intros RNG' Q' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 HQ.
      eapply trSA_Rshort. exact HQ.
    -  
      intros y10 y13 y14 m' GE SG V' MU WM MI'. rewrite E5, E3 in GE.
      eapply trSA_Nfail2. apply ExecF.evtF_done.
      replace (2 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb]. cbv iota.
      assert (PC0 : 0 <= d_pc d) by lia.
      set (slot := zbyte_at (to_bytes (d_prog d)) (mv_pc c)) in *.
      set (want := zbyte_at (to_bytes (d_prog d)) (mv_pc c + 1)) in *.
      assert (ESL : znth (d_prog d) (d_pc d) = slot) by (subst slot; rewrite E3; symmetry; apply zbyte_at_to_bytesSA; [exact FB| lia]).
      assert (EWA : znth (d_prog d) (d_pc d + 1) = want) by (subst want; rewrite E3; symmetry; apply zbyte_at_to_bytesSA; [exact FB| lia]).
      pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c)) as SR. fold slot in SR.
      eapply (implMDA_evalDvS14 _ _ _ d st (slot, sd_pc d (d_pc d + 1))).
      { rewrite dsl_u8_evalSA. unfold u8DSA. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite ESL. reflexivity. }
      cbn [fst snd].
      eapply (implMDA_evalDvS14 _ _ _ (sd_pc d (d_pc d + 1)) st (want, sd_pc d (d_pc d + 2))).
      { rewrite dsl_u8_evalSA. unfold u8DSA. rewrite d_fe_sd_pcSA, d_pc_sd_pcSA, d_prog_sd_pcSA, sd_pc_sd_pcSA.
        replace (d_fe d <=? d_pc d + 1) with false by (symmetry; apply Z.leb_gt; lia). rewrite EWA.
        replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia. reflexivity. }
      cbn [fst snd].
      change (Z.of_N (DSL_HANDLES (dtD_limits _))) with 16.
      replace (16 <=? slot) with true by (symmetry; apply Z.leb_le; lia). cbv iota.
      rewrite E3 in V'.
      destruct (minv_advanceSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d st m m' k s sv c (d_pc d + 2)
                  [(V_A F + 16, V_A F + 24)] (ac_sp F) SP SPR DC MC0 ltac:(lia) V' MU WM)
        as ((c' & MC') & SPR' & PR' & DC' & WF')
        ; [ constructor; [left; cbn; unfold SA_V_SIZE; lia| constructor]
          | unfold ARM_STACK_A in *; lia | lia | exact MI'
          | eapply stk_transport_disjoint; [exact STK| exact MU| exact WM| cbn; unfold SA_V_SIZE in *; lia] | ].
      eapply (vnote_midSA librep hp AI VSITE F K SPE RNG (sd_pc d (d_pc d + 2)) st m' m k s sv c' FMT_expect_slot_range _
                [PLm.PA_u slot] SA_FMT_SLOT_RANGE SA_FAIL_TAIL false).
      all: try lazymatch goal with
        | |- Printf_lines.renders _ _ _ => apply Printf_lines.line_expect_slot_range; lia
        end.
      all: vmid_side.
      all: try lazymatch goal with
        | |- spctx_okSA _ _ _ => exact SP
        | |- fpA _ _ => exact FPA
        | |- sprivSA _ _ _ _ _ _ => exact SPR'
        | |- dconstSA _ _ => exact DC'
        | |- MemInvAc _ _ _ _ _ _ _ _ _ => exact MC'
        | |- presFA _ _ _ _ _ => exact PR'
        | |- frm0 _ => exact FRM
        | |- d_out_bytes _ + 239 < 2^63 => cbn [d_out_bytes sd_pc]; lia
        | |- d_n_fail _ + 2 < 2^63 => cbn [d_n_fail sd_pc]; lia
        | |- args_staticA _ _ => cbn [args_staticA arg_staticA app];
                                 split; [split; [lia| rewrite unsigned_lit by lia; apply Z.mod_small; lia]| exact I]
        | |- 1 <= zlength _ <= 239 =>
            pose proof (udecZ_lenS14 slot) as UL; unfold zlength; rewrite ?length_app; cbn [length DslBytes.s]; lia
        end.
      intros RNG' Q' m'' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 HQ. exact HQ.
    -  
      intros y10 y11 y13 y14 m' kd p n GE SL NTH V' MU WM MI'. rewrite E5, E3 in GE.
      eapply trSA_Lffc. apply ExecF.evtF_done.
      replace (2 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb]. cbv iota.
      assert (PC0 : 0 <= d_pc d) by lia.
      set (slot := zbyte_at (to_bytes (d_prog d)) (mv_pc c)) in *.
      set (want := zbyte_at (to_bytes (d_prog d)) (mv_pc c + 1)) in *.
      assert (ESL : znth (d_prog d) (d_pc d) = slot) by (subst slot; rewrite E3; symmetry; apply zbyte_at_to_bytesSA; [exact FB| lia]).
      assert (EWA : znth (d_prog d) (d_pc d + 1) = want) by (subst want; rewrite E3; symmetry; apply zbyte_at_to_bytesSA; [exact FB| lia]).
      pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c)) as SR. fold slot in SR.
      pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c + 1)) as WR. fold want in WR.
      eapply (implMDA_evalDvS14 _ _ _ d st (slot, sd_pc d (d_pc d + 1))).
      { rewrite dsl_u8_evalSA. unfold u8DSA. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite ESL. reflexivity. }
      cbn [fst snd].
      eapply (implMDA_evalDvS14 _ _ _ (sd_pc d (d_pc d + 1)) st (want, sd_pc d (d_pc d + 2))).
      { rewrite dsl_u8_evalSA. unfold u8DSA. rewrite d_fe_sd_pcSA, d_pc_sd_pcSA, d_prog_sd_pcSA, sd_pc_sd_pcSA.
        replace (d_fe d <=? d_pc d + 1) with false by (symmetry; apply Z.leb_gt; lia). rewrite EWA.
        replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia. reflexivity. }
      cbn [fst snd].
      change (Z.of_N (DSL_HANDLES (dtD_limits _))) with 16.
      replace (16 <=? slot) with false by (symmetry; apply Z.leb_gt; lia). cbv iota.
      destruct (slot_kindS14 hp d c slot kd p n HS WF ltac:(lia) NTH) as (EKD & KDR).
      unfold handle_at.
      eapply (implMDA_evalDvS14 _ _ _ (sd_pc d (d_pc d + 2)) st (nthN (Z.to_N slot) (d_h d) h_empty, sd_pc d (d_pc d + 2))).
      { reflexivity. }
      cbn [fst snd]. rewrite <- EKD.
      unfold kind_matches_u. rewrite (DslBytes.m32_mod kd). change DslBytes.two32 with (2^32). rewrite (Z.mod_small kd (2^32)) by lia.
      rewrite E3 in V'.
      destruct (minv_advanceSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d st m m' k s sv c (d_pc d + 2)
                  [(V_A F + 16, V_A F + 24)] (ac_sp F) SP SPR DC MC0 ltac:(lia) V' MU WM)
        as ((c' & MC') & SPR' & PR' & DC' & WF')
        ; [ constructor; [left; cbn; unfold SA_V_SIZE; lia| constructor]
          | unfold ARM_STACK_A in *; lia | lia | exact MI'
          | eapply stk_transport_disjoint; [exact STK| exact MU| exact WM| cbn; unfold SA_V_SIZE in *; lia] | ].
      eapply (vnote_midSA librep hp AI VSITE F K SPE RNG (sd_pc d (d_pc d + 2)) st m' m k s sv c' FMT_expect_slot _
                [PLm.PA_u slot; PLm.PA_u want; PLm.PA_i kd; PLm.PA_s (pass_fail (kd =? want))]
                SA_FMT_SLOT SA_W_SLOT_R (kd =? want)).
      all: try lazymatch goal with
        | |- Printf_lines.renders _ _ _ => unfold pass_fail; apply Printf_lines.line_expect_slot; lia
        end.
      all: vmid_side.
      all: try lazymatch goal with
        | |- spctx_okSA _ _ _ => exact SP
        | |- fpA _ _ => exact FPA
        | |- sprivSA _ _ _ _ _ _ => exact SPR'
        | |- dconstSA _ _ => exact DC'
        | |- MemInvAc _ _ _ _ _ _ _ _ _ => exact MC'
        | |- presFA _ _ _ _ _ => exact PR'
        | |- frm0 _ => exact FRM
        | |- d_out_bytes _ + 239 < 2^63 => cbn [d_out_bytes sd_pc]; lia
        | |- d_n_fail _ + 2 < 2^63 => cbn [d_n_fail sd_pc]; lia
        | |- args_staticA _ _ =>
            cbn [args_staticA arg_staticA app];
            split; [split; [lia| rewrite unsigned_lit by lia; apply Z.mod_small; lia]|];
            split; [split; [lia| rewrite unsigned_lit by lia; apply Z.mod_small; lia]|];
            split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]|];
            split; [| exact I];
            destruct (kd =? want); vm_compute; reflexivity
        | |- 1 <= zlength _ <= 239 =>
            pose proof (udecZ_lenS14 slot) as UL1; pose proof (udecZ_lenS14 want) as UL2;
            unfold zlength, sdecZ, pass_fail; rewrite ?length_app;
            destruct (kd <? 0); destruct (kd =? want); cbn [length DslBytes.s]; rewrite ?length_app; cbn [length];
            pose proof (udecZ_lenS14 kd) as UL3; pose proof (udecZ_lenS14 (- kd)) as UL4; lia
        end.
      intros RNG' Q' m'' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 HQ.
      eapply (trSA_R1014 RNG' Q' F SPE want kd); [lia| lia|].
      rewrite Z.eqb_sym. exact HQ.
  Qed.

   
   
   
  Lemma V_count_proofSA : V_check_stmtSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI 2.
  Proof.
    unfold V_check_stmtSA. intros F K SPE RNG d st m k s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc
      SP FPA MI SPR SINV DC DI AR FRM PC1 SUB -> -> -> ->.
    pose proof MI as MI0. destruct MI as (c & MC). pose proof MC as MC0.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    close_ctxSA F K SPE SP.
    pose proof MO as (V & REL & WF & _ & _ & _ & _ & _ & _ & PAY & _ & _ & _ & _ & _ & _ & MEMI & STK & _).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & _).
    unfold aroomSA in AR. destruct AR as (AR1 & AR2 & AR3).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FB.
    eapply (implMDA_bindDnSA _ _ _ d st (fun r st' RNG' ms' => chk_midSA librep hp AI F SPE RNG k s sv m r st' RNG' ms' /\ dconstSA K (snd r)));
      [| intros ok d3 st3 RNG3 ms3 [H3 DC3];
         exact (chk_finishSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG k s sv m ok d3 st3 RNG3 ms3 SP FPA DC3 H3)].
    unfold vop_checkD, fr_avail.
    eapply (implMDA_evalDvS14 _ _ _ d st (Z.to_N (d_fe d - d_pc d), d)); [reflexivity|]. cbn [fst snd]. cbv zeta.
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT. cbn [Z.eqb Pos.eqb]. cbv iota.
    apply implMDA_prefixvS14.
    unfold SA_V_ENTRY. cbn [Z.eqb Pos.eqb]. change SA_V_COUNT with SA_W_COUNT.
    replace (wz (ac_pay F)) with (wz (mv_prog c)) by (rewrite E1; reflexivity).
    replace (wz (d_fe d)) with (wz (mv_frame_end c)) by (rewrite E5; reflexivity).
    replace (wz (d_pc d - 1)) with (wz (mv_pc c - 1)) by (rewrite E3; reflexivity).
    replace (wz (d_pc d)) with (wz (mv_pc c)) by (rewrite E3; reflexivity).
    assert (PL0 : 0 < zlength (d_prog d)) by lia.
    destruct (vop_ctx_ofSA librep hp AI F K SPE RNG d st m c SP FPA MC0 PL0) as (VCX & _ & _).
    pose proof VCX as (IMG & VB & VAL & V0 & WFC0 & MEMI0 & RV0 & U8 & PLEN & PCFE & FEPL & SZP & AMP & RP & RPS & SEP & SEPS
                       & SZV & RVS & VSS & SHB & PPOS & PLO & RSTK).
    pose proof (proj1 SP) as AOK0.
    pose proof (slots_countS14 F K SPE RNG k s sv m SP FPA SPR) as (SL1 & SL2 & RS1 & RS2 & SLD).
    eapply (trSA_V2c RNG _ F SPE c (to_bytes (d_prog d)) m FR fc);
      [ exact IMG | exact VB | exact VAL | exact V0 | exact WFC0 | exact MEMI0 | exact RV0 | exact U8 | exact PLEN | exact PCFE
      | exact FEPL | exact SZP | exact AMP | exact RP | exact RPS | exact SEP | exact SEPS
      | exact SL1 | exact SL2 | exact RS1 | exact RS2 | exact SLD
      | exact SZV | exact RVS | destruct VSS as [VSS|VSS]; [left; unfold VSIZE in *; lia| right; unfold VSIZE in *; lia] | | | ].
    -  
      intros y10 LT. rewrite E5, E3 in LT.
      eapply trSA_Nfail. apply ExecF.evtF_done.
      replace (5 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb]. cbv iota.
      eapply (vnote_midSA librep hp AI VSITE F K SPE RNG d st m m k s sv c FMT_expect_count_short _ [] SA_FMT_COUNT_SHORT
                SA_K_R_SHORT false).
      all: try lazymatch goal with
        | |- Printf_lines.renders _ _ _ => apply Printf_lines.line_expect_count_short
        end.
      all: vmid_side.
      all: try lazymatch goal with
        | |- spctx_okSA _ _ _ => exact SP
        | |- fpA _ _ => exact FPA
        | |- sprivSA _ _ _ _ _ _ => exact SPR
        | |- dconstSA _ _ => exact DC
        | |- MemInvAc _ _ _ _ _ _ _ _ _ => exact MC0
        | |- frm0 _ => exact FRM
        | |- d_out_bytes _ + 239 < 2^63 => lia
        | |- d_n_fail _ + 2 < 2^63 => lia
        | |- 1 <= zlength _ <= 239 => unfold zlength; rewrite ?length_app; cbn [length DslBytes.s]; lia
        end.
      intros RNG' Q' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 HQ.
      eapply trSA_Rshort. exact HQ.
    -  
      intros y10 y13 y14 y15 y16 m' GE SG V' MU WM MI'. rewrite E5, E3 in GE.
      eapply trSA_Nfail2. apply ExecF.evtF_done.
      replace (5 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb]. cbv iota.
      cnt_reads_S14 FB E3.
      replace (3 <? sel) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
      rewrite E3 in V'.
      destruct (minv_advanceSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d st m m' k s sv c (d_pc d + 5)
                  [(V_A F + 16, V_A F + 24)] (ac_sp F) SP SPR DC MC0 ltac:(lia) V' MU WM)
        as ((c' & MC') & SPR' & PR' & DC' & WF')
        ; [ constructor; [left; cbn; unfold SA_V_SIZE; lia| constructor]
          | unfold ARM_STACK_A in *; lia | lia | exact MI'
          | eapply stk_transport_disjoint; [exact STK| exact MU| exact WM| cbn; unfold SA_V_SIZE in *; lia] | ].
      eapply (vnote_midSA librep hp AI VSITE F K SPE RNG (sd_pc d (d_pc d + 5)) st m' m k s sv c' FMT_expect_count_unknown _
                [PLm.PA_u sel] SA_FMT_COUNT_UNKNOWN SA_FAIL_TAIL false).
      all: try lazymatch goal with
        | |- Printf_lines.renders _ _ _ => apply Printf_lines.line_expect_count_unknown; lia
        end.
      all: vmid_side.
      all: try lazymatch goal with
        | |- spctx_okSA _ _ _ => exact SP
        | |- fpA _ _ => exact FPA
        | |- sprivSA _ _ _ _ _ _ => exact SPR'
        | |- dconstSA _ _ => exact DC'
        | |- MemInvAc _ _ _ _ _ _ _ _ _ => exact MC'
        | |- presFA _ _ _ _ _ => exact PR'
        | |- frm0 _ => exact FRM
        | |- d_out_bytes _ + 239 < 2^63 => cbn [d_out_bytes sd_pc]; lia
        | |- d_n_fail _ + 2 < 2^63 => cbn [d_n_fail sd_pc]; lia
        | |- args_staticA _ _ => cbn [args_staticA arg_staticA app];
                                 split; [split; [lia| rewrite unsigned_lit by lia; apply Z.mod_small; lia]| exact I]
        | |- 1 <= zlength _ <= 239 =>
            pose proof (udecZ_lenS14 sel) as UL; unfold zlength; rewrite ?length_app; cbn [length DslBytes.s]; lia
        end.
      intros RNG' Q' m'' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 HQ. exact HQ.
    -  
      intros y10 y13 y14 y16 m' GE SL V' MU WM MI'. rewrite E5, E3 in GE.
      eapply trSA_L1184. apply ExecF.evtF_done.
      replace (5 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb]. cbv iota.
      cnt_reads_S14 FB E3.
      replace (3 <? sel) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
      change (d_steps (sd_pc d (d_pc d + 5))) with (d_steps d).
      change (d_n_ok (sd_pc d (d_pc d + 5))) with (d_n_ok d).
      change (d_n_liberr (sd_pc d (d_pc d + 5))) with (d_n_liberr d).
      change (d_n_skip (sd_pc d (d_pc d + 5))) with (d_n_skip d).
      assert (EG : (if sel =? 0 then d_steps d else if sel =? 1 then d_n_ok d else if sel =? 2 then d_n_liberr d else d_n_skip d)
                   = count_gotSA c sel) by (unfold count_gotSA; rewrite E12, E13, E14, E15; reflexivity).
      rewrite EG.
      set (got := count_gotSA c sel) in *.
      assert (GR : 0 <= got < 2^64).
      { pose proof (wf_steps c WFC0) as GQ0. pose proof (wf_n_ok c WFC0) as GQ1. pose proof (wf_n_liberr c WFC0) as GQ2.
        pose proof (wf_n_skip c WFC0) as GQ3. unfold zu64 in GQ0, GQ1, GQ2, GQ3. subst got. unfold count_gotSA.
        destruct (sel =? 0); [lia|]. destruct (sel =? 1); [lia|]. destruct (sel =? 2); lia. }
      rewrite E3 in V'.
      destruct (minv_advanceSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d st m m' k s sv c (d_pc d + 5)
                  [(V_A F + 16, V_A F + 24)] (ac_sp F) SP SPR DC MC0 ltac:(lia) V' MU WM)
        as ((c' & MC') & SPR' & PR' & DC' & WF')
        ; [ constructor; [left; cbn; unfold SA_V_SIZE; lia| constructor]
          | unfold ARM_STACK_A in *; lia | lia | exact MI'
          | eapply stk_transport_disjoint; [exact STK| exact MU| exact WM| cbn; unfold SA_V_SIZE in *; lia] | ].
      eapply (vnote_midSA librep hp AI VSITE F K SPE RNG (sd_pc d (d_pc d + 5)) st m' m k s sv c' FMT_expect_count _
                [PLm.PA_u sel; PLm.PA_lu want; PLm.PA_lu got; PLm.PA_s (pass_fail (want =? got))]
                SA_FMT_COUNT SA_K_R_LINE2 (want =? got)).
      all: try lazymatch goal with
        | |- Printf_lines.renders _ _ _ => unfold pass_fail; apply Printf_lines.line_expect_count; lia
        end.
      all: vmid_side.
      all: try lazymatch goal with
        | |- spctx_okSA _ _ _ => exact SP
        | |- fpA _ _ => exact FPA
        | |- sprivSA _ _ _ _ _ _ => exact SPR'
        | |- dconstSA _ _ => exact DC'
        | |- MemInvAc _ _ _ _ _ _ _ _ _ => exact MC'
        | |- presFA _ _ _ _ _ => exact PR'
        | |- frm0 _ => exact FRM
        | |- d_out_bytes _ + 239 < 2^63 => cbn [d_out_bytes sd_pc]; lia
        | |- d_n_fail _ + 2 < 2^63 => cbn [d_n_fail sd_pc]; lia
        | |- args_staticA _ _ =>
            cbn [args_staticA arg_staticA app];
            split; [split; [lia| rewrite unsigned_lit by lia; apply Z.mod_small; lia]|];
            split; [split; [lia| apply unsigned_lit; lia]|];
            split; [split; [lia| apply unsigned_lit; lia]|];
            split; [| exact I];
            destruct (want =? got); vm_compute; reflexivity
        | |- 1 <= zlength _ <= 239 =>
            pose proof (udecZ_lenS14 sel) as UL1; pose proof (udecZ_lenS14 want) as UL2; pose proof (udecZ_lenS14 got) as UL3;
            unfold zlength, pass_fail; rewrite ?length_app;
            destruct (want =? got); cbn [length DslBytes.s]; rewrite ?length_app; cbn [length]; lia
        end.
      intros RNG' Q' m'' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 HQ.
      eapply (trSA_R1194 RNG' Q' F SPE want got); [lia| lia|]. exact HQ.
  Qed.
End SegV4SA.
