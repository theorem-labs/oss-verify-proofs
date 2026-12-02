(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDSA.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LayoutA StackA StdioFilesA TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8 U_u32 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_u32 A_u32F A_vop_libA A_u16f AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LawsGlueA ShzArithA A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU ASpKitSAU ASpCloseSAU DsFrameSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteSA A_zallocA ArmReadA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_take.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_take ShadowKitA MinvcSysSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Plan28CallEnvSA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS A_rkzsiteS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2 dsl_u8_specA_r2_proof.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A28_proof.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation in_ablk3 L a := (exists b, In b L /\ ab3_addr b <= a < ab3_addr b + ab3_size b).


Local Ltac img_below :=
  match goal with
  | VIM : AddrAUS.img_hi <= V_A ?F |- ?a + ?n <= V_A ?F =>
      assert (a + n <= AddrAUS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity); lia
  end.

 


 
 
Lemma rw_cells_CB8_C8_28A : forall (m : word -> option byte) A pre bs post,
  rw_cells psegsAUS m A (pre ++ CB 8 bs :: post) -> rw_cells psegsAUS m A (pre ++ C8 (le_bytes_to_word bs) :: post).
Proof.
  intros m A pre bs post [[Hwf Hb] Hw].
  assert (L : length bs = 8%nat).
  { apply cells_wf_app in Hwf. destruct Hwf as [_ [H _]]. exact H. }
  split; [split|].
  - apply cells_wf_app in Hwf. destruct Hwf as [H1 [_ H3]]. apply cells_wf_app. split; [exact H1|]. split; [exact I| exact H3].
  - rewrite cells_bytes_app in *. cbn [cells_bytes cbytes] in *. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.le8_of_bytes bs L). exact Hb.
  - rewrite cells_size_app in *. cbn [cells_size csize] in *. exact Hw.
Qed.

Definition dframe_pre28A (FB : Z) (lo j0 : list byte) : list cell :=
  [CB 96 lo; C8 (Z_to_bv 64 FB); CB 8 j0].

 
Lemma dframe_oc28A : forall {rc : runConstT} (F : actxA) FB lo mid sv (m : word -> option byte),
  dframeA F FB lo mid sv m ->
  exists (j0 : list byte) (wj : word),
    rw_cells psegsAUS m (ac_s1 F) (dframe_pre28A FB lo j0 ++ [C8 wj] ++ map C8 sv).
Proof.
  intros rc F FB lo mid sv m DFR. unfold dframeA in DFR.
  pose proof (rw_cells_split_CB psegsAUS m _ [CB 96 lo; C8 (Z_to_bv 64 FB)] 16 mid (map C8 sv)
                [8%nat; 8%nat] DFR eq_refl) as LS.
  cbn [mk_CB_cells app] in LS.
  lazymatch type of LS with rw_cells _ _ _ (_ :: _ :: CB _ ?x0 :: CB _ ?x1 :: _) =>
    exists x0, (le_bytes_to_word x1);
    exact (rw_cells_CB8_C8_28A m _ [CB 96 lo; C8 (Z_to_bv 64 FB); CB 8 x0] x1 (map C8 sv) LS)
  end.
Qed.

 
Lemma dframe_pack28A : forall {rc : runConstT} (F : actxA) FB lo j0 (w : word) sv (m : word -> option byte),
  rw_cells psegsAUS m (ac_s1 F) (dframe_pre28A FB lo j0 ++ [C8 w] ++ map C8 sv) ->
  exists mid', dframeA F FB lo mid' sv m.
Proof.
  intros rc F FB lo j0 w sv m H.
  exists (cells_bytes [CB 8 j0; C8 w]). unfold dframeA.
  exact (rw_cells_merge psegsAUS m _ [CB 96 lo; C8 (Z_to_bv 64 FB)] [CB 8 j0; C8 w] (map C8 sv) H).
Qed.

 
 
 
 
Module AH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.
Module AHS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.
Module AKM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.
Module AZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.
Module IK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Module EF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.

Module U8 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.

Lemma bytes_at_firstn28A : forall (mm : word -> option byte) A bs n,
  bytes_at psegsAUS mm A bs -> bytes_at psegsAUS mm A (firstn n bs).
Proof.
  intros mm A bs n H. rewrite <- (firstn_skipn n bs) in H.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_app in H. exact (proj1 H).
Qed.
Lemma bytes_at_skipn28A : forall (mm : word -> option byte) A bs n,
  bytes_at psegsAUS mm A bs -> bytes_at psegsAUS mm (A + Z.of_nat (Nat.min n (length bs))) (skipn n bs).
Proof.
  intros mm A bs n H. rewrite <- (firstn_skipn n bs) in H.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_app in H. destruct H as [_ H].
  rewrite length_firstn in H. exact H.
Qed.
Lemma scratch_okA_sys28A : forall (m : word -> option byte) (d : dstate aptrA zt zobj) LA s',
  scratch_okA m d LA -> scratch_okA m (sd_t d (zt_set_sys (d_t d) s')) LA.
Proof.
  intros m d LA s' H. unfold scratch_okA in *.
  assert (ET : d_t (sd_t d (zt_set_sys (d_t d) s')) = zt_set_sys (d_t d) s') by (destruct d; reflexivity).
  rewrite ET. clear ET.
  assert (EO : zt_in_ok (zt_set_sys (d_t d) s') = zt_in_ok (d_t d) /\ zt_out_ok (zt_set_sys (d_t d) s') = zt_out_ok (d_t d)
               /\ zt_dict_ok (zt_set_sys (d_t d) s') = zt_dict_ok (d_t d)
               /\ zt_win_ok (zt_set_sys (d_t d) s') = zt_win_ok (d_t d))
    by (destruct (d_t d); repeat split; reflexivity).
  destruct EO as (E1 & E2 & E3 & E4). rewrite E1, E2, E3, E4. exact H.
Qed.

Section ArmA28.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : zt -> Z -> list Z.
  Variable librep : (word -> option byte) -> dstate aptrA zt zobj -> list Z ->
    list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis Z28SA : zstepS 28%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysArmsS.op_sys_plan psa_so set_so_psa.
   
  Hypothesis PLAN : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.tramp_sysm_planSAU_stmt.
   
  Hypothesis MINVC_SYS28 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.MinvcSysSA.minvc_sysGA_stmt librep hp AI.
   
  Hypothesis LR_TSYS28 :
    forall (m m' : word -> option byte) (d d' : dstate aptrA zt zobj) (ps : list Z) (LA LBL : list (aptrA * Z * Z))
           (s' : SysState.sysS) (e' : Z),
      librep m d ps LA LBL -> d_h d' = d_h d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
      d_t d' = zt_set_errno (zt_set_sys (d_t d) s') e' ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.keepsA m m'
        (fun a => (exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
                  \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
                  \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.statics_rngA a
                      \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ihdr_rangeA a)
                  \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)
                                  \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b))
                                 /\ a = shadow_of a')) ->
      - 2 ^ 31 <= e' < 2 ^ 31 ->
      librep m' d' ps LA LBL.
   
  Hypothesis REPORT28 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_rkzsiteS.report_siteA_stmt librep hp AI.
   
  Hypothesis LR_ERRNO28 : forall (m : word -> option byte) (d : dstate aptrA zt zobj) (ps : list Z)
      (LA LBL : list (aptrA * Z * Z)), librep m d ps LA LBL -> - 2 ^ 31 <= zt_errno (d_t d) < 2 ^ 31.
   
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.glob_shzSAU m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= AddrAUS.d___stdout_FILE /\ AddrAUS.d___stdout_FILE + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= (addr! (AddrAUS.d_stdout__buf + 0x8))
                                  /\ (addr! (AddrAUS.d_stdout__buf + 0x8)) + 1024 <= snd iv.
   
  Lemma prog_rngA : forall F (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : dstate aptrA zt zobj) s m c,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> 0 < zlength (d_prog d) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (mv_prog c) (mv_prog_len c)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c))).
  Proof.
    intros F RNG d s m c AOK MIc PLP.
    pose proof MIc as MIc0. apply MemInvAc_iff in MIc0. destruct MIc0 as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (BUFF : exists Ab nb, ab3_addr (ac_buf F) = Ab /\ ab3_size (ac_buf F) = nb
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk Ab (Ab + nb) /\ Ab + nb <= ATOP /\ Ab mod 16 = 0
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG Ab nb
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad Ab)
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (nb + 7))).
    { clear - HP HbL. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
      assert (INH : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap pb) Ab nb)
                       (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP INH)
        as (NB & (ABK & N0 & ATP & AL16) & BRNG & BSRNG & _).
      exists Ab, nb. exact (conj eq_refl (conj eq_refl (conj ABK (conj ATP (conj AL16 (conj BRNG BSRNG)))))). }
    destruct BUFF as (Ab & nb & EAb & Enb & ABK & ATP & AL16 & BRNG & BSRNG).
    rewrite EAb in IB1, IB3. rewrite Enb in IB3.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ABK.
    unfold Prelim.zlength in IB2, IB3, E2, PLP.
    split.
    - rewrite E1, E2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact BRNG| clear - IB1 IB2 IB3; lia].
    - rewrite E1, E2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact BSRNG|].
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by lia.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen, SHB.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  Qed.

  

  Lemma v_belowA : forall F, actx_siteA F -> V_A F + SAU_V_SIZE <= ac_lo F.
  Proof.
    intros F AOK.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size]
      in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKF.
    unfold V_A, SAU_V_OFF, SAU_V_SIZE in *; lia.
  Qed.

   
  Lemma prog_belowA : forall F (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : dstate aptrA zt zobj) s m c,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> mv_prog c + mv_prog_len c <= ac_lo F.
  Proof.
    intros F RNG d s m c AOK MIc.
    pose proof MIc as MIc0. apply MemInvAc_iff in MIc0. destruct MIc0 as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (BUFF : exists Ab nb, ab3_addr (ac_buf F) = Ab /\ ab3_size (ac_buf F) = nb /\ Ab + nb <= ATOP).
    { clear - HP HbL. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
      assert (INH : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap pb) Ab nb)
                       (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP INH)
        as (NB & (ABK & N0 & ATP & AL16) & BRNG & BSRNG & _).
      exists Ab, nb. exact (conj eq_refl (conj eq_refl ATP)). }
    destruct BUFF as (Ab & nb & EAb & Enb & ATP).
    rewrite EAb in IB1, IB3. rewrite Enb in IB3.
    unfold Prelim.zlength in IB2, IB3, E2.
    assert (LATOP : ATOP <= ac_lo F) by lia.
    rewrite E1, E2. lia.
  Qed.

  

  Lemma minv_callstepA : forall F (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : dstate aptrA zt zobj)
      s m m' c x sp k,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> 0 < zlength (d_prog d) ->
    d_op_off d <= x <= d_fe d -> 0 <= k -> ac_lo F + 4096 <= sp - k -> sp <= ac_sp F ->
    munch [(V_A F + 16, V_A F + 24); (sp - k, sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    stk psegsAUS m' (ac_lo F) sp -> VAT psegsAUS m' (V_A F) (set_pc c x) ->
    MemInvAc librep hp AI F RNG (sd_pc d x) s m' (set_pc c x).
  Proof.
    intros F RNG d s m m' c x sp k AOK MIc PLP XR K0 LK SPT MU WM MI' STL' V'.
    pose proof (ArmReadA.rd_pre_ofA librep hp AI F RNG d s m c AOK MIc PLP)
      as (WFC & PRE & RO & SHB0 & SZV0 & SZP0 & RV & RP & VIM & PLP').
    pose proof MIc as MIc0. apply MemInvAc_iff in MIc0. destruct MIc0 as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (v_belowA F AOK) as VLO.
    assert (ET : d_t (sd_pc d x) = d_t d) by (destruct d; reflexivity).
    destruct (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as (STL & STH).
     
    assert (HW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.win_vs F (sp - k)
                   [(V_A F + 16, V_A F + 24); (sp - k, sp)]).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.win_vs.
      apply Forall_cons; [left; cbn [fst snd]; unfold SAU_V_SIZE; lia|].
      apply Forall_cons; [right; cbn [fst snd]; lia|]. apply Forall_nil. }
    assert (WA : warmA F [(V_A F + 16, V_A F + 24); (sp - k, sp)] [])
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpCloseSAU.warmA_of_vsSAU; [exact HW| exact LK]).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (HA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.win_amem [(V_A F + 16, V_A F + 24); (sp - k, sp)]).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.win_vs_amem;
        [exact HW| exact RVA| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in *; unfold ARM_STACK_A in *; lia
        | unfold ARM_STACK_A in *; lia]. }
    assert (DJI : forall A n, A + n <= V_A F -> disjoint_from [(V_A F + 16, V_A F + 24); (sp - k, sp)] A n).
    { intros A n H1. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.disjoint_from_vs;
        [exact HW| left; exact H1| left; unfold SAU_V_SIZE in VLO; lia]. }
     
    assert (STH' : stk psegsAUS m' sp (ac_sp F)).
    { eapply (stk_transport_disjoint psegsAUS); [exact STH| exact MU| exact WM|].
      cbn [disjoint_from]. split; [right; unfold SAU_V_SIZE in VLO; lia| split; [right; lia| exact I]]. }
    assert (STK' : stk psegsAUS m' (ac_lo F) (ac_sp F)) by (eapply stk_merge; [exact STL'| exact STH'| lia]).
    assert (SO' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StdioFilesA.stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.stdout_file_munchA; [exact SO| exact MU| apply DJI| apply DJI];
        first [ (unfold V_A, SAU_V_OFF; lia) | img_below ]. }
    assert (SZ0' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shz0_munch_band; [exact SZ0| exact MU| exact HA| | |];
        unfold ARM_STACK_A in *; lia. }
    assert (SCR' : scratch_okA m' (sd_pc d x) LA).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.scratch_okA_munchD;
        [exact SCR| exact ET| exact MU| apply DJI; first [ (unfold V_A, SAU_V_OFF; lia) | img_below ]..|].
      intros b Hb. assert (HbL2 : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (V_apart_blk AI F 0 RNG s LA LBL m HP AOK b HbL2) as VB.
      pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m b HP HbL2) as (_ & _ & BR).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.disjoint_from_vs; [exact HW| lia| left; unfold ARM_STACK_A in *; lia]. }
    assert (SYS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (zt_sys (d_t (sd_pc d x)))).
    { rewrite ET. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.sys_cells_imgSAU; [exact SYSC| exact MU|].
      apply DJI. lia. }
    assert (SB' : sbufs_cellsA m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.sbufs_cellsA_img; [exact SBUF| exact MU|]. apply DJI. lia. }
    refine (minvc_close_armA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG d (sd_pc d x) s s m m'
              [(V_A F + 16, V_A F + 24); (sp - k, sp)] [] c (set_pc c x)
              LA LBL errv MO AOK MU WM WA SI MI' STK' SO' eq_refl SZ0' SCR' V'
              (vm_rel_sd_pc28A hp (ac_pay F) (ac_cfg F) d c x REL) (vm_wf_sd_pc28A d x WF XR)
              _ _ _ _ _ _ _ _ _ _ SYS' SB' _).
    all: first [ reflexivity | (destruct c; reflexivity) | (destruct d; reflexivity)
               | (intros i0 g0 Hi Hg; exact (GZB i0 g0 Hi Hg)) ].
  Qed.

  

  Lemma presF_vsA : forall F (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : dstate aptrA zt zobj) s m m' c
      W LOW,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.win_vs F LOW W -> ac_lo F + 4096 <= LOW ->
    munch W m m' -> wmono psegsAUS m m' -> presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG d s m m' c W LOW AOK MIc HW HL MU WM.
    apply MemInvAc_iff in MIc. destruct MIc as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    assert (WA : warmA F W [])
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpCloseSAU.warmA_of_vsSAU; [exact HW| exact HL]).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    exact (presF_armA AI F RNG s LA LBL m m' W [] HP AOK MU WM WA SI).
  Qed.

   
  Lemma presF_callA : forall F (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : dstate aptrA zt zobj) s m m'
      c sp k,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> 0 <= k -> ac_lo F + 4096 <= sp - k -> sp <= ac_sp F ->
    munch [(V_A F + 16, V_A F + 24); (sp - k, sp)] m m' -> wmono psegsAUS m m' -> presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG d s m m' c sp k AOK MIc K0 LK SPT MU WM.
    eapply (presF_vsA F RNG d s m m' c _ (sp - k) AOK MIc); [| exact LK| exact MU| exact WM].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.win_vs.
    apply Forall_cons; [left; cbn [fst snd]; unfold SAU_V_SIZE; lia|].
    apply Forall_cons; [right; cbn [fst snd]; lia|]. apply Forall_nil.
  Qed.

   
  Lemma dfk_presA : forall (F : actxA) (FB : Z) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) st
      (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (m0 m m' : word -> option byte),
    actx_okA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG st
                    (LB ++ ac_fk (arm_ctxA F FB)) m0 ->
    presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' -> dfkA FB m -> dfkA FB m'.
  Proof.
    intros F FB RNG st LB m0 m m' AOK HA H (HD & (bs & HL) & HS).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DsFrameSAU.ds_fk_apartSAU AI F FB RNG st LB m0 HA AOK) as (ST & DJ).
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DsFrameSAU.ds_fk_fsizeSAU as FS.
    pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (cf & INc & VS) & _).
    assert (INB : In (ds_fkblkA FB) (ac_fk (arm_ctxA F FB))) by (unfold arm_ctxA, push_fkA; cbn [ac_fk]; left; reflexivity).
    assert (NV : forall a, FB <= a < FB + 1024 -> ~ winVA (arm_ctxA F FB) a).
    { intros a Ha WV. change (winVA F a) in WV. unfold winVA, V_A, SAU_V_OFF in WV. unfold SAU_V_OFF in VS.
      destruct (DJ _ INc) as [D|D];
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size]
          in D; lia. }
    assert (CL : forall a, FB <= a < FB + 1024 -> aclientA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) a).
    { intros a Ha. unfold aclientA. right; right; left. exists (ds_fkblkA FB). split; [exact INB|].
      unfold ds_fkblkA.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
      split; [lia| exact (NV a Ha)]. }
    split; [|split].
    - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_presFA AI); [exact H| exact HD|].
      intros a Ha. match type of Ha with _ <= _ < _ + ?n => assert (SZ : n = 24) by reflexivity; rewrite SZ in Ha; clear SZ end.
      apply CL. lia.
    - exists bs. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_presFA AI); [exact H| exact HL|].
      intros a Ha. match type of Ha with _ <= _ < _ + ?n => assert (SZ : n = 832) by reflexivity; rewrite SZ in Ha; clear SZ end.
      apply CL. unfold SAU_DS_LOC in Ha. lia.
    - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_presFA AI); [exact H| exact HS|].
      intros a Ha. match type of Ha with _ <= _ < _ + ?n => assert (SZ : n = 108) by reflexivity; rewrite SZ in Ha; clear SZ end.
      unfold shadow_of in Ha. rewrite Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
      assert (RA : FB <= 8 * (a - SHB) + FB mod 8 < FB + 1024) by (Z.div_mod_to_equations; lia).
      unfold aclientA. right; right; right; right. exists (8 * (a - SHB) + FB mod 8). split; [|split].
      + right. exists (ds_fkblkA FB). split; [exact INB|]. unfold ds_fkblkA.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size]. lia.
      + exact (NV _ RA).
      + unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  Qed.

End ArmA28.
