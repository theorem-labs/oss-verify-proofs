(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzqS GzqM SysState SysAbsentOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ArmFrameKitSA ArmNoteRetStmtSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS AFpZoneSAU LawsGlueA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKit25SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hget0_siteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A54_note EofBodyAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A54_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LiteralDataAU LiteralNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).

 
Ltac exact_last_prem54 T :=
  lazymatch T with
  | ?A -> ?B => lazymatch B with
               | _ -> _ => exact_last_prem54 B
               | _ => exact A
               end
  end.

 
Ltac exact_prem2_54 T := lazymatch T with _ -> ?A -> _ => exact A end.

#[local] Abbreviation rd_keep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep.
#[local] Abbreviation rw_cells_keep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
#[local] Abbreviation u8DA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA.

 
Ltac nr_size54 H :=
  repeat match type of H with
         | context [Z.of_nat ?n] =>
             lazymatch n with
             | context [cells_size] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in H
             end
         end.

 
Lemma hg_next54 : forall d : DS, sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) = snd (u8DA d).
Proof.
  intros d. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA.
  destruct (Z.leb_spec (d_fe d) (d_pc d)) as [LE|LT].
  - replace (d_pc d <? d_fe d) with false by (symmetry; apply Z.ltb_ge; lia). destruct d; reflexivity.
  - replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.
Lemma hg_dh54 : forall (d : DS) p, d_h (sd_pc d p) = d_h d.
Proof. intros [] p; reflexivity. Qed.

 
Lemma mf_pc1_54 : forall d : DS, d_pc d <= d_fe d ->
  mfSA 0 d (sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)).
Proof.
  intros d H.
  destruct (Z.ltb_spec (d_pc d) (d_fe d)) as [L|L];
    destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity).
Qed.

Section Arm54Cl.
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
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

   
  Hypothesis NOTE : LiteralNoteAU.note_site_literal librep hp AI.

   
  Lemma NT54_closeSA :
    ltac:(let T := type of (@EofBodyAU.sa54_core rc RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf
                              zser_gz zser_fd librep hp AI) in
          exact_last_prem54 T).
  Proof using NOTE.
    intros F FB RNG d0 d s m sv v t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           CTX ST RM VR FRM.
    destruct CTX as (AOK & ESP & BK & LSV & RSV).
    destruct ST as (c & FPA & MC & (lo & mid & DF) & DK).
    destruct RM as (ROOM0 & GZR0 & MF & DI).
    destruct (ArmFrameKitSA.arm_site_ofSA F FB AOK BK) as (SITE & SM0 & SM3 & INF).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (SAU_A54_note.ge54A_line_len v) as LL.
    assert (OB : d_out_bytes d + 239 < 2^63).
    { destruct ROOM0 as ((HPC & HAN & HOB) & _). destruct MF. unfold ARM_OUT_MAX, ARM_NOTES_MAX in HOB. lia. }
    assert (PCD : d_pc d <= d_fe d) by (destruct MF; lia).
    unfold EofBodyAU.mNT54.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { unfold arm_regsSAU.
      eapply (NOTE (arm_ctxA F FB) RNG d s m c SAU_A54_note.ZF_gz_eof54A _ (SAU_A54_note.ge54A_args v)
                SA54_FMT (ac_s1 F) []).
      - exact SITE.
      - exact FPA.
      - exact MC.
      - exact SM0.
      - exact SM3.
      - unfold arm_ctxA, push_fkA. cbn [ac_sp].
        unfold ARM_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A, SAU_DS_FRAME in *. lia.
      - change (zlength (@nil word)) with 0. unfold arm_ctxA, push_fkA. cbn [ac_sp]. unfold SAU_DS_FRAME in *. lia.
      - clear - A32 ESP. unfold SAU_DS_FRAME in *. Z.div_mod_to_equations. lia.
      - cbn [u64s]. apply bytes_at_nil. unfold ARM_STACK_A, SAU_DS_FRAME in *. lia.
      - pose proof SAU_A54_note.ge54A_fmt_static as HC.
        apply Bool.andb_true_iff in HC as (HN & PASS). apply Bool.andb_true_iff in HN as (ROW & NUL).
        apply Z.eqb_eq in NUL. split; [|exact (conj NUL PASS)].
        eapply LiteralDataAU.literal_checked; [exact ROW| | |].
        + destruct MC as (la & lb & er & MM). unfold A_minvA.MemInvAo in MM. tauto.
        + destruct MC as (la & lb & er & MM). apply (fun H : glob_shzSAU m => proj1 H). unfold A_minvA.MemInvAo in MM. tauto.
        + exact (proj1 (proj2 (proj2 (proj2 FPA)))).
      - exact (SAU_A54_note.ge54A_args_static v a3 a4 a5 a6 a7 VR).
      - exact (SAU_A54_note.ge54A_renders_args v VR).
      - exact (SAU_A54_note.ge54A_fp_calls_args v).
      - exact LL.
      - exact (SAU_A54_note.ge54A_line_bytes v).
      - exact OB.
      - exact FRM. }
     
    cbv beta. intros [u d'] s' RNG' ms' (FPK & PO).
    pose proof (ArmNoteRetSA.arm_note_retSA librep hp AI) as NR.
    unfold ArmNoteRetStmtSA.arm_note_ret_stmtSA in NR.
    destruct (NR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AOK ESP BK FPA FPK LSV DF DK PO)
      as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR' & fc' & m'
          & EMS & FRM' & ED & MC' & DF' & DK' & PR' & FPA').
    cbn [fst snd] in ED, MC' |- *.
    assert (RP : ret_pc (wz SA54_RET_NOTE) = wz SA54_RET_NOTE) by (apply bv_eq; vm_compute; reflexivity).
    rewrite RP in EMS.
    unfold EofBodyAU.nt_post54. split; [exact FPK|].
    exists b0, fc', m'.
    split.
    { unfold EofBodyAU.ret54.
      exists (wz SA54_RET_NOTE), u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR'. exact EMS. }
    split; [exact FRM'|].
    split.
    { eexists. split; [exact FPA'|]. split; [exact MC'|]. split; [exists lo, mid; exact DF'| exact DK']. }
    split; [exact PR'|].
     
    rewrite ED.
    split; [exact ROOM0|]. split; [exact GZR0|]. split.
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_transA 0 1 d0 d _ MF
               (ArmNoteRetSA.mf_vnoteA _ d (proj2 LL) (Z.le_trans 0 1 _ ltac:(lia) (proj1 LL)) PCD)
               ltac:(lia) ltac:(lia)).
    - apply ArmNoteRetSA.dinv_vnoteA; [split; [exact (Z.le_trans 0 1 _ ltac:(lia) (proj1 LL))| exact (proj2 LL)]| exact OB| exact DI].
  Qed.

   
   
  Lemma implMDA_bindD54c : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG' (f a d') s' Q ms') ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (bindD ma f d) s Q ms.
  Proof using Type.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_run54c : forall {A} RNG (f : MDA A) (g : DS -> A * DS) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG (Q (g d) s RNG) ms ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (f d) s Q ms.
  Proof using Type.
    intros A RNG f g d s Q ms RUN H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA. rewrite RUN.
    fold (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (mret (g d)) s Q ms).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. exact H.
  Qed.

   
  Lemma v_below_s1_54 : forall (F : actxA), actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    V_A F + 24 <= ac_s1 F - 64.
  Proof using Type.
    intros F AOK ESP.
    destruct AOK as (A32 & ALO & ARS & SPAB & AB47 & FR32 & INB & ATP & FAKE & FKA & VFK & _).
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as BLKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in BLKF.
    assert (KA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS <= ATOP).
    { pose proof ATOP_range as (R & _).
      assert (M0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS <= ATOP_MIN) by (vm_compute; discriminate).
      lia. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk in BLKF.
    unfold V_A, VSIZE, SAU_V_OFF, SAU_V_SIZE, ARM_STACK_A, SAU_DS_FRAME in *.
    lia.
  Qed.

   
  Lemma rd_keep_eqN54 : forall (m m' : mem) x,
    m' (wa x) = m (wa x) -> (wview psegsAUS m (wa x) <> None -> wview psegsAUS m' (wa x) <> None) ->
    rd_keep psegsAUS m m' x.
  Proof using Type.
    intros m m' x E W. split; [| exact W].
    lazymatch goal with |- ?h _ _ _ = _ => unfold h end. rewrite E. reflexivity.
  Qed.

  

  Lemma dfk_client54 : forall (F : actxA) (FB : Z) RNG (d : DS) s (m m' : mem) c,
    actx_okA F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dfkA FB m ->
    presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' -> dfkA FB m'.
  Proof using Type.
    intros F FB RNG d s m m' c AOK BK MC DK PV.
    destruct (ArmFrameKitSA.arm_site_ofSA F FB AOK BK) as (SITE & _ & _ & INF).
    assert (AP : FB <> ac_fr F /\ (FB + 1024 <= V_A F \/ V_A F + SAU_V_SIZE <= FB)).
    { destruct MC as (LA & LBL & errv & MO).
      eapply ArmFrameKitSA.arm_fb_apartSA; [exact AOK| exact MO]. }
    destruct AP as (_ & APV).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & _).
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in BK.
    pose proof BK as BK'.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in BK'.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (NW : forall x, FB <= x < FB + 864 -> ~ winVA (arm_ctxA F FB) x).
    { intros x Hx. unfold winVA. change (V_A (arm_ctxA F FB)) with (V_A F). lia. }
    assert (KA : forall x, FB <= x < FB + 864 -> rd_keep psegsAUS m m' x).
    { intros x Hx.
      assert (CL : aclientA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) x).
      { unfold aclientA. right; right; left. exists (ds_fkblkA FB). split; [exact INF|].
        unfold ds_fkblkA.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024.
        split; [lia| exact (NW x Hx)]. }
      destruct (PV x ltac:(lia) CL) as [E WV]. apply rd_keep_eqN54; assumption. }
    assert (KS : forall j, 0 <= j < 108 -> rd_keep psegsAUS m m' (shadow_of FB + j)).
    { intros j Hj.
      assert (ESJ : shadow_of (FB + 8 * j) = shadow_of FB + j).
      { rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
      assert (CL : aclientA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) (shadow_of FB + j)).
      { unfold aclientA. right; right; right; right. exists (FB + 8 * j). split.
        - right. exists (ds_fkblkA FB). split; [exact INF|].
          unfold ds_fkblkA.
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
          change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024. lia.
        - split; [apply NW; lia| symmetry; exact ESJ]. }
      assert (R64 : 0 <= shadow_of FB + j < 2 ^ 64) by (rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
      destruct (PV _ R64 CL) as [E WV]. apply rd_keep_eqN54; assumption. }
    destruct DK as (H1 & (bs & H2) & H3). unfold dfkA. split; [| split].
    - eapply rw_cells_keep; [exact H1|]. intros x Hx. nr_size54 Hx. apply KA. lia.
    - exists bs. eapply rw_cells_keep; [exact H2|]. intros x Hx. nr_size54 Hx. apply KA.
      unfold SAU_DS_LOC in *. lia.
    - eapply rw_cells_keep; [exact H3|]. intros x Hx. nr_size54 Hx.
      replace x with (shadow_of FB + (x - shadow_of FB)) by lia. apply KS. lia.
  Qed.

   
  Hypothesis HGET0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.hget0_siteSAU.hget0_siteSAU_stmt librep hp AI.
  Hypothesis LR_KINDS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LawsGlueA.LR_KINDS_lawA librep hp.

   
  Lemma GQ54_closeSA :
    ltac:(let T := type of (@EofBodyAU.sa54_core rc RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf
                              zser_gz zser_fd librep hp AI) in
          exact_prem2_54 T).
  Proof using HGET0 LR_KINDS.
    intros F FB RNG d s m sv t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc CTX ST RM FRM.
    destruct CTX as (AOK & ESP & BK & LSV & RSV).
    destruct ST as (c & FPA & MC & (lo & mid & DF) & DK).
    destruct RM as (ROOM0 & GZR0 & MF & DI).
    destruct (ArmFrameKitSA.arm_site_ofSA F FB AOK BK) as (SITE & _ & _ & _).
    assert (LE : d_pc d <= d_fe d) by (destruct MF; lia).
    assert (LP : 0 < zlength (d_prog d)) by exact (proj2 ROOM0).
    pose proof (v_below_s1_54 F AOK ESP) as VB.
    assert (LRm : exists ps LA LBL, librep m d ps LA LBL).
    {  
      destruct MC as (LA & LBL & errv & MO).
      pose proof MO as (_ & _ & _ & _ & _ & _ & LR & _).
      do 3 eexists. exact LR. }
    unfold EofBodyAU.mGQ54, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.gzq_handle.
    eapply implMDA_bindD54c.
    { unfold arm_regsSAU.
      eapply (HGET0 (arm_ctxA F FB) RNG d s m c OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ (ac_s1 F)).
      - exact SITE.
      - exact FPA.
      - exact MC.
      - exact LP.
      - cbn. tauto.
      - unfold arm_ctxA, push_fkA. cbn [ac_sp]. unfold ARM_STACK_A, SAU_DS_FRAME in *. lia.
      - unfold arm_ctxA, push_fkA. cbn [ac_sp]. unfold SAU_DS_FRAME in *. lia. }
     
    intros w d' s' RNG' ms' (FK & PO).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.hget0_siteSAU.hget0_postSAU in PO.
    cbn [fst snd] in PO.
    destruct PO as (y1 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m' & EMS & ES & ED & MC' & A0R & FOUND & MU & WM & PRW).
    subst s' d'.
    assert (RPC : ret_pc (wz SA54_RET_HGET) = wz SA54_RET_HGET) by (apply bv_eq; vm_compute; reflexivity).
    rewrite RPC in EMS.
    set (pc1 := if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) in *.
    assert (MF1 : mfSA 0 d (sd_pc d pc1)) by exact (mf_pc1_54 d LE).
    assert (DI1 : dinv (sd_pc d pc1)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.prstep_dinv d _); [| exact LE| exact DI].
      unfold pc1. rewrite hg_next54. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.u8D_prstep. }
    assert (FPA' : fpA F RNG').
    { first [change (fpA (arm_ctxA F FB) RNG') | idtac].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc; [exact SITE| exact MC'| exact FK| exact FPA]. }
    assert (DF' : dframeA F FB lo mid sv m').
    { eapply ArmFrameKitSA.dframeA_keepSA; [exact LSV| exact DF| exact MU| exact WM|].
      change (V_A (arm_ctxA F FB)) with (V_A F). cbn [disjoint_from fst snd].
      repeat (split; [lia|]); exact I. }
    assert (DK' : dfkA FB m') by exact (dfk_client54 F FB RNG d s m m' c AOK BK MC DK PRW).
    assert (PR' : presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m').
    { eapply ArmFrameKitSA.presFA_weakenSA; [| exact PRW]. intros a H. unfold winArmSAU. right. exact H. }
    destruct w as [[slot e]|]; cbv beta iota in EMS, A0R, FOUND |- *.
    -  
      destruct FOUND as (SL & EE & HK & HPN & HPV & PV0).
      assert (IN : In e (d_h d)).
      { rewrite EE in HPN |- *. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nthN_nth in HPN |- *.
        destruct (Nat.lt_ge_cases (N.to_nat slot) (length (d_h d))) as [L|L].
        - apply nth_In. exact L.
        - rewrite nth_overflow in HPN by exact L. cbn in HPN. exfalso. exact (HPN eq_refl). }
      destruct LRm as (ps & LA & LBL & LRm).
      destruct (LR_KINDS m d ps LA LBL e LRm IN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HK) as (g & HG).
      rewrite HG. cbv beta iota.
      apply (implMDA_run54c RNG' _ (fun d0 : DS => (Some (slot, h_n e, g), d0))); [intros s0; reflexivity|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      unfold EofBodyAU.gq_post54. cbn [fst snd].
      split; [exact FK|].
      exists (nthN slot (pws c) 0), fc, m', (set_pc c pc1).
      split.
      { rewrite EMS. unfold EofBodyAU.ret54, arm_regsSAU. do 16 eexists. reflexivity. }
      split; [exact FRM|].
      split; [exact (conj FPA' (conj MC' (conj (ex_intro _ lo (ex_intro _ mid DF')) DK')))|].
      split; [exact PR'|].
      split; [exact (conj ROOM0 (conj GZR0 (conj MF1 DI1)))|].
      unfold EofBodyAU.gzslot54.
      split; [lia|]. split; [exact SL|]. split.
      + rewrite hg_dh54, <- EE. exact HG.
      + first [reflexivity | (destruct c; reflexivity)].
    -  
      apply (implMDA_run54c RNG' _ (fun d0 : DS => (None, d0))); [intros s0; reflexivity|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      unfold EofBodyAU.gq_post54. cbn [fst snd].
      split; [exact FK|].
      exists 0, fc, m', (set_pc c pc1).
      split.
      { rewrite EMS. unfold EofBodyAU.ret54, arm_regsSAU. do 16 eexists. reflexivity. }
      split; [exact FRM|].
      split; [exact (conj FPA' (conj MC' (conj (ex_intro _ lo (ex_intro _ mid DF')) DK')))|].
      split; [exact PR'|].
      split; [exact (conj ROOM0 (conj GZR0 (conj MF1 DI1)))| reflexivity].
  Qed.
End Arm54Cl.
