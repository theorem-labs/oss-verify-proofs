(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk ITree Arr FP RunConst Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg StdioFilesA RTlsA ShadowA StackA ShadowWrA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require U_zlinesD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A05_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS A_minvA A_armexitA ASpPresSA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require deflateReset_siteSA deflateTune_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A05_proof_0 SA_A05_walk_0 SA_A05_walk_2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation aptrA := AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).

Definition tune_tail05 (w : option ZArmsGen.defh) (good lazy nice chain : Z) : MDA Z :=
  match w with
  | None => retD DSL_SKIP
  | Some (slot, hn, z, ds) =>
      let '(ds', r) := DeflateApi2.deflateTune_m ds good lazy nice chain in
      bindD (ZArmsGen.hstore slot DslZlib.K_DEF (ZO_def z ds') hn) (fun _ =>
      bindD (DslZlibDS.znote psa_so set_so_psa (SU_A05_proof.tune_line5 good lazy nice chain r)) (fun _ =>
      retD (ZArmsD.rc_okZ r)))
  end.

Lemma tune_mf_slot05 : forall k (d0 d : DS) slot z ds hn,
  ArmKitPA.mfSA k d0 d -> ArmKitPA.mfSA k d0 (deflateReset_siteSA.def_slot_setSA d slot z ds hn).
Proof. intros k d0 [] slot z ds hn M. destruct M. constructor; assumption. Qed.

Lemma tune_mf_note05 : forall (d : DS) line,
  zlength line <= 239 -> d_pc d <= d_fe d -> ArmKitPA.mfSA 1 d (A_nsiteS.vnote_dA true line d).
Proof.
  intros d line LL PC. assert (L0 : 0 <= zlength line) by (unfold zlength; lia).
  unfold A_nsiteS.vnote_dA. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.ltb Z.add fnv_fold zlength].
  - constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - lazymatch goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
      constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia;
      first [exists []; reflexivity | eexists [_]; reflexivity].
Qed.

Lemma tune_arm_frame05 : forall k (d d' : DS), ArmKitPA.mfSA k d d' -> 0 <= k <= 64 -> arm_frame d d'.
Proof. intros k d d' M K. destruct M. constructor; try assumption; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia. Qed.

Section Suffix.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.
  Hypothesis DTUNE : deflateTune_siteSA.deflateTune_siteSA_stmt librep hp AI.
  Hypothesis NOTE : A_nsiteS.note_siteA_stmt librep hp AI.

  

  Lemma tune_frames05 : forall F FB lo mid sv m m',
    (FB + 1024 <= V_A F \/ V_A F + SA_V_SIZE <= FB) ->
    presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' ->
    (forall a, ac_s1 F <= a < 2^64 -> m' (Mem.wa a) = m (Mem.wa a)) ->
    dframeA F FB lo mid sv m -> dfkA FB m -> dframeA F FB lo mid sv m' /\ dfkA FB m'.
  Proof.
    intros F FB lo mid sv m m' DJ PR HI DF (HD & [bs LOC] & SH).
    assert (INB : In (ds_fkblkA FB) (ac_fk (arm_ctxA F FB))) by (left; reflexivity).
    assert (SIZE : AFake_iface.fk_fsize SA_DS_FKC = 1024) by reflexivity.
    assert (OUT : forall a, FB <= a < FB + 1024 -> ~ winVA (arm_ctxA F FB) a).
    { intros a B. change (~ (V_A F <= a < V_A F + SA_V_SIZE)). lia. }
    assert (CLIENT : forall a, FB <= a < FB + 1024 -> aclientA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) a).
    { intros a B. right; right; left. exists (ds_fkblkA FB). split; [exact INB|].
      split; [change (FB <= a < FB + AFake_iface.fk_fsize SA_DS_FKC); rewrite SIZE; exact B|exact (OUT a B)]. }
    split.
    - unfold dframeA in *. pose proof (rw_cells_bound psegsAS m (ac_s1 F) _ DF) as B.
      eapply A_armexitA.rw_cells_agreeA; [exact DF|]. intros a A. apply HI; lia.
    - split.
      + eapply ASpPresSA.rw_cells_presFA; [exact PR|exact HD|]. intros a B. apply CLIENT.
        change (FB <= a < FB + 24) in B. lia.
      + split.
        * exists bs. eapply ASpPresSA.rw_cells_presFA; [exact PR|exact LOC|]. intros a B. apply CLIENT.
          unfold SA_DS_LOC, SA_DS_LOCSZ in B. cbn [cells_size csize Z.of_nat] in B. lia.
        * eapply ASpPresSA.rw_cells_presFA; [exact PR|exact SH|]. intros a B.
          change (shadow_of FB <= a < shadow_of FB + 108) in B.
          set (j := a - shadow_of FB). assert (J : 0 <= j < 108) by (unfold j; lia).
          right; right; right; right. exists (FB + 8*j). split.
          { right. exists (ds_fkblkA FB). split; [exact INB|].
            change (FB <= FB + 8*j < FB + AFake_iface.fk_fsize SA_DS_FKC). rewrite SIZE; lia. }
          split; [apply OUT; lia|].
          unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8.
          replace (8*j) with (j*8) by ring. rewrite Z.div_add by lia.
          unfold j, shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. lia.
  Qed.

  Lemma sa5_suffix05 : forall F FB (RNG RNGx : ExecF.footprint) (d0 dx : DS) sx (m0 mx : mem) c sv
        (w : option ZArmsGen.defh) (pv g l n b : Z)
        (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx05 RESV F FB sv -> state05 librep hp AI F FB RNGx dx sx mx c sv -> room05 d0 21 dx ->
    handle05 w pv dx c -> frm0 fc ->
    0 <= g < 2^16 -> 0 <= l < 2^16 -> 0 <= n < 2^16 -> 0 <= b < 256 ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 mx -> AFpZone.fpk (ac_L F) RNG RNGx ->
    ImplA.implMDA RNGx (tune_tail05 w (g mod 259) (l mod 259) (n mod 259) (1 + b mod 128) dx) sx
      (fun r s' RNG' ms' => AFpZone.fpk (ac_L F) RNG RNG' /\
        arm_postSA librep hp AI F FB 5%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz n) (wz b)
            a2 a3 a4 a5 a6 a7 (wz pv) (wz g) (wz l) s9 s10 s11 t3 t4 t5 t6) FR (wz SA5_JOIN) fc None mx (seg_rom psegsAS)).
  Proof.
    intros until fc. intros (AOK & ESP & FBK & LSV & RSV) (FP & MC & (lo & mid & DF) & DK)
         (ROOM & GZ & MF & DI) HW FC G L N B PR FK.
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hn] z] ds]|]; [destruct HW as (H & _); lia|rewrite HW; lia]. }
    unfold ImplA.implMDA. eapply ITreeAU2.implF_evtF; [|intros ms' HX; exact HX].
    unfold arm_regsSA. eapply sa5_tune; [exact PVR|exact G|exact L|exact N|exact B| |].
    - intro P0. destruct w as [[[[slot hn] z] ds]|]; [destruct HW as (H & _); exfalso; lia|].
      apply ExecF.evtF_done. cbn [tune_tail05 retD Monad.mret ITreeAU2.implF ITreeAU2.epostF].
      apply ExecF.evtF_done. split; [exact FK|].
      eapply ArmFrameKitSA.arm_exitSA; [exact FC|unfold DSL_SKIP; lia|exists c; exact MC|exact DF|exact DK|exact PR|].
      eapply tune_arm_frame05; [exact MF|lia].
    - intros PN scratch. destruct w as [[[[slot hn] z] ds]|]; [|exfalso; exact (PN HW)].
      destruct HW as (PV & SL & HN & Hslot & PWS).
      set (gv := g mod 259) in *. set (lv := l mod 259) in *. set (nv := n mod 259) in *.
      set (cv := 1 + b mod 128) in *. replace (b mod 128 + 1) with cv by (unfold cv; lia).
      assert (GR : 0 <= gv < 259) by (apply Z.mod_pos_bound; lia).
      assert (LR : 0 <= lv < 259) by (apply Z.mod_pos_bound; lia).
      assert (NR : 0 <= nv < 259) by (apply Z.mod_pos_bound; lia).
      assert (CR : 1 <= cv <= 128) by (unfold cv; pose proof (Z.mod_pos_bound b 128 ltac:(lia)); lia).
      destruct (DeflateApi2.deflateTune_m ds gv lv nv cv) as [ds' r] eqn:T.
      set (d7 := deflateReset_siteSA.def_slot_setSA dx slot z ds' hn).
      assert (MF7 : ArmKitPA.mfSA 21 d0 d7) by (apply tune_mf_slot05; exact MF).
      pose proof (ArmKitPA.mf_out_bytesA _ _ _ MF7) as OB.
      destruct ROOM as [(_ & _ & RO) _].
      assert (OB7 : d_out_bytes d7 + 239 < 2^63) by (clear - OB RO; unfold ARM_OUT_MAX, ARM_NOTES_MAX in RO; lia).
      destruct (ArmFrameKitSA.arm_site_ofSA F FB AOK FBK) as (SITE & SM0 & SM3 & _).
      pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). pose proof (@ATOP_lo rc) as AL.
      assert (SP32 : ac_s1 F <= ac_sp F - 32) by (unfold SA_DS_FRAME in ESP; lia).
      assert (SP16 : ac_s1 F mod 16 = 0) by (clear - ESP A32; unfold SA_DS_FRAME in ESP; Z.div_mod_to_equations; lia).
      assert (DJ : FB + 1024 <= V_A F \/ V_A F + SA_V_SIZE <= FB).
      { pose proof MC as M. apply A_minvA.MemInvAc_iff in M. destruct M as (LA & LBL & errv & MO).
        exact (proj2 (ArmFrameKitSA.arm_fb_apartSA librep hp AI F FB RNGx dx sx mx c LA LBL errv AOK MO)). }
      rewrite <- PWS. eapply ExecF.evtF_cut.
      { eapply (DTUNE (arm_ctxA F FB) RNGx (ac_s1 F) dx sx mx c slot z ds hn gv lv nv cv);
          [exact SITE|exact FP|exact MC|exact SP32|exact SP16| |exact DI|exact SL|exact Hslot|
           lia|lia|lia|lia|repeat split; lia| |exact FC].
        - change (ac_sp F - ARM_STACK_A + deflateTune_siteSA.DEFLATETUNE_DEPTH_SA <= ac_s1 F).
          pose proof deflateTune_siteSA.dtune_roomframeSA as D. apply Z.leb_le in D. lia.
        - unfold SA5_RET_TUNE. vm_compute. reflexivity. }
      intros ms7 P7. unfold deflateTune_siteSA.dtune_postSA in P7. rewrite T in P7. fold d7 in P7.
      destruct P7 as (u0 & u1 & u2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & u3 & u4 & u5 & u6 & fc7 & m7 & -> & FC7 & R & MC7 & DI7 & PR7 & WM7 & HI7).
      rewrite (MState.ret_pc_even SA5_RET_TUNE) by (unfold SA5_RET_TUNE; cbn; lia).
      eapply sa5_s6. apply ExecF.evtF_done.
      set (line := SU_A05_proof.tune_line5 gv lv nv cv r).
      unfold tune_tail05. rewrite T.
      lazymatch goal with |- _ ?ms =>
        change (ImplA.implMDA RNGx
          (mbind (DslZlibDS.znote psa_so set_so_psa line d7)
            (fun p : unit * DS => mret (ZArmsD.rc_okZ r, snd p))) sx
          (fun res sf Rf ms' => AFpZone.fpk (ac_L F) RNG Rf /\
            arm_postSA librep hp AI F FB 5%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) res sf Rf ms') ms)
      end.
      eapply ImplAKit.implMDA_bind.
      { eapply (NOTE (arm_ctxA F FB) RNGx d7 sx m7 c ZF_def_tune_g line
          [PA_i gv; PA_i lv; PA_i nv; PA_i cv; PA_i r] SA5_FMT (ac_s1 F) []);
          [exact SITE|exact FP|exact MC7|exact SM0|exact SM3| | |exact SP16| | | | | | | |exact OB7|exact FC7].
        - change (ac_sp F - ARM_STACK_A + A_nsiteS.NOTE_STACK_A <= ac_s1 F).
          unfold SA_DS_FRAME in ESP. unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A. lia.
        - change (ac_s1 F + 8*0 <= ac_sp F - 32). lia.
        - cbn [u64s]. apply bytes_at_nil. unfold ARM_STACK_A, SA_DS_FRAME in *. lia.
        - vm_compute; reflexivity.
        - cbn [A_nsiteS.args_staticA app]. repeat (split; [apply SU_A15_lib.arg_i_ofSU; lia|]). exact I.
        - unfold line, SU_A05_proof.tune_line5, nl. apply U_zlinesD.zline_def_tune; lia.
        - vm_compute; reflexivity.
        - apply SU_A05_proof.tune_line5_len.
        - apply SU_A05_proof.tune_line5_bytes. }
      intros [u d8] s8 R8 ms8 (FK8 & P8). unfold A_nsiteS.note_postA in P8. cbn [snd] in P8.
      destruct P8 as (v0 & v1 & v2 & p0 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & v3 & v4 & v5 & v6 & FR8 & fc8 & m8 & -> & FC8 & -> & MC8 & PR8 & MU8 & WM8 & HI8).
      rewrite (MState.ret_pc_even SA5_RET_NOTE) by (unfold SA5_RET_NOTE; cbn; lia).
      apply ImplAKit.implMDA_ret. eapply sa5_s7; [exact R|]. apply ExecF.evtF_done.
      split; [eapply AFpZone.fpk_trans; [exact FK|exact FK8]|].
      pose proof (ASpPresSA.presFA_trans AI _ _ _ _ _ PR7 PR8) as PRES.
      assert (HB : forall a, ac_s1 F <= a < 2^64 -> m8 (Mem.wa a) = mx (Mem.wa a)).
      { intros a H. rewrite (HI8 a H). exact (HI7 a H). }
      destruct (tune_frames05 F FB lo mid sv mx m8 DJ PRES HB DF DK) as [DF8 DK8].
      eapply ArmFrameKitSA.arm_exitSA.
      + exact FC8.
      + change (0 <= (if r =? 0 then 0 else 1) <= 2). destruct (r =? 0); lia.
      + eexists; exact MC8.
      + exact DF8.
      + exact DK8.
      + eapply ASpPresSA.presFA_trans; [exact PR|]. eapply ArmFrameKitSA.presFA_weakenSA; [|exact PRES]. intros a H; right; exact H.
      + eapply (tune_arm_frame05 (21+1)); [|lia]. eapply ArmKitPA.mf_transA; [exact MF7| |lia|lia].
        apply tune_mf_note05; [apply (proj2 (SU_A05_proof.tune_line5_len _ _ _ _ _))|].
        pose proof (ArmKitPA.mf_feA _ _ _ MF7). pose proof (ArmKitPA.mf_pcA _ _ _ MF7). lia.
  Qed.
End Suffix.
