(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_frame_hdr P_tr_U0_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_frame_hdr_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import A_frame_hdrF_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require A_frame_hdrF_spec_r2_proof dsl_fetch_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition SAU_TR_U0L : Z := (addr! (AddrAUS.f_target_run + 0xcd8)).    
Definition SAU_TR_U0E : Z := (addr! (AddrAUS.f_target_run + 0xd38)).    
Definition SAU_TR_U0T : Z := (addr! (AddrAUS.f_target_run + 0xd58)).    

Section TrU0.
  Context {rc : runConstT}.

   
  Lemma SAU_tr_U0_head : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
    ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU S1 GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 0) x24
                                    x28 x29 x30 x31) F (Z_to_bv 64 SAU_TR_U0L) fc None m (seg_rom psegsAUS)) ->
    ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU S1 GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24
                                    x28 x29 x30 x31) F (Z_to_bv 64 SAU_UNREACHED) fc None m (seg_rom psegsAUS)).
  Proof. intros until x31. intros K. unfold lregs0SAU in *. unfold SAU_UNREACHED. zstep. unfold SAU_TR_U0L in K. exact K. Qed.

   
  Lemma SAU_tr_U0_end : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB : Z) (v1 : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
    AddrAUS.img_hi <= V -> V + VSIZE <= 2^64 -> VAT psegsAUS m V v1 -> vmc_wf v1 -> mem_inv psegsAUS m -> rng RNG V VSIZE ->
    (forall (m' : word -> option byte),
       VAT psegsAUS m' V (set_pc v1 (mv_frame_end v1)) -> munch [(V + 16, V + 24)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU S1 GP SPE V FB x1 x5 x6 x7 (Z_to_bv 64 (mv_prog_len v1)) (Z_to_bv 64 (mv_frame_end v1))
                                       x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
                                  F (Z_to_bv 64 (if mv_frame_end v1 <? mv_prog_len v1 then SAU_TR_U0L else SAU_TR_U0T)) fc None m'
                                  (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU S1 GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
                                F (Z_to_bv 64 SAU_TR_U0E) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros VI VB V0 WF MI RV K. unfold lregs0SAU in *. unfold VSIZE in *.
    pose proof (munch_refl [(V + 16, V + 24)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    pose proof (wf_prog_len v1 WF) as R1. pose proof (wf_frame_end v1 WF) as R2. unfold zu64 in R1, R2.
    unfold SAU_TR_U0E. vat_open V0.
    zstep. zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_frame_end v1) (mv_prog_len v1)) as [LT|GE].
    - brF_t Br. clear Br.
      replace (mv_frame_end v1 <? mv_prog_len v1) with true in K by (symmetry; apply Z.ltb_lt; exact LT).
      unfold SAU_TR_U0L in K. eapply K; [vat_close; eassumption| eassumption| eassumption| eassumption].
    - brF_f Br. clear Br. zstep.
      replace (mv_frame_end v1 <? mv_prog_len v1) with false in K by (symmetry; apply Z.ltb_ge; exact GE).
      unfold SAU_TR_U0T in K. eapply K; [vat_close; eassumption| eassumption| eassumption| eassumption].
  Qed.

  

  Lemma SAU_tr_U0_tail : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB n : Z) (v : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31 : word),
    AddrAUS.img_hi <= V -> V + VSIZE <= 2^64 -> 0 <= n -> mv_n_chk v + n < 2^64 -> mv_n_fail v + n < 2^64 ->
    VAT psegsAUS m V v -> vmc_wf v -> mem_inv psegsAUS m -> rng RNG V VSIZE ->
    (n = 0 -> ExecF.evtF psegsAUS RNG Q
                (MS (lregs0SAU S1 GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 n) x24 x28 x29 x30 x31)
                    F (Z_to_bv 64 SAU_TD_HEAD) fc None m (seg_rom psegsAUS))) ->
    (forall (m' : word -> option byte), n <> 0 ->
       VAT psegsAUS m' V (utail_vmc v n) -> munch [(V + 120, V + 140)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       ExecF.evtF psegsAUS RNG Q
         (MS (lregs0SAU S1 GP SPE V FB (Z_to_bv 64 SAU_TD_HEAD) x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 AddrAUS.d___str__36)
                      (Z_to_bv 64 n) (Z_to_bv 64 (mv_step_max v)) x14 x15 x16 x17 x20 (Z_to_bv 64 n) x24 x28 x29 x30 x31)
             F (Z_to_bv 64 AddrAUS.f_dsl_vnote) fc None m' (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU S1 GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 n) x24
                                    x28 x29 x30 x31)
                                F (Z_to_bv 64 SAU_TR_U0T) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros VI VB N0 B1 B2 V0 WF MI RV K0 K1. unfold lregs0SAU in *. unfold VSIZE in *.
    pose proof (munch_refl [(V + 120, V + 140)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    pose proof (wf_n_chk v WF) as R1. pose proof (wf_n_fail v WF) as R2. pose proof (wf_step_max v WF) as R3.
    unfold zu64 in R1, R2, R3.
    unfold SAU_TR_U0T.
     
    zstep. destruct (Z.eq_dec n 0) as [E0|NE0].
    { brF_t Br. clear Br. unfold SAU_TD_HEAD in K0. apply (K0 E0). }
    brF_f Br. clear Br.
    vat_open V0.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    unfold SAU_TD_HEAD in K1.
    eapply (K1 _ NE0); [unfold utail_vmc; vat_close; eassumption| eassumption| eassumption| eassumption].
  Qed.
   
  Lemma SAU_tr_U0_body : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB lo n : Z) (v : vmc)
      (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31 : word),
    VAT psegsAUS m V v -> u8ro psegsAUS m (mv_prog v) payload -> mem_inv psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.fetch_pre_r2 V v payload ->
    stk psegsAUS m lo S1 -> lo + 80 <= S1 -> ATOP <= lo -> (V + VSIZE <= lo \/ S1 <= V) -> mv_prog v + mv_prog_len v <= lo ->
    mv_pc v < mv_prog_len v ->
    shbase_ok psegsAUS m -> shz0 psegsAUS m V VSIZE -> shz0 psegsAUS m (mv_prog v) (mv_prog_len v) ->
    amem_rng V VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> AddrAUS.img_hi <= V ->
    rng RNG lo (S1 - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    rng RNG V VSIZE -> rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    0 <= n -> n + 1 < 2^64 ->
    (forall (m' : word -> option byte) (y1 y5 y6 y10 y11 y12 y13 y14 y15 y16 y17 : word),
       VAT psegsAUS m' V (ubody_vmc v payload) -> u8ro psegsAUS m' (mv_prog v) payload -> stk psegsAUS m' lo S1 ->
       munch [(V + 16, V + 40); (S1 - 80, S1)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       shbase_ok psegsAUS m' -> shz0 psegsAUS m' V VSIZE -> shz0 psegsAUS m' (mv_prog v) (mv_prog_len v) ->
       ExecF.evtF psegsAUS RNG Q
         (MS (lregs0SAU S1 GP SPE V FB y1 y5 y6 x7 y10 y11 y12 y13 y14 y15 y16 y17 x20
                      (Z_to_bv 64 (n + ucnt (mv_prog_len v) payload (mv_pc v))) x24 x28 x29 x30 x31)
             F (Z_to_bv 64 (if hdr_fe (mv_prog_len v) payload (mv_pc v) <? mv_prog_len v then SAU_TR_U0L else SAU_TR_U0T)) fc None m'
             (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU S1 GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 n) x24
                                    x28 x29 x30 x31)
                                F (Z_to_bv 64 SAU_TR_U0L) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros V0 PB MI PRE ST LO LOA VSEP SEPP PCL SHB0 SZV SZP RV RP VIM FSTK FIMG FV FVS FP FPS N0 N1 K.
    pose proof PRE as (WF & AL8 & VP & VB & PL & PCPL & PP & SEP). unfold VSIZE in VB, FV.
    pose proof (wf_pc v WF) as R3. pose proof (wf_prog_len v WF) as R4. pose proof (wf_prog v WF) as R5.
    unfold zu64 in R3, R4, R5.
    pose proof (frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as (HB1 & HB2 & HB3).
    pose proof (hdr_fe_gt (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as HG.
    pose proof (munch_refl [(V + 16, V + 40); (S1 - 80, S1)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    assert (VPB : V + VSIZE <= 2^47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
    assert (PPB : mv_prog v + mv_prog_len v <= 2^47) by (unfold amem_rng, HIGHMEM_LO, SHB in RP; lia).
    assert (VPOS : S1 <= V \/ V + VSIZE <= S1 - 80) by lia.
    unfold lregs0SAU. unfold SAU_TR_U0L.
     
    zstep. zstep.
    call ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.A_frame_hdrF_spec_r2_proof.A_frame_hdrF_spec_r2_proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.dsl_fetch_specA_r2_proof.dsl_fetch_specA_r2_proof) RNG S1 V v payload lo).
    all: try (first [eassumption | (unfold VSIZE in *; lia)]).
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m1 end.
    match goal with H : VAT psegsAUS m1 V (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_post_vmc_r2 v payload) |- _ => rename H into V2 end.
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_post_vmc_r2 with hdr_post_vmc in V2.
    match goal with H : stk psegsAUS m1 lo S1 |- _ => rename H into ST2 end.
    match goal with H : u8ro psegsAUS m1 (mv_prog v) payload |- _ => rename H into PB2 end.
    match goal with H : mem_inv psegsAUS m1 |- _ => rename H into MI2 end.
    match goal with H : shbase_ok psegsAUS m1 |- _ => rename H into SHB2 end.
    match goal with H : shz0 psegsAUS m1 V VSIZE |- _ => rename H into SZV2 end.
    match goal with H : shz0 psegsAUS m1 (mv_prog v) (mv_prog_len v) |- _ => rename H into SZP2 end.
    match goal with H : munch _ m m1 |- _ => rename H into MU1 end.
    match goal with H : wmono psegsAUS m m1 |- _ => rename H into WM1 end.
     
    assert (T98 : forall (c : Z) (y1 y5 y6 y10 y11 y12 y13 y14 y15 y16 y17 : word),
      c = n + ucnt (mv_prog_len v) payload (mv_pc v) ->
      ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU S1 GP SPE V FB y1 y5 y6 x7 y10 y11 y12 y13 y14 y15 y16 y17 x20 (Z_to_bv 64 c) x24
                                      x28 x29 x30 x31)
                                  F (Z_to_bv 64 SAU_TR_U0E) fc None m1 (seg_rom psegsAUS))).
    { intros c y1 y5 y6 y10 y11 y12 y13 y14 y15 y16 y17 ->.
      eapply (SAU_tr_U0_end RNG Q GP SPE S1 V FB (hdr_post_vmc v payload) m1 F fc);
        [exact VIM| unfold VSIZE in *; lia| exact V2| apply (hdr_post_wf v payload WF); lia| exact MI2| exact FV|].
      intros m' V' MUe WMe MIe.
      assert (DJ : forall A k, (A + k <= V + 16 \/ V + 24 <= A) -> disjoint_from [(V + 16, V + 24)] A k)
        by (intros A k H; cbn; split; [lia| exact I]).
      assert (WA : ASpKitSAU.win_amem [(V + 16, V + 24)])
        by (constructor; [cbn [fst snd]; unfold amem_rng, HIGHMEM_LO, SHB, VSIZE in *; lia| constructor]).
      eapply K.
      - exact V'.
      - eapply u8ro_transport; [exact PB2| exact MUe| apply DJ; unfold VSIZE in *; lia].
      - eapply stk_transport_disjoint; [exact ST2| exact MUe| exact WMe| apply DJ; unfold VSIZE in *; lia].
      - eapply munch_trans; [exact MU1| eapply munch_weaken; [| exact MUe]]. unfold sub_fp; cbn [outside]; intros; lia.
      - eapply wmono_trans; [exact WM1| exact WMe].
      - exact MIe.
      - destruct SHB2 as [G1 G2]. unfold A_SHGOT, A_SHVAR in *.
        split; (eapply rw_cells_transport; [eassumption| exact MUe| exact WMe|
                apply DJ; unfold A_SHGOT, A_SHVAR; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia]).
      - eapply ASpKitSAU.shz0_munch_band; [exact SZV2| exact MUe| exact WA| lia| unfold VSIZE; lia| lia].
      - eapply ASpKitSAU.shz0_munch_band; [exact SZP2| exact MUe| exact WA| lia| lia| lia]. }
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_raw_r2 with hdr_raw.
    vat_open V2. unfold hdr_post_vmc in V2. vmcbn_in V2.
    set (raw := hdr_raw (mv_prog_len v) payload (mv_pc v)) in *.
    set (pc' := hdr_pc (mv_prog_len v) payload (mv_pc v)) in *.
    set (fe := hdr_fe (mv_prog_len v) payload (mv_pc v)) in *.
    assert (UC : ucnt (mv_prog_len v) payload (mv_pc v) =
                 (if raw =? 255 then (if fe =? pc' then 1 else if Z.lor (zbyte_at payload pc') 8 =? 8 then 0 else 1) else 0)).
    { unfold ucnt. subst raw pc' fe. unfold hdr_raw, hdr_pc, hdr_fe.
      destruct (frame_hdr_fun (mv_prog_len v) payload (mv_pc v)) as [[a b] c]. reflexivity. }
     
    zstep. zstep.
    destruct (Z.eqb_spec raw 255) as [E255|N255].
    2:{  
        brF_t Br. clear Br. apply (T98 n). rewrite UC. lia. }
    brF_f Br. clear Br.
     
    zstep. zstep. zstep.
    destruct (Z.eqb_spec fe pc') as [EQ|NE].
    { brF_t Br. clear Br.   zstep.
      apply (T98 (n + 1)). rewrite UC. lia. }
    brF_f Br. clear Br.
    zstep. zstep. zstep. brF_f B1. clear B1.
     
    zstep. zstep. zstep. zstep.
    replace (0 <? mv_prog v) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (mv_prog v + pc' <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
    change (Z.lxor (Z.b2z true) (Z.b2z false)) with 1.
    first [brF_f B2; try clear B2 | if_false].
     
    zstep. first [brF_f B3; try clear B3 | if_false].
     
    pose proof SZP2 as SZPr. unfold shz0, shadow_of, SHB in SZPr.
    pose proof FPS as FPSr. unfold shadow_of, SHB in FPSr.
    set (NP := nshz (mv_prog v) (mv_prog_len v)) in *.
    assert (NPB : Z.shiftr (mv_prog v + mv_prog_len v - 1) 3 - Z.shiftr (mv_prog v) 3 < Z.of_nat NP).
    { unfold NP, nshz. rewrite Z2Nat.id; [lia|]. pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)). lia. }
    pose proof (shr3_mono (mv_prog v) (mv_prog v + pc') ltac:(lia) ltac:(lia)) as M1.
    pose proof (shr3_mono (mv_prog v + pc') (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M2.
    zstep. zstep.
    unfold SHB.    
    A_u16.shz_rd SZPr (Z.shiftr (mv_prog v + pc') 3 - Z.shiftr (mv_prog v) 3).
    zstep. zstep. if_false.
     
    destruct (nth_error_in payload pc' ltac:(lia) ltac:(lia)) as (b & NB & ZB).
    pose proof (u8ro_read psegsAUS _ (mv_prog v) payload pc' b (wa (mv_prog v + pc')) PB2 NB ltac:(lia) eq_refl) as RB.
    pose proof (zbyte_at_range payload pc') as BR.
    pose proof (lor_lt_pow2 (zbyte_at payload pc') 8 8 ltac:(change (2^8) with 256; lia) ltac:(cbn; lia)) as LR.
    change (2^8) with 256 in LR.
    zstep. zstep. zstep. zstep. rewrite <- ZB.
    destruct (Z.eqb_spec (Z.lor (zbyte_at payload pc') 8) 8) as [B8|NB8].
    - brF_t Br. clear Br.
      apply (T98 n). rewrite UC. lia.
    - brF_f Br. clear Br.   zstep.
      apply (T98 (n + 1)). rewrite UC. lia.
  Qed.

   
  Lemma SAU_tr_U0_loop : forall (fuel : nat) (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB lo n : Z) (v : vmc)
      (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31 : word),
    VAT psegsAUS m V v -> u8ro psegsAUS m (mv_prog v) payload -> mem_inv psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.fetch_pre_r2 V v payload ->
    stk psegsAUS m lo S1 -> lo + 80 <= S1 -> ATOP <= lo -> (V + VSIZE <= lo \/ S1 <= V) -> mv_prog v + mv_prog_len v <= lo ->
    mv_pc v < mv_prog_len v ->
    shbase_ok psegsAUS m -> shz0 psegsAUS m V VSIZE -> shz0 psegsAUS m (mv_prog v) (mv_prog_len v) ->
    amem_rng V VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> AddrAUS.img_hi <= V ->
    rng RNG lo (S1 - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    rng RNG V VSIZE -> rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    0 <= n -> n + Z.of_nat fuel < 2^63 -> mv_prog_len v - mv_pc v <= Z.of_nat fuel ->
    (forall (m' : word -> option byte) (y1 y5 y6 y10 y11 y12 y13 y14 y15 y16 y17 : word),
       let '(n', v') := uloopv fuel v payload n in
       VAT psegsAUS m' V v' -> stk psegsAUS m' lo S1 ->
       munch [(V + 16, V + 40); (S1 - 80, S1)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       ExecF.evtF psegsAUS RNG Q
         (MS (lregs0SAU S1 GP SPE V FB y1 y5 y6 x7 y10 y11 y12 y13 y14 y15 y16 y17 x20 (Z_to_bv 64 n') x24 x28 x29 x30 x31)
             F (Z_to_bv 64 SAU_TR_U0T) fc None m' (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU S1 GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 n) x24
                                    x28 x29 x30 x31)
                                F (Z_to_bv 64 SAU_TR_U0L) fc None m (seg_rom psegsAUS)).
  Proof.
    induction fuel as [|f IH]; intros until x31;
      intros V0 PB MI PRE ST LO LOA VSEP SEPP PCL SHB0 SZV SZP RV RP VIM FSTK FIMG FV FVS FP FPS N0 NF FU K;
      [exfalso; cbn in FU; lia|].
    rewrite Nat2Z.inj_succ in NF, FU.
    pose proof PRE as (WF & _ & _ & _ & PL & PCPL & PP & SEP).
    pose proof (wf_pc v WF) as R3. unfold zu64 in R3.
    pose proof (ucnt_range (mv_prog_len v) payload (mv_pc v)) as C.
    pose proof (ubody_facts v payload WF ltac:(lia)) as (E1 & E2 & E3 & E4 & E5). rewrite E3 in E5.
    eapply (SAU_tr_U0_body RNG Q GP SPE S1 V FB lo n v payload m F fc);
      [exact V0| exact PB| exact MI| exact PRE| exact ST| exact LO| exact LOA| exact VSEP| exact SEPP| exact PCL
      | exact SHB0| exact SZV| exact SZP| exact RV| exact RP| exact VIM| exact FSTK| exact FIMG| exact FV| exact FVS
      | exact FP| exact FPS| exact N0| lia|].
    intros m' y1 y5 y6 y10 y11 y12 y13 y14 y15 y16 y17 V' PB' ST' MU' WM' MI' SHB' SZV' SZP'.
    cbn [uloopv] in K.
    destruct (Z.ltb_spec (hdr_fe (mv_prog_len v) payload (mv_pc v)) (mv_prog_len v)) as [LT|GE].
    -  
      replace (hdr_fe (mv_prog_len v) payload (mv_pc v) <? mv_prog_len v) with true in K |- * by (symmetry; apply Z.ltb_lt; exact LT).
      cbv beta iota in K |- *.
      eapply (IH RNG Q GP SPE S1 V FB lo (n + ucnt (mv_prog_len v) payload (mv_pc v)) (ubody_vmc v payload) payload m' F fc);
        try (rewrite ?E1, ?E2, ?E3); try eassumption; try lia.
      + destruct PRE as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8). split; [apply ubody_wf; [exact A1| lia]|].
        rewrite E1, E2, E3. repeat split; try assumption; lia.
      + intros m'' z1 z5 z6 z10 z11 z12 z13 z14 z15 z16 z17.
        specialize (K m'' z1 z5 z6 z10 z11 z12 z13 z14 z15 z16 z17).
        destruct (uloopv f (ubody_vmc v payload) payload (n + ucnt (mv_prog_len v) payload (mv_pc v))) as [n' v'] eqn:EU.
        try rewrite EU in K. cbv beta iota in K.
        intros V'' ST'' MU'' WM'' MI''.
        eapply K; [exact V''| exact ST''| | eapply wmono_trans; [exact WM'| exact WM'']| exact MI''].
        eapply munch_trans; [exact MU'| exact MU''].
    -  
      replace (hdr_fe (mv_prog_len v) payload (mv_pc v) <? mv_prog_len v) with false in K |- * by (symmetry; apply Z.ltb_ge; exact GE).
      cbv beta iota in K |- *. eapply K; [exact V'| exact ST'| exact MU'| exact WM'| exact MI'].
  Qed.

End TrU0.



From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Strings.String Strings.Ascii.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_frame_hdr P_tr_U0_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA DslPrimD DslRunD DslRunDFacts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA zt zobj).

 
Lemma lor8_casesA : forall b, 0 <= b < 256 -> (Z.lor b 8 =? 8) = ((b =? 0) || (b =? 8))%bool.
Proof.
  intros b Hb.
  pose proof (byte_cases (fun c => Bool.eqb (Z.lor c 8 =? 8) ((c =? 0) || (c =? 8))%bool) ltac:(vm_compute; reflexivity) b Hb) as E.
  cbn beta in E. apply Bool.eqb_prop in E. exact E.
Qed.

 
Lemma udigits_aux_lenU0 : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_lenU0 : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_lenU0 23 (v / 10)). lia.
Qed.

Section Pure.
  Context {rc : runConstT}.
  Variable hp : option zobj -> Z -> Prop.

   
  Lemma implMDA_bind_evalA : forall {A B} RNG (m0 : MD PStateA aptrA zt zobj A)
      (k : A -> MD PStateA aptrA zt zobj B) (d : DS) (a : A) (d' : DS) st Q ms,
    m0 d st = Monad.mret (a, d') st -> ImplA.implMDA RNG (k a d') st Q ms -> ImplA.implMDA RNG (bindD m0 k d) st Q ms.
  Proof.
    intros A B RNG m0 k d a d' st Q ms E H. unfold ImplA.implMDA, bindD, Monad.mbind in *. rewrite E.
    cbn [Monad.mret ebind fst snd]. exact H.
  Qed.

   
  Lemma implMDA_modify_bindU0 : forall {B} RNG (f : DS -> DS) (k : unit -> MD PStateA aptrA zt zobj B)
      (d : DS) s Q ms,
    ImplA.implMDA RNG (k tt (f d)) s Q ms -> ImplA.implMDA RNG (bindD (DslPrimD.modify f) k d) s Q ms.
  Proof.
    intros B RNG f k d s Q ms H.
    unfold bindD, DslPrimD.modify, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.modifyD.
    eapply (ImplAKit.implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, f d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. auto.
    - intros p s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.

   
  Lemma ustep_simA : forall PAY CFG (d : DS) (c : vmc),
    vm_rel hp PAY CFG d c -> vm_wf d -> 0 <= d_pc d < zlength (d_prog d) ->
    let '(hit, d1) := ustep_fun d in
    let c1 := ubody_vmc c (to_bytes (d_prog d)) in
    vm_rel hp PAY CFG d1 c1 /\ vm_wf d1
    /\ ucnt (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = (if hit then 1 else 0)
    /\ hdr_fe (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = d_pc d1
    /\ mv_pc c1 = d_pc d1 /\ mv_prog_len c1 = zlength (d_prog d1) /\ d_prog d1 = d_prog d /\ mv_prog_len c = zlength (d_prog d).
  Proof.
    intros PAY CFG d c REL WF PC.
    pose proof REL as (E1 & E2 & E3 & Erest).
    pose proof (vw_prog _ WF) as FB.
    pose proof (frame_hdr_fun_hdrZA (d_prog d) (d_pc d) FB ltac:(lia)) as HF.
    pose proof (hdrZ_pc (d_prog d) (d_pc d) PC FB) as HPc.
    unfold ubody_vmc.
    unfold ustep_fun. destruct (hdrZ (d_prog d) (d_pc d)) as [[raw pc'] fe'] eqn:EH.
    destruct HPc as (HP1 & HP2 & HP3).
    assert (EFE : hdr_fe (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = fe') by (unfold hdr_fe; rewrite E2, E3, HF; reflexivity).
    assert (EPC : hdr_pc (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = pc') by (unfold hdr_pc; rewrite E2, E3, HF; reflexivity).
    assert (ERAW : hdr_raw (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = raw) by (unfold hdr_raw; rewrite E2, E3, HF; reflexivity).
    dvcbnA. split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
    - unfold hdr_post_vmc. rewrite EPC, EFE. vm_rel_fromA REL.
    - destruct WF; constructor; dvcbnA; try assumption; try lia.
    - unfold ucnt. unfold hdr_raw, hdr_pc, hdr_fe in ERAW, EPC, EFE.
      destruct (frame_hdr_fun (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c)) as [[raw0 pc0] fe0]. subst raw0 pc0 fe0.
      unfold DSL_OP_VM, DSL_VOP_SNAP, DSL_VOP_ALLOCS.
      destruct (raw =? 255); [| reflexivity]. cbn [andb].
      destruct (Z.eqb_spec fe' pc') as [->|NE]; [reflexivity|]. cbn [orb].
      rewrite (zbyte_at_to_bytesA (d_prog d) pc') by (try exact FB; lia).
      rewrite lor8_casesA by (apply znth_range; exact FB).
      destruct ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.znth (d_prog d) pc' =? 0) || (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.znth (d_prog d) pc' =? 8))%bool; reflexivity.
    - exact EFE.
    - unfold hdr_post_vmc. dvcbnA. exact EFE.
    - unfold hdr_post_vmc. dvcbnA. exact E2.
    - reflexivity.
    - exact E2.
  Qed.

   
  Lemma uloop_simA : forall fuel n (d : DS) (c : vmc) PAY CFG n' d',
    vm_rel hp PAY CFG d c -> vm_wf d -> 0 <= d_pc d < zlength (d_prog d) -> 0 <= n ->
    uloop_fun fuel n d = Some (n', d') ->
    exists c', uloopv fuel c (to_bytes (d_prog d)) n = (n', c') /\ vm_rel hp PAY CFG d' c' /\ vm_wf d'.
  Proof.
    induction fuel as [|f IH]; intros n d c PAY CFG n' d' REL WF PC N0 E; cbn [uloop_fun] in E.
    - replace (d_pc d <? zlength (d_prog d)) with true in E by (symmetry; apply Z.ltb_lt; lia). discriminate.
    - replace (d_pc d <? zlength (d_prog d)) with true in E by (symmetry; apply Z.ltb_lt; lia).
      pose proof (ustep_simA PAY CFG d c REL WF PC) as S. pose proof (ustep_fun_pc d ltac:(lia) (vw_prog _ WF)) as SP.
      destruct (ustep_fun d) as [hit d1]. destruct S as (REL1 & WF1 & UC & HFE & MPC & MPL & PRG & PL0). destruct SP as (SP1 & SP2 & SP3).
      cbn [uloopv]. rewrite UC, HFE, PL0.
      replace (n + (if hit then 1 else 0)) with (if hit then n + 1 else n) by (destruct hit; lia).
      destruct (Z.ltb_spec (d_pc d1) (zlength (d_prog d))) as [LT|GE].
      + edestruct (IH (if hit then n + 1 else n) d1 (ubody_vmc c (to_bytes (d_prog d))) PAY CFG n' d' REL1 WF1) as (c' & UV & R' & W');
          [rewrite PRG; clear -SP1 LT PC; lia| clear -N0; destruct hit; lia| exact E|].
        rewrite PRG in UV. exists c'. split; [exact UV|]. split; [exact R'| exact W'].
      + assert (E' : Some ((if hit then n + 1 else n), d1) = Some (n', d')).
        { rewrite <- E. destruct f; cbn [uloop_fun]; rewrite PRG; replace (d_pc d1 <? zlength (d_prog d)) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity. }
        inversion E'; subst. exists (ubody_vmc c (to_bytes (d_prog d))). split; [reflexivity|]. split; [exact REL1| exact WF1].
  Qed.
End Pure.



From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA DslPrimD DslRunD DslRunDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS SegBaseSA DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_frame_hdr P_tr_U0_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpPresSAU ArmReadLemA A_minvA ASpKitSAU ASpKitFSAU ASpCloseSAU ASpKitSSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_VOP_run_ctx SAU_tr_regs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA FrameA CalleeSnp6a CalleeFw6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_VNoteSite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require Import SAU_S07_U0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Module PL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.

Section U0ProofSAU.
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

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.

  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.

  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  
  Hypothesis VNOTE_SITE_DEV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg.SAU_VNoteSite.vnote_site_stmtSAU (ARM_STACK_A - 128) librep hp AI.

Lemma frag_U0_proofSAU :
  frag_U0_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI.
Proof.
  unfold frag_U0_stmtSAU.
  intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 FR fc
         SP FP MI SPR SINV DC PCLT ROOM FRM.
  destruct MI as (c & MC). apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
  close_ctxSAU F K SPE SP.
  pose proof (minv_wfcA librep hp AI _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
  pose proof (al_top_speSAU F K SPE SP) as ATS.
  pose proof SP as (_ & _ & _ & _ & _ & _ & BUF1 & BUF2 & BUF3 & BSZ & BM8 & PBY & CBY & _).
  pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                    & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZT).
   
  assert (GZB : forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g)
    by (first [exact GZT | exact (proj1 GZT)]).
  pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
  pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & _).
  pose proof DC as (DP & DCF & DR & DT & DSM).
  pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_n_chk _ WF) as RCHK.
  pose proof (vw_n_fail _ WF) as RFAIL. pose proof (vw_step_max _ WF) as RSM. pose proof (vw_out_bytes _ WF) as ROB.
  destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
  pose proof PCLT as PCLTu.
   
  assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
  pose proof (V_apart_blk AI F 0 RNG st LA LBL m HP (actx_okA_site F AOK) (ac_buf F) HbL) as VBUF.
  assert (BUFF : exists Ab nb, ab3_addr (ac_buf F) = Ab /\ ab3_size (ac_buf F) = nb
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk Ab (Ab + nb) /\ Ab + nb <= ATOP /\ Ab mod 16 = 0
                 /\ ExecF.rng RNG Ab nb
                 /\ ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad Ab) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (nb + 7))
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock_shadow m Ab nb).
  { clear - HP HbL. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
    assert (INH : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap pb) Ab nb) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
    { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP INH) as (NB & (ABK & N0 & ATP & AL16) & BRNG & BSRNG & ASH & _).
    exists Ab, nb. exact (conj eq_refl (conj eq_refl (conj ABK (conj ATP (conj AL16 (conj BRNG (conj BSRNG ASH))))))). }
  destruct BUFF as (Ab & nb & EAb & Enb & ABK & ATP & AL16 & BRNG & BSRNG & ASH).
  rewrite EAb in BUF1, BUF3, IB1, IB3, VBUF. rewrite Enb in BUF3, BSZ, BM8, IB3, VBUF.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ABK.
  unfold Prelim.zlength in CUR, PLEN, PCLTu, BUF2, BUF3, IB2, IB3, E2.
   
  assert (PB : u8ro psegsAUS m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
  assert (PRE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.fetch_pre_r2 (V_A F) c (to_bytes (d_prog d))).
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.fetch_pre_r2. rewrite E1, E2, E3. unfold VSIZE, to_bytes. rewrite length_map.
    split; [exact WFC|]. split; [unfold V_A, SAU_V_OFF; Z.div_mod_to_equations; lia|].
    unfold V_A, SAU_V_OFF, SAU_V_SIZE in *. repeat split.
    all: clear - ALO ALS VLO AL AH ATP ABK AL16 IB1 IB2 IB3 BUF1 BUF2 BUF3 BSZ BM8 CUR PLEN PCLTu FR32 F0 RV VIM VAB AAB AB47 FKF VBUF.
    all: unfold ARM_STACK_A in *; lia. }
  assert (SZP : shz0 psegsAUS m (mv_prog c) (mv_prog_len c)).
  { rewrite E1, E2. eapply (shz0_of_ablock_full psegsAUS m Ab nb).
    1: exact ASH.
    all: clear - ABK AL16 IB1 IB2 IB3 BUF1 BUF2 BUF3 BSZ BM8 CUR PCLTu PLEN AL AH ATP.
    1: lia. 1: lia. 1: Z.div_mod_to_equations; lia. 1: exact BM8. 1: lia. 1: lia. 1: lia. }
  assert (BSR : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))).
  { rewrite E1, E2. eapply ExecF.rng_sub'; [exact BSRNG|].
    rewrite nshz_val by (clear - ABK AL16 IB1 IB2 IB3 BUF1 BUF2 BUF3 CUR PCLTu PLEN AL AH; lia). rewrite shadow_of_div.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen, SHB.
    clear - ABK AL16 IB1 IB2 IB3 BUF1 BUF2 BUF3 BSZ BM8 CUR PCLTu PLEN AL AH ATP.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  assert (FSTK : ExecF.rng RNG (ac_lo F) (ac_sp F - ac_lo F)).
  { eapply ExecF.rng_sub'; [exact FP1|]. clear - ATS CS. lia. }
   
  unfold dsl_unreachedD.
  eapply (implMDA_bind_evalA RNG getD _ d d d st); [reflexivity|]. cbv beta.
  replace (zlength (d_prog d) <=? d_pc d) with false by (symmetry; apply Z.leb_gt; exact PCLT).
  pose proof (uloop_fun_total (length (d_prog d)) 0 d (vw_prog _ WF)) as ULT.
  specialize (ULT ltac:(clear - CUR; lia)). specialize (ULT ltac:(unfold Prelim.zlength; clear - CUR; lia)).
  destruct ULT as [[n' d'] UL].
  destruct (uloop_fun_frame _ _ _ _ _ (vw_prog _ WF) ltac:(clear - CUR; lia) UL) as ([UE UP UC] & NB & UPE).
  pose proof (uloop_simA hp (length (d_prog d)) 0 d c (ac_pay F) (ac_cfg F) n' d' REL WF) as USM.
  specialize (USM ltac:(unfold Prelim.zlength; clear - CUR PCLTu; lia)). specialize (USM (Z.le_refl 0)).
  destruct (USM UL) as (c' & UV & REL' & WF').
  pose proof (uloopv_facts (length (d_prog d)) c (to_bytes (d_prog d)) 0 WFC) as UF.
  specialize (UF ltac:(rewrite E2, E3; clear - CUR PCLTu; lia)). specialize (UF (Z.le_refl 0)).
  specialize (UF ltac:(rewrite E2, E3; clear - CUR; lia)).
  rewrite UV in UF. cbn [fst snd] in UF. destruct UF as (UF1 & WFC' & UF3 & UF4 & UF5 & UF6 & UF7 & UF8 & UF9 & UF10 & UF11).
  eapply (implMDA_bind_evalA RNG _ _ d n' d' st); [rewrite unreached_loopD_eq, UL; reflexivity|].
   
  assert (EQS : d_n_chk d' = d_n_chk d /\ d_n_fail d' = d_n_fail d /\ d_step_max d' = d_step_max d /\ d_out_bytes d' = d_out_bytes d
                /\ d_arena d' = d_arena d /\ d_h d' = d_h d /\ d_t d' = d_t d /\ d_blocks d' = d_blocks d /\ d_prog d' = d_prog d
                /\ d_cfg d' = d_cfg d /\ d_sched32 d' = d_sched32 d /\ d_alloc_n d' = d_alloc_n d /\ d_repeats d' = d_repeats d
                /\ d_terse d' = d_terse d /\ d_steps d' = d_steps d).
  { rewrite UE. dvcbnA. repeat split; reflexivity. }
  destruct EQS as (QE1 & QE2 & QE3 & QE4 & QE5 & QE6 & QE7 & QE8 & QE9 & QE10 & QE11 & QE12 & QE13 & QE14 & QE15).
  assert (GZ' : forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g).
  { intros i g Hi Hg. rewrite QE15. rewrite QE6 in Hg. exact (GZB i g Hi Hg). }
   
  apply A_zallocA.implMDA_prefix.
  change (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
    with (lregs0SAU (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F)
            x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31).
  apply SAU_tr_U0_head.
  eapply (SAU_tr_U0_loop (length (d_prog d)) RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) (ac_lo F) 0 c (to_bytes (d_prog d))
            m FR fc).
  all: try (first [exact V| exact PB| exact MEMI| exact PRE| exact STK| exact SZP| exact SHZV| exact RV| exact VIM
                  | exact FSTK| exact FP3| exact FP6| exact FP7| exact BSR| exact (proj1 RTC)]).
  all: try (lazymatch goal with |- ExecF.evtF _ _ _ _ => fail | |- forall _, _ => fail | |- _ => idtac end;
            first [ (unfold amem_rng, SHB, HIGHMEM_LO; rewrite E1, E2; clear - ABK IB1 IB2 IB3 AH; lia)
                  | (rewrite E1, E2; eapply ExecF.rng_sub'; [exact BRNG| clear - IB1 IB2 IB3; lia])
                  | (rewrite ?E1, ?E2, ?E3;
                     clear - ALO ALS VLO AL AH ATP ABK AL16 IB1 IB2 IB3 BUF1 BUF2 BUF3 CUR PCLTu PLEN RV VIM AAB AB47 VBUF;
                     unfold V_A, SAU_V_OFF, VSIZE, SAU_V_SIZE, ARM_STACK_A in *; lia) ]).
  intros m' y1 y5 y6 y10 y11 y12 y13 y14 y15 y16 y17. rewrite UV. intros V' ST' MU' WM' MI'.
  eapply (SAU_tr_U0_tail RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) n' c' m' FR fc);
    [exact VIM| | | | | exact V'| exact WFC'| exact MI'| exact FP6| |].
  1: (clear - VLO ALS AAB AB47; unfold VSIZE, V_A, SAU_V_OFF, SAU_V_SIZE, ARM_STACK_A in *; lia).
  1: (clear - NB; lia).
  1: (rewrite UF7, E18; clear - RCHK NB PLEN; lia).
  1: (rewrite UF8, E19; clear - RFAIL NB PLEN; lia).
  -  
    intros N0. apply ExecF.evtF_done. rewrite N0. cbv beta. rewrite Z.eqb_refl. cbv iota.
    unfold DslPrimD.ret, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.retD. apply ImplAKit.implMDA_ret.
    apply ExecF.evtF_done. split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|].
    assert (CL : MemInvA librep hp AI F RNG d' st m' /\ sprivSAU F SPE s sv m' /\ presFA AI F (winFSAU F SPE) m m').
    { eapply (frag_closeSAU librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d d' st m m' s sv
                c c' LA LBL errv _ (ac_sp F - 80) SP MO SPR MU' WM' MI' ST').
      - constructor; [left; cbn; unfold SAU_V_SIZE; lia|]. constructor; [right; cbn; lia| constructor].
      - unfold ARM_STACK_A in *. lia.
      - lia.
      - exact V'.
      - exact REL'.
      - exact WF'.
      - exact UF10.
      - exact UF6.
      - exact QE5.
      - exact QE6.
      - exact QE7.
      - exact QE8.
      - exact QE9.
      - exact QE10.
      - exact QE11.
      - exact QE12.
      - exact GZ'. }
    destruct CL as (CL1 & CL2 & CL3).
    exists y1, y5, y6, x7, y10, y11, y12, y13, y14, y15, y16, y17, x20, (Z_to_bv 64 0), x24, x28, x29, x30, x31, FR, fc, m'.
    split; [reflexivity|]. split; [exact FRM|]. split; [exact CL1|]. split; [exact CL2| exact CL3].
  -  
    intros m'' NZ V'' MU'' WM'' MI''. apply ExecF.evtF_done. cbv beta.
    replace (n' =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). cbv iota.
    apply implMDA_modify_bindU0. cbv beta.
    eapply (implMDA_bind_evalA RNG getD); [reflexivity|]. cbv beta.
    set (d2 := sd_failed (sd_n_fail (sd_n_chk d' (d_n_chk d' + n')) (d_n_fail d' + n')) true).
    assert (MUall : munch [(V_A F + 16, V_A F + 40); (ac_sp F - 80, ac_sp F); (V_A F + 120, V_A F + 140)] m m'').
    { eapply munch_trans; [eapply munch_weaken; [| exact MU']| eapply munch_weaken; [| exact MU'']];
        unfold sub_fp; cbn [outside]; intros x Hx; clear - Hx; lia. }
    assert (WMall : wmono psegsAUS m m'') by (eapply wmono_trans; [exact WM'| exact WM'']).
    assert (ST'' : stk psegsAUS m'' (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST'| exact MU''| exact WM''|]. cbn [disjoint_from]. split; [| exact I].
      unfold V_A, SAU_V_OFF, SAU_V_SIZE in *. lia. }
    assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (utail_vmc c' n')).
    { clear - REL'. subst d2. unfold utail_vmc. vm_rel_fromA REL'. }
    assert (WF2 : vm_wf d2).
    { assert (C1 : 0 <= d_n_chk d' + n' < 2^63) by (clear - RCHK RM1 NB QE1 PLEN; unfold Prelim.zlength in *; lia).
      assert (C2 : 0 <= d_n_fail d' + n' < 2^63) by (clear - RFAIL RM2 NB QE2 PLEN; unfold Prelim.zlength in *; lia).
      clear - WF' C1 C2. subst d2. destruct WF'; constructor; dvcbnA; try assumption; lia. }
    assert (CL : MemInvA librep hp AI F RNG d2 st m'' /\ sprivSAU F SPE s sv m'' /\ presFA AI F (winFSAU F SPE) m m'').
    { eapply (frag_closeSAU librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d d2 st m m'' s sv
                c (utail_vmc c' n') LA LBL errv _ (ac_sp F - 80) SP MO SPR MUall WMall MI'' ST'').
      - constructor; [left; cbn; unfold SAU_V_SIZE; lia|]. constructor; [right; cbn; lia|].
        constructor; [left; cbn; unfold SAU_V_SIZE; lia| constructor].
      - unfold ARM_STACK_A in *. lia.
      - lia.
      - exact V''.
      - exact REL2.
      - exact WF2.
      - unfold utail_vmc; cbn [mv_arena]; exact UF10.
      - unfold utail_vmc; cbn [mv_h]; exact UF6.
      - subst d2; dvcbnA; exact QE5.
      - subst d2; dvcbnA; exact QE6.
      - subst d2; dvcbnA; exact QE7.
      - subst d2; dvcbnA; exact QE8.
      - subst d2; dvcbnA; exact QE9.
      - subst d2; dvcbnA; exact QE10.
      - subst d2; dvcbnA; exact QE11.
      - subst d2; dvcbnA; exact QE12.
      - subst d2; dvcbnA; exact GZ'. }
    destruct CL as ((c3 & MC3) & SPR2 & PR2).
    assert (SMX : d_step_max d2 = d_step_max d) by (subst d2; dvcbnA; exact QE3).
    assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (subst d2; dvcbnA; rewrite QE4; clear - RM3; lia).
    pose proof (udecZ_lenU0 n') as LN1. pose proof (udecZ_lenU0 (d_step_max d2)) as LN2.
     
    pose proof (run_ctx_siteSAU F K SPE SP) as RS.
    pose proof (fpA_runSAU F K SPE RNG SP FP) as FPR.
    pose proof (minvc_to_runSAU librep hp AI F K SPE s sv RNG d2 st m'' c3 SP SPR2 MC3) as MCR.
    pose proof MC3 as MC3o. apply MemInvAc_iff in MC3o. destruct MC3o as (LA3 & LBL3 & errv3 & MO3).
    pose proof MO3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STK3 & _ & _ & SZ03 & SW03 & _).
    assert (SM3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3).
    { destruct SMF3 as (p1 & p2 & H1 & H2 & _ & N1 & _). exists p1. split; [exact H1| exact N1]. }
    unfold lregs0SAU.
    eapply ImplAKit.implMDA_mono.
    { eapply (VNOTE_SITE_DEV (run_ctxSAU F) RNG d2 st m'' c3
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_unreached _
                [PL.PA_lu n'; PL.PA_lu (d_step_max d2)] AddrAUS.d___str__36 (ac_sp F) []).
      - exact RS.
      - exact FPR.
      - exact MCR.
      - exact SMF0.
      - exact SM3.
      - cbn [run_ctxSAU ac_sp]. lia.
      - cbn [run_ctxSAU ac_sp]. unfold zlength. cbn [length]. lia.
      - clear - Q1. Z.div_mod_to_equations. lia.
      - cbn [u64s]. split; [clear - ALO ALS AL; unfold ARM_STACK_A in *; lia|].
        split; [cbn [length]; clear - AAB AB47; lia|].
        intros i Hi. cbn [length] in Hi. lia.
      - vm_compute. reflexivity.
      - cbn [SAU_VNoteSite.vnote_argsSAU SAU_VNoteSite.vnote_argSAU app].
        rewrite !unsigned_lit by (pose proof (wf_step_max c' WFC') as R; unfold zu64 in R; unfold utail_vmc; cbn [mv_step_max];
                                  clear - R NB PLEN; unfold Prelim.zlength in *; lia).
        unfold utail_vmc. cbn [mv_step_max]. rewrite UF9, E10, SMX. clear - NB PLEN RSM. unfold Prelim.zlength in *.
        repeat split; try exact I; lia.
      - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_lines.line_expect_unreached;
          [clear - NB PLEN; unfold Prelim.zlength in *; lia|].
        rewrite SMX. clear - RSM. lia.
      - vm_compute. reflexivity.
      - unfold zlength. rewrite !length_app. cbn [length DslBytes.s String.length Ascii.N_of_ascii]. clear - LN1 LN2. lia.
      - repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [clear - LN1; lia|]| apply bytes_ok_nil].
      - exact OB2.
      - exact FRM. }
    cbv beta. intros [[] d3] st3 RNG3 ms3 (LE3 & PO).
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & EMS & FRM3 & ED3
                    & MI3 & PR3 & MUN3 & WMN3 & KP3).
    cbn [snd] in MI3, ED3.
    assert (RPC : ret_pc (Z_to_bv 64 SAU_TD_HEAD) = Z_to_bv 64 SAU_TD_HEAD).
    { apply ret_pc_even.
      - unfold SAU_TD_HEAD. lia.
      - unfold SAU_TD_HEAD. Z.div_mod_to_equations. lia. }
    split; [exact LE3|].
    exists (Z_to_bv 64 SAU_TD_HEAD), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, x20, (Z_to_bv 64 n'), x24, t3, t4, t5, t6, FR3, fc3, m3.
    split; [rewrite EMS; rewrite RPC; reflexivity|]. split; [exact FRM3|].
    split; [eexists; exact (minvc_from_runSAU librep hp AI F K SPE RNG3 d3 st3 m'' m3 _ (ac_sp F) SP (Z.le_refl _)
                              STK3 SZ03 SW03 MUN3 WMN3 MI3)|].
    pose proof (presFA_from_runSAU AI F K SPE m'' m3 (ac_sp F) SP (Z.le_refl _) PR3 MUN3 WMN3 KP3) as PRV.
    split; [exact (sprivSAU_presFA AI F K SPE (winVA F) s sv m'' m3 SP SPR2 PRV (win_privSAU_winVA F K SPE SP))|].
    eapply (presFA_trans AI F (winFSAU F SPE) m m'' m3 PR2).
    eapply presFA_weaken; [exact PRV|]. intros a Ha. exact (winVA_winFSAU F SPE a Ha).
Qed.
End U0ProofSAU.
