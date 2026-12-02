(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_minv A_wviewU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_A08_stages.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepPin_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section SU8Lib.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.

   
  Definition su8_callW (F : actxSU) (W : list (Z * Z)) : Prop :=
    Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F - 352)
                              \/ (ac_sp F + SU_V_OFF <= fst iv /\ snd iv <= ac_sp F + SU_V_OFF + VSIZE)
                              \/ (ac_sp F - 352 <= fst iv /\ snd iv <= ac_sp F - 352 + 128)
                              \/ (ac_sp F - 352 + 136 <= fst iv /\ snd iv <= ac_sp F - 352 + 248)) W.

   
  Lemma su8_callW_disjoint : forall F W A n, su8_callW F W ->
    ac_sp F - 352 + 128 <= A -> A + n <= ac_sp F + SU_V_OFF -> (A + n <= ac_sp F - 352 + 136 \/ ac_sp F - 352 + 248 <= A) ->
    disjoint_from W A n.
  Proof using Type.
    intros F W A n H. induction H as [|[l h] W' H1 H2 IH]; intros HA HB HC; cbn; [exact I|].
    split; [cbn in H1; unfold VSIZE in *; lia| exact (IH HA HB HC)].
  Qed.
   
  Lemma su8_callW_low : forall F W A n, su8_callW F W -> ac_lo F <= ac_sp F - 352 -> A + n <= ac_lo F -> disjoint_from W A n.
  Proof using Type.
    intros F W A n H. induction H as [|[l h] W' H1 H2 IH]; intros HL HA; cbn; [exact I|].
    split; [cbn in H1; unfold SU_V_OFF in *; lia| exact (IH HL HA)].
  Qed.
  Lemma cells_size_map_C8_8L : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
  Proof using Type. induction l as [|w l IH]; [reflexivity|]. cbn [map cells_size csize length]. rewrite IH. lia. Qed.

   
  Lemma su8_bands_reform : forall F (m : mem), suactx_ok F -> stk psegsUS m (ac_lo F) (ac_sp F) ->
    exists (w0 : word) (j1 : list byte) (w80 : word) (j2 j3 : list byte),
      rw_cells psegsUS m (ac_sp F - 352) [C8 w0; CB 72 j1; C8 w80; CB 40 j2]
      /\ rw_cells psegsUS m (ac_sp F - 352 + 136) [CB 112 j3].
  Proof using Type.
    intros F m AOK ST. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *.
    destruct (stk_split psegsUS m (ac_lo F) (ac_sp F - 352 + 248) (ac_sp F) ST ltac:(lia)) as [S1 _].
    destruct (stk_carve psegsUS m (ac_lo F) (ac_sp F - 352 + 248) 112 S1 ltac:(lia)) as [S2 [j3 R3]].
    replace (ac_sp F - 352 + 248 - Z.of_nat 112) with (ac_sp F - 352 + 136) in S2, R3 by lia.
    destruct (stk_split psegsUS m (ac_lo F) (ac_sp F - 352 + 128) (ac_sp F - 352 + 136) S2 ltac:(lia)) as [S3 _].
    destruct (stk_carve psegsUS m (ac_lo F) (ac_sp F - 352 + 128) 40 S3 ltac:(lia)) as [S4 [j2 R2]].
    replace (ac_sp F - 352 + 128 - Z.of_nat 40) with (ac_sp F - 352 + 88) in S4, R2 by lia.
    pose proof S4 as (_ & _ & W4).
    assert (IM80 : ac_sp F - 352 + 80 + 8 <= AddrUS.img_lo \/ AddrUS.img_hi <= ac_sp F - 352 + 80) by (right; lia).
    assert (WV80 : forall a, ac_sp F - 352 + 80 <= a < ac_sp F - 352 + 80 + 8 -> wview psegsUS m (wa a) <> None)
      by (intros a Ha; apply (W4 a); lia).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_wviewU.rw_C8_of_wview m (ac_sp F - 352 + 80) ltac:(lia) ltac:(lia)
                IM80 WV80) as [w80 R80].
    destruct (stk_split psegsUS m (ac_lo F) (ac_sp F - 352 + 80) (ac_sp F - 352 + 88) S4 ltac:(lia)) as [S5 _].
    destruct (stk_carve psegsUS m (ac_lo F) (ac_sp F - 352 + 80) 72 S5 ltac:(lia)) as [S6 [j1 R1]].
    replace (ac_sp F - 352 + 80 - Z.of_nat 72) with (ac_sp F - 352 + 8) in S6, R1 by lia.
    pose proof S6 as (_ & _ & W6).
    assert (IM0 : ac_sp F - 352 + 8 <= AddrUS.img_lo \/ AddrUS.img_hi <= ac_sp F - 352) by (right; lia).
    assert (WV0 : forall a, ac_sp F - 352 <= a < ac_sp F - 352 + 8 -> wview psegsUS m (wa a) <> None)
      by (intros a Ha; apply (W6 a); lia).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_wviewU.rw_C8_of_wview m (ac_sp F - 352) ltac:(lia) ltac:(lia)
                IM0 WV0) as [w0 R0].
    exists w0, j1, w80, j2, j3. split; [| exact R3].
    change [C8 w0; CB 72 j1; C8 w80; CB 40 j2] with ([C8 w0] ++ [CB 72 j1] ++ [C8 w80] ++ [CB 40 j2]).
    apply (proj2 (rw_cells_app psegsUS m _ [C8 w0] _)). split; [exact R0|]. cbn [cells_size csize Nat.add].
    apply (proj2 (rw_cells_app psegsUS m _ [CB 72 j1] _)). split; [replace (ac_sp F - 352 + Z.of_nat 8) with (ac_sp F - 352 + 8) by lia; exact R1|].
    cbn [cells_size csize Nat.add].
    apply (proj2 (rw_cells_app psegsUS m _ [C8 w80] _)).
    split; [replace (ac_sp F - 352 + Z.of_nat 8 + Z.of_nat 72) with (ac_sp F - 352 + 80) by lia; exact R80|].
    cbn [cells_size csize Nat.add]. replace (ac_sp F - 352 + Z.of_nat 8 + Z.of_nat 72 + Z.of_nat 8) with (ac_sp F - 352 + 88) by lia.
    exact R2.
  Qed.

  

  Lemma su8K_callV : forall F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC dC' : DS) st (mC mC' : mem) (cC cC' : vmc) W,
    suactx_ok F -> su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    munch W mC mC' -> wmono psegsUS mC mC' -> su8_callW F W -> mem_inv psegsUS mC' -> stk psegsUS mC' (ac_lo F) (ac_sp F) ->
    VAT psegsUS mC' (ac_sp F + SU_V_OFF) cC' -> vm_rel hp (ac_pay F) (ac_cfg F) dC' cC' -> vm_wf dC' ->
    mv_arena cC' = mv_arena cC -> pws cC' = pws cC ->
    d_arena dC' = d_arena dC -> d_h dC' = d_h dC -> d_t dC' = d_t dC -> d_blocks dC' = d_blocks dC ->
    d_prog dC' = d_prog dC -> d_cfg dC' = d_cfg dC -> d_sched32 dC' = d_sched32 dC -> d_alloc_n dC' = d_alloc_n dC ->
    d_steps dC' = d_steps dC -> dinv dC' -> mf 0 dC dC' ->
    su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC' st mC' cC'.
  Proof using LR_FRAME.
    intros F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC dC' st mC mC' cC cC' W AOK K MU WM CW MI' ST' V' REL' WF'
           EAR EPW EA EH ET EB EP EC ES EN EST DI' MF0.
    destruct K as ((LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB
                    & MEMI & ST & AUX & G23) & PA & PH & PT & PB & DI & MF & BLK & SLT & NTH & PWSL & PVR & HNR & USED & RWR & INhb
                   & HBS & BD & PRA).
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRm_G23] | _ => idtac end.    
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *. pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.SU_V_OFF_val as EVO.
    assert (WB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 648)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow. eapply Forall_impl; [| exact CW]. intros [l h] H. cbn in *. unfold VSIZE in *. lia. }
    assert (ABO : arena_blocks_of dC (pre ++ LA0)) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.arena_chain_blocks_of; exact CH).
    split.
    {  
      exists LBL.
      split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
      split. { rewrite EAR, EA. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.arena_chain_frame st (ac_lb F ++ (pre ++ LA0) ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
               intros b0 Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
      split. { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.scratch_ok_frame st (ac_lb F ++ (pre ++ LA0) ++ LBL)); [exact SCR| exact ET| exact HP| | exact MU| exact WM| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow_scratchW; [exact WB| exact CE]].
               intros b0 Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
      split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
               eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
      split; [exact CB|].
      split. { rewrite EPW.
               apply (pin_vm librep LA0 b mC' dC dC' (pws cC) (pre ++ LA0) LBL); [| exact EH| exact ET| exact EB| exact EA].
               apply (pin_frame librep LA0 b LR_FRAME mC mC' dC (pws cC) (pre ++ LA0) LBL LR); [| exact ABO]. intros a Ha. apply MU.
               assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
               { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
                 - destruct Ha as (b0 & Hb & Hr).
                   pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
                 - destruct Ha as (b0 & Hb & Hr). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.In_lib_arena in Hb.
                   pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
               unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow_outside; [exact WB| lia]. }
      split. { rewrite <- EC in *. unfold aef_cells. rewrite EC, ES, EN. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]. }
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
      split. { rewrite EP. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.bytes_at_block_frame st (ac_lb F ++ (pre ++ LA0) ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
               unfold zlength in *. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length. lia. }
      split. { rewrite EC. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.bytes_at_block_frame st (ac_lb F ++ (pre ++ LA0) ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
               unfold zlength in *. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length. lia. }
      rewrite EP, EC.
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split. { rewrite ET. unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow_disjoint; [exact WB| cbn; lia]]. }
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
      split. { rewrite ET. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.sys_cells_frame; [exact SYS| exact MU| exact WM| exact WB| lia]. }
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.sbufs_cellsSU_frame; [exact SB| exact MU| exact WM| exact WB| lia]|].
      split; [exact MI'|]. split; [exact ST'|].
      split. { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
               eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia. }
      rewrite EH, EST.
      lazymatch goal with |- _ /\ _ =>    
              split; [ exact G23
                     |  
                       destruct ASTRm_G23 as (saK & CK & AOKK); exists saK; split; [| exact AOKK]; try unfold SU_SC_ASTR in *;
                       eapply rw_cells_transport; [exact CK| exact MU| exact WM| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow_disjoint; [exact WB| replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity); cbn; lia]] ] | |- _ => exact G23 end. }
    split; [rewrite EA; exact PA|]. split; [rewrite EH; exact PH|]. split; [rewrite ET; exact PT|]. split; [rewrite EB; exact PB|].
    split; [exact DI'|].
    split. { rewrite <- (Z.add_0_r (6 + GzCloseM.GZCLOSE_TICKS_S)).
             eapply mf_trans; [exact MF| exact MF0| unfold GzCloseM.GZCLOSE_TICKS_S; lia| lia]. }
    split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk_eqh dC dC' BLK EH)|].
    split; [exact SLT|]. split; [rewrite EH; exact NTH|]. split; [rewrite EPW; exact PWSL|].
    split; [exact PVR|]. split; [exact HNR|]. split; [exact USED|]. split; [exact RWR|]. split; [exact INhb|]. split; [exact HBS|].
    split.
    { destruct BD as (_ & HNc & LSV & SVc).
      split; [exact (su8_bands_reform F mC' AOK ST')|].
      split. { eapply rw_cells_transport; [exact HNc| exact MU| exact WM|].
               apply (su8_callW_disjoint F W); [exact CW| lia| cbn; lia| left; cbn; lia]. }
      split; [exact LSV|].
      eapply rw_cells_transport; [exact SVc| exact MU| exact WM|].
      apply (su8_callW_disjoint F W); [exact CW| unfold SU_DS_SAVES_OFF; lia| | right; unfold SU_DS_SAVES_OFF; lia].
      rewrite cells_size_map_C8_8L, LSV. unfold SU_DS_SAVES_OFF. lia. }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA|].
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.presSU_arm F st (pre ++ LA0) LBL mC mC' W []); [exact HP| exact AOK| exact MU| exact WM| | intros iv []].
    eapply Forall_impl; [| exact CW]. intros [l h] H. cbn in *. unfold SU_DS_FRAME, SU_DS_SAVES_OFF, VSIZE in *. lia.
  Qed.

  

  Lemma aef_cells_store1 : forall m m' lo hi (d : DS), aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> munch [(lo, hi)] m m' ->
    wmono psegsUS m m' -> (hi <= AddrUS.img_lo \/ AddrUS.img_hi <= lo) -> aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d.
  Proof using Type.
    intros m m' lo hi d (A1 & A2 & A3 & rest & LR & A4) MU WM GT. unfold PAEF_BLOCK, PAEF_EXT in *.
    split; [| split; [| split]].
    - eapply rw_cells_transport; [exact A1| exact MU| exact WM| cbn; split; [lia| exact I]].
    - eapply rw_cells_transport; [exact A2| exact MU| exact WM| cbn; split; [lia| exact I]].
    - eapply rw_cells_transport; [exact A3| exact MU| exact WM| cbn; split; [lia| exact I]].
    - exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM|].
      change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096.
      cbn [disjoint_from]. split; [lia| exact I].
  Qed.
  Lemma stdout_file_store1 : forall m m' lo hi so, stdout_file m so -> munch [(lo, hi)] m m' -> wmono psegsUS m m' ->
    (hi <= AddrUS.img_lo \/ AddrUS.img_hi <= lo) -> stdout_file m' so.
  Proof using Type.
    intros m m' lo hi so (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6) MU WM GT.
    exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
    - eapply rw_cells_transport; [exact F1| exact MU| exact WM| cbn; split; [lia| exact I]].
    - eapply rw_cells_transport; [exact F3| exact MU| exact WM| cbn; split; [lia| exact I]].
  Qed.
  Lemma stdout_ptr_cells_store1 : forall m m' lo hi, stdout_ptr_cells m -> munch [(lo, hi)] m m' -> wmono psegsUS m m' ->
    (hi <= AddrUS.img_lo \/ AddrUS.img_hi <= lo) -> stdout_ptr_cells m'.
  Proof using Type.
    intros m m' lo hi UU MU WM GT. unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UU as [U1 U2]. split.
    - eapply rw_cells_transport; [exact U1| exact MU| exact WM| cbn; split; [lia| exact I]].
    - eapply rw_cells_transport; [exact U2| exact MU| exact WM| cbn; split; [lia| exact I]].
  Qed.
  Lemma prelro_cells0_store1 : forall m m' lo hi, prelro_cells0 m -> munch [(lo, hi)] m m' ->
    (hi <= AddrUS.img_lo \/ AddrUS.img_hi <= lo) -> prelro_cells0 m'.
  Proof using Type.
    intros m m' lo hi UR MU GT a Ha. unfold PRELRO_LO, PRELRO_HI in *. rewrite <- (UR a Ha).
    apply MU. unfold wz. rewrite unsigned_lit by lia. cbn. split; [lia| exact I].
  Qed.
  Lemma sys_cells_store1 : forall m m' lo hi (z : SysState.sysS), TrampSysStmtSU.sys_cells m z -> munch [(lo, hi)] m m' ->
    wmono psegsUS m m' -> (hi <= AddrUS.img_lo \/ AddrUS.img_hi <= lo) -> TrampSysStmtSU.sys_cells m' z.
  Proof using Type.
    intros m m' lo hi z SC MU WM GT.
    unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in *.
    destruct SC as (S1 & S2 & S3 & S4 & (junk & S5) & WF).
    pose proof WF as (_ & _ & LF & _ & _ & LL & LP & LC & _).
    assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
    { induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; lia]. }
    assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
    { induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. lia. }
    unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
    split; [| split; [| split; [| split; [| split]]]].
    - eapply rw_cells_transport; [exact S1| exact MU| exact WM| cbn; split; [lia| exact I]].
    - eapply rw_cells_transport; [exact S2| exact MU| exact WM|]. cbn [disjoint_from]. split; [| exact I].
      rewrite !cells_size_app, !C4L, CDL, LF, LL, LP, LC. unfold SysState.NFD. cbn. lia.
    - eapply rw_cells_transport; [exact S3| exact MU| exact WM|]. cbn [disjoint_from]. split; [| exact I].
      replace (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab z)))])) with 1536 by reflexivity. lia.
    - eapply rw_cells_transport; [exact S4| exact MU| exact WM|]. cbn [disjoint_from]. split; [| exact I].
      replace (Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes z))])) with 1048576 by (vm_compute; reflexivity). lia.
    - exists junk. eapply rw_cells_transport; [exact S5| exact MU| exact WM|]. cbn [disjoint_from]. split; [| exact I].
      replace (Z.of_nat (cells_size [CB 4096 junk])) with 4096 by reflexivity. lia.
    - exact WF.
  Qed.
  Lemma sbufs_cellsSU_store1 : forall m m' lo hi, sbufs_cellsSU m -> munch [(lo, hi)] m m' -> wmono psegsUS m m' ->
    (hi <= AddrUS.img_lo \/ AddrUS.img_hi <= lo) -> sbufs_cellsSU m'.
  Proof using Type.
    intros m m' lo hi ((io & B1) & (fb & B2) & (sa & B3) & (sw & B4)) MU WM GT.
    unfold sbufs_cellsSU. unfold SU_SC_IO, SU_SC_FILE, SU_SC_ASTR, SU_SER_WIN in *.
    split; [| split; [| split]].
    - exists io. eapply rw_cells_transport; [exact B1| exact MU| exact WM|]. cbn [disjoint_from]. split; [| exact I].
      replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 by (vm_compute; reflexivity). lia.
    - exists fb. eapply rw_cells_transport; [exact B2| exact MU| exact WM|]. cbn [disjoint_from]. split; [| exact I].
      replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 by (vm_compute; reflexivity). lia.
    - exists sa. eapply rw_cells_transport; [exact B3| exact MU| exact WM|]. cbn [disjoint_from]. split; [| exact I].
      replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 by (vm_compute; reflexivity). lia.
    - exists sw. eapply rw_cells_transport; [exact B4| exact MU| exact WM|]. cbn [disjoint_from]. split; [| exact I].
      replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 by (vm_compute; reflexivity). lia.
  Qed.

   
  Lemma blk_apart8U : forall st L m b0 b1, RHEAP st L m -> In b0 L -> In b1 L -> b0 <> b1 ->
    blk_addr b0 + blk_size b0 <= blk_addr b1 \/ blk_addr b1 + blk_size b1 <= blk_addr b0.
  Proof using Type.
    intros st L m b0 b1 HP I0 I1 NE. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof st L m b0 b1 HP I0 I1).
    intros E. apply NE. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.nodup_map_inj; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP)| exact I0| exact I1| exact E].
  Qed.

   
  Lemma arena_chain_store8U : forall m m' lo hi head ar LA, arena_chain psegsUS m head ar LA -> munch [(lo, hi)] m m' ->
    wmono psegsUS m m' -> (forall b0, In b0 LA -> hi <= blk_addr b0 \/ blk_addr b0 + 16 <= lo) -> arena_chain psegsUS m' head ar LA.
  Proof using Type.
    intros m m' lo hi head ar. revert head. induction ar as [|[b0 t] ar IH]; intros head [|[[b' A] sz] LA] CH MU WM HD;
      cbn in CH |- *; try contradiction; [exact CH|].
    destruct CH as (E1 & E2 & E3 & E4 & E5 & next & C & CH').
    refine (conj E1 (conj E2 (conj E3 (conj E4 (conj E5 _))))). exists next. split.
    - eapply rw_cells_transport; [exact C| exact MU| exact WM|]. pose proof (HD (b', A, sz) (or_introl eq_refl)) as X. cbn in X |- *.
      split; [lia| exact I].
    - eapply IH; [exact CH'| exact MU| exact WM|]. intros b1 Hb. apply HD. right. exact Hb.
  Qed.

   
  Lemma su8K_storeH : forall F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC : DS) st (mC mC' : mem) (cC : vmc) nb lo hi,
    suactx_ok F -> su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    In nb pre -> blk_size nb <= 4096 -> blk_addr nb + 16 <= lo -> lo <= hi -> hi <= blk_addr nb + blk_size nb ->
    munch [(lo, hi)] mC mC' -> wmono psegsUS mC mC' -> mem_inv psegsUS mC' ->
    su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC' cC.
  Proof using LR_FRAME.
    intros F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC mC' cC nb lo hi AOK K INnb NBS LO LH HI MU WM MI'.
    destruct K as ((LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB
                    & MEMI & ST & AUX & G23) & PA & PH & PT & PB & DI & MF & BLK & SLT & NTH & PWSL & PVR & HNR & USED & RWR & INhb
                   & HBS & BD & PRA).
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRm_G23] | _ => idtac end.    
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *. pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.SU_V_OFF_val as EVO.
    set (L := ac_lb F ++ (pre ++ LA0) ++ LBL) in HP.
    assert (NbL : In nb L) by (unfold L; apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact INnb).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP NbL) as (R1 & R2 & R3 & R4 & R5).
    assert (IMG : hi <= AddrUS.img_lo \/ AddrUS.img_hi <= lo) by lia.
    assert (APART : forall b0, In b0 L -> b0 <> nb -> forall a, blk_addr b0 <= a < blk_addr b0 + blk_size b0 -> a < lo \/ hi <= a).
    { intros b0 Hb0 NE a Ha. destruct (blk_apart8U st L mC b0 nb HP Hb0 NbL NE); lia. }
    assert (NOTNB : forall b0, In b0 (LA0 ++ LBL) -> b0 <> nb).
    { intros b0 Hb0 E. subst b0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. unfold L in ND.
      replace (ac_lb F ++ (pre ++ LA0) ++ LBL) with ((ac_lb F ++ pre) ++ (LA0 ++ LBL)) in ND by (rewrite <- !app_assoc; reflexivity).
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.nodup_map_split _ _ _ nb nb ND ltac:(apply in_or_app; right; exact INnb) Hb0 eq_refl). }
    assert (LBNB : forall b0, In b0 (ac_lb F) -> b0 <> nb).
    { intros b0 Hb0 E. subst b0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. unfold L in ND.
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.nodup_map_split _ _ _ nb nb ND Hb0 ltac:(apply in_or_app; left; apply in_or_app; left; exact INnb) eq_refl). }
    assert (WB1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow [(lo, hi)] lo hi) by (constructor; [cbn; lia| constructor]).
    assert (DUP : forall A n, ac_lo F <= A -> disjoint_from [(lo, hi)] A n) by (intros A n HA; cbn; split; [lia| exact I]).
    split.
    { exists LBL.
      split; [eapply rw_cells_transport; [exact V| exact MU| exact WM| apply DUP; lia]|].
      split; [exact REL|]. split; [exact WF|].
      split. { eapply arena_chain_store8U; [exact CH| exact MU| exact WM|]. intros b0 Hb0.
               assert (Hb0L : In b0 L) by (unfold L; apply in_or_app; right; apply in_or_app; left; exact Hb0).
               destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.bptr_eq_dec(blk_id b0) (blk_id nb)) as [EI|NI].
               - assert (E : b0 = nb) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.nodup_map_inj; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP)| exact Hb0L| exact NbL| exact EI]).
                 subst b0. right. lia.
               - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (Q1 & _ & Q3 & _ & _).
                 destruct (blk_apart8U st L mC b0 nb HP Hb0L NbL ltac:(intros E; apply NI; rewrite E; reflexivity)) as [X|X];
                   [right; lia| left; lia]. }
      split. { destruct SCR as (F1 & F2 & F3 & F4 & LAs & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & EQ & S8 & J1 & J2 & J3).
               split; [exact F1|]. split; [exact F2|]. split; [exact F3|]. split; [exact F4|].
               exists LAs, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact EQ|].
               assert (INs : forall bs, In bs [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> In bs L).
               { intros bs Hbs. unfold L. apply in_or_app. right. apply in_or_app. left. rewrite EQ. apply in_or_app. right. exact Hbs. }
               split. { eapply rw_cells_transport; [exact S8| exact MU| exact WM|]. cbn. split; [| exact I].
                        unfold PDSL_STATICS in *. lia. }
               split. { eapply rw_cells_transport; [exact J1| exact MU| exact WM|].
                        assert (SZ : Z.of_nat (cells_size [CB 8192%nat j1]) = 8192) by reflexivity.
                        cbn [disjoint_from]. rewrite SZ. split; [| exact I].
                        assert (D1 : (p1, A1, 8208) <> nb) by (intros E; rewrite <- E in NBS; cbn in NBS; lia).
                        pose proof (blk_apart8U st L mC (p1, A1, 8208) nb HP (INs (p1, A1, 8208) ltac:(cbn; tauto)) NbL D1) as X1.
                        cbn in X1. clear - X1 LO LH HI. lia. }
               split. { eapply rw_cells_transport; [exact J2| exact MU| exact WM|].
                        assert (SZ : Z.of_nat (cells_size [CB 16384%nat j2]) = 16384) by reflexivity.
                        cbn [disjoint_from]. rewrite SZ. split; [| exact I].
                        assert (D2 : (p2, A2, 16400) <> nb) by (intros E; rewrite <- E in NBS; cbn in NBS; lia).
                        pose proof (blk_apart8U st L mC (p2, A2, 16400) nb HP (INs (p2, A2, 16400) ltac:(cbn; tauto)) NbL D2) as X2.
                        cbn in X2. clear - X2 LO LH HI. lia. }
               eapply rw_cells_transport; [exact J3| exact MU| exact WM|].
               assert (SZ : Z.of_nat (cells_size [CB 32768%nat j3]) = 32768) by reflexivity.
               cbn [disjoint_from]. rewrite SZ. split; [| exact I].
               assert (D3 : (p3, A3, 32784) <> nb) by (intros E; rewrite <- E in NBS; cbn in NBS; lia).
               pose proof (blk_apart8U st L mC (p3, A3, 32784) nb HP (INs (p3, A3, 32784) ltac:(cbn; tauto)) NbL D3) as X3.
               cbn in X3. clear - X3 LO LH HI. lia. }
      split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
               constructor; [| constructor]. right. right. exists nb. split; [exact NbL| cbn; lia]. }
      split; [exact CBK|].
      split. { destruct LR as (pre' & ELA & EAR' & EH' & ET' & EB' & LR0).
               exists pre'. split; [exact ELA|]. split; [exact EAR'|]. split; [exact EH'|]. split; [exact ET'|]. split; [exact EB'|].
               assert (ABO : arena_blocks_of b LA0).
               { eapply (arena_blocks_pin pre' LA0 dC b); [| exact EAR']. rewrite <- ELA. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.arena_chain_blocks_of. exact CH. }
               apply (LR_FRAME mC mC' b (pws cC) LA0 LBL LR0); [| exact ABO].
               intros a Ha. apply MU.
               assert (RA : (exists b0, In b0 (LA0 ++ LBL) /\ blk_addr b0 <= a < blk_addr b0 + blk_size b0) \/ (PLIB_W_LO <= a < PLIB_W_HI)).
               { destruct Ha as [(b0 & Hb & Hr)|[(b0 & Hb & Hr)|Ha]].
                 - left. exists b0. split; [apply in_or_app; right; exact Hb| exact Hr].
                 - left. exists b0. split; [apply in_or_app; left; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.In_lib_arena; exact Hb| exact Hr].
                 - right. exact Ha. }
               destruct RA as [(b0 & Hb & Hr)|Ha'].
               + assert (Hb0L : In b0 L).
                 { unfold L. apply in_or_app. right. pose proof (in_app_or _ _ _ Hb) as Hb'. destruct Hb' as [Hb'|Hb'];
                     [apply in_or_app; left; apply in_or_app; right; exact Hb'| apply in_or_app; right; exact Hb']. }
                 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (Q1 & _ & _ & Q4 & _).
                 pose proof (APART b0 Hb0L (NOTNB b0 Hb) a Hr) as X.
                 rewrite wa_unsigned by lia. cbn. split; [lia| exact I].
               + unfold PLIB_W_LO, PLIB_W_HI in *. rewrite wa_unsigned by lia. cbn. split; [lia| exact I]. }
      split; [exact (aef_cells_store1 mC mC' lo hi dC AEF MU WM IMG)|].
      split; [exact (stdout_file_store1 mC mC' lo hi (ps_so st) SO MU WM IMG)|].
      split. { eapply bytes_at_transport; [exact PAY| exact MU|]. cbn. split; [| exact I].
               destruct (blk_apart8U st L mC (ac_buf F) nb HP ltac:(unfold L; apply in_or_app; left; exact INB) NbL (LBNB _ INB));
                 unfold zlength in *; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length; lia. }
      split. { eapply bytes_at_transport; [exact CFG| exact MU|]. cbn. split; [| exact I].
               destruct (blk_apart8U st L mC (ac_buf F) nb HP ltac:(unfold L; apply in_or_app; left; exact INB) NbL (LBNB _ INB));
                 unfold zlength in *; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length; lia. }
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| cbn; split; [lia| exact I]]. }
      split; [exact (stdout_ptr_cells_store1 mC mC' lo hi UP MU WM IMG)|].
      split; [exact (prelro_cells0_store1 mC mC' lo hi UR MU IMG)|].
      split; [exact (sys_cells_store1 mC mC' lo hi _ SYS MU WM IMG)|].
      split; [exact (sbufs_cellsSU_store1 mC mC' lo hi SB MU WM IMG)|].
      split; [exact MI'|].
      split; [eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; split; [lia| exact I]]|].
      split. { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor; [| constructor]. cbn. unfold RAUXV_CELL. lia. }
      lazymatch goal with |- _ /\ _ =>    
              split; [ exact G23
                     |  
                       destruct ASTRm_G23 as (saK & CK & AOKK); exists saK; split; [| exact AOKK]; try unfold SU_SC_ASTR in *;
                       eapply rw_cells_transport; [exact CK| exact MU| exact WM| replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity); cbn; split; [lia| exact I]] ] | |- _ => exact G23 end. }
    split; [exact PA|]. split; [exact PH|]. split; [exact PT|]. split; [exact PB|].
    split; [exact DI|]. split; [exact MF|]. split; [exact BLK|].
    split; [exact SLT|]. split; [exact NTH|]. split; [exact PWSL|]. split; [exact PVR|]. split; [exact HNR|].
    split; [exact USED|]. split; [exact RWR|]. split; [exact INhb|]. split; [exact HBS|].
    split.
    { destruct BD as ((w0 & j1 & w80 & j2 & j3 & B1 & B2) & HNc & LSV & SVc).
      split; [exists w0, j1, w80, j2, j3; split; [eapply rw_cells_transport; [exact B1| exact MU| exact WM| apply DUP; lia]
                                              | eapply rw_cells_transport; [exact B2| exact MU| exact WM| apply DUP; lia]]|].
      split; [eapply rw_cells_transport; [exact HNc| exact MU| exact WM| apply DUP; lia]|].
      split; [exact LSV|]. eapply rw_cells_transport; [exact SVc| exact MU| exact WM| apply DUP; unfold SU_DS_SAVES_OFF; lia]. }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA|]. intros a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I].
    unfold pclientSU in HC. destruct HC as [[H1 _]|[HC|[HC _]]].
    - unfold SU_DS_FRAME in H1. lia.
    - destruct HC as (b0 & Hb & Hr).
      pose proof (APART b0 ltac:(unfold L; apply in_or_app; left; exact Hb) (LBNB b0 Hb) a Hr) as X. lia.
    - unfold GLOBALS_TOP, PRELRO_LO in HC. lia.
  Qed.

   
  Lemma su8_struct_callV : forall F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC : DS) st (mC mC' : mem) (cC : vmc) W
      (tx tm xfl osv xl hc pe pn pc : Z),
    suactx_ok F -> su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    su8_struct mC (blk_addr hb) tx tm xfl osv xl hc pe pn pc ->
    munch W mC mC' -> wmono psegsUS mC mC' -> su8_callW F W ->
    su8_struct mC' (blk_addr hb) tx tm xfl osv xl hc pe pn pc.
  Proof using Type.
    intros F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC mC' cC W tx tm xfl osv xl hc pe pn pc AOK K S MU WM CW.
    destruct K as ((LBL & _ & _ & _ & _ & _ & HP & _) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & INhb & HBS & _).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                  ltac:(apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact INhb)) as (R1 & R2 & R3 & R4 & R5).
    destruct S as (S1 & S2 & S3 & S4).
    split; [eapply rw_cells_transport; [exact S1| exact MU| exact WM| apply (su8_callW_low F W); [exact CW| lia| cbn; lia]]|].
    split; [eapply rw_cells_transport; [exact S2| exact MU| exact WM| apply (su8_callW_low F W); [exact CW| lia| cbn; lia]]|].
    split; [eapply rw_cells_transport; [exact S3| exact MU| exact WM| apply (su8_callW_low F W); [exact CW| lia| cbn; lia]]|].
    eapply rw_cells_transport; [exact S4| exact MU| exact WM| apply (su8_callW_low F W); [exact CW| lia| cbn; lia]].
  Qed.
End SU8Lib.
