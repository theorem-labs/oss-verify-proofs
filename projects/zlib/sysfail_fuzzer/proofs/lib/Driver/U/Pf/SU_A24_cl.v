(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib PA_minv PA_supd A_closeXP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A24_lbl.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
 
Lemma fa_ready_addr24 : SU_IB_FA_READY = PDSL_STATICS + 4.
Proof. unfold SU_IB_FA_READY, PDSL_STATICS. vm_compute. reflexivity. Qed.
 
Lemma sc_in_addr24 : AddrUS.d_sc_in = PDSL_STATICS + 8.
Proof. unfold PDSL_STATICS. vm_compute. reflexivity. Qed.

 
 
 
Lemma dinv_hook24SU : forall (d : DS) bl n, dinv d -> ids_ok bl n -> d_alloc_n d <= n < 2^31 -> dinv (sd_alloc_n (sd_blocks d bl) n).
Proof.
  intros d bl n [W L A H0 HB HI] IO R. pose proof (vw_alloc_n _ W) as AN.
  constructor; cbn; try assumption.
  destruct W; constructor; cbn; try assumption; lia.
Qed.

Lemma dinv_t24SU : forall (d : DS) t, dinv d -> dinv (sd_t d t).
Proof.
  intros d t [W L A H0 HB HI]. constructor; cbn; try assumption.
  destruct W; constructor; cbn; assumption.
Qed.

Lemma dinv_hookw24SU : forall (d : DS) t bl n, dinv d -> ids_ok (d_blocks d) n -> d_alloc_n d <= n < 2^31 ->
  dinv (sd_blocks (sd_t (sd_alloc_n (sd_blocks d bl) n) t) (d_blocks d)).
Proof.
  intros d t bl n [W L A H0 HB HI] IO R. pose proof (vw_alloc_n _ W) as AN.
  constructor; cbn; try assumption.
  destruct W; constructor; cbn; try assumption; lia.
Qed.

 
 
 
 
Lemma lib_arena_win24SU : forall (LA0 : list block) b4 b3 b2 b1, In b4 (lib_arena (LA0 ++ [b4; b3; b2; b1])).
Proof.
  intros. unfold lib_arena. rewrite length_app. cbn [length].
  replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia. rewrite firstn_app_2.
  apply in_or_app. right. cbn. left. reflexivity.
Qed.

 
Lemma scratch_ok_flags24SU : forall m (d d' : DS) LA, scratch_ok m d LA ->
  DslZlibS.zt_in_ok (d_t d') = DslZlibS.zt_in_ok (d_t d) -> DslZlibS.zt_out_ok (d_t d') = DslZlibS.zt_out_ok (d_t d) ->
  DslZlibS.zt_dict_ok (d_t d') = DslZlibS.zt_dict_ok (d_t d) -> DslZlibS.zt_win_ok (d_t d') = DslZlibS.zt_win_ok (d_t d) ->
  scratch_ok m d' LA.
Proof.
  intros m d d' LA (T1 & T2 & T3 & T4 & R) F1 F2 F3 F4. unfold scratch_ok. rewrite F1, F2, F3, F4. tauto.
Qed.

 
 
 
 
Lemma presSU_weaken24 : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presSU F W m m' -> presSU F W' m m'.
Proof.
  intros F W W' m m' HW PR a Ha HC. apply PR; [exact Ha|].
  destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; exact (H2 (HW a X))]| right; exact HC].
Qed.

 
Lemma presSU_trans24 : forall F (W : Z -> Prop) m1 m2 m3, presSU F W m1 m2 -> presSU F W m2 m3 -> presSU F W m1 m3.
Proof.
  intros F W m1 m2 m3 P12 P23 a Ha HC.
  destruct (P12 a Ha HC) as [E12 V12]. destruct (P23 a Ha HC) as [E23 V23].
  split; [rewrite E23; exact E12| intros X; apply V23, V12, X].
Qed.

 
Lemma rw_cells_presSU_keep24 : forall F (Wn : Z -> Prop) m m' A cs,
  rw_cells psegsUS m A cs -> presSU F Wn m m' -> ac_sp F - SU_DS_FRAME <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegsUS m' A cs.
Proof.
  intros F Wn m m' A cs [[Hwf HB] HW0] PR LoA HiA NW. split; [split; [exact Hwf|]|].
  - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
    rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
    destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
  - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2. exact Hi.
Qed.

 
 
 


Section CloseIbW24.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Lemma minvc_close_ibXW24 : forall F (d d' : DS) st st' m m' XL (c c' : vmc) LA LBL LBL' LBR SPR,
    VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsUS m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    stdout_ptr_cells m -> prelro_cells0 m -> stdout_file m (ps_so st) ->
    TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t d)) -> sbufs_cellsSU m ->
    suactx_ok F ->
    rpres (ac_lb F ++ LA ++ LBR) SPR (lupXH (ac_lo F) (ac_sp F) XL) m m' -> libdom LA LBL XL ->
    mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F) -> ps_so st' = ps_so st ->
    RHEAP st' (ac_lb F ++ LA ++ LBL') m' -> Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried ->
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' ->
    rw_cells psegsUS m' RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))] -> rauxv_ok m' (ac_ab F) ->
    librep m' d' (pws c') LA LBL' ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c ->
    d_arena d' = d_arena d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
     
    DslZlibS.zt_in_ok (d_t d') = DslZlibS.zt_in_ok (d_t d) -> DslZlibS.zt_out_ok (d_t d') = DslZlibS.zt_out_ok (d_t d) ->
    DslZlibS.zt_dict_ok (d_t d') = DslZlibS.zt_dict_ok (d_t d) -> DslZlibS.zt_win_ok (d_t d') = DslZlibS.zt_win_ok (d_t d) ->
    DslZlibS.zt_errno (d_t d') = DslZlibS.zt_errno (d_t d) -> DslZlibS.zt_sys (d_t d') = DslZlibS.zt_sys (d_t d) ->
    ((forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (DslZlibS.ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g)
      /\ astr_okSU m) ->    
    MemInvSUc librep hp F d' st' m' c'.
  Proof using.
    intros F d d' st st' m m' XL c c' LA LBL LBL' LBR SPR V REL WF CH SCR HP PAY CFG IB1 IB2 IB3 UP UR SO SYS SB
           AOK PR XLH MI' ST' HSO HP' CB' AEF' ERR' AUX' LR' V' REL' WF' EAR EA EP EC F1 F2 F3 F4 EE ES GZ23.
    destruct GZ23 as [GZ23 ASTRK].
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold SU_TR_FRAME, ARM_STACK_SU in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (LOSP : ac_lo F <= ac_sp F - SU_DS_FRAME) by lia.
    exists LA, LBL'.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EAR, EA. eapply (arena_chain_LX (ac_lo F) (ac_sp F) SPR XL st (ac_lb F) LA LBL LBR m m' HP XLH CE LOSP PR); [exact CH| intros b Hb; exact Hb]. }
    split. { apply (scratch_ok_flags24SU m' d d' LA); [| exact F1| exact F2| exact F3| exact F4].
             eapply (scratch_ok_LX (ac_lo F) (ac_sp F) SPR XL st (ac_lb F) LA LBL LBR m m' HP XLH CE LOSP PR); [exact SCR| reflexivity]. }
    split; [exact HP'|].
    split; [exact CB'|].
    split; [exact LR'|].
    split; [exact AEF'|].
    split; [rewrite HSO; eapply (stdout_file_LX (ac_lo F) (ac_sp F) SPR XL st (ac_lb F) LA LBL LBR m m' HP XLH CE LOSP PR); exact SO|].
    split. { rewrite EP. eapply (bytes_at_LBX (ac_lo F) (ac_sp F) SPR XL st (ac_lb F) LA LBL LBR m m' HP XLH CE LOSP PR (ac_buf F));
               [exact INB| unfold zlength in *; lia| unfold zlength in *; rewrite to_bytes_length; lia| exact PAY]. }
    split. { rewrite EC. eapply (bytes_at_LBX (ac_lo F) (ac_sp F) SPR XL st (ac_lb F) LA LBL LBR m m' HP XLH CE LOSP PR (ac_buf F));
               [exact INB| exact IB1| unfold zlength in *; rewrite to_bytes_length; lia| exact CFG]. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [rewrite EE; exact ERR'|].
    split; [eapply (ustdout_ptr_cells_LX (ac_lo F) (ac_sp F) SPR XL st (ac_lb F) LA LBL LBR m m' HP XLH CE LOSP PR); exact UP|].
    split; [eapply (urelro_cells0_LX (ac_lo F) (ac_sp F) SPR XL st (ac_lb F) LA LBL LBR m m' HP XLH CE LOSP PR); exact UR|].
    split; [rewrite ES; eapply (sys_cells_LX (ac_lo F) (ac_sp F) SPR XL st (ac_lb F) LA LBL LBR m m' HP XLH CE LOSP PR); exact SYS|].
    split; [eapply (sbufs_cellsSU_LX (ac_lo F) (ac_sp F) SPR XL st (ac_lb F) LA LBL LBR m m' HP XLH CE LOSP PR); exact SB|].
    split; [exact MI'|]. split; [exact ST'|]. split; [exact AUX'|]. split; [exact GZ23|].    
     
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_closeXP.astr_okSU_LX (ac_lo F) (ac_sp F) SPR XL st (ac_lb F) LA LBL LBR m m'
              HP XLH CE LOSP PR); exact ASTRK.
  Qed.
End CloseIbW24.
