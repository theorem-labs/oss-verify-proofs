(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RMallocRep RMallocTree RMalloc_iface RMalloc_ifaceP StdioFiles SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_fr_lib PA_minv PA_supd A_closeXP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import A_hputLP.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Module ZDPS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmtDP.
Module RMIS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Lemma head_in_lib_arenaS : forall (b : block) LA, (4 <= length (b :: LA))%nat -> In b (lib_arena (b :: LA)).
Proof.
  intros b LA HL. unfold lib_arena. cbn [length] in HL |- *.
  destruct (length LA) as [|[|[|k]]] eqn:E; try lia. replace (S (S (S (S k))) - 3)%nat with (S k) by lia. cbn. left. reflexivity.
Qed.
Lemma head_in_pay_arenaS : forall (b : block) LA, (5 <= length (b :: LA))%nat -> In b (pay_arena (b :: LA)).
Proof.
  intros b LA HL. unfold pay_arena. cbn [length] in HL |- *.
  destruct (length LA) as [|[|[|[|k]]]] eqn:E; try lia. replace (S (S (S (S (S k)))) - 4)%nat with (S k) by lia. cbn. left. reflexivity.
Qed.

Section PendCS.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
      srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) a -> m' (wa a) = m (wa a)) ->
      srep_inf m' L HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).

   
  Lemma pend_introS : forall m m' (d d' : DS) ps LA LBL HA (o : DslZlibS.zobj) pv n (nb : list (N * (bptr * Z))) (NL : list block),
    LIBX m d ps LA LBL HA ->
    (forall a, lib_fp tfp d ps LA LBL HA a -> m' (wa a) = m (wa a)) ->
    lbl_rel nb NL -> (forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b) ->
    lib_payload (Some o) = true -> Permutation (map fst nb) (obj_blks (Some o)) ->
    in_lib_arena LA pv (Z.of_N SIZEOF_z_stream) -> 0 < pv < 2^64 ->
    srep_of srep_def srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv o ->
    (forall a, fp_strm pv a -> tfp (d_t d) LA HA a -> False) ->
    (forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv) ->
    zt_obj_ok (d_t d) o n ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = nb ++ d_blocks d ->
    librepPend srep_def srep_inf trep tfp o pv n nb m' d' ps LA (NL ++ LBL).
  Proof.
    intros m m' d d' ps LA LBL HA o pv n nb NL LX AG LR FRS LP PM IA PVR SR TA DW ZO Eh Et Eb.
    exists NL, LBL, (d_blocks d), HA. split; [reflexivity|]. split; [exact LR|]. split; [exact Eb|].
    split. { eapply lrx_vm; [eapply (lrx_frame_fine srep_def srep_inf trep srep_def_frame srep_inf_frame tfp trep_frame); [exact LX| exact AG]| | |];
             destruct d, d'; cbn in *; congruence. }
    split; [exact LP|]. split; [exact PM|]. split; [exact FRS|]. split; [exact IA|]. split; [exact PVR|].
    split; [exact SR|]. split; [rewrite Et; exact TA| split; [rewrite Eh; exact DW| rewrite Et; exact ZO]].
  Qed.

   
  Lemma statics_clientS : forall a, PDSL_STATICS <= a < PDSL_STATICS + 88 ->
    0 <= a < 2^64 /\ AddrPS.seg2_lo <= a < AddrPS.img_hi /\ ~ ralloc_static a /\ ~ ZDPS.hook_XP a /\ AddrPS.img_lo <= a.
  Proof. intros a Ha. unfold PDSL_STATICS, ralloc_static, ZDPS.hook_XP, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK in *. lia. Qed.

   
  Lemma call_agreeS : forall F st m m' (blk : block) LA0 LBL HA (d : DS) ps sp pv,
    RHEAP st (ac_lb F ++ (blk :: LA0) ++ LBL) m -> LIBX m d ps LA0 LBL HA ->
    pv = blk_addr blk + 16 -> 16 + 112 <= blk_size blk ->
    rpres (ac_lb F ++ (blk :: LA0) ++ LBL) sp (fun a => (pv <= a < pv + 112) \/ ZDPS.hook_XP a) m m' ->
    (forall a, lib_fp tfp d ps (blk :: LA0) LBL HA a -> m' (wa a) = m (wa a))
    /\ (forall a, fp_strm pv a -> tfp (d_t d) (blk :: LA0) HA a -> False)
    /\ (forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv).
  Proof.
    intros F st m m' blk LA0 LBL HA d ps sp pv HP LX Epv Hsz PR.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    set (L := ac_lb F ++ (blk :: LA0) ++ LBL) in *.
    pose proof (RMIS.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (INB : In blk L) by (unfold L; apply in_or_app; right; left; reflexivity).
    assert (INX : forall B, In B LA0 \/ In B LBL -> In B L).
    { intros B [HB|HB]; unfold L; apply in_or_app; right; right; apply in_or_app; [left| right]; exact HB. }
    assert (IDX : forall B, In B LA0 \/ In B LBL -> blk_id blk <> blk_id B).
    { intros B HB. apply (ids_apart_parts (ac_lb F) [blk] (LA0 ++ LBL)); [unfold L in ND; exact ND| left; reflexivity| apply in_or_app; exact HB]. }
    pose proof (RMIS.RHEAP_block_range_proof _ _ _ _ HP INB) as (G1 & G2 & G3 & G4 & G5).
    assert (BLK : forall B a, In B LA0 \/ In B LBL -> blk_addr B <= a < blk_addr B + blk_size B ->
              m' (wa a) = m (wa a) /\ ~ (blk_addr blk <= a < blk_addr blk + blk_size blk)).
    { intros B a HB Ha. pose proof (RMIS.RHEAP_block_range_proof _ _ _ _ HP (INX B HB)) as (Q1 & Q2 & Q3 & Q4 & Q5).
      pose proof (rheap_apart st L m B blk a HP (INX B HB) INB (not_eq_sym (IDX B HB)) Ha) as NB.
      split; [| exact NB].
      refine (proj1 (PR a ltac:(lia) _ _)); [right; right; exists B; split; [exact (INX B HB)| exact Ha]|].
      intros [X|X]; [apply NB; lia| pose proof (hook_X_img a X) as (_ & HI); lia]. }
    assert (STA : forall a, PDSL_STATICS <= a < PDSL_STATICS + 88 -> m' (wa a) = m (wa a) /\ ~ (blk_addr blk <= a < blk_addr blk + blk_size blk)).
    { intros a Ha. destruct (statics_clientS a Ha) as (S1 & S2 & S3 & S4 & S5). split; [| lia].
      refine (proj1 (PR a S1 _ _)); [right; left; split; [exact S2| exact S3]|]. intros [X|X]; [lia| exact (S4 X)]. }
    pose proof (LibRepP.lux_trep LX) as TR. pose proof (LibRepP.lux_slot_rep LX) as SL. pose proof (LibRepP.lux_la3 LX) as HL.
    assert (TFP : forall a, tfp (d_t d) (blk :: LA0) HA a ->
              (PDSL_STATICS <= a < PDSL_STATICS + 88) \/ exists B, In B LA0 /\ blk_addr B <= a < blk_addr B + blk_size B).
    { intros a Ha. destruct (trep_arena _ _ _ _ blk TR HL) as [_ SUB].
      destruct (trep_fp _ _ _ _ _ TR (SUB a Ha)) as [Hi|(B & HB & Hr)]; [left; unfold ihdr_range in Hi; lia| right; exists B; split; [apply lib_arena_sub; exact HB| exact Hr]]. }
    assert (SLT : forall j a, (j < 16)%nat -> slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
              exists B, (In B LA0 \/ In B LBL) /\ blk_addr B <= a < blk_addr B + blk_size B).
    { intros j a Hj Hs.
      destruct (h_p (nth j (d_h d) h_empty)) as [o|] eqn:EP; [| unfold slot_fp in Hs; rewrite EP in Hs; destruct Hs].
      destruct o as [bs|bs|z ds|zi sti|g|fd];
        [ idtac .. | unfold slot_fp in Hs; rewrite EP in Hs; destruct Hs as (b' & B' & Hb' & EB' & Ra');
                     exists B'; split; [right; eapply bmap_In; exact EB'| exact Ra']
                   | unfold slot_fp in Hs; rewrite EP in Hs; destruct Hs ].
      all: pose proof (SL j Hj) as SR; eapply slot_rep_blk in SR;
             [| rewrite EP; discriminate| intros g0 E0; rewrite EP in E0; discriminate E0| intros fd0 E0; rewrite EP in E0; discriminate E0];
           destruct SR as (B & n & HB & Ew & Rn & Hn & FP); destruct (FP a Hs) as [Ha|(b' & B' & Hb' & EB' & Ra')];
           [exists B; split; [left; apply lib_arena_sub; exact HB| lia]| exists B'; split; [right; eapply bmap_In; exact EB'| exact Ra']]. }
    split; [| split].
    - intros a [Ha|[Ha|(j & Hj & Hs)]].
      + exact (proj1 (STA a ltac:(lia))).
      + destruct (TFP a Ha) as [Hs|(B & HB & Hr)]; [exact (proj1 (STA a Hs))| exact (proj1 (BLK B a (or_introl HB) Hr))].
      + destruct (SLT j a Hj Hs) as (B & HB & Hr). exact (proj1 (BLK B a HB Hr)).
    - intros a Hs Ht. unfold fp_strm in Hs. change (Z.of_N SIZEOF_z_stream) with 112 in Hs.
      destruct (TFP a Ht) as [Hi|(B & HB & Hr)].
      + destruct (STA a Hi) as [_ NB]. apply NB. lia.
      + destruct (BLK B a (or_introl HB) Hr) as [_ NB]. apply NB. lia.
    - intros j Hj HN E.
      destruct (h_p (nth j (d_h d) h_empty)) as [o|] eqn:EP; [| exact (HN eq_refl)].
      destruct o as [bs|bs|z ds|zi sti|g|fd];
        [ idtac ..
        | pose proof (SL j Hj) as (_ & _ & R); unfold slot_rep in R; rewrite EP in R;
          destruct R as [((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & (k & Lk & Ek & Sk) & _) & _) _];
          assert (HkL : In k LBL) by (eapply bmap_In; exact Lk);
          assert (Rk : blk_addr k <= nth j ps 0 < blk_addr k + blk_size k) by lia;
          pose proof (rheap_apart st L m k blk (nth j ps 0) HP (INX k (or_intror HkL)) INB (fun X => IDX k (or_intror HkL) (eq_sym X)) Rk) as NB;
          apply NB; lia
        | pose proof (SL j Hj) as (_ & _ & R); unfold slot_rep in R; rewrite EP in R; destruct R as (Ew & _ & FR);
          pose proof (rheap_floor st L m blk HP INB) as FL;
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FD_BASE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.NFD in FR; lia ].
      all: pose proof (SL j Hj) as SR; eapply slot_rep_blk in SR;
             [| rewrite EP; discriminate| intros g0 E0; rewrite EP in E0; discriminate E0| intros fd0 E0; rewrite EP in E0; discriminate E0];
           destruct SR as (B & n & HB & Ew & Rn & Hn & _);
           assert (RB : blk_addr B <= blk_addr B < blk_addr B + blk_size B) by lia;
           destruct (BLK B (blk_addr B) (or_introl (lib_arena_sub _ _ HB)) RB) as [_ NB]; apply NB; lia.
  Qed.

   
  Lemma head_libdomS : forall (blk : block) LA0 LBL pv, (3 <= length LA0)%nat -> pv = blk_addr blk + 16 -> 16 + 112 <= blk_size blk ->
    libdom (blk :: LA0) LBL (fun a => pv <= a < pv + 112).
  Proof.
    intros blk LA0 LBL pv HL Epv Hsz a Ha. right. exists blk. split; [apply head_in_lib_arenaS; cbn [length]; lia| lia].
  Qed.
   
  Lemma rpres_call_hookS : forall F (blk : block) LA0 LBL sp pv m m',
    rpres (ac_lb F ++ (blk :: LA0) ++ LBL) sp (fun a => (pv <= a < pv + 112) \/ ZDPS.hook_XP a) m m' ->
    rpres (ac_lb F ++ (blk :: LA0) ++ LBL) sp (lupXH (ac_lo F) (ac_sp F) (fun a => pv <= a < pv + 112)) m m'.
  Proof.
    intros F blk LA0 LBL sp pv m m' PR. eapply rpres_weaken; [exact PR| lia| intros b Hb; exact Hb|].
    intros a [Ha|Ha]; [left; right; exact Ha| right; exact Ha].
  Qed.

  

  Lemma pend_closeS : forall F (d d' : DS) st st' m m' (c : vmc) (blk : block) LA0 LBL HA (o : DslZlibS.zobj) (pv n sp : Z)
      (nb : list (N * (bptr * Z))) (NL : list block),
    sactx_ok F ->
    VAT psegsS m (ac_sp F + S_V_OFF) c -> vm_rel hpP (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsS m (mv_arena c) (d_arena d) (blk :: LA0) -> scratch_ok m d (blk :: LA0) ->
    RHEAP st (ac_lb F ++ (blk :: LA0) ++ LBL) m -> LIBX m d (pws c) LA0 LBL HA ->
    bytes_at psegsS m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegsS m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    stdout_ptr_cells m -> prelro_cells0 m -> stdout_file m (ps_so st) ->
    TrampSysStmtS.sys_cells m (DslZlibS.zt_sys (d_t d)) -> sbufs_cellsS m ->
    pv = blk_addr blk + 16 -> 16 + 112 <= blk_size blk ->
    rpres (ac_lb F ++ (blk :: LA0) ++ LBL) sp (fun a => (pv <= a < pv + 112) \/ ZDPS.hook_XP a) m m' ->
    mem_inv psegsS m' -> stk psegsS m' (ac_lo F) (ac_sp F) -> ps_so st' = ps_so st ->
    RHEAP st' (ac_lb F ++ (blk :: LA0) ++ NL ++ LBL) m' -> Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried ->
    aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d' ->
    rw_cells psegsS m' RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))] -> rauxv_ok m' (ac_ab F) ->
    VAT psegsS m' (ac_sp F + S_V_OFF) c -> vm_rel hpP (ac_pay F) (ac_cfg F) d' c -> vm_wf d' ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = nb ++ d_blocks d -> d_arena d' = d_arena d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    (forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU (d_steps d') g) ->
    lbl_rel nb NL -> (forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b) ->
    lib_payload (Some o) = true -> Permutation (map fst nb) (obj_blks (Some o)) ->
    srep_of srep_def srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv o ->
    zt_obj_ok (d_t d) o n ->
    astr_okS m ->
    MemInvSc (librepPend srep_def srep_inf trep tfp o pv n nb) hpP F d' st' m' c.
  Proof.
    intros F d d' st st' m m' c blk LA0 LBL HA o pv n sp nb NL AOK V REL WF CH SCR HP LX PAY CFG IB1 IB2 IB3 UP UR SO SYS SB
           Epv Hsz PR MI' ST' HSO HP' CB' AEF' ERR' AUX' V' REL' WF' Eh Et Eb Ea Ep Ec G23 LRn FRS LP PM SR ZO ASTR.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    destruct (call_agreeS F st m m' blk LA0 LBL HA d (pws c) sp pv HP LX Epv Hsz PR) as (AG & TA & DW).
    pose proof (LibRepP.lux_la3 LX) as HL. pose proof (LibRepP.lux_la4 LX) as HL4.
    assert (LX1 : LIBX m d (pws c) (blk :: LA0) LBL HA) by (eapply lrx_arena; first [exact LX| exact trep_arena]).
    pose proof (RMIS.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; left; reflexivity)) as (G1 & G2 & G3 & G4 & G5).
    assert (IA : in_lib_arena (blk :: LA0) pv (Z.of_N SIZEOF_z_stream)).
    { exists blk. split; [apply head_in_pay_arenaS; cbn [length]; lia|]. split; [exact Epv|]. change (Z.of_N SIZEOF_z_stream) with 112. exact Hsz. }
    assert (PVR : 0 < pv < 2^64) by lia.
    assert (LRP : librepPend srep_def srep_inf trep tfp o pv n nb m' d' (pws c) (blk :: LA0) (NL ++ LBL)).
    { eapply pend_introS;
        first [exact LX1| exact AG| exact LRn| exact FRS| exact LP| exact PM| exact IA| exact PVR| exact SR| exact TA| exact DW| exact ZO| exact Eh| exact Et| exact Eb]. }
    eapply (minvc_close_hookX (librepPend srep_def srep_inf trep tfp o pv n nb) hpP F d d' st st' m m' (fun a => pv <= a < pv + 112) c c
              (blk :: LA0) LBL (NL ++ LBL) LBL sp);
      first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3| exact UP| exact UR| exact SO
            | exact SYS| exact SB| exact AOK
            | exact (rpres_call_hookS F blk LA0 LBL sp pv m m' PR)| exact (head_libdomS blk LA0 LBL pv HL Epv Hsz)
            | exact MI'| exact ST'| exact HSO| exact HP'| exact CB'| exact AEF'| exact ERR'| exact AUX'| exact LRP| exact V'| exact REL'| exact WF'| reflexivity
            | exact Ea| exact Et| exact Ep| exact Ec| exact (conj G23 ASTR)].
  Qed.

   
  Lemma plain_closeS : forall F (d d' : DS) st st' m m' (c : vmc) (blk : block) LA0 LBL HA (pv sp : Z),
    sactx_ok F ->
    VAT psegsS m (ac_sp F + S_V_OFF) c -> vm_rel hpP (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsS m (mv_arena c) (d_arena d) (blk :: LA0) -> scratch_ok m d (blk :: LA0) ->
    RHEAP st (ac_lb F ++ (blk :: LA0) ++ LBL) m -> LIBX m d (pws c) LA0 LBL HA ->
    bytes_at psegsS m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegsS m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    stdout_ptr_cells m -> prelro_cells0 m -> stdout_file m (ps_so st) ->
    TrampSysStmtS.sys_cells m (DslZlibS.zt_sys (d_t d)) -> sbufs_cellsS m ->
    pv = blk_addr blk + 16 -> 16 + 112 <= blk_size blk ->
    rpres (ac_lb F ++ (blk :: LA0) ++ LBL) sp (fun a => (pv <= a < pv + 112) \/ ZDPS.hook_XP a) m m' ->
    mem_inv psegsS m' -> stk psegsS m' (ac_lo F) (ac_sp F) -> ps_so st' = ps_so st ->
    RHEAP st' (ac_lb F ++ (blk :: LA0) ++ LBL) m' -> Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried ->
    aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d' ->
    rw_cells psegsS m' RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))] -> rauxv_ok m' (ac_ab F) ->
    VAT psegsS m' (ac_sp F + S_V_OFF) c -> vm_rel hpP (ac_pay F) (ac_cfg F) d' c -> vm_wf d' ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    (forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU (d_steps d') g) ->
    astr_okS m ->
    MemInvSc LIB hpP F d' st' m' c.
  Proof.
    intros F d d' st st' m m' c blk LA0 LBL HA pv sp AOK V REL WF CH SCR HP LX PAY CFG IB1 IB2 IB3 UP UR SO SYS SB
           Epv Hsz PR MI' ST' HSO HP' CB' AEF' ERR' AUX' V' REL' WF' Eh Et Eb Ea Ep Ec G23 ASTR.
    destruct (call_agreeS F st m m' blk LA0 LBL HA d (pws c) sp pv HP LX Epv Hsz PR) as (AG & _ & _).
    pose proof (LibRepP.lux_la3 LX) as HL.
    assert (LX1 : LIBX m d (pws c) (blk :: LA0) LBL HA) by (eapply lrx_arena; first [exact LX| exact trep_arena]).
    assert (LR' : LIB m' d' (pws c) (blk :: LA0) LBL).
    { exists HA. eapply lrx_vm; [eapply (lrx_frame_fine srep_def srep_inf trep srep_def_frame srep_inf_frame tfp trep_frame); [exact LX1| exact AG]| exact Eh| exact Et| exact Eb]. }
    eapply (minvc_close_hookX LIB hpP F d d' st st' m m' (fun a => pv <= a < pv + 112) c c (blk :: LA0) LBL LBL LBL sp);
      first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3| exact UP| exact UR| exact SO
            | exact SYS| exact SB| exact AOK
            | exact (rpres_call_hookS F blk LA0 LBL sp pv m m' PR)| exact (head_libdomS blk LA0 LBL pv HL Epv Hsz)
            | exact MI'| exact ST'| exact HSO| exact HP'| exact CB'| exact AEF'| exact ERR'| exact AUX'| exact LR'| exact V'| exact REL'| exact WF'| reflexivity
            | exact Ea| exact Et| exact Ep| exact Ec| exact (conj G23 ASTR)].
  Qed.
End PendCS.
