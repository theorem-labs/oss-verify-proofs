(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU GzipOutputCtxAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserPlacement.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserWindowHook.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require GzipUserWindowGeometry.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require GzipUserWindowGeometry.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputTableInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateIeq HarnessFacts.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require UpdWin6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputCtxAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputMemAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_Lv5a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_UwB. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_UwC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflMemS6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ZLiftSplitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_updwinStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwhookA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwGDm. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwLmA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require UncompressWindowGeoA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwUwc. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwWX. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwbodyFS. 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressHookStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressInflateStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserWindowStatement. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcUwKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcUwhookA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserWindowHeap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.             
Local Unset Lia Cache. Local Unset Nia Cache. Local Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcUwhookA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation mem := (word -> option byte).
Local Notation HB p A n := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A n).
Local Notation wz z := (Z_to_bv 64 z).

                                                               
Lemma isl_win_cellsA : forall (M : mem) S p s,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.isl_scalars OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_LENFIX OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_DISTFIX M S p s ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 68) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wbits s) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 72) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wsize s)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 76) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_whave s) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 80) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wnext s)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 88) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.q_window p).
Proof.
  intros M S p s H. unfold ISLayout.isl_scalars in H. destruct s. unfold ISLayout.isl_vals in H.
  cbn [MemRel.fields ISLayout.isl_layout] in H.
  repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end.
  repeat split; assumption.
Qed.

Lemma wr_at_subA : forall (m : mem) A n P k, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m A n -> A <= P -> P + k <= A + n -> 0 <= k ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P k.
Proof.
  intros m A n P k (W0 & W1 & W) H1 H2 H3. split; [lia|]. split; [lia|].
  intros i Hi. replace (P + i) with (A + (P - A + i)) by lia. apply W. lia.
Qed.

                                                                                 
Lemma uw_out_body_lenA : forall wbits wh wn copy body dcb a b bs',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_updwinStmtS.uw_out wbits 0 wh wn copy body dcb = (a, b, bs') -> 0 <= copy < 2 ^ wbits ->
  length dcb = Z.to_nat copy -> length bs' = Z.to_nat (2 ^ wbits) -> length body = Z.to_nat (2 ^ wbits).
Proof.
  intros wbits wh wn copy body dcb a b bs' E Hc Hd Hb. unfold A_updwinStmtS.uw_out in E. cbv zeta in E.
  rewrite (proj2 (Z.leb_gt (2 ^ wbits) copy) ltac:(lia)) in E. cbn [Z.eqb] in E.
  rewrite (proj2 (Z.leb_le copy (2 ^ wbits - 0)) ltac:(lia)) in E.
  injection E as _ _ <-. unfold A_updwinStmtS.lblit in Hb. rewrite !length_app, length_firstn, length_skipn in Hb.
  cbn [Z.to_nat] in Hb. lia.
Qed.

                                                                                    
Lemma uw_out_rangeA : forall wbits wh wn copy body dcb a b bs',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_updwinStmtS.uw_out wbits 0 wh wn copy body dcb = (a, b, bs') -> 0 <= copy ->
  0 <= a <= 2 ^ wbits /\ 0 <= b <= 2 ^ wbits.
Proof.
  intros wbits wh wn copy body dcb a b bs' E Hc. pose proof (Z.pow_nonneg 2 wbits ltac:(lia)) as P.
  unfold A_updwinStmtS.uw_out in E. cbv zeta in E. cbn [Z.eqb] in E. revert E.
  destruct (Z.leb_spec (2 ^ wbits) copy) as [L1|L1]; intros E; [injection E as <- <- _; lia|].
  rewrite Z.sub_0_r in E. revert E.
  destruct (Z.leb_spec copy (2 ^ wbits)) as [L2|L2]; intros E; [|lia].
  injection E as <- <- _.
  split; [destruct (Z.ltb_spec 0 (2 ^ wbits)); lia | destruct (Z.eqb_spec (0 + copy) (2 ^ wbits)); lia].
Qed.

                                                                                                            
                                                            
Lemma uw_core_islA : forall LF DF t src e copy p S h,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.isl_vals LF DF (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_head (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.uw_core t src e copy) h) p S
  = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.isl_vals LF DF (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_wnext (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_whave (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_wsize (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_head t h)
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.uw_core t src e copy))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_whave (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.uw_core t src e copy)))
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wnext (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.uw_core t src e copy))) p S.
Proof.
  intros LF DF t src e copy p S h. unfold HarnessFacts.uw_core. cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; destruct t; reflexivity.
Qed.

Lemma uw_core_tablesA : forall t src e copy,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.uw_core t src e copy) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lens t /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_work (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.uw_core t src e copy) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_work t
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_codes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.uw_core t src e copy) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_codes t.
Proof.
  intros t src e copy. unfold HarnessFacts.uw_core. cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; destruct t; repeat split; reflexivity.
Qed.

Lemma uw_core_wsizeA : forall t src e copy, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wsize t = 0 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wbits t <= 23 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.uw_core t src e copy) = 2 ^ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wbits t.
Proof.
  intros t src e copy H0 Hb. rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.UpdWin6.shl32_1_pow (is_wbits t) Hb).
  unfold HarnessFacts.uw_core. cbv zeta. rewrite H0. cbn [Z.eqb].
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; destruct t; reflexivity.
Qed.

                                                                                                   
Lemma uw_twin_freshA : forall s b g body,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwGDm.uw_twinA s b g body
  = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.uw_fresh s b (fun i => bv_unsigned (nth (Z.to_nat i) body (Z_to_bv 8 0))).
Proof.
  intros s b g body. unfold A_uwGDm.uw_twinA, A_uwGDm.uw_winA, HarnessFacts.uw_fresh, iarr_u8_of.
  change (iset_window (iset_window (iset_window_blk s (Some b)) ?a) ?c)
    with (iset_window (iset_window_blk s (Some b)) c).
  f_equal. f_equal. apply FunctionalExtensionality.functional_extensionality. intros i.
  unfold init_u8, wrap8. rewrite Z.add_0_l. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  symmetry. apply Z.mod_small.
  pose proof (bv_unsigned_in_range 8 (nth (Z.to_nat i) body (Z_to_bv 8 0))) as R. change (bv_modulus 8) with (2 ^ 8) in R.
  exact R.
Qed.

Section UwcZ.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Hypothesis ACI_INF : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_ORDER /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_DISTFIX + 128 <= snd iv.
                                                                                                        
  Hypothesis FAL : forall L RNG st LB (m : mem) c F n, AHEAPa L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) F n) LB -> F mod 64 = 0 /\ n mod 64 = 0.

  Hypothesis gap : forall L R st LB m p1 a1 n1 p2 a2 n2,
    AHEAPa L R st LB m -> In (HB p1 a1 n1) LB -> In (HB p2 a2 n2) LB ->
    HB p1 a1 n1 <> HB p2 a2 n2 -> a1+n1+4 <= a2 \/ a2+n2+4 <= a1.

  Theorem uwc_okZA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.GzipUserWindowStatement.uwc_stmtZA AI RESV.
  Proof.
                                                                                                                  
                                
    intros A L RNG d st LB v s c r M F fc lo input_errno KD Q x3 x4 x5 x6 x7 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
      x27 x28 x29 x30 x31.
    cbv zeta.
    intros C FP HM Hcp0 Hcp Hput HPC HPR HWS Hw HWB HWN Hws Hwh Hwn Hwl Hwb WD HA RV HCI ECI ERR0 AUW ALO LOS STOP ST
      RLO AEF SCH ALN CFGB ECSP ENF X4 ZA INF LOC BS BZ BI BP K.
    set (copy := ir_out r - ir_left r) in *.
    pose proof (GzipOutputCtxAU.ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (GzipOutputCtxAU.ia_ZP v C) as (CZ1 & CZ2 & CZ3). pose proof (GzipOutputCtxAU.ia_S v C) as (CS1 & CS2 & CS3).
    pose proof (GzipOutputCtxAU.ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (GzipOutputCtxAU.ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (GzipOutputCtxAU.ia_NF v C) as (CN1 & CN2 & CN3). pose proof (GzipOutputCtxAU.ia_CSP v C) as (CC1 & CC2 & CC3).
    pose proof (GzipOutputCtxAU.ia_CShi v C) as CHi. pose proof (GzipOutputCtxAU.ia_hooks v C) as (HK1 & HK2 & HK3).
    pose proof (GzipOutputCtxAU.ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (GzipOutputCtxAU.ia_d_ZS v C) as DZS. pose proof (GzipOutputCtxAU.ia_o_S v C) as OS.
    pose proof (GzipOutputCtxAU.ia_o_Z v C) as OZ. pose proof (GzipOutputCtxAU.ia_d_sZ v C) as DSZ.
    pose proof (GzipOutputMemAU.fa_ofA_bounds (InflCtx6a.ca_sp v)) as (Fa1 & Fa2).
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    pose proof BS as (pS & AS & kS & INS & BS1 & BS2). pose proof BZ as (bZ & INZ & BZ1 & BZ2).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcUwhookA.blk_boundsU AI _ _ _ _ _ _ _ _ HA INS) as (SK1 & SM16 & SIMG & STOPb & SBK & SRNG).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INZ) as (ZIMG & _ & ZTOPb).
                                                                                     
    assert (WRZ : Mem.wr_at psegsAUS M (InflCtx6a.ca_ZP v) 112)
      by (apply A_infwWX.wr_at_of_mapped; [exact (GzipOutputCtxAU.la_map_Z _ _ _ HM) | exact OZ | lia]).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA INS) as (_ & _ & _ & _ & _ & WRS & _).
    pose proof (GzipOutputCtxAU.la_zs _ _ _ HM) as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & (ma & Zm) & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
    pose proof (GzipOutputCtxAU.la_sc _ _ _ HM) as Msc. cbn [w_s w_c w_r] in Msc.
    pose proof (isl_win_cellsA M _ _ _ Msc) as (W56 & W60 & W64 & W68 & W72). cbn [ISLayout.q_window] in W72.
    cbn [iset_head is_wbits is_wsize is_whave is_wnext] in W56, W60, W64, W68.
    pose proof (GzipOutputCtxAU.la_sh _ _ _ HM) as (Ss & Sz & Si & Sp & Sw & Slf & Sdf & Sor & Shb & Sstk).
    pose proof (GzipOutputCtxAU.la_out _ _ _ HM) as Mout. cbn [w_c w_r] in Mout.
    unfold InflCtx6a.IA_CSTK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK in *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, ATOP_MAX, ATOP_MIN in *.
                                                                          
    eapply (A_uwGDm.uw_unset_splitA (amallocD RESV) afreeD req_zc G0 s (ic_outbuf c) (ir_put r) copy KD RNG d st Q _ Hw).
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.UpdWin6.shl32_1_pow (is_wbits s)) by lia.
    set (dcb := InflA_UwB.fbytes (fun i => arr_get (ic_outbuf c) (ir_put r - copy + i)) copy).
    eapply ZLiftSplitA.implMDA_bindD_fwdA.
    {                                                                             
      eapply (GzipUserWindowHook.uw_hook_okZA AI RESV L RNG d st LB M F fc (InflCtx6a.ca_CSP v) lo (InflCtx6a.ca_ZP v)
                (InflCtx6a.ca_S v) (InflCtx6a.ca_P0 v + ir_put r) copy (is_wbits s) 0 0 0 (InflCtx6a.ca_opq v) dcb input_errno
                (wz InflA_Lv5a.lv5_RU) x3 x4 x5 x6 x7 (wz (InflCtx6a.ca_sp v)) (wz (InflCtx6a.fa_ofA (InflCtx6a.ca_sp v)))
                x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
      all: try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
      -               unfold A_updwinStmtS.uwA_geo. unfold amem_rng in Am_Z, Am_S |- *. unfold SymAux.sep in DZS.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, HIGHMEM_LO in *. repeat split; try lia.
        all: clear - CS3; Z.to_euclidean_division_equations; lia.
      -              unfold A_updwinStmtS.uwA_fp, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
        pose proof (GzipOutputCtxAU.fa_img v RNG FP) as FI.
        pose proof (GzipOutputCtxAU.fa_obj v RNG FP (InflCtx6a.ca_ZP v) 112 ltac:(right; right; left; reflexivity)) as FZ.
        pose proof (GzipOutputCtxAU.fa_obj v RNG FP (InflCtx6a.ca_S v) 7176 ltac:(right; right; right; left; reflexivity)) as FS.
        pose proof (GzipOutputCtxAU.fa_sh v RNG FP (InflCtx6a.ca_ZP v) 112 ltac:(left; right; right; left; reflexivity)) as FZs.
        pose proof (GzipOutputCtxAU.fa_sh v RNG FP (InflCtx6a.ca_S v) 7176 ltac:(left; right; right; right; left; reflexivity))
          as FSs.
        rewrite InflMemS6a.nshz8S in FZs, FSs
          by (first [clear - CZ1 CZ3 CS1 CS3; Z.to_euclidean_division_equations; lia
                    | Z.to_euclidean_division_equations; lia]).
        change (112 / 8) with 14 in FZs. change (7176 / 8) with 897 in FSs.
        assert (SHZ : shadow_of (InflCtx6a.ca_ZP v + 56) = shadow_of (InflCtx6a.ca_ZP v) + 7).
        { clear - CZ1 CZ3. unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          Z.to_euclidean_division_equations. lia. }
                                                                                              
        assert (SHS : shadow_of (InflCtx6a.ca_S v + 68) = shadow_of (InflCtx6a.ca_S v) + 8).
        { clear - CS1 CS3. unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          Z.to_euclidean_division_equations. lia. }
        split; [exact FI|]. split; [eapply rng_sub; [exact RLO | lia | lia]|].
        split; [eapply rng_sub; [exact FZ | lia | lia]|]. split; [rewrite SHZ; eapply rng_sub; [exact FZs | lia | lia]|].
        split; [eapply rng_sub; [exact FS | lia | lia]|]. rewrite SHS; eapply rng_sub; [exact FSs | lia | lia].
      - exact ST.
      - exact (GzipOutputCtxAU.la_inv _ _ _ HM).
      - exact (GzipOutputCtxAU.la_rt _ _ _ HM).
      - split; [exact (CellBridge.cell_ro_cells_C8 _ M _ _ Z56 ltac:(lia) ltac:(lia))|].
        change (Z.of_nat (cells_size [C8 (wz (InflCtx6a.ca_S v))])) with 8.
        eapply wr_at_subA; [exact WRZ | lia | lia | lia].
      - rewrite <- ZA. split; [exact (CellBridge.cell_ro_cells_C8 _ M _ _ Z64 ltac:(lia) ltac:(lia))|].
        change (Z.of_nat (cells_size [C8 (wz (InflCtx6a.ca_fa v))])) with 8.
        eapply wr_at_subA; [exact WRZ | lia | lia | lia].
      - split; [exact (CellBridge.cell_ro_cells_C8 _ M _ _ Z80 ltac:(lia) ltac:(lia))|].
        change (Z.of_nat (cells_size [C8 (wz (InflCtx6a.ca_opq v))])) with 8.
        eapply wr_at_subA; [exact WRZ | lia | lia | lia].
      - unfold A_updwinStmtS.uw_cells. rewrite Hws in W60. rewrite Hwh in W64. rewrite Hwn in W68. rewrite HWB in W72.
                                                                                                         
        apply (InflA_UwB.uw_cells_of M (InflCtx6a.ca_S v) _ _ _ _ _ W56 W60 W64 W68 W72);
          [eapply wr_at_subA; [exact WRS | lia | lia | lia] | eapply wr_at_subA; [exact WRS | lia | lia | lia] | lia | lia].
      -                                                   
        eapply (ShadowKitA.shz0_sub _ M (InflCtx6a.ca_ZP v) 112); [lia | lia | lia | lia | lia | exact Sz].
      - apply A_uwhookA.shz0_6468U; [clear - CS3; Z.to_euclidean_division_equations; lia | lia |].
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcUwhookA.shz0_blkU AI _ _ _ _ _ _ _ _ (InflCtx6a.ca_S v + 64) 32 HA INS);
          [lia | lia | Z.to_euclidean_division_equations; lia | reflexivity | lia].
      - exact Hwb.
      - left; reflexivity.
      - lia.
      - lia.
      - lia.
      - exact Hcp0.
      - lia.
      - lia.
      - exact X4.
      - unfold StackA.stk_shz0 in *. replace (InflCtx6a.ca_CSP v - 112 - 4096) with (InflCtx6a.ca_CSP v - 4208) by lia.
        eapply (ShadowKitA.shz0_sub _ M (InflCtx6a.ca_CSP v - 16384) 16384); [lia | lia | lia | lia | lia | exact Sstk].
      - exact HA.
      - exact RV.
      - exact HCI.
      - exact ALO.
      - exact LOS.
      - exact STOP.
      - exact ECI.
      - exact ERR0.
      - exact AUW.
                                                                                               
      - exact AEF.
      - exact SCH.
      - exact ALN.
      - exact CFGB.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX.
        assert (2 ^ is_wbits s <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia). change (2 ^ 15) with 32768 in *. lia.
      - exact RLO.
      - exists pS, AS, kS. split; [exact INS | lia].
      - subst dcb. apply InflA_UwB.cells1_bytes_at; [lia | lia | lia |].
        intros i Hi. specialize (Mout (ir_put r - copy + i) ltac:(lia)).
        replace (InflCtx6a.ca_P0 v + ir_put r - copy + 1 * i) with (InflCtx6a.ca_P0 v + 1 * (ir_put r - copy + i)) by lia.
        exact Mout.
      - subst dcb. rewrite InflA_UwB.fbytes_length. lia.
      - lia.
      - exact HPR.
      - intros Hc. assert (HNO : 0 < InflCtx6a.ca_NO v) by lia.
        destruct (BP HNO) as [(bP & INP & BP1 & BP2)|fixed].
        2:{ split;[|pose proof (GzipOutputCtxAU.ia_d_SP v C HNO) as D;unfold SymAux.sep in D;lia].
           right;right;split;[eapply GzipUserPlacement.slice;[exact fixed|lia|lia]|].
           pose proof (GzipOutputCtxAU.la_awin _ _ _ HM) as (_ & _ & APm).
           split;[eapply A_uwbodyFS.shz_sub;[exact (Sp HNO)|lia|lia|exact Hc|lia]|].
           split;[eapply A_uwbodyFS.asan_win_sub;[exact (APm HNO)|lia|lia|lia]|exact (HWS Hc)]. }
        split; [| pose proof (GzipOutputCtxAU.ia_d_SP v C HNO) as D; unfold SymAux.sep in D; lia].
        destruct bP as [[pP | cP] AP0 kP]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in BP1, BP2.
        + left. exists pP, AP0, kP. split; [exact INP | lia].
        +                                                                       
          right;left. pose proof (FAL _ _ _ _ _ _ _ _ HA INP) as (FA64 & FK64).
          pose proof (GzipOutputCtxAU.la_awin _ _ _ HM) as (_ & _ & APm).
          split; [exists cP, AP0, kP; split; [exact INP|]; split; [lia|]; split; [lia|]; split; [exact FA64| exact FK64]|].
          split; [eapply A_uwbodyFS.shz_sub; [exact (Sp HNO) | lia | lia | exact Hc | lia]|].
          split; [eapply A_uwbodyFS.asan_win_sub; [exact (APm HNO) | lia | lia | lia]|].
          exact (HWS Hc). }
                                                                
    intros a d1 st1 RNG1 ms1 POST. cbv beta.
    unfold GzipUserWindowHook.uw_hook_postZA in POST. cbv beta iota in POST.
    destruct POST as (LE & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & nb & NL & ED & HA'
                      & EPS & AEF' & MI' & RT' & ST' & SSZ' & ERR' & FR' & OUT).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in FR', SSZ'.
                                               
    assert (FRU : forall a0, 0 <= a0 < 2 ^ 64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LB (InflCtx6a.ca_CSP v) a0 ->
              ~ UncompressInflateStmtA.zcXA a0 -> ~ (InflCtx6a.ca_S v + 68 <= a0 < InflCtx6a.ca_S v + 96) ->
              ~ (shadow_of (InflCtx6a.ca_CSP v - 16384) <= a0 < shadow_of (InflCtx6a.ca_CSP v)) ->
              A_infwUwc.eqonUA M m' a0).
    { intros a0 Ha Hc Hx Hs Hsh. apply (FR' a0 Ha Hc Hx Hs). intros Hr. apply Hsh. clear - Hr CC1 CC2.
      unfold shadow_of in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
      Z.to_euclidean_division_equations. lia. }
    assert (FRP : forall a0, 0 <= a0 < 2 ^ 64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LB (InflCtx6a.ca_CSP v) a0 ->
              ~ UncompressInflateStmtA.zcXA a0 -> ~ (InflCtx6a.ca_S v + 68 <= a0 < InflCtx6a.ca_S v + 96) ->
              ~ (shadow_of (InflCtx6a.ca_CSP v - 112 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK) <= a0 < shadow_of (InflCtx6a.ca_CSP v - 112)) ->
              m' (Mem.wa a0) = M (Mem.wa a0)).
    { intros a0 Ha Hc Hx Hs He. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in He. exact (proj1 (FR' a0 Ha Hc Hx Hs He)). }
                                                                                                                  
                                                                                                    
    assert (SHK : forall c A k x, In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) A k) LB -> A <= x < A + k ->
              ~ (InflCtx6a.ca_CSP v - 16384 <= x < InflCtx6a.ca_CSP v) -> A_infwUwc.eqonUA M m' (shadow_of x)).
    { intros cK AK kK x INk Hx Hcs.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INk) as (KB1 & _ & KB2).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in KB1, KB2. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in KB1.
      assert (XS : SHB <= shadow_of x < HIGHMEM_LO).
      { apply (ZcUwKitA.sh_lowZ x 1 (shadow_of x)); [lia | lia | lia |].
        rewrite ZcUwKitA.nshz_eqZ by lia. Z.to_euclidean_division_equations; lia. }
      apply FRU.
      - unfold SHB, HIGHMEM_LO in XS. lia.
      - exact (ZcUwKitA.fk_sh_client1Z CI LB _ cK AK kK x INk Hx).
      - intros HX. apply ZcUwKitA.zcXA_imgZ in HX.
        assert (IHB : AddrAUS.img_hi <= 2147450880) by (vm_compute; discriminate). unfold SHB in XS. lia.
      - unfold amem_rng, SHB, HIGHMEM_LO in Am_S. unfold SHB, HIGHMEM_LO in XS. lia.
      - rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowSym.shadow_of_div. change (2 ^ 3) with 8. clear - Hcs Hx KB2 ALO LOC CC1 CC2 AH.
        Z.to_euclidean_division_equations; lia. }
    assert (fixed_shadow : forall p n, GzipUserPlacement.fixed CI p n -> 0<n ->
         shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M p n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win M p n -> shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' p n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m' p n).
    { intros p n fixed positive valid readable. apply (GzipUserPlacement.keep M m' CI p n fixed positive);[|exact valid|exact readable].
       intros x range;apply FRU.
       - rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowSym.shadow_of_div;change (2^3) with 8;clear - range;Z.to_euclidean_division_equations;lia.
       - exact (GzipUserPlacement.shadow_client CI LB _ x (proj1 fixed) range).
       - intros changed;apply ZcUwKitA.zcXA_imgZ in changed;rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowSym.shadow_of_div in changed;
         change (2^3) with 8 in changed;clear - changed range;Z.to_euclidean_division_equations;lia.
       - unfold amem_rng,SHB,HIGHMEM_LO in Am_S;rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowSym.shadow_of_div;
         change (2^3) with 8;clear - range Am_S;Z.to_euclidean_division_equations;lia.
       - rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowSym.shadow_of_div;change (2^3) with 8;clear - range CC1 CC2;Z.to_euclidean_division_equations;lia. }
    assert (ZSH' : shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (InflCtx6a.ca_ZP v) 112).
    { destruct bZ as [[pZ | cZ] AZ kZ]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in BZ1, BZ2.
      - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcUwhookA.shz0_blkU AI _ _ _ _ _ _ _ _ (InflCtx6a.ca_ZP v) 112 HA' (in_or_app _ _ _ (or_intror INZ)));
          [lia | lia | exact CZ3 | reflexivity | lia].
      - unfold shz0 in *. eapply A_uwhookA.u8ro_eqonU; [exact Sz|]. rewrite repeat_length. intros y Ha.
        pose proof (ZcUwKitA.nshz_eqZ (InflCtx6a.ca_ZP v) 112 ltac:(lia)) as NZ. rewrite NZ in Ha.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowSym.shadow_of_div in Ha. change (2 ^ 3) with 8 in Ha.
        assert (XE : shadow_of (8 * (y - 2147450880)) = y)
          by (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowSym.shadow_of_div; change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia).
        assert (XB : InflCtx6a.ca_ZP v <= 8 * (y - 2147450880) + 7 /\ 8 * (y - 2147450880) < InflCtx6a.ca_ZP v + 112)
          by (Z.to_euclidean_division_equations; lia).
        destruct (Z_le_gt_dec (InflCtx6a.ca_ZP v) (8 * (y - 2147450880))) as [GE|LT].
        + assert (NCS : ~ (InflCtx6a.ca_CSP v - 16384 <= 8 * (y - 2147450880) < InflCtx6a.ca_CSP v))
            by (intros Hc2; exact (proj1 (DSZ (8 * (y - 2147450880)) ltac:(lia)) ltac:(lia))).
          rewrite <- XE. exact (proj1 (SHK cZ AZ kZ (8 * (y - 2147450880)) INZ ltac:(lia) NCS)).
        + assert (XE2 : shadow_of (InflCtx6a.ca_ZP v) = y)
            by (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowSym.shadow_of_div; change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia).
          assert (NCS : ~ (InflCtx6a.ca_CSP v - 16384 <= InflCtx6a.ca_ZP v < InflCtx6a.ca_CSP v))
            by (intros Hc2; exact (proj1 (DSZ (InflCtx6a.ca_ZP v) ltac:(lia)) ltac:(lia))).
          rewrite <- XE2. exact (proj1 (SHK cZ AZ kZ (InflCtx6a.ca_ZP v) INZ ltac:(lia) NCS)). }
    pose proof (GzipOutputCtxAU.ia_d_sP v C) as DSP. unfold InflCtx6a.IA_CSTK in DSP.
    assert (PSH' : 0 < InflCtx6a.ca_NO v -> shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (InflCtx6a.ca_P0 v) (InflCtx6a.ca_NO v)).
    { intros HNO. destruct (BP HNO) as [block|fixed].
      2:{ pose proof (GzipOutputCtxAU.la_awin _ _ _ HM) as (_ & _ & window).
         exact (proj1 (fixed_shadow _ _ fixed HNO (Sp HNO) (window HNO))). }
      destruct block as ([[pP | cP] AP0 kP] & INP & BP1 & BP2);
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in BP1, BP2.
      - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcUwhookA.shz_blkU AI _ _ _ _ _ _ _ _ (InflCtx6a.ca_P0 v) (InflCtx6a.ca_NO v) HA'
                  (in_or_app _ _ _ (or_intror INP))); [lia | lia | lia].
      - apply (ZcUwKitA.shz_keepZ M m' (InflCtx6a.ca_P0 v) (InflCtx6a.ca_NO v) ltac:(lia) HNO (Sp HNO)). intros y Ha.
        pose proof (ZcUwKitA.nshz_eqZ (InflCtx6a.ca_P0 v) (InflCtx6a.ca_NO v) HNO) as NP. rewrite NP in Ha.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowSym.shadow_of_div in Ha. change (2 ^ 3) with 8 in Ha.
        destruct (Z_le_gt_dec (InflCtx6a.ca_P0 v) (8 * (y - 2147450880))) as [GE|LT].
        + assert (XE : shadow_of (8 * (y - 2147450880)) = y)
            by (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowSym.shadow_of_div; change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia).
          assert (XR : InflCtx6a.ca_P0 v <= 8 * (y - 2147450880) < InflCtx6a.ca_P0 v + InflCtx6a.ca_NO v)
            by (Z.to_euclidean_division_equations; lia).
          assert (NCS : ~ (InflCtx6a.ca_CSP v - 16384 <= 8 * (y - 2147450880) < InflCtx6a.ca_CSP v))
            by (intros Hc2; exact (proj1 (DSP _ XR) ltac:(lia))).
          rewrite <- XE. exact (SHK cP AP0 kP (8 * (y - 2147450880)) INP ltac:(lia) NCS).
        + assert (XE2 : shadow_of (InflCtx6a.ca_P0 v) = y)
            by (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowSym.shadow_of_div; change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia).
          assert (NCS : ~ (InflCtx6a.ca_CSP v - 16384 <= InflCtx6a.ca_P0 v < InflCtx6a.ca_CSP v))
            by (intros Hc2; exact (proj1 (DSP (InflCtx6a.ca_P0 v) ltac:(lia)) ltac:(lia))).
          rewrite <- XE2. exact (SHK cP AP0 kP (InflCtx6a.ca_P0 v) INP ltac:(lia) NCS). }
    assert (PAW' : 0 < InflCtx6a.ca_NO v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m' (InflCtx6a.ca_P0 v) (InflCtx6a.ca_NO v)).
    { intros HNO. destruct (BP HNO) as [block|fixed].
      2:{ pose proof (GzipOutputCtxAU.la_awin _ _ _ HM) as (_ & _ & window).
         exact (proj2 (fixed_shadow _ _ fixed HNO (Sp HNO) (window HNO))). }
      destruct block as ([[pP | cP] AP0 kP] & INP & BP1 & BP2);
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in BP1, BP2.
      - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcUwhookA.asan_win_blkU AI _ _ _ _ _ _ _ _ (InflCtx6a.ca_P0 v) (InflCtx6a.ca_NO v) HA'
                  (in_or_app _ _ _ (or_intror INP))); [lia | lia | lia].
      - pose proof (FAL _ _ _ _ _ _ _ _ HA INP) as (FA64 & FK64).
        pose proof (GzipOutputCtxAU.la_awin _ _ _ HM) as (_ & _ & APm).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INP) as (KB1 & _ & KB2).
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in KB1, KB2. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in KB1.
        apply (ZcUwKitA.asan_win_keep_fkZ M m' CI LB (InflCtx6a.ca_CSP v) cP AP0 kP (InflCtx6a.ca_P0 v) (InflCtx6a.ca_NO v)
                 INP FA64 FK64 BP1 BP2 HNO ltac:(lia) ltac:(lia) (APm HNO)).
        intros x Hx. exact (SHK cP AP0 kP x INP Hx ltac:(clear - Hx KB2 ALO LOC; lia)). }
    destruct a as [[b g]|].
    -                   
      destruct OUT as (Eb & p & A0 & wh' & wn' & body & bs' & Enb & ENL & UO & EMS & SC' & BODY).
      subst nb NL ms1.
      set (ws := 2 ^ is_wbits s) in *.
      set (s'' := HarnessFacts.uw_core (A_uwGDm.uw_twinA s b g body) (ic_outbuf c) (ir_put r) copy).
      assert (WSR : 256 <= ws <= 32768 /\ ws mod 8 = 0).
      { subst ws. split.
        - split; [replace 256 with (2 ^ 8) by reflexivity | replace 32768 with (2 ^ 15) by reflexivity];
            apply Z.pow_le_mono_r; lia.
        - replace (is_wbits s) with (3 + (is_wbits s - 3)) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 3) with 8.
          rewrite Z.mul_comm. apply Z.mod_mul. lia. }
                             
      assert (INN : In (HB p A0 (req_zc ws 1)) ([HB p A0 (req_zc ws 1)] ++ LB)) by (left; reflexivity).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcUwhookA.blk_boundsU AI _ _ _ _ _ _ _ _ HA' INN) as (NK1 & NM16 & NIMG & NTOP & NBK & NRNG).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in NIMG.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA' INN) as (_ & _ & _ & NSHR & _ & NWR & _).
      assert (NND : ~ In (HB p A0 (req_zc ws 1)) LB).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA') as ND. cbn [app] in ND. inversion ND; assumption. }
      assert (DJ : forall b0, In b0 LB -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b0 <= A0 \/ A0 + req_zc ws 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b0).
      { intros b0 Hb0. assert (NE : HB p A0 (req_zc ws 1) <> b0) by (intros E; subst b0; exact (NND Hb0)).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA' INN (in_or_app _ _ _ (or_intror Hb0)) NE) as D.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in D. clear - D. lia. }
      rewrite (UncompressHookStmtA.zc_reqA ws 1 ltac:(lia) ltac:(lia) ltac:(lia)) in *. rewrite Z.mul_1_r in *. clear HPC.
      pose proof BI as (pI & AI0 & kI & INI & BI1 & BI2).
                                                        
      assert (LBS : length bs' = Z.to_nat ws) by exact (InflA_UwB.CB_length _ _ _ _ BODY).
      assert (LDC : length dcb = Z.to_nat copy) by (subst dcb; rewrite InflA_UwB.fbytes_length; reflexivity).
      assert (HL : copy < ws -> length body = Z.to_nat ws)
        by (intros Hc; exact (uw_out_body_lenA _ _ _ _ _ _ _ _ _ UO ltac:(lia) LDC LBS)).
      pose proof (A_uwGDm.uw_out_twinA s b g body (ic_outbuf c) (ir_put r) copy WD Hw ltac:(lia) ltac:(lia) HL) as UT.
      rewrite Hws, Hwh, Hwn in UT. fold ws in UT. change (A_updwinStmtS.uw_out (is_wbits s) 0 0 0 copy body dcb
        = (is_whave s'', is_wnext s'', InflA_UwB.fbytes (arr_get (is_window s'')) ws)) in UT.
      rewrite UO in UT. injection UT as Ewh Ewn Ebs.
      pose proof (uw_out_rangeA _ _ _ _ _ _ _ _ _ UO ltac:(lia)) as (RH & RN). fold ws in RH, RN.
      assert (EWS : is_wsize s'' = ws) by (apply uw_core_wsizeA; cbn; lia).
      pose proof (uw_core_tablesA (A_uwGDm.uw_twinA s b g body) (ic_outbuf c) (ir_put r) copy) as (Elens & Ework & Ecodes).
                                          
                                                                                        
      pose proof (InflA_UwB.uw_cells_to m' (InflCtx6a.ca_S v) _ _ _ _ _ (proj1 SC') (proj2 SC'))
        as (G56 & G60 & G64 & G68 & G72).
      rewrite !MState.unsigned_lit in G56, G60, G64, G68, G72 by lia.
                                  
      assert (GSH : shz psegsAUS m' A0 ws).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcUwhookA.shz_blkU AI _ _ _ _ _ _ _ _ A0 ws HA' INN); lia. }
      assert (GAW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m' A0 ws).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcUwhookA.asan_win_blkU AI _ _ _ _ _ _ _ _ A0 ws HA' INN); lia. }
      assert (GAM : amem_rng A0 ws) by (destruct GAW as (GA & _); unfold amem_rng in *; lia).
      assert (GMP : MemRel.mapped m' A0 ws) by (eapply UncompressWindowGeoA.mapped_of_wrA; [exact NWR | lia | lia | lia]).
      assert (GCW : MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' A0 1 1 ws (arr_get (is_window s''))).
      { apply InflA_UwB.bytes_at_cells1; [lia|]. rewrite <- Ebs. exact (InflA_UwB.CB_bytes_at _ _ _ _ BODY). }
      apply (K (Some (HarnessFacts.uw_core (HarnessFacts.uw_fresh s b g) (ic_outbuf c) (ir_put r) copy)) d1 st1 RNG1 m'
               t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 _ _ LE ED HA' EPS AEF' MI' RT' ST' ERR' FRU).
      exists b, p, A0, s''. split; [exact Eb|]. split; [exists (fun i => bv_unsigned (nth (Z.to_nat i) body (Z_to_bv 8 0))); unfold s''; rewrite uw_twin_freshA; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact (A_uwGDm.uw_twin_seqA s b g body (ic_outbuf c) (ir_put r) copy WD Hw ltac:(lia))|].
      split.
      { assert (G1 : 0 < A0) by (clear - NIMG; lia).
        assert (G2 : A0 mod 16 = 0) by (clear - NM16; Z.to_euclidean_division_equations; lia).
        assert (G3 : 0 < ws <= 2 ^ 23) by (clear - WSR; lia).
        assert (G5 : A0 + ws < 2 ^ 63) by (clear - NTOP AH; lia).
        assert (G6 : AddrAUS.img_hi <= A0) by (clear - NIMG; lia).
        assert (G8 : A0 + ws <= InflCtx6a.ca_CSP v - InflCtx6a.IA_CSTK)
          by (clear - NTOP ALO LOC; unfold InflCtx6a.IA_CSTK; lia).
        assert (G9 : InflCtx6a.ca_CSP v <= InflCtx6a.fa_ofA (InflCtx6a.ca_sp v)) by (clear - ECSP; lia).
        assert (G10 : InflCtx6a.ca_NF v + InflCtx6a.IA_NFR <= A0 \/ A0 + ws <= InflCtx6a.ca_NF v).
        { pose proof (DJ _ INF) as DJF. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in DJF.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize in DJF. change (2 ^ (6 + 0)) with 64 in DJF.
          clear - DJF ENF. rewrite ENF. unfold InflCtx6a.IA_NFR. lia. }
        assert (G11 : SymAux.sep (InflCtx6a.ca_ZP v) 112 A0 ws).
        { pose proof (DJ _ INZ) as DJZ. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in DJZ.
          clear - DJZ BZ1 BZ2. unfold SymAux.sep. lia. }
        assert (G12 : SymAux.sep (InflCtx6a.ca_S v) 7176 A0 ws).
        { pose proof (DJ _ INS) as DJS. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in DJS.
          clear - DJS BS1 BS2. unfold SymAux.sep. lia. }
        assert (G13 : 0 < InflCtx6a.ca_NI v -> SymAux.sep (InflCtx6a.ca_I0 v) (InflCtx6a.ca_NI v) A0 ws).
        { intros _. pose proof (gap _ _ _ _ _ _ _ _ _ _ _ HA' INN (in_or_app _ _ _ (or_intror INI)) ltac:(intros E; apply NND; now rewrite E)) as DJI. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in DJI.
          clear - DJI BI1 BI2. unfold SymAux.sep. lia. }
        assert (G14 : 0 < InflCtx6a.ca_NO v -> SymAux.sep (InflCtx6a.ca_P0 v) (InflCtx6a.ca_NO v) A0 ws).
        { intros Hn. destruct (BP Hn) as [(bP & INP & BP1 & BP2)|[_ dest]]; [|clear - NIMG dest;unfold GzipDecompStaticOutputAU.inside,SymAux.sep in *;lia]. pose proof (DJ _ INP) as DJP.
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in DJP. clear - DJP BP1 BP2. unfold SymAux.sep. lia. }
        exact (GzipUserWindowGeometry.ictx_winA v A0 ws C HWB HWN G1 G2 G3 (proj2 WSR) G5 G6 GAM G8 G9 G10 G11 G12 G13 G14). }
      split.
      { apply (GzipUserWindowGeometry.iafp_winA v A0 ws RNG RNG1 FP LE); [eapply rng_sub; [exact NRNG | lia | lia]|].
        rewrite InflMemS6a.nshz8S by (clear - NM16 NIMG WSR; Z.to_euclidean_division_equations; lia).
        unfold AsanEmbed.shad, AsanEmbed.shlen, AsanEmbed.ASHOFF in NSHR.
        eapply rng_sub; [exact NSHR | |]; clear - NM16 NIMG WSR; unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia;
          change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia. }
      eapply (GzipUserWindowHeap.lmemA_hookZA AI ACI_INF v LB [HB p A0 ws] L RNG1 (psa_m st1) M m' lo s s'' c r A0 ws
                ws wh' wn' C HM Hput HA' FRP MI' RT' ST' SSZ' ECSP ALO LOC ENF INF BS BZ BI BP ZSH' PSH' PAW' Elens Ework Ecodes HWB
                G56 G60 G64 G68 G72).
      + subst s''. rewrite uw_core_islA. rewrite EWS, <- Ewh, <- Ewn. reflexivity.
      + intros _. exact GCW.
      + intros _. exact GSH.
      + intros _. exact GAW.
      + intros _. exact GMP.
    -                    
      destruct OUT as (Enb & ENL & EMS & SC'). subst nb NL ms1.
      apply (K None d1 st1 RNG1 m' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 [] [] LE ED HA' EPS AEF' MI' RT' ST' ERR' FRU).
      split; [reflexivity|]. split; [reflexivity|].
      pose proof (A_uwLmA.vwinA_id v) as EV. rewrite <- EV.
      pose proof (InflA_UwB.uw_cells_to m' (InflCtx6a.ca_S v) _ _ _ _ _ (proj1 SC') (proj2 SC'))
        as (D56 & D60 & D64 & D68 & D72).
      rewrite !MState.unsigned_lit in D56, D60, D64, D68, D72 by lia.
      eapply (GzipUserWindowHeap.lmemA_hookZA AI ACI_INF v LB [] L RNG1 (psa_m st1) M m' lo s s c r (InflCtx6a.ca_WB v)
                (InflCtx6a.ca_WN v) 0 0 0 C HM Hput HA' FRP MI' RT' ST' SSZ' ECSP ALO LOC ENF INF BS BZ BI BP ZSH' PSH' PAW'
                eq_refl eq_refl eq_refl HWB D56 D60 D64 D68).
      + rewrite HWB. exact D72.
      + clear - Hws Hwh Hwn. destruct s; cbn in *; subst; reflexivity.
      + intros H. exfalso. exact (H HWN).
      + intros H. exfalso. lia.
      + intros H. exfalso. lia.
      + intros H. exfalso. exact (H HWN).
  Qed.
End UwcZ.
