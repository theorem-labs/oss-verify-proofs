(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Tree Require Result.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesRodA6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesApiF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TfA_1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TfA_3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtA_1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtA_23. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtA_26. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TfA_2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ScanTreeB6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ScanTreeB6aW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require TFB6u_1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require TFB6u_3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require CompressBlk6u_1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require TrStored6u.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

 
Ltac tf_read_hook :=
  first [ sh_rd
        | lazymatch goal with
          | |- exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
              lazymatch v with
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.pb ?tt ?i =>
                  match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells sg m ?P 4 2%nat ?len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get tt) |- _ =>
                    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.CompressBlk6u_1.pb_read4m sg m P len tt i a H); [lia | lia] end
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.bl_order_a ?i =>
                  match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells sg m ?P 1 1%nat _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.bl_order_a) |- _ =>
                    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.bytes_read_at sg m P _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.bl_order_a) i a _ H);
                      [lia | pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreesTab.bl_order_bound i); lia | lia | reflexivity] end
              end
          end
        | bt_read_hook ].
Local Ltac symex_read_hook ::= tf_read_hook.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.



Section Asm.
Variable AHEAPa : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate -> list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock -> (word -> option byte) -> Prop.
Variable CI : list (Z * Z).
Hypothesis HFH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameHeapA.aheap_frame_a AHEAPa CI.

Section Walk.
Variables (F : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.ds_ptrs) (PBL : Z) (ds : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z).
Variables (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate).
Local Abbreviation PB := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p).
Local Abbreviation SP := (sp - 128).
Local Abbreviation TM := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_strm p + 88).

Hypothesis HH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_1.TFHa F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB.
Local Abbreviation FI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_1.FI F mem0 mem S p PBL sp L LB).
Local Abbreviation KR := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_3.KR S sp bufp len last).
Local Abbreviation AH := (AHEAPa L RNG st LB).
Local Abbreviation Fmin := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TrStored6u.Fmin.

Let HLb : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsLib.BRH F S p PBL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_1.tfa_L HH.
Let Hcf : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApi6a.call_frame F mem S PB PBL sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.TFB_FRAME6a := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_1.tfa_fr HH.
Let HUB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TrApi6a.UBT S p := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_1.tfa_ub HH.

Local Ltac acc_by H := eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?A, _) =>
      lazymatch A with
      | context [_ / 2 ^ 3] =>
          match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG _ _ |- _ =>
            eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | Z.div_mod_to_equations; lia] end
      | _ => match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG _ _ |- _ => acc_by H end
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.tfF]; symex_read_auto
            | sh_rd
            | sh_sep
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | symmetry; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw_u
            | intros; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.tfF]; first [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.pb_range | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreesTab.bl_order_bound]
            | cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.tfF]; bt_vfix; first [assumption | lia]
            | match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?rs ?r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw _ |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?rs ?r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw _ =>
                rewrite H; first [ f_equal; lia | reflexivity ] end
            | symexF_acc ].

 
Definition dVB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2); (34%nat, 2 ^ 32); (35%nat, 2 ^ 64); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
   (38%nat, 2 ^ 32); (39%nat, 2 ^ 64)].
Definition KPA : list (Z * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.expr) :=
  [(8, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32); (9, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33); (20, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34); (21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35); (22, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880);
   (18, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 5912)); (23, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2047)); (19, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2750));
   (2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36)].

Local Ltac run C fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in dVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.tfF X) F0' RNG
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

 
Local Ltac open_fi HF :=
  let HB := fresh "HB" in let HRC := fresh "HRC" in let MF := fresh "MF" in
  pose proof HF as HF'; destruct HF' as (HB & HRC & _ & MF & _); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.TFB_FRAME6a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsLib.BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE in MS, MP;
  let TLc := fresh "TLc" in let TLd := fresh "TLd" in let TDd := fresh "TDd" in let BLc := fresh "BLc" in
  let BLd := fresh "BLd" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.TreeMem.arrays_fc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs _ _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.TL Har) as TLc; pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.TreeMem.arrays_dl OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs _ _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.TL Har) as TLd;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.TreeMem.arrays_dl OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs _ _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.TD Har) as TDd;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.TreeMem.arrays_fc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs _ _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.TB Har) as BLc; pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.TreeMem.arrays_dl OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs _ _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.TB Har) as BLd;
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.toff OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.tsize OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.tree_fc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.tree_dl] in TLc, TLd, TDd, BLc, BLd;
  replace (S + 212 + 2) with (S + 214) in TLd by lia; replace (S + 2504 + 2) with (S + 2506) in TDd by lia;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  let HSZ := fresh "HSZ" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_1.fi_shzS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH _ _ _ HF) as HSZ; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE in HSZ;
  let HS8 := fresh "HS8" in pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TrApi6a.ubt_S8 _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_1.tfa_ub HH)) as HS8;
  let HAS := fresh "HAS" in let HASu := fresh "HASu" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_1.tfa_amS HH) as HAS; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE in HAS; pose proof HAS as HASu; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HASu;
  let HAS' := fresh "HAS'" in pose proof HAS as HAS';
  let HAF := fresh "HAF" in pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_1.tfa_amF HH) as HAF; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.TFB_FRAME6a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a in HAF;
  let SH := fresh "SH" in pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_1.tf_sp_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as SH;
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.TFB_FRAME6a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in SH;
  let HRS := fresh "HRS" in pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_1.tfa_rS HH) as HRS; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE in HRS;
  let HRSd := fresh "HRSd" in
  assert (HRSd : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1))
    by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.bt_shz_rng_div; [lia | lia | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_1.tfa_rSs HH)]);
  let HRI := fresh "HRI" in pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_1.tfa_rI HH) as HRI.


Local Ltac kd H := destruct H as (K8 & K9 & K20 & K21 & K22 & K18 & K23 & K19 & K2).

 
Local Abbreviation tf_facts := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_2.tf_facts F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation fmin_cf := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_2.fmin_cf F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation fmin_off := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_2.fmin_off F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation fmin_client := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_2.fmin_client CI F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation tm_out_fmin := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_2.tm_out_fmin F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation tm_keepA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_2.tm_keepA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation rng_frame := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_2.rng_frame F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation callee_after := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_2.callee_after F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation fi_sb := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_1.fi_sb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH).
Local Abbreviation fi_shzS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_1.fi_shzS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH).

 


Lemma call_sctA : forall regs m1 m X t mc (ra' : word),
  FI m1 m X -> AH m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Hoare.ret_ok ra' ->
  (t = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.TL \/ t = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.TD) -> 0 <= mc /\ mc + 1 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.tsize t ->
  (forall i, 0 <= i <= mc -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.Len X t i <= 15) ->
  (forall i, 0 <= i < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.tsize t -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.tree_dl X t) i < 65536) ->
  (forall i, 0 <= i < 39 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_bl_tree_fc X) i < 65536) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.toff t) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw mc -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw SP ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 1 = ra' ->
  exists R m',
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ScanTreeB6a.A6A_SCAN_TREE) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ra' m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ FI m1 m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Trees.scan_tree X t mc) /\ AH m'
    /\ (forall v, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_strm p + 88) 4 v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_strm p + 88) 4 v)
    /\ (forall a w v, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' a w v)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 2
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ScanTreeB6a.SCT_CLOB6a = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HFH HLb HUB.
  intros regs m1 m X t mc ra' HF HAH Hret' Ht Hmc Hlen' Hdl Hbc P10 P11 P12 P2 P1.
  pose proof tf_facts as (SH1 & SH2 & SP1 & _ & _ & _ & _ & HPBL). pose proof HF as (HB & HRC & _).
  assert (HK : 0 <= ScanTreeB6a.SCT_FRAME6a <= BT_FRAME6a) by (unfold ScanTreeB6a.SCT_FRAME6a, BT_FRAME6a; lia).
  destruct (ScanTreeB6aW.scan_tree_run6aF_ok RNG (Fmin S PB PBL SP ScanTreeB6a.SCT_FRAME6a) m m S p PBL X ra' SP t mc regs
              Hret' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TrStored6u.BRH_min F S p PBL SP ScanTreeB6a.SCT_FRAME6a HLb)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TrStored6u.Fmin_S S PB PBL SP ScanTreeB6a.SCT_FRAME6a)
              (fmin_cf ScanTreeB6a.SCT_FRAME6a m1 m X HK HF)
              (TfA_2.BR_selfA _ _ _ _ _ _ _ _ HB) Ht Hmc Hlen' Hdl Hbc HUB
              (fi_sb m1 m X HF) (fi_shzS m1 m X HF) (tfa_amS HH)
              ltac:(unfold ScanTreeB6a.SCT_FRAME6a, TFB_FRAME6a, BT_FRAME6a in *; lia) ltac:(lia)
              P10 P11 P12 P2 P1 (tfa_rI HH)
              ltac:(apply rng_frame; unfold ScanTreeB6a.SCT_FRAME6a, TFB_FRAME6a, BT_FRAME6a; lia)
              (tfa_rS HH) (tfa_rSs HH))
    as (R & m' & Hms & HB' & Q2 & Hfr).
  pose proof (Tree.Result.read (Tree.Result.frame_of HB')) as Hag.
  pose proof (BtA_23.grows_of RNG _ _ _ _ _ _ Hms) as HG.
  pose proof (trees_rod_clearA_agree _ m m' HRC Hag
                (TfA_2.fmin_mapped F mem0 mem S p PBL sp L LB ScanTreeB6a.SCT_FRAME6a m1 m X HK HF)) as HRC'.
  destruct (callee_after (Fmin S PB PBL SP ScanTreeB6a.SCT_FRAME6a) m1 m m' X (scan_tree X t mc) HF
              (TfA_2.fmin_gc S p PBL sp ScanTreeB6a.SCT_FRAME6a HK) (fmin_off ScanTreeB6a.SCT_FRAME6a HK) HB' HRC' HG)
    as (HF' & _ & HC).
  exists R, m'. split; [exact Hms|]. split; [exact HF'|].
  split; [exact (BtA_26.heap_keep AHEAPa CI HFH L RNG st LB m m' _ HAH Hag HG (fmin_client ScanTreeB6a.SCT_FRAME6a HK))|].
  split; [intros v Hv; exact (tm_keepA _ m m' v Hag (tm_out_fmin ScanTreeB6a.SCT_FRAME6a HK) Hv)|].
  split; [exact HC|]. split; [exact Q2 | exact Hfr].
Qed.

 
 
Definition cS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.FBv [] [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 1%nat] [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_scan_tree] [].



Lemma s1argA : forall regs m1 m X,
  FI m1 m X -> KR regs -> 0 <= bufp < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_l_max_code X /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_l_max_code X + 1 < 573 ->
  exists R,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f__tr_flush_block + 0x214)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_scan_tree) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ KR R /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 212) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_l_max_code X)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f__tr_flush_block + 0x238))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [1; 10; 11; 12]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HLb.
  intros regs m1 m X HF HK Hbufp Hmc. open_fi HF. kd HK.
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (dsl_l_desc_max_code _ _ _ _ _ _ _ _ Hsc) as Cmc.
  run cS 12%nat [false] [RVal (ELit 0); RVal (EVar 37)] KPA [S; last; len; bufp; SP; ds_l_max_code X] X.
  lazymatch goal with
  | H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact H|]; split; [unfold TfA_3.KR; bt_regs_of HR Hfr|];
      split; [bt_reg1 HR Hfr|]; split; [bt_reg1 HR Hfr|]; split; [bt_reg1 HR Hfr|];
      split; [bt_reg1 HR Hfr | bt_fr_weak Hfr]
  end.
Qed.

 
Lemma s1phaseA : forall regs m1 m X,
  FI m1 m X -> AH m -> KR regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_l_max_code X /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_l_max_code X + 1 < 573 ->
  (forall i, 0 <= i < 573 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_dyn_ltree_dl X) i < 65536) ->
  (forall i, 0 <= i <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_l_max_code X -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.Len X OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.TL i <= 15) ->
  (forall i, 0 <= i < 39 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_bl_tree_fc X) i < 65536) ->
  exists R m',
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f__tr_flush_block + 0x214)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f__tr_flush_block + 0x238)) : word) m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ FI m1 m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Trees.scan_tree X OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.TL (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_l_max_code X)) /\ AH m'
    /\ (forall v, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_strm p + 88) 4 v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_strm p + 88) 4 v)
    /\ KR R
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r ([1; 10; 11; 12]%bv ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ScanTreeB6a.SCT_CLOB6a) = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HFH HLb HUB.
  intros regs m1 m X HF HAH HK Hbufp Hmc Hdl Hl15 Hty.
  destruct (s1argA regs m1 m X HF HK Hbufp Hmc) as (R1 & Hms1 & HK1 & A10 & A11 & A12 & A1 & Hfr1).
  pose proof HK1 as HK1'. kd HK1'.
  destruct (call_sctA R1 m1 m X TL (ds_l_max_code X) ((waddr! (AddrAUS.f__tr_flush_block + 0x238)) : word) HF HAH
              ltac:(apply ret_ok_even; reflexivity) ltac:(left; reflexivity) Hmc Hl15 Hdl Hty A10 A11 A12 K2
              ltac:(rewrite A1; apply bv_eq; reflexivity))
    as (R2 & m' & Hms2 & HF2 & HAH2 & HTM2 & _ & Q2 & Hfr2).
  replace (zw ScanTreeB6a.A6A_SCAN_TREE) with ((waddr! AddrAUS.f_scan_tree) : word) in Hms2 by (apply bv_eq; reflexivity).
  exists R2, m'. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
  split; [exact HF2|]. split; [exact HAH2|]. split; [exact HTM2|].
  split; [unfold TfA_3.KR; repeat split; rewrite Hfr2 by reflexivity; assumption|].
  intros r Hr. apply reg_in_app in Hr. destruct Hr as [Hr1 Hr2]. rewrite (Hfr2 r Hr2). apply Hfr1. exact Hr1.
Qed.

End Walk.
End Asm.
End FXG.
