(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesRodA6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesApiF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TfA_1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TfA_3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TfA_1w. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TfA_16. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TrSmall6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtA_1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require TFB6u_1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require TFB6u_3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require CompressBlk6u_1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A Require SymSplitF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TfA_17h.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TfA_17h2.
Local Ltac prune_rel_ug := ltac2:(Ltac2.Control.enter (fun _ =>
  Ltac2.Std.clear (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.LiaTuning.rv4_ids Ltac2.Init.false (Ltac2.Control.hyps ())))).
Local Ltac rlia := prune_rel_ug; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.LiaTuning.zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; xlia zchecker.
Local Ltac lia ::= first [ rlia | (Zify.zify; xlia zchecker) ].
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

 
Ltac tf_read_hook :=
  first [ sh_rd
        | lazymatch goal with
          | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
              lazymatch v with
              | pb ?tt ?i =>
                  match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
                    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.CompressBlk6u_1.pb_read4m sg m P len tt i a H); [lia | lia] end
              | arr_get bl_order_a ?i =>
                  match goal with H : cells sg m ?P 1 1%nat _ (arr_get bl_order_a) |- _ =>
                    eapply (bytes_read_at sg m P _ (arr_get bl_order_a) i a _ H);
                      [lia | pose proof (bl_order_bound i); lia | lia | reflexivity] end
              end
          end
        | bt_read_hook ].
Local Ltac symex_read_hook ::= tf_read_hook.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z).
Variables (RNG : footprint) (L : ABase.alayout) (LB : list ABase.ablock).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation SP := (sp - 128).
Local Abbreviation TM := (p_strm p + 88).

Hypothesis HH : TFHa F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB.
Local Abbreviation FI := (TfA_1.FI F mem0 mem S p PBL sp L LB).
Local Abbreviation KR := (TfA_3.KR S sp bufp len last).

Let HLb : BRH F S p PBL := tfa_L HH.
Let Hcf : call_frame F mem S PB PBL sp TFB_FRAME6a := tfa_fr HH.

Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw ?A, _) =>
      lazymatch A with
      | context [_ / 2 ^ 3] =>
          match goal with H : rng RNG _ _ |- _ =>
            eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | Z.div_mod_to_equations; lia] end
      | _ => match goal with H : rng RNG _ _ |- _ => acc_by H end
      end
  end.


Lemma tf_acc_sh : forall lo n x, rng RNG (lo / 2 ^ 3 + 2147450880) ((lo + n - 1) / 2 ^ 3 - lo / 2 ^ 3 + 1) ->
  lo <= x < lo + n -> acc_in RNG (zw (x / 2 ^ 3 + 2147450880), 1%nat).
Proof using.
  intros lo n x H Hx. eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | clear - Hx; Z.div_mod_to_equations; lia].
Qed.
Local Ltac tf_acc_old :=
  lazymatch goal with
  | |- acc_in _ (zw ?A, _) =>
      lazymatch A with
      | context [_ / 2 ^ 3] =>
          match goal with H : rng RNG _ _ |- _ =>
            eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | Z.div_mod_to_equations; lia] end
      | _ => match goal with H : rng RNG _ _ |- _ => acc_by H end
      end
  end.


Local Ltac acc_fast :=
  lazymatch goal with
  | |- acc_in _ (zw ?A, _) =>
      lazymatch A with
      | context [?Xs / 2 ^ 3] =>
          match goal with H : rng RNG (?P / 2 ^ 3 + _) _ |- _ =>
            match Xs with context [P] => idtac end;
            eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | Z.div_mod_to_equations; lia] end
      | _ =>
          match goal with H : rng RNG ?lo _ |- _ =>
            match A with context [lo] => idtac end; acc_by H end
      end
  end.
Local Ltac symexF_acc_hook0 ::=
  first [ lazymatch goal with |- acc_in _ (zw (?X / 2 ^ 3 + 2147450880), 1%nat) =>
            match goal with H : rng RNG (?lo / 2 ^ 3 + 2147450880) ((?lo + ?n - 1) / 2 ^ 3 - ?lo / 2 ^ 3 + 1) |- _ =>
              solve [apply (tf_acc_sh lo n X H); lia] end end
        | solve [acc_fast]
        | tf_acc_old ].

Local Ltac side_closer :=
  try solve [ intros; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.tfF]; first [apply pb_range | apply bl_order_bound]
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.tfF]; symex_read_auto
            | cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.tfF]; bt_vfix; first [assumption | lia]
            | assumption
            | rewrite ?szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | sh_rd
            | sh_sep
            | symmetry; apply zw_u
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; lia | reflexivity ] end
            | symexF_acc ].

 
Definition dVB : bounds :=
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
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.tfF X) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
 
Local Ltac run_open C fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in dVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_open s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.tfF X) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac run_post :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- context [mstepsF _ _ _ _] => idtac
  | |- _ => side_closer
  end.
 
Local Ltac open_fi HF :=
  let HB := fresh "HB" in let HRC := fresh "HRC" in let MF := fresh "MF" in
  pose proof HF as HF'; destruct HF' as (HB & HRC & _ & MF & _); unfold mapped, TFB_FRAME6a, BT_FRAME6a in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let TLc := fresh "TLc" in let TLd := fresh "TLd" in let TDd := fresh "TDd" in let BLc := fresh "BLc" in
  let BLd := fresh "BLd" in
  pose proof (arrays_fc s6a_segs _ _ _ TL Har) as TLc; pose proof (arrays_dl s6a_segs _ _ _ TL Har) as TLd;
  pose proof (arrays_dl s6a_segs _ _ _ TD Har) as TDd;
  pose proof (arrays_fc s6a_segs _ _ _ TB Har) as BLc; pose proof (arrays_dl s6a_segs _ _ _ TB Har) as BLd;
  cbn [toff tsize tree_fc tree_dl] in TLc, TLd, TDd, BLc, BLd;
  replace (S + 212 + 2) with (S + 214) in TLd by lia; replace (S + 2504 + 2) with (S + 2506) in TDd by lia;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  let HSZ := fresh "HSZ" in
  pose proof (TfA_1.fi_shzS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH _ _ _ HF) as HSZ; unfold dsl_SIZE in HSZ;
  let HS8 := fresh "HS8" in pose proof (ubt_S8 _ _ (tfa_ub HH)) as HS8;
  let HAS := fresh "HAS" in let HASu := fresh "HASu" in
  pose proof (tfa_amS HH) as HAS; unfold dsl_SIZE in HAS; pose proof HAS as HASu; unfold amem_rng, SHB, HIGHMEM_LO in HASu;
  let HAS' := fresh "HAS'" in pose proof HAS as HAS';
  let HAF := fresh "HAF" in pose proof (tfa_amF HH) as HAF; unfold TFB_FRAME6a, BT_FRAME6a in HAF;
  let SH := fresh "SH" in pose proof (tf_sp_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as SH;
  unfold TFB_FRAME6a, BT_FRAME6a, HIGHMEM_LO in SH;
  let HRS := fresh "HRS" in pose proof (tfa_rS HH) as HRS; unfold dsl_SIZE in HRS;
  let HRSd := fresh "HRSd" in
  assert (HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1))
    by (apply BtA_1.bt_shz_rng_div; [lia | lia | exact (tfa_rSs HH)]);
  let HRI := fresh "HRI" in pose proof (tfa_rI HH) as HRI.


Local Abbreviation KRW := (TfA_16.KRW S sp last).
Local Abbreviation FIW := (TfA_1w.FIW F mem0 mem S p PBL sp L LB).
Local Abbreviation SAVt := (TfA_3.SAVt sp).



 
Definition wVB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2); (34%nat, 2 ^ 32); (35%nat, 2 ^ 64); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
   (38%nat, 2 ^ 63); (39%nat, 65536); (40%nat, 17)].



Local Ltac oth HFf :=
  rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
  first [ lia | unfold dsl_SIZE in *; lia | eapply sub_franges_mono; [exact HFf | lia | lia] ].

 
Local Ltac br_fwdW HB M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) (Z_to_le_bytes ?w ?v) =>
      br_fwdW HB M1;
      lazymatch goal with
      | H1 : BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 ?s1, HL : BRH ?F ?S ?p ?PBL |- _ =>
          let H2 := fresh "HBR" in
          lazymatch a with
          | S + 40 => pose proof (BR_st_pending sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5936 => pose proof (BR_st_bi_buf sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5940 => pose proof (BR_st_bi_valid sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
           
          | S + 5944 =>
              pose proof (BR_st_bi_used sg AL AD AB F mem0 S p PBL HL M1 s1 v
                            ltac:(intros x Hx; apply (tfa_FS HH); unfold dsl_SIZE; lia) H1) as H2
           
          | SP + 120 =>
              match goal with HFf : sub_franges F _ _ |- _ =>
                pose proof (BR_st_other sg AL AD AB F mem0 S p PBL HL M1 s1 a (Z_to_le_bytes w v) H1) as H2;
                specialize (H2 ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf))
              end
          | _ =>
              let Hi := fresh in
              let ty := constr:(0 <= a - p_pending_buf p < PBL) in
              assert (Hi : ty) by lia;
              pose proof (BR_st_pb sg AL AD AB F mem0 S p PBL HL M1 s1 a (a - p_pending_buf p) v H1 ltac:(lia) Hi) as H2;
              clear Hi
          end;
          clear H1
      end
  | _ => let H := fresh "HBR" in pose proof HB as H
  end.

Local Ltac gr_t := let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; repeat apply wbytes_grows; exact Hx.


Lemma as1 : forall (A : arr) i j v w, i = j -> v = w -> arr_set A i v = arr_set A j w.
Proof using . intros; subst; reflexivity. Qed.
Lemma as2 : forall (A : arr) i1 i2 j1 j2 v1 v2 w1 w2,
  i1 = j1 -> i2 = j2 -> v1 = w1 -> v2 = w2 -> arr_set (arr_set A i1 v1) i2 v2 = arr_set (arr_set A j1 w1) j2 w2.
Proof using . intros; subst; reflexivity. Qed.


 
Definition RST (R regs0 : bvmap 5 word) : Prop :=
  getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 18 = getr regs0 18 /\ getr R 19 = getr regs0 19
  /\ getr R 20 = getr regs0 20 /\ getr R 21 = getr regs0 21 /\ getr R 22 = getr regs0 22
  /\ getr R 23 = getr regs0 23 /\ getr R 24 = getr regs0 24 /\ getr R 25 = getr regs0 25
  /\ getr R 26 = getr regs0 26 /\ getr R 27 = getr regs0 27.

 
Definition eC : cfg := CFG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.FBv [] [EVar 37%nat] [] [].
Definition eVB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2); (34%nat, 2 ^ 32); (35%nat, 2 ^ 64); (36%nat, 2 ^ 63);
   (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64);
   (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64);
   (49%nat, 2 ^ 64)].

Local Ltac rune pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let vbv := eval vm_compute in eVB in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs eC 20%nat NoDirs
      [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42);
       RVal (EVar 43); RVal (EVar 44); RVal (EVar 45); RVal (EVar 46); RVal (EVar 47); RVal (EVar 48);
       RVal (EVar 49)]
      [(2, EVar 36%nat)] vbv NoRegions pv NoVals (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.tfF X) F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
 
Local Ltac rune_open pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let vbv := eval vm_compute in eVB in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_open s6a_segs eC 20%nat NoDirs
      [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42);
       RVal (EVar 43); RVal (EVar 44); RVal (EVar 45); RVal (EVar 46); RVal (EVar 47); RVal (EVar 48);
       RVal (EVar 49)]
      [(2, EVar 36%nat)] vbv NoRegions pv NoVals (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.tfF X) F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
 
Lemma epiA : forall regs (regs0 : bvmap 5 word) m1 m X,
  FI m1 m X -> SAVt m regs0 -> getr regs0 1 = ra -> getr regs 2 = zw SP -> 0 <= bufp < 2 ^ 64 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAUS.f__tr_flush_block + 0x1244)) : word) m s6a_rom) (mkst R ra m s6a_rom)
    /\ getr R 1 = ra /\ getr R 2 = zw sp /\ RST R regs0
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false -> getr R r = getr regs r).
Proof using HLb.
  intros regs regs0 m1 m X HF HSV P1 P2 Hbufp. open_fi HF.
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen. pose proof (tfa_ret HH) as Hret.
  pose proof (tfa_rF HH) as HRF. unfold TFB_FRAME6a, BT_FRAME6a in HRF.
  destruct HSV as (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27).
  rewrite P1 in C1.
  unfold cell in C1, C8, C9, C18, C19, C20, C21, C22, C23, C24, C25, C26, C27.
  pose proof (u64_range ra) as U1. pose proof (u64_range (getr regs0 8)) as U8.
  pose proof (u64_range (getr regs0 9)) as U9. pose proof (u64_range (getr regs0 18)) as U18.
  pose proof (u64_range (getr regs0 19)) as U19. pose proof (u64_range (getr regs0 20)) as U20.
  pose proof (u64_range (getr regs0 21)) as U21. pose proof (u64_range (getr regs0 22)) as U22.
  pose proof (u64_range (getr regs0 23)) as U23. pose proof (u64_range (getr regs0 24)) as U24.
  pose proof (u64_range (getr regs0 25)) as U25. pose proof (u64_range (getr regs0 26)) as U26.
  pose proof (u64_range (getr regs0 27)) as U27.
  rune_open [S; last; len; bufp; SP; bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9);
        bv_unsigned (getr regs0 18); bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20);
        bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22); bv_unsigned (getr regs0 23);
        bv_unsigned (getr regs0 24); bv_unsigned (getr regs0 25); bv_unsigned (getr regs0 26);
        bv_unsigned (getr regs0 27)] X.
  6: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
  18: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  17: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  16: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  15: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  14: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  13: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  12: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  11: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  10: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  9: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  8: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  7: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  6: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  5: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sok.
  5: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  4: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_fb.
  9: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  8: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  7: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  6: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  5: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  4: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  3: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_vb; run_post).
  2: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_pins; run_post).
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
  14: (symex_cbn; symex_auto; run_post).
  13: (symex_cbn; symex_auto; run_post).
  12: (symex_cbn; symex_auto; run_post).
  11: (symex_cbn; symex_auto; run_post).
  10: (symex_cbn; symex_auto; run_post).
  9: (symex_cbn; symex_auto; run_post).
  8: (symex_cbn; symex_auto; run_post).
  7: (symex_cbn; symex_auto; run_post).
  6: (symex_cbn; symex_auto; run_post).
  5: (symex_cbn; symex_auto; run_post).
  4: (symex_cbn; symex_auto; run_post).
  3: (symex_cbn; symex_auto; run_post).
  2: (symex_cbn; symex_auto; run_post).
  1: (symex_cbn; symex_auto; run_post).
  exists R. split; [rewrite ?zw_u in Hms; exact Hms|].
  split; [let A := fresh "A" in symex_reg HR (1%bv : reg) as A; first [exact A | rewrite A; apply zw_u]|].
  split; [bt_reg1 HR Hfr|].
  split; [unfold RST; repeat split;
          (let A := fresh "A" in lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as A; first [exact A | rewrite A; apply zw_u] end)
         | bt_fr_weak Hfr].
Qed.


 





Lemma wbytes_same : forall segs (bs : list byte) (m0 m : word -> option byte) (addr : word),
  bv_unsigned addr + Z.of_nat (length bs) <= 2 ^ 64 ->
  (forall x : word, bv_unsigned addr <= bv_unsigned x < bv_unsigned addr + Z.of_nat (length bs) -> m0 x <> None) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn segs m0 addr (length bs) = Some bs ->
  (forall x : word, m x = m0 x) ->
  forall x : word, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m addr bs x = m0 x.
Proof using .
  intros segs bs m0. induction bs as [|b rest IH]; intros m addr Hnw Hmap Hrd Hext x.
  { cbn [wbytes]. apply Hext. }
  pose proof (u64_range addr) as Ua.
  cbn [length] in Hnw, Hmap, Hrd. cbn [rdn] in Hrd. cbn [wbytes].
  destruct (m0 addr) as [b'|] eqn:Em.
  2:{ exfalso. apply (Hmap addr); [lia | exact Em]. }
  rewrite ?Em in Hrd. cbv beta iota in Hrd.
  lazymatch type of Hrd with
  | context [rdn segs m0 ?a1 (length rest)] =>
      destruct (rdn segs m0 a1 (length rest)) as [rest'|] eqn:Er; rewrite ?Er in Hrd; cbv beta iota in Hrd;
      [| discriminate Hrd]
  end.
  assert (Eb : b' = b) by congruence. assert (Erest : rest' = rest) by congruence. subst b' rest'.
  lazymatch goal with
  | |- wbytes _ ?a1 rest x = _ =>
      pose proof (u64_range a1) as Ua1;
      assert (Hu1 : rest <> [] -> bv_unsigned a1 = bv_unsigned addr + 1)
        by (intros Hne; apply u_add1; destruct rest as [|c rest2];
            [exfalso; apply Hne; reflexivity | cbn [length] in Hnw; lia])
  end.
  apply IH.
  - destruct rest as [|c rest2]; [cbn [length]; lia|].
    pose proof (Hu1 ltac:(discriminate)) as Hu2. cbn [length] in Hnw |- *. lia.
  - intros y Hy. apply Hmap. destruct rest as [|c rest2]; [cbn [length] in Hy; lia|].
    pose proof (Hu1 ltac:(discriminate)) as Hu2. cbn [length] in Hy |- *. lia.
  - exact Er.
  - intros a. cbv beta. destruct (bv_eqb a addr) eqn:Ea; [| apply Hext].
    unfold bv_eqb in Ea. apply Z.eqb_eq in Ea.
    assert (Ea' : a = addr) by (apply bv_eq; exact Ea). subst a. symmetry. exact Em.
Qed.



Definition tVB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2); (34%nat, 2 ^ 32); (35%nat, 2 ^ 64); (36%nat, 2 ^ 63);
   (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64);
   (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64);
   (49%nat, 2 ^ 64); (50%nat, 2 ^ 63); (51%nat, 2 ^ 63); (52%nat, 65536); (53%nat, 17)].
 
Definition EPR :=
  [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 38); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 39); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 40); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 41); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 42);
   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 43); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 44); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 45); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 46); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 47); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 48);
   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 49)].

Local Ltac runt fuel dirs rds pv rv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in TfA_16.KPW in
  let vbv := eval vm_compute in tVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs eC fuel dirs rdv pinsv vbv NoRegions pv rv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.tfF X) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
 
Local Ltac runt_open fuel dirs rds pv rv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in TfA_16.KPW in
  let vbv := eval vm_compute in tVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_open s6a_segs eC fuel dirs rdv pinsv vbv NoRegions pv rv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.tfF X) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
 
Local Ltac rod_t3 HRC MS MP MF :=
  apply (trees_rod_clearA_wr _ _ HRC);
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
              rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
              first [apply MS; lia | apply MP; lia | apply MF; lia]
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.


Local Ltac ag_t3 Cs MF :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold TfA_1w.G2; cbn [app];
              first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia
                    | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  let y := fresh "y" in let z := fresh "z" in let Hz := fresh "Hz" in
  intros y _;
  lazymatch goal with
  | |- wbytes ?mm _ _ _ = _ =>
      apply (wbytes_same s6a_segs _ mm mm);
      [ rewrite length_Z_to_le_bytes; rewrite u_zw_small by lia; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia
      | intros z Hz; rewrite length_Z_to_le_bytes in Hz; rewrite u_zw_small in Hz by lia;
        cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hz; apply MF; lia
      | rewrite length_Z_to_le_bytes; exact Cs
      | intros z; reflexivity ]
  end.



Local Ltac wt_fin HF0 HB HRC MS MP MF Cs :=
  lazymatch goal with
  | HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      br_fwdW HB M;
      lazymatch goal with
      | H1 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [rewrite ?zw_u in Hms; exact Hms|];
          split; [ apply (TfA_1w.fiw_step F mem0 mem S p PBL sp L LB _ _ _ _ _ HF0);
                   [ eapply BR_eqst; [exact H1|] | rod_t3 HRC MS MP MF | ag_t3 Cs MF | gr_t ] |];
          [ | split; [let A := fresh "A" in symex_reg HR (1%bv : reg) as A; first [exact A | rewrite A; apply zw_u]|];
              split; [bt_reg1 HR Hfr|];
              split; [unfold RST; repeat split;
                      (let A := fresh "A" in
                       lazymatch goal with |- getr _ ?r = _ =>
                         symex_reg HR r as A; first [exact A | rewrite A; apply zw_u] end)
                     | bt_fr_weak Hfr] ]
      end
  end.
 
Local Ltac wt_fin_a HB :=
  lazymatch goal with
  | HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      br_fwdW HB M
  end.
Local Ltac wt_fin_b HF0 HRC MS MP MF Cs :=
  lazymatch goal with
  | HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      lazymatch goal with
      | H1 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [rewrite ?zw_u in Hms; exact Hms|];
          split; [ apply (TfA_1w.fiw_step F mem0 mem S p PBL sp L LB _ _ _ _ _ HF0);
                   [ eapply BR_eqst; [exact H1|] | rod_t3 HRC MS MP MF | ag_t3 Cs MF | gr_t ] |];
          [ | split; [let A := fresh "A" in symex_reg HR (1%bv : reg) as A; first [exact A | rewrite A; apply zw_u]|];
              split; [bt_reg1 HR Hfr|];
              split; [unfold RST; repeat split;
                      (let A := fresh "A" in
                       lazymatch goal with |- getr _ ?r = _ =>
                         symex_reg HR r as A; first [exact A | rewrite A; apply zw_u] end)
                     | bt_fr_weak Hfr] ]
      end
  end.
 
Local Ltac wt_b1 :=
  lazymatch goal with
  | HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      exists R, M; split; [rewrite ?zw_u in Hms; exact Hms|]; split
  end.
Local Ltac wt_b2 HF0 := apply (TfA_1w.fiw_step F mem0 mem S p PBL sp L LB _ _ _ _ _ HF0).
Local Ltac wt_b3 :=
  lazymatch goal with
  | HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      lazymatch goal with H1 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ => eapply BR_eqst; [exact H1|] end
  end.
Local Ltac wt_regs :=
  lazymatch goal with
  | HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      split; [let A := fresh "A" in symex_reg HR (1%bv : reg) as A; first [exact A | rewrite A; apply zw_u]|];
      split; [bt_reg1 HR Hfr|];
      split; [unfold RST; repeat split;
              (let A := fresh "A" in
               lazymatch goal with |- getr _ ?r = _ =>
                 symex_reg HR r as A; first [exact A | rewrite A; apply zw_u] end)
             | bt_fr_weak Hfr]
  end.

Lemma wdA : forall regs (regs0 : bvmap 5 word) m1 m X,
  FI m1 m X -> SAVt m regs0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 1 = ra -> KRW regs -> 0 <= bufp < 2 ^ 64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.SendModel.BINV PBL X ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Trees.bi_windup X) <= PBL ->
  exists R m',
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f__tr_flush_block + 0x6c4)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ra m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ FIW m1 m m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Trees.bi_windup X)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 1 = ra /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sp /\ RST R regs0
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [1; 2; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25;
                                  26; 27; 28; 29; 30; 31]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HLb Hcf.
  intros regs regs0 m1 m X HF HSV P1 HK Hbufp HBI Hroom.
  destruct (Z_lt_le_dec 8 (ds_bi_valid X)) as [V1|V1].
  {  
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_17h.wdA_v8; eassumption. }
  destruct (Z_lt_le_dec 0 (ds_bi_valid X)) as [V2|V2].
  {  
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_17h2.wdA_v1; eassumption. }
  pose proof HF as HF0. open_fi HF.
  destruct HK as (K8 & K9 & K2).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen. pose proof (tfa_ret HH) as Hret.
  pose proof (tfa_rF HH) as HRF. unfold TFB_FRAME6a, BT_FRAME6a in HRF.
   
  pose proof Hcf as (Hk & HsubF & Hmapf & HdS & HdP).
  unfold mapped, TFB_FRAME6a, BT_FRAME6a, dsl_SIZE in Hk, HsubF, Hmapf, HdS, HdP.
  destruct HSV as (Cs1 & Cs8 & Cs9 & Cs18 & Cs19 & Cs20 & Cs21 & Cs22 & Cs23 & Cs24 & Cs25 & Cs26 & Cs27).
  rewrite P1 in Cs1. pose proof Cs1 as Cra.
  unfold cell in Cs1, Cs8, Cs9, Cs18, Cs19, Cs20, Cs21, Cs22, Cs23, Cs24, Cs25, Cs26, Cs27.
  pose proof (u64_range ra) as U1. pose proof (u64_range (getr regs0 8)) as U8.
  pose proof (u64_range (getr regs0 9)) as U9. pose proof (u64_range (getr regs0 18)) as U18.
  pose proof (u64_range (getr regs0 19)) as U19. pose proof (u64_range (getr regs0 20)) as U20.
  pose proof (u64_range (getr regs0 21)) as U21. pose proof (u64_range (getr regs0 22)) as U22.
  pose proof (u64_range (getr regs0 23)) as U23. pose proof (u64_range (getr regs0 24)) as U24.
  pose proof (u64_range (getr regs0 25)) as U25. pose proof (u64_range (getr regs0 26)) as U26.
  pose proof (u64_range (getr regs0 27)) as U27.
  pose proof HBI as (Hbv & Hbb & Hpend).
  pose proof (dsl_pending _ _ _ _ _ _ _ _ Hsc) as C40. pose proof (dsl_pending_buf _ _ _ _ _ _ _ _ Hsc) as C16.
  pose proof (dsl_bi_buf _ _ _ _ _ _ _ _ Hsc) as C5936. pose proof (dsl_bi_valid _ _ _ _ _ _ _ _ Hsc) as C5940.
  pose proof (TrSmall6a.cell2_hi_a _ _ _ _ C5936 ltac:(lia) ltac:(lia) ltac:(lia)) as Rhi.
  replace (S + 5936 + 1) with (S + 5937) in Rhi by lia.
  assert (Hhi : 0 <= ds_bi_buf X / 256 < 256) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  pose proof (TfA_1.fi_shzP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH _ _ _ HF0) as HSZP.
  pose proof (tfa_amP HH) as HAP. pose proof HAP as HAPu. unfold amem_rng, SHB, HIGHMEM_LO in HAPu.
  pose proof (tfa_rP HH) as HRP. pose proof (tfa_pbl HH) as HPBL.
  assert (HRPd : rng RNG (p_pending_buf p / 2 ^ 3 + 2147450880)
                   ((p_pending_buf p + PBL - 1) / 2 ^ 3 - p_pending_buf p / 2 ^ 3 + 1))
    by (apply BtA_1.bt_shz_rng_div; [lia | lia | exact (tfa_rPs HH)]).
   
  assert (HSl : Z.land S 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact HS8).
  pose proof (ubt_pb1 _ _ (tfa_ub HH)) as HPB1.
  destruct (shbase_cells s6a_segs m (TfA_1.fi_sb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH _ _ _ HF0)) as (G1 & G2).
  unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  assert (G1' : rdn s6a_segs m (zw (0 + AddrAUS.a___asan_memcpy_2)) 8
                = Some (Z_to_le_bytes 8 AddrAUS.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs m (zw (0 + AddrAUS.d___asan_shadow_memory_dynamic_address)) 8
                = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  move V1 at bottom.
  move V2 at bottom.
   
  rewrite bi_windup_eq0 by lia.
  runt_open 80%nat [false; false; true; true; false; false; false; false; false]
    (EPR ++ [RVal (ELit AddrAUS.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880);
             RVal (ELit 0); RVal (EVar 53); RVal (ELit 0); RVal (ELit 0)])
    [S; last; len; bufp; SP; bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9);
     bv_unsigned (getr regs0 18); bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20);
     bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22); bv_unsigned (getr regs0 23);
     bv_unsigned (getr regs0 24); bv_unsigned (getr regs0 25); bv_unsigned (getr regs0 26);
     bv_unsigned (getr regs0 27); p_pending_buf p; ds_pending X; ds_bi_buf X; ds_bi_valid X] NoVals X.
  6: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
  32: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  31: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  30: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  29: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  28: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  27: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  26: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  25: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  24: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  23: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  22: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  21: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  20: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  19: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  18: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  17: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  16: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  15: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  14: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  13: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  12: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  11: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  10: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  9: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  8: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  7: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  6: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  5: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sok.
  14: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  13: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  12: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  11: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  10: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  9: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  8: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  7: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  6: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  5: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  4: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_fb.
  9: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  8: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  7: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  6: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  5: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  4: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
  3: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_vb; run_post).
  2: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_pins; run_post).
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
  36: (symex_cbn; symex_auto; run_post).
  35: (symex_cbn; symex_auto; run_post).
  34: (symex_cbn; symex_auto; run_post).
  33: (symex_cbn; symex_auto; run_post).
  32: (symex_cbn; symex_auto; run_post).
  31: (symex_cbn; symex_auto; run_post).
  30: (symex_cbn; symex_auto; run_post).
  29: (symex_cbn; symex_auto; run_post).
  28: (symex_cbn; symex_auto; run_post).
  27: (symex_cbn; symex_auto; run_post).
  26: (symex_cbn; symex_auto; run_post).
  25: (symex_cbn; symex_auto; run_post).
  24: (symex_cbn; symex_auto; run_post).
  23: (symex_cbn; symex_auto; run_post).
  22: (symex_cbn; symex_auto; run_post).
  21: (symex_cbn; symex_auto; run_post).
  20: (symex_cbn; symex_auto; run_post).
  19: (symex_cbn; symex_auto; run_post).
  18: (symex_cbn; symex_auto; run_post).
  17: (symex_cbn; symex_auto; run_post).
  16: (symex_cbn; symex_auto; run_post).
  15: (symex_cbn; symex_auto; run_post).
  14: (symex_cbn; symex_auto; run_post).
  13: (symex_cbn; symex_auto; run_post).
  12: (symex_cbn; symex_auto; run_post).
  11: (symex_cbn; symex_auto; run_post).
  10: (symex_cbn; symex_auto; run_post).
  9: (symex_cbn; symex_auto; run_post).
  8: (symex_cbn; symex_auto; run_post).
  7: (symex_cbn; symex_auto; run_post).
  6: (symex_cbn; symex_auto; run_post).
  5: (symex_cbn; symex_auto; run_post).
  4: (symex_cbn; symex_auto; run_post).
  3: (symex_cbn; symex_auto; run_post).
  2: (symex_cbn; symex_auto; run_post).
  1: (symex_cbn; symex_auto; run_post).
  wt_fin_a HB.
  wt_b1.
  1: wt_b2 HF0.
  1: wt_b3.
  2: rod_t3 HRC MS MP MF.
  2: ag_t3 Cra MF.
  2: gr_t.
  2: wt_regs. st_eq; reflexivity.
Qed.

End Walk.
End FXG.
