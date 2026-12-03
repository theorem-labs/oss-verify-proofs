(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require DeflBlkApi6_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflBlkApiF6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_YE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TreesApiF6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require LmatchApi6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DSlA6a_4E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DSlA6a_5E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DSlA6a_8E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DSlA6a_22E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DSlA6a_23E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DSlA6a_26E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DSlA6a_27E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DSlA6a_28E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DSlA6a_29E.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require DeflSlow6_3_free DeflSlow6_5_free DeflSlow6_6_free DeflSlow6_7_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TreesRodA6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require DeflSlow6_5b_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TreesApiF6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel TreesTab.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DS6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DKBase6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesRod6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesApi6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TrApi6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflBlkApi6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflBlkApi6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZsPtrsZin0S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKit6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import CalleeFk6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKitA6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TrSmallApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKitF6aE.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac dsl_cells_rd :=
  lazymatch goal with
  | |- exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell sg m a n _ |- _ =>
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell_read_at sg m a n _ v H); rewrite ?Z.mod_small by cells_range_auto;
          first [ lia | reflexivity | cbn [Z.of_nat Z.mul Pos.mul Pos.of_succ_nat]; reflexivity ]
      | H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells sg m ?P 1 1%nat ?len ?f |- _ =>
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.bytes_read_at sg m P len f (a - P) a v H);
            [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
      | H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells sg m ?P 2 2%nat ?len ?f |- _ =>
          first
            [ lazymatch a with
              | ?Q + ?i * 2 ^ 1 =>
                  constr_eq Q P;
                  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | change (2 ^ 1) with 2; lia | first [reflexivity | f_equal; lia] ]
              | ?Q + ?i * 2 =>
                  constr_eq Q P;
                  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              end
            | eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.u16_read_at sg m P len f ((a - P) / 2) a v H);
                [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ] ]
      end
  end.
Local Ltac symex_read_hook ::= first [ sh_rd | dsl_cells_rd ].
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DSlA6a_1E.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvFw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflSlow6u_9.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflCallFwF6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DSlA6a_2E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DSlA6a_3E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DSlA6a_18E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DSlA6a_30E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FillWin6aAE.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Local Ltac unfold_frame6 :=
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.DSLOW_FRAME6a,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.DSLOW_FR6a,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6aE.TFB_FRAME6a,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6aE.BT_FRAME6a in *.
Section Walk.
Local Set Default Proof Using "All".
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.ds_ptrs) (zp : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zs_ptrs) (ds : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint).
Local Abbreviation W := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p).
Local Abbreviation PV := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p).
Local Abbreviation HD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_head p).
Local Abbreviation PB := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p).
Local Abbreviation strm := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_strm p).
Local Abbreviation ws := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_size ds).
Local Abbreviation hs := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_hash_size ds).
Local Abbreviation PBL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_lit_bufsize ds * 4).
Local Abbreviation SP := (sp - 368).
Local Abbreviation K := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.DSLOW_FRAME6a.
Local Abbreviation FR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.DSLOW_FR6a.
Hypothesis HA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitA6aE.DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitF6aE.DKF RNG K S sp p zp ds.
Let HIS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) (shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitF6aE.dkf_imgsh _ _ _ _ _ _ _ HF.
Let HH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DKH ROM mem S p zp ds flush ra sp K FR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitA6aE.dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitA6aE.AF6a S p zp ds sp K FR).
Let HL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflBlkApi6a.ZRH6a K mem S sp p (ZsPtrsZin0S.zin0 zp) ds := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflBlkApi6aE.ZRH6aE_L _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Let HI0 : arr_len (cs_input (ds_strm ds)) = 0 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflBlkApi6aE.ZRH6aE_I0 _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Let HWF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.DWF ds := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Lemma FRf : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (sp - 5104) 5104.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRs : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 5968.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRw : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG W (2 * ws).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & H & _). exact H. Qed.
Lemma FRv : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG PV (2 * ws).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRh : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG HD (2 * hs).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRp : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG PB PBL.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRz : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG strm 112.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRwd : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (W / 2 ^ 3 + 2147450880) ((W + 2 * ws - 1) / 2 ^ 3 - W / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & HW & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  exact (wsr_divK RNG W (2 * ws) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRvd : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (PV / 2 ^ 3 + 2147450880) ((PV + 2 * ws - 1) / 2 ^ 3 - PV / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & HPV & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  exact (wsr_divK RNG PV (2 * ws) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRhd : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (HD / 2 ^ 3 + 2147450880) ((HD + 2 * hs - 1) / 2 ^ 3 - HD / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & HHD & _).
  pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
  exact (wsr_divK RNG HD (2 * hs) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
Local Ltac div_lia0 :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
Local Ltac acc_by H :=
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | first [lia | rewrite ?Z.mod_small by lia; lia]].
Local Ltac acc_div H := eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | div_lia0].
Local Ltac hisN :=
  let a := eval vm_compute in (shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) in
  let b := eval vm_compute in (shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) in
  constr:(HIS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG a b).
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p] => acc_div FRpd
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p] => acc_div FRwd
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p] => acc_div FRvd
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_head p] => acc_div FRhd
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_strm p] => acc_div FRzd
      | context [S] => acc_div FRsd
      | _ => let F := hisN in acc_div F
      end
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p] => acc_by FRp
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p] => acc_by FRw
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p] => acc_by FRv
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_head p] => acc_by FRh
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_strm p] => acc_by FRz
      | context [S] => acc_by FRs
      | _ => acc_by FRi
      end
  end.
Lemma AF_wbytes_topS : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw b) bs).
Proof.
  intros m b bs HAF Hb0 Hb1. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    rewrite ?ZRF_zin0_6a. unfold ZRF. cbn [in_franges]. left. lia.
Qed.
Local Ltac sh_close :=
  lazymatch goal with
  | |- ?a / 2 ^ 3 + 2147450881 <= ?lo \/ ?hi <= ?a / 2 ^ 3 + 2147450880 =>
      match goal with
      | H1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng ?L _ |- _ =>
          match a with context [L] =>
          match goal with
          | H2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng ?L2 _ |- _ =>
              match lo with context [L2] =>
                eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.sh_apartS a lo hi _ _ _ _ H1);
                  [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zsl_SIZE; lia | exact H2 | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zsl_SIZE; lia
                  | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zsl_SIZE; lia]
              end
          end end
      end
  end.
Local Ltac side_closer :=
  try solve [ assumption
            | sh_close
            | first [ lia
                    | repeat (rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap_small 32) by lia); repeat (rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?rs ?r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw _ |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?rs ?r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?rs ?r = ?w |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | symexF_acc
            | lazymatch goal with |- context [_ / _] => div_lia0 end ].
Definition dslVBA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6)].
Local Ltac run_genF pins fuel dirs rds vbx pvx F1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dslVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom] =>
    symexF s6a_segs dslCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_gen pins fuel dirs rds vbx pvx := run_genF pins fuel dirs rds vbx pvx F0.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].
Lemma cell_write_same_eqS : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.land7_4S by lia; reflexivity
        | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.mod8_offS by assumption; reflexivity
        | repeat (rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | apply bv_eq; vm_compute; reflexivity ].
Lemma cell_wo_offS : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 368) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 368)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 368 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (B + c1)) bs) (B + c2) w2 v.
Proof.
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.
Lemma cell_wo_off0S : forall M (B c2 : Z) (w2 : nat) bs v,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 368) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 368)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 368 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offS; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.
Local Ltac frame_cells :=
  repeat (first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BuildTreeLib.cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqS; [reflexivity | val_eq | lia | cbn; lia]
                | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BuildTreeLib.cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqS; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 368, HB1 : sp - 368 + 368 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offS; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0S; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.
Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.apart, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflBlkApi6_free.zr_regions in H; cbn [nth fst snd ZsPtrsZin0S.zin0 ZSLayout.zp_in ZSLayout.zp_out] in H; rewrite ?ZsPtrsZin0S.zin0_out in H;
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zsl_SIZE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.DSLOW_FRAME6a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.DSLOW_FR6a,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6aE.TFB_FRAME6a,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6aE.BT_FRAME6a in H.
Lemma wbytes_localS : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m a bs x = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m' a bs x.
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.
Lemma DI_st_topS : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) bs) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) bs) X.
Proof.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  unfold_frame6.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DSLOW_FR6a; lia | lia]|].
  split; [| exact HS3]. unfold RZ.
  split; [apartF 0%nat 2%nat A; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 0%nat 3%nat A; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 0%nat 4%nat A; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 0%nat 6%nat A; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apply zsl_input_nil_6a; rewrite Ein; first [exact HI0 | exact HIN]|].
  split; [apartF 0%nat 7%nat A; unfold zsl_outA6a in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  unfold RZmisc.
  split; [apply (trees_rod_clear_wr R6a _ _ HRC); (apply wr_ok_wbytes; [apply wr_ok_refl | intros x Hx; apply MF; lia | lia | lia])|].
  split.
  { refine (rom_agree6a ROM [(a, Z.of_nat (length bs))] m _ HRL HRD _ _).
    - apply agree_out_wbytes; try lia; [apply agree_out_refl | apply sub_franges_here; lia].
    - intros x Hx. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x). rewrite ?ZRF_zin0_6a. unfold ZRF. cbn [in_franges]. lia. }
  split; [intros x Hx; apply wbytes_localS; exact (HAG x Hx)|]. split; [apply mapped_wbytes; exact MF|].
  intros x Hx. apply wbytes_grows. exact (HGR x Hx).
Qed.
Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes ?M1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitA6aE.AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.DSLOW_FR6a; lia)
                        ltac:(rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.DSLOW_FR6a; lia)
                        ltac:(rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.
Local Ltac frame_agree :=
  repeat (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out_wbytes;
          [ | lia | rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn; lia
          | let x := fresh "x" in let Hx := fresh "Hx" in
            intros x Hx; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges]; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes in Hx; cbn in Hx; lia ]);
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out_refl.
Local Ltac open_m HDI HAF HSPL :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsLib.BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE in MS, MP;
  let Zs := fresh "Zs" in let HC := fresh "HC" in let MF := fresh "MF" in let HGRm := fresh "HGRm" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & _ & _ & MF & HGRm) & HC); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped in MF;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitA6aE.dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in *; unfold_frame6;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitA6aE.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowE1.shbase_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB in G1, G2;
  pose proof HSPL as (L64 & L256 & L248 & L240 & L224 & L232 & L184 & L128 & L168 & L72 & L48 & L16 & L56 & L24
                      & L200 & L8 & L0 & L208 & L88 & L96 & L32 & L40 & L80 & L176 & L120 & L112 & L136 & L104);
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell in L64, L256, L248, L240, L224, L232, L184, L128, L168, L72, L48, L16, L56, L24, L200, L8, L0, L208,
    L88, L96, L32, L40, L80, L176, L120, L112, L136, L104;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TrApi6a.ubt_S8 _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.UBT_d _ _ _ _ _ _ _ _ _ _ _ HH)) as US8;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.wf_wsz _ HWF) as Wws; pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.wf_lbs _ HWF) as Wlbs;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.wf_ao _ HWF) as Wao;
  let A01 := fresh "A01" in apartF 0%nat 1%nat A01.
Local Ltac spill_rd :=
  lazymatch goal with
  | |- exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn sg m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) n = Some (Z_to_le_bytes n _) |- _ =>
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.symex_read_le; [exact H |];
          rewrite Z.mod_small; [reflexivity |];
          repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end;
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
      end
  end.
Local Abbreviation FRMSL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.FRMSL sp).
Local Abbreviation SPLL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.SPLL S flush sp).
Local Abbreviation HREGSL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.HREGSL S sp).
Local Abbreviation IREGSL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.IREGSL S sp).
Local Abbreviation FRETL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.FRETL S sp).
Local Abbreviation FREGSL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.FREGSL S sp).
Local Abbreviation LREGSL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.LREGSL S sp).
Local Abbreviation LSPL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.LSPL S sp).
Local Abbreviation DREGSL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.DREGSL S sp).
Local Abbreviation CRETL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.CRETL S sp).
Local Abbreviation ILREGSL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.ILREGSL S sp).
Local Abbreviation fp_towerL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.fp_towerL S p zp).
Local Abbreviation FNREGSL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.FNREGSL S sp).
Local Ltac the_DI := match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitA6aE.AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Abbreviation LTREGSL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.LTREGSL S sp).
Local Abbreviation FLREGSL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.FLREGSL S sp).
Local Abbreviation MAREGSL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.MAREGSL S sp).
Local Abbreviation FBREGSL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.FBREGSL S sp).
Local Abbreviation FFREGSL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.FFREGSL S sp).
Local Ltac region_sep :=
  lazymatch goal with
  | |- _ \/ _ =>
      change (2 ^ 1) with 2 in *;
      first [ let A := fresh "Ap" in apartF 1%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 3%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 2%nat A; lia
            | let A := fresh "Ap" in apartF 3%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 3%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 2%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 6%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 6%nat A; lia
            | let A := fresh "Ap" in apartF 5%nat 6%nat A; lia
            | change (2 ^ 2) with 4 in *; lia ]
  end.
Local Ltac bcond_close :=
  rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap32_small by lia;
  repeat first [ rewrite (Z.mod_small _ (2 ^ 64)) by lia | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.mod64_negS by lia ];
  lia.
Local Ltac keep_frame HFRM HSPL :=
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.FRMSL in F;
  destruct F as (F360 & F352 & F344 & F336 & F328 & F320 & F312 & F304 & F296 & F288 & F280 & F272 & F264);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.SPLL in K;
  destruct K as (K64 & K256 & K248 & K240 & K224 & K232 & K184 & K128 & K168 & K72 & K48 & K16 & K56 & K24
                 & K200 & K8 & K0 & K208 & K88 & K96 & K32 & K40 & K80 & K176 & K120 & K112 & K136 & K104).
Ltac mod_norm :=
  rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsModel.wrap8_mod', ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsModel.wrap16_mod', ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.wrap32_mod; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.pb, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.mm16_8 | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.mm32_16 | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.mm32_8 | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.mm16_16 | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.mm8_8 | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.addm16
               | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.addm8 | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.sxaddm16 | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.sxaddm8 ].
Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].
Local Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes ?M1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI _ _ _ _ _ _ _ _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI_st_prev_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI_st_prev_match ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI_st_match_available ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.toff]; lia) ltac:(cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.tsize]; lia) ltac:(mod_side)) as H2 end
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.DSLOW_FR6a; lia)
                            ltac:(rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Local Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.
Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state ?a ?a => reflexivity
  | |- @eq OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_tree_fc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.tree_fc]; dsred; st_peel extra.
Local Ltac eq_DI := lazymatch goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI_eqst; [exact H|] end.
Local Ltac gdo_sub := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.GDo; repeat first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.sub_franges_here; cbn; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zsl_SIZE in *; lia
                                              | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.sub_franges_later ].
Local Ltac af_fwd_rec HAF M :=
  lazymatch M with
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes ?M1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?a) ?bs =>
      af_fwd_rec HAF M1;
      lazymatch goal with H1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitA6aE.AF6a _ _ _ _ _ _ _ M1 |- _ =>
        let H2 := fresh "HAF" in
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.DSLOW_FR6a; lia)
                              ltac:(rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2
              | pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitA6aE.AF_wbytes ROM mem S p zp ds flush ra sp K FR HA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm ds) M1 a bs H1 ltac:(lia)
                              ltac:(rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn; lia)
                              ltac:(rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; gdo_sub) ltac:(lia)) as H2 ];
        clear H1
      end
  | _ => let H := fresh "HAF" in pose proof HAF as H
  end.
Local Ltac st_fin HDI HAF EXTRA REGS :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 368) by lia; assert (HB1 : sp - 368 + 368 <= 2 ^ 64) by lia;
  lazymatch goal with HR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.regs_ok _ _ _, Hfr : forall r : reg, _, Hms : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, mb, M; split; [exact Hms|];
      split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.FRMSL; repeat split; frame_cells|];
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_1E.SPLL; repeat split; frame_cells|];
      EXTRA; REGS HR Hfr
    end
  end.
Lemma img_SL : S + 5968 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DKBase6a.IMG6A_LO \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DKBase6a.IMG6A_HI <= S.
Proof.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _).
  apply img_apartL; [| lia]. intros x Hx Hi.
  exact (zrh_img _ _ _ _ _ _ _ HL x ltac:(rewrite ?ZRF_zin0_6a; unfold ZRF; cbn [in_franges]; right; left; unfold ds6_SIZE; lia) Hi).
Qed.
Lemma img_PBL : PB + PBL <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DKBase6a.IMG6A_LO \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DKBase6a.IMG6A_HI <= PB.
Proof.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HPB & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  apply img_apartL; [| lia]. intros x Hx Hi.
  exact (zrh_img _ _ _ _ _ _ _ HL x
           ltac:(rewrite ?ZRF_zin0_6a; unfold ZRF; cbn [in_franges]; right; right; right; right; right; left; lia) Hi).
Qed.
Local Ltac img_sep :=
  lazymatch goal with
  | |- _ \/ _ =>
      pose proof img_SL as IS; pose proof img_PBL as IP;
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitA6aE.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & AS5 & _);
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DKBase6a.IMG6A_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DKBase6a.IMG6A_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DS6.ds6_SIZE in IS, IP, AS1, AS5;
      change (2 ^ 3) with 8 in *; change (2 ^ 2) with 4 in *; Z.div_mod_to_equations; lia
  end.
Local Ltac got_rd :=
  lazymatch goal with |- exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?a) 8 = Some bs /\ bytes_le_to_Z bs = ?v =>
    match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell sg m ?a0 8 _ |- _ =>
      replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a0) by (f_equal; lia);
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell_read_at sg m a0 8 _ v H); rewrite Z.mod_small by (cbn; lia); reflexivity
    end
  end.
Local Ltac tab_rd C i :=
  lazymatch goal with |- exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?a) 1 = Some bs /\ bytes_le_to_Z bs = ?v =>
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.bytes_read_at sg m _ _ _ i a v C);
      [ lia | first [ pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreesTab.length_code_bound i); lia | pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreesTab.dist_code_bound i); lia ]
      | lia | first [ reflexivity | assumption | symmetry; assumption ] ]
  end.
Local Ltac tr_rd CF :=
  lazymatch goal with |- exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = ?v =>
    lazymatch type of CF with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell _ _ ?a0 _ _ =>
      replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a0) by (f_equal; change (2 ^ 2) with 4 in *; lia);
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell_read_at sg m a0 2 _ v CF); rewrite Z.mod_small by (change (8 * Z.of_nat 2) with 16; lia);
      reflexivity
    end
  end.
Local Ltac side_only tac := lazymatch goal with _ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.regs_ok _ _ _ |- _ => idtac | |- _ => tac end.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
Variable AHEAPa : ABase.alayout -> footprint -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate ->
                  list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate) (LB : list ABase.ablock)
          (CI : list (Z * Z)).
Hypothesis HFRAME : FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis HATOP : RunConst.ATOP + 4096 + K <= sp.
Hypothesis HLIVE : DeflBlkApiF6aE.lz_live LB S p zp ds.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
Hypothesis HFB : DSlA6a_23E.FBDI ROM mem S p zp ds flush ra sp RNG AHEAPa L st LB FBSAFE.
Hypothesis HLM : DSlA6a_29E.LMDI ROM mem S p zp ds flush ra sp RNG AHEAPa L st LB.
Hypothesis AMEMSET : asan_memset_run6aFk.
Local Notation olenX X := (Z.of_nat (length (cs_out_rev (ds_strm X)))).
Local Abbreviation LINV := (DSlA6a_22E.LINV ROM mem S p zp ds flush ra sp RNG AHEAPa L st LB).
Local Abbreviation KEEP := DSlA6a_22E.KEEP.
Local Abbreviation EXITSL := (DSlA6a_26E.EXITSL ROM mem S p zp ds flush ra sp RNG AHEAPa L st LB).
Local Abbreviation linv_step1 := (DSlA6a_22E.linv_step1 ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                    HFRAME HATOP HLIVE).
Local Abbreviation FKEEP_all := (DSlA6a_22E.FKEEP_all ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                   HFRAME HATOP HLIVE).
Local Abbreviation KEEP_via := (DSlA6a_22E.KEEP_via ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                  HFRAME HATOP HLIVE).
Local Abbreviation di_step_agree := (DSlA6a_22E.di_step_agree ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                       HFRAME HATOP HLIVE).
Local Abbreviation SRL_mono := (DSlA6a_22E.SRL_mono ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                  HFRAME HATOP HLIVE).
Local Abbreviation SRL_frame := (DSlA6a_22E.SRL_frame ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                   HFRAME HATOP HLIVE).
Local Abbreviation heap_stepL := (DSlA6a_22E.heap_stepL ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                    HFRAME HATOP HLIVE).
Local Abbreviation tabfl_agreeL := (DSlA6a_22E.tabfl_agreeL ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                      HFRAME HATOP HLIVE).
Local Abbreviation fkk_stepL := (DSlA6a_22E.fkk_stepL ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                   HFRAME HATOP HLIVE).
Local Abbreviation EXITSL_pre := (@DSlA6a_26E.EXITSL_pre _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                   LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE).
Local Abbreviation from_insL := (@DSlA6a_30E.from_insL _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                  LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE HFB HLM).
Local Abbreviation from_noinsL := (@DSlA6a_30E.from_noinsL _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                    LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE HFB HLM).
Local Abbreviation strip_ok := (DeflSlow6_M_free.strip_ok FBSAFE ws hs).
Local Abbreviation sloop_ok := (DeflSlow6_M_free.sloop_ok FBSAFE ws hs).
Lemma linv_stepS : forall mem0 m1 m X regs0 m1' M X',
  LINV mem0 m1 m X regs0 ->
  DeflKit6aE.DI ROM mem0 S p zp ds sp K FR m1' M X' -> AF M -> agree_out [(sp - 368, 368)] m1 m1' ->
  SPLL M -> FRMSL M regs0 -> olenX X <= olenX X' ->
  LINV mem0 m1' M X' regs0.
Proof.
  intros mem0 m1 m X regs0 m1' M X' (HA0 & Hfa & Hfg & HDI & HAF & HSPL & HFRM & HSR & HHP & HTB & HFKK) HDI' HAF'
         Hag HS' HF' Hl.
  pose proof HDI' as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR') & HC') & _).
  pose proof HC' as (_ & _ & _ & _ & Eout & Hao & _).
  pose proof (di_step_agree mem0 m1 m X m1' M X' HDI HDI' Hag Hl) as HAG.
  split; [exact HA0|]. split; [exact Hfa|]. split; [exact Hfg|]. split; [exact HDI'|]. split; [exact HAF'|].
  split; [exact HS'|]. split; [exact HF'|].
  split; [exact (SRL_mono m1' X X' (SRL_frame m1 m1' X HSR Hag) Hl)|].
  split; [apply (heap_stepL mem0 m M (olenX X') HA0 HHP HAG HGR'); lia|].
  split; [apply (tabfl_agreeL m M (olenX X') HTB HAG); lia|].
  exact (fkk_stepL m M (olenX X) (olenX X') HFKK HAG Hl).
Qed.
Local Strategy opaque [fill_window].
Lemma trip_L : forall mem0 m1 m X regs0 regs,
  LINV mem0 m1 m X regs0 -> KEEP regs0 regs -> getr regs0 4 = zw RTlsA.RATP_A -> HREGSL regs ->
  strip_ok X flush -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflSlow6u_9.strip_oku X ->
  EXITSL regs0 regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflate_slow + 0x16c)) : word) m (DeflSlow6_M_free.st_sbody X flush).
Proof.
  intros mem0 m1 m X regs0 regs HL0 HK HTP HRG (Hlk0 & Hfw & Hlk1 & HSH) HBSI.
  pose proof HL0 as (HA0 & _ & _ & HDI & HAF & HSPL & HFRM & _ & _ & _).
  unfold DeflSlow6_M_free.st_sbody.
  destruct (DSlA6a_2E.head_blkL ROM mem0 S p zp ds flush ra sp RNG HA0 HF regs regs0 m1 m X HDI HAF HFRM HSPL HRG Hlk0)
    as (R1 & M1 & M & Hms1 & HDI1 & HAF1 & Hag1 & HFRM1 & HSPL1 & C248 & HIR & HFR & Hfr1).
  pose proof (linv_stepS mem0 m1 m X regs0 M1 M X HL0 HDI1 HAF1 Hag1 HSPL1 HFRM1 (Z.le_refl _)) as HL1.
  assert (HK1 : KEEP regs0 R1) by (apply (KEEP_via _ _ _ _ HK Hfr1); reflexivity).
  unfold DSlA6a_2E.head_pcL in Hms1.
  destruct (Z.ltb_spec (ds_lookahead X) 262) as [Hlo|Hhi].
  -
    rewrite (DeflSlow6_M_free.st_fill_lo X flush Hlo) in Hlk1, HSH |- *. cbn [fst snd] in Hlk1, HSH |- *.
    destruct (Hfw ltac:(rewrite DeflSlow6_M_free.MIN_LOOKAHEAD_eq; lia)) as [Hfwf Hwrap].
    pose proof (HBSI ltac:(rewrite DeflSlow6_M_free.MIN_LOOKAHEAD_eq; lia)) as HBS.
    destruct (HFR Hlo) as (F10 & F1 & FT1).
    pose proof FT1 as (F2 & _).
    destruct (DeflCallFwF6aE.call_fw6aF ROM mem0 S p zp ds flush ra sp K FR RNG HA0
                ltac:(rewrite ?FillWin6aAE.FW_STK_val; unfold DSLOW_FRAME6a, DSLOW_FR6a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6aE.TFB_FRAME6a,
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6aE.BT_FRAME6a; lia)
                ltac:(unfold DSLOW_FR6a; lia) AMEMCPY AMEMSET HF
                R1 M1 M X ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflate_slow + 0x1c8)) : word) HDI1 HAF1
                ltac:(apply ret_ok_even; reflexivity) HBS Hfwf ltac:(rewrite DeflSlow6_M_free.MIN_LOOKAHEAD_eq; lia)
                Hwrap F1 F2 F10)
      as (R2 & M2 & Hms2 & HDI2 & HAF2 & _ & _ & C2 & K2 & Hfr2).
    pose proof (linv_step1 mem0 M1 M X regs0 M2 _ HL1 HDI2 HAF2 (FKEEP_all _ _ K2)
                  ltac:(rewrite (DeflInvFw.fw_cs_out_rev _ _ (DeflInvFw.fwz_fill_window X)); lia)) as HL2.
    assert (HK2 : KEEP regs0 R2) by (apply (KEEP_via _ _ _ _ HK1 Hfr2); reflexivity).
    assert (FT2 : FRETL R2).
    { pose proof FT1 as (D2 & D8 & D9 & D18 & D25 & D19 & D20 & D21 & D22 & D23 & D24 & D26).
      unfold DSlA6a_1E.FRETL. split; [exact C2|].
      repeat split; lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr2 r eq_refl); assumption end. }
    assert (C2482 : cell s6a_segs M2 (SP + 216) 8 ((S + 140) / 2 ^ 3)).
    { apply K2; [exact C248 | first [unfold DSLOW_FR6a; lia | lia] | cbn; lia]. }
    assert (Hms12 : mstepsF s6a_segs RNG (mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflate_slow + 0x16c)) : word) m s6a_rom)
                      (mkst R2 ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflate_slow + 0x1c8)) : word) M2 s6a_rom)).
    { eapply mstepsF_trans; [exact Hms1 | exact Hms2]. }
    clear Hms1 Hms2.
    revert Hlk1 HSH HL2 C2482. generalize (fill_window X). intros X1 Hlk1 HSH HL2 C2482.
    pose proof HL2 as (_ & _ & _ & HDI2' & HAF2' & HSPL2 & _ & _ & _ & _).
    destruct (DSlA6a_3E.fillr_blkL ROM mem0 S p zp ds flush ra sp RNG HA0 HF R2 M1 M2 X1 HDI2' HAF2' HSPL2 FT2 Hlk1)
      as (R3 & Hms3 & GO3 & NGO3 & Hfr3).
    assert (HK3 : KEEP regs0 R3) by (apply (KEEP_via _ _ _ _ HK2 Hfr3); reflexivity).
    assert (Hms13 : forall pc,
               mstepsF s6a_segs RNG (mkst R2 ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflate_slow + 0x1c8)) : word) M2 s6a_rom)
                 (mkst R3 pc M2 s6a_rom) ->
               mstepsF s6a_segs RNG (mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflate_slow + 0x16c)) : word) m s6a_rom)
                 (mkst R3 pc M2 s6a_rom)).
    { intros pc H. eapply mstepsF_trans; [exact Hms12 | exact H]. }
    unfold DSlA6a_3E.fillr_pcL in Hms3. unfold DeflSlow6_M_free.fill_out.
    destruct ((ds_lookahead X1 <? 262) && (flush =? 0))%bool eqn:Enm.
    +
      cbn [fst snd].
      pose proof (NGO3 ltac:(unfold DSlA6a_3E.fillr_go; rewrite Enm; reflexivity)) as FT3.
      pose proof FT3 as ((G2 & _) & _).
      destruct (DSlA6a_18E.nm_blkL ROM mem0 S p zp ds flush ra sp RNG HA0 HF R3 M2 G2) as (R4 & Hms4 & Z10 & Hfr4).
      exists R4, mem0, M1, M2. split; [exact HL2|]. split; [apply (KEEP_via _ _ _ _ HK3 Hfr4); reflexivity|].
      cbn [snd]. split; [exact Z10|]. split; [rewrite (Hfr4 2%bv eq_refl); exact G2|].
      eapply mstepsF_trans; [apply Hms13; exact Hms3 | exact Hms4].
    + destruct (Z.eqb_spec (ds_lookahead X1) 0) as [Hl0|Hl0].
      *
        cbn [fst snd].
        pose proof (NGO3 ltac:(unfold DSlA6a_3E.fillr_go; rewrite Enm, Hl0; reflexivity)) as FT3.
        exists R3, mem0, M1, M2. split; [exact HL2|]. split; [exact HK3|]. cbn [snd].
        split; [exact (proj1 FT3)|]. split; [exact (proj2 FT3)|]. apply Hms13. exact Hms3.
      * cbn [fst snd].
        assert (HSH' : DeflSlow6_M_free.shash_ok FBSAFE ws X1).
        { apply HSH. unfold DeflSlow6_M_free.fill_out. rewrite Enm.
          replace (ds_lookahead X1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hl0). reflexivity. }
        pose proof (GO3 ltac:(unfold DSlA6a_3E.fillr_go; rewrite Enm;
                              replace (ds_lookahead X1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hl0);
                              reflexivity)) as IR3.
        destruct (Z.ltb_spec (ds_lookahead X1) 3) as [Hl3|Hl3].
        --
           replace (ds_lookahead X1 <=? 2) with true in Hms3 by (symmetry; apply Z.leb_le; lia).
           apply (EXITSL_pre regs0 regs R3 _ _ m M2 _ (Hms13 _ Hms3)).
           exact (from_noinsL mem0 M1 M2 X1 regs0 R3 HL2 HK3 HTP C2482 IR3 ltac:(lia) Hl3 HSH').
        --
           replace (ds_lookahead X1 <=? 2) with false in Hms3 by (symmetry; apply Z.leb_gt; lia).
           apply (EXITSL_pre regs0 regs R3 _ _ m M2 _ (Hms13 _ Hms3)).
           exact (from_insL mem0 M1 M2 X1 regs0 R3 HL2 HK3 HTP C2482 IR3 ltac:(lia) HSH').
  -
    rewrite (DeflSlow6_M_free.st_fill_hi X flush Hhi) in Hlk1, HSH |- *. cbn [fst snd] in Hlk1, HSH |- *.
    apply (EXITSL_pre regs0 regs R1 _ _ m M _ Hms1).
    exact (from_insL mem0 M1 M X regs0 R1 HL1 HK1 HTP C248 (HIR Hhi) ltac:(lia) (HSH eq_refl)).
Qed.
Definition LEXITL (regs0 regs : bvmap 5 word) (pc : word) (m : word -> option byte)
           (r : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state * option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateLz.block_state) : Prop :=
  exists R mem0' m1' M,
    LINV mem0' m1' M (fst r) regs0 /\ KEEP regs0 R
    /\ match snd r with
       | None => FRETL R /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 31 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 168)
                 /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_wrap (fst r) < 2 ^ 31
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflate_slow + 0x1394)) : word) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
       | Some bs => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflBlkApi6_free.bs_code bs) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw SP
                    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflate_slow + 0x17cc)) : word) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
       end.
Lemma loop_runL : forall n mem0 m1 m X regs0 regs,
  LINV mem0 m1 m X regs0 -> KEEP regs0 regs -> getr regs0 4 = zw RTlsA.RATP_A -> HREGSL regs ->
  sloop_ok n X flush -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflSlow6u_9.sloop_oku n X flush ->
  LEXITL regs0 regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflate_slow + 0x16c)) : word) m (deflate_slow_loop n X flush).
Proof.
  induction n as [|n IH]; intros mem0 m1 m X regs0 regs HL0 HK HTP HRG HLO HLU; [destruct HLO|].
  rewrite DeflSlow6_M_free.sloop_ok_S in HLO. destruct HLO as [HTO HLO].
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflSlow6u_9.sloop_oku_S in HLU. destruct HLU as [HTU HLU].
  rewrite DeflSlow6_M_free.sloop_step'.
  destruct (trip_L mem0 m1 m X regs0 regs HL0 HK HTP HRG HTO HTU) as (R1 & mem1 & m11 & M1 & HL1 & HK1 & HX1).
  assert (Hbw : snd (DeflSlow6_M_free.st_sbody X flush) = LBreak ->
                0 <= ds_wrap (fst (DeflSlow6_M_free.st_sbody X flush)) < 2 ^ 31).
  { intros Hb. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflSlow6u_9.sbrk_wrap; [exact HTO | exact Hb]. }
  revert HLO HLU HL1 HX1 Hbw. generalize (fst (DeflSlow6_M_free.st_sbody X flush)). intros X' HLO HLU HL1 HX1 Hbw.
  destruct (snd (DeflSlow6_M_free.st_sbody X flush)) as [| |bs].
  - destruct HX1 as (HRG1 & Hms1).
    destruct (IH mem1 m11 M1 X' regs0 R1 HL1 HK1 HTP HRG1 HLO HLU) as (R & mem2 & m12 & M & HL' & HK' & HX').
    exists R, mem2, m12, M. split; [exact HL'|]. split; [exact HK'|].
    destruct (snd (deflate_slow_loop n X' flush)) as [bs|].
    + destruct HX' as (A & B & C). split; [exact A|]. split; [exact B|]. eapply mstepsF_trans; [exact Hms1 | exact C].
    + destruct HX' as (A & B & W & C). split; [exact A|]. split; [exact B|]. split; [exact W|].
      eapply mstepsF_trans; [exact Hms1 | exact C].
  - exists R1, mem1, m11, M1. split; [exact HL1|]. split; [exact HK1|].
    destruct HX1 as (A & B & C). split; [exact A|]. split; [exact B|]. split; [exact (Hbw eq_refl) | exact C].
  - exists R1, mem1, m11, M1. split; [exact HL1|]. split; [exact HK1|]. exact HX1.
Qed.
End Walk.
End FXG.
