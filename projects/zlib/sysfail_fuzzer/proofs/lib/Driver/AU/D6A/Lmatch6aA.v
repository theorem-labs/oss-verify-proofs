(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateLz LmatchModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Lmatch6u_run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import LmatchApi6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require L1SymSplitE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Lmatch6aAh.   
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Ltac lma_cells_rd :=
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
Local Ltac symex_read_hook ::= first [ sh_rd | lma_cells_rd ].


Ltac lma_zw_ifs :=
  repeat match goal with
  | |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b)
  | |- context [if ?a <=? ?b then _ else _] => destruct (Z.leb_spec a b)
  | |- context [if ?a =? ?b then _ else _] => destruct (Z.eqb_spec a b)
  end.
Ltac lma_zw_solve := first [ reflexivity | assumption | f_equal; first [lia | lma_zw_ifs; lia] ].
Ltac lma_szw_small :=
  repeat match goal with
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap 32 ?a] =>
      lazymatch a with context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap _ _] => fail | _ => rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap32_small a) by lia end
  end.
Ltac lma_fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in_sub; [| exact Hr]; reflexivity.

Ltac lma_div_lia :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.

Ltac lma_ubs :=
  repeat match goal with
  | |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b)
  | |- context [if ?a =? ?b then _ else _] => destruct (Z.eqb_spec a b)
  end;
  first [ lia | cbn; lia | Z.div_mod_to_equations; lia ].


Lemma lma_ubs_ptr_off : forall base off, 0 <= base -> 0 <= off + base < 2 ^ 64 -> -2147483648 <= off < 2147483648 ->
  Z.lxor (Z.lxor (if (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap 32 off + base) mod 2 ^ 64 <? base then 1 else 0)
                 (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap 32 off) <? 0 then 1 else 0)) 1 <> 0.
Proof.
  intros base off Hb Hs Ho. rewrite (szwrap32_small off) by lia. rewrite (szwrap64_small off) by lia.
  rewrite Z.mod_small by lia.
  destruct (Z.ltb_spec (off + base) base), (Z.ltb_spec off 0); try lia; cbn; discriminate.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.


Lemma lma_shz_rng_div : forall RNG P n, 0 <= P -> 0 < n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P n)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (P / 2 ^ 3 + 2147450880) ((P + n - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).
Proof using .
  intros RNG P n HP Hn H. unfold shadow_of, nshz, SHB in H. rewrite !Z.shiftr_div_pow2 in H by lia.
  rewrite Z2Nat.id in H by (Z.div_mod_to_equations; lia). exact H.
Qed.


Record LMA (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (mem : word -> option byte) (S sp : Z) (p : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.ds_ptrs) (ds : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) (ra : word)
  : Prop := {
  lma_ret : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Hoare.ret_ok ra;
  lma_sc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_scalars mem S p ds;
  lma_win : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_windowA mem p ds;
  lma_prev : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_prevA mem p ds;
  lma_wb : forall i, 0 <= i < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds) -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds) i < 256;
  lma_pb : forall i, 0 <= i < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds) -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds) i < 65536;
  lma_S : 0 <= S /\ S + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_SIZE <= 2 ^ 63;
  lma_W : 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds) <= 2 ^ 63;
  lma_PV : 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p + 2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds) <= 2 ^ 63;
  lma_S8 : S mod 8 = 0;
  lma_PV2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p mod 2 = 0;
  lma_dspS : sp <= S \/ S + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_SIZE <= sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.LmatchApi6a.LM_FRAME6a;
  lma_dspW : sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds) <= sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.LmatchApi6a.LM_FRAME6a;
  lma_dspP : sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p + 2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds) <= sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.LmatchApi6a.LM_FRAME6a;
  lma_dSW : S + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_SIZE <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds) <= S;
  lma_dSP : S + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_SIZE <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p + 2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds) <= S;
  lma_msp : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mem (sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.LmatchApi6a.LM_FRAME6a) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.LmatchApi6a.LM_FRAME6a;
  lma_mS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mem S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_SIZE;
  lma_str : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strstart ds /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strstart ds + 258 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds) <= 2 ^ 31;
  lma_wm : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_mask ds < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds) <= 2 ^ 31;
  lma_pl : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev_length ds <= 258;
  lma_nice : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_nice_match ds <= 258;
  lma_look : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_lookahead ds < 2 ^ 31;
  lma_good : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_good_match ds < 2 ^ 31;
  lma_chain : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_max_chain_length ds < 2 ^ 31;
  lma_wsz : 262 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_size ds < 2 ^ 31;
  lma_rt : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mem;
  lma_zS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs mem S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_SIZE;
  lma_zW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs mem (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds));
  lma_zP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs mem (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p) (2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds));
  lma_aS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_SIZE;
  lma_aW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds));
  lma_aP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p) (2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds));
  lma_hi : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.LmatchApi6a.LM_FRAME6a /\ sp <= 2 ^ 47;
  lma_ri : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo);
  lma_rf : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.LmatchApi6a.LM_FRAME6a) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.LmatchApi6a.LM_FRAME6a;
  lma_rS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_SIZE;
  lma_rSs : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of S) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_SIZE));
  lma_rW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds));
  lma_rWs : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p)) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds))));
  lma_rP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p) (2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds));
  lma_rPs : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p)) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p) (2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds)))) }.


Record svA : Type := SVA { a1 : Z; a8 : Z; a9 : Z; a18 : Z; a19 : Z; a20 : Z; a21 : Z; a22 : Z;
                           a23 : Z; a24 : Z; a25 : Z; a26 : Z; a27 : Z }.

Definition svA_of (regs : bvmap 5 word) : svA :=
  SVA (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 1)) (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 8)) (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 9))
      (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 18)) (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 19)) (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 20))
      (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 21)) (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 22)) (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 23))
      (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 24)) (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 25)) (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 26))
      (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 27)).

Section Walk.
Variables (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (mem : word -> option byte) (S sp : Z) (p : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.ds_ptrs) (ds : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) (ra : word).
Hypothesis HA : LMA RNG mem S sp p ds ra.
Local Abbreviation W := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p).
Local Abbreviation PV := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p).
Local Abbreviation w := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds).
Local Abbreviation pv := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds).
Local Abbreviation WL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds)).
Local Abbreviation PL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds)).
Local Abbreviation strstart := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strstart ds).
Local Abbreviation strend := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strstart ds + 258).

Let Hret := lma_ret _ _ _ _ _ _ _ HA.
Let Hsc := lma_sc _ _ _ _ _ _ _ HA.
Let Hwin := lma_win _ _ _ _ _ _ _ HA.
Let Hprev := lma_prev _ _ _ _ _ _ _ HA.
Let Hwb := lma_wb _ _ _ _ _ _ _ HA.
Let Hpb := lma_pb _ _ _ _ _ _ _ HA.
Let HS := lma_S _ _ _ _ _ _ _ HA.
Let HW := lma_W _ _ _ _ _ _ _ HA.
Let HPV := lma_PV _ _ _ _ _ _ _ HA.
Let HS8 := lma_S8 _ _ _ _ _ _ _ HA.
Let HPV2 := lma_PV2 _ _ _ _ _ _ _ HA.
Let Hdisj_spS := lma_dspS _ _ _ _ _ _ _ HA.
Let Hdisj_spW := lma_dspW _ _ _ _ _ _ _ HA.
Let Hdisj_spP := lma_dspP _ _ _ _ _ _ _ HA.
Let Hdisj_SW := lma_dSW _ _ _ _ _ _ _ HA.
Let Hdisj_SP := lma_dSP _ _ _ _ _ _ _ HA.
Let Hmap_sp := lma_msp _ _ _ _ _ _ _ HA.
Let Hmap_S := lma_mS _ _ _ _ _ _ _ HA.
Let Hstr := lma_str _ _ _ _ _ _ _ HA.
Let Hwm := lma_wm _ _ _ _ _ _ _ HA.
Let Hpl := lma_pl _ _ _ _ _ _ _ HA.
Let Hnice := lma_nice _ _ _ _ _ _ _ HA.
Let Hlook := lma_look _ _ _ _ _ _ _ HA.
Let Hgood := lma_good _ _ _ _ _ _ _ HA.
Let Hchain := lma_chain _ _ _ _ _ _ _ HA.
Let Hwsz := lma_wsz _ _ _ _ _ _ _ HA.


Definition LFa : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.franges := [(sp - 160, 160); (S + 176, 4)].
Definition nicev : Z := if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_lookahead ds <? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_nice_match ds then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_lookahead ds else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_nice_match ds.


Definition LINVa (m : word -> option byte) (ms : Z) (sv : svA) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out LFa mem m
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (S + 176) 4 ms
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp + -8) 8 (a1 sv) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp + -16) 8 (a8 sv)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp + -24) 8 (a9 sv) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp + -32) 8 (a18 sv)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp + -40) 8 (a19 sv) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp + -48) 8 (a20 sv)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp + -56) 8 (a21 sv) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp + -64) 8 (a22 sv)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp + -72) 8 (a23 sv) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp + -80) 8 (a24 sv)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp + -88) 8 (a25 sv) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp + -96) 8 (a26 sv)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp + -104) 8 (a27 sv)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp + -112) 8 nicev /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp + -120) 8 1
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp + -128) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_lookahead ds) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp + -136) 8 (S + 176)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (sp - 160) 160 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_SIZE
  /\ (forall x, mem x <> None -> m x <> None).


Lemma HRI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo).
Proof using HA. exact (lma_ri _ _ _ _ _ _ _ HA). Qed.
Lemma HRF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (sp - 160) 160.
Proof using HA. exact (lma_rf _ _ _ _ _ _ _ HA). Qed.
Lemma HRS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 5968.
Proof using HA. exact (lma_rS _ _ _ _ _ _ _ HA). Qed.
Lemma HRW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG W WL.
Proof using HA. exact (lma_rW _ _ _ _ _ _ _ HA). Qed.
Lemma HRP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG PV (2 * PL).
Proof using HA. exact (lma_rP _ _ _ _ _ _ _ HA). Qed.
Lemma HRSd : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HS. apply lma_shz_rng_div; [lia | lia | exact (lma_rSs _ _ _ _ _ _ _ HA)]. Qed.
Lemma HRWd : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (W / 2 ^ 3 + 2147450880) ((W + WL - 1) / 2 ^ 3 - W / 2 ^ 3 + 1).
Proof using HPV HS HW Hstr. apply lma_shz_rng_div; [lia | lia | exact (lma_rWs _ _ _ _ _ _ _ HA)]. Qed.
Lemma HRPd : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (PV / 2 ^ 3 + 2147450880) ((PV + 2 * PL - 1) / 2 ^ 3 - PV / 2 ^ 3 + 1).
Proof using HPV HS Hwm. apply lma_shz_rng_div; [lia | lia | exact (lma_rPs _ _ _ _ _ _ _ HA)]. Qed.


Local Ltac acc_by H := eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | try clear Hprev Hpb Hdisj_spP Hdisj_SP HPV2; lia | try clear Hprev Hpb Hdisj_spP Hdisj_SP HPV2; lia].
Local Ltac acc_div H := eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | try clear Hprev Hpb Hdisj_spP Hdisj_SP HPV2; lia | first [ solve [ clear - RNG; lma_div_lia ] | try clear Hprev Hpb Hdisj_spP Hdisj_SP HPV2; lma_div_lia ] ].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p] => acc_div HRPd
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p] => acc_div HRWd
      | _ => acc_div HRSd
      end
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRF
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p] => acc_by HRP
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p] => acc_by HRW
      | context [S] => acc_by HRS
      | _ => acc_by HRI
      end
  end.

Let F1 : nat -> Z -> Z := fun f => match f with 0%nat => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.wb w | _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.pb pv end.
Let HF0 : forall x, 0 <= F1 0%nat x < 256 := fun x => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.wb_range w x.
Let HF1 : forall x, 0 <= F1 1%nat x < 65536 := fun x => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.pb_range pv x.
Let wb_get : forall i, 0 <= i < WL -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.wb w i = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w i := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.wb_get w Hwb.
Let pb_get : forall i, 0 <= i < PL -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.pb pv i = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get pv i := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.pb_get pv Hpb.


Definition lmXa : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [(0%nat, 256); (1%nat, 65536)] [] [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x25c)); (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x334));
       (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x5f4)); (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x5fc));
       (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x6a4)); (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x778));
       (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x77c))]
      [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.AV (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33)) 0 1 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33);
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.AV (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34)) 0 1 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34));
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.AV (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37)) 0 1 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37);
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.AV (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34)) 0 1 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34));
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.AV (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 46)) 0 1 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 46));
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.AV (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 40) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EShl (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAnd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 41)) 1)) 0 2 1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAnd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 41));
       
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.AV (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37))) 0 1 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34));
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.AV (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ESx 32 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit (-1)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37))) 0 1 0
          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit (-1))))].

Local Ltac side_closer :=
  first [ assumption
        | solve [ sh_rd ]
        | solve [ rewrite Z.mod_small by lia; sh_rd ]
        | solve [ symexF_acc ]
        
        | solve [ apply lma_ubs_ptr_off; lia ]
        | solve [ lma_szw_small; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia; rewrite ?Z.mod_small by lia;
                  first [ sh_rd | symexF_acc | symex_read_auto | lia | lma_ubs ] ]
        | unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ]
                | solve [ lma_ubs ] ] ].


Definition pro_clobA : list reg :=
  [1; 2; 5; 6; 7; 8; 9; 10; 12; 13; 14; 15; 16; 17; 18; 20; 21; 22; 24; 26; 27; 28; 29; 30; 31]%bv.

Lemma cell_write_same_atLA : forall M a b (w : nat) v,
  b = a -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw b) (Z_to_le_bytes w v)) a w v.
Proof. intros M a b w0 v -> Ha Hw. apply cell_write_same; assumption. Qed.


Lemma cell_write_same_eqLA : forall M a b (w : nat) v v',
  b = a -> v = v' -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw b) (Z_to_le_bytes w v)) a w v'.
Proof. intros M a b w0 v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_atLA; [lia | lia | cbn; lia]
                | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ]
                | apply cell_write_same_eqLA;
                  [lia | first [ assumption | symmetry; assumption | lma_ubs ] | lia | cbn; lia] ]);
  try assumption.

Local Ltac agree_chain :=
  repeat (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out_wbytes;
          [ | lia | rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn; lia
          | rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes;
            repeat first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.sub_franges_here; cbn; lia | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.sub_franges_later ] ]);
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out_refl.


Local Ltac reg_goals HR Hfr :=
  repeat lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ /\ _ =>
      split; [ let A := fresh "A" in symex_reg HR r as A; unfold F1 in A; rewrite A;
               rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_limit_eq, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_chain_eq by lia; rewrite ?wb_get by lia;
               try first [ lma_zw_solve | f_equal; ltb_tf; zlit_logic; lia | do 2 f_equal; lia
                         | lma_szw_small; first [ lma_zw_solve | do 2 f_equal; lia ] ] |]
  end;
  lma_fr_weak Hfr.



Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac symexF_lem segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  exact (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
              ] ] ] ] ] ]
    end
  end.
Local Ltac obF_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac obF_acc_pre :=   
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.

Local Ltac lmpA_open C3 regs cur :=
  let R := fresh "R" in let HR := fresh "lmpA_HR" in let Hfr := fresh "lmpA_Hfr" in let Hms := fresh "Hms" in
   let dirs := lazymatch type of C3 with
               | _ < _ => constr:([false; false; false; false; false; false; false; false; false; false; false;
                                   false; false; false; false; false; false; false; false; false; false; false; true])
               | _ => constr:([false; false; false; false; false; false; false; false; false; false; false;
                               false; false; false; false; false; false; false; false; false; false; false; false])
               end in
   let shvar := eval vm_compute in A_SHVAR in
   symexF_open s6a_segs lmXa 160%nat dirs
     [RVal (ELit shvar); RVal (ELit 2147450880); RVal (ELit 0); RVal (ELit 0); RVal (EVar 35); RVal (ELit 0);
      RVal (EVar 36); RVal (EVar 37); RVal (ELit 0); RVal (ELit 0); RVal (EVar 34); RVal (ELit 0);
      RVal (EVar 43); RVal (ELit 0); RVal (ELit 0); RVal (EVar 47); RVal (EVar 40); RVal (ELit 0);
      RVal (EVar 41); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 48); RVal (EVar 44)]
     [(10, EVar 32); (11, EVar 33); (2, EVar 45)]
     [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 259); (35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31);
      (40%nat, 2 ^ 63); (41%nat, 2 ^ 31); (43%nat, 259); (44%nat, 2 ^ 31); (45%nat, 2 ^ 63 + 1);
      (47%nat, 2 ^ 31); (48%nat, 2 ^ 31)]
     NoRegions
     [S; cur; ds_prev_length ds; ds_max_chain_length ds; W; strstart; 0; 0; PV; ds_w_mask ds; 0; ds_nice_match ds;
      ds_lookahead ds; sp; 0; ds_w_size ds; ds_good_match ds] NoVals F1 F0' RNG
     (mkst regs ((waddr! AddrAUS.f_longest_match) : word) mem s6a_rom) R HR Hfr Hms.
Local Ltac lmpA_lem C3 regs cur :=
   let dirs := lazymatch type of C3 with
               | _ < _ => constr:([false; false; false; false; false; false; false; false; false; false; false;
                                   false; false; false; false; false; false; false; false; false; false; false; true])
               | _ => constr:([false; false; false; false; false; false; false; false; false; false; false;
                               false; false; false; false; false; false; false; false; false; false; false; false])
               end in
   let shvar := eval vm_compute in A_SHVAR in
   symexF_lem s6a_segs lmXa 160%nat dirs
     [RVal (ELit shvar); RVal (ELit 2147450880); RVal (ELit 0); RVal (ELit 0); RVal (EVar 35); RVal (ELit 0);
      RVal (EVar 36); RVal (EVar 37); RVal (ELit 0); RVal (ELit 0); RVal (EVar 34); RVal (ELit 0);
      RVal (EVar 43); RVal (ELit 0); RVal (ELit 0); RVal (EVar 47); RVal (EVar 40); RVal (ELit 0);
      RVal (EVar 41); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 48); RVal (EVar 44)]
     [(10, EVar 32); (11, EVar 33); (2, EVar 45)]
     [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 259); (35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31);
      (40%nat, 2 ^ 63); (41%nat, 2 ^ 31); (43%nat, 259); (44%nat, 2 ^ 31); (45%nat, 2 ^ 63 + 1);
      (47%nat, 2 ^ 31); (48%nat, 2 ^ 31)]
     NoRegions
     [S; cur; ds_prev_length ds; ds_max_chain_length ds; W; strstart; 0; 0; PV; ds_w_mask ds; 0; ds_nice_match ds;
      ds_lookahead ds; sp; 0; ds_w_size ds; ds_good_match ds] NoVals F1 F0' RNG
     (mkst regs ((waddr! AddrAUS.f_longest_match) : word) mem s6a_rom).
Local Ltac lmpA_side :=
  try first [ side_closer ].
Local Ltac lmpA_main HR Hfr Enice :=
  lazymatch goal with Hms' : mstepsF _ _ _ (mkst ?R' _ ?M _) |- _ =>
         exists R', M; split; [exact Hms'|];
         split;
         [ clear HR Hfr Hms'; repeat match goal with H : inv_ok _ _ _ _ |- _ => clear H end;
           unfold LINVa, LFa; rewrite Enice;
           cbn [a1 a8 a9 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 svA_of];
           split; [agree_chain|];
           repeat match goal with |- _ /\ _ => split end;
           try first [ solve [frame_cells]
                     | solve [repeat apply mapped_wbytes; assumption]
                     | intros x Hx; repeat apply wbytes_grows; exact Hx ]
         | reg_goals HR Hfr ]
       end.
Lemma prologue_stepA_lt : forall regs cur,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw cur -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sp -> 0 <= cur < 2 ^ 31 -> 1 <= strstart ->
  ds_nice_match ds < ds_lookahead ds -> let pl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev_length ds in
  let mc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_max_chain_length ds in
  let chain := if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_good_match ds <=? pl then Z.shiftr mc 2 else mc in
  let limit := if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_size ds - 262 <? strstart then strstart - (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_size ds - 262) else 0 in
  exists R M,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match) : word) mem OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x25c)) : word) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ LINVa M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_match_start ds) (svA_of regs)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + strstart) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 7 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw PV
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + pl - 1)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw chain
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pl /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 13 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + strstart + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2147450880
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.lxor W (-1)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + pl))
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-3)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((W + strstart) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw W
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((W + strstart + 1) / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_mask ds) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 30 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw limit /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 31 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + strstart + 258)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (sp - 160)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r pro_clobA = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HPV HS HS8 HW Hchain Hdisj_SW Hdisj_spS Hdisj_spW Hgood Hlook Hmap_S Hmap_sp Hnice Hpl Hsc Hstr Hwin Hwm Hwsz wb_get.
  intros regs cur H10 H11 H2 Hcur Hst1 CC0.
  pose proof HA as HA0.
  assert (HAh : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Lmatch6aAh.LMA RNG mem S sp p ds ra) by (destruct HA0; econstructor; eassumption).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Lmatch6aAh.prologue_stepA_lt_h; eassumption.
Qed.

Lemma prologue_runA_ge : ltac:(
  let shvar := eval vm_compute in A_SHVAR in
  let dirs := constr:([false; false; false; false; false; false; false; false; false; false; false;
                               false; false; false; false; false; false; false; false; false; false; false; false]) in
  let rds := constr:([RVal (ELit shvar); RVal (ELit 2147450880); RVal (ELit 0); RVal (ELit 0); RVal (EVar 35); RVal (ELit 0);
        RVal (EVar 36); RVal (EVar 37); RVal (ELit 0); RVal (ELit 0); RVal (EVar 34); RVal (ELit 0);
        RVal (EVar 43); RVal (ELit 0); RVal (ELit 0); RVal (EVar 47); RVal (EVar 40); RVal (ELit 0);
        RVal (EVar 41); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 48); RVal (EVar 44)]) in
  let pins := constr:([(10, EVar 32); (11, EVar 33); (2, EVar 45)]) in
  let vbx := constr:([(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 259); (35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31);
        (40%nat, 2 ^ 63); (41%nat, 2 ^ 31); (43%nat, 259); (44%nat, 2 ^ 31); (45%nat, 2 ^ 63 + 1);
        (47%nat, 2 ^ 31); (48%nat, 2 ^ 31)]) in
  let pcw := constr:((waddr! AddrAUS.f_longest_match) : word) in
  let pcz := lazymatch pcw with
             | zw ?z => z | Z_to_bv 64 ?z => z
             | _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.StepTac.vm_eval (bv_unsigned pcw) end in
  let sok := symex_decl2 s6a_segs lmXa 160%nat dirs rds pins vbx NoRegions 17%nat pcz in
  let res := eval vm_compute in (run s6a_segs lmXa 160%nat true dirs rds (entry_state pcz pins vbx 17%nat sok) []) in
  lazymatch res with (?ss1, _) =>
  exact (forall regs cur,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw cur -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sp -> 0 <= cur < 2 ^ 31 -> 1 <= strstart ->
    ds_lookahead ds <= ds_nice_match ds ->
    let E := mkE regs ([S; cur; ds_prev_length ds; ds_max_chain_length ds; W; strstart; 0; 0; PV; ds_w_mask ds; 0; ds_nice_match ds;
            ds_lookahead ds; sp; 0; ds_w_size ds; ds_good_match ds] ++ NoVals) F1 F0' in
    exists R,
      regs_ok E (s_regs ss1) R
      /\ (forall r : reg, reg_in r (changed (sr_pins pins sr_id) (s_regs ss1)) = false -> getr R r = getr regs r)
      /\ inv_ok s6a_segs mem E ss1
      /\ mstepsF s6a_segs RNG (mkst regs pcw mem s6a_rom)
                (mkst R (zw (ed E (s_pc ss1))) (mem_denot E mem (s_log ss1)) s6a_rom)) end).
Proof using HPV HS HS8 HW Hchain Hdisj_SW Hdisj_spS Hdisj_spW Hgood Hlook Hmap_S Hmap_sp Hnice Hpl Hsc Hstr Hwin Hwm Hwsz wb_get.
  intros regs cur H10 H11 H2 Hcur Hst1 CC0.
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  assert (Hcw : cells s6a_segs mem W 1 1 WL (wb w)).
  { intros i Hi. unfold wb. rewrite Z.mod_small by (apply Hwb; lia). exact (Hwin i Hi). }
  pose proof (ds6a_max_chain_length _ _ _ _ Hsc) as F1_. pose proof (ds6a_window _ _ _ _ Hsc) as F2_.
  pose proof (ds6a_strstart _ _ _ _ Hsc) as F3_. pose proof (ds6a_prev_length _ _ _ _ Hsc) as F4_.
  pose proof (ds6a_nice_match _ _ _ _ Hsc) as F5_. pose proof (ds6a_w_size _ _ _ _ Hsc) as F6_.
  pose proof (ds6a_prev _ _ _ _ Hsc) as F7_. pose proof (ds6a_w_mask _ _ _ _ Hsc) as F8_.
  pose proof (ds6a_good_match _ _ _ _ Hsc) as F9_. pose proof (ds6a_lookahead _ _ _ _ Hsc) as F10_.
  destruct (shbase_cells s6a_segs mem (proj1 (lma_rt _ _ _ _ _ _ _ HA))) as (G1 & G2).
  unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  let shgot := eval vm_compute in A_SHGOT in let shvar := eval vm_compute in A_SHVAR in
  assert (G1' : rdn s6a_segs mem (zw (0 + shgot)) 8 = Some (Z_to_le_bytes 8 shvar)) by exact G1;
  assert (G2' : rdn s6a_segs mem (zw (0 + shvar)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  pose proof (lma_zS _ _ _ _ _ _ _ HA) as ZS. pose proof (lma_zW _ _ _ _ _ _ _ HA) as ZW.
  pose proof (lma_aS _ _ _ _ _ _ _ HA) as AS. pose proof (lma_aW _ _ _ _ _ _ _ HA) as AW.
  pose proof (lma_hi _ _ _ _ _ _ _ HA) as HHI.
  unfold ds6a_SIZE in *. unfold amem_rng, SHB, HIGHMEM_LO, LM_FRAME6a in AS, AW, HHI.
  pose proof Hmap_sp as Hm1. unfold mapped, LM_FRAME6a in Hm1.
  pose proof Hdisj_spS as DspS. pose proof Hdisj_spW as DspW. unfold LM_FRAME6a in DspS, DspW.
  pose proof Hmap_sp as Hm2. unfold LM_FRAME6a in Hm2.
  pose proof (ds6a_match_start _ _ _ _ Hsc) as Cms.
  assert (HS8' : Z.land S 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact HS8).
  pose proof Hpl as Hpl'. pose proof Hstr as Hstr'. pose proof HW as HW'. pose proof Hnice as Hnice'.
  pose proof Hlook as Hlook'. pose proof Hgood as Hgood'. pose proof Hchain as Hchain'. pose proof Hwsz as Hwsz'.
  assert (EFL : Z.land (if 0 <? W + strstart then 1 else 0) (Z.lxor (if W + strstart + 258 <? 258 then 1 else 0) 1) = 1).
  { destruct (Z.ltb_spec 0 (W + strstart)); destruct (Z.ltb_spec (W + strstart + 258) 258); try lia; reflexivity. }
  clear pb_get.
  cbn zeta.
  destruct (Z_lt_le_dec (ds_nice_match ds) (ds_lookahead ds)) as [C3|C3].
  - exfalso; clear - CC0 C3; lia.
  - assert (Enice : nicev = ds_lookahead ds) by (unfold nicev; lma_zw_ifs; lia).
    lmpA_lem C3 regs cur.
    6: obF_acc_pre. 52: (try symexF_acc; lmpA_side). 51: (try symexF_acc; lmpA_side).
    50: (try symexF_acc; lmpA_side). 49: (try symexF_acc; lmpA_side). 48: (try symexF_acc; lmpA_side).
    47: (try symexF_acc; lmpA_side). 46: (try symexF_acc; lmpA_side). 45: (try symexF_acc; lmpA_side).
    44: (try symexF_acc; lmpA_side). 43: (try symexF_acc; lmpA_side). 42: (try symexF_acc; lmpA_side).
    41: (try symexF_acc; lmpA_side). 40: (try symexF_acc; lmpA_side). 39: (try symexF_acc; lmpA_side).
    38: (try symexF_acc; lmpA_side). 37: first [ solve [ lma_szw_small; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia; rewrite ?Z.mod_small by lia; first [ sh_rd | symexF_acc | symex_read_auto | lia | lma_ubs ] ] | (try symexF_acc; lmpA_side) ]. 36: (try symexF_acc; lmpA_side).
    35: (try symexF_acc; lmpA_side). 34: (try symexF_acc; lmpA_side). 33: (try symexF_acc; lmpA_side).
    32: (try symexF_acc; lmpA_side). 31: (try symexF_acc; lmpA_side). 30: (try symexF_acc; lmpA_side).
    29: (try symexF_acc; lmpA_side). 28: (try symexF_acc; lmpA_side). 27: (try symexF_acc; lmpA_side).
    26: (try symexF_acc; lmpA_side). 25: (try symexF_acc; lmpA_side). 24: (try symexF_acc; lmpA_side).
    23: (try symexF_acc; lmpA_side). 22: (try symexF_acc; lmpA_side). 21: (try symexF_acc; lmpA_side).
    20: (try symexF_acc; lmpA_side). 19: (try symexF_acc; lmpA_side). 18: (try symexF_acc; lmpA_side).
    17: (try symexF_acc; lmpA_side). 16: (try symexF_acc; lmpA_side). 15: (try symexF_acc; lmpA_side).
    14: (try symexF_acc; lmpA_side). 13: (try symexF_acc; lmpA_side). 12: (try symexF_acc; lmpA_side).
    11: (try symexF_acc; lmpA_side). 10: (try symexF_acc; lmpA_side). 9: (try symexF_acc; lmpA_side).
    8: (try symexF_acc; lmpA_side). 7: (try symexF_acc; lmpA_side). 6: (try symexF_acc; lmpA_side).
    5: (clear Hprev Hpb Hdisj_spP Hdisj_SP HPV2; L1SymSplitE1.l1sx_cut_sok). 40: (L1SymSplitE1.l1sx_go; lmpA_side). 39: (L1SymSplitE1.l1sx_go; lmpA_side).
    38: (L1SymSplitE1.l1sx_go; lmpA_side). 37: (L1SymSplitE1.l1sx_go; lmpA_side).
    36: (L1SymSplitE1.l1sx_go; lmpA_side). 35: (L1SymSplitE1.l1sx_go; lmpA_side).
    34: (L1SymSplitE1.l1sx_go; lmpA_side). 33: (L1SymSplitE1.l1sx_go; lmpA_side).
    32: (L1SymSplitE1.l1sx_go; lmpA_side). 31: (L1SymSplitE1.l1sx_go; lmpA_side).
    30: (L1SymSplitE1.l1sx_go; lmpA_side). 29: (L1SymSplitE1.l1sx_go; lmpA_side).
    28: (L1SymSplitE1.l1sx_go; lmpA_side). 27: (L1SymSplitE1.l1sx_go; lmpA_side).
    26: (L1SymSplitE1.l1sx_go; lmpA_side). 25: (L1SymSplitE1.l1sx_go; lmpA_side).
    24: (L1SymSplitE1.l1sx_go; lmpA_side). 23: (L1SymSplitE1.l1sx_go; lmpA_side).
    22: (L1SymSplitE1.l1sx_go; lmpA_side). 21: (L1SymSplitE1.l1sx_go; lmpA_side).
    20: (L1SymSplitE1.l1sx_go; lmpA_side). 19: (L1SymSplitE1.l1sx_go; lmpA_side).
    18: (L1SymSplitE1.l1sx_go; lmpA_side). 17: (L1SymSplitE1.l1sx_go; lmpA_side).
    16: (L1SymSplitE1.l1sx_go; unfold F1 in *; change (2 ^ 3) with 8 in *; solve [ lma_div_lia ]). 15: (L1SymSplitE1.l1sx_go; lmpA_side).
    14: (L1SymSplitE1.l1sx_go; lmpA_side). 13: (L1SymSplitE1.l1sx_go; lmpA_side).
    12: (L1SymSplitE1.l1sx_go; lmpA_side). 11: (L1SymSplitE1.l1sx_go; lmpA_side).
    10: (L1SymSplitE1.l1sx_go; lmpA_side). 9: (L1SymSplitE1.l1sx_go; lmpA_side).
    8: (L1SymSplitE1.l1sx_go; lmpA_side). 7: (L1SymSplitE1.l1sx_go; lmpA_side). 6: (L1SymSplitE1.l1sx_go; lmpA_side).
    5: (L1SymSplitE1.l1sx_go; lmpA_side). 4: ((clear Hprev Hpb Hdisj_spP Hdisj_SP HPV2; L1SymSplitE1.l1sx_ob_fb); lmpA_side).
    3: ((clear Hprev Hpb Hdisj_spP Hdisj_SP HPV2; L1SymSplitE1.l1sx_ob_vb); lmpA_side). 2: ((clear Hprev Hpb Hdisj_spP Hdisj_SP HPV2; L1SymSplitE1.l1sx_ob_pins); lmpA_side). 1: (clear Hprev Hpb Hdisj_spP Hdisj_SP HPV2; L1SymSplitE1.l1sx_cut_sc).
    65: (L1SymSplitE1.l1sx_go; lmpA_side). 64: (L1SymSplitE1.l1sx_go; lmpA_side).
    63: (L1SymSplitE1.l1sx_go; lmpA_side). 62: (L1SymSplitE1.l1sx_go; lmpA_side).
    61: (L1SymSplitE1.l1sx_go; lmpA_side). 60: (L1SymSplitE1.l1sx_go; lmpA_side).
    59: (L1SymSplitE1.l1sx_go; lmpA_side). 58: (L1SymSplitE1.l1sx_go; lmpA_side).
    57: (L1SymSplitE1.l1sx_go; lmpA_side). 56: (L1SymSplitE1.l1sx_go; lmpA_side).
    55: (L1SymSplitE1.l1sx_go; lmpA_side). 54: (L1SymSplitE1.l1sx_go; lmpA_side).
    53: (L1SymSplitE1.l1sx_go; lmpA_side). 52: (L1SymSplitE1.l1sx_go; lmpA_side).
    51: (L1SymSplitE1.l1sx_go; lmpA_side). 50: (L1SymSplitE1.l1sx_go; lmpA_side).
    49: (L1SymSplitE1.l1sx_go; lmpA_side). 48: (L1SymSplitE1.l1sx_go; lmpA_side).
    47: (L1SymSplitE1.l1sx_go; lmpA_side). 46: (L1SymSplitE1.l1sx_go; lmpA_side).
    45: (L1SymSplitE1.l1sx_go; lmpA_side). 44: (L1SymSplitE1.l1sx_go; lmpA_side).
    43: (L1SymSplitE1.l1sx_go; lmpA_side). 42: (L1SymSplitE1.l1sx_go; lmpA_side).
    41: (L1SymSplitE1.l1sx_go; lmpA_side). 40: (L1SymSplitE1.l1sx_go; lmpA_side).
    39: (L1SymSplitE1.l1sx_go; lmpA_side). 38: (L1SymSplitE1.l1sx_go; lmpA_side).
    37: (L1SymSplitE1.l1sx_go; lmpA_side). 36: (L1SymSplitE1.l1sx_go; lmpA_side).
    35: (L1SymSplitE1.l1sx_go; lmpA_side). 34: (L1SymSplitE1.l1sx_go; lmpA_side).
    33: (L1SymSplitE1.l1sx_go; lmpA_side). 32: (L1SymSplitE1.l1sx_go; lmpA_side).
    31: (L1SymSplitE1.l1sx_go; lmpA_side). 30: (L1SymSplitE1.l1sx_go; lmpA_side).
    29: (L1SymSplitE1.l1sx_go; lmpA_side). 28: (L1SymSplitE1.l1sx_go; lmpA_side).
    27: (L1SymSplitE1.l1sx_go; lmpA_side). 26: (L1SymSplitE1.l1sx_go; lmpA_side).
    25: (L1SymSplitE1.l1sx_go; lmpA_side). 24: (L1SymSplitE1.l1sx_go; lmpA_side).
    23: (L1SymSplitE1.l1sx_go; lmpA_side). 22: (L1SymSplitE1.l1sx_go; lmpA_side).
    21: (L1SymSplitE1.l1sx_go; lmpA_side). 20: (L1SymSplitE1.l1sx_go; lmpA_side).
    19: (L1SymSplitE1.l1sx_go; lmpA_side). 18: (L1SymSplitE1.l1sx_go; lmpA_side).
    17: (L1SymSplitE1.l1sx_go; lmpA_side). 16: (L1SymSplitE1.l1sx_go; lmpA_side).
    15: (L1SymSplitE1.l1sx_go; lmpA_side). 14: (L1SymSplitE1.l1sx_go; lmpA_side).
    13: (L1SymSplitE1.l1sx_go; lmpA_side). 12: (L1SymSplitE1.l1sx_go; lmpA_side).
    11: (L1SymSplitE1.l1sx_go; lmpA_side). 10: (L1SymSplitE1.l1sx_go; lmpA_side).
    9: (L1SymSplitE1.l1sx_go; lmpA_side). 8: (L1SymSplitE1.l1sx_go; lmpA_side). 7: (L1SymSplitE1.l1sx_go; lmpA_side).
    6: (L1SymSplitE1.l1sx_go; lmpA_side). 5: (L1SymSplitE1.l1sx_go; lmpA_side). 4: (L1SymSplitE1.l1sx_go; lmpA_side).
    3: (L1SymSplitE1.l1sx_go; lmpA_side). 2: (L1SymSplitE1.l1sx_go; lmpA_side). 1: (L1SymSplitE1.l1sx_go; lmpA_side).
Qed.

Lemma prologue_stepA_ge : forall regs cur,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw cur -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sp -> 0 <= cur < 2 ^ 31 -> 1 <= strstart ->
  ds_lookahead ds <= ds_nice_match ds -> let pl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev_length ds in
  let mc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_max_chain_length ds in
  let chain := if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_good_match ds <=? pl then Z.shiftr mc 2 else mc in
  let limit := if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_size ds - 262 <? strstart then strstart - (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_size ds - 262) else 0 in
  exists R M,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match) : word) mem OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x25c)) : word) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ LINVa M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_match_start ds) (svA_of regs)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + strstart) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 7 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw PV
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + pl - 1)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw chain
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pl /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 13 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + strstart + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2147450880
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.lxor W (-1)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + pl))
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-3)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((W + strstart) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw W
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((W + strstart + 1) / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_mask ds) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 30 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw limit /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 31 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + strstart + 258)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (sp - 160)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r pro_clobA = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HPV HS HS8 HW Hchain Hdisj_SW Hdisj_spS Hdisj_spW Hgood Hlook Hmap_S Hmap_sp Hnice Hpl Hsc Hstr Hwin Hwm Hwsz wb_get.
  intros regs cur H10 H11 H2 Hcur Hst1 CC0.
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  assert (Hcw : cells s6a_segs mem W 1 1 WL (wb w)).
  { intros i Hi. unfold wb. rewrite Z.mod_small by (apply Hwb; lia). exact (Hwin i Hi). }
  pose proof (ds6a_max_chain_length _ _ _ _ Hsc) as F1_. pose proof (ds6a_window _ _ _ _ Hsc) as F2_.
  pose proof (ds6a_strstart _ _ _ _ Hsc) as F3_. pose proof (ds6a_prev_length _ _ _ _ Hsc) as F4_.
  pose proof (ds6a_nice_match _ _ _ _ Hsc) as F5_. pose proof (ds6a_w_size _ _ _ _ Hsc) as F6_.
  pose proof (ds6a_prev _ _ _ _ Hsc) as F7_. pose proof (ds6a_w_mask _ _ _ _ Hsc) as F8_.
  pose proof (ds6a_good_match _ _ _ _ Hsc) as F9_. pose proof (ds6a_lookahead _ _ _ _ Hsc) as F10_.
  destruct (shbase_cells s6a_segs mem (proj1 (lma_rt _ _ _ _ _ _ _ HA))) as (G1 & G2).
  unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  let shgot := eval vm_compute in A_SHGOT in let shvar := eval vm_compute in A_SHVAR in
  assert (G1' : rdn s6a_segs mem (zw (0 + shgot)) 8 = Some (Z_to_le_bytes 8 shvar)) by exact G1;
  assert (G2' : rdn s6a_segs mem (zw (0 + shvar)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  pose proof (lma_zS _ _ _ _ _ _ _ HA) as ZS. pose proof (lma_zW _ _ _ _ _ _ _ HA) as ZW.
  pose proof (lma_aS _ _ _ _ _ _ _ HA) as AS. pose proof (lma_aW _ _ _ _ _ _ _ HA) as AW.
  pose proof (lma_hi _ _ _ _ _ _ _ HA) as HHI.
  unfold ds6a_SIZE in *. unfold amem_rng, SHB, HIGHMEM_LO, LM_FRAME6a in AS, AW, HHI.
  pose proof Hmap_sp as Hm1. unfold mapped, LM_FRAME6a in Hm1.
  pose proof Hdisj_spS as DspS. pose proof Hdisj_spW as DspW. unfold LM_FRAME6a in DspS, DspW.
  pose proof Hmap_sp as Hm2. unfold LM_FRAME6a in Hm2.
  pose proof (ds6a_match_start _ _ _ _ Hsc) as Cms.
  assert (HS8' : Z.land S 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact HS8).
  
  pose proof Hpl as Hpl'. pose proof Hstr as Hstr'. pose proof HW as HW'. pose proof Hnice as Hnice'.
  pose proof Hlook as Hlook'. pose proof Hgood as Hgood'. pose proof Hchain as Hchain'. pose proof Hwsz as Hwsz'.
  
  assert (EFL : Z.land (if 0 <? W + strstart then 1 else 0) (Z.lxor (if W + strstart + 258 <? 258 then 1 else 0) 1) = 1).
  { destruct (Z.ltb_spec 0 (W + strstart)); destruct (Z.ltb_spec (W + strstart + 258) 258); try lia; reflexivity. }
  pose proof (prologue_runA_ge regs cur H10 H11 H2 Hcur Hst1 CC0) as HRUN.
  clear pb_get.
  cbn zeta.
  destruct (Z_lt_le_dec (ds_nice_match ds) (ds_lookahead ds)) as [C3|C3].
  - exfalso; clear - CC0 C3; lia.
  - assert (Enice : nicev = ds_lookahead ds) by (unfold nicev; lma_zw_ifs; lia).
    let R := fresh "R" in let HR := fresh "lmpA_HR" in let Hfr := fresh "lmpA_Hfr" in let Hinv := fresh "Hinv" in
    let Hms := fresh "Hms" in
    destruct HRUN as (R & HR & Hfr & Hinv & Hms);
    lazymatch type of Hfr with
    | context [changed ?a ?b] => let ch := eval vm_compute in (changed a b) in change (changed a b) with ch in Hfr
    end;
    cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
    symex_cbn_in Hms; symex_pc_lit_in Hms.
    clear Hprev Hpb Hdisj_spP Hdisj_SP HPV2.
    lazymatch goal with Hms' : mstepsF _ _ _ (mkst ?R' _ ?M _) |- _ => exists R', M; split; [exact Hms'|] end.
    split.
    2: lazymatch goal with
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ /\ _ =>
          split; [ let A := fresh "A" in symex_reg lmpA_HR r as A; unfold F1 in A; rewrite A;
                   rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_limit_eq, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_chain_eq by lia; rewrite ?wb_get by lia;
                   try first [ lma_zw_solve | f_equal; ltb_tf; zlit_logic; lia | do 2 f_equal; lia
                             | lma_szw_small; first [ lma_zw_solve | do 2 f_equal; lia ] ] |]
      end.
    2: lazymatch goal with
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ /\ _ =>
          split; [ let A := fresh "A" in symex_reg lmpA_HR r as A; unfold F1 in A; rewrite A;
                   rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_limit_eq, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_chain_eq by lia; rewrite ?wb_get by lia;
                   try first [ lma_zw_solve | f_equal; ltb_tf; zlit_logic; lia | do 2 f_equal; lia
                             | lma_szw_small; first [ lma_zw_solve | do 2 f_equal; lia ] ] |]
      end.
    2: lazymatch goal with
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ /\ _ =>
          split; [ let A := fresh "A" in symex_reg lmpA_HR r as A; unfold F1 in A; rewrite A;
                   rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_limit_eq, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_chain_eq by lia; rewrite ?wb_get by lia;
                   try first [ lma_zw_solve | f_equal; ltb_tf; zlit_logic; lia | do 2 f_equal; lia
                             | lma_szw_small; first [ lma_zw_solve | do 2 f_equal; lia ] ] |]
      end.
    2: lazymatch goal with
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ /\ _ =>
          split; [ let A := fresh "A" in symex_reg lmpA_HR r as A; unfold F1 in A; rewrite A;
                   rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_limit_eq, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_chain_eq by lia; rewrite ?wb_get by lia;
                   try first [ lma_zw_solve | f_equal; ltb_tf; zlit_logic; lia | do 2 f_equal; lia
                             | lma_szw_small; first [ lma_zw_solve | do 2 f_equal; lia ] ] |]
      end.
    2: lazymatch goal with
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ /\ _ =>
          split; [ let A := fresh "A" in symex_reg lmpA_HR r as A; unfold F1 in A; rewrite A;
                   rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_limit_eq, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_chain_eq by lia; rewrite ?wb_get by lia;
                   try first [ lma_zw_solve | f_equal; ltb_tf; zlit_logic; lia | do 2 f_equal; lia
                             | lma_szw_small; first [ lma_zw_solve | do 2 f_equal; lia ] ] |]
      end.
    2: lazymatch goal with
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ /\ _ =>
          split; [ let A := fresh "A" in symex_reg lmpA_HR r as A; unfold F1 in A; rewrite A;
                   rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_limit_eq, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_chain_eq by lia; rewrite ?wb_get by lia;
                   try first [ lma_zw_solve | f_equal; ltb_tf; zlit_logic; lia | do 2 f_equal; lia
                             | lma_szw_small; first [ lma_zw_solve | do 2 f_equal; lia ] ] |]
      end.
    2: lazymatch goal with
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ /\ _ =>
          split; [ let A := fresh "A" in symex_reg lmpA_HR r as A; unfold F1 in A; rewrite A;
                   rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_limit_eq, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_chain_eq by lia; rewrite ?wb_get by lia;
                   try first [ lma_zw_solve | f_equal; ltb_tf; zlit_logic; lia | do 2 f_equal; lia
                             | lma_szw_small; first [ lma_zw_solve | do 2 f_equal; lia ] ] |]
      end.
    2: lazymatch goal with
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ /\ _ =>
          split; [ let A := fresh "A" in symex_reg lmpA_HR r as A; unfold F1 in A; rewrite A;
                   rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_limit_eq, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_chain_eq by lia; rewrite ?wb_get by lia;
                   try first [ lma_zw_solve | f_equal; ltb_tf; zlit_logic; lia | do 2 f_equal; lia
                             | lma_szw_small; first [ lma_zw_solve | do 2 f_equal; lia ] ] |]
      end.
    2: lazymatch goal with
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ /\ _ =>
          split; [ let A := fresh "A" in symex_reg lmpA_HR r as A; unfold F1 in A; rewrite A;
                   rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_limit_eq, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_chain_eq by lia; rewrite ?wb_get by lia;
                   try first [ lma_zw_solve | f_equal; ltb_tf; zlit_logic; lia | do 2 f_equal; lia
                             | lma_szw_small; first [ lma_zw_solve | do 2 f_equal; lia ] ] |]
      end.
    2: lazymatch goal with
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ /\ _ =>
          split; [ let A := fresh "A" in symex_reg lmpA_HR r as A; unfold F1 in A; rewrite A;
                   rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_limit_eq, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_chain_eq by lia; rewrite ?wb_get by lia;
                   try first [ lma_zw_solve | f_equal; ltb_tf; zlit_logic; lia | do 2 f_equal; lia
                             | lma_szw_small; first [ lma_zw_solve | do 2 f_equal; lia ] ] |]
      end.
    2: lazymatch goal with
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ /\ _ =>
          split; [ let A := fresh "A" in symex_reg lmpA_HR r as A; unfold F1 in A; rewrite A;
                   rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_limit_eq, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_chain_eq by lia; rewrite ?wb_get by lia;
                   try first [ lma_zw_solve | f_equal; ltb_tf; zlit_logic; lia | do 2 f_equal; lia
                             | lma_szw_small; first [ lma_zw_solve | do 2 f_equal; lia ] ] |]
      end.
    2: lazymatch goal with
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ /\ _ =>
          split; [ let A := fresh "A" in symex_reg lmpA_HR r as A; unfold F1 in A; rewrite A;
                   rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_limit_eq, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_chain_eq by lia; rewrite ?wb_get by lia;
                   try first [ lma_zw_solve | f_equal; ltb_tf; zlit_logic; lia | do 2 f_equal; lia
                             | lma_szw_small; first [ lma_zw_solve | do 2 f_equal; lia ] ] |]
      end.
    2: lazymatch goal with
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ /\ _ =>
          split; [ let A := fresh "A" in symex_reg lmpA_HR r as A; unfold F1 in A; rewrite A;
                   rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_limit_eq, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_chain_eq by lia; rewrite ?wb_get by lia;
                   try first [ lma_zw_solve | f_equal; ltb_tf; zlit_logic; lia | do 2 f_equal; lia
                             | lma_szw_small; first [ lma_zw_solve | do 2 f_equal; lia ] ] |]
      end.
    2: lazymatch goal with
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ /\ _ =>
          split; [ let A := fresh "A" in symex_reg lmpA_HR r as A; unfold F1 in A; rewrite A;
                   rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_limit_eq, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_chain_eq by lia; rewrite ?wb_get by lia;
                   try first [ lma_zw_solve | f_equal; ltb_tf; zlit_logic; lia | do 2 f_equal; lia
                             | lma_szw_small; first [ lma_zw_solve | do 2 f_equal; lia ] ] |]
      end.
    2: lazymatch goal with
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ /\ _ =>
          split; [ let A := fresh "A" in symex_reg lmpA_HR r as A; unfold F1 in A; rewrite A;
                   rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_limit_eq, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_chain_eq by lia; rewrite ?wb_get by lia;
                   try first [ lma_zw_solve | f_equal; ltb_tf; zlit_logic; lia | do 2 f_equal; lia
                             | lma_szw_small; first [ lma_zw_solve | do 2 f_equal; lia ] ] |]
      end.
    2: lazymatch goal with
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ /\ _ =>
          split; [ let A := fresh "A" in symex_reg lmpA_HR r as A; unfold F1 in A; rewrite A;
                   rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_limit_eq, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_chain_eq by lia; rewrite ?wb_get by lia;
                   try first [ lma_zw_solve | f_equal; ltb_tf; zlit_logic; lia | do 2 f_equal; lia
                             | lma_szw_small; first [ lma_zw_solve | do 2 f_equal; lia ] ] |]
      end.
    2: lazymatch goal with
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ /\ _ =>
          split; [ let A := fresh "A" in symex_reg lmpA_HR r as A; unfold F1 in A; rewrite A;
                   rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_limit_eq, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_chain_eq by lia; rewrite ?wb_get by lia;
                   try first [ lma_zw_solve | f_equal; ltb_tf; zlit_logic; lia | do 2 f_equal; lia
                             | lma_szw_small; first [ lma_zw_solve | do 2 f_equal; lia ] ] |]
      end.
    2: lazymatch goal with
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ /\ _ =>
          split; [ let A := fresh "A" in symex_reg lmpA_HR r as A; unfold F1 in A; rewrite A;
                   rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_limit_eq, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Lmatch6u_run.lm_chain_eq by lia; rewrite ?wb_get by lia;
                   try first [ lma_zw_solve | f_equal; ltb_tf; zlit_logic; lia | do 2 f_equal; lia
                             | lma_szw_small; first [ lma_zw_solve | do 2 f_equal; lia ] ] |]
      end.
    2: lma_fr_weak lmpA_Hfr.
    lazymatch goal with Hms' : mstepsF _ _ _ (mkst _ _ _ _) |- _ => clear lmpA_HR lmpA_Hfr Hms' end;
      repeat match goal with H : inv_ok _ _ _ _ |- _ => clear H end.
    unfold LINVa, LFa; rewrite Enice.
    cbn [a1 a8 a9 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 svA_of].
    split; [agree_chain|].
    repeat match goal with |- _ /\ _ => split end.
    1: first [ solve [frame_cells] | solve [repeat apply mapped_wbytes; assumption] | intros x Hx; repeat apply wbytes_grows; exact Hx ].
    1: first [ solve [frame_cells] | solve [repeat apply mapped_wbytes; assumption] | intros x Hx; repeat apply wbytes_grows; exact Hx ].
    1: first [ solve [frame_cells] | solve [repeat apply mapped_wbytes; assumption] | intros x Hx; repeat apply wbytes_grows; exact Hx ].
    1: first [ solve [frame_cells] | solve [repeat apply mapped_wbytes; assumption] | intros x Hx; repeat apply wbytes_grows; exact Hx ].
    1: first [ solve [frame_cells] | solve [repeat apply mapped_wbytes; assumption] | intros x Hx; repeat apply wbytes_grows; exact Hx ].
    1: first [ solve [frame_cells] | solve [repeat apply mapped_wbytes; assumption] | intros x Hx; repeat apply wbytes_grows; exact Hx ].
    1: first [ solve [frame_cells] | solve [repeat apply mapped_wbytes; assumption] | intros x Hx; repeat apply wbytes_grows; exact Hx ].
    1: first [ solve [frame_cells] | solve [repeat apply mapped_wbytes; assumption] | intros x Hx; repeat apply wbytes_grows; exact Hx ].
    1: first [ solve [frame_cells] | solve [repeat apply mapped_wbytes; assumption] | intros x Hx; repeat apply wbytes_grows; exact Hx ].
    1: first [ solve [frame_cells] | solve [repeat apply mapped_wbytes; assumption] | intros x Hx; repeat apply wbytes_grows; exact Hx ].
    1: first [ solve [frame_cells] | solve [repeat apply mapped_wbytes; assumption] | intros x Hx; repeat apply wbytes_grows; exact Hx ].
    1: first [ solve [frame_cells] | solve [repeat apply mapped_wbytes; assumption] | intros x Hx; repeat apply wbytes_grows; exact Hx ].
    1: first [ solve [frame_cells] | solve [repeat apply mapped_wbytes; assumption] | intros x Hx; repeat apply wbytes_grows; exact Hx ].
    1: first [ solve [frame_cells] | solve [repeat apply mapped_wbytes; assumption] | intros x Hx; repeat apply wbytes_grows; exact Hx ].
    1: first [ solve [frame_cells] | solve [repeat apply mapped_wbytes; assumption] | intros x Hx; repeat apply wbytes_grows; exact Hx ].
    1: first [ solve [frame_cells] | solve [repeat apply mapped_wbytes; assumption] | intros x Hx; repeat apply wbytes_grows; exact Hx ].
    1: first [ solve [frame_cells] | solve [repeat apply mapped_wbytes; assumption] | intros x Hx; repeat apply wbytes_grows; exact Hx ].
    1: first [ solve [frame_cells] | solve [repeat apply mapped_wbytes; assumption] | intros x Hx; repeat apply wbytes_grows; exact Hx ].
    1: first [ solve [frame_cells] | solve [repeat apply mapped_wbytes; assumption] | intros x Hx; repeat apply wbytes_grows; exact Hx ].
    1: first [ solve [frame_cells] | solve [repeat apply mapped_wbytes; assumption] | intros x Hx; repeat apply wbytes_grows; exact Hx ].
    1: first [ solve [frame_cells] | solve [repeat apply mapped_wbytes; assumption] | intros x Hx; repeat apply wbytes_grows; exact Hx ].
Qed.

Lemma prologue_stepA : forall regs cur,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw cur -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sp -> 0 <= cur < 2 ^ 31 -> 1 <= strstart ->
  let pl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev_length ds in
  let mc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_max_chain_length ds in
  let chain := if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_good_match ds <=? pl then Z.shiftr mc 2 else mc in
  let limit := if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_size ds - 262 <? strstart then strstart - (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_size ds - 262) else 0 in
  exists R M,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match) : word) mem OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x25c)) : word) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ LINVa M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_match_start ds) (svA_of regs)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + strstart) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 7 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw PV
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + pl - 1)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw chain
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pl /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 13 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + strstart + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2147450880
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.lxor W (-1)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + pl))
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-3)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((W + strstart) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw W
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((W + strstart + 1) / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_mask ds) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 30 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw limit /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 31 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + strstart + 258)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (sp - 160)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r pro_clobA = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HPV HS HS8 HW Hchain Hdisj_SW Hdisj_spS Hdisj_spW Hgood Hlook Hmap_S Hmap_sp Hnice Hpl Hsc Hstr Hwin Hwm Hwsz wb_get.
  intros regs cur H10 H11 H2 Hcur Hst1.
  destruct (Z_lt_le_dec (ds_nice_match ds) (ds_lookahead ds)) as [C|C]; [exact (prologue_stepA_lt regs cur H10 H11 H2 Hcur Hst1 C) | exact (prologue_stepA_ge regs cur H10 H11 H2 Hcur Hst1 C)].
Qed.

End Walk.
End FXG.
