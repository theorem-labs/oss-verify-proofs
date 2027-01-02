(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate Lmatch6aB to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/Lmatch6u_run.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import LmatchApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Lmatch6aA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require L1SymSplitE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Lmatch6aBh.    
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

 
Local Ltac symex_read_hook ::= first [ sh_rd | lma_cells_rd ].

 
Lemma lma_ubs_ptr_offB : forall base off, 0 <= base -> 0 <= base + off < 2 ^ 64 -> -2147483648 <= off < 2147483648 ->
  Z.lxor (Z.lxor (if (base + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap 32 off) mod 2 ^ 64 <? base then 1 else 0)
                 (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap 32 off) <? 0 then 1 else 0)) 1 <> 0.
Proof.
  intros base off Hb Hs Ho. rewrite Z.add_comm. apply lma_ubs_ptr_off; lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section Walk.
Variables (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (mem : word -> option byte) (S sp : Z) (p : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.ds_ptrs) (ds : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) (ra : word).
Hypothesis HA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Lmatch6aA.LMA RNG mem S sp p ds ra.
Local Abbreviation W := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p).
Local Abbreviation PV := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p).
Local Abbreviation w := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds).
Local Abbreviation pv := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds).
Local Abbreviation WL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds)).
Local Abbreviation PL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds)).
Local Abbreviation strstart := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strstart ds).
Local Abbreviation strend := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strstart ds + 258).
 
Local Abbreviation LINV := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Lmatch6aA.LINVa mem S sp ds).

Let Hwb := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Lmatch6aA.lma_wb _ _ _ _ _ _ _ HA.
Let Hpb := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Lmatch6aA.lma_pb _ _ _ _ _ _ _ HA.
Let HS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Lmatch6aA.lma_S _ _ _ _ _ _ _ HA.
Let HW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Lmatch6aA.lma_W _ _ _ _ _ _ _ HA.
Let HPV := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Lmatch6aA.lma_PV _ _ _ _ _ _ _ HA.
Let Hdisj_spS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Lmatch6aA.lma_dspS _ _ _ _ _ _ _ HA.
Let Hdisj_spW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Lmatch6aA.lma_dspW _ _ _ _ _ _ _ HA.
Let Hdisj_spP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Lmatch6aA.lma_dspP _ _ _ _ _ _ _ HA.
Let Hdisj_SW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Lmatch6aA.lma_dSW _ _ _ _ _ _ _ HA.
Let Hdisj_SP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Lmatch6aA.lma_dSP _ _ _ _ _ _ _ HA.
Let Hstr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Lmatch6aA.lma_str _ _ _ _ _ _ _ HA.
Let Hwm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Lmatch6aA.lma_wm _ _ _ _ _ _ _ HA.

 
Lemma HRFb : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (sp - 160) 160.
Proof using HA. exact (lma_rf _ _ _ _ _ _ _ HA). Qed.
Lemma HRSb : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 5968.
Proof using HA. exact (lma_rS _ _ _ _ _ _ _ HA). Qed.
Lemma HRWb : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG W WL.
Proof using HA. exact (lma_rW _ _ _ _ _ _ _ HA). Qed.
Lemma HRPb : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG PV (2 * PL).
Proof using HA. exact (lma_rP _ _ _ _ _ _ _ HA). Qed.
Lemma HRIb : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo).
Proof using HA. exact (lma_ri _ _ _ _ _ _ _ HA). Qed.
Lemma HRSdb : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HS. apply lma_shz_rng_div; [lia | lia | exact (lma_rSs _ _ _ _ _ _ _ HA)]. Qed.
Lemma HRWdb : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (W / 2 ^ 3 + 2147450880) ((W + WL - 1) / 2 ^ 3 - W / 2 ^ 3 + 1).
Proof using HW Hstr. apply lma_shz_rng_div; [lia | lia | exact (lma_rWs _ _ _ _ _ _ _ HA)]. Qed.
Lemma HRPdb : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (PV / 2 ^ 3 + 2147450880) ((PV + 2 * PL - 1) / 2 ^ 3 - PV / 2 ^ 3 + 1).
Proof using HPV Hwm. apply lma_shz_rng_div; [lia | lia | exact (lma_rPs _ _ _ _ _ _ _ HA)]. Qed.

Local Ltac acc_by H := eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | try clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW; lia | try clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW; lia].
Local Ltac acc_div H := eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | try clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW; lia | first [ solve [ clear - RNG; lma_div_lia ] | try clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW; lma_div_lia ] ].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p] => acc_div HRPdb
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p] => acc_div HRWdb
      | _ => acc_div HRSdb
      end
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRFb
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p] => acc_by HRPb
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p] => acc_by HRWb
      | context [S] => acc_by HRSb
      | _ => acc_by HRIb
      end
  end.

 
Lemma LFa_disj_sh : forall P len, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng P len -> 0 < len ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Lmatch6aA.LFa S sp) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P len)).
Proof using HS.
  intros P len HP Hl y Hy Hin. unfold LFa in Hin. cbn [in_franges] in Hin.
  pose proof (lma_hi _ _ _ _ _ _ _ HA) as Hhi. pose proof (lma_aS _ _ _ _ _ _ _ HA) as AS.
  unfold LM_FRAME6a in Hhi.
  destruct Hin as [Hin|[Hin|[]]].
  - assert (AF : amem_rng (sp - 160) 160) by (unfold amem_rng; right; lia).
    exact (shadow_rng_apart (sp - 160) 160 P len AF HP Hl y Hy ltac:(cbn [in_franges]; left; exact Hin)).
  - assert (AM : amem_rng (S + 176) 4) by (unfold amem_rng, ds6a_SIZE in *; lia).
    exact (shadow_rng_apart (S + 176) 4 P len AM HP Hl y Hy ltac:(cbn [in_franges]; left; exact Hin)).
Qed.

Lemma LINV_shz : forall m ms sv, LINV m ms sv ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_SIZE /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m W WL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m PV (2 * PL).
Proof using HS Hstr Hwm.
  intros m ms sv (Hag & _).
  pose proof (lma_zS _ _ _ _ _ _ _ HA) as ZS. pose proof (lma_zW _ _ _ _ _ _ _ HA) as ZW.
  pose proof (lma_zP _ _ _ _ _ _ _ HA) as ZP.
  pose proof (lma_aS _ _ _ _ _ _ _ HA) as AS. pose proof (lma_aW _ _ _ _ _ _ _ HA) as AW.
  pose proof (lma_aP _ _ _ _ _ _ _ HA) as AP.
  split; [|split].
  - eapply shz0_agree; [exact Hag | apply LFa_disj_sh; [exact AS | unfold ds6a_SIZE; lia] | exact ZS].
  - eapply shz0_agree; [exact Hag | apply LFa_disj_sh; [exact AW | lia] | exact ZW].
  - eapply shz0_agree; [exact Hag | apply LFa_disj_sh; [exact AP | lia] | exact ZP].
Qed.

Lemma LINV_win : forall m ms sv, LINV m ms sv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m W 1 1 WL (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.wb w).
Proof using HW Hdisj_SW Hdisj_spW Hwb.
  intros m ms sv (Hag & _).
  assert (H0 : cells s6a_segs mem W 1 1 WL (wb w)).
  { intros i Hi. unfold wb. rewrite Z.mod_small by (apply Hwb; lia). exact (lma_win _ _ _ _ _ _ _ HA i Hi). }
  refine (cells_agree_out s6a_segs (LFa S sp) mem m W 1 1 WL (wb w) Hag _ _ _ _ H0); try lia.
  unfold LFa, LM_FRAME6a in *. apply disj_franges_cons; [lia|]. apply disj_franges_cons; [unfold ds6a_SIZE in *; lia|].
  apply disj_franges_nil.
Qed.

Lemma LINV_prev : forall m ms sv, LINV m ms sv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m PV 2 2 PL (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.pb pv).
Proof using HPV Hdisj_SP Hdisj_spP Hpb.
  intros m ms sv (Hag & _).
  assert (H0 : cells s6a_segs mem PV 2 2 PL (pb pv)).
  { intros i Hi. unfold pb. rewrite Z.mod_small by (apply Hpb; lia). exact (lma_prev _ _ _ _ _ _ _ HA i Hi). }
  refine (cells_agree_out s6a_segs (LFa S sp) mem m PV 2 2 PL (pb pv) Hag _ _ _ _ H0); try lia.
  unfold LFa, LM_FRAME6a in *. apply disj_franges_cons; [lia|]. apply disj_franges_cons; [unfold ds6a_SIZE in *; lia|].
  apply disj_franges_nil.
Qed.

Let F1 : nat -> Z -> Z := fun f => match f with 0%nat => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.wb w | _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.pb pv end.
Let HF0 : forall x, 0 <= F1 0%nat x < 256 := fun x => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.wb_range w x.
Let HF1 : forall x, 0 <= F1 1%nat x < 65536 := fun x => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.pb_range pv x.
Let wb_get : forall i, 0 <= i < WL -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.wb w i = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w i := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.wb_get w Hwb.
Let wb_eqI : forall i j, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w i = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w j -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.wb w i = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.wb w j := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.wb_eqI w.
Let wb_neI : forall i j, 0 <= i < WL -> 0 <= j < WL -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w i <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w j -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.wb w i <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.wb w j
  := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.wb_neI w Hwb.

Local Ltac side_closer :=
  first [ assumption
        | solve [ sh_rd ]
        | solve [ rewrite Z.mod_small by lia; sh_rd ]
        | solve [ symexF_acc ]
        | solve [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Lmatch6aA.lma_ubs_ptr_off; lia ]
        | solve [ apply lma_ubs_ptr_offB; lia ]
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

 


Definition lmBa : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [(0%nat, 256); (1%nat, 65536)] [] [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x334)); (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x6a4))]
      [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.AV (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33)) 0 1 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33);
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.AV (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34)) 0 1 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34));
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.AV (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ESx 32 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit (-1))))) 0 1 0
          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit (-1))));
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.AV (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37)) 0 1 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37)].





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
Local Ltac obF_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac obF_acc_pre :=    
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac lrunA dirs cur best se se1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A := fresh "A" in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst ?regs _ ?m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom] =>
  symexF s6a_segs lmBa 80%nat dirs
    [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0)]
    [(1, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37)); (11, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33); (12, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34); (8, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 38); (20, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 39);
     (13, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 1)); (17, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880); (18, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EXor (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit (-1)));
     (21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit (-1)); (22, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit (-3)); (24, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 40); (27, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 41); (26, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36);
     (2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 42) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit (-160)))]
    [(33%nat, 2 ^ 31); (34%nat, 259); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 256); (39%nat, 256);
     (40%nat, 2 ^ 63); (41%nat, 2 ^ 63); (42%nat, 2 ^ 63 + 1)]
    NoRegions
    [0; cur; best; 0; W; strstart; se1; se; (W + strstart) / 2 ^ 3 + 2147450880;
     (W + strstart + 1) / 2 ^ 3 + 2147450880; sp] NoVals F1 F0' RNG
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x25c)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) R HR Hfr Hms;
  try first
    [ side_closer
    | lazymatch goal with Hms' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst ?R' _ _ _) |- _ =>
        exists R'; split; [exact Hms'|];
        split; [ first [ intros; discriminate
                       | intros _; repeat split;
                         let A := fresh "A" in
                         lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr _ ?r = _ => symex_reg HR r as A; rewrite A end;
                         lma_zw_solve ] |];
        lma_fr_weak Hfr
      end ]
  end.


Local Ltac lrunA_open dirs cur best se se1 :=
  let R := fresh "R" in let HR := fresh "lrunA_HR" in let Hfr := fresh "lrunA_Hfr" in let Hms := fresh "Hms" in
  let A := fresh "A" in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst ?regs _ ?m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom] =>
  symexF_open s6a_segs lmBa 80%nat dirs
    [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0)]
    [(1, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37)); (11, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33); (12, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34); (8, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 38); (20, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 39);
     (13, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 1)); (17, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880); (18, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EXor (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit (-1)));
     (21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit (-1)); (22, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit (-3)); (24, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 40); (27, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 41); (26, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36);
     (2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 42) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit (-160)))]
    [(33%nat, 2 ^ 31); (34%nat, 259); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 256); (39%nat, 256);
     (40%nat, 2 ^ 63); (41%nat, 2 ^ 63); (42%nat, 2 ^ 63 + 1)]
    NoRegions
    [0; cur; best; 0; W; strstart; se1; se; (W + strstart) / 2 ^ 3 + 2147450880;
     (W + strstart + 1) / 2 ^ 3 + 2147450880; sp] NoVals F1 F0' RNG
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x25c)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end.
Local Ltac lrunA_side :=
  try first [ side_closer ].
Local Ltac lrunA_main HR Hfr :=
  lazymatch goal with Hms' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst ?R' _ _ _) |- _ =>
        exists R'; split; [exact Hms'|];
        split; [ first [ intros; discriminate
                       | intros _; repeat split;
                         let A := fresh "A" in
                         lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr _ ?r = _ => symex_reg HR r as A; rewrite A end;
                         lma_zw_solve ] |];
        lma_fr_weak Hfr
      end.



Definition lmCa : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [(0%nat, 256); (1%nat, 65536)] [] [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x334)); (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x5fc))]
      [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.AV (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35)) 0 1 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35));
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.AV (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35)) 0 1 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35))].

Local Ltac norm_idx :=
  repeat match goal with
  | |- context [?x + Zpos ?a + Zpos ?b] =>
      let c := eval vm_compute in (Zpos a + Zpos b) in
      replace (x + Zpos a + Zpos b) with (x + c) by lia
  end.

 
 
Local Ltac fls n :=
  lazymatch n with Datatypes.O => constr:(@nil bool) | Datatypes.S ?k => let t := fls k in constr:(false :: t) end.

Local Ltac crunA dirs k cur :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst ?regs _ ?m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom] =>
  symexF s6a_segs lmCa 160%nat dirs
    [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0);
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0);
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0)]
    [(1, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33)); (25, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35); (15, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34)); (17, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880);
     (21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit (-1)); (22, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit (-3))]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 2 ^ 31); (35%nat, 2 ^ 31)] NoRegions
    [W; strstart; cur; k] NoVals F1 F0' RNG
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x334)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) R HR Hfr Hms;
  try first
    [ side_closer
    | lazymatch goal with Hms' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst ?R' _ _ _) |- _ =>
        let A := fresh "A" in
        eexists R', _, _, _; split; [reflexivity|]; ltb_tf;
        split; [exact Hms'|];
        split; [first [intros; discriminate | intros _; symex_reg HR (25%bv : reg) as A; rewrite A; lma_zw_solve] |];
        split; [first [intros; discriminate | intros _; symex_reg HR (10%bv : reg) as A; rewrite A; lma_zw_solve] |];
        lma_fr_weak Hfr
      end ]
  end.


Local Ltac crunA_open dirs k cur :=
  let R := fresh "R" in let HR := fresh "crunA_HR" in let Hfr := fresh "crunA_Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst ?regs _ ?m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom] =>
  symexF_open s6a_segs lmCa 160%nat dirs
    [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0);
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0);
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0)]
    [(1, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33)); (25, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35); (15, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34)); (17, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880);
     (21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit (-1)); (22, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit (-3))]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 2 ^ 31); (35%nat, 2 ^ 31)] NoRegions
    [W; strstart; cur; k] NoVals F1 F0' RNG
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x334)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end.
Local Ltac crunA_side :=
  try first [ side_closer ].
Local Ltac crunA_main HR Hfr :=
  lazymatch goal with Hms' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst ?R' _ _ _) |- _ =>
        let A := fresh "A" in
        eexists R', _, _, _; split; [reflexivity|]; ltb_tf;
        split; [exact Hms'|];
        split; [first [intros; discriminate | intros _; symex_reg HR (25%bv : reg) as A; rewrite A; lma_zw_solve] |];
        split; [first [intros; discriminate | intros _; symex_reg HR (10%bv : reg) as A; rewrite A; lma_zw_solve] |];
        lma_fr_weak Hfr
      end.

Lemma body_stepA : forall regs m ms sv cur best se se1,
  LINV m ms sv ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + strstart) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw cur -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw best -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw se1 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw se -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + strstart + 1) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2147450880 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.lxor W (-1)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-1) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-3) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((W + strstart) / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((W + strstart + 1) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw W ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (sp - 160) ->
  1 <= cur < strstart -> 0 <= best <= 258 -> 0 <= se < 256 -> 0 <= se1 < 256 ->
  let rej := negb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + best) =? se)
             || negb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + best - 1) =? se1)
             || negb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w cur =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w strstart)
             || negb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + 1) =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + 1)) in
  exists R,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x25c)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if rej then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x6a4)) : word)
                   else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x334)) : word)) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ (rej = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + cur))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [10; 14; 15; 16; 25]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HS HW Hdisj_SW Hdisj_spW Hstr Hwm wb_get.
  intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Lmatch6aBh.body_stepA_h; eassumption.
Qed.

Lemma cmp_roundA_p1 : forall regs m ms sv k cur,
  LINV m ms sv ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + strstart) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw k -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + cur) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-1) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-3) ->
  0 <= k <= 248 -> 0 <= cur < strstart ->
  ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 3) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 4) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 4) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 5) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 5)) ->
  exists R sc' mt' (ok : bool),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateLz.lm_cmpk 8 w (strstart + k + 2) (cur + k + 2) = (sc', mt', ok)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x334)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if ok && (sc' <? strend) then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x334)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x5fc)) : word)) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ (ok && (sc' <? strend) = true -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (k + 8))
    /\ (ok && (sc' <? strend) = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + sc'))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [5; 6; 10; 14; 16; 19; 25; 29]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HS HW Hdisj_SW Hdisj_spW Hstr Hwm wb_neI.
  intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Lmatch6aBh.cmp_roundA_p1_h; eassumption.
Qed.

Lemma cmp_roundA_p2 : forall regs m ms sv k cur,
  LINV m ms sv ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + strstart) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw k -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + cur) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-1) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-3) ->
  0 <= k <= 248 -> 0 <= cur < strstart ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 3) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 4) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 4) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 5) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 5)) /\ ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 3) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 4) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 4) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 5) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 5) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 6) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 6) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 7) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 7)) ->
  exists R sc' mt' (ok : bool),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateLz.lm_cmpk 8 w (strstart + k + 2) (cur + k + 2) = (sc', mt', ok)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x334)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if ok && (sc' <? strend) then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x334)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x5fc)) : word)) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ (ok && (sc' <? strend) = true -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (k + 8))
    /\ (ok && (sc' <? strend) = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + sc'))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [5; 6; 10; 14; 16; 19; 25; 29]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HS HW Hdisj_SW Hdisj_spW Hstr Hwm wb_neI.
  intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Lmatch6aBh.cmp_roundA_p2_h; eassumption.
Qed.

Lemma cmp_roundA_p3 : forall regs m ms sv k cur,
  LINV m ms sv ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + strstart) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw k -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + cur) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-1) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-3) ->
  0 <= k <= 248 -> 0 <= cur < strstart ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 3) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 4) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 4) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 5) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 5) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 6) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 6) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 7) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 7)) /\ ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 3) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 4) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 4) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 5) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 5) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 6) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 6) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 7) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 7) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 8) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 8)) ->
  exists R sc' mt' (ok : bool),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateLz.lm_cmpk 8 w (strstart + k + 2) (cur + k + 2) = (sc', mt', ok)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x334)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if ok && (sc' <? strend) then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x334)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x5fc)) : word)) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ (ok && (sc' <? strend) = true -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (k + 8))
    /\ (ok && (sc' <? strend) = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + sc'))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [5; 6; 10; 14; 16; 19; 25; 29]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HS HW Hdisj_SW Hdisj_spW Hstr Hwm wb_neI.
  intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Lmatch6aBh.cmp_roundA_p3_h; eassumption.
Qed.

 
Lemma LINV_write_ms : forall m ms sv v,
  LINV m ms sv -> LINV (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 176)) (Z_to_le_bytes 4 v)) v sv.
Proof using HS Hdisj_spS.
  intros m ms sv v (Hag & Hms & C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27
                     & Cn & Cfl & Clk & Cmp & Hm1 & Hm2 & Hgr).
  pose proof (lma_hi _ _ _ _ _ _ _ HA) as Hhi. unfold LM_FRAME6a, HIGHMEM_LO in Hhi.
  pose proof Hdisj_spS as DspS. pose proof HS as HS'. unfold LM_FRAME6a in DspS.
  unfold LINVa, LFa. unfold ds6a_SIZE in *.
  split; [|split].
  - apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [exact Hag|].
    apply sub_franges_later. apply sub_franges_here; cbn; lia.
  - apply cell_write_same; cbn; lia.
  - repeat match goal with |- _ /\ _ => split end;
    try (apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; clear - DspS HS' Hhi; lia); assumption).
    + apply mapped_wbytes. exact Hm1.
    + apply mapped_wbytes. exact Hm2.
    + intros x Hx. apply wbytes_grows. exact (Hgr x Hx).
Qed.

Lemma cmp_roundA_p4 : forall regs m ms sv k cur,
  LINV m ms sv ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + strstart) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw k -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + cur) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-1) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-3) ->
  0 <= k <= 248 -> 0 <= cur < strstart ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 3) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 4) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 4) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 5) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 5) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 6) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 6) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 7) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 7) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 8) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 8)) /\ ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 3) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 4) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 4) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 5) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 5) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 6) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 6) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 7) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 7) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 8) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 8) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 9) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 9)) ->
  exists R sc' mt' (ok : bool),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateLz.lm_cmpk 8 w (strstart + k + 2) (cur + k + 2) = (sc', mt', ok)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x334)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if ok && (sc' <? strend) then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x334)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x5fc)) : word)) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ (ok && (sc' <? strend) = true -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (k + 8))
    /\ (ok && (sc' <? strend) = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + sc'))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [5; 6; 10; 14; 16; 19; 25; 29]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HS HW Hdisj_SW Hdisj_spW Hstr Hwm wb_neI.
  intros regs m ms sv k cur HI H1 H25 H15 H17 H21 H22 Hk Hcur CC0.
  pose proof (LINV_win m ms sv HI) as Hcw.
  destruct (LINV_shz m ms sv HI) as (ZS & ZW & ZP).
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  pose proof (lma_aW _ _ _ _ _ _ _ HA) as AW. unfold amem_rng, SHB, HIGHMEM_LO in AW.
  pose proof HW as HW'. pose proof Hstr as Hstr'.
  clear HI wb_get ZS ZP.
  cbn [lm_cmpk]. norm_idx.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 3)) (arr_get w (cur + k + 3))) as [E1|N1].
  2: { exfalso; clear - CC0 N1; tauto. }
  pose proof (wb_eqI _ _ E1) as Ew1.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 4)) (arr_get w (cur + k + 4))) as [E2|N2].
  2: { exfalso; clear - CC0 N2; tauto. }
  pose proof (wb_eqI _ _ E2) as Ew2.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 5)) (arr_get w (cur + k + 5))) as [E3|N3].
  2: { exfalso; clear - CC0 N3; tauto. }
  pose proof (wb_eqI _ _ E3) as Ew3.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 6)) (arr_get w (cur + k + 6))) as [E4|N4].
  2: { exfalso; clear - CC0 N4; tauto. }
  pose proof (wb_eqI _ _ E4) as Ew4.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 7)) (arr_get w (cur + k + 7))) as [E5|N5].
  2: { exfalso; clear - CC0 N5; tauto. }
  pose proof (wb_eqI _ _ E5) as Ew5.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 8)) (arr_get w (cur + k + 8))) as [E6|N6].
  2: { exfalso; clear - CC0 N6; tauto. }
  pose proof (wb_eqI _ _ E6) as Ew6.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 9)) (arr_get w (cur + k + 9))) as [E7|N7].
  2: { pose proof (wb_neI (strstart + k + 9) (cur + k + 9) ltac:(lia) ltac:(lia) N7) as Nw7.
       let d := fls 34%nat in let dl := eval cbv in (d ++ [true]) in crunA_open dl k cur.
       6: obF_acc_pre. 33: (try symexF_acc; crunA_side). 32: (try symexF_acc; crunA_side).
       31: (try symexF_acc; crunA_side). 30: (try symexF_acc; crunA_side). 29: (try symexF_acc; crunA_side).
       28: (try symexF_acc; crunA_side). 27: (try symexF_acc; crunA_side). 26: (try symexF_acc; crunA_side).
       25: (try symexF_acc; crunA_side). 24: (try symexF_acc; crunA_side). 23: (try symexF_acc; crunA_side).
       22: (try symexF_acc; crunA_side). 21: (try symexF_acc; crunA_side). 20: (try symexF_acc; crunA_side).
       19: (try symexF_acc; crunA_side). 18: (try symexF_acc; crunA_side). 17: (try symexF_acc; crunA_side).
       16: (try symexF_acc; crunA_side). 15: (try symexF_acc; crunA_side). 14: (try symexF_acc; crunA_side).
       13: (try symexF_acc; crunA_side). 12: (try symexF_acc; crunA_side). 11: (try symexF_acc; crunA_side).
       10: (try symexF_acc; crunA_side). 9: (try symexF_acc; crunA_side). 8: (try symexF_acc; crunA_side).
       7: (try symexF_acc; crunA_side). 6: (try symexF_acc; crunA_side). 5: (clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW; L1SymSplitE1.l1sx_cut_sok).
       20: (L1SymSplitE1.l1sx_go; crunA_side). 19: (L1SymSplitE1.l1sx_go; crunA_side).
       18: (L1SymSplitE1.l1sx_go; crunA_side). 17: (L1SymSplitE1.l1sx_go; crunA_side).
       16: (L1SymSplitE1.l1sx_go; crunA_side). 15: (L1SymSplitE1.l1sx_go; crunA_side).
       14: (L1SymSplitE1.l1sx_go; crunA_side). 13: (L1SymSplitE1.l1sx_go; crunA_side).
       12: (L1SymSplitE1.l1sx_go; crunA_side). 11: (L1SymSplitE1.l1sx_go; crunA_side).
       10: (L1SymSplitE1.l1sx_go; crunA_side). 9: (L1SymSplitE1.l1sx_go; crunA_side).
       8: (L1SymSplitE1.l1sx_go; crunA_side). 7: (L1SymSplitE1.l1sx_go; crunA_side).
       6: (L1SymSplitE1.l1sx_go; crunA_side). 5: (L1SymSplitE1.l1sx_go; crunA_side).
       4: ((clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW; L1SymSplitE1.l1sx_ob_fb); crunA_side). 3: ((clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW; L1SymSplitE1.l1sx_ob_vb); crunA_side).
       2: ((clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW; L1SymSplitE1.l1sx_ob_pins); crunA_side). 1: ((clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW; L1SymSplitE1.l1sx_ob_sc); crunA_side).
       clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW.
       crunA_main crunA_HR crunA_Hfr. }
  pose proof (wb_eqI _ _ E7) as Ew7.
  exfalso; clear - CC0 E1 E2 E3 E4 E5 E6 E7; tauto.
Qed.

Lemma cmp_roundA_p5 : forall regs m ms sv k cur,
  LINV m ms sv ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + strstart) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw k -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + cur) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-1) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-3) ->
  0 <= k <= 248 -> 0 <= cur < strstart ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 3) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 4) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 4) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 5) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 5) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 6) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 6) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 7) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 7) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 8) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 8) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 9) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 9)) /\ ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 3) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 4) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 4) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 5) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 5) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 6) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 6) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 7) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 7) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 8) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 8) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 9) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 9) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 10) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 10)) ->
  exists R sc' mt' (ok : bool),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateLz.lm_cmpk 8 w (strstart + k + 2) (cur + k + 2) = (sc', mt', ok)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x334)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if ok && (sc' <? strend) then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x334)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x5fc)) : word)) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ (ok && (sc' <? strend) = true -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (k + 8))
    /\ (ok && (sc' <? strend) = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + sc'))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [5; 6; 10; 14; 16; 19; 25; 29]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HS HW Hdisj_SW Hdisj_spW Hstr Hwm wb_neI.
  intros regs m ms sv k cur HI H1 H25 H15 H17 H21 H22 Hk Hcur CC0.
  pose proof (LINV_win m ms sv HI) as Hcw.
  destruct (LINV_shz m ms sv HI) as (ZS & ZW & ZP).
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  pose proof (lma_aW _ _ _ _ _ _ _ HA) as AW. unfold amem_rng, SHB, HIGHMEM_LO in AW.
  pose proof HW as HW'. pose proof Hstr as Hstr'.
  clear HI wb_get ZS ZP.
  cbn [lm_cmpk]. norm_idx.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 3)) (arr_get w (cur + k + 3))) as [E1|N1].
  2: { exfalso; clear - CC0 N1; tauto. }
  pose proof (wb_eqI _ _ E1) as Ew1.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 4)) (arr_get w (cur + k + 4))) as [E2|N2].
  2: { exfalso; clear - CC0 N2; tauto. }
  pose proof (wb_eqI _ _ E2) as Ew2.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 5)) (arr_get w (cur + k + 5))) as [E3|N3].
  2: { exfalso; clear - CC0 N3; tauto. }
  pose proof (wb_eqI _ _ E3) as Ew3.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 6)) (arr_get w (cur + k + 6))) as [E4|N4].
  2: { exfalso; clear - CC0 N4; tauto. }
  pose proof (wb_eqI _ _ E4) as Ew4.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 7)) (arr_get w (cur + k + 7))) as [E5|N5].
  2: { exfalso; clear - CC0 N5; tauto. }
  pose proof (wb_eqI _ _ E5) as Ew5.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 8)) (arr_get w (cur + k + 8))) as [E6|N6].
  2: { exfalso; clear - CC0 N6; tauto. }
  pose proof (wb_eqI _ _ E6) as Ew6.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 9)) (arr_get w (cur + k + 9))) as [E7|N7].
  2: { exfalso; clear - CC0 N7; tauto. }
  pose proof (wb_eqI _ _ E7) as Ew7.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 10)) (arr_get w (cur + k + 10))) as [E8|N8].
  2: { pose proof (wb_neI (strstart + k + 10) (cur + k + 10) ltac:(lia) ltac:(lia) N8) as Nw8.
       let d := fls 39%nat in let dl := eval cbv in (d ++ [true]) in crunA_open dl k cur.
       6: obF_acc_pre. 37: (try symexF_acc; crunA_side). 36: (try symexF_acc; crunA_side).
       35: (try symexF_acc; crunA_side). 34: (try symexF_acc; crunA_side). 33: (try symexF_acc; crunA_side).
       32: (try symexF_acc; crunA_side). 31: (try symexF_acc; crunA_side). 30: (try symexF_acc; crunA_side).
       29: (try symexF_acc; crunA_side). 28: (try symexF_acc; crunA_side). 27: (try symexF_acc; crunA_side).
       26: (try symexF_acc; crunA_side). 25: (try symexF_acc; crunA_side). 24: (try symexF_acc; crunA_side).
       23: (try symexF_acc; crunA_side). 22: (try symexF_acc; crunA_side). 21: (try symexF_acc; crunA_side).
       20: (try symexF_acc; crunA_side). 19: (try symexF_acc; crunA_side). 18: (try symexF_acc; crunA_side).
       17: (try symexF_acc; crunA_side). 16: (try symexF_acc; crunA_side). 15: (try symexF_acc; crunA_side).
       14: (try symexF_acc; crunA_side). 13: (try symexF_acc; crunA_side). 12: (try symexF_acc; crunA_side).
       11: (try symexF_acc; crunA_side). 10: (try symexF_acc; crunA_side). 9: (try symexF_acc; crunA_side).
       8: (try symexF_acc; crunA_side). 7: (try symexF_acc; crunA_side). 6: (try symexF_acc; crunA_side).
       5: (clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW; L1SymSplitE1.l1sx_cut_sok). 22: (L1SymSplitE1.l1sx_go; crunA_side). 21: (L1SymSplitE1.l1sx_go; crunA_side).
       20: (L1SymSplitE1.l1sx_go; crunA_side). 19: (L1SymSplitE1.l1sx_go; crunA_side).
       18: (L1SymSplitE1.l1sx_go; crunA_side). 17: (L1SymSplitE1.l1sx_go; crunA_side).
       16: (L1SymSplitE1.l1sx_go; crunA_side). 15: (L1SymSplitE1.l1sx_go; crunA_side).
       14: (L1SymSplitE1.l1sx_go; crunA_side). 13: (L1SymSplitE1.l1sx_go; crunA_side).
       12: (L1SymSplitE1.l1sx_go; crunA_side). 11: (L1SymSplitE1.l1sx_go; crunA_side).
       10: (L1SymSplitE1.l1sx_go; crunA_side). 9: (L1SymSplitE1.l1sx_go; crunA_side).
       8: (L1SymSplitE1.l1sx_go; crunA_side). 7: (L1SymSplitE1.l1sx_go; crunA_side).
       6: (L1SymSplitE1.l1sx_go; crunA_side). 5: (L1SymSplitE1.l1sx_go; crunA_side).
       4: ((clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW; L1SymSplitE1.l1sx_ob_fb); crunA_side). 3: ((clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW; L1SymSplitE1.l1sx_ob_vb); crunA_side).
       2: ((clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW; L1SymSplitE1.l1sx_ob_pins); crunA_side). 1: ((clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW; L1SymSplitE1.l1sx_ob_sc); crunA_side).
       clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW.
       crunA_main crunA_HR crunA_Hfr. }
  pose proof (wb_eqI _ _ E8) as Ew8.
  exfalso; clear - CC0 E1 E2 E3 E4 E5 E6 E7 E8; tauto.
Qed.

Lemma cmp_roundA_p6 : forall regs m ms sv k cur,
  LINV m ms sv ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + strstart) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw k -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + cur) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-1) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-3) ->
  0 <= k <= 248 -> 0 <= cur < strstart ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 3) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 4) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 4) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 5) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 5) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 6) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 6) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 7) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 7) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 8) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 8) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 9) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 9) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (strstart + k + 10) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get w (cur + k + 10)) ->
  exists R sc' mt' (ok : bool),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateLz.lm_cmpk 8 w (strstart + k + 2) (cur + k + 2) = (sc', mt', ok)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x334)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if ok && (sc' <? strend) then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x334)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x5fc)) : word)) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ (ok && (sc' <? strend) = true -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (k + 8))
    /\ (ok && (sc' <? strend) = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + sc'))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [5; 6; 10; 14; 16; 19; 25; 29]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HS HW Hdisj_SW Hdisj_spW Hstr Hwm wb_neI.
  intros regs m ms sv k cur HI H1 H25 H15 H17 H21 H22 Hk Hcur CC0.
  pose proof (LINV_win m ms sv HI) as Hcw.
  destruct (LINV_shz m ms sv HI) as (ZS & ZW & ZP).
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  pose proof (lma_aW _ _ _ _ _ _ _ HA) as AW. unfold amem_rng, SHB, HIGHMEM_LO in AW.
  pose proof HW as HW'. pose proof Hstr as Hstr'.
  clear HI wb_get ZS ZP.
  cbn [lm_cmpk]. norm_idx.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 3)) (arr_get w (cur + k + 3))) as [E1|N1].
  2: { exfalso; clear - CC0 N1; tauto. }
  pose proof (wb_eqI _ _ E1) as Ew1.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 4)) (arr_get w (cur + k + 4))) as [E2|N2].
  2: { exfalso; clear - CC0 N2; tauto. }
  pose proof (wb_eqI _ _ E2) as Ew2.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 5)) (arr_get w (cur + k + 5))) as [E3|N3].
  2: { exfalso; clear - CC0 N3; tauto. }
  pose proof (wb_eqI _ _ E3) as Ew3.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 6)) (arr_get w (cur + k + 6))) as [E4|N4].
  2: { exfalso; clear - CC0 N4; tauto. }
  pose proof (wb_eqI _ _ E4) as Ew4.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 7)) (arr_get w (cur + k + 7))) as [E5|N5].
  2: { exfalso; clear - CC0 N5; tauto. }
  pose proof (wb_eqI _ _ E5) as Ew5.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 8)) (arr_get w (cur + k + 8))) as [E6|N6].
  2: { exfalso; clear - CC0 N6; tauto. }
  pose proof (wb_eqI _ _ E6) as Ew6.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 9)) (arr_get w (cur + k + 9))) as [E7|N7].
  2: { exfalso; clear - CC0 N7; tauto. }
  pose proof (wb_eqI _ _ E7) as Ew7.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 10)) (arr_get w (cur + k + 10))) as [E8|N8].
  2: { exfalso; clear - CC0 N8; tauto. }
  pose proof (wb_eqI _ _ E8) as Ew8.
  destruct (Z_lt_le_dec (k + 10) 258) as [L|L].
  - let d := fls 40%nat in let dl := eval cbv in (d ++ [true]) in crunA_open dl k cur.
    6: obF_acc_pre. 37: (try symexF_acc; crunA_side). 36: (try symexF_acc; crunA_side).
    35: (try symexF_acc; crunA_side). 34: (try symexF_acc; crunA_side). 33: (try symexF_acc; crunA_side).
    32: (try symexF_acc; crunA_side). 31: (try symexF_acc; crunA_side). 30: (try symexF_acc; crunA_side).
    29: (try symexF_acc; crunA_side). 28: (try symexF_acc; crunA_side). 27: (try symexF_acc; crunA_side).
    26: (try symexF_acc; crunA_side). 25: (try symexF_acc; crunA_side). 24: (try symexF_acc; crunA_side).
    23: (try symexF_acc; crunA_side). 22: (try symexF_acc; crunA_side). 21: (try symexF_acc; crunA_side).
    20: (try symexF_acc; crunA_side). 19: (try symexF_acc; crunA_side). 18: (try symexF_acc; crunA_side).
    17: (try symexF_acc; crunA_side). 16: (try symexF_acc; crunA_side). 15: (try symexF_acc; crunA_side).
    14: (try symexF_acc; crunA_side). 13: (try symexF_acc; crunA_side). 12: (try symexF_acc; crunA_side).
    11: (try symexF_acc; crunA_side). 10: (try symexF_acc; crunA_side). 9: (try symexF_acc; crunA_side).
    8: (try symexF_acc; crunA_side). 7: (try symexF_acc; crunA_side). 6: (try symexF_acc; crunA_side).
    5: (clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW; L1SymSplitE1.l1sx_cut_sok). 22: (L1SymSplitE1.l1sx_go; crunA_side). 21: (L1SymSplitE1.l1sx_go; crunA_side).
    20: (L1SymSplitE1.l1sx_go; crunA_side). 19: (L1SymSplitE1.l1sx_go; crunA_side).
    18: (L1SymSplitE1.l1sx_go; crunA_side). 17: (L1SymSplitE1.l1sx_go; crunA_side).
    16: (L1SymSplitE1.l1sx_go; crunA_side). 15: (L1SymSplitE1.l1sx_go; crunA_side).
    14: (L1SymSplitE1.l1sx_go; crunA_side). 13: (L1SymSplitE1.l1sx_go; crunA_side).
    12: (L1SymSplitE1.l1sx_go; crunA_side). 11: (L1SymSplitE1.l1sx_go; crunA_side).
    10: (L1SymSplitE1.l1sx_go; crunA_side). 9: (L1SymSplitE1.l1sx_go; crunA_side).
    8: (L1SymSplitE1.l1sx_go; crunA_side). 7: (L1SymSplitE1.l1sx_go; crunA_side).
    6: (L1SymSplitE1.l1sx_go; crunA_side). 5: (L1SymSplitE1.l1sx_go; crunA_side).
    4: ((clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW; L1SymSplitE1.l1sx_ob_fb); crunA_side). 3: ((clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW; L1SymSplitE1.l1sx_ob_vb); crunA_side).
    2: ((clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW; L1SymSplitE1.l1sx_ob_pins); crunA_side). 1: ((clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW; L1SymSplitE1.l1sx_ob_sc); crunA_side).
    clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW.
    crunA_main crunA_HR crunA_Hfr.
  - let d := fls 41%nat in crunA_open d k cur.
    6: obF_acc_pre. 37: (try symexF_acc; crunA_side). 36: (try symexF_acc; crunA_side).
    35: (try symexF_acc; crunA_side). 34: (try symexF_acc; crunA_side). 33: (try symexF_acc; crunA_side).
    32: (try symexF_acc; crunA_side). 31: (try symexF_acc; crunA_side). 30: (try symexF_acc; crunA_side).
    29: (try symexF_acc; crunA_side). 28: (try symexF_acc; crunA_side). 27: (try symexF_acc; crunA_side).
    26: (try symexF_acc; crunA_side). 25: (try symexF_acc; crunA_side). 24: (try symexF_acc; crunA_side).
    23: (try symexF_acc; crunA_side). 22: (try symexF_acc; crunA_side). 21: (try symexF_acc; crunA_side).
    20: (try symexF_acc; crunA_side). 19: (try symexF_acc; crunA_side). 18: (try symexF_acc; crunA_side).
    17: (try symexF_acc; crunA_side). 16: (try symexF_acc; crunA_side). 15: (try symexF_acc; crunA_side).
    14: (try symexF_acc; crunA_side). 13: (try symexF_acc; crunA_side). 12: (try symexF_acc; crunA_side).
    11: (try symexF_acc; crunA_side). 10: (try symexF_acc; crunA_side). 9: (try symexF_acc; crunA_side).
    8: (try symexF_acc; crunA_side). 7: (try symexF_acc; crunA_side). 6: (try symexF_acc; crunA_side).
    5: (clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW; L1SymSplitE1.l1sx_cut_sok). 22: (L1SymSplitE1.l1sx_go; crunA_side). 21: (L1SymSplitE1.l1sx_go; crunA_side).
    20: (L1SymSplitE1.l1sx_go; crunA_side). 19: (L1SymSplitE1.l1sx_go; crunA_side).
    18: (L1SymSplitE1.l1sx_go; crunA_side). 17: (L1SymSplitE1.l1sx_go; crunA_side).
    16: (L1SymSplitE1.l1sx_go; crunA_side). 15: (L1SymSplitE1.l1sx_go; crunA_side).
    14: (L1SymSplitE1.l1sx_go; crunA_side). 13: (L1SymSplitE1.l1sx_go; crunA_side).
    12: (L1SymSplitE1.l1sx_go; crunA_side). 11: (L1SymSplitE1.l1sx_go; crunA_side).
    10: (L1SymSplitE1.l1sx_go; crunA_side). 9: (L1SymSplitE1.l1sx_go; crunA_side).
    8: (L1SymSplitE1.l1sx_go; crunA_side). 7: (L1SymSplitE1.l1sx_go; crunA_side).
    6: (L1SymSplitE1.l1sx_go; crunA_side). 5: (L1SymSplitE1.l1sx_go; crunA_side).
    4: ((clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW; L1SymSplitE1.l1sx_ob_fb); crunA_side). 3: ((clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW; L1SymSplitE1.l1sx_ob_vb); crunA_side).
    2: ((clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW; L1SymSplitE1.l1sx_ob_pins); crunA_side). 1: ((clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW; L1SymSplitE1.l1sx_ob_sc); crunA_side).
    clear Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW.
    crunA_main crunA_HR crunA_Hfr.
Qed.

Lemma cmp_roundA : forall regs m ms sv k cur,
  LINV m ms sv ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + strstart) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw k -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + cur) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-1) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-3) ->
  0 <= k <= 248 -> 0 <= cur < strstart ->
  exists R sc' mt' (ok : bool),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateLz.lm_cmpk 8 w (strstart + k + 2) (cur + k + 2) = (sc', mt', ok)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x334)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if ok && (sc' <? strend) then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x334)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_longest_match + 0x5fc)) : word)) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ (ok && (sc' <? strend) = true -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (k + 8))
    /\ (ok && (sc' <? strend) = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + sc'))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [5; 6; 10; 14; 16; 19; 25; 29]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HS HW Hdisj_SW Hdisj_spW Hstr Hwm wb_neI.
  intros regs m ms sv k cur HI H1 H25 H15 H17 H21 H22 Hk Hcur.
  destruct (Z.eq_dec (arr_get w (strstart + k + 3)) (arr_get w (cur + k + 3))) as [D1|D1]; [| apply (cmp_roundA_p1 regs m ms sv k cur HI H1 H25 H15 H17 H21 H22 Hk Hcur); clear - D1; tauto].
  destruct (Z.eq_dec (arr_get w (strstart + k + 4)) (arr_get w (cur + k + 4))) as [D2|D2]; [| apply (cmp_roundA_p1 regs m ms sv k cur HI H1 H25 H15 H17 H21 H22 Hk Hcur); clear - D1 D2; tauto].
  destruct (Z.eq_dec (arr_get w (strstart + k + 5)) (arr_get w (cur + k + 5))) as [D3|D3]; [| apply (cmp_roundA_p1 regs m ms sv k cur HI H1 H25 H15 H17 H21 H22 Hk Hcur); clear - D1 D2 D3; tauto].
  destruct (Z.eq_dec (arr_get w (strstart + k + 6)) (arr_get w (cur + k + 6))) as [D4|D4]; [| apply (cmp_roundA_p2 regs m ms sv k cur HI H1 H25 H15 H17 H21 H22 Hk Hcur); clear - D1 D2 D3 D4; tauto].
  destruct (Z.eq_dec (arr_get w (strstart + k + 7)) (arr_get w (cur + k + 7))) as [D5|D5]; [| apply (cmp_roundA_p2 regs m ms sv k cur HI H1 H25 H15 H17 H21 H22 Hk Hcur); clear - D1 D2 D3 D4 D5; tauto].
  destruct (Z.eq_dec (arr_get w (strstart + k + 8)) (arr_get w (cur + k + 8))) as [D6|D6]; [| apply (cmp_roundA_p3 regs m ms sv k cur HI H1 H25 H15 H17 H21 H22 Hk Hcur); clear - D1 D2 D3 D4 D5 D6; tauto].
  destruct (Z.eq_dec (arr_get w (strstart + k + 9)) (arr_get w (cur + k + 9))) as [D7|D7]; [| apply (cmp_roundA_p4 regs m ms sv k cur HI H1 H25 H15 H17 H21 H22 Hk Hcur); clear - D1 D2 D3 D4 D5 D6 D7; tauto].
  destruct (Z.eq_dec (arr_get w (strstart + k + 10)) (arr_get w (cur + k + 10))) as [D8|D8]; [| apply (cmp_roundA_p5 regs m ms sv k cur HI H1 H25 H15 H17 H21 H22 Hk Hcur); clear - D1 D2 D3 D4 D5 D6 D7 D8; tauto].
  apply (cmp_roundA_p6 regs m ms sv k cur HI H1 H25 H15 H17 H21 H22 Hk Hcur); clear - D1 D2 D3 D4 D5 D6 D7 D8; tauto.
Qed.

End Walk.
End FXG.
