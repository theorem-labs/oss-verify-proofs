(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DGzA_BE to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6S/DeflKit6.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate DeflateGz LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflBlkApi6aE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZsPtrsZin0S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflKit6aE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflKitA6aE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflKitF6aE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflStgAE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflChainA_ME. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflPreAE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DKitDAE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import CkNullF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflApiF6aE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DGzA_R0E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZChkAdl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CkStmtF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CkZF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DGzA_1E. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DGzA_2E.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac symex_read_hook ::= sh_rd.
Lemma sh_top_leS : forall x, x <= 2 ^ 64 -> x / 2 ^ 3 + 2147450881 <= 2 ^ 64.
Proof. intros x Hx. assert (x / 2 ^ 3 <= 2 ^ 61) by (apply Z.div_le_upper_bound; lia). lia. Qed.
Lemma sh_bot_leS : forall x, 0 <= x -> 0 <= x / 2 ^ 3 + 2147450880.
Proof. intros x Hx. assert (0 <= x / 2 ^ 3) by (apply Z.div_pos; lia). lia. Qed.
#[local] Ltac symex_auto ::=
  try solve [ lazymatch goal with
              | |- ?x / 2 ^ 3 + 2147450881 <= 2 ^ 64 => apply (sh_top_leS x); lia
              | |- 0 <= ?x / 2 ^ 3 + 2147450880 => apply (sh_bot_leS x); lia
              end
            | assumption
            | reflexivity
            | (lazymatch goal with |- ?G => symex_arith_prop G end); lia
            | symex_ret_auto
            | symex_read_auto
            | symex_store_auto
            | symex_sok_auto
            | lia
            | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock).
Local Abbreviation strm := (p_strm p).
Local Abbreviation SP := (sp - 336).
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K DEFL_FR6a.
Hypothesis HF : DKF RNG K S sp p zp ds.
Hypothesis HKM : forall m', agree_out (ZRF K S sp p zp ds) mem m' -> (forall x, mem x <> None -> m' x <> None) ->
  AHEAPa L RNG st LB m'.
Hypothesis CRCNF : crc32_null_run6aF.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis HROMI : forall m, ROM m -> Mem.mem_inv s6a_segs m.
Hypothesis HKW : DEFL_FR6a + 96 + 4096 <= K.
Let HH : DKH ROM mem S p zp ds flush ra sp K DEFL_FR6a := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Let HL : ZRH6a K mem S sp p (zin0 zp) ds := ZRH6aE_L _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Let HI0 : arr_len (cs_input (ds_strm ds)) = 0 := ZRH6aE_I0 _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Local Abbreviation DI := (DeflKit6aE.DI ROM mem S p zp ds sp K DEFL_FR6a).
Local Abbreviation AF := (AF6a S p zp ds sp K DEFL_FR6a).
Local Abbreviation STMT := (dstg_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB).
Local Abbreviation DREG := (dregA S p flush sp).
Let FRf : rng RNG (sp - K) K := ltac:(eapply FRfD; eassumption).
Let FRi : rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) := ltac:(eapply FRiD; eassumption).
Let FRs : rng RNG S 5968 := ltac:(eapply FRsD; eassumption).
Let FRp : rng RNG (p_pending_buf p) (ds_lit_bufsize ds * 4) := ltac:(eapply FRpD; eassumption).
Let FRz : rng RNG strm 112 := ltac:(eapply FRzD; eassumption).
Let FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1) :=
  ltac:(eapply FRsdD; eassumption).
Let FRpd : rng RNG (p_pending_buf p / 2 ^ 3 + 2147450880)
             ((p_pending_buf p + ds_lit_bufsize ds * 4 - 1) / 2 ^ 3 - p_pending_buf p / 2 ^ 3 + 1) :=
  ltac:(eapply FRpdD; eassumption).
Let FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1) :=
  ltac:(eapply FRzdD; eassumption).
Let FRis : rng RNG (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo) := ltac:(eapply FRisD; eassumption).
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
Local Ltac shadow_num :=
  repeat match goal with |- context [shadow_of ?x] =>
    let v := eval vm_compute in (shadow_of x) in change (shadow_of x) with v end.
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | shadow_num; lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | shadow_num; div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | acc_by FRis]
      end
  end.
Local Ltac spill_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : rdn sg m (zw a) n = Some (Z_to_le_bytes n _) |- _ =>
          eapply symex_read_le; [exact H |];
          rewrite Z.mod_small; [reflexivity |];
          repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end;
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
      end
  end.
Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd zin0 zp_in zp_out] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.
Local Ltac apart_close :=
  lazymatch goal with |- _ \/ _ => idtac end;
  let A01 := fresh "A" in let A05 := fresh "A" in let A06 := fresh "A" in
  let A15 := fresh "A" in let A16 := fresh "A" in let A56 := fresh "A" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56; lia.
Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | first [ (keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                    | (change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ]
            | symexF_acc
            | spill_rd
            | apart_close ].
Local Ltac side_fast :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= 2 ^ 64 => first [ apply (sh_top_leS x); lia | side_closer ]
  | |- 0 <= ?x / 2 ^ 3 + 2147450880 => first [ apply (sh_bot_leS x); lia | side_closer ]
  | |- _ => side_closer
  end.
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCA in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_fast
  end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac reg1 HR Hfr :=
  first [ lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].
Local Ltac dreg_at HREG r v H := pose proof (HREG r v ltac:(cbn [dreg_of app In]; tauto)) as H.
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqD; [reflexivity | first [reflexivity | lia] | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqD; [lia | first [reflexivity | lia] | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 336, HB1 : sp - 336 + 336 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end ]);
  try assumption.
Local Ltac lia_nd0 := repeat match goal with H : _ \/ _ |- _ => clear H end; lia.
Local Ltac lia_nd := first [ lia_nd0 | lia ].
Local Ltac clear_band := repeat match goal with H : _ \/ _ |- _ =>
  match type of H with context [17594333495296] => clear H end end.
Local Ltac gzsc :=
  first [ reflexivity | (rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status; lia_nd0) | (rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status; clear_band; lia) | lia
        | rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status;
          lia
        | vm_compute; reflexivity ].
Local Ltac in_zrf :=
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; unfold ZRF, ds6_SIZE, zsl_SIZE; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; first [ (clear - Hx; lia) | lia_nd0 | (clear_band; lia) | lia ].
Local Ltac kit_side :=
  lazymatch goal with
  | |- DKHA _ _ _ _ _ _ _ _ _ _ _ => exact HA
  | |- DKF _ _ _ _ _ _ _ => exact HF
  | |- DeflKit6aE.DI _ _ _ _ _ _ _ _ _ _ _ _ => idtac
  | |- AF6a _ _ _ _ _ _ _ _ => idtac
  | |- FRMSD _ _ _ /\ _ => idtac
  | |- SPLD144 _ _ _ => idtac
  | |- forall x, _ <= x < _ -> in_franges _ x => in_zrf
  | |- _ <= _ \/ _ <= _ => rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; first [ lia_nd0 | (clear_band; lia) | lia ]
  | |- _ => first [ (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia_nd0) | gzsc | (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia) ]
  end.
Local Ltac af_chain := repeat (eapply AF_wbytes_ZD; kit_side).
Local Ltac fr_chain := repeat (eapply frame_keep3D; kit_side).
Local Ltac aparts :=
  let A01 := fresh "A01" in let A05 := fresh "A05" in let A06 := fresh "A06" in
  let A15 := fresh "A15" in let A16 := fresh "A16" in let A56 := fresh "A56" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
Variables (G E N C : Z) (gzh : gz_header).
Hypothesis HGX : gzx_cellsA mem G E N C gzh.
Hypothesis HGA : gzx_apartA S p zp ds sp K L G E N C gzh.
Hypothesis HGS : DeflPremA.gzx_shA mem RNG G E N C gzh.
Let FRg : rng RNG G 80 := ltac:(pose proof HGS as ((_ & _ & H & _) & _); exact H).
Let FRgd : rng RNG (G / 2 ^ 3 + 2147450880) ((G + 80 - 1) / 2 ^ 3 - G / 2 ^ 3 + 1) :=
  ltac:(pose proof HGS as ((_ & _ & _ & H) & _); pose proof HGX as (G0 & _);
        exact (wsr_divK RNG G 80 ltac:(lia) ltac:(lia) H)).
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [G] => eapply (rng_acc_litZ _ _ _ _ _ _ FRgd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | shadow_num; div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [G] => acc_by FRg
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | acc_by FRis]
      end
  end.
Local Ltac apart_closeB :=
  lazymatch goal with |- _ \/ _ => idtac end;
  first [ pose proof (DGS_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA); lia
        | match goal with H : 12 <= ds_lit_bufsize ds * 4 |- _ =>
            pose proof (DGP_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA ltac:(lia)); lia end
        | pose proof (DGZ_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA); lia
        | pose proof (DGF_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA
                        ltac:(pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA); unfold DEFL_FR6a in *; lia)); lia
        | let A := fresh "A" in apartF 1%nat 5%nat A; lia
        | let A := fresh "A" in apartF 0%nat 1%nat A; lia
        | let A := fresh "A" in apartF 0%nat 5%nat A; lia
        | let A := fresh "A" in apartF 0%nat 6%nat A; lia
        | let A := fresh "A" in apartF 1%nat 6%nat A; lia
        | let A := fresh "A" in apartF 5%nat 6%nat A; lia
        | aparts; lia ].
Local Ltac side_closerB :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | first [ (keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                    | (change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ]
            | symexF_acc
            | spill_rd
            | div_lia0
            | apart_closeB ].
Hypothesis HGd : ds_gzhead ds = G.
Definition dgCC : cfg :=
  CFG [] [] [EVar 1%nat]
      [(addr! (AddrAS.f_deflate + 0x1620)); (addr! (AddrAS.f_deflate + 0x14dc)); (addr! (AddrAS.f_deflate + 0x1468));
       (addr! (AddrAS.f_deflate + 0x1330)); (addr! (AddrAS.f_deflate + 0x2484)); (addr! (AddrAS.f_deflate + 0x259c));
       (addr! (AddrAS.f_deflate + 0x22d8)); (addr! (AddrAS.f_deflate + 0x236c)); (addr! (AddrAS.f_deflate + 0x147c));
       (addr! (AddrAS.f_deflate + 0x29f0)); (addr! (AddrAS.f_deflate + 0x23c4)); (addr! (AddrAS.f_deflate + 0x2444));
       AddrAS.f___asan_memcpy; AddrAS.f_crc32; AddrAS.f_crc32_z; AddrAS.f__tr_flush_bits] [].
Local Ltac side_fastB :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= 2 ^ 64 => first [ apply (sh_top_leS x); lia | side_closerB ]
  | |- 0 <= ?x / 2 ^ 3 + 2147450880 => first [ apply (sh_bot_leS x); lia | side_closerB ]
  | |- _ => side_closerB
  end.
Local Ltac run_genC pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCC in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_fastB
  end.
Local Ltac open_rec HDI m1 m Y :=
  let DA := fresh "DA" in
  assert (DA : forall o (w : nat), In (o, Z.of_nat w) gzx_rcellsA ->
                 disj_franges (ZRF K S sp p zp ds) (G + o) (Z.of_nat w))
    by (intros o w Hin; eapply disj_zrf_of_gzxD; pose proof HGA as (AG & _); exact (AG o (Z.of_nat w) Hin));
  let SG := fresh "SG" in let WG := fresh "WG" in
  pose proof HGS as ((SG & WG & _ & _) & _);
  let WG1 := fresh "WG1" in
  assert (WG1 : G + 80 <= 2 ^ 47) by (destruct WG as (WG' & _); unfold amem_rng, SHB, HIGHMEM_LO in WG'; lia);
  apply (shz_mD ROM mem S p zp ds flush ra sp K HA m1 m Y) in SG; [| exact HDI | lia | lia | exact WG1];
  apply shz_shz0D in SG; [| rewrite Zplus_mod; match goal with H : G mod 8 = 0 |- _ => rewrite H end; reflexivity
                         | lia | lia];
  clear WG.
Lemma frame_spillD : forall m (regs0 : bvmap 5 word) (a : Z) bs,
  FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m ->
  SP <= a ->
  (a + Z.of_nat (length bs) <= SP + 32 \/ (SP + 40 <= a /\ a + Z.of_nat (length bs) <= SP + 96)
   \/ (SP + 128 <= a /\ a + Z.of_nat (length bs) <= SP + 152)) ->
  FRMSD sp (wbytes m (zw a) bs) regs0 /\ SPLD S p flush sp (wbytes m (zw a) bs) /\ SPLD176 S sp (wbytes m (zw a) bs).
Proof.
  intros m regs0 a bs (HFRM & HSPL & H176) Ha0 Ha1.
  assert (HB : 336 <= sp < 2 ^ 63).
  { pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
    pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
    pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO, DEFL_FR6a in *. lia. }
  assert (KEEP : forall (k v : Z) m', cell s6a_segs m' (sp - DEFL_FR6a + k) 8 v ->
                   (k = 32 \/ 96 <= k <= 120 \/ 152 <= k <= 328) ->
                   cell s6a_segs (wbytes m' (zw a) bs) (sp - DEFL_FR6a + k) 8 v).
  { clear - HB Ha0 Ha1. intros k v m' Hc Hk. unfold DEFL_FR6a in *.
    apply cell_write_other; [exact Hc | lia | cbn; lia | lia | lia | cbn; lia]. }
  unfold FRMSD, SPLD, SPLD176 in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with |- _ /\ _ => split end;
    (apply KEEP; [eassumption | lia]).
Qed.
Lemma frame144_spillD : forall m (a : Z) bs,
  SPLD144 p sp m -> SP <= a ->
  (a + Z.of_nat (length bs) <= SP + 32 \/ (SP + 40 <= a /\ a + Z.of_nat (length bs) <= SP + 96)
   \/ (SP + 128 <= a /\ a + Z.of_nat (length bs) <= SP + 144)) ->
  SPLD144 p sp (wbytes m (zw a) bs).
Proof.
  intros m a bs H144 Ha0 Ha1.
  assert (HB : 336 <= sp < 2 ^ 63).
  { pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
    pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
    pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO, DEFL_FR6a in *. lia. }
  unfold SPLD144, DEFL_FR6a in *.
  apply cell_write_other; [exact H144 | lia | cbn; lia | lia | lia | cbn; lia].
Qed.
Lemma DI_st_pendingD : forall m1 m X v a, DI m1 m X -> a = S + 40 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_pending X v).
Proof. intros m1 m X v a HDI Ea. exact (DI_st_pending _ _ _ _ _ _ _ _ _ _ _ HH m1 m X v a HDI Ea). Qed.
Lemma dsl_upd_gzindexE : forall m' S' p' ds' v,
  dsl_scalars s6a_segs AddrAS.d_static_l_desc AddrAS.d_static_d_desc AddrAS.d_static_bl_desc m' S' p' ds' ->
  0 <= S' -> S' + dsl_SIZE <= 2 ^ 64 ->
  dsl_scalars s6a_segs AddrAS.d_static_l_desc AddrAS.d_static_d_desc AddrAS.d_static_bl_desc
    (wbytes m' (zw (S' + 64)) (Z_to_le_bytes 8 v)) S' p' (set_gzindex ds' v).
Proof.
  intros m' S' p' ds' v H HS0 HS1.
  exact (fields_write_field s6a_segs m' S' _ _ dsl_SIZE 8 64 8%nat v H eq_refl
           ltac:(vm_compute; reflexivity) dsl_layout_within HS0 HS1).
Qed.
Local Abbreviation BRmE := (BR s6a_segs AddrAS.d_static_l_desc AddrAS.d_static_d_desc AddrAS.d_static_bl_desc
                               (DeflKit6aE.Fd S p zp ds sp K) mem S p (ds_lit_bufsize ds * 4)).
Local Ltac other9E A := apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.
Local Ltac scalar_headE UPD :=
  intros m s v HB; pose proof HB as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9);
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact B1|];
  split; [unfold ds6a_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B2|];
  split; [exact B3|];
  split; [dsred; other9E B4|];
  split; [dsred; exact B5|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
          [exact B6 | intros x Hx; apply (HFS_d S p zp ds sp K); cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact B7|]; split; [apply mapped_wbytes; exact B8|];
  intros x Hx; apply wbytes_grows; exact (B9 x Hx).
Lemma BR_st_gzindexE : forall m s v, BRmE m s -> BRmE (wbytes m (zw (S + 64)) (Z_to_le_bytes 8 v)) (set_gzindex s v).
Proof. scalar_headE dsl_upd_gzindexE. Qed.
Lemma DI_st_gzindexE : forall m1 m X v a, DI m1 m X -> a = S + 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_gzindex X v).
Proof.
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BR_st_gzindexE; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].
Qed.
Local Ltac di_peel HDI :=
  lazymatch goal with
  | |- DeflKit6aE.DI _ _ _ _ _ _ _ _ _ _ (wbytes _ (zw ?a) _) _ =>
      lazymatch a with
      | context [sp] =>
          eapply DI_st_topD; [exact HA | di_peel HDI | unfold DEFL_FR6a; lia
                             | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia ]
      | S + 8 => eapply DI_st_statusD; [exact HA | di_peel HDI | reflexivity]
      | S + 40 => eapply DI_st_pendingD; [di_peel HDI | reflexivity]
      | S + 64 => eapply DI_st_gzindexE; [di_peel HDI | reflexivity]
      | S + 76 => eapply DI_st_last_flushD; [exact HA | di_peel HDI | reflexivity]
      | p_strm p + 96 => eapply DI_st_adlerD; [exact HA | di_peel HDI | reflexivity | first [assumption | lia]]
      end
  | |- _ => exact HDI
  end.
Local Ltac ag_peel :=
  repeat (apply agree_out_wbytes;
          [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia
           | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat];
             unfold DEFL_FR6a; lia]);
  apply agree_out_refl.
Local Ltac af_peel HAF :=
  repeat first [ (eapply AF_wbytes_ZD; kit_side)
               | (eapply AF_wbytes_topD; [exact HA | | unfold DEFL_FR6a; lia
                                          | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia]) ];
  exact HAF.
Local Ltac fr_peel HFR :=
  repeat first [ (eapply frame_keep3D; kit_side)
               | (apply frame_spillD; [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia]) ];
  exact HFR.
Local Ltac splits_and := repeat match goal with |- _ /\ _ => split end.
Lemma spill_keepD : forall m (k v b : Z) bs,
  cell s6a_segs m (sp - 336 + k) 8 v -> 0 <= k -> k + 8 <= 160 -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (b + Z.of_nat (length bs) <= sp - K \/ sp <= b \/ b + Z.of_nat (length bs) <= sp - 336 + k \/ sp - 336 + k + 8 <= b) ->
  cell s6a_segs (wbytes m (zw b) bs) (sp - 336 + k) 8 v.
Proof.
  intros m k v b bs Hc Hk0 Hk1 Hb0 Hb1 Hd.
  assert (HB : 336 < K /\ K <= sp /\ sp <= 2 ^ 47).
  { pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
    pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
    clear - Hsp HFK HHI. unfold DEFL_FR6a, HIGHMEM_LO in *. lia. }
  clear - Hc Hk0 Hk1 Hb0 Hb1 Hd HB.
  apply cell_write_other; [exact Hc | lia | cbn; lia | lia | lia | cbn; lia].
Qed.
Local Ltac sp_peel SAP :=
  repeat (lazymatch goal with
          | |- cell _ (wbytes _ (zw _) _) _ _ _ =>
              first [ apply cell_write_same_at; [reflexivity | clear - SAP; lia | cbn; clear - SAP; lia]
                    | apply cell_write_same_eqD;
                      [reflexivity | first [reflexivity | clear - SAP; lia] | clear - SAP; lia | cbn; clear - SAP; lia]
                    | apply cell_write_same_eqD;
                      [clear - SAP; lia | first [reflexivity | clear - SAP; lia] | clear - SAP; lia | cbn; clear - SAP; lia]
                    | apply spill_keepD;
                      [ | clear - SAP; lia | clear - SAP; lia | clear - SAP; lia
                      | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat length]; clear - SAP; lia
                      | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat length]; clear - SAP; lia ] ]
          end);
  try lazymatch goal with |- cell _ ?m ?a _ ?v => match goal with H : cell _ m a _ v |- _ => exact H end end.
Local Ltac mk_sap SAP Hsp HS Hstrm HHI HFK :=
  let A01 := fresh "A01" in let A06 := fresh "A06" in
  apartF 0%nat 1%nat A01; apartF 0%nat 6%nat A06;
  assert (SAP : 336 < K /\ K <= sp /\ sp <= 2 ^ 47 /\ 0 <= S /\ S + 5968 <= 2 ^ 63
                /\ 0 <= p_strm p /\ p_strm p + 112 <= 2 ^ 63
                /\ (S + 5968 <= sp - K \/ sp - K + K <= S) /\ (p_strm p + 112 <= sp - K \/ sp - K + K <= p_strm p))
    by (clear - Hsp HS Hstrm HHI HFK A01 A06; unfold DEFL_FR6a, HIGHMEM_LO in *; lia);
  clear A01 A06.
Lemma aswin_growD : forall (m m' : word -> option byte) P n,
  asan_win m P n -> (forall x, m x <> None -> m' x <> None) -> asan_win m' P n.
Proof using.
  intros m m' P n (Ha & Hn & RLO & RHI & H1 & H2 & H3 & H4 & H5) Gr.
  split; [exact Ha|]. split; [exact Hn|]. exists RLO, RHI. do 4 (split; [assumption|]).
  unfold ShadowWrA.shw, Mem.wr_at in *. destruct H5 as (Wh0 & Wh1 & Wh). split; [exact Wh0|]. split; [exact Wh1|].
  intros i Hi. exact (ShadowKitA.wmono_grow s6a_segs m m' Gr _ (Wh i Hi)).
Qed.
Lemma asan_win_subD : forall m P n P' n', asan_win m P n -> P <= P' -> 0 <= n' -> P' + n' <= P + n -> asan_win m P' n'.
Proof.
  intros m P n P' n' (AR & NB & RLO & RHI & A1 & A2 & A3 & A4 & SW) L1 L2 L3.
  clear - AR NB A1 A2 A3 A4 SW L1 L2 L3.
  split; [unfold amem_rng in *; lia|]. split; [lia|]. exists RLO, RHI.
  split; [exact A1|]. split; [exact A2|]. split; [lia|]. split; [lia | exact SW].
Qed.
Lemma DI_pb_updD : forall m1 m X i (vs : list Z) (bs : list byte),
  DI m1 m X -> length bs = length vs -> (forall j, (j < length vs)%nat -> ZChkAdl.bnth bs j = nth j vs 0) ->
  0 <= i -> i + Z.of_nat (length vs) <= ds_lit_bufsize ds * 4 ->
  DI m1 (wbytes m (zw (p_pending_buf p + i)) bs) (set_pending_buf X (arr_upd (ds_pending_buf X) i vs)).
Proof.
  intros m1 m X i vs bs (HB & HR & HS3) Hlen Hnth Hi0 Hin.
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HSr & HPBr & Hdisj & HF40 & HF5936 & HF5940 & HFPB).
  split.
  2: { split; [eapply (RZ_st_PB _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite Hlen; lia]
             | exact HS3]. }
  pose proof HB as (A & B & Cc & D & Ee & Gg & H1 & I1 & J1). unfold BitsLib.BR. unfold dsl_SIZE in *.
  split.
  { apply (proj2 (scalars_set_pending_buf _ _ _ _ _ _ _ _ _)).
    apply dsl_scalars_frame; rewrite ?Hlen; unfold dsl_SIZE; try lia. exact A. }
  split.
  { change (dsl_arrays s6a_segs ?M S (set_pending_buf X ?x)) with (dsl_arrays s6a_segs M S X).
    apply arrays_write_other; rewrite ?Hlen; unfold dsl_SIZE; try lia. exact B. }
  split; [unfold tree_lens in *; cbn; exact Cc|].
  split.
  { change (ds_pending_buf (set_pending_buf X ?x)) with x.
    pose proof (cells_wbytes_bytes s6a_segs m (p_pending_buf p) (ds_lit_bufsize ds * 4) (arr_get (ds_pending_buf X))
                  i bs D ltac:(lia) ltac:(rewrite Hlen; lia) ltac:(lia) ltac:(lia)) as Hc.
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros j Hj. cbn beta.
    rewrite (arr_get_upd _ _ _ _ 0). unfold arr_inb. rewrite Ee, Hlen. unfold zlength.
    destruct (Z.leb_spec i j), (Z.ltb_spec j (i + Z.of_nat (length vs))), (Z.leb_spec 0 j),
      (Z.ltb_spec j (ds_lit_bufsize ds * 4));
      cbn [andb]; try reflexivity; try lia.
    apply Hnth. lia. }
  split; [change (ds_pending_buf (set_pending_buf X ?x)) with x; rewrite arr_len_upd; exact Ee|].
  split; [apply agree_out_wbytes; rewrite ?Hlen; try lia; [exact Gg|]; intros x Hx; apply HFPB; lia|].
  split; [apply mapped_wbytes; exact H1|]. split; [apply mapped_wbytes; exact I1|].
  intros x Hx. apply wbytes_grows. exact (J1 x Hx).
Qed.
Lemma ext_cellsD : forall m1 m X l, DI m1 m X -> gzh_extra gzh = Some l ->
  cells s6a_segs m E 1 1 (Z.land (gzh_extra_len gzh) 65535) (buf_get l)
  /\ (forall i, 0 <= i < Z.land (gzh_extra_len gzh) 65535 -> 0 <= buf_get l i < 256)
  /\ 0 < E /\ E + Z.land (gzh_extra_len gzh) 65535 < 2 ^ 64.
Proof.
  intros m1 m X l HDI EX.
  pose proof HGX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bx & _).
  rewrite EX in Bx. destruct Bx as (E0 & E1 & Cs & Bs).
  pose proof HGA as (_ & AE & _). specialize (AE ltac:(lia)).
  assert (AEz : disj_franges (ZRF K S sp p zp ds) E (Z.land (gzh_extra_len gzh) 65535)) by (eapply disj_zrf_of_gzxD; exact AE).
  split; [| split; [exact Bs | lia]].
  intros i Hi. pose proof (Cs i Hi) as Ci.
  apply (cell_mD ROM mem S p zp ds sp K m1 m X) in Ci;
    [exact Ci | exact HDI | intros x Hx Hz; apply (AEz x); [cbn in Hx; lia | exact Hz] | lia | cbn; lia].
Qed.
Lemma nth_map_seq0D : forall (f : nat -> Z) k j d, (j < k)%nat -> nth j (map f (seq 0 k)) d = f j.
Proof using.
  intros f k j d Hj. rewrite (nth_indep _ d (f O)) by (rewrite length_map, length_seq; exact Hj).
  rewrite map_nth, seq_nth by exact Hj. reflexivity.
Qed.
Lemma call_mcxA : forall regs m1 m X l (n : nat) (ra' : word),
  DI m1 m X -> AF m -> ret_ok ra' -> gzh_extra gzh = Some l -> 0 < Z.land (gzh_extra_len gzh) 65535 ->
  0 <= ds_gzindex X -> ds_gzindex X + Z.of_nat n <= Z.land (gzh_extra_len gzh) 65535 ->
  0 <= ds_pending X -> ds_pending X + Z.of_nat n <= ds_lit_bufsize ds * 4 ->
  getr regs 1 = ra' -> getr regs 2 = zw SP ->
  getr regs 10 = zw (p_pending_buf p + ds_pending X) -> getr regs 11 = zw (E + ds_gzindex X) ->
  getr regs 12 = zw (Z.of_nat n) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAS.f___asan_memcpy) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ DI m1 m' (copy_extra gzh X (Z.of_nat n)) /\ AF m'
    /\ agree_out [(SP - AM_STK, AM_STK); (p_pending_buf p + ds_pending X, Z.of_nat n)] m m'
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X l n ra' HDI HAF Hret EX HL0 Hg0 Hg1 Hp0 Hp1 P1 P2 P10 P11 P12.
  destruct (ext_cellsD m1 m X l HDI EX) as (Ce & Be & E0 & E1).
  pose proof HGA as (_ & AE & _). specialize (AE ltac:(lia)).
  pose proof HGS as (_ & SE & _). specialize (SE ltac:(lia) HL0). destruct SE as (SEz & SEw & SEr & SEs).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (DeflKitA6aE.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (wf_lbs _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH)) as Wlbs.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & _ & _ & _ & HM & HC).
  pose proof HM as (_ & HRD & _ & MF & HGR). pose proof HC as (_ & _ & _ & _ & Eout & Hao & Hol).
  pose proof HAF as (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & TB & HI & WW & WPB & WOUT & WIN).
  pose proof (proj2 (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) m HRD) as HMI.
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 5 ltac:(lia)) as M5. unfold ZRF in M5. cbn [nth fst snd] in M5.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (FI & FK & _ & _ & _ & _ & FP & _ & _ & _ & _ & _ & _ & FPw & _).
  assert (AESt : E + Z.land (gzh_extra_len gzh) 65535 <= sp - K \/ sp - K + K <= E).
  { apply (disj_linD _ _ _ _ _ AE); [unfold gzx_regionsA; cbn; tauto | exact HL0 | lia]. }
  assert (AEPb : E + Z.land (gzh_extra_len gzh) 65535 <= p_pending_buf p
                 \/ p_pending_buf p + ds_lit_bufsize ds * 4 <= E).
  { destruct (Z.eq_dec (ds_lit_bufsize ds * 4) 0) as [Z0|Z0]; [right; lia|].
    apply (disj_linD _ _ _ _ _ AE); [unfold gzx_regionsA; cbn; tauto | exact HL0 | lia]. }
  apartF 0%nat 5%nat Ap05.
  pose proof (aswin_growD mem m E _ SEw HGR) as SEw'.
  apply (shz_mD ROM mem S p zp ds flush ra sp K HA m1 m X) in SEz;
    [| exact HDI | lia | exact HL0 | destruct SEw as (SEa & _); unfold amem_rng, SHB, HIGHMEM_LO in SEa; lia].
  unfold amem_rng, SHB, HIGHMEM_LO in A0, A5. unfold HIGHMEM_LO in HHI. unfold AM_STK in *. unfold DEFL_FR6a in *.
  assert (HSW : stk_shz0 s6a_segs m (sp - 336) 4096).
  { unfold stk_shz0 in *. eapply shz0_sub; [exact H8 | lia | lia | lia | lia]. }
  set (bs := fbytes (buf_get l) (ds_gzindex X) n).
  assert (LBs : Z.of_nat (length bs) = Z.of_nat n) by (subst bs; rewrite fbytes_length; reflexivity).
  assert (Hrd : rdn s6a_segs m (zw (E + ds_gzindex X)) n = Some bs).
  { subst bs. apply (cells_rdn s6a_segs m E (Z.land (gzh_extra_len gzh) 65535)); [exact Ce | lia | lia | lia | lia]. }
  destruct (AMEMCPY RNG m regs (p_pending_buf p + ds_pending X) (E + ds_gzindex X) n bs ra' (sp - 336)
              Hrd ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros x Hx; apply HGR; apply M5; lia)
              ltac:(intros Hn; split; [eapply A_dkitF.shz_sub; [exact SEz | lia | lia | lia | lia]|];
                    split; [apply shz0_shz; [lia | lia | eapply shz0_sub; [exact H5 | lia | lia | lia | lia]]|];
                    split; [eapply asan_win_subD; [exact SEw' | lia | lia | lia]|];
                    apply (asan_win_rwin m (p_pending_buf p) (ds_lit_bufsize ds * 4)); [exact WPB | lia | lia | lia | lia])
              RTC HMI ltac:(unfold HIGHMEM_LO, AM_STK; lia) ltac:(lia) HSW
              ltac:(intros x Hx; apply MF; unfold AM_STK in Hx; lia)
              ltac:(unfold AM_STK; lia) ltac:(unfold AM_STK; lia) Hret P1 P2 P10 P11 P12
              FI ltac:(eapply rng_sub; [exact FK | unfold AM_STK; lia | unfold AM_STK; lia])
              ltac:(eapply rng_sub; [exact SEr | lia | lia]) ltac:(eapply rng_sub; [exact FP | lia | lia])
              ltac:(intros Hn; split; [eapply wsr_subK; [exact SEs | lia | lia | lia]
                                      | eapply wsr_subK; [exact FPw | lia | lia | lia]]))
    as (R & m' & Hms & R10 & R2 & Hfr & Hag & HSW' & HGR' & HMI').
  replace (zw AddrAS.f___asan_memcpy) with ((waddr! AddrAS.f___asan_memcpy) : word) in Hms by (apply bv_eq; reflexivity).
  set (Mw := wbytes m (zw (p_pending_buf p + ds_pending X)) bs) in *.
  assert (HSW0 : stk_shz0 s6a_segs Mw (sp - 336) 4096).
  { unfold stk_shz0 in *.
    assert (AGW : agree_out [(p_pending_buf p + ds_pending X, Z.of_nat (length bs))] m Mw).
    { subst Mw. apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia]. }
    eapply shz0_agree; [exact AGW | | exact HSW].
    apply nogap_apart_shadow; [ | lia | lia | lia].
    intros x [Hx|[]]. unfold SHB, HIGHMEM_LO. lia. }
  assert (Hag' : agree_out [(sp - 336 - 4096, 4096)] Mw m') by (apply (stk_out_tighten _ _ (sp - 336) 4096 Hag HSW0 HSW'); lia).
  assert (WIN' : forall x, in_franges [(sp - 336 - 4096, 4096)] x -> sp - K <= x < sp - 336)
    by (intros x [Hx|[]]; lia).
  assert (HG3 : forall x, Mw x <> None -> m' x <> None).
  { intros x Hx. apply HGR'.
    destruct (Z_lt_le_dec (bv_unsigned x) (p_pending_buf p + ds_pending X)) as [Lo|Lo];
      [| destruct (Z_lt_le_dec (bv_unsigned x) (p_pending_buf p + ds_pending X + Z.of_nat n)) as [Lo'|Lo']].
    - subst Mw. rewrite wbytes_inside in Hx; [exact Hx | lia | lia | lia].
    - apply HGR. apply M5. lia.
    - subst Mw. rewrite wbytes_inside in Hx; [exact Hx | lia | lia | lia]. }
  assert (HDIw : DI m1 Mw (copy_extra gzh X (Z.of_nat n))).
  { unfold copy_extra. rewrite EX. cbv beta iota zeta.
    assert (Lt : length (buf_take l (ds_gzindex X) (Z.of_nat n)) = n)
      by (unfold buf_take; rewrite length_map, length_seq; lia).
    subst Mw. apply DI_pb_updD; [exact HDI | subst bs; rewrite fbytes_length, Lt; reflexivity | | lia | rewrite Lt; lia].
    intros j Hj. rewrite Lt in Hj. subst bs.
    rewrite fbytes_nth by (try lia; intros i Hi; apply Be; lia).
    unfold buf_take. rewrite nth_map_seq0D by (rewrite Nat2Z.id; exact Hj). reflexivity. }
  assert (HAFw : AF Mw).
  { subst Mw. eapply AF_wbytes_ZD; [exact HA | exact HAF | lia | lia |].
    intros x Hx. unfold ZRF. cbn [in_franges]. right; right; right; right; right; left. lia. }
  exists R, m'. split; [exact Hms|].
  split.
  { apply (DI_agree6a ROM mem S p zp ds flush ra sp K DEFL_FR6a HA m1 Mw m' _ _ HDIw Hag'); [exact WIN' | | exact HG3].
    pose proof HDIw as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & MFw & _) & _) & _).
    intros x [Hin|[]]. apply MFw. lia. }
  split.
  { apply (AF_agree _ _ _ _ _ _ _ _ _ _ _ HA _ (ds_strm X) Mw m' HAFw Hag'); [| lia].
    intros x Hx. specialize (WIN' x Hx). unfold DeflKit6aE.GDo. cbn [in_franges]. left. unfold DEFL_FR6a. lia. }
  split.
  { intros x Hx. rewrite (Hag' x ltac:(intros [Hy|[]]; apply Hx; left; exact Hy)).
    subst Mw. apply wbytes_inside; [lia | lia | intro Hy; apply Hx; right; left; lia]. }
  split; [exact R2 | exact Hfr].
Qed.
Lemma call_mcx0A : forall regs m1 m X l (ra' : word),
  DI m1 m X -> AF m -> ret_ok ra' -> gzh_extra gzh = Some l -> Z.land (gzh_extra_len gzh) 65535 = 0 ->
  ds_gzindex X = 0 -> 0 <= ds_pending X <= ds_lit_bufsize ds * 4 ->
  getr regs 1 = ra' -> getr regs 2 = zw SP ->
  getr regs 10 = zw (p_pending_buf p + ds_pending X) -> getr regs 11 = zw (E + ds_gzindex X) ->
  getr regs 12 = zw (Z.of_nat 0) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAS.f___asan_memcpy) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ DI m1 m' (copy_extra gzh X (Z.of_nat 0)) /\ AF m'
    /\ agree_out [(SP - AM_STK, AM_STK); (p_pending_buf p + ds_pending X, Z.of_nat 0)] m m'
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X l ra' HDI HAF Hret EX HL0 Hg0 Hp P1 P2 P10 P11 P12.
  destruct (ext_cellsD m1 m X l HDI EX) as (Ce & Be & E0 & E1).
  pose proof HGA as (_ & _ & _ & _ & AE0). specialize (AE0 ltac:(lia)).
  pose proof HGS as (_ & _ & _ & _ & RE0). specialize (RE0 ltac:(lia)).
  apartF 0%nat 5%nat Ap05.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (DeflKitA6aE.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (wf_lbs _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH)) as Wlbs.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & _ & _ & _ & HM & HC).
  pose proof HM as (_ & HRD & _ & MF & HGR). pose proof HC as (_ & _ & _ & _ & Eout & Hao & Hol).
  pose proof HAF as (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & TB & HI & WW & WPB & WOUT & WIN).
  pose proof (proj2 (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) m HRD) as HMI.
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 5 ltac:(lia)) as M5. unfold ZRF in M5. cbn [nth fst snd] in M5.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (FI & FK & _ & _ & _ & _ & FP & _ & _ & _ & _ & _ & _ & FPw & _).
  unfold amem_rng, SHB, HIGHMEM_LO in A0, A5. unfold HIGHMEM_LO in HHI. unfold AM_STK in *. unfold DEFL_FR6a in *.
  assert (HSW : stk_shz0 s6a_segs m (sp - 336) 4096).
  { unfold stk_shz0 in *. eapply shz0_sub; [exact H8 | lia | lia | lia | lia]. }
  set (bs := fbytes (buf_get l) (ds_gzindex X) 0).
  assert (LBs : Z.of_nat (length bs) = Z.of_nat 0) by (subst bs; rewrite fbytes_length; reflexivity).
  assert (Hrd : rdn s6a_segs m (zw (E + ds_gzindex X)) 0 = Some bs).
  { subst bs. apply (cells_rdn s6a_segs m E (Z.land (gzh_extra_len gzh) 65535)); [exact Ce | lia | lia | lia | lia]. }
  destruct (AMEMCPY RNG m regs (p_pending_buf p + ds_pending X) (E + ds_gzindex X) 0%nat bs ra' (sp - 336)
              Hrd ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros x Hx; apply HGR; apply M5; lia)
              ltac:(intros Hn; lia)
              RTC HMI ltac:(unfold HIGHMEM_LO, AM_STK; lia) ltac:(lia) HSW
              ltac:(intros x Hx; apply MF; unfold AM_STK in Hx; lia)
              ltac:(unfold AM_STK; lia) ltac:(unfold AM_STK; lia) Hret P1 P2 P10 P11 P12
              FI ltac:(eapply rng_sub; [exact FK | unfold AM_STK; lia | unfold AM_STK; lia])
              ltac:(rewrite Hg0, Z.add_0_r; exact RE0) ltac:(eapply rng_sub; [exact FP | lia | lia])
              ltac:(intros Hn; lia))
    as (R & m' & Hms & R10 & R2 & Hfr & Hag & HSW' & HGR' & HMI').
  replace (zw AddrAS.f___asan_memcpy) with ((waddr! AddrAS.f___asan_memcpy) : word) in Hms by (apply bv_eq; reflexivity).
  set (Mw := wbytes m (zw (p_pending_buf p + ds_pending X)) bs) in *.
  assert (HSW0 : stk_shz0 s6a_segs Mw (sp - 336) 4096).
  { unfold stk_shz0 in *.
    assert (AGW : agree_out [(p_pending_buf p + ds_pending X, Z.of_nat (length bs))] m Mw).
    { subst Mw. apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia]. }
    eapply shz0_agree; [exact AGW | | exact HSW].
    apply nogap_apart_shadow; [ | lia | lia | lia].
    intros x [Hx|[]]. unfold SHB, HIGHMEM_LO. lia. }
  assert (Hag' : agree_out [(sp - 336 - 4096, 4096)] Mw m') by (apply (stk_out_tighten _ _ (sp - 336) 4096 Hag HSW0 HSW'); lia).
  assert (WIN' : forall x, in_franges [(sp - 336 - 4096, 4096)] x -> sp - K <= x < sp - 336)
    by (intros x [Hx|[]]; lia).
  assert (HG3 : forall x, Mw x <> None -> m' x <> None).
  { intros x Hx. apply HGR'.
    destruct (Z_lt_le_dec (bv_unsigned x) (p_pending_buf p + ds_pending X)) as [Lo|Lo];
      [| destruct (Z_lt_le_dec (bv_unsigned x) (p_pending_buf p + ds_pending X + Z.of_nat 0)) as [Lo'|Lo']].
    - subst Mw. rewrite wbytes_inside in Hx; [exact Hx | lia | lia | lia].
    - apply HGR. apply M5. lia.
    - subst Mw. rewrite wbytes_inside in Hx; [exact Hx | lia | lia | lia]. }
  assert (HDIw : DI m1 Mw (copy_extra gzh X (Z.of_nat 0))).
  { unfold copy_extra. rewrite EX. cbv beta iota zeta.
    assert (Lt : length (buf_take l (ds_gzindex X) (Z.of_nat 0)) = 0%nat)
      by (unfold buf_take; rewrite length_map, length_seq; lia).
    subst Mw. apply DI_pb_updD; [exact HDI | subst bs; rewrite fbytes_length, Lt; reflexivity | | lia | rewrite Lt; lia].
    intros j Hj. rewrite Lt in Hj. lia. }
  assert (HAFw : AF Mw).
  { subst Mw. eapply AF_wbytes_ZD; [exact HA | exact HAF | lia | lia |].
    intros x Hx. unfold ZRF. cbn [in_franges]. right; right; right; right; right; left. lia. }
  exists R, m'. split; [exact Hms|].
  split.
  { apply (DI_agree6a ROM mem S p zp ds flush ra sp K DEFL_FR6a HA m1 Mw m' _ _ HDIw Hag'); [exact WIN' | | exact HG3].
    pose proof HDIw as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & MFw & _) & _) & _).
    intros x [Hin|[]]. apply MFw. lia. }
  split.
  { apply (AF_agree _ _ _ _ _ _ _ _ _ _ _ HA _ (ds_strm X) Mw m' HAFw Hag'); [| lia].
    intros x Hx. specialize (WIN' x Hx). unfold DeflKit6aE.GDo. cbn [in_franges]. left. unfold DEFL_FR6a. lia. }
  split.
  { intros x Hx. rewrite (Hag' x ltac:(intros [Hy|[]]; apply Hx; left; exact Hy)).
    subst Mw. apply wbytes_inside; [lia | lia | intro Hy; apply Hx; right; left; lia]. }
  split; [exact R2 | exact Hfr].
Qed.
Lemma call_mcxE : forall regs m1 m X l (n : nat) (ra' : word),
  DI m1 m X -> AF m -> ret_ok ra' -> gzh_extra gzh = Some l ->
  0 <= ds_gzindex X -> ds_gzindex X + Z.of_nat n <= Z.land (gzh_extra_len gzh) 65535 ->
  0 <= ds_pending X -> ds_pending X + Z.of_nat n <= ds_lit_bufsize ds * 4 ->
  getr regs 1 = ra' -> getr regs 2 = zw SP ->
  getr regs 10 = zw (p_pending_buf p + ds_pending X) -> getr regs 11 = zw (E + ds_gzindex X) ->
  getr regs 12 = zw (Z.of_nat n) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAS.f___asan_memcpy) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ DI m1 m' (copy_extra gzh X (Z.of_nat n)) /\ AF m'
    /\ agree_out [(SP - AM_STK, AM_STK); (p_pending_buf p + ds_pending X, Z.of_nat n)] m m'
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X l n ra' HDI HAF Hret EX Hg0 Hg1 Hp0 Hp1 P1 P2 P10 P11 P12.
  assert (Rn : 0 <= Z.land (gzh_extra_len gzh) 65535) by (apply Z.land_nonneg; right; lia).
  destruct (Z.eq_dec (Z.land (gzh_extra_len gzh) 65535) 0) as [L0|L0].
  - assert (Hn : n = 0%nat) by lia. subst n.
    exact (call_mcx0A regs m1 m X l ra' HDI HAF Hret EX L0 ltac:(lia) ltac:(lia) P1 P2 P10 P11 P12).
  - exact (call_mcxA regs m1 m X l n ra' HDI HAF Hret EX ltac:(lia) Hg0 Hg1 Hp0 Hp1 P1 P2 P10 P11 P12).
Qed.
Hypothesis CRCF : CkStmtF6a.crc32_run6aF.
Hypothesis CRCZF : CkZF6a.crc32_z_run6aF.
Lemma ck_tabs_rngD : CkStmtF6a.ck_tabs_rngF RNG.
Proof.
  pose proof (dkf_imgsh _ _ _ _ _ _ _ HF) as H. unfold CkStmtF6a.ck_tabs_rngF, win_shad_rng.
  split; [|split; [|split]]; (eapply rng_sub; [exact H | ..]); vm_compute; intro Hc; discriminate Hc.
Qed.
Lemma ck_facts_pbBD : forall m1 m X b n,
  DI m1 m X -> AF m -> 0 <= b -> 0 < n -> b + n <= ds_lit_bufsize ds * 4 ->
  1 <= p_pending_buf p + b
  /\ HIGHMEM_LO + CRC_FR6A <= SP /\ SP <= 2 ^ 47 /\ mapped m (SP - CRC_FR6A) CRC_FR6A
  /\ amem_rng (p_pending_buf p + b) n /\ (p_pending_buf p + b + n <= SP - CRC_FR6A \/ SP <= p_pending_buf p + b)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs m /\ shbase_ok s6a_segs m
  /\ stk_shz0 s6a_segs m SP CRC_FR6A
  /\ shz s6a_segs m (p_pending_buf p + b) n /\ ck_tabs_shz0 m
  /\ rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) /\ rng RNG (SP - CRC_FR6A) CRC_FR6A
  /\ rng RNG (p_pending_buf p + b) n /\ win_shad_rng RNG (p_pending_buf p + b) n.
Proof.
  intros m1 m X b n HDI HAF Hb Hn HnP.
  pose proof HDI as (_ & HR & _). pose proof HR as (_ & _ & _ & _ & _ & _ & HM & HC).
  pose proof HM as (_ & HRD & _ & MF & _).
  pose proof HAF as (RTC & _ & _ & _ & _ & H5 & _ & _ & H8 & TB & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _ & _ & _ & _ & HPB & _).
  pose proof (DeflKitA6aE.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & _ & _ & _ & _ & A5 & _).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (FI & FK & _ & _ & _ & _ & FP & _ & _ & _ & _ & _ & _ & FPw & _).
  apartF 0%nat 5%nat A05.
  unfold amem_rng, SHB, HIGHMEM_LO, CRC_FR6A, DEFL_FR6a in *. unfold mapped in MF.
  split; [lia|]. split; [lia|]. split; [lia|].
  split; [intros x Hx; apply MF; lia|].
  split; [lia|]. split; [lia|]. split; [exact (HROMI m HRD)|]. split; [exact (proj1 RTC)|].
  split; [unfold stk_shz0 in *; eapply shz0_sub; [exact H8 | lia | lia | lia | lia]|].
  split; [apply shz0_shz; [lia | lia | eapply shz0_sub; [exact H5 | lia | lia | lia | lia]]|].
  split; [exact TB|]. split; [exact FI|].
  split; [eapply rng_sub; [exact FK | lia | lia]|].
  split; [eapply rng_sub; [exact FP | lia | lia]|].
  eapply wsr_subK; [exact FPw | lia | lia | lia].
Qed.
Lemma call_crcBD : forall regs m1 m X (b : Z) (ra' : word),
  DI m1 m X -> AF m -> ret_ok ra' ->
  getr regs 1 = ra' -> getr regs 2 = zw SP -> getr regs 10 = zw (cs_adler (ds_strm X)) ->
  getr regs 11 = zw (p_pending_buf p + b) -> getr regs 12 = zw (ds_pending X - b) ->
  0 <= b < ds_pending X -> ds_pending X <= ds_lit_bufsize ds * 4 -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  (forall i, b <= i < ds_pending X -> 0 <= arr_get (ds_pending_buf X) i < 256) ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAS.f_crc32_z) : word) m s6a_rom) (mkst R ra' M s6a_rom)
    /\ DI m1 M X /\ AF M /\ agree_out [(SP - CRC_FR6A, CRC_FR6A)] m M
    /\ getr R 10 = zw (crc32_upd (cs_adler (ds_strm X)) (arr_slice (ds_pending_buf X) b (ds_pending X - b)))
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r ck_clob6a = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X b ra' HDI HAF Hret P1 P2 P10 P11 P12 Hp HpL Had Hbt.
  assert (Esl : arr_slice (ds_pending_buf X) b (ds_pending X - b)
                = map (fun c : byte => bv_unsigned c)
                      (fbytes (arr_get (ds_pending_buf X)) b (Z.to_nat (ds_pending X - b)))).
  { unfold arr_slice. symmetry. apply bZ_fbytes_slice. intros i Hi. apply Hbt. lia. }
  pose proof HDI as (HB & HR & HS3).
  pose proof (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & Hpb).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (wf_lbs _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH)) as Wlbs.
  set (bs := fbytes (arr_get (ds_pending_buf X)) b (Z.to_nat (ds_pending X - b))).
  assert (Lbs : Z.of_nat (length bs) = ds_pending X - b) by (unfold bs; rewrite fbytes_length; lia).
  assert (Hrd : rdn s6a_segs m (zw (p_pending_buf p + b)) (length bs) = Some bs).
  { unfold bs. rewrite fbytes_length.
    apply (cells_rdn s6a_segs m (p_pending_buf p) (ds_lit_bufsize ds * 4)); [exact Hpb | lia | lia | lia | lia]. }
  destruct (ck_facts_pbBD m1 m X b (ds_pending X - b) HDI HAF ltac:(lia) ltac:(lia) ltac:(lia))
    as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15).
  destruct (CRCZF RNG m regs (cs_adler (ds_strm X)) (p_pending_buf p + b) bs SP ra' Hrd Had B1
              B2 B3 B4 ltac:(rewrite Lbs; exact B5) ltac:(rewrite Lbs; exact B6) B7 B8 B11 B9
              (fun _ => ltac:(rewrite Lbs; exact B10)) Hret P1 P2 P10 P11 ltac:(rewrite Lbs; exact P12) B12 B13
              ltac:(rewrite Lbs; exact B14) (fun _ => ltac:(rewrite Lbs; exact B15)) ck_tabs_rngD)
    as (R & m' & Hms & R10 & R2 & Hfr & Hag & HGR' & HMI' & HSK').
  replace (zw A6A_CRC32Z) with ((waddr! AddrAS.f_crc32_z) : word) in Hms by (apply bv_eq; reflexivity).
  assert (Hag' : agree_out [(SP - CRC_FR6A, CRC_FR6A)] m m').
  { apply (stk_out_tighten _ _ SP CRC_FR6A Hag B9 HSK'); unfold CRC_FR6A, HIGHMEM_LO, DEFL_FR6a in *; lia. }
  pose proof HR as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & MF & _) & _). unfold mapped in MF.
  exists R, m'. split; [exact Hms|].
  split.
  { apply (DI_agree6a ROM mem S p zp ds flush ra sp K DEFL_FR6a HA m1 m m' X _ HDI Hag').
    - intros x [Hx|[]]. cbn in Hx. unfold CRC_FR6A, DEFL_FR6a, HIGHMEM_LO in *. lia.
    - intros x [Hx|[]]. cbn in Hx. apply MF. unfold CRC_FR6A, DEFL_FR6a, HIGHMEM_LO in *. lia.
    - exact HGR'. }
  split.
  { apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA _ m m' HAF Hag').
    - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO, CRC_FR6A, DEFL_FR6a in *. lia.
    - intros x [Hx|[]]. cbn in Hx. unfold IMG6A_LO, IMG6A_HI, CRC_FR6A, DEFL_FR6a, HIGHMEM_LO in *. lia. }
  split; [exact Hag'|].
  split; [change (reg_get R 10 = zw (crc32_upd (cs_adler (ds_strm X))
                                              (arr_slice (ds_pending_buf X) b (ds_pending X - b))));
          rewrite R10, Esl; reflexivity|].
  split; [exact R2 | exact Hfr].
Qed.
End Walk.
End FXG.
