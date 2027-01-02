(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate Lmatch6aA to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/Lmatch6u_run.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import LmatchApi6a.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Ltac lma_cells_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : cell sg m a n _ |- _ =>
          eapply (cell_read_at sg m a n _ v H); rewrite ?Z.mod_small by cells_range_auto;
          first [ lia | reflexivity | cbn [Z.of_nat Z.mul Pos.mul Pos.of_succ_nat]; reflexivity ]
      | H : cells sg m ?P 1 1%nat ?len ?f |- _ =>
          eapply (bytes_read_at sg m P len f (a - P) a v H);
            [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
      | H : cells sg m ?P 2 2%nat ?len ?f |- _ =>
          first
            [ lazymatch a with
              | ?Q + ?i * 2 ^ 1 =>
                  constr_eq Q P;
                  eapply (u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | change (2 ^ 1) with 2; lia | first [reflexivity | f_equal; lia] ]
              | ?Q + ?i * 2 =>
                  constr_eq Q P;
                  eapply (u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              end
            | eapply (u16_read_at sg m P len f ((a - P) / 2) a v H);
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
  | |- context [szwrap 32 ?a] =>
      lazymatch a with context [szwrap _ _] => fail | _ => rewrite (szwrap32_small a) by lia end
  end.
Ltac lma_fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Ltac lma_is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => lma_is_arithZ A; lma_is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Ltac lma_keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif lma_is_arithZ T then fail else clear H
         end.
Ltac lma_div_lia :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           lma_keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Lemma lma_shz_rng_div : forall RNG P n, 0 <= P -> 0 < n -> rng RNG (shadow_of P) (Z.of_nat (nshz P n)) ->
  rng RNG (P / 2 ^ 3 + 2147450880) ((P + n - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).
Proof.
  intros RNG P n HP Hn H. unfold shadow_of, nshz, SHB in H. rewrite !Z.shiftr_div_pow2 in H by lia.
  rewrite Z2Nat.id in H by (Z.div_mod_to_equations; lia). exact H.
Qed.

Record LMA (RNG : footprint) (mem : word -> option byte) (S sp : Z) (p : ds_ptrs) (ds : deflate_state) (ra : word)
  : Prop := {
  lma_ret : ret_ok ra;
  lma_sc : ds6a_scalars mem S p ds;
  lma_win : ds6a_windowA mem p ds;
  lma_prev : ds6a_prevA mem p ds;
  lma_wb : forall i, 0 <= i < arr_len (ds_window ds) -> 0 <= arr_get (ds_window ds) i < 256;
  lma_pb : forall i, 0 <= i < arr_len (ds_prev ds) -> 0 <= arr_get (ds_prev ds) i < 65536;
  lma_S : 0 <= S /\ S + ds6a_SIZE <= 2 ^ 63;
  lma_W : 0 < p_window p /\ p_window p + arr_len (ds_window ds) <= 2 ^ 63;
  lma_PV : 0 < p_prev p /\ p_prev p + 2 * arr_len (ds_prev ds) <= 2 ^ 63;
  lma_S8 : S mod 8 = 0;
  lma_PV2 : p_prev p mod 2 = 0;
  lma_dspS : sp <= S \/ S + ds6a_SIZE <= sp - LM_FRAME6a;
  lma_dspW : sp <= p_window p \/ p_window p + arr_len (ds_window ds) <= sp - LM_FRAME6a;
  lma_dspP : sp <= p_prev p \/ p_prev p + 2 * arr_len (ds_prev ds) <= sp - LM_FRAME6a;
  lma_dSW : S + ds6a_SIZE <= p_window p \/ p_window p + arr_len (ds_window ds) <= S;
  lma_dSP : S + ds6a_SIZE <= p_prev p \/ p_prev p + 2 * arr_len (ds_prev ds) <= S;
  lma_msp : mapped mem (sp - LM_FRAME6a) LM_FRAME6a;
  lma_mS : mapped mem S ds6a_SIZE;
  lma_str : 0 <= ds_strstart ds /\ ds_strstart ds + 258 < arr_len (ds_window ds) /\ arr_len (ds_window ds) <= 2 ^ 31;
  lma_wm : 0 <= ds_w_mask ds < arr_len (ds_prev ds) /\ arr_len (ds_prev ds) <= 2 ^ 31;
  lma_pl : 0 <= ds_prev_length ds <= 258;
  lma_nice : 0 <= ds_nice_match ds <= 258;
  lma_look : 0 <= ds_lookahead ds < 2 ^ 31;
  lma_good : 0 <= ds_good_match ds < 2 ^ 31;
  lma_chain : 0 <= ds_max_chain_length ds < 2 ^ 31;
  lma_wsz : 262 <= ds_w_size ds < 2 ^ 31;
  lma_rt : rt_cellsA mem;
  lma_zS : shz0 s6a_segs mem S ds6a_SIZE;
  lma_zW : shz0 s6a_segs mem (p_window p) (arr_len (ds_window ds));
  lma_zP : shz0 s6a_segs mem (p_prev p) (2 * arr_len (ds_prev ds));
  lma_aS : amem_rng S ds6a_SIZE;
  lma_aW : amem_rng (p_window p) (arr_len (ds_window ds));
  lma_aP : amem_rng (p_prev p) (2 * arr_len (ds_prev ds));
  lma_hi : HIGHMEM_LO <= sp - LM_FRAME6a /\ sp <= 2 ^ 47;
  lma_ri : rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo);
  lma_rf : rng RNG (sp - LM_FRAME6a) LM_FRAME6a;
  lma_rS : rng RNG S ds6a_SIZE;
  lma_rSs : rng RNG (shadow_of S) (Z.of_nat (nshz S ds6a_SIZE));
  lma_rW : rng RNG (p_window p) (arr_len (ds_window ds));
  lma_rWs : rng RNG (shadow_of (p_window p)) (Z.of_nat (nshz (p_window p) (arr_len (ds_window ds))));
  lma_rP : rng RNG (p_prev p) (2 * arr_len (ds_prev ds));
  lma_rPs : rng RNG (shadow_of (p_prev p)) (Z.of_nat (nshz (p_prev p) (2 * arr_len (ds_prev ds)))) }.

Record svA : Type := SVA { a1 : Z; a8 : Z; a9 : Z; a18 : Z; a19 : Z; a20 : Z; a21 : Z; a22 : Z;
                           a23 : Z; a24 : Z; a25 : Z; a26 : Z; a27 : Z }.

Definition svA_of (regs : bvmap 5 word) : svA :=
  SVA (bv_unsigned (getr regs 1)) (bv_unsigned (getr regs 8)) (bv_unsigned (getr regs 9))
      (bv_unsigned (getr regs 18)) (bv_unsigned (getr regs 19)) (bv_unsigned (getr regs 20))
      (bv_unsigned (getr regs 21)) (bv_unsigned (getr regs 22)) (bv_unsigned (getr regs 23))
      (bv_unsigned (getr regs 24)) (bv_unsigned (getr regs 25)) (bv_unsigned (getr regs 26))
      (bv_unsigned (getr regs 27)).

Section Walk.
Variables (RNG : footprint) (mem : word -> option byte) (S sp : Z) (p : ds_ptrs) (ds : deflate_state) (ra : word).
Hypothesis HA : LMA RNG mem S sp p ds ra.
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation w := (ds_window ds).
Local Abbreviation pv := (ds_prev ds).
Local Abbreviation WL := (arr_len (ds_window ds)).
Local Abbreviation PL := (arr_len (ds_prev ds)).
Local Abbreviation strstart := (ds_strstart ds).
Local Abbreviation strend := (ds_strstart ds + 258).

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

Definition LFa : franges := [(sp - 144, 144); (S + 176, 4)].
Definition nicev : Z := if ds_lookahead ds <? ds_nice_match ds then ds_lookahead ds else ds_nice_match ds.

Definition LINVa (m : word -> option byte) (ms : Z) (sv : svA) : Prop :=
  agree_out LFa mem m
  /\ cell s6a_segs m (S + 176) 4 ms
  /\ cell s6a_segs m (sp + -8) 8 (a1 sv) /\ cell s6a_segs m (sp + -16) 8 (a8 sv)
  /\ cell s6a_segs m (sp + -24) 8 (a9 sv) /\ cell s6a_segs m (sp + -32) 8 (a18 sv)
  /\ cell s6a_segs m (sp + -40) 8 (a19 sv) /\ cell s6a_segs m (sp + -48) 8 (a20 sv)
  /\ cell s6a_segs m (sp + -56) 8 (a21 sv) /\ cell s6a_segs m (sp + -64) 8 (a22 sv)
  /\ cell s6a_segs m (sp + -72) 8 (a23 sv) /\ cell s6a_segs m (sp + -80) 8 (a24 sv)
  /\ cell s6a_segs m (sp + -88) 8 (a25 sv) /\ cell s6a_segs m (sp + -96) 8 (a26 sv)
  /\ cell s6a_segs m (sp + -104) 8 (a27 sv)
  /\ cell s6a_segs m (sp + -128) 8 nicev /\ cell s6a_segs m (sp + -120) 8 (W + 5)
  /\ cell s6a_segs m (sp + -112) 8 (W + strstart + 258)
  /\ mapped m (sp - 144) 144 /\ mapped m S ds6a_SIZE
  /\ (forall x, mem x <> None -> m x <> None).

Lemma HRI : rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo).
Proof. exact (lma_ri _ _ _ _ _ _ _ HA). Qed.
Lemma HRF : rng RNG (sp - 144) 144.
Proof. exact (lma_rf _ _ _ _ _ _ _ HA). Qed.
Lemma HRS : rng RNG S 5968.
Proof. exact (lma_rS _ _ _ _ _ _ _ HA). Qed.
Lemma HRW : rng RNG W WL.
Proof. exact (lma_rW _ _ _ _ _ _ _ HA). Qed.
Lemma HRP : rng RNG PV (2 * PL).
Proof. exact (lma_rP _ _ _ _ _ _ _ HA). Qed.
Lemma HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof. apply lma_shz_rng_div; [lia | lia | exact (lma_rSs _ _ _ _ _ _ _ HA)]. Qed.
Lemma HRWd : rng RNG (W / 2 ^ 3 + 2147450880) ((W + WL - 1) / 2 ^ 3 - W / 2 ^ 3 + 1).
Proof. apply lma_shz_rng_div; [lia | lia | exact (lma_rWs _ _ _ _ _ _ _ HA)]. Qed.
Lemma HRPd : rng RNG (PV / 2 ^ 3 + 2147450880) ((PV + 2 * PL - 1) / 2 ^ 3 - PV / 2 ^ 3 + 1).
Proof. apply lma_shz_rng_div; [lia | lia | exact (lma_rPs _ _ _ _ _ _ _ HA)]. Qed.

Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lma_div_lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_prev p] => acc_div HRPd
      | context [p_window p] => acc_div HRWd
      | _ => acc_div HRSd
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRF
      | context [p_prev p] => acc_by HRP
      | context [p_window p] => acc_by HRW
      | context [S] => acc_by HRS
      | _ => acc_by HRI
      end
  end.

Let F1 : nat -> Z -> Z := fun f => match f with 0%nat => wb w | _ => pb pv end.
Let HF0 : forall x, 0 <= F1 0%nat x < 256 := fun x => wb_range w x.
Let HF1 : forall x, 0 <= F1 1%nat x < 65536 := fun x => pb_range pv x.
Let wb_get : forall i, 0 <= i < WL -> wb w i = arr_get w i := wb_get w Hwb.
Let pb_get : forall i, 0 <= i < PL -> pb pv i = arr_get pv i := pb_get pv Hpb.

Definition lmXa : cfg :=
  CFG [(0%nat, 256); (1%nat, 65536)] [] [EVar 1%nat]
      [(addr! (AddrAS.f_longest_match + 0x1dc)); (addr! (AddrAS.f_longest_match + 0x270));
       (addr! (AddrAS.f_longest_match + 0x4f8)); (addr! (AddrAS.f_longest_match + 0x518));
       (addr! (AddrAS.f_longest_match + 0x55c)); (addr! (AddrAS.f_longest_match + 0x61c))]
      [AV (EAdd (EVar 36) (EVar 33)) 0 1 0 (EVar 33);
       AV (EAdd (EAdd (EVar 36) (EVar 33)) (EVar 34)) 0 1 0 (EAdd (EVar 33) (EVar 34));
       AV (EAdd (EVar 36) (EVar 37)) 0 1 0 (EVar 37);
       AV (EAdd (EAdd (EVar 36) (EVar 37)) (EVar 34)) 0 1 0 (EAdd (EVar 37) (EVar 34));
       AV (EAdd (EAdd (EVar 36) (EVar 37)) (EVar 46)) 0 1 0 (EAdd (EVar 37) (EVar 46));
       AV (EAdd (EVar 40) (EShl (EAnd (EVar 33) (EVar 41)) 1)) 0 2 1 (EAnd (EVar 33) (EVar 41))].

Local Ltac side_closer :=
  first [ assumption
        | solve [ sh_rd ]
        | solve [ rewrite Z.mod_small by lia; sh_rd ]
        | solve [ symexF_acc ]
        | unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ] ].

Definition pro_clobA : list reg := [2; 5; 6; 7; 8; 9; 10; 12; 13; 14; 15; 16; 17; 18; 21; 23; 24; 28; 29; 30; 31]%bv.

Lemma cell_write_same_atLA : forall M a b (w : nat) v,
  b = a -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v)) a w v.
Proof. intros M a b w0 v -> Ha Hw. apply cell_write_same; assumption. Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_atLA; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.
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
Local Ltac sxF_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac sxF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sxF_vb := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sxF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sxF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sxF_acc := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac acc_oneL := symex_cbn; try symexF_acc; side_closer.
Local Ltac sok_preL := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac sok_oneL :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto; side_closer.
Local Ltac scgL := symex_cbn; symex_auto; side_closer.
Local Ltac fcL := first [ solve [frame_cells]
                        | solve [repeat apply mapped_wbytes; assumption]
                        | intros x Hx; repeat apply wbytes_grows; exact Hx ].

Local Ltac agree_chain :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
          | rewrite ?length_Z_to_le_bytes;
            repeat first [ apply sub_franges_here; cbn; lia | apply sub_franges_later ] ]);
  apply agree_out_refl.

Local Ltac reg_goals HR Hfr :=
  repeat lazymatch goal with
  | |- getr ?R ?r = _ /\ _ =>
      split; [ let A := fresh "A" in symex_reg HR r as A; unfold F1 in A; rewrite A;
               rewrite ?Lmatch6u_run.lm_limit_eq, ?Lmatch6u_run.lm_chain_eq by lia; rewrite ?wb_get by lia;
               first [ lma_zw_solve | f_equal; ltb_tf; zlit_logic; lia ] |]
  end;
  lma_fr_weak Hfr.

Lemma prologue_runA_lt : ltac:(
  let shvar := eval vm_compute in A_SHVAR in
  let dirs := constr:([false; false; false; false; false; false; false; false; false; false; false; false; true]) in
  let rds := constr:([RVal (ELit shvar); RVal (ELit 2147450880); RVal (ELit 0); RVal (ELit 0); RVal (EVar 35); RVal (ELit 0);
        RVal (EVar 36); RVal (ELit 0); RVal (EVar 37); RVal (ELit 0); RVal (EVar 34); RVal (ELit 0);
        RVal (EVar 43); RVal (ELit 0); RVal (ELit 0); RVal (EVar 47); RVal (EVar 40); RVal (ELit 0);
        RVal (EVar 41); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 48); RVal (EVar 44)]) in
  let pins := constr:([(10, EVar 32); (11, EVar 33); (2, EVar 45)]) in
  let vbx := constr:([(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 259); (35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31);
        (40%nat, 2 ^ 63); (41%nat, 2 ^ 31); (43%nat, 259); (44%nat, 2 ^ 31); (45%nat, 2 ^ 63 + 1);
        (47%nat, 2 ^ 31); (48%nat, 2 ^ 31)]) in
  let pcw := constr:((waddr! AddrAS.f_longest_match) : word) in
  let pcz := lazymatch pcw with
             | zw ?z => z | Z_to_bv 64 ?z => z
             | _ => StepTac.vm_eval (bv_unsigned pcw) end in
  let sok := symex_decl2 s6a_segs lmXa 140%nat dirs rds pins vbx NoRegions 17%nat pcz in
  let res := eval vm_compute in (run s6a_segs lmXa 140%nat true dirs rds (entry_state pcz pins vbx 17%nat sok) []) in
  lazymatch res with (?ss1, _) =>
  exact (forall regs cur,
  getr regs 10 = zw S -> getr regs 11 = zw cur -> getr regs 2 = zw sp -> 0 <= cur < 2 ^ 31 -> 1 <= strstart ->
      ds_nice_match ds < ds_lookahead ds ->
    let E := mkE regs ([S; cur; ds_prev_length ds; ds_max_chain_length ds; W; strstart; 0; 0; PV; ds_w_mask ds; 0; ds_nice_match ds;
            ds_lookahead ds; sp; 0; ds_w_size ds; ds_good_match ds] ++ NoVals) F1 F0' in
    exists R,
      regs_ok E (s_regs ss1) R
      /\ (forall r : reg, reg_in r (changed (sr_pins pins sr_id) (s_regs ss1)) = false -> getr R r = getr regs r)
      /\ inv_ok s6a_segs mem E ss1
      /\ mstepsF s6a_segs RNG (mkst regs pcw mem s6a_rom)
                (mkst R (zw (ed E (s_pc ss1))) (mem_denot E mem (s_log ss1)) s6a_rom)) end).
Proof.
  intros regs cur H10 H11 H2 Hcur Hst1 C3.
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
  clear pb_get Hprev Hpb Hdisj_spP Hdisj_SP HPV2.
  cbn zeta.
  assert (Enice : nicev = ds_nice_match ds) by (unfold nicev; lma_zw_ifs; lia).
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
   let dirs := lazymatch type of C3 with
               | _ < _ => constr:([false; false; false; false; false; false; false; false; false; false; false; false; true])
               | _ => constr:([false; false; false; false; false; false; false; false; false; false; false; false; false])
               end in
   let shvar := eval vm_compute in A_SHVAR in
   symexF_lem s6a_segs lmXa 140%nat dirs
     [RVal (ELit shvar); RVal (ELit 2147450880); RVal (ELit 0); RVal (ELit 0); RVal (EVar 35); RVal (ELit 0);
      RVal (EVar 36); RVal (ELit 0); RVal (EVar 37); RVal (ELit 0); RVal (EVar 34); RVal (ELit 0);
      RVal (EVar 43); RVal (ELit 0); RVal (ELit 0); RVal (EVar 47); RVal (EVar 40); RVal (ELit 0);
      RVal (EVar 41); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 48); RVal (EVar 44)]
     [(10, EVar 32); (11, EVar 33); (2, EVar 45)]
     [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 259); (35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31);
      (40%nat, 2 ^ 63); (41%nat, 2 ^ 31); (43%nat, 259); (44%nat, 2 ^ 31); (45%nat, 2 ^ 63 + 1);
      (47%nat, 2 ^ 31); (48%nat, 2 ^ 31)]
     NoRegions
     [S; cur; ds_prev_length ds; ds_max_chain_length ds; W; strstart; 0; 0; PV; ds_w_mask ds; 0; ds_nice_match ds;
      ds_lookahead ds; sp; 0; ds_w_size ds; ds_good_match ds] NoVals F1 F0' RNG
     (mkst regs ((waddr! AddrAS.f_longest_match) : word) mem s6a_rom).
  6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
  33-49: acc_oneL.
  18-32: acc_oneL.
  6-17: acc_oneL.
  5: sok_preL.
  27-38: sok_oneL.
  20-26: sok_oneL.
  17-19: sok_oneL.
  16: sok_oneL.
  13-15: sok_oneL.
  9-12: sok_oneL.
  5-8: sok_oneL.
  4: (sxF_fb; side_closer).
  3: (sxF_vb; side_closer).
  2: (sxF_pins; side_closer).
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
  50-54: scgL.
  49: (symex_cbn; first [ solve [unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ]] | (symex_auto; side_closer) ]).
  46-48: scgL.
  45: (symex_cbn; first [ solve [unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ]] | (symex_auto; side_closer) ]).
  41-44: scgL.
  40: (symex_cbn; first [ solve [unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ]] | (symex_auto; side_closer) ]).
  38-39: scgL.
  37: (symex_cbn; first [ solve [solve [ rewrite Z.mod_small by lia; sh_rd ]] | (symex_auto; side_closer) ]).
  36: (symex_cbn; first [ solve [unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ]] | (symex_auto; side_closer) ]).
  32-35: scgL.
  31: (symex_cbn; first [ solve [unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ]] | (symex_auto; side_closer) ]).
  29-30: scgL.
  28: (symex_cbn; first [ solve [unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ]] | (symex_auto; side_closer) ]).
  25-27: scgL.
  24: (symex_cbn; first [ solve [unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ]] | (symex_auto; side_closer) ]).
  21-23: scgL.
  20: (symex_cbn; first [ solve [unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ]] | (symex_auto; side_closer) ]).
  17-19: scgL.
  16: (symex_cbn; first [ solve [unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ]] | (symex_auto; side_closer) ]).
  13-15: scgL.
  12: (symex_cbn; first [ solve [unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ]] | (symex_auto; side_closer) ]).
  8-11: scgL.
  7: (symex_cbn; first [ solve [unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ]] | (symex_auto; side_closer) ]).
  6: scgL.
  5: (symex_cbn; first [ solve [symex_read_auto] | (symex_auto; side_closer) ]).
  4: (symex_cbn; first [ solve [unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ]] | (symex_auto; side_closer) ]).
  1-3: scgL.
Qed.

Lemma prologue_stepA_lt : forall regs cur,
  getr regs 10 = zw S -> getr regs 11 = zw cur -> getr regs 2 = zw sp -> 0 <= cur < 2 ^ 31 -> 1 <= strstart ->
  ds_nice_match ds < ds_lookahead ds ->
  let pl := ds_prev_length ds in
  let mc := ds_max_chain_length ds in
  let chain := if ds_good_match ds <=? pl then Z.shiftr mc 2 else mc in
  let limit := if ds_w_size ds - 262 <? strstart then strstart - (ds_w_size ds - 262) else 0 in
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAS.f_longest_match) : word) mem s6a_rom)
           (mkst R ((waddr! (AddrAS.f_longest_match + 0x1dc)) : word) M s6a_rom)
    /\ LINVa M (ds_match_start ds) (svA_of regs)
    /\ getr R 5 = zw W /\ getr R 6 = zw (ds_lookahead ds) /\ getr R 7 = zw PV
    /\ getr R 8 = zw (arr_get w (strstart + pl))
    /\ getr R 12 = zw (W + strstart) /\ getr R 13 = zw (S + 176) /\ getr R 14 = zw (W + strstart + 1)
    /\ getr R 17 = zw 2147450880 /\ getr R 18 = zw chain
    /\ getr R 21 = zw ((W + strstart) / 2 ^ 3 + 2147450880)
    /\ getr R 23 = zw ((W + strstart + 1) / 2 ^ 3 + 2147450880)
    /\ getr R 24 = zw 250 /\ getr R 28 = zw (ds_w_mask ds)
    /\ getr R 29 = zw (arr_get w (strstart + pl - 1)) /\ getr R 30 = zw pl /\ getr R 31 = zw limit
    /\ getr R 2 = zw (sp - 144)
    /\ (forall r : reg, reg_in r pro_clobA = false -> getr R r = getr regs r).
Proof.
  intros regs cur H10 H11 H2 Hcur Hst1 C3.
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
  clear pb_get Hprev Hpb Hdisj_spP Hdisj_SP HPV2.
  cbn zeta.
  assert (Enice : nicev = ds_nice_match ds) by (unfold nicev; lma_zw_ifs; lia).
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hinv := fresh "Hinv" in
  let Hms := fresh "Hms" in
  destruct (prologue_runA_lt regs cur H10 H11 H2 Hcur Hst1 C3) as (R & HR & Hfr & Hinv & Hms);
  lazymatch type of Hfr with
  | context [changed ?a ?b] => let ch := eval vm_compute in (changed a b) in change (changed a b) with ch in Hfr
  end;
  cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
  symex_cbn_in Hms; symex_pc_lit_in Hms.
  lazymatch goal with Hms' : mstepsF _ _ _ (mkst ?R' _ ?M _) |- _ => exists R', M; split; [exact Hms'|] end.
  split.
  2: (lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ => reg_goals HR Hfr end).
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms' : mstepsF _ _ _ _ |- _ => clear HR Hfr Hms' end;
    repeat match goal with H : inv_ok _ _ _ _ |- _ => clear H end;
    unfold LINVa, LFa; rewrite Enice;
    cbn [a1 a8 a9 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 svA_of].
  split; [agree_chain|].
  repeat match goal with |- _ /\ _ => split end.
  15-20: fcL.
  13-14: fcL.
  12: fcL.
  11: fcL.
  10: fcL.
  9: fcL.
  8: fcL.
  7: fcL.
  6: fcL.
  5: fcL.
  4: fcL.
  3: fcL.
  2: fcL.
  1: fcL.
Qed.

Lemma prologue_runA_ge : ltac:(
  let shvar := eval vm_compute in A_SHVAR in
  let dirs := constr:([false; false; false; false; false; false; false; false; false; false; false; false; false]) in
  let rds := constr:([RVal (ELit shvar); RVal (ELit 2147450880); RVal (ELit 0); RVal (ELit 0); RVal (EVar 35); RVal (ELit 0);
        RVal (EVar 36); RVal (ELit 0); RVal (EVar 37); RVal (ELit 0); RVal (EVar 34); RVal (ELit 0);
        RVal (EVar 43); RVal (ELit 0); RVal (ELit 0); RVal (EVar 47); RVal (EVar 40); RVal (ELit 0);
        RVal (EVar 41); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 48); RVal (EVar 44)]) in
  let pins := constr:([(10, EVar 32); (11, EVar 33); (2, EVar 45)]) in
  let vbx := constr:([(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 259); (35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31);
        (40%nat, 2 ^ 63); (41%nat, 2 ^ 31); (43%nat, 259); (44%nat, 2 ^ 31); (45%nat, 2 ^ 63 + 1);
        (47%nat, 2 ^ 31); (48%nat, 2 ^ 31)]) in
  let pcw := constr:((waddr! AddrAS.f_longest_match) : word) in
  let pcz := lazymatch pcw with
             | zw ?z => z | Z_to_bv 64 ?z => z
             | _ => StepTac.vm_eval (bv_unsigned pcw) end in
  let sok := symex_decl2 s6a_segs lmXa 140%nat dirs rds pins vbx NoRegions 17%nat pcz in
  let res := eval vm_compute in (run s6a_segs lmXa 140%nat true dirs rds (entry_state pcz pins vbx 17%nat sok) []) in
  lazymatch res with (?ss1, _) =>
  exact (forall regs cur,
  getr regs 10 = zw S -> getr regs 11 = zw cur -> getr regs 2 = zw sp -> 0 <= cur < 2 ^ 31 -> 1 <= strstart ->
      ds_lookahead ds <= ds_nice_match ds ->
    let E := mkE regs ([S; cur; ds_prev_length ds; ds_max_chain_length ds; W; strstart; 0; 0; PV; ds_w_mask ds; 0; ds_nice_match ds;
            ds_lookahead ds; sp; 0; ds_w_size ds; ds_good_match ds] ++ NoVals) F1 F0' in
    exists R,
      regs_ok E (s_regs ss1) R
      /\ (forall r : reg, reg_in r (changed (sr_pins pins sr_id) (s_regs ss1)) = false -> getr R r = getr regs r)
      /\ inv_ok s6a_segs mem E ss1
      /\ mstepsF s6a_segs RNG (mkst regs pcw mem s6a_rom)
                (mkst R (zw (ed E (s_pc ss1))) (mem_denot E mem (s_log ss1)) s6a_rom)) end).
Proof.
  intros regs cur H10 H11 H2 Hcur Hst1 C3.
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
  clear pb_get Hprev Hpb Hdisj_spP Hdisj_SP HPV2.
  cbn zeta.
  assert (Enice : nicev = ds_lookahead ds) by (unfold nicev; lma_zw_ifs; lia).
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
   let dirs := lazymatch type of C3 with
               | _ < _ => constr:([false; false; false; false; false; false; false; false; false; false; false; false; true])
               | _ => constr:([false; false; false; false; false; false; false; false; false; false; false; false; false])
               end in
   let shvar := eval vm_compute in A_SHVAR in
   symexF_lem s6a_segs lmXa 140%nat dirs
     [RVal (ELit shvar); RVal (ELit 2147450880); RVal (ELit 0); RVal (ELit 0); RVal (EVar 35); RVal (ELit 0);
      RVal (EVar 36); RVal (ELit 0); RVal (EVar 37); RVal (ELit 0); RVal (EVar 34); RVal (ELit 0);
      RVal (EVar 43); RVal (ELit 0); RVal (ELit 0); RVal (EVar 47); RVal (EVar 40); RVal (ELit 0);
      RVal (EVar 41); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 48); RVal (EVar 44)]
     [(10, EVar 32); (11, EVar 33); (2, EVar 45)]
     [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 259); (35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31);
      (40%nat, 2 ^ 63); (41%nat, 2 ^ 31); (43%nat, 259); (44%nat, 2 ^ 31); (45%nat, 2 ^ 63 + 1);
      (47%nat, 2 ^ 31); (48%nat, 2 ^ 31)]
     NoRegions
     [S; cur; ds_prev_length ds; ds_max_chain_length ds; W; strstart; 0; 0; PV; ds_w_mask ds; 0; ds_nice_match ds;
      ds_lookahead ds; sp; 0; ds_w_size ds; ds_good_match ds] NoVals F1 F0' RNG
     (mkst regs ((waddr! AddrAS.f_longest_match) : word) mem s6a_rom).
  6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
  33-49: acc_oneL.
  19-32: acc_oneL.
  6-18: acc_oneL.
  5: sok_preL.
  27-38: sok_oneL.
  20-26: sok_oneL.
  17-19: sok_oneL.
  16: sok_oneL.
  13-15: sok_oneL.
  9-12: sok_oneL.
  5-8: sok_oneL.
  4: (sxF_fb; side_closer).
  3: (sxF_vb; side_closer).
  2: (sxF_pins; side_closer).
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
  50-54: scgL.
  49: (symex_cbn; first [ solve [unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ]] | (symex_auto; side_closer) ]).
  46-48: scgL.
  45: (symex_cbn; first [ solve [unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ]] | (symex_auto; side_closer) ]).
  41-44: scgL.
  40: (symex_cbn; first [ solve [unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ]] | (symex_auto; side_closer) ]).
  38-39: scgL.
  37: (symex_cbn; first [ solve [solve [ rewrite Z.mod_small by lia; sh_rd ]] | (symex_auto; side_closer) ]).
  36: (symex_cbn; first [ solve [unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ]] | (symex_auto; side_closer) ]).
  32-35: scgL.
  31: (symex_cbn; first [ solve [unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ]] | (symex_auto; side_closer) ]).
  29-30: scgL.
  28: (symex_cbn; first [ solve [unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ]] | (symex_auto; side_closer) ]).
  25-27: scgL.
  24: (symex_cbn; first [ solve [unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ]] | (symex_auto; side_closer) ]).
  21-23: scgL.
  20: (symex_cbn; first [ solve [unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ]] | (symex_auto; side_closer) ]).
  17-19: scgL.
  16: (symex_cbn; first [ solve [unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ]] | (symex_auto; side_closer) ]).
  13-15: scgL.
  12: (symex_cbn; first [ solve [unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ]] | (symex_auto; side_closer) ]).
  8-11: scgL.
  7: (symex_cbn; first [ solve [unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ]] | (symex_auto; side_closer) ]).
  5-6: scgL.
  4: (symex_cbn; first [ solve [unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ]] | (symex_auto; side_closer) ]).
  1-3: scgL.
Qed.

Lemma prologue_stepA_ge : forall regs cur,
  getr regs 10 = zw S -> getr regs 11 = zw cur -> getr regs 2 = zw sp -> 0 <= cur < 2 ^ 31 -> 1 <= strstart ->
  ds_lookahead ds <= ds_nice_match ds ->
  let pl := ds_prev_length ds in
  let mc := ds_max_chain_length ds in
  let chain := if ds_good_match ds <=? pl then Z.shiftr mc 2 else mc in
  let limit := if ds_w_size ds - 262 <? strstart then strstart - (ds_w_size ds - 262) else 0 in
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAS.f_longest_match) : word) mem s6a_rom)
           (mkst R ((waddr! (AddrAS.f_longest_match + 0x1dc)) : word) M s6a_rom)
    /\ LINVa M (ds_match_start ds) (svA_of regs)
    /\ getr R 5 = zw W /\ getr R 6 = zw (ds_lookahead ds) /\ getr R 7 = zw PV
    /\ getr R 8 = zw (arr_get w (strstart + pl))
    /\ getr R 12 = zw (W + strstart) /\ getr R 13 = zw (S + 176) /\ getr R 14 = zw (W + strstart + 1)
    /\ getr R 17 = zw 2147450880 /\ getr R 18 = zw chain
    /\ getr R 21 = zw ((W + strstart) / 2 ^ 3 + 2147450880)
    /\ getr R 23 = zw ((W + strstart + 1) / 2 ^ 3 + 2147450880)
    /\ getr R 24 = zw 250 /\ getr R 28 = zw (ds_w_mask ds)
    /\ getr R 29 = zw (arr_get w (strstart + pl - 1)) /\ getr R 30 = zw pl /\ getr R 31 = zw limit
    /\ getr R 2 = zw (sp - 144)
    /\ (forall r : reg, reg_in r pro_clobA = false -> getr R r = getr regs r).
Proof.
  intros regs cur H10 H11 H2 Hcur Hst1 C3.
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
  clear pb_get Hprev Hpb Hdisj_spP Hdisj_SP HPV2.
  cbn zeta.
  assert (Enice : nicev = ds_lookahead ds) by (unfold nicev; lma_zw_ifs; lia).
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hinv := fresh "Hinv" in
  let Hms := fresh "Hms" in
  destruct (prologue_runA_ge regs cur H10 H11 H2 Hcur Hst1 C3) as (R & HR & Hfr & Hinv & Hms);
  lazymatch type of Hfr with
  | context [changed ?a ?b] => let ch := eval vm_compute in (changed a b) in change (changed a b) with ch in Hfr
  end;
  cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
  symex_cbn_in Hms; symex_pc_lit_in Hms.
  lazymatch goal with Hms' : mstepsF _ _ _ (mkst ?R' _ ?M _) |- _ => exists R', M; split; [exact Hms'|] end.
  split.
  2: (lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ => reg_goals HR Hfr end).
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms' : mstepsF _ _ _ _ |- _ => clear HR Hfr Hms' end;
    repeat match goal with H : inv_ok _ _ _ _ |- _ => clear H end;
    unfold LINVa, LFa; rewrite Enice;
    cbn [a1 a8 a9 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 svA_of].
  split; [agree_chain|].
  repeat match goal with |- _ /\ _ => split end.
  15-20: fcL.
  13-14: fcL.
  12: fcL.
  11: fcL.
  10: fcL.
  9: fcL.
  8: fcL.
  7: fcL.
  6: fcL.
  5: fcL.
  4: fcL.
  3: fcL.
  2: fcL.
  1: fcL.
Qed.

Lemma prologue_stepA : forall regs cur,
  getr regs 10 = zw S -> getr regs 11 = zw cur -> getr regs 2 = zw sp -> 0 <= cur < 2 ^ 31 -> 1 <= strstart ->
  let pl := ds_prev_length ds in
  let mc := ds_max_chain_length ds in
  let chain := if ds_good_match ds <=? pl then Z.shiftr mc 2 else mc in
  let limit := if ds_w_size ds - 262 <? strstart then strstart - (ds_w_size ds - 262) else 0 in
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAS.f_longest_match) : word) mem s6a_rom)
           (mkst R ((waddr! (AddrAS.f_longest_match + 0x1dc)) : word) M s6a_rom)
    /\ LINVa M (ds_match_start ds) (svA_of regs)
    /\ getr R 5 = zw W /\ getr R 6 = zw (ds_lookahead ds) /\ getr R 7 = zw PV
    /\ getr R 8 = zw (arr_get w (strstart + pl))
    /\ getr R 12 = zw (W + strstart) /\ getr R 13 = zw (S + 176) /\ getr R 14 = zw (W + strstart + 1)
    /\ getr R 17 = zw 2147450880 /\ getr R 18 = zw chain
    /\ getr R 21 = zw ((W + strstart) / 2 ^ 3 + 2147450880)
    /\ getr R 23 = zw ((W + strstart + 1) / 2 ^ 3 + 2147450880)
    /\ getr R 24 = zw 250 /\ getr R 28 = zw (ds_w_mask ds)
    /\ getr R 29 = zw (arr_get w (strstart + pl - 1)) /\ getr R 30 = zw pl /\ getr R 31 = zw limit
    /\ getr R 2 = zw (sp - 144)
    /\ (forall r : reg, reg_in r pro_clobA = false -> getr R r = getr regs r).
Proof.
  intros regs cur H10 H11 H2 Hcur Hst1.
  destruct (Z_lt_le_dec (ds_nice_match ds) (ds_lookahead ds)) as [C3|C3];
  [ exact (prologue_stepA_lt regs cur H10 H11 H2 Hcur Hst1 C3) | exact (prologue_stepA_ge regs cur H10 H11 H2 Hcur Hst1 C3) ].
Qed.

End Walk.
End FXG.
