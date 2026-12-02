(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import FillWinMemE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a CalleeF6a FillWin6aAE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DeflKitF6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Import Ck6aStmtF.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition FWF (RNG : footprint) (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : Prop :=
  rng RNG IMG6A_RLO IMG6A_RLEN /\ rng RNG IMGSH6A_RLO IMGSH6A_RLEN /\ rng RNG (sp - FW_STK) FW_STK
  /\ rng RNG S dsl_SIZE /\ rng RNG (p_window p) (2 * ds_w_size ds) /\ rng RNG (p_prev p) (2 * ds_w_size ds)
  /\ rng RNG (p_head p) (2 * ds_hash_size ds) /\ rng RNG (p_strm p) zsl_SIZE

  /\ (0 < arr_len (cs_input (ds_strm ds)) -> rng RNG (zp_in zp) (arr_len (cs_input (ds_strm ds))))
  /\ win_shad_rng RNG S dsl_SIZE /\ win_shad_rng RNG (p_window p) (2 * ds_w_size ds)
  /\ win_shad_rng RNG (p_prev p) (2 * ds_w_size ds) /\ win_shad_rng RNG (p_head p) (2 * ds_hash_size ds)
  /\ win_shad_rng RNG (p_strm p) zsl_SIZE
  /\ (0 < arr_len (cs_input (ds_strm ds)) -> win_shad_rng RNG (zp_in zp) (arr_len (cs_input (ds_strm ds)))).

Lemma fwf_facts : forall RNG mem S sp p zp ds,
  fw_preE s6a_segs AddrAS.d_static_l_desc AddrAS.d_static_d_desc AddrAS.d_static_bl_desc FW_STK mem S sp p zp ds ->
  FWF RNG S sp p zp ds ->
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) /\ rng RNG (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo) /\ rng RNG (sp - 4416) 4416
  /\ rng RNG S 5968 /\ rng RNG (p_window p) (2 * ds_w_size ds) /\ rng RNG (p_prev p) (2 * ds_w_size ds)
  /\ rng RNG (p_head p) (2 * ds_hash_size ds) /\ rng RNG (p_strm p) 112

  /\ (0 < arr_len (cs_input (ds_strm ds)) -> rng RNG (zp_in zp) (arr_len (cs_input (ds_strm ds))))
  /\ win_shad_rng RNG S 5968 /\ win_shad_rng RNG (p_window p) (2 * ds_w_size ds)
  /\ win_shad_rng RNG (p_prev p) (2 * ds_w_size ds) /\ win_shad_rng RNG (p_head p) (2 * ds_hash_size ds)
  /\ win_shad_rng RNG (p_strm p) 112
  /\ (0 < arr_len (cs_input (ds_strm ds)) -> win_shad_rng RNG (zp_in zp) (arr_len (cs_input (ds_strm ds))))
  /\ rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1)
  /\ rng RNG (p_window p / 2 ^ 3 + 2147450880)
         ((p_window p + 2 * ds_w_size ds - 1) / 2 ^ 3 - p_window p / 2 ^ 3 + 1)
  /\ rng RNG (p_prev p / 2 ^ 3 + 2147450880) ((p_prev p + 2 * ds_w_size ds - 1) / 2 ^ 3 - p_prev p / 2 ^ 3 + 1)
  /\ rng RNG (p_head p / 2 ^ 3 + 2147450880) ((p_head p + 2 * ds_hash_size ds - 1) / 2 ^ 3 - p_head p / 2 ^ 3 + 1)
  /\ rng RNG (p_strm p / 2 ^ 3 + 2147450880) ((p_strm p + 112 - 1) / 2 ^ 3 - p_strm p / 2 ^ 3 + 1).
Proof.
  intros RNG mem S sp p zp ds HFW HF.
  pose proof (fp_SE _ _ _ _ _ _ _ _ _ _ _ HFW) as LS. pose proof (fp_WE _ _ _ _ _ _ _ _ _ _ _ HFW) as LW.
  pose proof (fp_PVE _ _ _ _ _ _ _ _ _ _ _ HFW) as LPV. pose proof (fp_HDE _ _ _ _ _ _ _ _ _ _ _ HFW) as LHD.
  pose proof (fp_strmE _ _ _ _ _ _ _ _ _ _ _ HFW) as LZ. pose proof (fp_wfE _ _ _ _ _ _ _ _ _ _ _ HFW) as HW.
  pose proof (wf_wsr _ _ _ HW) as Vws. pose proof (wf_hsr _ _ _ HW) as Vhs.
  unfold dsl_SIZE, zsl_SIZE in LS, LZ.
  destruct HF as (I & IS & K & RS & RW & RP & RH & RZ & RN & WS & WW & WP & WH & WZ & WN).
  unfold IMG6A_RLO, IMG6A_RLEN, IMGSH6A_RLO, IMGSH6A_RLEN, FW_STK, dsl_SIZE, zsl_SIZE in *.
  repeat (split; [assumption|]).
  split; [exact (DeflKitF6aE.wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) WS)|].
  split; [exact (DeflKitF6aE.wsr_divK RNG (p_window p) (2 * ds_w_size ds) ltac:(lia) ltac:(lia) WW)|].
  split; [exact (DeflKitF6aE.wsr_divK RNG (p_prev p) (2 * ds_w_size ds) ltac:(lia) ltac:(lia) WP)|].
  split; [exact (DeflKitF6aE.wsr_divK RNG (p_head p) (2 * ds_hash_size ds) ltac:(lia) ltac:(lia) WH)|].
  exact (DeflKitF6aE.wsr_divK RNG (p_strm p) 112 ltac:(lia) ltac:(lia) WZ).
Qed.

Lemma fwf_wsr_sub : forall RNG P n P' n', win_shad_rng RNG P n -> 0 <= P <= P' -> 0 <= n' -> P' + n' <= P + n ->
  win_shad_rng RNG P' n'.
Proof. exact DeflKitF6aE.wsr_subK. Qed.

Lemma fwf_wsr_shz : forall RNG P n P' n', win_shad_rng RNG P n -> 0 <= P <= P' -> 0 < n' -> P' + n' <= P + n ->
  rng RNG (shadow_of P') (Z.of_nat (nshz P' n')).
Proof.
  intros RNG P n P' n' H H1 H2 H3. apply DeflKitF6aE.wsr_shzK; [lia | lia |].
  eapply fwf_wsr_sub; [exact H | lia | lia | lia].
Qed.

End FXG.

Ltac fwf_open HF HFW :=
  pose proof (fwf_facts _ _ _ _ _ _ _ HFW HF)
    as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?).

Ltac fwf_ensure HF HFW :=
  lazymatch goal with
  | H : rng _ AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) |- _ => idtac
  | _ => fwf_open HF HFW
  end.

Ltac fwf_div_lia :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.

Ltac fwf_acc_by H :=
  eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | first [lia | rewrite ?Z.mod_small by lia; lia]].
Ltac fwf_acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | fwf_div_lia].

Ltac fwf_hook :=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_prev ?q] => match goal with H : rng _ (p_prev q / 2 ^ 3 + _) _ |- _ => fwf_acc_div H end
      | context [p_head ?q] => match goal with H : rng _ (p_head q / 2 ^ 3 + _) _ |- _ => fwf_acc_div H end
      | context [p_window ?q] => match goal with H : rng _ (p_window q / 2 ^ 3 + _) _ |- _ => fwf_acc_div H end
      | context [p_strm ?q] => match goal with H : rng _ (p_strm q / 2 ^ 3 + _) _ |- _ => fwf_acc_div H end
      | _ =>
          match goal with
          | H : rng _ (?b / 2 ^ 3 + _) ((?b + 5968 - 1) / 2 ^ 3 - _ + 1) |- _ =>
              lazymatch X with context [b] => fwf_acc_div H end
          end
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [p_prev ?q] => match goal with H : rng _ (p_prev q) _ |- _ => fwf_acc_by H end
      | context [p_head ?q] => match goal with H : rng _ (p_head q) _ |- _ => fwf_acc_by H end
      | context [p_window ?q] => match goal with H : rng _ (p_window q) _ |- _ => fwf_acc_by H end
      | context [p_strm ?q] => match goal with H : rng _ (p_strm q) _ |- _ => fwf_acc_by H end
      | context [zp_in ?q] => match goal with H : rng _ (zp_in q) _ |- _ => fwf_acc_by H end
      | _ =>
          first
            [ match goal with H : rng _ (?b - 4416) 4416 |- _ => lazymatch E with context [b] => fwf_acc_by H end end
            | match goal with H : rng _ ?b 5968 |- _ => lazymatch E with context [b] => fwf_acc_by H end end
            | match goal with H : rng _ AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) |- _ => fwf_acc_by H end ]
      end
  end.

Ltac fwf_clear :=
  repeat match goal with
         | H : rng _ _ _ |- _ => clear H
         | H : win_shad_rng _ _ _ |- _ => clear H
         end.

Ltac fwaF_close := lazymatch goal with |- acc_in _ _ => symexF_acc | _ => fwf_clear; fwa_close end.
