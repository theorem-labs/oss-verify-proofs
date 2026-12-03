(* reloc14 d463312d5cfc60e44eeddebfbc17dfa6 *)
(*                          (            ,        row 33): r2 port of         D17b/D6A/FillWinF6aK.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FillWinF6aK. *)
(*                    (ASan deflate side, footprint form;           item 1): the footprint kit for fill_window's walk in
   the F form (FillWinF6aP / B / C / D / E / F / R / S / G, the replay of        's FillWin6a* through E1/SymEx2F's
   symexF). FWF RNG S sp p zp ds holds, at fill_window's own sp: the image and the image's shadow (crc32 reads the crc
   tables' shadow), the stack window [sp - FW_STK, sp), and the state, window, prev, head, z_stream and input, each with
   the shadow of its 64-byte windows (CalleeF6a.win_shad_rng, the form __asan_memcpy / __asan_memset take). fwf_facts
   opens it, with the shadow facts also in the form symex writes a shadow address (DeflKitF6a.wsr_divK); fwf_hook places
   an access by its address's shape (symexF_acc_hook0's fast path). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a CalleeF6a FillWin6aA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflKitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** * fill_window's footprint fact, at its own sp *)
Definition FWF (RNG : footprint) (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : Prop :=
  rng RNG IMG6A_RLO IMG6A_RLEN /\ rng RNG IMGSH6A_RLO IMGSH6A_RLEN /\ rng RNG (sp - FW_STK) FW_STK
  /\ rng RNG S dsl_SIZE /\ rng RNG (p_window p) (2 * ds_w_size ds) /\ rng RNG (p_prev p) (2 * ds_w_size ds)
  /\ rng RNG (p_head p) (2 * ds_hash_size ds) /\ rng RNG (p_strm p) zsl_SIZE
  (* (B) NULL next_in (unit-d; DeflKitF6a.DKF's guard): only a non-empty input is in the footprint *)
  /\ (0 < arr_len (cs_input (ds_strm ds)) -> rng RNG (zp_in zp) (arr_len (cs_input (ds_strm ds))))
  /\ win_shad_rng RNG S dsl_SIZE /\ win_shad_rng RNG (p_window p) (2 * ds_w_size ds)
  /\ win_shad_rng RNG (p_prev p) (2 * ds_w_size ds) /\ win_shad_rng RNG (p_head p) (2 * ds_hash_size ds)
  /\ win_shad_rng RNG (p_strm p) zsl_SIZE
  /\ (0 < arr_len (cs_input (ds_strm ds)) -> win_shad_rng RNG (zp_in zp) (arr_len (cs_input (ds_strm ds)))).

(** FWF opened, with literal sizes, and the five heap regions' shadow in symex's address form *)
Lemma fwf_facts : forall RNG mem S sp p zp ds,
  fw_pre s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc FW_STK mem S sp p zp ds ->
  FWF RNG S sp p zp ds ->
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) /\ rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) /\ rng RNG (sp - 4416) 4416
  /\ rng RNG S 5968 /\ rng RNG (p_window p) (2 * ds_w_size ds) /\ rng RNG (p_prev p) (2 * ds_w_size ds)
  /\ rng RNG (p_head p) (2 * ds_hash_size ds) /\ rng RNG (p_strm p) 112
  (* (B) NULL next_in (unit-d; DeflKitF6a.DKF's guard): only a non-empty input is in the footprint *)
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
  pose proof (fp_S _ _ _ _ _ _ _ _ _ _ _ HFW) as LS. pose proof (fp_W _ _ _ _ _ _ _ _ _ _ _ HFW) as LW.
  pose proof (fp_PV _ _ _ _ _ _ _ _ _ _ _ HFW) as LPV. pose proof (fp_HD _ _ _ _ _ _ _ _ _ _ _ HFW) as LHD.
  pose proof (fp_strm _ _ _ _ _ _ _ _ _ _ _ HFW) as LZ. pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as HW.
  pose proof (wf_wsr _ _ _ HW) as Vws. pose proof (wf_hsr _ _ _ HW) as Vhs.
  unfold dsl_SIZE, zsl_SIZE in LS, LZ.
  destruct HF as (I & IS & K & RS & RW & RP & RH & RZ & RN & WS & WW & WP & WH & WZ & WN).
  unfold IMG6A_RLO, IMG6A_RLEN, IMGSH6A_RLO, IMGSH6A_RLEN, FW_STK, dsl_SIZE, zsl_SIZE in *.
  repeat (split; [assumption|]).
  split; [exact (DeflKitF6a.wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) WS)|].
  split; [exact (DeflKitF6a.wsr_divK RNG (p_window p) (2 * ds_w_size ds) ltac:(lia) ltac:(lia) WW)|].
  split; [exact (DeflKitF6a.wsr_divK RNG (p_prev p) (2 * ds_w_size ds) ltac:(lia) ltac:(lia) WP)|].
  split; [exact (DeflKitF6a.wsr_divK RNG (p_head p) (2 * ds_hash_size ds) ltac:(lia) ltac:(lia) WH)|].
  exact (DeflKitF6a.wsr_divK RNG (p_strm p) 112 ltac:(lia) ltac:(lia) WZ).
Qed.

(* the callees' shadow facts from a region's: a slice's windows (for __asan_memcpy / __asan_memset) and a slice's own
   shadow in shz0's form (for adler32 / crc32) *)
Lemma fwf_wsr_sub : forall RNG P n P' n', win_shad_rng RNG P n -> 0 <= P <= P' -> 0 <= n' -> P' + n' <= P + n ->
  win_shad_rng RNG P' n'.
Proof. exact DeflKitF6a.wsr_subK. Qed.

Lemma fwf_wsr_shz : forall RNG P n P' n', win_shad_rng RNG P n -> 0 <= P <= P' -> 0 < n' -> P' + n' <= P + n ->
  rng RNG (shadow_of P') (Z.of_nat (nshz P' n')).
Proof.
  intros RNG P n P' n' H H1 H2 H3. apply DeflKitF6a.wsr_shzK; [lia | lia |].
  eapply fwf_wsr_sub; [exact H | lia | lia | lia].
Qed.

End FXG.

(* all of FWF's facts into the context, unnamed (the hook finds them by their type) *)
Ltac fwf_open HF HFW :=
  pose proof (fwf_facts _ _ _ _ _ _ _ HFW HF)
    as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?).
(* ... once per goal: a run calls it just before symexF *)
Ltac fwf_ensure HF HFW :=
  lazymatch goal with
  | H : rng _ AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) |- _ => idtac
  | _ => fwf_open HF HFW
  end.

Ltac fwf_div_lia :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.
(* an index the code wrapped to 32 bits (window[(strstart - insert) mod 2 ^ 32]) is unwrapped first: these files keep
   lia's euclidean division off *)
Ltac fwf_acc_by H :=
  eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | first [lia | rewrite ?Z.mod_small by lia; lia]].
Ltac fwf_acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | fwf_div_lia].

(* an access by its address: a shadow byte of prev, head, the window, the z_stream or the state; else prev, head, the
   window, the z_stream, the input, the frame, the state, the image *)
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
            | match goal with H : rng _ AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) |- _ => fwf_acc_by H end ]
      end
  end.

(* FWF's facts out of the context again: symexF closes the access goals itself, and the facts slow every later lia and
   hypothesis search (fill_window's prologue closer: 22.6 s with them) *)
Ltac fwf_clear :=
  repeat match goal with
         | H : rng _ _ _ |- _ => clear H
         | H : win_shad_rng _ _ _ |- _ => clear H
         end.

(* a side goal of a footprint run: an access by symexF_acc (whose fast path the walk file sets to fwf_hook), any other
   goal as FillWin6aA.fwa_close without FWF's facts *)
Ltac fwaF_close := lazymatch goal with |- acc_in _ _ => symexF_acc | _ => fwf_clear; fwa_close end.
