(* reloc-zl14g5 453574c6125817e5fe44254f67aa2cd7 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.InitMem plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep asan_agrees.P.Z_dkit asan_agrees.P.Z_trees_iface asan_agrees.P.Z_defl_iface asan_agrees.P.Z_slow_kit asan_agrees.P.Z_tr_kit asan_agrees.P.Z_fw_slide
     asan_agrees.P.Zg_defl_iface plain_halts.P.Zg_sto_model asan_agrees.P.Zg_sto_ole asan_agrees.P.Zg_sto_kit asan_agrees.P.Zg_sto_rdo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel
     RefDeflStored1 RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflStored9 RefDeflSafeS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_STO_HW1 : Z := 0x1aca0.
Definition Z_STO_APPEND : Z := 0x1abfc.

Lemma strm_set_matches : forall s v, ds_strm (set_matches s v) = ds_strm s. Proof. reflexivity. Qed.
Lemma strm_set_strstart : forall s v, ds_strm (set_strstart s v) = ds_strm s. Proof. reflexivity. Qed.
Lemma strm_set_window : forall s v, ds_strm (set_window s v) = ds_strm s. Proof. reflexivity. Qed.
Lemma win_set_strstart : forall s v, ds_window (set_strstart s v) = ds_window s. Proof. reflexivity. Qed.
Lemma win_set_matches : forall s v, ds_window (set_matches s v) = ds_window s. Proof. reflexivity. Qed.

Lemma hw_sl_fix : forall s, ds_high_water (sl_fix s) = ds_high_water s.
Proof. intros s. unfold sl_fix. destruct (ds_matches s <? 2); dsred; destruct (_ <? ds_insert _); dsred; reflexivity. Qed.

Lemma sl_fix_dec : forall s,
  sl_fix s = set_insert (set_matches s (if ds_matches s <? 2 then ds_matches s + 1 else ds_matches s))
                        (if ds_strstart s <? ds_insert s then ds_strstart s else ds_insert s).
Proof.
  intros s. unfold sl_fix. destruct (ds_matches s <? 2); dsred; destruct (ds_strstart s <? ds_insert s); destruct s; reflexivity.
Qed.


Section USED.
Variables (L : dlay) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).


Definition app_st (inp : list Z) (W : deflate_state) (used : Z) : deflate_state :=
  set_block_start (set_insert (set_strstart
    (set_window W (arr_upd (ds_window W) (ds_strstart W) (arr_slice (arr_of_list inp) (cs_next_in (ds_strm W) - used) used)))
    (ds_strstart W + used)) (ins_add (ds_insert W) used (ds_w_size W))) (ds_strstart W + used).


Variables (Q : machine_state -> Prop) (lz : Z) (XL : deflate_state).
Let used := ai0 - cs_avail_in (ds_strm XL).
Hypothesis HVL : so_inv XL.
Hypothesis WS : ds_w_size XL = 32768.
Hypothesis INP : cs_input (ds_strm XL) = arr_of_list inp.
Hypothesis RAI0 : 0 <= ai0 < 2^31.
Hypothesis RAIL : 0 <= cs_avail_in (ds_strm XL) <= ai0.
Hypothesis RUNI : used <= cs_next_in (ds_strm XL).



End USED.
