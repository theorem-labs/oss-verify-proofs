(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.D6U Require Defl6w_4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateSetters RefDeflateHdr4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader DeflateGz.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_4_free Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_5b_free Defl6_6_free Defl6_M_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout MemFill FillWinMem TreeMem BitsModel BitsModel2 RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import L1SymSplitE1.
Import ListNotations.

#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.

Local Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Unset Lia Cache. Unset Nia Cache.

Section FXG.

Section Walk.

Fixpoint nul_len (l : list Z) : nat :=
  match l with [] => O | b :: l' => if b =? 0 then O else Datatypes.S (nul_len l') end.

Definition gzx_flags (h : gz_header) : Z :=
  (if negb (gzh_text h =? 0) then 1 else 0) + (if negb (gzh_hcrc h =? 0) then 2 else 0)
  + (match gzh_extra h with Some _ => 4 | None => 0 end) + (match gzh_name h with Some _ => 8 | None => 0 end)
  + (match gzh_comment h with Some _ => 16 | None => 0 end).

Definition gzx1_st (h : gz_header) (X : deflate_state) : deflate_state :=
  put_byte (put_byte (put_byte (put_byte (put_byte (put_byte (put_byte (put_byte
    (set_strm X (cset_adler (ds_strm X) crc32_init)) 31) 139) 8) (gzx_flags h)) (Z.land (gzh_time h) 255))
    (Z.land (Z.shiftr (gzh_time h) 8) 255)) (Z.land (Z.shiftr (gzh_time h) 16) 255))
    (Z.land (Z.shiftr (gzh_time h) 24) 255).

Definition gzx2_st (h : gz_header) (X : deflate_state) : deflate_state :=
  let s := put_byte (put_byte X (Defl6w_4.gz_xfl X)) (Z.land (gzh_os h) 255) in
  match gzh_extra h with
  | Some _ => put_byte (put_byte s (Z.land (gzh_extra_len h) 255)) (Z.land (Z.shiftr (gzh_extra_len h) 8) 255)
  | None => s
  end.

Definition gzx3_st (h : gz_header) (X : deflate_state) : deflate_state :=
  set_gzindex (set_status (if negb (gzh_hcrc h =? 0) then crc_pending X 0 else X) EXTRA_STATE) 0.

Definition gzx_st (h : gz_header) (X : deflate_state) : deflate_state := gzx3_st h (gzx2_st h (gzx1_st h X)).

Lemma status_gzindex_comm : forall Y v w, set_status (set_gzindex Y w) v = set_gzindex (set_status Y v) w.
Proof using . intros Y v w. destruct Y. reflexivity. Qed.

Lemma gzx_st_eq : forall h X, ds_gzhead X <> 0 -> deflate_gzip_header_g h X = (gzx_st h X, None).
Proof using .
  intros h X Hg. unfold deflate_gzip_header_g. rewrite (proj2 (Z.eqb_neq _ _) Hg). cbv zeta.
  unfold gzx_st, gzx3_st, gzx2_st, gzx1_st, gzx_flags, Defl6w_4.gz_xfl.
  rewrite !DeflateSetters.level_put_byte, !DeflateSetters.strategy_put_byte, DeflateSetters.level_set_strm,
          DeflateSetters.strategy_set_strm, status_gzindex_comm.
  destruct (gzh_extra h); reflexivity.
Qed.

Lemma pb_put : forall s c,
  (forall i, 0 <= i < ds_pending s -> 0 <= arr_get (ds_pending_buf s) i < 256) ->
  0 <= ds_pending s < arr_len (ds_pending_buf s) ->
  forall i, 0 <= i < ds_pending (put_byte s c) -> 0 <= arr_get (ds_pending_buf (put_byte s c)) i < 256.
Proof using .
  intros s c Hb Hr i Hi. rewrite DeflateSetters.pending_put_byte in Hi. rewrite DeflateSetters.pending_buf_put_byte.
  destruct (Z.eq_dec i (ds_pending s)) as [->|Ne].
  - rewrite arr_get_set_same by lia. pose proof (wrap8_range c). lia.
  - rewrite arr_get_set_other by lia. apply Hb. lia.
Qed.

Lemma pblen_put : forall s c, arr_len (ds_pending_buf (put_byte s c)) = arr_len (ds_pending_buf s).
Proof using . intros s c. rewrite DeflateSetters.pending_buf_put_byte. apply arr_len_set. Qed.

End Walk.

End FXG.
