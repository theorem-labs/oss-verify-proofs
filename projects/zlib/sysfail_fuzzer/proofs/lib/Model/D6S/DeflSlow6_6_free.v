(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflSlow6_6_free to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6S/DeflSlow6_6.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import Segs6 DS6 Callee6 DeflBlkApi6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_5_free. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import TreesRod.
Import ListNotations.
Local Open Scope Z_scope.
 
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

 

Section FXG.
Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Lemma wrap32_range' : forall z, 0 <= wrap32 z < 2 ^ 32.
Proof. intros z. rewrite wrap32_mod. apply Z.mod_pos_bound. lia. Qed.
Lemma cell_low4 : forall segs m a v, cell segs m a 8 v -> 0 <= a -> a + 8 <= 2 ^ 64 -> cell segs m a 4 v.
Proof.
  intros segs m a v H Ha Ha8. unfold cell in *.
  pose proof (rdn_firstn segs m 8 (zw a) _ 4 H ltac:(lia)) as H4. exact H4.
Qed.
End FXG.
Section FXG.
Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation ins_str := (DeflSlow6_2_free.ins_str).
Definition insl_st (X : deflate_state) (mi : Z) : deflate_state :=
  set_prev_length (if ds_strstart X + 1 <=? mi then ins_str (set_strstart X (ds_strstart X + 1)) (ds_strstart X + 1)
                   else set_strstart X (ds_strstart X + 1))
                  (ds_prev_length X - 1).
Lemma insl_strstart : forall X mi, ds_strstart (insl_st X mi) = ds_strstart X + 1.
Proof. intros X mi. unfold insl_st, DeflSlow6_2_free.ins_str. destruct (_ <=? _); dsred; reflexivity. Qed.
Lemma insl_prev_length : forall X mi, ds_prev_length (insl_st X mi) = ds_prev_length X - 1.
Proof. intros X mi. unfold insl_st, DeflSlow6_2_free.ins_str. destruct (_ <=? _); dsred; reflexivity. Qed.
Definition exit_st (X : deflate_state) : deflate_state :=
  set_strstart (set_match_available (set_match_length X 2) 0) (ds_strstart X + 1).
Definition fb_bufp (X : deflate_state) : Z :=
  if ds_block_start X <? 0 then 0 else W + wrap32 (ds_block_start X).
Definition fb_len (X : deflate_state) : Z := wrap64 (ds_strstart X - ds_block_start X).
Lemma bs_facts : forall bs, - 2 ^ 63 <= bs < 2 ^ 63 ->
  szwrap 64 (bs mod 2 ^ 64) = bs /\ (bs mod 2 ^ 64) mod 2 ^ 32 = wrap32 bs /\ 0 <= bs mod 2 ^ 64 < 2 ^ 64.
Proof.
  intros bs Hbs. split; [rewrite szwrap_mod by lia; apply szwrap_small; lia|].
  split; [rewrite wrap32_mod; apply mod_pow2_le; lia|].
  apply Z.mod_pos_bound. lia.
Qed.
Lemma len_fact : forall a bs, zw (a - bs mod 2 ^ 64) = zw (wrap64 (a - bs)).
Proof.
  intros a bs. apply zw_eqm. rewrite wrap64_mod, Z.mod_mod by lia.
  rewrite Zminus_mod_idemp_r. reflexivity.
Qed.
Definition FPR (rs rS : reg) (R : bvmap 5 word) : Prop := getr R rs = zw strm /\ getr R rS = zw S.
Lemma fp_len_eq : forall X, 0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) ->
  fp_len X = (if cs_avail_out (ds_strm X) <? ds_pending X then cs_avail_out (ds_strm X) else ds_pending X)
  /\ 0 <= fp_len X <= ds_pending X /\ fp_len X <= cs_avail_out (ds_strm X).
Proof.
  intros X Hp Ha. unfold fp_len. rewrite wrap32_mod, Z.mod_small by lia.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia.
Qed.
Definition avail_pc (X : deflate_state) (pz pnz : word) : word :=
  if cs_avail_out (ds_strm X) =? 0 then pz else pnz.
End Walk.
End FXG.
