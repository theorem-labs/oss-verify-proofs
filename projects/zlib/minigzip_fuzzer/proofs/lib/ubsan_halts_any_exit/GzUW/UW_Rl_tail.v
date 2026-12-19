(** * GzUW.UW_Rl_tail — deflate_rle's tail tests on gzio_fuzzer's patched UBSan link (0x21c8c .. 0x21ce0, 0x21dc0)
    (U-B2 row 15,                 , 2026-10-22)

    The U twin of the plain lineage's GzDA.Rl_tail's [rle_tail] and [rle_symC] (no UBSan guard in this stretch;
    the avail_out test after the loop's flush is [UW_Rl_fbA.rleU_aout], the two return codes after the tail's
    flushes are [UW_Rl_fbB.rleU_finB] / [UW_Rl_fbC.rleU_finC]):
    - 0x21c8c [rleU_tail]: out of input: insert = 0 ([sw zero,44(s8)]) and, at Z_FINISH, the last flush block
      (0x21c98), else the sym_next test (0x21cd8);
    - 0x21cd8 [rleU_symC]: block_done (0x21dc0, a0 = 1) if no symbol is pending, else a flush block (0x21ce0). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_model
  Z_slow_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_Rl_defs UW_Rl_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section RTAIL.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte)
  (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.

Lemma rleU_tail : forall (Q : machine_state -> Prop) (Y : deflate_state),
  0 <= flush <= 5 ->
  (flush = Z_FINISH -> RKU L flush rest0 lo r fj F fc me Q UR_FBB (set_insert Y 0)) ->
  (flush <> Z_FINISH -> RKU L flush rest0 lo r fj F fc me Q UR_SYMC (set_insert Y 0)) ->
  RKU L flush rest0 lo r fj F fc me Q UR_TAIL Y.
Proof using CTX inp.
  intros Q Y HFL KB KC. unfold RKU. intros until m'. intros (DR & DOUT & ROOM & FR & STK & MU & WM & MI).
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. open_D GD.
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold rleRU, UR_TAIL. unfold rleU_frame in FR. unfold slow_W in MU. unfold Z_FINISH in KB, KC.
  unfold RKU, rleRU, UR_FBB, UR_SYMC in KB, KC.
  name_mem mA.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  zs. zs. name_mem mB.
  assert (SI : RINVU L rest0 lo r fj me (set_insert Y 0) mB).
  { tr_groups MUf WMf.
    split; [split|].
    - exact ZS.
    - constructor; [do 5 eexists; exact GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY1].
    - split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
  + eapply (KC ltac:(lia)). exact SI.
  + eapply (KB ltac:(lia)). exact SI.
Qed.

Lemma rleU_symC : forall (Q : machine_state -> Prop) (Z1 : deflate_state),
  0 <= ds_sym_next Z1 < 2^31 ->
  (ds_sym_next Z1 = 0 -> RKretU L rest0 lo r fj F fc me Q 1 Z1) ->
  (ds_sym_next Z1 <> 0 -> RKU L flush rest0 lo r fj F fc me Q UR_FBC Z1) ->
  RKU L flush rest0 lo r fj F fc me Q UR_SYMC Z1.
Proof using.
  intros Q Z1 Rsn K0 KC. unfold RKU. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [_ ST]. destruct ST as [GA _ _ GD _ _ _ _ _ _ _ _ _ _ _ LAY1]. open_D GD. unfold rleRU, UR_SYMC.
  unfold RKretU, UR_EPI in K0. unfold RKU, rleRU, UR_FBC in KC.
  zs. zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
  - zs. eapply (K0 ltac:(lia)). exact SI.
  - eapply (KC ltac:(lia)). exact SI.
Qed.
End RTAIL.
