
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(** * GzUW.UW_Hf_tail — deflate_huff's small points on gzio_fuzzer's patched UBSan link (U-B2 row 15, port-design,
    2026-10-22)

    The U twin of the plain lineage's GzDA.Hf_tail.  flush_pending is a call on U (inlined on plain), so s0..s5 hold
    across the flush blocks and the finish points are [HKU] points.  Every [strm] read checks [strm] for NULL and
    8-alignment first (UBSan; to the trap 0x217ec), which [uwalk] discharges.
    - 0x21668 [huffU_aexit]: after the loop's flush block, return need_more if avail_out == 0, else loop;
    - 0x21684 [huffU_tail]: out of input: need_more if flush == Z_NO_FLUSH; else insert = 0 and, at Z_FINISH, the
      last flush block (0x21694), else the sym_next test;
    - 0x216dc [huffU_symC]: block_done if no symbol is pending, else a flush block (0x216e4);
    - 0x21758 / 0x217ac [huffU_finB] / [huffU_finC]: finish_started / finish_done and need_more / block_done. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import InitMem Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_kit
  Z_ukit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_Hf_defs UW_Hf_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section HTAIL.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte)
  (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.

Lemma huffU_aexit : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 ->
  (cs_avail_out (ds_strm Z0) = 0 -> HKretU L rest0 lo r fj F fc me Q 0 Z0) ->
  (cs_avail_out (ds_strm Z0) <> 0 -> HKU L flush rest0 lo r fj F fc me Q UH_HEAD Z0) ->
  HKU L flush rest0 lo r fj F fc me Q UH_AOUT Z0.
Proof using CTX inp.
  intros Q Z0 Rao KR KH0. unfold HKU. intros until m'. intros SI. pose proof SI as (DR & _).
  pose proof (lo_S L (sc_lay _ _ _ _ _ _ CTX)) as (LS0 & LS8 & LS63).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1].
  open_zs ZS. open_A GA. unfold UH_AOUT, hufRU.
  unfold HKretU, UH_EPI in KR. unfold HKU, hufRU, UH_HEAD in KH0.
  uwalk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x1ec)%Z) UH_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_huff + 0x1ec)%Z). zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - eapply (KH0 KB). exact SI.
  - zs. replace (wz (cs_avail_out (ds_strm Z0))) with (wz 0) by (f_equal; lia).
    eapply (KR KB). exact SI.
Qed.

Lemma huffU_tail : forall (Q : machine_state -> Prop) (Y : deflate_state),
  0 <= flush <= 5 ->
  (flush = 0 -> HKretU L rest0 lo r fj F fc me Q 0 Y) ->
  (flush = Z_FINISH -> HKU L flush rest0 lo r fj F fc me Q UH_FBB (set_insert Y 0)) ->
  (flush <> 0 -> flush <> Z_FINISH -> HKU L flush rest0 lo r fj F fc me Q UH_SYMC (set_insert Y 0)) ->
  HKU L flush rest0 lo r fj F fc me Q UH_TAIL Y.
Proof using CTX inp.
  intros Q Y HFL K0 KB KC. unfold HKU. intros until m'. intros (DR & DOUT & ROOM & FR & STK & MU & WM & MI).
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. open_D GD.
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold hufRU, UH_TAIL. unfold huffU_frame in FR. unfold slow_W in MU. unfold Z_FINISH in KB, KC.
  unfold HKretU, UH_EPI in K0. unfold HKU, hufRU, UH_FBB, UH_SYMC in KB, KC.
  name_mem mA.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  zstep. if_cases KF0; zify_cond KF0; rewrite ?unsigned_lit in KF0 by lia.
  - zs. zs. eapply (K0 ltac:(lia)).
    split; [split; [exact ZS| constructor; [do 5 eexists; exact GA| exact GB| exact GC| do 5 eexists; exact GD| exact Glt
                                            | exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin
                                            | exact Gprev| exact Ghead| exact Gpend| exact LENS| exact LAY1]]|].
    split; [exact DOUT|]. split; [exact ROOM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|].
    split; [exact WM| exact MI].
  - zs. zs. name_mem mB.
    assert (SI : HINVU L rest0 lo r fj me (set_insert Y 0) mB).
    { tr_groups MUf WMf.
      split; [split|].
      - exact ZS.
      - constructor; [do 5 eexists; exact GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
          | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
          | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY1].
      - split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
        split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
    + eapply (KC ltac:(lia) ltac:(lia)). exact SI.
    + eapply (KB ltac:(lia)). exact SI.
Qed.

Lemma huffU_symC : forall (Q : machine_state -> Prop) (Z1 : deflate_state),
  0 <= ds_sym_next Z1 < 2^31 ->
  (ds_sym_next Z1 = 0 -> HKretU L rest0 lo r fj F fc me Q 1 Z1) ->
  (ds_sym_next Z1 <> 0 -> HKU L flush rest0 lo r fj F fc me Q UH_FBC Z1) ->
  HKU L flush rest0 lo r fj F fc me Q UH_SYMC Z1.
Proof using.
  intros Q Z1 Rsn K0 KC. unfold HKU. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [_ ST]. destruct ST as [GA _ _ GD _ _ _ _ _ _ _ _ _ _ _ LAY1]. open_D GD. unfold hufRU, UH_SYMC.
  unfold HKretU, UH_EPI in K0. unfold HKU, hufRU, UH_FBC in KC.
  zs. zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
  - zs. eapply (K0 ltac:(lia)). exact SI.
  - eapply (KC ltac:(lia)). exact SI.
Qed.

Lemma huffU_finB : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 -> ds_wrap Z0 <> 0 -> - 2 <= ds_wrap Z0 <= 2 ->
  HKretU L rest0 lo r fj F fc me Q (if cs_avail_out (ds_strm Z0) =? 0 then 2 else 3) Z0 ->
  HKU L flush rest0 lo r fj F fc me Q UH_FINB Z0.
Proof using CTX inp.
  intros Q Z0 Rao NW RW KR. unfold HKU. intros until m'. intros SI. pose proof SI as (DR & _).
  pose proof (lo_S L (sc_lay _ _ _ _ _ _ CTX)) as (LS0 & LS8 & LS63).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1].
  open_zs ZS. open_A GA. unfold UH_FINB, hufRU.
  unfold HKretU, UH_EPI in KR.
  uwalk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x2dc)%Z) UH_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_huff + 0x2dc)%Z). zstep. if_cases KAO; zify_cond KAO; rewrite ?unsigned_lit in KAO by lia.
  - zs. zs. zstep. if_cases KP; zify_cond KP; rewrite ?unsigned_lit in KP by lia.
    + replace (wz 2) with (wz (if cs_avail_out (ds_strm Z0) =? 0 then 2 else 3))
        by (replace (cs_avail_out (ds_strm Z0) =? 0) with true by (symmetry; apply Z.eqb_eq; lia); reflexivity).
      eapply KR. exact SI.
    + zs. rewrite ?sx32_wz by lia. zstep. if_cases KW; zify_cond KW; rewrite ?unsigned_lit in KW by lia.
      * replace (wz 2) with (wz (if cs_avail_out (ds_strm Z0) =? 0 then 2 else 3))
          by (replace (cs_avail_out (ds_strm Z0) =? 0) with true by (symmetry; apply Z.eqb_eq; lia); reflexivity).
        eapply KR. exact SI.
      * exfalso. apply NW. lia.
  - zs. zs. replace (wz 3) with (wz (if cs_avail_out (ds_strm Z0) =? 0 then 2 else 3))
      by (replace (cs_avail_out (ds_strm Z0) =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
    eapply KR. exact SI.
Qed.

Lemma huffU_finC : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 ->
  HKretU L rest0 lo r fj F fc me Q (if cs_avail_out (ds_strm Z0) =? 0 then 0 else 1) Z0 ->
  HKU L flush rest0 lo r fj F fc me Q UH_FINC Z0.
Proof using CTX inp.
  intros Q Z0 Rao KR. unfold HKU. intros until m'. intros SI. pose proof SI as (DR & _).
  pose proof (lo_S L (sc_lay _ _ _ _ _ _ CTX)) as (LS0 & LS8 & LS63).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1].
  open_zs ZS. open_A GA. unfold UH_FINC, hufRU. unfold HKretU, UH_EPI in KR.
  uwalk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x348)%Z) UH_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_huff + 0x348)%Z). zstep. if_cases KAO; zify_cond KAO; rewrite ?unsigned_lit in KAO by lia.
  - replace (wz (cs_avail_out (ds_strm Z0))) with (wz (if cs_avail_out (ds_strm Z0) =? 0 then 0 else 1))
      by (replace (cs_avail_out (ds_strm Z0) =? 0) with true by (symmetry; apply Z.eqb_eq; lia); f_equal; lia).
    eapply KR. exact SI.
  - zs. replace (wz 1) with (wz (if cs_avail_out (ds_strm Z0) =? 0 then 0 else 1))
      by (replace (cs_avail_out (ds_strm Z0) =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
    eapply KR. exact SI.
Qed.

End HTAIL.
