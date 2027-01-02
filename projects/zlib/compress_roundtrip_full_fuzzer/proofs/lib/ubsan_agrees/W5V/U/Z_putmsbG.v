(** * W5V.U.Z_putmsbG — putShortMSB at every deflateInit2 geometry, on the UBSan round-trip image (                  ;
      the U equivalent of plain W5R/P/Z_defl_put4G).

    Plain inlines the zlib trailer's two putShortMSB calls (W5R/P/Z_defl_put4G.defl_put4G walks them at G).  The
    UBSan build calls putShortMSB (       , a 28-instruction leaf: two pending_buf byte stores behind UBSan alignment /
    overflow / null checks).  Its base spec [W5V.U.Z_putmsb.putShortMSB_spec] is at DREP / DS_PEND.  This file states
    it at G in the form of [Z_flushpendG.flush_pending_specG]: (WS HS LB) after L, DREP -> DREPG + dszG, dlay_below ->
    dlay_belowG, DS_PEND (= 65536) -> 4 * LB, and the post carries dszG.  Consumer: [Zg_defl_finG.defl_fingG]
    (W5V/U and W5H/U), whose base record calls putShortMSB_spec.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_putmsb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState DeflateLz FillWinModel.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition putmsb_postG (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (WS HS LB : Z) (X : deflate_state) (b : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + (4 * LB))] m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ DREPG m' L (putShortMSB X b) /\ dszG (putShortMSB X b) WS HS LB.

(** putShortMSB moves only pending / pending_buf: the sizes stay. *)
Lemma dszG_putShortMSB : forall X b WS HS LB, dszG X WS HS LB -> dszG (putShortMSB X b) WS HS LB.
Proof.
  intros X b WS HS LB H.
  first [ exact H
        | unfold putShortMSB, put_byte; exact H
        | unfold putShortMSB, put_byte; dsred; exact H
        | unfold dszG, putShortMSB, put_byte in *; dsred; exact H ].
Qed.

Ltac pmchk := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) =>
  let kx := fresh "KX" in
  if_cases kx; [ exfalso; zify_cond kx; rewrite ?unsigned_lit in kx by lia; rewrite ?Z.mod_small in kx by lia; lia | ] end.

Ltac pmb2z := match goal with |- context [Z.b2z (_ <? _)] =>
  repeat match goal with |- context [Z.b2z (?x <? ?y)] => first [ rewrite (proj2 (Z.ltb_lt x y) ltac:(lia)) | rewrite (proj2 (Z.ltb_ge x y) ltac:(lia)) ] end;
  cbn [Z.b2z Z.lxor Pos.lxor] end.
Ltac pmrun := repeat (first [pmb2z | pmchk | zs]).

Lemma putShortMSB_specG : forall (L : dlay) (WS HS LB : Z) (X : deflate_state) (b bb lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREPG m L X -> dszG X WS HS LB -> mem_inv usegs m -> dlay_belowG L WS HS LB lo (bv_unsigned sp) ->
  lo <= bv_unsigned sp ->
  0 <= ds_pending X -> ds_pending X + 2 <= 4 * LB -> 0 <= b < 2^32 -> bb mod 2^32 = b ->
  a0 = wz (dl_As L) -> a1 = wz bb ->
  evt usegs (putmsb_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB X b m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_PUTSHORTMSB) fc None m (seg_rom usegs)).
Proof using All.
  intros until m. intros [ZS ST] SZ MI BEL LO RP0 RP2 RB0 RB1 -> ->. unfold Z_PUTSHORTMSB.
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO].
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_zs ZS. open_A GA. open_pendG Gpend. pose proof (lng_pend _ LENS) as Lpend.
  lay_openG LAY1. below_openG BEL.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 4 * LB)] m) as MUf. pose proof (wmono_refl usegs m) as WMf.
  assert (A8 : dl_As L mod 8 = 0) by (pose proof (lgo_s _ _ _ _ LAY1) as LS; unfold blk_ok in LS; lia).
  repeat zs. rewrite (land7_mod8 (dl_As L) A8).
  if_cases KB.
  { exfalso. zify_cond KB. lia. }
  pmrun.
  pb_store Gpend (ds_pending_buf X) (4 * ds_lit_bufsize X) (dl_Ab L) (ds_pending X) (wrap8 (Z.shiftr b 8)) ltac:(first [exact (srl8_rng bb b RB1 RB0) | exact (msb_b1 b bb RB0 RB1) | rewrite unsigned_lit by lia; exact (msb_b1 b bb RB0 RB1)]).
  pmrun.
  pb_store Gpend (arr_set (ds_pending_buf X) (ds_pending X) (wrap8 (Z.shiftr b 8))) (4 * ds_lit_bufsize X) (dl_Ab L) (ds_pending X + 1) (wrap8 (Z.land b 255)) ltac:(first [exact (srl0_rng bb b RB1 RB0) | exact (msb_b0 b bb RB0 RB1) | rewrite unsigned_lit by lia; exact (msb_b0 b bb RB0 RB1)]).
  pmrun.
  name_mem mB. tr_groupsG MUf WMf.
  apply evt_done. unfold putmsb_postG. do 16 eexists.
  split; [reflexivity|]. split; [exact MUf|]. split; [exact WMf|]. split; [assumption|].
  split; [split|].
  + unfold putShortMSB, put_byte. dsred. do 4 eexists. exact ZS.
  + unfold putShortMSB, put_byte.
    constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| unfold dpendG; dsred; exact Gpend| close_lens_set LENS | exact LAY1| exact GEO].
  + exact (dszG_putShortMSB X b WS HS LB SZ).
Qed.
