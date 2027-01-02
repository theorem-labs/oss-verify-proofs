(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5R.P.Z_defl_armsG — Z_defl_arms' two arms at every deflateInit2 geometry (mmap-port,           ; geometry pin,
      the deflate-arms kit rows of ORDER-1108; beside Z_defl_arms)

    [defl_lfG] (the last_flush store) and [defl_buferrG] (the three Z_BUF_ERROR exits) over Z_defl_kitG's context,
    invariant and continuations.  The proofs are Z_defl_arms' with the G layout tactics, the 17-field rep and the
    size equations of [dszG].  NEW. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                     md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_defl_arms.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 4ecda9c595e0e771604d55c179a09b7c *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.F_memcpy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast1
  ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section ARMSG.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs)
  (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctxG L WS HS LB inp rest0 lo r me.

Lemma defl_lfG : forall (Q : machine_state -> Prop) (X : deflate_state),
  DKEG L WS HS LB rest0 lo r F fc me Q (wz 0) (set_last_flush X (-1)) -> DKLG L WS HS LB flush rest0 lo r F fc me Q X.
Proof using L WS HS LB flush inp rest0 lo r F fc me CTX.
  intros Q X HK. unfold DKLG. intros until m'. intros (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO].
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA. lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold deflR. unfold defl_frame in FR. unfold defl_WG in MU.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m') as MUf. pose proof (wmono_refl psegs m') as WMf.
  zs. zs. zs. name_mem mA.
  tr_groupsG MUf WMf.
  eapply HK.
  split; [split|].
  - exact ZS.
  - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY1 | exact GEO].
  - split; [exact SZ|].
    split; [apply (dout_munch _ m' mA L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
    split; [exact ROOM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma defl_buferrG : forall (Q : machine_state -> Prop) (X : deflate_state) (pc : Z)
    (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y28 y29 y30 y31 : word) (m : mem),
  pc = (symaddr (Symbols.Plain.s_deflate + 0x180)%Z) \/ pc = (symaddr (Symbols.Plain.s_deflate + 0x4f0)%Z) \/ pc = (symaddr (Symbols.Plain.s_deflate + 0x1b8)%Z) ->
  DINVG L WS HS LB rest0 lo r me X m ->
  DKEG L WS HS LB rest0 lo r F fc me Q (wz (-5)) (fst (err_return X Z_BUF_ERROR)) ->
  evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (dl_S L)) y11 y12 y13 y14 y15 y16 y17
                       y18 y19 y20 y21 y22 (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31) F (wz pc) fc None m (seg_rom psegs)).
Proof using L WS HS LB inp rest0 lo r F fc me CTX.
  intros until m. intros HPC (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI) HK.
  assert (RLP : relro_clean m) by (apply (defl_relroG L WS HS LB inp rest0 lo r me CTX); exact MU).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  destruct (errmsg_cells _ RLP) as [GOTE TABE]. unfold Z_GOT_ERRMSG in GOTE. unfold Z_ERRMSG, Z_ERRMSG_PTRS in TABE, GOTE. cbn [map] in TABE.
  destruct DR as [ZS ST]. open_zs ZS. lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ (stg_geo _ _ _ _ ST)) as (Rgw & Rgh & Rgl).
  unfold defl_frame in FR. unfold defl_WG in MU.
  pose proof (munch_refl [(dl_S L, dl_S L + 112)] m) as MUg. pose proof (wmono_refl psegs m) as WMg.
  assert (FIN : forall mE, munch [(dl_S L, dl_S L + 112)] m mE -> wmono psegs m mE -> mem_inv psegs mE ->
            munch (defl_WG L WS HS LB rest0 lo r) me mE -> wmono psegs me mE ->
            rw_cells psegs mE (bv_unsigned (r_sp r) + -64) (defl_frame r) -> stk psegs mE lo (bv_unsigned (r_sp r) + -64) ->
            dzs mE L (cset_msg (ds_strm X) (MSG_ERR Z_BUF_ERROR)) ->
            DINVG L WS HS LB rest0 lo r me (fst (err_return X Z_BUF_ERROR)) mE).
  { intros mE MUg' WMg' MI' MU' WM' FR' STK' ZS'.
    split; [split|].
    - unfold err_return. cbn [fst]. dsred. exact ZS'.
    - apply DSTxG_set_strm; [intros HB; exact HB|].
      apply (DSTG_agree m mE L X ST). pose proof (stg_lay _ _ _ _ ST) as LAYs.
      eapply ag_blocksG_munch; [exact LAYs| lia| lia| lia| exact MUg'| exact WMg'| | | | |]; cbn [disjoint_from]; slia.
    - split; [unfold err_return; cbn [fst]; dsred; exact SZ|].
      split; [unfold err_return; cbn [fst]; dsred; apply (dout_munch _ m mE L rest0 _ DOUT ROOM MUg' WMg'); cbn [disjoint_from]; slia|].
      split; [unfold err_return; cbn [fst]; dsred; exact ROOM|].
      split; [exact FR'|]. split; [exact STK'|]. split; [exact MU'|]. split; [exact WM'| exact MI']. }
  destruct HPC as [->|[->| ->]].
  - zs. zs. zs. zs. name_mem mE. zs. zs.
    eapply HK. apply FIN; [exact MUg| exact WMg| eassumption| exact MU| exact WM| exact FR| exact STK|].
    unfold Z_BUF_ERROR, MSG_ERR. cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont orb Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double].
    do 4 eexists. unfold zs_call_cells, zs_priv_cells. cbn [app]. dsred. close_cells ZS.
  - zs. zs. zs. zs. zs. name_mem mE. zs. zs.
    eapply HK. apply FIN; [exact MUg| exact WMg| eassumption| exact MU| exact WM| exact FR| exact STK|].
    unfold Z_BUF_ERROR, MSG_ERR. cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont orb Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double].
    do 4 eexists. unfold zs_call_cells, zs_priv_cells. cbn [app]. dsred. close_cells ZS.
  - zs. zs. zs. zs. zs. name_mem mE. zs. zs.
    eapply HK. apply FIN; [exact MUg| exact WMg| eassumption| exact MU| exact WM| exact FR| exact STK|].
    unfold Z_BUF_ERROR, MSG_ERR. cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont orb Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double].
    do 4 eexists. unfold zs_call_cells, zs_priv_cells. cbn [app]. dsred. close_cells ZS.
Qed.

End ARMSG.
