(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit Z_slow_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_defl_iface Z_fw_model Z_fw_kit Z_fw_high Z_readbuf Z_ukit
     Zg_adler32_iface Zg_readbuf Zg_fw_model Zg_fw_insert Zg_fw_tail.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState DeflateLz FillWinModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UCrc_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
(* kr_t_Zg_fw_read: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
(*         2026-11-08: the compress lineage's U/Zg_fw_tail defines [brc]; gzio's does not, so it is local here *)
Local Ltac brc := let K := fresh "K" in zstep; if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia |].

Section READ.
Variables (L : dlay) (inp : list Z) (nout lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : fw_ctx L inp nout lo r me.
Hypothesis HADL : adler32_stmt.
Hypothesis HCRC : crc32_stmtU.

Lemma fwg_read : forall (X : deflate_state) (more : Z)
    (y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y19 y28 y29 y30 y31 : word) (m : mem),
  FWINV L inp lo r me X m -> fw_wf 32768 32768 X -> cs_avail_in (ds_strm X) < 2^31 ->
  din_tie inp X ->
  more = ds_window_size X - ds_lookahead X - ds_strstart X -> (more = 0 -> 262 < ds_lookahead X) ->
  (cs_avail_in (ds_strm X) <> 0 -> 262 <= ds_lookahead X + more) ->
  evt usegs (fw_post_gen r F fc L (fill_window_high (fwB X more)) inp lo me)
    (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -96)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz more) y10 (wz (ds_strstart X)) y12 y13 y14 y15 y16 y17
             (wz (dl_As L + 5932)) y19 (wz 3) (wz 32) (wz 2) (wz 261) (wz 32506) (wz 1) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
        F (wz Z_FW_READ) fc None m (seg_rom usegs)).
(*         2026-11-08 (gzio): y23 dropped, see                                          2026-11-07 (hand): the 1.4 UBSan register roles (prologue 0x1f948..0x1f964): s7 = 261 (`li s7,261`),
   s8 = w_size - 262 = 32506 (`add s8,s3,-262`, w_size 32768 by fw_wf), s9 = 1 (`li s9,1`); none is written again
   before the epilogue. The draft kept the 1.3.1 roles (s7 = w_size - 262, s8 = 261, s9 the caller's). y23 is now
   unused; it stays a binder so the binder positions do not move. *)
Proof using HADL HCRC CTX nout.
  intros until m. intros INV FW AI TIE EM ZM FULL. unfold Z_FW_READ.
  (*          gzio's 1.4 frame is `exists j0, rw_cells ..` (8 junk bytes on top); take j0 out first, so the call's
     transport (Lib/Tac post_call, which reads `rw_cells segs m ..` hypotheses only) carries the frame across *)
  pose proof INV as INV0. destruct INV as (DR & DIN & (j0 & FR) & STK & MU & WM & MI). unfold fw_W in MU. unfold fw_frame in FR.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY0 BEL IO DIN0]. unfold Z_FILLWIN_STACK in LOsp.
  destruct DR as [ZS ST]. pose proof (st_lay _ _ _ _ ST) as LAY. lay_open LAY. pose proof BEL as BEL'. below_open BEL'. pose proof IO as IO'. io_open IO'.
  pose proof FW as FW0. destruct FW as [_ _ Wwl Wwsz _ _ _ _ _ _ _ Wins Wlook Wsl _ _ _ Wni Wai Winl Wti Wwr Wad1 Wad2 _ _ _ Wib].
  pose proof TIE as TIEc. destruct TIE as [TIE1 TIE2]. rewrite TIE1, arr_len_of_list in Winl.
  open_DST ST. open_A GA. open_zs ZS.
  destruct (lo_S L LAY) as (_ & LSm & _).
  assert (MS1 : ds_strstart X mod 4294967296 = ds_strstart X) by (apply Z.mod_small; lia).
  assert (LSa : Z.land (dl_S L) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; lia).
  zs. zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  { exfalso; lia. }
  zs. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  { exfalso; apply K2; exact LSa. }
  zs. zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  {
    rewrite (fwB_0 X more) by lia. apply (fw_high L inp nout lo r F fc me CTX X); [exact INV0| exact FW0]. }
  zs.
  zs.
  zs.
  zs.
  brc.
  zs. zs. zs. zstep.
  replace (0 <? dl_Aw L) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (dl_Aw L + ds_strstart X mod 4294967296 <? 1) with false by (symmetry; apply Z.ltb_ge; rewrite Z.mod_small by lia; lia).
  cbn [Z.b2z Z.lxor]. if_false.
  zs.
  zs.
  zstep. if_cases K6; rewrite ?MS1 in K6; zify_cond K6; rewrite ?unsigned_lit in K6 by lia.
  { exfalso; lia. }
  zs. zs. zstep.
  replace (ds_lookahead X + (dl_Aw L + ds_strstart X mod 4294967296) <? 1) with false by (symmetry; apply Z.ltb_ge; rewrite MS1; lia).
  cbn [Z.b2z Z.lxor]. if_false.
  zs.
  replace (ds_lookahead X + (dl_Aw L + ds_strstart X mod 4294967296)) with (dl_Aw L + (ds_strstart X + ds_lookahead X)) by (rewrite MS1; lia).
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -96)) = bv_unsigned (r_sp r) + -96) by (apply unsigned_lit; lia).
  pose proof MU as MUb. clear MU.
  destruct INV0 as (DRc & DINc & FRc & STKc & MUc & WMc & MIc). clear MUc.
  zstep. call (read_buf_win_spec HADL HCRC L X inp nout lo more (ds_strstart X + ds_lookahead X) (dl_Aw L + (ds_strstart X + ds_lookahead X))).
  all: try first [assumption | reflexivity | lia | (unfold Z_FILLWIN_STACK, Z_READBUF_STACK in *; lia) | eassumption].
  all: try (rewrite ESP; assumption).
  all: try (rewrite ESP; lia).
  all: try (rewrite ESP; below_close).
  all: try (intros W1; destruct (Z.eq_dec (ds_wrap X) 1) as [E1|E1]; [exact (Wad1 E1)| apply Wad2; lia]).
  rewrite (fwB_pos X more K3).
  pose proof (read_buf_small X (ds_strstart X + ds_lookahead X) more) as RBS.
  cbv zeta in RBS. destruct RBS as (S1 & S2 & S3 & S4 & S5 & S6 & S7).
  set (R := read_buf X (RB_window (ds_strstart X + ds_lookahead X)) more) in *.
  pose proof (read_buf_wf 32768 32768 X (ds_strstart X + ds_lookahead X) more FW0 eq_refl ltac:(lia) ltac:(lia)) as RW.
  cbv zeta in RW. destruct RW as (RW1 & _).
  rewrite ESP in PC.
  pose proof (conj PC0 (conj POST (conj (ex_intro (fun j => rw_cells usegs _ _ (fw_frame j r)) j0 FR)(conj PC (conj MUb (conj WMc MI0)))))) as FWI.
  eapply (fwg_tail L inp nout lo r F fc me CTX (fst R) (snd R)
    _ _ _ _ _ _ _ _ _ _ _ _ _ (wz 32506) _ _ _ _ _ FWI).   (*          gzio's y23 = s8, 32506 at 1.4 (w_size - 262) *)
  - exact RW1.
  - pose proof S1 as E1. unfold rb_len in E1. destruct (Z.ltb_spec more (cs_avail_in (ds_strm X))); lia.
  - pose proof S1 as E1. pose proof S3 as E3. pose proof S4 as E4. unfold rb_len in E1. destruct (Z.ltb_spec more (cs_avail_in (ds_strm X))); lia.
  - intros Hs. pose proof S1 as E1. pose proof S2 as E2. unfold rb_len in E1. destruct (Z.ltb_spec more (cs_avail_in (ds_strm X))); lia.
Qed.
End READ.
