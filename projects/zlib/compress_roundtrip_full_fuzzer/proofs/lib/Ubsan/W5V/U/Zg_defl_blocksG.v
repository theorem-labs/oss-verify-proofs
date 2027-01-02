(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Zg_defl_blocksG — U G copy of                        at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)

(* gp-strip (                  ): live W5V/U/Zg_defl_blocks.v md5                                 , record proofs -> DEV STUB (record-base) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem ubsan_halts.P.Z_kit
  ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_adler32_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_fw_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fw_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_flushpendG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.F_memcpy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.RefDeflFastM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_defl_armsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5V.U.Zg_defl_blocks.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflSlow6
  ubsan_halts.Z.RefDeflSafeS ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma cfg_cell_atG : forall m a, relro_clean m ->
  (a = (symaddr (Symbols.Ubsan.s_configuration_table + 0x48)%Z) \/ a = (symaddr (Symbols.Ubsan.s_configuration_table + 0x58)%Z) \/ a = (symaddr (Symbols.Ubsan.s_configuration_table + 0x68)%Z) \/ a = (symaddr (Symbols.Ubsan.s_configuration_table + 0x78)%Z) \/ a = (symaddr (Symbols.Ubsan.s_configuration_table + 0x88)%Z) \/ a = (symaddr (Symbols.Ubsan.s_configuration_table + 0x98)%Z)) ->
  rw_cells usegs m a [C8 (wz Z_DEFLATE_SLOW)].
Proof. first [exact
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_defl_blocks.cfg_cell_at | intros; eapply
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_defl_blocks.cfg_cell_at; eassumption |
  intros; eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_defl_blocks.cfg_cell_at;
  eauto]. Qed. (*         G: ident *)

Lemma cfg_cellG : forall m lv, relro_clean m -> 4 <= lv <= 9 -> rw_cells usegs m (Z_CFG_TABLE + 16 * lv + 8) [C8 (wz Z_DEFLATE_SLOW)].
Proof. first [exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_defl_blocks.cfg_cell |
  intros; eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_defl_blocks.cfg_cell;
  eassumption | intros; eapply
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_defl_blocks.cfg_cell; eauto]. Qed. (*
  G: ident *)

(** A post [A /\ dszG .. /\ C] is closed from [A /\ C] and the size fact. *)
Ltac fp_postG2 SZF :=
  lazymatch goal with
  | |- ?A /\ ?B /\ ?C => cut (A /\ C); [let HA := fresh in let HC := fresh in intros [HA HC]; exact (conj HA (conj SZF HC))|]
  end.

Ltac fp_close_tacG2 ZS GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY GEO OUT ES Ek :=
  rewrite ES; split; [split|];
  [ eexists _, _, _, _; unfold zs_call_cells, zs_priv_cells; cbn [app]; unfold cs_emit; dsred;
    rewrite ?rev_append_rev, ?length_app, ?length_rev, ?arr_slice_length', <- ?Ek; close_cells ZS
  | constructor; [eexists _, _, _, _, _; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY | exact GEO]
  | dsred; exact OUT ].

Ltac fpu_trap :=
  (let symaddr_p1 := constr:(symaddr (Symbols.Ubsan.s_flush_pending + 0xd8)%Z) in let symaddr_p2 := constr:(symaddr (Symbols.Ubsan.s_flush_pending + 0xd8)%Z) in lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then Z_to_bv 64 symaddr_p1 else _) _ _ _ _) => first [ gdecide_false |
      let K := fresh "KT" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia| clear K] ]
  | |- evt _ _ (MS _ _ (if _ then _ else Z_to_bv 64 symaddr_p2) _ _ _ _) =>
      let K := fresh "KT" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K| exfalso; lia]
  end).
Ltac zstepU := zstep; try fpu_trap.
Ltac zsU := zs; try fpu_trap.
Ltac fpu_to_if := repeat (lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => fail | _ => zsU end).
Ltac fpu_at p := lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end.
Ltac fpu_to p := repeat (tryif fpu_at p then fail else (zstep; try fpu_trap)).

Section FPG2.
(* mmap-port           , 1.4: this section re-walked flush_pending at G over the 1.3.1 code (48-byte frame). At 1.4
   flush_pending changed (32-byte frame, new prologue), and its G contract is             's W5V/U/Z_flushpendG
   [flush_pending_specG] (          ), which this text already Requires. The lemma below keeps the old name and is that
   contract, so the call sites are unchanged. *)
Hypothesis HTFB2 : tr_flush_bits_stmtG.

Lemma flush_pending_specG2 : forall (L : dlay) (WS HS LB : Z) (d : deflate_state) (rest0 : list byte) (nin lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREPG m L d -> dszG d WS HS LB -> dout m L rest0 (ds_strm d) -> mem_inv usegs m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> dlay_belowG L WS HS LB lo (bv_unsigned sp) ->
  dio_sepG L WS HS LB nin (Z.of_nat (length rest0)) lo ->
  fp_ok d -> 0 <= cs_avail_out (ds_strm d) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending d))) <= length rest0)%nat ->
  a0 = wz (dl_S L) ->
  evt usegs (flush_pending_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB d rest0 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_FLUSH_PENDING) fc None m (seg_rom usegs)).
Proof using HTFB2. exact (flush_pending_specG HTFB2). Qed.
End FPG2.

Section BLOCKSG.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmtG.
Hypothesis HSTO : deflate_stored_stmtG.
Hypothesis HSLOW : deflate_slow_stmtgG.

Lemma defl_lf0gG : forall (Q : machine_state -> Prop) (X : deflate_state)
    (y1 y5 y6 y7 y10 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
  DINVG L WS HS LB rest0 lo r me X m' -> DKEG L WS HS LB rest0 lo r F fc me Q (wz 0) (set_last_flush X (-1)) ->
  evt usegs Q (MS (deflR L flush r y1 y5 y6 y7 y10 y11 (wz 0) y13 y14 y15 y16 y17 y28 y29 y30 y31)
                  F (wz (symaddr (Symbols.Ubsan.s_deflate + 0xf20)%Z)) fc None m' (seg_rom usegs)).
Proof using All.
  intros until m'. intros (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI) HKG.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO]. pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA. lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold deflR. unfold defl_frame in FR. unfold defl_WG in MU.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m') as MUf. pose proof (wmono_refl usegs m') as WMf.
  zs. zs. name_mem mA.
  tr_groupsG MUf WMf.
  eapply HKG.
  split; [split|].
  - exact ZS.
  - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY1| exact GEO].
  - split; [exact SZ|]. split; [apply (dout_munch _ m' mA L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
    split; [exact ROOM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma defl_bstategG : forall (Q : machine_state -> Prop) (X1 : deflate_state) (b : block_state)
    (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m : mem),
  DINVG L WS HS LB rest0 lo r me X1 m -> 0 <= cs_avail_out (ds_strm X1) < 2^31 -> (flush = 0 \/ flush = 4 \/ flush = 5) ->
  (b = need_more -> cs_avail_out (ds_strm X1) = 0 -> DKLG L WS HS LB flush rest0 lo r F fc me Q X1) ->
  (b = need_more -> cs_avail_out (ds_strm X1) <> 0 -> DKEG L WS HS LB rest0 lo r F fc me Q (wz 0) X1) ->
  (b = finish_started -> cs_avail_out (ds_strm X1) = 0 -> DKLG L WS HS LB flush rest0 lo r F fc me Q (set_status X1 FINISH_STATE)) ->
  (b = finish_started -> cs_avail_out (ds_strm X1) <> 0 -> DKEG L WS HS LB rest0 lo r F fc me Q (wz 0) (set_status X1 FINISH_STATE)) ->
  (b = finish_done -> DKSG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) (set_status X1 FINISH_STATE)) ->
  (b = block_done -> flush = 5 /\ fp_ok X1 /\ ds_lit_bufsize X1 = LB
     /\ Box (length (cs_out_rev (ds_strm (flush_pending X1))) <= length rest0)%nat
     /\ 0 <= cs_avail_out (ds_strm (flush_pending X1)) < 2^31
     /\ (cs_avail_out (ds_strm (flush_pending X1)) = 0 -> DKEG L WS HS LB rest0 lo r F fc me Q (wz 0) (set_last_flush (flush_pending X1) (-1)))
     /\ (cs_avail_out (ds_strm (flush_pending X1)) <> 0 -> DKSG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) (flush_pending X1))) ->
  evt usegs Q (MS (deflR L flush r y1 y5 y6 y7 (wz (bs_code b)) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31)
                  F (wz (symaddr (Symbols.Ubsan.s_deflate + 0xec8)%Z)) fc None m (seg_rom usegs)).
Proof using All.
  intros until m. intros DI RAO HFL KNM0 KNM1 KFS0 KFS1 KFD KBD.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  pose proof DI as (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI).
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO]. pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl). open_A GA.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold deflR. unfold defl_frame in FR. unfold defl_WG in MU.

  assert (C900 : forall (s2 : deflate_state) (z1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word) (mm : mem),
    DINVG L WS HS LB rest0 lo r me s2 mm -> 0 <= cs_avail_out (ds_strm s2) < 2^31 ->
    (cs_avail_out (ds_strm s2) = 0 -> DKLG L WS HS LB flush rest0 lo r F fc me Q s2) ->
    (cs_avail_out (ds_strm s2) <> 0 -> DKEG L WS HS LB rest0 lo r F fc me Q (wz 0) s2) ->
    evt usegs Q (MS (deflR L flush r z1 z5 z6 z7 (wz (dl_S L)) z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31)
                    F (wz (symaddr (Symbols.Ubsan.s_deflate + 0xf14)%Z)) fc None mm (seg_rom usegs))).
  { intros s2 z1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 mm DI2 RA2 K0 K1.
    pose proof DI2 as DI0. destruct DI2 as (DR2 & _). destruct DR2 as [ZS2 _]. open_zs ZS2.
    unfold deflR. zs. zstep. if_cases KA0; zify_cond KA0; rewrite ?unsigned_lit in KA0 by lia.
    - zs. zs. eapply (K1 ltac:(lia)). exact DI0.
    - unfold DKLG, deflR in K0. eapply (K0 ltac:(lia)). exact DI0. }

  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf. pose proof (wmono_refl usegs m) as WMf.
  destruct b; cbn [bs_code].
  -
    do 4 zs. zstep. closed_br. zs. zstep. closed_br.
    eapply (C900 X1); [exact DI| exact RAO| apply KNM0; reflexivity| apply KNM1; reflexivity].
  -
    destruct (KBD eq_refl) as (F5 & FPOK & LBS & ROOMF & RAOF & KB0 & KB1).
    do 4 zs. zstep. closed_br. zs. zstep. closed_br. zs. zs. zstep. closed_br. zs.
    zstep. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia; [| exfalso; lia].
    zs.
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
    clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend MUf WMf.
    pose proof (proj2 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia))) as STKB. (* mmap-port 1.4: deflate()'s stack ends at sp - 56; the call takes lo .. sp - 64 *)
    zstep. call (flush_pending_specG2 HTFB L WS HS LB X1 rest0 (zlength inp) lo).
    1:{ exact (proj1 DI). } 1:{ exact SZ. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ rewrite ESP. exact (proj1 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia))). } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. unfold dlay_belowG. lia. }
    1:{ exact IO. } 1:{ exact FPOK. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. }
    name_mem mD.
    lazymatch goal with H : stk usegs mD lo _ |- _ => rename H into STKF end. rewrite ESP in STKF.
    lazymatch goal with H : DREPG mD L _ |- _ => rename H into DRF end.
    lazymatch goal with H : dszG (flush_pending _) _ _ _ |- _ => rename H into SZF end.
    lazymatch goal with H : dout mD L _ _ |- _ => rename H into DOF end.
    assert (DIF : DINVG L WS HS LB rest0 lo r me (flush_pending X1) mD).
    { split; [exact DRF|]. split; [exact SZF|]. split; [exact DOF|]. split; [exact ROOMF|]. split; [exact FR|]. split; [first [exact STKF | exact (stk_merge usegs _ lo (bv_unsigned (r_sp r) + -64) (bv_unsigned (r_sp r) + -56) STKF STKB ltac:(lia))]|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    pose proof DRF as [ZSF _]. open_zs ZSF.
    zs. zs. zs. zstep. if_cases KA1; zify_cond KA1; rewrite ?unsigned_lit in KA1 by lia.
    +
      rewrite KA1. eapply (defl_lf0gG Q (flush_pending X1)); [exact DIF| exact (KB0 KA1)].
    + unfold DKSG, deflR in KB1. eapply (KB1 ltac:(lia)). exact DIF.
  -
    do 4 zs. zstep. closed_br. zs. zs. name_mem mB.
    tr_groupsG MUf WMf.
    assert (DIB : DINVG L WS HS LB rest0 lo r me (set_status X1 FINISH_STATE) mB).
    { split; [split|].
      - exact ZS.
      - constructor; [do 5 eexists; unfold dsA_cells, FINISH_STATE; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY1| exact GEO].
      - split; [exact SZ|]. split; [dsred; apply (dout_munch _ m mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
        split; [exact ROOM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    zs. zstep. closed_br.
    eapply (C900 (set_status X1 FINISH_STATE)); [exact DIB| exact RAO| apply KFS0; reflexivity| apply KFS1; reflexivity].
  -
    do 4 zs. zstep. closed_br. zs. zs. name_mem mB.
    tr_groupsG MUf WMf.
    assert (DIB : DINVG L WS HS LB rest0 lo r me (set_status X1 FINISH_STATE) mB).
    { split; [split|].
      - exact ZS.
      - constructor; [do 5 eexists; unfold dsA_cells, FINISH_STATE; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY1| exact GEO].
      - split; [exact SZ|]. split; [dsred; apply (dout_munch _ m mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
        split; [exact ROOM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    zs. zstep. closed_br. zs. zs. zstep. closed_br.
    unfold DKSG, deflR in KFD. eapply (KFD eq_refl). exact DIB.
Qed.

Lemma defl_blk98gG : forall (Q : machine_state -> Prop) (X : deflate_state),
  (flush = 0 \/ flush = 4 \/ flush = 5) -> cs_avail_in (ds_strm X) = 0 -> 0 <= ds_lookahead X < 2^31 -> 0 <= ds_status X < 1000 ->
  (negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)) = true -> DKSG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xe44)%Z) X) ->
  (negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)) = false -> flush = 0 -> DKEG L WS HS LB rest0 lo r F fc me Q (wz 0) X) ->
  (negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)) = false -> flush <> 0 -> DKSG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) X) ->
  DKSG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xe3c)%Z) X.
Proof using All.
  intros Q X HFL AI0 RLA RST KRUN KOK KFIN. unfold DKSG. intros until m'. intros DI.
  pose proof DI as DI0. destruct DI as (DR & _). destruct DR as [_ ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]. open_A GA.
  unfold deflR. unfold Z_NO_FLUSH, FINISH_STATE in *.
  zs. zstep. if_cases KLA; zify_cond KLA; rewrite ?unsigned_lit in KLA by lia.
  -
    replace (ds_lookahead X =? 0) with true in * by (symmetry; apply Z.eqb_eq; lia). cbn [negb orb] in *.
    zstep. if_cases KF0; zify_cond KF0; rewrite ?unsigned_lit in KF0 by lia.
    + assert (F0 : flush = 0) by lia. replace (flush =? 0) with true in * by (symmetry; apply Z.eqb_eq; lia). cbn [negb andb] in *.
      zs. zs. eapply (KOK eq_refl F0). exact DI0.
    + assert (F4 : flush <> 0) by lia. replace (flush =? 0) with false in * by (symmetry; apply Z.eqb_neq; lia). cbn [negb andb] in *.
      zs. zs. zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
      * replace (ds_status X =? 666) with false in * by (symmetry; apply Z.eqb_neq; lia). cbn [negb] in *.
        unfold DKSG, deflR in KRUN. eapply (KRUN eq_refl). exact DI0.
      * replace (ds_status X =? 666) with true in * by (symmetry; apply Z.eqb_eq; lia). cbn [negb] in *.
        zs. unfold DKSG, deflR in KFIN. eapply (KFIN eq_refl F4). exact DI0.
  - replace (ds_lookahead X =? 0) with false in * by (symmetry; apply Z.eqb_neq; lia). cbn [negb orb] in *.
    unfold DKSG, deflR in KRUN. eapply (KRUN eq_refl). exact DI0.
Qed.

Lemma defl_blk90gG : forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= cs_avail_in (ds_strm X) < 2^31 ->
  (cs_avail_in (ds_strm X) <> 0 -> DKSG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xe44)%Z) X) ->
  (cs_avail_in (ds_strm X) = 0 -> DKSG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xe3c)%Z) X) ->
  DKG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xe2c)%Z) X.
Proof using All.
  intros Q X RAI KRUN K98. unfold DKG. intros until m'. intros DI.
  pose proof DI as DI0. destruct DI as (DR & _). destruct DR as [ZS _]. open_zs ZS.
  unfold deflR. zs. zstep. zs. zstep. if_cases KAI; zify_cond KAI; rewrite ?unsigned_lit in KAI by lia.
  - unfold DKSG, deflR in KRUN. eapply (KRUN ltac:(lia)). exact DI0.
  - unfold DKSG, deflR in K98. eapply (K98 ltac:(lia)). exact DI0.
Qed.
End BLOCKSG.
