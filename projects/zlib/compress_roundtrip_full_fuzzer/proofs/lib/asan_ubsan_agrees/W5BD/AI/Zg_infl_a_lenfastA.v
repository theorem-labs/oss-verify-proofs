(* W5BD clone (                       ): W5BR/AI/Zg_infl_a_lenfastA.v md5                                  with W5BR -> W5BD (whole identifiers) *)
(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BD twin (       ,           ;           s1 (a)):                    RENAME from                              md5                                  *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                            md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_lenfastA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (9) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_lenfastA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (9) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_lenfastA.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_lenfastA.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 994aefc643437f92278628b15bc2e622 *)
(* [comment removed for export] *)

(* Modified by Theorem Labs, 2026-12. Use the shared inflate_fast caller proof. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Stream Require FastEvent.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Bytes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_c_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_a_dist.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_a_lenfast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateOkb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LEN1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LEN2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LENF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeF3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateSafeOK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateSafeOK2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastMem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_zriA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_c_tabA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure.

Definition PC_LEN_R : Z := 0xa43e8.

Definition ld_r (s1 : inflate_state) (c1 : icall) (r : iregs) : iregs :=
  mkIR (ic_next_in c1) (ic_avail_in c1) (ic_next_out c1) (ic_avail_out c1) (is_hold s1) (is_bits s1) (ir_in r) (ir_out r) (ir_ret r).
Lemma LOAD_eq : forall s1 c1 r, LOAD (mkW s1 c1 r) = mkW s1 c1 (ld_r s1 c1 r).
Proof. reflexivity. Qed.

Lemma PATG_call_out : forall X s c r s' c' hd bt,
  PATG X (mkW s c r) -> is_mode s = LEN -> ir_out r = arr_len (ic_outbuf c) ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> is_flags s' = is_flags s -> is_check s' = is_check s ->   (* [N4a]         P4: as W5N *)
  is_window_blk s' = is_window_blk s -> is_window s' = is_window s -> is_last s' = is_last s -> is_havedict s' = is_havedict s ->
  (is_mode s' = LEN \/ is_mode s' = TYPE \/ is_mode s' = BAD) ->
  ic_input c' = ic_input c -> arr_len (ic_outbuf c') = arr_len (ic_outbuf c) ->
  (forall i, 0 <= i < ic_next_out c' -> 0 <= arr_get (ic_outbuf c') i < 256) ->
  0 <= ic_next_out c' -> ic_next_out c' + ic_avail_out c' = arr_len (ic_outbuf c) ->
  (is_back s' = is_back s \/ is_back s' = -1) ->
  PATG X (mkW s' c' (mkIR (ic_next_in c') (ic_avail_in c') (ic_next_out c') (ic_avail_out c') hd bt (ir_in r) (ir_out r) (ir_ret r))).
Proof.
  intros X s c r s' c' hd bt HP HM HOUT Ew Ewb Ehd Efl Eck Ewk Ewn Ela Ehv Hmd Ein Eob OB Hp Hpl HBK.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).   (* [N4a]         P4: W5N PATG's FLW *)
  unfold PATG, Z_infl_defs.OBYT, ISR. cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush].
  ired. rewrite Ew, Ewb, Ehd, Efl, Eck, Ewk, Ewn, Ela, Ehv, Ein, Eob.
  split; [exact Pw|]. split; [exact Pwb|]. split; [exact Phd|]. split; [first [left; exact Pf0| exact Pf0]|].
  split; [unfold LEN, TYPE, BAD, FLAGS, HCRC in *; lia|].
  split; [exact Pwin|]. split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|].
  split; [split; assumption|].
  split.
  { split; [exact OB|]. split; [exact POW|]. split; [lia|].
    split; [| exact PHW].
    unfold NOPUTb. destruct Hmd as [E|[E|E]]; rewrite E; reflexivity. }
  unfold bk_ok in *. rewrite HM in PBK. pose proof (bkmax_range LEN) as BML. pose proof (bkmax_range (is_mode s')) as BM'.
  assert (BMX : bkmax (is_mode s') = 1050) by (unfold bkmax; destruct Hmd as [E|[E|E]]; rewrite E; reflexivity).
  rewrite BMX. destruct HBK as [E|E]; rewrite E; [| lia]. unfold bkmax in PBK. cbn in PBK. lia.
Qed.

Section A_LENFAST.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma lenfastG_load : forall X s1 c1 r Σ (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x26 x25 x23 x22 x28 x29 x30 x31 : word) F (fc : fcsr0) m,
  IMEMF X (mkW s1 c1 (ld_r s1 c1 r)) m -> ART RT Σ m -> ix_ok X -> IΣ RT X Σ ->
  (is_window_blk s1 <> None -> ix_hasw X = true) ->
  (is_window_blk s1 <> None -> is_wbits s1 = ix_wb X) ->   (* [N4a] *)
  0 <= ic_avail_in c1 < 2^31 -> 0 <= ic_avail_out c1 < 2^31 -> 0 <= ic_next_in c1 -> ic_next_in c1 + ic_avail_in c1 <= arr_len (ix_input X) ->
  0 <= ic_next_out c1 -> ic_next_out c1 + ic_avail_out c1 <= Z.of_nat (length (ix_rest0 X)) ->
  0 <= is_bits s1 <= 63 -> 0 <= is_hold s1 < 2^64 -> 0 <= is_mode s1 < 2^31 ->
  evt bsegs (fun ms' => exists x10' x11' x12' x26' x29',
      ILOOP RT X (if is_mode s1 =? TYPE then mkW (iset_back s1 (-1)) c1 (ld_r s1 c1 r) else mkW s1 c1 (ld_r s1 c1 r)) Σ PC_DISPATCH x10' x11' x12' x26' x29' ms')
    (MS (mkR x1 (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X)) x10 x11 x12 x13 x14 x15 x16 x17
             (wz (il_S (ix_L X))) (wz (il_As (ix_L X) + 96)) x20 (wz SHB) x22 x23 (wz (shad (ix_Fr X))) x25 x26 (wz (ix_Fr X)) x28 x29 x30 x31)
        F (wz PC_LEN_R) fc None m (seg_rom bsegs)).
Proof.
  intros X s1 c1 r Σ x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x26 x25 x23 x22 x28 x29 x30 x31 F fc m HM HA XO HS Pwin Pwbw RAI RAO RNI RNH RNO RPL RFB RFH RMD.
  pose proof HM as ((r0 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & (Fin & Fout & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [ld_r ir_in ir_out ir_ret ir_put ir_next ir_have ir_left ir_hold ir_bits w_s w_c w_r] in *.
  rewrite Fin, Fout, Fret in FRM. unfold iout in OUT.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c1 (ic_next_out c1) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (munch_refl (ix_WfT X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfT X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfT X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfT RT X Σ XO HS)]. }
  unfold ix_WfT, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT in GT. destruct GT as (padT & GT). unfold isT_cells in GT.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_LEN_R.

  zs. zs. zs. zs. zs. zs. if_true.
  zs. zs. zs. zs. zs. zs. zs. if_true.
  zs. zs. if_true.
  zs. zs. zs. zs. zs. zs. if_true.
  zs. zs. zs. zs. if_true.
  zs. zs. zs. zs. zs. if_true.
  zs. zs. zs. zs. zs. if_true.
  zs. zs. zs.
  zs. br_cases K.
  -
    zs. zs. zs. zs. zs. if_true. zs.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO. zs. clear XOS XSEP. zs.
    replace (is_mode s1 =? TYPE) with true by (symmetry; apply Z.eqb_eq; exact K).
    apply evt_done. do 5 eexists. unfold ld_r. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    unfold iset_back. ired. ma_close_imem RT AF m c1.
  - replace (is_mode s1 =? TYPE) with false by (symmetry; apply Z.eqb_neq; exact K).
    zs. apply evt_done. do 5 eexists. unfold ld_r. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    ma_close_imem RT AF m c1.
Qed.

Hypothesis INFFAST : inflate_fast_specA RT.

Lemma lenfastG : len_fastG RT.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HH XO HS HW HT HP HM GH GL GB.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  rewrite HM in HWF. unfold WF in HWF. cbn in HWF.
  pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  assert (HAV : ir_have r < 2^31 /\ ir_left r < 2^31) by (rewrite Pin in Rnh; rewrite Pout in Rpl; lia).
  assert (OLV : out_live X) by (apply (out_live_of_room X XO); lia).   (* n = 0: 258 <= ir_left r *)
  pose proof (PATG_P _ _ HP) as HPp.
  pose proof (Zg_infl_a_lenfast.ff_typed_LEN (ixP X) s c r HW HPp HM GH GL GB (xo_wb _ XO)) as FT.
(* [N4a] *)
  pose proof (WINV_lenfast_okb s c r HW HM GH GL) as LFO.
  pose proof (lenfast_okb_sound s c r LFO) as [FOK CUR]. clear LFO.

  pose proof (arm_LEN_safe (mkW s c r) s c r HW HM (Z.le_refl _)) as PST. rewrite (arm_LEN_fast s c r GH GL GB) in PST.
  unfold lf_res, lf_w in PST. cbv zeta in PST. unfold lf_res, lf_w. cbv zeta.
  change (inflate_fast (RESTORE (mkW s c r))) with (inflate_fast (mkW (w_s (RESTORE (mkW s c r))) (w_c (RESTORE (mkW s c r))) r)) in CUR.
  change (inflate_fast (RESTORE (mkW s c r))) with (inflate_fast (mkW (w_s (RESTORE (mkW s c r))) (w_c (RESTORE (mkW s c r))) r)) in PST.
  change (inflate_fast (RESTORE (mkW s c r))) with (inflate_fast (mkW (w_s (RESTORE (mkW s c r))) (w_c (RESTORE (mkW s c r))) r)).
  destruct (lf_shape' (w_s (RESTORE (mkW s c r))) (w_c (RESTORE (mkW s c r))) r) as (fh & fb & md & ob & fi & fo & ai & ao & omsg & Hmd & Es & Er & Ec).
  clear RH HCORE HMF HWB Pfl PL PHD.

  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH.
  destruct HH as (E1 & E15 & E5 & E17 & E23). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfT X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfT X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfT X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfT RT X Σ XO HS)]. }
  unfold ix_WfT, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT in GT. destruct GT as (padT & GT). unfold isT_cells in GT.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_LEN.

  zs. zs. br_false. zs. zs. zs. br_false.
  zs. zs. br_false.   (* [B14        ] 1.4's bits test,         li 7;                   : not taken (GB) *)

  zs. zs. zs. if_true.
  zs. zs. pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs.
  zs. zs. zs. if_true.
  zs. zs.
  zs. zs. zs. if_true.
  zs. zs.
  zs. zs. zs. if_true.
  zs. zs. clear SEPNO XSEP.
  zs. zs. zs. if_true.
  zs. pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO. zs.
  zs. zs. zs. if_true.
  zs. zs. clear XOS XSEP.
  zs. zs. zs.

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) => assert (HM1 : IMEMK X (RESTORE (mkW s c r)) mc) end.
  { unfold RESTORE, InflateState.wset_r. unfold iset_bits; ired. unfold iset_hold; ired.
    unfold icset_avail_out; ired. unfold icset_next_out; ired. unfold icset_avail_in; ired. unfold icset_next_in; ired.
    ma_close_imemk RT AF m c. }
  clear LOB.
  eapply evt_cut.
  { eapply (INFFAST X Σ (w_s (RESTORE (mkW s c r))) (w_c (RESTORE (mkW s c r))) r);
      [exact HM1 | exact (AM _ MU WM) | exact XO | exact HS | exact OLV | repeat split; reflexivity | exact FT | exact FOK | exact GH]. }   (* [N4a]         P4: GH = 6 <= ir_have r feeds the new have >= 6 premise *)
  clear HM1 FT FOK FRM SAV FAK STK ZS GA GT padT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM AM HA p1 p2 dt p3 resv.
  cbv beta. intros ms' (x5' & x6' & x7' & x10' & x11' & x12' & x13' & x14' & x15' & x16' & x17' & x28' & x29' & x30' & x31' & F' & fc' & m' & -> & Returned).
  FastEvent.take Returned.
  destruct Returned as (HM' & HA' & _ & EIN & ELEN & PUTM & OB').
  rewrite (ret_pc_even 0xa43e8) by lia.

  set (w1 := inflate_fast (mkW (w_s (RESTORE (mkW s c r))) (w_c (RESTORE (mkW s c r))) r)) in *.
  clearbody w1. destruct w1 as [s1 c1 r1]. cbn [w_s w_c w_r] in Es, Er, Ec, CUR, PUTM, EIN, ELEN, OB', HM', PST. cbn [w_s w_c w_r].
  subst s1 r1. clear Ec ob fi fo ai ao omsg.
  rewrite LOAD_eq in HM', PST |- *.
  unfold RESTORE, InflateState.wset_r in HM', PST, Hmd, CUR, PUTM, EIN, ELEN |- *. cbv zeta in HM'. cbv zeta in PST. cbv zeta in Hmd. cbv zeta in CUR.
  cbv zeta in PUTM. cbv zeta in EIN. cbv zeta in ELEN. cbv zeta.
  ired_in HM'. ired_in PST. ired_in Hmd. ired_in CUR. ired_in PUTM. ired_in EIN. ired_in ELEN. ired.
  rewrite HM in Hmd.
  destruct CUR as (Cn1 & Ca1 & Cna & Cp1 & Cl1 & Cpl).
  assert (RMD : 0 <= md < 2^31) by (destruct Hmd as [E|[E|E]]; rewrite E; unfold LEN, TYPE, BAD; lia).
  assert (RA1 : ic_avail_in c1 < 2^31 /\ ic_avail_out c1 < 2^31) by (rewrite Pin in Cna; rewrite Pout in Cpl; lia).

  assert (RFB : 0 <= fb <= 63 /\ 0 <= fh < 2^64).
  { destruct (md =? TYPE); cbn [RefInflateSafeD.POST] in PST; destruct PST as [(_ & HR1 & _) _]; cbn [w_s w_c w_r] in HR1;
      destruct HR1 as (_ & _ & _ & _ & _ & _ & [RB1 RH1] & _); unfold ld_r in RB1, RH1; cbn [ir_bits ir_hold] in RB1, RH1; ired_in RB1; ired_in RH1;
      (split; [exact RB1| split; [lia| eapply Z.lt_le_trans; [exact (proj2 RH1)| apply Z.pow_le_mono_r; lia]]]). }
  clear PST.

  eapply evt_mono.
  { eapply (lenfastG_load X _ c1 r Σ); [exact HM' | exact HA' | exact XO | exact HS | exact Pwin | intros _; ired; exact Pwb | ired; try rewrite <- Pin; lia .. ]. }   (* [N4a] *)
  cbv beta. intros ms2 H2. ired_in H2.
  destruct (md =? TYPE) eqn:ET; try rewrite ET in H2; (split; [exact H2|]); cbn [wof]; unfold ld_r;
      (eapply (PATG_call_out X s c r _ c1 fh fb HP HM HWF); try reflexivity;
       [ | exact EIN | exact ELEN | exact OB' | lia | exact Cpl | ]).
  - apply Z.eqb_eq in ET. right; left. ired. exact ET.
  - ired. right; reflexivity.
  - ired. exact Hmd.
  - ired. left; reflexivity.
Qed.
End A_LENFAST.
