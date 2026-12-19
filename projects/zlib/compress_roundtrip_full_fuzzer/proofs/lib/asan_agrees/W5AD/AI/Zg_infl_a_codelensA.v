(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* TWIN at zlib's DEFAULT allocator words, V class (                                , a copy of pc-inflate                        ): from                             md5                                 ; global table                     (2 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_codelensA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (7) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_codelensA.v, source md5                                  *)
(* [comment removed for export] *)

(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Z_infl_pure2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_c_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_a_dist.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.P.Z_infl_a_lenlens1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Inftrees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ItableModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateOkb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.Z.RefInflateA_MATCH1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.Z.RefInflateA_DISTEXT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.Z.RefInflateSafeOK2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.Z.RefInflateA_DIST1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.Z.RefInflateA_DIST2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.Z.RefInflateA_DIST.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.Z.RefInflateSafeOK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InffastMem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.Z.RefInflateA_LENEXT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.Z.RefInflateA_LEN1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateA_LEN.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.Z.RefInflateA_TABLE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateSafeOK3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateA_LENLENS1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.Z.RefInflateA_LENLENS2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.Z.RefInflateA_CODELENS1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateA_CODELENS11.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeA5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_ienv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_c_tabA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_matchA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_distextA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_dist1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_distA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_lenextA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_t_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_tableA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_lenlens1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_lenlensA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_len1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_lenA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_codelens1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_codelens2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_codelens3A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_hdrJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_t_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_codelens1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_codelens2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_codelens3A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
Local Notation asegs := RtImageA.rta_psegs.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure Z_infl_c_tab.
Local Opaque inflate_table.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.
Local Ltac ul2 := unfold ZA_ITAB_STACK, RT_STACK, STACK_WIN, USTACK_TOP in *; lia.

Local Ltac sp_c1 :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : ~ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         end.
Local Ltac sp_c2 :=
  repeat match goal with
         | H : _ <> _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : _ = _ \/ _ |- _ => clear H
         | H : _ \/ _ = _ |- _ => clear H
         end.
Local Ltac sp_on := idtac.
Local Ltac sp_lib :=
  first [ LiaTuning.zify_prune_relevant; LiaTuning.zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; (xlia zchecker) | LiaTuning.zify_prune; LiaTuning.zify_noeuclid; Z.euclidean_division_equations_cleanup; (xlia zchecker) | LiaTuning.zify_prune; Zify.zify; (xlia zchecker) | Zify.zify; (xlia zchecker) ].
Local Ltac Lia.lia ::=
  first [ solve [ sp_on; sp_c1; sp_lib ]
        | solve [ sp_on; sp_c2; sp_lib ]
        | sp_lib ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.tlia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_clear_big;
  first [ solve [ sp_on; sp_c1; Zify.zify; xlia Lia.zchecker ]
        | solve [ sp_on; sp_c2; Zify.zify; xlia Lia.zchecker ]
        | Zify.zify; xlia Lia.zchecker
        | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_unhide;
          first [ solve [ sp_on; sp_c1; Zify.zify; xlia Lia.zchecker ]
                | solve [ sp_on; sp_c2; Zify.zify; xlia Lia.zchecker ]
                | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.zify_prune_neg; Zify.zify; xlia Lia.zchecker
                | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.zify_prune_plain; Zify.zify; xlia Lia.zchecker
                | Zify.zify; xlia Lia.zchecker ] ].
Local Ltac sp_sep :=
  lazymatch goal with
  | XO : ix_ok ?X, XSt : ix_lo ?X + _ <= _ /\ _, XLay : 0 < il_S _ /\ _, XAs : 0 < il_As _ /\ _, XNo : 0 < il_NO _ /\ _,
    XNi : (0 < il_NI _ \/ _) /\ _, SEPNI : il_S _ + 112 <= il_NI _ \/ _, SEPNO : il_S _ + 112 <= il_NO _ \/ _,
    XSEP : (il_S _ + 112 <= il_As _ \/ _) /\ _ |- _ =>
      let A1 := fresh "A" in let A2 := fresh "A" in
      pose proof (xo_os _ XO) as A1; pose proof (xo_is _ XO) as A2; hnf in A1; hnf in A2;
      clear - XSt XLay XAs XNo XNi SEPNI SEPNO XSEP A1 A2;
      repeat (match goal with |- _ /\ _ => split end); first [ exact I | lia ]
  end.
Local Ltac islia ::=
  first [ exact I
        | solve [ sp_on; sp_sep ]
        | lia
        | solve [ repeat (match goal with |- _ /\ _ => split end); first [ exact I | lia | zsepA | isep ] ] ].
Section A_CL3c.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(* [A14] g-residue 11-11: at the second return, s0..s11 of Z_infl_a_codelens3A.CL2CALL_st (as CL1RET_st, pc RET2) *)
Definition CL2RET_st (X : ictx) (r : iregs) (x23 v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state :=
  MS (mkR (wz PC_CL_RET2) (wz (ix_spb X)) (ix_gp X) (ix_tp X) t0 t1 t2 (ix_sp X) (wz (ix_spb X)) v a1 a2 a3 a4 a5 a6 a7 (wz (il_S (ix_L X)))
          (wz (ir_bits r)) (wz (ir_hold r)) (wz SHB) (wz (Z.shiftr (il_As (ix_L X) + 160) 3 + SHB)) x23 (wz (shad (ix_Fr X))) (wz (ix_Fr X))
          (wz (Z.shiftr (il_As (ix_L X) + 152) 3 + SHB)) (wz (ir_have r)) t3 t4 t5 t6)
     F (wz PC_CL_RET2) fc None m (seg_rom asegs).

(* [A14] the LEN_ entry's frame: the CODELENS frame, recast with v504 = shadow(&nlen) (left open by IMEMK504; 488 stays
   at its home) *)
Lemma IMEMK504_of_IMEMc : forall nl o X s c r (m : mem), IMEMc nl o X (mkW s c r) m -> IMEMK504 X (mkW s c r) m.
Proof.
  intros nl o X s c r m (HF & HR). unfold IMEMc, IMEMK504, IMEMg in *. cbn [w_s w_c w_r] in *. split; [| exact HR].
  destruct HF as (r0 & j0 & j512 & j520 & ((F1 & F2 & F3 & F4) & _) & HF).
  exists r0, (wz (Z.shiftr (il_As (ix_L X) + 148) 3 + SHB)), j0, (le8 (wz (ir_left r))), j512, j520.
  split; [repeat split; assumption| exact (islotsC_recast _ _ _ _ _ _ _ _ _ _ _ _ _ HF)].
Qed.

Section CLcall2.
Hypothesis ITAB : inflate_table_cpsA RT.

Lemma clG_call2 : forall X s3 c r Σ PMc x5 x6 x7 x23 x28 x29 x30 x31 F (fc : fcsr0) m ret tbl nxt db wk,
  vmgrow_stable PMc -> mat_stable PMc -> ix_ok X -> IΣ RT X Σ ->
  IMEMc (is_nlen s3) (Some (ir_next r)) X (mkW (cl_pre2 s3) c r) m -> ART RT Σ m -> 0 <= rt_credit RT Σ ->
  (is_window_blk s3 <> None -> ix_hasw X = true) ->
  (is_window_blk s3 <> None -> is_wbits s3 = ix_wb X) ->   (* [N4a] *)
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  inflate_table DISTS (is_lens s3) (is_nlen s3) (is_ndist s3) (is_codes s3) (is_next s3) 6 (is_work s3) = (ret, tbl, nxt, db, wk) ->
  it_safe DISTS (is_lens s3) (is_nlen s3) (is_ndist s3) (is_codes s3) (is_next s3) 6 (is_work s3) = true -> ATY s3 ->
  257 <= is_nlen s3 <= 286 -> 1 <= is_ndist s3 <= 30 -> 0 <= is_next s3 <= 1444 ->
  (forall i, 0 <= i < is_ndist s3 -> arr_get (is_lens s3) (is_nlen s3 + i) <= 15) ->
  cps asegs (ASTA RT Σ PMc (eq (CL2CALL_st X s3 r x5 x6 x7 x23 x28 x29 x30 x31 F fc m)))
    (fun cf => exists Σ1, za_same RT Σ Σ1 0 /\ ASTA RT Σ1 PMc (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' (fc' : fcsr0) m',
         ms' = CL2RET_st X r x23 (wz (ret mod 2 ^ 64)) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m'
         /\ IMEMc (is_nlen s3) (Some (ir_next r)) X (mkW (cl_tab2 s3 tbl nxt db wk) c r) m' /\ ART RT Σ1 m') cf).
Proof using RT AF ITAB.
  intros X s3 c r Σ PMc x5 x6 x7 x23 x28 x29 x30 x31 F fc m ret tbl nxt db wk FDO MST XO HS HMEM HA CR Pwin Pwbw RPUT EIT SAFE HAT RNL RND RNX HL15 T cf Hcf Hk.
  pose proof HMEM as (_ & _ & _ & STK & [ZS ST] & ZSH & _ & _ & MI & _). cbn [w_s w_c w_r] in *.
  pose proof (xo_stack _ XO) as XSt. pose proof (xo_state _ XO) as (As0 & As16 & AsLO & INs). pose proof (xo_lay _ XO) as (S0 & S8 & SLO & _).
  pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; clear - XSt; ul2).
  assert (ER : it_result DISTS true (is_nlen s3) (is_ndist s3) (cl_pre2 s3) = (ret, cl_tab2 s3 tbl nxt db wk)).
  { unfold it_result, cl_pre2. cbn [it_bits_get it_bits_set is_lens is_codes is_next is_work is_distbits iset_distcode iset_distbits].
    rewrite EIT. unfold cl_tab2, it_bits_set.
    cbv [iset_work iset_distbits iset_next iset_distcode iset_codes
      is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext is_window is_window_blk
      is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next
      is_lens is_work is_codes is_sane is_back is_was is_self_blk]. reflexivity. }
  eapply (cps_realizes asegs _ _ T cf).
  { (* [A14] the 1.4 register file of CL2CALL_st, in ABI order *)
    apply (ITAB Σ PMc (wz PC_CL_RET2) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X))
             (wz 2) (wz (il_As (ix_L X) + 168 + is_nlen s3 * 2)) (wz (is_ndist s3)) (wz (il_As (ix_L X) + 160)) (wz (il_As (ix_L X) + 140)) (wz (il_As (ix_L X) + 808))
             (wz (il_As (ix_L X) + 140)) (wz (Z.shiftr (il_As (ix_L X) + 148) 3 + SHB))
             (wz (il_S (ix_L X))) (wz (ir_bits r)) (wz (ir_hold r)) (wz SHB) (wz (Z.shiftr (il_As (ix_L X) + 160) 3 + SHB)) x23
             (wz (shad (ix_Fr X))) (wz (ix_Fr X)) (wz (Z.shiftr (il_As (ix_L X) + 152) 3 + SHB)) (wz (ir_have r))
             x28 x29 x30 x31 F fc m
             (ix_L X) (cl_pre2 s3) DISTS true (is_nlen s3) (is_ndist s3) (ix_lo X) FDO MST (xo_tp _ XO) eq_refl ltac:(f_equal; lia) eq_refl eq_refl eq_refl eq_refl ST);
      rewrite ?EUB.
    - apply (ienvA_of_ix RT X Σ m (cl_pre2 s3) XO HS HA MI STK ZSH); [exact Pwin| exact Pwbw].   (* [N4a] *)
    - clear - XSt. ul2.
    - unfold ZA_ITAB_COST. exact CR.
    - unfold ilay_below. cbn [is_window_blk cl_pre2 iset_distbits iset_distcode].
      split; [clear - XSt; ul2|]. split; [clear - AsLO; lia|]. split; [| split; [exact SLO| clear - XSt; lia]].
      intros NE. pose proof (xo_win _ XO (Pwin NE)) as (_ & _ & W & _). unfold iwsz; cbn [is_wbits cl_pre2 iset_distbits iset_distcode]; rewrite (Pwbw NE); exact W.   (* [N4a] *)
    - lia. - lia. - lia.
    - cbn. lia.
    - cbn. lia.
    - cbn [it_bits_get is_lens is_codes is_next is_work is_distbits cl_pre2 iset_distcode iset_distbits]. exact SAFE.
    - (* [A14] lext (B): a DISTS table, no bound needed *)
      split; [| split]; [intros E; discriminate E | intros E; discriminate E | intros E; exfalso; apply E; reflexivity].
    - exact HAT.
    - cbn [is_lens cl_pre2 iset_distcode iset_distbits]. exact HL15. }
  { exact Hcf. }
  intros cf2 (Σ1 & Hc2 & SAME). apply Hk. exists Σ1. split; [exact SAME|].
  apply (ASTA_conseq RT Σ1 _ _ _ cf2 Hc2). intros ms' (v & m' & RS & Returned).
  ReturnFrame.shadow_return Returned.
  destruct Returned as (RA & PRES & Table).
  rewrite EUB in RA, PRES. ReturnFrame.read_table Table ER. destruct Table as [EV ST'].
  destruct RS as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & fc' & ->).
  destruct (IMEMc_after_call RT AF (is_nlen s3) (Some (ir_next r)) X Σ Σ1 (cl_pre2 s3) (cl_tab2 s3 tbl nxt db wk) c r m m' XO HS HA HMEM RA PRES ST' RPUT) as [HM' HA'].
  exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fc', m'.
  split; [| split; [exact HM'| exact HA']].
  unfold CL2RET_st. rewrite EV. rewrite (ret_pc_even PC_CL_RET2) by (unfold PC_CL_RET2; lia). reflexivity.
Qed.
End CLcall2.

Lemma clG_fin : forall X s4 c r Σ ret x23 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F (fc : fcsr0) m,
  ix_ok X -> IΣ RT X Σ -> IMEMc (is_nlen s4) (Some (ir_next r)) X (mkW s4 c r) m -> ART RT Σ m -> (is_window_blk s4 <> None -> ix_hasw X = true) ->
  (is_window_blk s4 <> None -> is_wbits s4 = ix_wb X) ->   (* [N4a] *)
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) -> (ret = 0 \/ ret = 1 \/ ret = -1) -> 0 <= ix_flush X <= 6 ->   (* [F] *)
  evt asegs (fun ms' =>
    if negb (ret =? 0)
    then IHEAD RT X (mkW (iset_mode s4 BAD) (icset_msg c MSG_invalid_distances_set) (irset_ret r ret)) Σ ms'
    (* pc-inflate            (route W, F): at Z_TREES the arm leaves with mode LEN_ (bne a2, a1 (= 6) at         falls
       through to           -> PC_LEAVE) *)
    else if ix_flush X =? 6 then ILEAVE RT X (mkW (iset_mode s4 LEN_) c (irset_ret r ret)) Σ ms'
    (* [A14] the LEN_ entry (       ): frame slot 504 still dirty, t2 not reloaded (len__coreK504's pre) *)
    else exists q', ILOOPk504 RT X (mkW (iset_mode s4 LEN_) c (irset_ret r ret)) Σ PC_LEN_ q' ms' /\ hhomeKJ X (irset_ret r ret) q' /\ h26 q' = wz (il_NI (ix_L X) + ir_next r))
   (CL2RET_st X r x23 (wz (ret mod 2 ^ 64)) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
Proof using RT AF.
  intros X s4 c r Σ ret x23 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m XO HS HMEM HA Pwin Pwbw RPUT RRET RF. unfold CL2RET_st.
  pose proof HMEM as ((r9 & j0 & j512 & j520 & ((Fin & Fout & Fput & Fret) & Fnx) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  cbn [next_pin] in Fnx.
  unfold islotsC in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fnx in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  assert (RM : 0 <= ret mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
  zhide. unfold PC_CL_RET2.
  (* [A14] 1.4 RET2 (       ): beqz a0 ->         (ok) *)
  zs. br_cases K.
  -
    assert (R0 : ret = 0) by (destruct RRET as [R|[R|R]]; rewrite R in K; [exact R| |]; exfalso; revert K; clear; intros K; cbv in K; lia).
    subst ret. cbn [Z.eqb negb].
    (*                   ; its shadow; sd zero,288 (the return word); mode := LEN_ (       ); ld a0,416; ld a2,232 (flush);
       ld t4,112; ld t3,456; ld t6,464; ld s10,496 (next); bne a2,a1 (6) -> LEN_ *)
    zs. zs. zs. if_true. zs. zs. zs. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
    zs. zs. zs. zs. zs. zs.
    destruct (Z.eq_dec (ix_flush X) 6) as [E6|N6].   (* [F] *)
    { rewrite (proj2 (Z.eqb_eq _ _) E6).
      (*                                                 ; beqz -> LEAVE *)
      zs. br_false. zs. zs. zs. zs. zs. if_true.
      apply evt_done. eapply ILEAVE_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
      eapply (IMEML_of_IMEMc (is_nlen s4) (Some (ir_next r)) X _ _ (irset_ret r 0)); [| reflexivity..].
      unfold iset_mode; ired. unfold irset_ret; ired. ma_close_imemcS RT AF m c. }
    rewrite (proj2 (Z.eqb_neq _ _) N6).
        zs. br_true.
    apply evt_done. eexists. split; [eapply ILOOPk504_intro; try reflexivity; [| exact (AM _ MU WM)]|].
    2:{ split; [unfold hhomeKJ; hred; ired; repeat split; try reflexivity; ireg| hred; ireg]. }
    eapply (IMEMK504_of_IMEMc (is_nlen s4) (Some (ir_next r))).
    unfold iset_mode; ired. unfold irset_ret; ired. ma_close_imemcS RT AF m c.
  -
    assert (R1 : (ret =? 0) = false) by (apply Z.eqb_neq; intros R; rewrite R in K; apply K; reflexivity). rewrite R1. cbn [negb].
    (*                   ; strm->msg (       ); mode := BAD (       ); the homes (       ..); j DISPATCH (+504 dirty: IHEAD) *)
    zs. zs. zs. zs. zs. zs. if_true. zs. zs.
    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO XSEP.
    zs. zs. zs. if_true. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
    zs. zs. zs. zs. zs. zs. zs.
    apply evt_done. eapply IHEAD_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    unfold iset_mode; ired. unfold icset_msg; ired. unfold irset_ret; ired. ma_close_imemJ_C RT AF m c.
Qed.
End A_CL3c.

Section A_CL3d.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Lemma irset_ret_twice : forall r a b, irset_ret (irset_ret r a) b = irset_ret r b.
Proof. intros [] a b; reflexivity. Qed.

Section CLcore.
Variable flush : Z.
Hypothesis RF : 0 <= flush <= 6.
Hypothesis ITAB : inflate_table_cpsA RT.
(* [A14] the LEN_ core CODELENS falls into, in the weak-entry 504-only form (Zg_infl_t_kitA.len__coreK504,           s3);        
   discharges it *)
Hypothesis LENC : len__coreK504 RT.

Lemma codelensG_core : codelens_coreG RT flush.
Proof.
  intros X [s c r] Σ PMc q ms0 FDO MST EF HL HQ XO HS HW HA HP HM CR. cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POBY).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (RFX : 0 <= ix_flush X <= 6) by (rewrite EF; exact RF).
  rewrite arm_CODELENS_eq.
  pose proof (codelens_facts s c r HW HA HM) as (HCL & Hlt & F).
  pose proof (WINV_codelens_okb s c r HW HA HM) as OKB. unfold codelens_okb in OKB. cbn [w_s w_c w_r] in OKB.
  apply andb_prop in OKB. destruct OKB as [_ OKB].
  pose proof (codelens_next_WINV flush s c r HW HA HM) as NXW. unfold codelens_next in NXW.
  intros T cf Hcf Hk.

  pose proof (clG_while RT AF X s c r Σ q ms0 HL HQ XO HS HW HA HP HM) as W0.
  to_cps RT AF W0 cf Hcf Σ MST. intros cf0 Hc0. destruct (ASTA_unpack RT Σ _ _ cf0 Hc0) as (ms1 & H1 & Hc0'). clear Hc0.
  revert Hk OKB NXW. destruct (codelens_while 321 (mkW s c r)) as [[] [s1 c1 r1] | w' | rc w']; cbn [CLPOST w_s w_r] in H1; intros Hk OKB NXW.
  2:{ apply Hk. exists Σ. split; [split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [lia| exact (fun _ h => h)]]]]]|].
      apply (ASTA_conseq RT Σ _ _ _ cf0 Hc0'). intros ms' <-. cbn [IPOSTJ wof]. exact H1. }
  2:{ destruct H1. }
  destruct (Z.eqb_spec (is_mode s1) BAD) as [EB|NB].
  { destruct H1 as [H1 HP1]. apply Hk. exists Σ. split; [split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [lia| exact (fun _ h => h)]]]]]|].
    apply (ASTA_conseq RT Σ _ _ _ cf0 Hc0'). intros ms' <-. cbn [IPOSTJ wof w_s]. split; [exact H1| exact HP1]. }
  destruct F as [EB|(-> & HCL1 & Hh1 & Hb1 & HA1)]; [contradiction|].
  destruct H1 as [(q1 & HL1 & HQ1) HP1].
  pose proof HCL1 as (HC1 & HR1 & E22 & HCm1 & Hbx1 & Hnl1 & Hnd1 & Hh1' & HLs1 & HT1 & HWF1 & HWB1).
  assert (LL1 : arr_len (is_lens s1) = 320) by (destruct HC1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L & _); exact L).
  pose proof HR1 as (Rn1 & Rh1 & Rnh1 & Rp1 & Rl1 & Rpl1 & _).
  pose proof HP1 as (_ & Pwb1 & _ & Pfl1 & _ & Pwin1 & _ & _ & _ & _ & Pisr1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_wb] in Pfl1, Pisr1, Pwin1, Pwb1.   (* [N4a] Pwb1 *)
  assert (Pf1 : Zg_infl_defs.FLW (is_wrap s1) (is_flags s1) (is_check s1)) by (destruct Pfl1 as [Pf|(Pf & [E'|E'] & _)]; [exact Pf| |]; rewrite E22 in E'; discriminate E').
  assert (RPUT1 : 0 <= ir_put r1 <= Z.of_nat (length (ix_rest0 X))) by (rewrite <- Pout; lia).
  pose proof HA1 as (TY1 & TYw1 & TYc1).
  assert (R256 : 0 <= arr_get (is_lens s1) 256 < 2 ^ 16) by (apply TY1; rewrite LL1; lia).
  unfold cl_post_ok in OKB. unfold cl_post in Hk.

  pose proof (clG_exit RT AF X s1 c r1 Σ q1 ms1 HL1 HQ1 XO HS HP1 LL1 R256 E22 RPUT1) as W1.
  to_cps RT AF W1 cf0 Hc0' Σ MST. intros cf1 Hc1. destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms2 & H2 & Hc1'). clear Hc1.
  revert Hk OKB NXW H2. destruct (Z.eqb_spec (arr_get (is_lens s1) 256) 0) as [Z0|NZ]; intros Hk OKB NXW H2.
  {
    apply Hk. exists Σ. split; [split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [lia| exact (fun _ h => h)]]]]]|].
    apply (ASTA_conseq RT Σ _ _ _ cf1 Hc1'). intros ms' <-. cbn [IPOSTJ wof w_s]. split; [exact H2|].
    eapply Zg_infl_defs.PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| first [exact Pf1| left; exact Pf1] | cbn [is_mode iset_mode]; unfold BAD, FLAGS, HCRC; lia| reflexivity ..| exact Pisr1]. }
  destruct H2 as (y5 & y6 & y17 & y27 & F4 & fc4 & m4 & -> & HM4 & HA4).
  revert Hk OKB NXW. destruct (inflate_table LENS (is_lens s1) 0 (is_nlen s1) (is_codes s1) 0 9 (is_work s1)) as [[[[ret tbl] nxt] lb] wk] eqn:EIT1.
  cbv zeta. intros Hk OKB NXW.
  apply andb_prop in OKB. destruct OKB as [OKB REST]. apply andb_prop in OKB. destruct OKB as [L15 SAFE1].
  apply andb_prop in REST. destruct REST as [LPO1 REST].
  pose proof (lens15b_sound _ _ _ L15 ltac:(lia) ltac:(lia)) as HL15. rewrite Z.sub_0_r in HL15.
  destruct (ll_post_ok_sound _ _ _ _ LPO1) as (Ltbl & Lwk & Rnxt & Rlb & Ttbl & Twk).
  pose proof (inflate_table_typed LENS (is_lens s1) 0 (is_nlen s1) (is_codes s1) 0 9 (is_work s1) TYc1 TYw1) as TT. rewrite EIT1 in TT. destruct TT as [TT1 TT2].
  set (s3 := cl_tab1 s1 tbl nxt lb wk) in *.
  assert (HA3 : ATY s3) by (split; [exact TY1| split; [exact TT2| exact TT1]]).
  pose proof (inflate_table_ret _ _ _ _ _ _ _ _ _ _ _ _ _ EIT1) as RRET.

  apply (clG_call1 RT AF ITAB X s1 c r1 Σ PMc y5 y6 y17 y27 F4 fc4 m4 ret tbl nxt lb wk FDO MST XO HS HM4 HA4 ltac:(lia) Pwin1 (fun _ => Pwb1) RPUT1 EIT1 SAFE1 HA1 Hnl1 HL15 T cf1 Hc1').   (* [N4a] *)
  intros cf4 (Σ1 & SAME & Hc4).
  destruct (ASTA_unpack RT Σ1 _ _ cf4 Hc4) as (ms5 & (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F5 & fc5 & m5 & -> & HM5 & HA5) & Hc4'). clear Hc4.
  pose proof (IΣ_same RT X Σ Σ1 _ HS SAME) as HS1. pose proof SAME as (_ & _ & _ & CR1).
  fold s3 in HM5.

  pose proof (clG_mid RT AF X s3 c r1 Σ1 ret y27 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F5 fc5 m5 XO HS1 HM5 HA5
                ltac:(subst s3; cbn [is_window_blk cl_tab1 iset_work iset_lenbits iset_next iset_lencode iset_codes]; exact Pwin1) (fun _ => Pwb1) RPUT1 RRET   (* [N4a] *)
                Hnl1 Hnd1 ltac:(intros _; exact Rnxt)) as W5.
  to_cps RT AF W5 cf4 Hc4' Σ1 MST. intros cf5 Hc5. destruct (ASTA_unpack RT Σ1 _ _ cf5 Hc5) as (ms6 & H6 & Hc5'). clear Hc5.
  revert Hk REST NXW H6. destruct (Z.eqb_spec ret 0) as [R0|R1]; cbn [negb]; intros Hk REST NXW H6.
  2:{
      apply Hk. exists Σ1. split; [eapply (za_same_le RT); [exact SAME| lia]|].
      apply (ASTA_conseq RT Σ1 _ _ _ cf5 Hc5'). intros ms' <-. cbn [negb IPOSTJ wof w_s]. split; [exact H6|].
      subst s3. unfold cl_tab1. eapply Zg_infl_defs.PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| first [exact Pf1| left; exact Pf1] | cbn [is_mode iset_mode]; unfold BAD, FLAGS, HCRC; lia| reflexivity..| exact Pisr1]. }
  destruct H6 as (y5' & y6' & y7 & y28 & y29 & y30 & y31 & F6 & fc6 & m6 & -> & HM6 & HA6).
  revert Hk REST NXW. destruct (inflate_table DISTS (is_lens s3) (is_nlen s3) (is_ndist s3) (is_codes s3) (is_next s3) 6 (is_work s3)) as [[[[ret2 tbl2] nxt2] db] wk2] eqn:EIT2.
  intros Hk REST NXW. rewrite irset_ret_twice in Hk. rewrite irset_ret_twice in NXW.
  cbv iota in REST. apply andb_prop in REST. destruct REST as [REST _]. apply andb_prop in REST. destruct REST as [L15' SAFE2].
  pose proof (lens15b_sound _ _ _ L15' ltac:(subst s3; cbn; lia) ltac:(subst s3; cbn; lia)) as HL15'.
  assert (HL15'' : forall i, 0 <= i < is_ndist s3 -> arr_get (is_lens s3) (is_nlen s3 + i) <= 15) by (intros i Hi; apply HL15'; lia).
  pose proof (inflate_table_ret _ _ _ _ _ _ _ _ _ _ _ _ _ EIT2) as RRET2.

  apply (clG_call2 RT AF ITAB X s3 c r1 Σ1 PMc y5' y6' y7 y27 y28 y29 y30 y31 F6 fc6 m6 ret2 tbl2 nxt2 db wk2 FDO MST XO HS1 HM6 HA6 ltac:(lia)
           ltac:(subst s3; cbn [is_window_blk cl_tab1 iset_work iset_lenbits iset_next iset_lencode iset_codes]; exact Pwin1)
           ltac:(intros _; subst s3; exact Pwb1) RPUT1 EIT2 SAFE2 HA3   (* [N4a] *)
           ltac:(subst s3; exact Hnl1) ltac:(subst s3; exact Hnd1) ltac:(subst s3; cbn; exact Rnxt) HL15'' T cf5 Hc5').
  intros cf7 (Σ2 & SAME2 & Hc7).
  destruct (ASTA_unpack RT Σ2 _ _ cf7 Hc7) as (ms8 & (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F8 & fc8 & m8 & -> & HM8 & HA8) & Hc7'). clear Hc7.
  pose proof (IΣ_same RT X Σ1 Σ2 _ HS1 SAME2) as HS2.
  pose proof (za_same_trans RT _ _ _ _ _ SAME SAME2) as SAME12.

  pose proof (clG_fin RT AF X (cl_tab2 s3 tbl2 nxt2 db wk2) c r1 Σ2 ret2 y27 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F8 fc8 m8 XO HS2 HM8 HA8
                ltac:(subst s3; cbn [is_window_blk cl_tab2 cl_tab1 iset_work iset_distbits iset_lenbits iset_next iset_distcode iset_lencode iset_codes]; exact Pwin1) (fun _ => Pwb1) RPUT1 RRET2 RFX) as W8.   (* [N4a] *)
  to_cps RT AF W8 cf7 Hc7' Σ2 MST. intros cf8 Hc8. destruct (ASTA_unpack RT Σ2 _ _ cf8 Hc8) as (ms9 & H9 & Hc8'). clear Hc8.
  revert Hk NXW H9. destruct (Z.eqb_spec ret2 0) as [R0'|R1']; cbn [negb]; intros Hk NXW H9.
  2:{
      apply Hk. exists Σ2. split; [exact SAME12|].
      apply (ASTA_conseq RT Σ2 _ _ _ cf8 Hc8'). intros ms' <-. cbn [negb IPOSTJ wof w_s]. split; [exact H9|].
      subst s3. unfold cl_tab1, cl_tab2. eapply Zg_infl_defs.PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| first [exact Pf1| left; exact Pf1] | cbn [is_mode iset_mode]; unfold BAD, FLAGS, HCRC; lia| reflexivity..| exact Pisr1]. }
  rewrite EF in H9.
  (* pc-inflate            (route W, F): Z_TREES leaves with mode LEN_ (clG_fin) [F] *)
  destruct (Z.eq_dec flush 6) as [E6|N6].
  { rewrite (proj2 (Z.eqb_eq _ _) E6) in H9.
    replace (flush =? Z_TREES) with true in Hk by (symmetry; apply Z.eqb_eq; unfold Z_TREES; lia).
    apply Hk. exists Σ2. split; [exact SAME12|].
    apply (ASTA_conseq RT Σ2 _ _ _ cf8 Hc8'). intros ms' <-. cbn [negb IPOSTJ wof w_s]. split; [exact H9|].
    subst s3. unfold cl_tab1, cl_tab2. eapply Zg_infl_defs.PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| first [exact Pf1| left; exact Pf1] | cbn [is_mode iset_mode]; unfold LEN_, FLAGS, HCRC; lia| reflexivity..| exact Pisr1]. }
  rewrite (proj2 (Z.eqb_neq _ _) N6) in H9.
Local Ltac sp_on ::= fail.
  replace (flush =? Z_TREES) with false in Hk by (symmetry; apply Z.eqb_neq; unfold Z_TREES; lia).
  replace (flush =? Z_TREES) with false in NXW by (symmetry; apply Z.eqb_neq; unfold Z_TREES; lia).
Local Ltac sp_on ::= idtac.
  destruct H9 as (q9 & HL9 & HH9 & E26).
  destruct (NXW _ eq_refl) as [HW2 HM2].
  assert (HP2 : PATG X (mkW (iset_mode (cl_tab2 s3 tbl2 nxt2 db wk2) LEN_) c (irset_ret r1 ret2))).
  { subst s3. unfold cl_tab1, cl_tab2. eapply Zg_infl_defs.PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| first [exact Pf1| left; exact Pf1] | cbn [is_mode iset_mode]; unfold LEN_, FLAGS, HCRC; lia| reflexivity..| exact Pisr1]. }
  pose proof (inflate_table_typed DISTS (is_lens s3) (is_nlen s3) (is_ndist s3) (is_codes s3) (is_next s3) 6 (is_work s3)
                ltac:(subst s3; exact TT1) ltac:(subst s3; exact TT2)) as TTb. rewrite EIT2 in TTb. destruct TTb as [TT3 TT4].
  assert (HT2 : ATY (iset_mode (cl_tab2 s3 tbl2 nxt2 db wk2) LEN_)) by (subst s3; split; [exact TY1| split; [exact TT4| exact TT3]]).
  pose proof (LENC X _ Σ2 q9 ms9 HL9 HH9 E26 XO HS2 HW2 HT2 HP2 HM2) as W9.
  to_cps RT AF W9 cf8 Hc8' Σ2 MST. intros cf9 Hc9.
  apply Hk. exists Σ2. split; [exact SAME12| exact Hc9].
Qed.
End CLcore.
End A_CL3d.
