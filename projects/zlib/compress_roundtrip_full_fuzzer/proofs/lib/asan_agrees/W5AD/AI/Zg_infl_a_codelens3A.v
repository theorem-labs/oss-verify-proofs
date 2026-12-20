(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* TWIN at zlib's DEFAULT allocator words, V class (                                , a copy of pc-inflate                        ): from                              md5                                 ; global table                     (2 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_codelens3A.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (7) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_codelens3A.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta dd2164bd1a215b8fc45b87d1f1dcfde7 *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_t_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_codelens1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_codelens2A.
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
Section A_CL3a.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(* [A14] g-residue 11-11: PC_CL_RET1 / RET2, cl_pre1 / cl_pre2, the call states CL1CALL_st / CL1RET_st / CL2CALL_st and
   IMEMc_after_call are Z_infl_a_codelens3A's (1.4 registers, read off        ..        and        ..       ). The frames
   pin next (+496); left is at +112. *)
Lemma clG_exit : forall X s c r Σ q ms,
  ILOOPc RT (is_nlen s) (Some (ir_next r)) X (mkW s c r) Σ PC_CL_X q ms -> CLX X s r q -> ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) ->
  arr_len (is_lens s) = 320 -> 0 <= arr_get (is_lens s) 256 < 2^16 -> is_mode s = CODELENS -> 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt asegs (fun ms' =>
    if arr_get (is_lens s) 256 =? 0
    then IHEAD RT X (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_code_missing_end_of_block) r) Σ ms'
    else exists x5 x6 x17 x23 F (fc : fcsr0) m', ms' = CL1CALL_st X s r x5 x6 x17 x23 F fc m' /\ IMEMc (is_nlen s) (Some (ir_next r)) X (mkW (cl_pre1 s) c r) m' /\ ART RT Σ m') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP LL R256 HM RPUT.
  unfold CLX in HQ. hred_in HQ. destruct HQ as (E1 & E19 & E20 & E27 & E10 & E30 & E31 & E12 & E26). subst.
  destruct HL as (m & -> & HMEM & HA). hred. unfold CODELENS in HM.
  pose proof HMEM as ((r9 & j0 & j512 & j520 & ((Fin & Fout & Fput & Fret) & Fnx) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  cbn [next_pin] in Fnx.
  unfold islotsC in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fnx in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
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
  zhide. unfold PC_CL_X.

  pose proof Gl as Gl'. pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO.
  lazymatch type of MU with munch ?W ?ma ?mb => apply (ilens_munch asegs ma mb (ix_L X) s W) in Gl'; [| exact MU| cbn [disjoint_from]; clear - XOS XSEP XSt XAs XNo XLay; lia] end.
  clear XOS XSEP. unfold ilens, u16arr in Gl'.
  lazymatch type of Gl' with u8arr _ ?mm _ _ =>
    pose proof (u16arr_read asegs mm (il_As (ix_L X) + 168) (av16 (is_lens s) 320) 256 (wz (arr_get (is_lens s) 256)) (wa (il_As (ix_L X) + 680)) Gl'
                (av16_nth (is_lens s) 320 256 ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD256 end. clear Gl'.
  (* [A14] 1.4 X (       ): lb a1,0(t5); beqz; lw a1,0(ra) (mode); lui/addw a3 (BAD); ld t4,112; ld t3,456; ld t2,480; bne a1,a3 *)
  zs. zs. if_true. zs. zs. zs. zs. zs. zs.
    zs. br_true.
  (*                   (&lens[256]); its shadow; lhu a1,0(a4); beqz a1 ->         *)
  zs. zs. zs. zs. zs. if_true. zs. rewrite (zx16_small (arr_get (is_lens s) 256)) by lia. clear RD256.
    zs. br_cases K.
  -
    replace (arr_get (is_lens s) 256 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    (*        : strm->msg (       ),          : state->mode := BAD (       ), j DISPATCH (+504 dirty: IHEAD) *)
    zs. zs. zs. zs. zs. if_true. zs. zs.
    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO XSEP.
    zs. zs. if_false. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
    zs.
    apply evt_done. eapply IHEAD_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    unfold iset_mode; ired. unfold icset_msg; ired.
    ma_close_imemJ_C RT AF m c.
  - replace (arr_get (is_lens s) 256 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    (*        : state->next := codes (       ), lencode := codes (       ), lenbits := 9 (       ), a0 = LENS, a5 = work, jal *)
    zs. zs. zs. zs. zs. if_true. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs.

    zs. zs. zs. zs. zs. zs. zs. if_true.

    zs. zs. zs. zs. zs. if_true. zs. zs. clear XOS XSEP. zs. zs. zs.
    apply evt_done. do 7 eexists. split; [reflexivity|]. split; [| exact (AM _ MU WM)].
    unfold cl_pre1. unfold iset_lenbits; ired. unfold iset_lencode; ired. unfold iset_next; ired. ma_close_imemc RT AF m c.
    all: cbn [cp_addr]; f_equal; lia.
Qed.
End A_CL3a.

Section A_CL3b.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Section CLcall1.
Hypothesis ITAB : inflate_table_cpsA RT.

Lemma clG_call1 : forall X s c r Σ PMc x5 x6 x17 x23 F (fc : fcsr0) m ret tbl nxt lb wk,
  vmgrow_stable PMc -> mat_stable PMc -> ix_ok X -> IΣ RT X Σ ->
  IMEMc (is_nlen s) (Some (ir_next r)) X (mkW (cl_pre1 s) c r) m -> ART RT Σ m -> 0 <= rt_credit RT Σ ->
  (is_window_blk s <> None -> ix_hasw X = true) ->
  (is_window_blk s <> None -> is_wbits s = ix_wb X) ->   (* [N4a] *)
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  inflate_table LENS (is_lens s) 0 (is_nlen s) (is_codes s) 0 9 (is_work s) = (ret, tbl, nxt, lb, wk) ->
  it_safe LENS (is_lens s) 0 (is_nlen s) (is_codes s) 0 9 (is_work s) = true -> ATY s -> 257 <= is_nlen s <= 286 ->
  (forall i, 0 <= i < is_nlen s -> arr_get (is_lens s) (0 + i) <= 15) ->
  cps asegs (ASTA RT Σ PMc (eq (CL1CALL_st X s r x5 x6 x17 x23 F fc m)))
    (fun cf => exists Σ1, za_same RT Σ Σ1 0 /\ ASTA RT Σ1 PMc (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' (fc' : fcsr0) m',
         ms' = CL1RET_st X r x23 (wz (ret mod 2 ^ 64)) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m'
         /\ IMEMc (is_nlen s) (Some (ir_next r)) X (mkW (cl_tab1 s tbl nxt lb wk) c r) m' /\ ART RT Σ1 m') cf).
Proof.
  intros X s c r Σ PMc x5 x6 x17 x23 F fc m ret tbl nxt lb wk FDO MST XO HS HMEM HA CR Pwin Pwbw RPUT EIT SAFE HAT RNL HL15 T cf Hcf Hk.
  pose proof HMEM as (_ & _ & _ & STK & [ZS ST] & ZSH & _ & _ & MI & _). cbn [w_s w_c w_r] in *.
  pose proof (xo_stack _ XO) as XSt. pose proof (xo_state _ XO) as (As0 & As16 & AsLO & INs). pose proof (xo_lay _ XO) as (S0 & S8 & SLO & _).
  pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; clear - XSt; ul2).
  assert (ER : it_result LENS false 0 (is_nlen s) (cl_pre1 s) = (ret, cl_tab1 s tbl nxt lb wk)).
  { unfold it_result, cl_pre1. cbn [it_bits_get it_bits_set is_lens is_codes is_next is_work is_lenbits iset_lencode iset_next iset_lenbits].
    rewrite EIT. unfold cl_tab1, it_bits_set.
    cbv [iset_work iset_lenbits iset_next iset_lencode iset_codes
      is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext is_window is_window_blk
      is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next
      is_lens is_work is_codes is_sane is_back is_was is_self_blk]. reflexivity. }
  eapply (cps_realizes asegs _ _ T cf).
  { (* [A14] the 1.4 register file of CL1CALL_st, in ABI order *)
    apply (ITAB Σ PMc (wz PC_CL_RET1) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 (wz (il_As (ix_L X) + 56)) (ix_sp X) (wz (ix_spb X))
             (wz 1) (wz (il_As (ix_L X) + 168)) (wz (is_nlen s)) (wz (il_As (ix_L X) + 160)) (wz (il_As (ix_L X) + 136)) (wz (il_As (ix_L X) + 808)) (wz (il_As (ix_L X) + 1384)) x17
             (wz (il_S (ix_L X))) (wz (ir_bits r)) (wz (ir_hold r)) (wz SHB) (wz (Z.shiftr (il_As (ix_L X) + 160) 3 + SHB)) x23
             (wz (shad (ix_Fr X))) (wz (ix_Fr X)) (wz (Z.shiftr (il_As (ix_L X) + 152) 3 + SHB)) (wz (ir_have r))
             (wz (il_As (ix_L X) + 28)) (wz (ir_left r)) (wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)) (wz (il_As (ix_L X) + 108)) F fc m
             (ix_L X) (cl_pre1 s) LENS false 0 (is_nlen s) (ix_lo X) FDO MST (xo_tp _ XO) eq_refl ltac:(f_equal; lia) eq_refl eq_refl eq_refl eq_refl ST);
      rewrite ?EUB.
    - apply (ienvA_of_ix RT X Σ m (cl_pre1 s) XO HS HA MI STK ZSH); [exact Pwin| exact Pwbw].   (* [N4a] *)
    - clear - XSt. ul2.
    - unfold ZA_ITAB_COST. exact CR.
    - unfold ilay_below. cbn [is_window_blk cl_pre1 iset_lenbits iset_lencode iset_next].
      split; [clear - XSt; ul2|]. split; [clear - AsLO; lia|]. split; [| split; [exact SLO| clear - XSt; lia]].
      intros NE. pose proof (xo_win _ XO (Pwin NE)) as (_ & _ & W & _). unfold iwsz; cbn [is_wbits cl_pre1 iset_lenbits iset_lencode iset_next]; rewrite (Pwbw NE); exact W.   (* [N4a] *)
    - lia. - lia. - lia.
    - cbn. lia.
    - cbn. lia.
    - cbn [it_bits_get is_lens is_codes is_next is_work is_lenbits cl_pre1 iset_lencode iset_next iset_lenbits]. exact SAFE.
    - (* [A14] lext (B): the LENS bound (nlen <= 286, lenbits 9) *)
      split; [| split]; [intros _ | intros E; discriminate E | intros _];
        cbn [it_bits_get is_next is_lenbits cl_pre1 iset_lencode iset_next iset_lenbits]; lia.
    - exact HAT.
    - cbn [is_lens cl_pre1 iset_lencode iset_next iset_lenbits]. exact HL15. }
  { exact Hcf. }
  intros cf2 (Σ1 & Hc2 & SAME). apply Hk. exists Σ1. split; [exact SAME|].
  apply (ASTA_conseq RT Σ1 _ _ _ cf2 Hc2). intros ms' (v & m' & RS & Returned).
  ReturnFrame.shadow_return Returned.
  destruct Returned as (RA & PRES & Table).
  rewrite EUB in RA, PRES. ReturnFrame.read_table Table ER. destruct Table as [EV ST'].
  destruct RS as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & fc' & ->).
  destruct (IMEMc_after_call RT AF (is_nlen s) (Some (ir_next r)) X Σ Σ1 (cl_pre1 s) (cl_tab1 s tbl nxt lb wk) c r m m' XO HS HA HMEM RA PRES ST' RPUT) as [HM' HA'].
  exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fc', m'.
  split; [| split; [exact HM'| exact HA']].
  unfold CL1RET_st. rewrite EV. rewrite (ret_pc_even PC_CL_RET1) by (unfold PC_CL_RET1; lia). reflexivity.
Qed.
End CLcall1.

Lemma clG_mid : forall X s3 c r Σ ret x23 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F (fc : fcsr0) m,
  ix_ok X -> IΣ RT X Σ -> IMEMc (is_nlen s3) (Some (ir_next r)) X (mkW s3 c r) m -> ART RT Σ m -> (is_window_blk s3 <> None -> ix_hasw X = true) ->
  (is_window_blk s3 <> None -> is_wbits s3 = ix_wb X) ->   (* [N4a] *)
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) -> (ret = 0 \/ ret = 1 \/ ret = -1) ->
  257 <= is_nlen s3 <= 286 -> 1 <= is_ndist s3 <= 30 -> (ret = 0 -> 0 <= is_next s3 <= 1444) ->
  evt asegs (fun ms' =>
    if negb (ret =? 0)
    then IHEAD RT X (mkW (iset_mode s3 BAD) (icset_msg c MSG_invalid_literal_lengths_set) (irset_ret r ret)) Σ ms'
    else exists x5 x6 x7 x28 x29 x30 x31 F' (fc' : fcsr0) m', ms' = CL2CALL_st X s3 r x5 x6 x7 x23 x28 x29 x30 x31 F' fc' m'
         /\ IMEMc (is_nlen s3) (Some (ir_next r)) X (mkW (cl_pre2 s3) c r) m' /\ ART RT Σ m')
   (CL1RET_st X r x23 (wz (ret mod 2 ^ 64)) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
Proof.
  intros X s3 c r Σ ret x23 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m XO HS HMEM HA Pwin Pwbw RPUT RRET RNL RND RNX. unfold CL1RET_st.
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
  zhide. unfold PC_CL_RET1.
  (* [A14] 1.4 RET1 (       ): beqz a0 ->         (ok) *)
  zs. br_cases K.
  -
    assert (R0 : ret = 0) by (destruct RRET as [R|[R|R]]; rewrite R in K; [exact R| |]; exfalso; revert K; clear; intros K; cbv in K; lia).
    subst ret. cbn [Z.eqb negb]. specialize (RNX eq_refl).
    (*                      ; beqz; ld a2,192 (&distcode) and its shadow; ld a0,144; ld a4,136; ld a3,96; ld a5,400; ld a7,504
       (shadow(&nlen), +504); beqz; distcode := next (       ); distbits := 6 (       ); the nlen / ndist shadows; lwu a0 (nlen);
       lw a2 (ndist); a1 = lens + 2 nlen; a0 = DISTS; a4 = &distbits; a5 = work; jal *)
    zs. zs. if_true. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. if_true.

    zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs.

    zs. zs. zs. zs. zs. if_true. zs. zs. clear XOS XSEP.

    zs. zs. if_true. zs. zs. zs. if_true. zs. zs. zs. zs. zs. zs. zs.
        rewrite (Z.shiftl_mul_pow2 (is_nlen s3) 1) by lia. change (2 ^ 1) with 2.
    apply evt_done. do 10 eexists. split; [reflexivity|]. split; [| exact (AM _ MU WM)].
    unfold cl_pre2. unfold iset_distbits; ired. unfold iset_distcode; ired. ma_close_imemc RT AF m c.
    all: cbn [cp_addr]; f_equal; lia.
  -
    assert (R1 : (ret =? 0) = false) by (apply Z.eqb_neq; intros R; rewrite R in K; apply K; reflexivity). rewrite R1. cbn [negb].
    (*                    (the return word); strm->msg (       ); the homes;          : state->mode := BAD; j DISPATCH (IHEAD) *)
    zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. if_true. zs. zs.
    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO XSEP.
    zs. zs. if_false. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP. zs.
    apply evt_done. eapply IHEAD_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    unfold iset_mode; ired. unfold icset_msg; ired. unfold irset_ret; ired. ma_close_imemJ_C RT AF m c.
Qed.
End A_CL3b.
