(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                                md5                                  *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                              md5                                 ; global table                    (2 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_codelens3A.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (8) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_codelens3A.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (7) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_codelens3A.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_codelens3A.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 77cc702cb4dbe69bd2b475614bb2f350 *)
(* [comment removed for export] *)

(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Stream Require ReturnFrame.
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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.P.Z_infl_a_lenlens1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_c_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inftrees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ItableModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateOkb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_MATCH1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_DISTEXT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateSafeOK2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_DIST1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_DIST2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_DIST.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateSafeOK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastMem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LENEXT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LEN1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LEN.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_TABLE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateSafeOK3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateA_LENLENS1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LENLENS2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_CODELENS1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_CODELENS11.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeA5.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_ienv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_tabA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_t_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_tableA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_lenlens1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_lenlensA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_codelens1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_codelens2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_t_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_codelens1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_codelens2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_matchA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_distextA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_dist1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_distA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_lenextA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_len1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_lenA.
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
Import Z_infl_c_pure Z_infl_c_tab.
Local Opaque inflate_table.

Local Ltac shpc := lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac pc | |- _ => idtac "no-evt" end.
Local Ltac shregs := lazymatch goal with |- evt _ _ (MS ?R _ ?pc _ _ _ _) => idtac pc R | |- _ => idtac "no-evt" end.
Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.
Local Ltac ul2 := unfold ZA_ITAB_STACK, RT_STACK, STACK_WIN, USTACK_TOP in *; lia.

Section A_CL3a.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma IMEMc_after_callG : forall nl b nx X Σ Σ' s s' c r (m m' : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> IMEMc nl b nx X (mkW s c r) m ->
  rt_after RT Σ' (ix_spb X) (ix_lo X) m m' ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (ix_spb X) (itab_W (ix_L X) (ix_lo X) (ix_spb X)) m m' ->
  IST haII bsegs m' (ix_L X) s' -> 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  IMEMc nl b nx X (mkW s' c r) m' /\ ART RT Σ' m'.
Proof using RT AF.
  intros nl b nx X Σ Σ' s s' c r m m' XO HS HA HM RA PRES ST' PR.
  destruct (IMEMK_after_call RT AF X Σ Σ' s s' c r m m' XO HS HA (IMEMK_of_IMEMc nl b nx X s c r m HM) RA PRES ST' PR) as [[_ HR'] HA'].
  split; [| exact HA']. split; [| exact HR'].
  destruct HM as [(r0 & j0 & j544 & j552 & EQS & FRM) _]. cbn [w_s w_c w_r] in *. destruct RA as (_ & _ & WM' & _).
  pose proof (xo_stack _ XO) as XSt. pose proof (xo_state _ XO) as (_ & _ & AsLO & _).
  exists r0, j0, j544, j552. split; [exact EQS|].
  apply (D_kit.rw_cells_agree bsegs m m' _ _ FRM); [| exact WM'].
  apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros x Hx. unfold islotsC in Hx. cbv zeta in Hx.
  assert (R : ix_spb X <= x < ix_spb X + 568) by (cbn [cells_size csize Nat.add] in Hx; clear - Hx; lia). clear Hx.
  unfold itab_W. cbn [outside]. clear - R XSt AsLO. split; [left; ul| split; [lia| split; [lia| exact I]]].
Qed.

Definition PC_CL_RET1 : Z := 0xa2b74.
Definition PC_CL_RET2 : Z := 0xa3898.

(* [B14 build b5zr15] g-residue             at the two inflate_table calls of 1.4 B CODELENS (        /        ) have
   sits in s10 (1.3.1 s5) and s4 is free (1.3.1 s4 was the shad Fr home), so the call states hold have at x26 and
   the free word (still named x26) at x20. *)
Definition cl_pre1 (s : inflate_state) : inflate_state := iset_lenbits (iset_lencode (iset_next s 0) (CDyn 0)) 9.

Definition CL1CALL_st (X : ictx) (s : inflate_state) (r : iregs) (x6 x7 x16 x26 x25 x22 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state :=
  MS (mkR (wz PC_CL_RET1) (wz (ix_spb X)) (ix_gp X) (ix_tp X) (wz (ir_bits r)) x6 x7 (ix_sp X) (wz (ix_spb X))
          (wz 1) (wz (il_As (ix_L X) + 168)) (wz (is_nlen s)) (wz (il_As (ix_L X) + 160)) (wz (il_As (ix_L X) + 136)) (wz (il_As (ix_L X) + 808)) x16 (wz (ir_have r))
          (wz (il_S (ix_L X))) (wz (Z.shiftr (il_As (ix_L X) + 160) 3 + SHB)) x26 (wz SHB)
          x22 (wz (ir_hold r)) (wz (shad (ix_Fr X))) x25 (wz (ir_have r)) (wz (ix_Fr X)) x28 x29 x30 x31)
     F (wz ZA_INFLATE_TABLE) fc None m (seg_rom bsegs).

Lemma clG_exit : forall X s c r Σ q ms,
  ILOOPc RT (is_nlen s) (ir_bits r) (ir_next r) X (mkW s c r) Σ PC_CL_X q ms -> CLX X r q -> ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) ->
  arr_len (is_lens s) = 320 -> 0 <= arr_get (is_lens s) 256 < 2^16 -> is_mode s = CODELENS -> 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt bsegs (fun ms' =>
    if arr_get (is_lens s) 256 =? 0
    then exists x10 x11 x12 x26 x29, ILOOP RT X (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_code_missing_end_of_block) r) Σ PC_DISPATCH x10 x11 x12 x26 x29 ms'
    else exists x6 x7 x16 x26 x25 x22 x28 x29 x30 x31 F (fc : fcsr0) m', ms' = CL1CALL_st X s r x6 x7 x16 x26 x25 x22 x28 x29 x30 x31 F fc m'
         /\ IMEMc (is_nlen s) (ir_bits r) (ir_next r) X (mkW (cl_pre1 s) c r) m' /\ ART RT Σ m') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP LL R256 HM RPUT.
  unfold CLX in HQ. hred_in HQ. destruct HQ as (E20 & E23 & E1). subst.
  iarm_openc HL. hred. unfold CODELENS in HM.
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  pose proof Gl as Gl'. unfold ilens, u16arr in Gl'.
  pose proof (u16arr_read bsegs m (il_As (ix_L X) + 168) (av16 (is_lens s) 320) 256 (wz (arr_get (is_lens s) 256)) (wa (il_As (ix_L X) + 680)) Gl' (* [B14] lens moved 152 -> 168 at 1.4 B, so lens[256] is st+680 (1.3.1 st+664) *)
                (av16_nth (is_lens s) 320 256 ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD256. clear Gl'.
  zhide. unfold PC_CL_X.

  (* [N4a]         P4 resolve: BOTH (theirs = origin up to the reloc renames; r9b changed nothing here) *)
  zs. zs. zs. if_true.
  zs. zs. zs. zs. zs. zs. zs. br_true.

  zs. zs. zs. br_true.
  zs. zs. zs. zs. zs. zs. if_true.
  zs. rewrite (zx16_small (arr_get (is_lens s) 256)) by lia. clear RD256.
  zs. zs.
  zs. br_cases K.
  -
    replace (arr_get (is_lens s) 256 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    (* [B14] 1.4 hoists the &strm->msg load (ld a0,224(s1)) above the lens[256] branch (       ), so the         path
       has 3 steps before its shadow test (1.3.1: 4) *)
    zs. zs. zs. zs. if_true.
    zs. zs. zs.
    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO XSEP.
    zs. zs. zs. if_false. zs.
    zs.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
    zs.
    apply evt_done. do 5 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    unfold iset_mode; ired. unfold icset_msg; ired.
    ma_close_imem_C RT AF m c.
  - replace (arr_get (is_lens s) 256 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).

    (* [B14] 1.4 loads &lencode (slot 200) before the next shadow test and &lenbits (slot 192) after the lencode store *)
    zs. zs. zs. zs. zs. zs. if_true. zs.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO. zs.

    zs. zs. zs. zs. if_true. zs.

    zs. zs. zs. zs. zs. if_true. zs. zs. clear XOS XSEP.

    zs. zs. zs. zs. zs.
    apply evt_done. do 13 eexists. split; [reflexivity|]. split; [| exact (AM _ MU WM)].
    unfold cl_pre1. unfold iset_lenbits; ired. unfold iset_lencode; ired. unfold iset_next; ired. ma_close_imemc RT AF m c.
    all: cbn [cp_addr]; f_equal; lia.
Qed.
End A_CL3a.

Section A_CL3b.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition CL1RET_st (X : ictx) (r : iregs) (x26 x25 x22 : word) (v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state :=
  MS (mkR (wz PC_CL_RET1) (wz (ix_spb X)) (ix_gp X) (ix_tp X) t0 t1 t2 (ix_sp X) (wz (ix_spb X))
          v a1 a2 a3 a4 a5 a6 a7
          (wz (il_S (ix_L X))) (wz (Z.shiftr (il_As (ix_L X) + 160) 3 + SHB)) x26 (wz SHB)
          x22 (wz (ir_hold r)) (wz (shad (ix_Fr X))) x25 (wz (ir_have r)) (wz (ix_Fr X))
          t3 t4 t5 t6)
     F (wz PC_CL_RET1) fc None m (seg_rom bsegs).
Section CLcall1.
Hypothesis ITAB : inflate_table_cpsA RT.

Lemma clG_call1 : forall X s c r Σ PMc x6 x7 x16 x26 x25 x22 x28 x29 x30 x31 F (fc : fcsr0) m ret tbl nxt lb wk,
  vmgrow_stable PMc -> mat_stable PMc -> ix_ok X -> IΣ RT X Σ ->
  IMEMc (is_nlen s) (ir_bits r) (ir_next r) X (mkW (cl_pre1 s) c r) m -> ART RT Σ m -> 0 <= rt_credit RT Σ ->
  (is_window_blk s <> None -> ix_hasw X = true) ->
  (is_window_blk s <> None -> is_wbits s = ix_wb X) ->   (* [N4a] *)
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  inflate_table LENS (is_lens s) 0 (is_nlen s) (is_codes s) 0 9 (is_work s) = (ret, tbl, nxt, lb, wk) ->
  it_safe LENS (is_lens s) 0 (is_nlen s) (is_codes s) 0 9 (is_work s) = true -> ATY s -> 257 <= is_nlen s <= 286 ->
  (forall i, 0 <= i < is_nlen s -> arr_get (is_lens s) (0 + i) <= 15) ->
  cps bsegs (ASTA RT Σ PMc (eq (CL1CALL_st X s r x6 x7 x16 x26 x25 x22 x28 x29 x30 x31 F fc m)))
    (fun cf => exists Σ1, za_same RT Σ Σ1 0 /\ ASTA RT Σ1 PMc (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' (fc' : fcsr0) m',
         ms' = CL1RET_st X r x26 x25 x22 (wz (ret mod 2 ^ 64)) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m'
         /\ IMEMc (is_nlen s) (ir_bits r) (ir_next r) X (mkW (cl_tab1 s tbl nxt lb wk) c r) m' /\ ART RT Σ1 m') cf).
Proof.
  intros X s c r Σ PMc x6 x7 x16 x26 x25 x22 x28 x29 x30 x31 F fc m ret tbl nxt lb wk FDO MST XO HS HMEM HA CR Pwin Pwbw RPUT EIT SAFE HAT RNL HL15 T cf Hcf Hk.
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
  eapply (cps_realizes bsegs _ _ T cf).
  { apply (ITAB Σ PMc (wz PC_CL_RET1) (wz (ix_spb X)) (ix_gp X) (ix_tp X) (wz (ir_bits r)) x6 x7 (ix_sp X) (wz (ix_spb X))
             (wz 1) (wz (il_As (ix_L X) + 168)) (wz (is_nlen s)) (wz (il_As (ix_L X) + 160)) (wz (il_As (ix_L X) + 136)) (wz (il_As (ix_L X) + 808)) x16 (wz (ir_have r))
             (wz (il_S (ix_L X))) (wz (Z.shiftr (il_As (ix_L X) + 160) 3 + SHB)) x26 (wz SHB)
             x22 (wz (ir_hold r)) (wz (shad (ix_Fr X))) x25 (wz (ir_have r)) (wz (ix_Fr X)) x28 x29 x30 x31 F fc m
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
    - (* [B14] the 1.4 B iface's lext obligation (       /          Z_infl_ifaceA): a LENS table of nlen <= 286 lengths, lenbits 9 *)
      split; [| split]; [intros _; lia | intros E; discriminate E | intros _];
        cbn [it_bits_get is_lenbits cl_pre1 iset_lencode iset_next iset_lenbits]; lia.
    - exact HAT.
    - cbn [is_lens cl_pre1 iset_lencode iset_next iset_lenbits]. exact HL15. }
  { exact Hcf. }
  intros cf2 (Σ1 & Hc2 & SAME). apply Hk. exists Σ1. split; [exact SAME|].
  apply (ASTA_conseq RT Σ1 _ _ _ cf2 Hc2). intros ms' (v & m' & RS & Returned).
  ReturnFrame.shadow_return Returned.
  destruct Returned as (RA & PRES & Table).
  rewrite EUB in RA, PRES. ReturnFrame.read_table Table ER. destruct Table as [EV ST'].
  destruct RS as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & fc' & ->).
  destruct (IMEMc_after_callG RT AF (is_nlen s) (ir_bits r) (ir_next r) X Σ Σ1 (cl_pre1 s) (cl_tab1 s tbl nxt lb wk) c r m m' XO HS HA HMEM RA PRES ST' RPUT) as [HM' HA'].
  exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fc', m'.
  split; [| split; [exact HM'| exact HA']].
  unfold CL1RET_st. rewrite EV. rewrite (ret_pc_even PC_CL_RET1) by (unfold PC_CL_RET1; lia). reflexivity.
Qed.
End CLcall1.

Definition cl_pre2 (s : inflate_state) : inflate_state := iset_distbits (iset_distcode s (CDyn (is_next s))) 6.

Definition CL2CALL_st (X : ictx) (s : inflate_state) (r : iregs) (x5 x6 x7 x16 x17 x26 x25 x22 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state :=
  MS (mkR (wz PC_CL_RET2) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X))
          (wz 2) (wz (il_As (ix_L X) + 168 + 2 * is_nlen s)) (wz (is_ndist s)) (wz (il_As (ix_L X) + 160)) (wz (il_As (ix_L X) + 140)) (wz (il_As (ix_L X) + 808))
          x16 x17
          (wz (il_S (ix_L X))) (wz (Z.shiftr (il_As (ix_L X) + 160) 3 + SHB)) x26 (wz SHB)
          x22 (wz (ir_hold r)) (wz (shad (ix_Fr X))) x25 (wz (ir_have r)) (wz (ix_Fr X)) x28 x29 x30 x31)
     F (wz ZA_INFLATE_TABLE) fc None m (seg_rom bsegs).

Lemma clG_mid : forall X s3 c r Σ ret x26 x25 x22 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F (fc : fcsr0) m,
  ix_ok X -> IΣ RT X Σ -> IMEMc (is_nlen s3) (ir_bits r) (ir_next r) X (mkW s3 c r) m -> ART RT Σ m -> (is_window_blk s3 <> None -> ix_hasw X = true) ->
  (is_window_blk s3 <> None -> is_wbits s3 = ix_wb X) ->   (* [N4a] *)
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) -> (ret = 0 \/ ret = 1 \/ ret = -1) ->
  257 <= is_nlen s3 <= 286 -> 1 <= is_ndist s3 <= 30 -> (ret = 0 -> 0 <= is_next s3 <= 1444) ->
  evt bsegs (fun ms' =>
    if negb (ret =? 0)
    then exists x10 x11 x12 y22 x29, ILOOP RT X (mkW (iset_mode s3 BAD) (icset_msg c MSG_invalid_literal_lengths_set) (irset_ret r ret)) Σ PC_DISPATCH x10 x11 x12 y22 x29 ms'
    else exists x16 x17 x28 x29 x30 x31 F' (fc' : fcsr0) m', ms' = CL2CALL_st X s3 r t0 t1 t2 x16 x17 x26 x25 x22 x28 x29 x30 x31 F' fc' m'
         /\ IMEMc (is_nlen s3) (ir_bits r) (ir_next r) X (mkW (cl_pre2 s3) c r) m' /\ ART RT Σ m')
   (CL1RET_st X r x26 x25 x22 (wz (ret mod 2 ^ 64)) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
Proof.
  intros X s3 c r Σ ret x26 x25 x22 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m XO HS HMEM HA Pwin Pwbw RPUT RRET RNL RND RNX. unfold CL1RET_st.
  pose proof HMEM as ((r0 & j0 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold islotsC in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fleft in FRM. clear Fin Fout Fput Fret Fleft r0. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  assert (RM : 0 <= ret mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
  assert (RNL' : - 2^31 <= is_nlen s3 < 2^31) by lia. assert (RND' : - 2^31 <= is_ndist s3 < 2^31) by lia.
  zhide. unfold PC_CL_RET1.
  zs. br_cases K.
  -
    assert (R0 : ret = 0) by (destruct RRET as [R|[R|R]]; rewrite R in K; [exact R| |]; exfalso; revert K; clear; intros K; cbv in K; lia).
    subst ret. cbn [Z.eqb negb]. specialize (RNX eq_refl).

    (* [B14] 1.4 DISTS set-up (       ..): the &distcode / &next / slot-16 loads move behind the first branch, and
       &distbits (slot 128) is loaded after the distcode store *)
    zs. zs. zs. if_true.

    zs. zs. zs. zs. zs. zs. zs. if_true.

    zs.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO. zs.

    zs. zs. zs. zs. zs. if_true. zs. zs. clear XOS XSEP.

    zs. zs. if_true. zs. zs. zs. br_true.
    zs. replace (is_nlen s3 ≪ 1) with (2 * is_nlen s3) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    zs.
    zstep. if_cases K1; br_norm K1; [clear K1 | exfalso; revert K1; rewrite ?land_ones64_neg by lia; lia].

    zs. zs. zs. if_true. zs. zs. zs. zs. zs. zs. zs. zs. zs.
    apply evt_done. do 9 eexists. split; [reflexivity|]. split; [| exact (AM _ MU WM)].
    unfold cl_pre2. unfold iset_distbits; ired. unfold iset_distcode; ired. ma_close_imemc RT AF m c.
    all: cbn [cp_addr]; f_equal; lia.
  -
    assert (R1 : (ret =? 0) = false) by (apply Z.eqb_neq; intros R; rewrite R in K; apply K; reflexivity). rewrite R1. cbn [negb].
    zs. zs. zs. zs. zs. zs. zs. if_true.
    zs. zs. zs. zs.
    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO XSEP.
    zs. zs. zs. zs. if_false. zs.
    zs.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
    zs.
    apply evt_done. do 5 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    unfold iset_mode; ired. unfold icset_msg; ired. unfold irset_ret; ired. ma_close_imem_C RT AF m c.
Qed.
End A_CL3b.
