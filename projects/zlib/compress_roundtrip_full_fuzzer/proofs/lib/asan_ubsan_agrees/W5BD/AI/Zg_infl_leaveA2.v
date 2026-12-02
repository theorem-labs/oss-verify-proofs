(*                    (          s1, owner since        's release):        's bsrc draft          plus `left.` at the UPDW chain premise, because W5BD's updatewindow_cpsG has the wild-arm disjunction and W5BR's does not (pkg-lv-b-r1         ) *)
(*                    (pkg-lv-b-r2): leaveA_call_cps takes W5AD's `updw_chw ...` chain premise (finite or wild;        ,           s1) in place of the finite ras0 pair, as the W5BD tops Zg_inflate_top_rgA / _rgAS cite it; W5AD's two helper lemmas and its two-arm proof of UPDW's chain premise, word for word (asegs -> bsegs) *)
(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                         md5                                 ; global table                    (2 hits); per-file table                                                                                             TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_leaveA2.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (9) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_leaveA2.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (9) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_leaveA2.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 054cf13e12c403eea55a52ae32f83934 *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_leaveA2.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_leaveA2.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb b954c8b1034468c804cdbd13055c3c3f *)
(* [comment removed for export] *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_updwin_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_leave.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_leave2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_updwin.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeS2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflate_runA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefUpdWin1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_unwind_chain.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_ienv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_zriA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_lvkitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.BI.Z_infl_leaveA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.BI.Z_infl_leaveA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_updwA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_leaveA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_leaveA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_defsLA.   (* [N6a]         P4: LINV (r9b NEW, W5B twin) *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_linvA.   (* [N6a] LINV_leaveA *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_pureA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A Require Import RetF.
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).   (* [N6a] *)
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(*                    (pkg-lv-b-r2): W5AD's two helpers (                  ,           s1), asegs -> bsegs.
   [                  ,           s1] the open chain (R_unwind_chain.uw_open) survives a memory that agrees on the
   stack from f up to T, when the unwinder's stack top lies at or below T: ZA_ikit.uw_chain_agree's form *)
Lemma uw_open_agree_a1 : forall T rtop (m m' : mem) ras f q0,
  uw_open T rtop m f q0 ras -> 0 <= f -> T <= 2^64 -> rtop <= T ->
  (forall a, f <= a < T -> m' (wa a) = m (wa a)) -> uw_open T rtop m' f q0 ras.
Proof.
  intros T rtop m m' ras. induction ras as [|r ras IH]; intros f q0 UO Hf HT HR AG; cbn [uw_open] in *.
  - destruct UO as [STOP | (H16 & SK)]; [left; exact STOP|]. right. split; [exact H16|].
    apply (stk_agree_nw bsegs m m' _ _ SK). intros x Hx. cbv beta in Hx.
    pose proof (AG (bv_unsigned x) ltac:(lia)) as E. unfold wa in E. rewrite Z_to_bv_bv_unsigned in E. exact E.
  - destruct UO as (H1 & H2 & H3 & q1 & R & CE & UO). split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
    exists q1. split; [exact R|]. split.
    + apply (rw_cells_agree bsegs m m' _ _ CE). intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply AG. lia.
    + apply (IH q0 q1 UO); [lia| exact HT| exact HR|]. intros a Ha. apply AG. lia.
Qed.

(* the unwinder's stack top is at or below the user stack top *)
Lemma stack_top_of_le_a1 : forall sp0, sp0 <= USTACK_TOP -> stack_top_of sp0 <= USTACK_TOP.
Proof. intros sp0 H. unfold stack_top_of, USTACK_TOP in *. Z.div_mod_to_equations. lia. Qed.

Section LV2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable PMc : Model -> Prop.
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.

Local Ltac walk_cps W c Hc Σ := to_cps RT AF W c Hc Σ MST.
Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Definition IFINA (X : ictx) (L' : ilay) (K : Z -> Prop) (rc : Z) (w : iw) (Σ2 : rts RT) : machine_state -> Prop :=
  fun ms => exists m', ret_stF (ix_ra X) (ix_sp X) (ix_gp X) (ix_tp X) (ix_s0 X) (ix_s1 X) (ix_s2 X) (ix_s3 X) (ix_s4 X) (ix_s5 X)
                              (ix_s6 X) (ix_s7 X) (ix_s8 X) (ix_s9 X) (ix_s10 X) (ix_s11 X) (wz rc) m' ms
            /\ IMEMFA X L' K w m' /\ ART RT Σ2 m'.

Lemma epi_writes_apart : forall X Σ (m : mem) (fl : Z) x,
  ix_ok X -> rt_frames RT Σ = ix_frames X -> rt_sp0 RT Σ = ix_sp0 X -> ART RT Σ m ->
  ~ aclient (rt_live RT Σ) (rt_frames RT Σ) USTACK_TOP fl -> fl + 1 <= rt_sp0 RT Σ - STACK_WIN ->
  (ix_lo X <= x < bv_unsigned (ix_sp X)) \/ (exists p k, In (p, k) (rt_live RT Σ) /\ p <= x < p + k)
    \/ (il_S (ix_L X) <= x < il_S (ix_L X) + 112) \/ (shad (il_S (ix_L X)) <= x < shad (il_S (ix_L X)) + 14)
    \/ aclient (rt_live RT Σ) (ix_cfr X) (bv_unsigned (ix_sp X)) x ->
  ~ (ix_Fr X <= x < ix_Fr X + 8) /\ ~ (shad (ix_Fr X) <= x < shad (ix_Fr X) + 8) /\ x <> fl.
Proof using AF.
  intros X Σ m fl x XO FRS SP0 HA FLN FLB Hx.
  pose proof (xo_stack _ XO) as XSt. pose proof (xo_fr _ XO) as (F0 & F32 & FLO & FSEG & _). pose proof (xo_lay _ XO) as (S0 & S8 & SLO & STOP & _).
  destruct (xo_sf _ XO) as (INf & G1 & G2).
  assert (INF : In (ix_Fr X, 0%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  assert (INf' : In (ix_sf X, ix_sk X) (rt_frames RT Σ)) by (rewrite FRS; right; exact INf).
  pose proof (af_fshadow_apart RT AF Σ m (ix_Fr X) 0 HA INF) as (S1 & S2). change (fs_size 0) with 64 in S1, S2.
  rewrite (shad_add (ix_Fr X) 64) in S1, S2 by (clear - F32; Z.div_mod_to_equations; lia). change (64 / 8) with 8 in S1, S2.
  pose proof (af_frames_range RT AF Σ m (ix_Fr X) 0 HA INF) as (_ & FR1 & _ & FR). change (fs_size 0) with 64 in FR, FR1.
  pose proof (proj2 (af_frames_align RT AF Σ m (ix_Fr X) 0 HA INF)) as FTOP.
  pose proof (af_frames_range RT AF Σ m _ _ HA INf') as (_ & GR1 & _ & GR).
  pose proof (af_fshadow_apart RT AF Σ m _ _ HA INf') as (T1 & T2).
  pose proof (shad_range (ix_Fr X) ltac:(ul)) as SRF. pose proof (shad_range (il_S (ix_L X)) ltac:(ul)) as SRS. unfold K_HIGH_SHADOW_hi in SRF, SRS.
  pose proof (fs_size_nonneg (ix_sk X)) as FSN.

  assert (DF : ix_Fr X + 64 <= ix_sf X \/ ix_sf X + fs_size (ix_sk X) <= ix_Fr X).
  { assert (Hin1 : In (ix_sf X, ix_sk X) ([] ++ ix_cfr X)) by exact INf.
    pose proof (af_frames_disj RT AF Σ m (ix_Fr X) 0 (ix_sf X) (ix_sk X) [] (ix_cfr X) HA ltac:(rewrite FRS; reflexivity) Hin1) as D.
    change (fs_size 0) with 64 in D. exact D. }
  assert (DSH : shad (il_S (ix_L X)) + 14 <= shad (ix_Fr X) \/ shad (ix_Fr X) + 8 <= shad (il_S (ix_L X))).
  { destruct DF as [D|D].
    - right. pose proof (shad_mono (ix_Fr X + 64) (il_S (ix_L X)) ltac:(lia)) as M. rewrite (shad_add (ix_Fr X) 64) in M by (clear - F32; Z.div_mod_to_equations; lia). change (64 / 8) with 8 in M. lia.
    - left. pose proof (shad_mono (il_S (ix_L X) + 8 * 14) (ix_Fr X) ltac:(lia)) as M. rewrite (shad_add8 (il_S (ix_L X)) 14 S8) in M. lia. }
  split; [| split].
  - destruct Hx as [Hx|[(p & k & Hin & Hx)|[Hx|[Hx|Hx]]]]; [ul| pose proof (FR p k Hin); lia| lia| | ].
    + unfold shad, SHB in *. ul.
    + destruct Hx as [H|[H|[(p & k & Hin & H)|[(f & k & Hin & H)|(f & k & Hin & H)]]]]; [ul| pose proof (client_static_range x H); unfold SEGTOP_A in *; lia| | |].
      * pose proof (FR p k Hin). lia.
      * assert (Hin1 : In (f, k) ([] ++ ix_cfr X)) by exact Hin.
        pose proof (af_frames_disj RT AF Σ m (ix_Fr X) 0 f k [] (ix_cfr X) HA ltac:(rewrite FRS; reflexivity) Hin1) as D. change (fs_size 0) with 64 in D.
        pose proof (fs_size_nonneg k). lia.
      * pose proof (S2 f k ltac:(rewrite FRS; right; exact Hin)). pose proof (af_fshadow_apart RT AF Σ m f k HA ltac:(rewrite FRS; right; exact Hin)) as (_ & U2).
        pose proof (U2 (ix_Fr X) 0%nat INF) as U. change (fs_size 0) with 64 in U. lia.
  - destruct Hx as [Hx|[(p & k & Hin & Hx)|[Hx|[Hx|Hx]]]]; [ul| pose proof (S1 p k Hin); lia| pose proof (S2 _ _ INf'); lia| lia|].
    destruct Hx as [H|[H|[(p & k & Hin & H)|[(f & k & Hin & H)|(f & k & Hin & H)]]]]; [ul| pose proof (client_static_range x H); unfold shad, SHB, SEGTOP_A in *; lia| | |].
    + pose proof (S1 p k Hin). lia.
    + pose proof (S2 f k ltac:(rewrite FRS; right; exact Hin)). pose proof (fs_size_nonneg k). lia.
    +
      assert (Hin1 : In (f, k) ([] ++ ix_cfr X)) by exact Hin.
      pose proof (af_frames_disj RT AF Σ m (ix_Fr X) 0 f k [] (ix_cfr X) HA ltac:(rewrite FRS; reflexivity) Hin1) as D. change (fs_size 0) with 64 in D.
      pose proof (af_frames_align RT AF Σ m f k HA ltac:(rewrite FRS; right; exact Hin)) as (K64 & _). pose proof (fs_size_nonneg k).
      destruct D as [D|D].
      * pose proof (shad_mono (ix_Fr X + 64) f ltac:(lia)) as M. rewrite (shad_add (ix_Fr X) 64) in M by (clear - F32; Z.div_mod_to_equations; lia). change (64 / 8) with 8 in M. lia.
      * pose proof (shad_mono (f + fs_size k) (ix_Fr X) ltac:(lia)) as M. lia.
  - intros ->. apply FLN. destruct Hx as [Hx|[(p & k & Hin & Hx)|[Hx|[Hx|Hx]]]].
    + exfalso. pose proof (af_sp0_win RT AF Σ m HA). ul.
    + right; right; left. exists p, k. split; [exact Hin| exact Hx].
    + right; right; right; left. exists (ix_sf X), (ix_sk X). split; [exact INf'| lia].
    + right; right; right; right. exists (ix_sf X), (ix_sk X). split; [exact INf'|].
      pose proof (shad_mono (ix_sf X) (il_S (ix_L X)) G1). pose proof (shad_mono (il_S (ix_L X) + 8 * 14) (ix_sf X + fs_size (ix_sk X)) ltac:(lia)) as M.
      rewrite (shad_add8 (il_S (ix_L X)) 14 S8) in M. lia.
    + destruct Hx as [H|[H|[(p & k & Hin & H)|[(f & k & Hin & H)|(f & k & Hin & H)]]]].
      * exfalso. pose proof (af_sp0_win RT AF Σ m HA). ul.
      * right; left. exact H.
      * right; right; left. exists p, k. split; [exact Hin| exact H].
      * right; right; right; left. exists f, k. split; [rewrite FRS; right; exact Hin| exact H].
      * right; right; right; right. exists f, k. split; [rewrite FRS; right; exact Hin| exact H].
Qed.

Lemma epilogueA_cps : forall X L' K rc w Σ ms,
  ix_ok X -> rt_frames RT Σ = ix_frames X -> rt_sp0 RT Σ = ix_sp0 X ->
  (forall x, K x -> CP X x) -> (forall e, In e (ix_live X) -> In e (rt_live RT Σ)) ->
  (forall e, In e (ichunks L' (w_s w)) -> In e (rt_live RT Σ)) -> il_S L' = il_S (ix_L X) -> 0 <= ir_put (w_r w) <= Z.of_nat (length (ix_rest0 X)) ->
  IRETT RT X L' K rc w Σ ms ->
  cps bsegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ2, ASTA RT Σ2 PMc (IFINA X L' K rc w Σ2) cf
        /\ rt_frames RT Σ2 = ix_cfr X /\ rt_live RT Σ2 = rt_live RT Σ /\ rt_sp0 RT Σ2 = rt_sp0 RT Σ /\ rt_vsh RT Σ2 = rt_vsh RT Σ /\ rt_credit RT Σ2 = rt_credit RT Σ).
Proof.
  intros X L' K rc [s c r] Σ ms XO FRS SP0 KCP LVI CHL ES PR HR T cf Hcf Hk.
  destruct HR as (x5 & x6 & x7 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x20 & x21 & x25 & x23 & x22 & x28 & x29 & x30 & x31 & F & fc & m & -> & HM & HA).
  cbn [w_s w_c w_r] in *.
  pose proof HM as ((retw & v512 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & [SAV1 (jg & SAV2)] & (HDR & (hb & HB) & SHF) & STK & IR & ZSH & IN & OUT & MI & AGK & WM0).
  pose proof (xo_stack _ XO) as XSt. pose proof (xo_fr _ XO) as (F0 & F32 & FLO & FSEG & _). pose proof (xo_lay _ XO) as (S0 & S8 & SLO & STOP & _).
  pose proof (shad_range (ix_Fr X) ltac:(ul)) as SRF. unfold K_HIGH_SHADOW_hi in SRF.

  pose proof (epiA_1a X XO (wz 1102416563) (wz 0x16ed7) (wz ZA_INFLATE) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz rc) x25 x23 x22 x28 x29 x30 x31 F fc m SHF HDR MI) as W.
  unfold ILE in W. walk_cps W cf Hcf Σ. intros cf2 Hc2.
  destruct (ASTA_unpack RT Σ _ _ cf2 Hc2) as (ms2 & (m2 & x10' & -> & MU2 & WM2 & MI2 & SHF2 & HDR2) & Hc2'). clear Hc2.
  assert (ART2 : ART RT Σ m2).
  { apply (af_frame RT AF Σ m m2 (ix_lo X) HA); [rewrite SP0; ul| | exact WM2]. intros a Ha. apply MU2. cbn [outside].
    assert (INF : In (ix_Fr X, 0%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
    split; [| split; [| exact I]]; intros Hin; apply Ha.
    - right; right; right; right. exists (ix_Fr X), 0%nat. split; [exact INF|]. change (fs_size 0) with 64.
      rewrite (shad_add (ix_Fr X) 64) by (clear - F32; Z.div_mod_to_equations; lia). change (64 / 8) with 8. lia.
    - right; right; right; left. exists (ix_Fr X), 0%nat. split; [exact INF| change (fs_size 0) with 64; lia]. }
  destruct (af_frame_release RT AF Σ m2 (ix_Fr X) 0%nat (ix_cfr X) ART2 FRS) as (Σ2 & fl & FLC & FLN & FL0 & FLB & FLP & REL).
  change (fs_size 0) with 64 in FLP. replace (ix_Fr X + 64 - 8) with (ix_Fr X + 56) in FLP by lia.

  pose proof (epiA_1b X XO fl (Z_to_bv 8 1) x5 x6 x7 x10' x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz rc) x25 x23 x22 x28 x29 x30 x31 F fc m2
                ltac:(pose proof (af_sp0_range RT AF Σ m2 ART2); ul) FLP FLC MI2) as W2.
  unfold ILE in W2. walk_cps W2 cf2 Hc2' Σ. intros cf3 Hc3.
  destruct (ASTA_unpack RT Σ _ _ cf3 Hc3) as (ms3 & (m3 & -> & MU3 & WM3 & MI3 & FLC3) & Hc3'). clear Hc3.
  destruct (REL m3 MU3 WM3 FLC3) as (ART4 & FRS4 & LV4 & SP4 & VS4 & CR4 & AL4 & ARTM4).

  set (SURV := fun x => (ix_lo X <= x < bv_unsigned (ix_sp X)) \/ (exists p k, In (p, k) (rt_live RT Σ) /\ p <= x < p + k)
    \/ (il_S (ix_L X) <= x < il_S (ix_L X) + 112) \/ (shad (il_S (ix_L X)) <= x < shad (il_S (ix_L X)) + 14)
    \/ aclient (rt_live RT Σ) (ix_cfr X) (bv_unsigned (ix_sp X)) x).
  assert (AGS : agree_on SURV m m3).
  { apply (agree_trans _ m m2 m3).
    - apply (agree_of_munch _ _ _ _ MU2). intros x Hx. destruct (epi_writes_apart X Σ m fl x XO FRS SP0 HA FLN FLB Hx) as (N1 & N2 & N3). cbn [outside]. split; [exact N2| split; [exact N1| exact I]].
    - apply (agree_of_munch _ _ _ _ MU3). intros x Hx. destruct (epi_writes_apart X Σ m fl x XO FRS SP0 HA FLN FLB Hx) as (N1 & N2 & N3). cbn [outside]. split; [lia| exact I]. }
  assert (SAV3 : rw_cells bsegs m3 (bv_unsigned (ix_sp X) + -104) (isaved_cells X)).
  { apply (rw_cells_agree_nw bsegs m m3 _ _ SAV1). eapply agree_sub; [exact AGS|]. intros x Hx. unfold isaved_cells, isaved_regs in Hx. cbn [cells_size csize Nat.add] in Hx. left. lia. }

  pose proof (epiA_2 X XO x5 x6 x7 (wz fl) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz rc) x25 x23 x22 x28 x29 x30 x31 F fc m3 SAV3 MI3) as W3.
  unfold ILE in W3. walk_cps W3 cf3 Hc3' Σ. intros cf4 Hc4. apply Hk.
  exists Σ2. split; [| split; [exact FRS4| split; [exact LV4| split; [exact SP4| split; [exact VS4| exact CR4]]]]].
  eapply ASTA_conseq; [exact (ASTA_switch RT Σ Σ2 _ _ cf4 Hc4 AL4 ARTM4)|].
  intros ms (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->).
  unfold IFINA. exists m3. split; [unfold ret_stF; do 16 eexists; reflexivity|]. split; [| exact ART4].

  unfold IMEMFA. cbn [w_s w_c w_r].
  split.
  {
    assert (ST3 : stk bsegs m3 (ix_lo X) (ix_spb X)) by (apply (stk_agree_nw bsegs m m3 _ _ STK); eapply agree_sub; [exact AGS|]; intros x Hx; left; lia).
    assert (FRM3 : rw_cells bsegs m3 (ix_spb X) (islots (ix_L X) (ix_flush X) (ix_Fr X) r retw v512 j0 j8 j16 j232 j320 j544 j552)).
    { apply (rw_cells_agree_nw bsegs m m3 _ _ FRM). eapply agree_sub; [exact AGS|]. intros x Hx. unfold islots in Hx. cbn [cells_size csize Nat.add] in Hx. left. lia. }
    assert (GAP3 : rw_cells bsegs m3 (ix_spb X + 568) [CB (Z.to_nat (bv_unsigned (ix_sp X) + -104 - (ix_spb X + 568))) jg]).
    { apply (rw_cells_agree_nw bsegs m m3 _ _ SAV2). eapply agree_sub; [exact AGS|]. intros x Hx. cbn [cells_size csize Nat.add] in Hx. rewrite Nat.add_0_r, Z2Nat.id in Hx by lia. left. lia. }
    pose proof (stk_release bsegs m3 (ix_lo X) _ _ ST3 FRM3 ltac:(lia)) as ST4. unfold islots in ST4. cbn [cells_size csize Nat.add] in ST4.
    pose proof (stk_release bsegs m3 (ix_lo X) _ _ ST4 GAP3 ltac:(lia)) as ST5. cbn [cells_size csize Nat.add] in ST5. rewrite Nat.add_0_r, Z2Nat.id in ST5 by lia.
    replace (ix_spb X + 568 + (bv_unsigned (ix_sp X) + -104 - (ix_spb X + 568))) with (bv_unsigned (ix_sp X) + -104) in ST5 by lia.
    pose proof (stk_release bsegs m3 (ix_lo X) _ _ ST5 SAV3 ltac:(lia)) as ST6. unfold isaved_cells, isaved_regs in ST6. cbn [cells_size csize Nat.add] in ST6.
    replace (bv_unsigned (ix_sp X) + -104 + 104) with (bv_unsigned (ix_sp X)) in ST6 by lia. exact ST6. }
  split.
  { apply (IREP_agree haII bsegs m m3 _ _ _ IR).
    - eapply (iag_blocks_of_pw haII SURV); [exact (ist_lay _ _ _ _ _ (proj2 IR))| exact AGS|].
      intros x Hx. destruct (in_ichunks _ _ _ Hx) as (p & n & Hin & Hp). right; left. exists p, n. split; [apply CHL; exact Hin| exact Hp].
    - intros a Ha. apply AGS. unfold wa. rewrite unsigned_lit by ul. right; right; left. rewrite <- ES. exact Ha. }
  split.
  { apply (zsh_agree bsegs m m3 _ _ ZSH). intros a Ha. apply AGS. pose proof (shad_range (il_S (ix_L X)) ltac:(ul)) as SRS. unfold SHB, K_HIGH_SHADOW_hi in SRS.
    unfold wa. rewrite ES in Ha. change (Z.of_nat 14) with 14 in Ha. rewrite unsigned_lit by ul. right; right; right; left. exact Ha. }
  split.
  { unfold iin in *. destruct (xo_nich _ XO) as (p & k & INp & P1 & P2 & _). pose proof (xo_ni _ XO) as XNi.
    apply (bytes_at_agree bsegs m m3 _ _ IN). rewrite av8_length, Z2Nat.id by lia. intros a Ha. apply AGS. unfold wa. rewrite unsigned_lit by ul.
    right; left. exists p, k. split; [apply LVI; exact INp| lia]. }
  split.
  { unfold iout in *. destruct (xo_noch _ XO) as (p & k & INp & P1 & P2 & _). pose proof (xo_no _ XO) as XNo.
    apply (u8arr_agree bsegs m m3 _ _ OUT). rewrite Z_infl_defs.iout_bytes_length by exact PR. intros a Ha. apply AGS. unfold wa. rewrite unsigned_lit by ul.
    destruct INp as [INp | ((fq & kq & INfq & FQ1 & FQ2) & _ & _)];   (* n = 0: chunk or frame slot *)
      [right; left; exists p, k; split; [apply LVI; exact INp| lia]
      | right; right; right; right; right; right; right; left; exists fq, kq; split; [exact INfq| lia]]. }
  split; [exact MI3|]. split; [| exact (wmono_trans bsegs _ m m3 WM0 (wmono_trans bsegs m m2 m3 WM2 WM3))].
  apply (agree_trans _ _ m m3 AGK). eapply agree_sub; [exact AGS|]. intros x Hx. right; right; right; right.
  destruct (KCP x Hx) as [HC _]. destruct HC as [H|[H|[(p & k & Hin & H)|[H|H]]]]; [left; exact H| right; left; exact H| | right; right; right; left; exact H| right; right; right; right; exact H].
  right; right; left. exists p, k. split; [apply LVI; exact Hin| exact H].
Qed.

Hypothesis UPDW : updatewindow_cpsG RT.
Hypothesis ADLER32 : adler32_specA.

Definition CPW (X : ictx) (Aw n : Z) (x : Z) : Prop := CP X x /\ ~ (Aw <= x < Aw + n).   (* [N4a] n = the window size *)

Lemma leaveA_call_cps : forall X w Σ x10 x12 ms0,
  ix_ok X -> IΣ RT X Σ -> ix_tp X = wz TP_A ->
  updw_chw (ix_m0 X) (stack_top_of (ix_sp0 X)) ZA_UPDW_RA (ix_ra X) (ix_s0 X) (ix_sp X) ->   (* [                  ,           s1] the chain at inflate's entry, finite or wild (                    W5AD's form, as the W5BD tops cite it) *)
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX -> mcost (iwsz (w_s w)) <= rt_credit RT Σ ->   (* [N4a] *)
  (is_window_blk (w_s w) <> None -> ix_hasw X = true) -> (ix_hasw X = true -> is_window_blk (w_s w) <> None) ->
  8 <= is_wbits (w_s w) <= 15 -> (is_window_blk (w_s w) <> None -> is_wbits (w_s w) = ix_wb X) ->
  (is_wsize (w_s w) <> 0 -> is_wsize (w_s w) = iwsz (w_s w)) -> 0 <= uw_wnext0 (w_s w) < iwsz (w_s w) -> 0 <= uw_whave0 (w_s w) <= iwsz (w_s w) ->   (* [N4a] *)
  0 <= ir_out (w_r w) - ir_left (w_r w) < 2^31 -> ir_out (w_r w) - ir_left (w_r w) <= ir_put (w_r w) -> ic_next_out (w_c w) = ir_put (w_r w) ->
  0 <= ir_put (w_r w) <= Z.of_nat (length (ix_rest0 X)) -> Z.of_nat (length (ix_rest0 X)) < 2^31 ->
  ILVA RT X w Σ PC_LV_CALL x10 x12 ms0 ->
  cps bsegs (ASTA RT Σ PMc (eq ms0))
    (fun cf => exists Σ1 Aw sw ow,
        ASTA RT Σ1 PMc (ILTA RT X (il_setw (ix_L X) Aw) (CPW X Aw (iwsz (w_s w)))
                           (mkW (updw_core sw (ic_outbuf (w_c w)) (ir_put (w_r w)) (ir_out (w_r w) - ir_left (w_r w))) (w_c w) (w_r w)) Σ1) cf
        /\ match is_window_blk (w_s w) with
           | Some _ => Aw = il_Aw (ix_L X) /\ sw = w_s w /\ ow = []
           | None => (exists junk, Z.of_nat (length junk) = iwsz (w_s w) /\ sw = s_fresh (w_s w) 6%N junk) /\ ow = [(Aw, iwsz (w_s w))]
           end
        /\ rt_live RT Σ1 = ow ++ rt_live RT Σ /\ rt_frames RT Σ1 = rt_frames RT Σ /\ rt_sp0 RT Σ1 = rt_sp0 RT Σ /\ rt_vsh RT Σ1 = rt_vsh RT Σ
        /\ rt_credit RT Σ - match is_window_blk (w_s w) with Some _ => 0 | None => mcost (iwsz (w_s w)) end <= rt_credit RT Σ1).
Proof.
  intros X [s c r] Σ x10 x12 ms0 XO HS ETP UCH LVM CRED Pwin PHW Hwb Pwbw Hws Hwn Hwh RO ROP ENO PR RR1 HL. cbn [w_s w_c w_r] in *.
assert (EWS : is_window_blk s <> None -> iwsz s = 2 ^ ix_wb X) by (intros NE; unfold iwsz; rewrite (Pwbw NE); reflexivity).   (* [N4a] *)
  intros T cf Hcf Hk.
  pose proof (leaveA_callpre RT X (mkW s c r) Σ x10 x12 ms0 HL XO ENO ltac:(cbn [w_s w_c w_r]; lia)) as W. walk_cps W cf Hcf Σ. intros cf1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & HC & Hc1'). clear Hc1.
  destruct HC as (x5 & x6 & x7 & x13 & x14 & x15 & x16 & x22 & x25 & x28 & x29 & x30 & x31 & F & fc & m & -> & HM & HA). cbn [w_s w_c w_r] in *.
  pose proof HM as ((retw & v512 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & [SAV1 (jg & SAV2)] & (HDR & (hb & HB) & SHF) & STK & IR & ZSH & IN & OUT & MI & CPA & WM0).
  pose proof (xo_stack _ XO) as XSt. pose proof (xo_fr _ XO) as (F0 & F32 & FLO & FSEG & FAs & _). pose proof (xo_lay _ XO) as (S0 & S8 & SLO & STOP & _ & SSH & _).
  pose proof (shad_range (ix_Fr X) ltac:(clear - F0 FLO XSt; ul)) as SRF. pose proof (shad_range (il_S (ix_L X)) ltac:(clear - S0 SLO XSt; ul)) as SRS. unfold SHB, K_HIGH_SHADOW_hi in SRF, SRS.
  pose proof (xo_state _ XO) as (As0 & As16 & AsLO & INs). pose proof (xo_no _ XO) as XNo. pose proof (xo_ni _ XO) as XNi.
  destruct (xo_sf _ XO) as (INf & G1 & G2). pose proof HS as (LV & FRS & SP0).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart, sh_apart in FAs, SSH.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; clear - XSt; ul).

  rewrite ETP in Hc1'. eapply (cps_realizes bsegs _ _ T cf1).
  { apply (UPDW Σ PMc (wz PC_LV_BACK) (wz (ix_spb X)) (ix_gp X) (wz TP_A) x5 x6 x7 (ix_sp X) (wz (ix_spb X))
             (wz (il_S (ix_L X))) (wz (il_NO (ix_L X) + ir_put r)) (wz (ir_out r - ir_left r)) x13 x14 x15 x16 (wz (ir_have r))
             (wz (il_S (ix_L X))) (wz (ix_flush X)) (wz (ir_out r - ir_left r)) (wz (ir_have r)) x22 (wz (ir_hold r))
             (wz (shad (ix_Fr X))) x25 (wz (ir_ret r)) (wz (ix_Fr X)) x28 x29 x30 x31 F fc m
             (ix_L X) s c (ic_outbuf c) (ir_put r) (ir_out r - ir_left r) (il_NO (ix_L X) + ir_put r) (ix_lo X) FDO MST eq_refl eq_refl eq_refl eq_refl IR);
      rewrite ?EUB.
    -   constructor; rewrite ?EUB.
      + exact HA. + exact MI. + exact STK. + rewrite SP0; clear - XSt; lia. + clear - XSt; ul. + clear - XSt; Z.div_mod_to_equations; lia. + rewrite SP0; clear - XSt; lia.
      + intros e He. rewrite LV. unfold ichunks in He. apply in_app_or in He. destruct He as [He|[He|[]]].
        * destruct (is_window_blk s) eqn:EW; [| destruct He]. destruct He as [<-|[]]. rewrite (EWS ltac:(congruence)). exact (proj1 (proj2 (proj2 (proj2 (xo_win _ XO (Pwin ltac:(discriminate))))))).   (* [N4a] *)
        * rewrite <- He. exact INs.
      + exists (ix_sf X), (ix_sk X). rewrite FRS. unfold ix_frames. split; [right; exact INf| split; [exact G1| exact G2]].
      + exact ZSH.
      + rewrite FRS. pose proof (xo_frames _ XO) as XF. clear - XF. unfold FRAMES_MAX in *. lia.
    - unfold ZA_UPDW_STACK. clear - XSt. lia.
    - exact LVM.
    - exact CRED.
    -
      (* [                  ,           s1] the chain at updatewindow's entry: finite (the script as before) or wild
         (                    W5AD's two arms, word for word) *)
      destruct UCH as [(ras0 & INT & CH0) | (ras0 & INT & UO0)].
      { left.
      exists (bv_unsigned (ix_ra X) :: ras0). split; [exact INT|]. split; [discriminate|].
      cbn [uw_chain]. rewrite EUB. pose proof CH0 as CH. split; [clear - XSt; lia|]. split; [clear - XSt; Z.div_mod_to_equations; lia|]. split; [clear - XSt; ul|].
      exists (bv_unsigned (ix_s0 X)). split; [pose proof (bv_unsigned_in_range _ (ix_s0 X)); unfold bv_modulus in *; cbn in *; lia|]. split.
      + unfold isaved_cells, isaved_regs in SAV1.
        change ([C8 (ix_s11 X); C8 (ix_s10 X); C8 (ix_s9 X); C8 (ix_s8 X); C8 (ix_s7 X); C8 (ix_s6 X); C8 (ix_s5 X); C8 (ix_s4 X); C8 (ix_s3 X); C8 (ix_s2 X); C8 (ix_s1 X); C8 (ix_s0 X); C8 (ix_ra X)])
          with ([C8 (ix_s11 X); C8 (ix_s10 X); C8 (ix_s9 X); C8 (ix_s8 X); C8 (ix_s7 X); C8 (ix_s6 X); C8 (ix_s5 X); C8 (ix_s4 X); C8 (ix_s3 X); C8 (ix_s2 X); C8 (ix_s1 X)] ++ [C8 (ix_s0 X); C8 (ix_ra X)]) in SAV1.
        apply (proj1 (rw_cells_app m _ _ _)) in SAV1. destruct SAV1 as [_ SAVr]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SAVr.
        rewrite !Z_to_bv_bv_unsigned. replace (bv_unsigned (ix_sp X) + -16) with (bv_unsigned (ix_sp X) + -104 + 88) by (clear; lia). exact SAVr.
      + apply (uw_chain_agree USTACK_TOP (ix_m0 X) m ras0 _ _ CH); [clear - XSt; ul| clear; ul|]. intros a Ha. apply CPA. unfold wa. rewrite unsigned_lit by (clear - Ha XSt; ul).
        split; [left; exact Ha|]. unfold ix_W. cbn [outside]. clear - Ha XSt SLO AsLO XNo. repeat split; lia.
      }
      { right. rewrite SP0. exists (bv_unsigned (ix_ra X) :: ras0).
        split; [rewrite unsigned_lit by (unfold ZA_UPDW_RA; lia); exact INT|].
        cbn [uw_open]. rewrite EUB. split; [clear - XSt; lia|]. split; [clear - XSt; Z.div_mod_to_equations; lia|]. split; [clear - XSt; ul|].
      exists (bv_unsigned (ix_s0 X)). split; [pose proof (bv_unsigned_in_range _ (ix_s0 X)); unfold bv_modulus in *; cbn in *; lia|]. split.
      + unfold isaved_cells, isaved_regs in SAV1.
        change ([C8 (ix_s11 X); C8 (ix_s10 X); C8 (ix_s9 X); C8 (ix_s8 X); C8 (ix_s7 X); C8 (ix_s6 X); C8 (ix_s5 X); C8 (ix_s4 X); C8 (ix_s3 X); C8 (ix_s2 X); C8 (ix_s1 X); C8 (ix_s0 X); C8 (ix_ra X)])
          with ([C8 (ix_s11 X); C8 (ix_s10 X); C8 (ix_s9 X); C8 (ix_s8 X); C8 (ix_s7 X); C8 (ix_s6 X); C8 (ix_s5 X); C8 (ix_s4 X); C8 (ix_s3 X); C8 (ix_s2 X); C8 (ix_s1 X)] ++ [C8 (ix_s0 X); C8 (ix_ra X)]) in SAV1.
        apply (proj1 (rw_cells_app m _ _ _)) in SAV1. destruct SAV1 as [_ SAVr]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SAVr.
        rewrite !Z_to_bv_bv_unsigned. replace (bv_unsigned (ix_sp X) + -16) with (bv_unsigned (ix_sp X) + -104 + 88) by (clear; lia). exact SAVr.
      + apply (uw_open_agree_a1 USTACK_TOP _ (ix_m0 X) m ras0 _ _ UO0); [clear - XSt; ul| clear; ul| |].
        * apply stack_top_of_le_a1. rewrite <- SP0. exact (proj2 (af_sp0_range RT AF Σ m HA)).
        * intros a Ha. apply CPA. unfold wa. rewrite unsigned_lit by (clear - Ha XSt; ul).
          split; [left; exact Ha|]. unfold ix_W. cbn [outside]. clear - Ha XSt SLO AsLO XNo. repeat split; lia. }
    - exact Hwb. - clear - RO; lia. - exact Hws. - exact Hwn. - exact Hwh.
    -
      replace (il_NO (ix_L X) + ir_put r - (ir_out r - ir_left r)) with (il_NO (ix_L X) + (ir_put r - (ir_out r - ir_left r))) by (clear; lia).
      pose proof OUT as OUTs; unfold iout in OUTs.
      exact (iout_slice_bytesA _ (ix_L X) (ix_rest0 X) c (ir_put r) (ir_put r - (ir_out r - ir_left r)) (ir_out r - ir_left r) OUTs ltac:(clear - RO ROP; lia) ltac:(clear - RO; lia) ltac:(clear - RO; lia) ltac:(clear - PR; lia)).
    - destruct (xo_noch _ XO) as (q & l & INq & Q1 & Q2 & QAs & QAw). exists q, l. split; [| clear - Q1 Q2 PR RO ROP; lia].
      destruct INq as [INq | OFq].
      2:{ (* n = 0: a caller's frame slot; its shadow is acc at m by the call's CP agreement (ofrm_acc) *)
          right. pose proof OFq as ((fq & kq & INfq & FQ1 & FQ2) & _ & _ & _).
          split; [exists fq, kq; split; [rewrite FRS; right; exact INfq| lia]| exact (ofrm_acc RT AF X Σ m m XO HS HA CPA q l OFq)]. }
      left. rewrite LV. split; [exact INq|].
      unfold ichunks. intros Hin. apply in_app_or in Hin. destruct Hin as [Hin|[Hin|[]]].
      + destruct (is_window_blk s) eqn:EW; [| destruct Hin]. destruct Hin as [E|[]]. injection E as E1 E2.
        specialize (QAw (Pwin ltac:(discriminate))). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in QAw.
        assert (EI : iwsz s = 2 ^ ix_wb X) by exact (EWS ltac:(congruence)). rewrite EI in *.   (* [N4a] *)
        assert (WP : 0 < 2 ^ ix_wb X) by (apply Z.pow_pos_nonneg; [lia| pose proof (xo_wb _ XO); lia]).   (* [N4a] the window is not empty *)
        clear - QAw E1 E2 WP. lia.
      + injection Hin as E1 E2. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in QAs. clear - QAs E1 E2 Q1 Q2 PR RO ROP. lia. }
  { exact Hc1'. }
  clear Hc1'. intros cf2 (Σ1 & Aw & sw & Hc2 & HWIN & FRS1 & SP1 & VS1 & CR1).
  destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m' & RS & (ART' & MI' & WM' & STK') & PRES & IR2) & Hc2'). clear Hc2.
  rewrite EUB in STK', PRES.
  destruct RS as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->).
  destruct (xo_nich _ XO) as (pi & ki & INpi & PI1 & PI2 & PIAs & PIAw). destruct (xo_noch _ XO) as (q & l & INq & Q1 & Q2 & QAs & QAw).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in PIAs, PIAw, QAs, QAw.

  assert (AWF : exists ow, rt_live RT Σ1 = ow ++ rt_live RT Σ /\ In (Aw, (iwsz s)) (rt_live RT Σ1)
      /\ match is_window_blk s with Some _ => Aw = il_Aw (ix_L X) /\ sw = s /\ ow = [] | None => (exists junk, Z.of_nat (length junk) = (iwsz s) /\ sw = s_fresh s 6%N junk) /\ ow = [(Aw, (iwsz s))] end
      /\ (il_As (ix_L X) + ZI_SIZE <= Aw \/ Aw + (iwsz s) <= il_As (ix_L X))
      /\ (pi + ki <= Aw \/ Aw + (iwsz s) <= pi) /\ (q + l <= Aw \/ Aw + (iwsz s) <= q)).
  { destruct (is_window_blk s) eqn:EW.
    - destruct HWIN as (-> & -> & LV1). exists []. cbn [app]. pose proof (Pwin ltac:(discriminate)) as HASW. rewrite (EWS ltac:(congruence)).   (* [N4a] *)
      pose proof (xo_win _ XO HASW) as (W0 & _ & WLO & INw & _). pose proof (xo_sw _ XO HASW) as SW. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in SW.
      split; [exact LV1|]. split; [rewrite LV1, LV; exact INw|]. split; [repeat split; reflexivity|]. split; [clear - SW; lia|]. split; [apply PIAw; exact HASW| apply QAw; exact HASW].
    - destruct HWIN as (HJ & LV1). exists [(Aw, (iwsz s))]. cbn [app]. split; [exact LV1|]. split; [rewrite LV1; left; reflexivity|]. split; [split; [exact HJ| reflexivity]|].
      pose proof (fun p2 n2 H => af_live_disj RT AF Σ1 m' Aw (iwsz s) p2 n2 [] (rt_live RT Σ) ART' LV1 H) as D. cbn [app] in D. rewrite LV in D.
      split; [pose proof (D _ _ INs) as D1; clear - D1; lia|]. split; [pose proof (D _ _ INpi) as D1; clear - D1; lia|].
      destruct INq as [INq | ((fq & kq & INfq & FQ1 & FQ2) & _ & _)]; [pose proof (D _ _ INq) as D1; clear - D1; lia|].   (* n = 0: a frame slot is apart from the new window chunk *)
      assert (INfq1 : In (fq, kq) (rt_frames RT Σ1)) by (rewrite FRS1, FRS; right; exact INfq).
      pose proof (proj2 (proj2 (proj2 (af_frames_range RT AF Σ1 m' fq kq ART' INfq1))) Aw (iwsz s) ltac:(rewrite LV1; left; reflexivity)) as D1.
      pose proof (fs_size_nonneg kq). clear - D1 FQ1 FQ2. lia. }
  destruct AWF as (ow & LV1 & INw1 & HWIN' & AWs & AWi & AWo). clear HWIN.
  assert (INF1 : In (ix_Fr X, 0%nat) (rt_frames RT Σ1)) by (rewrite FRS1, FRS; left; reflexivity).
  assert (INf1 : In (ix_sf X, ix_sk X) (rt_frames RT Σ1)) by (rewrite FRS1, FRS; right; exact INf).
  pose proof (af_live_range RT AF Σ1 m' Aw (iwsz s) ART' INw1) as (AW0 & AWTOP & _). rewrite SP1, SP0 in AWTOP.
  pose proof (proj2 (proj2 (proj2 (af_frames_range RT AF Σ1 m' _ _ ART' INF1))) Aw (iwsz s) INw1) as AWF. change (fs_size 0) with 64 in AWF.
  pose proof (proj1 (af_fshadow_apart RT AF Σ1 m' _ _ ART' INF1) Aw (iwsz s) INw1) as AWFS. change (fs_size 0) with 64 in AWFS.
  rewrite (shad_add (ix_Fr X) 64) in AWFS by (clear - F32; Z.div_mod_to_equations; lia). change (64 / 8) with 8 in AWFS.
  pose proof (proj2 (proj2 (proj2 (af_frames_range RT AF Σ1 m' _ _ ART' INf1))) Aw (iwsz s) INw1) as AWSF. pose proof (fs_size_nonneg (ix_sk X)) as FSN.
  pose proof (proj1 (af_fshadow_apart RT AF Σ1 m' _ _ ART' INf1) Aw (iwsz s) INw1) as AWSS.
  pose proof (shad_mono (ix_sf X) (il_S (ix_L X)) G1) as SM1. pose proof (shad_mono (il_S (ix_L X) + 8 * 14) (ix_sf X + fs_size (ix_sk X)) ltac:(clear - G2; lia)) as SM2.
  rewrite (shad_add8 (il_S (ix_L X)) 14 S8) in SM2.
  pose proof (ix_fr_apart RT AF X Σ m XO HS HA) as (FSS & FSA & FSL & FL).

  assert (AGC : forall P : Z -> Prop, (forall x, P x -> aclient (rt_live RT Σ) (rt_frames RT Σ) (ix_spb X) x /\ ~ (il_As (ix_L X) <= x < il_As (ix_L X) + ZI_SIZE) /\ ~ (Aw <= x < Aw + (iwsz s))) -> agree_on P m m').
  { intros P HP. apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros x Hx. destruct (HP x Hx) as (A1 & A2 & A3). split; [exact A1|]. unfold updw_W. cbn [outside]. split; [exact A2| split; [exact A3| exact I]]. }
  rewrite LV, FRS in AGC. unfold ix_frames in AGC.
  assert (FRM' : rw_cells bsegs m' (ix_spb X) (islots (ix_L X) (ix_flush X) (ix_Fr X) r retw v512 j0 j8 j16 j232 j320 j544 j552)).
  { apply (D_kit.rw_cells_agree bsegs m m' _ _ FRM); [| exact WM']. apply AGC.
    intros x Hx. unfold islots in Hx. cbn [cells_size csize Nat.add] in Hx. clear - Hx XSt AsLO AWTOP. split; [left; ul| lia]. }
  assert (SAV' : isaved X m').
  { split; [| exists jg]; [apply (D_kit.rw_cells_agree bsegs m m' _ _ SAV1); [| exact WM']| apply (D_kit.rw_cells_agree bsegs m m' _ _ SAV2); [| exact WM']]; apply AGC; intros x Hx.
    - unfold isaved_cells, isaved_regs in Hx. cbn [cells_size csize Nat.add] in Hx. clear - Hx XSt AsLO AWTOP. split; [left; ul| lia].
    - cbn [cells_size csize Nat.add] in Hx. rewrite Nat.add_0_r, Z2Nat.id in Hx by (clear - XSt; lia). clear - Hx XSt AsLO AWTOP. split; [left; ul| lia]. }
  assert (FAK' : ifake X m').
  { split; [| split; [exists hb|]];
    [apply (D_kit.rw_cells_agree bsegs m m' _ _ HDR); [| exact WM']| apply (D_kit.rw_cells_agree bsegs m m' _ _ HB); [| exact WM']| apply (D_kit.rw_cells_agree bsegs m m' _ _ SHF); [| exact WM']];
    apply AGC; intros x Hx; cbn [cells_size csize Nat.add] in Hx.
    - clear - Hx FAs AWF. split; [right; right; right; left; exists (ix_Fr X), 0%nat; split; [left; reflexivity| change (fs_size 0) with 64; lia]| lia].
    - clear - Hx FAs AWF. split; [right; right; right; left; exists (ix_Fr X), 0%nat; split; [left; reflexivity| change (fs_size 0) with 64; lia]| lia].
    - unfold ifake_sh in Hx. cbn [cells_size csize Nat.add] in Hx.
      assert (E64 : shad (ix_Fr X + fs_size 0) = shad (ix_Fr X) + 8).
      { change (fs_size 0) with 64. rewrite (shad_add (ix_Fr X) 64) by (clear - F32; Z.div_mod_to_equations; lia). reflexivity. }
      clear - Hx FSA AWFS E64. split; [right; right; right; right; exists (ix_Fr X), 0%nat; split; [left; reflexivity| rewrite E64; lia]| lia]. }
  assert (ZSH' : zsh bsegs m' (il_S (ix_L X)) 14).
  { apply (zsh_agree bsegs m m' _ _ ZSH). intros a Ha. change (Z.of_nat 14) with 14 in Ha.
    assert (Ea : bv_unsigned (wa a) = a) by (unfold wa; clear - Ha SRS; rewrite unsigned_lit by lia; reflexivity).
    apply (AGC (fun x => shad (il_S (ix_L X)) <= x < shad (il_S (ix_L X)) + 14)); [| rewrite Ea; exact Ha]. intros x Hx. clear - Hx SM1 SM2 G1 G2 FSN INf SSH AWSS.
    split; [right; right; right; right; exists (ix_sf X), (ix_sk X); split; [right; exact INf| lia]| lia]. }
  assert (IN' : iin m' X).
  { unfold iin in *. apply (bytes_at_agree bsegs m m' _ _ IN). rewrite av8_length, Z2Nat.id by (clear - XNi; lia). intros a Ha.
    assert (Ea : bv_unsigned (wa a) = a) by (unfold wa; clear - Ha XNi XSt; rewrite unsigned_lit by ul; reflexivity).
    apply (AGC (fun x => il_NI (ix_L X) <= x < il_NI (ix_L X) + arr_len (ix_input X))); [| rewrite Ea; exact Ha]. intros x Hx. clear - Hx INpi PI1 PI2 PIAs AWi. split; [right; right; left; exists pi, ki; split; [exact INpi| lia]| lia]. }
  assert (OUT' : iout m' (ix_L X) (ix_rest0 X) c (ir_put r)).
  { unfold iout in *. apply (u8arr_agree bsegs m m' _ _ OUT). rewrite Z_infl_defs.iout_bytes_length by exact PR. intros a Ha.
    assert (Ea : bv_unsigned (wa a) = a) by (unfold wa; clear - Ha XNo XSt; rewrite unsigned_lit by ul; reflexivity).
    apply (AGC (fun x => il_NO (ix_L X) <= x < il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X)))); [| rewrite Ea; exact Ha]. intros x Hx. clear - Hx INq Q1 Q2 QAs AWo.
    split; [destruct INq as [INq | ((fq & kq & INfq & FQ1 & FQ2) & _ & _)];   (* n = 0: chunk or frame slot *)
              [right; right; left; exists q, l; split; [exact INq| lia]| right; right; right; left; exists fq, kq; split; [right; exact INfq| lia]]| lia]. }
  assert (CPA' : agree_on (CPW X Aw (iwsz s)) (ix_m0 X) m').
  { apply (agree_trans _ _ m m'); [eapply agree_sub; [exact CPA| intros x [Hx _]; exact Hx]|].
    apply AGC. intros x [[HC HO] NW]. split; [| split; [| exact NW]].
    - eapply (aclient_mono _ _ _ _ _ _ x HC); [intros e He; exact He| intros e He; right; exact He| clear - XSt; lia].
    - unfold ix_W in HO. cbn [outside] in HO. exact (proj1 (proj2 HO)). }
  assert (HM' : IMEMT X (il_setw (ix_L X) Aw) (CPW X Aw (iwsz s)) (mkW (updw_core sw (ic_outbuf c) (ir_put r) (ir_out r - ir_left r)) c r) m').
  { unfold IMEMT. cbn [w_s w_c w_r il_S il_setw Z_updwin.il_setw].
    split; [exists retw, v512, j0, j8, j16, j232, j320, j544, j552; exact FRM'|]. split; [exact SAV'|]. split; [exact FAK'|]. split; [exact STK'|]. split; [exact IR2|].
    split; [exact ZSH'|]. split; [exact IN'|]. split; [exact OUT'|]. split; [exact MI'|]. split; [exact CPA'| exact (wmono_trans bsegs _ m m' WM0 WM')]. }
  pose proof (leaveA_back RT X (il_setw (ix_L X) Aw) (CPW X Aw (iwsz s)) (mkW (updw_core sw (ic_outbuf c) (ir_put r) (ir_out r - ir_left r)) c r) Σ1
                t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' x22 x25 t3' t4' t5' t6' F' fc' m' XO HM' ART') as W2.
  cbn [w_r] in W2. rewrite ETP in W2. walk_cps W2 cf2 Hc2' Σ1. intros cf3 Hc3. apply Hk.
  exists Σ1, Aw, sw, ow. split; [exact Hc3|]. split; [exact HWIN'|]. split; [exact LV1|]. split; [exact FRS1|]. split; [exact SP1| split; [exact VS1| exact CR1]].
Qed.

Lemma lvw_more : forall w, let s1 := w_s (lv_w w) in let s := w_s w in
  is_wsize s1 = is_wsize s /\ is_bits s1 = ir_bits (w_r w) /\ is_window_blk s1 = is_window_blk s /\ is_mode s1 = is_mode s /\ is_last s1 = is_last s
  /\ is_wbits s1 = is_wbits s /\ uw_wnext0 s1 = uw_wnext0 s /\ uw_whave0 s1 = uw_whave0 s /\ w_r (lv_w w) = w_r w
  /\ ic_next_out (w_c (lv_w w)) = ir_put (w_r w) /\ ic_outbuf (w_c (lv_w w)) = ic_outbuf (w_c w) /\ ic_input (w_c (lv_w w)) = ic_input (w_c w).
Proof.
  intros [s c r]. cbv zeta. unfold Z_infl_leave.lv_w. cbn [w_s w_c w_r]. rewrite lv_pre_shape. cbv zeta. cbn [fst snd].
  destruct (negb (Z.land (is_wrap (s_rest s r)) 4 =? 0) && negb (wrap32 (ir_out r - ic_avail_out (c_rest c r)) =? 0)); repeat split; reflexivity.
Qed.

Lemma leaveA_front : forall X w Σ ms0,
  ILEAVE RT X w Σ ms0 -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> LINV X w ->   (* [N6a] *)
  ir_in (w_r w) = arr_len (ic_input (w_c w)) -> 0 <= ix_flush X <= 6 ->   (* [F] *)
  evt bsegs (fun ms' => exists x11 x12,
     ILVA RT X (lv_w w) Σ (if lv_condv (ix_flush X) (is_mode (w_s w)) (is_wsize (w_s w)) (ir_out (w_r w) - ir_left (w_r w)) then PC_LV_CALL else PC_LV_TAIL) x11 x12 ms') ms0.
Proof.
  intros X w Σ ms0 HL XO HS HW HT HP EIN RF.
  pose proof (lvw_more w) as (Ews & Ebt & Ewb & Emd & Els & Ewbits & _ & _ & Er & Eno & _).   (* [N4a] Ewbits *)
  destruct w as [s c r]. cbn [w_s w_c w_r] in *.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & _).
  pose proof (LINV_leaveA X (mkW s c r) XO HW HP) as (Pw & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & (_ & _ & POL & _) & RWS0 & _).   (* [N6a]         P4: r9b's LINV read; W5B LINV_leaveA ends with the both lineage's bk_ok *)
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in *.
  assert (RL : 0 <= is_last s <= 1) by lia. cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in *.
  assert (RM : HEAD <= is_mode s <= MEM) by exact (MF_mode_range _ _ _ _ HMF). unfold HEAD, MEM in RM.
  assert (RWS : 0 <= is_wsize s <= 32768) by exact RWS0.   (* [N6a] LINV_leaveA *)
  rewrite Pout in Rpl.
  eapply evt_cut; [exact (leaveA_pre RT AF ADLER32 X _ Σ ms0 HL XO HS HW HT HP EIN)|]. intros ms1 H1.
  eapply evt_cut.
  { eapply (leaveA_dt RT AF X _ Σ ms1 H1 XO HS); rewrite ?Ews, ?Ebt, ?Ewb, ?Emd, ?Els, ?Er; cbn [w_r]; [lia| lia| lia| lia| exact Pwin| intros NE; rewrite Ewbits; exact (Pwb NE)| lia]. }   (* [N4a]; [N6a] LINV's guarded wbits link *)
  intros ms2 H2.
  eapply evt_mono.
  { eapply (leaveA_decide RT X _ Σ ms2 H2 XO); rewrite ?Ews, ?Emd, ?Er; cbn [w_r]; lia. }
  cbv beta. intros ms' H. rewrite Ews, Emd, Er in H. exact H.
Qed.

Lemma leaveA_tail_cps : forall X L' K w Σ ms0,
  ix_ok X -> rt_frames RT Σ = ix_frames X -> rt_sp0 RT Σ = ix_sp0 X ->
  (forall x, K x -> CP X x) -> (forall e, In e (ix_live X) -> In e (rt_live RT Σ)) ->
  (forall e, In e (ichunks L' (w_s w)) -> In e (rt_live RT Σ)) -> il_S L' = il_S (ix_L X) -> 0 <= ir_put (w_r w) <= Z.of_nat (length (ix_rest0 X)) ->
  0 <= ix_flush X <= 6 -> 0 <= ir_in (w_r w) < 2^32 -> 0 <= ir_have (w_r w) < 2^32 -> 0 <= ir_out (w_r w) < 2^32 -> 0 <= ir_left (w_r w) < 2^32 ->
  - 2^31 <= ir_ret (w_r w) < 2^31 ->
  ILTA RT X L' K w Σ ms0 ->
  cps bsegs (ASTA RT Σ PMc (eq ms0))
    (fun cf => exists Σ2, ASTA RT Σ2 PMc (IFINA X L' K (ret_model (ix_flush X) (wrap32 (ir_in (w_r w) - ir_have (w_r w))) (wrap32 (ir_out (w_r w) - ir_left (w_r w))) (w_r w)) w Σ2) cf
        /\ rt_frames RT Σ2 = ix_cfr X /\ rt_live RT Σ2 = rt_live RT Σ /\ rt_sp0 RT Σ2 = rt_sp0 RT Σ /\ rt_vsh RT Σ2 = rt_vsh RT Σ /\ rt_credit RT Σ2 = rt_credit RT Σ).
Proof.
  intros X L' K w Σ ms0 XO FRS SP0 KCP LVI CHL ES PR RF RI RH RO RL RR HL T cf Hcf Hk.
  pose proof (leaveA_tail RT X L' K w Σ ms0 HL XO RF RI RH RO RL RR) as W. walk_cps W cf Hcf Σ. intros cf1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & H1 & Hc1'). clear Hc1.
  exact (epilogueA_cps X L' K _ w Σ ms1 XO FRS SP0 KCP LVI CHL ES PR H1 T cf1 Hc1' Hk).
Qed.
End LV2.
