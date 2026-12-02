(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/R_qdorec.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 108 of its 124 lines of code are new or changed and 930 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_small_fuzzer/proofs/lib/asan_halts_any_exit/A/Zg_infl_k504A.v, with its module paths changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_a_dist Zg_infl_defs Zg_infl_c_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_MATCH1 RefInflateA_DISTEXT RefInflateSafeOK2 RefInflateA_DIST1 RefInflateA_DIST2 RefInflateA_DIST RefInflateSafeOK InffastMem RefInflateA_LENEXT RefInflateA_LEN1 RefInflateA_LEN RefInflateSafeH.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit Z_dimgA Z_iimgA Z_infl_defsA Z_infl_c_kitA Z_infl_c_tabA Z_infl_a_matchA Z_infl_a_distextA Z_infl_a_dist1A Z_infl_a_distA Z_infl_a_lenextA Z_infl_a_len1A Z_infl_a_lenA Zg_infl_defsA Zg_infl_t_kitA Zg_infl_c_kitA Zg_infl_a_lenextA Zg_infl_a_len1A.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zg_infl_hdrJA Zg_infl_iface504A.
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
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure Z_infl_c_tab.
Local Notation pullr := RefInflateArmLib.pullr.
Import Zg_infl_c_kit.

Lemma IMEMK504_regs : forall X s c r r' m, IMEMK504 X (mkW s c r) m ->
  ir_in r' = ir_in r -> ir_out r' = ir_out r -> ir_ret r' = ir_ret r -> ir_put r' = ir_put r -> IMEMK504 X (mkW s c r') m.
Proof.
  intros X s c r r' m (HF & HR) E22 E2 E3 E4. unfold IMEMK504, IMEMg in *. cbn [w_s w_c w_r] in *. split; [| rewrite E4; exact HR].
  destruct HF as (r0 & v504 & j0 & j112 & j512 & j520 & (F1 & F2 & F3 & F4) & HF). exists r0, v504, j0, j112, j512, j520.
  rewrite E22, E2, E3, E4. split; [repeat split; assumption| exact HF].
Qed.

Lemma IMEML_of_IMEMK504 : forall X s c r r' m, IMEMK504 X (mkW s c r) m ->
  ir_in r' = ir_in r -> ir_out r' = ir_out r -> ir_put r' = ir_put r -> IMEML X (mkW s c r') m.
Proof. intros X s c r r' m HM. apply IMEML_of_IMEMKJ. exact (IMEMKJ_of_IMEMK504 X _ m HM). Qed.

Ltac ma_close_imemk504 RT AF m c :=
  lazymatch goal with |- IMEMK504 ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEMK504_intro
    ltac:(idtac; lazymatch goal with |- iframeK504 _ ?r' _ => lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) ?cs |- _ =>
          lazymatch cs with context [il_NI _ + ir_next ?rr] =>
          exists (irset_next r' (ir_next rr)); do 5 eexists; split; [ired; repeat split; reflexivity | unfold islots; cbv zeta; ired; frame_cbs FRM; close_cells FRM] end end end)
  end end.

Definition iframe504 (X : ictx) (r : iregs) (m : mem) : Prop :=
  exists v504 j0 j112 j512 j520, rw_cells asegs m (ix_spb X)
    (islots (ix_L X) (ix_flush X) (ix_Fr X) r (wz (ir_ret r)) (wz (Z.shiftr (il_As (ix_L X) + 108) 3)) v504 j0 j112 j512 j520).
Definition IMEM504 := IMEMg iframe504.
Definition IMEM504_intro := IMEMg_intro iframe504.

Lemma IMEMJ_of_IMEM504 : forall X w m, IMEM504 X w m -> IMEMJ X w m.
Proof.
  intros X w m (HF & HR). split; [| exact HR]. destruct HF as (v504 & j0 & j112 & j512 & j520 & HF).
  exists (wz (Z.shiftr (il_As (ix_L X) + 108) 3)), v504, j0, j112, j512, j520. exact HF.
Qed.

Ltac ma_close_imem504 RT AF m c :=
  lazymatch goal with |- IMEM504 ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEM504_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) _ |- _ => do 5 eexists; unfold islots; cbv zeta; ired; frame_cbs FRM; close_cells FRM end)
  end end.

Ltac ma_close_imemJ504 RT AF m c :=
  lazymatch goal with
  | |- IMEMJ _ _ _ => ma_close_imemJ RT AF m c
  | |- IMEM504 _ _ _ => ma_close_imem504 RT AF m c
  end.

Section K504.
Variable RT : rt_sig.

Definition ILOOPh504 (X : ictx) (w : iw) (Σ : rts RT) (pc : Z) (q : iscrh) : machine_state -> Prop :=
  fun ms => exists m,
    ms = MS (mkR (h1 q) (wz (ix_spb X)) (ix_gp X) (ix_tp X) (h5 q) (h6 q) (h7 q) (ix_sp X) (wz (ix_spb X)) (h10 q)
                 (h11 q) (h12 q) (h13 q) (h14 q) (h15 q) (h16 q) (h17 q) (wz (il_S (ix_L X))) (h19 q) (h20 q)
                 (wz SHB) (h22 q) (h23 q) (wz (shad (ix_Fr X))) (wz (ix_Fr X)) (h26 q) (h27 q) (h28 q) (h29 q) (h30 q) (h31 q))
            (hF q) (wz pc) (hfc q) None m (seg_rom asegs)
    /\ IMEM504 X w m /\ ART RT Σ m.

Lemma ILOOPh504_intro : forall X w Σ pc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F (fc : bv 32) m,
  x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) ->
  x18 = wz (il_S (ix_L X)) -> x21 = wz SHB -> x24 = wz (shad (ix_Fr X)) -> x25 = wz (ix_Fr X) ->
  IMEM504 X w m -> ART RT Σ m ->
  ILOOPh504 X w Σ pc (mkSH x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc)
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz pc) fc None m (seg_rom asegs)).
Proof. intros. subst. unfold ILOOPh504. eexists. split; [reflexivity| split; assumption]. Qed.

Lemma ILOOPk504_regs : forall X s c r r' Σ pc q ms, ILOOPk504 RT X (mkW s c r) Σ pc q ms ->
  ir_in r' = ir_in r -> ir_out r' = ir_out r -> ir_ret r' = ir_ret r -> ir_put r' = ir_put r -> ILOOPk504 RT X (mkW s c r') Σ pc q ms.
Proof.
  intros X s c r r' Σ pc q ms (m & E & HM & HA) E22 E2 E3 E4. exists m. split; [exact E|]. split; [| exact HA].
  eapply IMEMK504_regs; [exact HM| assumption..].
Qed.

Definition core_stmtK504 (M PC : Z) (arm : iw -> ares unit) : Prop := forall X w Σ q ms,
  ILOOPk504 RT X w Σ PC q ms -> hhomeKJ X (w_r w) q -> h26 q = wz (il_NI (ix_L X) + ir_next (w_r w)) ->
  ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = M ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (arm w) ms' /\ PATG X (wof (arm w))) ms.

Lemma len__coreK504_eq : len__coreK504 RT = core_stmtK504 LEN_ PC_LEN_ (arm_LEN_ ivar_ref).
Proof. reflexivity. Qed.

Definition core_stmtK504h (M PC : Z) (arm : iw -> ares unit) : Prop := forall X w Σ q ms,
  ILOOPk504 RT X w Σ PC q ms -> hhome X (w_r w) q -> h26 q = wz (il_NI (ix_L X) + ir_next (w_r w)) ->
  ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = M ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (arm w) ms' /\ PATG X (wof (arm w))) ms.

Definition len_coreK504 : Prop := core_stmtK504 LEN PC_LEN (arm_LEN ivar_ref).
Definition dist_coreK504 : Prop := core_stmtK504h DIST PC_DIST (arm_DIST ivar_ref).
Definition match_coreK504 : Prop := core_stmtK504h MATCH PC_MATCH (arm_MATCH ivar_ref).

Definition DECGk504 (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (rb : iregs) (RES : ares Z) (rf : iregs) (p : codeptr) (index need : Z -> Z)
    (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, RES = ARun (code_at s p (index (ir_hold r1))) (mkW s c r1)
                  /\ rf = r1
                  /\ need (code_at s p (index (ir_hold r1))) <= ir_bits r1
                  /\ 0 <= index (ir_hold r1) < ctab_size p
                  /\ REGS c r1 /\ pulled rb r1
                  /\ ILOOPk504 RT X (mkW s c r1) Σ pcj q ms' /\ Q r1 q)
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ pulled rb r1 /\ ILEAVE RT X (mkW s c r1) Σ ms').

Definition NBGk504 (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (RES : ares unit) (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, RES = ARun tt (mkW s c r1) /\ ILOOPk504 RT X (mkW s c r1) Σ pcj q ms' /\ Q r1 q)
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ ILEAVE RT X (mkW s c r1) Σ ms').

Definition len_fastK504 : Prop := forall X s c r Σ q ms,
  ILOOPk504 RT X (mkW s c r) Σ PC_LEN q ms -> hhomeKJ X r q -> h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> WINV (mkW s c r) -> ATY s -> PATG X (mkW s c r) -> is_mode s = LEN ->
  6 <= ir_have r -> 258 <= ir_left r -> ir_bits r < 8 ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (lf_res s c r) ms' /\ PATG X (wof (lf_res s c r))) ms.

End K504.
