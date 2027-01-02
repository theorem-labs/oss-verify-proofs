(* Moved from the 1.3.1 proof onto the 1.4 inflate: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. *)
(* reloc-zl14c 8a13a2d931401d7c4189c8f6cd7eae1c *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* reloc_lits: moved to the unpatched link (asan) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Z_infl_leave Z_adler32.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface ZChecksum AdlerModel DeflateLz InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib
  RefInflateArms RefInflateSafeS2 RefInflateSafeOK3 RefInflate_runA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit Z_adler32.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit Z_dimgA Z_iimgA Z_infl_defsA.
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
Local Notation wz := (Z_to_bv 64).
Notation lv_w := Z_infl_leave.lv_w.
Notation iout_byte := Z_infl_defs2.iout_bytes_nth.

Definition PC_LV_WIN : Z := 0xa15f4.
Definition PC_LV_CALL : Z := 0xa15f8.
Definition PC_LV_BACK : Z := 0xa161c.
Definition PC_LV_TAIL : Z := 0xa167c.
Definition ZA_ADLER32_RA : Z := 0xa1500.
Definition PC_LV_J : Z := 0xa1544.
Definition ZA_UPDATEWINDOW : Z := 0xa2394.

Section States.
Variable RT : rt_sig.

Definition IMEMT (X : ictx) (L' : ilay) (K : Z -> Prop) (w : iw) (m : mem) : Prop :=
  iframeL X (w_r w) m
  /\ isaved X m /\ ifake X m
  /\ stk asegs m (ix_lo X) (ix_spb X)
  /\ IREP haII asegs m L' (w_s w) (w_c w) /\ zsh asegs m (il_S L') 14
  /\ iin m X
  /\ iout m (ix_L X) (ix_rest0 X) (w_c w) (ir_put (w_r w))
  /\ mem_inv asegs m /\ agree_on K (ix_m0 X) m /\ wmono asegs (ix_m0 X) m.

Definition IMEMFA (X : ictx) (L' : ilay) (K : Z -> Prop) (w : iw) (m : mem) : Prop :=
  stk asegs m (ix_lo X) (bv_unsigned (ix_sp X))
  /\ IREP haII asegs m L' (w_s w) (w_c w) /\ zsh asegs m (il_S L') 14
  /\ iin m X /\ iout m (ix_L X) (ix_rest0 X) (w_c w) (ir_put (w_r w))
  /\ mem_inv asegs m /\ agree_on K (ix_m0 X) m /\ wmono asegs (ix_m0 X) m.

Definition ILVA (X : ictx) (w : iw) (Σ : rts RT) (pc : Z) (x11 x12 : word) : machine_state -> Prop :=
  fun ms => exists x22 x5 x6 x13 x14 x15 x16 x17 x19 x31 x28 x7 F fc m,
    ms = MS (mkR (wz (il_As (ix_L X) + 8)) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X)) (wz (ix_Fr X))
                 x11 x12 x13 x14 x15 x16 x17 (wz (il_S (ix_L X))) x19 (wz (ir_out (w_r w) - ir_left (w_r w)))
                 (wz SHB) x22 (wz (ir_ret (w_r w))) (wz (shad (ix_Fr X))) (wz (ix_Fr X))
                 (wz (il_NI (ix_L X) + ir_next (w_r w))) (wz (ir_have (w_r w))) x28 (wz (ir_left (w_r w))) (wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)) x31)
            F (wz pc) fc None m (seg_rom asegs)
    /\ IMEML X w m /\ ART RT Σ m.

Lemma ILVA_intro : forall X w Σ pc x22 x2 x3 x4 x5 x6 x1 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x26 x30 x25 x27 x21 x20 x23 x31 x28 x29 x7 F fc m,
  x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x1 = wz (il_As (ix_L X) + 8) -> x8 = ix_sp X -> x9 = wz (ix_spb X) -> x10 = wz (ix_Fr X) ->
  x18 = wz (il_S (ix_L X)) -> x24 = wz (shad (ix_Fr X)) -> x26 = wz (il_NI (ix_L X) + ir_next (w_r w)) ->
  x30 = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB) -> x25 = wz (ix_Fr X) -> x27 = wz (ir_have (w_r w)) -> x21 = wz SHB -> x20 = wz (ir_out (w_r w) - ir_left (w_r w)) ->
  x23 = wz (ir_ret (w_r w)) -> x29 = wz (ir_left (w_r w)) ->
  IMEML X w m -> ART RT Σ m ->
  ILVA X w Σ pc x11 x12 (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                          F (wz pc) fc None m (seg_rom asegs)).
Proof. intros. subst. unfold ILVA. do 15 eexists. split; [reflexivity| split; assumption]. Qed.

Definition ILVJ (X : ictx) (w : iw) (Σ : rts RT) : machine_state -> Prop :=
  fun ms => exists x22 x5 x6 x11 x12 x13 x14 x15 x16 x17 x19 x31 x28 x7 F (fc : (bv 32)) m,
    ms = MS (mkR (wz (il_As (ix_L X) + 8)) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X)) (wz (ix_Fr X))
                 x11 x12 x13 x14 x15 x16 x17 (wz (il_S (ix_L X))) x19 (wz (ir_out (w_r w) - ir_left (w_r w)))
                 (wz SHB) x22 (wz (ir_ret (w_r w))) (wz (shad (ix_Fr X))) (wz (ix_Fr X))
                 (wz (il_NI (ix_L X) + ir_next (w_r w))) (wz (ir_have (w_r w))) x28 (wz (ir_left (w_r w))) (wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)) x31)
            F (wz PC_LV_J) fc None m (seg_rom asegs)
    /\ IMEML X w m /\ ART RT Σ m.

Lemma ILVJ_intro : forall X w Σ x22 x2 x3 x4 x5 x6 x1 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x26 x30 x25 x27 x21 x20 x23 x31 x28 x29 x7 F fc m,
  x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x1 = wz (il_As (ix_L X) + 8) -> x8 = ix_sp X -> x9 = wz (ix_spb X) -> x10 = wz (ix_Fr X) ->
  x18 = wz (il_S (ix_L X)) -> x24 = wz (shad (ix_Fr X)) -> x26 = wz (il_NI (ix_L X) + ir_next (w_r w)) ->
  x30 = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB) -> x25 = wz (ix_Fr X) -> x27 = wz (ir_have (w_r w)) -> x21 = wz SHB -> x20 = wz (ir_out (w_r w) - ir_left (w_r w)) ->
  x23 = wz (ir_ret (w_r w)) -> x29 = wz (ir_left (w_r w)) ->
  IMEML X w m -> ART RT Σ m ->
  ILVJ X w Σ (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                 F (wz PC_LV_J) fc None m (seg_rom asegs)).
Proof. intros. subst. unfold ILVJ. do 17 eexists. split; [reflexivity| split; assumption]. Qed.

Definition ILTA (X : ictx) (L' : ilay) (K : Z -> Prop) (w : iw) (Σ : rts RT) : machine_state -> Prop :=
  fun ms => exists x22 x5 x6 x1 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x30 x31 x28 x7 F fc m,
    ms = MS (mkR x1 (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X)) (wz (ix_Fr X))
                 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz (ir_out (w_r w) - ir_left (w_r w)))
                 (wz SHB) x22 (wz (ir_ret (w_r w))) (wz (shad (ix_Fr X))) (wz (ix_Fr X)) x26 (wz (ir_have (w_r w))) x28 (wz (ir_left (w_r w))) x30 x31)
            F (wz PC_LV_TAIL) fc None m (seg_rom asegs)
    /\ IMEMT X L' K w m /\ ART RT Σ m.

Lemma ILTA_intro : forall X L' K w Σ x22 x2 x3 x4 x5 x6 x1 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x26 x30 x25 x27 x21 x20 x23 x31 x28 x29 x7 F fc m,
  x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) -> x10 = wz (ix_Fr X) ->
  x24 = wz (shad (ix_Fr X)) -> x25 = wz (ix_Fr X) -> x27 = wz (ir_have (w_r w)) -> x21 = wz SHB -> x20 = wz (ir_out (w_r w) - ir_left (w_r w)) ->
  x23 = wz (ir_ret (w_r w)) -> x29 = wz (ir_left (w_r w)) ->
  IMEMT X L' K w m -> ART RT Σ m ->
  ILTA X L' K w Σ (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz PC_LV_TAIL) fc None m (seg_rom asegs)).
Proof. intros. subst. unfold ILTA. do 21 eexists. split; [reflexivity| split; assumption]. Qed.

Definition IRETT (X : ictx) (L' : ilay) (K : Z -> Prop) (rc : Z) (w : iw) (Σ : rts RT) : machine_state -> Prop :=
  fun ms => exists x22 x5 x6 x1 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x30 x27 x20 x31 x28 x29 x7 F fc m,
    ms = MS (mkR x1 (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X)) (wz (ix_Fr X))
                 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz SHB) x22 (wz rc) (wz (shad (ix_Fr X))) (wz (ix_Fr X)) x26
                 x27 x28 x29 x30 x31)
            F (wz PC_EPILOGUE) fc None m (seg_rom asegs)
    /\ IMEMT X L' K w m /\ ART RT Σ m.

Lemma IRETT_intro : forall X L' K rc w Σ x22 x2 x3 x4 x5 x6 x1 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x26 x30 x25 x27 x21 x20 x23 x31 x28 x29 x7 F fc m,
  x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) -> x10 = wz (ix_Fr X) ->
  x24 = wz (shad (ix_Fr X)) -> x25 = wz (ix_Fr X) -> x21 = wz SHB -> x23 = wz rc ->
  IMEMT X L' K w m -> ART RT Σ m ->
  IRETT X L' K rc w Σ (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (wz PC_EPILOGUE) fc None m (seg_rom asegs)).
Proof. intros. subst. unfold IRETT. do 24 eexists. split; [reflexivity| split; assumption]. Qed.

Lemma IRETT_of_IRET : forall X rc w Σ ms, IRET RT X rc w Σ ms -> IRETT X (ix_L X) (CP X) rc w Σ ms.
Proof.
  intros X rc w Σ ms (x22 & x5 & x6 & x1 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x26 & x30 & x27 & x20 & x31 & x28 & x29 & x7 & F & fc & m & E & HM & HA & _).
  unfold IRETT. do 24 eexists. split; [exact E| split; [exact HM| exact HA]].
Qed.

Definition ILVC (X : ictx) (w : iw) (Σ : rts RT) : machine_state -> Prop :=
  fun ms => exists x5 x6 x22 x13 x14 x15 x16 x17 x31 x28 x7 F (fc : (bv 32)) m,
    ms = MS (mkR (wz PC_LV_BACK) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X)) (wz (il_S (ix_L X)))
                 (wz (il_NO (ix_L X) + ir_put (w_r w))) (wz (ir_out (w_r w) - ir_left (w_r w))) x13 x14 x15 x16 x17 (wz (il_S (ix_L X))) (wz (ir_left (w_r w))) (wz (ir_out (w_r w) - ir_left (w_r w)))
                 (wz SHB) x22 (wz (ir_ret (w_r w))) (wz (shad (ix_Fr X))) (wz (ix_Fr X))
                 (wz (il_NI (ix_L X) + ir_next (w_r w))) (wz (ir_have (w_r w))) x28 (wz (ir_left (w_r w))) (wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)) x31)
            F (wz ZA_UPDATEWINDOW) fc None m (seg_rom asegs)
    /\ IMEML X w m /\ ART RT Σ m.

Lemma ILVC_intro : forall X w Σ x22 x2 x3 x4 x5 x6 x1 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x26 x30 x25 x27 x21 x20 x23 x31 x28 x29 x7 F fc m,
  x1 = wz PC_LV_BACK -> x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) -> x10 = wz (il_S (ix_L X)) ->
  x11 = wz (il_NO (ix_L X) + ir_put (w_r w)) -> x12 = wz (ir_out (w_r w) - ir_left (w_r w)) ->
  x18 = wz (il_S (ix_L X)) -> x19 = wz (ir_left (w_r w)) -> x24 = wz (shad (ix_Fr X)) -> x26 = wz (il_NI (ix_L X) + ir_next (w_r w)) ->
  x30 = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB) -> x25 = wz (ix_Fr X) -> x27 = wz (ir_have (w_r w)) -> x21 = wz SHB -> x20 = wz (ir_out (w_r w) - ir_left (w_r w)) ->
  x23 = wz (ir_ret (w_r w)) -> x29 = wz (ir_left (w_r w)) ->
  IMEML X w m -> ART RT Σ m ->
  ILVC X w Σ (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                 F (wz ZA_UPDATEWINDOW) fc None m (seg_rom asegs)).
Proof. intros. subst. unfold ILVC. do 14 eexists. split; [reflexivity| split; assumption]. Qed.
End States.

Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.slia ::= islia.

Ltac lvW_cases := let lo := fresh "lo" in let hi := fresh "hi" in let Hin := fresh "Hin" in
  intros lo hi Hin; cbn [In] in Hin; repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-|]); [ .. | destruct Hin ].

Ltac lv_close_imeml m c :=
  lazymatch goal with AF : art_facts ?RTv, XO : ix_ok ?X, HS : IΣ ?RTv ?X ?Σ, HA0 : ART ?RTv ?Σ m, MU : munch _ m ?m1, WM : wmono asegs m ?m1 |- IMEML ?X _ ?m1 =>
  let SEPNI := fresh "SEPNI" in let SEPNO := fresh "SEPNO" in
  pose proof (ix_strm_apart RTv AF X Σ m XO HS HA0) as [SEPNI SEPNO];
  try (lazymatch goal with XNi : 0 < il_NI (ix_L X) /\ _ |- _ => idtac | _ => pose proof (xo_ni _ XO) as XNi; pose proof (xo_no _ XO) as XNo end);
  itr_groupsA MU WM;
  apply IMEML_intro; ired;
  [ lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) ?cs |- iframeL _ ?rt _ =>
      lazymatch cs with context [C8 (Z_to_bv 64 (il_NI _ + ir_next ?r0))] =>
        exists (irset_next rt (ir_next r0)); do 7 eexists;
        split; [ired; reflexivity| split; [ired; reflexivity| split; [ired; reflexivity| unfold islots; cbv zeta; ired; exact FRM]]] end end
  | eapply isaved_munch; [eassumption| exact MU| exact WM
      | lvW_cases; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _, XLay : 0 < il_S _ /\ _, XAs : 0 < il_As _ /\ _ |- _ => clear - XSt XLay XAs; lia end
      | lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt; lia end]
  | let XFr := fresh "XFr" in let SRF := fresh "SRF" in let FSS := fresh "FSS" in let FSA := fresh "FSA" in
    pose proof (xo_fr _ XO) as XFr; unfold apart, sh_apart in XFr;
    pose proof (shad_range (ix_Fr X) ltac:(lia)) as SRF; unfold SHB, K_HIGH_SHADOW_hi in SRF;
    pose proof (ix_fr_apart RTv AF X Σ m XO HS HA0) as (FSS & FSA & _ & _);
    eapply ifake_munch; [eassumption| exact MU| exact WM
      | lvW_cases; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt XFr SRF FSS FSA; lia end]
  | eassumption
  | do 5 eexists; unfold izs_call_cells, izs_priv_cells; cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr]; ired;
    lazymatch goal with ZS : rw_cells asegs m1 (il_S (ix_L X)) _ |- _ => close_cells ZS end
  | constructor; ired; [unfold isA, isA_cells; cbn [Z_irep.win_addr ZG_irep.cp_addr]; ired; lazymatch goal with GA : rw_cells asegs m1 (il_As (ix_L X)) _ |- _ => close_cells GA end
                      | assumption| assumption| assumption| assumption| assumption| assumption| assumption]
  | assumption
  | assumption
  | unfold iout; try (rewrite (Z_infl_defs2.iout_bytes_ext _ _ c) by reflexivity); assumption
  | assumption
  | lazymatch goal with CPA : agree_on (CP X) _ m |- _ =>
      apply (CP_agree RTv AF X Σ _ m m1 _ XO HS HA0 CPA MU);
      let lo := fresh "lo" in let hi := fresh "hi" in let x := fresh "x" in let Hin := fresh "Hin" in let R := fresh "R" in
      intros lo hi x Hin R; cbn [In] in Hin;
      repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-|]); [ .. | destruct Hin ];
      lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt R end;
      first [ left; lia | right; unfold ix_W; cbn [outside]; intros (?H1 & ?H2 & ?H3 & _); first [apply H1; lia | apply H2; lia | apply H3; lia] ]
    end
  | assumption ]
  end.

