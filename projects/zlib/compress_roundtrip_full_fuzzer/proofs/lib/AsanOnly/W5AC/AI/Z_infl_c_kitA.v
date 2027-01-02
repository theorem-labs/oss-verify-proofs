(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_c_kitA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (5) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_c_kitA.v, source md5
  , mover md5                                  *)
(* reloc-w5rta 5000d6c31d1f7d68bef0116d608c551b *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_c_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.RefInflateSafeD
  ubsan_halts.Z.RefInflateSafeTY ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_ienv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier):
  winner A/ZG_dkit.v *)
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Ltac with_regs tac :=
  lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
  lazymatch R with
  | TNode
      (TNode (TNode (TNode (TNode (TNode TEmpty (Some ?x7) TEmpty) (Some ?x15) TEmpty) (Some ?x1) (TNode TEmpty (Some ?x25) TEmpty)) (Some ?x3)
                (TNode (TNode TEmpty (Some ?x19) TEmpty) (Some ?x11) (TNode TEmpty (Some ?x23) TEmpty)))
         (Some ?x22) (TNode (TNode (TNode TEmpty (Some ?x17) TEmpty) (Some ?x9) (TNode TEmpty (Some ?x21) TEmpty)) (Some ?x5)
                       (TNode (TNode TEmpty (Some ?x26) TEmpty) (Some ?x13) (TNode TEmpty (Some ?x28) TEmpty))))
      None
      (TNode (TNode (TNode (TNode TEmpty (Some ?x16) TEmpty) (Some ?x8) (TNode TEmpty (Some ?x27) TEmpty)) (Some ?x4)
                    (TNode (TNode TEmpty (Some ?x24) TEmpty) (Some ?x12) (TNode TEmpty (Some ?x31) TEmpty))) (Some ?x2)
         (TNode (TNode (TNode TEmpty (Some ?x18) TEmpty) (Some ?x10) (TNode TEmpty (Some ?x20) TEmpty)) (Some ?x6)
                (TNode (TNode TEmpty (Some ?x30) TEmpty) (Some ?x14) (TNode TEmpty (Some ?x29) TEmpty))))
    => tac x22 x2 x3 x4 x5 x6 x1 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x26 x30 x25 x27 x21 x20 x23 x31 x28 x29 x7
  | mkR ?x22 ?x2 ?x3 ?x4 ?x5 ?x6 ?x1 ?x8 ?x9 ?x10 ?x11 ?x12 ?x13 ?x14 ?x15 ?x16 ?x17 ?x18 ?x19 ?x24 ?x26 ?x30 ?x25 ?x27 ?x21 ?x20 ?x23 ?x31 ?x28 ?x29 ?x7
    => tac x22 x2 x3 x4 x5 x6 x1 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x26 x30 x25 x27 x21 x20 x23 x31 x28 x29 x7
  end end.

Section KIT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma ix_zsh_apart : forall X Σ (m : mem), ix_ok X -> IΣ RT X Σ -> ART RT Σ m ->
  (shad (il_S (ix_L X)) + 14 <= il_NI (ix_L X) \/ il_NI (ix_L X) + arr_len (ix_input X) <= shad (il_S (ix_L X)))
  /\ (shad (il_S (ix_L X)) + 14 <= il_NO (ix_L X) \/ il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X)) <= shad (il_S (ix_L X))).
Proof using AF.
  intros X Σ m XO (LV & FRS & SP0) HA. destruct (xo_sf _ XO) as (INf & F1 & F2). pose proof (xo_lay _ XO) as (S0 & S8 & _).
  assert (INf' : In (ix_sf X, ix_sk X) (rt_frames RT Σ)) by (rewrite FRS; right; exact INf).
  pose proof (proj1 (af_fshadow_apart RT AF Σ m _ _ HA INf')) as FS. rewrite LV in FS.
  pose proof (shad_mono (ix_sf X) (il_S (ix_L X)) F1) as M1.
  pose proof (shad_mono (il_S (ix_L X) + 112) (ix_sf X + fs_size (ix_sk X)) ltac:(lia)) as M2.
  rewrite (shad_add (il_S (ix_L X)) 112) in M2 by lia. change (112 / 8) with 14 in M2.
  destruct (xo_nich _ XO) as (p & k & INp & P1 & P2 & _). destruct (xo_noch _ XO) as (q & l & INq & Q1 & Q2 & _).
  pose proof (FS p k INp).
  assert (SHN : 0 <= shad (il_S (ix_L X))) by (unfold shad, SHB; Z.div_mod_to_equations; lia).   (* [NULL] *)
  (* n = 0: the room in a caller's frame slot is apart from the stream frame's shadow by af_fshadow_apart's frame half *)
  destruct INq as [INq | ((f & kf & INqf & G1 & G2) & _ & _)].
  - pose proof (FS q l INq). split; lia.
  - assert (INqf' : In (f, kf) (rt_frames RT Σ)) by (rewrite FRS; right; exact INqf).
    pose proof (proj2 (af_fshadow_apart RT AF Σ m _ _ HA INf') f kf INqf'). pose proof (fs_size_nonneg kf). split; lia.
Qed.

Definition ix_WfT (X : ictx) : list ivl := (il_As (ix_L X) + 7160, il_As (ix_L X) + 7176) :: ix_WfS X.
Lemma wclient_WfT : forall X Σ, ix_ok X -> IΣ RT X Σ -> wclient (ix_WfT X) (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X).
Proof.
  intros X Σ XO HS. pose proof HS as (LV & FRS & SP0). pose proof (xo_state _ XO) as XAs. unfold ix_WfT.
  apply wclient_cons; [| exact (wclient_WfS RT X Σ XO HS)].
  intros x Hx. right; right; left. exists (il_As (ix_L X)), ZI_SIZE. rewrite LV. split; [exact (proj2 (proj2 (proj2 XAs)))| lia].
Qed.

Lemma ix_win_live : forall X Σ, ix_ok X -> IΣ RT X Σ -> ix_hasw X = true -> In (il_Aw (ix_L X), 2 ^ ix_wb X) (rt_live RT Σ).   (* [N4a] was ZI_WIN *)
Proof. intros X Σ XO (LV & _ & _) HW. rewrite LV. exact (proj1 (proj2 (proj2 (proj2 (xo_win _ XO HW))))). Qed.
End KIT.

Lemma xo_stack' : forall X, ix_ok X ->
  ix_lo X + 0x10100 <= ix_spb X /\ 0x7fff7f800000 <= ix_lo X /\ bv_unsigned (ix_sp X) + 16 <= 2^47 /\ bv_unsigned (ix_sp X) mod 16 = 0
  /\ ix_spb X + 640 <= bv_unsigned (ix_sp X) <= ix_spb X + 656 /\ ix_spb X mod 32 = 0 /\ bv_unsigned (ix_sp X) <= ix_sp0 X /\ ix_sp0 X - STACK_WIN <= ix_lo X.
Proof. intros X XO. pose proof (xo_stack _ XO). lia. Qed.
Lemma xo_lay' : forall X, ix_ok X -> 0 < il_S (ix_L X) /\ il_S (ix_L X) mod 8 = 0 /\ il_S (ix_L X) + 112 <= ix_lo X /\ 0x5fc000 <= il_S (ix_L X).
Proof. intros X XO. pose proof (xo_lay _ XO). tauto. Qed.
Lemma xo_laysep : forall X, ix_ok X ->
  (il_S (ix_L X) + 112 <= il_As (ix_L X) \/ il_As (ix_L X) + ZI_SIZE <= il_S (ix_L X))
  /\ (il_As (ix_L X) + ZI_SIZE <= shad (il_S (ix_L X)) \/ shad (il_S (ix_L X)) + 14 <= il_As (ix_L X))
  /\ (il_S (ix_L X) + 112 <= shad (il_S (ix_L X)) \/ shad (il_S (ix_L X)) + 14 <= il_S (ix_L X)).
Proof. intros X XO. pose proof (xo_lay _ XO) as H. unfold apart, sh_apart in H. change (112 / 8) with 14 in H. tauto. Qed.

Ltac ix_openk XO :=
  let a := fresh "XSt" in let b := fresh "XAs" in let c := fresh "XNi" in let d := fresh "XNo" in let e := fresh "XLay" in
  pose proof (xo_stack' _ XO) as a; pose proof (xo_state _ XO) as b; pose proof (xo_ni _ XO) as c; pose proof (xo_no _ XO) as d;
  pose proof (xo_lay' _ XO) as e.
Ltac ix_sepS XO := let H := fresh "XSEP" in pose proof (xo_laysep _ XO) as H.

Ltac maW_cases :=
  let lo := fresh "lo" in let hi := fresh "hi" in let Hin := fresh "Hin" in
  intros lo hi Hin; cbn [In] in Hin; repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-|]); [ .. | destruct Hin ].
Ltac maW_cases3 x R :=
  let lo := fresh "lo" in let hi := fresh "hi" in let Hin := fresh "Hin" in
  intros lo hi x Hin R; cbn [In] in Hin; repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-|]); [ .. | destruct Hin ].

Ltac ma_close_common RT AF X Σ m m1 MU WM XO HS HA intro_lemma frame_tac :=
  let SEPNI := fresh "SEPNI" in let SEPNO := fresh "SEPNO" in let XSEP := fresh "XSEP" in
  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO];
  pose proof (xo_laysep _ XO) as XSEP;
  itr_groupsA MU WM;
  apply intro_lemma; ired;
  [ frame_tac
  | eapply isaved_munch; [eassumption| exact MU| exact WM
      | maW_cases; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _, XLay : 0 < il_S _ /\ _, XAs : 0 < il_As _ /\ _, XNo : 0 < il_NO _ /\ _ |- _ => clear - XSt XLay XAs XNo; lia end
      | lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt; lia end]
  | let XFr := fresh "XFr" in let SRF := fresh "SRF" in let FSS := fresh "FSS" in let FSA := fresh "FSA" in let FSL := fresh "FSL" in let FRL := fresh "FRL" in
    let q := fresh "q" in let l := fresh "l" in let INq := fresh "INq" in let Q1 := fresh "Q" in let Q2 := fresh "Q" in let H1 := fresh "FS" in let H2 := fresh "FS" in
    pose proof (xo_fr _ XO) as XFr; unfold apart, sh_apart in XFr;
    pose proof (shad_range (ix_Fr X)
      ltac:(let h := fresh in pose proof (xo_stack _ XO) as h; clear - XFr h; lia)) as SRF;
    unfold SHB, K_HIGH_SHADOW_hi in SRF;
    pose proof (ix_fr_apart RT AF X Σ m XO HS HA) as (FSS & FSA & FSL & FRL);
    destruct (xo_noch _ XO) as (q & l & INq & Q1 & Q2 & _); destruct (ix_fr_apart_out RT AF X Σ m XO HS HA q l INq) as [H1 H2];
    eapply ifake_munch; [eassumption| exact MU| exact WM|];
    maW_cases; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _, XLay : 0 < il_S _ /\ _, XAs : 0 < il_As _ /\ _, XNo : 0 < il_NO _ /\ _ |- _ =>
      clear - XSt XLay XAs XNo XFr SRF FSS FSA Q1 Q2 H1 H2; lia end
  | eassumption
  | first [ lazymatch goal with ZS : rw_cells asegs m1 (il_S (ix_L X)) _ |- _ =>
              do 5 eexists; unfold izs_call_cells, izs_priv_cells;
              cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr ii_errmsg ii_imsgs nth Z.to_nat Pos.to_nat Z.ltb Z.sub]; ired; close_cells ZS end
          | lazymatch goal with ZS : izs _ asegs m1 (ix_L X) _ |- _ =>
              revert ZS; unfold izs, izs_call_cells, izs_priv_cells; ired; let Z' := fresh "ZS" in intros Z'; exact Z' end ]
  | constructor; ired; [ unfold isA, isA_cells; cbn [Z_irep.win_addr ZG_irep.cp_addr]; ired;
                        try (lazymatch goal with EWB : is_window_blk _ = Some _ |- _ => rewrite EWB; cbn [Z_irep.win_addr] end);
                        lazymatch goal with GA : rw_cells asegs m1 (il_As (ix_L X)) _ |- _ => close_cells GA end; try apply Z_infl_c_pure.le4_swrap32
                      | first [ assumption | lazymatch goal with GT : rw_cells asegs m1 (il_As (ix_L X) + 7160) _ |- _ => eexists; unfold isT_cells; ired; close_cells GT end ]
                      | assumption| assumption| assumption
                      | first [ assumption | unfold iwin; ired; lazymatch goal with EWB : is_window_blk _ = _ |- _ => rewrite EWB; assumption end ]
                      | assumption
                      | first [ assumption | unfold ilay_okA in *; ired; lazymatch goal with EWB : is_window_blk _ = _ |- _ => rewrite EWB; assumption end ] ]
  | assumption
  | assumption
  | unfold iout in *; first [ assumption | erewrite Z_infl_defs2.iout_bytes_ext; [eassumption| reflexivity] ]
  | assumption
  | lazymatch goal with CPA : agree_on (CP X) _ m |- _ =>
      apply (CP_agree RT AF X Σ (ix_m0 X) m m1 _ XO HS HA CPA MU);
      let x := fresh "x" in let R := fresh "R" in
      maW_cases3 x R;
      first [ left; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt R; lia end
            | right; unfold ix_W; cbn [outside]; let O1 := fresh "O" in let O2 := fresh "O" in let O3 := fresh "O" in
              intros (O1 & O2 & O3 & _); first [apply O1; clear - R; lia| apply O2; clear - R; lia| apply O3; clear - R; lia] ] end
  | assumption ].

Ltac ma_close_imem RT AF m c :=
  lazymatch goal with |- IMEM ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEM_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) _ |- _ => do 4 eexists; unfold iframe_cells, islots; cbv zeta; ired; close_cells FRM end)
  end end.

Definition iframeK (X : ictx) (r : iregs) (m : mem) : Prop :=
  exists r0 j0 j112 j512 j520, (ir_in r0 = ir_in r /\ ir_out r0 = ir_out r /\ ir_put r0 = ir_put r /\ ir_ret r0 = ir_ret r)
    /\ rw_cells asegs m (ix_spb X) (iframe_cells X r0 (wz (ir_ret r0)) j0 j112 j512 j520).
Definition IMEMK {ALLOC : allocator} := IMEMg iframeK.
Definition IMEMK_intro {ALLOC : allocator} := IMEMg_intro iframeK.

Lemma IMEMK_of_IMEM {ALLOC : allocator} : forall X w m, IMEM X w m -> IMEMK X w m.
Proof.
  intros X w m (HF & HR). split; [| exact HR]. destruct HF as (j0 & j112 & j512 & j520 & HF).
  exists (w_r w), j0, j112, j512, j520. split; [repeat split; reflexivity| exact HF].
Qed.

Lemma IMEML_of_IMEMK {ALLOC : allocator} : forall X s c r r' m, IMEMK X (mkW s c r) m ->
  ir_in r' = ir_in r -> ir_out r' = ir_out r -> ir_put r' = ir_put r -> IMEML X (mkW s c r') m.
Proof.
  intros X s c r r' m (HF & HR) E22 E2 E4. unfold IMEMK, IMEML, IMEMg in *. cbn [w_s w_c w_r] in *. split; [| rewrite E4; exact HR].
  destruct HF as (r0 & j0 & j112 & j512 & j520 & (F1 & F2 & F3 & F4) & HF).
  exists r0, (wz (ir_ret r0)), (wz (Z.shiftr (il_As (ix_L X) + 108) 3)), (wz (Z.shiftr (il_As (ix_L X) + 56) 3)), j0, j112, j512, j520.   (* [A14] v488 / v504 *)
  rewrite E22, E2, E4. split; [exact F1| split; [exact F2| split; [exact F3| exact HF]]].
Qed.

Lemma IMEMK_regs {ALLOC : allocator} : forall X s c r r' m, IMEMK X (mkW s c r) m ->
  ir_in r' = ir_in r -> ir_out r' = ir_out r -> ir_ret r' = ir_ret r -> ir_put r' = ir_put r -> IMEMK X (mkW s c r') m.
Proof.
  intros X s c r r' m (HF & HR) E22 E2 E3 E4. unfold IMEMK, IMEMg in *. cbn [w_s w_c w_r] in *. split; [| rewrite E4; exact HR].
  destruct HF as (r0 & j0 & j112 & j512 & j520 & (F1 & F2 & F3 & F4) & HF). exists r0, j0, j112, j512, j520.
  rewrite E22, E2, E3, E4. split; [repeat split; assumption| exact HF].
Qed.

Section K.
Context {ALLOC : allocator}.
Variable RT : rt_sig.

Definition ILOOPk (X : ictx) (w : iw) (Σ : rts RT) (pc : Z) (q : iscrh) : machine_state -> Prop :=
  fun ms => exists m,
    ms = MS (mkR (h1 q) (wz (ix_spb X)) (ix_gp X) (ix_tp X) (h5 q) (h6 q) (h7 q) (ix_sp X) (wz (ix_spb X)) (h10 q)
                 (h11 q) (h12 q) (h13 q) (h14 q) (h15 q) (h16 q) (h17 q) (wz (il_S (ix_L X))) (h19 q) (h20 q)
                 (wz SHB) (h22 q) (h23 q) (wz (shad (ix_Fr X))) (wz (ix_Fr X)) (h26 q) (h27 q) (h28 q) (h29 q) (h30 q) (h31 q))
            (hF q) (wz pc) (hfc q) None m (seg_rom asegs)
    /\ IMEMK X w m /\ ART RT Σ m.

Lemma ILOOPk_intro : forall X w Σ pc x22 x2 x3 x4 x5 x6 x1 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x26 x30 x25 x27 x21 x20 x23 x31 x28 x29 x7 F (fc : fcsr0) m,
  x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) ->
  x18 = wz (il_S (ix_L X)) -> x24 = wz (shad (ix_Fr X)) -> x25 = wz (ix_Fr X) -> x21 = wz SHB ->
  IMEMK X w m -> ART RT Σ m ->
  ILOOPk X w Σ pc (mkSH x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc)
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz pc) fc None m (seg_rom asegs)).
Proof. intros. subst. unfold ILOOPk. eexists. split; [reflexivity| split; assumption]. Qed.

Lemma ILOOPk_of_ILOOPh : forall X w Σ pc q ms, ILOOPh RT X w Σ pc q ms -> ILOOPk X w Σ pc q ms.
Proof. intros X w Σ pc q ms (m & E & HM & HA). exists m. split; [exact E| split; [exact (IMEMK_of_IMEM _ _ _ HM)| exact HA]]. Qed.

Lemma ILOOPk_of_ILOOP : forall X w Σ pc x11 x12 x23 x26 ms, ILOOP RT X w Σ pc x11 x12 x23 x26 ms ->   (* [A14] x1 dropped *)
  exists q, ILOOPk X w Σ pc q ms /\ h11 q = x11 /\ h12 q = x12 /\ h23 q = x23 /\ h26 q = x26 /\ hhome X (w_r w) q.
Proof.
  intros X w Σ pc x11 x12 x23 x26 ms HL. destruct (ILOOPh_of_ILOOP RT X w Σ pc x11 x12 x23 x26 ms HL) as (q & H & E).
  exists q. split; [exact (ILOOPk_of_ILOOPh _ _ _ _ _ _ H)| exact E].
Qed.

Lemma ILOOPk_regs : forall X s c r r' Σ pc q ms, ILOOPk X (mkW s c r) Σ pc q ms ->
  ir_in r' = ir_in r -> ir_out r' = ir_out r -> ir_ret r' = ir_ret r -> ir_put r' = ir_put r -> ILOOPk X (mkW s c r') Σ pc q ms.
Proof.
  intros X s c r r' Σ pc q ms (m & E & HM & HA) E22 E2 E3 E4. exists m. split; [exact E|]. split; [| exact HA].
  eapply IMEMK_regs; [exact HM| assumption..].
Qed.

Definition NBJk (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (n : Z) (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, NEEDBITS n (mkW s c r) = ARun tt (mkW s c r1)
                  /\ ((r1 = r /\ n <= ir_bits r) \/ (r1 = pullr c r /\ 0 < ir_have r /\ ir_bits r < n <= ir_bits r + 8))
                  /\ ILOOPk X (mkW s c r1) Σ pcj q ms' /\ Q r1 q)
    \/ (exists r1, NEEDBITS n (mkW s c r) = ALeave (mkW s c r1) /\ (r1 = r \/ r1 = pullr c r) /\ ILEAVE RT X (mkW s c r1) Σ ms').
End K.

Ltac iarm_openk HL :=
  let m := fresh "m" in let r0 := fresh "r0" in
  let j0 := fresh "j0" in let j8 := fresh "j8" in let j16 := fresh "j16" in let j240 := fresh "j240" in let j512 := fresh "j512" in let j520 := fresh "j520" in
  let F1 := fresh "Fin" in let F2 := fresh "Fout" in let F3 := fresh "Fput" in let F4 := fresh "Fret" in
  let FRM := fresh "FRM" in let SAV := fresh "SAV" in let FAK := fresh "FAK" in let STK := fresh "STK" in let ZS := fresh "ZS" in let ST := fresh "ST" in
  let ZSH := fresh "ZSH" in let IN := fresh "IN" in let OUT := fresh "OUT" in let MI := fresh "MI" in let CPA := fresh "CPA" in let WM0 := fresh "WM0" in let HA := fresh "HA" in
  destruct HL as (m & -> & ((r0 & j0 & j112 & j512 & j520 & (F1 & F2 & F3 & F4) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0) & HA);
  unfold iframe_cells, islots in FRM; cbv zeta in FRM; rewrite F1, F2, F3, F4 in FRM; clear F1 F2 F3 F4;
  unfold iout in OUT; cbn [w_s w_c w_r] in *.

Ltac ma_close_imemk RT AF m c :=
  lazymatch goal with |- IMEMK ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEMK_intro
    ltac:(idtac; lazymatch goal with |- iframeK _ ?r' _ => lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) ?cs |- _ =>
          lazymatch cs with context [il_NI _ + ir_next ?rr] =>
          exists (irset_next r' (ir_next rr)); do 4 eexists; split; [ired; repeat split; reflexivity | unfold iframe_cells, islots; cbv zeta; ired; close_cells FRM] end end end)
  end end.
