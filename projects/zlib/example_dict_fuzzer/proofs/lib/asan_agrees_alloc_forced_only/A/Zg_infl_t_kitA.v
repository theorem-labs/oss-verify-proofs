(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_small_fuzzer/proofs/lib/asan_halts_any_exit/A/Zg_infl_t_kitA.v, with its module paths changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr Frame.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Zg_infl_defs.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate Inftrees ItableModel RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateA_LEN1.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs RT_iface D_defs D_kit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit ZA_env ZA_ienv ZA_itab_kit Z_dimgA Z_iimgA Z_infl_ifaceA Z_infl_defsA Z_infl_c_kitA Z_infl_t_kitA Zg_infl_defsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition iframeKJ (X : ictx) (r : iregs) (m : mem) : Prop :=
  exists r0 v488 v504 j0 j112 j512 j520, (ir_in r0 = ir_in r /\ ir_out r0 = ir_out r /\ ir_put r0 = ir_put r /\ ir_ret r0 = ir_ret r)
    /\ rw_cells asegs m (ix_spb X) (islots (ix_L X) (ix_flush X) (ix_Fr X) r0 (wz (ir_ret r0)) v488 v504 j0 j112 j512 j520).
Definition IMEMKJ := IMEMg iframeKJ.

Section KJ.
Variable RT : rt_sig.
Definition ILOOPkJ (X : ictx) (w : iw) (Σ : rts RT) (pc : Z) (q : iscrh) : machine_state -> Prop :=
  fun ms => exists m,
    ms = MS (mkR (h1 q) (wz (ix_spb X)) (ix_gp X) (ix_tp X) (h5 q) (h6 q) (h7 q) (ix_sp X) (wz (ix_spb X)) (h10 q)
                 (h11 q) (h12 q) (h13 q) (h14 q) (h15 q) (h16 q) (h17 q) (wz (il_S (ix_L X))) (h19 q) (h20 q)
                 (wz SHB) (h22 q) (h23 q) (wz (shad (ix_Fr X))) (wz (ix_Fr X)) (h26 q) (h27 q) (h28 q) (h29 q) (h30 q) (h31 q))
            (hF q) (wz pc) (hfc q) None m (seg_rom asegs)
    /\ IMEMKJ X w m /\ ART RT Σ m.
End KJ.

Definition iframeK504 (X : ictx) (r : iregs) (m : mem) : Prop :=
  exists r0 v504 j0 j112 j512 j520, (ir_in r0 = ir_in r /\ ir_out r0 = ir_out r /\ ir_put r0 = ir_put r /\ ir_ret r0 = ir_ret r)
    /\ rw_cells asegs m (ix_spb X) (islots (ix_L X) (ix_flush X) (ix_Fr X) r0 (wz (ir_ret r0)) (wz (Z.shiftr (il_As (ix_L X) + 108) 3)) v504 j0 j112 j512 j520).
Definition IMEMK504 := IMEMg iframeK504.
Definition IMEMK504_intro := IMEMg_intro iframeK504.

Lemma IMEMK504_of_IMEMK : forall X w m, IMEMK X w m -> IMEMK504 X w m.
Proof.
  intros X w m (HF & HR). split; [| exact HR].
  destruct HF as (r0 & j0 & j112 & j512 & j520 & E & HF).
  exists r0, (wz (Z.shiftr (il_As (ix_L X) + 56) 3)), j0, j112, j512, j520. split; [exact E| exact HF].
Qed.
Lemma IMEMKJ_of_IMEMK504 : forall X w m, IMEMK504 X w m -> IMEMKJ X w m.
Proof.
  intros X w m (HF & HR). split; [| exact HR].
  destruct HF as (r0 & v504 & j0 & j112 & j512 & j520 & E & HF).
  exists r0, (wz (Z.shiftr (il_As (ix_L X) + 108) 3)), v504, j0, j112, j512, j520. split; [exact E| exact HF].
Qed.

Section TKG.
Variable RT : rt_sig.

Definition core_stmtG (M PC : Z) (arm : iw -> ares unit) : Prop := forall X w Σ q ms,
  ILOOPk RT X w Σ PC q ms -> hhome X (w_r w) q -> h26 q = wz (il_NI (ix_L X) + ir_next (w_r w)) ->
  ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = M ->
  evt asegs (fun ms' => IPOST RT X Σ (arm w) ms' /\ PATG X (wof (arm w))) ms.

Definition core_cpsG (flush M PC : Z) (arm : iw -> ares unit) (cost : Z) : Prop := forall X w Σ PMc q ms,
  fdfs_only PMc -> mat_stable PMc -> ix_flush X = flush ->
  ILOOPk RT X w Σ PC q ms -> hhome X (w_r w) q -> h26 q = wz (il_NI (ix_L X) + ir_next (w_r w)) ->
  ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = M -> cost <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' cost /\ ASTA RT Σ' PMc (fun ms' => IPOST RT X Σ' (arm w) ms' /\ PATG X (wof (arm w))) cf).

Definition core_cpsJG (flush M PC : Z) (arm : iw -> ares unit) (cost : Z) : Prop := forall X w Σ PMc q ms,
  fdfs_only PMc -> mat_stable PMc -> ix_flush X = flush ->
  ILOOPk RT X w Σ PC q ms -> hhome X (w_r w) q -> h26 q = wz (il_NI (ix_L X) + ir_next (w_r w)) ->
  ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = M -> cost <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' cost /\ ASTA RT Σ' PMc (fun ms' => IPOSTJ RT X Σ' (arm w) ms' /\ PATG X (wof (arm w))) cf).

Definition lenlens_coreG (flush : Z) : Prop := core_cpsJG flush LENLENS PC_LENLENS (arm_LENLENS ivar_ref flush) 3.

Definition codelens_coreG (flush : Z) : Prop := forall X w Σ PMc q ms,
  fdfs_only PMc -> mat_stable PMc -> ix_flush X = flush ->
  ILOOPk RT X w Σ PC_CODELENS q ms -> CLE X (w_r w) q ->
  ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = CODELENS -> 2 <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' 2 /\ ASTA RT Σ' PMc (fun ms' => IPOSTJ RT X Σ' (arm_CODELENS ivar_ref flush w) ms' /\ PATG X (wof (arm_CODELENS ivar_ref flush w))) cf).

Definition len__coreG : Prop := core_stmtG LEN_ PC_LEN_ (arm_LEN_ ivar_ref).

Definition ILOOPk504 (X : ictx) (w : iw) (Σ : rts RT) (pc : Z) (q : iscrh) : machine_state -> Prop :=
  fun ms => exists m,
    ms = MS (mkR (h1 q) (wz (ix_spb X)) (ix_gp X) (ix_tp X) (h5 q) (h6 q) (h7 q) (ix_sp X) (wz (ix_spb X)) (h10 q)
                 (h11 q) (h12 q) (h13 q) (h14 q) (h15 q) (h16 q) (h17 q) (wz (il_S (ix_L X))) (h19 q) (h20 q)
                 (wz SHB) (h22 q) (h23 q) (wz (shad (ix_Fr X))) (wz (ix_Fr X)) (h26 q) (h27 q) (h28 q) (h29 q) (h30 q) (h31 q))
            (hF q) (wz pc) (hfc q) None m (seg_rom asegs)
    /\ IMEMK504 X w m /\ ART RT Σ m.

Lemma ILOOPk504_intro : forall X w Σ pc x22 x2 x3 x4 x5 x6 x1 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x26 x30 x25 x27 x21 x20 x23 x31 x28 x29 x7 F (fc : (bv 32)) m,
  x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) ->
  x18 = wz (il_S (ix_L X)) -> x24 = wz (shad (ix_Fr X)) -> x25 = wz (ix_Fr X) -> x21 = wz SHB ->
  IMEMK504 X w m -> ART RT Σ m ->
  ILOOPk504 X w Σ pc (mkSH x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc)
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz pc) fc None m (seg_rom asegs)).
Proof. intros. subst. unfold ILOOPk504. eexists. split; [reflexivity| split; assumption]. Qed.

Lemma ILOOPk504_of_ILOOPk : forall X w Σ pc q ms, ILOOPk RT X w Σ pc q ms -> ILOOPk504 X w Σ pc q ms.
Proof. intros X w Σ pc q ms (m & E & HM & HA). exists m. split; [exact E|]. split; [exact (IMEMK504_of_IMEMK X w m HM)| exact HA]. Qed.

Lemma ILOOPkJ_of_ILOOPk504 : forall X w Σ pc q ms, ILOOPk504 X w Σ pc q ms -> ILOOPkJ RT X w Σ pc q ms.
Proof. intros X w Σ pc q ms (m & E & HM & HA). exists m. split; [exact E|]. split; [exact (IMEMKJ_of_IMEMK504 X w m HM)| exact HA]. Qed.

Definition hhomeKJ (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  h1 q = wz (il_As (ix_L X) + 8) /\ h10 q = wz (ix_Fr X) /\ h30 q = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)
  /\ h31 q = wz (il_As (ix_L X) + 108) /\ h28 q = wz (il_As (ix_L X) + 28)
  /\ h19 q = wz (ir_bits r) /\ h27 q = wz (ir_have r) /\ h20 q = wz (ir_hold r) /\ h29 q = wz (ir_left r).

Lemma hhomeKJ_of_hhome : forall X r q, hhome X r q -> hhomeKJ X r q.
Proof. intros X r q (E1 & E10 & E30 & E31 & E28 & _ & E19 & E27 & E20 & E29). repeat split; assumption. Qed.

Definition len__coreK504 : Prop := forall X w Σ q ms,
  ILOOPk504 X w Σ PC_LEN_ q ms -> hhomeKJ X (w_r w) q -> h26 q = wz (il_NI (ix_L X) + ir_next (w_r w)) ->
  ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = LEN_ ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (arm_LEN_ ivar_ref w) ms' /\ PATG X (wof (arm_LEN_ ivar_ref w))) ms.

Definition len_coreG : Prop := core_stmtG LEN PC_LEN (arm_LEN ivar_ref).
Definition dist_coreG : Prop := core_stmtG DIST PC_DIST (arm_DIST ivar_ref).
Definition match_coreG : Prop := core_stmtG MATCH PC_MATCH (arm_MATCH ivar_ref).

Definition len_fastG : Prop := forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LEN q ms -> hhome X r q -> h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> WINV (mkW s c r) -> ATY s -> PATG X (mkW s c r) -> is_mode s = LEN ->
  6 <= ir_have r -> 258 <= ir_left r ->
  ir_bits r < 8 ->
  evt asegs (fun ms' => IPOST RT X Σ (lf_res s c r) ms' /\ PATG X (wof (lf_res s c r))) ms.

End TKG.
