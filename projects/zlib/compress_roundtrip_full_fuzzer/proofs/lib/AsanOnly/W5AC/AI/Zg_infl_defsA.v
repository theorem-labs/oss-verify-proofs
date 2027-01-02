(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_defsA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (5) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_defsA.v, source md5
  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.RefInflateSafeD
  ubsan_halts.Z.RefInflateSafeTY ubsan_halts.Z.RefInflateArmLib ubsan_halts.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_ienv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Notation PATG X w := (Zg_infl_defs.PATG (ixP X) w).

Lemma PATG_bufsA : forall X s c r, PATG X (mkW s c r) ->
  ic_input c = ix_input X /\ arr_len (ix_input X) < 2^31
  /\ arr_len (ic_outbuf c) = Z.of_nat (length (ix_rest0 X)) /\ Z.of_nat (length (ix_rest0 X)) < 2^31.
Proof.
  intros X s c r (_ & _ & _ & _ & _ & _ & P7 & P8 & P9 & P10 & _).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0] in *. repeat split; assumption.
Qed.

Section StatesG.
Context {ALLOC : allocator}.
Variable RT : rt_sig.

Definition arm_stmtg (flush M PC : Z) (arm : AM unit) : Prop := forall X w Σ x11 x12 ms,
  ix_flush X = flush -> arm_entry RT X w Σ PC x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = M ->
  evt asegs (fun ms' => IPOST RT X Σ (arm w) ms' /\ PATG X (wof (arm w))) ms.

Definition arm_cpsg (flush M PC : Z) (arm : AM unit) (cost : Z) : Prop := forall X w Σ PMc x11 x12 ms,
  vmgrow_stable PMc -> mat_stable PMc ->
  ix_flush X = flush -> arm_entry RT X w Σ PC x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = M ->
  cost <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' cost /\ ASTA RT Σ' PMc (fun ms' => IPOST RT X Σ' (arm w) ms' /\ PATG X (wof (arm w))) cf).

Definition arm_cpsJg (flush M PC : Z) (arm : AM unit) (cost : Z) : Prop := forall X w Σ PMc x11 x12 ms,
  vmgrow_stable PMc -> mat_stable PMc ->
  ix_flush X = flush -> arm_entry RT X w Σ PC x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = M ->
  cost <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' cost /\ ASTA RT Σ' PMc (fun ms' => IPOSTJ RT X Σ' (arm w) ms' /\ PATG X (wof (arm w))) cf).

Hypothesis AF : art_facts RT.

Lemma arm_cpsg_of_stmtg : forall flush M PC arm, arm_stmtg flush M PC arm -> arm_cpsg flush M PC arm 0.
Proof.
  intros flush M PC arm H X w Σ PMc x11 x12 ms FDO MST EF HL XO HS HW HT HP HM _ T cf Hcf Hk.
  pose proof (H X w Σ x11 x12 ms EF HL XO HS HW HT HP HM) as W.
  apply (cps_realizes asegs _ _ T cf (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : ms = ms0) => eq_ind _ (evt asegs _) W ms0 E)) Hcf).
  intros cf' H'. apply Hk. exists Σ. split; [| exact H']. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia| exact (fun _ h => h)].
Qed.

Lemma arm_cpsJg_of_cpsg : forall flush M PC arm cost, arm_cpsg flush M PC arm cost -> arm_cpsJg flush M PC arm cost.
Proof.
  intros flush M PC arm cost H X w Σ PMc x11 x12 ms FDO MST EF HL XO HS HW HT HP HM HC T cf Hcf Hk.
  apply (H X w Σ PMc x11 x12 ms FDO MST EF HL XO HS HW HT HP HM HC T cf Hcf).
  intros cf' (Σ' & ZS & HA'). apply Hk. exists Σ'. split; [exact ZS|].
  eapply ASTA_conseq; [exact HA'|]. intros ms' HH. destruct HH as [H1 H2]. split; [exact (IPOSTJ_of_IPOST _ _ _ _ _ _ H1)| exact H2].
Qed.

Definition NBGk (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (RES : ares unit) (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, RES = ARun tt (mkW s c r1) /\ ILOOPk RT X (mkW s c r1) Σ pcj q ms' /\ Q r1 q)
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ ILEAVE RT X (mkW s c r1) Σ ms').

Definition NBGh (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (RES : ares unit) (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, RES = ARun tt (mkW s c r1) /\ ILOOPh RT X (mkW s c r1) Σ pcj q ms' /\ Q r1 q)
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ ILEAVE RT X (mkW s c r1) Σ ms').

Definition NBGq (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r0 : iregs) (RES : ares unit) (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, RES = ARun tt (mkW s c r1) /\ ILOOPh RT X (mkW s c r0) Σ pcj q ms' /\ Q r1 q)
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ ILEAVE RT X (mkW s c r1) Σ ms').

Definition iframeF (X : ictx) (r : iregs) (m : mem) : Prop :=
  exists r0 j0 j112 j512 j520, (ir_in r0 = ir_in r /\ ir_out r0 = ir_out r /\ ir_ret r0 = ir_ret r)
    /\ rw_cells asegs m (ix_spb X) (iframe_cells X r0 (wz (ir_ret r0)) j0 j112 j512 j520).
Definition IMEMF := IMEMg iframeF.
Definition IMEMF_intro := IMEMg_intro iframeF.

End StatesG.

Lemma PATG_pulledA : forall X s c r r1, PATG X (mkW s c r) -> pulled r r1 -> PATG X (mkW s c r1).
Proof. intros X s c r r1 HP HQ. exact (Zg_infl_defs.PATG_pulled (ixP X) s c r r1 HP HQ). Qed.

Lemma IMEML_pulled0 {ALLOC : allocator} : forall X s c r0 r1 m, IMEM X (mkW s c r0) m -> pulled r0 r1 -> IMEML X (mkW s
  c r1) m.
Proof.
  intros X s c r0 r1 m HM HQ. destruct (Zg_infl_defs.pulled_eqs _ _ HQ) as (E22 & E2 & E3 & E4 & E5).
  eapply IMEML_of_IMEM; [exact HM| assumption..].
Qed.

Lemma nbG_r1_factsJ : forall c r r1 n, REGS c r -> arr_len (ic_input c) < 2^31 -> n <= 32 ->
  ((r1 = r /\ n <= ir_bits r) \/ (r1 = RefInflateArmLib.pullr c r /\ 0 < ir_have r /\ ir_bits r < n <= ir_bits r + 8)) ->
  ir_in r1 = ir_in r /\ ir_out r1 = ir_out r /\ ir_ret r1 = ir_ret r /\ ir_put r1 = ir_put r /\ ir_left r1 = ir_left r
  /\ n <= ir_bits r1 <= 63 /\ 0 <= ir_hold r1 < 2^64 /\ 0 <= ir_have r1 < 2^32 /\ 0 <= ir_next r1.
Proof.
  intros c r r1 n HR Hin Hn HR1.
  pose proof HR as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo). pose proof (Zg_infl_defs.REGS_hold64 c r HR) as RH64.
  destruct HR1 as [[-> Hb]|(-> & Hh & Hb)].
  - repeat split; lia.
  - destruct (Zg_infl_defs.pull_step c r r HR (proj1 RB) (pulled_refl r Rh (conj RB RH)) Hh ltac:(lia)) as (HR1 & HPL & E22 & E2 & E5 & E6 & E3 & E4 & E1 & E8 & E9 & RH1).
    exact (Zg_infl_defs.nbG_r1_facts c r _ n HR1 HPL ltac:(rewrite E6; lia)).
Qed.

Lemma put_rangeG : forall X w, WINV w -> PATG X w -> 0 <= ir_put (w_r w) <= Z.of_nat (length (ix_rest0 X)).
Proof.
  intros X [s c r] (_ & HR & _) HP. destruct HR as (_ & _ & _ & Rp & Rl & Rpl & _).
  destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & Ho & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_rest0] in *. lia.
Qed.

