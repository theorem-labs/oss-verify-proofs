(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                         md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                       md5                                 ; global table                    (3 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (5) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (5) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Bytes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeH.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_zriA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation bsegs := RtImageB.rtb_psegs.


(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* [N4a]         P4             W5N Zg_infl_defs.PATG's conjuncts (N4 wbits = ix_wb, N6 WRAPR, N7 FLW) plus the both
   lineage's bk_ok, in the same flat order as before (12 + 1), so every destruct pattern keeps its arity *)
Definition PATG (X : ictx) (w : iw) : Prop :=
  let s := w_s w in let r := w_r w in
  Zg_infl_defs.WRAPR (is_wrap s) /\ is_wbits s = ix_wb X /\ is_head s = 0
  /\ (Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)
      \/ (is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD) /\ ir_put r = 0 /\ ir_out r = ir_left r))
  /\ ~ (FLAGS <= is_mode s <= HCRC)
  /\ (is_window_blk s <> None -> ix_hasw X = true)
  /\ ic_input (w_c w) = ix_input X /\ arr_len (ix_input X) < 2^31
  /\ arr_len (ic_outbuf (w_c w)) = Z.of_nat (length (ix_rest0 X)) /\ Z.of_nat (length (ix_rest0 X)) < 2^31
  /\ ISR s
  /\ OBYT X w
  /\ bk_ok s.

Lemma PATG_P : forall X w, PATG X w -> Zg_infl_defs.PATG (ixP X) w.
Proof. intros X [s c r] H. unfold PATG, Zg_infl_defs.PATG in *. cbn [w_s w_c w_r ixP Z_infl_defs.ix_hasw Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_wb] in *. tauto. Qed.   (* [N4a] ix_wb *)
Lemma PATG_of_P : forall X w, Zg_infl_defs.PATG (ixP X) w -> bk_ok (w_s w) -> PATG X w.
Proof. intros X [s c r] H B. unfold PATG, Zg_infl_defs.PATG in *. cbn [w_s w_c w_r ixP Z_infl_defs.ix_hasw Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_wb] in *. tauto. Qed.   (* [N4a] ix_wb *)
Lemma PATG_bk : forall X s c r, PATG X (mkW s c r) -> bk_ok s.
Proof. intros X s c r (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H). exact H. Qed.

Lemma PATG_regs : forall X s c r r1, PATG X (mkW s c r) ->
  ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_left r1 = ir_left r -> PATG X (mkW s c r1).
Proof. intros X s c r r1 H E1 E2 E3. unfold PATG, Z_infl_defs.OBYT in *. cbn [w_s w_c w_r] in *. rewrite E1, E2, E3. exact H. Qed.

Lemma PATG_step_out : forall X s c r s' c' r', PATG X (mkW s c r) ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> Zg_infl_defs.FLW (is_wrap s') (is_flags s') (is_check s') ->
  ~ (FLAGS <= is_mode s' <= HCRC) -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c -> ir_put r' = ir_put r -> is_window s' = is_window s ->
  0 <= ir_out r' - ir_left r' <= ir_put r' -> NOPUTb (is_mode s') (ir_put r') = false ->
  ISR s' -> (bk_ok s -> bk_ok s') -> PATG X (mkW s' c' r').
Proof.
  intros X s c r s' c' r' (P1 & P2 & P3 & _ & _ & P6 & P7 & P8 & P9 & P10 & _ & (P12 & P13 & _ & _ & P16) & P17) E1 E2 E3 E4 NG E6 E7 E8 E9 E10 HO HN HI HBK.
  unfold PATG, Z_infl_defs.OBYT in *. cbn [w_s w_c w_r] in *. rewrite E1 in E4. rewrite E1, E2, E3, E6, E7, E8, E10. rewrite E9 in *.   (* [N7] FLW reads the wrap *)
  repeat (split; [first [assumption | left; assumption | left; left; left; assumption]|]). split; [|exact (HBK P17)]. repeat (split; [assumption|]). assumption.
Qed.

Lemma PATG_step : forall X s c r s' c' r', PATG X (mkW s c r) ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> Zg_infl_defs.FLW (is_wrap s') (is_flags s') (is_check s') ->
  ~ (FLAGS <= is_mode s' <= HCRC) -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c -> ir_put r' = ir_put r -> is_window s' = is_window s ->
  ir_out r' = ir_out r -> ir_left r' = ir_left r -> NOPUTb (is_mode s') (ir_put r') = false ->
  ISR s' -> (bk_ok s -> bk_ok s') -> PATG X (mkW s' c' r').
Proof.
  intros X s c r s' c' r' HP E1 E2 E3 E4 NG E6 E7 E8 E9 E10 E11 E12 HN HI HBK.
  eapply PATG_step_out; try eassumption. rewrite E9, E11, E12.
  destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & H & _) & _). exact H.
Qed.

Lemma PATG_step_put : forall X s c r s' c' r' v, PATG X (mkW s c r) ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> Zg_infl_defs.FLW (is_wrap s') (is_flags s') (is_check s') ->
  ~ (FLAGS <= is_mode s' <= HCRC) -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = arr_set (ic_outbuf c) (ir_put r) v -> 0 <= v < 256 -> 0 <= ir_put r < arr_len (ic_outbuf c) ->
  ir_put r' = ir_put r + 1 -> is_window s' = is_window s ->
  0 <= ir_out r' - ir_left r' <= ir_put r' -> NOPUTb (is_mode s') (ir_put r') = false ->
  ISR s' -> (bk_ok s -> bk_ok s') -> PATG X (mkW s' c' r').
Proof.
  intros X s c r s' c' r' v (P1 & P2 & P3 & _ & _ & P6 & P7 & P8 & P9 & P10 & _ & (P12 & P13 & _ & _ & P16) & PBK) E1 E2 E3 E4 NG E6 E7 E8 Hv Hp E9 E10 HO HN HI HBK.
  unfold PATG, Z_infl_defs.OBYT in *. cbn [w_s w_c w_r] in *. rewrite E1 in E4. rewrite E1, E2, E3, E6, E7, E8, E9, E10. rewrite E9 in HO. rewrite arr_len_set.   (* [N7] FLW reads the wrap *)
  repeat (split; [first [assumption | left; assumption | left; left; left; assumption]|]).
  split; [|exact (HBK PBK)].
  split; [|split; [exact P13| split; [exact HO| split; [rewrite <- E9; exact HN| exact P16]]]].
  intros i Hi. destruct (Z.eq_dec i (ir_put r)) as [->|NE].
  - rewrite arr_get_set_same by lia. exact Hv.
  - rewrite arr_get_set_other by lia. apply P12. lia.
Qed.

Lemma PATG_step_bad : forall X s c r s' c' r', PATG X (mkW s c r) -> is_mode s = HEAD ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> is_flags s' = is_flags s ->
  is_check s' = is_check s ->   (* [N6a]         P4: the check (FLW reads it), as W5N Zg_infl_defs.PATG_step_bad *)
  is_mode s' = BAD -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c -> ir_put r' = ir_put r -> is_window s' = is_window s ->
  ir_out r' = ir_out r -> ir_left r' = ir_left r -> ISR s' -> (bk_ok s -> bk_ok s') -> PATG X (mkW s' c' r').
Proof.
  intros X s c r s' c' r' (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & _ & (P12 & P13 & P14 & P15 & P16) & P17) HM E1 E2 E3 E4 E4c EM E6 E7 E8 E9 E10 E11 E12 HI HBK.
  specialize (HBK P17).
  unfold PATG, Z_infl_defs.OBYT in *. cbn [w_s w_c w_r] in *. rewrite E1, E2, E3, E4, E4c, E6, E7, E8, E9, E10, E11, E12, EM.
  split; [exact P1|]. split; [exact P2|]. split; [exact P3|].
  split. { destruct P4 as [F0|(F1 & _ & F3 & F4)]; [left; exact F0| right; split; [exact F1|]; split; [right; reflexivity|]; split; assumption]. }
  split; [unfold BAD, FLAGS, HCRC; lia|]. split; [exact P6|]. split; [exact P7|]. split; [exact P8|]. split; [exact P9|]. split; [exact P10|].
  split; [exact HI|]. split; [|exact HBK]. split; [exact P12|]. split; [exact P13|]. split; [exact P14|]. split; [reflexivity| exact P16].
Qed.

Lemma PATG_bufsA : forall X s c r, PATG X (mkW s c r) ->
  ic_input c = ix_input X /\ arr_len (ix_input X) < 2^31
  /\ arr_len (ic_outbuf c) = Z.of_nat (length (ix_rest0 X)) /\ Z.of_nat (length (ix_rest0 X)) < 2^31.
Proof.
  intros X s c r (_ & _ & _ & _ & _ & _ & P7 & P8 & P9 & P10 & _).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0] in *. repeat split; assumption.
Qed.

Section StatesG.
Variable RT : rt_sig.

Definition arm_stmtg (flush M PC : Z) (arm : AM unit) : Prop := forall X w Σ x11 x12 ms,
  ix_flush X = flush -> arm_entry RT X w Σ PC x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = M ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm w) ms' /\ PATG X (wof (arm w))) ms.

Definition arm_cpsg (flush M PC : Z) (arm : AM unit) (cost : Z) : Prop := forall X w Σ PMc x11 x12 ms,
  vmgrow_stable PMc -> mat_stable PMc ->
  ix_flush X = flush -> arm_entry RT X w Σ PC x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = M ->
  cost <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' cost /\ ASTA RT Σ' PMc (fun ms' => IPOST RT X Σ' (arm w) ms' /\ PATG X (wof (arm w))) cf).

Definition arm_cpsJg (flush M PC : Z) (arm : AM unit) (cost : Z) : Prop := forall X w Σ PMc x11 x12 ms,
  vmgrow_stable PMc -> mat_stable PMc ->
  ix_flush X = flush -> arm_entry RT X w Σ PC x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = M ->
  cost <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' cost /\ ASTA RT Σ' PMc (fun ms' => IPOSTJ RT X Σ' (arm w) ms' /\ PATG X (wof (arm w))) cf).

Hypothesis AF : art_facts RT.

Lemma arm_cpsg_of_stmtg : forall flush M PC arm, arm_stmtg flush M PC arm -> arm_cpsg flush M PC arm 0.
Proof.
  intros flush M PC arm H X w Σ PMc x11 x12 ms FDO MST EF HL XO HS HW HT HP HM _ T cf Hcf Hk.
  pose proof (H X w Σ x11 x12 ms EF HL XO HS HW HT HP HM) as W.
  apply (cps_realizes bsegs _ _ T cf (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : ms = ms0) => eq_ind _ (evt bsegs _) W ms0 E)) Hcf).
  intros cf' H'. apply Hk. exists Σ. split; [| exact H']. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity| split; [lia| exact (fun _ h => h)]].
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
  exists r0 j0 j8 j16 j232 j320 j544 j552, (ir_in r0 = ir_in r /\ ir_out r0 = ir_out r /\ ir_ret r0 = ir_ret r)
    /\ rw_cells bsegs m (ix_spb X) (iframe_cells X r0 (wz (ir_ret r0)) j0 j8 j16 j232 j320 j544 j552).
Definition IMEMF := IMEMg iframeF.
Definition IMEMF_intro := IMEMg_intro iframeF.

End StatesG.

Lemma PATG_pulledA : forall X s c r r1, PATG X (mkW s c r) -> pulled r r1 -> PATG X (mkW s c r1).
Proof. intros X s c r r1 HP HQ. destruct (Zg_infl_defs.pulled_eqs _ _ HQ) as (E1 & E2 & _ & E4 & _). eapply PATG_regs; [exact HP| assumption..]. Qed.
Definition PATG_pulled := PATG_pulledA.

Lemma nbG_r1_factsJ : forall c r r1 n, REGS c r -> arr_len (ic_input c) < 2^31 -> n <= 32 ->
  ((r1 = r /\ n <= ir_bits r) \/ (r1 = RefInflateArmLib.pullr c r /\ 0 < ir_have r /\ ir_bits r < n <= ir_bits r + 8)) ->
  ir_in r1 = ir_in r /\ ir_out r1 = ir_out r /\ ir_ret r1 = ir_ret r /\ ir_put r1 = ir_put r /\ ir_left r1 = ir_left r
  /\ n <= ir_bits r1 <= 63 /\ 0 <= ir_hold r1 < 2^64 /\ 0 <= ir_have r1 < 2^32 /\ 0 <= ir_next r1.
Proof.
  intros c r r1 n HR Hin Hn HR1.
  pose proof HR as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo). pose proof (Zg_infl_defs.REGS_hold64 c r HR) as RH64.
  destruct HR1 as [[-> Hb]|(-> & Hh & Hb)].
  - repeat split; lia.
  - destruct (Zg_infl_defs.pull_step c r r HR (proj1 RB) (pulled_refl r Rh (conj RB RH)) Hh ltac:(lia)) as (HR1 & HPL & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9 & RH1).
    exact (Zg_infl_defs.nbG_r1_facts c r _ n HR1 HPL ltac:(rewrite E6; lia)).
Qed.

Lemma stub_zx32 : forall x, 0 <= x < 4294967296 -> Z.land x 4294967295 = x.
Proof. intros x H. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. change (2^32) with 4294967296. lia. Qed.
Lemma stub_shl3 : forall x, Z.shiftl x 3 = 8 * x.
Proof. intros x. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 3) with 8. lia. Qed.

Lemma put_rangeG : forall X w, WINV w -> PATG X w -> 0 <= ir_put (w_r w) <= Z.of_nat (length (ix_rest0 X)).
Proof.
  intros X [s c r] (_ & HR & _) HP. destruct HR as (_ & _ & _ & Rp & Rl & Rpl & _).
  destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & Ho & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_rest0] in *. lia.
Qed.

