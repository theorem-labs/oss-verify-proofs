(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N6a]                     NEW. The A inflate loop with the invariant LINV (PATG, the header window 0's PATG0, or a
   gzip header's PATGz): the A twin of                     over Zg_infl_loopA. The dispatch (dispatch_evtL) reaches
   every mode HEAD..MEM, the gzip header modes FLAGS..HCRC included (their table entries in Zg_infl_defsLA). An arm
   is taken in the generic cps form arm_cpsJP Pre Post: the PATG arms of Zg_infl_loopA weaken to post LINV
   (arm_cpsJP_of_cpsg / _of_cpsJg), HEAD at PATG is arm_stmtgLA, the header arms at PATGz are arm_stmtzA and the
   header window 0's HEAD / BAD at PATG0 are arm_stmt0A (arm_cpsJP_of_stmt). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.P.Z_infl_cost.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_loop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.RefInflateSafeD
  ubsan_halts.Z.RefInflateSafeTY ubsan_halts.Z.RefInflateSafeS1 ubsan_halts.Z.RefInflateSafeS2
  ubsan_halts.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsLA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_loopA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier):
  winner A/ZG_dkit.v *)
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Notation wz := (Z_to_bv 64).

(** every mode's arm entry: the gzip header modes' from the jump table (Zg_infl_defsLA), the rest as Zg_infl_loopA *)
Definition hdr_pc (M : Z) : Z :=
  if M =? FLAGS then PC_FLAGS else if M =? TIME then PC_TIME else if M =? OS then PC_OS else if M =? EXLEN then PC_EXLEN
  else if M =? EXTRA then PC_EXTRA else if M =? NAME then PC_NAME else if M =? COMMENT then PC_COMMENT else PC_HCRC.
Definition arm_pcL (M : Z) : Z := if (FLAGS <=? M) && (M <=? HCRC) then hdr_pc M else arm_pc M.

Lemma mode_cases_hdr : forall m, FLAGS <= m <= HCRC ->
  m = FLAGS \/ m = TIME \/ m = OS \/ m = EXLEN \/ m = EXTRA \/ m = NAME \/ m = COMMENT \/ m = HCRC.
Proof. intros m H. unfold FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC in *. lia. Qed.

Section LoopL.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** the generic arm statement in cps form: entry invariant Pre, post invariant Post *)
Definition arm_cpsJP (Pre Post : ictx -> iw -> Prop) (flush M PC : Z) (arm : AM unit) (cost : Z) : Prop := forall X w Σ PMc x11 x12 ms,
  vmgrow_stable PMc -> mat_stable PMc ->
  ix_flush X = flush -> arm_entry RT X w Σ PC x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> Pre X w -> is_mode (w_s w) = M ->
  cost <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' cost /\ ASTA RT Σ' PMc (fun ms' => IPOSTJ RT X Σ' (arm w) ms' /\ Post X (wof (arm w))) cf).

Lemma arm_cpsJP_of_cpsJg : forall flush M PC arm cost, arm_cpsJg RT flush M PC arm cost ->
  arm_cpsJP (fun X w => PATG X w) (fun X w => LINV X w) flush M PC arm cost.
Proof.
  intros flush M PC arm cost H X w Σ PMc x11 x12 ms FDO MST EF HL XO HS HW HT HP HM HC T cf Hcf Hk.
  apply (H X w Σ PMc x11 x12 ms FDO MST EF HL XO HS HW HT HP HM HC T cf Hcf).
  intros cf' (Σ' & ZS & HA'). apply Hk. exists Σ'. split; [exact ZS|].
  eapply ASTA_conseq; [exact HA'|]. intros ms' (H1 & H2). split; [exact H1| left; exact H2].
Qed.

Lemma arm_cpsJP_of_cpsg : forall flush M PC arm cost, arm_cpsg RT flush M PC arm cost ->
  arm_cpsJP (fun X w => PATG X w) (fun X w => LINV X w) flush M PC arm cost.
Proof. intros flush M PC arm cost H. apply arm_cpsJP_of_cpsJg. exact (arm_cpsJg_of_cpsg RT _ _ _ _ _ H). Qed.

Lemma arm_cpsJP_of_stmt : forall (Pre : ictx -> iw -> Prop) flush M PC arm,
  (forall X w Σ x11 x12 ms,
     ix_flush X = flush -> arm_entry RT X w Σ PC x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> Pre X w -> is_mode (w_s w) = M ->
     evt asegs (fun ms' => IPOST RT X Σ (arm w) ms' /\ LINV X (wof (arm w))) ms) ->
  arm_cpsJP Pre (fun X w => LINV X w) flush M PC arm 0.
Proof.
  intros Pre flush M PC arm H X w Σ PMc x11 x12 ms FDO MST EF HL XO HS HW HT HP HM _ T cf Hcf Hk.
  pose proof (H X w Σ x11 x12 ms EF HL XO HS HW HT HP HM) as W.
  apply (cps_realizes asegs _ _ T cf (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : ms = ms0) => eq_ind _ (evt asegs _) W ms0 E)) Hcf).
  intros cf' H'. apply Hk. exists Σ.
  split; [split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [lia| exact (fun _ h => h)]|].
  eapply ASTA_conseq; [exact H'|]. intros ms' (H1 & H2). split; [exact (IPOSTJ_of_IPOST _ _ _ _ _ _ H1)| exact H2].
Qed.

(** [N6a] r2: the same from an arm whose post is already J-level (IPOSTJ) *)
Lemma arm_cpsJP_of_stmtJ : forall (Pre : ictx -> iw -> Prop) flush M PC arm,
  (forall X w Σ x11 x12 ms,
     ix_flush X = flush -> arm_entry RT X w Σ PC x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> Pre X w -> is_mode (w_s w) = M ->
     evt asegs (fun ms' => IPOSTJ RT X Σ (arm w) ms' /\ LINV X (wof (arm w))) ms) ->
  arm_cpsJP Pre (fun X w => LINV X w) flush M PC arm 0.
Proof.
  intros Pre flush M PC arm H X w Σ PMc x11 x12 ms FDO MST EF HL XO HS HW HT HP HM _ T cf Hcf Hk.
  pose proof (H X w Σ x11 x12 ms EF HL XO HS HW HT HP HM) as W.
  apply (cps_realizes asegs _ _ T cf (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : ms = ms0) => eq_ind _ (evt asegs _) W ms0 E)) Hcf).
  intros cf' H'. apply Hk. exists Σ.
  split; [split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [lia| exact (fun _ h => h)]|].
  exact H'.
Qed.

Lemma arm_cpsJP_of_stmtgLA : forall flush M PC arm, arm_stmtgLA RT flush M PC arm ->
  arm_cpsJP (fun X w => PATG X w) (fun X w => LINV X w) flush M PC arm 0.
Proof. intros flush M PC arm H. apply arm_cpsJP_of_stmt. exact H. Qed.
Lemma arm_cpsJP_of_stmtzA : forall flush M PC arm, arm_stmtzA RT flush M PC arm ->
  arm_cpsJP (fun X w => PATGz X w) (fun X w => LINV X w) flush M PC arm 0.
Proof. intros flush M PC arm H. apply arm_cpsJP_of_stmtJ. exact H. Qed.   (* [N6a] r2: J-level post *)
Lemma arm_cpsJP_of_stmt0A : forall flush M PC arm, arm_stmt0A RT flush M PC arm ->
  arm_cpsJP (fun X w => PATG0 X w) (fun X w => LINV X w) flush M PC arm 0.
Proof. intros flush M PC arm H. apply arm_cpsJP_of_stmtJ. exact H. Qed.   (* [N6a] r2: J-level post *)

(** the dispatch at LINV: every mode HEAD..MEM reaches its arm entry *)
Lemma dispatch_evtL : forall X w Σ ms,
  IHEAD RT X w Σ ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> LINV X w ->
  evt asegs (fun ms' => exists x11 x12, arm_entry RT X w Σ (arm_pcL (is_mode (w_s w))) x11 x12 ms') ms.
Proof.
  intros X [s c r] Σ ms HL XO HS HW HP.
  assert (RM : HEAD <= is_mode s <= MEM) by (destruct HW as (_ & _ & HMF & _); cbn [w_s w_c w_r] in HMF; exact (MF_mode_range _ _ _ _ HMF)).
  assert (PRWW : 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X))
                 /\ (is_window_blk s <> None -> ix_hasw X = true) /\ (is_window_blk s <> None -> is_wbits s = ix_wb X)).
  { destruct HP as [HP|[HP|HP]].
    - pose proof (put_rangeG X (mkW s c r) HW HP) as PR. cbn [w_r] in PR. split; [exact PR|].
      split; [destruct HP as (_ & _ & _ & _ & _ & H & _); exact H| intros _; destruct HP as (_ & H & _); exact H].
    - destruct HP as (_ & _ & _ & E4 & _ & E6 & _). cbn [w_s w_r] in E4, E6. split; [rewrite E4; lia|].
      split; intros NE; exfalso; exact (NE E6).
    - destruct HP as (_ & E2 & _ & _ & _ & _ & E1 & _ & E9 & _). cbn [w_s w_r] in E2, E1, E9. split; [rewrite E1; lia|].
      split; [exact E9| intros _; exact E2]. }
  destruct PRWW as (PR & HWN & HWB).
  destruct HL as (x22 & x5 & x6 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x26 & x23 & F & fc & m & -> & HMEM & HA).
  pose proof HMEM as ((v488 & v504 & j0 & j112 & j512 & j520 & FRM) & _ & _ & _ & [_ ST] & _ & _ & _ & MI & _ & _).
  unfold islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  ix_open XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  assert (INs : In (il_As (ix_L X), ZI_SIZE) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (MC : (FLAGS <= is_mode s <= HCRC) \/ ~ (FLAGS <= is_mode s <= HCRC)) by lia.
  unfold PC_DISPATCH, HEAD, MEM in *.
  zstep. zstep. if_true.
  zstep. rewrite (sx32_wz (is_mode s)) by lia. zstep. zstep. zstep. zstep.
  replace (wz (is_mode s + 18446744073709535436)) with (wz (is_mode s - 16180))
    by (apply Z_to_bv_eqm; replace (is_mode s + 18446744073709535436) with (is_mode s - 16180 + 1 * 2^64) by lia; rewrite Z_mod_plus_full; reflexivity).
  zstep. br_true.
  zstep. zstep. zstep. zstep.
  destruct MC as [MH|NG].
  - destruct (mode_cases_hdr _ MH) as [E|[E|[E|[E|[E|[E|[E|E]]]]]]];
      rewrite E; unfold FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC.
    all: zstep; eapply (dispatch_tail RT AF X s c r Σ); [exact XO| exact HS| reflexivity| lia| reflexivity| exact HWN| exact HWB| exact PR| exact HMEM| exact HA].
  - destruct (Z_infl_loop.mode_cases _ RM NG) as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]]]]]]]];
      rewrite E; unfold HEAD, DICTID, DICT, TYPE, TYPEDO, STORED, COPY_, COPY, TABLE, LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST, DISTEXT, MATCH, LIT, CHECK, LENGTH, DONE, BAD, MEM.
    all: zstep; eapply (dispatch_tail RT AF X s c r Σ); [exact XO| exact HS| reflexivity| lia| reflexivity| exact HWN| exact HWB| exact PR| exact HMEM| exact HA].
Qed.

Variable flush : Z.

Local Ltac disp_at := intros [s c r] H; cbn [w_s] in H; unfold dispatch, abind, gs; cbn [w_s]; rewrite H; reflexivity.
Lemma disp_FLAGSA : forall w, is_mode (w_s w) = FLAGS -> dispatch ivar_ref flush w = arm_FLAGS w. Proof. disp_at. Qed.
Lemma disp_TIMEA : forall w, is_mode (w_s w) = TIME -> dispatch ivar_ref flush w = arm_TIME w. Proof. disp_at. Qed.
Lemma disp_OSA : forall w, is_mode (w_s w) = OS -> dispatch ivar_ref flush w = arm_OS w. Proof. disp_at. Qed.
Lemma disp_EXLENA : forall w, is_mode (w_s w) = EXLEN -> dispatch ivar_ref flush w = arm_EXLEN w. Proof. disp_at. Qed.
Lemma disp_EXTRAA : forall w, is_mode (w_s w) = EXTRA -> dispatch ivar_ref flush w = arm_EXTRA w. Proof. disp_at. Qed.
Lemma disp_NAMEA : forall w, is_mode (w_s w) = NAME -> dispatch ivar_ref flush w = arm_NAME w. Proof. disp_at. Qed.
Lemma disp_COMMENTA : forall w, is_mode (w_s w) = COMMENT -> dispatch ivar_ref flush w = arm_COMMENT w. Proof. disp_at. Qed.
Lemma disp_HCRCA : forall w, is_mode (w_s w) = HCRC -> dispatch ivar_ref flush w = arm_HCRC w. Proof. disp_at. Qed.

(** the arms at PATG (HEAD's post LINV), at PATGz (the gzip header) and at PATG0 (the header window 0) *)
Local Notation PG := (fun X w => PATG X w).
Local Notation PZ := (fun X w => PATGz X w).
Local Notation P0 := (fun X w => PATG0 X w).
Local Notation LI := (fun X w => LINV X w).
Hypothesis A_HEAD : arm_cpsJP PG LI flush HEAD PC_HEAD (arm_HEAD ivar_ref) 0.
Hypothesis A_DICTID : arm_cpsJP PG LI flush DICTID PC_DICTID (arm_DICTID ivar_ref flush) 0.
Hypothesis A_DICT : arm_cpsJP PG LI flush DICT PC_DICT (arm_DICT ivar_ref flush) 0.
Hypothesis A_TYPE : arm_cpsJP PG LI flush TYPE PC_TYPE (arm_TYPE ivar_ref flush) 0.
Hypothesis A_TYPEDO : arm_cpsJP PG LI flush TYPEDO PC_TYPEDO (arm_TYPEDO ivar_ref flush) 0.
Hypothesis A_STORED : arm_cpsJP PG LI flush STORED PC_STORED (arm_STORED ivar_ref flush) 0.
Hypothesis A_COPY_ : arm_cpsJP PG LI flush COPY_ PC_COPY_ arm_COPY_ 0.
Hypothesis A_COPY : arm_cpsJP PG LI flush COPY PC_COPY arm_COPY 0.
Hypothesis A_TABLE : arm_cpsJP PG LI flush TABLE PC_TABLE (arm_TABLE ivar_ref flush) 0.
Hypothesis A_LENLENS : arm_cpsJP PG LI flush LENLENS PC_LENLENS (arm_LENLENS ivar_ref flush) 0.
Hypothesis A_CODELENS : arm_cpsJP PG LI flush CODELENS PC_CODELENS (arm_CODELENS ivar_ref flush) 0.
Hypothesis A_LEN_ : arm_cpsJP PG LI flush LEN_ PC_LEN_ (arm_LEN_ ivar_ref) 0.
Hypothesis A_LEN : arm_cpsJP PG LI flush LEN PC_LEN (arm_LEN ivar_ref) 0.
Hypothesis A_LENEXT : arm_cpsJP PG LI flush LENEXT PC_LENEXT (arm_LENEXT ivar_ref) 0.
Hypothesis A_DIST : arm_cpsJP PG LI flush DIST PC_DIST (arm_DIST ivar_ref) 0.
Hypothesis A_DISTEXT : arm_cpsJP PG LI flush DISTEXT PC_DISTEXT (arm_DISTEXT ivar_ref) 0.
Hypothesis A_MATCH : arm_cpsJP PG LI flush MATCH PC_MATCH (arm_MATCH ivar_ref) 0.
Hypothesis A_LIT : arm_cpsJP PG LI flush LIT PC_LIT arm_LIT 0.
Hypothesis A_CHECK : arm_cpsJP PG LI flush CHECK PC_CHECK arm_CHECK 0.
Hypothesis A_LENGTH : arm_cpsJP PG LI flush LENGTH PC_LENGTH arm_LENGTH 0.
Hypothesis A_DONE : arm_cpsJP PG LI flush DONE PC_DONE arm_DONE 0.
Hypothesis A_BAD : arm_cpsJP PG LI flush BAD PC_BAD arm_BAD 0.
Hypothesis A_MEM : arm_cpsJP PG LI flush MEM PC_MEM arm_MEM 0.
Hypothesis Z_FLAGS : arm_cpsJP PZ LI flush FLAGS PC_FLAGS arm_FLAGS 0.
Hypothesis Z_TIME : arm_cpsJP PZ LI flush TIME PC_TIME arm_TIME 0.
Hypothesis Z_OS : arm_cpsJP PZ LI flush OS PC_OS arm_OS 0.
Hypothesis Z_EXLEN : arm_cpsJP PZ LI flush EXLEN PC_EXLEN arm_EXLEN 0.
Hypothesis Z_EXTRA : arm_cpsJP PZ LI flush EXTRA PC_EXTRA arm_EXTRA 0.
Hypothesis Z_NAME : arm_cpsJP PZ LI flush NAME PC_NAME arm_NAME 0.
Hypothesis Z_COMMENT : arm_cpsJP PZ LI flush COMMENT PC_COMMENT arm_COMMENT 0.
Hypothesis Z_HCRC : arm_cpsJP PZ LI flush HCRC PC_HCRC arm_HCRC 0.
Hypothesis Z_BAD : arm_cpsJP PZ LI flush BAD PC_BAD arm_BAD 0.
Hypothesis O_HEAD : arm_cpsJP P0 LI flush HEAD PC_HEAD (arm_HEAD ivar_ref) 0.
Hypothesis O_BAD : arm_cpsJP P0 LI flush BAD PC_BAD arm_BAD 0.

Lemma arm_anyL : forall X w Σ PMc x11 x12 ms,
  vmgrow_stable PMc -> mat_stable PMc -> ix_flush X = flush ->
  arm_entry RT X w Σ (arm_pcL (is_mode (w_s w))) x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> LINV X w ->
  0 <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' (0)
               /\ ASTA RT Σ' PMc (fun ms' => IPOSTJ RT X Σ' (dispatch ivar_ref flush w) ms' /\ LINV X (wof (dispatch ivar_ref flush w))) cf).
Proof.
  intros X w Σ PMc x11 x12 ms FDO MST EF HL XO HS HW HT HP HC.
  assert (RM : HEAD <= is_mode (w_s w) <= MEM).
  { destruct w as [s c r]. destruct HW as (_ & _ & HMF & _). cbn [w_s w_c w_r] in *. exact (MF_mode_range _ _ _ _ HMF). }
  Local Ltac use_armL HARM HDISP E HL HC HP := rewrite (HDISP _ E); rewrite E in HL; eapply HARM; try eassumption; exact HP.
  destruct HP as [HP|[HP|HP]].
  - assert (NG : ~ (FLAGS <= is_mode (w_s w) <= HCRC)) by (destruct HP as (_ & _ & _ & _ & H & _); exact H).
    destruct (Z_infl_loop.mode_cases _ RM NG) as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]]]]]]]].
    + use_armL A_HEAD (Z_infl_loop.disp_HEAD flush) E HL HC HP.
    + use_armL A_DICTID (Z_infl_loop.disp_DICTID flush) E HL HC HP.
    + use_armL A_DICT (Z_infl_loop.disp_DICT flush) E HL HC HP.
    + use_armL A_TYPE (Z_infl_loop.disp_TYPE flush) E HL HC HP.
    + use_armL A_TYPEDO (Z_infl_loop.disp_TYPEDO flush) E HL HC HP.
    + use_armL A_STORED (Z_infl_loop.disp_STORED flush) E HL HC HP.
    + use_armL A_COPY_ (Z_infl_loop.disp_COPY_ flush) E HL HC HP.
    + use_armL A_COPY (Z_infl_loop.disp_COPY flush) E HL HC HP.
    + use_armL A_TABLE (Z_infl_loop.disp_TABLE flush) E HL HC HP.
    + use_armL A_LENLENS (Z_infl_loop.disp_LENLENS flush) E HL HC HP.
    + use_armL A_CODELENS (Z_infl_loop.disp_CODELENS flush) E HL HC HP.
    + use_armL A_LEN_ (Z_infl_loop.disp_LEN_ flush) E HL HC HP.
    + use_armL A_LEN (Z_infl_loop.disp_LEN flush) E HL HC HP.
    + use_armL A_LENEXT (Z_infl_loop.disp_LENEXT flush) E HL HC HP.
    + use_armL A_DIST (Z_infl_loop.disp_DIST flush) E HL HC HP.
    + use_armL A_DISTEXT (Z_infl_loop.disp_DISTEXT flush) E HL HC HP.
    + use_armL A_MATCH (Z_infl_loop.disp_MATCH flush) E HL HC HP.
    + use_armL A_LIT (Z_infl_loop.disp_LIT flush) E HL HC HP.
    + use_armL A_CHECK (Z_infl_loop.disp_CHECK flush) E HL HC HP.
    + use_armL A_LENGTH (Z_infl_loop.disp_LENGTH flush) E HL HC HP.
    + use_armL A_DONE (Z_infl_loop.disp_DONE flush) E HL HC HP.
    + use_armL A_BAD (Z_infl_loop.disp_BAD flush) E HL HC HP.
    + use_armL A_MEM (Z_infl_loop.disp_MEM flush) E HL HC HP.
  - assert (EM : is_mode (w_s w) = HEAD \/ is_mode (w_s w) = BAD).
    { destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & P9 & _). destruct P9 as [(M & _)|(M & _)]; [left| right]; exact M. }
    destruct EM as [E|E].
    + use_armL O_HEAD (Z_infl_loop.disp_HEAD flush) E HL HC HP.
    + use_armL O_BAD (Z_infl_loop.disp_BAD flush) E HL HC HP.
  - assert (EM : (FLAGS <= is_mode (w_s w) <= HCRC) \/ is_mode (w_s w) = BAD) by (destruct HP as (_ & _ & _ & P4 & _); exact P4).
    destruct EM as [MH|E].
    + destruct (mode_cases_hdr _ MH) as [E|[E|[E|[E|[E|[E|[E|E]]]]]]].
      * use_armL Z_FLAGS disp_FLAGSA E HL HC HP.
      * use_armL Z_TIME disp_TIMEA E HL HC HP.
      * use_armL Z_OS disp_OSA E HL HC HP.
      * use_armL Z_EXLEN disp_EXLENA E HL HC HP.
      * use_armL Z_EXTRA disp_EXTRAA E HL HC HP.
      * use_armL Z_NAME disp_NAMEA E HL HC HP.
      * use_armL Z_COMMENT disp_COMMENTA E HL HC HP.
      * use_armL Z_HCRC disp_HCRCA E HL HC HP.
    + use_armL Z_BAD (Z_infl_loop.disp_BAD flush) E HL HC HP.
Qed.

Definition LPOSTL (X : ictx) (Σ : rts RT) (res : istop * iw) : machine_state -> Prop :=
  fun ms => (match fst res with SLeave => ILEAVE RT X (snd res) Σ ms | SRet rc => IRET RT X rc (snd res) Σ ms end)
            /\ WINV (snd res) /\ ATY (w_s (snd res)) /\ LINV X (snd res).

Lemma inf_loopL_n : forall (k : nat) n X w Σ PMc ms, Z.to_nat n = k ->
  vmgrow_stable PMc -> mat_stable PMc -> ix_flush X = flush ->
  IHEAD RT X w Σ ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> LINV X w -> PHI w < n ->
  0 <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' (0)
               /\ ASTA RT Σ' PMc (LPOSTL X Σ' (iterZ n (Z_infl_loop.lstep flush) (fun w => (SLeave, w)) w)) cf).
Proof.
  induction k as [|k IH]; intros n X w Σ PMc ms Ek FDO MST EF HL XO HS HW HT HP HPHI HCR.
  - exfalso. pose proof (PHI_nonneg w HW). lia.
  - rewrite iterZ_step by lia.
    pose proof (acost_range (is_mode (w_s w))) as AR. pose proof (lcost_nonneg flush k) as LN.
    intros T cf Hcf Hk.
    pose proof (dispatch_evtL X w Σ ms HL XO HS HW HP) as W.
    apply (cps_realizes asegs _ _ T cf (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : ms = ms0) => eq_ind _ (evt asegs _) W ms0 E)) Hcf).
    intros cf1 Hc1. destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (x11 & x12 & HE) & Hc1'). clear Hc1.
    assert (HC1 : 0 <= rt_credit RT Σ).
    { destruct (dispatch ivar_ref flush w); [pose proof (LN w0); lia| lia| lia]. }
    apply (arm_anyL X w Σ PMc x11 x12 ms1 FDO MST EF HE XO HS HW HT HP HC1 T cf1 Hc1').
    intros cf2 (Σ2 & SAME & Hc2).
    destruct w as [s c r].
    pose proof (dispatch_safe flush (mkW s c r) s c r HW (Z.le_refl _)) as HSAFE.
    pose proof (dispatch_aty ivar_ref flush (mkW s c r) HT) as HT'.
    unfold Z_infl_loop.lstep in *.
    destruct (dispatch ivar_ref flush (mkW s c r)) as [[] w'| w'| rc w'] eqn:ED; cbn [POST ATYr wof IPOSTJ fst snd] in *.
    + destruct HSAFE as [HW' HLT].
      destruct (ASTA_unpack RT Σ2 _ _ cf2 Hc2) as (ms2 & (HL' & HPAT) & Hc2'). clear Hc2.
      pose proof (IΣ_same RT X Σ Σ2 _ HS SAME) as HS2. pose proof SAME as (_ & _ & _ & CR2).
      apply (IH (n - 1) X w' Σ2 PMc ms2 ltac:(lia) FDO MST EF HL' XO HS2 HW' HT' HPAT ltac:(lia) ltac:(lia) T cf2 Hc2').
      intros cf3 (Σ3 & SAME3 & Hc3). apply Hk. exists Σ3. split; [exact (za_same_trans RT _ _ _ _ _ SAME SAME3)| exact Hc3].
    + apply Hk. exists Σ2. split; [eapply za_same_le; [exact SAME| lia]|].
      apply (ASTA_conseq RT Σ2 _ _ _ cf2 Hc2). intros ms' (HPOST & HPAT). unfold LPOSTL. cbn [fst snd].
      split; [exact HPOST|]. split; [exact HSAFE|]. split; [exact HT'| exact HPAT].
    + destruct HSAFE as [HW' _]. apply Hk. exists Σ2. split; [eapply za_same_le; [exact SAME| lia]|].
      apply (ASTA_conseq RT Σ2 _ _ _ cf2 Hc2). intros ms' (HPOST & HPAT). unfold LPOSTL. cbn [fst snd].
      split; [exact HPOST|]. split; [exact HW'|]. split; [exact HT'| exact HPAT].
Qed.

Theorem inf_loopL_spec : forall X w Σ PMc ms,
  vmgrow_stable PMc -> mat_stable PMc -> ix_flush X = flush ->
  IHEAD RT X w Σ ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> LINV X w ->
  PHI w < 64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64) ->
  0 <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' (0)
               /\ ASTA RT Σ' PMc (LPOSTL X Σ' (inf_loop ivar_ref flush w)) cf).
Proof.
  intros X w Σ PMc ms FDO MST EF HL XO HS HW HT HP HPHI HCR. unfold inf_loop.
  exact (inf_loopL_n _ _ X w Σ PMc ms eq_refl FDO MST EF HL XO HS HW HT HP HPHI HCR).
Qed.

(** the loop's statement at this flush, as the top takes it *)
Definition loopL_okA : Prop := forall X w Σ PMc ms,
  vmgrow_stable PMc -> mat_stable PMc -> ix_flush X = flush ->
  IHEAD RT X w Σ ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> LINV X w ->
  PHI w < 64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64) ->
  0 <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' (0)
               /\ ASTA RT Σ' PMc (LPOSTL X Σ' (inf_loop ivar_ref flush w)) cf).

Theorem inf_loopL_ok : loopL_okA.
Proof. exact inf_loopL_spec. Qed.
End LoopL.
