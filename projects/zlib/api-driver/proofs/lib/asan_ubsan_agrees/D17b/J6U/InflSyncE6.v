(** E-lift (g-residue, for       's DU lift,        statement): a whole inflate() call on a stream whose mode is SYNC.
    The machine runs Infl6.pro_run's entry (every check passes, mode <> TYPE) to pc6_disp; the dispatch's range check
    (`li a4,30; bgeu a4,a2`) sends index 31 (SYNC) to `j pc6_ret` with a0 still -2 (loaded at +0x3c); the epilogue is
    Infl6A.epi_run. Memory changes only in the 256-byte frame. *)
From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateGarb.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvLoop.
From Stdlib Require Import NArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From LinuxProcessSemantics.Riscv Require Import Instr.
From LinuxProcessSemantics.Riscv Require Import Decode.
From LinuxProcessSemantics.Riscv Require Import DecodeC.
From LinuxProcessSemantics.Riscv Require Import Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import CatExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import CatSim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import SeqExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Tac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Callee6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import IS6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflCtx6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflArmLib6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflArmLib6b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflNeed6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import Infl6.
Import InflLv Infl6A.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                LiaTuning cleanup pass off in this file *)
Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** the dispatch's out-of-range exit: pc6_disp to pc6_ret *)
Definition il_sync : cfg := CFG [] [] [] [pc6_ret] [].

Section Sync.
  Variable v : icv.
  Hypothesis C : ictx v.

  (* Infl6A's Section-local tactics, re-stated over this Section's v / C *)
  Ltac open_cmem HM :=
    pose proof (cm_rod _ _ _ _ HM) as Mrod; pose proof (cm_sc _ _ _ _ HM) as Msc; pose proof (cm_lens _ _ _ _ HM) as Mlens;
    pose proof (cm_work _ _ _ _ HM) as Mwork; pose proof (cm_codes _ _ _ _ HM) as Mcodes; pose proof (cm_win _ _ _ _ HM) as Mwin;
    pose proof (cm_in _ _ _ _ HM) as Minp; pose proof (cm_out _ _ _ _ HM) as Mout; pose proof (cm_zs _ _ _ _ HM) as Mzs;
    pose proof (cm_map_f _ _ _ _ HM) as Mmap_f; pose proof (cm_map_Z _ _ _ _ HM) as Mmap_Z; pose proof (cm_map_S _ _ _ _ HM) as Mmap_S;
    pose proof (cm_map_P _ _ _ _ HM) as Mmap_P; pose proof (cm_map_W _ _ _ _ HM) as Mmap_W;
    unfold INF_FRAME, INF_SCRATCH in Mmap_f.
  Ltac agree_tower :=
    rewrite ?word_le_Z;
    lazymatch goal with
    | |- agree_out _ ?a ?a => apply agree_out_refl
    | |- agree_out _ _ (wbytes _ _ _) =>
        apply (agree_frame_store v C); [agree_tower | unfold INF_FRAME; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia
                                                   | unfold INF_FRAME; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia]
    end.
  Ltac grows_loop Hx :=
    lazymatch type of Hx with ?m0 ?x <> None =>
      lazymatch goal with
      | |- m0 x <> None => exact Hx
      | |- wbytes _ _ _ x <> None => apply wbytes_grows; grows_loop Hx
      end
    end.
  Ltac grows_tower := let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; grows_loop Hx.
  Ltac iframe_tower :=
    unfold iframe6, INF_FRAME; split;
    [ lazymatch goal with |- forall r o, In (r, o) saved_slots -> cell s6u_segs ?Mx (?base + o) 8 _ =>
        apply (saved_slots_bv (fun (r : reg) (o : Z) => cell s6u_segs Mx (base + o) 8 (bv_unsigned (getr (cv_R0 v) r)))) end;
      first [tower_cell | match goal with |- ?G => idtac "IFRS LEFT" G end]
    | repeat match goal with |- _ /\ _ => split end; rewrite ?Z.add_0_r; first [tower_cell | match goal with |- ?G => idtac "IFR LEFT" G end] ].

  (** pro_run's entry on a SYNC stream (its MAIN, mode <> TYPE, with the mode bound one higher), to pc6_disp *)
  Lemma sync_entry : forall s (c : icall) M,
    CMEM v s c M -> is_mode s = SYNC -> 0 <= is_bits s < 64 -> 0 <= is_hold s < 2 ^ 64 ->
    ic_avail_in c = cv_NI v - IPAD -> ic_avail_out c = cv_NO v -> ic_next_in c = IPAD -> ic_next_out c = 0 ->
    0 < cv_fa v -> 0 < cv_ff v ->
    getr (cv_R0 v) 2 = zw (cv_sp v) -> getr (cv_R0 v) 10 = zw (cv_ZP v) -> getr (cv_R0 v) 11 = zw (cv_flush v) ->
    exists R1 M1,
      msteps s6u_segs (mkst (cv_R0 v) (Z_to_bv 64 pc6_inflate) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_disp) M1 s6u_rom)
      /\ CMEM v s c M1 /\ iframe6 v M1
      /\ getr R1 2 = zw (cv_sp v - INF_FRAME) /\ getr R1 8 = zw (cv_S v) /\ getr R1 10 = zw Z_STREAM_ERROR
      /\ getr R1 3 = getr (cv_R0 v) 3 /\ getr R1 4 = getr (cv_R0 v) 4
      /\ agree_out [(cv_sp v - INF_FRAME, INF_FRAME)] M M1
      /\ (forall x, M x <> None -> M1 x <> None).
  Proof.
    intros s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11.
    open_ictx C. pose proof HM as HM0. open_cmem HM. open_zs Mzs. unfold mapped in *.
    pose proof (is6_strm _ _ _ _ Msc) as C0. cbn [q_strm] in C0. rewrite Z.add_0_r in C0. rewrite Z.add_0_r in Z0.
    unfold SYNC in Hmode.
    pose proof (is6_mode_h _ _ _ _ Msc) as C8. pose proof (is6_hold_h _ _ _ _ Msc) as C80. pose proof (is6_bits_h _ _ _ _ Msc) as C88.
    assert (P2 : getr (cv_R0 v) 2 = zw (cv_sp v - 256 + 256)) by (rewrite G2; f_equal; lia).
    assert (Hput : 0 <= ic_next_out c <= cv_NO v) by (clear - Hno CP0; lia).
    arm_symexP pro_pins ilS 90%nat [true; true; true; true; true; true; true; true; true; true; true] pro_rds
      (@nil (Z * expr)) [(45%nat, 16212); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64)] v
      (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (ic_avail_in c + IPAD) (ic_avail_out c) Z_OK)
      [is_mode s; cv_fa v; cv_ff v] NoVals F0
      (mkst (cv_R0 v) (Z_to_bv 64 pc6_inflate) M s6u_rom) R1 HR1 Hfr1 Hms1.
    all: cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
    all: try arm_side.
    all: try ub_align_side.
    all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFTS1" G end.
    replace (Z.lxor (cv_S v + 168) (-1)) with (- (cv_S v + 169)) in Hms1 by (rewrite Z.lxor_m1_r; unfold Z.lnot; lia).
    (*                the four memory facts as four sentences (was one lazymatch sentence of 9 s user); the final memory is
       named first and unfolded inside each proof *)
    lazymatch type of Hms1 with msteps _ _ (mkst _ _ ?Mx _) => set (M1 := Mx) in * end.
    assert (A1 : agree_out [(cv_sp v - INF_FRAME, INF_FRAME)] M M1) by (subst M1; unfold INF_FRAME; agree_tower).
    assert (Gr1 : forall x, M x <> None -> M1 x <> None) by (subst M1; grows_tower).
    pose proof (CMEM_agree_frame v C s c M M1 HM0 Hput A1 Gr1) as HM1.
    (*                iframe_tower's 27 cells as one sentence each (was one sentence of 10 s user) *)
    assert (HF1 : iframe6 v M1).
    { subst M1. rewrite ?szwrap32_small by (clear - Cflush; lia). rewrite Hai. clear - CS Csp CfS. unfold sep in CfS.
      unfold iframe6, INF_FRAME. split.
      2: { repeat match goal with |- _ /\ _ => split end. all: rewrite ?Z.add_0_r.
           1: tower_cell. 1: tower_cell. 1: tower_cell. 1: tower_cell. 1: tower_cell. 1: tower_cell. 1: tower_cell.
           1: tower_cell. 1: tower_cell. 1: tower_cell. 1: tower_cell. 1: tower_cell. 1: tower_cell. 1: tower_cell. }
      lazymatch goal with |- forall r o, In (r, o) saved_slots -> cell s6u_segs ?Mx (?base + o) 8 _ =>
        apply (saved_slots_bv (fun (r : reg) (o : Z) => cell s6u_segs Mx (base + o) 8 (bv_unsigned (getr (cv_R0 v) r)))) end.
      1: tower_cell. 1: tower_cell. 1: tower_cell. 1: tower_cell. 1: tower_cell. 1: tower_cell. 1: tower_cell.
      1: tower_cell. 1: tower_cell. 1: tower_cell. 1: tower_cell. 1: tower_cell. 1: tower_cell. }
    exists R1, M1. split; [subst M1; by_run Hms1|].
    split; [exact HM1|]. split; [exact HF1|].
    split; [unfold INF_FRAME; symex_reg HR1 (2%bv : reg) as Q; rewrite Q; f_equal; lia|].
    split; [symex_reg HR1 (8%bv : reg) as Q; rewrite Q; reflexivity|].
    split; [symex_reg HR1 (10%bv : reg) as Q; rewrite Q; unfold Z_STREAM_ERROR; reflexivity|].
    split; [rewrite (Hfr1 (3%bv : reg) eq_refl); reflexivity|].
    split; [rewrite (Hfr1 (4%bv : reg) eq_refl); reflexivity|].
    split; [exact A1 | exact Gr1].
  Qed.

  (** the dispatch on index 31: `lw a2,8(s11); ld a4,104(sp); add; li a4,30; bgeu a4,a2` not taken, `j pc6_ret` *)
  Lemma sync_disp : forall s c (R : bvmap 5 word) M,
    CMEM v s c M -> iframe6 v M -> is_mode s = SYNC ->
    getr R 2 = zw (cv_sp v - INF_FRAME) -> getr R 8 = zw (cv_S v) ->
    exists R2, msteps s6u_segs (mkst R (Z_to_bv 64 pc6_disp) M s6u_rom) (mkst R2 (Z_to_bv 64 pc6_ret) M s6u_rom)
      /\ (forall rg, reg_in rg [12; 14]%bv = false -> getr R2 rg = getr R rg).
  Proof.
    intros s c R M HM HF Hm G2 G27. unfold INF_FRAME in G2.
    pose proof (ic_sp _ C) as Csp. pose proof (ic_S _ C) as CS. unfold INF_FRAME, INF_SCRATCH, IMG6_TOP in Csp.
    open_cmem HM. open_frame HF. unfold mapped in *.
    pose proof (is6_mode_h _ _ _ _ Msc) as C8. unfold SYNC in Hm.
    symex s6u_segs il_sync 8%nat [false] [RVal (EVar 34%nat); RVal (ELit 18446744073709535436)]
      [(2, EVar 32%nat); (8, EVar 33%nat)] [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 31)] NoRegions
      [cv_sp v - 256; cv_S v; is_mode s] NoVals F0 F0'
      (mkst R (Z_to_bv 64 pc6_disp) M s6u_rom) R1 HR1 Hfr1 Hms1.
    all: try first [lia | symex_auto; fail].
    all: try (rewrite Hm; reflexivity).   (* the not-taken bgeu: 30 < 31 *)
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTD" G end.
    exists R1. split; [by_run Hms1 | exact Hfr1].
  Qed.

  (**       's statement (      ), verbatim *)
  Lemma sync_call6 : forall s (c : icall) M,
    CMEM v s c M -> is_mode s = SYNC -> 0 <= is_bits s < 64 -> 0 <= is_hold s < 2 ^ 64 ->
    ic_avail_in c = cv_NI v - IPAD -> ic_avail_out c = cv_NO v -> ic_next_in c = IPAD -> ic_next_out c = 0 ->
    0 < cv_fa v -> 0 < cv_ff v ->
    getr (cv_R0 v) 2 = zw (cv_sp v) -> getr (cv_R0 v) 10 = zw (cv_ZP v) -> getr (cv_R0 v) 11 = zw (cv_flush v) ->
    exists R' M',
      msteps s6u_segs (mkst (cv_R0 v) (Z_to_bv 64 pc6_inflate) M s6u_rom) (mkst R' (getr (cv_R0 v) 1) M' s6u_rom)
      /\ getr R' 10 = zw Z_STREAM_ERROR /\ getr R' 2 = zw (cv_sp v)
      /\ (forall rg : reg, In rg [1; 18; 9; 19; 20; 21; 22; 25; 24; 23; 26; 27; 8]%bv -> getr R' rg = getr (cv_R0 v) rg)   (*        (the lift's SYNC case, 10-30): + ra, as epi_run keeps it *)
      /\ getr R' 3 = getr (cv_R0 v) 3 /\ getr R' 4 = getr (cv_R0 v) 4
      /\ (forall x, M x <> None -> M' x <> None)
      /\ (forall x : word, ~ (cv_sp v - INF_FRAME - INF_SCRATCH <= bv_unsigned x < cv_sp v) -> M' x = M x).
  Proof.
    intros s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11.
    destruct (sync_entry s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11)
      as (R1 & M1 & Hms1 & HM1 & HF1 & Q2 & Q27 & Q10 & Q3 & Q4 & AG1 & Gr1).
    destruct (sync_disp s c R1 M1 HM1 HF1 Hmode Q2 Q27) as (R2 & Hms2 & Hfr2).
    destruct (epi_run v C R2 M1 Z_STREAM_ERROR HF1 ltac:(rewrite (Hfr2 (2%bv : reg) eq_refl); exact Q2)
                ltac:(rewrite (Hfr2 (10%bv : reg) eq_refl); exact Q10))
      as (R' & Hms3 & A10 & A2 & Asv & A3 & A4).
    exists R', M1.
    split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
    split; [exact A10|]. split; [exact A2|]. split; [intros rg Hrg; apply Asv; cbn [In] in Hrg |- *; tauto|].
    split; [rewrite A3, (Hfr2 (3%bv : reg) eq_refl); exact Q3|].
    split; [rewrite A4, (Hfr2 (4%bv : reg) eq_refl); exact Q4|].
    split; [exact Gr1|].
    intros x Hx. apply AG1. intros [Hin|Hin]; [| exact Hin]. cbn in Hin. unfold INF_FRAME, INF_SCRATCH in *. lia.
  Qed.
End Sync.
End FXG.
