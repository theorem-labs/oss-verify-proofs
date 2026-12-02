(**         (dulift-5 on P, 10-30): the P twin of g-residue's /       's                (        ): a whole inflate()
    call on a stream whose mode is SYNC, on the plain image. The machine runs Infl6p.pro_run's entry (every check
    passes, mode <> TYPE: its second branch, with the mode bound one higher) to the jump table at +0x174; the range
    check there (`add a2,a2,t6; bgeu t4,a2`, t6 = -16180, t4 = 30) sends index 31 (SYNC) to `j pc6p_ret` with s4 still
    -2 (loaded at +0x38); the epilogue is Infl6p's Infl6A.epi_run, which moves s4 to a0. Memory changes only in the
    224-byte frame. *)
From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvKit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateGarb.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvLoop.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import CatExec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import CatSim.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import SeqExec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Tac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvApi.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvCall.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import HarnessKit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import Infl6p.
Import InflLv Infl6A.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(** the jump table's out-of-range exit: + 0x174 to pc6p_ret *)
Definition il_syncp : cfg := CFG [] [] [] [pc6p_ret] [].

Section Sync.
  Variable v : icv.
  Hypothesis C : ictx v.

  (* Infl6p's Infl6A Section-local tactics, re-stated over this Section's v / C *)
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
    unfold iframe6p, INF_FRAME; split;
    [ lazymatch goal with |- forall r o, In (r, o) saved_slots -> cell DPImg.psegs ?Mx (?base + o) 8 _ =>
        apply (saved_slots_bv (fun (r : reg) (o : Z) => cell DPImg.psegs Mx (base + o) 8 (bv_unsigned (getr (cv_R0 v) r)))) end;
      first [tower_cell | match goal with |- ?G => idtac "IFRS LEFT" G end]
    | repeat match goal with |- _ /\ _ => split end; rewrite ?Z.add_0_r; first [tower_cell | match goal with |- ?G => idtac "IFR LEFT" G end] ].

  (** pro_run's entry on a SYNC stream (its mode <> TYPE branch, with the mode bound one higher), to the jump table *)
  Lemma sync_entry : forall s (c : icall) M,
    CMEM v s c M -> is_mode s = SYNC -> 0 <= is_bits s < 64 -> 0 <= is_hold s < 2 ^ 64 ->
    ic_avail_in c = cv_NI v - IPAD -> ic_avail_out c = cv_NO v -> ic_next_in c = IPAD -> ic_next_out c = 0 ->
    0 < cv_fa v -> 0 < cv_ff v ->
    getr (cv_R0 v) 2 = zw (cv_sp v) -> getr (cv_R0 v) 10 = zw (cv_ZP v) -> getr (cv_R0 v) 11 = zw (cv_flush v) ->
    exists R1 M1,
      msteps DPImg.psegs (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x174))) M1 s6p_rom)
      /\ CMEM v s c M1 /\ iframe6p v M1
      /\ getr R1 2 = zw (cv_sp v - INF_FRAME) /\ getr R1 21 = zw Z_STREAM_ERROR
      /\ getr R1 12 = zw SYNC /\ getr R1 31 = zw (-16180) /\ getr R1 29 = zw 30
      /\ getr R1 3 = getr (cv_R0 v) 3 /\ getr R1 4 = getr (cv_R0 v) 4
      /\ agree_out [(cv_sp v - INF_FRAME, INF_FRAME)] M M1
      /\ (forall x, M x <> None -> M1 x <> None).
  Proof.
    intros s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11.
    open_ictx C. pose proof HM as HM0. open_cmem HM. open_zs Mzs. unfold mapped in *.
    pose proof (is6p_strm_h _ _ _ _ Msc) as C0. cbn [q_strm] in C0. rewrite Z.add_0_r in C0. rewrite Z.add_0_r in Z0.
    unfold SYNC in Hmode.
    pose proof (is6p_mode_h _ _ _ _ Msc) as C8. pose proof (is6p_hold_h _ _ _ _ Msc) as C80. pose proof (is6p_bits_h _ _ _ _ Msc) as C88.
    assert (P2 : getr (cv_R0 v) 2 = zw (cv_sp v - 224 + 224)) by (rewrite G2; f_equal; lia).
    assert (Hput : 0 <= ic_next_out c <= cv_NO v) by (clear - Hno CP0; lia).
    arm_symexP pro_pins ilP 80%nat [true; true; true; true; true; true; true; false; true] pro_rds
      (@nil (Z * expr)) [(45%nat, 16212); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64)] v
      (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (ic_avail_in c + IPAD) (ic_avail_out c) Z_OK)
      [is_mode s; cv_fa v; cv_ff v] NoVals F0
      (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) R1 HR1 Hfr1 Hms1.
    all: cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
    all: try arm_side.
    all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFTS1" G end.
    (*                  the one lazymatch sentence cut into sentences (same steps, M1 named first, unfolded inside each tower) *)
    lazymatch type of Hms1 with msteps _ _ (mkst _ _ ?Mx _) => set (M1 := Mx) in * end.
    assert (A1 : agree_out [(cv_sp v - INF_FRAME, INF_FRAME)] M M1) by (unfold M1, INF_FRAME; agree_tower).
    assert (Gr1 : forall x, M x <> None -> M1 x <> None) by (unfold M1; grows_tower).
    pose proof (CMEM_agree_frame v C s c M M1 HM0 Hput A1 Gr1) as HM1.
    assert (HF1 : iframe6p v M1)
      by (unfold M1; rewrite ?szwrap32_small by (clear - Cflush; lia); rewrite Hai; clear - CS Csp CfS; unfold sep in CfS; iframe_tower).
    exists R1, M1. split; [subst M1; by_run Hms1|].
    split; [exact HM1|]. split; [exact HF1|].
    split; [unfold INF_FRAME; symex_reg HR1 (2%bv : reg) as Q; rewrite Q; f_equal; lia|].
    split; [symex_reg HR1 (21%bv : reg) as Q; rewrite Q; unfold Z_STREAM_ERROR; first [reflexivity | apply zw_mod | f_equal; lia]|].
    split; [symex_reg HR1 (12%bv : reg) as Q; rewrite Q; unfold SYNC; first [rewrite Hmode; reflexivity | f_equal; lia]|].
    split; [symex_reg HR1 (31%bv : reg) as Q; exact Q|].
    split; [symex_reg HR1 (29%bv : reg) as Q; exact Q|].
    split; [rewrite (Hfr1 (3%bv : reg) eq_refl); reflexivity|].
    split; [rewrite (Hfr1 (4%bv : reg) eq_refl); reflexivity|].
    split; [exact A1 | exact Gr1].
  Qed.

  (** the jump table on index 31: `add a2,a2,t6; bgeu t4,a2` not taken (30 < 31), `j pc6p_ret` *)
  Lemma sync_disp : forall (R : bvmap 5 word) M,
    getr R 12 = zw SYNC -> getr R 31 = zw (-16180) -> getr R 29 = zw 30 ->
    exists R2, msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x174))) M s6p_rom) (mkst R2 (Z_to_bv 64 pc6p_ret) M s6p_rom)
      /\ (forall rg, reg_in rg [12]%bv = false -> getr R2 rg = getr R rg).
  Proof.
    intros R M G12 G31 G29. unfold SYNC in G12.
    symex DPImg.psegs il_syncp 8%nat [false] (@nil (option expr))
      [(12, ELit 16211); (31, ELit (-16180)); (29, ELit 30)] (@nil (nat * Z)) NoRegions (@nil Z) NoVals F0 F0'
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x174))) M s6p_rom) R2 HR2 Hfr2 Hms2.
    all: try first [lia | symex_auto; fail].
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTD" G end.
    exists R2. split; [by_run Hms2 | exact Hfr2].
  Qed.

  (**       's statement (      , + ra 10-30) on P: the J6U text with P's machine *)
  Lemma sync_call6 : forall s (c : icall) M,
    CMEM v s c M -> is_mode s = SYNC -> 0 <= is_bits s < 64 -> 0 <= is_hold s < 2 ^ 64 ->
    ic_avail_in c = cv_NI v - IPAD -> ic_avail_out c = cv_NO v -> ic_next_in c = IPAD -> ic_next_out c = 0 ->
    0 < cv_fa v -> 0 < cv_ff v ->
    getr (cv_R0 v) 2 = zw (cv_sp v) -> getr (cv_R0 v) 10 = zw (cv_ZP v) -> getr (cv_R0 v) 11 = zw (cv_flush v) ->
    exists R' M',
      msteps DPImg.psegs (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) (mkst R' (getr (cv_R0 v) 1) M' s6p_rom)
      /\ getr R' 10 = zw Z_STREAM_ERROR /\ getr R' 2 = zw (cv_sp v)
      /\ (forall rg : reg, In rg [1; 9; 18; 19; 20; 21; 22; 23; 24; 25; 8; 27; 26]%bv -> getr R' rg = getr (cv_R0 v) rg)
      /\ getr R' 3 = getr (cv_R0 v) 3 /\ getr R' 4 = getr (cv_R0 v) 4
      /\ (forall x, M x <> None -> M' x <> None)
      /\ (forall x : word, ~ (cv_sp v - INF_FRAME - INF_SCRATCH <= bv_unsigned x < cv_sp v) -> M' x = M x).
  Proof.
    intros s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11.
    destruct (sync_entry s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11)
      as (R1 & M1 & Hms1 & HM1 & HF1 & Q2 & Q20 & Q12 & Q31 & Q29 & Q3 & Q4 & AG1 & Gr1).
    destruct (sync_disp R1 M1 Q12 Q31 Q29) as (R2 & Hms2 & Hfr2).
    destruct (epi_run v C R2 M1 Z_STREAM_ERROR HF1 ltac:(rewrite (Hfr2 (2%bv : reg) eq_refl); exact Q2)
                ltac:(rewrite (Hfr2 (21%bv : reg) eq_refl); exact Q20))
      as (R' & Hms3 & A10 & A2 & Asv & A3 & A4).
    exists R', M1.
    split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
    split; [exact A10|]. split; [exact A2|]. split; [exact Asv|].
    split; [rewrite A3, (Hfr2 (3%bv : reg) eq_refl); exact Q3|].
    split; [rewrite A4, (Hfr2 (4%bv : reg) eq_refl); exact Q4|].
    split; [exact Gr1|].
    intros x Hx. apply AG1. intros [Hin|Hin]; [| exact Hin]. cbn in Hin. unfold INF_FRAME, INF_SCRATCH in *. lia.
  Qed.
End Sync.
End FXG.
