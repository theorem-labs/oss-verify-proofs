(**         (dulift-5 on P, 10-30): the P twin of g-residue's /       's                (        ): a whole inflate()
    call on a stream whose mode is SYNC, on the plain image. The machine runs Infl6p.pro_run's entry (every check
    passes, mode <> TYPE: its second branch, with the mode bound one higher) to the jump table at +0x174; the range
    check there (`add a2,a2,t6; bgeu t4,a2`, t6 = -16180, t4 = 30) sends index 31 (SYNC) to `j pc6p_ret` with s4 still
    -2 (loaded at +0x38); the epilogue is Infl6p's Infl6A.epi_run, which moves s4 to a0. Memory changes only in the
    224-byte frame. *)
(*             (              ,      speed fix,           ; statements unchanged, proof text only): step 1 cleanup ::=
   idtac (local); each symbolic run with symex's five side conditions in separate sentences (text-local symex_open /
   ob_* / arm_symexP_open / arm_symex_open, the form of          's Ifw1         ;                  (a)); fb goals by
   ob_fbq (context-free closers first); Section lemmas pinned Proof using (their arity as built in      ). *)
From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import Infl6p.
Import InflLv Infl6A.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(*      (           , the method of          's Ifw1         ): SymEx2Tac.symex with its five side-condition assertions left
   OPEN as goals 1-5 (scs, pins, vb, fb, sok); the main branch (symex_sound, R HR Hfr Hms) is finished in the same sentence.
   ob_sc .. ob_sok are the tactics symex runs in those assert branches, word for word; a caller proves them in separate
   sentences, last goal first. arm_symexP_open / arm_symex_open are InflArmLib6p.arm_symexP / arm_symex word for word over
   symex_open. The engine is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let fbv := eval vm_compute in (c_fb C) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac ob_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
(* ob_sok_a / ob_sok_b0 / ob_sok_b: ob_sok in parts (         's Ifw1 split; b0 = b up to its lia steps). ob_fbq: ob_fb with
   two context-free closers tried first (SymEx2Tac.F0 is the constant 0; famA's bmod / hmod / wmod ranges, the lemmas
   InflArmLib6p.fam_side applies); without them each such goal paid several failing whole-context lia calls before
   arm_side's fam_side closed it (InflHdHd3p: 4.3 s -> under 0.8 s per run). *)
Local Ltac ob_sok_a :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac ob_sok_b0 :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac ob_sok_b :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_fbq :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; cbv [F0]; split; [apply Z.le_refl | reflexivity]);
  try (intros; cbn [famA]; first [ apply bmod_range | apply hmod_range | apply wmod_range ]);
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac arm_symexP_open P C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  let pins := eval vm_compute in (P ++ xpins) in
  let vb := eval vm_compute in (arm_vb ++ xvb) in
  let pv := eval cbn [arm_pvals app] in (arm_pvals v r ++ xvals) in
  symex_open DPImg.psegs C fuel dirs rds pins vb NoRegions pv rvals Fam F0' ms R HR Hfr Hms.
Local Ltac arm_symex_open C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  arm_symexP_open arm_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms.
Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
  Local Ltac ifrs_cell := first [tower_cell | match goal with |- ?G => idtac "IFRS LEFT" G end].
  Local Ltac ifr_cell := first [tower_cell | match goal with |- ?G => idtac "IFR LEFT" G end].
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
  Proof using C.
    intros s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11.
    open_ictx C. pose proof HM as HM0. open_cmem HM. open_zs Mzs. unfold mapped in *.
    pose proof (is6p_strm_h _ _ _ _ Msc) as C0. cbn [q_strm] in C0. rewrite Z.add_0_r in C0. rewrite Z.add_0_r in Z0.
    unfold SYNC in Hmode.
    pose proof (is6p_mode_h _ _ _ _ Msc) as C8. pose proof (is6p_hold_h _ _ _ _ Msc) as C80. pose proof (is6p_bits_h _ _ _ _ Msc) as C88.
    assert (P2 : getr (cv_R0 v) 2 = zw (cv_sp v - 224 + 224)) by (rewrite G2; f_equal; lia).
    assert (Hput : 0 <= ic_next_out c <= cv_NO v) by (clear - Hno CP0; lia).
    arm_symexP_open pro_pins ilP 80%nat [true; true; true; true; true; true; true; false; true] pro_rds
      (@nil (Z * expr)) [(45%nat, 16212); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64)] v
      (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (ic_avail_in c + IPAD) (ic_avail_out c) Z_OK)
      [is_mode s; cv_fa v; cv_ff v] NoVals F0
      (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) R1 HR1 Hfr1 Hms1.
    (*       the run's 30 stack-region goals (ob_sok_a puts them at 5..34) in three range sentences, last range first (ob_sok
       was one 4.3 s sentence); ob_sok_b word for word *)
    5: ob_sok_a. 25-34: ob_sok_b. 15-24: ob_sok_b. 5-14: ob_sok_b.
    all: match goal with |- rg_goal _ _ _ _ => idtac "SOK LEFT" | |- _ => idtac end.
    4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
    all: try arm_side.
    all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFTS1" G end.
    (*                  the one lazymatch sentence cut into sentences (same steps, M1 named first, unfolded inside each tower) *)
    lazymatch type of Hms1 with msteps _ _ (mkst _ _ ?Mx _) => set (M1 := Mx) in * end.
    assert (A1 : agree_out [(cv_sp v - INF_FRAME, INF_FRAME)] M M1) by (unfold M1, INF_FRAME; agree_tower).
    assert (Gr1 : forall x, M x <> None -> M1 x <> None) by (unfold M1; grows_tower).
    pose proof (CMEM_agree_frame v C s c M M1 HM0 Hput A1 Gr1) as HM1.
    (*       iframe_tower's 25 cells (13 saved slots + 12 frame words) in range sentences, last range first (was one 7.5 s
       sentence); the steps are iframe_tower's, word for word *)
    assert (HF1 : iframe6p v M1).
    { unfold M1; rewrite ?szwrap32_small by (clear - Cflush; lia); rewrite Hai; clear - CS Csp CfS; unfold sep in CfS.
      unfold iframe6p, INF_FRAME; split.
      - lazymatch goal with |- forall r o, In (r, o) saved_slots -> cell DPImg.psegs ?Mx (?base + o) 8 _ =>
          apply (saved_slots_bv (fun (r : reg) (o : Z) => cell DPImg.psegs Mx (base + o) 8 (bv_unsigned (getr (cv_R0 v) r)))) end.
        10-13: ifrs_cell. 7-9: ifrs_cell. 4-6: ifrs_cell. 1-3: ifrs_cell.
      - repeat match goal with |- _ /\ _ => split end; rewrite ?Z.add_0_r.
        10-12: ifr_cell. 7-9: ifr_cell. 4-6: ifr_cell. 1-3: ifr_cell. }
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
  Proof using.
    intros R M G12 G31 G29. unfold SYNC in G12.
    symex_open DPImg.psegs il_syncp 8%nat [false] (@nil (option expr))
      [(12, ELit 16211); (31, ELit (-16180)); (29, ELit 30)] (@nil (nat * Z)) NoRegions (@nil Z) NoVals F0 F0'
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x174))) M s6p_rom) R2 HR2 Hfr2 Hms2.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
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
  Proof using C.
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
