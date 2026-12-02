(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET r5 (                         ,                  ; retarget_r5 +            ,           TOOLS         ), the
   ROW kit of AU_S10_SRE's S0:
   - line_shz_s0 / line_win_s0 / line_shz0_s0: the AU fake frame's line at F + 1264 and its shadow run at shadow_of F + 141
     (11-15: F + 816, + 85), as ASpInv.fkprivA states it;
   - pfx_of_penv: the prefix "-+   0X0x" is AU PenvA's (addr! (AddrAU.sec_rodata_lo + 0x8e8)), by content (11-15:        );
   -      penvA_rng_of_fpA, disjoint_from_subS, penvA_m_munch are NOT restated (AU homes in ASpKitB, the image values
     retargeted and approved there); retarget_r5's REVIEW lines l.261-263 were in penvA_m_munch's statement. *)
(* s5 (      ,                 ),           , the delivered 17b Both image: HAND EDITION s5-r0 of the moved twin
                                                                                                                   
         at 17b (the move wrote that), so its shadow is            and the shadow of its last byte            (the
   text held            /           , the shadows of the patched address      ): l.343 (the statement of the local
   lemma) and l.347. Nothing else differs. *)
(* g-residue (               ),           ;                        (a copy of       's s3g_twin         , with Require join / split and the body's whole paths): the both twin of                  (md5         ): rule 2; split partly twinned statements (DUA: Both:DAImg | shared:ModelA | Both:ShadowA ShadowWrA LayoutA; DslSpec: shared:VmCells | Both:PenvA); body whole paths to twinned texts given `Both.`: AsanW.F_syscalls 2, AsanW.MonadF 1, D6A.Segs6a 3; `       ` -> `       ` at l.330; `       ` -> `       ` at l.254; `        ` -> `        ` at l.252; `        ` -> `        ` at l.253; `        ` -> `        ` at l.253; `       ` -> `       ` at l.252; `     ` -> `     ` at l.346; `          ` -> `          ` at l.342, 346; `          ` -> `          ` at l.346. *)
(* reloc14 1b2cfd93be4936c86c1bb75a75ef54af *)
(*        (the ASan spine's second seat, S0 / U0 / VOP): the fragment-side kit.
   - keeps over PStateA (Common/Keeps' StdoutKeeps for PState, restated): stdout_fwritex keeps the heap state;
   - implS_tallA / implMDA_keepsA: a kept field rides into an implMDA post; implMDA_liftPA: a bare liftP;
   - penvA_rng_of_fpA: fpA's image-shadow range holds DslSpec/PenvA's footprint facts; astr_ok_of_mem;
   - V's cells around the summary's memset (VAT split at V + 176 / V + 192, and the join after it), and the eight
     counters the summary reads. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem InitMem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpKitB.   (*                     homes (disjoint_from_subA, penvA_m_munchA) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Keeps Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AProto. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeSnp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.

(** ** stdout's model actions keep everything but the stdout state *)
Section KeepsA.
  Context {B : Type} (f : PStateA -> B).
  Hypothesis FSO : forall v s, f (set_so_psa v s) = f s.

  Lemma upd_so_kA : forall g, Keeps.keeps f (upd_so psa_so set_so_psa g).
  Proof. intros g. unfold upd_so. apply Keeps.keeps_upd. intros s. apply FSO. Qed.
  Lemma rd_so_kA : Keeps.keeps f (rd_so (St:=PStateA) psa_so).
  Proof. unfold rd_so. Keeps.keeps_tac. Qed.
  Lemma stdio_write_loop_kA : forall fuel fd iov, Keeps.keeps f (stdio_write_loop (St:=PStateA) fuel fd iov).
  Proof. induction fuel as [|fuel IH]; intros fd iov; cbn; Keeps.keeps_tac. Qed.
  Lemma stdio_write_kA : forall fd buf s, Keeps.keeps f (stdio_write (St:=PStateA) fd buf s).
  Proof. intros fd buf s. unfold stdio_write. pose proof stdio_write_loop_kA. Keeps.keeps_tac. Qed.
  Lemma stdout_stdio_write_kA : forall s, Keeps.keeps f (stdout_stdio_write psa_so set_so_psa s).
  Proof. intros s. unfold stdout_stdio_write. pose proof rd_so_kA. pose proof upd_so_kA. pose proof stdio_write_kA. Keeps.keeps_tac. Qed.
  Lemma stdout_writefn_kA : forall s, Keeps.keeps f (stdout_writefn psa_so set_so_psa s).
  Proof.
    intros s. unfold stdout_writefn. pose proof rd_so_kA. pose proof upd_so_kA. pose proof stdout_stdio_write_kA. Keeps.keeps_tac.
  Qed.
  Lemma stdout_towrite_kA : Keeps.keeps f (stdout_towrite psa_so set_so_psa).
  Proof. unfold stdout_towrite. apply upd_so_kA. Qed.
  Lemma stdout_fwritex_kA : forall s, Keeps.keeps f (stdout_fwritex psa_so set_so_psa s).
  Proof.
    intros s. unfold stdout_fwritex. pose proof rd_so_kA. pose proof upd_so_kA. pose proof stdout_writefn_kA.
    pose proof stdout_towrite_kA. Keeps.keeps_tac.
  Qed.
End KeepsA.

Section ImplKit.
  Context {rc : runConstT}.

  Lemma implS_tallA : forall {R} RNG (t : itree node (exc R)) (P : R -> Prop) (Q : R -> footprint -> machine_state -> Prop) ms,
    AProto.implS psegs RNG t (ITreeAU2.epostF Q) ms -> Keeps.tall P t ->
    AProto.implS psegs RNG t (ITreeAU2.epostF (fun r RNG' ms' => Q r RNG' ms' /\ P r)) ms.
  Proof.
    intros R RNG t. revert RNG. induction t as [[|r]|n k IH]; cbn; intros RNG P Q ms H HP.
    - exact H.
    - eapply ExecF.evtF_mono; [exact H|]. intros ms' HQ. split; [exact HQ| exact HP].
    - eapply ExecF.evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp RNG' HF. apply IH; [apply Hk; exact HF| apply HP].
  Qed.

  Lemma implMDA_keepsA : forall {A B} (f : PStateA -> B) RNG (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PStateA A) s Q ms,
    ImplA.implMDA RNG c s Q ms -> Keeps.keeps f c ->
    ImplA.implMDA RNG c s (fun a s' RNG' ms' => Q a s' RNG' ms' /\ f s' = f s) ms.
  Proof.
    intros A B f RNG c s Q ms H K. unfold ImplA.implMDA in *.
    eapply ITreeAU2.implF_epost_mono; [eapply implS_tallA; [exact H| apply K]|].
    cbn. intros [a s'] RNG' ms' [HQ E]. split; [exact HQ| exact E].
  Qed.

  (** a model action lifted into the D-state monad at the end of a fragment *)
  Lemma implMDA_liftPA : forall {A X} RNG (ma : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PStateA A) (d : X) s
      (Q1 : A -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    ImplA.implMDA RNG ma s Q1 ms ->
    (forall a s' RNG' ms', Q1 a s' RNG' ms' -> ExecF.evtF psegs RNG' (Q (a, d) s' RNG') ms') ->
    ImplA.implMDA RNG (fun s0 => mbind ma (fun a => mret (a, d)) s0) s Q ms.
  Proof.
    intros A X RNG ma d s Q1 Q ms H K.
    eapply (ImplAKit.implMDA_bind RNG ma (fun a => mret (a, d)) s Q1); [exact H|].
    intros a s' RNG' ms' HQ. apply ImplAKit.implMDA_ret. apply K. exact HQ.
  Qed.

  (*     (              ): the 11-15 penvA_rng_of_fpA is NOT restated here; its AU home is
     D17b/DUAU/Tr2/Sp/ASpKitB.penvA_rng_of_fpA (           ,             ). *)

  Lemma astr_ok_of_mem : forall RNG m a s,
    astr_memA m a s -> CalleeF6a.win_shad_rng RNG a (zlength s + 1) -> CalleeSnp6a.astr_ok RNG m a s.
  Proof.
    intros RNG m a s (B & FA & A0 & AH & U & AW) WS. unfold CalleeSnp6a.astr_ok, CalleeSnp6a.A6A_RO_HI.
    repeat (split; [assumption|]). exact WS.
  Qed.

  (** a string of the table, both halves *)
  Lemma penvA_astr : forall RNG m a s, penvA_m m -> penvA_rng RNG -> In (a, s) A_SPINE_STRS -> CalleeSnp6a.astr_ok RNG m a s.
  Proof.
    intros RNG m a s (_ & _ & _ & SM) (_ & SR) IN. apply astr_ok_of_mem.
    - rewrite Forall_forall in SM. exact (SM (a, s) IN).
    - rewrite Forall_forall in SR. exact (SR (a, s) IN).
  Qed.
End ImplKit.

(** ** V's cells around the summary *)
Section VKit.
  Context {rc : runConstT}.
  Local Notation mem := (word -> option byte).

  Lemma rw_cells_skipS : forall m A cs k, rw_cells psegs m A cs ->
    rw_cells psegs m (A + Z.of_nat (cells_size (firstn k cs))) (skipn k cs).
  Proof. intros m A cs k H. rewrite <- (firstn_skipn k cs) in H. apply Stdio_pure.rw_cells_app in H. exact (proj2 H). Qed.
  Lemma rw_cells_takeS : forall m A cs k, rw_cells psegs m A cs -> rw_cells psegs m A (firstn k cs).
  Proof. intros m A cs k H. rewrite <- (firstn_skipn k cs) in H. apply Stdio_pure.rw_cells_app in H. exact (proj1 H). Qed.

  (** V = the first 25 cells (offsets 0 .. 176), arena and live (176 .. 192), the handles and the rest (192 .. 648) *)
  Lemma VAT_split_s0 : forall (m : mem) V c, VAT psegs m V c ->
    rw_cells psegs m V (firstn 25 (vcells_lo c))
    /\ rw_cells psegs m (V + 176) [CB 16 (cells_bytes [C8 (Z_to_bv 64 (mv_arena c)); C8 (Z_to_bv 64 (mv_live c))])]
    /\ rw_cells psegs m (V + 192) (CB 384 (hbytes (mv_h c)) :: vcells_hi c).
  Proof.
    intros m V c H. unfold VAT, vcells in H.
    split; [| split].
    - pose proof (rw_cells_takeS _ _ _ 25 H) as H1. unfold vcells_lo in H1 |- *. cbn [firstn app] in H1 |- *. exact H1.
    - pose proof (rw_cells_takeS _ _ _ 2 (rw_cells_skipS _ _ _ 25 H)) as H1. unfold vcells_lo in H1.
      cbn [firstn skipn app cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1.
      eapply Stdio_pure.rw_cells_recast; [exact H1| | |].
      + cbn [cells_wf cell_wf cells_bytes cbytes]. split; [rewrite app_nil_r, app_length, !length_le8; reflexivity| exact I].
      + cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
      + reflexivity.
    - pose proof (rw_cells_skipS _ _ _ 27 H) as H1. unfold vcells_lo in H1.
      cbn [firstn skipn app cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1. exact H1.
  Qed.

  Lemma VAT_join_s0 : forall (m : mem) V c,
    rw_cells psegs m V (firstn 25 (vcells_lo c)) ->
    rw_cells psegs m (V + 176) [CB 16 (repeat (Z_to_bv 8 0) 16)] ->
    rw_cells psegs m (V + 192) (CB 384 (hbytes (mv_h c)) :: vcells_hi c) ->
    VAT psegs m V (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_arena c 0 0).
  Proof.
    intros m V c H1 H2 H3. unfold VAT, vcells.
    assert (E : vcells_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_arena c 0 0) = firstn 25 (vcells_lo c) ++ [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)])
      by (unfold vcells_lo, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_arena; cbn [firstn app mv_arena mv_live]; reflexivity).
    replace (hbytes (mv_h c)) with (hbytes (mv_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_arena c 0 0))) in H3 by reflexivity.
    replace (vcells_hi c) with (vcells_hi (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_arena c 0 0)) in H3 by reflexivity.
    rewrite E, <- app_assoc. apply Stdio_pure.rw_cells_app. split; [exact H1|].
    apply Stdio_pure.rw_cells_app. split.
    - unfold vcells_lo in H2 |- *. cbn [firstn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H2 |- *.
      eapply Stdio_pure.rw_cells_recast; [exact H2| cbn; repeat split| |reflexivity].
      vm_compute. reflexivity.
    - unfold vcells_lo. cbn [firstn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ app].
      replace (V + 176 + 16) with (V + 192) by lia. exact H3.
  Qed.

  (** the eight counters the summary reads *)
  Lemma vlo_fields_s0 : forall (m : mem) V c, rw_cells psegs m V (firstn 25 (vcells_lo c)) ->
    rw_cells psegs m (V + 80) [C8 (Z_to_bv 64 (mv_steps c))] /\ rw_cells psegs m (V + 88) [C8 (Z_to_bv 64 (mv_n_ok c))]
    /\ rw_cells psegs m (V + 96) [C8 (Z_to_bv 64 (mv_n_liberr c))] /\ rw_cells psegs m (V + 104) [C8 (Z_to_bv 64 (mv_n_skip c))]
    /\ rw_cells psegs m (V + 120) [C8 (Z_to_bv 64 (mv_n_chk c))] /\ rw_cells psegs m (V + 128) [C8 (Z_to_bv 64 (mv_n_fail c))]
    /\ rw_cells psegs m (V + 144) [C8 (Z_to_bv 64 (mv_out_bytes c))] /\ rw_cells psegs m (V + 160) [C8 (Z_to_bv 64 (mv_digest c))].
  Proof.
    intros m V c H. unfold vcells_lo in H. cbn [firstn] in H.
    pose proof (fun k => rw_cells_takeS _ _ _ 1 (rw_cells_skipS _ _ _ k H)) as FLD.
    pose proof (FLD 11%nat) as H11. pose proof (FLD 12%nat) as H12. pose proof (FLD 13%nat) as H13.
    pose proof (FLD 14%nat) as H14. pose proof (FLD 17%nat) as H17. pose proof (FLD 18%nat) as H18.
    pose proof (FLD 21%nat) as H21. pose proof (FLD 23%nat) as H23.
    cbn [firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H11, H12, H13, H14, H17, H18, H21, H23.
    split; [exact H11|]. split; [exact H12|]. split; [exact H13|]. split; [exact H14|].
    split; [exact H17|]. split; [exact H18|]. split; [exact H21| exact H23].
  Qed.

  (* RETARGET r5 (              , AU_S10_SRE): the AU fake frame (ASpInv.fkprivA, ASpFrame.A_TR_LINE) puts the line at
     F + 1264 (11-15: F + 816) and its shadow run (f2 x17, the line's 30 bytes, f3 x8) at shadow_of F + 141 (11-15: + 85);
     the AU code's stores are sb ..,158(s7) .. 187(s7) (target_run+0x3bb4 .. +0x3c28 and +0x3cc8 .. +0x3d3c). *)
  (** the line buffer's shadow (fr + 1264, 240 bytes: shadow bytes 158 .. 187 of the frame's shadow) *)
  Lemma line_shz_s0 : forall (m : mem) fr, 0 <= fr -> fr mod 8 = 0 -> fr + 2048 <= 2^47 ->
    rw_cells psegs m (shadow_of fr + 141) (map (fun v => C1 (Z_to_bv 8 v)) (repeat 0xf2 17 ++ repeat 0 30 ++ repeat 0xf3 8)) ->
    shz psegs m (fr + 1264) 240.
  Proof.
    intros m fr F0 F8 FB H. apply shz0_shz; [lia| lia|]. unfold shz0.
    assert (N : nshz (fr + 1264) 240 = 30%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((fr + 1264 + 240 - 1) / 8 - (fr + 1264) / 8 + 1) with 30 by (Z.div_mod_to_equations; lia). reflexivity. }
    rewrite N. replace (shadow_of (fr + 1264)) with (shadow_of fr + 141 + 17)
      by (rewrite !A_minvA.shadow_of_div; Z.div_mod_to_equations; lia).
    pose proof (rw_cells_takeS _ _ _ 30 (rw_cells_skipS _ _ _ 17 H)) as H1.
    cbn [map repeat app firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ H1) as B.
    cbn [cells_bytes cbytes app] in B. unfold u8ro. exact B.
  Qed.

  Lemma wr_at_subS : forall (m : mem) a n a' n', wr_at psegs m a n -> a <= a' -> a' + n' <= a + n -> wr_at psegs m a' n'.
  Proof.
    intros m a n a' n' (Ha & Hn & H) H1 H2. split; [lia|]. split; [lia|]. intros i Hi.
    replace (a' + i) with (a + (a' - a + i)) by lia. apply H. lia.
  Qed.

  (** the line buffer's 64-aligned shadow window lies in the frame's shadow cells 141 .. 195 (AU; 11-15: 85 .. 140) *)
  Lemma line_win_s0 : forall (m : mem) fr cs, fr mod 32 = 0 -> amem_rng fr 2048 -> cells_size cs = 55%nat ->
    rw_cells psegs m (shadow_of fr + 141) cs -> Callee6a.asan_win m (fr + 1264) 240.
  Proof.
    intros m fr cs F32 FA CS (_ & WR). rewrite CS in WR. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in WR.
    pose proof FA as FA'. unfold amem_rng, SHB, HIGHMEM_LO in FA'.
    unfold Callee6a.asan_win. split; [unfold amem_rng, SHB, HIGHMEM_LO; lia|]. split; [lia|].
    exists (64 * ((fr + 1264) / 64)), (64 * ((fr + 1264 + 240 + 63) / 64)).
    split; [rewrite Z.mul_comm; apply Z_mod_mult|]. split; [rewrite Z.mul_comm; apply Z_mod_mult|].
    split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs. unfold shw.
    eapply wr_at_subS; [exact WR| |];
      rewrite ?A_minvA.nshz_val by (Z.div_mod_to_equations; lia); rewrite !A_minvA.shadow_of_div; Z.div_mod_to_equations; lia.
  Qed.
End VKit.

(** ** PenvA's memory facts across a munch that misses them *)
Section PenvKit.
  Context {rc : runConstT}.
  Local Notation mem := (word -> option byte).
  Local Notation shad := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad.

  (*     (              ): the 11-15 disjoint_from_subS and penvA_m_munch are NOT restated here; their AU homes are
     D17b/DUAU/Tr2/Sp/ASpKitB.disjoint_from_subA and ASpKitB.penvA_m_munchA (the AU image values, approved by
                       ). *)

  (** an implAM call contract (AsanW/MonadF) read as implMDA: the footprint stays *)
  Lemma implMDA_of_implAM : forall {A} RNG (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PStateA A) s (Q : A -> PStateA -> machine_state -> Prop) ms,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.MonadF.implAM RNG c s Q ms ->
    ImplA.implMDA RNG c s (fun a s' RNG' ms' => RNG' = RNG /\ Q a s' ms') ms.
  Proof. intros A RNG c s Q ms H. exact H. Qed.

  (** a smaller range of the same window *)
  Lemma asan_win_shrink : forall (m m' : mem) P n n', Callee6a.asan_win m P n -> 0 < n' <= n -> wmono psegs m m' ->
    Callee6a.asan_win m' P n'.
  Proof.
    intros m m' P n n' (AMR & NSZ & RLO & RHI & R1 & R2 & R3 & R4 & SW) N WM.
    split; [unfold amem_rng in *; lia|]. split; [lia|]. exists RLO, RHI.
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [lia|].
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in *. unfold shw in *.
    eapply wr_at_transport; [exact SW| exact WM].
  Qed.
End PenvKit.

Section LineKit.
  Context {rc : runConstT}.
  Local Notation mem := (word -> option byte).

  (** the line buffer's shadow is zero once its 30 shadow bytes are (AU offsets, as line_shz_s0) *)
  Lemma line_shz0_s0 : forall (m : mem) fr, 0 <= fr -> fr mod 8 = 0 -> fr + 2048 <= 2^47 ->
    rw_cells psegs m (shadow_of fr + 141) (map (fun v => C1 (Z_to_bv 8 v)) (repeat 0xf2 17 ++ repeat 0 30 ++ repeat 0xf3 8)) ->
    shz0 psegs m (fr + 1264) 240.
  Proof.
    intros m fr F0 F8 FB H. unfold shz0.
    assert (N : nshz (fr + 1264) 240 = 30%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((fr + 1264 + 240 - 1) / 8 - (fr + 1264) / 8 + 1) with 30 by (Z.div_mod_to_equations; lia). reflexivity. }
    rewrite N. replace (shadow_of (fr + 1264)) with (shadow_of fr + 141 + 17)
      by (rewrite !A_minvA.shadow_of_div; Z.div_mod_to_equations; lia).
    pose proof (rw_cells_takeS _ _ _ 30 (rw_cells_skipS _ _ _ 17 H)) as H1.
    cbn [map repeat app firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ H1) as B.
    cbn [cells_bytes cbytes app] in B. unfold u8ro. exact B.
  Qed.
End LineKit.

(** **       's printf prefix (CalleeSnp6a.pfx_ok): PenvA r2's last table entry, and its transport *)
Section PfxKit.
  Context {rc : runConstT}.
  Local Notation mem := (word -> option byte).
  Local Notation shad := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad.

  Lemma pfx_of_penv : forall RNG (m : mem), penvA_m m -> penvA_rng RNG -> CalleeSnp6a.pfx_ok RNG m.
  Proof.
    intros RNG m PM PR.
    (* RETARGET r5 (              ): the prefix string "-+   0X0x" is AU PenvA's entry (addr! (AddrAU.sec_rodata_lo + 0x8e8))
       (11-15:        ); map by CONTENT (                relabel rule 2) *)
    assert (IN : In ((addr! (AddrAU.sec_rodata_lo + 0x8e8)), [45; 43; 32; 32; 32; 48; 88; 48; 120]) A_SPINE_STRS)
      by (unfold A_SPINE_STRS; repeat (try (left; reflexivity); right)).
    destruct (penvA_astr RNG m _ _ PM PR IN) as (B & FA & A0 & AH & U & AW & WS).
    unfold CalleeSnp6a.pfx_ok, CalleeSnp6a.A6A_PFX. cbn [zlength length Z.of_nat Pos.of_succ_nat Pos.succ] in *.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.unpoisoned_sub; [exact U| lia| unfold zlength; cbn; lia]|].
    split; [eapply asan_win_shrink; [exact AW| unfold zlength; cbn; lia| apply wmono_refl]|].
    unfold CalleeF6a.win_shad_rng in *. eapply ExecF.rng_sub; [exact WS| |]; unfold zlength; cbn;
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF;
      rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; lia.
  Qed.

  (* RETARGET r5 (              ,    ): the window's start is the AU prefix's shadow, shad AddrAU.a_printf_core_3 (= AU
     CalleeSnp6a.A6A_PFX's shadow), by name; 11-15 wrote the decimal            (= shad      ) and proved its two shadow
     bytes by reflexivity. Here shad (A6A_PFX + 8) = shad A6A_PFX + 1 by arithmetic;      ASpKitB.disjoint_from_subA. *)
  Lemma pfx_ok_munch : forall RNG W (m m' : mem), CalleeSnp6a.pfx_ok RNG m -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W (shad AddrAU.a_printf_core_3) 2 -> CalleeSnp6a.pfx_ok RNG m'.
  Proof.
    intros RNG W m m' (U & AW & WS) MU WM D. unfold CalleeSnp6a.pfx_ok, CalleeSnp6a.A6A_PFX in *.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.unpoisoned_munch; [exact U| exact MU|]|].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.disjoint_from_subA; [exact D| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
    - split; [eapply asan_win_shrink; [exact AW| lia| exact WM]| exact WS].
  Qed.
End PfxKit.
