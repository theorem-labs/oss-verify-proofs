(* Machine-generated data computed from the task's compiled program image. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA FrameOccA RtCellsA RtCellsHeapA FrameA Callee6a CalleeF6a CalleeSnp6a CalleeFw6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import PenvA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ArmKeepKitSAU ArmFrameSAU ArmFrameEntSA ArmReadLemA ShadowKitA NoteKitA A_vnvA A_dnoteA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_vnvA A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require RelroLawsAS.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac vnv_ro_lits :=
  let c := eval vm_compute in (shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.A6A_RO_HI) in
  let b := eval vm_compute in (shadow_of AddrAUS.img_lo) in
  let a := eval vm_compute in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.A6A_RO_HI in
  try change (shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.A6A_RO_HI) with c in *;
  try change (shadow_of AddrAUS.img_lo) with b in *;
  try change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.A6A_RO_HI with a in *.
Local Ltac vnv_rb_lits :=
  let a := eval vm_compute in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
                                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo
                                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout)) in
  let b := eval vm_compute in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
                                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi
                                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout)) in
  change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout)) with a;
  change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout)) with b.


Local Ltac nsite_fallS :=
  let Hl := fresh "DVL" in let Hh := fresh "DVH" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.div8_bounds (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout)) as Hl;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.div8_bounds (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout)) as Hh;
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi] in Hl, Hh;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.div8_bounds AddrAUS.img_hi); vnv_fall.
 
Local Ltac nsite_ro_lits :=
  let c := eval vm_compute in (shadow_of ((AddrAUS.sec_text_lo + 1023) / 1024 * 1024)) in
  let b := eval vm_compute in (shadow_of AddrAUS.img_lo) in
  try change (shadow_of ((AddrAUS.sec_text_lo + 1023) / 1024 * 1024)) with c in *;
  try change (shadow_of AddrAUS.img_lo) with b in *.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation in_ablk3 L a := (exists b, In b L /\ ab3_addr b <= a < ab3_addr b + ab3_size b).
Module PL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
Local Notation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.

Section MDA.
  Context {rc : runConstT}.
  #[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).

  Lemma implAM_getD : forall {B} RNG (k : DS -> MDA B) (d : DS) s Q ms,
    implAM RNG (k d d) s Q ms -> implAM RNG (bindD getD k d) s Q ms.
  Proof. intros B RNG k d s Q ms H. exact H. Qed.

  Lemma implAM_modify_bind : forall {B} RNG (f : DS -> DS) (k : unit -> MDA B) (d : DS) s Q ms,
    implAM RNG (k tt (f d)) s Q ms -> implAM RNG (bindD (modifyD f) k d) s Q ms.
  Proof. intros B RNG f k d s Q ms H. exact H. Qed.

  Lemma implAM_liftP : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) (d : DS) s (Q1 : A -> PStateA -> machine_state -> Prop) Q ms,
    implAM RNG c s Q1 ms -> (forall a s' ms', Q1 a s' ms' -> evtF psegsAUS RNG (Q (a, d) s') ms') ->
    implAM RNG (liftP c d) s Q ms.
  Proof.
    intros A RNG c d s Q1 Q ms H K. unfold liftP. eapply implAM_bind; [exact H|].
    intros a s' ms' HQ. apply implAM_ret. exact (K a s' ms' HQ).
  Qed.

  Lemma implMDA_of_implAM : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s (Q : A -> PStateA -> footprint -> machine_state -> Prop) ms,
    implAM RNG c s (fun a s' ms' => Q a s' RNG ms') ms -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. unfold implAM, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_epost_mono; [exact H|].
    intros [a s'] RNG' ms' [-> H']. exact H'.
  Qed.

  Lemma implMDA_vnote : forall (fold : bool) (line : list Z) (d : DS) (s : PStateA) RNG
      (Q : unit * DS -> PStateA -> footprint -> machine_state -> Prop) ms,
    zlength line <= 239 ->
    implAM RNG (if negb (d_terse d) && (d_out_written d + zlength line <=? 262144)
                then stdout_fwritex psa_so set_so_psa line else mret tt) s
      (fun _ s' ms' => Q (tt, vnote_dA fold line d) s' RNG ms') ms ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (DslPrimD.dsl_vnote_v psa_so set_so_psa Lz fold line d) s Q ms.
  Proof.
    intros fold line d s RNG Q ms LL H. apply implMDA_of_implAM.
    unfold DslPrimD.dsl_vnote_v, DslPrimD.note_clip, DslPrimD.modify, DslPrimD.emitD.
    assert (EC : ltakeN (N.pred (DSL_LINE_MAX Lz)) line = line).
    { change (N.pred (DSL_LINE_MAX Lz)) with 239%N. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.ltakeN_firstn.
      change (N.to_nat 239%N) with 239%nat. apply firstn_all2. unfold zlength in LL. lia. }
    rewrite EC. change (Z.of_N (DSL_OUT_MAX Lz)) with 262144.
    apply implAM_getD. apply implAM_modify_bind.
    unfold vnote_dA in H.
    destruct (d_terse d) eqn:TE; cbn [negb andb] in H.
    - apply implAM_ret. eapply ExecF.evtF_mono; [exact H|]. intros ms' [_ HQ]. exact HQ.
    - destruct (Z.leb_spec (d_out_written d + zlength line) 262144) as [LE|GT].
      + replace (262144 <? d_out_written d + zlength line) with false in * by (symmetry; apply Z.ltb_ge; lia).
        apply implAM_modify_bind. eapply implAM_liftP; [exact H|].
        intros [] s' ms' HQ. apply ExecF.evtF_done. exact HQ.
      + replace (262144 <? d_out_written d + zlength line) with true in * by (symmetry; apply Z.ltb_lt; lia).
        apply implAM_ret. eapply ExecF.evtF_mono; [exact H|]. intros ms' [_ HQ]. exact HQ.
  Qed.

  Lemma tall_tforallA : forall {R} (P : R -> Prop) (t : itree node (exc R)),
    tall P t -> tforall (fun r => match r with Unr => True | Ok a => P a end) t.
  Proof. intros R P t. induction t as [[|r]|n k IH]; cbn; intros H; [exact I| exact H| intros x; apply IH; apply H]. Qed.

  Lemma implAM_keeps : forall {B A} RNG (f : PStateA -> B) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s Q ms,
    implAM RNG c s Q ms -> keeps f c -> implAM RNG c s (fun a s' ms' => Q a s' ms' /\ f s' = f s) ms.
  Proof.
    intros B A RNG f c s Q ms H K. unfold implAM in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_mono.
    { eapply implF_tforall; [exact (tall_tforallA _ _ (K s))| exact H]. }
    intros [|[a s']] RNG' ms'; cbn; [auto|]. intros [[E HQ] EF]. split; [exact E| split; [exact HQ| exact EF]].
  Qed.
End MDA.

Section StdoutKeepsA.
  Lemma upd_so_kA : forall g, keeps psa_m (upd_so psa_so set_so_psa g).
  Proof. intros g. unfold upd_so. apply keeps_upd. intros s. reflexivity. Qed.
  Lemma rd_so_kA : keeps psa_m (rd_so (St:=PStateA) psa_so).
  Proof. unfold rd_so. keeps_tac. Qed.
  Lemma stdio_write_loop_kA : forall fuel fd iov, keeps psa_m (stdio_write_loop (St:=PStateA) fuel fd iov).
  Proof. induction fuel as [|fuel IH]; intros fd iov; cbn; keeps_tac. Qed.
  Lemma stdio_write_kA : forall fd buf s, keeps psa_m (stdio_write (St:=PStateA) fd buf s).
  Proof. intros fd buf s. unfold stdio_write. pose proof stdio_write_loop_kA. keeps_tac. Qed.
  Lemma stdout_stdio_write_kA : forall s, keeps psa_m (stdout_stdio_write psa_so set_so_psa s).
  Proof. intros s. unfold stdout_stdio_write. pose proof rd_so_kA. pose proof upd_so_kA. pose proof stdio_write_kA. keeps_tac. Qed.
  Lemma stdout_writefn_kA : forall s, keeps psa_m (stdout_writefn psa_so set_so_psa s).
  Proof. intros s. unfold stdout_writefn. pose proof rd_so_kA. pose proof upd_so_kA. pose proof stdout_stdio_write_kA. keeps_tac. Qed.
  Lemma stdout_towrite_kA : keeps psa_m (stdout_towrite psa_so set_so_psa).
  Proof. unfold stdout_towrite. apply upd_so_kA. Qed.
  Lemma stdout_fwritex_kA : forall s, keeps psa_m (stdout_fwritex psa_so set_so_psa s).
  Proof.
    intros s. unfold stdout_fwritex. pose proof rd_so_kA. pose proof upd_so_kA. pose proof stdout_writefn_kA.
    pose proof stdout_towrite_kA. keeps_tac.
  Qed.
End StdoutKeepsA.

Lemma csz_cb4096 : forall bs, cells_size [CB 4096 bs] = 4096%nat.
Proof. intros bs. reflexivity. Qed.

Section MinvNote.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation rd_keep := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS).
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_ACI : forall m m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.glob_shzSAU m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RelroLawsAS.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RelroLawsAS.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.

  #[local] Ltac aci_cellsE ACI KI := let iv := fresh "iv" in let IN := fresh "IN" in let L := fresh "L" in let H := fresh "H" in
    pose proof ACI as (iv & IN & L & H);
    let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply (KI iv x IN); cbn in Hx;

    unfold A_DSLC_LO, A_DSLC_HI, PAEF_BLOCK, PAEF_EXT, RERRNO_A, A_GOT_STDOUT, A_STDOUT_CONST in *; clear - Hx L H; lia.

  Lemma sys_cells_keep_regionA : forall (m m1 : mem) s,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m s ->
    (forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent -> rd_keep m m1 x) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m1 s.
  Proof.
    intros m m1 s SC KP.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.sys_cells in *.
    destruct SC as (H1 & H2 & H3 & H4 & (j & H5) & WF).
    pose proof WF as (L0 & _ & L2 & L3 & _ & L4 & L5 & L6 & _).
    assert (K : forall A cs, rw_cells psegsAUS m A cs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= A ->
                  A + Z.of_nat (cells_size cs) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent -> rw_cells psegsAUS m1 A cs).
    { intros A cs H LA HA. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact H|]. intros x Hx. apply KP. lia. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.FBYTES, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SINK in *.
    split; [| split; [| split; [| split; [| split]]]].
    - apply K; [exact H1| lia|]. cbn [cells_size csize]. lia.
    - apply K; [exact H2| lia|]. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size_app. cbn [cells_size csize].
      rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size_app, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.cells_size_mapC4A, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.cells_size_descA, ?L4, ?L5, ?L6, ?L2.
      unfold SysState.NFD. cbn. lia.
    - apply K; [exact H3| lia|]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.cells_size_CB1A.
      match goal with |- context [Z.of_nat ?n] => let z := eval vm_compute in (Z.of_nat n) in
        replace (Z.of_nat n) with z by (vm_compute; reflexivity) end. lia.
    - apply K; [exact H4| lia|]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.cells_size_CB1A.
      match goal with |- context [Z.of_nat ?n] => let z := eval vm_compute in (Z.of_nat n) in
        replace (Z.of_nat n) with z by (vm_compute; reflexivity) end. lia.
    - exists j. apply K; [exact H5| lia|]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.cells_size_CB1A.
      match goal with |- context [Z.of_nat ?n] => let z := eval vm_compute in (Z.of_nat n) in
        replace (Z.of_nat n) with z by (vm_compute; reflexivity) end. lia.
    - exact WF.
  Qed.

  Lemma sbufs_cellsA_keep_regionA : forall (m m1 : mem),
    sbufs_cellsA m ->
    (forall x, (AddrAUS.d_sc_io <= x < AddrAUS.d_sc_io + 32769) \/ (AddrAUS.d_sc_file <= x < AddrAUS.d_sc_file + 65536)
               \/ (AddrAUS.d_sc_astr <= x < AddrAUS.d_sc_astr + 40001) \/ (AddrAUS.d_ser_win <= x < AddrAUS.d_ser_win + 32768) -> rd_keep m m1 x) ->
    sbufs_cellsA m1.
  Proof.
    intros m m1 ((b0 & H0) & (b1 & H1) & (b2 & H2) & (b3 & H3)) KP.
    assert (K : forall A n bs, rw_cells psegsAUS m A [CB n bs] ->
                  (forall x, A <= x < A + Z.of_nat n -> rd_keep m m1 x) -> rw_cells psegsAUS m1 A [CB n bs]).
    { intros A n bs H KA. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact H|]. intros x Hx.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.cells_size_CB1A in Hx. apply KA. exact Hx. }
    split; [| split; [| split]];
      [exists b0; apply K; [exact H0|] | exists b1; apply K; [exact H1|] | exists b2; apply K; [exact H2|] | exists b3; apply K; [exact H3|]];
      intros x Hx; apply KP;
      match type of Hx with context [Z.of_nat ?n] => let z := eval vm_compute in (Z.of_nat n) in
        replace (Z.of_nat n) with z in Hx by (vm_compute; reflexivity) end;
      first [left; lia | right; left; lia | right; right; left; lia | right; right; right; lia].
  Qed.

  Lemma minv_noteA : forall F RNG (d d' : DS) s s' m c c' LA LBL errv (m1 : mem),
    actx_siteA F ->
    MemInvAo librep hp AI F RNG d s m c LA LBL errv ->
    (forall x, 0 <= x < 2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameSAU.keepA F LA LBL x ->
       ~ (V_A F + 144 <= x < V_A F + 168) -> ~ (RSTDOUT <= x < RSTDOUT + 232) -> ~ (RSTDOUT_BUF <= x < RSTDOUT_BUF + 1024) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameSAU.rawkeepA m m1 x) ->
    mem_inv psegsAUS m1 -> stk psegsAUS m1 (ac_lo F) (ac_sp F) ->
    stk_shz0 psegsAUS m1 (ac_sp F) ARM_STACK_A -> stk_shw psegsAUS m1 (ac_sp F) ARM_STACK_A ->
    AHEAPa (ac_L F) RNG (psa_m s') (LBa F LA LBL) m1 -> psa_m s' = psa_m s ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m m1 ->
    VAT psegsAUS m1 (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> stdout_file m1 (psa_so s') ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    d_steps d' = d_steps d ->
    MemInvAc librep hp AI F RNG d' s' m1 c'.
  Proof.
    intros F RNG d d' s s' m c c' LA LBL errv m1 AOK MO KR MI1 ST1 SZ1 SW1 HA1 HEQ PEN1 V1 REL1 WF1 SO1
           EAR EHV EA EH ET EB EP EC ES EN ESTP.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN & M_ERRV & M_SYS & M_SBUF & M_GZ).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in LOS.
    destruct VFK as (cf & INF & VSZ).
    assert (FS : 1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf)
      by (apply fk_fsize_1024; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_V_OFF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_V_SIZE in VSZ; lia).
    assert (INFL : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.FKBa cf (ac_fr F)) (LBa F LA LBL))
      by (apply In_LBa_fk; exact INF).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INFL) as (VB0 & _ & VBB).
    cbn in VB0, VBB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in VB0.
    pose proof (FKA _ INF) as VK. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in VK.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in VK.
    pose proof (vhullA_in_frame1 (ac_fr F) 1024 FR32 ltac:(lia) ltac:(lia)) as (HL1 & HL64 & HH64 & HLH & HH1).
    assert (VOFF : V_A F = ac_fr F + 32) by reflexivity.

    assert (BV : forall b, In b (ac_lb F ++ LA ++ LBL) ->
                 ab3_addr b + ab3_size b <= ac_fr F \/ ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf <= ab3_addr b).
    { intros [[p A] n] Hb.
      assert (NE : to_ablock (p, A, n) <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.FKBa cf (ac_fr F)) by discriminate.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ Hb) INFL NE) as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. lia. }

    assert (KE : forall x, 0 <= x < 2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameSAU.keepA F LA LBL x ->
                 ~ (V_A F + 144 <= x < V_A F + 168) -> ~ (RSTDOUT <= x < RSTDOUT + 232) ->
                 ~ (RSTDOUT_BUF <= x < RSTDOUT_BUF + 1024) -> rd_keep m m1 x).
    { intros x Hx K NV NF NB. destruct (KR x Hx K NV NF NB) as [E W].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.rd_keep_eq; [exact E| exact W]. }
    assert (KS : forall x, ac_sp F <= x < 2^47 -> rd_keep m m1 x).
    { intros x Hx. apply KE; [lia| right; left; lia| rewrite VOFF; lia| lia| lia]. }
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv -> ~ (RSTDOUT <= x < RSTDOUT + 232) ->
                 ~ (RSTDOUT_BUF <= x < RSTDOUT_BUF + 1024) -> rd_keep m m1 x).
    { intros iv x IN Hx NF NB.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI.
      apply KE; [lia| left; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI; lia| rewrite VOFF; lia| exact NF| exact NB]. }
    assert (BBd : forall b x, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> AddrAUS.img_hi <= x < 2^64).
    { intros [[p A] k] x Hb Hx.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ Hb))
        as (B0 & _ & BB).
      cbn in B0, BB. unfold ab3_addr, ab3_size in Hx. cbn [fst snd] in Hx.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B0. lia. }
    assert (KB : forall b x, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> rd_keep m m1 x).
    { intros b x Hb Hx. pose proof (BBd b x Hb Hx) as XB.
      apply KE; [lia| right; right; left; exists b; split; [exact Hb| exact Hx]| | lia| lia].
      pose proof (BV b Hb) as D. rewrite VOFF. lia. }
    assert (KVS : forall a', ac_fr F <= a' < ac_fr F + 1024 -> rd_keep m m1 (shadow_of a')).
    { intros a' Ha'.
      assert (SB : 2147450880 <= shadow_of a' /\ shadow_of a' < 2147450880 + ac_fr F / 8 + 256).
      { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      apply KE.
      - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - right; right; right; right. exists a'. split; [right; exact Ha'| reflexivity].
      - rewrite VOFF. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia.
      - lia.
      - lia. }

    assert (SZV1 : shz0 psegsAUS m1 (V_A F) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_V_SIZE).
    { unfold shz0, u8ro, V_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_V_OFF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_V_SIZE in *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.bytes_at_keep; [exact SZV|].
      intros i Hi. rewrite repeat_length in Hi.
      assert (Hi' : Z.of_nat i < Z.of_nat (nshz (ac_fr F + 32) 648)) by lia. rewrite nshz_val in Hi' by lia.
      assert (EA0 : shadow_of (ac_fr F + 32) + Z.of_nat i = shadow_of (ac_fr F + 32 + 8 * Z.of_nat i)).
      { unfold shadow_of. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shr3_add by (Z.div_mod_to_equations; lia). ring. }
      rewrite EA0. refine (proj1 (KVS (ac_fr F + 32 + 8 * Z.of_nat i) _)). Z.div_mod_to_equations. lia. }
    assert (VH1 : vhull_okA RNG m1 (V_A F)).
    { unfold V_A in *. destruct VH as (VHW & VHR). split; [| exact VHR].
      unfold shw in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.wr_at_keepA; [exact VHW|]. intros x Hx.
      destruct (vhull_shadow_byte (vhullA_lo (ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_V_OFF)) (vhullA_hi (ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_V_OFF)) x ltac:(lia) HL64 HH64 HLH Hx)
        as (RA & EX).
      rewrite <- EX. apply KVS. lia. }
    assert (GS1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.glob_shzSAU m1).
    { apply (GS_ACI m m1 GS). intros a Ha. pose proof Ha as (iv & IN & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI.
      assert (SB : 2147450880 <= shadow_of a < shadow_of AddrAUS.img_hi).
      { unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      let v := eval vm_compute in (shadow_of AddrAUS.img_hi) in change (shadow_of AddrAUS.img_hi) with v in SB.
      apply KR.
      - lia.
      - right; right; right; right. exists a. split; [left; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI; lia| reflexivity].
      - rewrite VOFF. lia.
      - lia.
      - lia. }
    assert (LR1 : librep m1 d (pws c) LA LBL).
    { apply (LR_FRAMEc m m1 d (pws c) LA LBL LR); [| eapply arena_chain_blocks_ofA; exact CH].
      intros a Ha HA.
      destruct HA as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
      - assert (Hb' : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
        pose proof (BBd b a Hb' Hr) as XB.
        apply KR; [exact Ha| right; right; left; exists b; split; [exact Hb'| exact Hr]| | lia| lia].
        pose proof (BV b Hb') as D. rewrite VOFF. lia.
      - assert (Hb' : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arenaA; exact Hb).
        pose proof (BBd b a Hb' Hr) as XB.
        apply KR; [exact Ha| right; right; left; exists b; split; [exact Hb'| exact Hr]| | lia| lia].
        pose proof (BV b Hb') as D. rewrite VOFF. lia.
      - pose proof ACI_DSLC as (iv & IN & IL & IH).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in *.
        apply KR; [exact Ha| left; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, A_DSLC_LO, A_DSLC_HI in *; lia| rewrite VOFF; unfold A_DSLC_LO, A_DSLC_HI in *; lia
                   | unfold A_DSLC_LO, A_DSLC_HI in *; lia| unfold A_DSLC_LO, A_DSLC_HI in *; lia].
      - assert (HB : exists b, In b (ac_lb F ++ LA ++ LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b).
        { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr.
          - apply in_or_app; right; apply in_or_app; right; exact Hb.
          - apply in_or_app; right; apply in_or_app; left. apply In_lib_arenaA; exact Hb. }
        destruct HB as ([[p A] k] & Hb & Hr). unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
        assert (IN : In (to_ablock (p, A, k)) (LBa F LA LBL)) by (apply In_LBa_l; exact Hb).
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A k a' HP IN HA1
                    IN Hr) as [E W].
        split; [exact E| intros _; exact W]. }
    assert (TB : forall A0 bs, bytes_at psegsAUS m A0 bs -> ab3_addr (ac_buf F) <= A0 ->
                 A0 + Z.of_nat (length bs) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> bytes_at psegsAUS m1 A0 bs).
    { intros A0 bs H B1 B2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.bytes_at_keep; [exact H|].
      intros i Hi. apply (proj1 (KB (ac_buf F) (A0 + Z.of_nat i) (in_or_app _ _ _ (or_introl INB)) ltac:(lia))). }

    apply MemInvAc_iff. exists LA, LBL, errv.
    unfold MemInvAo.
    split; [exact V1|]. split; [exact REL1|]. split; [exact WF1|].
    split.
    { rewrite EAR, EA.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.arena_chain_keepA; [| exact CH]. intros bq A0 cs Hb B1 B2 RC.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|]. intros x Hx.
      apply (KB bq x); [apply in_or_app; right; apply in_or_app; left; exact Hb| lia]. }
    split.
    { pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                         & S1 & S2 & S3 & S4 & J1 & J2 & J3).
      assert (INS : forall b, In b [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
                    In b (ac_lb F ++ LA ++ LBL)).
      { intros bq Hb. apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right; exact Hb. }
      assert (KG : forall A0 cs, rw_cells psegsAUS m A0 cs -> A_DSLC_LO <= A0 -> A0 + Z.of_nat (cells_size cs) <= A_DSLC_HI ->
                   rw_cells psegsAUS m1 A0 cs).
      { intros A0 cs RC L H. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
        pose proof ACI_DSLC as (iv & IN & IL & IH). intros x Hx. apply (KI iv x IN); unfold A_DSLC_LO, A_DSLC_HI in *; lia. }
      unfold A_DSLC_LO, A_DSLC_HI in KG.
      assert (Q1 : Z.of_nat 8192 = 8192) by (vm_compute; reflexivity).
      assert (Q2 : Z.of_nat 16384 = 16384) by (vm_compute; reflexivity).
      assert (Q3 : Z.of_nat 32768 = 32768) by (vm_compute; reflexivity).
      unfold scratch_okA. rewrite ET. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      split; [apply KG; [exact S1| cbn; lia| cbn; lia]|]. split; [apply KG; [exact S2| cbn; lia| cbn; lia]|].
      split; [apply KG; [exact S3| cbn; lia| cbn; lia]|]. split; [apply KG; [exact S4| cbn; lia| cbn; lia]|].
      split.
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.cb_keepA m m1); [exact J1|]. intros x Hx. rewrite Q1 in Hx.
        apply (KB (p1, A1, 8208) x); [apply INS; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]. }
      split.
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.cb_keepA m m1); [exact J2|]. intros x Hx. rewrite Q2 in Hx.
        apply (KB (p2, A2, 16400) x); [apply INS; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]. }
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.cb_keepA m m1); [exact J3|]. intros x Hx. rewrite Q3 in Hx.
        apply (KB (p3, A3, 32784) x); [apply INS; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]. } }
    split; [exact HA1|].
    split. { unfold pws. rewrite EHV. apply (LR_VM m1 d d' (pws c) LA LBL); [exact LR1| exact EH| exact ET| exact EB| exact EA]. }
    split.
    { destruct AEF as (A1 & A2 & A3 & rest & LRr & A4).
      unfold aef_cells. rewrite EC, ES, EN.
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact A1| aci_cellsE ACI_DSLC KI]|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact A2| aci_cellsE ACI_DSLC KI]|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact A3| aci_cellsE ACI_DSLC KI]|].
      exists rest. split; [exact LRr|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact A4|].

      pose proof ACI_DSLC as (ivD & IND & LD & HD). intros x Hx. apply (KI ivD x IND);
        rewrite csz_cb4096 in Hx; change (Z.of_nat 4096) with 4096 in Hx;
        unfold A_DSLC_LO, A_DSLC_HI, PAEF_BLOCK, PAEF_EXT, RERRNO_A, A_GOT_STDOUT, A_STDOUT_CONST in *; clear - Hx LD HD; lia. }
    split; [exact SO1|].
    rewrite EP, EC.
    split. { apply (TB _ _ PAY); [unfold Prelim.zlength in *; lia| unfold to_bytes; rewrite length_map; unfold Prelim.zlength in *; lia]. }
    split. { apply (TB _ _ CFG); [unfold Prelim.zlength in *; lia| unfold to_bytes; rewrite length_map; unfold Prelim.zlength in *; lia]. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact ERR|]. aci_cellsE ACI_ERRNO KI. }
    split.
    { destruct SPC as [P1 P2]. split.
      - (apply ACI_GOTSTD; lazymatch goal with |- forall _, _ -> ?mm _ = None => match goal with Hh : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP _ _ _ _ _ mm |- _ => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_relro _ _ _ _ _ _ Hh) end end).
      - (apply ACI_STDC; lazymatch goal with |- forall _, _ -> ?mm _ = None => match goal with Hh : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP _ _ _ _ _ mm |- _ => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_relro _ _ _ _ _ _ Hh) end end). }
    split; [exact MI1|]. split; [exact ST1|].
    split.
    { destruct AUX as (av & auxvs & auxr & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auxvs, auxr, rnd. split; [| split; [| split]].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact C1|].
        pose proof ACI_AUXV as (iv & IN & L & H). intros x Hx. apply (KI iv x IN); cbn in Hx; unfold RAUXV_CELL in *; lia.
      - pose proof (u64s_length (rauxv_listA auxvs auxr rnd)) as LN.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.bytes_at_keep; [exact B1|]. intros i Hi.
        rewrite LN in Hi. apply (proj1 (KS (av + Z.of_nat i) ltac:(lia))).
      - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.bytes_at_keep; [exact B2|]. intros i Hi.
        rewrite LN in Hi. apply (proj1 (KS (rnd + 8 + Z.of_nat i) ltac:(lia))).
      - repeat (split; [assumption|]). exact XS. }
    split; [rewrite HEQ in HA1; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HA1 RT)|].
    split; [exact SZ1|]. split; [exact SW1|]. split; [exact SZV1|]. split; [exact GS1|]. split; [exact VH1|].
    split; [split; [exact PEN1| exact (proj2 PEN)]|].
    split; [rewrite ET; exact M_ERRV|].
    assert (KREG : forall lo n, 0 <= lo -> lo + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI ->
              (lo + n <= RSTDOUT \/ RSTDOUT + 232 <= lo) -> (lo + n <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= lo) ->
              forall x, lo <= x < lo + n -> rd_keep m m1 x).
    { intros lo n L0 L1 L2 L3 x Hx.
      assert (HI64 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI < 2^64) by (vm_compute; reflexivity).
      apply KE; [lia| left; lia| | lia| lia].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in *. rewrite VOFF. lia. }
    split.
    { rewrite ET. apply (sys_cells_keep_regionA m m1 _ M_SYS). intros x Hx.
      apply (KREG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent));
        [intro X; vm_compute in X; discriminate X| intro X; vm_compute in X; discriminate X| first [left; intro X; vm_compute in X; discriminate X| right; intro X; vm_compute in X; discriminate X]| first [left; intro X; vm_compute in X; discriminate X| right; intro X; vm_compute in X; discriminate X]| lia]. }
    split.
    { apply (sbufs_cellsA_keep_regionA m m1 M_SBUF). intros x Hx.
      destruct Hx as [Hx|[Hx|[Hx|Hx]]];
        [apply (KREG AddrAUS.d_sc_io 32769) | apply (KREG AddrAUS.d_sc_file 65536) | apply (KREG AddrAUS.d_sc_astr 40001) | apply (KREG AddrAUS.d_ser_win 32768)];
        first [intro X; vm_compute in X; discriminate X| first [left; intro X; vm_compute in X; discriminate X| right; intro X; vm_compute in X; discriminate X]| lia]. }
    intros i g Hi Hg. rewrite ESTP. apply (M_GZ i g Hi). rewrite <- EH. exact Hg.
  Qed.
End MinvNote.

Lemma spine_strs_ro : Forall (fun p => fst p + zlength (snd p) + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.A6A_RO_HI) A_SPINE_STRS.
Proof.
  unfold A_SPINE_STRS. repeat apply Forall_cons; try apply Forall_nil; vm_compute; congruence.
Qed.

Section Table.
  Context {rc : runConstT}.

  Lemma strs_hasA_in : forall a s, strs_hasA a s = true -> In (a, s) A_SPINE_STRS.
  Proof.
    intros a s H. unfold strs_hasA in H. apply existsb_exists in H. destruct H as ([a' s'] & IN & E).
    apply andb_prop in E. destruct E as [E1 E2]. apply Z.eqb_eq in E1. cbn [fst snd] in *.
    destruct (list_eq_dec Z.eq_dec s' s) as [<-|NE]; [| discriminate]. subst a'. exact IN.
  Qed.

  Lemma strs_ro_bound : forall a s, In (a, s) A_SPINE_STRS ->
    a + zlength s + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.A6A_RO_HI.
  Proof.
    intros a s IN. exact (proj1 (Forall_forall _ _) spine_strs_ro (a, s) IN).
  Qed.

  Lemma table_astr : forall RNG m a s, penvA RNG m -> In (a, s) A_SPINE_STRS ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.astr_ok RNG m a s.
  Proof.
    intros RNG m a s ((_ & _ & _ & STRS) & (_ & WSR)) IN.
    rewrite Forall_forall in STRS, WSR.
    destruct (STRS _ IN) as (B & C & A0 & AH & U & AW). pose proof (WSR _ IN) as W. cbn [fst snd] in *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.astr_ok, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.A6A_RO_HI.
    split; [exact B|]. split; [exact C|]. split; [exact A0|]. split; [exact (strs_ro_bound a s IN)|]. split; [exact U|].
    split; [exact AW| exact W].
  Qed.

  Lemma args_aargs : forall RNG m slots args, penvA RNG m -> args_staticA slots args ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.aargs_ok RNG m slots args.
  Proof.
    intros RNG m slots args PEN. revert slots.
    induction args as [|a args IH]; intros slots H; [destruct slots; exact I|].
    destruct slots as [|w slots]; [destruct H|].
    destruct H as [HA HR]. split; [| exact (IH slots HR)].
    destruct a; cbn [arg_staticA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.aarg_ok] in HA |- *; try exact HA.
    apply table_astr; [exact PEN| apply strs_hasA_in; exact HA].
  Qed.

  Lemma table_pfx : forall RNG m, penvA RNG m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.pfx_ok RNG m.
  Proof.
    intros RNG m PEN.

    assert (IN : In (AddrAUS.a_printf_core_3, [45; 43; 32; 32; 32; 48; 88; 48; 120]) A_SPINE_STRS)
      by (apply strs_hasA_in; vm_compute; reflexivity).
    pose proof (table_astr RNG m _ _ PEN IN) as (B & C & A0 & AH & U & AW & W).
    change (zlength [45; 43; 32; 32; 32; 48; 88; 48; 120]) with 9 in *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.pfx_ok, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.A6A_PFX.
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_sub; [exact U| lia| lia]|].
    split.
    - destruct AW as (AMR & NSZ & RLO & RHI & R1 & R2 & R3 & R4 & SW).
      split; [unfold amem_rng in *; lia|]. split; [lia|]. exists RLO, RHI.
      split; [exact R1|]. split; [exact R2|]. split; [lia|]. split; [lia| exact SW].
    - unfold CalleeF6a.win_shad_rng in *. eapply ExecF.rng_sub; [exact W| lia|].
      apply Z.leb_le. vm_compute. reflexivity.
  Qed.
End Table.

Ltac dvcbnN :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t].
Ltac dvcbnN_in H :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t] in H.

Section VmNote.
  Variable hp : option zobj -> Z -> Prop.

  Lemma vnote_relA : forall PAY CFG (d : DS) c l,
    vm_rel hp PAY CFG d c ->
    vm_rel hp PAY CFG (vnote_dA true l d)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_vnote.vnote_vmc 1 c l
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_vnote.vnote_emitted c (zlength l))).
  Proof.
    intros PAY CFG d c l REL.
    assert (ET : mv_terse c = zb (d_terse d)) by (unfold vm_rel in REL; tauto).
    assert (EW : mv_out_written c = d_out_written d) by (unfold vm_rel in REL; tauto).
    unfold vnote_dA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_vnote.vnote_vmc,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_vnote.vnote_emitted,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_vnote.DSL_OUT_MAXZ. rewrite ET, EW.
    pose proof REL as RR. unfold vm_rel in RR |- *.
    destruct (d_terse d) eqn:TE; cbn [zb Z.eqb andb negb].
    - cbn [Z.eqb]; dvcbnN_in RR; dvcbnN; vmcbn_in RR; vmcbn; rewrite ?TE;
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end; repeat split; try assumption; try reflexivity; try congruence.
    - destruct (Z.leb_spec (d_out_written d + zlength l) 262144) as [LE|GT].
      + replace (262144 <? d_out_written d + zlength l) with false by (symmetry; apply Z.ltb_ge; lia).
        cbn [Z.eqb]; dvcbnN_in RR; dvcbnN; vmcbn_in RR; vmcbn; rewrite ?TE;
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end; repeat split; try assumption; try reflexivity; try congruence.
      + replace (262144 <? d_out_written d + zlength l) with true by (symmetry; apply Z.ltb_lt; lia).
        cbn [Z.eqb]; dvcbnN_in RR; dvcbnN; vmcbn_in RR; vmcbn; rewrite ?TE;
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end; repeat split; try assumption; try reflexivity; try congruence.
  Qed.

  Lemma vnote_wfA : forall (d : DS) l, vm_wf d -> 0 <= zlength l <= 239 -> d_out_bytes d + 239 < 2^63 ->
    vm_wf (vnote_dA true l d).
  Proof.
    intros d l WF LL OBR. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.fnv_fold_range l _ (vw_digest _ WF)) as FG.
    unfold vnote_dA. destruct (d_terse d) eqn:TE; [| destruct (Z.ltb_spec 262144 (d_out_written d + zlength l))];
      destruct WF; constructor; dvcbnN; rewrite ?TE; try assumption; try lia; cbn -[fnv_fold Z.add zlength]; try assumption; lia.
  Qed.
End VmNote.

Lemma shz0_patchA : forall `{rc : runConstT} (m m' : word -> option byte) X N P L W,
  0 <= X -> X mod 8 = 0 -> P mod 8 = 0 -> L mod 8 = 0 -> N mod 8 = 0 -> X <= P -> P + L <= X + N -> X + N <= 2^47 ->
  0 < L -> 0 < N ->
  shz0 psegsAUS m X N -> shz0 psegsAUS m' P L -> munch W m m' ->
  (forall y, X / 8 + SHB <= y < (X + N) / 8 + SHB -> ~ (P / 8 + SHB <= y < (P + L) / 8 + SHB) -> outside W y) ->
  shz0 psegsAUS m' X N.
Proof.
  intros rc m m' X N P L W X0 X8 P8 L8 N8 XP PL XN L0 N0 S1 S2 MU OUT.
  unfold shz0, u8ro in *. rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div in *.
  assert (NX : Z.of_nat (nshz X N) = N / 8) by (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by lia; Z.div_mod_to_equations; lia).
  assert (NP : Z.of_nat (nshz P L) = L / 8) by (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by lia; Z.div_mod_to_equations; lia).
  destruct S1 as (A1 & B1 & C1). destruct S2 as (A2 & B2 & C2).
  rewrite repeat_length in B1, B2.
  split; [exact A1|]. split; [rewrite repeat_length; exact B1|].
  intros i Hi. rewrite repeat_length in Hi. rewrite nth_error_repeat by exact Hi.
  assert (HiZ : Z.of_nat i < N / 8) by lia.
  assert (SB : 0 <= SHB) by (unfold SHB; lia).
  destruct (Z_lt_le_dec (X / 8 + SHB + Z.of_nat i) (P / 8 + SHB)) as [LT|GE];
    [| destruct (Z_lt_le_dec (X / 8 + SHB + Z.of_nat i) ((P + L) / 8 + SHB)) as [LT2|GE2]].
  - unfold Mem.mrd. rewrite MU.
    + specialize (C1 i ltac:(rewrite repeat_length; lia)). rewrite nth_error_repeat in C1 by lia. exact C1.
    + rewrite Mem.wa_unsigned by (unfold SHB in *; Z.div_mod_to_equations; lia).
      apply OUT; [unfold SHB in *; Z.div_mod_to_equations; lia| lia].
  - set (j := X / 8 + SHB + Z.of_nat i - (P / 8 + SHB)).
    assert (J0 : 0 <= j < L / 8) by (unfold j; Z.div_mod_to_equations; lia).
    specialize (C2 (Z.to_nat j) ltac:(rewrite repeat_length; lia)). rewrite nth_error_repeat in C2 by lia.
    rewrite Z2Nat.id in C2 by lia. unfold j in C2.
    replace (P / 8 + SHB + (X / 8 + SHB + Z.of_nat i - (P / 8 + SHB))) with (X / 8 + SHB + Z.of_nat i) in C2 by lia.
    exact C2.
  - unfold Mem.mrd. rewrite MU.
    + specialize (C1 i ltac:(rewrite repeat_length; lia)). rewrite nth_error_repeat in C1 by lia. exact C1.
    + rewrite Mem.wa_unsigned by (unfold SHB in *; Z.div_mod_to_equations; lia).
      apply OUT; [unfold SHB in *; Z.div_mod_to_equations; lia| lia].
Qed.

Section NoteSite.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).

  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_ACI : forall m m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.glob_shzSAU m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RelroLawsAS.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RelroLawsAS.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  Hypothesis GS_SHO : forall L RNG st LB m, AHEAPa L RNG st LB m -> u8ro psegsAUS m (shadow_of AddrAUS.d_stdout) [Z_to_bv 8 0].

  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis HSM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.
  Hypothesis VSN : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.vsnprintf_run6a.
  Hypothesis FWR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeFw6a.fwrite_run6a psa_so set_so_psa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameFlagA.fake_flag_a AI.

  Lemma note_siteA : note_siteA_stmt librep hp AI.
  Proof.
    unfold note_siteA_stmt.
    intros F RNG d s m c fmt line args A sp stw
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MO SMF0 SMF3 SPL SPH SP16 BYS FMTS ARGS REN FPC LL BY OBR FRM0.
    apply MemInvAc_iff in MO. destruct MO as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN & M_ERRV & M_SYS & M_SBUF & M_GZ).
    fold (LBa F LA LBL) in HP.
    pose proof PEN as (PENm & PENr). pose proof PENm as (ASH & (canary & SSP) & RCL & STRS).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB).
    pose proof FP as (RSTK & RSTKS & RIMG & RIMGS & RFK & RVV & RVS & RFR & RFRS).
    pose proof RT as (SHB0 & UAR0 & UGOT & _ & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A, NOTE_STACK_A in *.
    assert (ZS : 0 <= zlength stw) by (unfold zlength; lia).

    unfold fmt_staticA in FMTS. apply andb_prop in FMTS as [FM12 FP1]. apply andb_prop in FM12 as [FST FNUL].
    apply Z.eqb_eq in FNUL.
    assert (EF : fmt = removelast fmt ++ [0]).
    { destruct fmt as [|c0 fmt'] eqn:E0; [cbn in FNUL; discriminate|]. rewrite <- FNUL. apply app_removelast_last. discriminate. }
    set (fmt0 := removelast fmt) in *. clearbody fmt0. subst fmt.
    destruct REN as (ps & PP & RC). subst line.
    assert (FMTA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.astr_ok RNG m A fmt0)
      by (apply table_astr; [exact PEN| apply strs_hasA_in; exact FST]).
    assert (AAOK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.aargs_ok RNG m ([x12; x13; x14; x15; x16; x17] ++ stw) args)
      by (apply args_aargs; [exact PEN| exact ARGS]).
    assert (PFX : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.pfx_ok RNG m) by (apply table_pfx; exact PEN).

    set (P := 64 * ((ac_sp F - 131072 + 63) / 64)).
    assert (PB : ac_sp F - 131072 <= P <= ac_sp F - 131072 + 32 /\ P mod 64 = 0) by (unfold P; clear - A32; Z.div_mod_to_equations; lia).
    clearbody P.
    assert (STS : stk psegsAUS m P sp).
    { destruct (stk_split psegsAUS m (ac_lo F) P (ac_sp F) STK ltac:(lia)) as [_ S2].
      destruct (stk_split psegsAUS m P sp (ac_sp F) S2 ltac:(lia)) as [S3 _]. exact S3. }
    assert (SZS : stk_shz0 psegsAUS m sp (sp - P)).
    { unfold stk_shz0 in *. replace (sp - (sp - P)) with P by lia.
      apply (ShadowKitA.shz0_sub psegsAUS m (ac_sp F - 131072) 131072); [lia|lia|lia|lia|lia|exact SZS0]. }
    assert (AWP : Callee6a.asan_win m (sp - (sp - P)) (sp - P - 128)).
    { replace (sp - (sp - P)) with P by lia.
      split; [unfold amem_rng, HIGHMEM_LO in *; lia|]. split; [lia|].
      exists P, (64 * ((sp - 128 + 63) / 64)).
      split; [lia|]. split; [clear; Z.div_mod_to_equations; lia|]. split; [lia|]. split; [clear - SP16; Z.div_mod_to_equations; lia|].
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS. unfold stk_shw in SW0.
      eapply ShadowKitA.shw_sub; [| | | | | exact SW0]; clear - PB SP16 SPL SPH ZS LOS ALO AL SPAB AB47; Z.div_mod_to_equations; lia. }
    assert (WSP : CalleeF6a.win_shad_rng RNG (sp - (sp - P)) (sp - P - 128)).
    { replace (sp - (sp - P)) with P by lia. clear - RSTKS PB SP16 SPL SPH ZS STOP LOS ALO AL AH SPAB AB47.
      unfold CalleeF6a.win_shad_rng. eapply ExecF.rng_sub; [exact RSTKS| |];
        unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
        rewrite ?Z.shiftr_div_pow2 by lia; try change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }

    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as VK0.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in VK0.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in VK0.
    assert (VOFF : V_A F = ac_fr F + 32) by reflexivity.
    assert (FS : 1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf)
      by (apply fk_fsize_1024; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_V_OFF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_V_SIZE in VSZ; lia).
    assert (VBLK : exists cls FA fn, In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cls) FA fn) (LBa F LA LBL)
                                     /\ FA <= V_A F /\ V_A F + 648 <= FA + fn).
    { exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf).
      split; [apply In_LBa_fk; exact INF|]. unfold V_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_V_OFF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_V_SIZE in *. lia. }
    assert (ET : mv_terse c = zb (d_terse d)) by (unfold vm_rel in REL; tauto).
    assert (EW : mv_out_written c = d_out_written d) by (unfold vm_rel in REL; tauto).
    assert (EB : mv_out_bytes c = d_out_bytes d) by (unfold vm_rel in REL; tauto).
    pose proof (vw_out_written _ WF) as OWR. pose proof (vw_out_bytes _ WF) as OBR0.
    assert (WFC : vmc_wf c).
    {
      assert (AR : 0 <= mv_arena c < 2^64).
      { clear - CH HP AH. revert CH. generalize (d_arena d) as ar. intros ar CH.
        destruct ar as [|[b t] ar]; destruct LA as [|[[b' A0] sz] LA']; cbn in CH; try contradiction; [lia|].
        destruct CH as (_ & _ & -> & A0P & _ & _).
        assert (INA : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap b') A0 sz)
                         (LBa F ((b', A0, sz) :: LA') LBL)).
        { unfold LBa. apply in_or_app. left. apply in_map_iff. exists (b', A0, sz). split; [reflexivity|].
          apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INA) as (_ & BS & BB).
        cbn in BS, BB. lia. }
      assert (SL : length (mv_scratch c) = 64%nat)
        by exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmReadLemA.VAT_lengthsA _ _ _ V)).
      pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m (ac_buf F) HP ltac:(apply in_or_app; left; exact INB))
        as (BK & B1 & B2).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in BK.
      pose proof (vw_prog_len _ WF). pose proof (vw_cfg_len _ WF).
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmReadLemA.vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF);
        try exact AR; try exact SL; unfold Prelim.zlength in *; lia. }
    assert (LKB : NoteKitA.lb_ablk (LBa F LA LBL))
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.lb_ablk_LBa; [exact HP| exact FKA]).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.sm_free_LBa F LA LBL 0 SMF0) as SMF0L.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.sm_free_LBa F LA LBL 3 SMF3) as SMF3L.
    assert (N81 : nshz (V_A F) 648 = 81%nat).
    { unfold V_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_V_OFF in *. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((ac_fr F + 32 + 648 - 1) / 8 - (ac_fr F + 32) / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    assert (RSV : rng RNG (shadow_of (V_A F)) 81).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_V_SIZE in RVS. rewrite N81 in RVS. exact RVS. }
    assert (RSO : rng RNG (shadow_of AddrAUS.d_stdout) 1).
    { eapply ExecF.rng_sub; [exact RIMGS| |]; change (shadow_of AddrAUS.d_stdout)
        with ltac:(let v := eval vm_compute in (shadow_of AddrAUS.d_stdout) in exact v);
        unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; vm_compute; congruence. }
    pose proof (GS_SHO _ _ _ _ _ HP) as SHO.
    pose proof SPC as [SPC1 SPC2]. pose proof PENr as [PRB PSTR].
    assert (RSTP : rng RNG P (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top (ac_L F) - P))
      by (eapply ExecF.rng_sub; [exact RSTK| lia| lia]).

    unfold znote, DslPrimD.dsl_note.
    apply implMDA_vnote; [unfold zlength in *; lia|].
    assert (EMQ : negb (d_terse d) && (d_out_written d + zlength (concat ps) <=? 262144) = vnote_emA c (zlength (concat ps))).
    { unfold vnote_emA. rewrite ET, EW. destruct (d_terse d); reflexivity. }
    rewrite EMQ.
    eapply implAM_mono.
    { eapply implAM_keeps.
      - eapply (A_dnoteA.dsl_note_specA AI FREL RTMS HSM0 HSM VSN FWR ACI_FILE ACI_BUF FFLAG RNG (ac_L F) s (LBa F LA LBL) m
                  sp P (sp - P) (V_A F) A c fmt0 stw args ps (zlength (concat ps)) canary);
          try eassumption; try reflexivity; try lia;
          try (replace (sp - (sp - P)) with P by ring; destruct PB as [_ PB64]; clear - PB64; Z.div_mod_to_equations; lia);
          try (rewrite VOFF; clear - FR32; Z.div_mod_to_equations; lia).
      - destruct (vnote_emA c (zlength (concat ps))); [apply stdout_fwritex_kA| apply keeps_ret]. }
    intros u s' ms' [POST HEQ]. split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|].
    destruct POST as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & POST).
    destruct POST as (EMS & FRM' & MUN & WMN & MIN & STN & SZN & VN & SON & SSN & HAN & KPN).

    pose proof VK0 as VKu.
    assert (SPB : sp <= ac_sp F /\ sp <= 2^47) by lia.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in AF1.
    assert (SHP : shadow_of AddrAUS.img_hi <= shadow_of (ac_lo F) /\ shadow_of (ac_lo F) <= shadow_of P /\ shadow_of P <= shadow_of sp
                  /\ shadow_of sp <= 17594333495296).
    { clear - PB SPL SPH ZS LOS ALO AL SPAB AB47. rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div. unfold SHB. Z.div_mod_to_equations. lia. }
    assert (SAF : shadow_of AddrAUS.img_hi <= shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake (ac_L F))
                  /\ shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake (ac_L F))
                     + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ / 8 <= shadow_of (ac_lo F)).
    { clear - AF1 AF2 PB LOS ALO AL. rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div. unfold SHB.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *. Z.div_mod_to_equations. lia. }

    let v := eval vm_compute in (shadow_of AddrAUS.img_hi) in change (shadow_of AddrAUS.img_hi) with v in SHP, SAF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in FAKE.

    assert (OW : forall x, ((0 <= x < AddrAUS.img_hi /\ ~ (RSTDOUT <= x < RSTDOUT + 232) /\ ~ (RSTDOUT_BUF <= x < RSTDOUT_BUF + 1024))
                            \/ (sp <= x < 2^64) \/ (2147450880 <= x < shadow_of AddrAUS.img_hi) \/ (shadow_of sp <= x < 17594333495296)) ->
                 outside (vnv_W (ac_L F) P sp (V_A F)) x).
    { intros x Hx. let v := eval vm_compute in (shadow_of AddrAUS.img_hi) in change (shadow_of AddrAUS.img_hi) with v in Hx.
      unfold vnv_W, vnv_entW. cbn [app outside].
      clear - Hx SHP SAF FAKE VKu VOFF PB LOS ALO AL SPB FS SPL. repeat split; try exact I; lia. }

    assert (BVB : forall b, In b (ac_lb F ++ LA ++ LBL) ->
                  ab3_addr b + ab3_size b <= ac_fr F \/ ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf <= ab3_addr b).
    { intros [[p A0] n] Hb.
      assert (NE : to_ablock (p, A0, n) <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.FKBa cf (ac_fr F)) by discriminate.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) NE) as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. lia. }
    unfold note_postA.
    exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [exact EMS|]. split; [exact FRM'|]. split; [reflexivity|].
    split.
    {
      eapply (minv_noteA librep hp AI LR_FRAMEc LR_VM GS_ACI ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV
                F RNG d (vnote_dA true (concat ps) d) s s' m c _ LA LBL errv m' AOK MO).
      -
        intros x Hx K NV NF NB. split; [| intros X; apply WMN; exact X].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameSAU.keepA in K.
        destruct K as [K|[K|[(b & Hb & Hr)|[K|(a' & [K|K] & ->)]]]].
        + apply MUN. rewrite Mem.wa_unsigned by lia. apply OW. left.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in K. lia.
        + apply MUN. rewrite Mem.wa_unsigned by lia. apply OW. right; left. clear - K Hx SPB. lia.
        + apply KPN; [exact Hx| exact NV|]. left. exists (to_ablock b).
          split; [apply In_LBa_l; exact Hb| destruct b as [[p A0] k]; exact Hr].
        + apply KPN; [exact Hx| exact NV|]. left. exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.FKBa cf (ac_fr F)).
          split; [apply In_LBa_fk; exact INF|].
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
          clear - K FS Hx. lia.
        + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in K.
          assert (SA : 2147450880 <= shadow_of a' < shadow_of AddrAUS.img_hi)
            by (rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
          apply MUN. rewrite Mem.wa_unsigned by lia. apply OW. right; right; left. exact SA.
        + apply KPN; [exact Hx| exact NV|]. right. exists a'. split; [| reflexivity].
          exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf).
          split; [apply In_LBa_fk; exact INF| clear - K FS; lia].
      - exact MIN.
      -
        destruct (stk_split psegsAUS m (ac_lo F) P (ac_sp F) STK ltac:(lia)) as [SL0 SH0].
        destruct (stk_split psegsAUS m P sp (ac_sp F) SH0 ltac:(lia)) as [_ SH1].
        assert (SL1 : stk psegsAUS m' (ac_lo F) P).
        { eapply stk_transport_disjoint; [exact SL0| exact MUN| exact WMN|]. unfold vnv_W, vnv_entW. cbn [app disjoint_from].
          clear - SHP SAF FAKE VKu VOFF PB LOS ALO AL SPB FS SPL. repeat split; try exact I; lia. }
        assert (SH2 : stk psegsAUS m' sp (ac_sp F)).
        { eapply stk_transport_disjoint; [exact SH1| exact MUN| exact WMN|]. unfold vnv_W, vnv_entW. cbn [app disjoint_from].
          clear - SHP SAF FAKE VKu VOFF PB LOS ALO AL SPB FS SPL. repeat split; try exact I; lia. }
        eapply stk_merge; [exact SL1| eapply stk_merge; [exact STN| exact SH2| lia]| lia].
      -
        unfold stk_shz0 in *. replace (sp - (sp - P)) with P in SZN by lia.
        eapply (shz0_patchA m m' (ac_sp F - ARM_STACK_A) ARM_STACK_A P (sp - P)); unfold ARM_STACK_A;
          try (clear - PB A32 SP16 LOS ALO AL SPB SPL SPAB AB47; Z.div_mod_to_equations; lia); [exact SZS0| exact SZN| exact MUN|].
        intros y Hy NY. unfold vnv_W, vnv_entW. cbn [app outside].
        clear - Hy NY SHP SAF FAKE VKu VOFF PB LOS ALO AL SPB FS SPL SPAB AB47.
        assert (ac_lo F / 8 <= (ac_sp F - 131072) / 8) by (apply Z.div_le_mono; lia).
        rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div in *. unfold SHB in *.

        replace (P + (sp - P)) with sp in NY by lia. Z.div_mod_to_equations. repeat split; try exact I; lia.
      - unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW0| exact WMN].
      - rewrite HEQ. exact HAN.
      - exact HEQ.
      -
        assert (ROW : vnv_roapart (vnv_W (ac_L F) P sp (V_A F))).
        { unfold vnv_roapart, vnv_W, vnv_entW. clear - SHP SAF FAKE VKu VOFF PB LOS ALO AL SPB FS SPL. nsite_ro_lits. nsite_fallS. }
        split; [| split; [exists canary; exact SSN| split]].
        + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MUN| exact WMN|].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashsafe, vnv_W, vnv_entW. cbn [app disjoint_from].
          clear - SHP SAF FAKE VKu VOFF PB LOS ALO AL SPB FS SPL. repeat split; try exact I; lia.
        + eapply vnv_rclean; [exact RCL| exact MUN| exact WMN|]. unfold vnv_W, vnv_entW.

          clear - SHP SAF FAKE VKu VOFF PB LOS ALO AL SPB FS SPL. nsite_fallS.
        + rewrite Forall_forall in STRS |- *. intros [a0' s0'] IN. pose proof (STRS _ IN) as (B & C & A0 & AH0 & U & AW).
          cbn [fst snd] in *.

          pose proof (strs_ro_bound a0' s0' IN) as RB.
          split; [| split; [exact C| split; [exact A0| split; [exact AH0| split]]]].
          * eapply bytes_at_transport; [exact B| exact MUN|]. apply vnv_dj_ro; [exact ROW|].
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb. rewrite length_app, length_map. cbn [length].
            unfold zlength in AH0, RB. vnv_ro_lits.
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.A6A_RO_HI in *. clear - RB. lia.
          * eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_munch; [exact U| exact MUN|].
            apply vnv_dj_rosh; [exact ROW| |];
              unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.A6A_RO_HI in *;
              rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.shad_div, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div;
              unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB;
              unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF; unfold zlength in *; Z.div_mod_to_equations; lia.
          * destruct AW as (AMR & NSZ & RLO & RHI & R1 & R2 & R3 & R4 & SW).
            split; [exact AMR|]. split; [exact NSZ|]. exists RLO, RHI.
            split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
            change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in *. unfold shw in *.
            eapply wr_at_transport; [exact SW| exact WMN].
      - exact VN.
      - apply vnote_relA. exact REL.
      - apply vnote_wfA; [exact WF| unfold zlength in *; lia| exact OBR].
      - exact SON.
      - reflexivity.
      - reflexivity.
      - unfold vnote_dA; destruct (d_terse d); [reflexivity|]; destruct (262144 <? _); reflexivity.
      - unfold vnote_dA; destruct (d_terse d); [reflexivity|]; destruct (262144 <? _); reflexivity.
      - unfold vnote_dA; destruct (d_terse d); [reflexivity|]; destruct (262144 <? _); reflexivity.
      - unfold vnote_dA; destruct (d_terse d); [reflexivity|]; destruct (262144 <? _); reflexivity.
      - unfold vnote_dA; destruct (d_terse d); [reflexivity|]; destruct (262144 <? _); reflexivity.
      - unfold vnote_dA; destruct (d_terse d); [reflexivity|]; destruct (262144 <? _); reflexivity.
      - unfold vnote_dA; destruct (d_terse d); [reflexivity|]; destruct (262144 <? _); reflexivity.
      - unfold vnote_dA; destruct (d_terse d); [reflexivity|]; destruct (262144 <? _); reflexivity.
      - unfold vnote_dA; destruct (d_terse d); [reflexivity|]; destruct (262144 <? _); reflexivity. }
    split.
    {
      intros a Ha HC. unfold aclientA in HC.
      destruct HC as [(H1 & NW)|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[(HI & NL)|(a' & Ha' & NW & ->)]]]].
      - split; [| intros X; apply WMN; exact X].
        apply MUN. rewrite Mem.wa_unsigned by lia. apply OW. right; left. lia.
      - split; [| intros X; apply WMN; exact X].
        apply KPN; [exact Ha| |].
        + pose proof (BVB b (in_or_app _ _ _ (or_introl Hb))) as D. destruct b as [[p A0] k].
          unfold ab3_addr, ab3_size in *. cbn [fst snd] in *. rewrite VOFF. lia.
        + left. exists (to_ablock b). split; [apply In_LBa_l; apply in_or_app; left; exact Hb| destruct b as [[p A0] k]; exact Hr].
      - split; [| intros X; apply WMN; exact X].
        apply KPN; [exact Ha| unfold winVA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_V_SIZE in NW; lia| left; exists b; split; [apply In_LBa_fk; exact Hb| exact Hr]].
      - split; [| intros X; apply WMN; exact X].
        apply MUN. rewrite Mem.wa_unsigned by lia. apply OW. left.
        destruct HI as (iv & IN & Hr).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HIM.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HLO.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HIM. unfold alib_w in NL. lia.
      - destruct Ha' as [H1|(b & Hb & Hr)].
        + split; [| intros X; apply WMN; exact X].
          assert (SA : shadow_of sp <= shadow_of a' < 17594333495296)
            by (clear - H1 SPB; rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
          apply MUN. rewrite Mem.wa_unsigned by lia. apply OW. right; right; right. exact SA.
        + destruct b as [[p|cl] A0 k].
          * cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in Hr.
            destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A0 k a' HP
                        (In_LBa_fk _ _ _ _ Hb) HAN (In_LBa_fk _ _ _ _ Hb) Hr) as [E W].
            split; [exact E| intros _; exact W].
          * split; [| intros X; apply WMN; exact X].
            pose proof (FKA _ Hb) as FB.
            cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FB, Hr.
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in FB.
            assert (SA : 2147450880 <= shadow_of a' < 17594333495296)
              by (clear - FB Hr AH; rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
            apply KPN; [lia| clear - SA VKu VOFF FS; rewrite VOFF; lia|].
            right. exists a'. split; [exists cl, A0, k; split; [apply In_LBa_fk; exact Hb| exact Hr]| reflexivity]. }
    split.
    { intros x Hx. apply MUN. unfold noteWA in Hx. unfold vnv_W, vnv_entW. cbn [app outside] in Hx |- *.
      clear - Hx SHP PB LOS. repeat split; try exact I; lia. }
    split; [exact WMN|].
    intros a Ha. apply MUN. rewrite Mem.wa_unsigned by lia. apply OW. right; left. lia.
  Qed.
End NoteSite.
