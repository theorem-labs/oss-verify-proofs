(*                        (the RTlsA ed.2 round,            ): DUAU edition for D17b/DUAU/Tr2/RTlsA ed.2          (rauxv_okA keeps its name and arity; its body is the 7706-true form). PROOF-ONLY: the rauxv_okA binders are auvs / aur and LN comes from Lib.Arr.u64s_length (as in the DUA editions); no statement changed. SUPERSEDES                                   *)
(*                        (              ,                    /       ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/Sp/A_nsite.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/DUA/Sp/A_nsite.v (            unreplayed edition, md5
   c96a31eaaefdeece77759726182f8955) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(* NSITEPF hand changes (           ,                     ,                   ): image values by AU name (   ); the 11-15
   dsl_step entry / exit kit names (EntryKitA, ArmFrameA's lb_ablk_LBa / sm_free_LBa, A_armexitA, A_entryA.A_UARGOT) -> their
   one AU home Sp/NoteKitA (A_UARGOT -> D6A/RtCellsA); A_nsiteS -> Sites/note_siteA_r2; AU frame V = ac_fr + 480 in [ac_fr, ac_fr + 2048); LAWS : asan_lawsA_r2
   (Sites/AsanLawsA_r2 ed.2) for GS_ACI / ACI_FILE / ACI_BUF / ACI_DSLC / ACI_ERRNO / ACI_AUXV / FFLAG. *)
(*                             (      ): over                                                              1 border Require(s) re-pointed at the twin's D17b/ texts, 3 line(s) changed; nothing else differs *)
(*        (ASan note site, r0           ): the proof of A_nsiteS.note_siteA_stmt, an arm's call of dsl_note from inside
   dsl_step's frame. The machine side is A_dnoteA.dsl_note_specA (dsl_vnote_v_specA inside dsl_note's frame); this
   file opens MemInvAc (A_minvA.MemInvAo), feeds the note's premises from it (the printf strings from PenvA's table,
   the runtime cells from rt_cellsA and penvA_m), turns the D-level dsl_note into the stdout-level program of
   dsl_note_specA (implMDA_vnote), and closes MemInvAc at the noted state (minv_noteA, after ArmFrameA.minv_keepA:
   every address the invariant reads is kept but V's three output cells, which the noted record re-describes).
   Section hypotheses: the frame laws A_sitesA / ArmFrameA take (LR_FRAMEc, LR_VM, GS_ACI, the aci placements), the
   callee contracts dsl_note_specA takes, and GS_SHO (                  the shadow byte of musl's [stdout] pointer, in
   the RELRO page, from the heap invariant; the top fills it with GlobRelroA.stdout_sho_artA after AI_rtcells). *)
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
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeSnp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeFw6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmFrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmReadA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require NoteKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_vnvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_dnoteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_vnvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import note_siteA_r2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_dnoteAW.   (* walk-split re-point: the lemma lives in the W text *)
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Notation zc e := (ltac:(let v := eval vm_compute in e in exact v)) (only parsing).   (*              a closed constant BY NAME, elaborated to its numeral for lia *)

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation evtF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.

(* ===================================================================== *)
(** ** The D-level note as the stdout-level program                      *)
(* ===================================================================== *)
Section MDA.
  Context {rc : runConstT}.
  #[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).

  Lemma implAM_getD : forall {B} RNG (k : DS -> MDA B) (d : DS) s Q ms,
    implAM RNG (k d d) s Q ms -> implAM RNG (bindD getD k d) s Q ms.
  Proof. intros B RNG k d s Q ms H. exact H. Qed.

  Lemma implAM_modify_bind : forall {B} RNG (f : DS -> DS) (k : unit -> MDA B) (d : DS) s Q ms,
    implAM RNG (k tt (f d)) s Q ms -> implAM RNG (bindD (modifyD f) k d) s Q ms.
  Proof. intros B RNG f k d s Q ms H. exact H. Qed.

  Lemma implAM_liftP : forall {A} RNG (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA A) (d : DS) s (Q1 : A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> machine_state -> Prop) Q ms,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.MonadF.implAM RNG c s Q1 ms -> (forall a s' ms', Q1 a s' ms' -> evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG (Q (a, d) s') ms') ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.MonadF.implAM RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.liftP c d) s Q ms.
  Proof.
    intros A RNG c d s Q1 Q ms H K. unfold liftP. eapply implAM_bind; [exact H|].
    intros a s' ms' HQ. apply implAM_ret. exact (K a s' ms' HQ).
  Qed.

  Lemma implMDA_of_implAM : forall {A} RNG (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA A) s (Q : A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> footprint -> machine_state -> Prop) ms,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.MonadF.implAM RNG c s (fun a s' ms' => Q a s' RNG ms') ms -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. unfold implAM, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA in *.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.implF_epost_mono; [exact H|].
    intros [a s'] RNG' ms' [-> H']. exact H'.
  Qed.

  (** dsl_vnote_v on a line of at most 239 bytes: the stdout program dsl_note_specA runs, the D-state vnote_dA *)
  Lemma implMDA_vnote : forall (fold : bool) (line : list Z) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) RNG
      (Q : unit * DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> footprint -> machine_state -> Prop) ms,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength line <= 239 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.MonadF.implAM RNG (if negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_terse d) && (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_written d + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength line <=? 262144)
                then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.stdout_fwritex OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa line else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.mret tt) s
      (fun _ s' ms' => Q (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA fold line d) s' RNG ms') ms ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote_v OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz fold line d) s Q ms.
  Proof.
    intros fold line d s RNG Q ms LL H. apply implMDA_of_implAM.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote_v, DslPrimD.note_clip, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify, DslPrimD.emitD.
    assert (EC : ltakeN (N.pred (DSL_LINE_MAX Lz)) line = line).
    { change (N.pred (DSL_LINE_MAX Lz)) with 239%N. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.ltakeN_firstn.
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

  (** a program that keeps a part [f] of the state keeps it in implAM's post (Common/Keeps.implM_keeps, footprint form) *)
  Lemma tall_tforallA : forall {R} (P : R -> Prop) (t : itree node (exc R)),
    tall P t -> tforall (fun r => match r with Unr => True | Ok a => P a end) t.
  Proof. intros R P t. induction t as [[|r]|n k IH]; cbn; intros H; [exact I| exact H| intros x; apply IH; apply H]. Qed.

  Lemma implAM_keeps : forall {B A} RNG (f : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> B) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA A) s Q ms,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.MonadF.implAM RNG c s Q ms -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Keeps.keeps f c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.MonadF.implAM RNG c s (fun a s' ms' => Q a s' ms' /\ f s' = f s) ms.
  Proof.
    intros B A RNG f c s Q ms H K. unfold implAM in *.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.implF_mono.
    { eapply implF_tforall; [exact (tall_tforallA _ _ (K s))| exact H]. }
    intros [|[a s']] RNG' ms'; cbn; [auto|]. intros [[E HQ] EF]. split; [exact E| split; [exact HQ| exact EF]].
  Qed.
End MDA.

(** stdout_fwritex keeps the program state's ASan part (Common/Keeps's StdoutKeeps over PStateA) *)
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

(* ===================================================================== *)
(** ** Closing MemInvAc after the note                                    *)
(* ===================================================================== *)
Section MinvNote.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation rd_keep := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs).
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.   (*             (e): the laws site, ONE hypothesis *)
  Let GS_ACI :  forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m' := ltac:(destruct LAWS as [lw1 lw2 lw3 lw4 lw5 lw6 lw7 lw8 lw9 lw10 lw11 lw12 lw13]; exact lw3).
  Let ACI_DSLC :  exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv := ltac:(destruct LAWS as [lw1 lw2 lw3 lw4 lw5 lw6 lw7 lw8 lw9 lw10 lw11 lw12 lw13]; exact lw8).
  Let ACI_ERRNO :  exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv := ltac:(destruct LAWS as [lw1 lw2 lw3 lw4 lw5 lw6 lw7 lw8 lw9 lw10 lw11 lw12 lw13]; exact lw9).
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Let ACI_AUXV :  exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv := ltac:(destruct LAWS as [lw1 lw2 lw3 lw4 lw5 lw6 lw7 lw8 lw9 lw10 lw11 lw12 lw13]; exact lw12).

  #[local] Ltac aci_cellsE ACI KI := let iv := fresh "iv" in let IN := fresh "IN" in let L := fresh "L" in let H := fresh "H" in
    pose proof ACI as (iv & IN & L & H);
    let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply (KI iv x IN);
    try (lazymatch type of Hx with context [Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size ?cs)] =>
      let v := eval vm_compute in (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs)) in
      change (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs)) with v in Hx end); cbn in Hx;
    unfold A_DSLC_LO, A_DSLC_HI, PAEF_BLOCK, PAEF_EXT, RERRNO_A, A_GOT_STDOUT, A_STDOUT_CONST in *; clear - Hx L H; lia.

  (** MemInvAo at m, a step to m1 that keeps every address the invariant reads but V's three output cells (ArmFrameA's
      keepA), and the noted record / D-state / stdout FILE at m1: MemInvAc at m1 (ArmFrameA.minv_keepA with V's cells,
      the VM relation and the FILE re-established) *)
  Lemma minv_noteA : forall F RNG (d d' : DS) s s' m c c' LA LBL errv (m1 : mem),
    actx_siteA F ->
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    (forall x, 0 <= x < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.keepA F LA LBL x ->
       ~ (V_A F + 144 <= x < V_A F + 168) -> ~ (RSTDOUT <= x < RSTDOUT + 232) -> ~ (RSTDOUT_BUF <= x < RSTDOUT_BUF + 1024) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.rawkeepA m m1 x) ->
    mem_inv psegs m1 -> stk psegs m1 (ac_lo F) (ac_sp F) ->
    stk_shz0 psegs m1 (ac_sp F) ARM_STACK_A -> stk_shw psegs m1 (ac_sp F) ARM_STACK_A ->
    AHEAPa (ac_L F) RNG (psa_m s') (LBa F LA LBL) m1 -> psa_m s' = psa_m s ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m1 ->
    VAT psegs m1 (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> stdout_file m1 (psa_so s') ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvAc librep hp AI glob_shzA F RNG d' s' m1 c'.
  Proof.
    intros F RNG d d' s s' m c c' LA LBL errv m1 AOK MO KR MI1 ST1 SZ1 SW1 HA1 HEQ PEN1 V1 REL1 WF1 SO1
           EAR EHV EA EH ET EB EP EC ES EN.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in LOS.
    destruct VFK as (cf & INF & VSZ).
    assert (FS : 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (apply fk_fsize_2048; unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (INFL : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.FKBa cf (ac_fr F)) (LBa F LA LBL))
      by (apply In_LBa_fk; exact INF).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INFL) as (VB0 & _ & VBB).
    cbn in VB0, VBB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in VB0.
    pose proof (FKA _ INF) as VK. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in VK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in VK.
    pose proof (vhullA_in_frame (ac_fr F) 2048 FR32 ltac:(lia) ltac:(lia)) as (HL1 & HL64 & HH64 & HLH & HH1).
    assert (VOFF : V_A F = ac_fr F + 480) by reflexivity.
    (* heap blocks against V's frame *)
    assert (BV : forall b, In b (ac_lb F ++ LA ++ LBL) ->
                 ab3_addr b + ab3_size b <= ac_fr F \/ ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf <= ab3_addr b).
    { intros [[p A] n] Hb.
      assert (NE : to_ablock (p, A, n) <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.FKBa cf (ac_fr F)) by discriminate.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ Hb) INFL NE) as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. lia. }
    (* ---- the keeps, per kind of address ---- *)
    assert (KE : forall x, 0 <= x < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.keepA F LA LBL x ->
                 ~ (V_A F + 144 <= x < V_A F + 168) -> ~ (RSTDOUT <= x < RSTDOUT + 232) ->
                 ~ (RSTDOUT_BUF <= x < RSTDOUT_BUF + 1024) -> rd_keep m m1 x).
    { intros x Hx K NV NF NB. destruct (KR x Hx K NV NF NB) as [E W].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.rd_keep_eq; [exact E| exact W]. }
    assert (KS : forall x, ac_sp F <= x < 2^47 -> rd_keep m m1 x).
    { intros x Hx. apply KE; [lia| right; left; lia| rewrite VOFF; lia| lia| lia]. }
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv -> ~ (RSTDOUT <= x < RSTDOUT + 232) ->
                 ~ (RSTDOUT_BUF <= x < RSTDOUT_BUF + 1024) -> rd_keep m m1 x).
    { intros iv x IN Hx NF NB.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
      apply KE; [lia| left; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia| rewrite VOFF; lia| exact NF| exact NB]. }
    assert (BBd : forall b x, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> AddrAU.img_hi <= x < 2^64).
    { intros [[p A] k] x Hb Hx.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ Hb))
        as (B0 & _ & BB).
      cbn in B0, BB. unfold ab3_addr, ab3_size in Hx. cbn [fst snd] in Hx.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0. lia. }
    assert (KB : forall b x, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> rd_keep m m1 x).
    { intros b x Hb Hx. pose proof (BBd b x Hb Hx) as XB.
      apply KE; [lia| right; right; left; exists b; split; [exact Hb| exact Hx]| | lia| lia].
      pose proof (BV b Hb) as D. rewrite VOFF. lia. }
    assert (KVS : forall a', ac_fr F <= a' < ac_fr F + 2048 -> rd_keep m m1 (shadow_of a')).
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
    (* ---- the conjuncts that do not change ---- *)
    assert (SZV1 : shz0 psegs m1 (V_A F) A_V_SIZE).
    { unfold shz0, u8ro, V_A, A_V_OFF, A_V_SIZE in *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact SZV|].
      intros i Hi. rewrite repeat_length in Hi.
      assert (Hi' : Z.of_nat i < Z.of_nat (nshz (ac_fr F + 480) 648)) by lia. rewrite nshz_val in Hi' by lia.
      assert (EA0 : shadow_of (ac_fr F + 480) + Z.of_nat i = shadow_of (ac_fr F + 480 + 8 * Z.of_nat i)).
      { unfold shadow_of. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shr3_add by (Z.div_mod_to_equations; lia). ring. }
      rewrite EA0. refine (proj1 (KVS (ac_fr F + 480 + 8 * Z.of_nat i) _)). Z.div_mod_to_equations. lia. }
    assert (VH1 : vhull_okA RNG m1 (V_A F)).
    { unfold V_A in *. destruct VH as (VHW & VHR). split; [| exact VHR].
      unfold shw in *. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.wr_at_keepA; [exact VHW|]. intros x Hx.
      destruct (vhull_shadow_byte (vhullA_lo (ac_fr F + A_V_OFF)) (vhullA_hi (ac_fr F + A_V_OFF)) x ltac:(lia) HL64 HH64 HLH Hx)
        as (RA & EX).
      rewrite <- EX. apply KVS. lia. }
    assert (GS1 : glob_shzA m1).
    { apply (GS_ACI m m1 GS). intros a Ha. pose proof Ha as (iv & IN & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
      assert (SB : 2147450880 <= shadow_of a < (zc (2147450880 + AddrAU.img_hi / 8))).
      { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      apply KR.
      - lia.
      - right; right; right; right. exists a. split; [left; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia| reflexivity].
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
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in *.
        apply KR; [exact Ha| left; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, A_DSLC_LO, A_DSLC_HI in *; lia| rewrite VOFF; unfold A_DSLC_LO, A_DSLC_HI in *; lia
                   | unfold A_DSLC_LO, A_DSLC_HI in *; lia| unfold A_DSLC_LO, A_DSLC_HI in *; lia].
      - assert (HB : exists b, In b (ac_lb F ++ LA ++ LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b).
        { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr.
          - apply in_or_app; right; apply in_or_app; right; exact Hb.
          - apply in_or_app; right; apply in_or_app; left. apply In_lib_arenaA; exact Hb. }
        destruct HB as ([[p A] k] & Hb & Hr). unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
        assert (IN : In (to_ablock (p, A, k)) (LBa F LA LBL)) by (apply In_LBa_l; exact Hb).
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A k a' HP IN HA1
                    IN Hr) as [E W].
        split; [exact E| intros _; exact W]. }
    assert (TB : forall A0 bs, bytes_at psegs m A0 bs -> ab3_addr (ac_buf F) <= A0 ->
                 A0 + Z.of_nat (length bs) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> bytes_at psegs m1 A0 bs).
    { intros A0 bs H B1 B2. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact H|].
      intros i Hi. apply (proj1 (KB (ac_buf F) (A0 + Z.of_nat i) (in_or_app _ _ _ (or_introl INB)) ltac:(lia))). }
    (* ---- the invariant at m1 ---- *)
    apply MemInvAc_iff. exists LA, LBL, errv.
    unfold MemInvAo.
    split; [exact V1|]. split; [exact REL1|]. split; [exact WF1|].
    split.
    { rewrite EAR, EA.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.arena_chain_keepA; [| exact CH]. intros bq A0 cs Hb B1 B2 RC.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|]. intros x Hx.
      apply (KB bq x); [apply in_or_app; right; apply in_or_app; left; exact Hb| lia]. }
    split.
    { pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                         & S1 & S2 & S3 & S4 & J1 & J2 & J3).
      assert (INS : forall b, In b [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
                    In b (ac_lb F ++ LA ++ LBL)).
      { intros bq Hb. apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right; exact Hb. }
      assert (KG : forall A0 cs, rw_cells psegs m A0 cs -> A_DSLC_LO <= A0 -> A0 + Z.of_nat (cells_size cs) <= A_DSLC_HI ->
                   rw_cells psegs m1 A0 cs).
      { intros A0 cs RC L H. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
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
      { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.cb_keepA m m1); [exact J1|]. intros x Hx. rewrite Q1 in Hx.
        apply (KB (p1, A1, 8208) x); [apply INS; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]. }
      split.
      { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.cb_keepA m m1); [exact J2|]. intros x Hx. rewrite Q2 in Hx.
        apply (KB (p2, A2, 16400) x); [apply INS; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]. }
      { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.cb_keepA m m1); [exact J3|]. intros x Hx. rewrite Q3 in Hx.
        apply (KB (p3, A3, 32784) x); [apply INS; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]. } }
    split; [exact HA1|].
    split. { unfold pws. rewrite EHV. apply (LR_VM m1 d d' (pws c) LA LBL); [exact LR1| exact EH| exact ET| exact EB| exact EA]. }
    split.
    { destruct AEF as (A1 & A2 & A3 & rest & LRr & A4).
      unfold aef_cells. rewrite EC, ES, EN.
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact A1| aci_cellsE ACI_DSLC KI]|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact A2| aci_cellsE ACI_DSLC KI]|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact A3| aci_cellsE ACI_DSLC KI]|].
      exists rest. split; [exact LRr|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact A4| aci_cellsE ACI_DSLC KI]. }
    split; [exact SO1|].
    rewrite EP, EC.
    split. { apply (TB _ _ PAY); [unfold Prelim.zlength in *; lia| unfold to_bytes; rewrite length_map; unfold Prelim.zlength in *; lia]. }
    split. { apply (TB _ _ CFG); [unfold Prelim.zlength in *; lia| unfold to_bytes; rewrite length_map; unfold Prelim.zlength in *; lia]. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact ERR|]. aci_cellsE ACI_ERRNO KI. }
    split.
    { destruct SPC as [P1 P2]. split.
      - (apply ACI_GOTSTD; lazymatch goal with |- forall _, _ -> ?mm _ = None => match goal with Hh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP _ _ _ _ _ mm |- _ => exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro _ _ _ _ _ _ Hh) end end).
      - (apply ACI_STDC; lazymatch goal with |- forall _, _ -> ?mm _ = None => match goal with Hh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP _ _ _ _ _ mm |- _ => exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro _ _ _ _ _ _ Hh) end end). }
    split; [exact MI1|]. split; [exact ST1|].
    split.
    { destruct AUX as (av & auvs & aur & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auvs, aur, rnd. split; [| split; [| split]].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact C1|].
        pose proof ACI_AUXV as (iv & IN & L & H). intros x Hx. apply (KI iv x IN); cbn in Hx; unfold RAUXV_CELL in *; lia.
      - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s_length (rauxv_listA auvs aur rnd)) as LN.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B1|]. intros i Hi.
        rewrite LN in Hi. apply (proj1 (KS (av + Z.of_nat i) ltac:(lia))).
      - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B2|]. intros i Hi.
        rewrite LN in Hi. apply (proj1 (KS (rnd + 8 + Z.of_nat i) ltac:(lia))).
      - repeat (split; [assumption|]). exact XS. }
    split; [rewrite HEQ in HA1; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HA1 RT)|].
    split; [exact SZ1|]. split; [exact SW1|]. split; [exact SZV1|]. split; [exact GS1|]. split; [exact VH1|].
    split; [exact PEN1| exact (proj2 PEN)].
  Qed.
End MinvNote.

(* ===================================================================== *)
(** ** The printf premises from PenvA's table                            *)
(* ===================================================================== *)
Section Table.
  Context {rc : runConstT}.

  Lemma strs_hasA_in : forall a s, strs_hasA a s = true -> In (a, s) A_SPINE_STRS.
  Proof.
    intros a s H. unfold strs_hasA in H. apply existsb_exists in H. destruct H as ([a' s'] & IN & E).
    apply andb_prop in E. destruct E as [E1 E2]. apply Z.eqb_eq in E1. cbn [fst snd] in *.
    destruct (list_eq_dec Z.eq_dec s' s) as [<-|NE]; [| discriminate]. subst a'. exact IN.
  Qed.

  Lemma table_astr : forall RNG m a s, penvA RNG m -> In (a, s) A_SPINE_STRS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.astr_ok RNG m a s.
  Proof.
    intros RNG m a s ((_ & _ & _ & STRS) & (_ & WSR)) IN.
    rewrite Forall_forall in STRS, WSR.
    destruct (STRS _ IN) as (B & C & A0 & AH & U & AW). pose proof (WSR _ IN) as W. cbn [fst snd] in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.astr_ok, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.A6A_RO_HI.
    split; [exact B|]. split; [exact C|]. split; [exact A0|]. split; [exact AH|]. split; [exact U|]. split; [exact AW| exact W].
  Qed.

  Lemma args_aargs : forall RNG m slots args, penvA RNG m -> args_staticA slots args ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.aargs_ok RNG m slots args.
  Proof.
    intros RNG m slots args PEN. revert slots.
    induction args as [|a args IH]; intros slots H; [destruct slots; exact I|].
    destruct slots as [|w slots]; [destruct H|].
    destruct H as [HA HR]. split; [| exact (IH slots HR)].
    destruct a; cbn [arg_staticA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.aarg_ok] in HA |- *; try exact HA.
    apply table_astr; [exact PEN| apply strs_hasA_in; exact HA].
  Qed.

  Lemma table_pfx : forall RNG m, penvA RNG m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.pfx_ok RNG m.
  Proof.
    intros RNG m PEN.
    assert (IN : In (AddrAU.a_printf_core_3, [45; 43; 32; 32; 32; 48; 88; 48; 120]) A_SPINE_STRS)
      by (apply strs_hasA_in; vm_compute; reflexivity).
    pose proof (table_astr RNG m _ _ PEN IN) as (B & C & A0 & AH & U & AW & W).
    change (zlength [45; 43; 32; 32; 32; 48; 88; 48; 120]) with 9 in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.pfx_ok, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.A6A_PFX.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.unpoisoned_sub; [exact U| lia| lia]|].
    split.
    - destruct AW as (AMR & NSZ & RLO & RHI & R1 & R2 & R3 & R4 & SW).
      split; [unfold amem_rng in *; lia|]. split; [lia|]. exists RLO, RHI.
      split; [exact R1|]. split; [exact R2|]. split; [lia|]. split; [lia| exact SW].
    - unfold CalleeF6a.win_shad_rng in *. eapply ExecF.rng_sub; [exact W| lia|].
      apply Z.leb_le. vm_compute. reflexivity.
  Qed.
End Table.

(* ===================================================================== *)
(** ** The VM side of the note (DU/Sp/A_note's vnote_rel / vnote_wf over the ASan D-state)                           *)
(* ===================================================================== *)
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
    vm_rel hp PAY CFG (vnote_dA true l d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_vmc 1 c l (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_emitted c (zlength l))).
  Proof.
    intros PAY CFG d c l REL.
    assert (ET : mv_terse c = zb (d_terse d)) by (unfold vm_rel in REL; tauto).
    assert (EW : mv_out_written c = d_out_written d) by (unfold vm_rel in REL; tauto).
    unfold vnote_dA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_vmc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_emitted, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.DSL_OUT_MAXZ. rewrite ET, EW.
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
    intros d l WF LL OBR. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.fnv_fold_range l _ (vw_digest _ WF)) as FG.
    unfold vnote_dA. destruct (d_terse d) eqn:TE; [| destruct (Z.ltb_spec 262144 (d_out_written d + zlength l))];
      destruct WF; constructor; dvcbnN; rewrite ?TE; try assumption; try lia; cbn -[fnv_fold Z.add zlength]; try assumption; lia.
  Qed.
End VmNote.

(** a zero-shadow window kept outside a step's write set, with a sub-window the step re-establishes *)
Lemma shz0_patchA : forall `{rc : runConstT} (m m' : word -> option byte) X N P L W,
  0 <= X -> X mod 8 = 0 -> P mod 8 = 0 -> L mod 8 = 0 -> N mod 8 = 0 -> X <= P -> P + L <= X + N -> X + N <= 2^47 ->
  0 < L -> 0 < N ->
  shz0 psegs m X N -> shz0 psegs m' P L -> munch W m m' ->
  (forall y, X / 8 + SHB <= y < (X + N) / 8 + SHB -> ~ (P / 8 + SHB <= y < (P + L) / 8 + SHB) -> outside W y) ->
  shz0 psegs m' X N.
Proof.
  intros rc m m' X N P L W X0 X8 P8 L8 N8 XP PL XN L0 N0 S1 S2 MU OUT.
  unfold shz0, u8ro in *. rewrite !A_minvA.shadow_of_div in *.
  assert (NX : Z.of_nat (nshz X N) = N / 8) by (rewrite A_minvA.nshz_val by lia; Z.div_mod_to_equations; lia).
  assert (NP : Z.of_nat (nshz P L) = L / 8) by (rewrite A_minvA.nshz_val by lia; Z.div_mod_to_equations; lia).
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

(* ===================================================================== *)
(** ** The site                                                          *)
(* ===================================================================== *)
Section NoteSite.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  (** the frame laws (A_sitesA's / ArmFrameA's forms) *)
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.   (*             (e): the laws site, ONE hypothesis *)
  Let GS_ACI :  forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m' := ltac:(destruct LAWS as [lw1 lw2 lw3 lw4 lw5 lw6 lw7 lw8 lw9 lw10 lw11 lw12 lw13]; exact lw3).
  Let ACI_DSLC :  exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv := ltac:(destruct LAWS as [lw1 lw2 lw3 lw4 lw5 lw6 lw7 lw8 lw9 lw10 lw11 lw12 lw13]; exact lw8).
  Let ACI_ERRNO :  exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv := ltac:(destruct LAWS as [lw1 lw2 lw3 lw4 lw5 lw6 lw7 lw8 lw9 lw10 lw11 lw12 lw13]; exact lw9).
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Let ACI_AUXV :  exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv := ltac:(destruct LAWS as [lw1 lw2 lw3 lw4 lw5 lw6 lw7 lw8 lw9 lw10 lw11 lw12 lw13]; exact lw12).
  Let ACI_FILE :  exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv := ltac:(destruct LAWS as [lw1 lw2 lw3 lw4 lw5 lw6 lw7 lw8 lw9 lw10 lw11 lw12 lw13]; exact lw4).
  Let ACI_BUF :  exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv := ltac:(destruct LAWS as [lw1 lw2 lw3 lw4 lw5 lw6 lw7 lw8 lw9 lw10 lw11 lw12 lw13]; exact lw5).
  (** the shadow byte of musl's [stdout] pointer (RELRO page) under the heap invariant (                  fix3's artcells) *)
  Hypothesis GS_SHO : forall L RNG st LB m, AHEAPa L RNG st LB m -> u8ro psegs m (shadow_of AddrAU.d_stdout) [Z_to_bv 8 0].
  (** the callee contracts dsl_note_specA takes *)
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis HSM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.
  Hypothesis VSN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.vsnprintf_run6a.
  Hypothesis FWR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFw6a.fwrite_run6a psa_so set_so_psa.
  Let FFLAG :  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameFlagA.fake_flag_a AI := ltac:(destruct LAWS as [lw1 lw2 lw3 lw4 lw5 lw6 lw7 lw8 lw9 lw10 lw11 lw12 lw13]; exact lw2).

  Lemma note_siteA : note_siteA_r2_stmt librep hp AI glob_shzA.
  Proof.
    unfold note_siteA_r2_stmt.
    intros F RNG d s m c fmt line args A sp stw
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MO SMF0 SMF3 SPL SPH SP16 BYS FMTS ARGS REN FPC LL BY OBR FRM0.
    apply MemInvAc_iff in MO. destruct MO as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof PEN as (PENm & PENr). pose proof PENm as (ASH & (canary & SSP) & RCL & STRS).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB).
    pose proof FP as (RSTK & RSTKS & RIMG & RIMGS & RFK & RVV & RVS & RFR & RFRS).
    pose proof RT as (SHB0 & UAR0 & UGOT & _ & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A, NOTE_STACK_A in *.
    assert (ZS : 0 <= zlength stw) by (unfold zlength; lia).
    (* the format: a table row and its NUL *)
    unfold fmt_staticA in FMTS. apply andb_prop in FMTS as [FM12 FP1]. apply andb_prop in FM12 as [FST FNUL].
    apply Z.eqb_eq in FNUL.
    assert (EF : fmt = removelast fmt ++ [0]).
    { destruct fmt as [|c0 fmt'] eqn:E0; [cbn in FNUL; discriminate|]. rewrite <- FNUL. apply app_removelast_last. discriminate. }
    set (fmt0 := removelast fmt) in *. clearbody fmt0. subst fmt.
    destruct REN as (ps & PP & RC). subst line.
    assert (FMTA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.astr_ok RNG m A fmt0)
      by (apply table_astr; [exact PEN| apply strs_hasA_in; exact FST]).
    assert (AAOK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.aargs_ok RNG m ([x12; x13; x14; x15; x16; x17] ++ stw) args)
      by (apply args_aargs; [exact PEN| exact ARGS]).
    assert (PFX : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.pfx_ok RNG m) by (apply table_pfx; exact PEN).
    (* the note's window floor P: target_run's zero-shadow window rounded up to 64 (asan_win's aligned hull) *)
    set (P := 64 * ((ac_sp F - 131072 + 63) / 64)).
    assert (PB : ac_sp F - 131072 <= P <= ac_sp F - 131072 + 32 /\ P mod 64 = 0) by (unfold P; clear - A32; Z.div_mod_to_equations; lia).
    clearbody P.
    assert (STS : stk psegs m P sp).
    { destruct (stk_split psegs m (ac_lo F) P (ac_sp F) STK ltac:(lia)) as [_ S2].
      destruct (stk_split psegs m P sp (ac_sp F) S2 ltac:(lia)) as [S3 _]. exact S3. }
    assert (SZS : stk_shz0 psegs m sp (sp - P)).
    { unfold stk_shz0 in *. replace (sp - (sp - P)) with P by lia.
      apply (ShadowKitA.shz0_sub psegs m (ac_sp F - 131072) 131072); [lia|lia|lia|lia|lia|exact SZS0]. }
    assert (AWP : Callee6a.asan_win m (sp - (sp - P)) (sp - P - 128)).
    { replace (sp - (sp - P)) with P by lia.
      split; [unfold amem_rng, HIGHMEM_LO in *; lia|]. split; [lia|].
      exists P, (64 * ((sp - 128 + 63) / 64)).
      split; [lia|]. split; [clear; Z.div_mod_to_equations; lia|]. split; [lia|]. split; [clear - SP16; Z.div_mod_to_equations; lia|].
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs. unfold stk_shw in SW0.
      eapply ShadowKitA.shw_sub; [| | | | | exact SW0]; clear - PB SP16 SPL SPH ZS LOS ALO AL SPAB AB47; Z.div_mod_to_equations; lia. }
    assert (WSP : CalleeF6a.win_shad_rng RNG (sp - (sp - P)) (sp - P - 128)).
    { replace (sp - (sp - P)) with P by lia. clear - RSTKS PB SP16 SPL SPH ZS STOP LOS ALO AL AH SPAB AB47.
      unfold CalleeF6a.win_shad_rng. eapply ExecF.rng_sub; [exact RSTKS| |];
        unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF;
        rewrite ?Z.shiftr_div_pow2 by lia; try change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    (* V, its block, its record's bounds *)
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as VK0.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in VK0.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in VK0.
    assert (VOFF : V_A F = ac_fr F + 480) by reflexivity.
    assert (FS : 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (apply fk_fsize_2048; unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (VBLK : exists cls FA fn, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cls) FA fn) (LBa F LA LBL)
                                     /\ FA <= V_A F /\ V_A F + 648 <= FA + fn).
    { exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf).
      split; [apply In_LBa_fk; exact INF|]. unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    assert (ET : mv_terse c = zb (d_terse d)) by (unfold vm_rel in REL; tauto).
    assert (EW : mv_out_written c = d_out_written d) by (unfold vm_rel in REL; tauto).
    assert (EB : mv_out_bytes c = d_out_bytes d) by (unfold vm_rel in REL; tauto).
    pose proof (vw_out_written _ WF) as OWR. pose proof (vw_out_bytes _ WF) as OBR0.
    assert (WFC : vmc_wf c).
    { (* ASpKit.minv_wfcA over actx_siteA *)
      assert (AR : 0 <= mv_arena c < 2^64).
      { clear - CH HP AH. revert CH. generalize (d_arena d) as ar. intros ar CH.
        destruct ar as [|[b t] ar]; destruct LA as [|[[b' A0] sz] LA']; cbn in CH; try contradiction; [lia|].
        destruct CH as (_ & _ & -> & A0P & _ & _).
        assert (INA : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap b') A0 sz)
                         (LBa F ((b', A0, sz) :: LA') LBL)).
        { unfold LBa. apply in_or_app. left. apply in_map_iff. exists (b', A0, sz). split; [reflexivity|].
          apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INA) as (_ & BS & BB).
        cbn in BS, BB. lia. }
      assert (SL : length (mv_scratch c) = 64%nat)
        by exact (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.VAT_lengthsA librep glob_shzA _ _ _ V)).
      pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m (ac_buf F) HP ltac:(apply in_or_app; left; exact INB))
        as (BK & B1 & B2).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
      pose proof (vw_prog_len _ WF). pose proof (vw_cfg_len _ WF).
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF);
        try exact AR; try exact SL; unfold Prelim.zlength in *; lia. }
    assert (LKB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.lb_ablk (LBa F LA LBL))
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.lb_ablk_LBa; [exact HP| exact FKA]).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.sm_free_LBa F LA LBL 0 SMF0) as SMF0L.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.sm_free_LBa F LA LBL 3 SMF3) as SMF3L.
    assert (N81 : nshz (V_A F) 648 = 81%nat).
    { unfold V_A, A_V_OFF in *. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((ac_fr F + 480 + 648 - 1) / 8 - (ac_fr F + 480) / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    assert (RSV : rng RNG (shadow_of (V_A F)) 81).
    { unfold A_V_SIZE in RVS. rewrite N81 in RVS. exact RVS. }
    assert (RSO : rng RNG (shadow_of AddrAU.d_stdout) 1).
    { eapply ExecF.rng_sub; [exact RIMGS| |]; change (shadow_of AddrAU.d_stdout)
        with ltac:(let v := eval vm_compute in (shadow_of AddrAU.d_stdout) in exact v);
        unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; vm_compute; congruence. }
    pose proof (GS_SHO _ _ _ _ _ HP) as SHO.
    pose proof SPC as [SPC1 SPC2]. pose proof PENr as [PRB PSTR].
    assert (RSTP : rng RNG P (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) - P))
      by (eapply ExecF.rng_sub; [exact RSTK| lia| lia]).
    (* the D-level note is dsl_note_specA's stdout program *)
    unfold znote, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_note.
    apply implMDA_vnote; [unfold zlength in *; lia|].
    assert (EMQ : negb (d_terse d) && (d_out_written d + zlength (concat ps) <=? 262144) = vnote_emA c (zlength (concat ps))).
    { unfold vnote_emA. rewrite ET, EW. destruct (d_terse d); reflexivity. }
    rewrite EMQ.
    eapply implAM_mono.
    { eapply implAM_keeps.
      - eapply (A_dnoteAW.dsl_note_specA AI FREL RTMS HSM0 HSM VSN FWR ACI_FILE ACI_BUF FFLAG RNG (ac_L F) s (LBa F LA LBL) m
                  sp P (sp - P) (V_A F) A c fmt0 stw args ps (zlength (concat ps)) canary);
          try eassumption; try reflexivity; try lia.
      - destruct (vnote_emA c (zlength (concat ps))); [apply stdout_fwritex_kA| apply keeps_ret]. }
    intros u s' ms' [POST HEQ]. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl|].   (*          fpk post *)
    destruct POST as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & POST).
    destruct POST as (EMS & FRM' & MUN & WMN & MIN & STN & SZN & VN & SON & SSN & HAN & KPN).
    (* layout facts for the windows *)
    pose proof VK0 as VKu.
    assert (SPB : sp <= ac_sp F /\ sp <= 2^47) by lia.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in AF1.
    assert (SHP : (zc (AddrAU.img_hi / 8 + 2147450880)) <= shadow_of (ac_lo F) /\ shadow_of (ac_lo F) <= shadow_of P /\ shadow_of P <= shadow_of sp
                  /\ shadow_of sp <= 17594333495296).
    { clear - PB SPL SPH ZS LOS ALO AL SPAB AB47. rewrite !A_minvA.shadow_of_div. unfold SHB. Z.div_mod_to_equations. lia. }
    assert (SAF : (zc (AddrAU.img_hi / 8 + 2147450880)) <= shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (ac_L F))
                  /\ shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (ac_L F))
                     + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ / 8 <= shadow_of (ac_lo F)).
    { clear - AF1 AF2 PB LOS ALO AL. rewrite !A_minvA.shadow_of_div. unfold SHB.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *. Z.div_mod_to_equations. lia. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FAKE.
    (* outside the note's window: the image but the FILE and buffer, the stack at/above sp, the image's shadow, the
       shadow of the stack at/above sp *)
    assert (OW : forall x, ((0 <= x < AddrAU.img_hi /\ ~ (RSTDOUT <= x < RSTDOUT + 232) /\ ~ (RSTDOUT_BUF <= x < RSTDOUT_BUF + 1024))
                            \/ (sp <= x < 2^64) \/ (2147450880 <= x < (zc (AddrAU.img_hi / 8 + 2147450880))) \/ (shadow_of sp <= x < 17594333495296)) ->
                 outside (vnv_W (ac_L F) P sp (V_A F)) x).
    { intros x Hx. unfold vnv_W, vnv_entW. cbn [app outside].
      clear - Hx SHP SAF FAKE VKu VOFF PB LOS ALO AL SPB FS SPL. repeat split; try exact I; lia. }
    (* the heap blocks against V's frame *)
    assert (BVB : forall b, In b (ac_lb F ++ LA ++ LBL) ->
                  ab3_addr b + ab3_size b <= ac_fr F \/ ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf <= ab3_addr b).
    { intros [[p A0] n] Hb.
      assert (NE : to_ablock (p, A0, n) <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.FKBa cf (ac_fr F)) by discriminate.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) NE) as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. lia. }
    unfold note_postA.
    exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [exact EMS|]. split; [exact FRM'|]. split; [reflexivity|].
    split.
    { (* MemInvAc at the noted state *)
      eapply (minv_noteA librep hp AI glob_shzA LR_FRAMEc LR_VM LAWS ACI_GOTSTD ACI_STDC
                F RNG d (vnote_dA true (concat ps) d) s s' m c _ LA LBL errv m' AOK MO).
      - (* every address the invariant reads, but V's output cells, the FILE and the buffer *)
        intros x Hx K NV NF NB. split; [| intros X; apply WMN; exact X].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.keepA in K.
        destruct K as [K|[K|[(b & Hb & Hr)|[K|(a' & [K|K] & ->)]]]].
        + apply MUN. rewrite Mem.wa_unsigned by lia. apply OW. left.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in K. lia.
        + apply MUN. rewrite Mem.wa_unsigned by lia. apply OW. right; left. clear - K SPB; lia.
        + apply KPN; [exact Hx| exact NV|]. left. exists (to_ablock b).
          split; [apply In_LBa_l; exact Hb| destruct b as [[p A0] k]; exact Hr].
        + apply KPN; [exact Hx| exact NV|]. left. exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.FKBa cf (ac_fr F)).
          split; [apply In_LBa_fk; exact INF|].
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size]. clear - K FS; lia.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in K.
          assert (SA : 2147450880 <= shadow_of a' < (zc (AddrAU.img_hi / 8 + 2147450880)))
            by (rewrite A_minvA.shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
          apply MUN. rewrite Mem.wa_unsigned by lia. apply OW. right; right; left. exact SA.
        + apply KPN; [exact Hx| exact NV|]. right. exists a'. split; [| reflexivity].
          exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf).
          split; [apply In_LBa_fk; exact INF| clear - K FS; lia].
      - exact MIN.
      - (* the stack: [P, sp) from the note's post, the rest untouched *)
        destruct (stk_split psegs m (ac_lo F) P (ac_sp F) STK ltac:(lia)) as [SL0 SH0].
        destruct (stk_split psegs m P sp (ac_sp F) SH0 ltac:(lia)) as [_ SH1].
        assert (SL1 : stk psegs m' (ac_lo F) P).
        { eapply stk_transport_disjoint; [exact SL0| exact MUN| exact WMN|]. unfold vnv_W, vnv_entW. cbn [app disjoint_from].
          clear - SHP SAF FAKE VKu VOFF PB LOS ALO AL SPB FS SPL. repeat split; try exact I; lia. }
        assert (SH2 : stk psegs m' sp (ac_sp F)).
        { eapply stk_transport_disjoint; [exact SH1| exact MUN| exact WMN|]. unfold vnv_W, vnv_entW. cbn [app disjoint_from].
          clear - SHP SAF FAKE VKu VOFF PB LOS ALO AL SPB FS SPL. repeat split; try exact I; lia. }
        eapply stk_merge; [exact SL1| eapply stk_merge; [exact STN| exact SH2| lia]| lia].
      - (* the zero-shadow window: [P, sp) from the note's post, the rest untouched *)
        unfold stk_shz0 in *. replace (sp - (sp - P)) with P in SZN by lia.
        eapply (shz0_patchA m m' (ac_sp F - ARM_STACK_A) ARM_STACK_A P (sp - P)); unfold ARM_STACK_A;
          try (clear - PB A32 SP16 LOS ALO AL SPB SPL SPAB AB47; Z.div_mod_to_equations; lia); [exact SZS0| exact SZN| exact MUN|].
        intros y Hy NY. unfold vnv_W, vnv_entW. cbn [app outside].
        clear - Hy NY SHP SAF FAKE VKu VOFF PB LOS ALO AL SPB FS SPL SPAB AB47.
        assert (ac_lo F / 8 <= (ac_sp F - 131072) / 8) by (apply Z.div_le_mono; lia).
        rewrite !A_minvA.shadow_of_div in *. unfold SHB in *.
        replace (P + (sp - P)) with sp in NY by lia. Z.div_mod_to_equations. repeat split; try exact I; lia.
      - unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW0| exact WMN].
      - rewrite HEQ. exact HAN.
      - exact HEQ.
      - (* penvA_m at the noted state: the runtime cells and the strings lie in the image, their shadows away from the
           note's shadow windows *)
        assert (ROW : vnv_roapart (vnv_W (ac_L F) P sp (V_A F))).
        { unfold vnv_roapart, vnv_W, vnv_entW. clear - SHP SAF FAKE VKu VOFF PB LOS ALO AL SPB FS SPL. vnv_fall. }
        split; [| split; [exists canary; exact SSN| split]].
        + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MUN| exact WMN|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashsafe, vnv_W, vnv_entW. cbn [app disjoint_from].
          clear - SHP SAF FAKE VKu VOFF PB LOS ALO AL SPB FS SPL. repeat split; try exact I; lia.
        + eapply vnv_rclean; [exact RCL| exact MUN| exact WMN|]. unfold vnv_W, vnv_entW.
          clear - SHP SAF FAKE VKu VOFF PB LOS ALO AL SPB FS SPL. vnv_fall.
        + rewrite Forall_forall in STRS |- *. intros [a0' s0'] IN. pose proof (STRS _ IN) as (B & C & A0 & AH0 & U & AW).
          cbn [fst snd] in *.
          split; [| split; [exact C| split; [exact A0| split; [exact AH0| split]]]].
          * eapply bytes_at_transport; [exact B| exact MUN|]. apply vnv_dj_ro; [exact ROW|].
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.F_fmt_fp_lib.zb. rewrite length_app, length_map. cbn [length].
            unfold zlength in AH0. lia.
          * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.unpoisoned_munch; [exact U| exact MUN|].
            apply vnv_dj_rosh; [exact ROW| |]; rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.shad_div, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB;
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF; unfold zlength in *; Z.div_mod_to_equations; lia.
          * destruct AW as (AMR & NSZ & RLO & RHI & R1 & R2 & R3 & R4 & SW).
            split; [exact AMR|]. split; [exact NSZ|]. exists RLO, RHI.
            split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
            change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in *. unfold shw in *.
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
      - unfold vnote_dA; destruct (d_terse d); [reflexivity|]; destruct (262144 <? _); reflexivity. }
    split.
    { (* the arm-level preservation over V's window *)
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
        apply KPN; [exact Ha| unfold winVA, A_V_SIZE in NW; lia| left; exists b; split; [apply In_LBa_fk; exact Hb| exact Hr]].
      - split; [| intros X; apply WMN; exact X].
        apply MUN. rewrite Mem.wa_unsigned by lia. apply OW. left.
        destruct HI as (iv & IN & Hr).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HIM.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HLO.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HIM. unfold alib_w in NL. lia.
      - destruct Ha' as [H1|(b & Hb & Hr)].
        + split; [| intros X; apply WMN; exact X].
          assert (SA : shadow_of sp <= shadow_of a' < 17594333495296)
            by (clear - H1 SPB; rewrite !A_minvA.shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
          apply MUN. rewrite Mem.wa_unsigned by lia. apply OW. right; right; right. exact SA.
        + destruct b as [[p|cl] A0 k].
          * cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in Hr.
            destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A0 k a' HP
                        (In_LBa_fk _ _ _ _ Hb) HAN (In_LBa_fk _ _ _ _ Hb) Hr) as [E W].
            split; [exact E| intros _; exact W].
          * split; [| intros X; apply WMN; exact X].
            pose proof (FKA _ Hb) as FB.
            cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FB, Hr.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FB.
            assert (SA : 2147450880 <= shadow_of a' < 17594333495296)
              by (clear - FB Hr AH; rewrite !A_minvA.shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
            apply KPN; [lia| clear - SA VKu VOFF FS; rewrite VOFF; lia|].
            right. exists a'. split; [exists cl, A0, k; split; [apply In_LBa_fk; exact Hb| exact Hr]| reflexivity]. }
    split.
    { intros x Hx. apply MUN. unfold noteWA in Hx. unfold vnv_W, vnv_entW. cbn [app outside] in Hx |- *.
      clear - Hx SHP PB LOS. repeat split; try exact I; lia. }
    split; [exact WMN|].
    intros a Ha. apply MUN. rewrite Mem.wa_unsigned by lia. apply OW. right; left. lia.
  Qed.
End NoteSite.
