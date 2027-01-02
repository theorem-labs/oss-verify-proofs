(*           (    4b,           ): the r2 edition of tree T's                        (        ), at
   D17b/DUA/Tr2/Sp/. The Requires carry the r2 module renames (    (a),    ). ONE statement change, an image-literal
   relocation (   ,     2): T's mn_iw_lit names the OLD binary's read_stage range as two literals (both 11072 bytes
   above r2's AddrA.d_read_stage, so the T statement is false over r2's AddrA 6e935533:          's plant ProbeIw.v);
   here that range is written through its one home, A_mainStmt.A_READ_STAGE .. + A_mainStmt.A_READ_STAGE_LEN.
   Every other statement is T's word for word.
   T's in_drv rows (13 of 14 OLD-binary literals) are replaced by a search over ADslRanges.drv_img_ranges itself.
   The proofs of mn_iw_lit, GSF_I, uaddr_ekeep, exit_ekeep and EK_I are new tactic proofs (own work); T's replay
   Require and its table are not in this text. *)
(* reloc14 0d7ea4a6fd80faaf1722165fe9d30f53 *)
(*              (J1, the ASan main's frame inputs at THE instance,           ):       's A_mnTopA takes exit_kitA's and
   glob_shzA's frames (EK, GSF) as Section hypotheses "J1 discharges at the instance"; here they are at AI_I,
   EKA = ExitA.exit_kitA UnregA.UPRE_A and glob_shzTopA.
   - GSF_I: GlobShzTopA.gs_frameTopA, with the shadow of every client range kept (main's keep set is exactly that).
   - EK_I: exit_kitA = exit_cellsA /\ UPRE_A. Main writes stderr's FILE (mn_iw), so the cells are rebuilt one by one as
     ExitA.exit_cellsA_frame does, the stderr FILE from the stderr_file premise, every other cell from the agreement on
     mn_ekeep (each lies in a client range and outside main's writes: in_drv / not_iw below); UPRE_A by
     UnregA.UPRE_A_frame, its image bytes in client ranges and its shadow bytes the shadow of client ranges. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface ADslRanges.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI ASpMachI3 GlobShzTopA ExitA UnregA A_mainStmt A_mnBrE.
Import ListNotations.
Open Scope Z_scope.

(* an address inside one of the image's client ranges (ADslRanges.drv_img_ranges, the instance's aci), by a search
   over the list itself (           T's literal rows named the OLD binary) *)
Local Ltac in_drv :=
  unfold ABase.in_ranges, ADslRanges.drv_img_ranges;
  lazymatch goal with |- exists iv, In iv ?l /\ _ =>
    let rec go l := lazymatch l with
      | ?x :: ?r => first [ exists x; split; [cbn [List.In]; repeat (first [left; reflexivity | right])
                                             | cbn [fst snd]; lia]
                          | go r ]
      end in go l end.

(* the same search for a hypothesis H : lo <= a < hi: a range is tried only when a computed bounds check shows it covers
   [lo, hi), so lia runs once instead of failing on every other range *)
Local Ltac in_drv_h H :=
  unfold ABase.in_ranges, ADslRanges.drv_img_ranges;
  lazymatch type of H with ?lo <= _ < ?hi =>
  lazymatch goal with |- exists iv, In iv ?l /\ _ =>
    let rec go l := lazymatch l with
      | ?x :: ?r =>
          let b := eval vm_compute in (andb (Z.leb (fst x) lo) (Z.leb hi (snd x))) in
          lazymatch b with
          | true => exists x; split; [cbn [List.In]; repeat (first [left; reflexivity | right]) | cbn [fst snd]; lia]
          | _ => go r
          end
      end in go l end end.

Section MainI.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@ASpMachI.AI_I rc).

  (** main's own writes, as literal ranges *)
  Lemma mn_iw_lit : forall a, A_mnBrE.mn_iw a ->
    (A_mainStmt.A_READ_STAGE <= a < A_mainStmt.A_READ_STAGE + A_mainStmt.A_READ_STAGE_LEN) \/ (RERRNO_A <= a < RERRNO_A + 4) \/ (RSTDERR <= a < RSTDERR + 232)
    \/ (AddrA.d_dsl_alloc_armed <= a < AddrA.d_dsl_alloc_armed + 1) \/ (PAEF_BLOCK <= a < PAEF_BLOCK + 12).
Proof using.
  intros a H. unfold A_mnBrE.mn_iw in H. exact H.
Qed.

  (** GSF *)
  Lemma GSF_I : forall m m', GlobShzTopA.glob_shzTopA m ->
    DrvAgree.magree psegs (fun a => exists a', ABase.in_ranges (AMalloc_iface.aci AI) a' /\ a = shadow_of a') m m' ->
    GlobShzTopA.glob_shzTopA m'.
Proof using.
  intros m m' G AG. apply (GlobShzTopA.gs_frameTopA AI ASpMachI.aci_I_eq m m' G).
  intros a Ha. apply AG; [| exists a; split; [exact Ha| reflexivity]].
  rewrite ASpMachI.aci_I_eq in Ha. destruct Ha as (iv & Hin & Hb).
  unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB.
  unfold ADslRanges.drv_img_ranges in Hin. cbn [In] in Hin.
  repeat (destruct Hin as [<-|Hin]; [cbn [fst snd] in Hb; Z.div_mod_to_equations; lia|]). destruct Hin.
Qed.

  (** every UPRE_A byte is in main's keep set: its image bytes in client ranges outside main's writes, its shadow
      bytes the shadow of a client range *)
  Lemma uaddr_ekeep : forall a, UnregA.UADDR_A a -> A_mnBrE.mn_ekeep AI a.
Proof using.
  intros a H. unfold A_mnBrE.mn_ekeep. rewrite ASpMachI.aci_I_eq.
  unfold UnregA.UADDR_A in H.
  repeat match type of H with context [ShadowA.shadow_of ?e] =>
    let v := eval vm_compute in (ShadowA.shadow_of e) in change (ShadowA.shadow_of e) with v in H end.
  destruct H as [H|[H|[H|[H|H]]]];
    [ left; split;
      [ in_drv
      | intros X; apply mn_iw_lit in X;
        unfold A_mainStmt.A_READ_STAGE, A_mainStmt.A_READ_STAGE_LEN, PAEF_BLOCK, RTlsA.RERRNO_A in X; lia ] .. | ].
  right. exists (8 * (a - SHB)). split.
  - unfold SHB. destruct H as [H|[H|H]]; in_drv.
  - unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z.mul_comm, Z.div_mul by lia. lia.
Qed.

  (** the exit cells other than stderr's FILE are in main's keep set *)
  Lemma exit_ekeep : forall a, ExitA.exit_cell_addrA a -> ~ (RSTDERR <= a < RSTDERR + 232) -> A_mnBrE.mn_ekeep AI a.
Proof using.
  intros a H NE. unfold A_mnBrE.mn_ekeep. rewrite ASpMachI.aci_I_eq. left.
  unfold ExitA.exit_cell_addrA, ssp_guard in H. split.
  - repeat (destruct H as [H|H]; [first [in_drv_h H | in_drv]|]). first [in_drv_h H | in_drv].
  - intros X. apply mn_iw_lit in X.
    unfold A_mainStmt.A_READ_STAGE, A_mainStmt.A_READ_STAGE_LEN, PAEF_BLOCK, RTlsA.RERRNO_A in X. lia.
Qed.

  (** EK *)
  Lemma EK_I : forall m m', ASpMachI3.EKA m -> stderr_file m' ->
    DrvAgree.magree psegs (A_mnBrE.mn_ekeep AI) m m' -> ASpMachI3.EKA m'.
Proof using.
Local Ltac trE AG H :=
        eapply (DrvAgree.rw_cells_magree psegs _ _ _ _ _ AG H); intros a Ha;
        cbn [cells_size csize Nat.add ExitA.stdin_cellsA] in Ha;
        apply exit_ekeep; [unfold ExitA.exit_cell_addrA, ssp_guard in *; lia | unfold ssp_guard in *; lia].
  intros m m' [HC HU] SEF AG. split.
  - destruct HC as (T & L & NL & ATX & COV & FIN & DSO & GREG & OFL & SIU & SIN & SOU & SEU & SEF0 & GU).
    destruct T as (t & Ht & HT). destruct DSO as (dso & HD). destruct GU as (g & HG).
    destruct ATX as (A1 & A2 & A3 & A4 & A5).
    unfold ExitA.exit_cellsA, ExitA.atx_cellsA.
    split; [exists t; split; [exact Ht| trE AG HT]|].
    split; [trE AG L|]. split; [trE AG NL|].
    split; [split; [trE AG A1|]; split; [trE AG A2|]; split; [trE AG A3|]; split; [trE AG A4| trE AG A5]|].
    split; [trE AG COV|]. split; [trE AG FIN|]. split; [exists dso; trE AG HD|]. split; [trE AG GREG|].
    split; [trE AG OFL|]. split; [trE AG SIU|]. split; [trE AG SIN|]. split; [trE AG SOU|]. split; [trE AG SEU|].
    split; [exact SEF| exists g; trE AG HG].
  - apply (UnregA.UPRE_A_frame m m' HU). intros a Ha HQ. exact (AG a Ha (uaddr_ekeep a HQ)).
Qed.
End MainI.
