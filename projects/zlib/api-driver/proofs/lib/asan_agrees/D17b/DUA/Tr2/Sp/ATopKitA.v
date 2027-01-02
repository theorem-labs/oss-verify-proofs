(*                      (     reclaim of               , the     's word       ): r2 port of         D17b/DUA/Sp/ATopKitA.v
   (replay count 0) to D17b/DUA/Tr2/Sp/ATopKitA.v for the r2 ASan pin                     's               (empty log: no
   address, no string) +              (module paths) +              (0 renames), via                                  and
                   ; statements and proofs are the 11-15 text, except one      speed change (proof only): in
                     the last `cbn [cells_size csize Nat.add]` (3.4 s u, a 4096-byte cell) is a change to the literal 4096. *)
(* r4 (      ,           ; the     's       ,       's line): ADDITIVE over r3           AT THE END, Section KitS6A:
   `amem_of_ablkTA` (a 512-byte window at the base of an ablk is amem_rng;       's `amem_of_ablk7`) and `C8_detTA`
   (a rw word cell and a ro word cell at one address hold the same word;       's `C8_det7` / `C8_detT`): byte
   ranges of F/s6/g2/arm7/A7_getdictA.r2.v f9058397 l.118-124, l.135-146, under kit names. *)
(* r3 (      ,           ;       's ask of about       , the     's line "ten names for ATopKitA"): ADDITIVE over r2
   54337a46 (every r2 line stands): AT THE END,       's seven code-free arm-20 helpers, byte ranges of the laid
   patched texts: `pay_arena_tail20`, Section P20P's `blk_slice20` and `blk_apart_split20` (DUA/Sp/A_ipushPA.v
   d261aa94 l.57-63, l.73-111), `cnt_lineA` / `cnt_lineA_len` / `cnt_lineA_bytes`, `keep_cells20`, `vnote_dA_keep20`
   (DUA/Sp/A_ipushDA.v 97f31ad0 l.92-111, l.113-123, l.153-160), `rw_cells_C8_CBS` (A_stgTA's statement, proof by
   ASegKitA.c8_cb8S); and `rw_cells_same_mrdA` (      's read fact, a byte range of its arm 12 top pf-r4         
   l.90-105: the same cells at the same address in two memories read the same bytes), so that it stands once.
   Made by                      (                    ) and                     (ATopKitA.r3-pre-to-r3.spec). New
   Requires: Lib Nodes / SysStep / Cells, Orig/DUA/Zi/A_irwStmt, Orig/DUA/Sp A_ksiteA / LibRepAP / ASegKitA. *)
(*        (                ),            (G2, the ASan ORIGINAL image): Orig/DUA/Sp/ATopKitA.v: THE TOP-LEVEL HELPERS
   THAT SIT IN FOUR PATCHED ARM TOPS AND ARE CITED BY OTHER ARMS' TOPS, IN ONE TEXT (            's ruling on its
   board,        (B); OWNER       ). In the original these four tops are dead (A_infoA, A_new14TA: no Orig twin) or
   an arm's own text that ends in the patched dsl_step's entry and exit (A_infcopyA, A_infnewA), so a top of
   another owner cannot Require them.
   EVERY PIECE IS A BYTE COPY of a line range of the laid patched text in                                   , made
   by                           from the spec beside this text (the source's path, lines and md5 stand in the comment
   line before each piece). ONE KIND OF CHANGE, the mover's own path rule, said in that comment line where it was
   applied: a fully qualified name of the patched folder AsanW reads Orig.AsanW here. NOTHING IS RESTATED: a name here is the patched name, so a ported top cites it as the
   patched top did, with `ATopKitA.` for the dead text's name.
   NOT HERE, BY THE SAME RULING: A8_tailA's names (      's Orig/DUA/Sp/A8_tailA.v) and A_copyTA's (      's).
   NOT HERE, BECAUSE THEY ARE ABOUT THE PATCHED dsl_step's OWN FAKE FRAME F' (the sites' context push_fkA F F'blk),
   which the original does not have: `keep_fprimeA` (A_infcopyA l.89-124) and `keep_fprimeNA` (A_infnewA l.62-99).
   A helper another owner misses here: ONE LINE to        with the patched text and its lines. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit FrameA FrameOccA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts ByteFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hsiteS A_hsiteA EntryKitA A_zallocA A_sitesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA A_nsiteS A_ksiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.   (* r2: srep_defA_rdiA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdRdiDefU.      (* r2: image-free: dsk_rdi *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Nodes SysStep Cells.                    (* r3 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_irwStmt.                      (* r3: slice_okIA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_ksiteA LibRepAP ASegKitA.     (* r3 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
(* ---- VERBATIM from DUA/Sp/A_infcopyA.v l.60-78 (            ) ---- *)
(** eight bytes as one word cell (A_cstrWA.rw_cells_CB8_C8A, restated) *)
Lemma rw_cells_CB8_C8CA : forall m A bs, rw_cells psegs m A [CB 8 bs] -> rw_cells psegs m A [C8 (le_bytes_to_word bs)].
Proof.
  intros m A bs H. pose proof H as [[Hwf _] _]. cbn in Hwf. destruct Hwf as [HL _].
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.InitMem.rw_cells_recast; [exact H| cbn; split; exact I| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.le8_of_bytes. exact HL.
Qed.

(** mfA (A_ksiteS) is ArmKit25A's mf, field by field *)
Lemma mf_of_mfA : forall k (d d' : DS), A_ksiteS.mfA k d d' -> mf k d d'.
Proof. intros k d d' H. destruct H. constructor; assumption. Qed.

(** the arena grant moves no counted field *)
Lemma mf_zgrantA : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (A_zallocA.zgrantA d p t).
Proof.
  intros d p t H. unfold A_zallocA.zgrantA.
  constructor; cbn; try reflexivity; try lia; first [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.
(* ---- VERBATIM from DUA/Sp/A_infnewA.v l.58-60 (            ) ---- *)
(** the model's choices, as Z (dsl_choice's N results of a byte b) *)
Lemma choice_zA : forall b n, 0 <= b -> (0 < n)%N -> Z.of_N (Z.to_N b mod n) = b mod Z.of_N n.
Proof. intros b n B N0. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.
(* ---- VERBATIM from DUA/Sp/A_infnewA.v l.107-133 (            ) ---- *)
(**          's cells ride through stores above the image (                          's text) *)
Lemma disjoint_from_aboveNA : forall W a n B, Forall (fun iv : Z * Z => B <= fst iv) W -> a + n <= B -> disjoint_from W a n.
Proof.
  induction W as [|[lo hi] W IH]; intros a n B FW H; cbn [disjoint_from]; [exact I|].
  apply Forall_cons_iff in FW as [F1 F2]. cbn [fst] in F1. split; [lia| exact (IH a n B F2 H)].
Qed.
Lemma aef_cells_munchNA : forall W m m' (d : DS), aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> munch W m m' ->
  wmono psegs m m' -> Forall (fun iv : Z * Z => AddrA.img_hi <= fst iv) W -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
Proof.
  intros W m m' d (E1 & E2 & E3 & rest & RL & E4) MU WM FW. unfold PAEF_BLOCK, PAEF_EXT in *.
  split; [eapply rw_cells_transport; [exact E1| exact MU| exact WM| apply (disjoint_from_aboveNA W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  split; [eapply rw_cells_transport; [exact E2| exact MU| exact WM| apply (disjoint_from_aboveNA W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  split; [eapply rw_cells_transport; [exact E3| exact MU| exact WM| apply (disjoint_from_aboveNA W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  exists rest. split; [exact RL|].
  eapply rw_cells_transport; [exact E4| exact MU| exact WM| apply (disjoint_from_aboveNA W _ _ _ FW)].
  match goal with |- context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with 4096 end. lia.
Qed.

(** the arena grant moves no counted field (A_infcopyA.mf_zgrantA's text) *)
Lemma mf_zgrantNA : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (A_zallocA.zgrantA d p t).
Proof.
  intros d p t H. unfold A_zallocA.zgrantA.
  constructor; cbn; try reflexivity; try lia; first [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.
(* ---- VERBATIM from DUA/Sp/A_infoA.v l.69-106 (            ) ---- *)
Lemma hexdigits_aux_lengthIA : forall f v acc, (length (DslZlib.hexdigits_aux f v acc) <= f + length acc)%nat.
Proof.
  induction f as [|f IH]; intros v acc; cbn [DslZlib.hexdigits_aux]; [lia|]. destruct (v =? 0); [lia|].
  etransitivity; [apply IH|]. cbn. lia.
Qed.
Lemma bytes_ok_hexdigits_auxIA : forall f v acc, bytes_ok acc -> bytes_ok (DslZlib.hexdigits_aux f v acc).
Proof.
  induction f as [|f IH]; intros v acc H; cbn [DslZlib.hexdigits_aux]; [exact H|]. destruct (v =? 0); [exact H|].
  apply IH. constructor; [apply hexdigit_range; apply land15_range| exact H].
Qed.
Lemma hexw_lengthIA : forall w v, (w <= 20)%nat -> (w <= length (DslZlib.hexw w v) <= 20)%nat.
Proof.
  intros w v Hw. unfold DslZlib.hexw. cbv zeta. rewrite length_app, repeatN_repeat, repeat_length, Nnat.Nat2N.id.
  pose proof (hexdigits_aux_lengthIA 20 v []) as L. cbn [length Nat.add] in L. lia.
Qed.
Lemma bytes_ok_hexwIA : forall w v, bytes_ok (DslZlib.hexw w v).
Proof.
  intros w v. unfold DslZlib.hexw. cbv zeta. apply bytes_ok_app; [| apply bytes_ok_hexdigits_auxIA; apply bytes_ok_nil].
  rewrite repeatN_repeat. apply ByteFacts.bytes_ok_repeat. lia.
Qed.
(** the renderers' lengths (DU/Sp/U_fr_note / H_report, image-free) *)
Lemma udigits_aux_lengthIA : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_lengthIA : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_lengthIA 23 (v / 10)). lia.
Qed.
Lemma sdecZ_lengthIA : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_lengthIA (- v)). pose proof (udecZ_lengthIA v). destruct (v <? 0); cbn [length]; lia. Qed.
Lemma hex_aux_lengthIA : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma hex16_lengthIA : forall v, length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_lengthIA. reflexivity. Qed.
(* ---- VERBATIM from DUA/Sp/A_infoA.v l.118-123 (            ) ---- *)
(** dsl_report's line is short (U's H_report.report_line_length, with the 239 clip) *)
Lemma report_line_lenA : forall what rc p, (length what <= 64)%nat -> 1 <= @zlength Z (report_line what rc p) <= 239.
Proof.
  intros what rc p H. unfold report_line, zlength. rewrite !length_app. cbn [length DslBytes.s String.length Ascii.N_of_ascii].
  pose proof (sdecZ_lengthIA rc). pose proof (udecZ_lengthIA (Z.of_N (lengthN p))). unfold udecN. rewrite hex16_lengthIA. lia.
Qed.
(* ---- VERBATIM from DUA/Sp/A_new14TA.v l.73-80 (            ) ---- *)
(** an 8-byte block cell as its word (A_infcopyA.rw_cells_CB8_C8CA's text) *)
Lemma rw_cells_CB8_C8NA : forall m A bs, rw_cells psegs m A [CB 8 bs] -> rw_cells psegs m A [C8 (le_bytes_to_word bs)].
Proof.
  intros m A bs H. pose proof H as [[Hwf _] _]. cbn in Hwf. destruct Hwf as [HL _].
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.InitMem.rw_cells_recast; [exact H| cbn; split; exact I| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.le8_of_bytes. exact HL.
Qed.
(* ---- VERBATIM BUT 3 PATH MOVES from DUA/Sp/A_new14TA.v l.96-111 (            ) ---- *)
Section New14TailA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  #[local] Abbreviation KILLDA := (@z_killD PStateA aptrA zkill_def zkill_inf).
  #[local] Abbreviation LIB := (librepA srep_defA srep_infA trepA tfpA).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
(* ---- VERBATIM from DUA/Sp/A_new14TA.v l.142-144 (            ) ---- *)
  Hypothesis LVM : forall HA m (d d' : DS) ps LA LBL, librepAx srep_defA srep_infA trepA tfpA m d ps LA LBL HA ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
    librepAx srep_defA srep_infA trepA tfpA m d' ps LA LBL HA.
(* ---- VERBATIM from DUA/Sp/A_new14TA.v l.182-235 (            ) ---- *)
  (** the library at a pinned header map with a failed z_stream's msg cell (q + 48) kept: NULL, its shadow byte zero,
      inside an arena block. The note's frame law carries arena bytes and their shadow, so this rides through a note *)
  Definition librepQA (HA : Z -> option Z) (q : Z) (m : mem) (d : DS) (ps : list Z) (LA LBL : list ablk3) : Prop :=
    librepAH srep_defA srep_infA trepA tfpA HA m d ps LA LBL /\ 0 <= q /\ q + 56 <= 2^47
    /\ rw_cells psegs m (q + 48) [C8 (wz 0)] /\ u8ro psegs m (shadow_of (q + 48)) [Z_to_bv 8 0]
    /\ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= q + 48 /\ q + 56 <= ab3_addr b + ab3_size b).

  (** its frame law, from the pinned library's *)
  Lemma librepQA_frameA : forall HA q,
    (forall m m' d ps LA LBL, librepAH srep_defA srep_infA trepA tfpA HA m d ps LA LBL ->
       (forall a, 0 <= a < 2^64 ->
          (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
           \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
          m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
       arena_blocks_ofA d LA -> librepAH srep_defA srep_infA trepA tfpA HA m' d ps LA LBL) ->
    forall m m' d ps LA LBL, librepQA HA q m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
          \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      arena_blocks_ofA d LA -> librepQA HA q m' d ps LA LBL.
  Proof.
    intros HA q LRH m m' d ps LA LBL (LR & Q0 & QH & C48 & S48 & (b & Hb & B1 & B2)) K AB.
    split; [exact (LRH m m' d ps LA LBL LR K AB)|]. split; [exact Q0|]. split; [exact QH|].
    split.
    { eapply A_hsiteA.rw_cells_agreeA; [exact C48|]. intros a Ha. cbn in Ha.
      refine (proj1 (K a _ _)); [lia| right; left; exists b; split; [exact Hb| lia]]. }
    split.
    { eapply A_zallocA.bytes_at_keep; [exact S48|]. intros i Hi. cbn in Hi. destruct i as [|i]; [| lia].
      rewrite Z.add_0_r. unfold Mem.mrd.
      assert (SR : 0 <= shadow_of (q + 48) < 2^64) by (rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
      assert (KS : m' (Mem.wa (shadow_of (q + 48))) = m (Mem.wa (shadow_of (q + 48)))).
      { refine (proj1 (K (shadow_of (q + 48)) SR _)).
        right; right; right. exists (q + 48). split; [right; exists b; split; [exact Hb| lia]| reflexivity]. }
      rewrite KS. reflexivity. }
    exists b. split; [exact Hb|]. split; lia.
  Qed.

  Lemma librepQA_vmA : forall HA q m (d d' : DS) ps LA LBL, librepQA HA q m d ps LA LBL ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librepQA HA q m d' ps LA LBL.
  Proof.
    intros HA q m d d' ps LA LBL (LR & REST) EH ET EB EA. split; [| exact REST].
    exact (LVM HA m d d' ps LA LBL LR EH ET EB EA).
  Qed.

  (** MemInvAo at one library form carries to another that holds at the same state (its one librep conjunct) *)
  Lemma minvo_lrA : forall (l1 l2 : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) F RNG d s m c LA LBL errv,
    MemInvAo l1 hp AI glob_shzA F RNG d s m c LA LBL errv -> l2 m d (pws c) LA LBL ->
    MemInvAo l2 hp AI glob_shzA F RNG d s m c LA LBL errv.
  Proof.
    intros l1 l2 F RNG d s m c LA LBL errv MO L2.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & REST). exact (conj V (conj REL (conj WF (conj CH (conj SCR
      (conj HP (conj L2 REST))))))).
  Qed.
End New14TailA.

(* r2 (            's        on its board,        (2)): PATCH 13's CARRIER AS ONE LEMMA FOR ARMS 7, 4, 10 AND
   dsl_serialize: a represented deflate stream has dsk_rdi (Orig/DUA/Zd/ZdRepA r1: the last conjunct of srep_defA).
   Source:       's                               l.137-140 (`gd_rdi7`), its statement and proof word for word under
   the ruling's name. The never-fires laws (DU/Zd/ZdNoGuardU: rdi_win13_false and its like) take its conclusion. *)
Section SrepRdiA.
  Context {rc : runConstT}.

  Lemma srep_defA_rdiA : forall (m : mem) L HA pv z ds,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdRepA.srep_defA m L HA pv z ds ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd.ZdRdiDefU.dsk_rdi ds z.
  Proof. intros m L HA pv z ds (ds' & _ & _ & _ & _ & _ & RDI). exact RDI. Qed.
End SrepRdiA.

(* ================= r3 (      ,           ):       's SEVEN ARM-20 HELPERS, AND ONE READ FACT =================
   The pieces below are byte copies of line ranges (the provenance line before each says which), with the path rule
   and, in the counters' line lemmas only, the four length / bytes lemmas they cite re-pointed to this text's own
   copies (`udecZ_lengthIA`, `sdecZ_lengthIA`, `hexw_lengthIA`, `bytes_ok_hexwIA`: the patched lines name them in
   A_copyTA and A_infoA). They are code-free: no address of the image is in them. *)
(* ---- VERBATIM from DUA/Sp/A_ipushPA.v l.57-64 (            ) ---- *)
(** the payload arena of an arena ending in the four scratch blocks is what precedes them *)
Lemma pay_arena_tail20 : forall (LA0 : list ablk3) b4 b3 b2 b1, A_hsiteS.pay_arenaA (LA0 ++ [b4; b3; b2; b1]) = LA0.
Proof.
  intros LA0 b4 b3 b2 b1. unfold A_hsiteS.pay_arenaA. rewrite length_app. cbn [length].
  replace (length LA0 + 4 - 4)%nat with (length LA0) by lia.
  rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. apply app_nil_r.
Qed.

(* ---- VERBATIM BUT 8 PATH MOVES from DUA/Sp/A_ipushPA.v l.73-111 (            ) ---- *)
Section P20P.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** a slice of a live heap block: shadow, window, footprint (A_ksiteA.blk_factsK at every sub-slice) *)
  Lemma blk_slice20 : forall L RNG st (LBx : list ablk3) FK m (b : ablk3) P n,
    AHEAPa L RNG st (map to_ablock LBx ++ FK) m -> In b LBx ->
    ab3_addr b <= P -> P + n <= ab3_addr b + ab3_size b -> A_irwStmt.slice_okIA RNG m P n.
  Proof.
    intros L RNG st LBx FK m [[p A] k] P n HP Hb H1 H2 P' n' Q1 Q2 Q3.
    assert (IN : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A k) (map to_ablock LBx ++ FK))
      by (apply in_or_app; left; exact (in_map to_ablock _ _ Hb)).
    unfold ab3_addr, ab3_size in H1, H2. cbn [fst snd] in H1, H2.
    exact (A_ksiteA.blk_factsK AI L RNG st _ m p A k P' n' HP IN ltac:(lia) ltac:(lia) Q3).
  Qed.

  (** two live heap blocks from two separate pieces of the heap's list lie apart (AI_blocks_nodup, AI_blocks_disjoint) *)
  Lemma blk_apart_split20 : forall L RNG st (LP L1 L2 LS : list ablk3) FK m (b1 b2 : ablk3),
    AHEAPa L RNG st (map to_ablock (LP ++ L1 ++ L2 ++ LS) ++ FK) m -> In b1 L1 -> In b2 L2 ->
    ab3_addr b1 + ab3_size b1 <= ab3_addr b2 \/ ab3_addr b2 + ab3_size b2 <= ab3_addr b1.
  Proof.
    intros L RNG st LP L1 L2 LS FK m b1 b2 HP H1 H2.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (NE : to_ablock b1 <> to_ablock b2).
    { intros E. apply NoDup_app_remove_r in ND. rewrite !map_app in ND.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.nodup_app_lA in ND.
      rewrite app_assoc in ND. apply NoDup_app_remove_r in ND.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.nodup_app_disjA _ _ (to_ablock b1) ND);
        [apply in_map; exact H1| rewrite E; apply in_map; exact H2]. }
    assert (I1 : In (to_ablock b1) (map to_ablock (LP ++ L1 ++ L2 ++ LS) ++ FK)).
    { apply in_or_app; left. apply in_map. apply in_or_app; right. apply in_or_app; left. exact H1. }
    assert (I2 : In (to_ablock b2) (map to_ablock (LP ++ L1 ++ L2 ++ LS) ++ FK)).
    { apply in_or_app; left. apply in_map. apply in_or_app; right. apply in_or_app; right. apply in_or_app; left.
      exact H2. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP I1 I2 NE) as D.
    destruct b1 as [[p1 A1] n1], b2 as [[p2 A2] n2]. unfold ab3_addr, ab3_size. cbn in D |- *. lia.
  Qed.
End P20P.

(* ---- VERBATIM from DUA/Sp/A_ipushDA.v l.92-112 (            ) ---- *)
(** note_counters' line (DU/Sp/A_notecnt.nc_line, restated) *)
Definition cnt_lineA (z : zstrm) : list Z :=
  s"  tin=" ++ udecZ (zs_total_in z) ++ s" tout=" ++ udecZ (zs_total_out z) ++ s" adler=" ++ DslZlib.hex8 (zs_adler z)
  ++ s" dtype=" ++ sdecZ (zs_data_type z) ++ nl.
Lemma cnt_lineA_len : forall z, 1 <= zlength (cnt_lineA z) <= 239.
Proof.
  intros z. unfold cnt_lineA, zlength, nl, DslZlib.hex8. cbv delta [DslBytes.byte].
  pose proof (udecZ_lengthIA (zs_total_in z)) as L1. pose proof (udecZ_lengthIA (zs_total_out z)) as L2.
  pose proof (hexw_lengthIA 8 (zs_adler z) ltac:(lia)) as L3. pose proof (sdecZ_lengthIA (zs_data_type z)) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ (zs_total_in z)). generalize dependent (udecZ (zs_total_out z)).
  generalize dependent (DslZlib.hexw 8 (zs_adler z)). generalize dependent (sdecZ (zs_data_type z)). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma cnt_lineA_bytes : forall z, Forall (fun ch => 0 <= ch < 256) (cnt_lineA z).
Proof.
  intros. unfold cnt_lineA, nl, DslZlib.hex8.
  repeat first [apply bytes_ok_hexwIA| apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil
               | apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(* ---- VERBATIM from DUA/Sp/A_ipushDA.v l.113-124 (            ) ---- *)
(** cells at or above [S] survive a call that keeps every byte at or above [S] *)
Lemma keep_cells20 : forall (m m' : mem) S A cs, 0 <= S -> S <= A ->
  (forall a, S <= a < 2^64 -> m' (Mem.wa a) = m (Mem.wa a)) ->
  rw_cells psegs m A cs -> rw_cells psegs m' A cs.
Proof.
  intros m m' S A cs S0 SA K RC. apply (ShadowKitA.rw_cells_munch psegs [(0, S)] m m' A cs RC).
  - intros x Hx. cbn [outside] in Hx. destruct Hx as [Hx _].
    pose proof (bv_unsigned_in_range _ x) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 64) with (2^64) in R.
    rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Nodes.wa_unsigned_id x). apply K. lia.
  - intros x Hx. cbn [outside]. split; [lia| exact I].
Qed.

(* ---- VERBATIM from DUA/Sp/A_ipushDA.v l.153-160 (            ) ---- *)
(** the D-state and V after notes: what they keep *)
Lemma vnote_dA_keep20 : forall l (d : DS), let d' := A_nsiteS.vnote_dA true l d in
  d_h d' = d_h d /\ d_t d' = d_t d /\ d_prog d' = d_prog d /\ d_pc d' = d_pc d /\ d_fe d' = d_fe d
  /\ d_out_bytes d' = d_out_bytes d + zlength l.
Proof.
  intros l d. unfold A_nsiteS.vnote_dA. cbv zeta.
  destruct (d_terse d); [repeat split; reflexivity|]. destruct (262144 <? _); repeat split; reflexivity.
Qed.

(** a word cell is its 8 little-endian bytes: the patched DUA/Sp/A_stgTA.v l.55-60's STATEMENT under its name
    (`rw_cells_C8_CBS`); NOT a byte copy: the proof is ASegKitA.c8_cb8S (the same fact for any segment list), since
    the patched proof's names are not in this text's scope *)
Lemma rw_cells_C8_CBS : forall (m : mem) A w, rw_cells psegs m A [C8 w] -> rw_cells psegs m A [CB 8 (Mem.le8 w)].
Proof. intros m A w H. exact (ASegKitA.c8_cb8S psegs m A w H). Qed.

(* the read fact below is       's (its arm 12 top; arm 23's top carries the same lines): ONE home for it *)
(* ---- VERBATIM from g2/arm12/A12_topA.pf-r4.v l.90-105 (            ) ---- *)
(** the same cells at the same address in two memories read the same bytes *)
Lemma rw_cells_same_mrdA : forall {rc : runConstT} (m m' : mem) (A : Z) (cs : list cell),
  rw_cells psegs m A cs -> rw_cells psegs m' A cs ->
  forall a, A <= a < A + Z.of_nat (cells_size cs) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mrd psegs m' (Mem.wa a) = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mrd psegs m (Mem.wa a).
Proof.
  intros rc m m' A cs H H' a Ha.
  pose proof H as [[Hwf _] _].
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Cells.cells_bytes_length cs Hwf) as CL.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.SysStep.rw_cells_bytes_at in H.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.SysStep.rw_cells_bytes_at in H'.
  destruct H as (_ & _ & B). destruct H' as (_ & _ & B').
  assert (I : (Z.to_nat (a - A) < length (cells_bytes cs))%nat) by lia.
  pose proof (B _ I) as E. pose proof (B' _ I) as E'.
  replace (A + Z.of_nat (Z.to_nat (a - A))) with a in E, E' by lia. congruence.
Qed.

(* ================= r4 (      ,           ): TWO LEMMAS OF       's THAT ARE NOT ARM-SPECIFIC =================
   (the lead's ruling,       's line: F/s6/g2/arm7/A7_getdictA.r2.v          l.118-124 and l.135-146), byte ranges
   under KIT NAMES: `amem_of_ablk7` reads `amem_of_ablkTA` here, `C8_det7` (= A4_tlA's `C8_detT`) reads `C8_detTA`. *)
Section KitS6A.
  Context {rc : runConstT}.

(* ---- VERBATIM from g2/arm7/A7_getdictA.r2.v l.118-125 (            ) ---- *)
  (** target_run's fake frame is in a client window of the heap layout, so in one of A7_segA's two memory bands *)
  Lemma amem_of_ablkTA : forall B n, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk B (B + n) -> 512 <= n -> amem_rng B 512.
  Proof.
    intros B n H N. pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, amem_rng, SHB, HIGHMEM_LO in *. lia.
  Qed.

(* ---- VERBATIM from g2/arm7/A7_getdictA.r2.v l.135-146 (            ) ---- *)
  (** two cells read at the same place agree (the patched C8_det7) *)
  Lemma C8_detTA : forall m A (w w' : word), rw_cells psegs m A [C8 w] -> ro_cells psegs m A [C8 w'] -> w = w'.
  Proof.
    intros m A w w' [[_ B1] _] [_ B2]. cbn [cells_bytes cbytes] in B1, B2. rewrite app_nil_r in B1, B2.
    destruct B1 as (_ & _ & H1). destruct B2 as (_ & _ & H2).
    assert (E : le8 w = le8 w').
    { apply nth_error_ext. intros i. destruct (Nat.lt_ge_cases i 8) as [Hi|Hi].
      - rewrite <- (H1 i ltac:(rewrite length_le8; exact Hi)). apply (H2 i ltac:(rewrite length_le8; exact Hi)).
      - rewrite (proj2 (nth_error_None (le8 w) i)) by (rewrite length_le8; exact Hi).
        rewrite (proj2 (nth_error_None (le8 w') i)) by (rewrite length_le8; exact Hi). reflexivity. }
    rewrite <- (le_bytes_to_word_le8 w), <- (le_bytes_to_word_le8 w'), E. reflexivity.
  Qed.
End KitS6A.
